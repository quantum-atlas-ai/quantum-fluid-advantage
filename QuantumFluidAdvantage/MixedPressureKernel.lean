module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sparse physical mixed-pressure kernels and the classical sampling envelope

-/
namespace QuantumFluidAdvantage.MixedPressureKernel
@[expose] public section
open Finset
/-- Binary masks, least significant bit first. -/
def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Word n

instance (n : ℕ) : DecidableEq (Word n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih => exact inferInstanceAs (DecidableEq (Bool × Word n))

/-- Real Walsh character of a binary mask and a column label. -/
def character : (n : ℕ) → Word n → Word n → ℝ
  | 0, _, _ => 1
  | n+1, (b,bs), (c,cs) => (if b && c then -1 else 1) * character n bs cs

/-- Arithmetic average over all binary masks, computed a bit at a time. -/
noncomputable def average : (n : ℕ) → (Word n → ℝ) → ℝ
  | 0, f => f ()
  | n+1, f => (average n (fun y => f (false,y)) + average n (fun y => f (true,y)))/2

/-- Scalar multiplication commutes with mask averaging. -/
theorem average_scale (n : ℕ) (c : ℝ) (f : Word n → ℝ) :
    average n (fun y => c*f y) = c*average n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [average, ih]; ring

/-- The average of a finite sum is the sum of its averages. -/
theorem average_sum {α : Type*} (n : ℕ) (s : Finset α) (f : α → Word n → ℝ) :
    average n (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, average n (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [average, ih, div_eq_mul_inv, ← sum_mul, ← sum_add_distrib]

/-- Distinct column labels have orthogonal Walsh characters. -/
theorem mask_orthogonality (n : ℕ) (a b : Word n) :
    average n (fun y => character n y a * character n y b) = if a=b then 1 else 0 := by
  induction n with
  | zero => cases a; cases b; simp [average, character]; rfl
  | succ n ih =>
    obtain ⟨a,as⟩ := a
    obtain ⟨b,bs⟩ := b
    have head (x : Bool) :
        average n (fun y => character (n+1) (x,y) (a,as) * character (n+1) (x,y) (b,bs)) =
        ((if x && a then -1 else 1) * (if x && b then -1 else 1)) *
          (if as=bs then 1 else 0) := by
      simp only [character, mul_mul_mul_comm (if x && a then (-1:ℝ) else 1) _
            (if x && b then (-1:ℝ) else 1) _, average_scale, ih]
    rw [average, head, head]
    change _ = if (a,as)=(b,bs) then 1 else 0
    cases a <;> cases b <;> by_cases h : as=bs <;> simp [h]

private theorem avg_const (n : ℕ) (x : ℝ) : average n (fun _ => x)=x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [average,ih]; ring

private theorem avg_mono (n : ℕ) (f g : Word n → ℝ) (le : ∀ y,f y≤g y) :
    average n f≤average n g := by
  induction n with
  | zero => exact le ()
  | succ n ih =>
    exact div_le_div_of_nonneg_right (add_le_add (ih _ _ (fun y => le (false,y)))
      (ih _ _ (fun y => le (true,y)))) (by norm_num)

private theorem abs_avg (n : ℕ) (f : Word n → ℝ) : |average n f|≤average n (fun y => |f y|) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [average,average,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add (ih _) (ih _))) (by norm_num)

private theorem character_abs (n : ℕ) (x y : Word n) : |character n x y|=1 := by
  induction n with
  | zero => simp [character]
  | succ n ih => obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y; cases a <;> cases b <;> simp [character,ih]

/-- For any finite row of interacting packets, testing Walsh sign inputs bounds
every coefficient by the average absolute row response. -/
theorem row_extract {ι : Type*} [DecidableEq ι] (n : ℕ) (code : ι → Word n)
    (inj : Function.Injective code) (S : Finset ι) (K : ι → ℝ) (j : ι) (member : j∈S) :
    |K j|≤average n (fun y => |∑ k∈S,K k*character n y (code k)|) := by
  let X := fun y => ∑ k∈S, K k*character n y (code k)
  have sel : average n (fun y => X y*character n y (code j))=K j := by
    dsimp [X]
    simp only [sum_mul,mul_assoc,average_sum,average_scale,mask_orthogonality,
      inj.eq_iff,mul_ite,mul_one,mul_zero]
    simp [member]
  rw [← sel]
  simpa only [abs_mul,character_abs,mul_one,X] using abs_avg n (fun y => X y*character n y (code j))

/-- For degree at most D the importance sampler envelope is at most D*b.
The promise is exactly the physical bilinear normalization, specialized to
Walsh column signs and arbitrary row signs. -/
theorem sparse_envelope {ι κ : Type*} [DecidableEq κ] (n : ℕ) (code : κ → Word n)
    (inj : Function.Injective code) (rows : Finset ι) (S : ι → Finset κ) (K : ι → κ → ℝ)
    (D : ℕ) (degree : ∀ i∈rows,(S i).card≤D) (b : ℝ)
    (promise : ∀ (y : Word n) (f : ι → ℝ), (∀ i, |f i|=1) →
      (∑ i ∈ rows,f i*(∑ j ∈ S i,K i j*character n y (code j)))≤b) :
    (∑ i∈rows, ∑ j∈S i, |K i j|) ≤ D*b := by
  classical
  let X := fun i y => ∑ j∈S i,K i j*character n y (code j)
  have maxrow (y : Word n) : (∑ i∈rows, |X i y|) ≤ b := by
    let f := fun i => if 0≤X i y then (1:ℝ) else -1
    have s i : f i*X i y=|X i y| := by
      dsimp [f]; split <;> rename_i h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have h := promise y f (fun i => by dsimp [f]; split <;> norm_num)
    change (∑ i∈rows, f i*X i y)≤b at h
    simpa only [s] using h
  have avgpos i : 0≤average n (fun y => |X i y|) := by
    rw [← avg_const n 0]; exact avg_mono n _ _ fun y => abs_nonneg _
  calc
    _ ≤ ∑ i∈rows, (D:ℝ)*average n (fun y => |X i y|) := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ _j∈S i, average n (fun y => |X i y|) :=
          sum_le_sum fun j hj => row_extract n code inj (S i) (K i) j hj
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree i hi) (avgpos i)
    _ = (D:ℝ)*average n (fun y => ∑ i∈rows, |X i y|) := by rw [average_sum, mul_sum]
    _ ≤ D*b := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← avg_const n b]; exact avg_mono n _ _ maxrow
end
end QuantumFluidAdvantage.MixedPressureKernel
