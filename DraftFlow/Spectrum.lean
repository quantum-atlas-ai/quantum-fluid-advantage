module
public import DraftFlow.Scalar
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.GCongr
namespace DraftFlow.Spectrum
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

def character : (n : ℕ) → Word n → Word n → ℝ
  | 0, _, _ => 1
  | n+1, (b,bs), (c,cs) => (if b && c then -1 else 1) * character n bs cs

noncomputable def average : (n : ℕ) → (Word n → ℝ) → ℝ
  | 0, f => f ()
  | n+1, f => (average n (fun y => f (false,y)) + average n (fun y => f (true,y)))/2

theorem average_scale (n : ℕ) (c : ℝ) (f : Word n → ℝ) :
    average n (fun y => c*f y) = c*average n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [average, ih]; ring

theorem average_sum {α : Type*} (n : ℕ) (s : Finset α) (f : α → Word n → ℝ) :
    average n (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, average n (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [average, ih, div_eq_mul_inv, ← sum_mul, ← sum_add_distrib]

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

/-- This is the double sum that arises on expanding a Fourier power.
K may include both Fourier phases (real part) and an arbitrary bin weight. -/
theorem marginal_kernel {α : Type*} (n : ℕ) (s : Finset α) (code : α → Word n)
    (K : α → α → ℝ) :
    average n (fun y => ∑ i ∈ s, ∑ j ∈ s,
        K i j * (character n y (code i) * character n y (code j))) =
        ∑ i ∈ s, ∑ j ∈ s, if code i=code j then K i j else 0 := by
  simp only [average_sum, average_scale, mask_orthogonality, mul_ite, mul_one, mul_zero]

/-- Separation of unequal Farey fractions, without a coprimality assumption. -/
theorem fraction_gap {a b c d m : ℕ} (hb : 0<b) (hd : 0<d) (hbm : b≤m) (hdm : d≤m)
    (different : a*d ≠ c*b) :
    1/(m:ℝ)^2 ≤ |(a:ℝ)/b-c/d| := by
  have bp : (0:ℝ)<b := by exact_mod_cast hb
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have mp : (0:ℝ)<m := by exact_mod_cast (hb.trans_le hbm)
  have prod : (b:ℝ)*d ≤ (m:ℝ)^2 := by
    rw [pow_two]; exact_mod_cast Nat.mul_le_mul hbm hdm
  have gap : 1 ≤ |(a:ℝ)*d-c*b| := by
    rcases lt_or_gt_of_ne different with h|h
    · have h' : (a:ℝ)*d+1 ≤ c*b := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]; linarith
    · have h' : (c:ℝ)*b+1 ≤ a*d := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  have e : (a:ℝ)/b-c/d = ((a:ℝ)*d-c*b)/(b*d) := by field_simp
  rw [e, abs_div, abs_of_pos (mul_pos bp dp), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right gap (sq_nonneg (m:ℝ))]

theorem unique_bin_fraction {a b c d m : ℕ} (hb : 0<b) (hd : 0<d)
    (hbm : b≤m) (hdm : d≤m) (x : ℝ)
    (h₁ : |(a:ℝ)/b-x| < 1/(2*(m:ℝ)^2)) (h₂ : |x-(c:ℝ)/d| < 1/(2*(m:ℝ)^2)) :
    a*d=c*b := by
  by_contra ne
  have g := fraction_gap hb hd hbm hdm ne
  have t := (abs_sub_le ((a:ℝ)/b) x ((c:ℝ)/d)).trans_lt (add_lt_add h₁ h₂)
  have e : 1/(2*(m:ℝ)^2)+1/(2*(m:ℝ)^2)=1/(m:ℝ)^2 := by ring
  linarith

theorem bin_radius {m p b : ℝ} (hm : 3≤m) (hp : 256*m^4≤p)
    (hbp : b^2≤p) : (b+32)/p < 1/(2*m^2) := by
  have mp : 0<m := by linarith
  have pp : 0<p := lt_of_lt_of_le (by positivity) hp
  have m2 : 9≤m^2 := by nlinarith
  rw [div_lt_div_iff₀ pp (by positivity)]
  nlinarith [sq_nonneg (b-4*m^2), sq_nonneg (m^2-9), mul_nonneg (sub_nonneg.mpr m2) (sq_nonneg m)]

theorem eight_pairs (πsq w tail rows tv : ℝ)
    (piBound : 0<πsq) (piUpper : πsq ≤ 10)
    (hw : 0.958 ≤ w) (ht' : tail≤1/60)
    (hr : rows≤1/3456) (he : tv≤1/10) :
    let p := 6/πsq*(1-tail)^2-2*(tv+(1-w)+rows)
    0.29 < p ∧ 0.93 < 1-(1-(0.29:ℝ))^8 := by
  dsimp
  have hq : (0.6:ℝ) ≤ 6/πsq := (le_div_iff₀ piBound).2 (by linarith)
  have hs : (59/60:ℝ)^2 ≤ (1-tail)^2 := by nlinarith [sq_nonneg (1/60-tail)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg (1-tail))]
  · norm_num

end
end DraftFlow.Spectrum
