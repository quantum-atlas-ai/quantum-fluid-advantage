module
public import DraftFlow.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Real.Irrational
namespace DraftFlow.Spectrum
@[expose] public section
open Finset

theorem average_add (n : ℕ) (f g : Word n → ℝ) :
    average n (fun y => f y+g y) = average n f+average n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [average,ih]; ring

/-- Physical row Fourier power with arbitrary real and imaginary coefficients. -/
theorem power_marginal {α : Type*} (n : ℕ) (s : Finset α) (code : α → Word n)
    (c d : α → ℝ) :
    average n (fun y =>
        (∑ i ∈ s, c i * character n y (code i))^2+
        (∑ i ∈ s, d i * character n y (code i))^2) =
    ∑ i ∈ s, ∑ j ∈ s, if code i=code j then c i*c j+d i*d j else 0 := by
  have one (a : α → ℝ) :
      average n (fun y => (∑ i ∈ s, a i*character n y (code i))^2) =
        ∑ i ∈ s, ∑ j ∈ s, if code i=code j then a i*a j else 0 := by
    simp_rw [sq, sum_mul_sum, mul_mul_mul_comm (a _) _ (a _) _]
    exact marginal_kernel n s code (fun i j => a i*a j)
  rw [average_add,one,one,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro j _
  split <;> simp_all

/-- Common mass definition of TV. No black-box independence or TV axiom. -/
noncomputable def tv {α : Type*} [Fintype α] (p q : α → ℝ) := (∑ i, |p i-q i|)/2

theorem pair_tv {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (p1 : ∑ i, p i=1) (q1 : ∑ i, q i=1) :
    tv (fun ij : α × α => p ij.1*p ij.2) (fun ij => q ij.1*q ij.2) ≤ 2*tv p q := by
  unfold tv
  rw [Fintype.sum_prod_type]
  have point (i j : α) :
      |p i*p j-q i*q j| ≤ p i*|p j-q j|+|p i-q i| * q j := by
    rw [show p i*p j-q i*q j=p i*(p j-q j)+(p i-q i)*q j by ring]
    simpa only [abs_mul,abs_of_nonneg (hp i),abs_of_nonneg (hq j)] using
      (abs_add_le (p i*(p j-q j)) ((p i-q i)*q j))
  have h := sum_le_sum (s := (univ : Finset α))
    (fun i _ => sum_le_sum (s := (univ : Finset α)) (fun j _ => point i j))
  simp only [sum_add_distrib,← mul_sum,q1,mul_one,← sum_mul,p1,one_mul] at h
  linarith

theorem event_le_tv {α : Type*} [Fintype α] [DecidableEq α] (p q : α → ℝ)
    (same : ∑ i, p i = ∑ i, q i) (E : Finset α) :
    |∑ i ∈ E, p i - ∑ i ∈ E, q i| ≤ tv p q := by
  let d := fun i => p i - q i
  have zero : ∑ i, d i = 0 := by simp [d, sum_sub_distrib, same]
  have parts := sum_add_sum_compl E d
  have comp : ∑ i ∈ Eᶜ, d i = -(∑ i ∈ E, d i) := by linarith
  have h₁ := Finset.abs_sum_le_sum_abs d E
  have h₂ := Finset.abs_sum_le_sum_abs d Eᶜ
  rw [comp, abs_neg] at h₂
  rw [← sum_sub_distrib]; change |∑ i ∈ E, d i| ≤ (∑ i, |d i|)/2
  have total := sum_add_sum_compl E (fun i => |d i|)
  linarith

/-- Pointwise viscous/shape reweighting followed by normalization.
Proof couples the accepted branch via its common probability mass. -/
theorem weighting_event {α : Type*} [Fintype α] (p w : α → ℝ) (c : ℝ)
    (hp : ∀ i, 0≤p i) (p1 : ∑ i, p i=1) (hc : 0<c)
    (hw : ∀ i, c≤w i ∧ w i≤1) (E : Finset α) :
    |∑ i ∈ E, p i*w i / (∑ j, p j*w j) - ∑ i ∈ E, p i| ≤ 1-c := by
  classical
  let z := ∑ i, p i*w i
  have zlo : c≤z := calc
    c = ∑ i, p i*c := by rw [← sum_mul,p1,one_mul]
    _ ≤ _ := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hw i).1 (hp i))
  have zp := hc.trans_le zlo
  have zhi : z≤1 := calc
    _ ≤ ∑ i, p i*1 := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hw i).2 (hp i))
    _ = _ := by simp [p1]
  let g := fun i => p i*w i/z
  have g₀ (i : α) : 0 ≤ g i := div_nonneg (mul_nonneg (hp i) ((hw i).1.trans' hc.le)) zp.le
  have g1 : ∑ i, g i=1 := by simp only [g,div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ zp.ne'
  have shared (i : α) : c*p i ≤ g i := by
    apply (le_div_iff₀ zp).2
    calc
      c*p i*z ≤ c*p i*1 := mul_le_mul_of_nonneg_left zhi (mul_nonneg hc.le (hp i))
      _ ≤ _ := by rw [mul_one,mul_comm c]; exact mul_le_mul_of_nonneg_left (hw i).1 (hp i)
  have lower (s : Finset α) : (∑ i ∈ s, p i) - (∑ i ∈ s, g i) ≤ 1-c := by
    have h := sum_le_sum (s := s) (fun i _ => shared i)
    rw [← mul_sum] at h
    have psub : ∑ i ∈ s, p i ≤ 1 := p1 ▸ sum_le_univ_sum_of_nonneg (fun i => hp i)
    nlinarith [mul_nonneg (sub_nonneg.mpr (zlo.trans zhi)) (sub_nonneg.mpr psub)]
  change |(∑ i ∈ E, g i)-(∑ i ∈ E, p i)| ≤ 1-c
  apply abs_le.mpr
  constructor
  · linarith [lower E]
  · have h₁ := sum_add_sum_compl E g
    have h₂ := sum_add_sum_compl E p
    linarith [lower Eᶜ]

end
end DraftFlow.Spectrum
