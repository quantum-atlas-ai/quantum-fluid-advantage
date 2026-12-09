module
public import DraftFlow.Scalar
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace DraftFlow.Shear
@[expose] public section
open Finset

/-- The right ghost is the negative of the last physical velocity. -/
noncomputable def sweep (left x : ℝ) : List ℝ → List ℝ
  | [] => [(left+3*x)/6]
  | y :: ys => (left+4*x+y)/6 :: sweep x y ys

def lastCell (x : ℝ) : List ℝ → ℝ
  | [] => x
  | y :: ys => lastCell y ys

noncomputable def step : List ℝ → List ℝ
  | [] => []
  | x :: xs => sweep (-x) x xs

noncomputable def wall : List ℝ → ℝ
  | [] => 0
  | x :: xs => (x+lastCell x xs)/3

private theorem sweep_sum (left x : ℝ) (xs : List ℝ) :
    6*(sweep left x xs).sum = 6*(x+xs.sum)+left-x-2*lastCell x xs := by
  induction xs generalizing left x with
  | nil => simp [sweep, lastCell]; ring
  | cons y ys ih =>
    simp only [sweep, List.sum_cons, lastCell]
    linarith [ih x y]

theorem single_step (u : List ℝ) : u.sum - (step u).sum = wall u := by
  cases u with
  | nil => simp [step, wall]
  | cons x xs =>
    simp only [List.sum_cons, step, wall]
    linarith [sweep_sum (-x) x xs]

noncomputable def evolve (u : List ℝ) : ℕ → List ℝ
  | 0 => u
  | t+1 => step (evolve u t)

theorem cumulative_impulse (u : List ℝ) (t : ℕ) :
    ∑ j ∈ range t, wall (evolve u j) = u.sum - (evolve u t).sum := by
  induction t with
  | zero => simp [evolve]
  | succ t ih => rw [sum_range_succ, ih, ← single_step]; simp only [evolve]; ring

/-- Exact summation by parts: the relevant norm of a kernel is its endpoint plus
its discrete variation, not its mass times the grid size. -/
theorem discrepancy (g w : ℕ → ℝ) (H : ℕ)
    (hp : ∀ k, |∑ i ∈ range k, g i| ≤ 1) :
    |∑ i ∈ range H, w i * g i| ≤
      |w (H-1)| + ∑ i ∈ range (H-1), |w (i+1)-w i| := by
  have id := Finset.sum_range_by_parts w g H
  simp only [smul_eq_mul] at id
  rw [id]
  calc
    _ ≤ |w (H-1) * ∑ i ∈ range H, g i| +
        |∑ i ∈ range (H-1), (w (i+1)-w i) * ∑ j ∈ range (i+1), g j| := abs_sub _ _
    _ ≤ _ := by
      apply add_le_add
      · rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (hp H) (abs_nonneg (w (H-1)))
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_left (hp (i+1)) (abs_nonneg (w (i+1)-w i))

theorem comb_prefix {G : Type*} [Monoid G] [DecidableEq G] (a : G)
    (hr : 0 < orderOf a) (k : ℕ) :
    |∑ j ∈ range k, (((if a^j=1 then 1 else 0 : ℕ):ℝ) - 1/(orderOf a:ℝ))| ≤ 1 := by
  rw [sum_sub_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul, ← Nat.cast_sum]
  change |(DraftFlow.hits a k:ℝ) - k*(1/(orderOf a:ℝ))| ≤ 1
  cases k with
  | zero => simp [DraftFlow.hits]
  | succ k =>
    have h := DraftFlow.hits_accuracy a k hr
    have p : (0:ℝ) < k+1 := by positivity
    have e : (DraftFlow.hits a (k+1):ℝ) - (k+1)*(1/(orderOf a:ℝ)) =
        ((DraftFlow.hits a (k+1):ℝ)/(k+1)-1/(orderOf a:ℝ))*(k+1) := by
      field_simp
    push_cast
    rw [e,abs_mul,abs_of_pos p]
    exact (lt_div_iff₀ p).mp h |>.le

/-- From the kernel discrepancy and the extensive single-mode response to the
actual reciprocal-rounding decoder at the stated fixed impulse tolerance. -/
theorem impulse_recovers {A H F I v : ℝ} {r m : ℕ}
    (ha : 0<A) (hr : 0<r) (hm : r≤m) (hh : 65536*(m:ℝ)^2 ≤ H)
    (hf : A*H/4<F) (kernel : |I-F/(r:ℝ)| ≤ 67*A)
    (readout : |v-I| ≤ A/100) : DraftFlow.decode (v/F) = r := by
  have mp : (0:ℝ)<m := by exact_mod_cast (hr.trans_le hm)
  have hp : 0<H := lt_of_lt_of_le (by positivity) hh
  have fp : 0<F := lt_trans (by positivity) hf
  apply DraftFlow.decode_close hr hm
  have e := (abs_sub_le v I (F/(r:ℝ))).trans (add_le_add readout kernel)
  have id : v/F - 1/(r:ℝ) = (v-F/(r:ℝ))/F := by field_simp
  rw [id, abs_div, abs_of_pos fp, div_lt_div_iff₀ fp (by positivity)]
  have hh' := mul_le_mul_of_nonneg_left hh ha.le
  nlinarith [mul_le_mul_of_nonneg_right e (show 0≤4*(m:ℝ)^2 by positivity)]

end
end DraftFlow.Shear
