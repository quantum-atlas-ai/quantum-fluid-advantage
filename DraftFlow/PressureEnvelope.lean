module
public import DraftFlow.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace DraftFlow.Acoustics
@[expose] public section
open Finset

/-- The two finite Cauchy–Schwarz steps behind S10's interpolation.
The conclusion uses the same second/fourth-moment ratio as the SI. -/
theorem first_moment_bound {Ω : Type*} [Fintype Ω] (w x : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (fourth : (∑ i, w i*|x i|^4) ≤ 3*(∑ i, w i*|x i|^2)^2) :
    (∑ i, w i*|x i|^2) ≤ 3*(∑ i, w i*|x i|)^2 := by
  let moment (k : ℕ) : ℝ := ∑ i, w i*|x i|^k
  have nn (k : ℕ) : 0 ≤ moment k :=
    sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) _))
  have cs (a b c : ℕ) (hc : 2*c=a+b) :
      (moment c)^2 ≤ moment a*moment b := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset Ω)
    · intro i _
      exact mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) _)
    · intro i _
      exact mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) _)
    · intro i _
      rw [mul_pow, ← pow_mul, Nat.mul_comm c 2, hc, pow_add]
      exact le_of_eq (by ring)
  have h24 := cs 1 3 2 (by decide)
  have h34 := cs 2 4 3 (by decide)
  have h4 : moment 4 ≤ 3*(moment 2)^2 := fourth
  suffices h : moment 2 ≤ 3*(moment 1)^2 by simpa [moment] using h
  rcases (nn 2).eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  have h : (moment 2)^4 ≤ moment 2^3*(3*(moment 1)^2) := by
    calc
      _ = ((moment 2)^2)^2 := by ring
      _ ≤ (moment 1*moment 3)^2 := pow_le_pow_left₀ (sq_nonneg _) h24 2
      _ = (moment 1)^2*(moment 3)^2 := by ring
      _ ≤ (moment 1)^2*(moment 2*moment 4) :=
        mul_le_mul_of_nonneg_left h34 (sq_nonneg _)
      _ ≤ (moment 1)^2*(moment 2*(3*(moment 2)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (nn 2)) (sq_nonneg _)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  convert h using 1
  ring

/-- S10 lines 304–307 after certification of the row moments. The
joint bound `rowBound` follows by choosing the signs of the realized row sums. -/
theorem sharp_sparse_envelope {ι κ Ω : Type*} [Fintype Ω]
    (rows : Finset ι) (cols : ι → Finset κ) (K : ι → κ → ℝ)
    (w : Ω → ℝ) (X : ι → Ω → ℝ) (D : ℕ) (b : ℝ)
    (hw : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1)
    (degree : ∀ i ∈ rows, (cols i).card ≤ D)
    (rowBound : ∀ y, ∑ i ∈ rows, |X i y| ≤ b)
    (second : ∀ i ∈ rows, (∑ y, w y*|X i y|^2) = ∑ j ∈ cols i, (K i j)^2)
    (fourth : ∀ i ∈ rows, (∑ y, w y*|X i y|^4) ≤ 3*(∑ y, w y*|X i y|^2)^2) :
    ∑ i ∈ rows, ∑ j ∈ cols i, |K i j| ≤ Real.sqrt (3*D)*b := by
  let B : ℝ := Real.sqrt (3*D)
  let A (i : ι) : ℝ := ∑ y, w y*|X i y|
  have bound (i : ι) (hi : i ∈ rows) : (∑ j ∈ cols i, |K i j|) ≤ B*A i := by
    apply (sq_le_sq₀ (sum_nonneg (fun _ _ => abs_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg (fun y _ => mul_nonneg (hw y) (abs_nonneg _))))).mp
    have cauchy := sum_mul_sq_le_sq_mul_sq (cols i) (fun j => |K i j|) (fun _ => (1:ℝ))
    simp only [mul_one, sq_abs, one_pow, sum_const, nsmul_eq_mul] at cauchy
    have hD : ((cols i).card : ℝ) ≤ D := by exact_mod_cast degree i hi
    calc
      _ ≤ (∑ j ∈ cols i, (K i j)^2)*(cols i).card := cauchy
      _ = (∑ y, w y*|X i y|^2)*(cols i).card := by rw [second i hi]
      _ ≤ (∑ y, w y*|X i y|^2)*(D:ℝ) :=
        mul_le_mul_of_nonneg_left hD (sum_nonneg (fun y _ => mul_nonneg (hw y) (sq_nonneg _)))
      _ ≤ (3*(A i)^2)*(D:ℝ) :=
        mul_le_mul_of_nonneg_right (first_moment_bound w (X i) hw (fourth i hi)) (by positivity)
      _ = (B*A i)^2 := by
        rw [mul_pow, show B^2=3*(D:ℝ) from Real.sq_sqrt (by positivity)]
        ring
  have avg : ∑ i ∈ rows, A i ≤ b := calc
    _ = ∑ y, w y*(∑ i ∈ rows, |X i y|) := by simp_rw [A, mul_sum]; exact sum_comm
    _ ≤ ∑ y, w y*b := sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (rowBound y) (hw y))
    _ = b := by rw [← sum_mul, hw1, one_mul]
  calc
    _ ≤ ∑ i ∈ rows, B*A i := sum_le_sum bound
    _ = B*(∑ i ∈ rows, A i) := (mul_sum ..).symm
    _ ≤ B*b := mul_le_mul_of_nonneg_left avg (Real.sqrt_nonneg _)

end
end DraftFlow.Acoustics
