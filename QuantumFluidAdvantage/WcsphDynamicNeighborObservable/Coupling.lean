module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The sharp variance of the finite layer coupling

-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

@[expose] public section

namespace QuantumFluidAdvantage.WcsphDynamicNeighborObservable.Coupling

noncomputable def uVal : Fin 4 → ℝ := ![-5/14, -3/8, 5/14, 3/8]
noncomputable def vVal : Fin 3 → ℝ := ![-5/14, -3/8, 0]
noncomputable def uMass : Fin 4 → ℝ := ![1/3, 1/3, 1/6, 1/6]
noncomputable def vMass : Fin 3 → ℝ := ![1/3, 1/3, 1/3]

abbrev PairMass := Fin 4 → Fin 3 → ℝ

structure ValidPairMass (p : PairMass) : Prop where
  nonneg : ∀ i j, 0 ≤ p i j
  row : ∀ i, (∑ j : Fin 3, p i j) = uMass i
  col : ∀ j, (∑ i : Fin 4, p i j) = vMass j

noncomputable def diffMean (p : PairMass) : ℝ :=
  ∑ i, ∑ j, p i j * (uVal i - vVal j)

noncomputable def diffVar (p : PairMass) : ℝ :=
  ∑ i, ∑ j, p i j * (uVal i - vVal j - diffMean p)^2

/-- The joint law has total mass one by its first marginal. -/
theorem totalMass {p : PairMass} (hp : ValidPairMass p) :
    (∑ i, ∑ j, p i j) = 1 := by
  simp_rw [hp.row]
  norm_num [Fin.sum_univ_succ, uMass]

/-- The mean of the signed layer difference is independent of the joint law. -/
theorem diff_mean {p : PairMass} (hp : ValidPairMass p) :
    diffMean p = 41/336 := by
  have hrow : (∑ i : Fin 4, ∑ j : Fin 3, p i j * uVal i) = -41/336 := by
    simp_rw [← Finset.sum_mul, hp.row]
    norm_num [Fin.sum_univ_succ, uMass, uVal]
  have hcol : (∑ i : Fin 4, ∑ j : Fin 3, p i j * vVal j) = -41/168 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hp.col]
    norm_num [Fin.sum_univ_succ, vMass, vVal]
  unfold diffMean
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hrow, hcol]
  norm_num

/-- If the second layer is nonpositive, a positive first-layer value cannot shrink. -/
theorem posPartSq_le (u v : ℝ) (hv : v ≤ 0) : (max u 0)^2 ≤ (u-v)^2 := by
  rcases le_total u 0 with hu | hu
  · simpa [max_eq_right hu] using sq_nonneg (u-v)
  · rw [max_eq_left hu]
    nlinarith [mul_nonneg (neg_nonneg.mpr hv) hu, sq_nonneg v]

/-- Variance is the uncentered second moment minus the square of the mean. -/
theorem diff_var_expand {p : PairMass} (hp : ValidPairMass p) :
    diffVar p = (∑ i : Fin 4, ∑ j : Fin 3, p i j * (uVal i - vVal j)^2) -
      (diffMean p)^2 := by
  unfold diffVar
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 3,
      (p i j * (uVal i - vVal j)^2 -
        (p i j * (uVal i - vVal j)) * (2 * diffMean p) +
        p i j * (diffMean p)^2) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [totalMass hp]
      change _ - diffMean p * (2 * diffMean p) + 1 * (diffMean p)^2 = _
      ring

/-- Every real coupling of the two layer marginals obeys the sharp variance bound. -/
theorem diff_variance_lower {p : PairMass} (hp : ValidPairMass p) :
    (3365/112896 : ℝ) ≤ diffVar p := by
  have hMoment :
      (∑ i : Fin 4, ∑ j : Fin 3, p i j * (max (uVal i) 0)^2) ≤
        ∑ i : Fin 4, ∑ j : Fin 3, p i j * (uVal i - vVal j)^2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hp.nonneg i j)
    apply posPartSq_le
    fin_cases j <;> norm_num [vVal]
  have hExact :
      (∑ i : Fin 4, ∑ j : Fin 3, p i j * (max (uVal i) 0)^2) =
        ((5/14 : ℝ)^2 + (3/8)^2) / 6 := by
    simp_rw [← Finset.sum_mul, hp.row]
    norm_num [Fin.sum_univ_succ, uMass, uVal, max_def]
  rw [diff_var_expand hp, diff_mean hp]
  rw [hExact] at hMoment
  linarith

noncomputable def roleCoupling : PairMass :=
  ![![1/3, 0, 0], ![0, 1/3, 0], ![0, 0, 1/6], ![0, 0, 1/6]]

/-- Matching equal material roles is a legal real coupling. -/
theorem role_valid : ValidPairMass roleCoupling := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [roleCoupling]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ, roleCoupling, uMass]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ, roleCoupling, vMass]

/-- The material-role coupling attains the all-couplings lower bound. -/
theorem diff_variance_attained :
    ∃ p : PairMass, ValidPairMass p ∧ diffVar p = 3365/112896 := by
  refine ⟨roleCoupling, role_valid, ?_⟩
  unfold diffVar
  rw [diff_mean role_valid]
  norm_num [Fin.sum_univ_succ, roleCoupling, uVal, vVal]

/-- The sharp result combines a universal comparison and an actual attaining law. -/
theorem sharp_layer_difference :
    (∀ p : PairMass, ValidPairMass p →
      diffMean p = (41/336 : ℝ) ∧ (3365/112896 : ℝ) ≤ diffVar p) ∧
    ∃ p : PairMass, ValidPairMass p ∧ diffVar p = (3365/112896 : ℝ) := by
  exact ⟨fun _ hp => ⟨diff_mean hp, diff_variance_lower hp⟩, diff_variance_attained⟩

end QuantumFluidAdvantage.WcsphDynamicNeighborObservable.Coupling
