module

public import Init.Grind

/-!

# Streamed density-band bounds in exact common-denominator coordinates
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumFluidAdvantage.ELBM

/-- In common integer scaling the even mass is `e`, the odd mass is `o`, and
`u,v` are their respective outgoing moving masses. The two new masses are
`e - u + v` and `o - v + u`. The theorem includes both parity boxes and strict positivity. -/
theorem streamedRatioBounds (e o u v : Int)
    (he : 0 < e) (ho : 0 < o) (hu : e ≤ 3 * u) (hu' : 3 * u ≤ 2 * e)
    (hv : o ≤ 3 * v) (hv' : 3 * v ≤ 2 * o) :
    0 < e - u + v ∧ 0 < o - v + u ∧
      e - u + v ≤ 2 * (o - v + u) ∧ o - v + u ≤ 2 * (e - u + v) := by
  omega

/-- A moving mass of at least one third on the opposite parity and an incoming
density ratio of at least one half keep the next moving fraction at least one fifth.
Both rational comparisons have been cleared by positive common denominators. -/
theorem streamedFractionFloor (e o u v : Int)
    (h : e ≤ 2 * o) (hu : e ≤ 3 * u) (hv : o ≤ 3 * v) :
    e - u + v ≤ 5 * v := by
  omega

/-- A threshold `a/A` above two thirds leaves a strictly positive safety gap under
the density-band midpoint cap. The hypotheses express `o ≤ 2e` and moving fractions
at most `(a/A+1/3)/2`, without rounding or division. -/
theorem streamedFractionCap (e o u v a A : Int)
    (he : 0 < e) (ha : 2 * A < 3 * a) (ha' : a < A) (hA : 0 < A)
    (hr : o ≤ 2 * e)
    (hu : 6 * A * u ≤ (3 * a + A) * e) (hv : 6 * A * v ≤ (3 * a + A) * o) :
    A * v < a * (e - u + v) := by
  have ha₀ : 0 ≤ a := by omega
  have hC : 0 ≤ 3 * a + A := by omega
  have h₁ := Int.mul_le_mul_of_nonneg_left hu ha₀
  have h₂a := Int.mul_le_mul_of_nonneg_left hr hC
  have h₂ : 6 * A * v ≤ 2 * (3 * a + A) * e := by grind
  have h₃ := Int.mul_le_mul_of_nonneg_left h₂ (show 0 ≤ A - a by omega)
  have h₄ := Int.mul_pos (show 0 < 3 * a - 2 * A by omega) (show 0 < a + A by omega)
  have h₅ := Int.mul_pos h₄ he
  have h₆ : 6 * A * (A * v) < 6 * A * (a * (e - u + v)) := by grind
  by_cases h : A * v < a * (e - u + v)
  · exact h
  · have h₇ := Int.mul_le_mul_of_nonneg_left (show a * (e - u + v) ≤ A * v by omega)
      (show 0 ≤ 6 * A by omega)
    omega

end QuantumFluidAdvantage.ELBM
