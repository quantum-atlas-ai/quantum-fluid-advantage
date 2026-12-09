module

public import Init.Grind

/-!

# Integer contraction certificates for the D2Q9 parity band
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumFluidAdvantage.ELBM.Round3

/-- The parity update sends a bounded linear input and two quadratic corrections
into half the radius, with all inequalities cleared of denominators. -/
theorem densityHalf (x a b u : Int)
    (hx₁ : -u ≤ x) (hx₂ : x ≤ u)
    (ha₁ : -u ≤ 12 * a) (ha₂ : 12 * a ≤ u)
    (hb₁ : -u ≤ 12 * b) (hb₂ : 12 * b ≤ u) :
    -3 * u ≤ 2 * (x - 3 * a + 3 * b) ∧
    2 * (x - 3 * a + 3 * b) ≤ 3 * u := by
  omega

/-- The population numerator lies within half the radius after division
by the positive density. All variables use a common positive scale. -/
theorem movingHalf (u n correction : Int)
    (hn₁ : -8 * u ≤ 18 * n) (hn₂ : 18 * n ≤ 8 * u)
    (hc₁ : -u ≤ 36 * correction) (hc₂ : 36 * correction ≤ u) :
    -17 * u ≤ 36 * (n + correction) ∧ 36 * (n + correction) ≤ 17 * u := by
  omega

/-- The density denominator is large enough for the cleared numerator estimate. -/
theorem movingDenominator (scale x : Int)
    (hscale : 36 ≤ scale) (h : 36 * x ≥ -scale) :
    17 * scale ≤ 18 * (scale + x) := by
  omega

end QuantumFluidAdvantage.ELBM.Round3
