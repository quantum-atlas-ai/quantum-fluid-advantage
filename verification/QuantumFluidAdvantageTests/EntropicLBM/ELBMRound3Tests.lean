module

public import Init.Grind
public import QuantumFluidAdvantage.EntropicLBM.ELBMRound3

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open QuantumFluidAdvantage.ELBM.Round3

/-- Combine the numerator and denominator estimates on a common integer scale.
The sign of `x` is arbitrary, so this checks both parities. -/
private theorem scaledContraction (scale x u n correction : Int)
    (hs : 36 ≤ scale) (hx : -scale ≤ 36 * x)
    (hu : 0 ≤ u) (hn₁ : -8 * u ≤ 18 * n) (hn₂ : 18 * n ≤ 8 * u)
    (hc₁ : -u ≤ 36 * correction) (hc₂ : 36 * correction ≤ u) :
    0 < scale + x ∧
      -u * (scale + x) ≤ 2 * (n + correction) * scale ∧
      2 * (n + correction) * scale ≤ u * (scale + x) := by
  obtain ⟨hl, hr⟩ := movingHalf u n correction hn₁ hn₂ hc₁ hc₂
  have hd := movingDenominator scale x hs hx
  have hs' : 0 ≤ scale := by omega
  have hleft := Int.mul_le_mul_of_nonneg_right hl hs'
  have hright := Int.mul_le_mul_of_nonneg_right hr hs'
  have hroom := Int.mul_le_mul_of_nonneg_right hd hu
  refine ⟨by omega, ?_, ?_⟩ <;> grind

-- The scaled corrections attain the bounds on opposite sides of the parity band.
example : 2 * ((12 : Int) - 3 * (-1) + 3 * 1) ≤ 3 * 12 :=
  (densityHalf 12 (-1) 1 12 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).2

#print axioms densityHalf
#print axioms movingHalf
#print axioms movingDenominator
#print axioms scaledContraction
