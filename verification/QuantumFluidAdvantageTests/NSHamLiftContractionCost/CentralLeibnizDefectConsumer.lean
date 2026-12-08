import QuantumFluidAdvantage.NSHamLiftContractionCost.CentralLeibnizDefect

/-!
# Consumer for the four-point periodic stencil obstruction
-/

set_option autoImplicit false

namespace QuantumFluidAdvantageTests.NSHamLiftContractionCost

open NSHamLiftCentralLeibniz

/-- The periodic central stencil disagrees with the product-rule expression at the witness. -/
theorem central_difference_violates_product_rule :
    centralDifference (square witness) ≠ productRuleCandidate witness := by
  intro equality
  have h := congrArg V4.x0 central_difference_leibniz_defect_witness
  have h0 := congrArg V4.x0 equality
  change (centralDifference (square witness)).x0 - (productRuleCandidate witness).x0 = -24 at h
  rw [h0, Rat.sub_self] at h
  exact (by decide : (0 : Rat) ≠ -24) h

end QuantumFluidAdvantageTests.NSHamLiftContractionCost
