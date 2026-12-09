module

public import Init.Data.List.Int.Sum
public import Qatlib.Concepts.DiscreteCalc.CommutingDiff.DiscreteVectorCalculus

/-!

# Integer curl compatibility and calibrated packet readout
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumFluidAdvantage.MhdVectorQuantumPreconditioning

export Qatlib.Concepts.DiscreteCalc.CommutingDiff (diff curl div div_curl)

/-- When the fixed probe is calibrated to the same gain on every packet,
    the aggregate gain is exactly the common gain times the Hamming weight. -/
theorem calibrated_bit_sum (gain : Int) (bits : List Bool) :
    (bits.map (fun b => if b then gain else 0)).sum =
    gain * (bits.map (fun b => if b then (1 : Int) else 0)).sum := by
  induction bits with
  | nil => simp
  | cons head tail ih =>
    cases head <;> simp [Int.mul_add, ih]

end QuantumFluidAdvantage.MhdVectorQuantumPreconditioning
