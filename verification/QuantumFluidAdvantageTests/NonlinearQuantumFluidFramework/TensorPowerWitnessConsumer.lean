import QuantumFluidAdvantage.NonlinearQuantumFluidFramework.TensorPowerWitness

/-!

# Scoped consumer for the finite two-copy overlap witness

This file consumes only the normalization and overlap exported by
`TensorPowerWitness`. It makes no channel or trace-distance claim.
-/

set_option autoImplicit false

namespace QuantumFluidAdvantageTests.NonlinearQuantumFluidFramework

open QuantumFluidAdvantage.NonlinearQuantumFluidFramework

/-- The two-copy certificates export both unit norms and the squared overlap. -/
theorem tensor_power_witness_interface :
    gram4 tensorPowerWitnessA tensorPowerWitnessA = 1 ∧
    gram4 tensorPowerWitnessB tensorPowerWitnessB = 1 ∧
    gram4 tensorPowerWitnessA tensorPowerWitnessB = (24 / 25) ^ 2 :=
  ⟨gram4_self_tensorPowerWitnessA, gram4_self_tensorPowerWitnessB,
    gram4_tensorPowerWitnessA_tensorPowerWitnessB⟩

end QuantumFluidAdvantageTests.NonlinearQuantumFluidFramework
