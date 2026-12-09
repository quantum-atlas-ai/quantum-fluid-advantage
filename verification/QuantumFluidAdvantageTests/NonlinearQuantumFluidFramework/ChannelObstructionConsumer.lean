import QuantumFluidAdvantage.NonlinearQuantumFluidFramework.ChannelObstruction

/-!

# Scoped consumer for the deterministic channel obstruction

This consumer restates the compiled finite no-go as the nonexistence of a
public `QuantumChannel 2 2` realizing the two fixed pure-state maps. It adds no
tensor-power, postselection, mixed-output, or Stinespring claim.
-/

set_option autoImplicit false

namespace QuantumFluidAdvantageTests.NonlinearQuantumFluidFramework

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open QuantumFluidAdvantage.NonlinearQuantumFluidFramework

/-- No deterministic one-copy public quantum channel realizes the witness map. -/
theorem no_deterministic_quantum_channel_witness_map_consumer :
    ¬ ∃ channel : QuantumChannel 2 2,
        channel.map (outerProduct witnessA) = outerProduct witnessA' ∧
        channel.map (outerProduct witnessB) = outerProduct witnessB' := by
  rintro ⟨channel, hchannelA, hchannelB⟩
  exact no_deterministic_quantum_channel_witness_map channel hchannelA hchannelB

end QuantumFluidAdvantageTests.NonlinearQuantumFluidFramework
