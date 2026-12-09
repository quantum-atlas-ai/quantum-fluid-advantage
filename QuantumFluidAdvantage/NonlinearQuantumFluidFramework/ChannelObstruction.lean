import QuantumFluidAdvantage.NonlinearQuantumFluidFramework.GramWitness
import Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel
import Qatlib.Concepts.MixedFidelity.FidelityMetric.MixedFidelity

/-!

# Deterministic single-copy channel obstruction

This module connects the finite Gram witness to the trace-distance contraction
theorem for finite-dimensional quantum channels.  It proves that no channel in
the public `QuantumChannel` interface can send the two fixed input pure states
to the two fixed orthogonal output pure states.

This is deliberately a deterministic, one-copy statement.  It does not exclude
tensor-power inputs, postselection, mixed outputs, or channels with different
interface contracts.
-/

set_option autoImplicit false

namespace QuantumFluidAdvantage.NonlinearQuantumFluidFramework

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MixedFidelity.FidelityMetric

/-- The public pure-state inner product gives the exact overlap of the input pair. -/
lemma inner_witnessA_witnessB :
    Inner witnessA witnessB = 24 / 25 := by
  have h : Inner witnessA witnessB = gram witnessA witnessB := by
    rw [inner_apply, Fin.sum_univ_two]
    unfold gram
    rfl
  rw [h, gram_witnessA_witnessB]

/-- The public pure-state inner product vanishes on the target pair. -/
lemma inner_witnessA'_witnessB' :
    Inner witnessA' witnessB' = 0 := by
  have h : Inner witnessA' witnessB' = gram witnessA' witnessB' := by
    rw [inner_apply, Fin.sum_univ_two]
    unfold gram
    rfl
  rw [h, gram_witnessA'_witnessB']

/-- The first input is normalized in the public pure-state interface. -/
lemma witnessA_normalized : Normalized witnessA := by
  unfold Normalized witnessA
  norm_num [RCLike.norm_ofReal, Complex.norm_mul, Complex.norm_div, Fin.sum_univ_two]

/-- The second input is normalized in the public pure-state interface. -/
lemma witnessB_normalized : Normalized witnessB := by
  unfold Normalized witnessB
  norm_num [RCLike.norm_ofReal, Complex.norm_mul, Complex.norm_div, Fin.sum_univ_two]

/-- The first target is normalized in the public pure-state interface. -/
lemma witnessA'_normalized : Normalized witnessA' := by
  unfold Normalized witnessA'
  norm_num [RCLike.norm_ofReal, Complex.norm_mul, Complex.norm_div,
    Complex.norm_I, Fin.sum_univ_two]

/-- The second target is normalized in the public pure-state interface. -/
lemma witnessB'_normalized : Normalized witnessB' := by
  unfold Normalized witnessB'
  norm_num [RCLike.norm_ofReal, Complex.norm_mul, Complex.norm_div,
    Complex.norm_I, Fin.sum_univ_two]

/-- No deterministic one-copy quantum channel realizes the Kerr witness map. -/
theorem no_deterministic_quantum_channel_witness_map
    (channel : QuantumChannel 2 2)
    (hchannelA : channel.map (outerProduct witnessA) = outerProduct witnessA')
    (hchannelB : channel.map (outerProduct witnessB) = outerProduct witnessB') :
    False := by
  have hwitnessA : Normalized witnessA := witnessA_normalized
  have hwitnessB : Normalized witnessB := witnessB_normalized
  have hwitnessA' : Normalized witnessA' := witnessA'_normalized
  have hwitnessB' : Normalized witnessB' := witnessB'_normalized
  have hdensityA : IsDensityOperator (outerProduct witnessA) :=
    isDensityOperator_outerProduct hwitnessA
  have hdensityB : IsDensityOperator (outerProduct witnessB) :=
    isDensityOperator_outerProduct hwitnessB
  have hdensityA' : IsDensityOperator (outerProduct witnessA') :=
    isDensityOperator_outerProduct hwitnessA'
  have hdensityB' : IsDensityOperator (outerProduct witnessB') :=
    isDensityOperator_outerProduct hwitnessB'

  have hinput : traceDistance (outerProduct witnessA) (outerProduct witnessB)
      ≤ Real.sqrt (1 - (24 / 25) ^ 2) := by
    unfold traceDistance
    have hbound := pure_trace_distance_le_re_inner witnessA witnessB
      hwitnessA hwitnessB
    rw [inner_witnessA_witnessB] at hbound
    simpa using hbound

  have hfidelity : Froot (outerProduct witnessA') (outerProduct witnessB')
      = 0 := by
    have hg := g1 2 (outerProduct witnessA') (outerProduct witnessB')
      hdensityA' hdensityB'
    have hpure := hg.2.2.2.2.1 witnessA' witnessB' hwitnessA' hwitnessB'
    rw [hpure, inner_witnessA'_witnessB']
    norm_num

  have houtput : 1 ≤ traceDistance (outerProduct witnessA')
      (outerProduct witnessB') := by
    have hlower := one_sub_froot_le_traceDistance hdensityA' hdensityB'
    rw [hfidelity] at hlower
    simpa using hlower

  have hcontract := traceDistance_channel_le channel hdensityA hdensityB
  rw [hchannelA, hchannelB] at hcontract
  have hsqrt : Real.sqrt (1 - (24 / 25 : ℝ) ^ 2) < 1 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  linarith

end QuantumFluidAdvantage.NonlinearQuantumFluidFramework
