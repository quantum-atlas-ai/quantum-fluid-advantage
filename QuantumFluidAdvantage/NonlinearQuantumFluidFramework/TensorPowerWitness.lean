import QuantumFluidAdvantage.NonlinearQuantumFluidFramework.GramWitness
import Mathlib.Tactic.NormNum

/-!

# A finite two-copy overlap witness

This module fixes the two-fold tensor amplitudes in the lexicographic basis
`(0,0),(0,1),(1,0),(1,1)` and proves that their Gram overlap is the square of
the one-copy overlap `24/25`.

This is only a finite tensor-amplitude calculation. It does not formalize a
general tensor-power construction, a CPTP channel, trace-distance monotonicity,
or the approximate-output acceptance bound.
-/

set_option autoImplicit false

namespace QuantumFluidAdvantage.NonlinearQuantumFluidFramework

/-- The finite Gram entry on `Fin 4 → ℂ`, conjugate-linear in the first vector. -/
def gram4 (x y : Fin 4 → ℂ) : ℂ :=
  (starRingEnd ℂ (x 0)) * y 0 + (starRingEnd ℂ (x 1)) * y 1 +
    (starRingEnd ℂ (x 2)) * y 2 + (starRingEnd ℂ (x 3)) * y 3

/-- The two-fold amplitude `a ⊗ a` in lexicographic index order. -/
noncomputable def tensorPowerWitnessA : Fin 4 → ℂ :=
  ![witnessA 0 * witnessA 0, witnessA 0 * witnessA 1,
    witnessA 1 * witnessA 0, witnessA 1 * witnessA 1]

/-- The two-fold amplitude `b ⊗ b` in the same lexicographic order. -/
noncomputable def tensorPowerWitnessB : Fin 4 → ℂ :=
  ![witnessB 0 * witnessB 0, witnessB 0 * witnessB 1,
    witnessB 1 * witnessB 0, witnessB 1 * witnessB 1]

/-- The two-copy amplitude of the first input is normalized. -/
lemma gram4_self_tensorPowerWitnessA :
    gram4 tensorPowerWitnessA tensorPowerWitnessA = 1 := by
  unfold gram4 tensorPowerWitnessA witnessA
  norm_num [Complex.conj_ofReal, Complex.conj_ofNat, map_mul, map_div]

/-- The two-copy amplitude of the second input is normalized. -/
lemma gram4_self_tensorPowerWitnessB :
    gram4 tensorPowerWitnessB tensorPowerWitnessB = 1 := by
  unfold gram4 tensorPowerWitnessB witnessB
  norm_num [Complex.conj_ofReal, Complex.conj_ofNat, map_mul, map_div]

/-- The two-copy input overlap is exactly `(24/25)^2=576/625`. -/
theorem gram4_tensorPowerWitnessA_tensorPowerWitnessB :
    gram4 tensorPowerWitnessA tensorPowerWitnessB = (24 / 25) ^ 2 := by
  unfold gram4 tensorPowerWitnessA tensorPowerWitnessB witnessA witnessB
  norm_num [Complex.conj_ofReal, Complex.conj_ofNat, map_mul, map_div]

end QuantumFluidAdvantage.NonlinearQuantumFluidFramework
