module

public import Qatlib.Foundations.FiniteCertCore.EnergyBounds.IntegerEnergyBounds
import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

/-!

Round 3 arithmetic certificates for the research draft.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumFluidAdvantage.MhdVectorQuantumPreconditioning

/-- An adjoint right hand side in the range of the transverse curl has a step-uniform
mass response bounded by the dual norm divided by twice the square root of the step. -/
theorem transverse_response (u j v s : Int) (hj : 0 ≤ j) (hv : 0 ≤ v)
    (henergy : u ^ 2 + (s * j) ^ 2 ≤ v * j) :
    2 * s * u ≤ v := by
  by_cases hj0 : j = 0
  · have h : u = 0 := by
      simp [hj0, Int.pow_succ] at henergy
      by_cases hu : 0 < u
      · have hp := Int.mul_pos hu hu
        omega
      · by_cases hn : u < 0
        · have hp := Int.mul_pos_of_neg_of_neg hn hn
          omega
        · omega
    simpa [h] using hv
  · have hjpos : 0 < j := by omega
    have hs : 0 ≤ (u - s * j) * (u - s * j) := by
      rw [← Int.natAbs_mul_self']
      exact Int.natCast_nonneg _
    have hid : v * j - 2 * s * u * j =
        (v * j - (u ^ 2 + (s * j)^2)) + (u - s * j)*(u - s * j) := by grind
    have hcross : 2 * s * u * j ≤ v * j := by omega
    exact Int.le_of_mul_le_mul_right hcross hjpos

export Qatlib.Foundations.FiniteCertCore.EnergyBounds (high_spectral_mass)

/-- Normalizing an additive local inverse to unit top eigenvalue forces a spectral
small direction whenever the coarse term misses a low-energy physical direction. -/
theorem local_inverse_obstruction (q d k m ℓ : Int)
    (hd : 0 < d) (hℓ : 0 ≤ ℓ) (hk : k * d ≤ q)
    (hlocal : q ≤ ℓ) (henergy : 1 ≤ m * d) :
    k ≤ ℓ * m := by
  apply Int.le_of_mul_le_mul_right _ hd
  calc
    k * d ≤ q := hk
    _ ≤ ℓ := hlocal
    _ = ℓ * 1 := (Int.mul_one ℓ).symm
    _ ≤ ℓ * (m * d) := Int.mul_le_mul_of_nonneg_left henergy hℓ
    _ = (ℓ * m) * d := (Int.mul_assoc ℓ m d).symm

end QuantumFluidAdvantage.MhdVectorQuantumPreconditioning
