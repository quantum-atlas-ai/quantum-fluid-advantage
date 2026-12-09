import Qatlib.Concepts.EffectiveGauge.HopfAtlas.Gauge
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp

open Qatlib.Concepts.EffectiveGauge.HopfAtlas

/-!
# Exact structured spectral-phase reconstruction

This is the physical-coordinate triple-sum formula used by the spectral H1
artifact. These structural theorems do not prove its residual or H1 bound
and do not construct a reference frame from an arbitrary spin input.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion ContDiff
namespace QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge

def modeWeight {N : ℕ} (k : Fin (N+1)) : ℝ := if k.val=0 then 1 else 2

def spectralPhase (N : ℕ) (c : Fin (N+1) → ℝ) (x : SpatialPoint) : ℝ :=
  -(1/2 : ℝ) * ∑ y : Fin N, ∑ a : Fin (N+1), ∑ b : Fin (N+1),
    (((y.val+1 : ℕ) : ℝ)*modeWeight a*modeWeight b*c a*c y.succ*c b /
      (((a.val : ℝ)^2)+(((y.val+1 : ℕ) : ℝ)^2)+((b.val : ℝ)^2))) *
      Real.cos ((a.val : ℝ)*(x 0-Real.pi)) *
      Real.sin (((y.val+1 : ℕ) : ℝ)*(x 1-Real.pi)) *
      Real.cos ((b.val : ℝ)*(x 2-Real.pi))

theorem spectralPhase_zero (N : ℕ) (c : Fin (N+1) → ℝ) :
    spectralPhase N c 0=0 := by
  have hs (k : ℕ) : Real.sin (((k : ℝ)+1)*Real.pi)=0 := by
    simpa using Real.sin_nat_mul_pi (k+1)
  simp [spectralPhase, mul_neg, hs]

theorem cos_mode_lattice (n : ℤ) (x : SpatialPoint) (m : Fin 3 → ℤ) (j : Fin 3) :
    Real.cos ((n : ℝ)*((x+latticeShift m) j-Real.pi)) =
      Real.cos ((n : ℝ)*(x j-Real.pi)) := by
  have h : (n : ℝ)*((x+latticeShift m) j-Real.pi) =
      (n : ℝ)*(x j-Real.pi)+((n*m j : ℤ) : ℝ)*(2*Real.pi) := by
    simp [latticeShift, physicalPeriod]
    ring
  rw [h, Real.cos_add_int_mul_two_pi]

theorem sin_mode_lattice (n : ℤ) (x : SpatialPoint) (m : Fin 3 → ℤ) (j : Fin 3) :
    Real.sin ((n : ℝ)*((x+latticeShift m) j-Real.pi)) =
      Real.sin ((n : ℝ)*(x j-Real.pi)) := by
  have h : (n : ℝ)*((x+latticeShift m) j-Real.pi) =
      (n : ℝ)*(x j-Real.pi)+((n*m j : ℤ) : ℝ)*(2*Real.pi) := by
    simp [latticeShift, physicalPeriod]
    ring
  rw [h, Real.sin_add_int_mul_two_pi]

theorem spectralPhase_periodic (N : ℕ) (c : Fin (N+1) → ℝ) :
    IsPeriodicField (spectralPhase N c) := by
  intro x m
  have hc (k : ℕ) (j : Fin 3) : Real.cos ((k : ℝ)*((x+latticeShift m) j-Real.pi)) =
      Real.cos ((k : ℝ)*(x j-Real.pi)) := by
    simpa using cos_mode_lattice (k : ℤ) x m j
  have hs (k : ℕ) (j : Fin 3) : Real.sin ((k : ℝ)*((x+latticeShift m) j-Real.pi)) =
      Real.sin ((k : ℝ)*(x j-Real.pi)) := by
    simpa using sin_mode_lattice (k : ℤ) x m j
  simp only [spectralPhase, hc, hs]

theorem contDiff_spectralPhase (N : ℕ) (c : Fin (N+1) → ℝ) :
    ContDiff ℝ ∞ (spectralPhase N c) := by
  unfold spectralPhase
  fun_prop

def spectralLift (N : ℕ) (c : Fin (N+1) → ℝ) (r : QuaternionField) : QuaternionField :=
  fun x => phase (spectralPhase N c x)*r x

theorem spectralLift_hopf (N : ℕ) (c : Fin (N+1) → ℝ) (r : QuaternionField) (x : SpatialPoint) :
    hopf (spectralLift N c r x)=hopf (r x) := hopf_phase _ _

theorem spectralLift_norm (N : ℕ) (c : Fin (N+1) → ℝ) (r : QuaternionField) (x : SpatialPoint) :
    ‖spectralLift N c r x‖=‖r x‖ := by simp [spectralLift, norm_mul]

theorem spectralLift_zero (N : ℕ) (c : Fin (N+1) → ℝ) (r : QuaternionField) :
    spectralLift N c r 0=r 0 := by simp [spectralLift, spectralPhase_zero, phase]

theorem spectralLift_periodic (N : ℕ) (c : Fin (N+1) → ℝ) (r : QuaternionField)
    (hr : IsPeriodicField r) : IsPeriodicField (spectralLift N c r) := by
  intro x m
  simp only [spectralLift, spectralPhase_periodic N c x m, hr x m]

theorem contDiff_spectralLift (N : ℕ) (c : Fin (N+1) → ℝ) (r : QuaternionField)
    (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (spectralLift N c r) :=
  (contDiff_phase.comp (contDiff_spectralPhase N c)).mul hr

end QuantumAlgorithmOpenQuestion.OpenQuestions.ClebschComputableGauge
