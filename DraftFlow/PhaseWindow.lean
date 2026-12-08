module
public import DraftFlow.Period
public import Qatlib.Concepts.AmplitudeCore.PhaseEstimation.Theorem11Quan
public import Mathlib.Analysis.Real.Pi.Bounds
namespace DraftFlow.Spectrum
@[expose] public section
open Finset Qatlib.Concepts.AmplitudeCore.PhaseEstimation

/-- Actual Fourier-measurement law, not an assumed tail probability. -/
theorem decoder_window (p : ℕ) (hp : 0<p) (ω : ℝ) :
    1-1/60 ≤ bhmt11WindowMass p ω (32/(p:ℝ)) := by
  have h := bhmt_phase_estimation_theorem11_tail p ω hp 32 (by norm_num)
  linarith

theorem prime_register_window (M : ℕ) (hp : 0<M) (ω : ℝ) :
    0.999 ≤ bhmt11WindowMass M ω (512/(M:ℝ)) := by
  have h := bhmt_phase_estimation_theorem11_tail M ω hp 512 (by norm_num)
  linarith

/-- Coefficient used in the physical window is bounded without assuming a floating
point value of π or an exponential. The cosine bound follows from 1-cos x ≤ x²/2. -/
theorem weight_floor :
    (0.958:ℝ) ≤ (Real.cos (Real.pi/16))^2 * Real.exp (-(4*Real.pi^2/10000)) := by
  have p := Real.pi_lt_d4
  have p0 := Real.pi_pos
  have sqp : Real.pi^2 ≤ (3.1416:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr p.le) (show 0≤3.1416+Real.pi by positivity)]
  have ss := Real.sin_sq_le_sq (x := Real.pi/16)
  have cc := Real.sin_sq_add_cos_sq (Real.pi/16)
  have cb : (0.96144:ℝ) ≤ (Real.cos (Real.pi/16))^2 := by nlinarith
  have eb := Real.add_one_le_exp (-(4*Real.pi^2/10000))
  have eb' : (0.99605:ℝ) ≤ Real.exp (-(4*Real.pi^2/10000)) := by linarith
  -- The elementary sine bound is sharpened below if the coarse product is insufficient.
  have x := Real.sin_sq_le_sq (x := Real.pi/32)
  have hcos := Real.cos_two_mul (Real.pi/32)
  have cs := Real.sin_sq_add_cos_sq (Real.pi/32)
  rw [show 2*(Real.pi/32)=Real.pi/16 by ring] at hcos
  have c : (0.98072:ℝ) ≤ Real.cos (Real.pi/16) := by nlinarith
  have cb' : (0.98072:ℝ)^2 ≤ (Real.cos (Real.pi/16))^2 := by
    nlinarith [sq_nonneg (Real.cos (Real.pi/16)-0.98072)]
  nlinarith [mul_le_mul cb' eb' (by norm_num) (by positivity)]

/-- A conservative version using the explicit formal window and physical weight
constant; the coprime-pair mass is a separate number-theoretic obligation. -/
theorem decoded_pair_margin (loss : ℝ) (h : loss ≤ 1/3456) :
    0.29 < (6/Real.pi^2)*(1-1/60)^2 -
       2*(1/10 + (1-(Real.cos (Real.pi/16))^2*Real.exp (-(4*Real.pi^2/10000)))+loss) := by
  apply (eight_pairs _ _ _ _ _ (by positivity) _ weight_floor le_rfl h le_rfl).1
  have hp := Real.pi_lt_d4
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (show 0≤3.1416+Real.pi by positivity)]

end
end DraftFlow.Spectrum
