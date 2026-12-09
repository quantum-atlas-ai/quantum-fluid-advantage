module
public import DraftFlow.Scalar
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace DraftFlow.Transport
@[expose] public section
open Finset Real MeasureTheory

/-- Classical solution of the transverse Euler equation at constant density,
pressure and longitudinal speed. Both partial derivatives are actual derivatives. -/
theorem shear_equation (v : ℝ → ℝ) (U x t : ℝ) (hv : DifferentiableAt ℝ v (x-U*t)) :
    deriv (fun s => v (x-U*s)) t + U * deriv (fun y => v (y-U*t)) x = 0 := by
  have ht : HasDerivAt (fun s : ℝ => x-U*s) (-U) t := by
    simpa using (((hasDerivAt_id t).const_mul U).const_sub x)
  have hx : HasDerivAt (fun y : ℝ => y-U*t) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (U*t)
  change deriv (v ∘ (fun s => x-U*s)) t + U * deriv (v ∘ (fun y => y-U*t)) x = 0
  rw [(hv.hasDerivAt.comp t ht).deriv, (hv.hasDerivAt.comp x hx).deriv]
  ring

noncomputable def receivedPulse (s : ℝ) := deriv smoothTransition (4*(s-1/2))

theorem pulse_integral : (∫ s in (1/2:ℝ)..(3/4:ℝ), receivedPulse s) = 1/4 := by
  have h : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have hd := h.differentiable (by decide)
  have hc : Continuous receivedPulse := (h.continuous_deriv le_rfl).comp (by fun_prop : Continuous (fun s : ℝ => 4*(s-1/2)))
  have ht (s : ℝ) : HasDerivAt (fun z : ℝ => smoothTransition (4*(z-1/2)))
        (receivedPulse s * 4) s := by
    have hh : HasDerivAt (fun z : ℝ => 4*(z-1/2)) 4 s := by
      simpa using ((hasDerivAt_id s).sub_const (1/2:ℝ)).const_mul 4
    exact (hd (4*(s-1/2))).hasDerivAt.comp s hh
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (1/2:ℝ)) (b := (3/4:ℝ)) (fun s _ => ht s)
    ((hc.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at eqn
  norm_num [smoothTransition.zero, smoothTransition.one] at eqn
  linarith

/-- Observing each advected quarter-cell and averaging over the entire aperture. -/
noncomputable def reading {G : Type*} [Monoid G] [DecidableEq G] (a : G) (n : ℕ) : ℝ :=
  (∑ j ∈ range (n+1), ∫ s in (1/2:ℝ)..(3/4:ℝ),
    (((if a^j=1 then 1 else 0 : ℕ):ℝ)/64)*receivedPulse s) / (n+1)

theorem reading_eq {G : Type*} [Monoid G] [DecidableEq G] (a : G) (n : ℕ) :
    reading a n = DraftFlow.volume a n := by
  unfold reading DraftFlow.volume hits
  simp_rw [intervalIntegral.integral_const_mul, pulse_integral, div_eq_mul_inv, mul_assoc,
    ← sum_mul, ← Nat.cast_sum]
  field_simp; ring

theorem physical_recovers {G : Type*} [Monoid G] [DecidableEq G] (a : G) (n m : ℕ) (v : ℝ)
    (hr : 0 < orderOf a) (hm : orderOf a ≤ m) (hL : 64*m^2 ≤ n+1)
    (err : |v-reading a n| ≤ 1/(8192*(m:ℝ)^2)) :
    decode (256*v) = orderOf a :=
  volume_recovers a n m hr hm hL v (by rwa [reading_eq] at err)

end
end DraftFlow.Transport
