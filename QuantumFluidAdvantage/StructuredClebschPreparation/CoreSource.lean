import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Regular normal-coordinate source at the original Clebsch core axis

The executable core source uses `E(z) = (1-exp(-z))/z`, extended by `E(0)=1`.
Here we prove that this is a genuine continuous extension, that its scaled
value is the actual `1-exp(-z)`, and that the polar divergence expression is
the regular Cartesian-normal expression consumed by the Python oracle.

The parameters below are the actual scalar jets supplied by geometry/profile
evaluation: `xi = 2*pi*Xi_s` and `xiS = 2*pi*Xi_ss`. This file proves the
removable-axis and algebraic bridges, not the Frenet divergence theorem,
the correctness of interval arithmetic, full source cubature, or a Poisson solve.
-/

set_option autoImplicit false

namespace QuantumAlgorithmOpenQuestion.StructuredClebschPreparation.CoreSource

noncomputable def stableE : ℝ → ℝ :=
  Function.update (fun z => (1 - Real.exp (-z)) / z) 0 1

@[simp] theorem stableE_zero : stableE 0 = 1 := by simp [stableE]

theorem stableE_of_ne (z : ℝ) (hz : z ≠ 0) :
    stableE z = (1 - Real.exp (-z)) / z := by
  simp [stableE, hz]

theorem stableE_scaled (z : ℝ) : z * stableE z = 1 - Real.exp (-z) := by
  by_cases hz : z = 0
  · subst z; simp
  · rw [stableE_of_ne z hz]
    field_simp

theorem continuousAt_stableE_zero : ContinuousAt stableE 0 := by
  have h : HasDerivAt (fun z : ℝ => 1 - Real.exp (-z)) 1 0 := by
    simpa using! (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((hasDerivAt_id (0 : ℝ)).neg).exp)
  simpa [stableE] using h.continuousAt_div

noncomputable def normalSource (D Ds kappa kappaS torsion sigma E U V : ℝ) : ℝ :=
  Ds / (1 - kappa * U)^2 +
    D * (kappaS * U + torsion * kappa * V) / (1 - kappa * U)^3 +
    2 * kappa * V * (U^2 + V^2) * E / (sigma^4 * (1 - kappa * U))

/-- The singular-looking polar angular term is exactly a regular UV polynomial ratio. -/
theorem polar_angular_eq_normal (rho c s kappa sigma E J : ℝ)
    (hrho : rho ≠ 0) (hsigma : sigma ≠ 0) (hJ : J ≠ 0)
    (hcircle : c^2 + s^2 = 1) :
    2 * (rho^4 * E / sigma^4) * kappa * s / (rho * J) =
      2 * kappa * (rho*s) * ((rho*c)^2 + (rho*s)^2) * E / (sigma^4 * J) := by
  have hrad : (rho*c)^2 + (rho*s)^2 = rho^2 := by
    calc
      _ = rho^2 * (c^2 + s^2) := by ring
      _ = rho^2 := by rw [hcircle, mul_one]
  rw [hrad]
  field_simp

/-- Exact conversion of the positive-radius Frenet formula; no axis claim is assumed. -/
theorem polar_source_eq_normal (D Ds rho c s kappa kappaS torsion sigma E : ℝ)
    (hrho : rho ≠ 0) (hsigma : sigma ≠ 0)
    (hJ : 1 - kappa*rho*c ≠ 0) (hcircle : c^2+s^2=1) :
    Ds / (1-kappa*rho*c)^2 -
        D * (-kappaS*rho*c - torsion*kappa*rho*s) / (1-kappa*rho*c)^3 +
        2 * (rho^4*E/sigma^4) * kappa*s / (rho*(1-kappa*rho*c)) =
      normalSource D Ds kappa kappaS torsion sigma E (rho*c) (rho*s) := by
  rw [polar_angular_eq_normal rho c s kappa sigma E (1-kappa*rho*c)
    hrho hsigma hJ hcircle]
  unfold normalSource
  ring

noncomputable def radialSquare (U V : ℝ) : ℝ := U^2 + V^2

noncomputable def regularQ (sigma U V : ℝ) : ℝ :=
  let z := (radialSquare U V)^2 / sigma^4
  z * stableE z

theorem regularQ_eq (sigma U V : ℝ) :
    regularQ sigma U V = 1 - Real.exp (-(radialSquare U V)^2 / sigma^4) := by
  simpa [regularQ, neg_div] using stableE_scaled ((radialSquare U V)^2 / sigma^4)

noncomputable def regularCoreSource
    (speed speedS sigma sigmaS xi xiS kappa kappaS torsion torsionS U V : ℝ) : ℝ :=
  let r2 := radialSquare U V
  let f := Real.exp (-r2^2 / sigma^4)
  let q := regularQ sigma U V
  let fs := 4 * r2^2 * sigmaS * f / sigma^5
  let D := 2*f*xi - 8/speed - 2*torsion*q
  let Ds := 2*(f*xiS+fs*xi) + 8*speedS/speed^2 - 2*torsionS*q + 2*torsion*fs
  normalSource D Ds kappa kappaS torsion sigma (stableE (r2^2 / sigma^4)) U V

/-- The core-axis source follows from the regular formula, not from dividing by rho=0. -/
@[simp] theorem regularCoreSource_axis
    (speed speedS sigma sigmaS xi xiS kappa kappaS torsion torsionS : ℝ) :
    regularCoreSource speed speedS sigma sigmaS xi xiS kappa kappaS torsion torsionS 0 0 =
      2*xiS + 8*speedS/speed^2 := by
  simp [regularCoreSource, radialSquare, regularQ, normalSource]

/-- Continuity in the actual Cartesian normal plane, including its axis. -/
theorem continuousAt_regularCoreSource_axis
    (speed speedS sigma sigmaS xi xiS kappa kappaS torsion torsionS : ℝ)
    (hsigma : sigma ≠ 0) :
    ContinuousAt
      (fun p : ℝ × ℝ => regularCoreSource speed speedS sigma sigmaS xi xiS
        kappa kappaS torsion torsionS p.1 p.2) (0, 0) := by
  have hz : ContinuousAt (fun p : ℝ × ℝ => (radialSquare p.1 p.2)^2 / sigma^4)
      (0, 0) := by unfold radialSquare; fun_prop
  have hE : ContinuousAt (fun p : ℝ × ℝ => stableE ((radialSquare p.1 p.2)^2 / sigma^4))
      (0, 0) := by
    have h0 : ContinuousAt stableE ((fun p : ℝ × ℝ => (radialSquare p.1 p.2)^2 / sigma^4) (0, 0)) := by
      simpa [radialSquare] using continuousAt_stableE_zero
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (radialSquare p.1 p.2)^2 / sigma^4) h0 hz
  dsimp only [regularCoreSource, normalSource, regularQ]
  unfold radialSquare at *
  fun_prop (disch := norm_num [hsigma])

end QuantumAlgorithmOpenQuestion.StructuredClebschPreparation.CoreSource
