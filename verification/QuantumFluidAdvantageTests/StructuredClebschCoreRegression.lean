import QuantumFluidAdvantage.StructuredClebschPreparation.CoreSource
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace QuantumFluidAdvantageTests.StructuredClebschCore
open QuantumAlgorithmOpenQuestion.StructuredClebschPreparation.CoreSource

-- The independent expected expression retains the literal physical f and
-- q=1-f rather than assuming the implementation's scaled-E representation.
private noncomputable def literalCore
    (speed speedS sigma sigmaS xi xiS kappa kappaS torsion torsionS : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  let r2 := p.1^2+p.2^2
  let f := Real.exp (-r2^2/sigma^4)
  let fs := 4*r2^2*sigmaS*f/sigma^5
  let D := 2*f*xi-8/speed-2*torsion*(1-f)
  let Ds := 2*(f*xiS+fs*xi)+8*speedS/speed^2-2*torsionS*(1-f)+2*torsion*fs
  Ds/(1-kappa*p.1)^2+D*(kappaS*p.1+torsion*kappa*p.2)/(1-kappa*p.1)^3+
    2*kappa*p.2*r2*stableE (r2^2/sigma^4)/(sigma^4*(1-kappa*p.1))

private lemma literalCore_eq
    (speed speedS sigma sigmaS xi xiS kappa kappaS torsion torsionS : ℝ)
    (p : ℝ × ℝ) :
    literalCore speed speedS sigma sigmaS xi xiS kappa kappaS torsion torsionS p =
      regularCoreSource speed speedS sigma sigmaS xi xiS kappa kappaS torsion torsionS p.1 p.2 := by
  simp only [literalCore, regularCoreSource, regularQ_eq, radialSquare, normalSource]

example : stableE 0 = 1 := stableE_zero

example (z : ℝ) : z*stableE z = 1-Real.exp (-z) := stableE_scaled z

example : ContinuousAt stableE 0 := continuousAt_stableE_zero

example (rho c s kappa sigma E J : ℝ) (hr : rho ≠ 0) (hs : sigma ≠ 0)
    (hj : J ≠ 0) (hc : c^2+s^2=1) :
    2*(rho^4*E/sigma^4)*kappa*s/(rho*J) =
      2*kappa*(rho*s)*((rho*c)^2+(rho*s)^2)*E/(sigma^4*J) :=
  polar_angular_eq_normal rho c s kappa sigma E J hr hs hj hc

example (speed speedS sigma sigmaS xi xiS kappa kappaS torsion torsionS : ℝ)
    (hsigma : sigma ≠ 0) :
    ContinuousAt (literalCore speed speedS sigma sigmaS xi xiS kappa kappaS torsion torsionS)
      (0, 0) := by
  have h := continuousAt_regularCoreSource_axis speed speedS sigma sigmaS xi xiS
    kappa kappaS torsion torsionS hsigma
  simpa only [← literalCore_eq] using h

-- A genuine source value follows at the core axis, with original Xi normalization.
example (speed speedS sigma sigmaS xi XiSS kappa kappaS torsion torsionS : ℝ) :
    literalCore speed speedS sigma sigmaS xi (2*Real.pi*XiSS)
      kappa kappaS torsion torsionS (0, 0) = 4*Real.pi*XiSS+8*speedS/speed^2 := by
  rw [literalCore_eq, regularCoreSource_axis]
  ring

example (speed sigma sigmaS xi kappa kappaS torsion torsionS L : ℝ) :
    literalCore speed 0 sigma sigmaS xi (-32*Real.pi^3/(7*L^2))
      kappa kappaS torsion torsionS (0, 0) = -64*Real.pi^3/(7*L^2) := by
  rw [literalCore_eq, regularCoreSource_axis]
  ring

#print axioms stableE_scaled
#print axioms continuousAt_stableE_zero
#print axioms polar_source_eq_normal
#print axioms regularCoreSource_axis
#print axioms continuousAt_regularCoreSource_axis

end QuantumFluidAdvantageTests.StructuredClebschCore
