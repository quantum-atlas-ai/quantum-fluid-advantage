import QuantumFluidAdvantage.QLSCMResidualConvergence
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath

namespace Tests.QLSCMResidualConvergence

open scoped BigOperators
open QuantumAlgorithm.QLSCMResidualConvergence

/-!
## Goal G1 Consumers: Quaternionic Covariant Decomposition, Orthogonal Pythagorean Identity, and Hopf-Quotient Geometry
-/

/-- Literal type consumer for Euler four-square multiplicativity `|p q|^2 = |p|^2 |q|^2`. -/
example (p q : Quat) : (p.mul q).normSq = p.normSq * q.normSq :=
  Quat.normSq_mul p q

/-- Literal type consumer for the `S^3 → S^2` Hopf fibration `s_ϕ = ϕ̄ i ϕ`. -/
example (phi : Quat) (hphi : phi.normSq = 1) :
    (hopfSpin phi).re = 0 ∧ (hopfSpin phi).normSq = 1 :=
  hopfSpin_unit_sphere phi hphi

/-- Literal type consumer for left `U(1)_i` gauge invariance vs. right `U(1)_i` spin corruption
(Supplement Eq. (S88)). -/
example (phi : Quat) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    hopfSpin ((Quat.expI c s).mul phi) = hopfSpin phi ∧
    ((hopfSpin (phi.mul (Quat.expI c (-s)))).sub (hopfSpin phi)).normSq =
      4 * s ^ 2 * ((hopfSpin phi).imJ ^ 2 + (hopfSpin phi).imK ^ 2) :=
  ⟨hopfSpin_left_expI_invariant phi c s hcs,
   hopfSpin_right_expI_corruption_normSq phi c s hcs⟩

/-- Literal type consumer for the Hopf-quotient spin distance and commutator identity
`|s_{q ψ_*} - s_{ψ_*}|^2 = 4 (q_j^2 + q_k^2) = |i q - q i|^2`. -/
example (q psiStar : Quat) (hq : q.normSq = 1) (hpsi : psiStar.normSq = 1) :
    ((hopfSpin (q.mul psiStar)).sub (hopfSpin psiStar)).normSq = 4 * q.transNormSq ∧
    ((hopfSpin (q.mul psiStar)).sub (hopfSpin psiStar)).normSq = (commutatorI q).normSq :=
  hopfSpin_quotient_diff_normSq q psiStar hq hpsi

/-- Literal type consumer for exact covariant derivative reconstruction in the `i ϕ` frame. -/
example (phi dphi : Quat) (u_s_over_hbar ds1 ds2 ds3 : ℝ) (hphi : phi.normSq = 1) :
    covariantDeriv phi dphi u_s_over_hbar ds1 ds2 ds3 =
      (Quat.unitI.mul phi).mul
        ⟨velocityOverHbar phi dphi - u_s_over_hbar,
         -((hopfSpinDiff phi dphi).imI - ds1) / 2,
         -((hopfSpinDiff phi dphi).imJ - ds2) / 2,
         -((hopfSpinDiff phi dphi).imK - ds3) / 2⟩ :=
  covariantDeriv_exact_decomposition phi dphi u_s_over_hbar ds1 ds2 ds3 hphi

/-- Literal type consumer for the pointwise orthogonal Pythagorean identity with explicit `ℏ ≠ 0`. -/
example (phi dphi : Quat) (hbar u_s ds1 ds2 ds3 : ℝ)
    (hhbar : hbar ≠ 0) (hphi : phi.normSq = 1) :
    (1 / 2 : ℝ) * (covariantDeriv phi dphi (u_s / hbar) ds1 ds2 ds3).normSq =
      (hbar * velocityOverHbar phi dphi - u_s) ^ 2 / (2 * hbar ^ 2) +
      (((hopfSpinDiff phi dphi).imI - ds1) ^ 2 +
       ((hopfSpinDiff phi dphi).imJ - ds2) ^ 2 +
       ((hopfSpinDiff phi dphi).imK - ds3) ^ 2) / 8 :=
  covariantDeriv_pointwise_pythagorean_hbar phi dphi hbar u_s ds1 ds2 ds3 hhbar hphi

/-- Literal type consumer for the finite-grid `L^2_h` orthogonal Pythagorean decomposition. -/
example {ι : Type*} (S : Finset ι) (w : ι → ℝ) (phi dphi : ι → Quat)
    (u_s_over_hbar ds1 ds2 ds3 : ι → ℝ) (hphi : ∀ i ∈ S, (phi i).normSq = 1) :
    ∑ i ∈ S, w i * ((1 / 2 : ℝ) *
      (covariantDeriv (phi i) (dphi i) (u_s_over_hbar i) (ds1 i) (ds2 i) (ds3 i)).normSq) =
    (1 / 2 : ℝ) * (∑ i ∈ S, w i * (velocityOverHbar (phi i) (dphi i) - u_s_over_hbar i) ^ 2) +
    (1 / 8 : ℝ) * (∑ i ∈ S, w i *
      (((hopfSpinDiff (phi i) (dphi i)).imI - ds1 i) ^ 2 +
       ((hopfSpinDiff (phi i) (dphi i)).imJ - ds2 i) ^ 2 +
       ((hopfSpinDiff (phi i) (dphi i)).imK - ds3 i) ^ 2)) :=
  covariantEnergy_grid_pythagorean S w phi dphi u_s_over_hbar ds1 ds2 ds3 hphi

/-!
## Goal G2 Consumers: Sphere-Chord Inequality, Covariance Coercivity, Nyquist Modes, and A Posteriori Bounds
-/

/-- Literal type consumer for the pointwise `S^2` sphere-chord squared inequality. -/
example (s sPhi deltaBar : Vec3)
    (hs : s.normSq = 1) (hsPhi : sPhi.normSq = 1)
    (hw : ((s.add sPhi).add deltaBar).normSq ≤ 16) :
    let deltaTilde := (sPhi.sub s).sub deltaBar
    (2 * Vec3.dot s deltaBar + deltaBar.normSq) ^ 2 ≤ 16 * deltaTilde.normSq :=
  sphere_chord_sq_le s sPhi deltaBar hs hsPhi hw

/-- Literal type consumer for the closed-form trigonometric reference lift coercivity `μ_s = 1/4`
and sharpness at `v = ⟨0, 1, 0⟩`. -/
example (v : Vec3) :
    (1 / 4 : ℝ) * v.normSq ≤ trigLiftCovarianceQuadForm v ∧
    trigLiftCovarianceQuadForm ⟨0, 1, 0⟩ = (1 / 4 : ℝ) * (⟨0, 1, 0⟩ : Vec3).normSq :=
  ⟨trigLiftCovariance_coercive v, trigLiftCovariance_sharp.1⟩

/-- Literal type consumer for the exact rational Sylvester minor certificate on `N = 8`. -/
example :
    0 < polynomialFieldSylvesterMinor1 ∧
    0 < polynomialFieldSylvesterMinor2 ∧
    0 < polynomialFieldSylvesterMinor3 ∧
    (2 / 5 : ℚ) ≤ polynomialFieldSylvesterMinor1 :=
  polynomialFieldSylvesterMinors_pos

/-- Kernel-decided verification of the 8 Brillouin-corner Nyquist modes:
`(0, 0, 0)` has zero forward-difference gradient, while all 7 non-zero corners `(ν_1, ν_2, ν_3)`
have squared forward-difference gradient `4, 8, or 12 ≥ 4`. -/
example :
    checkerboardForwardGradSq 0 0 0 = 0 ∧
    checkerboardForwardGradSq 1 0 0 = 4 ∧
    checkerboardForwardGradSq 0 1 0 = 4 ∧
    checkerboardForwardGradSq 0 0 1 = 4 ∧
    checkerboardForwardGradSq 1 1 0 = 8 ∧
    checkerboardForwardGradSq 1 0 1 = 8 ∧
    checkerboardForwardGradSq 0 1 1 = 8 ∧
    checkerboardForwardGradSq 1 1 1 = 12 := by
  decide +kernel

/-- Literal type consumer for the complete finite classification of the 8 Brillouin-corner modes. -/
example (nu1 nu2 nu3 : Fin 2) :
    checkerboardForwardGradSq nu1 nu2 nu3 =
      4 * ((nu1.val : ℤ) + (nu2.val : ℤ) + (nu3.val : ℤ)) ∧
    (checkerboardForwardGradSq nu1 nu2 nu3 = 0 ↔ (nu1 = 0 ∧ nu2 = 0 ∧ nu3 = 0)) ∧
    ((nu1 ≠ 0 ∨ nu2 ≠ 0 ∨ nu3 ≠ 0) → 4 ≤ checkerboardForwardGradSq nu1 nu2 nu3) :=
  checkerboardForwardGradSq_classification nu1 nu2 nu3

/-- Literal type consumer for the verifiable discrete a posteriori velocity `L^2_h` and spin
`H^1_h` bounds. -/
example (cert : APosterioriCertificate)
    (covariantEnergy uErrSq spinGradErrSq spinH1ErrSq : ℝ)
    (hu_nonneg : 0 ≤ uErrSq)
    (hgrad_nonneg : 0 ≤ spinGradErrSq)
    (hpyth : covariantEnergy = uErrSq / (2 * cert.hbar ^ 2) + spinGradErrSq / 8)
    (hres : covariantEnergy ≤ cert.totalResidual ^ 2)
    (hh1 : spinH1ErrSq ≤ cert.spinH1Factor * spinGradErrSq) :
    uErrSq ≤ 2 * cert.hbar ^ 2 * cert.totalResidual ^ 2 ∧
    spinGradErrSq ≤ 8 * cert.totalResidual ^ 2 ∧
    spinH1ErrSq ≤ 8 * cert.spinH1Factor * cert.totalResidual ^ 2 :=
  cert.certified_a_posteriori_bounds
    covariantEnergy uErrSq spinGradErrSq spinH1ErrSq hu_nonneg hgrad_nonneg hpyth hres hh1

/-!
## Goals G3 & G4 Consumers: Five Structural Counterexamples, Corrected Unsplit Linear Convergence, and Complexity Ledger
-/

/-- Literal type consumer for Failure Mode 1 (Conjugation sign cancellation vs. Supplement Eq. (S85)
spurious drift). -/
example (u_s_over_hbar ds1 ds2 ds3 : ℝ) (lapPsi fTrue dpsi ds : Quat)
    (hstat : lapPsi.add fTrue = Quat.zero) :
    (covariantPotential u_s_over_hbar ds1 ds2 ds3).add
      (covariantPotential u_s_over_hbar ds1 ds2 ds3).conj =
      Quat.ofReal (2 * u_s_over_hbar) ∧
    (lapPsi.add (fTrue.sub ((Quat.unitI.mul dpsi).mul ds))).normSq =
      dpsi.normSq * ds.normSq :=
  ⟨covariantPotential_add_conj u_s_over_hbar ds1 ds2 ds3,
   eqS85_spurious_drift_at_stationary lapPsi fTrue dpsi ds hstat⟩

/-- Literal type consumer for Failure Mode 2 (Step-size radicand threshold and `Δτ_0 = 1/10`
breakdown witness). -/
example (fPerpNorm dtau : ℝ) (hf : 0 ≤ fPerpNorm) (hdt : 0 ≤ dtau) (hf11 : 11 ≤ fPerpNorm) :
    (0 ≤ eqS84Radicand fPerpNorm dtau ↔ fPerpNorm * dtau ≤ 1) ∧
    (eqS84Radicand fPerpNorm dtau < 0 ↔ 1 < fPerpNorm * dtau) ∧
    eqS84Radicand fPerpNorm (1 / 10) ≤ -21 / 100 ∧
    eqS84Radicand fPerpNorm (1 / 10) < 0 :=
  ⟨(eqS84Radicand_threshold fPerpNorm dtau hf hdt).1,
   (eqS84Radicand_threshold fPerpNorm dtau hf hdt).2,
   (eqS84_default_step_breakdown_witness fPerpNorm hf11).1,
   (eqS84_default_step_breakdown_witness fPerpNorm hf11).2⟩

/-- Literal type consumer for Failure Mode 3 (Left gauge velocity shift and exact solenoidal
energy dissipation). -/
example (phi dphi : Quat) (c s dq : ℝ) (vSol gradQ : Vec3) (hbar spinEnergy : ℝ)
    (hphi : phi.normSq = 1) (hcs : c ^ 2 + s ^ 2 = 1)
    (hhbar : hbar ≠ 0) (horth : Vec3.dot vSol gradQ = 0) :
    let expNegIq := Quat.expI c (-s)
    let phiTilde := expNegIq.mul phi
    let dphiTilde := (expNegIq.mul dphi).sub (Quat.smul dq (Quat.unitI.mul phiTilde))
    let uDiffBefore := vSol.add (Vec3.smul hbar gradQ)
    let energyBefore := uDiffBefore.normSq / (2 * hbar ^ 2) + spinEnergy
    let energyAfter := vSol.normSq / (2 * hbar ^ 2) + spinEnergy
    velocityOverHbar phiTilde dphiTilde = velocityOverHbar phi dphi - dq ∧
    energyAfter = energyBefore - (1 / 2 : ℝ) * gradQ.normSq :=
  ⟨left_gauge_velocity_shift phi dphi c s dq hphi hcs,
   left_solenoidal_energy_drop vSol gradQ hbar spinEnergy hhbar horth⟩

/-- Literal type consumer for Failure Mode 4 (Operator-splitting `O((Δτ)^2)` tangent drift at
stationary state vs. exact fixed-point preservation of the unsplit solver). -/
example (lam dtau gPerp : ℝ) (hlam : lam ≠ 0) (hdt : dtau ≠ 0) (hg : gPerp ≠ 0) :
    let fPerp := -gPerp
    let unsplitDrift := dtau * (gPerp + fPerp)
    let splitStep1Tangent := dtau * (1 - lam * dtau) * gPerp
    let splitTotalDrift := splitStep1Tangent + dtau * fPerp
    unsplitDrift = 0 ∧
    splitTotalDrift = -lam * dtau ^ 2 * gPerp ∧
    0 < splitTotalDrift ^ 2 :=
  operator_splitting_vs_unsplit_stationary_drift lam dtau gPerp hlam hdt hg

/-- Literal type consumer for Failure Mode 5 (Exponential step-decay cumulative pseudo-time freeze)
and Goal G4 (Monotone linear convergence of the corrected unsplit solver). -/
example (dtau0 gamma : ℝ) (hdt0 : 0 < dtau0) (hg0 : 0 < gamma) (hg1 : gamma < 1)
    (E : ℕ → ℝ) (rho : ℝ) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hE_nonneg : ∀ n, 0 ≤ E n) (hstep : ∀ n, E (n + 1) ≤ (1 - rho) * E n) (n : ℕ) :
    (∑ k ∈ Finset.range n, dtau0 * gamma ^ k) < dtau0 / (1 - gamma) ∧
    E (n + 1) ≤ E n ∧
    E n ≤ (1 - rho) ^ n * E 0 :=
  ⟨geom_step_horizon_lt dtau0 gamma hdt0 hg0 hg1 n,
   (unsplit_linear_convergence E rho hrho0 hrho1 hE_nonneg hstep).1 n,
   (unsplit_linear_convergence E rho hrho0 hrho1 hE_nonneg hstep).2 n⟩

/-- Kernel-decided concrete complexity ledger check for an `N = 16`, `K = 100`, `b = 53` run. -/
private def sampleBudget : QLSCMComplexityBudget :=
  { gridSide := 16, iterations := 100, precisionBits := 53 }

example :
    QLSCMComplexityBudget.fftsOneShotFiberPoisson = 4 ∧
    sampleBudget.gridPoints = 4096 ∧
    sampleBudget.totalFFTs = 1400 ∧
    sampleBudget.totalSobolevFFTs = 1800 ∧
    sampleBudget.totalGridNodeUpdates = 409600 ∧
    sampleBudget.memoryWords = 131072 := by
  decide +kernel

/-- Literal type consumer for the margin-certified quotient state-to-spin-and-phase bridge. -/
example (q psiStar : Quat) (eta : ℝ)
    (hq : q.normSq = 1) (hpsi : psiStar.normSq = 1)
    (heta0 : 0 ≤ eta) (heta : eta ≤ q.re) :
    (1 + eta) * ((q.mul psiStar).sub psiStar).normSq ≤
      2 * q.imI ^ 2 + (1 / 2 : ℝ) * ((hopfSpin (q.mul psiStar)).sub (hopfSpin psiStar)).normSq :=
  quotient_state_dist_le_spin_and_phase q psiStar eta hq hpsi heta0 heta

/-- Literal type consumer for the exact closed-form trigonometric reference lift `ψ_*`. -/
example (cx sx cy sy cz sz : ℝ)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    (trigReferenceLift cx sx cy sy cz sz).normSq = 1 ∧
    (hopfSpin (trigReferenceLift cx sx cy sy cz sz)).re = 0 ∧
    (hopfSpin (trigReferenceLift cx sx cy sy cz sz)).imI =
      (cx ^ 2 - sx ^ 2) * (cy ^ 2 - sy ^ 2) - 4 * cx * sx * cy * sy * sz ∧
    (hopfSpin (trigReferenceLift cx sx cy sy cz sz)).imJ =
      -2 * cy * sy * cz ∧
    (hopfSpin (trigReferenceLift cx sx cy sy cz sz)).imK =
      2 * cx * sx * (cy ^ 2 - sy ^ 2) + 2 * (cx ^ 2 - sx ^ 2) * cy * sy * sz :=
  trigReferenceLift_spec cx sx cy sy cz sz hx hy hz

/-- Literal type consumer for the finite-grid quantitative sphere-translation coercivity theorem. -/
example {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (s sPhi : ι → Vec3) (deltaBar : Vec3) (mu : ℝ)
    (hw_nonneg : ∀ i ∈ S, 0 ≤ w i)
    (hs : ∀ i ∈ S, (s i).normSq = 1)
    (hsPhi : ∀ i ∈ S, (sPhi i).normSq = 1)
    (hchord : ∀ i ∈ S, (((s i).add (sPhi i)).add deltaBar).normSq ≤ 16)
    (hcoercive :
      mu * (∑ i ∈ S, w i) * deltaBar.normSq ≤
        ∑ i ∈ S, w i * (Vec3.dot (s i) deltaBar) ^ 2)
    (hbasin : deltaBar.normSq ≤ mu) :
    mu * (∑ i ∈ S, w i) * deltaBar.normSq ≤
      16 * ∑ i ∈ S, w i * (((sPhi i).sub (s i)).sub deltaBar).normSq :=
  grid_mean_spin_le_fluctuation_of_second_moment_coercivity
    S w s sPhi deltaBar mu hw_nonneg hs hsPhi hchord hcoercive hbasin

/-- Literal type consumer for the exact quotient covariant derivative identity and longitudinal
phase-gradient / quotient-gradient bound (`main.tex` Eq. (20)). -/
example (q dq psiStar dpsiStar : Quat) (hq : q.normSq = 1) (hpsi : psiStar.normSq = 1) :
    let phi := q.mul psiStar
    let dphi := (dq.mul psiStar).add (q.mul dpsiStar)
    let Dphi := covariantDeriv phi dphi
      (velocityOverHbar psiStar dpsiStar)
      (hopfSpinDiff psiStar dpsiStar).imI
      (hopfSpinDiff psiStar dpsiStar).imJ
      (hopfSpinDiff psiStar dpsiStar).imK
    dq.mul psiStar = Dphi.add ((Quat.unitI.mul (commutatorI q)).mul dpsiStar) ∧
    dq.imI ^ 2 ≤ dq.normSq ∧
    dq.normSq ≤
      2 * Dphi.normSq +
      2 * ((hopfSpin phi).sub (hopfSpin psiStar)).normSq * dpsiStar.normSq ∧
    (dphi.sub dpsiStar).normSq ≤
      4 * Dphi.normSq +
      (4 * ((hopfSpin phi).sub (hopfSpin psiStar)).normSq +
       2 * (phi.sub psiStar).normSq) * dpsiStar.normSq :=
  ⟨quotient_covariantDeriv_identity q dq psiStar dpsiStar hpsi,
   (quotient_deriv_normSq_le_covariant_and_spin q dq psiStar dpsiStar hq hpsi).1,
   (quotient_deriv_normSq_le_covariant_and_spin q dq psiStar dpsiStar hq hpsi).2,
   wavefunction_deriv_diff_normSq_le q dq psiStar dpsiStar hq hpsi⟩

/-- Literal type consumer for the same-run finite-grid producer/consumer a posteriori certificate. -/
example {ι : Type*} (cert : APosterioriCertificate)
    (S : Finset ι) (w : ι → ℝ) (phi dphi : ι → Quat)
    (u_s_over_hbar ds1 ds2 ds3 : ι → ℝ) (spinH1ErrSq : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hphi : ∀ i ∈ S, (phi i).normSq = 1)
    (hres :
      APosterioriCertificate.gridCovariantEnergy S w phi dphi u_s_over_hbar ds1 ds2 ds3 ≤
        cert.totalResidual ^ 2)
    (hh1 :
      spinH1ErrSq ≤
        cert.spinH1Factor *
          APosterioriCertificate.gridSpinGradErrSq S w phi dphi ds1 ds2 ds3) :
    APosterioriCertificate.gridDimlessVelocityErrSq S w phi dphi u_s_over_hbar ≤
      2 * cert.totalResidual ^ 2 ∧
    cert.hbar ^ 2 * APosterioriCertificate.gridDimlessVelocityErrSq S w phi dphi u_s_over_hbar ≤
      2 * cert.hbar ^ 2 * cert.totalResidual ^ 2 ∧
    APosterioriCertificate.gridSpinGradErrSq S w phi dphi ds1 ds2 ds3 ≤
      8 * cert.totalResidual ^ 2 ∧
    spinH1ErrSq ≤ 8 * cert.spinH1Factor * cert.totalResidual ^ 2 :=
  cert.grid_same_run_a_posteriori_bounds S w phi dphi u_s_over_hbar ds1 ds2 ds3 spinH1ErrSq
    hw hphi hres hh1

/-- Literal type consumer for the end-to-end wavefunction quotient `L^2_h` a posteriori bound. -/
example (cert : APosterioriCertificate)
    (eta gradPsiMaxSq covariantEnergy spinH1ErrSq phaseGradErrSq phaseL2ErrSq stateL2ErrSq : ℝ)
    (hgradPsi : 0 ≤ gradPsiMaxSq)
    (hres : covariantEnergy ≤ cert.totalResidual ^ 2)
    (hspin : spinH1ErrSq ≤ 8 * cert.spinH1Factor * cert.totalResidual ^ 2)
    (hphase_grad : phaseGradErrSq ≤ 4 * covariantEnergy + 2 * gradPsiMaxSq * spinH1ErrSq)
    (hphase_poincare : phaseL2ErrSq ≤ cert.cPoincare ^ 2 * phaseGradErrSq)
    (hstate_bridge : (1 + eta) * stateL2ErrSq ≤ 2 * phaseL2ErrSq + (1 / 2 : ℝ) * spinH1ErrSq) :
    (1 + eta) * stateL2ErrSq ≤
      (8 * cert.cPoincare ^ 2 +
        (4 + 32 * cert.cPoincare ^ 2 * gradPsiMaxSq) * cert.spinH1Factor) *
        cert.totalResidual ^ 2 :=
  cert.certified_wavefunction_l2_bound
    eta gradPsiMaxSq covariantEnergy spinH1ErrSq phaseGradErrSq phaseL2ErrSq stateL2ErrSq
    hgradPsi hres hspin hphase_grad hphase_poincare hstate_bridge

/-- Literal type consumer for the concrete Riemannian sphere-retraction quadratic energy descent
and end-to-end multi-step PL linear convergence theorem. -/
example (E gSq qCurv : ℕ → ℝ) (dtau Lmax gammaPL : ℝ)
    (hE : ∀ n, 0 ≤ E n)
    (hgSq : ∀ n, 0 ≤ gSq n)
    (hdt : 0 ≤ dtau)
    (hdtL : dtau * Lmax ≤ 1)
    (hgamma0 : 0 ≤ gammaPL)
    (hgamma1 : gammaPL * dtau ≤ 1)
    (hretract : ∀ n,
      (1 + dtau ^ 2 * gSq n) * E (n + 1) =
        E n - dtau * gSq n + (1 / 2 : ℝ) * dtau ^ 2 * qCurv n)
    (hcurv : ∀ n, qCurv n ≤ Lmax * gSq n)
    (hpl : ∀ n, 2 * gammaPL * E n ≤ gSq n) (n : ℕ) :
    E (n + 1) ≤ E n - (1 / 2 : ℝ) * dtau * gSq n ∧
    E (n + 1) ≤ E n ∧
    E n ≤ (1 - gammaPL * dtau) ^ n * E 0 :=
  ⟨(unsplit_retraction_linear_convergence_of_pl E gSq qCurv dtau Lmax gammaPL
      hE hgSq hdt hdtL hgamma0 hgamma1 hretract hcurv hpl).1 n,
   (unsplit_retraction_linear_convergence_of_pl E gSq qCurv dtau Lmax gammaPL
      hE hgSq hdt hdtL hgamma0 hgamma1 hretract hcurv hpl).2.1 n,
   (unsplit_retraction_linear_convergence_of_pl E gSq qCurv dtau Lmax gammaPL
      hE hgSq hdt hdtL hgamma0 hgamma1 hretract hcurv hpl).2.2 n⟩

/-- Kernel-decided executable rational (`ℚ`) certificate check for the closed-form degree-(1,1,1)
trigonometric reference lift covariance `Σ_s = diag(3/8, 1/4, 3/8)` with shifted Sylvester
certificate `Σ_s - (1/5) I_3 > 0` and non-zero discretization/rounding residuals. -/
private def sampleRationalCert : RationalQLSCMCertificate :=
  { covMatrix := { s11 := 3 / 8, s12 := 0, s13 := 0, s22 := 1 / 4, s23 := 0, s33 := 3 / 8 }
    hbar := 1 / 10
    cPoincare := 1 / 6
    muLowerBound := 1 / 5
    rResidual := 1 / 1000
    eDisc := 1 / 1000
    eRound := 1 / 2000 }

example :
    sampleRationalCert.isValidB = true ∧
    sampleRationalCert.covMatrix.minor1 = 3 / 8 ∧
    sampleRationalCert.covMatrix.minor2 = 3 / 32 ∧
    sampleRationalCert.covMatrix.minor3 = 9 / 256 ∧
    (sampleRationalCert.covMatrix.shiftDiag sampleRationalCert.muLowerBound).minor1 = 7 / 40 ∧
    (sampleRationalCert.covMatrix.shiftDiag sampleRationalCert.muLowerBound).minor2 = 7 / 800 ∧
    (sampleRationalCert.covMatrix.shiftDiag sampleRationalCert.muLowerBound).minor3 = 49 / 32000 ∧
    sampleRationalCert.totalResidualQ = 1 / 400 ∧
    sampleRationalCert.spinH1FactorQ = 19 / 12 ∧
    sampleRationalCert.velocityErrBoundQ = 1 / 8000000 ∧
    sampleRationalCert.spinGradErrBoundQ = 1 / 20000 ∧
    sampleRationalCert.spinH1ErrBoundQ = 19 / 240000 := by
  decide +kernel

/-- Literal type consumer for the soundness of `RationalQLSCMCertificate.isValidB` and the
`3 × 3` Sylvester–Cholesky eigenvalue lower-bound theorem. -/
example (x y z : ℚ) :
    (1 / 5 : ℚ) * (x ^ 2 + y ^ 2 + z ^ 2) ≤ sampleRationalCert.covMatrix.quadFormQ x y z :=
  have hvalid : sampleRationalCert.isValidB = true := by decide +kernel
  (sampleRationalCert.isValidB_sound hvalid x y z).2.2.2

/-- Literal type consumer for the exact discrete forward-difference chord-Leibniz and radial
defect theorem (`discrete_forwardDiff_radial_and_hopfSpin_identity`). -/
example (phi dPlus : Quat) (h : ℝ)
    (hh : h ≠ 0) (hphi : phi.normSq = 1)
    (hphiNext : (phi.add (Quat.smul h dPlus)).normSq = 1) :
    let phiNext := phi.add (Quat.smul h dPlus)
    let deltaSpin := (hopfSpin phiNext).sub (hopfSpin phi)
    Quat.dot phi dPlus = -(h / 2) * dPlus.normSq ∧
    deltaSpin = (Quat.smul h (hopfSpinDiff phi dPlus)).add (Quat.smul (h ^ 2) (hopfSpin dPlus)) ∧
    (deltaSpin.sub (Quat.smul h (hopfSpinDiff phi dPlus))).normSq = h ^ 4 * dPlus.normSq ^ 2 ∧
    (Quat.dot phi dPlus) ^ 2 = (h ^ 2 / 4) * dPlus.normSq ^ 2 ∧
    dPlus.normSq =
      (velocityOverHbar phi dPlus) ^ 2 +
      (1 / 4 : ℝ) * (hopfSpinDiff phi dPlus).normSq :=
  discrete_forwardDiff_radial_and_hopfSpin_identity phi dPlus h hh hphi hphiNext

/-- Literal type consumer for exact global fiber-gauge energy decoupling (`fiber_gauge_energy_decoupling`). -/
example (psiStar dpsiStar : Quat) (c s dtheta u_s_over_hbar : ℝ)
    (hpsi : psiStar.normSq = 1) (htan : Quat.dot psiStar dpsiStar = 0)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    let expNegI := Quat.expI c (-s)
    let phi := expNegI.mul psiStar
    let dphi := (expNegI.mul dpsiStar).sub (Quat.smul dtheta (Quat.unitI.mul phi))
    let ds := hopfSpinDiff psiStar dpsiStar
    hopfSpin phi = hopfSpin psiStar ∧
    hopfSpinDiff phi dphi = ds ∧
    (1 / 2 : ℝ) * (covariantDeriv phi dphi u_s_over_hbar ds.imI ds.imJ ds.imK).normSq =
      (1 / 2 : ℝ) * (velocityOverHbar psiStar dpsiStar - dtheta - u_s_over_hbar) ^ 2 :=
  fiber_gauge_energy_decoupling psiStar dpsiStar c s dtheta u_s_over_hbar hpsi htan hcs

/-- Literal type consumer for the unconditional centered-covariance sphere-translation coercivity
theorem (`grid_mean_spin_le_fluctuation_of_centered_covariance`). -/
example {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (s sPhi : ι → Vec3) (sBar deltaBar : Vec3) (mu : ℝ)
    (hw_nonneg : ∀ i ∈ S, 0 ≤ w i)
    (hs : ∀ i ∈ S, (s i).normSq = 1)
    (hsPhi : ∀ i ∈ S, (sPhi i).normSq = 1)
    (hdb : deltaBar.normSq ≤ 4)
    (hsBar : (∑ i ∈ S, w i) * Vec3.dot sBar deltaBar = ∑ i ∈ S, w i * Vec3.dot (s i) deltaBar)
    (hcoercive :
      mu * (∑ i ∈ S, w i) * deltaBar.normSq ≤
        ∑ i ∈ S, w i * (Vec3.dot ((s i).sub sBar) deltaBar) ^ 2) :
    mu * (∑ i ∈ S, w i) * deltaBar.normSq ≤
      4 * ∑ i ∈ S, w i * (((sPhi i).sub (s i)).sub deltaBar).normSq :=
  grid_mean_spin_le_fluctuation_of_centered_covariance
    S w s sPhi sBar deltaBar mu hw_nonneg hs hsPhi hdb hsBar hcoercive

/-- Literal type consumer for thin-vortex-tube conditioning scaling (`thin_vortex_tube_conditioning_scaling`). -/
example (cPoincare cTube sigma : ℝ)
    (hcP : 0 < cPoincare) (hTube : 0 < cTube) (hsigma0 : 0 < sigma) (hsigma1 : sigma ≤ 1) :
    let muSigma := cTube * sigma ^ 2
    let factorSigma := 1 + cPoincare ^ 2 * (1 + 4 / muSigma)
    0 < muSigma ∧
    (4 * cPoincare ^ 2 / cTube) / sigma ^ 2 ≤ factorSigma ∧
    factorSigma ≤ (1 + cPoincare ^ 2 + 4 * cPoincare ^ 2 / cTube) / sigma ^ 2 :=
  thin_vortex_tube_conditioning_scaling cPoincare cTube sigma hcP hTube hsigma0 hsigma1

/-- Literal type consumer for the true grid-level end-to-end wavefunction `L^2_h` and `H^1_h`
producer/consumer certificate (`grid_end_to_end_wavefunction_h1_certificate`). -/
example {ι : Type*} (cert : APosterioriCertificate)
    (S : Finset ι) (w : ι → ℝ) (q dq psiStar dpsiStar : ι → Quat)
    (eta gradPsiMaxSq : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hq : ∀ i ∈ S, (q i).normSq = 1)
    (hpsi : ∀ i ∈ S, (psiStar i).normSq = 1)
    (heta0 : 0 ≤ eta)
    (heta : ∀ i ∈ S, eta ≤ (q i).re)
    (hgradPsi0 : 0 ≤ gradPsiMaxSq)
    (hgradPsi : ∀ i ∈ S, (dpsiStar i).normSq ≤ gradPsiMaxSq)
    (hres :
      APosterioriCertificate.gridCovariantEnergy S w
        (fun i => (q i).mul (psiStar i))
        (fun i => ((dq i).mul (psiStar i)).add ((q i).mul (dpsiStar i)))
        (fun i => velocityOverHbar (psiStar i) (dpsiStar i))
        (fun i => (hopfSpinDiff (psiStar i) (dpsiStar i)).imI)
        (fun i => (hopfSpinDiff (psiStar i) (dpsiStar i)).imJ)
        (fun i => (hopfSpinDiff (psiStar i) (dpsiStar i)).imK) ≤ cert.totalResidual ^ 2)
    (hspin :
      APosterioriCertificate.gridSpinL2ErrSq S w q psiStar ≤
        8 * cert.spinH1Factor * cert.totalResidual ^ 2)
    (hpoincare_phase :
      APosterioriCertificate.gridPhaseL2ErrSq S w q ≤
        cert.cPoincare ^ 2 * APosterioriCertificate.gridPhaseGradErrSq S w dq) :
    (1 + eta) * APosterioriCertificate.gridWavefunctionL2ErrSq S w q psiStar ≤
      (8 * cert.cPoincare ^ 2 +
        (4 + 32 * cert.cPoincare ^ 2 * gradPsiMaxSq) * cert.spinH1Factor) *
        cert.totalResidual ^ 2 :=
  (cert.grid_end_to_end_wavefunction_h1_certificate
    S w q dq psiStar dpsiStar eta gradPsiMaxSq
    hw hq hpsi heta0 heta hgradPsi0 hgradPsi hres hspin hpoincare_phase).2.1

/-- Literal type consumer for the downstream quantum state-preparation trace-distance certificate
(`quantum_encoding_trace_dist_sq_le`). -/
example {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (phi psiStar : ι → Quat) (V : ℝ)
    (hV : V = ∑ i ∈ S, w i) (hV_pos : 0 < V)
    (hphi : ∀ i ∈ S, (phi i).normSq = 1)
    (hpsi : ∀ i ∈ S, (psiStar i).normSq = 1) :
    let stateL2ErrSq := ∑ i ∈ S, w i * ((phi i).sub (psiStar i)).normSq
    let overlapRe := (1 / V) * ∑ i ∈ S, w i * Quat.dot (phi i) (psiStar i)
    V * (2 * (1 - overlapRe)) = stateL2ErrSq ∧
    1 - overlapRe ^ 2 ≤ stateL2ErrSq / V :=
  APosterioriCertificate.quantum_encoding_trace_dist_sq_le
    S w phi psiStar V hV hV_pos hphi hpsi

/-- Literal type consumer for the quaternion-level operator-splitting stationary drift theorem
(`quat_operator_splitting_stationary_drift`), finite-grid homogeneous retraction energy identity
(`grid_retraction_energy_identity`), and mesh-independent Sobolev-preconditioned convergence
(`sobolev_preconditioned_mesh_independent_convergence`). -/
example {ι : Type*} (S : Finset ι) (w : ι → ℝ) (Dphi Dg : ι → Quat)
    (psiStar gPerp : Quat) (lam dtau c gSq mu cPoincare bMax cLap : ℝ) (N : ℕ)
    (hpsi : psiStar.normSq = 1) (htan : Quat.dot psiStar gPerp = 0)
    (hlam : lam ≠ 0) (hdt : dtau ≠ 0) (hg : 0 < gPerp.normSq)
    (hc : (1 + dtau ^ 2 * gSq) * c ^ 2 = 1)
    (hgrad : (∑ i ∈ S, w i * Quat.dot (Dphi i) (Dg i)) = -gSq)
    (hmu : 0 < mu) (hcP : 0 < cPoincare) (hb : 0 ≤ bMax)
    (hcLap : 0 < cLap) (hN : 1 ≤ N) :
    0 < ((Quat.smul (dtau * (1 - lam * dtau)) gPerp).add
      (Quat.smul dtau (Quat.smul (-1) gPerp))).normSq ∧
    (1 + dtau ^ 2 * gSq) *
      (∑ i ∈ S, w i * ((1 / 2 : ℝ) * (Quat.smul c ((Dphi i).add (Quat.smul dtau (Dg i)))).normSq)) =
      (∑ i ∈ S, w i * ((1 / 2 : ℝ) * (Dphi i).normSq)) - dtau * gSq +
      (1 / 2 : ℝ) * dtau ^ 2 * (∑ i ∈ S, w i * (Dg i).normSq) ∧
    0 < (mu / (mu + 4 * cPoincare ^ 2)) * (1 / (1 + cPoincare ^ 2 * bMax ^ 2)) :=
  ⟨(quat_operator_splitting_stationary_drift psiStar gPerp lam dtau hpsi htan hlam hdt hg).2.2.2.2,
   grid_retraction_energy_identity S w Dphi Dg c dtau gSq hc hgrad,
   (sobolev_preconditioned_mesh_independent_convergence mu cPoincare bMax cLap N
      hmu hcP hb hcLap hN).2.1⟩

#print axioms Quat.normSq_mul
#print axioms Quat.normSq_add_le_two
#print axioms hopfSpin_unit_sphere
#print axioms hopfSpin_left_expI_invariant
#print axioms hopfSpin_right_expI_corruption_normSq
#print axioms hopfSpin_quotient_diff_normSq
#print axioms quotient_state_dist_le_spin_and_phase
#print axioms trigReferenceLift_spec
#print axioms covariantDeriv_exact_decomposition
#print axioms covariantDeriv_pointwise_pythagorean_hbar
#print axioms covariantEnergy_grid_pythagorean
#print axioms quotient_covariantDeriv_identity
#print axioms quotient_deriv_normSq_le_covariant_and_spin
#print axioms wavefunction_deriv_diff_normSq_le
#print axioms discrete_forwardDiff_radial_and_hopfSpin_identity
#print axioms fiber_gauge_energy_decoupling
#print axioms sphere_chord_sq_le
#print axioms grid_mean_spin_le_fluctuation_of_second_moment_coercivity
#print axioms grid_mean_spin_le_fluctuation_of_centered_covariance
#print axioms trigLiftCovariance_coercive
#print axioms polynomialFieldSylvesterMinors_pos
#print axioms thin_vortex_tube_conditioning_scaling
#print axioms checkerboardForwardGradSq_classification
#print axioms APosterioriCertificate.certified_a_posteriori_bounds
#print axioms APosterioriCertificate.grid_same_run_a_posteriori_bounds
#print axioms APosterioriCertificate.certified_wavefunction_l2_bound
#print axioms APosterioriCertificate.grid_end_to_end_wavefunction_h1_certificate
#print axioms APosterioriCertificate.quantum_encoding_trace_dist_sq_le
#print axioms RationalSpinCovMatrix3.sylvesterPD_shiftDiag_imp_quadForm_ge
#print axioms RationalQLSCMCertificate.isValidB_sound
#print axioms covariantPotential_add_conj
#print axioms eqS85_spurious_drift_at_stationary
#print axioms eqS84Radicand_threshold
#print axioms eqS84_default_step_breakdown_witness
#print axioms left_gauge_velocity_shift
#print axioms left_solenoidal_energy_drop
#print axioms operator_splitting_vs_unsplit_stationary_drift
#print axioms quat_operator_splitting_stationary_drift
#print axioms geom_step_horizon_lt
#print axioms unsplit_linear_convergence
#print axioms covariant_energy_step_expansion
#print axioms grid_retraction_energy_identity
#print axioms sobolev_preconditioned_mesh_independent_convergence
#print axioms retraction_quadratic_energy_descent
#print axioms unsplit_retraction_linear_convergence_of_pl
#print axioms accuracy_target_certificate_of_energy_contraction
#print axioms QLSCMComplexityBudget.complexity_budget_spec

end Tests.QLSCMResidualConvergence
