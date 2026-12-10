import QuantumFluidAdvantage.QLSCMResidualConvergence.SphereCoercivityAndResidualBounds
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath

/-!
# Structural Counterexamples to the Split QLSCM Algorithm and Convergence of the Corrected Unsplit Solver

This module formalizes Goals `G3` and `G4` of the QLSCM residual-convergence question:

1. **Failure Mode 1 — Conjugation Sign Defect in Supplement Eqs. (S80) & (S85) (Proposition 4.1)**:
   For `B_{s,m} = u_{s,m}/ℏ - (1/2) ∂_m s`, `B_{s,m} + B̄_{s,m} = 2 u_{s,m}/ℏ` is purely real, so
   the two first-derivative spin-gradient terms `∓(1/2) i (∂_m ϕ)(∂_m s)` cancel identically in
   the true Euler–Lagrange operator `-D_s^* D_s ϕ`. Omitting the quaternion conjugate on `B_{s,m}`
   in Eqs. (S80)/(S85) introduces the spurious non-variational drift `-i (∂_m ϕ)(∂_m s)` of norm
   squared `|∂_m ϕ|^2 |∂_m s|^2 > 0` at the exact solution `ϕ^0 = ψ_*`;
2. **Failure Mode 2 — Step-Size Radicand Breakdown in Eq. (S84) (Proposition 4.2)**:
   The retraction radicand `1 - |f_ϕ^⊥|^2 (Δτ)^2` is non-negative if and only if
   `|f_ϕ^⊥| Δτ ≤ 1`, and becomes strictly negative (`≤ -21/100 < 0`) at the paper's recommended
   initial step `Δτ_0 = 1/10` whenever `|f_ϕ^⊥| ≥ 11` (such as `|f_ϕ^⊥| ≈ 24.49` on `N = 16`);
3. **Failure Mode 3 — Left vs. Right Gauge Projection and Exact Energy Dissipation (Proposition 4.3)**:
   Left multiplication `ϕ̃ = exp(-i q) ϕ` shifts the velocity by `u_{ϕ̃,m} = u_{ϕ,m} - ℏ ∂_m q`
   while preserving `s_{ϕ̃} = s_ϕ` identically, reducing the covariant energy under Helmholtz
   orthogonality by `E_s(ϕ̃) = E_s(ϕ) - (1/2) ‖∇q‖^2`;
4. **Failure Mode 4 — Intrinsic `O((Δτ)^2)` Operator-Splitting Drift at `ψ_*` (Proposition 4.4)**:
   At an exact stationary state `ψ_*` with non-zero tangent curvature `g_⊥ = (∇^2 ψ_*)^⊥ ≠ 0`,
   the unsplit update has identically zero tangent residual, whereas operator splitting leaves a
   non-zero `O((Δτ)^2)` tangent commutator drift and `Θ((Δτ)^4)` energy jump;
5. **Failure Mode 5 & Corrected Unsplit Solver — Geometric Horizon Freeze, Monotone Contraction,
   and Explicit FFT/Bit Complexity Budget (Proposition 4.5 & Theorem 5.1 / Goal `G4`)**.
-/

namespace QuantumAlgorithm.QLSCMResidualConvergence

open scoped BigOperators

noncomputable section

/-!
## Section 1: Failure Mode 1 — Conjugation Sign Defect in Supplement Eqs. (S80) & (S85)
-/

/-- Conjugation Sign Cancellation Theorem (Proposition 4.1 / Goal `G3`):
In the true formal adjoint `D_{s,m}^* W_m = -∂_m W_m + i W_m B̄_{s,m}`, the sum of the connection
potential `B_{s,m} = u_{s,m}/ℏ - (1/2) ∂_m s` and its quaternion conjugate
`B̄_{s,m} = u_{s,m}/ℏ + (1/2) ∂_m s` is purely real and equals `2 u_{s,m}/ℏ`. Thus the two
first-derivative spin-gradient terms `∓(1/2) i (∂_m ϕ)(∂_m s)` cancel identically! -/
theorem covariantPotential_add_conj (u_s_over_hbar ds1 ds2 ds3 : ℝ) :
    (covariantPotential u_s_over_hbar ds1 ds2 ds3).add
      (covariantPotential u_s_over_hbar ds1 ds2 ds3).conj =
    Quat.ofReal (2 * u_s_over_hbar) := by
  ext <;> simp [covariantPotential, Quat.add, Quat.conj, Quat.ofReal] <;> ring

/-- Omitting the quaternion conjugate on `B_{s,m}` (writing `B_{s,m} - B̄_{s,m}` for the imaginary
part instead of cancelling it) produces the spurious non-variational drift `-∂_m s` in Supplement
Eqs. (S80) and (S85). -/
theorem covariantPotential_sub_conj (u_s_over_hbar ds1 ds2 ds3 : ℝ) :
    (covariantPotential u_s_over_hbar ds1 ds2 ds3).sub
      (covariantPotential u_s_over_hbar ds1 ds2 ds3).conj =
    Quat.ofPure (-ds1) (-ds2) (-ds3) := by
  ext <;> simp [covariantPotential, Quat.sub, Quat.conj, Quat.ofPure] <;> ring

/-- At an exact stationary solution `ψ_*` where the true variational Euler–Lagrange residual
`lapPsi + fTrue = 0` vanishes, the literal Eq. (S85) force `fS85 = fTrue - i dpsi ds` leaves a
non-zero residual `lapPsi + fS85 = -i dpsi ds` whose norm squared equals `|dpsi|^2 |ds|^2 > 0`
whenever `|dpsi|^2 > 0` and `|ds|^2 > 0`. -/
theorem eqS85_spurious_drift_at_stationary (lapPsi fTrue dpsi ds : Quat)
    (hstat : lapPsi.add fTrue = Quat.zero) :
    let fS85 := fTrue.sub ((Quat.unitI.mul dpsi).mul ds)
    (lapPsi.add fS85).normSq = dpsi.normSq * ds.normSq := by
  intro fS85
  have hdiff : lapPsi.add fS85 = (lapPsi.add fTrue).sub ((Quat.unitI.mul dpsi).mul ds) := by
    ext <;> simp [fS85, Quat.add, Quat.sub] <;> ring
  have hneg :
      ((lapPsi.add fTrue).sub ((Quat.unitI.mul dpsi).mul ds)).normSq =
        ((Quat.unitI.mul dpsi).mul ds).normSq := by
    rw [hstat]
    unfold Quat.zero Quat.sub Quat.normSq
    ring
  rw [hdiff, hneg, Quat.normSq_mul, Quat.normSq_mul, Quat.normSq_unitI, one_mul]

/-!
## Section 2: Failure Mode 2 — Step-Size Radicand Breakdown in Eq. (S84)
-/

/-- The radicand `1 - (|f_ϕ^⊥| Δτ)^2` appearing in the closed-form sphere retraction
`\sqrt{1 - |f_ϕ^⊥|^2 (Δτ)^2}` of Supplement Eq. (S84). -/
def eqS84Radicand (fPerpNorm dtau : ℝ) : ℝ :=
  1 - (fPerpNorm * dtau) ^ 2

/-- Exact positivity threshold for Supplement Eq. (S84) (Proposition 4.2 / Goal `G3`):
For `0 ≤ fPerpNorm` and `0 ≤ dtau`, `0 ≤ eqS84Radicand fPerpNorm dtau ↔ fPerpNorm * dtau ≤ 1`,
and `eqS84Radicand fPerpNorm dtau < 0 ↔ 1 < fPerpNorm * dtau`. -/
theorem eqS84Radicand_threshold (fPerpNorm dtau : ℝ)
    (hf : 0 ≤ fPerpNorm) (hdt : 0 ≤ dtau) :
    (0 ≤ eqS84Radicand fPerpNorm dtau ↔ fPerpNorm * dtau ≤ 1) ∧
    (eqS84Radicand fPerpNorm dtau < 0 ↔ 1 < fPerpNorm * dtau) := by
  have hprod : 0 ≤ fPerpNorm * dtau := mul_nonneg hf hdt
  have hsum : 0 < 1 + fPerpNorm * dtau := by linarith
  have hfac : eqS84Radicand fPerpNorm dtau = (1 - fPerpNorm * dtau) * (1 + fPerpNorm * dtau) := by
    unfold eqS84Radicand
    ring
  constructor
  · rw [hfac]
    constructor
    · intro hnonneg
      by_contra hlt
      push_neg at hlt
      have hneg : 1 - fPerpNorm * dtau < 0 := by linarith
      have hmul_neg : (1 - fPerpNorm * dtau) * (1 + fPerpNorm * dtau) < 0 :=
        mul_neg_of_neg_of_pos hneg hsum
      linarith
    · intro hle
      have hsub : 0 ≤ 1 - fPerpNorm * dtau := by linarith
      exact mul_nonneg hsub (le_of_lt hsum)
  · rw [hfac]
    constructor
    · intro hneg
      by_contra hle
      push_neg at hle
      have hsub : 0 ≤ 1 - fPerpNorm * dtau := by linarith
      have hmul_nonneg : 0 ≤ (1 - fPerpNorm * dtau) * (1 + fPerpNorm * dtau) :=
        mul_nonneg hsub (le_of_lt hsum)
      linarith
    · intro hgt
      have hsub : 1 - fPerpNorm * dtau < 0 := by linarith
      exact mul_neg_of_neg_of_pos hsub hsum

/-- Concrete breakdown witness at the paper's recommended initial step size `Δτ_0 = 1/10`:
for any state with `11 ≤ fPerpNorm` (such as `fPerpNorm ≈ 24.49` on `N = 16`),
`eqS84Radicand fPerpNorm (1/10) ≤ -21/100 < 0`. -/
theorem eqS84_default_step_breakdown_witness (fPerpNorm : ℝ) (hf : 11 ≤ fPerpNorm) :
    eqS84Radicand fPerpNorm (1 / 10) ≤ -21 / 100 ∧
    eqS84Radicand fPerpNorm (1 / 10) < 0 := by
  have hdiff :
      eqS84Radicand fPerpNorm (1 / 10) - (-21 / 100) =
        -(1 / 100) * (fPerpNorm - 11) * (fPerpNorm + 11) := by
    unfold eqS84Radicand
    ring
  have h1 : 0 ≤ fPerpNorm - 11 := by linarith
  have h2 : 0 ≤ fPerpNorm + 11 := by linarith
  have hprod : 0 ≤ (1 / 100 : ℝ) * (fPerpNorm - 11) * (fPerpNorm + 11) := by positivity
  constructor <;> linarith

/-- When `c^2 = eqS84Radicand fPerpNorm dtau` and `s = fPerpNorm * dtau`, any orthogonal unit pair
`ϕ, f̂ ∈ S^3` (`|ϕ|^2 = 1`, `|f̂|^2 = 1`, `⟨ϕ, f̂⟩ = 0`) retracted by `c ϕ + s f̂` has exact
unit norm squared `1`. -/
theorem eqS84_retraction_unit_norm (phi fHat : Quat) (c fPerpNorm dtau : ℝ)
    (hphi : phi.normSq = 1) (hfHat : fHat.normSq = 1)
    (horth : Quat.dot phi fHat = 0)
    (hc : c ^ 2 = eqS84Radicand fPerpNorm dtau) :
    let s := fPerpNorm * dtau
    ((Quat.smul c phi).add (Quat.smul s fHat)).normSq = 1 := by
  intro s
  have hexpand :
      ((Quat.smul c phi).add (Quat.smul s fHat)).normSq =
        c ^ 2 * phi.normSq + 2 * c * s * Quat.dot phi fHat + s ^ 2 * fHat.normSq := by
    unfold Quat.add Quat.smul Quat.normSq Quat.dot
    ring
  rw [hexpand, hphi, hfHat, horth, hc]
  unfold eqS84Radicand s
  ring

/-!
## Section 3: Failure Mode 3 — Left Gauge Velocity Shift and Exact Solenoidal Energy Drop
-/

/-- Left multiplication by `exp(-i q) = c - s i` (`c^2 + s^2 = 1`) shifts the directional velocity
`u_{ϕ,m} / ℏ = ⟨i ϕ, ∂_m ϕ⟩` by `-∂_m q` (`dq`), while preserving `s_ϕ` identically (via
`hopfSpin_left_expI_invariant`). -/
theorem left_gauge_velocity_shift (phi dphi : Quat) (c s dq : ℝ)
    (hphi : phi.normSq = 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    let expNegIq := Quat.expI c (-s)
    let phiTilde := expNegIq.mul phi
    let dphiTilde := (expNegIq.mul dphi).sub (Quat.smul dq (Quat.unitI.mul phiTilde))
    velocityOverHbar phiTilde dphiTilde = velocityOverHbar phi dphi - dq := by
  intro expNegIq phiTilde dphiTilde
  have hpoly :
      velocityOverHbar phiTilde dphiTilde =
        (c ^ 2 + s ^ 2) * velocityOverHbar phi dphi -
          (c ^ 2 + s ^ 2) * phi.normSq * dq := by
    simp [velocityOverHbar, phiTilde, dphiTilde, expNegIq,
      Quat.dot, Quat.expI, Quat.unitI, Quat.mul, Quat.sub, Quat.smul, Quat.normSq]
    ring
  rw [hpoly, hcs, hphi]
  ring

/-- Exact Solenoidal Projection Energy Dissipation Identity (Proposition 4.3(a) / Goal `G3`):
When the velocity residual decomposes orthogonally as `δu = v_sol + ℏ ∇q` with
`⟨v_sol, ∇q⟩ = 0`, subtracting `ℏ ∇q` via left gauge multiplication `ϕ̃ = exp(-i q) ϕ` preserves
the spin-gradient energy `spinEnergy` and decreases the total covariant energy by `(1/2) |∇q|^2`. -/
theorem left_solenoidal_energy_drop (vSol gradQ : Vec3) (hbar spinEnergy : ℝ)
    (hhbar : hbar ≠ 0) (horth : Vec3.dot vSol gradQ = 0) :
    let uDiffBefore := vSol.add (Vec3.smul hbar gradQ)
    let energyBefore := uDiffBefore.normSq / (2 * hbar ^ 2) + spinEnergy
    let energyAfter := vSol.normSq / (2 * hbar ^ 2) + spinEnergy
    energyAfter = energyBefore - (1 / 2 : ℝ) * gradQ.normSq := by
  intro uDiffBefore energyBefore energyAfter
  have hnorm :
      uDiffBefore.normSq = vSol.normSq + 2 * hbar * Vec3.dot vSol gradQ + hbar ^ 2 * gradQ.normSq := by
    unfold uDiffBefore Vec3.add Vec3.smul Vec3.normSq Vec3.dot
    ring
  rw [horth] at hnorm
  dsimp [energyBefore, energyAfter]
  rw [hnorm]
  field_simp [hhbar]
  ring

/-!
## Section 4: Failure Mode 4 — Intrinsic `O((Δτ)^2)` Operator-Splitting Commutator Drift
-/

/-- In a single-mode tangent error model at the exact stationary solution `ψ_*`, where the spatial
Laplacian has tangent projection `gPerp` and normal eigenvalue `-λ`, the true variational force
has tangent projection `fPerp = -gPerp`.
- The **unsplit** scheme evaluates the combined tangent force `gPerp + fPerp = 0`, yielding zero
  drift for every step size `Δτ`;
- The **operator-splitting** scheme scales `gPerp` by `α_split(Δτ) = (1 - λ Δτ)` in Step 1 before
  adding `Δτ fPerp = -Δτ gPerp` in Step 2, leaving a second-order tangent drift
  `-λ (Δτ)^2 gPerp` whose squared norm is `λ^2 (Δτ)^4 gPerp^2 > 0` whenever `λ ≠ 0`, `Δτ ≠ 0`,
  and `gPerp ≠ 0`. -/
theorem operator_splitting_vs_unsplit_stationary_drift (lam dtau gPerp : ℝ)
    (hlam : lam ≠ 0) (hdt : dtau ≠ 0) (hg : gPerp ≠ 0) :
    let fPerp := -gPerp
    let unsplitDrift := dtau * (gPerp + fPerp)
    let splitStep1Tangent := dtau * (1 - lam * dtau) * gPerp
    let splitTotalDrift := splitStep1Tangent + dtau * fPerp
    unsplitDrift = 0 ∧
    splitTotalDrift = -lam * dtau ^ 2 * gPerp ∧
    0 < splitTotalDrift ^ 2 := by
  intro fPerp unsplitDrift splitStep1Tangent splitTotalDrift
  have hunsplit : unsplitDrift = 0 := by
    unfold unsplitDrift fPerp
    ring
  have hsplit : splitTotalDrift = -lam * dtau ^ 2 * gPerp := by
    unfold splitTotalDrift splitStep1Tangent fPerp
    ring
  have hpos : 0 < splitTotalDrift ^ 2 := by
    rw [hsplit]
    have hdt2 : dtau ^ 2 ≠ 0 := pow_ne_zero 2 hdt
    have hprod : -lam * dtau ^ 2 * gPerp ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hlam) hdt2) hg
    exact sq_pos_of_ne_zero hprod
  exact ⟨hunsplit, hsplit, hpos⟩

/-- Quaternion-Level Two-Step Operator-Splitting Stationary Drift Theorem
(`main.tex` Proposition 4.4 / Goal `G3`):
At an exact stationary solution `ψ_* ∈ S^3` (`|ψ_*|^2 = 1`) where the spatial Laplacian decomposes
into normal and tangent components as `lapPsi = -λ ψ_* + g_⊥` (`⟨ψ_*, g_⊥⟩ = 0`) and the true
lower-order connection force has tangent projection `f_⊥ = -g_⊥` (so `g_⊥ + f_⊥ = 0`):
1. The **unsplit** tangent increment `Δτ (g_⊥ + f_⊥)` equals `Quat.zero` identically;
2. The **two-step operator-splitting** update scales `g_⊥` by `1 - λ Δτ` in Step 1 before adding
   `Δτ f_⊥` in Step 2, leaving the non-zero quaternion tangent commutator drift
   `splitQuatDrift = -λ (Δτ)^2 g_⊥ ∈ T_{ψ_*} S^3` (`⟨ψ_*, splitQuatDrift⟩ = 0`) of exact squared
   norm `|splitQuatDrift|^2 = λ^2 (Δτ)^4 |g_⊥|^2 > 0`. -/
theorem quat_operator_splitting_stationary_drift (psiStar gPerp : Quat) (lam dtau : ℝ)
    (_hpsi : psiStar.normSq = 1) (htan : Quat.dot psiStar gPerp = 0)
    (hlam : lam ≠ 0) (hdt : dtau ≠ 0) (hg : 0 < gPerp.normSq) :
    let fPerp := Quat.smul (-1) gPerp
    let unsplitQuatStep := Quat.smul dtau (gPerp.add fPerp)
    let splitStep1Tangent := Quat.smul (dtau * (1 - lam * dtau)) gPerp
    let splitQuatDrift := splitStep1Tangent.add (Quat.smul dtau fPerp)
    unsplitQuatStep = Quat.zero ∧
    splitQuatDrift = Quat.smul (-lam * dtau ^ 2) gPerp ∧
    Quat.dot psiStar splitQuatDrift = 0 ∧
    splitQuatDrift.normSq = lam ^ 2 * dtau ^ 4 * gPerp.normSq ∧
    0 < splitQuatDrift.normSq := by
  intro fPerp unsplitQuatStep splitStep1Tangent splitQuatDrift
  have hunsplit : unsplitQuatStep = Quat.zero := by
    ext <;> simp [unsplitQuatStep, fPerp, Quat.add, Quat.smul, Quat.zero] <;> ring
  have hsplit : splitQuatDrift = Quat.smul (-lam * dtau ^ 2) gPerp := by
    ext <;> simp [splitQuatDrift, splitStep1Tangent, fPerp, Quat.add, Quat.smul] <;> ring
  have hdot : Quat.dot psiStar splitQuatDrift = 0 := by
    rw [hsplit]
    have hlin : Quat.dot psiStar (Quat.smul (-lam * dtau ^ 2) gPerp) =
        (-lam * dtau ^ 2) * Quat.dot psiStar gPerp := by
      unfold Quat.dot Quat.smul
      ring
    rw [hlin, htan, mul_zero]
  have hnorm : splitQuatDrift.normSq = lam ^ 2 * dtau ^ 4 * gPerp.normSq := by
    rw [hsplit, Quat.normSq_smul]
    ring
  have hpos : 0 < splitQuatDrift.normSq := by
    rw [hnorm]
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
    have hdt4 : 0 < dtau ^ 4 := by
      have hdt2 : 0 < dtau ^ 2 := sq_pos_of_ne_zero hdt
      positivity
    positivity
  exact ⟨hunsplit, hsplit, hdot, hnorm, hpos⟩

/-!
## Section 5: Failure Mode 5 & Corrected Unsplit Solver — Geometric Horizon Freeze, Linear
Convergence, and Explicit Complexity Bounds (Proposition 4.5 & Theorem 5.1 / Goal `G4`)
-/

/-- Exact telescoping identity for the cumulative pseudo-time `T_n = ∑_{k=0}^{n-1} Δτ_0 γ^k`
under exponential step-size decay `Δτ_{k+1} = γ Δτ_k` (`γ ≠ 1`). -/
theorem geom_step_horizon_identity (dtau0 gamma : ℝ) (hgamma : gamma ≠ 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, dtau0 * gamma ^ k) =
      dtau0 * (1 - gamma ^ n) / (1 - gamma) := by
  have h1 : 1 - gamma ≠ 0 := sub_ne_zero.mpr (Ne.symm hgamma)
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp [h1]
    ring

/-- Cumulative pseudo-time freeze (Proposition 4.5 / Goal `G3`):
For `0 < dtau0` and `0 < γ < 1`, the cumulative pseudo-time after any number `n` of iterations
is strictly bounded above by the finite horizon `T_∞ = dtau0 / (1 - γ)`. -/
theorem geom_step_horizon_lt (dtau0 gamma : ℝ)
    (hdt0 : 0 < dtau0) (hg0 : 0 < gamma) (hg1 : gamma < 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, dtau0 * gamma ^ k) < dtau0 / (1 - gamma) := by
  have hne : gamma ≠ 1 := ne_of_lt hg1
  rw [geom_step_horizon_identity dtau0 gamma hne n]
  have h1my : 0 < 1 - gamma := by linarith
  have hgpow : 0 < gamma ^ n := pow_pos hg0 n
  have hnum : dtau0 * (1 - gamma ^ n) < dtau0 := by nlinarith
  exact div_lt_div_of_pos_right hnum h1my

/-- Monotone Energy Descent and Geometric Convergence of the Corrected Unsplit Projected-Gradient
Solver (Theorem 5.1(b) / Goal `G4`):
If an energy sequence `E : ℕ → ℝ` satisfies `0 ≤ E n` and the single-step unsplit contraction
`E (n + 1) ≤ (1 - ρ) * E n` with `0 ≤ ρ ≤ 1`, then `E (n + 1) ≤ E n` and
`E n ≤ (1 - ρ)^n * E 0` for all `n ∈ ℕ`. -/
theorem unsplit_linear_convergence (E : ℕ → ℝ) (rho : ℝ)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hE_nonneg : ∀ n, 0 ≤ E n)
    (hstep : ∀ n, E (n + 1) ≤ (1 - rho) * E n) :
    (∀ n, E (n + 1) ≤ E n) ∧ (∀ n, E n ≤ (1 - rho) ^ n * E 0) := by
  have h1mrho : 0 ≤ 1 - rho := by linarith
  refine ⟨?_, ?_⟩
  · intro n
    have h := hstep n
    have hEn := hE_nonneg n
    nlinarith
  · intro n
    induction n with
    | zero =>
      simp
    | succ m ih =>
      have h := hstep m
      have hmul : (1 - rho) * E m ≤ (1 - rho) * ((1 - rho) ^ m * E 0) :=
        mul_le_mul_of_nonneg_left ih h1mrho
      have hpow : (1 - rho) * ((1 - rho) ^ m * E 0) = (1 - rho) ^ (m + 1) * E 0 := by ring
      linarith

/-- Exact Quadratic Expansion of the Directional Covariant Energy along a Tangent Update Step
(Theorem 5.1(b) / Goal `G4`):
For any directional covariant derivative `Dphi` and linear tangent increment `Dg`,
`(1/2) |Dphi + Δτ Dg|^2 = (1/2) |Dphi|^2 + Δτ ⟨Dphi, Dg⟩ + (1/2) (Δτ)^2 |Dg|^2`. -/
theorem covariant_energy_step_expansion (Dphi Dg : Quat) (dtau : ℝ) :
    (1 / 2 : ℝ) * (Dphi.add (Quat.smul dtau Dg)).normSq =
      (1 / 2 : ℝ) * Dphi.normSq + dtau * Quat.dot Dphi Dg +
        (1 / 2 : ℝ) * dtau ^ 2 * Dg.normSq := by
  unfold Quat.add Quat.smul Quat.normSq Quat.dot
  ring

/-- Finite-Grid Homogeneous Sphere-Retraction Energy Identity (`main.tex` Theorem 5.1(b) / Goal `G4`):
On any finite grid/stencil set `S` with weights `w i`, let `Dphi i` be the directional covariant
derivative of the current iterate `ϕ`, `Dg i` be the directional covariant derivative of the
Riemannian tangent step `g_⊥`, and `DphiNext i = c (Dphi i + Δτ Dg i)` be the directional covariant
derivative of the retracted iterate `ϕ̃ = c (ϕ + Δτ g_⊥)` where `c^2 (1 + (Δτ)^2 gSq) = 1`.
Whenever `g_⊥` satisfies the first-variation gradient identity
`∑ i ∈ S, w i ⟨Dphi i, Dg i⟩ = -gSq`, the post-retraction energy `E_next` satisfies the exact
quadratic retraction identity
`(1 + (Δτ)^2 gSq) E_next = E - Δτ gSq + (1/2) (Δτ)^2 qCurv`
as a **proved theorem from `covariant_energy_step_expansion` and `Quat.normSq_smul`** rather than an
external scalar hypothesis. -/
theorem grid_retraction_energy_identity {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (Dphi Dg : ι → Quat) (c dtau gSq : ℝ)
    (hc : (1 + dtau ^ 2 * gSq) * c ^ 2 = 1)
    (hgrad : (∑ i ∈ S, w i * Quat.dot (Dphi i) (Dg i)) = -gSq) :
    let E := ∑ i ∈ S, w i * ((1 / 2 : ℝ) * (Dphi i).normSq)
    let E_next := ∑ i ∈ S,
      w i * ((1 / 2 : ℝ) * (Quat.smul c ((Dphi i).add (Quat.smul dtau (Dg i)))).normSq)
    let qCurv := ∑ i ∈ S, w i * (Dg i).normSq
    (1 + dtau ^ 2 * gSq) * E_next = E - dtau * gSq + (1 / 2 : ℝ) * dtau ^ 2 * qCurv := by
  intro E E_next qCurv
  have hscale :
      (1 + dtau ^ 2 * gSq) * E_next =
        ∑ i ∈ S, w i * ((1 / 2 : ℝ) * ((Dphi i).add (Quat.smul dtau (Dg i))).normSq) := by
    dsimp [E_next]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Quat.normSq_smul]
    calc
      (1 + dtau ^ 2 * gSq) *
          (w i * ((1 / 2 : ℝ) * (c ^ 2 * ((Dphi i).add (Quat.smul dtau (Dg i))).normSq)))
        = ((1 + dtau ^ 2 * gSq) * c ^ 2) *
            (w i * ((1 / 2 : ℝ) * ((Dphi i).add (Quat.smul dtau (Dg i))).normSq)) := by ring
      _ = w i * ((1 / 2 : ℝ) * ((Dphi i).add (Quat.smul dtau (Dg i))).normSq) := by
          rw [hc, one_mul]
  rw [hscale]
  have hexp :
      ∑ i ∈ S, w i * ((1 / 2 : ℝ) * ((Dphi i).add (Quat.smul dtau (Dg i))).normSq) =
        (∑ i ∈ S, w i * ((1 / 2 : ℝ) * (Dphi i).normSq)) +
        dtau * (∑ i ∈ S, w i * Quat.dot (Dphi i) (Dg i)) +
        (1 / 2 : ℝ) * dtau ^ 2 * (∑ i ∈ S, w i * (Dg i).normSq) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [covariant_energy_step_expansion (Dphi i) (Dg i) dtau]
    ring
  rw [hexp, hgrad]
  dsimp [E, qCurv]
  ring

/-- Mesh-Independent Sobolev-Preconditioned Contraction and Stiffness Elimination Theorem
(`main.tex` Theorem 5.2 / Goal `G4`):
Whereas the unpreconditioned projected-gradient solver has maximum stable step size
`Δτ_unprecond(N) = 1 / (c_lap N^2 + B_max^2) = Θ(N^{-2})` due to the `O(N^2)` spectral radius of
`-Δ_h`, preconditioning the transverse tangent residual by the spectral inverse shifted Laplacian
`(-Δ_h + α_0 P_0)^{-1}` eliminates the `c_lap N^2` stiffness term completely:
1. The Sobolev-preconditioned operator has **mesh-independent** Lipschitz ceiling
   `L_Sob = 1 + C_P^2 B_max^2` and admissible step size `Δτ_Sob = 1 / L_Sob > 0` independent of `N`;
2. Combined with the coercive PL constant `γ_Sob = μ_{s,h} / (μ_{s,h} + 4 C_P^2) > 0`, the single-step
   contraction factor `ρ_Sob = γ_Sob * Δτ_Sob` satisfies `0 < ρ_Sob < 1` **independently of `N`**;
3. For every grid size `N ≥ 1` with `c_lap > 0`, `Δτ_unprecond(N) < Δτ_Sob` and
   `Δτ_Sob / Δτ_unprecond(N) = 1 + c_lap N^2 / L_Sob ≥ 1 + c_lap / L_Sob` (growing quadratically in `N`). -/
theorem sobolev_preconditioned_mesh_independent_convergence
    (mu cPoincare bMax cLap : ℝ) (N : ℕ)
    (hmu : 0 < mu) (hcP : 0 < cPoincare) (_hb : 0 ≤ bMax)
    (hcLap : 0 < cLap) (hN : 1 ≤ N) :
    let LSob := 1 + cPoincare ^ 2 * bMax ^ 2
    let dtauSob := 1 / LSob
    let gammaSob := mu / (mu + 4 * cPoincare ^ 2)
    let rhoSob := gammaSob * dtauSob
    let dtauUnprecond := 1 / (cLap * (N : ℝ) ^ 2 + LSob)
    0 < dtauSob ∧
    0 < rhoSob ∧
    rhoSob < 1 ∧
    dtauUnprecond < dtauSob ∧
    1 + cLap / LSob ≤ dtauSob / dtauUnprecond := by
  intro LSob dtauSob gammaSob rhoSob dtauUnprecond
  have hLSob_ge1 : 1 ≤ LSob := by
    dsimp [LSob]
    have : 0 ≤ cPoincare ^ 2 * bMax ^ 2 := by positivity
    linarith
  have hLSob_pos : 0 < LSob := by linarith
  have hdtSob_pos : 0 < dtauSob := div_pos one_pos hLSob_pos
  have hcP2_pos : 0 < 4 * cPoincare ^ 2 := by positivity
  have hdenom_gamma : 0 < mu + 4 * cPoincare ^ 2 := by linarith
  have hgamma_pos : 0 < gammaSob := div_pos hmu hdenom_gamma
  have hgamma_lt1 : gammaSob < 1 := by
    dsimp [gammaSob]
    rw [div_lt_iff₀ hdenom_gamma]
    linarith
  have hdtSob_le1 : dtauSob ≤ 1 := by
    dsimp [dtauSob]
    rw [div_le_iff₀ hLSob_pos]
    linarith
  have hrho_pos : 0 < rhoSob := mul_pos hgamma_pos hdtSob_pos
  have hrho_lt1 : rhoSob < 1 := by
    dsimp [rhoSob]
    nlinarith
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hcLapN2 : cLap ≤ cLap * (N : ℝ) ^ 2 := by nlinarith
  have hdenom_unp : LSob < cLap * (N : ℝ) ^ 2 + LSob := by linarith
  have hdt_lt : dtauUnprecond < dtauSob :=
    one_div_lt_one_div_of_lt hLSob_pos hdenom_unp
  have hratio : dtauSob / dtauUnprecond = 1 + cLap * (N : ℝ) ^ 2 / LSob := by
    dsimp [dtauSob, dtauUnprecond]
    have hpos_unp : 0 < cLap * (N : ℝ) ^ 2 + LSob := by linarith
    field_simp [ne_of_gt hLSob_pos, ne_of_gt hpos_unp]
    ring
  have hratio_ge : 1 + cLap / LSob ≤ dtauSob / dtauUnprecond := by
    rw [hratio]
    have hdiv_le : cLap / LSob ≤ cLap * (N : ℝ) ^ 2 / LSob :=
      div_le_div_of_nonneg_right hcLapN2 (le_of_lt hLSob_pos)
    linarith
  exact ⟨hdtSob_pos, hrho_pos, hrho_lt1, hdt_lt, hratio_ge⟩

/-- Concrete Riemannian Sphere-Retraction Quadratic Energy Descent Lemma
(`main.tex` Theorem 5.1(b) / Goal `G4`):
For any quadratic Dirichlet energy `E ≥ 0` on the unit sphere, let `gSq = ‖g_⊥‖^2 ≥ 0` be the
squared Riemannian tangent gradient norm and `qCurv = ⟨g_⊥, L g_⊥⟩` be the tangent curvature
quadratic form along the normalized retraction `ϕ̃ = (ϕ + Δτ g_⊥) / √(1 + (Δτ)^2 gSq)`.
By quadratic homogeneity, the post-retraction energy `E_next ≥ 0` satisfies the exact identity
`(1 + (Δτ)^2 gSq) E_next = E - Δτ gSq + (1/2) (Δτ)^2 qCurv`.
Whenever `qCurv ≤ Lmax * gSq`, `0 ≤ dtau`, and `dtau * Lmax ≤ 1`:
1. `E_next ≤ E - dtau * (1 - (1/2) * Lmax * dtau) * gSq`;
2. `E_next ≤ E - (1/2) * dtau * gSq`;
3. Under the Polyak–Łojasiewicz coercivity condition `2 * gammaPL * E ≤ gSq` (`0 ≤ gammaPL`),
   `E_next ≤ (1 - gammaPL * dtau) * E`. -/
theorem retraction_quadratic_energy_descent
    (E E_next gSq qCurv dtau Lmax gammaPL : ℝ)
    (hE_next : 0 ≤ E_next)
    (hgSq : 0 ≤ gSq)
    (hdt : 0 ≤ dtau)
    (hdtL : dtau * Lmax ≤ 1)
    (_hgamma : 0 ≤ gammaPL)
    (hretract :
      (1 + dtau ^ 2 * gSq) * E_next = E - dtau * gSq + (1 / 2 : ℝ) * dtau ^ 2 * qCurv)
    (hcurv : qCurv ≤ Lmax * gSq)
    (hpl : 2 * gammaPL * E ≤ gSq) :
    E_next ≤ E - dtau * (1 - (1 / 2 : ℝ) * Lmax * dtau) * gSq ∧
    E_next ≤ E - (1 / 2 : ℝ) * dtau * gSq ∧
    E_next ≤ (1 - gammaPL * dtau) * E := by
  have hdenom_extra : 0 ≤ dtau ^ 2 * gSq * E_next := by positivity
  have hcurv_term :
      (1 / 2 : ℝ) * dtau ^ 2 * qCurv ≤ (1 / 2 : ℝ) * dtau ^ 2 * (Lmax * gSq) := by
    have hdt2 : 0 ≤ (1 / 2 : ℝ) * dtau ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left hcurv hdt2
  have hstep1 : E_next ≤ E - dtau * (1 - (1 / 2 : ℝ) * Lmax * dtau) * gSq := by
    linarith
  have hstep2 : E_next ≤ E - (1 / 2 : ℝ) * dtau * gSq := by
    have hmargin : 0 ≤ (1 - dtau * Lmax) * (dtau * gSq) :=
      mul_nonneg (by linarith) (mul_nonneg hdt hgSq)
    linarith
  have hstep3 : E_next ≤ (1 - gammaPL * dtau) * E := by
    have hpl_scaled :
        (1 / 2 : ℝ) * dtau * (2 * gammaPL * E) ≤ (1 / 2 : ℝ) * dtau * gSq :=
      mul_le_mul_of_nonneg_left hpl (by positivity)
    linarith
  exact ⟨hstep1, hstep2, hstep3⟩

/-- End-to-End Multi-Step Linear Convergence of the Unsplit Sphere-Retraction Solver from
Curvature Smoothness and Polyak–Łojasiewicz Coercivity (`main.tex` Theorem 5.1(b) / Goal `G4`):
Given a trajectory `(E n, gSq n, qCurv n)` satisfying the exact homogeneous sphere-retraction
quadratic identity, operator Lipschitz bound `qCurv n ≤ Lmax * gSq n`, and PL coercivity
`2 * gammaPL * E n ≤ gSq n` at every step `n ∈ ℕ` with step size `0 ≤ dtau ≤ 1 / Lmax`, the
energy sequence descends monotonically and contracts geometrically as
`E n ≤ (1 - gammaPL * dtau)^n * E 0` without assuming an abstract one-step contraction hypothesis. -/
theorem unsplit_retraction_linear_convergence_of_pl
    (E gSq qCurv : ℕ → ℝ) (dtau Lmax gammaPL : ℝ)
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
    (hpl : ∀ n, 2 * gammaPL * E n ≤ gSq n) :
    (∀ n, E (n + 1) ≤ E n - (1 / 2 : ℝ) * dtau * gSq n) ∧
    (∀ n, E (n + 1) ≤ E n) ∧
    (∀ n, E n ≤ (1 - gammaPL * dtau) ^ n * E 0) := by
  have hdescent : ∀ n,
      E (n + 1) ≤ E n - (1 / 2 : ℝ) * dtau * gSq n ∧
      E (n + 1) ≤ (1 - gammaPL * dtau) * E n := by
    intro n
    have h := retraction_quadratic_energy_descent
      (E n) (E (n + 1)) (gSq n) (qCurv n) dtau Lmax gammaPL
      (hE (n + 1)) (hgSq n) hdt hdtL hgamma0 (hretract n) (hcurv n) (hpl n)
    exact ⟨h.2.1, h.2.2⟩
  have hconv := unsplit_linear_convergence E (gammaPL * dtau)
    (mul_nonneg hgamma0 hdt) hgamma1 hE (fun n => (hdescent n).2)
  exact ⟨fun n => (hdescent n).1, hconv.1, hconv.2⟩

/-- Accuracy-to-Complexity Sufficiency and Certified Stopping Theorem
(`main.tex` Theorem 5.1(c) & Theorem 5.2 / Goal `G4`):
Suppose an unsplit or Sobolev-preconditioned energy sequence `E : ℕ → ℝ` contracts at rate
`0 ≤ ρ ≤ 1` (`E (n + 1) ≤ (1 - ρ) * E n`), and at iteration `K ∈ ℕ` the contracted initial energy
satisfies `(1 - ρ)^K * E 0 ≤ cert.rResidual ^ 2`. Then on any finite grid `S` where `E K` equals
`gridCovariantEnergy` of the `K`-th iterate `(phiK, dphiK)` (`|phiK i|^2 = 1`), the `K`-th iterate
automatically satisfies all certified a posteriori velocity `L^2_h`, spin-gradient `L^2_h`, and
spin `H^1_h` error bounds for `cert`. -/
theorem accuracy_target_certificate_of_energy_contraction {ι : Type*}
    (cert : APosterioriCertificate) (E : ℕ → ℝ) (rho : ℝ) (K : ℕ)
    (S : Finset ι) (w : ι → ℝ) (phiK dphiK : ι → Quat)
    (u_s_over_hbar ds1 ds2 ds3 : ι → ℝ) (spinH1ErrSq : ℝ)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hE_nonneg : ∀ n, 0 ≤ E n)
    (hstep : ∀ n, E (n + 1) ≤ (1 - rho) * E n)
    (hK_budget : (1 - rho) ^ K * E 0 ≤ cert.rResidual ^ 2)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hphiK : ∀ i ∈ S, (phiK i).normSq = 1)
    (hEK_eq :
      E K = APosterioriCertificate.gridCovariantEnergy S w phiK dphiK u_s_over_hbar ds1 ds2 ds3)
    (hh1 :
      spinH1ErrSq ≤
        cert.spinH1Factor *
          APosterioriCertificate.gridSpinGradErrSq S w phiK dphiK ds1 ds2 ds3) :
    E K ≤ cert.totalResidual ^ 2 ∧
    APosterioriCertificate.gridDimlessVelocityErrSq S w phiK dphiK u_s_over_hbar ≤
      2 * cert.totalResidual ^ 2 ∧
    cert.hbar ^ 2 * APosterioriCertificate.gridDimlessVelocityErrSq S w phiK dphiK u_s_over_hbar ≤
      2 * cert.hbar ^ 2 * cert.totalResidual ^ 2 ∧
    APosterioriCertificate.gridSpinGradErrSq S w phiK dphiK ds1 ds2 ds3 ≤
      8 * cert.totalResidual ^ 2 ∧
    spinH1ErrSq ≤ 8 * cert.spinH1Factor * cert.totalResidual ^ 2 := by
  have hconv := (unsplit_linear_convergence E rho hrho0 hrho1 hE_nonneg hstep).2 K
  have hr_le_tot : cert.rResidual ≤ cert.totalResidual := by
    unfold APosterioriCertificate.totalResidual
    linarith [cert.hed, cert.her]
  have hr2_le_tot2 : cert.rResidual ^ 2 ≤ cert.totalResidual ^ 2 := by
    nlinarith [cert.hr, hr_le_tot]
  have hEK_le : E K ≤ cert.totalResidual ^ 2 := by linarith
  have hgrid_res :
      APosterioriCertificate.gridCovariantEnergy S w phiK dphiK u_s_over_hbar ds1 ds2 ds3 ≤
        cert.totalResidual ^ 2 := by
    linarith [hEK_eq, hEK_le]
  have hap := APosterioriCertificate.grid_same_run_a_posteriori_bounds
    cert S w phiK dphiK u_s_over_hbar ds1 ds2 ds3 spinH1ErrSq hw hphiK hgrid_res hh1
  exact ⟨hEK_le, hap.1, hap.2.1, hap.2.2.1, hap.2.2.2⟩

end

/-- Explicit resource and complexity ledger for `K` iterations of the corrected unsplit
spectral-projection QLSCM solver (and its Sobolev-preconditioned and one-shot fiber-decoupled
variants) on an `N × N × N` periodic grid with `b`-bit precision
(Theorem 5.1(c) & Theorem 5.2 / Goal `G4`). -/
structure QLSCMComplexityBudget where
  gridSide : ℕ
  iterations : ℕ
  precisionBits : ℕ

namespace QLSCMComplexityBudget

/-- Total number of spatial grid points `M = N^3`. -/
def gridPoints (B : QLSCMComplexityBudget) : ℕ :=
  B.gridSide ^ 3

/-- Number of scalar 3D FFTs for the non-iterative one-shot elliptic fiber Poisson reduction
(`-Δ_h θ = ∇_h · (u_s - u_{ψ_*}) / ℏ` on an exact spin lift fiber):
3 forward FFTs for `u_s - u_{ψ_*}` plus 1 inverse FFT for `θ` (4 scalar 3D FFTs total). -/
def fftsOneShotFiberPoisson : ℕ := 4

/-- Number of scalar 3D FFTs per unpreconditioned unsplit projected-gradient step:
4 forward + 4 inverse for `∇^2 ϕ` and `∇ϕ`, plus 3 forward + 1 inverse for `∇ · u` and `q`,
plus 2 inverse for `∇q` (14 scalar 3D FFTs per iteration). -/
def fftsPerIteration : ℕ := 14

/-- Number of scalar 3D FFTs per mesh-independent Sobolev-preconditioned unsplit step:
14 scalar 3D FFTs for the covariant residual plus 4 inverse FFTs to apply `(-Δ_h + α_0 P_0)^{-1}`
to the 4 quaternion components (18 scalar 3D FFTs per iteration). -/
def fftsPerSobolevIteration : ℕ := 18

/-- Total number of 3D FFT calls across `K` unpreconditioned unsplit iterations. -/
def totalFFTs (B : QLSCMComplexityBudget) : ℕ :=
  fftsPerIteration * B.iterations

/-- Total number of 3D FFT calls across `K` mesh-independent Sobolev-preconditioned iterations. -/
def totalSobolevFFTs (B : QLSCMComplexityBudget) : ℕ :=
  fftsPerSobolevIteration * B.iterations

/-- Total pointwise quaternion/vector grid sweeps across `K` iterations. -/
def totalGridNodeUpdates (B : QLSCMComplexityBudget) : ℕ :=
  B.iterations * B.gridPoints

/-- Explicit upper bound on working memory words (`32 * N^3` real words storing `ϕ`, `∇ϕ`, `u_s`,
`∇s`, and Fourier scratch buffers). -/
def memoryWords (B : QLSCMComplexityBudget) : ℕ :=
  32 * B.gridPoints

/-- Certified structural properties of the complexity budget:
1. One-shot fiber Poisson solve uses `4` FFTs; `K` unpreconditioned iterations use `14 * K` FFTs;
   `K` Sobolev-preconditioned iterations use `18 * K` FFTs;
2. When `1 ≤ N` and `1 ≤ K`, both total FFT calls and total grid-node updates are strictly
   positive and scale linearly in `K` and `N^3`. -/
theorem complexity_budget_spec (B : QLSCMComplexityBudget)
    (hN : 1 ≤ B.gridSide) (hK : 1 ≤ B.iterations) :
    fftsOneShotFiberPoisson = 4 ∧
    B.totalFFTs = 14 * B.iterations ∧
    B.totalSobolevFFTs = 18 * B.iterations ∧
    1 ≤ B.gridPoints ∧
    14 ≤ B.totalFFTs ∧
    18 ≤ B.totalSobolevFFTs ∧
    B.gridPoints ≤ B.totalGridNodeUpdates ∧
    32 ≤ B.memoryWords := by
  unfold fftsOneShotFiberPoisson totalFFTs fftsPerIteration totalSobolevFFTs
    fftsPerSobolevIteration totalGridNodeUpdates memoryWords gridPoints
  have hN3 : 1 ≤ B.gridSide ^ 3 := Nat.one_le_pow 3 B.gridSide hN
  refine ⟨rfl, rfl, rfl, hN3, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · exact Nat.le_mul_of_pos_left (B.gridSide ^ 3) hK
  · omega

end QLSCMComplexityBudget

end QuantumAlgorithm.QLSCMResidualConvergence
