import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Quaternionic Covariant Decomposition, Orthogonal Pythagorean Identity, and Hopf-Quotient Geometry

This module formalizes Goal `G1` of the QLSCM residual-convergence question ("Certified Residual Bounds and
Convergence Costs for QLSCM"):

1. Explicit Hamilton quaternion algebra `Quat` over `ℝ` (`1, i, j, k`), conjugation, Euclidean
   inner product, norm-squared multiplicativity `|p q|^2 = |p|^2 |q|^2`, and left/right unit-norm
   isometry;
2. The `S^3 → S^2` Hopf spin map `s_ϕ = ϕ̄ i ϕ`, proving that `s_ϕ` is always purely imaginary
   (`(hopfSpin ϕ).re = 0`), satisfies `|s_ϕ|^2 = |ϕ|^4` (hence maps `S^3` into `S^2`), is
   preserved identically under **left** `U(1)_i` gauge transformations `ϕ ↦ exp(-i q) ϕ`, and is
   corrupted under **right** `U(1)_i` multiplication `ϕ ↦ ϕ exp(-i q)` (Supplement Eq. (S88)) by
   `|s_{ϕ exp(-i q)} - s_ϕ|^2 = 4 sin^2(q) (s_{ϕ,j}^2 + s_{ϕ,k}^2)`;
3. The Hopf-quotient commutator and transverse distance identity: for `q = q_+ + q_-` in
   `ℂ_i ⊕ ℂ_i^⊥`, `|i q - q i|^2 = 4 (q_j^2 + q_k^2)` and
   `|q̄ i q - |q|^2 i|^2 = 4 |q|^2 (q_j^2 + q_k^2)`, yielding
   `|s_{q ψ_*} - s_{ψ_*}|^2 = 4 (q_j^2 + q_k^2)` for all unit `q, ψ_* ∈ S^3`;
4. Exact reconstruction of the spatial derivative and covariant derivative in the orthogonal
   frame `{i ϕ, i ϕ e_1, i ϕ e_2, i ϕ e_3}`:
   `i ϕ (⟨i ϕ, dϕ⟩ - 1/2 (dϕ̄ i ϕ + ϕ̄ i dϕ)) = |ϕ|^2 dϕ`,
   and consequently
   `D_{s,m} ϕ = i ϕ ((u_{ϕ,m} - u_{s,m})/ℏ - 1/2 (∂_m s_ϕ - ∂_m s))`
   whenever `|ϕ|^2 = 1`;
5. Pointwise and finite-grid `L^2_h` orthogonal Pythagorean decomposition of the covariant
   Dirichlet energy:
   `1/2 |D_{s,m} ϕ|^2 = (u_{ϕ,m} - u_{s,m})^2 / (2 ℏ^2) + |∂_m s_ϕ - ∂_m s|^2 / 8`;
6. Exact discrete forward-difference chord-Leibniz identity and radial defect (`main.tex` Lemma 3.2)
   for unit lattice states `ϕ, ϕ + h d^+ϕ ∈ S^3`, plus exact global fiber-gauge energy decoupling
   on the spin lift fiber `ϕ(θ) = exp(-i θ) ψ_*`.
-/

namespace QuantumAlgorithm.QLSCMResidualConvergence

open scoped BigOperators

noncomputable section

/-- Explicit Hamilton quaternion `q = re + imI i + imJ j + imK k` over `ℝ`. -/
@[ext]
structure Quat where
  re : ℝ
  imI : ℝ
  imJ : ℝ
  imK : ℝ

namespace Quat

/-- The zero quaternion `0`. -/
def zero : Quat := ⟨0, 0, 0, 0⟩

/-- The real unit quaternion `1`. -/
def one : Quat := ⟨1, 0, 0, 0⟩

/-- The imaginary basis unit `i`. -/
def unitI : Quat := ⟨0, 1, 0, 0⟩

/-- The imaginary basis unit `j`. -/
def unitJ : Quat := ⟨0, 0, 1, 0⟩

/-- The imaginary basis unit `k`. -/
def unitK : Quat := ⟨0, 0, 0, 1⟩

/-- Embed a real scalar `r` as the quaternion `⟨r, 0, 0, 0⟩`. -/
def ofReal (r : ℝ) : Quat := ⟨r, 0, 0, 0⟩

/-- Embed a 3-vector `(v1, v2, v3) ∈ ℝ^3` as a pure imaginary quaternion `v1 i + v2 j + v3 k`. -/
def ofPure (v1 v2 v3 : ℝ) : Quat := ⟨0, v1, v2, v3⟩

/-- Embed a complex-subspace element `c + s i ∈ ℂ_i ⊂ ℍ`. -/
def expI (c s : ℝ) : Quat := ⟨c, s, 0, 0⟩

/-- Quaternion addition. -/
def add (p q : Quat) : Quat :=
  ⟨p.re + q.re, p.imI + q.imI, p.imJ + q.imJ, p.imK + q.imK⟩

/-- Quaternion subtraction. -/
def sub (p q : Quat) : Quat :=
  ⟨p.re - q.re, p.imI - q.imI, p.imJ - q.imJ, p.imK - q.imK⟩

/-- Quaternion negation. -/
def neg (q : Quat) : Quat :=
  ⟨-q.re, -q.imI, -q.imJ, -q.imK⟩

/-- Real scalar multiplication on a quaternion. -/
def smul (c : ℝ) (q : Quat) : Quat :=
  ⟨c * q.re, c * q.imI, c * q.imJ, c * q.imK⟩

/-- Quaternion conjugation `q̄ = re - imI i - imJ j - imK k`. -/
def conj (q : Quat) : Quat :=
  ⟨q.re, -q.imI, -q.imJ, -q.imK⟩

/-- Hamilton quaternion product `p q`. -/
def mul (p q : Quat) : Quat :=
  ⟨p.re * q.re - p.imI * q.imI - p.imJ * q.imJ - p.imK * q.imK,
   p.re * q.imI + p.imI * q.re + p.imJ * q.imK - p.imK * q.imJ,
   p.re * q.imJ - p.imI * q.imK + p.imJ * q.re + p.imK * q.imI,
   p.re * q.imK + p.imI * q.imJ - p.imJ * q.imI + p.imK * q.re⟩

/-- Real Euclidean inner product `⟨p, q⟩ = Re(p̄ q)` on `ℍ ≅ ℝ^4`. -/
def dot (p q : Quat) : ℝ :=
  p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK

/-- Squared Euclidean norm `|q|^2 = q_0^2 + q_1^2 + q_2^2 + q_3^2`. -/
def normSq (q : Quat) : ℝ :=
  q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

/-- Transverse `ℂ_i^⊥ = j ℂ_i` norm squared `|q_-|^2 = q_j^2 + q_k^2`. -/
def transNormSq (q : Quat) : ℝ :=
  q.imJ ^ 2 + q.imK ^ 2

/-- Pure imaginary part norm squared `q_i^2 + q_j^2 + q_k^2`. -/
def pureNormSq (q : Quat) : ℝ :=
  q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

theorem normSq_nonneg (q : Quat) : 0 ≤ q.normSq := by
  unfold normSq
  positivity

theorem transNormSq_nonneg (q : Quat) : 0 ≤ q.transNormSq := by
  unfold transNormSq
  positivity

theorem pureNormSq_nonneg (q : Quat) : 0 ≤ q.pureNormSq := by
  unfold pureNormSq
  positivity

theorem normSq_conj (q : Quat) : q.conj.normSq = q.normSq := by
  unfold conj normSq
  ring

theorem normSq_smul (c : ℝ) (q : Quat) : (smul c q).normSq = c ^ 2 * q.normSq := by
  unfold smul normSq
  ring

/-- Euler four-square identity: `|p q|^2 = |p|^2 |q|^2`. -/
theorem normSq_mul (p q : Quat) : (p.mul q).normSq = p.normSq * q.normSq := by
  unfold mul normSq
  ring

theorem mul_assoc (a b c : Quat) : (a.mul b).mul c = a.mul (b.mul c) := by
  ext <;> simp [mul] <;> ring

theorem conj_mul (p q : Quat) : (p.mul q).conj = q.conj.mul p.conj := by
  ext <;> simp [mul, conj] <;> ring

theorem mul_conj_eq_normSq (q : Quat) : q.mul q.conj = ofReal q.normSq := by
  ext <;> simp [mul, conj, ofReal, normSq] <;> ring

theorem conj_mul_eq_normSq (q : Quat) : q.conj.mul q = ofReal q.normSq := by
  ext <;> simp [mul, conj, ofReal, normSq] <;> ring

theorem dot_eq_re_conj_mul (p q : Quat) : dot p q = (p.conj.mul q).re := by
  simp [dot, conj, mul]

theorem normSq_unitI : unitI.normSq = 1 := by
  unfold unitI normSq
  ring

theorem normSq_expI (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : (expI c s).normSq = 1 := by
  unfold expI normSq
  linarith

/-- Left multiplication by a unit quaternion is an exact Euclidean isometry on `ℍ`. -/
theorem left_unit_isometry (u a : Quat) (hu : u.normSq = 1) :
    (u.mul a).normSq = a.normSq := by
  rw [normSq_mul, hu, one_mul]

/-- Left multiplication by `i ϕ` for unit `ϕ ∈ S^3` is an exact Euclidean isometry on `ℍ`. -/
theorem left_unitI_mul_isometry (phi a : Quat) (hphi : phi.normSq = 1) :
    ((unitI.mul phi).mul a).normSq = a.normSq := by
  rw [normSq_mul, normSq_mul, normSq_unitI, hphi, one_mul, one_mul]

/-- Right reconstruction from the quotient quaternion `q = ϕ ψ_*̄`: `(ϕ ψ_*̄) ψ_* = |ψ_*|^2 ϕ`. -/
theorem quotient_right_reconstruct_scaled (phi psiStar : Quat) :
    (phi.mul psiStar.conj).mul psiStar = smul psiStar.normSq phi := by
  ext <;> simp [mul, conj, smul, normSq] <;> ring

/-- For unit `ψ_* ∈ S^3`, `(ϕ ψ_*̄) ψ_* = ϕ`. -/
theorem quotient_right_reconstruct (phi psiStar : Quat) (hpsi : psiStar.normSq = 1) :
    (phi.mul psiStar.conj).mul psiStar = phi := by
  rw [quotient_right_reconstruct_scaled, hpsi]
  ext <;> simp [smul]

/-- Parallelogram law inequality on `ℍ`: `|a + b|^2 ≤ 2 |a|^2 + 2 |b|^2` for all `a, b ∈ ℍ`. -/
theorem normSq_add_le_two (a b : Quat) :
    (a.add b).normSq ≤ 2 * a.normSq + 2 * b.normSq := by
  have hpara :
      2 * a.normSq + 2 * b.normSq - (a.add b).normSq = (a.sub b).normSq := by
    unfold add sub normSq
    ring
  have hnonneg : 0 ≤ (a.sub b).normSq := normSq_nonneg (a.sub b)
  linarith

end Quat

/-!
## Section 1: Hopf Fibration `s_ϕ = ϕ̄ i ϕ` and Quotient Commutator Identities
-/

/-- The Hopf spin map `s_ϕ = ϕ̄ i ϕ` (Wang et al. Eq. (2)). -/
def hopfSpin (phi : Quat) : Quat :=
  (phi.conj.mul Quat.unitI).mul phi

/-- The directional Hopf differential `d s_ϕ(dϕ) = dϕ̄ i ϕ + ϕ̄ i dϕ`. -/
def hopfSpinDiff (phi dphi : Quat) : Quat :=
  ((dphi.conj.mul Quat.unitI).mul phi).add ((phi.conj.mul Quat.unitI).mul dphi)

/-- The commutator `[i, q] = i q - q i`, which isolates twice the transverse component `q_-`. -/
def commutatorI (q : Quat) : Quat :=
  (Quat.unitI.mul q).sub (q.mul Quat.unitI)

/-- Right multiplication on `ϕ` conjugates its Hopf spin vector:
`hopfSpin (ϕ u) = ū (hopfSpin ϕ) u`. -/
theorem hopfSpin_right_mul (phi u : Quat) :
    hopfSpin (phi.mul u) = (u.conj.mul (hopfSpin phi)).mul u := by
  ext <;> simp [hopfSpin, Quat.mul, Quat.conj, Quat.unitI] <;> ring

/-- Every Hopf spin image `s_ϕ = ϕ̄ i ϕ` has vanishing real part (`s_ϕ ∈ Im(ℍ) ≅ ℝ^3`). -/
theorem hopfSpin_re_zero (phi : Quat) : (hopfSpin phi).re = 0 := by
  simp [hopfSpin, Quat.mul, Quat.conj, Quat.unitI]
  ring

/-- Every directional Hopf differential `dϕ̄ i ϕ + ϕ̄ i dϕ` has vanishing real part
unconditionally for all `ϕ, dϕ ∈ ℍ`. -/
theorem hopfSpinDiff_re_zero (phi dphi : Quat) : (hopfSpinDiff phi dphi).re = 0 := by
  simp [hopfSpinDiff, Quat.add, Quat.mul, Quat.conj, Quat.unitI]
  ring

/-- The Hopf spin map satisfies `|s_ϕ|^2 = (|ϕ|^2)^2`, hence maps `S^3` into the unit sphere `S^2`. -/
theorem hopfSpin_normSq (phi : Quat) : (hopfSpin phi).normSq = phi.normSq ^ 2 := by
  unfold hopfSpin
  rw [Quat.normSq_mul, Quat.normSq_mul, Quat.normSq_conj, Quat.normSq_unitI]
  ring

/-- Unit-sphere property: if `|ϕ|^2 = 1`, then `s_ϕ` is pure imaginary with `|s_ϕ|^2 = 1`. -/
theorem hopfSpin_unit_sphere (phi : Quat) (hphi : phi.normSq = 1) :
    (hopfSpin phi).re = 0 ∧ (hopfSpin phi).normSq = 1 := by
  refine ⟨hopfSpin_re_zero phi, ?_⟩
  rw [hopfSpin_normSq, hphi, one_pow]

/-- Left multiplication by `exp(i θ) = c + s i` (`c^2 + s^2 = 1`) preserves the Hopf spin
vector `s_ϕ = ϕ̄ i ϕ` identically. -/
theorem hopfSpin_left_expI_invariant (phi : Quat) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    hopfSpin ((Quat.expI c s).mul phi) = hopfSpin phi := by
  ext
  · simp [hopfSpin, Quat.expI, Quat.mul, Quat.conj, Quat.unitI]
    ring
  · calc
      (hopfSpin ((Quat.expI c s).mul phi)).imI
        = (c ^ 2 + s ^ 2) * (hopfSpin phi).imI := by
          simp [hopfSpin, Quat.expI, Quat.mul, Quat.conj, Quat.unitI]; ring
      _ = (hopfSpin phi).imI := by rw [hcs, one_mul]
  · calc
      (hopfSpin ((Quat.expI c s).mul phi)).imJ
        = (c ^ 2 + s ^ 2) * (hopfSpin phi).imJ := by
          simp [hopfSpin, Quat.expI, Quat.mul, Quat.conj, Quat.unitI]; ring
      _ = (hopfSpin phi).imJ := by rw [hcs, one_mul]
  · calc
      (hopfSpin ((Quat.expI c s).mul phi)).imK
        = (c ^ 2 + s ^ 2) * (hopfSpin phi).imK := by
          simp [hopfSpin, Quat.expI, Quat.mul, Quat.conj, Quat.unitI]; ring
      _ = (hopfSpin phi).imK := by rw [hcs, one_mul]

/-- Right multiplication by `exp(-i q) = c - s i` (`c^2 + s^2 = 1`, as written in Supplement
Eq. (S88)) rotates the `(j, k)` components of `s_ϕ` by angle `2 q`, corrupting the spin vector by
exact norm-squared `4 s^2 (s_{ϕ,j}^2 + s_{ϕ,k}^2)`. -/
theorem hopfSpin_right_expI_corruption_normSq (phi : Quat) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    ((hopfSpin (phi.mul (Quat.expI c (-s)))).sub (hopfSpin phi)).normSq =
      4 * s ^ 2 * ((hopfSpin phi).imJ ^ 2 + (hopfSpin phi).imK ^ 2) := by
  rw [hopfSpin_right_mul phi (Quat.expI c (-s))]
  set v := hopfSpin phi
  have hvre : v.re = 0 := hopfSpin_re_zero phi
  have hpoly :
      ((((Quat.expI c (-s)).conj.mul v).mul (Quat.expI c (-s))).sub v).normSq =
        (c ^ 2 + s ^ 2 - 1) ^ 2 * (v.re ^ 2 + v.imI ^ 2) +
        ((c ^ 2 - s ^ 2 - 1) ^ 2 + 4 * c ^ 2 * s ^ 2) * (v.imJ ^ 2 + v.imK ^ 2) := by
    simp [Quat.expI, Quat.conj, Quat.mul, Quat.sub, Quat.normSq]
    ring
  have htrig : (c ^ 2 - s ^ 2 - 1) ^ 2 + 4 * c ^ 2 * s ^ 2 = 4 * s ^ 2 := by
    calc
      (c ^ 2 - s ^ 2 - 1) ^ 2 + 4 * c ^ 2 * s ^ 2
        = (c ^ 2 + s ^ 2 - 1 - 2 * s ^ 2) ^ 2 + 4 * (c ^ 2 + s ^ 2 - s ^ 2) * s ^ 2 := by ring
      _ = (1 - 1 - 2 * s ^ 2) ^ 2 + 4 * (1 - s ^ 2) * s ^ 2 := by rw [hcs]
      _ = 4 * s ^ 2 := by ring
  rw [hpoly, hcs, htrig]
  ring

/-- Commutator norm identity (Goal `G1`): `|i q - q i|^2 = 4 |q_-|^2 = 4 (q_j^2 + q_k^2)`. -/
theorem commutatorI_normSq (q : Quat) :
    (commutatorI q).normSq = 4 * q.transNormSq := by
  unfold commutatorI Quat.unitI Quat.mul Quat.sub Quat.normSq Quat.transNormSq
  ring

/-- Unconditional Hopf-quotient polynomial identity:
`|q̄ i q - |q|^2 i|^2 = 4 |q|^2 (q_j^2 + q_k^2)`. -/
theorem qConj_i_q_sub_normSq_i_normSq (q : Quat) :
    ((hopfSpin q).sub (Quat.smul q.normSq Quat.unitI)).normSq =
      4 * q.normSq * q.transNormSq := by
  unfold hopfSpin Quat.smul Quat.unitI Quat.mul Quat.conj Quat.sub Quat.normSq Quat.transNormSq
  ring

/-- Unit-quaternion Hopf-quotient identity: for `q ∈ S^3`,
`|q̄ i q - i|^2 = 4 |q_-|^2 = 4 (q_j^2 + q_k^2)`. -/
theorem qConj_i_q_sub_i_normSq (q : Quat) (hq : q.normSq = 1) :
    ((hopfSpin q).sub Quat.unitI).normSq = 4 * q.transNormSq := by
  have h := qConj_i_q_sub_normSq_i_normSq q
  rw [hq] at h
  have hsmul : Quat.smul 1 Quat.unitI = Quat.unitI := by
    ext <;> simp [Quat.smul, Quat.unitI]
  rw [hsmul] at h
  linarith

/-- Conjugation by a unit quaternion `ψ_* ∈ S^3` preserves Euclidean norm squared:
`|ψ_*̄ a ψ_*|^2 = |a|^2`. -/
theorem conj_sandwich_isometry (psiStar a : Quat) (hpsi : psiStar.normSq = 1) :
    ((psiStar.conj.mul a).mul psiStar).normSq = a.normSq := by
  rw [Quat.normSq_mul, Quat.normSq_mul, Quat.normSq_conj, hpsi, one_mul, mul_one]

/-- Pointwise Hopf-quotient spin distance identity (Theorem 2.1(c) / Goal `G1`):
For any unit reference state `ψ_* ∈ S^3` and any unit quotient `q = ϕ ψ_*̄ ∈ S^3`
(so `ϕ = q ψ_*`), the pointwise spin discrepancy equals twice the transverse `ℂ_i^⊥` distance:
`|s_{q ψ_*} - s_{ψ_*}|^2 = 4 (q_j^2 + q_k^2) = |i q - q i|^2`. -/
theorem hopfSpin_quotient_diff_normSq (q psiStar : Quat)
    (hq : q.normSq = 1) (hpsi : psiStar.normSq = 1) :
    ((hopfSpin (q.mul psiStar)).sub (hopfSpin psiStar)).normSq = 4 * q.transNormSq ∧
    ((hopfSpin (q.mul psiStar)).sub (hopfSpin psiStar)).normSq = (commutatorI q).normSq := by
  have hfactor :
      (hopfSpin (q.mul psiStar)).sub (hopfSpin psiStar) =
        (psiStar.conj.mul ((hopfSpin q).sub Quat.unitI)).mul psiStar := by
    ext <;> simp [hopfSpin, Quat.mul, Quat.conj, Quat.sub, Quat.unitI] <;> ring
  have hnorm :
      ((hopfSpin (q.mul psiStar)).sub (hopfSpin psiStar)).normSq = 4 * q.transNormSq := by
    rw [hfactor, conj_sandwich_isometry psiStar _ hpsi, qConj_i_q_sub_i_normSq q hq]
  exact ⟨hnorm, hnorm.trans (commutatorI_normSq q).symm⟩

/-- Right multiplication by a unit quaternion `ψ_* ∈ S^3` is an exact Euclidean isometry on `ℍ`:
`|a ψ_*|^2 = |a|^2`. -/
theorem right_unit_isometry (a psiStar : Quat) (hpsi : psiStar.normSq = 1) :
    (a.mul psiStar).normSq = a.normSq := by
  rw [Quat.normSq_mul, hpsi, mul_one]

/-- Exact state-error identity in terms of the quotient `q = ϕ ψ_*̄ ∈ S^3` (`ϕ = q ψ_*`):
`|(q ψ_*) - ψ_*|^2 = |q - 1|^2 = 2 (1 - q_0)`. -/
theorem quotient_state_dist_eq (q psiStar : Quat)
    (hq : q.normSq = 1) (hpsi : psiStar.normSq = 1) :
    ((q.mul psiStar).sub psiStar).normSq = 2 * (1 - q.re) := by
  have hsub : (q.mul psiStar).sub psiStar = (q.sub Quat.one).mul psiStar := by
    ext <;> simp [Quat.mul, Quat.sub, Quat.one] <;> ring
  rw [hsub, right_unit_isometry _ psiStar hpsi]
  have hexp : (q.sub Quat.one).normSq = q.normSq + 1 - 2 * q.re := by
    unfold Quat.sub Quat.one Quat.normSq
    ring
  rw [hexp, hq]
  ring

/-- Margin-Certified Quotient State-to-Spin-and-Phase Bridge (Goal `G2`):
For any unit reference state `ψ_* ∈ S^3`, any unit quotient `q ∈ S^3` (`ϕ = q ψ_*`), and any
chart margin `0 ≤ η ≤ q.re` (in particular `η = 0` on the hemisphere `q.re ≥ 0`, or `η = 1/2` on
a chart with `q.re ≥ 1/2`):
`(1 + η) |(q ψ_*) - ψ_*|^2 ≤ 2 q_i^2 + (1/2) |s_{q ψ_*} - s_{ψ_*}|^2`. -/
theorem quotient_state_dist_le_spin_and_phase (q psiStar : Quat) (eta : ℝ)
    (hq : q.normSq = 1) (hpsi : psiStar.normSq = 1)
    (heta0 : 0 ≤ eta) (heta : eta ≤ q.re) :
    (1 + eta) * ((q.mul psiStar).sub psiStar).normSq ≤
      2 * q.imI ^ 2 + (1 / 2 : ℝ) * ((hopfSpin (q.mul psiStar)).sub (hopfSpin psiStar)).normSq := by
  rw [quotient_state_dist_eq q psiStar hq hpsi]
  rw [(hopfSpin_quotient_diff_normSq q psiStar hq hpsi).1]
  have hq0_le_one : q.re ≤ 1 := by
    have hrest : 0 ≤ q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by positivity
    have hq_exp : q.re ^ 2 + (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) = 1 := by
      unfold Quat.normSq at hq
      linarith
    nlinarith
  have h1mq0 : 0 ≤ 1 - q.re := by linarith
  have hmul : (1 + eta) * (2 * (1 - q.re)) ≤ (1 + q.re) * (2 * (1 - q.re)) := by
    nlinarith
  have hid :
      (1 + q.re) * (2 * (1 - q.re)) =
        2 * (1 - q.normSq) + 2 * q.imI ^ 2 + (1 / 2 : ℝ) * (4 * q.transNormSq) := by
    unfold Quat.normSq Quat.transNormSq
    ring
  rw [hq] at hid
  linarith

/-- The exact closed-form degree-(1,1,1) trigonometric reference lift on `𝕋^3`:
`ψ_*(x, y, z) = (cos y cos z + i cos y sin z + k sin y) (cos x + j sin x)`. -/
def trigReferenceLift (cx sx cy sy cz sz : ℝ) : Quat :=
  (Quat.mk (cy * cz) (cy * sz) 0 sy).mul (Quat.mk cx 0 sx 0)

/-- The closed-form trigonometric reference lift `ψ_*` has exact unit norm `|ψ_*|^2 = 1` at every point
without any square-root normalization, together with exact closed-form Hopf spin components
`s_1 = (c_x^2 - s_x^2)(c_y^2 - s_y^2) - 4 c_x s_x c_y s_y s_z`,
`s_2 = -2 c_y s_y c_z`, and
`s_3 = 2 c_x s_x (c_y^2 - s_y^2) + 2 (c_x^2 - s_x^2) c_y s_y s_z`. -/
theorem trigReferenceLift_spec (cx sx cy sy cz sz : ℝ)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    (trigReferenceLift cx sx cy sy cz sz).normSq = 1 ∧
    (hopfSpin (trigReferenceLift cx sx cy sy cz sz)).re = 0 ∧
    (hopfSpin (trigReferenceLift cx sx cy sy cz sz)).imI =
      (cx ^ 2 - sx ^ 2) * (cy ^ 2 - sy ^ 2) - 4 * cx * sx * cy * sy * sz ∧
    (hopfSpin (trigReferenceLift cx sx cy sy cz sz)).imJ =
      -2 * cy * sy * cz ∧
    (hopfSpin (trigReferenceLift cx sx cy sy cz sz)).imK =
      2 * cx * sx * (cy ^ 2 - sy ^ 2) + 2 * (cx ^ 2 - sx ^ 2) * cy * sy * sz := by
  have hp : (Quat.mk (cy * cz) (cy * sz) 0 sy).normSq = 1 := by
    calc
      (Quat.mk (cy * cz) (cy * sz) 0 sy).normSq
        = cy ^ 2 * (cz ^ 2 + sz ^ 2) + sy ^ 2 := by unfold Quat.normSq; ring
      _ = cy ^ 2 * 1 + sy ^ 2 := by rw [hz]
      _ = 1 := by linarith
  have hr : (Quat.mk cx 0 sx 0).normSq = 1 := by
    unfold Quat.normSq
    linarith
  have hnorm : (trigReferenceLift cx sx cy sy cz sz).normSq = 1 := by
    unfold trigReferenceLift
    rw [Quat.normSq_mul, hp, hr, mul_one]
  refine ⟨hnorm, hopfSpin_re_zero _, ?_, ?_, ?_⟩
  · calc
      (hopfSpin (trigReferenceLift cx sx cy sy cz sz)).imI
        = (cx ^ 2 - sx ^ 2) * (cy ^ 2 * (cz ^ 2 + sz ^ 2) - sy ^ 2) -
            4 * cx * sx * cy * sy * sz := by
          simp [trigReferenceLift, hopfSpin, Quat.mul, Quat.conj, Quat.unitI]; ring
      _ = (cx ^ 2 - sx ^ 2) * (cy ^ 2 * 1 - sy ^ 2) - 4 * cx * sx * cy * sy * sz := by rw [hz]
      _ = (cx ^ 2 - sx ^ 2) * (cy ^ 2 - sy ^ 2) - 4 * cx * sx * cy * sy * sz := by ring
  · calc
      (hopfSpin (trigReferenceLift cx sx cy sy cz sz)).imJ
        = -2 * (cx ^ 2 + sx ^ 2) * cy * sy * cz := by
          simp [trigReferenceLift, hopfSpin, Quat.mul, Quat.conj, Quat.unitI]; ring
      _ = -2 * 1 * cy * sy * cz := by rw [hx]
      _ = -2 * cy * sy * cz := by ring
  · calc
      (hopfSpin (trigReferenceLift cx sx cy sy cz sz)).imK
        = 2 * cx * sx * (cy ^ 2 * (cz ^ 2 + sz ^ 2) - sy ^ 2) +
            2 * (cx ^ 2 - sx ^ 2) * cy * sy * sz := by
          simp [trigReferenceLift, hopfSpin, Quat.mul, Quat.conj, Quat.unitI]; ring
      _ = 2 * cx * sx * (cy ^ 2 * 1 - sy ^ 2) + 2 * (cx ^ 2 - sx ^ 2) * cy * sy * sz := by rw [hz]
      _ = 2 * cx * sx * (cy ^ 2 - sy ^ 2) + 2 * (cx ^ 2 - sx ^ 2) * cy * sy * sz := by ring

/-!
## Section 2: Covariant Derivative Reconstruction and Orthogonal Pythagorean Theorem
-/

/-- The dimensionless velocity component `u_{ϕ,m} / ℏ = ⟨i ϕ, ∂_m ϕ⟩ = Re((i ϕ)̄ ∂_m ϕ)`. -/
def velocityOverHbar (phi dphi : Quat) : ℝ :=
  Quat.dot (Quat.unitI.mul phi) dphi

/-- The covariant connection quaternion `B_{s,m} = (u_{s,m} / ℏ) - (1/2) ∂_m s` where `∂_m s` is
a pure imaginary quaternion `⟨0, ds1, ds2, ds3⟩`. -/
def covariantPotential (u_s_over_hbar ds1 ds2 ds3 : ℝ) : Quat :=
  ⟨u_s_over_hbar, -(1 / 2) * ds1, -(1 / 2) * ds2, -(1 / 2) * ds3⟩

/-- The induced connection quaternion of `ϕ` itself:
`B_{ϕ,m} = ⟨i ϕ, ∂_m ϕ⟩ - (1/2) (∂_m ϕ̄ i ϕ + ϕ̄ i ∂_m ϕ)`. -/
def inducedPotential (phi dphi : Quat) : Quat :=
  (Quat.ofReal (velocityOverHbar phi dphi)).sub (Quat.smul (1 / 2) (hopfSpinDiff phi dphi))

/-- Directional covariant derivative `D_{s,m} ϕ = ∂_m ϕ - (i ϕ) B_{s,m}` (Wang et al. Eq. (4)). -/
def covariantDeriv (phi dphi : Quat) (u_s_over_hbar ds1 ds2 ds3 : ℝ) : Quat :=
  dphi.sub ((Quat.unitI.mul phi).mul (covariantPotential u_s_over_hbar ds1 ds2 ds3))

/-- Exact algebraic reconstruction of any directional derivative `dϕ` in the `i ϕ` frame:
`(i ϕ) B_{ϕ,m} = |ϕ|^2 dϕ` unconditionally for all `ϕ, dϕ ∈ ℍ`. -/
theorem inducedPotential_reconstructs_deriv_scaled (phi dphi : Quat) :
    (Quat.unitI.mul phi).mul (inducedPotential phi dphi) = Quat.smul phi.normSq dphi := by
  ext <;>
    simp [inducedPotential, velocityOverHbar, hopfSpinDiff,
      Quat.dot, Quat.ofReal, Quat.unitI, Quat.mul, Quat.sub, Quat.add, Quat.smul,
      Quat.conj, Quat.normSq] <;>
    ring

/-- For unit `ϕ ∈ S^3` (`|ϕ|^2 = 1`), `∂_m ϕ = (i ϕ) (u_{ϕ,m}/ℏ - 1/2 ∂_m s_ϕ)` holds
identically without approximation. -/
theorem inducedPotential_reconstructs_deriv (phi dphi : Quat) (hphi : phi.normSq = 1) :
    dphi = (Quat.unitI.mul phi).mul (inducedPotential phi dphi) := by
  rw [inducedPotential_reconstructs_deriv_scaled, hphi]
  ext <;> simp [Quat.smul]

/-- Exact Covariant Derivative Reconstruction (Theorem 2.1(a) / Goal `G1`):
For any unit quaternion `ϕ ∈ S^3`,
`D_{s,m} ϕ = (i ϕ) ((u_{ϕ,m}/ℏ - u_{s,m}/ℏ) - 1/2 (∂_m s_ϕ - ∂_m s))`. -/
theorem covariantDeriv_exact_decomposition (phi dphi : Quat)
    (u_s_over_hbar ds1 ds2 ds3 : ℝ) (hphi : phi.normSq = 1) :
    covariantDeriv phi dphi u_s_over_hbar ds1 ds2 ds3 =
      (Quat.unitI.mul phi).mul
        ⟨velocityOverHbar phi dphi - u_s_over_hbar,
         -((hopfSpinDiff phi dphi).imI - ds1) / 2,
         -((hopfSpinDiff phi dphi).imJ - ds2) / 2,
         -((hopfSpinDiff phi dphi).imK - ds3) / 2⟩ := by
  have hrec := inducedPotential_reconstructs_deriv phi dphi hphi
  unfold covariantDeriv
  conv_lhs => rw [hrec]
  ext <;>
    simp [inducedPotential, covariantPotential, hopfSpinDiff,
      Quat.ofReal, Quat.unitI, Quat.mul, Quat.sub, Quat.add, Quat.smul, Quat.conj] <;>
    ring

/-- Pointwise Orthogonal Pythagorean Identity (Theorem 2.1(b) / Goal `G1`):
Because the real scalar `(u_{ϕ,m} - u_{s,m})/ℏ` and the pure imaginary quaternion
`-1/2 (∂_m s_ϕ - ∂_m s)` lie in orthogonal subspaces `ℝ · 1 ⊥ Im(ℍ)` and left multiplication
by `i ϕ` (`|ϕ|^2 = 1`) is an orthogonal isometry on `ℍ`, the directional covariant energy density
splits identically into velocity mismatch plus spin-gradient mismatch:
`(1/2) |D_{s,m} ϕ|^2 = (1/2) (u_{ϕ,m}/ℏ - u_{s,m}/ℏ)^2 + (1/8) |∂_m s_ϕ - ∂_m s|^2`. -/
theorem covariantDeriv_pointwise_pythagorean (phi dphi : Quat)
    (u_s_over_hbar ds1 ds2 ds3 : ℝ) (hphi : phi.normSq = 1) :
    (1 / 2 : ℝ) * (covariantDeriv phi dphi u_s_over_hbar ds1 ds2 ds3).normSq =
      (1 / 2 : ℝ) * (velocityOverHbar phi dphi - u_s_over_hbar) ^ 2 +
      (1 / 8 : ℝ) *
        (((hopfSpinDiff phi dphi).imI - ds1) ^ 2 +
         ((hopfSpinDiff phi dphi).imJ - ds2) ^ 2 +
         ((hopfSpinDiff phi dphi).imK - ds3) ^ 2) := by
  rw [covariantDeriv_exact_decomposition phi dphi u_s_over_hbar ds1 ds2 ds3 hphi]
  rw [Quat.left_unitI_mul_isometry phi _ hphi]
  unfold Quat.normSq
  ring

/-- Pointwise Orthogonal Pythagorean Identity with explicit Planck constant `ℏ ≠ 0`:
`(1/2) |D_{s,m} ϕ|^2 = (u_{ϕ,m} - u_{s,m})^2 / (2 ℏ^2) + |∂_m s_ϕ - ∂_m s|^2 / 8`
where `u_{ϕ,m} = ℏ ⟨i ϕ, ∂_m ϕ⟩`. -/
theorem covariantDeriv_pointwise_pythagorean_hbar (phi dphi : Quat)
    (hbar u_s ds1 ds2 ds3 : ℝ) (hhbar : hbar ≠ 0) (hphi : phi.normSq = 1) :
    (1 / 2 : ℝ) * (covariantDeriv phi dphi (u_s / hbar) ds1 ds2 ds3).normSq =
      (hbar * velocityOverHbar phi dphi - u_s) ^ 2 / (2 * hbar ^ 2) +
      (((hopfSpinDiff phi dphi).imI - ds1) ^ 2 +
       ((hopfSpinDiff phi dphi).imJ - ds2) ^ 2 +
       ((hopfSpinDiff phi dphi).imK - ds3) ^ 2) / 8 := by
  rw [covariantDeriv_pointwise_pythagorean phi dphi (u_s / hbar) ds1 ds2 ds3 hphi]
  field_simp [hhbar]

/-- Finite-Grid `L^2_h` Orthogonal Pythagorean Decomposition (Theorem 2.1(b) on any finite grid
and directional stencil set `S`):
Summing the weighted directional covariant energy over `i ∈ S` with non-negative quadrature
weights `w i` yields the exact sum of the discrete velocity `L^2_h` error and one-eighth the
discrete spin-gradient `L^2_h` error. -/
theorem covariantEnergy_grid_pythagorean {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (phi dphi : ι → Quat)
    (u_s_over_hbar ds1 ds2 ds3 : ι → ℝ)
    (hphi : ∀ i ∈ S, (phi i).normSq = 1) :
    ∑ i ∈ S, w i * ((1 / 2 : ℝ) *
      (covariantDeriv (phi i) (dphi i) (u_s_over_hbar i) (ds1 i) (ds2 i) (ds3 i)).normSq) =
    (1 / 2 : ℝ) * (∑ i ∈ S, w i * (velocityOverHbar (phi i) (dphi i) - u_s_over_hbar i) ^ 2) +
    (1 / 8 : ℝ) * (∑ i ∈ S, w i *
      (((hopfSpinDiff (phi i) (dphi i)).imI - ds1 i) ^ 2 +
       ((hopfSpinDiff (phi i) (dphi i)).imJ - ds2 i) ^ 2 +
       ((hopfSpinDiff (phi i) (dphi i)).imK - ds3 i) ^ 2)) := by
  calc
    ∑ i ∈ S, w i * ((1 / 2 : ℝ) *
        (covariantDeriv (phi i) (dphi i) (u_s_over_hbar i) (ds1 i) (ds2 i) (ds3 i)).normSq)
      = ∑ i ∈ S,
          ((1 / 2 : ℝ) * (w i * (velocityOverHbar (phi i) (dphi i) - u_s_over_hbar i) ^ 2) +
           (1 / 8 : ℝ) * (w i *
             (((hopfSpinDiff (phi i) (dphi i)).imI - ds1 i) ^ 2 +
              ((hopfSpinDiff (phi i) (dphi i)).imJ - ds2 i) ^ 2 +
              ((hopfSpinDiff (phi i) (dphi i)).imK - ds3 i) ^ 2))) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [covariantDeriv_pointwise_pythagorean (phi i) (dphi i)
          (u_s_over_hbar i) (ds1 i) (ds2 i) (ds3 i) (hphi i hi)]
        ring
    _ = (1 / 2 : ℝ) * (∑ i ∈ S, w i * (velocityOverHbar (phi i) (dphi i) - u_s_over_hbar i) ^ 2) +
        (1 / 8 : ℝ) * (∑ i ∈ S, w i *
          (((hopfSpinDiff (phi i) (dphi i)).imI - ds1 i) ^ 2 +
           ((hopfSpinDiff (phi i) (dphi i)).imJ - ds2 i) ^ 2 +
           ((hopfSpinDiff (phi i) (dphi i)).imK - ds3 i) ^ 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-!
## Section 3: Quotient Covariant Derivative Identity, Longitudinal Phase-Gradient Bridge,
and Full Wavefunction `H^1` Error Decomposition
-/

/-- Unconditional right-multiplication reconstruction of `-i dψ_*` from `ψ_*` and its reference
connection potential: `ψ_* B_{ψ_*,m} = |ψ_*|^2 (-i dψ_*)`. -/
theorem psiStar_mul_referencePotential_scaled (psiStar dpsiStar : Quat) :
    psiStar.mul
      (covariantPotential (velocityOverHbar psiStar dpsiStar)
        (hopfSpinDiff psiStar dpsiStar).imI
        (hopfSpinDiff psiStar dpsiStar).imJ
        (hopfSpinDiff psiStar dpsiStar).imK) =
      Quat.smul psiStar.normSq ((Quat.neg Quat.unitI).mul dpsiStar) := by
  ext <;>
    simp [covariantPotential, velocityOverHbar, hopfSpinDiff,
      Quat.dot, Quat.unitI, Quat.neg, Quat.mul, Quat.add, Quat.smul,
      Quat.conj, Quat.normSq] <;>
    ring

/-- For unit `ψ_* ∈ S^3`, `ψ_* B_{ψ_*,m} = -i dψ_*`. -/
theorem psiStar_mul_referencePotential (psiStar dpsiStar : Quat) (hpsi : psiStar.normSq = 1) :
    psiStar.mul
      (covariantPotential (velocityOverHbar psiStar dpsiStar)
        (hopfSpinDiff psiStar dpsiStar).imI
        (hopfSpinDiff psiStar dpsiStar).imJ
        (hopfSpinDiff psiStar dpsiStar).imK) =
      (Quat.neg Quat.unitI).mul dpsiStar := by
  rw [psiStar_mul_referencePotential_scaled, hpsi]
  ext <;> simp [Quat.smul]

/-- Exact Quotient Covariant Derivative Identity (`main.tex` Eq. (20) / Goals `G1` & `G2`):
For any unit reference state `ψ_* ∈ S^3`, any quotient `q ∈ ℍ`, and any directional derivative
`dϕ = (dq) ψ_* + q (dψ_*)` of `ϕ = q ψ_*`, the covariant derivative with respect to the reference
connection `B_{ψ_*,m}` satisfies:
`(dq) ψ_* = D_{ψ_*,m} ϕ + i [i, q] dψ_*`. -/
theorem quotient_covariantDeriv_identity (q dq psiStar dpsiStar : Quat)
    (hpsi : psiStar.normSq = 1) :
    let phi := q.mul psiStar
    let dphi := (dq.mul psiStar).add (q.mul dpsiStar)
    let Dphi := covariantDeriv phi dphi
      (velocityOverHbar psiStar dpsiStar)
      (hopfSpinDiff psiStar dpsiStar).imI
      (hopfSpinDiff psiStar dpsiStar).imJ
      (hopfSpinDiff psiStar dpsiStar).imK
    dq.mul psiStar = Dphi.add ((Quat.unitI.mul (commutatorI q)).mul dpsiStar) := by
  intro phi dphi Dphi
  have hB :
      (Quat.unitI.mul phi).mul
        (covariantPotential (velocityOverHbar psiStar dpsiStar)
          (hopfSpinDiff psiStar dpsiStar).imI
          (hopfSpinDiff psiStar dpsiStar).imJ
          (hopfSpinDiff psiStar dpsiStar).imK) =
      (Quat.unitI.mul q).mul ((Quat.neg Quat.unitI).mul dpsiStar) := by
    dsimp [phi]
    rw [← Quat.mul_assoc Quat.unitI q psiStar]
    rw [Quat.mul_assoc (Quat.unitI.mul q) psiStar]
    rw [psiStar_mul_referencePotential psiStar dpsiStar hpsi]
  have hD :
      Dphi = ((dq.mul psiStar).add (q.mul dpsiStar)).sub
        ((Quat.unitI.mul q).mul ((Quat.neg Quat.unitI).mul dpsiStar)) := by
    dsimp [Dphi, covariantDeriv, dphi]
    rw [hB]
  rw [hD]
  ext <;>
    simp [commutatorI, Quat.add, Quat.sub, Quat.mul, Quat.neg, Quat.unitI] <;>
    ring

/-- Pointwise Longitudinal Phase-Gradient and Quotient-Gradient Bound (`main.tex` Eq. (20) / Goal `G2`):
For any unit reference state `ψ_* ∈ S^3` and any unit quotient `q ∈ S^3` (`ϕ = q ψ_*`), both the
longitudinal phase derivative `(dq_i)^2` and the full quotient derivative `|dq|^2` are bounded by
the covariant derivative energy density `|D_{ψ_*,m} ϕ|^2` (which splits orthogonally into velocity
residual plus spin-gradient residual) and the spin discrepancy `|s_{q ψ_*} - s_{ψ_*}|^2`:
`(dq_i)^2 ≤ |dq|^2 ∧ |dq|^2 ≤ 2 |D_{ψ_*,m} ϕ|^2 + 2 |s_{q ψ_*} - s_{ψ_*}|^2 |dψ_*|^2`. -/
theorem quotient_deriv_normSq_le_covariant_and_spin (q dq psiStar dpsiStar : Quat)
    (hq : q.normSq = 1) (hpsi : psiStar.normSq = 1) :
    let phi := q.mul psiStar
    let dphi := (dq.mul psiStar).add (q.mul dpsiStar)
    let Dphi := covariantDeriv phi dphi
      (velocityOverHbar psiStar dpsiStar)
      (hopfSpinDiff psiStar dpsiStar).imI
      (hopfSpinDiff psiStar dpsiStar).imJ
      (hopfSpinDiff psiStar dpsiStar).imK
    dq.imI ^ 2 ≤ dq.normSq ∧
    dq.normSq ≤
      2 * Dphi.normSq +
      2 * ((hopfSpin phi).sub (hopfSpin psiStar)).normSq * dpsiStar.normSq := by
  intro phi dphi Dphi
  refine ⟨?_, ?_⟩
  · have hrest : 0 ≤ dq.re ^ 2 + dq.imJ ^ 2 + dq.imK ^ 2 := by positivity
    unfold Quat.normSq
    linarith
  · have hid := quotient_covariantDeriv_identity q dq psiStar dpsiStar hpsi
    have hnorm_lhs : (dq.mul psiStar).normSq = dq.normSq :=
      right_unit_isometry dq psiStar hpsi
    have hineq := Quat.normSq_add_le_two Dphi ((Quat.unitI.mul (commutatorI q)).mul dpsiStar)
    rw [← hid, hnorm_lhs] at hineq
    have hcomm_norm :
        ((Quat.unitI.mul (commutatorI q)).mul dpsiStar).normSq =
          ((hopfSpin phi).sub (hopfSpin psiStar)).normSq * dpsiStar.normSq := by
      rw [Quat.normSq_mul, Quat.normSq_mul, Quat.normSq_unitI, one_mul]
      rw [← (hopfSpin_quotient_diff_normSq q psiStar hq hpsi).2]
    rw [hcomm_norm] at hineq
    linarith

/-- Pointwise Wavefunction Derivative Discrepancy Bound (Goal `G2`):
For unit `q, ψ_* ∈ S^3` with `ϕ = q ψ_*` and `dϕ = (dq) ψ_* + q (dψ_*)`, the full state derivative
error `|dϕ - dψ_*|^2` is bounded by the covariant derivative `|D_{ψ_*,m} ϕ|^2`, the spin discrepancy
`|s_ϕ - s_{ψ_*}|^2`, and the state discrepancy `|ϕ - ψ_*|^2`:
`|dϕ - dψ_*|^2 ≤ 4 |D_{ψ_*,m} ϕ|^2 + (4 |s_ϕ - s_{ψ_*}|^2 + 2 |ϕ - ψ_*|^2) |dψ_*|^2`. -/
theorem wavefunction_deriv_diff_normSq_le (q dq psiStar dpsiStar : Quat)
    (hq : q.normSq = 1) (hpsi : psiStar.normSq = 1) :
    let phi := q.mul psiStar
    let dphi := (dq.mul psiStar).add (q.mul dpsiStar)
    let Dphi := covariantDeriv phi dphi
      (velocityOverHbar psiStar dpsiStar)
      (hopfSpinDiff psiStar dpsiStar).imI
      (hopfSpinDiff psiStar dpsiStar).imJ
      (hopfSpinDiff psiStar dpsiStar).imK
    (dphi.sub dpsiStar).normSq ≤
      4 * Dphi.normSq +
      (4 * ((hopfSpin phi).sub (hopfSpin psiStar)).normSq +
       2 * (phi.sub psiStar).normSq) * dpsiStar.normSq := by
  intro phi dphi Dphi
  have hsplit :
      dphi.sub dpsiStar = (dq.mul psiStar).add ((q.sub Quat.one).mul dpsiStar) := by
    ext <;> simp [dphi, Quat.add, Quat.sub, Quat.mul, Quat.one] <;> ring
  have h1 := Quat.normSq_add_le_two (dq.mul psiStar) ((q.sub Quat.one).mul dpsiStar)
  rw [← hsplit, right_unit_isometry dq psiStar hpsi, Quat.normSq_mul] at h1
  have hq1 : (q.sub Quat.one).normSq = (phi.sub psiStar).normSq := by
    have hsub : phi.sub psiStar = (q.sub Quat.one).mul psiStar := by
      ext <;> simp [phi, Quat.mul, Quat.sub, Quat.one] <;> ring
    rw [hsub, right_unit_isometry (q.sub Quat.one) psiStar hpsi]
  rw [hq1] at h1
  have hdq := (quotient_deriv_normSq_le_covariant_and_spin q dq psiStar dpsiStar hq hpsi).2
  linarith

/-!
## Section 5: Exact Discrete Chord-Leibniz Radial Defect and Fiber-Gauge Decoupling
-/

/-- Exact Discrete Forward-Difference Chord-Leibniz and Radial Defect Theorem
(`main.tex` Lemma 3.2 / Goal `G1`–`G2`):
On a discrete lattice with step size `h ≠ 0`, let `ϕ ∈ S^3` (`|ϕ|^2 = 1`) and `d^+ϕ = dPlus` be a
forward difference such that the shifted state `ϕ_next = ϕ + h dPlus` also lies on `S^3`
(`|ϕ + h dPlus|^2 = 1`). Unlike a continuum tangent derivative where `⟨ϕ, ∂_m ϕ⟩ = 0` and
`∂_m(s_ϕ) = d s_ϕ(∂_m ϕ)`, the discrete forward difference satisfies the three exact identities:
1. **Discrete radial chord defect**: `⟨ϕ, dPlus⟩ = -(h / 2) |dPlus|^2`, so `⟨ϕ, dPlus⟩^2 = (h^2 / 4) |dPlus|^4`;
2. **Discrete Hopf chord-Leibniz formula**:
   `s_{ϕ + h dPlus} - s_ϕ = h hopfSpinDiff(ϕ, dPlus) + h^2 hopfSpin(dPlus)`, so the discrete
   Leibniz defect `(s_{ϕ + h dPlus} - s_ϕ) - h hopfSpinDiff(ϕ, dPlus)` has exact squared norm
   `h^4 |dPlus|^4` (and after dividing by `h`, `h^2 |dPlus|^4`);
3. **Unprojected vs. tangent-projected Parseval decomposition**:
   `|dPlus|^2 = (u_{ϕ,h}/ℏ)^2 + (1/4) |hopfSpinDiff(ϕ, dPlus)|^2`, where the normal component of
   `hopfSpinDiff(ϕ, dPlus)` along `s_ϕ` contributes `4 ⟨ϕ, dPlus⟩^2 = h^2 |dPlus|^4`. -/
theorem discrete_forwardDiff_radial_and_hopfSpin_identity (phi dPlus : Quat) (h : ℝ)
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
      (1 / 4 : ℝ) * (hopfSpinDiff phi dPlus).normSq := by
  intro phiNext deltaSpin
  have hchord :
      (phi.add (Quat.smul h dPlus)).normSq - phi.normSq =
        2 * h * Quat.dot phi dPlus + h ^ 2 * dPlus.normSq := by
    unfold Quat.add Quat.smul Quat.normSq Quat.dot
    ring
  rw [hphiNext, hphi] at hchord
  have hdot : Quat.dot phi dPlus = -(h / 2) * dPlus.normSq := by
    apply mul_left_cancel₀ hh
    linarith
  have hdSpin :
      deltaSpin = (Quat.smul h (hopfSpinDiff phi dPlus)).add (Quat.smul (h ^ 2) (hopfSpin dPlus)) := by
    ext <;>
      simp [deltaSpin, phiNext, hopfSpin, hopfSpinDiff,
        Quat.add, Quat.sub, Quat.smul, Quat.mul, Quat.conj, Quat.unitI] <;>
      ring
  have hdSpinNorm :
      (deltaSpin.sub (Quat.smul h (hopfSpinDiff phi dPlus))).normSq = h ^ 4 * dPlus.normSq ^ 2 := by
    have hsub :
        deltaSpin.sub (Quat.smul h (hopfSpinDiff phi dPlus)) = Quat.smul (h ^ 2) (hopfSpin dPlus) := by
      rw [hdSpin]
      ext <;> simp [Quat.add, Quat.sub]
    rw [hsub, Quat.normSq_smul, hopfSpin_normSq]
    ring
  have hdot_sq : (Quat.dot phi dPlus) ^ 2 = (h ^ 2 / 4) * dPlus.normSq ^ 2 := by
    rw [hdot]
    ring
  have hparseval :
      dPlus.normSq =
        (velocityOverHbar phi dPlus) ^ 2 +
        (1 / 4 : ℝ) * (hopfSpinDiff phi dPlus).normSq := by
    have hpyth := covariantDeriv_pointwise_pythagorean phi dPlus 0 0 0 0 hphi
    have hcov0 : covariantDeriv phi dPlus 0 0 0 0 = dPlus := by
      ext <;> simp [covariantDeriv, covariantPotential, Quat.sub, Quat.mul, Quat.unitI]
    have hhopf_re : (hopfSpinDiff phi dPlus).re = 0 := hopfSpinDiff_re_zero phi dPlus
    have hhopf_norm :
        ((hopfSpinDiff phi dPlus).imI - 0) ^ 2 +
          ((hopfSpinDiff phi dPlus).imJ - 0) ^ 2 +
          ((hopfSpinDiff phi dPlus).imK - 0) ^ 2 =
        (hopfSpinDiff phi dPlus).normSq := by
      unfold Quat.normSq
      rw [hhopf_re]
      ring
    rw [hcov0, hhopf_norm] at hpyth
    linarith
  exact ⟨hdot, hdSpin, hdSpinNorm, hdot_sq, hparseval⟩

/-- Exact Fiber-Gauge Decoupling and Convex Reduction Theorem (`main.tex` Theorem 5.2):
For any unit reference spin lift `ψ_* ∈ S^3` (`|ψ_*|^2 = 1`, `⟨ψ_*, dψ_*⟩ = 0`) and any fiber state
`ϕ = exp(-i θ) ψ_*` (`c^2 + s^2 = 1`) with tangent derivative
`dϕ = exp(-i θ) dψ_* - dθ (i ϕ)`:
1. `hopfSpin ϕ = hopfSpin ψ_*` (the spin vector is preserved identically along the fiber);
2. `hopfSpinDiff ϕ dϕ = hopfSpinDiff ψ_* dψ_*` (the directional spin differential is preserved
   identically along the fiber, independent of `θ` and `dθ`);
3. Consequently, the non-convex 4-component quaternion covariant energy density
   `(1/2) |D_{s,m} ϕ|^2` (where `s = s_{ψ_*}`) reduces **identically and globally** to the convex
   quadratic longitudinal velocity/phase-gradient residual:
   `(1/2) |D_{s,m} ϕ|^2 = (1/2) (u_{ψ_*,m}/ℏ - dθ - u_{s,m}/ℏ)^2`. -/
theorem fiber_gauge_energy_decoupling (psiStar dpsiStar : Quat) (c s dtheta u_s_over_hbar : ℝ)
    (hpsi : psiStar.normSq = 1) (htan : Quat.dot psiStar dpsiStar = 0)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    let expNegI := Quat.expI c (-s)
    let phi := expNegI.mul psiStar
    let dphi := (expNegI.mul dpsiStar).sub (Quat.smul dtheta (Quat.unitI.mul phi))
    let ds := hopfSpinDiff psiStar dpsiStar
    hopfSpin phi = hopfSpin psiStar ∧
    hopfSpinDiff phi dphi = ds ∧
    (1 / 2 : ℝ) * (covariantDeriv phi dphi u_s_over_hbar ds.imI ds.imJ ds.imK).normSq =
      (1 / 2 : ℝ) * (velocityOverHbar psiStar dpsiStar - dtheta - u_s_over_hbar) ^ 2 := by
  intro expNegI phi dphi ds
  have hcs_neg : c ^ 2 + (-s) ^ 2 = 1 := by linarith
  have hspin : hopfSpin phi = hopfSpin psiStar :=
    hopfSpin_left_expI_invariant psiStar c (-s) hcs_neg
  have hdiff : hopfSpinDiff phi dphi = ds := by
    ext
    · simp [hopfSpinDiff, ds, phi, dphi, expNegI,
        Quat.expI, Quat.add, Quat.sub, Quat.smul, Quat.mul, Quat.conj, Quat.unitI]
      ring
    · calc
        (hopfSpinDiff phi dphi).imI = (c ^ 2 + s ^ 2) * ds.imI := by
          simp [hopfSpinDiff, ds, phi, dphi, expNegI,
            Quat.expI, Quat.add, Quat.sub, Quat.smul, Quat.mul, Quat.conj, Quat.unitI]
          ring
        _ = ds.imI := by rw [hcs, one_mul]
    · calc
        (hopfSpinDiff phi dphi).imJ = (c ^ 2 + s ^ 2) * ds.imJ := by
          simp [hopfSpinDiff, ds, phi, dphi, expNegI,
            Quat.expI, Quat.add, Quat.sub, Quat.smul, Quat.mul, Quat.conj, Quat.unitI]
          ring
        _ = ds.imJ := by rw [hcs, one_mul]
    · calc
        (hopfSpinDiff phi dphi).imK = (c ^ 2 + s ^ 2) * ds.imK := by
          simp [hopfSpinDiff, ds, phi, dphi, expNegI,
            Quat.expI, Quat.add, Quat.sub, Quat.smul, Quat.mul, Quat.conj, Quat.unitI]
          ring
        _ = ds.imK := by rw [hcs, one_mul]
  have hphi_unit : phi.normSq = 1 := by
    dsimp [phi]
    rw [Quat.normSq_mul, Quat.normSq_expI c (-s) hcs_neg, hpsi, one_mul]
  have hphi_tan : Quat.dot phi dphi = 0 := by
    have hdot_eq : Quat.dot phi dphi = (c ^ 2 + s ^ 2) * Quat.dot psiStar dpsiStar := by
      simp [phi, dphi, expNegI, Quat.dot, Quat.expI, Quat.sub, Quat.smul, Quat.mul, Quat.unitI]
      ring
    rw [hdot_eq, htan, mul_zero]
  have hvel : velocityOverHbar phi dphi = velocityOverHbar psiStar dpsiStar - dtheta := by
    have hvel_poly :
        velocityOverHbar phi dphi =
          (c ^ 2 + s ^ 2) * velocityOverHbar psiStar dpsiStar -
            (c ^ 2 + s ^ 2) * psiStar.normSq * dtheta := by
      simp [velocityOverHbar, phi, dphi, expNegI,
        Quat.dot, Quat.expI, Quat.unitI, Quat.mul, Quat.sub, Quat.smul, Quat.normSq]
      ring
    rw [hvel_poly, hcs, hpsi]
    ring
  have hpyth := covariantDeriv_pointwise_pythagorean phi dphi
    u_s_over_hbar ds.imI ds.imJ ds.imK hphi_unit
  rw [hdiff, hvel] at hpyth
  refine ⟨hspin, hdiff, ?_⟩
  linarith

end

end QuantumAlgorithm.QLSCMResidualConvergence
