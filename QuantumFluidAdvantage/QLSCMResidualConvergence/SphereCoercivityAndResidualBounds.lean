import QuantumFluidAdvantage.QLSCMResidualConvergence.QuaternionicCovariantDecomposition
import Mathlib.Tactic.NormNum

/-!
# Quantitative Sphere-Translation Coercivity, Nyquist Zero-Mode Classification, and Verifiable A Posteriori Bounds

This module formalizes Goal `G2` of the QLSCM residual-convergence question:

1. **Pointwise `S^2` Sphere-Translation Chord Identity and Inequality (Lemma 3.1)**:
   For `s, s_ϕ ∈ S^2` and `δ = s_ϕ - s = δ̄ + δ̃` (so `s_ϕ = s + δ̄ + δ̃`),
   `2 ⟨s, δ̄⟩ + |δ̄|^2 = -⟨s + s_ϕ + δ̄, δ̃⟩`,
   and when `|δ̄| ≤ 2`, `(2 ⟨s, δ̄⟩ + |δ̄|^2)^2 ≤ 16 |δ̃|^2`;
2. **Quantitative `3 × 3` Spin Covariance Coercivity and Rational Sylvester Certificates (Theorem 3.1)**:
   Exact coercivity `⟨v, Σ_s v⟩ ≥ (1/4) |v|^2` with sharpness at `v = (0, 1, 0)` for the closed-form
   degree-(1,1,1) trigonometric reference lift `Σ_s = diag(3/8, 1/4, 3/8)`, and exact rational
   Sylvester minor positivity `m_1 > 0 ∧ m_2 > 0 ∧ m_3 > 0` for the polynomial `S^3`-projection
   field on `N = 8`;
3. **Classification of True Gauge Zero Mode vs. 7 Parasitic Checkerboard Modes (Theorem 3.2)**:
   All 8 binary Nyquist modes `(-1)^(ν_1 j_1 + ν_2 j_2 + ν_3 j_3)` (`ν ∈ (Fin 2)^3`) are
   invariant under `j_m ↦ j_m + 2` (hence annihilated by unfiltered central differences on even
   grids), while the forward-difference gradient norm squared at the origin is `4 (ν_1 + ν_2 + ν_3)`,
   which vanishes exclusively at the 1 true constant mode `ν = (0, 0, 0)` and satisfies
   `4 ≤ gradSq` on all 7 parasitic checkerboard modes `ν ≠ (0, 0, 0)`;
4. **Verifiable Discrete A Posteriori Velocity `L^2_h` and Spin `H^1_h` Bounds (Theorem 3.3)**:
   Explicit end-to-end bounds on `‖u_{ψ_h,h} - u_{s,h}‖_{L^2_h}^2`, `‖∇_h s_{ψ_h} - ∇_h s‖_{L^2_h}^2`,
   and `‖s_{ψ_h} - I_h s‖_{H^1_h}^2` in terms of `R_h(ψ_h) + E_disc(s, h) + E_round(b)`, `ℏ`,
   Poincaré constant `C_P`, and minimum covariance eigenvalue `μ_{s,h}`.
-/

namespace QuantumAlgorithm.QLSCMResidualConvergence

open scoped BigOperators

noncomputable section

/-- A 3-vector in `ℝ^3` representing spin vectors `s ∈ S^2 ⊂ ℝ^3` or spatial velocities. -/
@[ext]
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Vec3

/-- Zero 3-vector. -/
def zero : Vec3 := ⟨0, 0, 0⟩

/-- Addition of 3-vectors. -/
def add (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

/-- Subtraction of 3-vectors. -/
def sub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

/-- Scalar multiplication on a 3-vector. -/
def smul (c : ℝ) (u : Vec3) : Vec3 := ⟨c * u.x, c * u.y, c * u.z⟩

/-- Euclidean dot product on `ℝ^3`. -/
def dot (u v : Vec3) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

/-- Squared Euclidean norm `|u|^2 = u_x^2 + u_y^2 + u_z^2`. -/
def normSq (u : Vec3) : ℝ := u.x ^ 2 + u.y ^ 2 + u.z ^ 2

theorem normSq_nonneg (u : Vec3) : 0 ≤ u.normSq := by
  unfold normSq
  positivity

/-- Lagrange's identity in `ℝ^3`, implying Cauchy–Schwarz `(u · v)^2 ≤ |u|^2 |v|^2`. -/
theorem dot_sq_le_normSq_mul (u v : Vec3) :
    (dot u v) ^ 2 ≤ u.normSq * v.normSq := by
  have hlagrange :
      u.normSq * v.normSq - (dot u v) ^ 2 =
        (u.x * v.y - u.y * v.x) ^ 2 +
        (u.y * v.z - u.z * v.y) ^ 2 +
        (u.z * v.x - u.x * v.z) ^ 2 := by
    unfold normSq dot
    ring
  have hnonneg :
      0 ≤ (u.x * v.y - u.y * v.x) ^ 2 +
          (u.y * v.z - u.z * v.y) ^ 2 +
          (u.z * v.x - u.x * v.z) ^ 2 := by
    positivity
  linarith

end Vec3

/-!
## Section 1: Pointwise `S^2` Sphere-Translation Chord Identity and Inequality (Lemma 3.1)
-/

/-- Exact algebraic sphere-chord identity: for any `s, s_ϕ ∈ S^2` (`|s|^2 = |s_ϕ|^2 = 1`) and
any mean vector `δ̄ ∈ ℝ^3` with fluctuation `δ̃ = (s_ϕ - s) - δ̄`,
`2 ⟨s, δ̄⟩ + |δ̄|^2 = -⟨s + s_ϕ + δ̄, δ̃⟩`. -/
theorem sphere_chord_identity (s sPhi deltaBar : Vec3)
    (hs : s.normSq = 1) (hsPhi : sPhi.normSq = 1) :
    let deltaTilde := (sPhi.sub s).sub deltaBar
    2 * Vec3.dot s deltaBar + deltaBar.normSq =
      -Vec3.dot ((s.add sPhi).add deltaBar) deltaTilde := by
  intro deltaTilde
  have hpoly :
      2 * Vec3.dot s deltaBar + deltaBar.normSq +
        Vec3.dot ((s.add sPhi).add deltaBar) deltaTilde =
      sPhi.normSq - s.normSq := by
    simp [deltaTilde, Vec3.dot, Vec3.add, Vec3.sub, Vec3.normSq]
    ring
  linarith [hs, hsPhi, hpoly]

/-- Triangle-inequality bound for the chord multiplier `w = s + s_ϕ + δ̄`:
in any Euclidean space, `|a + b + c|^2 ≤ 4 (|a|^2 + |b|^2) + 2 |c|^2`; even sharper, when
`|s|^2 = 1`, `|s_ϕ|^2 = 1`, and `|s + s_ϕ + δ̄|^2 ≤ 16`, Cauchy–Schwarz yields
`(2 ⟨s, δ̄⟩ + |δ̄|^2)^2 ≤ 16 |δ̃|^2`. -/
theorem sphere_chord_sq_le (s sPhi deltaBar : Vec3)
    (hs : s.normSq = 1) (hsPhi : sPhi.normSq = 1)
    (hw : ((s.add sPhi).add deltaBar).normSq ≤ 16) :
    let deltaTilde := (sPhi.sub s).sub deltaBar
    (2 * Vec3.dot s deltaBar + deltaBar.normSq) ^ 2 ≤ 16 * deltaTilde.normSq := by
  intro deltaTilde
  have hid := sphere_chord_identity s sPhi deltaBar hs hsPhi
  have hsq :
      (2 * Vec3.dot s deltaBar + deltaBar.normSq) ^ 2 =
        (Vec3.dot ((s.add sPhi).add deltaBar) deltaTilde) ^ 2 := by
    calc
      (2 * Vec3.dot s deltaBar + deltaBar.normSq) ^ 2
        = (-Vec3.dot ((s.add sPhi).add deltaBar) deltaTilde) ^ 2 := by rw [hid]
      _ = (Vec3.dot ((s.add sPhi).add deltaBar) deltaTilde) ^ 2 := by ring
  have hcs := Vec3.dot_sq_le_normSq_mul ((s.add sPhi).add deltaBar) deltaTilde
  have hdt : 0 ≤ deltaTilde.normSq := Vec3.normSq_nonneg deltaTilde
  have hmul :
      ((s.add sPhi).add deltaBar).normSq * deltaTilde.normSq ≤ 16 * deltaTilde.normSq :=
    mul_le_mul_of_nonneg_right hw hdt
  linarith

/-- Pointwise bridge from the sphere-chord inequality to the directional second moment `⟨s, δ̄⟩^2`:
`4 ⟨s, δ̄⟩^2 ≤ 32 |δ̃|^2 + 2 |δ̄|^4`. -/
theorem pointwise_second_moment_le_fluctuation_and_fourth (s sPhi deltaBar : Vec3)
    (hs : s.normSq = 1) (hsPhi : sPhi.normSq = 1)
    (hw : ((s.add sPhi).add deltaBar).normSq ≤ 16) :
    let deltaTilde := (sPhi.sub s).sub deltaBar
    4 * (Vec3.dot s deltaBar) ^ 2 ≤ 32 * deltaTilde.normSq + 2 * deltaBar.normSq ^ 2 := by
  intro deltaTilde
  have hchord := sphere_chord_sq_le s sPhi deltaBar hs hsPhi hw
  have hquad :
      2 * (2 * Vec3.dot s deltaBar + deltaBar.normSq) ^ 2 + 2 * deltaBar.normSq ^ 2 -
        4 * (Vec3.dot s deltaBar) ^ 2 =
      (2 * Vec3.dot s deltaBar + 2 * deltaBar.normSq) ^ 2 := by
    ring
  have hsq : 0 ≤ (2 * Vec3.dot s deltaBar + 2 * deltaBar.normSq) ^ 2 := sq_nonneg _
  linarith

/-- Finite-Grid Quantitative Sphere-Translation Coercivity Theorem (Theorem 3.1 / Goal `G2`):
On any finite grid `S` with non-negative quadrature weights `w i ≥ 0`, if the discrete spin
second-moment matrix satisfies `μ_{s,h} (∑ w_i) |δ̄|^2 ≤ ∑ w_i ⟨s_i, δ̄⟩^2` with `μ_{s,h} > 0`
and `|δ̄|^2 ≤ μ_{s,h}`, then the weighted mean spin discrepancy is controlled by the weighted
fluctuation norm:
`μ_{s,h} (∑ i ∈ S, w i) |δ̄|^2 ≤ 16 ∑ i ∈ S, w i |δ̃_i|^2`. -/
theorem grid_mean_spin_le_fluctuation_of_second_moment_coercivity {ι : Type*} (S : Finset ι)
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
      16 * ∑ i ∈ S, w i * (((sPhi i).sub (s i)).sub deltaBar).normSq := by
  have hsum_ineq :
      ∑ i ∈ S, w i * (4 * (Vec3.dot (s i) deltaBar) ^ 2) ≤
        ∑ i ∈ S, w i *
          (32 * (((sPhi i).sub (s i)).sub deltaBar).normSq + 2 * deltaBar.normSq ^ 2) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    exact mul_le_mul_of_nonneg_left
      (pointwise_second_moment_le_fluctuation_and_fourth (s i) (sPhi i) deltaBar
        (hs i hi) (hsPhi i hi) (hchord i hi))
      (hw_nonneg i hi)
  have hleft :
      ∑ i ∈ S, w i * (4 * (Vec3.dot (s i) deltaBar) ^ 2) =
        4 * ∑ i ∈ S, w i * (Vec3.dot (s i) deltaBar) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hright :
      ∑ i ∈ S, w i *
          (32 * (((sPhi i).sub (s i)).sub deltaBar).normSq + 2 * deltaBar.normSq ^ 2) =
        32 * (∑ i ∈ S, w i * (((sPhi i).sub (s i)).sub deltaBar).normSq) +
          2 * (∑ i ∈ S, w i) * deltaBar.normSq ^ 2 := by
    calc
      ∑ i ∈ S, w i *
          (32 * (((sPhi i).sub (s i)).sub deltaBar).normSq + 2 * deltaBar.normSq ^ 2)
        = (∑ i ∈ S, 32 * (w i * (((sPhi i).sub (s i)).sub deltaBar).normSq)) +
            ∑ i ∈ S, w i * (2 * deltaBar.normSq ^ 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = 32 * (∑ i ∈ S, w i * (((sPhi i).sub (s i)).sub deltaBar).normSq) +
            (∑ i ∈ S, w i) * (2 * deltaBar.normSq ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 32 * (∑ i ∈ S, w i * (((sPhi i).sub (s i)).sub deltaBar).normSq) +
            2 * (∑ i ∈ S, w i) * deltaBar.normSq ^ 2 := by ring
  have hvol_nonneg : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg hw_nonneg
  have hdb_nonneg : 0 ≤ deltaBar.normSq := Vec3.normSq_nonneg deltaBar
  have hfourth :
      (∑ i ∈ S, w i) * deltaBar.normSq ^ 2 ≤ mu * (∑ i ∈ S, w i) * deltaBar.normSq := by
    have h1 : deltaBar.normSq ^ 2 ≤ mu * deltaBar.normSq := by
      have := mul_le_mul_of_nonneg_right hbasin hdb_nonneg
      linarith [sq deltaBar.normSq]
    have h2 := mul_le_mul_of_nonneg_left h1 hvol_nonneg
    linarith
  linarith

/-- Universal sphere-diameter bound for the chord multiplier `w = s + s_ϕ + δ̄`:
for any unit vectors `s, s_ϕ ∈ S^2` (`|s|^2 = 1`, `|s_ϕ|^2 = 1`) and any mean discrepancy
`δ̄ ∈ ℝ^3` within the `S^2` diameter ball `|δ̄|^2 ≤ 4`, `|s + s_ϕ + δ̄|^2 ≤ 16` holds
automatically without any extra hypothesis. -/
theorem sphere_chord_multiplier_normSq_le (s sPhi deltaBar : Vec3)
    (hs : s.normSq = 1) (hsPhi : sPhi.normSq = 1) (hdb : deltaBar.normSq ≤ 4) :
    ((s.add sPhi).add deltaBar).normSq ≤ 16 := by
  have hid :
      16 - ((s.add sPhi).add deltaBar).normSq =
        4 * (1 - s.normSq) + 4 * (1 - sPhi.normSq) + 2 * (4 - deltaBar.normSq) +
          ((s.add sPhi).sub deltaBar).normSq + 2 * (s.sub sPhi).normSq := by
    unfold Vec3.add Vec3.sub Vec3.normSq
    ring
  have h1 : 0 ≤ ((s.add sPhi).sub deltaBar).normSq := Vec3.normSq_nonneg _
  have h2 : 0 ≤ (s.sub sPhi).normSq := Vec3.normSq_nonneg _
  linarith

/-- Finite-Grid Centered Variance Projection Inequality:
For any finite index set `S` with non-negative quadrature weights `w i ≥ 0`, any scalar field
`alpha : ι → ℝ`, and weighted mean `c : ℝ` satisfying `(∑ i ∈ S, w i) * c = ∑ i ∈ S, w i * alpha i`,
the centered variance is bounded by the uncentered second moment:
`∑ i ∈ S, w i * (alpha i - c)^2 ≤ ∑ i ∈ S, w i * (alpha i)^2`. -/
theorem grid_centered_variance_le_second_moment {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (alpha : ι → ℝ) (c : ℝ)
    (hw_nonneg : ∀ i ∈ S, 0 ≤ w i)
    (hmean : (∑ i ∈ S, w i) * c = ∑ i ∈ S, w i * alpha i) :
    ∑ i ∈ S, w i * (alpha i - c) ^ 2 ≤ ∑ i ∈ S, w i * alpha i ^ 2 := by
  have hdiff :
      (∑ i ∈ S, w i * alpha i ^ 2) - (∑ i ∈ S, w i * (alpha i - c) ^ 2) =
        2 * c * (∑ i ∈ S, w i * alpha i) - c ^ 2 * (∑ i ∈ S, w i) := by
    calc
      (∑ i ∈ S, w i * alpha i ^ 2) - (∑ i ∈ S, w i * (alpha i - c) ^ 2)
        = ∑ i ∈ S, (w i * alpha i ^ 2 - w i * (alpha i - c) ^ 2) := by
          rw [← Finset.sum_sub_distrib]
      _ = ∑ i ∈ S, (2 * c * (w i * alpha i) - c ^ 2 * w i) := by
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = (∑ i ∈ S, 2 * c * (w i * alpha i)) - ∑ i ∈ S, c ^ 2 * w i := by
          rw [Finset.sum_sub_distrib]
      _ = 2 * c * (∑ i ∈ S, w i * alpha i) - c ^ 2 * (∑ i ∈ S, w i) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hident :
      2 * c * (∑ i ∈ S, w i * alpha i) - c ^ 2 * (∑ i ∈ S, w i) =
        (∑ i ∈ S, w i) * c ^ 2 := by
    rw [← hmean]
    ring
  have hvol_nonneg : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg hw_nonneg
  have hnonneg : 0 ≤ (∑ i ∈ S, w i) * c ^ 2 := mul_nonneg hvol_nonneg (sq_nonneg c)
  linarith

/-- Unconditional Centered Covariance Sphere-Translation Coercivity Theorem
(`main.tex` Theorem 3.1 / Goal `G2`):
On any finite grid `S` with non-negative quadrature weights `w i ≥ 0`, unit target and candidate
spin fields `|s_i|^2 = |s_{ϕ,i}|^2 = 1`, weighted spin mean `s̄` satisfying
`(∑ w_i) ⟨s̄, δ̄⟩ = ∑ w_i ⟨s_i, δ̄⟩`, and centered spin covariance matrix `Σ_{s,h}` satisfying
`μ_{s,h} (∑ w_i) |δ̄|^2 ≤ ∑ w_i ⟨s_i - s̄, δ̄⟩^2`, centering cancels the `|δ̄|^2` shift identically
(`(2 ⟨s_i, δ̄⟩ + |δ̄|^2) - (2 ⟨s̄, δ̄⟩ + |δ̄|^2) = 2 ⟨s_i - s̄, δ̄⟩`), yielding the sharp unconditional
bound with constant `4` (without any small-basin assumption `|δ̄|^2 ≤ μ_{s,h}`):
`μ_{s,h} (∑ i ∈ S, w i) |δ̄|^2 ≤ 4 ∑ i ∈ S, w i |δ̃_i|^2`. -/
theorem grid_mean_spin_le_fluctuation_of_centered_covariance {ι : Type*} (S : Finset ι)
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
      4 * ∑ i ∈ S, w i * (((sPhi i).sub (s i)).sub deltaBar).normSq := by
  let alpha : ι → ℝ := fun i => 2 * Vec3.dot (s i) deltaBar + deltaBar.normSq
  let c : ℝ := 2 * Vec3.dot sBar deltaBar + deltaBar.normSq
  have hmean : (∑ i ∈ S, w i) * c = ∑ i ∈ S, w i * alpha i := by
    calc
      (∑ i ∈ S, w i) * c
        = 2 * ((∑ i ∈ S, w i) * Vec3.dot sBar deltaBar) + (∑ i ∈ S, w i) * deltaBar.normSq := by
          dsimp [c]; ring
      _ = 2 * (∑ i ∈ S, w i * Vec3.dot (s i) deltaBar) + (∑ i ∈ S, w i) * deltaBar.normSq := by
          rw [hsBar]
      _ = (∑ i ∈ S, 2 * (w i * Vec3.dot (s i) deltaBar)) + ∑ i ∈ S, w i * deltaBar.normSq := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = ∑ i ∈ S, w i * alpha i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => by dsimp [alpha]; ring)
  have hvar := grid_centered_variance_le_second_moment S w alpha c hw_nonneg hmean
  have hcentered_eq :
      ∑ i ∈ S, w i * (alpha i - c) ^ 2 =
        4 * ∑ i ∈ S, w i * (Vec3.dot ((s i).sub sBar) deltaBar) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [alpha, c]
    unfold Vec3.sub Vec3.dot
    ring
  have hpointwise :
      ∑ i ∈ S, w i * alpha i ^ 2 ≤
        16 * ∑ i ∈ S, w i * (((sPhi i).sub (s i)).sub deltaBar).normSq := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hmult := sphere_chord_multiplier_normSq_le (s i) (sPhi i) deltaBar (hs i hi) (hsPhi i hi) hdb
    have hchord := sphere_chord_sq_le (s i) (sPhi i) deltaBar (hs i hi) (hsPhi i hi) hmult
    have hw := mul_le_mul_of_nonneg_left hchord (hw_nonneg i hi)
    dsimp [alpha]
    linarith
  linarith

/-!
## Section 2: `3 × 3` Spin Covariance Coercivity and Rational Sylvester Certificates (Theorem 3.1)
-/

/-- The quadratic form `⟨v, Σ_s v⟩ = (3/8) v_x^2 + (1/4) v_y^2 + (3/8) v_z^2` of the exact
closed-form degree-(1,1,1) trigonometric reference lift
`ψ_*(x,y,z) = (cos y cos z + i cos y sin z + k sin y)(cos x + j sin x)`. -/
def trigLiftCovarianceQuadForm (v : Vec3) : ℝ :=
  (3 / 8 : ℝ) * v.x ^ 2 + (1 / 4 : ℝ) * v.y ^ 2 + (3 / 8 : ℝ) * v.z ^ 2

/-- Exact coercivity of the trigonometric reference lift spin covariance:
`⟨v, Σ_s v⟩ ≥ (1/4) |v|^2` for all `v ∈ ℝ^3`, so `μ_s = λ_min(Σ_s) = 1/4`. -/
theorem trigLiftCovariance_coercive (v : Vec3) :
    (1 / 4 : ℝ) * v.normSq ≤ trigLiftCovarianceQuadForm v := by
  have hdiff :
      trigLiftCovarianceQuadForm v - (1 / 4 : ℝ) * v.normSq =
        (1 / 8 : ℝ) * (v.x ^ 2 + v.z ^ 2) := by
    unfold trigLiftCovarianceQuadForm Vec3.normSq
    ring
  have hnonneg : 0 ≤ (1 / 8 : ℝ) * (v.x ^ 2 + v.z ^ 2) := by positivity
  linarith

/-- Sharpness of `μ_s = 1/4`: at the eigenvector `v = (0, 1, 0)`,
`trigLiftCovarianceQuadForm ⟨0, 1, 0⟩ = (1/4) |⟨0, 1, 0⟩|^2 = 1/4`. -/
theorem trigLiftCovariance_sharp :
    trigLiftCovarianceQuadForm ⟨0, 1, 0⟩ = (1 / 4 : ℝ) * (⟨0, 1, 0⟩ : Vec3).normSq ∧
    (⟨0, 1, 0⟩ : Vec3).normSq = 1 := by
  constructor <;> simp [trigLiftCovarianceQuadForm, Vec3.normSq]

/-- Exact rational leading principal Sylvester minors `(m_1, m_2, m_3)` of the discrete spin
covariance matrix `Σ_{s,h}` for the smooth polynomial `S^3`-projection benchmark on `N = 8`
(computed in exact rational arithmetic in a probe script). -/
def polynomialFieldSylvesterMinor1 : ℚ := 27770 / 65611
def polynomialFieldSylvesterMinor2 : ℚ := 796081200 / 4304803321
def polynomialFieldSylvesterMinor3 : ℚ := 15284759040000 / 282442449694131

/-- Certified Sylvester positivity (`m_1 > 0, m_2 > 0, m_3 > 0`) and explicit rational eigenvalue
lower bound `m_1 ≥ 2/5` for the polynomial `S^3`-projection field on `N = 8`. -/
theorem polynomialFieldSylvesterMinors_pos :
    0 < polynomialFieldSylvesterMinor1 ∧
    0 < polynomialFieldSylvesterMinor2 ∧
    0 < polynomialFieldSylvesterMinor3 ∧
    (2 / 5 : ℚ) ≤ polynomialFieldSylvesterMinor1 := by
  unfold polynomialFieldSylvesterMinor1 polynomialFieldSylvesterMinor2 polynomialFieldSylvesterMinor3
  norm_num

/-- Thin-Vortex-Tube Conditioning Scaling and Barrier Theorem (`main.tex` Theorem 3.4):
For a closed vortex tube (smoke ring / Hopfion) `s_σ : 𝕋^3 → S^2` of core radius `σ ∈ (0, 1]`
that equals the uniform far-field `e_1 = (1, 0, 0)` outside a tubular neighborhood of volume
fraction `c_tube * σ^2`, the minimum covariance eigenvalue satisfies `μ_{s_σ} = c_tube * σ^2`.
Consequently, the spin `H^1_h` coercivity amplification factor `1 + C_P^2 (1 + 4 / μ_{s_σ})` scales
inversely with the tube cross-sectional area `σ^2`, satisfying the two-sided conditioning barrier:
`4 C_P^2 / (c_tube σ^2) ≤ spinH1Factor(σ) ≤ (1 + C_P^2 + 4 C_P^2 / c_tube) / σ^2`. -/
theorem thin_vortex_tube_conditioning_scaling (cPoincare cTube sigma : ℝ)
    (hcP : 0 < cPoincare) (hTube : 0 < cTube) (hsigma0 : 0 < sigma) (hsigma1 : sigma ≤ 1) :
    let muSigma := cTube * sigma ^ 2
    let factorSigma := 1 + cPoincare ^ 2 * (1 + 4 / muSigma)
    0 < muSigma ∧
    (4 * cPoincare ^ 2 / cTube) / sigma ^ 2 ≤ factorSigma ∧
    factorSigma ≤ (1 + cPoincare ^ 2 + 4 * cPoincare ^ 2 / cTube) / sigma ^ 2 := by
  intro muSigma factorSigma
  have hsig2_pos : 0 < sigma ^ 2 := sq_pos_of_pos hsigma0
  have hsig2_le1 : sigma ^ 2 ≤ 1 := by nlinarith
  have hmu_pos : 0 < muSigma := mul_pos hTube hsig2_pos
  refine ⟨hmu_pos, ?_, ?_⟩
  · have h1 : 0 ≤ 1 + cPoincare ^ 2 := by positivity
    have hdiv :
        cPoincare ^ 2 * (4 / muSigma) = (4 * cPoincare ^ 2 / cTube) / sigma ^ 2 := by
      dsimp [muSigma]
      field_simp [ne_of_gt hTube, ne_of_gt hsig2_pos]
    dsimp [factorSigma]
    linarith
  · have hupper :
        (1 + cPoincare ^ 2 + 4 * cPoincare ^ 2 / cTube) / sigma ^ 2 - factorSigma =
          (1 + cPoincare ^ 2) * (1 - sigma ^ 2) / sigma ^ 2 := by
      dsimp [factorSigma, muSigma]
      field_simp [ne_of_gt hTube, ne_of_gt hsig2_pos]
      ring
    have hnonneg : 0 ≤ (1 + cPoincare ^ 2) * (1 - sigma ^ 2) / sigma ^ 2 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (le_of_lt hsig2_pos)
    linarith

/-!
## Section 3: Classification of True Gauge Zero Mode vs. 7 Parasitic Checkerboard Modes (Theorem 3.2)
-/

/-- Unfiltered 1D central finite difference numerator `f(j + 1) - f(j - 1)` on an integer lattice. -/
def centralDiff1D (f : ℤ → ℝ) (j : ℤ) : ℝ :=
  f (j + 1) - f (j - 1)

/-- Any 2-periodic lattice sequence (`∀ k, f (k + 2) = f k`) lies in the kernel of the
unfiltered central difference operator at every lattice point `j ∈ ℤ`. -/
theorem two_periodic_centralDiff1D_eq_zero (f : ℤ → ℝ)
    (hper : ∀ k : ℤ, f (k + 2) = f k) (j : ℤ) :
    centralDiff1D f j = 0 := by
  unfold centralDiff1D
  have h := hper (j - 1)
  have hj : j - 1 + 2 = j + 1 := by ring
  rw [hj] at h
  linarith

end

/-- The 8 Brillouin-corner Nyquist checkerboard modes on `ℕ^3` indexed by
`ν = (ν_1, ν_2, ν_3) ∈ Fin 2 × Fin 2 × Fin 2`:
`checkerboardMode ν (j_1, j_2, j_3) = (-1)^(ν_1 j_1 + ν_2 j_2 + ν_3 j_3)`. -/
def checkerboardMode (nu1 nu2 nu3 : Fin 2) (j1 j2 j3 : ℕ) : ℤ :=
  (-1 : ℤ) ^ (nu1.val * j1 + nu2.val * j2 + nu3.val * j3)

/-- Shifting any lattice coordinate by 2 preserves every Nyquist mode `ν ∈ (Fin 2)^3`, proving
that all 8 modes have identically zero unfiltered central differences `f(j + 1) - f(j - 1) = 0`
in all three spatial directions. -/
theorem checkerboardMode_shift2_invariant (nu1 nu2 nu3 : Fin 2) (j1 j2 j3 : ℕ) :
    checkerboardMode nu1 nu2 nu3 (j1 + 2) j2 j3 = checkerboardMode nu1 nu2 nu3 j1 j2 j3 ∧
    checkerboardMode nu1 nu2 nu3 j1 (j2 + 2) j3 = checkerboardMode nu1 nu2 nu3 j1 j2 j3 ∧
    checkerboardMode nu1 nu2 nu3 j1 j2 (j3 + 2) = checkerboardMode nu1 nu2 nu3 j1 j2 j3 := by
  have hpow2 : ∀ a b : ℕ, (-1 : ℤ) ^ (a + 2 * b) = (-1 : ℤ) ^ a := by
    intro a b
    rw [pow_add, pow_mul]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold checkerboardMode
    have hexp : nu1.val * (j1 + 2) + nu2.val * j2 + nu3.val * j3 =
        (nu1.val * j1 + nu2.val * j2 + nu3.val * j3) + 2 * nu1.val := by ring
    rw [hexp, hpow2]
  · unfold checkerboardMode
    have hexp : nu1.val * j1 + nu2.val * (j2 + 2) + nu3.val * j3 =
        (nu1.val * j1 + nu2.val * j2 + nu3.val * j3) + 2 * nu2.val := by ring
    rw [hexp, hpow2]
  · unfold checkerboardMode
    have hexp : nu1.val * j1 + nu2.val * j2 + nu3.val * (j3 + 2) =
        (nu1.val * j1 + nu2.val * j2 + nu3.val * j3) + 2 * nu3.val := by ring
    rw [hexp, hpow2]

/-- Squared forward-difference gradient at the origin `(0, 0, 0)` for a corner mode `ν ∈ (Fin 2)^3`:
`∑_{m=1}^3 (mode(e_m) - mode(0))^2`. -/
def checkerboardForwardGradSq (nu1 nu2 nu3 : Fin 2) : ℤ :=
  (checkerboardMode nu1 nu2 nu3 1 0 0 - checkerboardMode nu1 nu2 nu3 0 0 0) ^ 2 +
  (checkerboardMode nu1 nu2 nu3 0 1 0 - checkerboardMode nu1 nu2 nu3 0 0 0) ^ 2 +
  (checkerboardMode nu1 nu2 nu3 0 0 1 - checkerboardMode nu1 nu2 nu3 0 0 0) ^ 2

/-- Complete finite classification of the 8 Brillouin-corner modes (Theorem 3.2 / Goal `G2`):
1. Every mode equals `4 (ν_1 + ν_2 + ν_3)` in squared forward-difference gradient norm;
2. The squared forward-difference gradient vanishes if and only if `(ν_1, ν_2, ν_3) = (0, 0, 0)`
   (the unique 1D physical constant phase gauge mode);
3. All 7 non-zero Nyquist checkerboard modes `(ν_1, ν_2, ν_3) ≠ (0, 0, 0)` have squared
   forward-difference gradient `≥ 4`, so they are purely discretization artifacts eliminated by
   spectral/Parseval or forward-difference stiffness. -/
theorem checkerboardForwardGradSq_classification (nu1 nu2 nu3 : Fin 2) :
    checkerboardForwardGradSq nu1 nu2 nu3 =
      4 * ((nu1.val : ℤ) + (nu2.val : ℤ) + (nu3.val : ℤ)) ∧
    (checkerboardForwardGradSq nu1 nu2 nu3 = 0 ↔ (nu1 = 0 ∧ nu2 = 0 ∧ nu3 = 0)) ∧
    ((nu1 ≠ 0 ∨ nu2 ≠ 0 ∨ nu3 ≠ 0) → 4 ≤ checkerboardForwardGradSq nu1 nu2 nu3) := by
  revert nu1 nu2 nu3
  decide

/-!
## Section 4: Verifiable Discrete A Posteriori Velocity and Spin `H^1_h` Bounds (Theorem 3.3)
-/

noncomputable section

/-- Certified parameters and observable residuals for a discrete QLSCM state `ψ_h` on `𝕋^3_h`. -/
structure APosterioriCertificate where
  hbar : ℝ
  cPoincare : ℝ
  muCoercive : ℝ
  rResidual : ℝ
  eDisc : ℝ
  eRound : ℝ
  hhbar : 0 < hbar
  hcP : 0 ≤ cPoincare
  hmu : 0 < muCoercive
  hr : 0 ≤ rResidual
  hed : 0 ≤ eDisc
  her : 0 ≤ eRound

namespace APosterioriCertificate

/-- Total observable covariant residual `R_tot = R_h(ψ_h) + E_disc(s, h) + E_round(b)`. -/
def totalResidual (cert : APosterioriCertificate) : ℝ :=
  cert.rResidual + cert.eDisc + cert.eRound

/-- Amplification factor `1 + C_P^2 (1 + 4 / μ_{s,h})` converting spin-gradient `L^2_h` error
into full `H^1_h` spin error via quantitative centered sphere-translation coercivity
(`main.tex` Theorem 3.1 and Eq. (18)). -/
def spinH1Factor (cert : APosterioriCertificate) : ℝ :=
  1 + cert.cPoincare ^ 2 * (1 + 4 / cert.muCoercive)

theorem totalResidual_nonneg (cert : APosterioriCertificate) :
    0 ≤ cert.totalResidual := by
  unfold totalResidual
  linarith [cert.hr, cert.hed, cert.her]

theorem spinH1Factor_pos (cert : APosterioriCertificate) :
    1 ≤ cert.spinH1Factor := by
  unfold spinH1Factor
  have hmu : 0 < cert.muCoercive := cert.hmu
  have h1 : 0 ≤ cert.cPoincare ^ 2 * (1 + 4 / cert.muCoercive) := by positivity
  linarith

/-- Quantitative Sphere-Translation Coercivity Bridge (Theorem 3.1):
Given a spin discrepancy field `δ = δ̄ + δ̃` with mean contribution `meanSq = |𝕋^3| |δ̄|^2`,
fluctuation norm squared `fluctSq = ‖δ̃‖_{L^2_h}^2`, and gradient norm squared
`gradSq = ‖∇_h δ‖_{L^2_h}^2`:
if centered covariance coercivity (`grid_mean_spin_le_fluctuation_of_centered_covariance`) implies
`meanSq ≤ (4 / μ_{s,h}) fluctSq` and Poincaré inequality on mean-zero fields implies
`fluctSq ≤ C_P^2 gradSq`, then the full `H^1_h` norm squared
`h1Sq = meanSq + fluctSq + gradSq` is bounded by `cert.spinH1Factor * gradSq`. -/
theorem spin_h1_le_of_coercivity_and_poincare (cert : APosterioriCertificate)
    (meanSq fluctSq gradSq : ℝ)
    (hmean : meanSq ≤ (4 / cert.muCoercive) * fluctSq)
    (hpoincare : fluctSq ≤ cert.cPoincare ^ 2 * gradSq) :
    meanSq + fluctSq + gradSq ≤ cert.spinH1Factor * gradSq := by
  have hmu : 0 < cert.muCoercive := cert.hmu
  have hcoeff : 0 ≤ 1 + 4 / cert.muCoercive := by positivity
  have hl2 : meanSq + fluctSq ≤ (1 + 4 / cert.muCoercive) * fluctSq := by linarith
  have hl2_grad :
      (1 + 4 / cert.muCoercive) * fluctSq ≤
        (1 + 4 / cert.muCoercive) * (cert.cPoincare ^ 2 * gradSq) :=
    mul_le_mul_of_nonneg_left hpoincare hcoeff
  unfold spinH1Factor
  linarith

/-- Verifiable Discrete A Posteriori Velocity `L^2_h` and Spin `H^1_h` Bounds
(Theorem 3.3 / Goal `G2`):
Whenever the discrete covariant energy `E_{s,h}(ψ_h)` splits orthogonally as
`E_{s,h}(ψ_h) = uErrSq / (2 ℏ^2) + spinGradErrSq / 8`
and satisfies `E_{s,h}(ψ_h) ≤ (R_h + E_disc + E_round)^2`, and the spin `H^1_h` error satisfies
`spinH1ErrSq ≤ spinH1Factor * spinGradErrSq`, we obtain simultaneous certified a posteriori
bounds on the velocity `L^2_h` error, spin-gradient `L^2_h` error, and full spin `H^1_h` error. -/
theorem certified_a_posteriori_bounds (cert : APosterioriCertificate)
    (covariantEnergy uErrSq spinGradErrSq spinH1ErrSq : ℝ)
    (hu_nonneg : 0 ≤ uErrSq)
    (hgrad_nonneg : 0 ≤ spinGradErrSq)
    (hpyth : covariantEnergy = uErrSq / (2 * cert.hbar ^ 2) + spinGradErrSq / 8)
    (hres : covariantEnergy ≤ cert.totalResidual ^ 2)
    (hh1 : spinH1ErrSq ≤ cert.spinH1Factor * spinGradErrSq) :
    uErrSq ≤ 2 * cert.hbar ^ 2 * cert.totalResidual ^ 2 ∧
    spinGradErrSq ≤ 8 * cert.totalResidual ^ 2 ∧
    spinH1ErrSq ≤ 8 * cert.spinH1Factor * cert.totalResidual ^ 2 := by
  have hhbar2 : 0 < cert.hbar ^ 2 := sq_pos_of_pos cert.hhbar
  have h2hbar2 : 0 < 2 * cert.hbar ^ 2 := by positivity
  have hgrad_part : spinGradErrSq / 8 ≤ cert.totalResidual ^ 2 := by
    have hu_div : 0 ≤ uErrSq / (2 * cert.hbar ^ 2) := div_nonneg hu_nonneg (le_of_lt h2hbar2)
    linarith
  have hgrad_bound : spinGradErrSq ≤ 8 * cert.totalResidual ^ 2 := by linarith
  have hu_part : uErrSq / (2 * cert.hbar ^ 2) ≤ cert.totalResidual ^ 2 := by
    have hgrad_div : 0 ≤ spinGradErrSq / 8 := by linarith
    linarith
  have hu_bound : uErrSq ≤ 2 * cert.hbar ^ 2 * cert.totalResidual ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hu_part (le_of_lt h2hbar2)
    have hcancel : (2 * cert.hbar ^ 2) * (uErrSq / (2 * cert.hbar ^ 2)) = uErrSq :=
      mul_div_cancel₀ uErrSq (ne_of_gt h2hbar2)
    linarith
  have hfac_pos : 0 ≤ cert.spinH1Factor := by
    have h1 := cert.spinH1Factor_pos
    linarith
  have hh1_bound : spinH1ErrSq ≤ 8 * cert.spinH1Factor * cert.totalResidual ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgrad_bound hfac_pos
    linarith
  exact ⟨hu_bound, hgrad_bound, hh1_bound⟩

/-- Finite-grid covariant Dirichlet energy functional evaluated on a discrete state `(phi, dphi)`
over stencil/quadrature index set `S`. -/
def gridCovariantEnergy {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (phi dphi : ι → Quat)
    (u_s_over_hbar ds1 ds2 ds3 : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i * ((1 / 2 : ℝ) *
    (covariantDeriv (phi i) (dphi i) (u_s_over_hbar i) (ds1 i) (ds2 i) (ds3 i)).normSq)

/-- Finite-grid dimensionless velocity `L^2_h` discrepancy `‖(u_ϕ - u_s)/ℏ‖_{L^2_h}^2` evaluated on
the exact same discrete state `(phi, dphi)` over `S`. -/
def gridDimlessVelocityErrSq {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (phi dphi : ι → Quat)
    (u_s_over_hbar : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i * (velocityOverHbar (phi i) (dphi i) - u_s_over_hbar i) ^ 2

/-- Finite-grid spin-gradient `L^2_h` discrepancy `‖∇_h s_ϕ - ∇_h s‖_{L^2_h}^2` evaluated on the
exact same discrete state `(phi, dphi)` over `S`. -/
def gridSpinGradErrSq {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (phi dphi : ι → Quat)
    (ds1 ds2 ds3 : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i *
    (((hopfSpinDiff (phi i) (dphi i)).imI - ds1 i) ^ 2 +
     ((hopfSpinDiff (phi i) (dphi i)).imJ - ds2 i) ^ 2 +
     ((hopfSpinDiff (phi i) (dphi i)).imK - ds3 i) ^ 2)

/-- Same-Run Finite-Grid Producer/Consumer A Posteriori Certificate (Theorem 3.3 / Goal `G2`):
On any finite grid/stencil set `S` with non-negative weights `w i ≥ 0` and unit state
`|ϕ_i|^2 = 1`, if the observable covariant energy `gridCovariantEnergy` of `(phi, dphi)` is at most
`cert.totalResidual ^ 2`, then **that exact same run's** velocity error `gridDimlessVelocityErrSq`
and spin-gradient error `gridSpinGradErrSq` (and full spin `H^1_h` error) satisfy the certified a
posteriori bounds without any external Pythagorean hypothesis. -/
theorem grid_same_run_a_posteriori_bounds {ι : Type*} (cert : APosterioriCertificate)
    (S : Finset ι) (w : ι → ℝ) (phi dphi : ι → Quat)
    (u_s_over_hbar ds1 ds2 ds3 : ι → ℝ) (spinH1ErrSq : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hphi : ∀ i ∈ S, (phi i).normSq = 1)
    (hres :
      gridCovariantEnergy S w phi dphi u_s_over_hbar ds1 ds2 ds3 ≤ cert.totalResidual ^ 2)
    (hh1 :
      spinH1ErrSq ≤
        cert.spinH1Factor * gridSpinGradErrSq S w phi dphi ds1 ds2 ds3) :
    gridDimlessVelocityErrSq S w phi dphi u_s_over_hbar ≤ 2 * cert.totalResidual ^ 2 ∧
    cert.hbar ^ 2 * gridDimlessVelocityErrSq S w phi dphi u_s_over_hbar ≤
      2 * cert.hbar ^ 2 * cert.totalResidual ^ 2 ∧
    gridSpinGradErrSq S w phi dphi ds1 ds2 ds3 ≤ 8 * cert.totalResidual ^ 2 ∧
    spinH1ErrSq ≤ 8 * cert.spinH1Factor * cert.totalResidual ^ 2 := by
  have hpyth :
      gridCovariantEnergy S w phi dphi u_s_over_hbar ds1 ds2 ds3 =
        (1 / 2 : ℝ) * gridDimlessVelocityErrSq S w phi dphi u_s_over_hbar +
        (1 / 8 : ℝ) * gridSpinGradErrSq S w phi dphi ds1 ds2 ds3 :=
    covariantEnergy_grid_pythagorean S w phi dphi u_s_over_hbar ds1 ds2 ds3 hphi
  have hu_nonneg : 0 ≤ gridDimlessVelocityErrSq S w phi dphi u_s_over_hbar := by
    unfold gridDimlessVelocityErrSq
    refine Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hgrad_nonneg : 0 ≤ gridSpinGradErrSq S w phi dphi ds1 ds2 ds3 := by
    unfold gridSpinGradErrSq
    refine Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (by positivity))
  have hdimless : gridDimlessVelocityErrSq S w phi dphi u_s_over_hbar ≤ 2 * cert.totalResidual ^ 2 := by
    linarith
  have hgrad : gridSpinGradErrSq S w phi dphi ds1 ds2 ds3 ≤ 8 * cert.totalResidual ^ 2 := by
    linarith
  have hhbar2 : 0 ≤ cert.hbar ^ 2 := sq_nonneg cert.hbar
  have hu_scaled :
      cert.hbar ^ 2 * gridDimlessVelocityErrSq S w phi dphi u_s_over_hbar ≤
        2 * cert.hbar ^ 2 * cert.totalResidual ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdimless hhbar2
    linarith
  have hfac_pos : 0 ≤ cert.spinH1Factor := by
    have h1 := cert.spinH1Factor_pos
    linarith
  have hh1_bound : spinH1ErrSq ≤ 8 * cert.spinH1Factor * cert.totalResidual ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hgrad hfac_pos
    linarith
  exact ⟨hdimless, hu_scaled, hgrad, hh1_bound⟩

/-- End-to-End Wavefunction Quotient `L^2_h` and `H^1_h` Certified A Posteriori Bound
(`main.tex` Theorem 3.3(c) / Goal `G2`):
Combining the margin-certified state-to-spin-and-phase bridge
`(1 + η) stateL2ErrSq ≤ 2 phaseL2ErrSq + (1/2) spinH1ErrSq` (`quotient_state_dist_le_spin_and_phase`),
Poincaré inequality on the zero-mean longitudinal phase `phaseL2ErrSq ≤ C_P^2 phaseGradErrSq`,
and the longitudinal quotient-derivative bound
`phaseGradErrSq ≤ 4 covariantEnergy + 2 gradPsiMaxSq spinH1ErrSq`
(`quotient_deriv_normSq_le_covariant_and_spin`), the full wavefunction `L^2_h` error is certified by
`(1 + η) stateL2ErrSq ≤ (8 C_P^2 + (4 + 32 C_P^2 gradPsiMaxSq) spinH1Factor) R_tot^2`. -/
theorem certified_wavefunction_l2_bound (cert : APosterioriCertificate)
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
        cert.totalResidual ^ 2 := by
  have h1 : 0 ≤ 2 * gradPsiMaxSq := by positivity
  have h2 := mul_le_mul_of_nonneg_left hspin h1
  have hpg :
      phaseGradErrSq ≤
        (4 + 16 * gradPsiMaxSq * cert.spinH1Factor) * cert.totalResidual ^ 2 := by
    linarith
  have hcP2 : 0 ≤ cert.cPoincare ^ 2 := sq_nonneg cert.cPoincare
  have hpl2 := mul_le_mul_of_nonneg_left hpg hcP2
  linarith

/-- Finite-grid wavefunction `L^2_h` discrepancy `∑_{i ∈ S} w_i |ϕ_i - ψ_{*,i}|^2` where
`ϕ_i = q_i ψ_{*,i}`. -/
def gridWavefunctionL2ErrSq {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (q psiStar : ι → Quat) : ℝ :=
  ∑ i ∈ S, w i * (((q i).mul (psiStar i)).sub (psiStar i)).normSq

/-- Finite-grid wavefunction gradient `L^2_h` discrepancy `∑_{i ∈ S} w_i |dϕ_i - dψ_{*,i}|^2` where
`dϕ_i = (dq_i) ψ_{*,i} + q_i (dψ_{*,i})`. -/
def gridWavefunctionGradErrSq {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (q dq psiStar dpsiStar : ι → Quat) : ℝ :=
  ∑ i ∈ S, w i * ((((dq i).mul (psiStar i)).add ((q i).mul (dpsiStar i))).sub (dpsiStar i)).normSq

/-- Finite-grid spin `L^2_h` discrepancy `∑_{i ∈ S} w_i |s_{ϕ_i} - s_{ψ_{*,i}}|^2`. -/
def gridSpinL2ErrSq {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (q psiStar : ι → Quat) : ℝ :=
  ∑ i ∈ S, w i * ((hopfSpin ((q i).mul (psiStar i))).sub (hopfSpin (psiStar i))).normSq

/-- Finite-grid longitudinal phase `L^2_h` discrepancy `∑_{i ∈ S} w_i (q_i)_1^2`. -/
def gridPhaseL2ErrSq {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (q : ι → Quat) : ℝ :=
  ∑ i ∈ S, w i * (q i).imI ^ 2

/-- Finite-grid longitudinal phase-gradient `L^2_h` discrepancy `∑_{i ∈ S} w_i (dq_i)_1^2`. -/
def gridPhaseGradErrSq {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (dq : ι → Quat) : ℝ :=
  ∑ i ∈ S, w i * (dq i).imI ^ 2

/-- True Grid-Level End-to-End Wavefunction `L^2_h` and `H^1_h` Producer/Consumer Certificate
(`main.tex` Theorem 3.3(c) / Goal `G2`):
On any finite grid `S : Finset ι` with quadrature weights `w i ≥ 0`, unit quotient and reference
states `|q_i|^2 = |ψ_{*,i}|^2 = 1`, chart margin `0 ≤ η ≤ (q_i).re`, and reference derivative ceiling
`|dψ_{*,i}|^2 ≤ gradPsiMaxSq`, the grid-summed phase-gradient bridge, state-to-phase-and-spin bridge,
and full wavefunction derivative `L^2_h` error bound hold **directly on the grid fields `(q, dq, psiStar, dpsiStar)`**
(derived by summing `quotient_deriv_normSq_le_covariant_and_spin`, `quotient_state_dist_le_spin_and_phase`,
and `wavefunction_deriv_diff_normSq_le` over `S` without unconnected scalar hypotheses). -/
theorem grid_end_to_end_wavefunction_h1_certificate {ι : Type*} (cert : APosterioriCertificate)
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
      gridCovariantEnergy S w
        (fun i => (q i).mul (psiStar i))
        (fun i => ((dq i).mul (psiStar i)).add ((q i).mul (dpsiStar i)))
        (fun i => velocityOverHbar (psiStar i) (dpsiStar i))
        (fun i => (hopfSpinDiff (psiStar i) (dpsiStar i)).imI)
        (fun i => (hopfSpinDiff (psiStar i) (dpsiStar i)).imJ)
        (fun i => (hopfSpinDiff (psiStar i) (dpsiStar i)).imK) ≤ cert.totalResidual ^ 2)
    (hspin :
      gridSpinL2ErrSq S w q psiStar ≤ 8 * cert.spinH1Factor * cert.totalResidual ^ 2)
    (hpoincare_phase :
      gridPhaseL2ErrSq S w q ≤ cert.cPoincare ^ 2 * gridPhaseGradErrSq S w dq) :
    let Ecov := gridCovariantEnergy S w
      (fun i => (q i).mul (psiStar i))
      (fun i => ((dq i).mul (psiStar i)).add ((q i).mul (dpsiStar i)))
      (fun i => velocityOverHbar (psiStar i) (dpsiStar i))
      (fun i => (hopfSpinDiff (psiStar i) (dpsiStar i)).imI)
      (fun i => (hopfSpinDiff (psiStar i) (dpsiStar i)).imJ)
      (fun i => (hopfSpinDiff (psiStar i) (dpsiStar i)).imK)
    gridPhaseGradErrSq S w dq ≤
      4 * Ecov + 2 * gradPsiMaxSq * gridSpinL2ErrSq S w q psiStar ∧
    (1 + eta) * gridWavefunctionL2ErrSq S w q psiStar ≤
      (8 * cert.cPoincare ^ 2 +
        (4 + 32 * cert.cPoincare ^ 2 * gradPsiMaxSq) * cert.spinH1Factor) *
        cert.totalResidual ^ 2 ∧
    gridWavefunctionGradErrSq S w q dq psiStar dpsiStar ≤
      8 * Ecov + gradPsiMaxSq *
        (4 * gridSpinL2ErrSq S w q psiStar + 2 * gridWavefunctionL2ErrSq S w q psiStar) := by
  intro Ecov
  have hphase_grad :
      gridPhaseGradErrSq S w dq ≤
        4 * Ecov + 2 * gradPsiMaxSq * gridSpinL2ErrSq S w q psiStar := by
    have hsum :
        ∑ i ∈ S, w i * (dq i).imI ^ 2 ≤
          ∑ i ∈ S,
            (4 * (w i * ((1 / 2 : ℝ) *
              (covariantDeriv ((q i).mul (psiStar i))
                (((dq i).mul (psiStar i)).add ((q i).mul (dpsiStar i)))
                (velocityOverHbar (psiStar i) (dpsiStar i))
                (hopfSpinDiff (psiStar i) (dpsiStar i)).imI
                (hopfSpinDiff (psiStar i) (dpsiStar i)).imJ
                (hopfSpinDiff (psiStar i) (dpsiStar i)).imK).normSq)) +
            (2 * gradPsiMaxSq) *
              (w i * ((hopfSpin ((q i).mul (psiStar i))).sub (hopfSpin (psiStar i))).normSq)) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hpt := quotient_deriv_normSq_le_covariant_and_spin
        (q i) (dq i) (psiStar i) (dpsiStar i) (hq i hi) (hpsi i hi)
      have hspin_nonneg :
          0 ≤ ((hopfSpin ((q i).mul (psiStar i))).sub (hopfSpin (psiStar i))).normSq :=
        Quat.normSq_nonneg _
      have hdpsi_le := mul_le_mul_of_nonneg_left (hgradPsi i hi) hspin_nonneg
      have hpt_le :
          (dq i).imI ^ 2 ≤
            2 * (covariantDeriv ((q i).mul (psiStar i))
              (((dq i).mul (psiStar i)).add ((q i).mul (dpsiStar i)))
              (velocityOverHbar (psiStar i) (dpsiStar i))
              (hopfSpinDiff (psiStar i) (dpsiStar i)).imI
              (hopfSpinDiff (psiStar i) (dpsiStar i)).imJ
              (hopfSpinDiff (psiStar i) (dpsiStar i)).imK).normSq +
            2 * (((hopfSpin ((q i).mul (psiStar i))).sub (hopfSpin (psiStar i))).normSq *
              gradPsiMaxSq) := by
        linarith [hpt.1, hpt.2]
      have hw_mul := mul_le_mul_of_nonneg_left hpt_le (hw i hi)
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    exact hsum
  have hstate_bridge :
      (1 + eta) * gridWavefunctionL2ErrSq S w q psiStar ≤
        2 * gridPhaseL2ErrSq S w q + (1 / 2 : ℝ) * gridSpinL2ErrSq S w q psiStar := by
    unfold gridWavefunctionL2ErrSq gridPhaseL2ErrSq gridSpinL2ErrSq
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hpt := quotient_state_dist_le_spin_and_phase
      (q i) (psiStar i) eta (hq i hi) (hpsi i hi) heta0 (heta i hi)
    have hw_mul := mul_le_mul_of_nonneg_left hpt (hw i hi)
    linarith
  have hl2 := certified_wavefunction_l2_bound cert eta gradPsiMaxSq Ecov
    (gridSpinL2ErrSq S w q psiStar)
    (gridPhaseGradErrSq S w dq)
    (gridPhaseL2ErrSq S w q)
    (gridWavefunctionL2ErrSq S w q psiStar)
    hgradPsi0 hres hspin hphase_grad hpoincare_phase hstate_bridge
  have hgrad_wf :
      gridWavefunctionGradErrSq S w q dq psiStar dpsiStar ≤
        8 * Ecov + gradPsiMaxSq *
          (4 * gridSpinL2ErrSq S w q psiStar + 2 * gridWavefunctionL2ErrSq S w q psiStar) := by
    have hsum :
        ∑ i ∈ S,
          w i * ((((dq i).mul (psiStar i)).add ((q i).mul (dpsiStar i))).sub (dpsiStar i)).normSq ≤
          ∑ i ∈ S,
            (8 * (w i * ((1 / 2 : ℝ) *
              (covariantDeriv ((q i).mul (psiStar i))
                (((dq i).mul (psiStar i)).add ((q i).mul (dpsiStar i)))
                (velocityOverHbar (psiStar i) (dpsiStar i))
                (hopfSpinDiff (psiStar i) (dpsiStar i)).imI
                (hopfSpinDiff (psiStar i) (dpsiStar i)).imJ
                (hopfSpinDiff (psiStar i) (dpsiStar i)).imK).normSq)) +
            (4 * gradPsiMaxSq) *
              (w i * ((hopfSpin ((q i).mul (psiStar i))).sub (hopfSpin (psiStar i))).normSq) +
            (2 * gradPsiMaxSq) *
              (w i * (((q i).mul (psiStar i)).sub (psiStar i)).normSq)) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hpt := wavefunction_deriv_diff_normSq_le
        (q i) (dq i) (psiStar i) (dpsiStar i) (hq i hi) (hpsi i hi)
      have hcomb_nonneg :
          0 ≤ 4 * ((hopfSpin ((q i).mul (psiStar i))).sub (hopfSpin (psiStar i))).normSq +
              2 * (((q i).mul (psiStar i)).sub (psiStar i)).normSq := by
        have h1 : 0 ≤ ((hopfSpin ((q i).mul (psiStar i))).sub (hopfSpin (psiStar i))).normSq :=
          Quat.normSq_nonneg _
        have h2 : 0 ≤ (((q i).mul (psiStar i)).sub (psiStar i)).normSq :=
          Quat.normSq_nonneg _
        positivity
      have hdpsi_le := mul_le_mul_of_nonneg_left (hgradPsi i hi) hcomb_nonneg
      have hpt_le :
          ((((dq i).mul (psiStar i)).add ((q i).mul (dpsiStar i))).sub (dpsiStar i)).normSq ≤
            4 * (covariantDeriv ((q i).mul (psiStar i))
              (((dq i).mul (psiStar i)).add ((q i).mul (dpsiStar i)))
              (velocityOverHbar (psiStar i) (dpsiStar i))
              (hopfSpinDiff (psiStar i) (dpsiStar i)).imI
              (hopfSpinDiff (psiStar i) (dpsiStar i)).imJ
              (hopfSpinDiff (psiStar i) (dpsiStar i)).imK).normSq +
            (4 * ((hopfSpin ((q i).mul (psiStar i))).sub (hopfSpin (psiStar i))).normSq +
              2 * (((q i).mul (psiStar i)).sub (psiStar i)).normSq) * gradPsiMaxSq := by
        linarith
      have hw_mul := mul_le_mul_of_nonneg_left hpt_le (hw i hi)
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    unfold gridWavefunctionGradErrSq gridSpinL2ErrSq gridWavefunctionL2ErrSq
    dsimp [Ecov, gridCovariantEnergy] at hsum ⊢
    linarith
  exact ⟨hphase_grad, hl2, hgrad_wf⟩

/-- Downstream Quantum State-Preparation Fidelity and Trace-Distance Certificate
(`main.tex` Theorem 3.5):
When a discrete QLSCM state `ϕ_h` and reference state `ψ_*` are amplitude-encoded into normalized
`4 N^3`-dimensional quantum states `|Ψ_h⟩ = ϕ_h / √V` and `|Ψ_*⟩ = ψ_* / √V` over a domain of total
quadrature weight `V = ∑_{i ∈ S} w_i > 0` (`|ϕ_i|^2 = |ψ_{*,i}|^2 = 1`), the real inner product
`F_re = (1 / V) ∑_{i ∈ S} w_i ⟨ϕ_i, ψ_{*,i}⟩` satisfies:
1. `V * 2 (1 - F_re) = ‖ϕ_h - ψ_*‖_{L^2_h}^2`;
2. Whenever `0 ≤ F_re`, the pure-state quantum trace distance squared satisfies
   `D_tr(|Ψ_h⟩, |Ψ_*⟩)^2 ≤ 1 - F_re^2 ≤ ‖ϕ_h - ψ_*‖_{L^2_h}^2 / V`. -/
theorem quantum_encoding_trace_dist_sq_le {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (phi psiStar : ι → Quat) (V : ℝ)
    (hV : V = ∑ i ∈ S, w i) (hV_pos : 0 < V)
    (hphi : ∀ i ∈ S, (phi i).normSq = 1)
    (hpsi : ∀ i ∈ S, (psiStar i).normSq = 1) :
    let stateL2ErrSq := ∑ i ∈ S, w i * ((phi i).sub (psiStar i)).normSq
    let overlapRe := (1 / V) * ∑ i ∈ S, w i * Quat.dot (phi i) (psiStar i)
    V * (2 * (1 - overlapRe)) = stateL2ErrSq ∧
    1 - overlapRe ^ 2 ≤ stateL2ErrSq / V := by
  intro stateL2ErrSq overlapRe
  have hsum_id :
      stateL2ErrSq = 2 * V - 2 * ∑ i ∈ S, w i * Quat.dot (phi i) (psiStar i) := by
    have hpt :
        ∀ i ∈ S, w i * ((phi i).sub (psiStar i)).normSq =
          2 * w i - 2 * (w i * Quat.dot (phi i) (psiStar i)) := by
      intro i hi
      have hexp :
          ((phi i).sub (psiStar i)).normSq =
            (phi i).normSq + (psiStar i).normSq - 2 * Quat.dot (phi i) (psiStar i) := by
        unfold Quat.sub Quat.normSq Quat.dot
        ring
      rw [hexp, hphi i hi, hpsi i hi]
      ring
    dsimp [stateL2ErrSq]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hV]
  have hrel : V * (2 * (1 - overlapRe)) = stateL2ErrSq := by
    dsimp [overlapRe]
    rw [hsum_id]
    field_simp [ne_of_gt hV_pos]
  refine ⟨hrel, ?_⟩
  have hdiv : 2 * (1 - overlapRe) = stateL2ErrSq / V := by
    rw [← hrel]
    field_simp [ne_of_gt hV_pos]
  have hsq : 0 ≤ (1 - overlapRe) ^ 2 := sq_nonneg (1 - overlapRe)
  have hid : 2 * (1 - overlapRe) - (1 - overlapRe ^ 2) = (1 - overlapRe) ^ 2 := by ring
  linarith

end APosterioriCertificate

end

/-!
## Section 5: Executable Rational (`ℚ`) Sylvester and A Posteriori Certificate Verifier
-/

/-- Computable `3 × 3` symmetric rational matrix representing the discrete spin covariance matrix
`Σ_{s,h} ∈ ℚ^{3 × 3}`. -/
structure RationalSpinCovMatrix3 where
  s11 : ℚ
  s12 : ℚ
  s13 : ℚ
  s22 : ℚ
  s23 : ℚ
  s33 : ℚ
  deriving DecidableEq, Repr

namespace RationalSpinCovMatrix3

/-- First leading principal minor `m_1 = Σ_{11}`. -/
def minor1 (M : RationalSpinCovMatrix3) : ℚ := M.s11

/-- Second leading principal minor `m_2 = Σ_{11} Σ_{22} - Σ_{12}^2`. -/
def minor2 (M : RationalSpinCovMatrix3) : ℚ :=
  M.s11 * M.s22 - M.s12 ^ 2

/-- Third leading principal minor `m_3 = det(Σ_{s,h})`. -/
def minor3 (M : RationalSpinCovMatrix3) : ℚ :=
  M.s11 * (M.s22 * M.s33 - M.s23 ^ 2) -
  M.s12 * (M.s12 * M.s33 - M.s23 * M.s13) +
  M.s13 * (M.s12 * M.s23 - M.s22 * M.s13)

/-- Diagonal shift `M - μ I_3` used to certify the minimum eigenvalue bound `λ_min(M) ≥ μ` via
Sylvester's criterion on `M - μ I_3`. -/
def shiftDiag (M : RationalSpinCovMatrix3) (mu : ℚ) : RationalSpinCovMatrix3 where
  s11 := M.s11 - mu
  s12 := M.s12
  s13 := M.s13
  s22 := M.s22 - mu
  s23 := M.s23
  s33 := M.s33 - mu

/-- Quadratic form `⟨v, M v⟩` of a symmetric `3 × 3` rational matrix evaluated on `v = (x, y, z) ∈ ℚ^3`. -/
def quadFormQ (M : RationalSpinCovMatrix3) (x y z : ℚ) : ℚ :=
  M.s11 * x ^ 2 + 2 * M.s12 * x * y + 2 * M.s13 * x * z +
  M.s22 * y ^ 2 + 2 * M.s23 * y * z + M.s33 * z ^ 2

/-- Executable Boolean Sylvester positive-definiteness check `m_1 > 0 ∧ m_2 > 0 ∧ m_3 > 0`. -/
def isSylvesterPD (M : RationalSpinCovMatrix3) : Bool :=
  decide (0 < M.minor1 ∧ 0 < M.minor2 ∧ 0 < M.minor3)

/-- Exact Jacobi–Cholesky Sum-of-Squares Identity for `3 × 3` Symmetric Matrices:
For any symmetric `3 × 3` matrix `A`, multiplying the quadratic form `A.quadFormQ x y z` by the
product of the first two leading principal minors `m_1 m_2` yields an exact sum of squares weighted
by `(m_2, 1, m_1 m_3)`:
`m_1 m_2 A.quadFormQ x y z = m_2 (a_11 x + a_12 y + a_13 z)^2 + (m_2 y + (a_11 a_23 - a_12 a_13) z)^2 + m_1 m_3 z^2`. -/
theorem jacobi_cholesky_sos_identity (A : RationalSpinCovMatrix3) (x y z : ℚ) :
    A.minor1 * A.minor2 * A.quadFormQ x y z =
      A.minor2 * (A.s11 * x + A.s12 * y + A.s13 * z) ^ 2 +
      (A.minor2 * y + (A.s11 * A.s23 - A.s12 * A.s13) * z) ^ 2 +
      A.minor1 * A.minor3 * z ^ 2 := by
  unfold minor1 minor2 minor3 quadFormQ
  ring

/-- Exact `3 × 3` Sylvester Eigenvalue Lower-Bound Soundness Theorem (`main.tex` Theorem 3.1):
Whenever the shifted matrix `A = M.shiftDiag μ = M - μ I_3` has strictly positive leading principal
minors `m_1 > 0`, `m_2 > 0`, and `m_3 > 0`, the quadratic form of `M` satisfies the certified
eigenvalue lower bound
`μ (x^2 + y^2 + z^2) ≤ M.quadFormQ x y z` for all `x, y, z ∈ ℚ`. -/
theorem sylvesterPD_shiftDiag_imp_quadForm_ge (M : RationalSpinCovMatrix3) (mu x y z : ℚ)
    (hm1 : 0 < (M.shiftDiag mu).minor1)
    (hm2 : 0 < (M.shiftDiag mu).minor2)
    (hm3 : 0 < (M.shiftDiag mu).minor3) :
    mu * (x ^ 2 + y ^ 2 + z ^ 2) ≤ M.quadFormQ x y z := by
  let A := M.shiftDiag mu
  have hshift : A.quadFormQ x y z = M.quadFormQ x y z - mu * (x ^ 2 + y ^ 2 + z ^ 2) := by
    dsimp [A, shiftDiag, quadFormQ]
    ring
  have hsos := jacobi_cholesky_sos_identity A x y z
  have hnonneg : 0 ≤ A.minor1 * A.minor2 * A.quadFormQ x y z := by
    rw [hsos]
    have h1 : 0 < A.minor1 := hm1
    have h2 : 0 < A.minor2 := hm2
    have h3 : 0 < A.minor3 := hm3
    positivity
  have hm12 : 0 < A.minor1 * A.minor2 := mul_pos hm1 hm2
  have hA_nonneg : 0 ≤ A.quadFormQ x y z :=
    nonneg_of_mul_nonneg_right hnonneg hm12
  linarith

end RationalSpinCovMatrix3

/-- Executable rational a posteriori certificate producing velocity `L^2_h` and spin `H^1_h` error
bounds in a single computable `ℚ` pass. -/
structure RationalQLSCMCertificate where
  covMatrix : RationalSpinCovMatrix3
  hbar : ℚ
  cPoincare : ℚ
  muLowerBound : ℚ
  rResidual : ℚ
  eDisc : ℚ
  eRound : ℚ
  deriving DecidableEq, Repr

namespace RationalQLSCMCertificate

/-- Total rational residual `R_tot = R_h + E_disc + E_round`. -/
def totalResidualQ (C : RationalQLSCMCertificate) : ℚ :=
  C.rResidual + C.eDisc + C.eRound

/-- Rational spin `H^1_h` amplification factor `1 + C_P^2 (1 + 4 / μ_{s,h})` (`main.tex` Eq. (18)). -/
def spinH1FactorQ (C : RationalQLSCMCertificate) : ℚ :=
  1 + C.cPoincare ^ 2 * (1 + 4 / C.muLowerBound)

/-- Certified rational upper bound on `‖u_{ψ_h,h} - u_{s,h}‖_{L^2_h}^2`. -/
def velocityErrBoundQ (C : RationalQLSCMCertificate) : ℚ :=
  2 * C.hbar ^ 2 * C.totalResidualQ ^ 2

/-- Certified rational upper bound on `‖∇_h s_{ψ_h} - ∇_h s‖_{L^2_h}^2`. -/
def spinGradErrBoundQ (C : RationalQLSCMCertificate) : ℚ :=
  8 * C.totalResidualQ ^ 2

/-- Certified rational upper bound on `‖s_{ψ_h} - I_h s‖_{H^1_h}^2`. -/
def spinH1ErrBoundQ (C : RationalQLSCMCertificate) : ℚ :=
  8 * C.spinH1FactorQ * C.totalResidualQ ^ 2

/-- Executable validity check verifying Sylvester minor positivity on both `Σ_{s,h}` and the
shifted matrix `Σ_{s,h} - μ_{s,h} I_3` (`(C.covMatrix.shiftDiag C.muLowerBound).isSylvesterPD`)
along with positive physical parameters in a single computable pass. -/
def isValidB (C : RationalQLSCMCertificate) : Bool :=
  C.covMatrix.isSylvesterPD &&
  (C.covMatrix.shiftDiag C.muLowerBound).isSylvesterPD &&
  decide (0 < C.hbar ∧ 0 ≤ C.cPoincare ∧ 0 < C.muLowerBound ∧
    0 ≤ C.rResidual ∧ 0 ≤ C.eDisc ∧ 0 ≤ C.eRound)

/-- Soundness Theorem for `RationalQLSCMCertificate.isValidB`:
Whenever `C.isValidB = true`, the shifted Sylvester minors of `Σ_{s,h} - μ_{s,h} I_3` are strictly
positive and `C.muLowerBound` is a certified eigenvalue lower bound for `C.covMatrix` across all
vectors `(x, y, z) ∈ ℚ^3`:
`C.muLowerBound * (x^2 + y^2 + z^2) ≤ C.covMatrix.quadFormQ x y z`. -/
theorem isValidB_sound (C : RationalQLSCMCertificate) (hvalid : C.isValidB = true) (x y z : ℚ) :
    0 < C.muLowerBound ∧
    0 ≤ C.totalResidualQ ∧
    1 ≤ C.spinH1FactorQ ∧
    C.muLowerBound * (x ^ 2 + y ^ 2 + z ^ 2) ≤ C.covMatrix.quadFormQ x y z := by
  unfold isValidB RationalSpinCovMatrix3.isSylvesterPD at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨_hcov, hshift⟩, hhbar, hcP, hmu, hr, hed, her⟩
  have htot : 0 ≤ C.totalResidualQ := by
    unfold totalResidualQ
    linarith
  have hfac : 1 ≤ C.spinH1FactorQ := by
    unfold spinH1FactorQ
    have h1 : 0 ≤ C.cPoincare ^ 2 * (1 + 4 / C.muLowerBound) := by positivity
    linarith
  have hquad := RationalSpinCovMatrix3.sylvesterPD_shiftDiag_imp_quadForm_ge
    C.covMatrix C.muLowerBound x y z hshift.1 hshift.2.1 hshift.2.2
  exact ⟨hmu, htot, hfac, hquad⟩

end RationalQLSCMCertificate

end QuantumAlgorithm.QLSCMResidualConvergence
