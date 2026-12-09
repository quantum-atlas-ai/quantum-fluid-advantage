module

public import QuantumFluidAdvantage.QLBMCarlemanConservationBoundary.Channel

/-!

# The discrepancy acts on a physical post-collision tensor
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

namespace QuantumFluidAdvantage.QLBMCarlemanConservationBoundary

/-- A pure tensor in ordered amplitude coordinates. -/
def pureTensor {A : Type*} (k : ℕ) (f : A → ℝ) (x : Word A k) : ℝ := ∏ i, f (x i)

/-- The weighted squared norm, with weight in the denominator at each address. -/
def energy {A : Type*} [Fintype A] (w f : A → ℝ) : ℝ := ∑ u, f u ^ 2 / w u

namespace Geometry

variable {U : Type*} [Fintype U] [DecidableEq U] (G : Geometry U) [DecidablePred G.fluid]

/-- The output at a bounce-back image contains the original source amplitude precisely when
compression lost that source word. -/
theorem discrepancy_mulVec_apply (k : ℕ) (f : Word G.Address k → ℝ) (x : Word G.Address k) :
    (G.discrepancy ℝ k *ᵥ f) (wordPerm G.bounce k x) =
      if survives G.keep x then 0 else f x := by
  rw [G.discrepancy_eq, difference_factorization, ← Matrix.mulVec_mulVec]
  simp only [streaming, Matrix.permMatrix_mulVec, Function.comp_apply,
    Equiv.symm_apply_apply, boundaryProjection, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- The actual weighted output energy is the full tensor energy less the energy of words
with only surviving factors. The weight symmetry is needed for reindexing the output. -/
theorem discrepancy_energy (k : ℕ) (w f : G.Address → ℝ)
    (hw : ∀ u, w (G.bounce u) = w u) :
    energy (pureTensor k w) (G.discrepancy ℝ k *ᵥ pureTensor k f) =
      energy w f ^ k - (∑ u, if G.keep u then f u ^ 2 / w u else 0) ^ k := by
  classical
  let q : G.Address → ℝ := fun u => f u ^ 2 / w u
  let Q : Word G.Address k → ℝ := pureTensor k q
  have hpow (g : G.Address → ℝ) : ∑ x : Word G.Address k, pureTensor k g x = (∑ u, g u) ^ k := by
    simp only [pureTensor]
    rw [← Fintype.prod_sum (fun (_ : Fin k) u => g u)]
    simp
  have hQ (x : Word G.Address k) :
      pureTensor k f x ^ 2 / pureTensor k w x = Q x := by
    simp only [Q, pureTensor, q, Finset.prod_div_distrib, Finset.prod_pow]
  have hKeep (x : Word G.Address k) :
      (if survives G.keep x then Q x else 0) =
        pureTensor k (fun u => if G.keep u then q u else 0) x := by
    simp [pureTensor, Fintype.prod_ite_zero, survives, Q]
  unfold energy
  rw [← Equiv.sum_comp (wordPerm G.bounce k)
    (fun u => (G.discrepancy ℝ k *ᵥ pureTensor k f) u ^ 2 / pureTensor k w u)]
  calc
    _ = ∑ x : Word G.Address k, (if survives G.keep x then 0 else Q x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [G.discrepancy_mulVec_apply]
      have hweight : pureTensor k w (wordPerm G.bounce k x) = pureTensor k w x := by
        simp [pureTensor, wordPerm, hw]
      rw [hweight]
      split_ifs <;> simp [hQ]
    _ = (∑ x : Word G.Address k, Q x) -
          ∑ x : Word G.Address k, (if survives G.keep x then Q x else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = _ := by simp only [hKeep, Q, hpow, q]

/-- A lost source gives a unit Euclidean operator norm at each positive tensor degree. -/
theorem discrepancy_opNorm (K : Type*) [RCLike K] (k : ℕ) (hk : 0 < k)
    (u : G.Address) (hu : ¬ G.keep u) : ‖G.discrepancy K k‖ = 1 := by
  rw [G.discrepancy_eq]
  exact tensor_boundary_opNorm K G.bounce G.keep k hk u hu

end Geometry

namespace D2Q9

/-- Quadrature weights are invariant under reversal of one velocity component. -/
theorem weight₁_rev (s : Fin 3) : weight₁ s.rev = weight₁ s := by
  fin_cases s <;> norm_num [weight₁, Fin.rev]

/-- The weight of a physical address is its D2Q9 velocity weight. -/
def addressWeight {Y : ℕ} (u : Address Y) : ℝ := weight u.val.2

/-- Both free streaming and on-site reflection preserve the physical quadrature weight. -/
theorem bounce_weight {Y : ℕ} (u : Address Y) :
    addressWeight ((channel Y).bounce u) = addressWeight u := by
  unfold addressWeight
  rw [(channel Y).bounce_apply]
  split
  · rfl
  · change weight₁ u.val.2.1.rev * weight₁ u.val.2.2.rev = weight u.val.2
    rw [weight₁_rev, weight₁_rev, weight]

/-- The one-dimensional part of a staggered equilibrium population at signed momentum `a`. -/
def rowPopulation (a : ℝ) (s : Fin 3) : ℝ :=
  weight₁ s * (1 + 3 * (speed s : ℝ) * a +
    (3/2) * (3 * ((speed s : ℝ) * a)^2 - a^2))

/-- The physical populations factor into the transverse profile and the longitudinal weight. -/
theorem populations_factor (ξ : ℝ) (x : ZMod 3) (v : Velocity) :
    populations ξ x v = weight₁ v.2 * rowPopulation (phase ξ x) v.1 := by
  simp only [populations, equilibrium, weight, rowPopulation]
  ring

/-- Streaming sends the positive equilibrium to the opposite phase on this channel. -/
theorem bounce_phase {Y : ℕ} (ξ : ℝ) (u : Address Y) :
    populations (-ξ) ((channel Y).bounce u).val.1.1 ((channel Y).bounce u).val.2 =
      populations ξ u.val.1.1 u.val.2 := by
  simp only [populations_factor]
  rw [(channel Y).bounce_apply]
  simp only [channel_keep]
  rcases u with ⟨⟨⟨x,y⟩,s,t⟩,hx⟩
  have hends : weight₁ (0 : Fin 3) = weight₁ 2 := by norm_num [weight₁]
  change x = 0 ∨ x = 1 at hx
  rcases hx with rfl | rfl <;> fin_cases s <;>
    norm_num [channel, cycle, reverse, phase, rowPopulation, speed, weight₁_rev, hends,
      show (1 : ZMod 3) ≠ 0 by decide,
      show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + (-1) = 0 by decide]

/-- The actual one-step BGK operator on the physical populations, evaluated at each address. -/
def step {Y : ℕ} (ω : ℝ) (f : Address Y → ℝ) (u : Address Y) : ℝ :=
  let v := (channel Y).bounce.symm u
  collide ω (fun c => f ⟨(v.val.1,c), v.property⟩) v.val.2

/-- Collision followed by bounce-back gives an exact two-cycle for the witness. -/
theorem witness_step {Y : ℕ} (ω ξ : ℝ) :
    step (Y := Y) ω (fun u => populations ξ u.val.1.1 u.val.2) =
      fun u => populations (-ξ) u.val.1.1 u.val.2 := by
  funext u
  let v := (channel Y).bounce.symm u
  have h := bounce_phase ξ v
  rw [show (channel Y).bounce v = u from (channel Y).bounce.apply_symm_apply u] at h
  change collide ω (populations ξ v.val.1.1) v.val.2 = _
  rw [witness_collision]
  exact h.symm

/-- Subtract the homogeneous reference weight after applying the genuine local collision. -/
def postCollisionFluctuation {Y : ℕ} (ω : ℝ) (f : Address Y → ℝ)
    (u : Address Y) : ℝ :=
  collide ω (fun c => f ⟨(u.val.1, c), u.property⟩) u.val.2 - addressWeight u

/-- The input to both migration blocks is the same physical post-collision fluctuation. -/
theorem witness_postCollision (Y : ℕ) (ω ξ : ℝ) :
    postCollisionFluctuation (Y := Y) ω (fun u => populations ξ u.val.1.1 u.val.2) =
      fluctuation Y ξ := by
  funext u
  change collide ω (populations ξ u.val.1.1) u.val.2 - addressWeight u = _
  rw [witness_collision]
  rfl

/-- The ordinary global transverse momentum cancels pairwise at every longitudinal site. -/
theorem witness_momentum_pair (ξ : ℝ) :
    momentumX (populations ξ 0) + momentumX (populations ξ 1) = 0 := by
  rw [(witness_mach ξ 0).2.1, (witness_mach ξ 1).2.1]
  simp [phase, show (1 : ZMod 3) ≠ 0 by decide]

/-- Each longitudinal site contributes an identical amount of squared fluctuation energy. -/
theorem witness_energy (Y : ℕ) [NeZero Y] (ξ : ℝ) :
    energy (addressWeight (Y := Y)) (fluctuation Y ξ) =
      (Y : ℝ) * (6 * ξ^2 + 9 * ξ^4) := by
  unfold energy
  rw [← (addresses Y).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fintype.sum_prod_type, addresses, addressWeight, fluctuation,
    fluctuationAt, populations_factor]
  norm_num [Fin.sum_univ_three, weight, weight₁, phase, rowPopulation, speed,
    show (1 : ZMod 3) ≠ 0 by decide]
  ring

/-- The surviving part loses the same positive outward-moving amplitude at both walls. -/
theorem witness_kept_energy (Y : ℕ) [NeZero Y] (ξ : ℝ) :
    (∑ u : Address Y, if (channel Y).keep u then fluctuation Y ξ u ^ 2 / addressWeight u else 0) =
      (Y : ℝ) * (6 * ξ^2 + 9 * ξ^4 - 3 * ξ^2 * (1 + ξ)^2) := by
  simp_rw [channel_keep]
  rw [← (addresses Y).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fintype.sum_prod_type, addresses, addressWeight, fluctuation,
    fluctuationAt, populations_factor]
  norm_num [Fin.sum_univ_three, weight, weight₁, phase, rowPopulation, speed,
    show (1 : ZMod 3) ≠ 0 by decide]
  ring

/-- The physical fluctuation has an exact degree-`k` discrepancy fraction for all
positive amplitudes, including arbitrarily small Mach numbers. -/
theorem physical_boundary_error_ratio_family (Y k : ℕ) [NeZero Y] (ξ : ℝ) (hξ : 0 < ξ) :
    energy (pureTensor k (addressWeight (Y := Y)))
        ((channel Y).discrepancy ℝ k *ᵥ pureTensor k (fluctuation Y ξ)) /
      (energy addressWeight (fluctuation Y ξ)) ^ k =
        1 - (1 - (1 + ξ)^2 / (2 + 3 * ξ^2))^k := by
  have hY : 0 < (Y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)
  rw [(channel Y).discrepancy_energy k addressWeight _ bounce_weight, witness_energy,
    witness_kept_energy]
  rw [sub_div, div_self (pow_ne_zero _ (by positivity)), ← div_pow]
  have he : (Y : ℝ) * (6 * ξ^2 + 9 * ξ^4 - 3 * ξ^2 * (1 + ξ)^2) /
        ((Y : ℝ) * (6 * ξ^2 + 9 * ξ^4)) = 1 - (1 + ξ)^2 / (2 + 3 * ξ^2) := by
    have ht : 0 < 6 * ξ^2 + 9 * ξ^4 := by positivity
    have hd : 0 < 2 + 3 * ξ^2 := by positivity
    field_simp [hY.ne', ht.ne', hd.ne']
    ring
  rw [he]

/-- At Mach squared 1/48, the post-collision physical state has the exact degree-`k`
weighted squared discrepancy fraction `1 - (122/291)^k`. -/
theorem physical_boundary_error_ratio (Y k : ℕ) [NeZero Y] :
    energy (pureTensor k (addressWeight (Y := Y)))
        ((channel Y).discrepancy ℝ k *ᵥ pureTensor k (fluctuation Y (1/12))) /
      (energy addressWeight (fluctuation Y (1/12))) ^ k = 1 - (122/291 : ℝ)^k := by
  rw [physical_boundary_error_ratio_family Y k _ (by norm_num)]
  norm_num

/-- The exact first-layer leak (the physical weighted squared norm ratio) is 169/291. -/
theorem physical_boundary_error_ratio_one (Y : ℕ) [NeZero Y] :
    energy (pureTensor 1 (addressWeight (Y := Y)))
        ((channel Y).discrepancy ℝ 1 *ᵥ pureTensor 1 (fluctuation Y (1/12))) /
      energy addressWeight (fluctuation Y (1/12)) = 169/291 := by
  convert physical_boundary_error_ratio Y 1 using 1 <;> norm_num

/-- At every positive amplitude in the low-Mach interval the first-layer
normalized squared error is at least one half. -/
theorem physical_boundary_error_ratio_floor (Y : ℕ) [NeZero Y]
    (ξ : ℝ) (hξ : 0 < ξ) (hsmall : ξ ≤ 1/12) :
    (1/2 : ℝ) ≤ energy (pureTensor 1 (addressWeight (Y := Y)))
      ((channel Y).discrepancy ℝ 1 *ᵥ pureTensor 1 (fluctuation Y ξ)) /
        energy addressWeight (fluctuation Y ξ) := by
  have h := physical_boundary_error_ratio_family Y 1 ξ hξ
  rw [pow_one, pow_one, sub_sub_cancel] at h
  rw [h, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hξ.le (show 0 ≤ 4 - ξ by linarith)]

end D2Q9
end QuantumFluidAdvantage.QLBMCarlemanConservationBoundary
