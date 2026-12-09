module

public import QuantumFluidAdvantage.QLBMCarlemanConservationBoundary.Witness

/-! # Strict consumer for the two-column, three-site-periodic D2Q9 channel -/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open QuantumFluidAdvantage.QLBMCarlemanConservationBoundary

namespace QuantumFluidAdvantage.QLBMCarlemanConservationBoundary.Consumer

abbrev channel := D2Q9.channel 3
abbrev Wall := {u : D2Q9.Address 3 // ¬ channel.keep u}

/-- The consumer binds the nontrivial loss-and-survival ranks on actual periodic geometry. -/
theorem geometric_rank (k : ℕ) :
    Fintype.card (D2Q9.Address 3) = 54 ∧ Fintype.card Wall = 18 ∧
      (channel.discrepancy ℝ k).rank = 54^k - 36^k := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using D2Q9.address_card 3
  · simpa using D2Q9.outgoing_card 3
  · simpa using D2Q9.channel_rank 3 k

/-- The Gram of the actual discrepancy, reconstructed from the two streamed operators. -/
theorem geometric_gram (k : ℕ) :
    let E := channel.paddingEmbedding ℝ k
    let D := streaming ℝ (wordPerm channel.bounce k) -
      Eᴴ * streaming ℝ (wordPerm channel.cycle k) * E
    Dᴴ * D = 1 - interiorProjection ℝ channel.keep k := by
  dsimp only
  rw [← channel.periodicCompression_eq_padding]
  change (channel.discrepancy ℝ k)ᴴ * channel.discrepancy ℝ k = _
  rw [channel.discrepancy_gram, boundaryProjection_eq_one_sub]

/-- The consumer uses Mathlib's actual singular-value sequence over complex coordinates. -/
theorem complex_singular_values (k i : ℕ)
    (hi : (channel.discrepancy ℂ k).toEuclideanLin.singularValues i ≠ 0) :
    (channel.discrepancy ℂ k).toEuclideanLin.singularValues i = 1 :=
  channel.discrepancy_singular_values ℂ k i hi

/-- There is an actual wall address, so every positive-degree block has operator norm one. -/
theorem channel_norm (k : ℕ) (hk : 0 < k) : ‖channel.discrepancy ℝ k‖ = 1 := by
  let u := D2Q9.addresses 3 (0, 0, (0, 1))
  apply channel.discrepancy_opNorm ℝ k hk u
  rw [D2Q9.channel_keep, not_not]
  exact Or.inl ⟨rfl, rfl⟩

/-- A strict binding from positive D2Q9 populations, exact BGK stepping and Mach number
to the weighted output of the actual discrepancy at the first layer. -/
theorem physical_consumer (ω : ℝ) :
    (∀ u : D2Q9.Address 3, 0 < D2Q9.populations (1/12) u.val.1.1 u.val.2) ∧
    (D2Q9.step (Y := 3) ω (fun u => D2Q9.populations (1/12) u.val.1.1 u.val.2) =
      fun u => D2Q9.populations (-(1/12)) u.val.1.1 u.val.2) ∧
    (∀ x : ZMod 3,
      (D2Q9.momentumX (D2Q9.populations (1/12) x)^2 +
        D2Q9.momentumY (D2Q9.populations (1/12) x)^2) /
        (D2Q9.density (D2Q9.populations (1/12) x)^2 * (1/3)) = 1/48) ∧
    energy (pureTensor 1 (D2Q9.addressWeight (Y := 3)))
        (channel.discrepancy ℝ 1 *ᵥ pureTensor 1
          (D2Q9.postCollisionFluctuation (Y := 3) ω
            (fun u => D2Q9.populations (1/12) u.val.1.1 u.val.2))) /
      energy D2Q9.addressWeight (D2Q9.fluctuation 3 (1/12)) = 169/291 := by
  refine ⟨fun _ => D2Q9.witness_positive _ (by norm_num) (by norm_num) _ _,
    D2Q9.witness_step ω _, ?_, ?_⟩
  · intro x
    have h := (D2Q9.witness_mach (1/12) x).2.2.2
    norm_num at h
    exact h
  · rw [D2Q9.witness_postCollision]
    exact D2Q9.physical_boundary_error_ratio_one 3

/-- The consumer also checks the tensor relation at an independent concrete degree. -/
theorem degree_three_consumer :
    energy (pureTensor 3 (D2Q9.addressWeight (Y := 3)))
        (channel.discrepancy ℝ 3 *ᵥ pureTensor 3 (D2Q9.fluctuation 3 (1/12))) /
      energy D2Q9.addressWeight (D2Q9.fluctuation 3 (1/12)) ^ 3 =
        1 - (122/291 : ℝ)^3 :=
  D2Q9.physical_boundary_error_ratio 3 3

/-- The positive two-phase family consumes the same collision and discrepancy at
every amplitude up to one twelfth and retains a uniform first-layer error floor. -/
theorem low_mach_family (ω ξ : ℝ) (hξ : 0 < ξ) (hsmall : ξ ≤ 1/12) :
    let f : D2Q9.Address 3 → ℝ :=
      fun u => D2Q9.populations ξ u.val.1.1 u.val.2
    let g := D2Q9.postCollisionFluctuation ω f
    (∀ u, 0 < f u ∧ 0 < D2Q9.step ω f u) ∧
    (∀ x : ZMod 3,
      D2Q9.density (D2Q9.populations ξ x) = 1 ∧
      D2Q9.momentumY (D2Q9.populations ξ x) = 0 ∧
      (D2Q9.momentumX (D2Q9.populations ξ x)^2 +
        D2Q9.momentumY (D2Q9.populations ξ x)^2) /
        (D2Q9.density (D2Q9.populations ξ x)^2 * (1/3)) = 3 * ξ^2) ∧
    D2Q9.momentumX (D2Q9.populations ξ 0) + D2Q9.momentumX (D2Q9.populations ξ 1) = 0 ∧
    (1/2 : ℝ) ≤ energy (pureTensor 1 (D2Q9.addressWeight (Y := 3)))
      (channel.discrepancy ℝ 1 *ᵥ pureTensor 1 g) / energy D2Q9.addressWeight g := by
  dsimp only
  refine ⟨?_, ?_, D2Q9.witness_momentum_pair ξ, ?_⟩
  · intro u
    rw [D2Q9.witness_step]
    have hcap : (0 : ℝ) ≤ 1/12 := hξ.le.trans hsmall
    exact ⟨D2Q9.witness_positive ξ ((neg_nonpos.mpr hcap).trans hξ.le) hsmall _ _,
      D2Q9.witness_positive (-ξ) (neg_le_neg hsmall)
        ((neg_nonpos.mpr hξ.le).trans hcap) _ _⟩
  · intro x
    have h := D2Q9.witness_mach ξ x
    exact ⟨h.1, h.2.2⟩
  · rw [D2Q9.witness_postCollision]
    exact D2Q9.physical_boundary_error_ratio_floor 3 ξ hξ hsmall

end QuantumFluidAdvantage.QLBMCarlemanConservationBoundary.Consumer
