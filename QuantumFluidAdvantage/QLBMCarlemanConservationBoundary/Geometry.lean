module

public import QuantumFluidAdvantage.QLBMCarlemanConservationBoundary.Tensor

/-!

# Periodic filling and the bounce-back permutation
-/

@[expose] public section

open Matrix

namespace QuantumFluidAdvantage.QLBMCarlemanConservationBoundary

/-- A periodic streaming geometry with an involutive velocity reversal. Time reversal
means that reversing velocity, streaming and reversing again undo free streaming. -/
structure Geometry (U : Type*) where
  fluid : U → Prop
  cycle : Equiv.Perm U
  reverse : Equiv.Perm U
  reverse_involutive : Function.Involutive reverse
  reverse_fluid : ∀ u, fluid (reverse u) ↔ fluid u
  reverse_cycle : ∀ u, reverse (cycle (reverse (cycle u))) = u

namespace Geometry

variable {U : Type*} (G : Geometry U)

/-- The addresses at fluid sites, with all their velocities. -/
abbrev Address := {u // G.fluid u}

/-- A source is retained by periodic compression if its free destination is fluid. -/
def keep (u : G.Address) : Prop := G.fluid (G.cycle u.val)

instance [DecidablePred G.fluid] : DecidablePred G.keep :=
  fun u => inferInstanceAs (Decidable (G.fluid (G.cycle u.val)))

/-- The source endpoint paired with the opposite endpoint of its streaming link.
For a wall link the source is its own partner. -/
def link [DecidablePred G.fluid] (u : G.Address) : G.Address :=
  if h : G.keep u then
    ⟨G.reverse (G.cycle u.val), (G.reverse_fluid _).mpr h⟩
  else u

/-- Reversibility makes link pairing an involution on physical addresses. -/
theorem link_involutive [DecidablePred G.fluid] : Function.Involutive G.link := by
  intro u
  by_cases h : G.keep u
  · have he : G.cycle (G.reverse (G.cycle u.val)) = G.reverse u.val := by
      apply G.reverse.injective
      rw [G.reverse_cycle, G.reverse_involutive u.val]
    have hk : G.keep (⟨G.reverse (G.cycle u.val), (G.reverse_fluid _).mpr h⟩ : G.Address) := by
      change G.fluid (G.cycle (G.reverse (G.cycle u.val)))
      rw [he, G.reverse_fluid]
      exact u.property
    apply Subtype.ext
    simp only [link, dite_eq_left h, dite_eq_left hk]
    exact G.reverse_cycle u.val
  · simp [link, h]

/-- The actual forward bounce-back, obtained by pairing links and reversing their velocities. -/
def bounce [DecidablePred G.fluid] : Equiv.Perm G.Address where
  toFun u := ⟨G.reverse (G.link u).val, (G.reverse_fluid _).mpr (G.link u).property⟩
  invFun u := G.link ⟨G.reverse u.val, (G.reverse_fluid _).mpr u.property⟩
  left_inv u := by
    have e : (⟨G.reverse (G.reverse (G.link u).val),
        (G.reverse_fluid _).mpr ((G.reverse_fluid _).mpr (G.link u).property)⟩ : G.Address) =
        G.link u :=
      Subtype.ext (G.reverse_involutive _)
    change G.link _ = u
    rw [e]
    exact G.link_involutive u
  right_inv u := by
    apply Subtype.ext
    let v : G.Address := ⟨G.reverse u.val, (G.reverse_fluid _).mpr u.property⟩
    change G.reverse (G.link (G.link v)).val = u.val
    rw [G.link_involutive v]
    exact G.reverse_involutive u.val

/-- The coordinate rule is free streaming on an interior link and on-site reversal at a wall. -/
theorem bounce_apply [DecidablePred G.fluid] (u : G.Address) :
    (G.bounce u).val = if G.keep u then G.cycle u.val else G.reverse u.val := by
  by_cases h : G.keep u
  · simp only [bounce, Equiv.coe_fn_mk, link, dite_eq_left h, ite_eq_left h]
    exact G.reverse_involutive _
  · simp [bounce, link, h]

variable [Fintype U] [DecidableEq U]

/-- In the ambient tensor space, zero-padding followed by restriction is the submatrix
whose input and output coordinates are both embedded physical words. This is E* C E. -/
def periodicCompression (K : Type*) [Zero K] [One K] (k : ℕ) :
    Matrix (Word G.Address k) (Word G.Address k) K :=
  (streaming K (wordPerm G.cycle k)).submatrix
    (fun x i => (x i).val) (fun x i => (x i).val)

/-- Zero-padding injects coordinate amplitudes into the periodic ambient tensor layer. -/
def paddingEmbedding (K : Type*) [Zero K] [One K] (k : ℕ) :
    Matrix (Word U k) (Word G.Address k) K :=
  Matrix.of fun x y => if x = (fun i => (y i).val) then 1 else 0

/-- The ambient submatrix is exactly the adjoint-embedding compression `Eᴴ * C * E`. -/
theorem periodicCompression_eq_padding (K : Type*) [Ring K] [StarRing K] (k : ℕ) :
    G.periodicCompression K k =
      (G.paddingEmbedding K k)ᴴ * streaming K (wordPerm G.cycle k) * G.paddingEmbedding K k := by
  let M := streaming K (wordPerm G.cycle k)
  let E := G.paddingEmbedding K k
  let emb (x : Word G.Address k) : Word U k := fun i => (x i).val
  have h (x : Word G.Address k) (v : Word U k) : (Eᴴ * M) x v = M (emb x) v := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (emb x)]
    · simp [E, emb, paddingEmbedding]
    · intro j _ hj
      simp [E, paddingEmbedding, show j ≠ (fun i => (x i).val) from hj]
    · simp
  ext x y
  change M (emb x) (emb y) = (Eᴴ * M * E) x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (emb y)]
  · rw [h]
    simp [E, emb, paddingEmbedding]
  · intro j _ hj
    simp [E, paddingEmbedding, show j ≠ (fun i => (y i).val) from hj]
  · simp

variable [DecidablePred G.fluid]

/-- The ambient compression agrees with the bounce permutation on surviving words,
and deletes all other columns. -/
theorem periodicCompression_eq (K : Type*) [CommSemiring K] (k : ℕ) :
    G.periodicCompression K k = compressedBlock K G.bounce G.keep k := by
  ext x y
  rw [periodicCompression, Matrix.submatrix_apply, streamingBlock_apply, compressedBlock_apply]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : G.keep (y i)
  · have he := G.bounce_apply (y i)
    rw [ite_eq_left h] at he
    rw [he.symm]
    simp [h, Subtype.ext_iff]
  · have hn : (x i).val ≠ G.cycle (y i).val := by
      intro e
      apply h
      change G.fluid (G.cycle (y i).val)
      rw [← e]
      exact (x i).property
    simp [h, hn]

/-- The physical bounce-back block minus the padded periodic block. -/
def discrepancy (K : Type*) [CommRing K] (k : ℕ) :
    Matrix (Word G.Address k) (Word G.Address k) K :=
  streaming K (wordPerm G.bounce k) - G.periodicCompression K k

/-- The actual geometric discrepancy is the partial permutation analyzed in Tensor. -/
theorem discrepancy_eq (K : Type*) [CommRing K] (k : ℕ) :
    G.discrepancy K k = boundaryDifference K G.bounce G.keep k := by
  rw [discrepancy, G.periodicCompression_eq, boundaryDifference]

/-- The geometric discrepancy has the lost-word projection as its Gram matrix. -/
theorem discrepancy_gram (K : Type*) [CommRing K] [StarRing K] (k : ℕ) :
    (G.discrepancy K k)ᴴ * G.discrepancy K k = boundaryProjection K G.keep k := by
  rw [G.discrepancy_eq, difference_gram]

/-- Exact rank of the discrepancy of bounce-back and an actual periodic compression. -/
theorem discrepancy_rank (K : Type*) [Field K] [StarRing K] [DecidableEq K] (k : ℕ) :
    (G.discrepancy K k).rank =
      Fintype.card G.Address ^ k -
        (Fintype.card G.Address - Fintype.card {u : G.Address // ¬ G.keep u}) ^ k := by
  rw [G.discrepancy_eq, tensor_boundary_rank]

/-- Every nonzero singular value of the actual periodic compression discrepancy is one. -/
theorem discrepancy_singular_values (K : Type*) [RCLike K] (k i : ℕ)
    (hi : (G.discrepancy K k).toEuclideanLin.singularValues i ≠ 0) :
    (G.discrepancy K k).toEuclideanLin.singularValues i = 1 := by
  rw [G.discrepancy_eq] at hi ⊢
  exact tensor_boundary_singular_values K G.bounce G.keep k i hi

end Geometry

end QuantumFluidAdvantage.QLBMCarlemanConservationBoundary
