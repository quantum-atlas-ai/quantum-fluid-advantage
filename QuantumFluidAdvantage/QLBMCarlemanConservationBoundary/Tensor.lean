module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!

# The one-step boundary difference on ordered tensor addresses
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumFluidAdvantage.QLBMCarlemanConservationBoundary

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Ordered coordinate addresses for the full degree-`k` tensor layer. -/
abbrev Word (A : Type*) (k : ℕ) := Fin k → A

/-- The address permutation obtained by applying streaming in every factor. -/
def wordPerm (s : Equiv.Perm A) (k : ℕ) : Equiv.Perm (Word A k) where
  toFun x i := s (x i)
  invFun x i := s.symm (x i)
  left_inv x := funext fun i => s.symm_apply_apply (x i)
  right_inv x := funext fun i => s.apply_symm_apply (x i)

/-- A word survives compression exactly when every factor survives. -/
def survives (keep : A → Prop) {k : ℕ} (x : Word A k) : Prop := ∀ i, keep (x i)

instance (keep : A → Prop) [DecidablePred keep] (k : ℕ) :
    DecidablePred (survives (k := k) keep) :=
  fun x => inferInstanceAs (Decidable (∀ i, keep (x i)))

/-- Matrix of forward streaming, with columns indexed by source addresses. -/
abbrev streaming (K : Type*) [Zero K] [One K] (s : Equiv.Perm A) : Matrix A A K :=
  Equiv.Perm.permMatrix K s.symm

/-- The orthogonal coordinate projection onto words with a lost factor. -/
def boundaryProjection (K : Type*) [Zero K] [One K] (keep : A → Prop)
    [DecidablePred keep] (k : ℕ) : Matrix (Word A k) (Word A k) K :=
  diagonal fun x => if survives keep x then 0 else 1

/-- The one-particle interior projection and its tensor powers, indexed by words. -/
def interiorProjection (K : Type*) [Zero K] [One K] (keep : A → Prop)
    [DecidablePred keep] (k : ℕ) : Matrix (Word A k) (Word A k) K :=
  diagonal fun x => if survives keep x then 1 else 0

/-- The one-particle projection onto outgoing wall addresses. -/
def wallProjection (K : Type*) [Zero K] [One K] (keep : A → Prop)
    [DecidablePred keep] : Matrix A A K :=
  diagonal fun u => if keep u then 0 else 1

omit [Fintype A] in
/-- The interior projection has exactly the entries of the tensor power of `I - W`. -/
theorem interiorProjection_tensorPower (K : Type*) [CommRing K] (keep : A → Prop)
    [DecidablePred keep] (k : ℕ) (x y : Word A k) :
    interiorProjection K keep k x y =
      ∏ i, ((1 : Matrix A A K) - wallProjection K keep) (x i) (y i) := by
  have h (u v : A) : ((1 : Matrix A A K) - wallProjection K keep) u v =
      if u = v ∧ keep v then 1 else 0 := by
    by_cases huv : u = v
    · subst u
      by_cases hv : keep v <;> simp [wallProjection, hv]
    · simp [wallProjection, huv]
  simp_rw [h]
  rw [Fintype.prod_boole]
  have hall : (∀ i, x i = y i ∧ keep (y i)) ↔ x = y ∧ survives keep y := by
    simp only [forall_and, funext_iff, survives]
  simp only [hall, interiorProjection, Matrix.diagonal_apply]
  split_ifs <;> simp_all

/-- The compressed streaming block keeps only those columns which stay in the fluid. -/
def compressedBlock (K : Type*) [Semiring K] (s : Equiv.Perm A) (keep : A → Prop)
    [DecidablePred keep] (k : ℕ) : Matrix (Word A k) (Word A k) K :=
  streaming K (wordPerm s k) * interiorProjection K keep k

/-- The actual bounce-back tensor block minus the compressed periodic tensor block. -/
def boundaryDifference (K : Type*) [Ring K] (s : Equiv.Perm A) (keep : A → Prop)
    [DecidablePred keep] (k : ℕ) : Matrix (Word A k) (Word A k) K :=
  streaming K (wordPerm s k) - compressedBlock K s keep k

omit [Fintype A] in
/-- The boundary projection is the identity minus the surviving tensor projection. -/
theorem boundaryProjection_eq_one_sub (K : Type*) [Ring K] (keep : A → Prop)
    [DecidablePred keep] (k : ℕ) :
    boundaryProjection K keep k = 1 - interiorProjection K keep k := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases h : survives keep i <;>
      simp [boundaryProjection, interiorProjection, h]
  · simp [boundaryProjection, interiorProjection, hij]

/-- The difference is forward bounce-back applied to the complementary projection. -/
theorem difference_factorization (K : Type*) [Ring K] (s : Equiv.Perm A) (keep : A → Prop)
    [DecidablePred keep] (k : ℕ) :
    boundaryDifference K s keep k =
      streaming K (wordPerm s k) * boundaryProjection K keep k := by
  ext i j
  by_cases h : survives keep j <;>
    simp [boundaryDifference, compressedBlock, boundaryProjection, interiorProjection,
      Matrix.mul_diagonal, h]

/-- The lost-word projection is Hermitian and idempotent. -/
theorem boundaryProjection_orthogonal (K : Type*) [Ring K] [StarRing K] (keep : A → Prop)
    [DecidablePred keep] (k : ℕ) :
    (boundaryProjection K keep k)ᴴ = boundaryProjection K keep k ∧
      boundaryProjection K keep k * boundaryProjection K keep k =
        boundaryProjection K keep k := by
  constructor
  · ext i j
    by_cases hij : i = j
    · subst j
      by_cases h : survives keep i <;> simp [boundaryProjection, h]
    · simp [boundaryProjection, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  · rw [boundaryProjection, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : survives keep i <;> simp [h]

/-- The Gram matrix of the difference is precisely the lost-word orthogonal projection. -/
theorem difference_gram (K : Type*) [Ring K] [StarRing K] (s : Equiv.Perm A) (keep : A → Prop)
    [DecidablePred keep] (k : ℕ) :
    (boundaryDifference K s keep k)ᴴ * boundaryDifference K s keep k =
      boundaryProjection K keep k := by
  have hu : (streaming K (wordPerm s k))ᴴ * streaming K (wordPerm s k) = 1 := by
    unfold streaming
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  have hp := boundaryProjection_orthogonal K keep k
  rw [difference_factorization, conjTranspose_mul, hp.1, Matrix.mul_assoc,
    ← Matrix.mul_assoc (streaming K (wordPerm s k))ᴴ, hu, one_mul, hp.2]

/-- The entrywise product formula for the compressed tensor power of the partial permutation. -/
theorem compressedBlock_apply (K : Type*) [CommSemiring K] (s : Equiv.Perm A) (keep : A → Prop)
    [DecidablePred keep] (k : ℕ) (x y : Word A k) :
    compressedBlock K s keep k x y =
      ∏ i, if x i = s (y i) ∧ keep (y i) then 1 else 0 := by
  have hp : (∀ i, x i = s (y i) ∧ keep (y i)) ↔ x = wordPerm s k y ∧ survives keep y := by
    simp only [survives, funext_iff, wordPerm, Equiv.coe_fn_mk, forall_and]
  rw [compressedBlock, interiorProjection, Matrix.mul_diagonal, Fintype.prod_boole]
  simp only [streaming, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  have he : (wordPerm s k).symm x = y ↔ x = wordPerm s k y := Equiv.symm_apply_eq _
  simp only [he, hp]
  split_ifs <;> simp_all

/-- The entrywise product formula for the full bounce-back tensor power. -/
theorem streamingBlock_apply (K : Type*) [CommSemiring K] (s : Equiv.Perm A)
    (k : ℕ) (x y : Word A k) :
    streaming K (wordPerm s k) x y = ∏ i, if x i = s (y i) then 1 else 0 := by
  simpa [compressedBlock, interiorProjection, survives, Matrix.diagonal_one] using
    (compressedBlock_apply K s (fun _ => True) k x y)

/-- Counting words on the surviving alphabet gives the exact rank of the full tensor difference. -/
theorem tensor_boundary_rank (K : Type*) [Field K] [StarRing K] (s : Equiv.Perm A)
    (keep : A → Prop) [DecidablePred keep] [DecidableEq K] (k : ℕ) :
    (boundaryDifference K s keep k).rank =
      Fintype.card A ^ k - (Fintype.card A - Fintype.card {a // ¬ keep a}) ^ k := by
  have hs : (boundaryProjection K keep k).rank = (boundaryDifference K s keep k).rank := by
    apply le_antisymm
    · rw [← difference_gram K s keep k]
      exact Matrix.rank_mul_le_right _ _
    · rw [difference_factorization]
      exact Matrix.rank_mul_le_right _ _
  rw [← hs, boundaryProjection, Matrix.rank_diagonal]
  let e : {x : Word A k // (if survives keep x then (0 : K) else 1) ≠ 0} ≃
      {x : Word A k // ¬ survives keep x} :=
    Equiv.subtypeEquivRight fun x => by by_cases h : survives keep x <;> simp [h]
  let f : {x : Word A k // survives keep x} ≃ (Fin k → {a // keep a}) := {
    toFun x i := ⟨x.val i, x.property i⟩
    invFun y := ⟨fun i => (y i).val, fun i => (y i).property⟩
    left_inv x := by cases x; rfl
    right_inv y := by funext i; rfl }
  have hc := Fintype.card_subtype_compl (fun a => ¬ keep a)
  have he : Fintype.card {a // ¬ ¬ keep a} = Fintype.card {a // keep a} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => not_not)
  rw [he] at hc
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_congr f]
  simp only [Fintype.card_fun, Fintype.card_fin, hc]

/-- In the Euclidean coordinate realization every nonzero Mathlib singular value equals one. -/
theorem tensor_boundary_singular_values (K : Type*) [RCLike K] (s : Equiv.Perm A)
    (keep : A → Prop) [DecidablePred keep] (k i : ℕ)
    (hi : (boundaryDifference K s keep k).toEuclideanLin.singularValues i ≠ 0) :
    (boundaryDifference K s keep k).toEuclideanLin.singularValues i = 1 := by
  let D := boundaryDifference K s keep k
  let T := D.toEuclideanLin
  have hil : i < Module.finrank K (EuclideanSpace K (Word A k)) := by
    exact Nat.lt_of_not_ge fun h => hi (T.singularValues_of_finrank_le h)
  have hg : T.adjoint ∘ₗ T = (boundaryProjection K keep k).toEuclideanLin := by
    rw [show T.adjoint = Dᴴ.toEuclideanLin from
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint D).symm]
    rw [← Matrix.toLpLin_mul, difference_gram]
  let G := T.adjoint ∘ₗ T
  have hG : G.comp G = G := by
    change (T.adjoint ∘ₗ T).comp (T.adjoint ∘ₗ T) = T.adjoint ∘ₗ T
    rw [hg, ← Matrix.toLpLin_mul, (boundaryProjection_orthogonal K keep k).2]
  obtain ⟨v, hv⟩ := (T.hasEigenvalue_adjoint_comp_self_sq_singularValues hil).exists_hasEigenvector
  have hv0 := hv.2
  have he : G v = (↑(T.singularValues i) : K) ^ 2 • v := hv.apply_eq_smul
  have hh : (↑(T.singularValues i) : K) ^ 2 • v =
      (↑(T.singularValues i) : K) ^ 2 • ((↑(T.singularValues i) : K) ^ 2 • v) := by
    calc
      _ = G v := he.symm
      _ = G (G v) := congrArg (fun L : Module.End K _ => L v) hG.symm
      _ = _ := by rw [he, map_smul, he]
  have hsc : (↑(T.singularValues i) : K) ^ 2 = ((↑(T.singularValues i) : K) ^ 2) ^ 2 := by
    apply smul_left_injective K hv0
    simpa [pow_two, mul_smul] using hh
  have hr := congrArg RCLike.re hsc
  simp only [← RCLike.ofReal_pow, RCLike.ofReal_re] at hr
  have hpos := T.singularValues_nonneg i
  have hsq : T.singularValues i ^ 2 = 1 := by
    have hp : T.singularValues i ^ 2 * (T.singularValues i ^ 2 - 1) = 0 := by
      linear_combination -hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hi))
  change T.singularValues i = 1
  nlinarith

/-- With a wall link and a positive tensor degree the Euclidean operator norm is exactly one. -/
theorem tensor_boundary_opNorm (K : Type*) [RCLike K] (s : Equiv.Perm A)
    (keep : A → Prop) [DecidablePred keep] (k : ℕ) (hk : 0 < k) (a : A) (ha : ¬ keep a) :
    ‖boundaryDifference K s keep k‖ = 1 := by
  let d : Word A k → K := fun x => if survives keep x then 0 else 1
  have hn : ‖d‖ = 1 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro x
      by_cases hx : survives keep x <;> simp [d, hx]
    · have hx : ¬ survives keep (fun _ : Fin k => a) := fun h => ha (h ⟨0, hk⟩)
      simpa [d, hx] using norm_le_pi_norm d (fun _ : Fin k => a)
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (boundaryDifference K s keep k)
  rw [difference_gram, boundaryProjection, Matrix.l2_opNorm_diagonal] at h
  change ‖d‖ = _ at h
  rw [hn] at h
  nlinarith [norm_nonneg (boundaryDifference K s keep k)]

end QuantumFluidAdvantage.QLBMCarlemanConservationBoundary
