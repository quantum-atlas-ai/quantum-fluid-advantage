module

public import QuantumFluidAdvantage.WallFluxQuantumWeightConstruction.WallFlux
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Query complexity of wall-flux certificates

A certificate for the whole material cube distinguishes each pair of inputs
that differ at one cell. Classical algorithms expose the addresses their
adaptive trees actually read. Coherent algorithms act on finite realified
amplitude tables, with a charged operation applying a material-dependent
permutation in the addressed workspace.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Finset

namespace QuantumFluidAdvantage.WallFluxQuantumWeightConstruction

/-- Toggle just one raw material bit. -/
@[expose] public def flipMaterial {n : ℕ} (i : Fin n) (bits : Fin n → Bool) :
    Fin n → Bool := fun j => if j = i then !bits j else bits j

/-- Toggling a bit is a permutation of the complete material promise cube. -/
@[expose] public def flipMaterialEquiv {n : ℕ} (i : Fin n) :
    (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := flipMaterial i
  invFun := flipMaterial i
  left_inv x := by funext j; by_cases h : j = i <;> simp [flipMaterial, h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [flipMaterial, h]

/-- Neighbours in the material cube have different Hamming weights. -/
public theorem materialCount_flip_ne {n : ℕ} (i : Fin n) (bits : Fin n → Bool) :
    materialCount bits ≠ materialCount (flipMaterial i bits) := by
  let before := Finset.univ.filter fun j => bits j = true
  let after := Finset.univ.filter fun j => flipMaterial i bits j = true
  change before.card ≠ after.card
  cases hb : bits i
  · have he : after = insert i before := by
      ext j
      by_cases hj : j = i
      · subst j; simp [after, flipMaterial, hb]
      · simp [after, before, flipMaterial, hj]
    have hn : i ∉ before := by simp [before, hb]
    rw [he, Finset.card_insert_of_notMem hn]
    omega
  · have he : before = insert i after := by
      ext j
      by_cases hj : j = i
      · subst j; simp [before, hb]
      · simp [after, before, flipMaterial, hj]
    have hn : i ∉ after := by simp [after, flipMaterial, hb]
    rw [he, Finset.card_insert_of_notMem hn]
    omega

/-- The interval represents an enclosure of the weak flux with the required width. -/
@[expose] public def ValidFluxInterval (flux spacing : ℝ) (out : ℚ × ℚ) : Prop :=
  (out.1 : ℝ) ≤ flux ∧ flux ≤ (out.2 : ℝ) ∧ (out.2 : ℝ) - (out.1 : ℝ) ≤ spacing / 4

/-- The affine comparison implies disjoint sets of legal outputs across every edge. -/
public theorem fluxInterval_separates_flip {n : ℕ}
    (flux : (Fin n → Bool) → ℝ) (base spacing : ℝ) (hspacing : 0 < spacing)
    (hmodel : ∀ x, |flux x - (base + (materialCount x : ℝ) * spacing)| ≤ spacing / 8)
    (x : Fin n → Bool) (i : Fin n) (out : ℚ × ℚ) :
    ¬ (ValidFluxInterval (flux x) spacing out ∧
       ValidFluxInterval (flux (flipMaterial i x)) spacing out) := by
  rintro ⟨hx, hy⟩
  exact materialCount_flip_ne i x
    (count_identified_by_interval base spacing _ _ _ _ _ _ hspacing
      (hmodel x) (hmodel _) ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ hx.2.2)

/-- Count successful deterministic executions under a uniform finite random seed. -/
@[expose] public noncomputable def successfulSeeds {n : ℕ} {α : Type} {S : Type*} [Fintype S]
    (tree : S → MaterialReadTree n α) (good : (Fin n → Bool) → α → Prop)
    (x : Fin n → Bool) : ℕ := by
  classical
  exact ∑ s : S, if good x ((tree s).run x).1 then 1 else 0

/-- Every material input needs at least a third of the addresses in expectation,
even with adaptive randomized reads and two-sided error. The cost is the actual
length of the read transcript, averaged over the supplied finite seed space. -/
public theorem randomized_read_lower_bound {n : ℕ} {α : Type} {S : Type*} [Fintype S]
    (tree : S → MaterialReadTree n α) (good : (Fin n → Bool) → α → Prop)
    (hdisjoint : ∀ x i out, ¬ (good x out ∧ good (flipMaterial i x) out))
    (hsuccess : ∀ x, 2 * Fintype.card S ≤ 3 * successfulSeeds tree good x)
    (x : Fin n → Bool) :
    n * Fintype.card S ≤ 3 * ∑ s : S, ((tree s).run x).2.length := by
  classical
  let hit := fun (i : Fin n) (s : S) => if i ∈ ((tree s).run x).2 then (1 : ℕ) else 0
  have perCell (i : Fin n) : Fintype.card S ≤ 3 * ∑ s : S, hit i s := by
    have pair (s : S) :
        (if good x ((tree s).run x).1 then (1 : ℕ) else 0) +
        (if good (flipMaterial i x) ((tree s).run (flipMaterial i x)).1 then 1 else 0) ≤
        1 + hit i s := by
      by_cases hseen : i ∈ ((tree s).run x).2
      · simp only [hit, ite_eq_left hseen]
        split <;> split <;> decide
      · have hsame := run_eq_of_trace_agreement (tree s) x (flipMaterial i x) (by
          intro j hj
          have hne : j ≠ i := fun h => hseen (h ▸ hj)
          simp [flipMaterial, hne])
        rw [← hsame]
        by_cases hx : good x ((tree s).run x).1
        · have hy : ¬ good (flipMaterial i x) ((tree s).run x).1 :=
            fun h => hdisjoint x i _ ⟨hx, h⟩
          simp [hx, hy, hit, hseen]
        · simp only [hx, ite_false, zero_add, hit, ite_eq_right hseen, add_zero]
          split <;> decide
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => pair s)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_id, mul_one] at hsum
    change successfulSeeds tree good x + successfulSeeds tree good (flipMaterial i x) ≤ _ at hsum
    have hx := hsuccess x
    have hy := hsuccess (flipMaterial i x)
    omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => perCell i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at total
  rw [Finset.sum_comm] at total
  refine total.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun s _ => ?_))
  have hcard : (∑ i : Fin n, hit i s) = ((tree s).run x).2.toFinset.card := by
    have he : (Finset.univ.filter fun i : Fin n => i ∈ ((tree s).run x).2) =
        ((tree s).run x).2.toFinset := by ext i; simp
    rw [← he]
    simp [hit, Finset.sum_boole]
  rw [hcard]
  exact List.toFinset_card_le _

end QuantumFluidAdvantage.WallFluxQuantumWeightConstruction
