module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!

# Repeated parity tests of a fixed classical message

Each decoder table predicts one labeled bipartite edge per time. Distinct
times must select distinct edges, even when endpoint choices depend on the
message. All counts below are on the entire Boolean input cube.
-/

namespace QuantumFluidAdvantage.DelayedLatticeMemory
@[expose] public section
open Finset
variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

/-- Signs on two disjoint copies of the vertex set. -/
abbrev Bits (V : Type) := (V → Bool) × (V → Bool)

/-- One deterministic decoder response for each delayed query. -/
structure Table (V T : Type) where
  left : T → V
  right : T → V
  guess : T → Bool

/-- The proposed label equals the edge parity. -/
def agrees (B : Table V T) (x : Bits V) (t : T) : Prop :=
  xor (x.1 (B.left t)) (x.2 (B.right t)) = B.guess t

instance (B : Table V T) (x : Bits V) (t : T) : Decidable (agrees B x t) :=
  inferInstanceAs (Decidable (_ = _))

/-- Inputs for which all tests in the given history succeeded. -/
def surviving (B : Table V T) (h : Finset T) : Finset (Bits V) :=
  univ.filter (fun x => ∀ t ∈ h, agrees B x t)

/-- The unnormalized success probability for a uniformly drawn time. -/
def hits (B : Table V T) (x : Bits V) : ℕ := (univ.filter (agrees B x)).card

private theorem surviving_insert (B : Table V T) (h : Finset T) (t : T) :
    surviving B (insert t h) = (surviving B h).filter (fun x => agrees B x t) := by
  ext x; simp [surviving, and_comm]

/-- Flipping one fresh endpoint pairs the two possible parity outcomes on every surviving prefix. -/
private theorem fresh_balance (B : Table V T) (h : Finset T) (t : T)
    (fresh : B.left t ∉ h.image B.left ∨ B.right t ∉ h.image B.right) :
    2*(surviving B (insert t h)).card = (surviving B h).card := by
  classical
  have pair (f : Bits V → Bits V) (invol : ∀ x, f (f x) = x)
      (stable : ∀ x, f x ∈ surviving B h ↔ x ∈ surviving B h)
      (swap : ∀ x, agrees B (f x) t ↔ ¬ agrees B x t) :
      2*(surviving B (insert t h)).card = (surviving B h).card := by
    rw [surviving_insert]
    have e := card_bijective f (Function.bijective_iff_has_inverse.mpr ⟨f,invol,invol⟩)
      (s := (surviving B h).filter (fun x => agrees B x t))
      (t := (surviving B h).filter (fun x => ¬agrees B x t))
      (fun x => by simp [stable,swap])
    have H := (surviving B h).card_filter_add_card_filter_not (fun x => agrees B x t)
    omega
  let flip (v : V) (a : V → Bool) := fun i => if i = v then !(a i) else a i
  have ff (v : V) (a : V → Bool) : flip v (flip v a) = a := by
    funext i; by_cases hi : i = v <;> simp [flip,hi]
  rcases fresh with fresh | fresh
  · apply pair (fun x => (flip (B.left t) x.1, x.2))
    · intro x; simp [ff]
    · intro x; simp only [surviving, mem_filter, mem_univ, true_and]
      have H (s : T) (hs : s ∈ h) : B.left s ≠ B.left t := by
        rintro eq; exact fresh (eq ▸ mem_image_of_mem B.left hs)
      simp +contextual [agrees,flip,H]
    · intro x; simp [agrees,flip]; cases x.1 (B.left t) <;> cases x.2 (B.right t) <;>
        cases B.guess t <;> decide
  · apply pair (fun x => (x.1, flip (B.right t) x.2))
    · intro x; simp [ff]
    · intro x; simp only [surviving, mem_filter, mem_univ, true_and]
      have H (s : T) (hs : s ∈ h) : B.right s ≠ B.right t := by
        rintro eq; exact fresh (eq ▸ mem_image_of_mem B.right hs)
      simp +contextual [agrees,flip,H]
    · intro x; simp [agrees,flip]; cases x.1 (B.left t) <;> cases x.2 (B.right t) <;>
        cases B.guess t <;> decide

/-- At most the square of the history length choices can revisit both endpoint sets. -/
private theorem one_more (B : Table V T)
    (inj : Function.Injective (fun t => (B.left t,B.right t))) (h : Finset T) :
    (∑ t, 2*(surviving B (insert t h)).card) ≤
      (Fintype.card T + h.card^2)*(surviving B h).card := by
  classical
  let old (t : T) := B.left t ∈ h.image B.left ∧ B.right t ∈ h.image B.right
  have hc : (univ.filter old).card ≤ h.card^2 := by
    calc
      _ ≤ ((h.image B.left) ×ˢ (h.image B.right)).card :=
        card_le_card_of_injOn (fun t => (B.left t,B.right t))
          (fun t ht => mem_product.mpr (mem_filter.mp ht).2) inj.injOn
      _ ≤ _ := by rw [card_product, pow_two]; exact Nat.mul_le_mul card_image_le card_image_le
  calc
    _ ≤ ∑ t : T, ((surviving B h).card +
          (if old t then (surviving B h).card else 0)) := by
      apply sum_le_sum; intro t _
      by_cases H : old t
      · simp [H,surviving_insert, two_mul]; exact Nat.add_le_add (card_filter_le ..) (card_filter_le ..)
      · have hf : B.left t ∉ h.image B.left ∨ B.right t ∉ h.image B.right := by
          exact not_and_or.mp H
        simp [H, fresh_balance B h t hf]
    _ = (Fintype.card T + (univ.filter old).card)*(surviving B h).card := by
      rw [sum_add_distrib, ← sum_filter]
      simp [add_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left hc _)

/-- An integer moment bound for a fixed message, with no communication-complexity premise. -/
theorem table_moment (B : Table V T)
    (inj : Function.Injective (fun t => (B.left t,B.right t))) (d : ℕ) :
    ∑ x : Bits V, (2*hits B x)^d ≤ Fintype.card (Bits V)*(Fintype.card T+d^2)^d := by
  classical
  have aux (r : ℕ) (h : Finset T) (hr : h.card + r ≤ d) :
      ∑ x ∈ surviving B h, (2*hits B x)^r ≤ (surviving B h).card*(Fintype.card T+d^2)^r := by
    induction r generalizing h with
    | zero => simp
    | succ r ih =>
      have hx (x : Bits V) : (2*hits B x)^(r+1) =
          ∑ t : T, if agrees B x t then 2*(2*hits B x)^r else 0 := by
        rw [← sum_filter, pow_succ]; simp [hits]; ring
      have hs (t : T) := ih (insert t h) (by have := card_insert_le t h; omega)
      calc
        _ = ∑ t : T, 2*∑ x ∈ surviving B (insert t h), (2*hits B x)^r := by
          simp_rw [hx]; rw [sum_comm]
          apply sum_congr rfl; intro t _
          rw [surviving_insert, ← sum_filter, mul_sum]
        _ ≤ ∑ t : T, (2*(surviving B (insert t h)).card)*(Fintype.card T+d^2)^r := by
          apply sum_le_sum; intro t _; rw [mul_assoc]
          exact Nat.mul_le_mul_left 2 (hs t)
        _ ≤ ((Fintype.card T+d^2)*(surviving B h).card)*(Fintype.card T+d^2)^r := by
          rw [← sum_mul]
          apply Nat.mul_le_mul_right
          exact (one_more B inj h).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left
            (Nat.pow_le_pow_left (by omega) _) _))
        _ = _ := by ring
  simpa [surviving] using aux d ∅ (by simp)

end
end QuantumFluidAdvantage.DelayedLatticeMemory
