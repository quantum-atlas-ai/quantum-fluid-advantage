module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A direction-list bound for intermediate-resolution Navier–Stokes bins

-/
@[expose] public section
namespace QuantumFluidAdvantage.BinnedSpectrumQueries
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- p finite projective directions and the vertical direction. -/
abbrev Direction (p : ℕ) := Option (ZMod p)

/-- A Fourier ridge with direction s has projection labels of this form. -/
def project (s : Direction p) (x : ZMod p × ZMod p) := match s with
  | none => x.2
  | some d => x.1+d*x.2

/-- Each pair of distinct queried points excludes at most one direction. -/
theorem unique_collision (x y : ZMod p × ZMod p) (ne : x≠y)
    (s t : Direction p) (h : project s x=project s y) (k : project t x=project t y) : s=t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some a =>
      simp only [project] at h k
      rw [h] at k
      exact (ne (Prod.ext (add_right_cancel k) h)).elim
  | some a =>
    cases t with
    | none =>
      simp only [project] at h k
      rw [k] at h
      exact (ne (Prod.ext (add_right_cancel h) k)).elim
    | some b =>
      simp only [project] at h k
      have zero : (a-b)*(x.2-y.2)=0 := by linear_combination h-k
      rcases mul_eq_zero.mp zero with e|e
      · rw [sub_eq_zero.mp e]
      · have eqy := sub_eq_zero.mp e
        rw [eqy] at h
        exact (ne (Prod.ext (add_right_cancel h) eqy)).elim

/-- Collision directions for an unordered pair of distinct query sites. -/
def collisions (x y : ZMod p × ZMod p) : Finset (Direction p) :=
  univ.filter fun s => project s x=project s y

/-- On a path with q+1 sites, the q new comparisons add at most q bad directions. -/
theorem new_directions (x : ZMod p × ZMod p) (old : Finset (ZMod p × ZMod p))
    (fresh : x∉old) : (old.biUnion (collisions x)).card ≤ old.card := by
  refine (card_biUnion_le ..).trans ?_
  calc
    _ ≤ ∑ _y ∈ old, 1 := sum_le_sum fun y hy => by
      apply card_le_one.mpr
      intro s hs t ht
      exact unique_collision x y (fun e => fresh (e.symm ▸ hy)) s t (mem_filter.mp hs).2 (mem_filter.mp ht).2
    _ = _ := by simp

/-- Accumulate every actual pair-collision direction along a query path. -/
def badPath : List (ZMod p × ZMod p) → Finset (Direction p)
  | [] => ∅
  | x::xs => xs.toFinset.biUnion (collisions x) ∪ badPath xs

/-- The direction list of the reported b-by-b bin and all collisions on a
fixed path together cover at most b²+q(q-1)/2 directions. -/
theorem transcript_bound (xs : List (ZMod p × ZMod p)) (h : xs.Nodup)
    (L : Finset (Direction p)) (b : ℕ) (hl : L.card≤b^2) :
    (L ∪ badPath xs).card ≤ b^2+xs.length.choose 2 := by
  have bad (ys : List (ZMod p × ZMod p)) (nd : ys.Nodup) : (badPath ys).card≤ys.length.choose 2 := by
    induction ys with
    | nil => simp [badPath]
    | cons x tail ih =>
      obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
      have n := new_directions x tail.toFinset (by simpa using hx)
      rw [List.toFinset_card_of_nodup ht] at n
      simp only [badPath,List.length_cons,Nat.choose_succ_succ,Nat.choose_one_right]
      exact (card_union_le ..).trans (Nat.add_le_add n (ih ht))
  exact (card_union_le ..).trans (Nat.add_le_add hl (bad xs h))
end QuantumFluidAdvantage.BinnedSpectrumQueries
