module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Query and bias bounds for finite-domain-of-dependence Euler receivers
-/
@[expose] public section
namespace QuantumFluidAdvantage.EulerConeQueries
open Finset

/-- Uniform expectation of a function of one of n+1 receiver labels. -/
noncomputable def avg (n : ℕ) (f : Fin (n+1) → ℝ) := (∑ i, f i)/(n+1)

/-- Distributional recursion for the squared error of an independent sum
of centred cell evaluations, with an arbitrary offset x. -/
noncomputable def risk (n : ℕ) (f : Fin (n+1) → ℝ) : ℕ → ℝ → ℝ
  | 0,x => x^2
  | k+1,x => avg n (fun i => risk n f k (x+f i))

/-- Exact second moment under independent sampling with replacement.
Spatial correlations between different sites of the Euler solution are allowed. -/
theorem risk_eq (n : ℕ) (f : Fin (n+1) → ℝ) (centred : ∑ i, f i=0)
    (k : ℕ) (x : ℝ) : risk n f k x=x^2+k*avg n (fun i => (f i)^2) := by
  induction k generalizing x with
  | zero => simp [risk]
  | succ k ih =>
    simp only [risk,ih,avg]
    simp_rw [show ∀ i, (x+f i)^2=x^2+(2*x)*f i+(f i)^2 by intro i; ring]
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,centred,
      mul_zero,add_zero,Nat.cast_succ]
    field_simp
    ring

/-- Certified local values differing by at most δ change the space average by at most δ. -/
theorem local_bias (n : ℕ) (a b : Fin (n+1) → ℝ) (δ : ℝ) (certificate : ∀ i, |a i-b i|≤δ) :
    |avg n a-avg n b|≤δ := by
  unfold avg
  have denom : 0 < (n:ℝ)+1 := by positivity
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos denom,div_le_iff₀ denom]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => certificate i)).trans ?_)
  simp [mul_comm]

/-- The union of initial and boundary query labels accessed by a concrete
sample path costs at most one causal neighbourhood per participating receiver. -/
theorem cone_queries {ι α : Type*} [DecidableEq α] (s : Finset ι) (cone : ι → Finset α)
    (interior boundary : ℕ) (bounded : ∀ i∈s, (cone i).card ≤ interior+boundary) :
    (s.biUnion cone).card ≤ s.card*(interior+boundary) := by
  refine (card_biUnion_le ..).trans ((sum_le_sum bounded).trans ?_)
  simp

/-- Deterministic Markov step on any finite random tape. Combined with the
exact second moment above this yields the fixed-confidence query bound. -/
theorem tails {ι : Type*} (s : Finset ι) (v : ι → ℝ) (ε : ℝ) (hp : 0<ε) :
    ((s.filter (fun i => ε≤|v i|)).card:ℝ)*ε^2 ≤ ∑ i ∈ s,(v i)^2 := by
  classical
  let bad := s.filter (fun i => ε≤|v i|)
  calc
    _ = ∑ _i ∈ bad, ε^2 := by simp [bad]
    _ ≤ ∑ i ∈ bad,(v i)^2 := sum_le_sum (fun i h => by
      have he := (mem_filter.mp h).2
      have z := mul_self_le_mul_self hp.le he
      simpa [sq,← abs_mul] using z)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
end QuantumFluidAdvantage.EulerConeQueries
