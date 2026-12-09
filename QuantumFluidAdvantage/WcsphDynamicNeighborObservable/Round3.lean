module

public import Init.Data.Rat
public import Lean.Elab.Tactic.Decide
public import Lean.Elab.Tactic.Omega

/-! The signed-gap dynamics and the exact adjacent-resolution variance for two SPH kernels. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace QuantumFluidAdvantage.WcsphDynamicNeighborObservable.Round3

/-- The two unnormalized kernel profiles with support radius one. -/
inductive Kernel where
  | wendland
  | spline
  deriving DecidableEq

/-- Profile at a nonnegative argument. -/
def profile (k : Kernel) (r : Rat) : Rat :=
  if r ≥ 1 then 0 else
  match k with
  | .wendland => (1 - r) ^ 4 * (1 + 4 * r)
  | .spline => if r ≤ 1 / 2 then 1 - 6 * r ^ 2 + 6 * r ^ 3 else 2 * (1 - r) ^ 3

/-- Polynomial derivative on the active pieces and zero outside the support. -/
def slope (k : Kernel) (r : Rat) : Rat :=
  if r ≥ 1 then 0 else
  match k with
  | .wendland => -20 * r * (1 - r) ^ 3
  | .spline => if r ≤ 1 / 2 then -12 * r + 18 * r ^ 2 else -6 * (1 - r) ^ 2

/-- Density at either particle of the row when its horizontal gap is compressed. -/
def compressed (k : Kernel) : Rat := 1 + profile k (5 / 8)

/-- Fixed reference density that makes the repulsive relative kick equal to one eighth. -/
def reference (k : Kernel) : Rat :=
  compressed k + (compressed k) ^ 2 / (2 * slope k (5 / 8))

/-- Each of the two reference densities is positive. -/
theorem reference_pos (k : Kernel) : 0 < reference k := by
  cases k <;> decide +kernel

/-- Row phase, which determines the gap modulo the public row period. -/
inductive Phase where
  | compressed
  | openGap
  | reflected
  deriving DecidableEq

/-- Row gap modulo four and the outgoing signed relative drift in units of the support radius. -/
def state (p : Phase) : Rat × Rat :=
  match p with
  | .compressed => (5 / 8, 11 / 8)
  | .openGap => (2, 11 / 8)
  | .reflected => (27 / 8, 5 / 4)

/-- Candidate signed gaps to the two adjacent copies of the opposite sublattice. -/
def density (k : Kernel) (q : Rat) : Rat := 1 + profile k q + profile k (4 - q)

/-- Drift uses a reduced gap in the interval from zero to four. -/
def drift (q v : Rat) : Rat := if q + v ≥ 4 then q + v - 4 else q + v

/-- Pressure kick for the relative drift with sound speed one quarter and step-to-radius ratio one. -/
def kick (k : Kernel) (q : Rat) : Rat :=
  -(1 / 4) * (density k q - reference k) / (density k q) ^ 2 *
    (slope k q - slope k (4 - q))

/-- One drift-then-kick step in the row. -/
def advance (k : Kernel) (s : Rat × Rat) : Rat × Rat :=
  let q := drift s.1 s.2
  (q, s.2 + kick k q)

/-- The successor on the three phases. -/
def next (p : Phase) : Phase :=
  match p with
  | .compressed => .openGap
  | .openGap => .reflected
  | .reflected => .compressed

/-- The full rational row update realizes each of the three transitions for both standard kernels. -/
theorem exact_row_step (k : Kernel) (p : Phase) :
    advance k (state p) = state (next p) := by
  cases k <;> cases p <;> decide +kernel

/-- The nonzero pressure kicks have the correct signs and the open phase has no force. -/
theorem row_kicks (k : Kernel) :
    kick k (5 / 8) = 1 / 8 ∧ kick k 2 = 0 ∧ kick k (27 / 8) = -1 / 8 := by
  cases k <;> decide +kernel

/-- The two interacting phases have the same density and the intermediate phase has self-density. -/
theorem phase_densities (k : Kernel) :
    density k (5 / 8) = compressed k ∧ density k 2 = 1 ∧
      density k (27 / 8) = compressed k := by
  cases k <;> decide +kernel

/-- The phase determined by the step index modulo three. -/
def phase (t : Nat) : Phase :=
  if t % 3 = 0 then .compressed else if t % 3 = 1 then .openGap else .reflected

/-- A step of the row clock agrees with its three-state transition. -/
theorem phase_succ (t : Nat) : phase (t + 1) = next (phase t) := by
  have h : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases h with h | h | h
  · have h' : (t + 1) % 3 = 1 := by omega
    simp [phase, h, h', next]
  · have h' : (t + 1) % 3 = 2 := by omega
    simp [phase, h, h', next]
  · have h' : (t + 1) % 3 = 0 := by omega
    simp [phase, h, h', next]

/-- Iterated drift and kick, starting at the compressed state. -/
def run (k : Kernel) : Nat → Rat × Rat
  | 0 => state .compressed
  | t + 1 => advance k (run k t)

/-- The actual iterated row step is periodic for every nonnegative time index. -/
theorem row_iterate (k : Kernel) (t : Nat) :
    run k t = state (phase t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih, exact_row_step, phase_succ]

/-- The number of fixed-time steps alternates between phases one and two across dyadic levels. -/
theorem dyadic_phase (ell : Nat) :
    (4 * 2 ^ ell) % 3 = 1 ∧ (4 * 2 ^ (ell + 1)) % 3 = 2 ∨
    (4 * 2 ^ ell) % 3 = 2 ∧ (4 * 2 ^ (ell + 1)) % 3 = 1 := by
  induction ell with
  | zero => decide
  | succ ell ih =>
    have h : 4 * 2 ^ (ell + 1 + 1) = (4 * 2 ^ (ell + 1)) * 2 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h]
    rcases ih with ⟨_, h₂⟩ | ⟨_, h₂⟩
    · right
      exact ⟨h₂, by omega⟩
    · left
      exact ⟨h₂, by omega⟩

/-- The nonzero normalized increment magnitude, as an exact rational constant. -/
def amplitude (k : Kernel) : Rat := profile k (5 / 8) / reference k

/-- Both kernels yield a strictly positive density contrast. -/
theorem amplitude_pos (k : Kernel) : 0 < amplitude k := by
  cases k <;> decide +kernel

/-- The two contrasts agree with the rational values obtained from the normalized particle sum. -/
theorem amplitude_values :
    amplitude .wendland = 6123600 / 17877119 ∧ amplitude .spline = 11664 / 42167 := by
  decide +kernel

/-- A deterministic marginal paired with equal masses at zero and a nonzero increment has
this variance for either sign of the level difference. -/
theorem adjacent_variance (k : Kernel) (s : Rat) (hs : s = 1 ∨ s = -1) :
    (0 ^ 2 + (s * amplitude k) ^ 2) / 2 -
      ((0 + s * amplitude k) / 2) ^ 2 = (amplitude k) ^ 2 / 4 := by
  cases k <;> rcases hs with rfl | rfl <;> decide +kernel

/-- Normalized density increment of an active label on the iterated row orbit. -/
def activeIncrement (k : Kernel) (t : Nat) : Rat :=
  (density k (run k t).1 - compressed k) / reference k

/-- At an open phase the active increment is negative; at a reflected phase it vanishes. -/
theorem active_increment_by_phase (k : Kernel) (t : Nat) :
    (t % 3 = 1 → activeIncrement k t = -amplitude k) ∧
    (t % 3 = 2 → activeIncrement k t = 0) := by
  unfold activeIncrement
  rw [row_iterate]
  constructor <;> intro ht
  · have h : t % 3 ≠ 0 := by omega
    rw [phase, ite_eq_right h, ite_eq_left ht]
    cases k <;> decide +kernel
  · have h0 : t % 3 ≠ 0 := by omega
    have h1 : t % 3 ≠ 1 := by omega
    rw [phase, ite_eq_right h0, ite_eq_right h1]
    cases k <;> decide +kernel

/-- At adjacent dyadic levels the actual iterated row increment is nonzero on exactly one level.
The other half of the labels on each level are stationary and have zero increment. -/
theorem dyadic_active_increments (k : Kernel) (ell : Nat) :
    (activeIncrement k (4 * 2 ^ ell) = -amplitude k ∧
      activeIncrement k (4 * 2 ^ (ell + 1)) = 0) ∨
    (activeIncrement k (4 * 2 ^ ell) = 0 ∧
      activeIncrement k (4 * 2 ^ (ell + 1)) = -amplitude k) := by
  have hc := active_increment_by_phase k (4 * 2 ^ ell)
  have hf := active_increment_by_phase k (4 * 2 ^ (ell + 1))
  rcases dyadic_phase ell with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨hc.1 h, hf.2 h'⟩
  · exact Or.inr ⟨hc.2 h, hf.1 h'⟩

/-- For the two equally weighted increments of adjacent dyadic levels, the signed mean has
squared magnitude equal to the variance. One level's increment is deterministic. -/
theorem dyadic_difference_moments (k : Kernel) (ell : Nat) :
    let d := activeIncrement k (4 * 2 ^ (ell + 1)) - activeIncrement k (4 * 2 ^ ell)
    (d / 2) ^ 2 = (amplitude k) ^ 2 / 4 ∧
      d ^ 2 / 2 - (d / 2) ^ 2 = (amplitude k) ^ 2 / 4 := by
  dsimp only
  rcases dyadic_active_increments k ell with ⟨hc, hf⟩ | ⟨hc, hf⟩ <;>
    rw [hc, hf] <;> cases k <;> decide +kernel

/-- Every changed edge has at least one moved endpoint, so enumerating old and new neighbors
of the moved labels suffices to detect all changes. -/
theorem changed_edge_touches_motion {Label Position : Type}
    (oldPos newPos : Label → Position) (adjacent : Position → Position → Prop)
    (i j : Label)
    (hchange : ¬ (adjacent (oldPos i) (oldPos j) ↔ adjacent (newPos i) (newPos j))) :
    oldPos i ≠ newPos i ∨ oldPos j ≠ newPos j := by
  classical
  by_cases hi : oldPos i = newPos i
  · right
    intro hj
    exact hchange (by rw [hi, hj])
  · exact Or.inl hi

/-- A fixed circuit whose output needs more than the completion threshold pays enough
bounded-arity gates to cover that threshold. -/
theorem light_cone_gate_bound (threshold reach outputs arity gates : Nat)
    (hneed : threshold < reach) (hcone : reach ≤ outputs + (arity - 1) * gates) :
    threshold + 1 ≤ outputs + (arity - 1) * gates := by omega

end QuantumFluidAdvantage.WcsphDynamicNeighborObservable.Round3
