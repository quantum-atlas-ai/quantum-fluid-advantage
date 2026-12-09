module

public import QuantumFluidAdvantage.WcsphDynamicNeighborObservable.Round3

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumFluidAdvantageTests.WcsphDynamicNeighborObservableRound3Regression

open QuantumFluidAdvantage.WcsphDynamicNeighborObservable.Round3

example (k : Kernel) (t : Nat) :
    run k t = state (if t % 3 = 0 then .compressed else
      if t % 3 = 1 then .openGap else .reflected) :=
  row_iterate k t

example (k : Kernel) :
    kick k (5 / 8) = 1 / 8 ∧ kick k 2 = 0 ∧ kick k (27 / 8) = -1 / 8 :=
  row_kicks k

example :
    amplitude .wendland = 6123600 / 17877119 ∧ amplitude .spline = 11664 / 42167 :=
  amplitude_values

/-- The actual iterated density increments at fixed physical time have the claimed moments. -/
private theorem adjacentDensityMoments (k : Kernel) (ell : Nat) :
    let f := (density k (run k (4 * 2 ^ (ell + 1))).1 - compressed k) / reference k
    let c := (density k (run k (4 * 2 ^ ell)).1 - compressed k) / reference k
    ((f - c) / 2) ^ 2 = (amplitude k) ^ 2 / 4 ∧
      (f - c) ^ 2 / 2 - ((f - c) / 2) ^ 2 = (amplitude k) ^ 2 / 4 :=
  dyadic_difference_moments k ell

example (k : Kernel) : 0 < amplitude k := amplitude_pos k

example {Label Position : Type} (oldPos newPos : Label → Position)
    (support : Position → Position → Prop) (i j : Label)
    (h : ¬ (support (oldPos i) (oldPos j) ↔ support (newPos i) (newPos j))) :
    oldPos i ≠ newPos i ∨ oldPos j ≠ newPos j :=
  changed_edge_touches_motion oldPos newPos support i j h

example (threshold reach outputs arity gates : Nat)
    (hneed : threshold < reach) (hcone : reach ≤ outputs + (arity - 1) * gates) :
    threshold + 1 ≤ outputs + (arity - 1) * gates :=
  light_cone_gate_bound threshold reach outputs arity gates hneed hcone

#print axioms adjacentDensityMoments
#print axioms exact_row_step
#print axioms row_kicks
#print axioms amplitude_values
#print axioms amplitude_pos
#print axioms changed_edge_touches_motion
#print axioms light_cone_gate_bound

end QuantumFluidAdvantageTests.WcsphDynamicNeighborObservableRound3Regression
