module

public import QuantumFluidAdvantage.WcsphDynamicNeighborObservable.Motif
public import QuantumFluidAdvantage.WcsphDynamicNeighborObservable.Coupling
public import Qatlib.Concepts.FiniteUpdates.OverlapBounds.FilteredOverlap
public import Qatlib.Concepts.FiniteUpdates.EdgeWrites.EdgeWrites

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumFluidAdvantageTests.WcsphDynamicNeighborObservableRegression

open QuantumFluidAdvantage.WcsphDynamicNeighborObservable
open Qatlib.Concepts.FiniteUpdates

private def profile (x : ℚ) : ℚ :=
  if x = 0 then 1
  else if x = 1 / 4 then 7 / 8
  else if x = 23 / 64 then 3 / 4
  else if x = 25 / 64 then 1 / 4
  else if x = 39 / 64 then 3 / 16
  else if x = 41 / 64 then 1 / 16
  else if x = 31 / 32 then 1 / 32
  else 0

private def slope (x : ℚ) : ℚ :=
  if x = 23 / 64 ∨ x = 39 / 64 then -14175 / 5408
  else if x = 25 / 64 ∨ x = 41 / 64 then -1575 / 1024
  else 0

/-- The independent tabulated profile and slopes satisfy the finite slot contract. -/
private theorem nodes : Motif.Nodes profile slope := by
  constructor <;>
    norm_num [profile, slope, Motif.a, Motif.lo, Motif.hi, Motif.gLo, Motif.gHi, Motif.g,
      Motif.refDens]

example : ((Motif.pairStep profile slope)^[8] (Motif.phaseState .expandedRest)) =
    (31 / 64, 1 / 8) := by
  calc
    _ = Motif.phaseState (Motif.phaseAt 8 .expandedRest) := Motif.iterateStep nodes _ _
    _ = (31 / 64, 1 / 8) := rfl

example :
    (2 * Motif.slotChange profile .compressed (Motif.phaseAt 8 .compressed) +
      0 * Motif.slotChange profile .expandedRest (Motif.phaseAt 8 .expandedRest)) /
      12 = -41 / 168 := by
  have result := Motif.scalarFormula nodes 1 0 2 2 (by decide) (Or.inr rfl)
  norm_num at result ⊢
  exact result

example :
    (2 * Motif.slotChange profile .compressed (Motif.phaseAt 8 .compressed) +
      Motif.slotChange profile .expandedRest (Motif.phaseAt 8 .expandedRest)) /
      12 = -41 / 336 := by
  have result := Motif.scalarFormula nodes 1 1 2 2 (by decide) (Or.inr rfl)
  norm_num at result ⊢
  exact result

example (q : ℕ) :
    Motif.switches (3 * q + 1) .compressed = 2 * q + 1 ∧
    Motif.switches (3 * q + 2) .compressed = 2 * q + 1 ∧
    Motif.switches (3 * q + 1) .expandedRest = 2 * q ∧
    Motif.switches (3 * q + 2) .expandedRest = 2 * q + 1 :=
  Motif.switchCounts q

example :
    (∀ p : Fin 4 → Fin 3 → ℝ, Coupling.ValidPairMass p →
      Coupling.diffMean p = 41 / 336 ∧ 3365 / 112896 ≤ Coupling.diffVar p) ∧
    ∃ p : Fin 4 → Fin 3 → ℝ, Coupling.ValidPairMass p ∧ Coupling.diffVar p = 3365 / 112896 :=
  Coupling.sharp_layer_difference

example (x filtered sample scaled output η : ℝ)
    (hf : |filtered - x| ≤ 3 * η) (hs : |sample - filtered| ≤ η)
    (hr : |scaled - sample| ≤ 2 * η) (ho : |output - scaled| ≤ η) :
    |output - x| ≤ 7 * η :=
  OverlapBounds.composeErrors hf hs hr ho

example (t c η z w wHat p pHat : ℝ)
    (ht : 0 < t) (hc : 0 < c) (hη : 0 ≤ η) (hz : 0 ≤ z) (hz' : z ≤ 2)
    (hwHat : c / 2 ≤ wHat) (hp : p = w * t * z)
    (hpHat : |pHat - p| ≤ c * η * t / 4) (hw : |w - wHat| ≤ c * η / 8) :
    |pHat / wHat / t - z| ≤ η :=
  OverlapBounds.calibration ht hc hη hz hz' hwHat hp hpHat hw

example (u prep outer : ℕ) (hp : prep ≤ 4 * u) (ho : outer ≤ 8 * u) :
    u * prep + outer * (prep + u) ≤ 44 * u ^ 2 :=
  OverlapBounds.dyadic_work u prep outer hp ho

example {E : Type} [DecidableEq E] {T : ℕ} (cap : ℕ)
    (operations : Fin T → ℕ) (physical : Fin T → Finset E × Finset E)
    (trace : Fin T → ℕ → Finset E)
    (hstart : ∀ t, trace t 0 = (physical t).1)
    (hend : ∀ t, trace t (operations t) = (physical t).2)
    (hloc : ∀ t i, i < operations t → EdgeWrites.edgeDiff (trace t i) (trace t (i + 1)) ≤ cap) :
    (∑ t : Fin T, EdgeWrites.edgeDiff (physical t).1 (physical t).2) ≤
      ∑ t : Fin T, operations t * cap :=
  EdgeWrites.cumulative_write_lower cap operations physical trace hstart hend hloc

end QuantumFluidAdvantageTests.WcsphDynamicNeighborObservableRegression
