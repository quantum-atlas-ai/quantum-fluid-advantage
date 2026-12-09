module

public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Logic.Function.Iterate
public import Lean.Elab.Tactic.Omega

/-!
# The rational drift–kick cycle from finite kernel node data

-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace QuantumFluidAdvantage.WcsphDynamicNeighborObservable.Motif

def a : ℚ := 1 / 8
def lo : ℚ := 31 / 64
def hi : ℚ := 33 / 64
def dt : ℚ := 1 / 4
def refDens : ℚ := 7 / 4

def g (r : ℚ) : ℚ := (r - refDens) / r^2
def gLo : ℚ := g (45 / 16) + g (63 / 32)
def gHi : ℚ := g (35 / 16) + g (21 / 16)

/-- Finite value and slope data of the unnormalized radial profile. -/
structure Nodes (f df : ℚ → ℚ) : Prop where
  f0 : f 0 = 1
  f2a : f (2*a) = 7/8
  floMinus : f (lo-a) = 3/4
  fhiMinus : f (hi-a) = 1/4
  floPlus : f (lo+a) = 3/16
  fhiPlus : f (hi+a) = 1/16
  f2lo : f (2*lo) = 1/32
  f2hi : f (2*hi) = 0
  df2a : df (2*a) = 0
  dfloMinus : df (lo-a) = -1/(2*gLo)
  dfloPlus : df (lo+a) = -1/(2*gLo)
  dfhiMinus : df (hi-a) = 1/(4*gHi)
  dfhiPlus : df (hi+a) = 1/(4*gHi)
  df2lo : df (2*lo) = 0
  df2hi : df (2*hi) = 0

def rIn (f : ℚ → ℚ) (s : ℚ) : ℚ :=
  f 0 + f (2*a) + f (s-a) + f (s+a)

def rOut (f : ℚ → ℚ) (s : ℚ) : ℚ :=
  f 0 + f (2*s) + f (s-a) + f (s+a)

def outerForce (f df : ℚ → ℚ) (s : ℚ) : ℚ :=
  -(g (rIn f s) + g (rOut f s)) * (df (s-a) + df (s+a)) -
    2 * g (rOut f s) * df (2*s)

def innerForce (f df : ℚ → ℚ) (s : ℚ) : ℚ :=
  (g (rIn f s) + g (rOut f s)) * (df (s-a) - df (s+a)) -
    2 * g (rIn f s) * df (2*a)

def pairStep (f df : ℚ → ℚ) (sv : ℚ × ℚ) : ℚ × ℚ :=
  let s := sv.1 + dt*sv.2
  (s, sv.2 + dt * outerForce f df s)

inductive Phase where
  | compressed | expandedRest | expandedIn
  deriving DecidableEq

def Phase.next : Phase → Phase
  | .compressed => .expandedRest
  | .expandedRest => .expandedIn
  | .expandedIn => .compressed

def phaseState : Phase → ℚ × ℚ
  | .compressed => (lo, 1/8)
  | .expandedRest => (hi, 0)
  | .expandedIn => (hi, -1/8)

def phaseAt : ℕ → Phase → Phase
  | 0, p => p
  | t+1, p => (phaseAt t p).next

def outerAdjacent (p : Phase) : Bool :=
  decide (2*(phaseState p).1 < 1)

def toggle (p : Phase) : ℕ :=
  if outerAdjacent p = outerAdjacent p.next then 0 else 1

def switches : ℕ → Phase → ℕ
  | 0, _ => 0
  | t+1, p => switches t p + toggle (phaseAt t p)

def phaseDensity (f : ℚ → ℚ) (p : Phase) : ℚ × ℚ :=
  (rIn f (phaseState p).1, rOut f (phaseState p).1)

def slotChange (f : ℚ → ℚ) (p0 p1 : Phase) : ℚ :=
  (2*(phaseDensity f p1).1 + 2*(phaseDensity f p1).2 -
    2*(phaseDensity f p0).1 - 2*(phaseDensity f p0).2) / refDens

/-- Densities of the compressed four-particle slot. -/
theorem compressedDensity {f df : ℚ → ℚ} (hn : Nodes f df) :
    rIn f lo = 45/16 ∧ rOut f lo = 63/32 := by
  norm_num [rIn, rOut, hn.f0, hn.f2a, hn.floMinus, hn.floPlus, hn.f2lo]

/-- Densities of the expanded four-particle slot. -/
theorem expandedDensity {f df : ℚ → ℚ} (hn : Nodes f df) :
    rIn f hi = 35/16 ∧ rOut f hi = 21/16 := by
  norm_num [rIn, rOut, hn.f0, hn.f2a, hn.fhiMinus, hn.fhiPlus, hn.f2hi]

/-- The cross-pair kicks cancel at each phase of the inner particles. -/
theorem innerForce_zero {f df : ℚ → ℚ} (hn : Nodes f df) (p : Phase) :
    innerForce f df (phaseState p).1 = 0 := by
  cases p <;>
    simp [innerForce, phaseState, hn.dfloMinus, hn.dfloPlus, hn.dfhiMinus,
      hn.dfhiPlus, hn.df2a]

/-- The right outer force at compression is exactly one in scaled units. -/
theorem compressedForce {f df : ℚ → ℚ} (hn : Nodes f df) :
    outerForce f df lo = 1 := by
  rw [outerForce, (compressedDensity hn).1, (compressedDensity hn).2,
    hn.dfloMinus, hn.dfloPlus, hn.df2lo]
  norm_num [gLo, g, refDens]

/-- The right outer force at expansion is exactly minus one half. -/
theorem expandedForce {f df : ℚ → ℚ} (hn : Nodes f df) :
    outerForce f df hi = -1/2 := by
  rw [outerForce, (expandedDensity hn).1, (expandedDensity hn).2,
    hn.dfhiMinus, hn.dfhiPlus, hn.df2hi]
  norm_num [gHi, g, refDens]

/-- One drift followed by one kick realizes the phase table. -/
theorem phaseStep {f df : ℚ → ℚ} (hn : Nodes f df) (p : Phase) :
    pairStep f df (phaseState p) = phaseState p.next := by
  have hlo : lo + dt * (1/8) = hi := by norm_num [lo, hi, dt]
  have hhi : hi + dt * (-1/8) = lo := by norm_num [lo, hi, dt]
  cases p
  · simp only [pairStep, phaseState, Phase.next, hlo, expandedForce hn]
    norm_num [dt]
  · simp only [pairStep, phaseState, Phase.next, mul_zero, add_zero, zero_add, expandedForce hn]
    norm_num [dt]
  · simp only [pairStep, phaseState, Phase.next, hhi, compressedForce hn]
    norm_num [dt]

/-- Iterating the physical slot update on a phase state gives its indexed phase. -/
theorem iterateStep {f df : ℚ → ℚ} (hn : Nodes f df) (p : Phase) (t : ℕ) :
    (pairStep f df)^[t] (phaseState p) = phaseState (phaseAt t p) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, phaseStep hn]
    rfl

/-- The three phase transitions return to the starting phase. -/
theorem next_three (p : Phase) : p.next.next.next = p := by
  cases p <;> rfl

/-- Any whole number of cycles preserves the phase. -/
theorem phasePeriod (q : ℕ) (p : Phase) : phaseAt (3*q) p = p := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [show 3 * (q+1) = 3*q+3 by omega]
    change (phaseAt (3*q) p).next.next.next = p
    rw [next_three, ih]

/-- The outer edge is present only at compression, so two transitions toggle it. -/
private theorem phaseToggles :
    toggle .compressed = 1 ∧ toggle .expandedRest = 0 ∧ toggle .expandedIn = 1 := by
  have hc : outerAdjacent .compressed = true := by
    norm_num [outerAdjacent, phaseState, lo]
  have hr : outerAdjacent .expandedRest = false := by
    norm_num [outerAdjacent, phaseState, hi]
  have hi' : outerAdjacent .expandedIn = false := by
    norm_num [outerAdjacent, phaseState, hi]
  exact ⟨by simp [toggle, Phase.next, hc, hr],
    by simp [toggle, Phase.next, hr, hi'], by simp [toggle, Phase.next, hi', hc]⟩

/-- Each cycle changes the outer edge twice, starting in any phase. -/
theorem switchesPeriod (q : ℕ) (p : Phase) : switches (3*q) p = 2*q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [show 3 * (q+1) = 3*q+3 by omega]
    change switches (3*q) p + toggle (phaseAt (3*q) p) +
      toggle (phaseAt (3*q) p).next + toggle (phaseAt (3*q) p).next.next = _
    rw [ih, phasePeriod]
    cases p <;> simp only [Phase.next, phaseToggles.1, phaseToggles.2.1, phaseToggles.2.2] <;>
      omega

/-- The remaining one or two steps distinguish the two initial phases. -/
theorem switchCounts (q : ℕ) :
    switches (3*q+1) .compressed = 2*q+1 ∧
    switches (3*q+2) .compressed = 2*q+1 ∧
    switches (3*q+1) .expandedRest = 2*q ∧
    switches (3*q+2) .expandedRest = 2*q+1 := by
  simp only [switches, phaseAt, switchesPeriod, phasePeriod, Phase.next,
    phaseToggles.1, phaseToggles.2.1, phaseToggles.2.2]
  simp

/-- The scalar sum with equally weighted particles and arbitrary slot overlap. -/
theorem scalarFormula {f df : ℚ → ℚ} (hn : Nodes f df)
    (K I q r : ℕ) (hK : 0 < K) (hr : r = 1 ∨ r = 2) :
    ((2*(K : ℚ)) * slotChange f .compressed (phaseAt (3*q+r) .compressed) +
      (I : ℚ) * slotChange f .expandedRest (phaseAt (3*q+r) .expandedRest)) /
      (12*(K : ℚ)) =
      (41/336 : ℚ) * ((if r = 2 then (I : ℚ)/(K : ℚ) else 0)-2) := by
  have hk : (K : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  rcases hr with rfl | rfl <;>
    simp only [phaseAt, phasePeriod, Phase.next, slotChange, phaseDensity, phaseState,
      (compressedDensity hn).1, (compressedDensity hn).2,
      (expandedDensity hn).1, (expandedDensity hn).2] <;>
    norm_num [refDens] <;> field_simp [hk] <;> ring

end QuantumFluidAdvantage.WcsphDynamicNeighborObservable.Motif
