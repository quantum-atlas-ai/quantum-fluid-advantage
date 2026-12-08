module

import QuantumFluidAdvantage.BinnedSpectrumQueries
import Lean.Util.CollectAxioms

open Finset QuantumFluidAdvantage.BinnedSpectrumQueries

-- A concrete p=17 ridge, three distinct path points and an intermediate bin.
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
example (xs : List (ZMod 17 × ZMod 17)) (hx : xs.Nodup) (len : xs.length=3)
    (L : Finset (Direction 17)) (cap : L.card≤4) : (L ∪ badPath xs).card≤7 := by
  have h := transcript_bound xs hx L 2 cap
  rw [len] at h
  exact h

run_cmd
  for decl in [``unique_collision, ``new_directions, ``transcript_bound] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
