module

import QuantumFluidAdvantage.EulerConeQueries
import Lean.Util.CollectAxioms

open Finset QuantumFluidAdvantage.EulerConeQueries

-- Fixed receiver cone, including two boundary words for each sampled site.
example (s : Finset ℕ) (cone : ℕ → Finset ℕ) (h : ∀ i∈s,(cone i).card≤11) :
    (s.biUnion cone).card≤s.card*11 :=
  cone_queries s cone 9 2 h

example (n : ℕ) (f : Fin (n+1) → ℝ) (h : ∑ i,f i=0) :
    risk n f 48 0=48*avg n (fun i => (f i)^2) := by
  simpa using risk_eq n f h 48 0

run_cmd
  for decl in [``risk_eq, ``local_bias, ``tails, ``cone_queries] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
