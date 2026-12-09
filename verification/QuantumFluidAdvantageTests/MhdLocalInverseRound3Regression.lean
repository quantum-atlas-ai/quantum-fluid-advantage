module

public import QuantumFluidAdvantage.MhdVectorQuantumPreconditioning.MhdLocalInverseRound3
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Strict consumers for the Round 3 certificates. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open QuantumFluidAdvantage.MhdVectorQuantumPreconditioning

-- With s = 3 and transverse current norm j = 2, this test is at the energy bound.
example : 2 * (3 : Int) * 6 ≤ 36 :=
  transverse_response 6 2 36 3 (by decide) (by decide) (by decide)

-- Retain the low row and charge the two higher modes for their total mass.
example : (4 : Int) * ([(4, 3), (8, 1)].map Prod.snd).sum ≤
    ([(4, 3), (8, 1)].map fun row => row.1 * row.2).sum :=
  high_spectral_mass [(4, 3), (8, 1)] 4 (by simp)

-- Given an inverse Rayleigh denominator, local budget and annihilated coarse term,
-- the largest possible lower spectral endpoint obeys the local budget.
example (q d k m budget : Int) (hd : 0 < d) (hb : 0 ≤ budget)
    (hlower : k * d ≤ q) (hcover : q ≤ budget) (hmass : 1 ≤ m * d) :
    k ≤ budget * m :=
  local_inverse_obstruction q d k m budget hd hb hlower hcover hmass

run_cmd do
  for target in #[
      ``transverse_response,
      ``high_spectral_mass,
      ``local_inverse_obstruction] do
    let axioms ← Lean.collectAxioms target
    for axiomName in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"
    Lean.logInfo m!"{target} depends on {axioms}"
