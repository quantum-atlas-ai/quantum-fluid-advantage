module

public import QuantumFluidAdvantage.MhdVectorQuantumPreconditioning.MhdLocalInverseRound3
public import QuantumFluidAdvantage.MhdVectorQuantumPreconditioning.MhdNonharmonicReadout
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Axiom whitelist for the adopted QCFD finite certificates. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

run_cmd do
  for target in #[
    ``QuantumFluidAdvantage.MhdVectorQuantumPreconditioning.calibrated_bit_sum,
    ``QuantumFluidAdvantage.MhdVectorQuantumPreconditioning.transverse_response,
    ``QuantumFluidAdvantage.MhdVectorQuantumPreconditioning.local_inverse_obstruction] do
    let axioms ← Lean.collectAxioms target
    for axiomName in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"
    Lean.logInfo m!"{target} depends on {axioms}"
