module

import QuantumFluidAdvantage.MixedPressureKernel
import Lean.Util.CollectAxioms

open Finset QuantumFluidAdvantage.MixedPressureKernel

-- A direct sum of two-packet receivers has a factor-two sampling envelope.
example (r n : ℕ) (cols : Fin r → Finset (Word n)) (K : Fin r → Word n → ℝ)
    (locality : ∀ i, (cols i).card≤2) (b : ℝ)
    (physical : ∀ y (f : Fin r → ℝ), (∀ i, |f i|=1) →
      (∑ i, f i*(∑ j∈cols i,K i j*character n y j))≤b) :
    (∑ i, ∑ j∈cols i, |K i j|)≤2*b := by
  simpa using sparse_envelope n id Function.injective_id univ cols K 2
    (fun i _ => locality i) b physical

run_cmd
  for decl in [``mask_orthogonality, ``row_extract, ``sparse_envelope] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
