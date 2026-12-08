module

import QuantumFluidAdvantage.DelayedLatticeMemory.Separation

/-! Strict consumers for the delayed D1Q2 readout and its finite memory comparison. -/

open QuantumFluidAdvantage.DelayedLatticeMemory
open Finset

-- A genuine delayed observable on a grid where the theorem forces at least eight
-- classical bits. The physical coin switches channels with probability 1/(100N).
example {R M : Type} [Fintype R] [Fintype M]
    (P : Protocol 4096 R M) (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hw₁ : ∑ r, w r = 1)
    (hs : ∀ x t, WithinTV (protocolLaw P w x t)
      (law (evolve (1/(100*4096)) (initial x.1 x.2) t.val)) (1/32)) :
    256 ≤ Fintype.card M := by
  exact message_card_lower 8 (by decide) (by decide) P w hw hw₁ hs

-- Same law, with its dissipated mass, is the target for a concrete classical protocol.
example : Accurate (sketchProtocol (N := 64) 8 (by decide) (by decide))
    (fun _ => 1/(64:ℝ)) :=
  sketch_accurate 8 (by decide) (by decide)

-- The phase-source upper bound has no premise about any classical protocol.
example (a b : ZMod 4096 → Bool) (t : Fin 2048) :
    WithinTV (law (shift (loaded a b) t.val))
      (law (evolve (1/(100*4096)) (initial a b) t.val)) (1/32) :=
  quantum_accurate a b t

-- Direction is included in the quantum memory tally.
example : Fintype.card (ZMod 4096 × Bool) = 2^13 :=
  phase_qubits 12 (by decide)

#print axioms QuantumFluidAdvantage.DelayedLatticeMemory.delayed_memory_separation
#print axioms QuantumFluidAdvantage.DelayedLatticeMemory.sketch_accurate
