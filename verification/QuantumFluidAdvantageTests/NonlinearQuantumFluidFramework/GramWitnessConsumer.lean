import QuantumFluidAdvantage.NonlinearQuantumFluidFramework.GramWitness

/-!

# Scoped consumer for the finite Gram witness

This consumer fixes the exact finite interface exported by `GramWitness`: the
four normalization entries, the source overlap, and the evolved target overlap.
It also instantiates the environment-preservation contradiction without adding
any channel model.

The file deliberately does not claim a CPTP theorem, a Stinespring/Kraus
dilation, trace-distance monotonicity, or a tensor-power construction.
-/

set_option autoImplicit false

namespace QuantumFluidAdvantageTests.NonlinearQuantumFluidFramework

open QuantumFluidAdvantage.NonlinearQuantumFluidFramework

/-- The finite Gram interface consumed by later bridges. -/
theorem gram_witness_interface :
    gram witnessA witnessA = 1 ∧
    gram witnessB witnessB = 1 ∧
    gram witnessA' witnessA' = 1 ∧
    gram witnessB' witnessB' = 1 ∧
    gram witnessA witnessB = 24 / 25 ∧
    gram witnessA' witnessB' = 0 :=
  ⟨gram_self_witnessA, gram_self_witnessB, gram_self_witnessA',
    gram_self_witnessB', gram_witnessA_witnessB,
    gram_witnessA'_witnessB'⟩

/-- The environment-preservation contradiction is consumable as stated. -/
theorem no_gram_embedding_consumer
    {E : Type*} (F : (Fin 2 → ℂ) → E) (environmentGram : E → E → ℂ)
    (hpres : ∀ x y, environmentGram (F x) (F y) = gram x y)
    (targetA targetB : E) (ha : F witnessA = targetA)
    (hb : F witnessB = targetB)
    (horthogonal : environmentGram targetA targetB = 0) : False :=
  no_gram_embedding F environmentGram hpres targetA targetB ha hb horthogonal

end QuantumFluidAdvantageTests.NonlinearQuantumFluidFramework
