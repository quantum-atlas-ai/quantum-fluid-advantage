import QuantumFluidAdvantage

/-!
# Compile-time axiom audit for every theorem in the library

A theorem is accepted only when its transitive axiom dependencies are contained
in the standard whitelist. The audit fails the build otherwise.
-/

run_cmd
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let prefixes : List Lean.Name :=
    [`QuantumFluidAdvantage, `NSHamLiftCentralLeibniz]
  let mut audited : Nat := 0
  for (name, info) in env.constants.toList do
    if prefixes.any (·.isPrefixOf name) then
      if let .thmInfo _ := info then
        audited := audited + 1
        for ax in (← Lean.collectAxioms name) do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {name}."
  Lean.logInfo m!"Axiom audit passed for {audited} theorems."
