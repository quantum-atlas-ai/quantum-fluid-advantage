import QuantumFluidAdvantage
import DraftFlow.Acoustic
import DraftFlow.Amplification
import DraftFlow.CappedReadout
import DraftFlow.CarlemanJoint
import DraftFlow.DelayedCorrelation
import DraftFlow.EndToEnd
import DraftFlow.Faces
import DraftFlow.Impulse
import DraftFlow.KnownLag
import DraftFlow.Lattice
import DraftFlow.Laws
import DraftFlow.MixedBorn
import DraftFlow.Modes
import DraftFlow.NinePopulationShear
import DraftFlow.Period
import DraftFlow.PhaseWindow
import DraftFlow.PhysicalSpacing
import DraftFlow.PressureEnvelope
import DraftFlow.PressureWindow
import DraftFlow.Reduction
import DraftFlow.Scalar
import DraftFlow.Scaling
import DraftFlow.Shear
import DraftFlow.SpectralTV
import DraftFlow.Spectrum
import DraftFlow.Stream
import DraftFlow.SumFrequency
import DraftFlow.Tiles
import DraftFlow.Transport
import DraftFlow.Vortex
import DraftFlow.VortexCertificate
import DraftFlow.VortexReadout
import DraftFlow.WallMinimax
import DraftFlow.WallReadout
import Lean.Util.CollectAxioms

/-!
# Compile-time axiom audit for every theorem in the library

A theorem is accepted only when its transitive axiom dependencies are contained
in the standard whitelist. The audit fails the build otherwise.
-/

run_cmd
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let prefixes : List Lean.Name :=
    [`QuantumFluidAdvantage, `DraftFlow, `NSHamLiftCentralLeibniz,
     `QuantumAlgorithm.QLSCMResidualConvergence,
     `QuantumAlgorithmOpenQuestion, `PaidBoundCompression, `D2Q9, `Geometry]
  let mut audited : Nat := 0
  for (name, info) in env.constants.toList do
    if prefixes.any (·.isPrefixOf name) then
      if let .thmInfo _ := info then
        audited := audited + 1
        for ax in (← Lean.collectAxioms name) do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {name}."
  Lean.logInfo m!"Axiom audit passed for {audited} theorems."
