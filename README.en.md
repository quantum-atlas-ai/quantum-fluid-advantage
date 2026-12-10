# QuantumFluidAdvantage

[![CI](https://github.com/quantum-atlas-ai/quantum-fluid-advantage/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/quantum-atlas-ai/quantum-fluid-advantage/actions/workflows/ci.yml?query=branch%3Amain)
[![Lean](https://img.shields.io/badge/lean-v4.35.0-17665b)](./lean-toolchain)
[![Qatlib](https://img.shields.io/badge/qatlib-724710d0e-17665b)](https://github.com/quantum-atlas-ai/qatlib/commit/724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](./LICENSE)

[中文](README.md)

Lean 4 formalizations for the quantum fluid advantage research line: query-complexity bounds for physical observables of fluids, a quantum–classical memory separation for a delayed lattice Boltzmann moment readout, and end-to-end reductions from a family of lattice-fluid readout problems to order finding. This repository holds the Lean code and a short [formalization note](docs/formalization.md) (in Chinese); research records, proof drafts and manuscripts are kept elsewhere.

## Contents

### Library `QuantumFluidAdvantage`

Model-facing bounds. Most modules depend on Mathlib only; `ClebschComputableGauge`, `NonlinearQuantumFluidFramework/ChannelObstruction` and `QLSCMResidualConvergence/SplittingCounterexamplesAndConvergence` also import the public Qatlib.

| Topic | Module | Formalized results |
| --- | --- | --- |
| Query bounds for volume averages under finite propagation in compressible Euler flow | `QuantumFluidAdvantage.EulerConeQueries` | Risk, local bias, in-cone query count and tail bounds for finite-domain-of-dependence receivers |
| Query complexity of mixed-frequency pressure in two-dimensional Euler flow | `QuantumFluidAdvantage.MixedPressureKernel` | Mask orthogonality, row extraction and the classical sampling envelope for sparse physical mixed-pressure kernels |
| Query complexity across spectral resolutions in viscous Navier–Stokes flow | `QuantumFluidAdvantage.BinnedSpectrumQueries` | A direction-list bound for intermediate-resolution bins |
| One-pass memory for a delayed-time lattice Boltzmann moment measurement | `QuantumFluidAdvantage.DelayedLatticeMemory` | Periodic D1Q2 dynamics of the delayed parity measurement, phase preparation, the square-root classical sketch, and the memory separation |
| Certified contraction for quantum-compatible Navier–Stokes lifts | `QuantumFluidAdvantage.NSHamLiftContractionCost.CentralLeibnizDefect` | An exact rational witness of the four-point central-difference Leibniz defect |
| NonlinearQuantumFluidFramework | `QuantumFluidAdvantage.NonlinearQuantumFluidFramework` | Finite Gram witnesses connected to trace-distance contraction: no channel of the public `QuantumChannel` interface maps the two fixed input pure states to the requested target |
| ClebschComputableGauge | `QuantumFluidAdvantage.ClebschComputableGauge` | Spectral phase and the control, orientation and counting of paid bound-compression calls |
| StructuredClebschPreparation | `QuantumFluidAdvantage.StructuredClebschPreparation` | Continuous extension of the regular normal-coordinate source `E(z)=(1-exp(-z))/z` at the original Clebsch core axis and its polar divergence expression |
| WcsphDynamicNeighborObservable | `QuantumFluidAdvantage.WcsphDynamicNeighborObservable` | Sharp variance of the finite layer coupling, motif and round-3 certificates |
| QLBMCarlemanConservationBoundary | `QuantumFluidAdvantage.QLBMCarlemanConservationBoundary` | Geometry, tensors and witnesses of the two-column D2Q9 channel and its local BGK collision |
| EntropicLBM | `QuantumFluidAdvantage.EntropicLBM` | Streamed density-band bounds in exact common-denominator coordinates and round-3 certificates |
| MhdVectorQuantumPreconditioning | `QuantumFluidAdvantage.MhdVectorQuantumPreconditioning` | Round-3 arithmetic certificates for the local inverse and the nonharmonic readout |
| WallFluxQuantumWeightConstruction | `QuantumFluidAdvantage.WallFluxQuantumWeightConstruction` | Uniform certification after a reversible XOR read and cache measurement, with coherent and weak forms |
| Residual bounds and convergence costs for QLSCM | `QuantumFluidAdvantage.QLSCMResidualConvergence` | Quaternion algebra and the Hopf spin map, the orthogonal Pythagorean decomposition, the sphere-translation chord identity, spin-covariance coercivity and the Nyquist zero-mode classification, verifiable rational a posteriori bounds, and five failure modes of the split QLSCM algorithm with the corrected unsplit solver |

### Library `DraftFlow`

End-to-end reductions from fluid observables to order finding. Only `MixedBorn` and `PhaseWindow` import Qatlib; every other module depends on Mathlib alone.

| Topic | Modules |
| --- | --- |
| Vortex spacing after three steps of D2Q9 | `Lattice`, `Tiles`, `Vortex`, `VortexCertificate`, `PhysicalSpacing`, `Period`, `VortexReadout`, `MixedBorn`, `Amplification`, `CappedReadout`, `KnownLag`, `EndToEnd` |
| Transport of a compressible Euler shear | `Transport`, `Reduction` |
| Mixed-frequency pressure from two families | `Acoustic`, `PressureWindow`, `SumFrequency`, `PressureEnvelope` |
| Navier–Stokes frequency bins | `Spectrum`, `Laws`, `PhaseWindow`, `SpectralTV` |
| One-pass delayed readout over a serial link | `Stream`, `DelayedCorrelation` |
| Impulse from two bounding walls under shear | `Shear`, `Modes`, `Faces`, `Impulse`, `WallReadout`, `NinePopulationShear` |
| Cost lower bound for Carleman rescaling | `Scaling`, `CarlemanJoint` |
| Minimax bound for wall alarms | `WallMinimax` |
| Shared order-finding readout: modular-exponent hit counts and reciprocal rounding | `Scalar` |

The [formalization note](docs/formalization.md) lists what each module verifies, what is not formalized, and external references.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from the repository root:

```sh
lake exe get_cache
lake build
```

`lake exe get_cache` comes from Qatlib. It fetches the prebuilt outputs of Mathlib, Physlib and Qatlib for the revisions locked in `lake-manifest.json`.

`lake build` compiles the library `QuantumFluidAdvantage`, the library `DraftFlow` and the strict consumers under `verification/`. All three targets compile with `warningAsError = true`. `AxiomAudit` checks at compile time that every theorem in the libraries depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Optional remote verification

For a small, complete module closure, [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) can run a remote build and independent axiom audit. Follow the [shared guide](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/en/verification.md#remote-verifier) to compare this repository's Qatlib `rev` with the active revision in `/healthz`; submit only when they match. Only `passed` with an actual `AXIOM_AUDIT_OK` diagnostic counts as success. Remote verification does not replace the full build above or this repository's CI.

## Dependencies

- [Qatlib](https://github.com/quantum-atlas-ai/qatlib). The revision is locked in `lake-manifest.json`. To upgrade, change `rev` in `lakefile.toml`, then run `lake update Qatlib` followed by `lake exe get_cache`.
- Mathlib and Lean `v4.35.0` come in transitively through the Qatlib lock.

## License and provenance

[Apache-2.0](./LICENSE). See [NOTICE](./NOTICE) for the origin of the sources.
