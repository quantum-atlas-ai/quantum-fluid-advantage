# QuantumFluidAdvantage

[![CI](https://github.com/quantum-atlas-ai/quantum-fluid-advantage/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/quantum-atlas-ai/quantum-fluid-advantage/actions/workflows/ci.yml?query=branch%3Amain)
[![Lean](https://img.shields.io/badge/lean-v4.35.0-17665b)](./lean-toolchain)
[![Mathlib](https://img.shields.io/badge/mathlib-v4.35.0-17665b)](https://github.com/leanprover-community/mathlib4/tree/v4.35.0)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](./LICENSE)

[中文](README.md)

Lean 4 formalizations for the quantum fluid advantage research line: query-complexity bounds for physical observables of fluids, a quantum–classical memory separation for a delayed lattice Boltzmann moment readout, and an exact discrete audit certificate for a Navier–Stokes homotopy lift. This repository holds the Lean code and a short [formalization note](docs/formalization.md) (in Chinese); research records, proof drafts and manuscripts are kept elsewhere.

## Contents

| Topic | Module | Formalized results |
| --- | --- | --- |
| Query bounds for volume averages under finite propagation in compressible Euler flow | `QuantumFluidAdvantage.EulerConeQueries` | Risk, local bias, in-cone query count and tail bounds for finite-domain-of-dependence receivers |
| Query complexity of mixed-frequency pressure in two-dimensional Euler flow | `QuantumFluidAdvantage.MixedPressureKernel` | Mask orthogonality, row extraction and the classical sampling envelope for sparse physical mixed-pressure kernels |
| Query complexity across spectral resolutions in viscous Navier–Stokes flow | `QuantumFluidAdvantage.BinnedSpectrumQueries` | A direction-list bound for intermediate-resolution bins |
| One-pass memory for a delayed-time lattice Boltzmann moment measurement | `QuantumFluidAdvantage.DelayedLatticeMemory` | Periodic D1Q2 dynamics of the delayed parity measurement, phase preparation, the square-root classical sketch, and the memory separation |
| Certified contraction for quantum-compatible Navier–Stokes lifts | `QuantumFluidAdvantage.NSHamLiftContractionCost.CentralLeibnizDefect` | An exact rational witness of the four-point central-difference Leibniz defect |

The [formalization note](docs/formalization.md) describes what each module verifies.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from the repository root:

```sh
lake exe cache get
lake build
```

`lake exe cache get` fetches the prebuilt Mathlib outputs for the revision locked in `lake-manifest.json`.

`lake build` compiles the library `QuantumFluidAdvantage` and the strict consumers under `verification/`. Both targets compile with `warningAsError = true`. `AxiomAudit` checks at compile time that every theorem in the library depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Dependencies

[Mathlib](https://github.com/leanprover-community/mathlib4) only, with the revision locked in `lake-manifest.json`. The toolchain is Lean `v4.35.0`.

## License and provenance

[Apache-2.0](./LICENSE). See [NOTICE](./NOTICE) for the origin of the sources.
