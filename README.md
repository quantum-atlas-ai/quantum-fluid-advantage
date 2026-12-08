# QuantumFluidAdvantage

[![CI](https://github.com/quantum-atlas-ai/quantum-fluid-advantage/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/quantum-atlas-ai/quantum-fluid-advantage/actions/workflows/ci.yml?query=branch%3Amain)
[![Lean](https://img.shields.io/badge/lean-v4.35.0-17665b)](./lean-toolchain)
[![Mathlib](https://img.shields.io/badge/mathlib-v4.35.0-17665b)](https://github.com/leanprover-community/mathlib4/tree/v4.35.0)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](./LICENSE)

[English](README.en.md)

量子流体优势研究线的 Lean 4 形式化：流体物理观测量的查询复杂度界、延时格子 Boltzmann 矩读出的量子–经典存储分离，以及 Navier–Stokes 同伦 lift 的离散审计证书。本仓放 Lean 代码和一份简要的[形式化笔记](docs/formalization.md)；研究记录、证明草稿与论文另行维护。

## 内容

| 主题 | 模块 | 已形式化的结果 |
| --- | --- | --- |
| 有限传播下可压缩 Euler 流体平均量的查询界 | `QuantumFluidAdvantage.EulerConeQueries` | 有限依赖域接收器的风险、局部偏差、锥内查询数与尾项界 |
| 二维 Euler 混频压力的查询复杂度 | `QuantumFluidAdvantage.MixedPressureKernel` | 稀疏物理混频压力核的掩码正交性、行抽取与经典采样包络 |
| 黏性 Navier–Stokes 流跨频谱分辨率的查询复杂度 | `QuantumFluidAdvantage.BinnedSpectrumQueries` | 中间分辨率频箱的方向表上界 |
| 延时格子 Boltzmann 矩测量的单遍存储 | `QuantumFluidAdvantage.DelayedLatticeMemory` | 周期 D1Q2 延后奇偶测量的动力学、相位制备与平方根经典草图，以及量子–经典存储分离 |
| 量子兼容 Navier–Stokes lift 的收缩认证 | `QuantumFluidAdvantage.NSHamLiftContractionCost.CentralLeibnizDefect` | 四点中心差分 Leibniz 缺陷的精确有理见证 |

各模块已核验的结论见[形式化笔记](docs/formalization.md)。

## 构建

安装 [Elan](https://github.com/leanprover/elan)，在仓库根目录执行：

```sh
lake exe cache get
lake build
```

`lake exe cache get` 按 `lake-manifest.json` 锁定的提交取回 Mathlib 的预编译产物。

`lake build` 编译库 `QuantumFluidAdvantage` 和 `verification/` 下的严格消费者。两个目标都以 `warningAsError = true` 编译。`AxiomAudit` 在编译期检查库内每条定理的公理依赖，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。

## 依赖

只依赖 [Mathlib](https://github.com/leanprover-community/mathlib4)，版本与提交由 `lake-manifest.json` 锁定；Lean 为 `v4.35.0`。

## 许可与来源

[Apache-2.0](./LICENSE)。代码来源见 [NOTICE](./NOTICE)。
