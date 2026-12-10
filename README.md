# QuantumFluidAdvantage

[![CI](https://github.com/quantum-atlas-ai/quantum-fluid-advantage/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/quantum-atlas-ai/quantum-fluid-advantage/actions/workflows/ci.yml?query=branch%3Amain)
[![Lean](https://img.shields.io/badge/lean-v4.35.0-17665b)](./lean-toolchain)
[![Qatlib](https://img.shields.io/badge/qatlib-724710d0e-17665b)](https://github.com/quantum-atlas-ai/qatlib/commit/724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](./LICENSE)

[English](README.en.md)

量子流体优势研究线的 Lean 4 形式化：流体物理观测量的查询复杂度界、延时格子 Boltzmann 矩读出的量子–经典存储分离，以及一组格子流体读出问题到求阶问题的端到端归约。本仓放 Lean 代码和一份简要的[形式化笔记](docs/formalization.md)；研究记录、证明草稿与论文另行维护。

## 内容

### 库 `QuantumFluidAdvantage`

面向模型的界。绝大多数模块只依赖 Mathlib；`ClebschComputableGauge`、`NonlinearQuantumFluidFramework/ChannelObstruction` 和 `QLSCMResidualConvergence/SplittingCounterexamplesAndConvergence` 另外引入公开 Qatlib。

| 主题 | 模块 | 已形式化的结果 |
| --- | --- | --- |
| 有限传播下可压缩 Euler 流体平均量的查询界 | `QuantumFluidAdvantage.EulerConeQueries` | 有限依赖域接收器的风险、局部偏差、锥内查询数与尾项界 |
| 二维 Euler 混频压力的查询复杂度 | `QuantumFluidAdvantage.MixedPressureKernel` | 稀疏物理混频压力核的掩码正交性、行抽取与经典采样包络 |
| 黏性 Navier–Stokes 流跨频谱分辨率的查询复杂度 | `QuantumFluidAdvantage.BinnedSpectrumQueries` | 中间分辨率频箱的方向表上界 |
| 延时格子 Boltzmann 矩测量的单遍存储 | `QuantumFluidAdvantage.DelayedLatticeMemory` | 周期 D1Q2 延后奇偶测量的动力学、相位制备与平方根经典草图，以及量子–经典存储分离 |
| 量子兼容 Navier–Stokes lift 的收缩认证 | `QuantumFluidAdvantage.NSHamLiftContractionCost.CentralLeibnizDefect` | 四点中心差分 Leibniz 缺陷的精确有理见证 |
| 非线性流体框架的单拷贝信道阻碍 | `QuantumFluidAdvantage.NonlinearQuantumFluidFramework` | 有限 Gram 见证接到迹距离收缩：公开 `QuantumChannel` 接口中没有任何信道能把两个固定输入纯态映到指定目标 |
| 可计算 Clebsch 规范 | `QuantumFluidAdvantage.ClebschComputableGauge` | 谱相位与有界压缩调用的控制、取向与计数 |
| 结构化 Clebsch 制备 | `QuantumFluidAdvantage.StructuredClebschPreparation` | 原 Clebsch 核轴的正则法向坐标源 `E(z)=(1-exp(-z))/z` 的连续延拓与极坐标散度表达式 |
| WCSPH 动态邻居观测量 | `QuantumFluidAdvantage.WcsphDynamicNeighborObservable` | 有限层耦合的尖锐方差、Motif 与 Round3 证书 |
| QLBM Carleman 守恒边界 | `QuantumFluidAdvantage.QLBMCarlemanConservationBoundary` | 双列 D2Q9 信道与局部 BGK 碰撞的几何、张量与见证 |
| 熵格子 Boltzmann | `QuantumFluidAdvantage.EntropicLBM` | 精确公分母坐标下的流密度带界与 Round3 证书 |
| MHD 向量预条件 | `QuantumFluidAdvantage.MhdVectorQuantumPreconditioning` | 局部逆与非谐读出的 Round3 算术证书 |
| 壁面通量量子权重构造 | `QuantumFluidAdvantage.WallFluxQuantumWeightConstruction` | 可逆 XOR 读入后测量缓存的均匀认证、相干与弱形式证书 |
| QLSCM 残差界与收敛代价 | `QuantumFluidAdvantage.QLSCMResidualConvergence` | 四元数代数与 Hopf 自旋映射、正交 Pythagorean 分解，球面平移的弦长恒等式、自旋协方差强制性与 Nyquist 零模分类，可验的有理后验界，以及分裂 QLSCM 算法的五种失效模式与修正后未分裂求解器的结论 |

### 库 `DraftFlow`

从流体可观测量到求阶问题的端到端归约。库内只有 `MixedBorn` 和 `PhaseWindow` 两个模块引入 Qatlib，其余只依赖 Mathlib。

| 主题 | 模块 |
| --- | --- |
| 三步 D2Q9 的涡旋间距 | `Lattice`、`Tiles`、`Vortex`、`VortexCertificate`、`PhysicalSpacing`、`Period`、`VortexReadout`、`MixedBorn`、`Amplification`、`CappedReadout`、`KnownLag`、`EndToEnd` |
| 可压缩 Euler 剪切输运 | `Transport`、`Reduction` |
| 双族混频压力 | `Acoustic`、`PressureWindow`、`SumFrequency`、`PressureEnvelope` |
| Navier–Stokes 频箱 | `Spectrum`、`Laws`、`PhaseWindow`、`SpectralTV` |
| 单遍延时读出与串行链路 | `Stream`、`DelayedCorrelation` |
| 双壁剪切冲量 | `Shear`、`Modes`、`Faces`、`Impulse`、`WallReadout`、`NinePopulationShear` |
| Carleman 重标的成本下界 | `Scaling`、`CarlemanJoint` |
| 壁面告警的极小极大界 | `WallMinimax` |
| 各组共用的模幂命中计数与倒数舍入解码 | `Scalar` |

各模块已核验的结论、尚未形式化的部分和外部引用见[形式化笔记](docs/formalization.md)。

## 构建

安装 [Elan](https://github.com/leanprover/elan)，在仓库根目录执行：

```sh
lake exe get_cache
lake build
```

`lake exe get_cache` 来自 Qatlib，按 `lake-manifest.json` 锁定的提交取回 Mathlib、Physlib 和 Qatlib 的预编译产物。

`lake build` 编译库 `QuantumFluidAdvantage`、库 `DraftFlow` 和 `verification/` 下的严格消费者。三个目标都以 `warningAsError = true` 编译。`AxiomAudit` 在编译期检查库内每条定理的公理依赖，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。

## 远程验证（可选）

小型完整模块闭包可使用 [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) 做远程构建与独立公理审计。按[共享指南](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/verification.md#remote-verifier)比较本仓 Qatlib `rev` 与服务 `/healthz` 的实际 revision，只有一致才提交。只有 `passed` 且诊断含 `AXIOM_AUDIT_OK` 才算通过；远程结果不替代上述全量构建与本仓 CI。

## 依赖

- [Qatlib](https://github.com/quantum-atlas-ai/qatlib)。提交由 `lake-manifest.json` 锁定；升级时改 `lakefile.toml` 的 `rev`，依次运行 `lake update Qatlib` 和 `lake exe get_cache`。
- Mathlib 与 Lean `v4.35.0` 随 Qatlib 的锁定传递进来。

## 许可与来源

[Apache-2.0](./LICENSE)。代码来源见 [NOTICE](./NOTICE)。
