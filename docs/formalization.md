# 形式化笔记

本页概述库 `QuantumFluidAdvantage` 已由 Lean 内核核验的结论，以及各结论所在的模块。证明正文见源码。解析推导、数值复核记录与论文另行维护，不在本仓。

全文的 Lean 定理只依赖三条标准公理：`propext`、`Classical.choice`、`Quot.sound`。`verification/QuantumFluidAdvantageTests/AxiomAudit.lean` 在编译期逐条检查库内每条定理的公理依赖，出现其他公理即构建失败。

## 已核验的结论

| 主题 | 模块 | 已核验的结论 |
| --- | --- | --- |
| 有限依赖域接收器的查询与偏差界 | `EulerConeQueries` | 可压缩 Euler 流在有限传播速度下，体积平均量的接收器只依赖一个有限锥：风险分解、局部偏差、锥内查询数与尾项界 |
| 稀疏物理混频压力核 | `MixedPressureKernel` | 掩码正交性、行抽取与经典采样包络 |
| 中间分辨率频箱的方向表界 | `BinnedSpectrumQueries` | 唯一碰撞的计数、新方向数与转录长度界 |
| 延时 D1Q2 矩读出的存储分离 | `DelayedLatticeMemory` | 见下文 |
| 中心差分 Leibniz 缺陷 | `NSHamLiftContractionCost.CentralLeibnizDefect` | 四点周期模板的乘积法则缺陷的精确有理见证，用于半离散 Navier–Stokes lift 的模型审计 |

## `DelayedLatticeMemory` 的四个模块

- `Dynamics`：周期 D1Q2 格子上的延后奇偶测量。振幅是两个正人口相对 1 的偏差，以初始对比度为单位，缺失质量是实际输出。给出演化值的界、特征线误差、Born 律的非负性与归一性，以及弹道律下的物理总变差界。总变差在全部事件上检验。
- `Encoders`：相位制备与平方根经典草图。流中每个基地址恰好对应一个字，字对保留寄存器对角作用。经典草图用共享随机原点的两行符号记录，原点均匀选取时给出站点律。
- `Counting`：固定经典消息的重复奇偶检验。每个解码表在每个时刻预测一条带标号的双部图边；不同时刻必须选到不同的边，即使端点选择依赖消息。计数在整个布尔立方体上进行。
- `Separation`：经典存储下界。公开随机种子选定确定的编码器与解码器，二者唯一的通信是一个落在 `M` 中的状态，两个映射不受限制，因此下界同样适用于以该状态空间为存储的顺序读取器。主定理 `delayed_memory_separation` 给出协议律与物理律在总变差意义上接近所需的 `M` 的规模。

严格消费者 `DelayedLatticeMemoryRegression` 实例化了一个具体的延时可观测量：在 `N = 4096`、物理硬币以 `1/(100N)` 的概率切换通道、容差 `1/32` 时，任何合格协议的状态空间至少有 256 个元素，即至少 8 个经典比特。

其余严格消费者直接调用各模块的主定理，以固定实例核对定理陈述可被外部使用：`EulerConeQueriesRegression`、`MixedPressureKernelRegression`、`BinnedSpectrumQueriesRegression` 和 `CentralLeibnizDefectConsumer`。
