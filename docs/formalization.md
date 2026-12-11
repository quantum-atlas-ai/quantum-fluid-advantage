# 形式化笔记

本页概述仓内两个库已由 Lean 内核核验的结论，以及各结论所在的模块。证明正文见源码。解析推导、数值复核记录与论文另行维护，不在本仓。

全文的 Lean 定理只依赖三条标准公理：`propext`、`Classical.choice`、`Quot.sound`。`verification/QuantumFluidAdvantageTests/AxiomAudit.lean` 在编译期逐条检查库内每条定理的公理依赖，出现其他公理即构建失败。

## 1. 库 `QuantumFluidAdvantage`：面向模型的界

| 主题 | 模块 | 已核验的结论 |
| --- | --- | --- |
| 有限依赖域接收器的查询与偏差界 | `EulerConeQueries` | 可压缩 Euler 流在有限传播速度下，体积平均量的接收器只依赖一个有限锥：风险分解、局部偏差、锥内查询数与尾项界 |
| 稀疏物理混频压力核 | `MixedPressureKernel` | 掩码正交性、行抽取与经典采样包络 |
| 中间分辨率频箱的方向表界 | `BinnedSpectrumQueries` | 唯一碰撞的计数、新方向数与转录长度界 |
| 延时 D1Q2 矩读出的存储分离 | `DelayedLatticeMemory` | 见下文 |
| 中心差分 Leibniz 缺陷 | `NSHamLiftContractionCost.CentralLeibnizDefect` | 四点周期模板的乘积法则缺陷的精确有理见证，用于半离散 Navier–Stokes lift 的模型审计 |

`DelayedLatticeMemory` 分四个模块。

- `Dynamics`：周期 D1Q2 格子上的延后奇偶测量。振幅是两个正人口相对 1 的偏差，以初始对比度为单位，缺失质量是实际输出。给出演化值的界、特征线误差、Born 律的非负性与归一性，以及弹道律下的物理总变差界。总变差在全部事件上检验。
- `Encoders`：相位制备与平方根经典草图。流中每个基地址恰好对应一个字，字对保留寄存器对角作用。经典草图用共享随机原点的两行符号记录，原点均匀选取时给出站点律。
- `Counting`：固定经典消息的重复奇偶检验。每个解码表在每个时刻预测一条带标号的双部图边；不同时刻必须选到不同的边，即使端点选择依赖消息。计数在整个布尔立方体上进行。
- `Separation`：经典存储下界。公开随机种子选定确定的编码器与解码器，二者唯一的通信是一个落在 `M` 中的状态，两个映射不受限制，因此下界同样适用于以该状态空间为存储的顺序读取器。主定理 `delayed_memory_separation` 给出协议律与物理律在总变差意义上接近所需的 `M` 的规模。

严格消费者 `DelayedLatticeMemoryRegression` 实例化了一个具体的延时可观测量：在 `N = 4096`、物理硬币以 `1/(100N)` 的概率切换通道、容差 `1/32` 时，任何合格协议的状态空间至少有 256 个元素，即至少 8 个经典比特。

## 2. 库 `DraftFlow`：格子流体读出问题的端到端归约

这些模块共用一个模式。给两方同样的二进制整数 `(m, a)`，其中 `m ≥ 3`、`a` 是模 `m` 的单位。一个格子流体模型或相关的有限维模型从由 `(m, a)` 算术生成的初值出发演化固定步数，读出一个物理可观测量，并允许有界的加性误差。Lean 证明：回答这个读出等价于求 `a` 模 `m` 的乘法阶 `r`，至多差一个固定的比例因子。[Shor 的求阶算法](https://arxiv.org/abs/quant-ph/9508027)在没有 QRAM 时也有量子多项式时间，所以每个这样的实例都继承一个条件性的量子–经典时间分离。条件是经典随机多项式时间算法不能对所有输入求乘法阶。下界针对最坏输入族；短程序、局部方程和可用的代数简化均向经典方公开。

### 2.1 三步 D2Q9 的涡旋间距

取位长 `n`、行数 `2ⁿ`，列数 `Q` 取不小于 `4m²` 的最小二次幂。把算术生成的符号编码成每个 `12×12` 单元内小涡的位置，运行三步完全松弛的非线性 D2Q9 多项式碰撞和迁移。观测量是终态密度扰动按列间距归一化的空间自相关，要求返回它首次超过 `3/4` 的正间距。

**定理。** 对每个输入，每个候选间距的相关值可有至多 `1/5` 的加性误差，而首个越阈值的格距仍是 `12r`。对任意有界误差经典求解器，把输出作整数除法除以 12 就得到同一成功率下界的求阶算法；反之，给定阶只需乘 12 即可精确作答。

| 证明环节 | 已核验的内容 | 模块 |
| --- | --- | --- |
| 局部物理校准 | 用公共分母 `D` 编码密度和两个动量，每个方向的碰撞后人口分母为 `72D²`，从九个上游点迁移、相加得到下一步。逐步核对三个单元快照和原碰撞多项式，证明能量、两模板内积、最大幅度界及幅度制备成功率大于 0.065 | `Vortex`、`VortexCertificate` |
| 任意网格拼接 | 前两个更新完成后以及初始时刻，两种模板的边缘动量和密度均为零。由局部九点更新推出任意单元图案下三步的全格演化与逐单元演化相等 | `Tiles` |
| 格点观测 | 从输入到实际终态像素的定义直接调用全格递推；144 像素的双线性内积给出 `β = 0.442373589156…`；首个回归与阶等价 | `Lattice`、`PhysicalSpacing` |
| 掩码与门限 | Walsh 正交性和有限环面接缝决定全部候选滞后的相关系数。固定绝对相关裕度在接缝误差与碰撞误差之后仍然足够，对每个候选滞后给出真值表 | `Period`、`VortexReadout` |
| 量子读出保证 | 从 Qatlib 的模幂与 Fourier 测量电路的边缘 Born 概率出发。对零频与该测量分布的混合，`0 ≤ β ≤ 0.45`，每个新样本的总变差误差至多 0.005，独立样本对恰好解出真阶的质量至少 0.038。32 对至少有一对成功的概率不低于 `1 − 0.962³² > 0.7105`。模幂核验后取最小通过者可排除真阶的非平凡倍数 | `MixedBorn`、`Amplification` |
| 截止制备 | 允许超时后输出任意固定分布。每次成功率至少 0.06、接受条件下总变差至多 0.004 时，每个频率至多制备 160 次，32 对独立读数恢复阶的成功率超过 `2/3` | `CappedReadout` |
| 经典解码 | 把倒数值舍入到最近整数；在 `|v − 1/r| < 1/(4m²)` 时舍入无歧义 | `Scalar` |
| 已知间距的验证 | 给定候选间距 `d`，从三步实际格点密度推出两次模幂的精确公式，分别检查 `a^d` 与 `a^(Q−d)` 模 `m` 是否等于 1 | `KnownLag` |
| 端到端归约 | 任意满足输出要求的经典求解器都可用于求阶 | `EndToEnd` |

### 2.2 可压缩 Euler 剪切输运

已核验输运剪切的导数等式、随动窗口内平滑脉冲的精确积分、全部窗口的算术计数，以及从有误差的二进制有理读数恢复阶。输运与读数在 `Transport`，二进制有理读数的归约在 `Reduction`，公共的命中计数与解码在 `Scalar`。

### 2.3 双族混频压力

四次有限幅度压力的奇偶组合精确为 `−Dxy/4`，平顶薄管平均恢复阶（`Acoustic`）。异频情形的三余弦整周期投影精确为 `1/2`（`PressureWindow`）。在给定特征线幅值误差界下，归一化和频系数距 `−1/4` 至多 `156/4096`（`SumFrequency`）。两步 Cauchy–Schwarz 给出矩包络：权重非负且四阶矩不超过二阶矩平方的 3 倍时，二阶矩不超过一阶矩平方的 3 倍（`first_moment_bound`）；每行至多 `D` 个系数、各行系数的平方和等于该行的二阶矩、每个采样点上各行的绝对值之和不超过 `b` 时，系数绝对值的总和不超过 `√(3D)·b`（`sharp_sparse_envelope`）。两式在 `PressureEnvelope`。

### 2.4 Navier–Stokes 频箱

Walsh 掩码平均与 Farey 分数分离（`Spectrum`）；实际 Fourier 功率的平方展开、有限概率分布的总变差与重加权（`Laws`）；实际相位测量的 32 箱尾界与滤波系数下界 0.958（`PhaseWindow`）。该结论要求随输入增长的频箱分辨率。以比例 `s` 把 fallback 律混入目标律后，与目标律的总变差恰为 `s` 乘以 fallback 律与目标律的总变差（`fallback_tv_exact`）。只报告探测器的输出标签时，总变差不超过原来的总变差（`pushLaw_tv`）。归一化后两个律的总变差不超过未归一化的 `L1` 误差除以归一化前第一个律的总质量（`normalization_tv`）。三式在 `SpectralTV`。

### 2.5 单遍延时读出与串行链路

`Stream` 直接引入第 1 节的 `DelayedLatticeMemory.Separation`。二叉前缀装载在计算基上正确，门数至多 `9·2^d − 8`。按每比特或每量子比特服务时间 `τ = N` 计的单向链路有无界增长的成本比（`Stream`）。另证双臂平均乘积的碰撞误差至多 `4tq`（`DelayedCorrelation`）。原单遍模型的无条件优势是内存；链路定理另计串行传输，证明中为其余量子本地操作预留 `N` 个门。

### 2.6 双壁剪切冲量

在半格反弹的有限行递推上，两壁累计冲量等于总动量损失，对全部步数成立（`Shear`、`Faces`、`Impulse`）。对全部步数有 `|I(t) − F(t)/r| ≤ 20A`。当 `t = H²`、`H ≥ 65536m²` 时，固定绝对误差 `A/100` 的实际读数可解阶；另得到固定容差 `21A` 的双向版本（`WallReadout`）。已知阶时，单模公式 `F = A[1 − λ^(H²)]/sin(π/(2H))` 给出解。半格正弦模与三点模板的特征值在 `Modes`。`NinePopulationShear` 对壁面附近的一个横向行取矩。平衡行的质量为 `w`、动量为 `w·u`；迁移后的行在无来源处取反弹后的平衡行，其动量为 `w` 乘以 ghost 速度（`streamed_row`）。对全部九个迁移后人口，总质量为 1、左右两列质量相等、动量为 `(g↓ + 4u + g↑)/6`（`nine_population_step`）；单壁反弹传递的动量为 `u/3`（`bounce_transfer`）。半格正弦在中点不小于 `1/2`，所以带已知增益 `gain` 的读数在原误差不超过 `δ` 时，换算后的误差不超过 `2δ·|gain|`（`midpoint_sine`、`rounded_mode_word`）。

### 2.7 Carleman 重标的成本下界

对正归一化参数 `b`、`s`，所需成本平方下界 `max(1, bs)²[1 + (R/s)²]` 在 `s = 1/b` 处为 `1 + (bR)²`。在 `R_k² = kR²` 的重复砖条件下，成本至少按 `√k` 增长（`Scaling`）。`CarlemanJoint` 在同一组参数下给出重复砖的联合成功率。质量定义为平方和，张量积的质量是原质量的平方，`k` 份重复的质量是 `k` 倍（`tensor_mass`、`repeat_mass`）；联合成功率等于条件成功率与输入质量占比之积（`joint_from_conditional`）。在耦合 `s·b ≤ α`、`t ≥ 1` 下，`k` 份重复砖的平方逆联合幅至少为 `k(bG)²/U`（`inverse_joint_repeat_lower`）；在 `s = 1` 时至多为 `k·α^(2t)·(G + G²)/U`（`inverse_joint_repeat_upper`）。

### 2.8 壁面告警的极小极大界

`WallMinimax` 把壁面编码成一张公开的支撑映射：每个地址至多属于一条条带，地址上的字在静止与驱动两种状态下各取一个值（`WallWords`）。若量化在一条条带的每个地址上都抹掉了变化，这条条带的读出与静止壁完全相同（`erased_strip_reads_as_rest`）。对响应超过 `2ε` 的条带，只要有一个驱动字不等于静止字的见证地址，在该地址读一个字就能判定候选标记是否为这条条带（`mark_word_test`）；响应超过 `2ε` 时，误差不超过 `ε` 的估计必然超过 `ε`（`detectable_estimate_alarms`）。

下界针对每次运行至多检查 `q` 个站点的算法，并要求漏检的条带给出与静止记录相同的判决。若每条被标记条带的告警概率至少为 `s`，静止时不告警的概率也至少为 `s`，则 `(2N − q)·s ≤ N`，其中 `N` 是站点数（`minimax_upper`）；因此成功率 `2/3` 要求 `N ≤ 2q`（`half_budget`）。没有响应超过阈值时输出 `ε` 满足容差（`common_estimate`）。与条带无关的同一输出不能以 `2/3` 的概率同时落在相距超过 `2ε` 的两个响应的 `ε` 邻域内（`indistinguishable_responses`）。均匀的 `q` 元子集以 `h = q/N` 命中每个活动站点；取 `b = (1 − h)/(2 − h)` 时，`1 − b` 与 `h + (1 − h)·b` 都等于 `1/(2 − h)`（`balanced_decision`）。四站点时 `4/(2·4 − 1) = 4/7`、`4/(2·4 − 2) = 2/3`；`b = 1/5` 时两类成功率都是 `4/5`，而任意 `b` 下两者的最小值不超过 `4/5`（`four_site_balance`）。

## 3. 不在 Lean 内的结论

以下结论只有解析推导或数值交叉验证，读者不应把它们当作已核验定理。

- 三步 D2Q9 标量输出的逻辑门成本。按位长计费，学校式算术给出固定成功概率下的 `Õ(n³)` 逻辑工作量。这是对门生成程序的源码计数推导，依据是 XOR、AND、二选一与常数加法的逐项门数上界。
- 谱分布与量子读出混合分布相等的 Fourier 推导，以及两种电路和全场数值对照。这条分布恒等式尚未接到 Qatlib 电路定理。
- 全输入的软件实现等价、旋转综合和基本门清单的总成本尚未连成一个 Lean 定理。Lean 证明的是解码器规格接受的每个分数都是连分数收敛子；外部可执行快解码逐项检查相同的互素、分母和误差条件。
- 串行链路版本的接收端门操作：对 `k = log₂N` 个地址位，延时平移至多 `4k³` 个基本门，量子时间 `O(Nk + τk + k³)`，经典时间 `Ω(N + τ√N)`。
- 特征脚的存在性、唯一性及其与原 Euler 边值问题的联系。
- 多分量 Euler 方程嵌入、双壁剪切中九人口到约化行的一体化，以及固定精度的门成本。
- 物理非完整掩码行、Navier–Stokes 剪切谱与测量电路的全分布连接，以及总体解码成功界。

数值交叉验证覆盖以下范围：对 `3 ≤ m ≤ 40` 的全部 488 个模单位逐项计算实际标记；用有理数扫描和欧几里得连分数两种解码比较 13,303 个频率箱；对宽度 1 至 7 的 508 个双壁面原函数符号剖面做 3,584 次非零时间的有理数检查；对异频压力把整个时窗分为 1,024 个闭区间做 45 位区间运算，得到归一化和频系数落在 `[−0.2543194, −0.2456357]`。

## 4. 外部相关工作

Peng 等人在独立的 Coq/SQIR 工具链中验证了 Shor 分解程序，并为求阶量子组件建立正确性及门数界。这一外部成果支持可用的门模型原语，见 [A Formally Certified End-to-End Implementation of Shor's Factorization Algorithm](https://arxiv.org/abs/2204.07112)。

两个模块使用公开库 [Qatlib](https://github.com/quantum-atlas-ai/qatlib)：`MixedBorn` 引入 `Qatlib.Concepts.PeriodSampling.OrderRecovery.PairLCMOrderRecovery`，`PhaseWindow` 引入 `Qatlib.Concepts.AmplitudeCore.PhaseEstimation.Theorem11Quan`。库内其余模块只依赖 Mathlib。Qatlib 的锁定提交见 `lake-manifest.json`。

## 第二批：流体相邻的八个单元（2026-12-09）

来源提交 `9772dec4e1b04cf91ce2410cd2d92e7f641b6741`，导出只改模块路径与命名空间前缀，删去 21 个模块文件头的研究问题标签行，并把一处注释里的内部 PR 编号改为中性表述。各单元的范围：

- `NonlinearQuantumFluidFramework`（3 个模块）：把有限 Gram 见证接到有限维信道的迹距离收缩定理，证明公开 `QuantumChannel` 接口中没有任何信道能把两个固定输入纯态映到指定目标（确定性的单拷贝阻碍）。这是信道不可能性结论，不是查询下界。
- `ClebschComputableGauge`（4 个模块）：`SpectralPhase` 与 `PaidBoundCompression{Calls,Control,Orientation}`，谱相位与有界压缩调用的控制、取向与计数。
- `StructuredClebschPreparation`（3 个模块）：`CoreSource` 证明 `E(z)=(1-exp(-z))/z` 在 `E(0)=1` 处是真正的连续延拓、其缩放值等于实际的 `1-exp(-z)`，以及极坐标散度表达式与笛卡尔法向表达式一致；另有原生非周期性与原生分离两个模块。
- `WcsphDynamicNeighborObservable`（3 个模块）：有限层耦合的尖锐方差（`Coupling`）、`Motif` 与 `Round3` 证书。
- `QLBMCarlemanConservationBoundary`（4 个模块）：双列 D2Q9 信道与局部 BGK 碰撞的 `Channel`、`Geometry`、`Tensor`、`Witness`。
- `EntropicLBM`（2 个模块）：精确公分母坐标下的流密度带界（`ELBMDensityBand`）与 `ELBMRound3` 证书。
- `MhdVectorQuantumPreconditioning`（2 个模块）：局部逆与非谐读出的 Round3 算术证书；三条声明 `calibrated_bit_sum`、`transverse_response`、`local_inverse_obstruction` 同时在 `QcfdStageAxiomAudit` 中逐条核对公理闭包。
- `WallFluxQuantumWeightConstruction`（5 个模块）：可逆 XOR 读入公开地址后测量缓存的均匀认证，含 `WallFlux{,Certificate,Coherent,Query,Weak}` 五种形式；正确性与两条下界共用同一合法输出谓词。

`verification/QuantumFluidAdvantageTests/QcfdStageAxiomAudit.lean` 只收录本线 Mhd 单元的三条声明。`AxiomAudit.lean` 的审计前缀另加 `PaidBoundCompression`、`D2Q9`、`Geometry`，以覆盖这批模块实际使用的声明命名空间；`ClebschComputableGauge` 与 `StructuredClebschPreparation` 的声明位于 `QuantumFluidAdvantage` 之下，由首个前缀覆盖。

## DraftFlow 的五个补充模块（2026-12-10）

来源提交 `82a62b817fb5043bbf5d3415c193b5b90edc3029`，五个文件与来源逐字节相同，见 [NOTICE](../NOTICE) 第 4 条。`PressureEnvelope` 并入 2.3 节，`SpectralTV` 并入 2.4 节，`NinePopulationShear` 并入 2.6 节，`CarlemanJoint` 并入 2.7 节，`WallMinimax` 见 2.8 节。严格消费者 `AxiomAudit.lean` 增加这五个模块的导入，编译期审计随之覆盖它们。文件内的注释用 S1 到 S13 指代研究线补充材料的编号，这些材料不在本仓。

## QLSCM 残差界与收敛代价单元（2026-12-10）

来源提交 `64d8ae580f4649bacbde36f965dcc9f18db15dcf`，是源仓 main 分支的一个快照，没有在源仓做构建核对，本仓 CI 是它的构建检查。导出只改模块路径与命名空间前缀，声明命名空间 `QuantumAlgorithm.QLSCMResidualConvergence` 保持不变。四个模块：

- `QuaternionicCovariantDecomposition`：`ℝ` 上的显式 Hamilton 四元数代数 `Quat`、共轭、欧氏内积与范数平方的乘法性；`S^3 → S^2` 的 Hopf 自旋映射及其在左、右 `U(1)` 变换下的行为；Hopf 商的换位子与横向距离恒等式；正交标架下协变导数的精确重建；逐点与有限网格 `L^2_h` 的正交 Pythagorean 分解；离散前向差分的弦 Leibniz 恒等式与径向缺陷。
- `SphereCoercivityAndResidualBounds`：`S^2` 上球面平移的弦长恒等式与不等式；闭式三角函数参考提升的 `3×3` 自旋协方差强制性，以及多项式投影场在 `N = 8` 上的有理 Sylvester 子式证书；8 个二进制 Nyquist 模中 1 个真实规范零模与 7 个寄生棋盘模的分类；以残差、离散误差与舍入误差表示的速度 `L^2_h` 与自旋 `H^1_h` 后验界，并有 `APosterioriCertificate`、`RationalSpinCovMatrix3`、`RationalQLSCMCertificate` 中的有理证书。
- `SplittingCounterexamplesAndConvergence`：分裂 QLSCM 算法的失效模式——共轭符号缺陷、步长根号内的 breakdown、左右规范投影的能量耗散、精确驻点处固有的 `O((Δτ)^2)` 算子分裂漂移——以及修正后未分裂求解器的结论和 `QLSCMComplexityBudget` 中的复杂度预算。这是本单元中唯一引入公开 Qatlib 的库模块。
- `QLSCMResidualConvergence`：以上三个模块的根导入模块。

文件头按目标 `G1` 到 `G4` 说明各自范围，并引用论文稿与补充材料的公式编号；这些材料不在本仓。严格消费者 `QLSCMResidualConvergenceRegression` 使用这些声明。`AxiomAudit.lean` 的审计前缀另加 `QuantumAlgorithm.QLSCMResidualConvergence`，以覆盖本单元的声明命名空间。
