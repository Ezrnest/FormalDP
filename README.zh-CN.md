# FormalDP

[![Lean 构建状态](https://github.com/Ezrnest/FormalDP/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Ezrnest/FormalDP/actions/workflows/lean.yml)

差分隐私会使统计估计量损失多少精度？FormalDP 用 Lean 4 研究这一问题，涵盖精确渐近风险常数、达到这些常数的私有估计量，以及联邦估计中的信息收缩与风险下界。

[English](README.md) · [构建和核验](#构建和核验) · [使用与引用](#使用与引用) · [论文与版本](papers/README.md) · [定理对照表](notes/theorem-map.md) · [证明依赖图](tools/proof-graph/README.md) · [公理报告](notes/axiom-audit.txt)

## 从论文读到证明

三篇论文的作者均为 T. Tony Cai 和 Yicheng Li。下表给出阅读起点。各项结论的假设、量词、适用范围和稿件差异见[定理对照表](notes/theorem-map.md)。

| 论文 | 数学问题 | Lean 入口 |
|---|---|---|
| **Exact Asymptotic Efficiency under zCDP** · [正文](papers/zcdp/CDP_Cons.pdf) · [补充](papers/zcdp/Supp_CDP_Cons.pdf) · [arXiv:2609.16895](https://arxiv.org/abs/2609.16895) | 信息区域和损失如何决定最优常数？如何构造达到该常数的私有估计量？ | [局部极限](FormalDP/Papers/PreciseEfficiency/Efficiency/Local.lean#L405) · [紧集风险](FormalDP/Papers/PreciseEfficiency/Efficiency/Compact/Minimax.lean#L95) · [估计量构造](FormalDP/Papers/PreciseEfficiency/Efficiency/Attainment.lean#L74) |
| **Exact Asymptotic Efficiency under Differential Privacy** · [合并预印本](papers/dp/Efficiency_under_DP.pdf) · [补充从第 27 页开始](papers/dp/Efficiency_under_DP.pdf#page=27) · [arXiv:2612.34285](https://arxiv.org/abs/2612.34285) | 局部下界对每个合规的扩张窗口成立。达到性选取足够慢的扩张窗口和同一列私有估计量。 | [全尺度下界](FormalDP/Papers/PreciseEfficiency/Efficiency/DP/AllRegime.lean#L281) · [达到性](FormalDP/Papers/PreciseEfficiency/Efficiency/DP/AllRegime.lean#L95) · [有界均值](FormalDP/Papers/PreciseEfficiency/Applications/BoundedMeanDP.lean#L165) |
| **Fisher Information Contraction and van Trees Inequalities for Fully Interactive Private Federated Estimation** · [正文及附录](papers/van-trees/FedVanTrees_main.pdf) | 完整公开转录能保留多少 Fisher 信息？它如何限制联邦估计精度？ | [主定理与统计应用](#联邦-van-trees-下界) |

### 联邦 van Trees 下界

[论文及附录](papers/van-trees/FedVanTrees_main.pdf) · [较早的 arXiv 版本](https://arxiv.org/abs/2605.19813v2) · [逐条假设与稿件差异](notes/theorem-map.md#van-trees-下界)

从定理 III.4 可以直接进入主证明。固定一个多轮协议与完整公开转录，先证明各站点在给定转录下的后验分解，再把投影得分写成逐站信息之和。可测分配在选取估计量之前确定，保留奇异信息矩阵和零预算。定理 III.5 给出同一优化问题的精确对偶。

隐私单位是站内一条记录。每轮可同时发言，允许反复使用数据、保留私有状态和公开决定停止。各站点的私有随机化须满足条件独立。[极小极大风险等式](FormalDP/PrivateStatistics/PublicMinimax.lean#L154) 将应用接回原始协议，包括可数路径和变长记录。[纯 DP 推论](FormalDP/PrivateStatistics/PureFederation.lean#L80) 取 ρᵢ = εᵢ²/2。

编号和页码按随附 PDF。较早的 arXiv 版本使用不同题名和编号。表中声明均在 `FormalDP` 命名空间内。

<details>
<summary>第二节的定义与协议示例</summary>

| 论文位置 | 结论 | Lean 入口 |
|---|---|---|
| [定义 II.1，第 4 页](papers/van-trees/FedVanTrees_main.pdf#page=4) | 固定辅助输入的样本级 zCDP | [`isAuxiliaryZCDP_iff`](FormalDP/Privacy/AuxiliaryPrivacy.lean#L28) |
| [定义 II.2，第 5 页](papers/van-trees/FedVanTrees_main.pdf#page=5) | 完整公开转录的样本级隐私 | [`isRecordPrivate_iff_auxiliary`](FormalDP/Privacy/AuxiliaryPrivacy.lean#L82)<br>[`IndexedProtocol.direct_transcript`](FormalDP/PrivateStatistics/DirectTranscript.lean#L66) |
| [例 II.1，第 5 页](papers/van-trees/FedVanTrees_main.pdf#page=5) | 各站按顺序发言一次 | [`IndexedProtocol.one_pass_zcdp`](FormalDP/Papers/FederatedVanTrees/Protocol/IndexedExamples.lean#L183) |
| [例 II.2，第 6 页](papers/van-trees/FedVanTrees_main.pdf#page=6) | 逐轮隐私合成 | [`IndexedProtocol.roundwise_zcdp`](FormalDP/Papers/FederatedVanTrees/Protocol/IndexedExamples.lean#L144) |
| [例 II.3，第 6 页](papers/van-trees/FedVanTrees_main.pdf#page=6) | 有序发言与自适应调度 | [`IndexedProtocol.ordered_zcdp`](FormalDP/Papers/FederatedVanTrees/Protocol/IndexedExamples.lean#L160)<br>[`IndexedProtocol.adaptive_ordered_zcdp`](FormalDP/Papers/FederatedVanTrees/Protocol/IndexedSchedule.lean#L146) |

</details>

| 论文位置 | 结论 | Lean 入口 |
|---|---|---|
| [命题 III.1，第 6 页](papers/van-trees/FedVanTrees_main.pdf#page=6) | 同分布记录的逐点信息迹收缩 | [`IndexedProtocol.iid_likelihood`](FormalDP/Papers/FederatedVanTrees/Likelihood/IidRecords.lean#L140)<br>[`IndexedProtocol.likelihood_trace_contraction`](FormalDP/Papers/FederatedVanTrees/Likelihood/LikelihoodTrace.lean#L115) |
| [定理 III.2，第 7 页](papers/van-trees/FedVanTrees_main.pdf#page=7) | 由信息迹预算的先验平均推出风险下界 | [`IndexedProtocol.likelihood_trace_van_trees`](FormalDP/Papers/FederatedVanTrees/Likelihood/LikelihoodTrace.lean#L142)<br>[`DominatedFamily.iid_minimax`](FormalDP/Papers/FederatedVanTrees/Likelihood/DirectTrace.lean#L69) |
| [定理 III.3，第 7 页](papers/van-trees/FedVanTrees_main.pdf#page=7) | 逐站信息收缩与奇异矩阵的白化 | [`IndexedProtocol.likelihood_contraction`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L225) |
| [定理 III.4，第 8 页](papers/van-trees/FedVanTrees_main.pdf#page=8) | 可测矩阵分配下的风险界 | [`IndexedProtocol.likelihood_matrix_van_trees`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L247)<br>[`RecordSample.matrix_minimax`](FormalDP/Papers/FederatedVanTrees/Records/RecordMinimax.lean#L50) |
| [定理 III.5，第 8 页](papers/van-trees/FedVanTrees_main.pdf#page=8) | 精确对偶与最优值的达到 | [`RecordSample.matrix_value`](FormalDP/Papers/FederatedVanTrees/Records/RecordDesign.lean#L205)<br>[`RecordSample.exact_matrix_dual`](FormalDP/Papers/FederatedVanTrees/Records/RecordDesign.lean#L117) |
| [推论 III.6，第 9 页](papers/van-trees/FedVanTrees_main.pdf#page=9) | 有重特征值时的最优谱分配 | [`RecordSample.matrix_water_filling`](FormalDP/Papers/FederatedVanTrees/Records/RecordDesign.lean#L183)<br>[`RecordSample.optimal_spectral_iff`](FormalDP/Papers/FederatedVanTrees/Records/RecordDesign.lean#L154) |
| [推论 III.7，第 11 页](papers/van-trees/FedVanTrees_main.pdf#page=11) | 均衡覆盖下的目标坐标风险 | [`RecordSample.balancedTarget`](FormalDP/Papers/FederatedVanTrees/Records/RecordCoverage.lean#L226)<br>[`RecordSample.balancedTarget_rate`](FormalDP/Papers/FederatedVanTrees/Records/RecordCoverage.lean#L242) |

<details>
<summary>第四节的统计应用，涵盖高斯均值到函数型数据</summary>

以下入口给出各命题的下界。IV.2、IV.4、IV.5 和 IV.8 使用独立于设计的高斯误差。IV.8 在固定维数下使用非齐次 Sobolev–Slobodeckij 范数。三组入口依次对应 Sobolev–Slobodeckij 范数、域内全方向差分范数和最大频率加权的 Fourier 范数，每组都给出一般式和同质式。后两种对任意 α>0 都有维数一致的常数。0<α<1 时前两种范数完全相同。IV.9 和 IV.10 的一条记录是一整条离散观测曲线。两种设计均要求均值属于半径 R 的 Sobolev 球，逐点中心化波动的 ψ₂ 范数一致不超过 C_X，两个半径均为正。公共设计的下界也适用于任意固定网格。

| 论文位置 | 结论 | Lean 入口 |
|---|---|---|
| [命题 IV.1，第 12 页](papers/van-trees/FedVanTrees_main.pdf#page=12) | 单位立方体上的高斯均值 | [`FedGaussian.mean`](FormalDP/Papers/FederatedVanTrees/Regression/GaussianRates.lean#L44)<br>[`FedGaussian.mean_homogeneous`](FormalDP/Papers/FederatedVanTrees/Regression/HomogeneousGaussian.lean#L94) |
| [命题 IV.2，第 12 页](papers/van-trees/FedVanTrees_main.pdf#page=12) | 设计二阶矩有界的线性回归 | [`FedGaussian.regression`](FormalDP/Papers/FederatedVanTrees/Regression/GaussianRates.lean#L95)<br>[`FedGaussian.regression_homogeneous`](FormalDP/Papers/FederatedVanTrees/Regression/HomogeneousGaussian.lean#L108) |
| [命题 IV.3，第 12 页](papers/van-trees/FedVanTrees_main.pdf#page=12) | 均衡缺失的符号特征 | [`FeatureRecords.missing_matrix_lower`](FormalDP/Papers/FederatedVanTrees/Regression/FeatureRates.lean#L126) |
| [命题 IV.4，第 13 页](papers/van-trees/FedVanTrees_main.pdf#page=13) | 允许奇异设计的异质线性回归 | [`FedGaussian.heterogeneous`](FormalDP/Papers/FederatedVanTrees/Regression/HeterogeneousRegression.lean#L37)<br>[`FedGaussian.private_regression_null`](FormalDP/Papers/FederatedVanTrees/Regression/HeterogeneousRegression.lean#L187) |
| [命题 IV.5，第 13 页](papers/van-trees/FedVanTrees_main.pdf#page=13) | 闭球或开球上的目标投影风险 | [`FedGaussian.target_ambient`](FormalDP/Papers/FederatedVanTrees/Regression/TargetRegression.lean#L241)<br>[`FedGaussian.target_open`](FormalDP/Papers/FederatedVanTrees/Regression/TargetRegression.lean#L268) |
| [命题 IV.6，第 13 页](papers/van-trees/FedVanTrees_main.pdf#page=13) | 秩一信息的二元回归 | [`RankOne.linear_lower`](FormalDP/Papers/FederatedVanTrees/Design/RankOne.lean#L139)<br>[`RankOne.parameter_lower`](FormalDP/Papers/FederatedVanTrees/Design/RankOne.lean#L158) |
| [命题 IV.7，第 14 页](papers/van-trees/FedVanTrees_main.pdf#page=14) | 加权图上的 Bradley–Terry 得分 | [`ComparisonGraph.regularized_grouped`](FormalDP/Papers/FederatedVanTrees/Comparisons/BradleyTerry.lean#L150)<br>[`ComparisonGraph.rate_grouped_lower`](FormalDP/Papers/FederatedVanTrees/Comparisons/BradleyTerry.lean#L174)<br>[`ComparisonGraph.rate_homogeneous_lower`](FormalDP/Papers/FederatedVanTrees/Comparisons/HomogeneousGraph.lean#L134) |
| [命题 IV.8，第 15 页](papers/van-trees/FedVanTrees_main.pdf#page=15) | 独立设计下的 Sobolev 回归 | [`WeakSobolevRates.regression_records`](FormalDP/Papers/FederatedVanTrees/Functional/WeakSobolevRates.lean#L62)<br>[`WeakSobolevRates.regression_records_homogeneous`](FormalDP/Papers/FederatedVanTrees/Functional/WeakSobolevRates.lean#L73)<br>[`SobolevRegression.vector_general`](FormalDP/Papers/FederatedVanTrees/Regression/SobolevRegression.lean#L310)<br>[`SobolevRegression.vector_homogeneous`](FormalDP/Papers/FederatedVanTrees/Regression/SobolevRegression.lean#L324)<br>[`SobolevRegression.maxFrequency_general`](FormalDP/Papers/FederatedVanTrees/Regression/SobolevRegression.lean#L279)<br>[`SobolevRegression.maxFrequency_homogeneous`](FormalDP/Papers/FederatedVanTrees/Regression/SobolevRegression.lean#L293) |
| [命题 IV.9，第 16 页](papers/van-trees/FedVanTrees_main.pdf#page=16) | 私有随机测量位置下的曲线均值 | [`SubgaussianCurves.independent_general`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L94)<br>[`SubgaussianCurves.independent_homogeneous`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L101)<br>[`SubgaussianCurves.independentRisk_eq_real`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L38) |
| [命题 IV.10，第 16 页](papers/van-trees/FedVanTrees_main.pdf#page=16) | 公共网格上的曲线均值 | [`SubgaussianCurves.common_general`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L173)<br>[`SubgaussianCurves.common_homogeneous`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L188)<br>[`SubgaussianCurves.commonRisk_eq_real`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L53) |

</details>

<details>
<summary>附录 A–C · 正则性、后验分解与函数目标</summary>

| 论文位置 | 结论 | Lean 入口 |
|---|---|---|
| [假设 1，第 17 页](papers/van-trees/FedVanTrees_main.pdf#page=17) | 原始得分与观测似然的正则性 | [`RecordSample.Likelihood.AssumptionOne.raw_identities`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L53)<br>[`RecordSample.Regularity.assumptionOne`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L194) |
| [引理 A.1，第 18 页](papers/van-trees/FedVanTrees_main.pdf#page=18) | 单站同分布观测的信息迹 | [`singleClient_likelihood_trace`](FormalDP/Papers/FederatedVanTrees/Information/DominatedClient.lean#L51) |
| [引理 A.2，第 18 页](papers/van-trees/FedVanTrees_main.pdf#page=18) | 单站独立异分布观测的矩阵界 | [`singleClient_dominated_matrix`](FormalDP/Papers/FederatedVanTrees/Information/DominatedClient.lean#L85) |
| [引理 A.3，第 19 页](papers/van-trees/FedVanTrees_main.pdf#page=19) | 含私有状态的后验乘积分解 | [`IndexedProtocol.conditional_observation`](FormalDP/Probability/IndexedObservation.lean#L136)<br>[`IndexedProtocol.stopped_private_posterior`](FormalDP/Probability/StoppedPrivateState.lean#L116) |
| [推论 A.4，第 21 页](papers/van-trees/FedVanTrees_main.pdf#page=21) | 得分分解与交叉项消失 | [`IndexedProtocol.pointwise_decomposition`](FormalDP/Papers/FederatedVanTrees/Likelihood/PublicLikelihood.lean#L138) |
| [引理 A.5，第 21 页](papers/van-trees/FedVanTrees_main.pdf#page=21) | 转录的逐站信息迹收缩 | [`IndexedProtocol.likelihood_trace_contraction`](FormalDP/Papers/FederatedVanTrees/Likelihood/LikelihoodTrace.lean#L115) |
| [定理 B.1，第 24 页](papers/van-trees/FedVanTrees_main.pdf#page=24) | 矩阵 van Trees 不等式与恒等目标 | [`RecordSample.Likelihood.AssumptionOne.error_matrix`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L168)<br>[`RecordSample.Likelihood.AssumptionOne.contrasts`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L180)<br>[`RecordSample.Likelihood.AssumptionOne.identity_risk`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L150) |
| [定理 B.2，第 25 页](papers/van-trees/FedVanTrees_main.pdf#page=25) | 可微目标与矩形对偶 | [`IndexedProtocol.likelihood_functional_van_trees`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L272) |
| [推论 B.3，第 25 页](papers/van-trees/FedVanTrees_main.pdf#page=25) | 标量目标与逐站权重截断 | [`IndexedProtocol.likelihood_scalar_van_trees`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L294) |
| [推论 C.1，第 26 页](papers/van-trees/FedVanTrees_main.pdf#page=26) | 有任意多个无关站点的正交子空间预测 | [`FeatureRecords.targetJoint_projection_lower`](FormalDP/Papers/FederatedVanTrees/Regression/FeatureRates.lean#L428)<br>[`FeatureRecords.targetJoint_lower`](FormalDP/Papers/FederatedVanTrees/Regression/FeatureRates.lean#L349) |

</details>

## 构建和核验

安装 Git、elan 和 Python 3.11 或更高版本。本项目使用 [Lean 4.37.1](lean-toolchain) 和配套的 [Mathlib](lake-manifest.json)。在 Git 仓库根目录执行以下命令。

```sh
lake exe cache get
python3 scripts/check_formalization.py --lean-only
```

检查器会执行 `lake build`，核对工具链、依赖版本、模块边界、证明占位符和定理覆盖，并通过 Lean 的 `#print axioms` 重新生成传递公理报告。[编译环境检查](scripts/CheckEnvironment.lean)核对实际库内导入与源码依赖图，并检查私有定理和自动生成定理的公理依赖。允许的基础公理为 `propext`、`Classical.choice`、`Quot.sound`。此检查无需论文 TeX 源码。论文与 Lean 陈述的对应关系须另行核对。

只需构建库和公理审计目标时，可以执行 `lake build`。构建后可运行 `python3 scripts/build_proof_graph.py --serve`，访问[本地证明依赖图](http://127.0.0.1:8765)。在 Papers 中按论文标签查找结果，在 Theorems 中查看声明、证明依赖和源文件。

运行 `python3 scripts/check_van_trees.py --equations` 可按编号查看联邦论文中各公式的页码、标签和对应的 Lean 声明。加上 `--pages` 可用 `pdftotext` 检查印刷页码。生成依赖图后还可加上 `--graph` 核对证明路径。

## 使用与引用

在使用相同 [Lean 工具链](lean-toolchain) 的项目中，将 FormalDP 公开仓的完整提交号写入 `lakefile.toml`。以下示例锁定了适配 Lean 4.37.1 的较早版本，可运行下方的隐私预算示例。要使用本页介绍的全部模块，请将 `rev` 换成 FormalDP 0.2.0 发行版的完整公开提交号。

```toml
[[require]]
name = "FormalDP"
git = "https://github.com/Ezrnest/FormalDP.git"
rev = "6dcf5517f43944572698bc5e8378024c5b5d2d45"
```

首次加入或有意更新依赖时运行 `lake update FormalDP`。确认 `lake-manifest.json` 记录了同一个提交号，再将两个文件一起提交。日常构建沿用已有依赖锁。

下面的例子说明，放宽任一隐私预算后，原有机制仍满足相应的隐私条件。

```lean
import FormalDP.Privacy.ApproximateDP

open FormalDP

example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {M : Mechanism X Y n} {ε ε' δ δ' : ℝ}
    (h : IsApproxDP M ε δ) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    IsApproxDP M ε' δ' :=
  h.mono hε hδ
```

### 从 0.1.0 迁移

以下模块保留原文件名。导入时请更新 `FormalDP` 下的路径。

| 模块 | 原路径前缀 | 新路径前缀 |
|---|---|---|
| `AuxiliaryPrivacy`、`ClientPrivacy` | `PrivateStatistics` | `Privacy` |
| `MatrixClient`、`SingleClient` | `Papers.FederatedVanTrees.Information` | `PrivateStatistics` |
| `Barycentric`、`Information` | `Papers.PreciseEfficiency.Contraction.PrivacyDominated` | `PrivateStatistics.Diameter` |
| `FisherBounds`、`Region` | `Papers.PreciseEfficiency.Geometry.Diameter` | `Statistics.Diameter` |

将 `mechanismRisk_sub_le_probabilityTV` 换成 [`mechanismRisk_sub_le_probabilityTV_of_laws`](FormalDP/Statistics/Decision/Risk.lean)，直接传入两个概率律。损失取值于 $[0,B]$ 时，风险差上界从全变差的 $2B$ 倍改进为 $B$ 倍。

### 选择接口

[下游项目示例](tests/Downstream.lean)给出 0.2.0 公开接口的调用方式。

| 问题 | 入口 |
|---|---|
| 比较两个决策问题 | [`Minimax.compare` 和 `Minimax.compareOn`](FormalDP/Statistics/Decision/Minimax.lean) 允许两边的候选类和参数空间不同。候选变换须在参数给定之前确定，见[边界示例](tests/FocusedMinimax.lean)。 |
| 用有约束的估计量逼近无约束风险 | [`Minimax.compareOn_add`](FormalDP/Statistics/Decision/MinimaxApproximation.lean) 传递统一误差。`iInf_eq_of_approx` 和 `tendsto_of_iInf` 分别处理预算下确界和预算趋于无穷时的极限。 |
| 从先验得到下界 | [`Minimax.le_valueOn_of_bayes`](FormalDP/Statistics/Decision/MinimaxBayes.lean) 接受定义在辅助空间上的先验及其参数映射。序列形式只要求从某个样本量开始满足支持条件。 |
| 全局约束下的平方损失 | [`constrainedMinimaxRisk_embedding_le`](FormalDP/PrivateStatistics/Risk/ConstrainedMinimax.lean) 按逐记录映射和可测读出传递子模型下界，两个实验可以采用各自的可行性条件。 |
| 核的输入有自定义邻接关系 | [`IsZCDPKernel`](FormalDP/Privacy/KernelZCDP.lean) 支持预处理和后处理。[关系隐私](FormalDP/Privacy/RelationZCDP.lean)另给出独立随机补全和隐私转换。 |
| 单条记录或整站替换 | 可单独导入[记录隐私](FormalDP/Privacy/RecordPrivacy.lean)或[客户隐私](FormalDP/Privacy/ClientPrivacy.lean)，无需加载转录和后验理论。 |
| 自适应发布 | [有限轮合成](FormalDP/Privacy/Composition.lean)允许在各轮实际前缀律下几乎处处验证预算。[路径合成](FormalDP/Privacy/PathwiseComposition.lean)还允许费用依赖历史。 |
| 条件 Rényi 界 | [联合发布和混合](FormalDP/Privacy/RenyiComposition.lean)适用于任意可测空间，只需要单向比较。 |
| 两个输入律的耦合距离随机 | [`RelationPrivacy.klDiv_path_coupling`](FormalDP/Privacy/PathKL.lean) 用预算乘以路径长度的二阶矩控制输出 KL。 |
| 两个等概率目标的平方损失 | 目标距离为 $d$、单向 KL 不超过 $c$ 时，[`BinaryTesting.paired_squared_dist`](FormalDP/Statistics/Decision/BinaryTesting.lean) 给出平均风险下界 $d^2 e^{-c}/4$。 |
| 路径长度 $m$ 随机时的平方风险 | [`IsZCDPKernel.paired_squared_path`](FormalDP/PrivateStatistics/CoupledRisk.lean) 对耦合输入的 $e^{-\rho m^2}$ 积分，无需路径长度有有限二阶矩。 |
| 交互式联邦估计 | [`federatedMinimaxRisk_testing_exp`](FormalDP/PrivateStatistics/FederatedTesting.lean) 的两点下界在零预算时达到[立方体风险](FormalDP/Papers/FederatedVanTrees/Regression/GaussianRates.lean)的精确值。 |
| 每对相邻输入只改变少量坐标 | [`SparseGaussian.private_release`](FormalDP/Privacy/SparseGaussian.lean) 允许各坐标的敏感度不同或为零。[并行合成](FormalDP/Privacy/ParallelZCDP.lean)还覆盖独立发布和互不重叠的分批状态更新。 |
| 单站 Fisher 信息 | 可独立于联邦协议使用[记录比较](FormalDP/PrivateStatistics/SingleClient.lean)和[矩阵与标量收缩](FormalDP/PrivateStatistics/MatrixClient.lean)。 |
| 单站独立同分布记录 | 导入 [`FormalDP.PrivateStatistics.Diameter.VanTrees`](FormalDP/PrivateStatistics/Diameter/VanTrees.lean)。`DominatedFamily.private_iid_trace` 逐参数取抽样界、算子范数界和直径界的最小值，再按先验积分。有模型专属的 Γ 上界时用 `RegularExperiment.private_iid_trace_of_envelope`。 |
| 单站独立记录 | 导入 [`FormalDP.PrivateStatistics.SingleSiteVanTrees`](FormalDP/PrivateStatistics/SingleSiteVanTrees.lean)。记录空间各异时用 `DominatedSite.private_trace`，共用一个空间时用 `private_trace_mechanism`。两者均允许一般可测输入和输出。[似然与矩阵结论](FormalDP/Papers/FederatedVanTrees/Likelihood/SingleSite.lean)保留原转录。 |

库使用 `FormalDP` 命名空间。分析、线性代数、概率、统计、隐私和私有统计六个主题库可单独导入。[总入口](FormalDP.lean)也包含有限样本结果。各部分的依赖关系见[架构说明](notes/architecture.md)。

引用时请注明[软件版本](CITATION.cff)、所用提交及相应论文。原创代码使用 [Apache-2.0](LICENSE) 许可证。[论文 PDF](papers/README.md) 和[第三方组件](tools/proof-graph/README.md#third-party-assets) 分别适用各自的权利声明。
