import FormalDP.Statistics.Models.Categorical.CountLimits
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits
import FormalDP.Papers.PreciseEfficiency.Setup.DPProfileMixtureShifted
import FormalDP.Papers.PreciseEfficiency.Setup.DPCountChannelLattice

/-!
# Setup / DP / 一般维数且对 `H` 一致的计数状态极限

对应的数学标签为
`eq:multinomial-state-limit` 与 `eq:gaussian-kernel-output-mixture`。
状态极限包括均值、特征函数和检验函数三个层次，分别说明对局部窗口 `H` 的一致性。

1. **均值一致**。`τₙ (π_{θ₀+σₙ h} − π₀) → L · B h`，对 `h ∈ H` 一致
   （`L` 即尺度极限 `τₙσₙ → L`，见下）。在
   `CategoricalParameter d = openCategoricalSimplex d` 上参数图是恒等图，
   所以 `π_{θ₀+σₙ h} − π₀ = σₙ • h`、`B = ContinuousLinearMap.id`；本条在
   `countStateLocalParameter_sub_of_mem` 里被逐字写成 `Subtype` 层面的识别。
   一致性的来源是 `τₙσₙ → L`，所以它其实**在整个空间上以同一个速率**成立
   （误差恰为 `|τₙσₙ − L| · ‖h‖`），窗口有界性只用来把 `‖h‖` 压成常数。

2. **对 `H` 一致的特征函数 CLT**。
   `γₙ (Cₙ − n π₀) ⇒ L · B h + √λ G_{π₀}`，数据来自 `π_{θ₀+σₙ h}`。
   对每个固定方向 `t`，特征函数之差在 `H` 上一致趋于 0。
   这一结论适用于固定维数。
   这条在 `countStateLaw_charFun_tendstoUniformlyOn` 里给出
   （差形式：`countStateLaw_charFun_sub_tendstoUniformlyOn`），
   极限律是 `countStateLimitLaw`（特征函数见 `charFun_countStateLimitLaw`、
   论文协方差写法见 `charFun_countStateLimitLaw_covariance`）。

3. **输出侧接口**。
   (a) **逐 `h` 弱收敛**：`countStateLaw_tendsto_of_local_alternative`，以及其有界
       Lipschitz 距离形式 `countStateLaw_boundedLipschitzDist_tendsto_of_local_alternative`；
       在风险下界中，可以先固定 `h ∈ H` 取极限，
       再对 `H` 取风险的上确界。
   (b) **对 `h ∈ H` 一致版**：`countStateLaw_uniformLipschitzTest_of_local_alternative`
       ——对每个**有界 Lipschitz** 检验函数，`∫F dμ_{n,h}` 对 `h ∈ H` 一致收敛到
       `∫F dμ_h`。这一条里窗口假设是**紧**（`hHc : IsCompact H`），
       有界形式保留为推论 `countState_isBounded_of_isCompact`。

**检验函数的范围。** 从有界连续检验函数的一致收敛可以推出有界 Lipschitz 版本
（`countState_uniformLipschitzTest_of_uniformTest`），因为有界 Lipschitz 函数连续。
这里直接证明的是有界 Lipschitz 版本。
证明以积分的 Lipschitz 估计控制参数 `h` 变化造成的误差，
对一般的有界连续函数没有使用这一估计。

一般中心可微类别概率映射的逐固定 `h` 入口为
`countChannelStateLaw_tendsto_of_differentiable_model`：Gaussian 协方差因子
由实际类别模型构造，真实计数律通过 `countChannelStateLaw_eq_countStateLaw_map`
进入零和半 L¹ 空间，不要求概率导数满秩。此入口不额外声称一般变化核的
`H` 一致有界连续测试版本；下界同核混合在 `FiniteWindowCountTransfer` 消费它。

## 尺度约定

共享 `Setup/DPScaleLimits` 提供
`dpTau_mul_sqrt_dpSigmaSq_tendsto_of_lambda`：由非负原预算、`τₙ→∞` 与
`λₙ→λ` 自动导出 `τₙσₙ→√(1+λ)`，含 `λ=0` 和有限零预算前缀。
`dpCalibratedEta_scale_limits` 还从相同预算与份额极限导出校准尺度的均值和方差极限。
`countStateLaw_tendsto_of_local_alternative_scales` 与
`countStateLaw_uniformLipschitzTest_of_local_alternative_scales` 接收任意参数尺度
`σₙ` 和查询尺度 `cₙ`，只需 `σₙ,cₙ→0`、`ncₙ²→λ`、`ncₙσₙ→L`；一致版另要求
两尺度非负。原始 `γₙ` 入口保留，`ηₙ` 的具体输出／风险在上界层装配。


## 概率模型与尺度

证明依赖类别计数实验、三角阵 CLT 和尺度收敛。
其中类别计数实验和三角阵 CLT 分别见 `Statistics` 与 `Probability`。
`Setup/DPScales` 与 `Setup/DPScaleLimits` 给出 DP 尺度的定义和 `σₙ → 0`。


## 与零和输入空间 `CountChannelCentered` 的关系

`CountChannelCentered X := {u : CountChannelVector X // ∑ u = 0}` 是原文零和半 L¹
输入空间，定义于共享的 `Setup/DPCountChannelLattice`。本文件的
`countStateCenteredEmbedding` 恢复基准类别坐标 `−∑ᵢxᵢ`，逐数据集识别欧氏自由计数
与原半 L¹ 查询；`countStateCenteredEmbedding_adjacent_dist` 证明真实替换距离
恰为 `|c|`。该映射的距离上界仅用于连续性，不代替精确隐私敏感度。
该映射及所有恒等式保留 d = 0、n = 0 和零查询尺度。

## 显式引入的假设

窗口 `H` 的假设随结论而异。均值、特征函数与逐点弱收敛使用
**有界性** `∃ R, ∀ h ∈ H, ‖h‖ ≤ R`。检验函数的一致收敛还使用
**紧性** `hHc : IsCompact H`。论文中的 `H` 是 `RK₀` 里的
紧窗口，因而满足有界性（`countState_isBounded_of_isCompact`）。
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix BigOperators Topology RealInnerProductSpace NNReal

namespace FormalDP

variable {d : ℕ}

/-! ## 第 1 段：局部替代与一致均值 -/

/-- 开单纯形上的局部替代，带一个落在固定中心的兜底：
当 `q₀ + σ • h` 落到开单纯形之外时退回 `q₀`。
原文的局部窗口只在内点上作移动，所以这个兜底只在有限多个 `n` 上生效，不影响极限。 -/
def countStateLocalParameter (q₀ : CategoricalParameter d) (σ : ℝ) (h : E d) :
    CategoricalParameter d := by
  classical
  exact if hmem : q₀.val + σ • h ∈ openCategoricalSimplex d then
    ⟨q₀.val + σ • h, hmem⟩
  else q₀

theorem countStateLocalParameter_val_of_mem (q₀ : CategoricalParameter d) (σ : ℝ) (h : E d)
    (hmem : q₀.val + σ • h ∈ openCategoricalSimplex d) :
    (countStateLocalParameter q₀ σ h).val = q₀.val + σ • h := by
  rw [countStateLocalParameter, dite_eq_left hmem]

theorem countStateLocalParameter_val_of_not_mem (q₀ : CategoricalParameter d) (σ : ℝ)
    (h : E d) (hmem : q₀.val + σ • h ∉ openCategoricalSimplex d) :
    (countStateLocalParameter q₀ σ h).val = q₀.val := by
  rw [countStateLocalParameter, dite_eq_right hmem]

/-- **`B = id` 的逐字识别**。参数图是恒等图，所以位移恰好是 `σ • h`；
原文 `eq:multinomial-state-limit` 里的 Fréchet 导数 `B` 在这里就是
`ContinuousLinearMap.id`，不需要任何坐标变换。 -/
theorem countStateLocalParameter_sub_of_mem (q₀ : CategoricalParameter d) (σ : ℝ) (h : E d)
    (hmem : q₀.val + σ • h ∈ openCategoricalSimplex d) :
    (countStateLocalParameter q₀ σ h).val - q₀.val = σ • h := by
  rw [countStateLocalParameter_val_of_mem q₀ σ h hmem, add_sub_cancel_left]

/-- 开单纯形在任一内点邻域内是「一致地开」的：存在一个固定半径的球整个落在里面。
由于 `E d` 是有限维欧氏空间，逐坐标位移被欧氏范数控制，所以这个球只依赖 `q₀`。 -/
theorem countState_exists_ball_subset_openCategoricalSimplex (q₀ : CategoricalParameter d) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball q₀.val ρ ⊆ openCategoricalSimplex d :=
  Metric.isOpen_iff.mp (openCategoricalSimplex_isOpen d) q₀.val q₀.property

/-- **对 `H` 一致的内点性**。窗口有界时，`σ → 0` 之后局部替代整体落在开单纯形内。
同一个起始指标对所有 `h ∈ H` 适用。 -/
theorem countState_eventually_forall_mem_openCategoricalSimplex (q₀ : CategoricalParameter d)
    {H : Set (E d)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ h ∈ H, q₀.val + σ • h ∈ openCategoricalSimplex d := by
  obtain ⟨ρ, hρpos, hρsub⟩ := countState_exists_ball_subset_openCategoricalSimplex q₀
  obtain ⟨R, hR⟩ := hH
  have hbound : ∀ h ∈ H, ‖h‖ ≤ max R 0 := fun h hh => (hR h hh).trans (le_max_left _ _)
  have hlim : Tendsto (fun σ : ℝ => |σ| * max R 0) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| * max R 0)) :=
    (continuous_abs.mul_const _).continuousAt
  have hlt : |(0 : ℝ)| * max R 0 < ρ := by
    rw [abs_zero, zero_mul]; exact hρpos
  filter_upwards [hlim.eventually (isOpen_Iio.mem_nhds hlt)] with σ hσ h hh
  refine hρsub ?_
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hbound h hh) (abs_nonneg σ)) hσ

/-- 上一条的序列形式。 -/
theorem countState_eventually_forall_mem_openCategoricalSimplex_of_tendsto (q₀ : CategoricalParameter d)
    {H : Set (E d)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) {σ : ℕ → ℝ}
    (hσ : Tendsto σ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ h ∈ H, q₀.val + σ n • h ∈ openCategoricalSimplex d :=
  hσ.eventually (countState_eventually_forall_mem_openCategoricalSimplex q₀ hH)

/-- 局部替代作为 `CategoricalParameter d` 序列，在窗口 `H` 上一致收敛到中心 `q₀`。
兜底支的位移是零，所以这条不需要内点性假设。 -/
theorem countStateLocalParameter_tendstoUniformlyOn (q₀ : CategoricalParameter d)
    {H : Set (E d)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) {σ : ℕ → ℝ}
    (hσ : Tendsto σ atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n (h : E d) => countStateLocalParameter q₀ (σ n) h)
      (fun _ => q₀) atTop H := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro eps heps
  obtain ⟨R, hR⟩ := hH
  have hR' : ∀ h ∈ H, ‖h‖ ≤ max R 0 := fun h hh => (hR h hh).trans (le_max_left _ _)
  have hlim : Tendsto (fun n : ℕ => |σ n| * max R 0) atTop (𝓝 (|(0 : ℝ)| * max R 0)) :=
    (hσ.abs.mul_const _).congr' (Filter.Eventually.of_forall fun n => rfl)
  have hlt : |(0 : ℝ)| * max R 0 < eps := by
    rw [abs_zero, zero_mul]; exact heps
  filter_upwards [hlim.eventually (isOpen_Iio.mem_nhds hlt)] with n hn h hh
  have hsub : (countStateLocalParameter q₀ (σ n) h).val = q₀.val ∨
      (countStateLocalParameter q₀ (σ n) h).val = q₀.val + σ n • h := by
    by_cases hmem : q₀.val + σ n • h ∈ openCategoricalSimplex d
    · exact Or.inr (countStateLocalParameter_val_of_mem q₀ (σ n) h hmem)
    · exact Or.inl (countStateLocalParameter_val_of_not_mem q₀ (σ n) h hmem)
  rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
  rcases hsub with hsub | hsub
  · rw [hsub, sub_self, norm_zero]; exact heps
  · rw [hsub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hR' h hh) (abs_nonneg (σ n))) hn

/-- **均值在 `H` 上一致**。

对 `h ∈ H` 一致地有
`τₙ · (π_{θ₀+σₙ h} − π₀) → L · B h`（`L` 是尺度极限 `τₙσₙ → L`），
这里 `π_θ = θ`（恒等图）故 `B = id`，且逐点误差恰为 `|τₙσₙ − L| · ‖h‖`，
所以它在**整个空间上以同一个速率**成立，窗口有界性只是把 `‖h‖` 换成常数 `R`。
当 `L = √(1+λ)` 时可得 `sup_{h∈H} ‖τₙ(π_{θ₀+σₙ h} − π₀) − √(1+λ) B h‖₂ → 0`。


注：对无界 `H` 取上确界自然发散，因此只对**有界**窗口陈述；原文的 `H` 是
`RK₀` 中的紧集，紧蕴含有界。 -/
theorem countState_mean_tendstoUniformlyOn (q₀ : CategoricalParameter d)
    {H : Set (E d)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {L : ℝ}
    (hscale : Tendsto
      (fun n : ℕ => dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 L)) :
    TendstoUniformlyOn
      (fun n (h : E d) => (dpTau n (ε n) (δ n)) •
        ((countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h).val - q₀.val))
      (fun h => L • h) atTop H := by
  have hσsq := dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ
  have hσ : Tendsto (fun n : ℕ => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hσsq
  obtain ⟨R, hR⟩ := hH
  have hR' : ∀ h ∈ H, ‖h‖ ≤ max R 0 := fun h hh => (hR h hh).trans (le_max_left _ _)
  have hdiff : Tendsto
      (fun n : ℕ => |dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n)) - L| * max R 0)
      atTop (𝓝 0) := by
    simpa using ((hscale.sub_const L).abs.mul_const (max R 0))
  have hinterior :=
    countState_eventually_forall_mem_openCategoricalSimplex_of_tendsto q₀ ⟨R, hR⟩ hσ
  rw [Metric.tendstoUniformlyOn_iff]
  intro eps heps
  filter_upwards [hdiff.eventually (gt_mem_nhds heps), hinterior] with n hn hnil h hh
  have hsub : (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h).val - q₀.val
      = Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h :=
    countStateLocalParameter_sub_of_mem q₀ _ h (hnil h hh)
  have hval : (dpTau n (ε n) (δ n)) •
        (Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) - L • h =
      (dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n)) - L) • h := by
    rw [smul_smul, sub_smul]
  rw [hsub, dist_comm, dist_eq_norm, hval, norm_smul, Real.norm_eq_abs]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hR' h hh) (abs_nonneg _)) hn

/-! ## 第 2 段：对 `H` 一致的特征函数 CLT

对每个固定方向 `t`，三角阵 CLT 所用的特征函数估计对 `H` 一致。
证明使用
`charFun_centered_bounded_remainder`（该界**不依赖观测的分布**）与
`n cₙ² → a`、方向二阶矩的一致收敛 `Vₙ → v`，
所以把 `Tendsto` 换成 `TendstoUniformlyOn` 之后整条论证逐字成立。

先给两个与概率无关的复数引理。 -/

/-- `(1+z)^n` 与 `exp (n z)` 的定量几何级数比较。
用 `(1+z)^n - (e^z)^n = ((1+z) - e^z) · ∑_{i<n} (1+z)^i (e^z)^{n-1-i}`，
再用 `‖e^z‖ ≤ e^{‖z‖}`、`‖1+z‖ ≤ e^{‖z‖}` 把每一项压到 `e^{n‖z‖}`。 -/
theorem countStateNorm_pow_sub_cexp_le (z : ℂ) (n : ℕ) :
    ‖(1 + z) ^ n - Complex.exp ((n : ℂ) * z)‖ ≤
      (n : ℝ) * ‖z‖ ^ 2 * Real.exp (‖z‖ + (n : ℝ) * ‖z‖) := by
  have hA1 : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
  have hnorm1 : ‖1 + z‖ ≤ Real.exp ‖z‖ := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by simp
      _ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
  have hnorme : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := Complex.norm_exp_le_exp_norm z
  have hexp : Complex.exp ((n : ℂ) * z) = (Complex.exp z) ^ n := Complex.exp_natCast_mul n z
  rw [hexp, ← (Commute.all (1 + z) (Complex.exp z)).mul_geom_sum₂ n, norm_mul]
  have hfirst : ‖1 + z - Complex.exp z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
    have hsum : (∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)) = 1 + z := by
      norm_num [Finset.sum_range_succ]
    rw [hsum] at h
    rwa [norm_sub_rev] at h
  have hsecond : ‖∑ i ∈ Finset.range n, (1 + z) ^ i * (Complex.exp z) ^ (n - 1 - i)‖ ≤
      (n : ℝ) * Real.exp ((n : ℝ) * ‖z‖) := by
    calc ‖∑ i ∈ Finset.range n, (1 + z) ^ i * (Complex.exp z) ^ (n - 1 - i)‖
        ≤ ∑ i ∈ Finset.range n, ‖(1 + z) ^ i * (Complex.exp z) ^ (n - 1 - i)‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ Finset.range n, ‖1 + z‖ ^ i * ‖Complex.exp z‖ ^ (n - 1 - i) := by
          simp only [norm_mul, norm_pow]
      _ ≤ ∑ _i ∈ Finset.range n, (Real.exp ‖z‖) ^ (n - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          have h1 : ‖1 + z‖ ^ i ≤ (Real.exp ‖z‖) ^ i :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm1 i
          have h2 : ‖Complex.exp z‖ ^ (n - 1 - i) ≤ (Real.exp ‖z‖) ^ (n - 1 - i) :=
            pow_le_pow_left₀ (norm_nonneg _) hnorme _
          refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
          rw [← pow_add]
          congr 1
          omega
      _ = (n : ℝ) * (Real.exp ‖z‖) ^ (n - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (Real.exp ‖z‖) ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hA1 (Nat.sub_le n 1)) (Nat.cast_nonneg n)
      _ = (n : ℝ) * Real.exp ((n : ℝ) * ‖z‖) := by rw [Real.exp_nat_mul]
  refine (mul_le_mul hfirst hsecond (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.exp_add]
  ring

/-- `n (φₙ - 1) → L` 对参数一致，则 `φₙ^n → exp L` 对参数一致。
这是 `Complex.tendsto_one_add_pow_exp_of_tendsto` 的一致版本，
定量输入来自 `countStateNorm_pow_sub_cexp_le`。 -/
theorem countState_tendstoUniformlyOn_pow_of_nat_mul_sub_one {α : Type*} {S : Set α}
    (φ : ℕ → α → ℂ) {L : ℂ}
    (h : TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * (φ n x - 1)) (fun _ => L) atTop S) :
    TendstoUniformlyOn (fun n x => φ n x ^ n) (fun _ => Complex.exp L) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro eps heps
  set M : ℝ := ‖L‖ + 1 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hLM : ‖L‖ ≤ M := by rw [hMdef]; linarith
  have hexpM : 0 < Real.exp (2 * M) := Real.exp_pos _
  set δ : ℝ := min (eps / (2 * Real.exp (‖L‖ + 1))) 1 with hδdef
  have hδpos : 0 < δ := lt_min (by positivity) one_pos
  have hδle1 : δ ≤ 1 := min_le_right _ _
  have hδ : δ ≤ eps / (2 * Real.exp (‖L‖ + 1)) := min_le_left _ _
  have hdiv : Tendsto (fun n : ℕ => M ^ 2 * Real.exp (2 * M) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h δ hδpos,
    hdiv.eventually (isOpen_Iio.mem_nhds (half_pos heps)),
    eventually_ge_atTop 1] with n hn hsmall hn1 x hx
  have hwL : ‖(n : ℂ) * (φ n x - 1) - L‖ < δ := by
    have := hn x hx
    rwa [dist_eq_norm, norm_sub_rev] at this
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n : ℝ) := by linarith
  set z : ℂ := φ n x - 1 with hzdef
  set w : ℂ := (n : ℂ) * z with hwdef
  have hwn : (n : ℝ) * ‖z‖ = ‖w‖ := by
    rw [hwdef, norm_mul, Complex.norm_natCast]
  have hw_le : ‖w‖ ≤ M := by
    have h1 : ‖w‖ ≤ ‖L‖ + ‖w - L‖ := by
      have := norm_add_le L (w - L)
      simpa using this
    have h2 : ‖w - L‖ ≤ 1 := hwL.le.trans hδle1
    linarith
  have hz_bound : ‖z‖ ≤ M / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    calc ‖z‖ * (n : ℝ) = (n : ℝ) * ‖z‖ := by ring
      _ = ‖w‖ := hwn
      _ ≤ M := hw_le
  have hz_le_M : ‖z‖ ≤ M := by
    have hle : M / (n : ℝ) ≤ M := by
      rw [div_le_iff₀ hnpos]; nlinarith [hM0]
    exact hz_bound.trans hle
  have hnz_le : (n : ℝ) * ‖z‖ ≤ M := by
    calc (n : ℝ) * ‖z‖ = ‖w‖ := hwn
      _ ≤ M := hw_le
  have hnzsq : (n : ℝ) * ‖z‖ ^ 2 ≤ M ^ 2 / (n : ℝ) := by
    have h : (n : ℝ) * ‖z‖ ^ 2 = ‖z‖ * ((n : ℝ) * ‖z‖) := by ring
    rw [h]
    calc ‖z‖ * ((n : ℝ) * ‖z‖) ≤ (M / (n : ℝ)) * M :=
          mul_le_mul hz_bound hnz_le (by positivity) (by positivity)
      _ = M ^ 2 / (n : ℝ) := by ring
  have hphi : φ n x = 1 + z := by rw [hzdef]; ring
  have hstep1 : ‖φ n x ^ n - Complex.exp w‖ ≤ M ^ 2 / (n : ℝ) * Real.exp (2 * M) := by
    rw [hphi, hwdef]
    refine (countStateNorm_pow_sub_cexp_le z n).trans ?_
    have harg : ‖z‖ + (n : ℝ) * ‖z‖ ≤ 2 * M := by linarith
    calc (n : ℝ) * ‖z‖ ^ 2 * Real.exp (‖z‖ + (n : ℝ) * ‖z‖)
        ≤ (M ^ 2 / (n : ℝ)) * Real.exp (2 * M) := by
          exact mul_le_mul hnzsq (Real.exp_le_exp.mpr harg) (Real.exp_nonneg _) (by positivity)
      _ = M ^ 2 / (n : ℝ) * Real.exp (2 * M) := rfl
  have hstep2 : ‖Complex.exp w - Complex.exp L‖ ≤ Real.exp ‖L‖ * δ * Real.exp 1 := by
    have h1 : Complex.exp w - Complex.exp L = Complex.exp L * (Complex.exp (w - L) - 1) := by
      rw [Complex.exp_sub]
      field_simp
    rw [h1, norm_mul]
    have h2 : ‖Complex.exp (w - L) - 1‖ ≤ ‖w - L‖ * Real.exp ‖w - L‖ := by
      have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp (w - L) 1
      simpa [Finset.sum_range_one] using hh
    have h3 : Real.exp ‖w - L‖ ≤ Real.exp 1 := Real.exp_le_exp.mpr (hwL.le.trans hδle1)
    calc ‖Complex.exp L‖ * ‖Complex.exp (w - L) - 1‖
        ≤ Real.exp ‖L‖ * (‖w - L‖ * Real.exp ‖w - L‖) :=
          mul_le_mul (Complex.norm_exp_le_exp_norm L) h2 (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ Real.exp ‖L‖ * (δ * Real.exp 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          exact mul_le_mul hwL.le h3 (Real.exp_nonneg _) hδpos.le
      _ = Real.exp ‖L‖ * δ * Real.exp 1 := by ring
  have hlast : Real.exp ‖L‖ * δ * Real.exp 1 ≤ eps / 2 := by
    have h1 : Real.exp ‖L‖ * δ * Real.exp 1 ≤
        Real.exp ‖L‖ * (eps / (2 * Real.exp (‖L‖ + 1))) * Real.exp 1 := by
      gcongr
    have h2 : Real.exp ‖L‖ * (eps / (2 * Real.exp (‖L‖ + 1))) * Real.exp 1 = eps / 2 := by
      have he : Real.exp ‖L‖ * Real.exp 1 = Real.exp (‖L‖ + 1) := (Real.exp_add ‖L‖ 1).symm
      have hne : Real.exp (‖L‖ + 1) ≠ 0 := (Real.exp_pos _).ne'
      rw [mul_assoc, mul_comm (eps / (2 * Real.exp (‖L‖ + 1))), ← mul_assoc, he]
      field_simp
    exact h1.trans_eq h2
  rw [dist_eq_norm, norm_sub_rev]
  have hsplit : φ n x ^ n - Complex.exp L =
      (φ n x ^ n - Complex.exp w) + (Complex.exp w - Complex.exp L) := by ring
  calc ‖φ n x ^ n - Complex.exp L‖
      = ‖(φ n x ^ n - Complex.exp w) + (Complex.exp w - Complex.exp L)‖ := by rw [hsplit]
    _ ≤ ‖φ n x ^ n - Complex.exp w‖ + ‖Complex.exp w - Complex.exp L‖ := norm_add_le _ _
    _ ≤ M ^ 2 / (n : ℝ) * Real.exp (2 * M) + Real.exp ‖L‖ * δ * Real.exp 1 :=
        add_le_add hstep1 hstep2
    _ < eps / 2 + eps / 2 := add_lt_add_of_lt_of_le (by
        have heq : M ^ 2 * Real.exp (2 * M) / (n : ℝ) = M ^ 2 / (n : ℝ) * Real.exp (2 * M) := by
          ring
        rw [← heq]; exact hsmall) hlast
    _ = eps := by ring

/-- 连续映射保持「对参数一致」的收敛（极限是常值族时）。 -/
theorem countState_tendstoUniformlyOn_comp_continuousAt {α β γ : Type*} [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {S : Set α} {q : ℕ → α → β} {x₀ : β}
    (hq : TendstoUniformlyOn q (fun _ => x₀) atTop S) {F : β → γ}
    (hF : ContinuousAt F x₀) :
    TendstoUniformlyOn (fun n x => F (q n x)) (fun _ => F x₀) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hq ⊢
  intro eps heps
  rcases Metric.continuousAt_iff.mp hF eps heps with ⟨δ, hδpos, hδ⟩
  filter_upwards [hq δ hδpos] with n hn x hx
  rw [dist_comm]
  exact hδ (x := q n x) ((dist_comm _ _).trans_lt (hn x hx))

/-! ### 标量方向的一致三角阵特征函数极限 -/

/-- 对固定方向 `t`，
一维三角阵的 `n (φₙ - 1)` 在 `S` 上一致收敛。
证明采用 `bounded_triangular_charFun_pow_tendsto` 的方法，
只是把每个 `Tendsto` 换成 `TendstoUniformlyOn`；
关键的 `charFun_centered_bounded_remainder` 界与分布无关，
所以余项的一致控制不需要 `S` 的任何紧性。 -/
theorem countState_tendstoUniformlyOn_nat_mul_charFun_sub_one
    {Ω α : Type*} [MeasurableSpace Ω] {S : Set α}
    (P : ℕ → α → Measure Ω) [∀ n x, IsProbabilityMeasure (P n x)]
    (X : ℕ → α → Ω → ℝ) (hX : ∀ n x, Measurable (X n x)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n x, ∀ᵐ y ∂P n x, |X n x y| ≤ B)
    (h0 : ∀ n x, ∫ y, X n x y ∂P n x = 0)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) {a : ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * u n ^ 2) atTop (𝓝 a))
    {v : ℝ}
    (hv : TendstoUniformlyOn (fun n x => ∫ y, X n x y ^ 2 ∂P n x) (fun _ => v) atTop S) :
    TendstoUniformlyOn
      (fun (n : ℕ) x => (n : ℂ) * (charFun ((P n x).map (X n x)) (u n) - 1))
      (fun _ => - (a : ℂ) * v / 2) atTop S := by
  have hrate : Tendsto
      (fun n : ℕ => ((n : ℝ) * u n ^ 2) * |u n| * B ^ 3 * Real.exp (|u n| * B)) atTop (𝓝 0) := by
    have h := (((ha.mul hu.abs).mul_const (B ^ 3)).mul
      (Real.continuous_exp.tendsto _ |>.comp (hu.abs.mul_const B)))
    simpa using h
  -- 立方余项的一致控制
  have he : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S,
      ‖(n : ℂ) * (charFun ((P n x).map (X n x)) (u n) -
        (1 - (u n : ℂ) ^ 2 * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2))‖ ≤
      ((n : ℝ) * u n ^ 2) * |u n| * B ^ 3 * Real.exp (|u n| * B) := by
    filter_upwards [] with n x _
    have hh := charFun_centered_bounded_remainder (P n x) (X n x) (hX n x) hB (hb n x) (h0 n x) (u n)
    calc ‖(n : ℂ) * (charFun ((P n x).map (X n x)) (u n) -
          (1 - (u n : ℂ) ^ 2 * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2))‖
        = (n : ℝ) * ‖charFun ((P n x).map (X n x)) (u n) -
          (1 - (u n : ℂ) ^ 2 * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2)‖ := by
          simp only [norm_mul, Complex.norm_natCast]
      _ ≤ (n : ℝ) * (|u n| ^ 3 * B ^ 3 * Real.exp (|u n| * B)) :=
          mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)
      _ = ((n : ℝ) * u n ^ 2) * |u n| * B ^ 3 * Real.exp (|u n| * B) := by
          rw [pow_succ, sq_abs]; ring
  -- 主项的实形式一致极限
  have hreal : TendstoUniformlyOn
      (fun (n : ℕ) x => ((n : ℝ) * u n ^ 2) * (∫ y, X n x y ^ 2 ∂P n x))
      (fun _ => a * v) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hv ⊢
    intro eps heps
    have hden : 0 < 2 * (|v| + |a| + 1) := by positivity
    set η : ℝ := eps / (2 * (|v| + |a| + 1)) with hη
    have hηpos : 0 < η := by positivity
    have hc : ∀ᶠ n : ℕ in atTop, |(n : ℝ) * u n ^ 2 - a| < η := by
      have := Metric.tendsto_nhds.mp ha η hηpos
      filter_upwards [this] with n hn
      rwa [Real.dist_eq] at hn
    have hc' : ∀ᶠ n : ℕ in atTop, |(n : ℝ) * u n ^ 2| ≤ |a| + 1 := by
      have := Metric.tendsto_nhds.mp ha 1 one_pos
      filter_upwards [this] with n hn
      rw [Real.dist_eq] at hn
      calc |(n : ℝ) * u n ^ 2| = |a + ((n : ℝ) * u n ^ 2 - a)| := by ring_nf
        _ ≤ |a| + |(n : ℝ) * u n ^ 2 - a| := abs_add_le _ _
        _ ≤ |a| + 1 := by linarith [hn]
    have hV : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, |(∫ y, X n x y ^ 2 ∂P n x) - v| < η := by
      filter_upwards [hv η hηpos] with n hn x hx
      have := hn x hx
      rwa [Real.dist_eq, abs_sub_comm] at this
    have hVb : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, |(∫ y, X n x y ^ 2 ∂P n x)| ≤ |v| + 1 := by
      filter_upwards [hv 1 one_pos] with n hn x hx
      have h1 := hn x hx
      rw [Real.dist_eq, abs_sub_comm] at h1
      have h2 : |v + ((∫ y, X n x y ^ 2 ∂P n x) - v)| ≤
          |v| + |(∫ y, X n x y ^ 2 ∂P n x) - v| := abs_add_le _ _
      have h3 : v + ((∫ y, X n x y ^ 2 ∂P n x) - v) = (∫ y, X n x y ^ 2 ∂P n x) := by ring
      rw [h3] at h2
      linarith [h1]
    filter_upwards [hc, hc', hV, hVb] with n h1 h2 h3 h4 x hx
    rw [Real.dist_eq, abs_sub_comm]
    have hVn := h3 x hx
    have hVbn := h4 x hx
    have hkey : |((n : ℝ) * u n ^ 2) * (∫ y, X n x y ^ 2 ∂P n x) - a * v| ≤
        η * (|v| + |a| + 1) := by
      have hsplit : ((n : ℝ) * u n ^ 2) * (∫ y, X n x y ^ 2 ∂P n x) - a * v =
          (((n : ℝ) * u n ^ 2) - a) * (∫ y, X n x y ^ 2 ∂P n x) +
            a * ((∫ y, X n x y ^ 2 ∂P n x) - v) := by ring
      rw [hsplit]
      calc |(((n : ℝ) * u n ^ 2) - a) * (∫ y, X n x y ^ 2 ∂P n x) +
            a * ((∫ y, X n x y ^ 2 ∂P n x) - v)|
          ≤ |(((n : ℝ) * u n ^ 2) - a) * (∫ y, X n x y ^ 2 ∂P n x)| +
            |a * ((∫ y, X n x y ^ 2 ∂P n x) - v)| := abs_add_le _ _
        _ = |((n : ℝ) * u n ^ 2) - a| * |(∫ y, X n x y ^ 2 ∂P n x)| +
            |a| * |(∫ y, X n x y ^ 2 ∂P n x) - v| := by rw [abs_mul, abs_mul]
        _ ≤ η * (|v| + 1) + |a| * η := by
            gcongr
        _ ≤ η * (|v| + |a| + 1) := by nlinarith [hηpos.le, abs_nonneg a, abs_nonneg v]
    have hfin : η * (|v| + |a| + 1) < eps := by
      rw [hη]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [abs_nonneg v, abs_nonneg a, heps]
    exact lt_of_le_of_lt hkey hfin
  -- 转成复数形式
  have hm : TendstoUniformlyOn
      (fun (n : ℕ) x => - ((n : ℂ) * (u n : ℂ) ^ 2) * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2)
      (fun _ => - (a : ℂ) * v / 2) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hreal ⊢
    intro eps heps
    filter_upwards [hreal eps heps] with n hn x hx
    have h := hn x hx
    rw [Real.dist_eq] at h
    rw [dist_eq_norm]
    have heq : - (a : ℂ) * v / 2 -
          (- ((n : ℂ) * (u n : ℂ) ^ 2) * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2) =
        ((((n : ℝ) * u n ^ 2) * (∫ y, X n x y ^ 2 ∂P n x) - a * v : ℝ) : ℂ) / 2 := by
      push_cast
      ring
    rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    linarith
  -- 合并
  rw [Metric.tendstoUniformlyOn_iff] at hm ⊢
  intro eps heps
  filter_upwards [he, hrate.eventually (isOpen_Iio.mem_nhds (half_pos heps)),
      hm (eps / 2) (half_pos heps)] with n hne hrate_n hnm x hx
  have hEn := hne x hx
  have hM := hnm x hx
  rw [dist_eq_norm]
  have hsplit : (n : ℂ) * (charFun ((P n x).map (X n x)) (u n) - 1) =
      (n : ℂ) * (charFun ((P n x).map (X n x)) (u n) -
        (1 - (u n : ℂ) ^ 2 * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2)) +
      (- ((n : ℂ) * (u n : ℂ) ^ 2) * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2) := by ring
  have hmain : ‖- (a : ℂ) * v / 2 -
      (- ((n : ℂ) * (u n : ℂ) ^ 2) * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2)‖ < eps / 2 := by
    rw [dist_eq_norm] at hM
    exact hM
  calc ‖- (a : ℂ) * v / 2 - (n : ℂ) * (charFun ((P n x).map (X n x)) (u n) - 1)‖
      = ‖(- (a : ℂ) * v / 2 -
          (- ((n : ℂ) * (u n : ℂ) ^ 2) * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2)) +
          ((- ((n : ℂ) * (u n : ℂ) ^ 2) * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2) -
          (n : ℂ) * (charFun ((P n x).map (X n x)) (u n) - 1))‖ := by
        rw [hsplit]; ring_nf
    _ ≤ ‖- (a : ℂ) * v / 2 -
          (- ((n : ℂ) * (u n : ℂ) ^ 2) * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2)‖ +
        ‖(- ((n : ℂ) * (u n : ℂ) ^ 2) * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2) -
          (n : ℂ) * (charFun ((P n x).map (X n x)) (u n) - 1)‖ := norm_add_le _ _
    _ < eps / 2 + eps / 2 := by
        refine add_lt_add_of_lt_of_le hmain ?_
        have hneg : ((- ((n : ℂ) * (u n : ℂ) ^ 2) * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2) -
            (n : ℂ) * (charFun ((P n x).map (X n x)) (u n) - 1)) =
            -((n : ℂ) * (charFun ((P n x).map (X n x)) (u n) -
              (1 - (u n : ℂ) ^ 2 * ((∫ y, X n x y ^ 2 ∂P n x : ℝ) : ℂ) / 2))) := by
          ring
        rw [hneg, norm_neg]
        exact hEn.trans hrate_n.le
    _ = eps := by ring

/-! ### 计数协方差算子的二次型与一致二阶矩

第 2 段的后半部分把上面的抽象引擎接到真实的 categorical 计数实验上。
需要三类输入：(i) 中心化示性向量的方向二阶矩等于计数协方差算子的二次型；
(ii) 该二次型对参数连续；(iii) 局部替代 `q_{n,h}` 对 `h ∈ H` 一致趋于 `q₀`（第 1 段）。
三者合起来给出引擎所需的**一致**二阶矩收敛。 -/

/-- 中心化示性向量的二阶矩算子就是计数协方差算子。
-/
theorem countStateCenteredIndicator_secondMoment_operator
    (q : CategoricalParameter d) :
    secondMoment (categoricalCenteredIndicator q)
        (categoricalLaw_memLp q (categoricalCenteredIndicator q) 2) =
      categoricalCountCovarianceOperator q := by
  apply (operatorMatrix d).injective
  rw [categoricalCenteredIndicator_secondMoment]
  change categoricalCovariance (q.val.ofLp) =
    (operatorMatrix d) ((operatorMatrix d).symm (categoricalCovariance q.val.ofLp))
  rw [(operatorMatrix d).apply_symm_apply]

/-- 中心化示性向量沿方向 `t` 的二阶矩等于计数协方差算子的二次型。
这条恒等式**对每个** `q` 成立，因此不需要任何内点性/紧性假设。 -/
theorem countStateCenteredIndicator_secondMoment_quadratic
    (q : CategoricalParameter d) (t : E d) :
    (∫ a, ⟪categoricalCenteredIndicator q a, t⟫ ^ 2 ∂categoricalLaw q) =
      ⟪t, categoricalCountCovarianceOperator q t⟫ := by
  rw [← secondMoment_quadratic (categoricalCenteredIndicator q)
      (categoricalLaw_memLp q (categoricalCenteredIndicator q) 2) t,
    countStateCenteredIndicator_secondMoment_operator]

/-- 计数协方差算子的二次型对参数连续。 -/
theorem countStateCovarianceOperator_quadratic_continuous (t : E d) :
    Continuous (fun q : CategoricalParameter d =>
      ⟪t, categoricalCountCovarianceOperator q t⟫) := by
  unfold categoricalCountCovarianceOperator categoricalCovariance
  fun_prop

/-- **一致二阶矩收敛**：局部替代 `q_{n,h}` 下的一维二阶矩对 `h ∈ H` 一致收敛到
中心参数处协方差算子的二次型。这是 `eq:multinomial-state-limit` 中
「covariance is `λ_n Σ_{π_{θ₀+σ_n h}} → λ Σ_{π₀}`」的一致版本。 -/
theorem countStateCenteredIndicator_secondMoment_tendstoUniformlyOn
    (q₀ : CategoricalParameter d) {H : Set (E d)}
    (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop) (t : E d) :
    TendstoUniformlyOn
      (fun n (h : E d) => ∫ a, ⟪categoricalCenteredIndicator
          (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) a, t⟫ ^ 2
          ∂categoricalLaw (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h))
      (fun _ => ⟪t, categoricalCountCovarianceOperator q₀ t⟫) atTop H := by
  have hσsq : Tendsto (fun n : ℕ => dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) :=
    dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ
  have hσ : Tendsto (fun n : ℕ => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hσsq
  have hq := countStateLocalParameter_tendstoUniformlyOn q₀ hH hσ
  have hcont := countStateCovarianceOperator_quadratic_continuous (d := d) t
  refine (countState_tendstoUniformlyOn_comp_continuousAt hq hcont.continuousAt).congr ?_
  filter_upwards [] with n
  intro h _
  exact (countStateCenteredIndicator_secondMoment_quadratic _ t).symm

/-! ### 计数状态统计量、平移恒等式与特征函数

原文 `eq:multinomial-state-limit` 的统计量是 `γₙ(Cₙ − nπ₀)`，**数据来自**
`θ₀ + σₙ h`（即 `q_{n,h} = π_{θ₀+σₙ h}`）。因此本文件把「数据参数」与
「中心参数」分开记为 `qData` 与 `qCenter`；`qCenter = qData` 时是纯中心化三角阵，
`qCenter = q₀` 时就是原文的统计量，两者之差是一个确定性平移。 -/

/-- 计数状态统计量 `c • (Cₙ − n q_center)`，定义在数据集上。 -/
def countStateVector (qCenter : CategoricalParameter d) (c : ℝ) (n : ℕ)
    (S : Dataset (Option (Fin d)) n) : E d :=
  c • (categoricalCountVector S - (n : ℝ) • qCenter.val)

/-- 上者的分布：数据来自 `iid(categoricalLaw qData)`。 -/
def countStateLaw (qData qCenter : CategoricalParameter d) (c : ℝ) (n : ℕ) :
    ProbabilityMeasure (E d) :=
  ⟨(iidLaw (categoricalLaw qData) n).map (countStateVector qCenter c n),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance⟩

/-- Restore the baseline coordinate of a free count vector. The target is
exactly the zero-sum half-L¹ space used by the manuscript. -/
def countStateCenteredEmbedding (x : E d) : CountChannelCentered (Option (Fin d)) :=
  ⟨fun a => a.elim (-∑ i, x i) (fun i => x i), by simp [Fintype.sum_option]⟩

/-- Restoring the baseline coordinate commutes with independent noise
addition in the full count space. -/
@[simp] theorem countStateCenteredEmbedding_add (x y : E d) :
    countStateCenteredEmbedding (x + y) =
      countStateCenteredEmbedding x + countStateCenteredEmbedding y := by
  apply Subtype.ext
  funext i
  cases i with
  | none =>
      change -(∑ i, (x i + y i)) = -(∑ i, x i) + -(∑ i, y i)
      rw [Finset.sum_add_distrib, neg_add_rev, add_comm]
  | some i => rfl

/-- Restoring the baseline coordinate also preserves scalar multiplication,
so shrinking a free direction shrinks the original half-L¹ window. -/
@[simp] theorem countStateCenteredEmbedding_smul (c : ℝ) (x : E d) :
    countStateCenteredEmbedding (c • x) = c • countStateCenteredEmbedding x := by
  apply Subtype.ext
  funext i
  cases i with
  | none =>
      change -(∑ i, c * x i) = c * -(∑ i, x i)
      rw [← Finset.mul_sum, mul_neg]
  | some i => rfl

/-- The restored distance is the half-L¹ distance, including the baseline
coordinate; it is not silently identified with the Euclidean norm. -/
theorem countStateCenteredEmbedding_dist (x y : E d) :
    dist (countStateCenteredEmbedding x) (countStateCenteredEmbedding y) =
      (1 / 2 : ℝ) * (|∑ i, (x i - y i)| + ∑ i, |x i - y i|) := by
  rw [CountChannelCentered.dist_eq_halfL1]
  simp only [halfL1, countStateCenteredEmbedding, Fintype.sum_option, Option.elim_none,
    Option.elim_some, Finset.sum_sub_distrib]
  congr 2
  rw [show -(∑ i, x i) - -(∑ i, y i) = -((∑ i, x i) - ∑ i, y i) by ring, abs_neg]

/-- A finite Lipschitz bound is sufficient to transport the count CLT and
uniform tests. The exact privacy sensitivity is proved separately. -/
theorem countStateCenteredEmbedding_lipschitz :
    LipschitzWith (d : ℝ≥0) (countStateCenteredEmbedding (d := d)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [countStateCenteredEmbedding_dist]
  have hs : |∑ i, (x i - y i)| ≤ ∑ i, |x i - y i| := Finset.abs_sum_le_sum_abs _ _
  have hb : (∑ i, |x i - y i|) ≤ (d : ℝ) * dist x y := by
    calc (∑ i, |x i - y i|) ≤ ∑ _i : Fin d, ‖x - y‖ := by
          apply Finset.sum_le_sum
          intro i _
          have hc := PiLp.norm_apply_le (x - y) i
          change ‖x i - y i‖ ≤ ‖x - y‖ at hc
          simpa only [Real.norm_eq_abs] using hc
      _ = (d : ℝ) * dist x y := by simp [dist_eq_norm]
  simpa only [NNReal.coe_natCast] using (show
    (1 / 2 : ℝ) * (|∑ i, (x i - y i)| + ∑ i, |x i - y i|) ≤
      (d : ℝ) * dist x y by linarith)

theorem countStateCenteredEmbedding_measurable :
    Measurable (countStateCenteredEmbedding (d := d)) :=
  countStateCenteredEmbedding_lipschitz.continuous.measurable

/-- The baseline-restoring map as a continuous linear map into the original
zero-sum half-L¹ count space. This preserves its actual norm, rather than
identifying the count geometry with Euclidean geometry. -/
def countStateCenteredLinearEmbedding : E d →L[ℝ] CountChannelCentered (Option (Fin d)) where
  toFun := countStateCenteredEmbedding
  map_add' := countStateCenteredEmbedding_add
  map_smul' := countStateCenteredEmbedding_smul
  cont := countStateCenteredEmbedding_lipschitz.continuous

@[simp] theorem countStateCenteredLinearEmbedding_apply (x : E d) :
    countStateCenteredLinearEmbedding x = countStateCenteredEmbedding x := rfl

/-- Free category coordinates and the zero-sum count space are linearly
homeomorphic, with their original (different) norms retained. -/
def countStateCenteredEquiv {d : ℕ} : E d ≃L[ℝ] CountChannelCentered (Option (Fin d)) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := countStateCenteredEmbedding
    invFun := fun y => WithLp.toLp 2 (fun i => y.val (some i))
    left_inv := by intro x; rfl
    right_inv := by
      intro y
      apply Subtype.ext
      funext a
      cases a with
      | some i => rfl
      | none =>
        have hy := (Fintype.sum_option y.val).symm.trans y.property
        change -(∑ i, y.val (some i)) = y.val none
        linarith
    map_add' := countStateCenteredEmbedding_add
    map_smul' := countStateCenteredEmbedding_smul }

@[simp] theorem countStateCenteredEquiv_apply {d : ℕ} (x : E d) :
    countStateCenteredEquiv x = countStateCenteredEmbedding x := rfl

@[simp] theorem countStateCenteredEquiv_symm_apply {d : ℕ}
    (x : CountChannelCentered (Option (Fin d))) :
    countStateCenteredEquiv.symm x = WithLp.toLp 2 (fun i => x.val (some i)) := rfl


/-- The exact full-coordinate matrix of baseline restoration. -/
theorem countStateCenteredEmbedding_val (x : E d) :
    (countStateCenteredEmbedding x).val = categoricalBaselineMatrix d *ᵥ WithLp.ofLp x := by
  rw [categoricalBaselineMatrix_mulVec]
  rfl

/-- A full count readout acts in free coordinates by composing its matrix
with baseline restoration; the count-space norm is left unchanged. -/
theorem countStateCenteredReadout_matrix {m : ℕ} (T : Matrix (Fin m) (Option (Fin d)) ℝ) :
    rectangularOperatorMatrix ((CountChannelCentered.readout T).comp
      countStateCenteredLinearEmbedding) = T * categoricalBaselineMatrix d := by
  ext i j
  rw [rectangularOperatorMatrix_apply]
  simp only [ContinuousLinearMap.comp_apply, countStateCenteredLinearEmbedding_apply,
    CountChannelCentered.readout_apply, EuclideanSpace.inner_basisFun_real,
    WithLp.ofLp_toLp, countStateCenteredEmbedding_val, Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

/-- Exact identity on every dataset, including n = 0 and zero query scale. -/
theorem countStateCenteredEmbedding_countStateVector (q : CategoricalParameter d)
    (c : ℝ) (n : ℕ) (S : Dataset (Option (Fin d)) n) :
    (countStateCenteredEmbedding (countStateVector q c n S)).val =
      countChannelQuery c (categoricalWeight q.val) S := by
  have hsome : ∀ i : Fin d,
      (countStateCenteredEmbedding (countStateVector q c n S)).val (some i) =
        countChannelQuery c (categoricalWeight q.val) S (some i) := by
    intro i
    rfl
  have hleft := (countStateCenteredEmbedding (countStateVector q c n S)).property
  have hright := countChannelQuery_mem_countChannelCentered c (categoricalWeight q.val)
    (categoricalWeight_sum q.val) S
  funext a
  cases a with
  | some i => exact hsome i
  | none =>
      have hleft' := (Fintype.sum_option
        (countStateCenteredEmbedding (countStateVector q c n S)).val).symm.trans hleft
      have hright' := (Fintype.sum_option
        (countChannelQuery c (categoricalWeight q.val) S)).symm.trans hright
      have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
        (fun i _ => hsome i)
      linarith only [hleft', hright', hsum]

/-- Exact one-record sensitivity in the original zero-sum half-L¹ metric. -/
theorem countStateCenteredEmbedding_adjacent_dist (q : CategoricalParameter d)
    (c : ℝ) {n : ℕ} {S T : Dataset (Option (Fin d)) n} (hST : Adjacent S T) :
    dist (countStateCenteredEmbedding (countStateVector q c n S))
      (countStateCenteredEmbedding (countStateVector q c n T)) = |c| := by
  rw [Subtype.dist_eq, countStateCenteredEmbedding_countStateVector,
    countStateCenteredEmbedding_countStateVector]
  exact dist_countChannelQuery_of_adjacent c (categoricalWeight q.val) hST

/-- **平移恒等式**：中心从 `qData` 换到 `qCenter` 只差一个确定性平移
`(c n) • (qData − qCenter)`。这正是原文把「均值 `τₙ(π_{θ₀+σₙh} − π₀)`」
与「中心化 CLT」分开处理的代数内容。 -/
theorem countStateVector_center_eq (qData qCenter : CategoricalParameter d)
    (c : ℝ) (n : ℕ) (S : Dataset (Option (Fin d)) n) :
    countStateVector qCenter c n S =
      countStateVector qData c n S + (c * (n : ℝ)) • (qData.val - qCenter.val) := by
  rw [countStateVector, countStateVector]
  have h : (c * (n : ℝ)) • (qData.val - qCenter.val) =
      c • ((n : ℝ) • qData.val - (n : ℝ) • qCenter.val) := by
    rw [mul_smul, smul_sub]
  rw [h, ← smul_add]
  congr 1
  abel

/-- 分布层面的平移恒等式。 -/
theorem countStateLaw_center_eq (qData qCenter : CategoricalParameter d)
    (c : ℝ) (n : ℕ) :
    (countStateLaw qData qCenter c n : Measure (E d)) =
      (countStateLaw qData qData c n : Measure (E d)).map
        (· + (c * (n : ℝ)) • (qData.val - qCenter.val)) := by
  change (iidLaw (categoricalLaw qData) n).map (countStateVector qCenter c n) =
    Measure.map (fun x : E d => x + (c * (n : ℝ)) • (qData.val - qCenter.val))
      ((iidLaw (categoricalLaw qData) n).map (countStateVector qData c n))
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [] with S
  simp only [Function.comp_apply]
  exact countStateVector_center_eq qData qCenter c n S

/-- `qCenter = qData` 时的状态律就是 `vectorIIDSumLaw`（中心化示性向量之和）。 -/
theorem countStateLaw_self (q : CategoricalParameter d) (c : ℝ) (n : ℕ) :
    countStateLaw q q c n =
      vectorIIDSumLaw (categoricalLaw q) (categoricalCenteredIndicator q)
        (measurable_of_countable _) n c := by
  apply Subtype.ext
  apply Measure.map_congr
  filter_upwards [] with S
  simp only [countStateLaw, vectorIIDSumLaw, countStateVector,
    categoricalCenteredIndicator]
  rw [Finset.sum_sub_distrib, ← categoricalCountVector_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- 中心化状态律的特征函数：逐方向就是三角阵那一行的特征函数的 `n` 次幂。 -/
theorem charFun_countStateLaw_self (q : CategoricalParameter d) (c : ℝ) (n : ℕ)
    (t : E d) :
    charFun (countStateLaw q q c n : Measure (E d)) t =
      (charFun ((categoricalLaw q).map (fun a => ⟪categoricalCenteredIndicator q a, t⟫)) c) ^ n := by
  rw [countStateLaw_self]
  exact vectorIIDSumLaw_charFun (categoricalLaw q) (categoricalCenteredIndicator q)
    (measurable_of_countable _) n c t

/-- 一般中心参数下的特征函数 = 中心化特征函数 × 确定性相位因子。 -/
theorem charFun_countStateLaw_shift (qData qCenter : CategoricalParameter d)
    (c : ℝ) (n : ℕ) (t : E d) :
    charFun (countStateLaw qData qCenter c n : Measure (E d)) t =
      charFun (countStateLaw qData qData c n : Measure (E d)) t *
        Complex.exp ((⟪(c * (n : ℝ)) • (qData.val - qCenter.val), t⟫ : ℝ) * Complex.I) := by
  rw [countStateLaw_center_eq, charFun_map_add_const]

/-! ### 一致相位因子与 `exp` 的一致连续性 -/

/-- `exp` 的差界：`‖eᵃ − eᵇ‖ ≤ ‖a−b‖ · exp(‖a−b‖ + ‖b‖)`。 -/
theorem countStateNorm_cexp_sub_cexp_le (a b : ℂ) :
    ‖Complex.exp a - Complex.exp b‖ ≤ ‖a - b‖ * Real.exp (‖a - b‖ + ‖b‖) := by
  have h1 : Complex.exp a - Complex.exp b = Complex.exp b * (Complex.exp (a - b) - 1) := by
    rw [Complex.exp_sub]
    field_simp
  rw [h1, norm_mul]
  have h2 : ‖Complex.exp (a - b) - 1‖ ≤ ‖a - b‖ * Real.exp ‖a - b‖ := by
    have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp (a - b) 1
    simpa [Finset.sum_range_one] using hh
  calc ‖Complex.exp b‖ * ‖Complex.exp (a - b) - 1‖
      ≤ Real.exp ‖b‖ * (‖a - b‖ * Real.exp ‖a - b‖) :=
        mul_le_mul (Complex.norm_exp_le_exp_norm b) h2 (norm_nonneg _) (Real.exp_nonneg _)
    _ = ‖a - b‖ * Real.exp (‖a - b‖ + ‖b‖) := by
        rw [Real.exp_add]; ring

/-- `exp` 保持「对参数一致」的收敛，**极限族允许非常值**，
只要两个族在 `S` 上一致有界。 -/
theorem countState_tendstoUniformlyOn_cexp {α : Type*} {S : Set α} {z : ℕ → α → ℂ} {z₀ : α → ℂ}
    (hz : TendstoUniformlyOn z z₀ atTop S) {M : ℝ}
    (hz₀ : ∀ x ∈ S, ‖z₀ x‖ ≤ M)
    (hzM : ∀ᶠ n in atTop, ∀ x ∈ S, ‖z n x‖ ≤ M) :
    TendstoUniformlyOn (fun n x => Complex.exp (z n x)) (fun x => Complex.exp (z₀ x)) atTop S := by
  set M' : ℝ := max M 1 with hM'
  have hM'1 : 1 ≤ M' := le_max_right _ _
  have hz₀' : ∀ x ∈ S, ‖z₀ x‖ ≤ M' := fun x hx => (hz₀ x hx).trans (le_max_left _ _)
  have hzM' : ∀ᶠ n in atTop, ∀ x ∈ S, ‖z n x‖ ≤ M' :=
    hzM.mono fun n hn x hx => (hn x hx).trans (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hz ⊢
  intro eps heps
  set δ : ℝ := min (eps / (2 * Real.exp (1 + 2 * M'))) 1 with hδdef
  have hδpos : 0 < δ := lt_min (by positivity) one_pos
  have hδle1 : δ ≤ 1 := min_le_right _ _
  have hδ : δ ≤ eps / (2 * Real.exp (1 + 2 * M')) := min_le_left _ _
  filter_upwards [hz δ hδpos, hzM'] with n hn hnM x hx
  rw [dist_eq_norm]
  have hdiff : ‖z₀ x - z n x‖ < δ := by
    have := hn x hx
    rwa [dist_eq_norm] at this
  calc ‖Complex.exp (z₀ x) - Complex.exp (z n x)‖
      ≤ ‖z₀ x - z n x‖ * Real.exp (‖z₀ x - z n x‖ + ‖z n x‖) := countStateNorm_cexp_sub_cexp_le _ _
    _ ≤ δ * Real.exp (1 + 2 * M') := by
        refine mul_le_mul hdiff.le ?_ (Real.exp_nonneg _) hδpos.le
        refine Real.exp_le_exp.mpr ?_
        linarith [hdiff.le, hz₀' x hx, hnM x hx, hM'1]
    _ ≤ (eps / (2 * Real.exp (1 + 2 * M'))) * Real.exp (1 + 2 * M') :=
        mul_le_mul_of_nonneg_right hδ (Real.exp_nonneg _)
    _ = eps / 2 := by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (Real.exp_ne_zero _)]
    _ < eps := by linarith

/-- **一致相位因子**：`exp (i ⟪(τₙσₙ) • h, t⟫)` 对 `h ∈ H` 一致收敛到
`exp (i ⟪L • h, t⟫)`，其中 `L` 是尺度极限 `τₙσₙ → L`。
这是均值一致收敛的「常数模数」版本，
也是把「均值平移」与「中心化 CLT」拼起来时唯一需要的相位信息。 -/
theorem countState_tendstoUniformlyOn_cexp_phase
    {H : Set (E d)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    {L : ℝ}
    (hscale : Tendsto
      (fun n : ℕ => dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 L))
    (t : E d) :
    TendstoUniformlyOn
      (fun n (h : E d) => Complex.exp
        (((⟪(dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) • h, t⟫ : ℝ) : ℂ) *
          Complex.I))
      (fun h => Complex.exp
        (((⟪L • h, t⟫ : ℝ) : ℂ) * Complex.I)) atTop H := by
  obtain ⟨R, hR⟩ := hH
  have hR' : ∀ h ∈ H, ‖h‖ ≤ max R 0 := fun h hh => (hR h hh).trans (le_max_left _ _)
  set M : ℝ := (|L| + 1) * max R 0 * ‖t‖ with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine countState_tendstoUniformlyOn_cexp (M := M) ?_ ?_ ?_
  · rw [Metric.tendstoUniformlyOn_iff]
    intro eps heps
    have hrate : Tendsto (fun n : ℕ =>
        |dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n)) - L| * (max R 0 * ‖t‖))
        atTop (𝓝 0) := by
      simpa using ((hscale.sub_const L).abs.mul_const (max R 0 * ‖t‖))
    filter_upwards [hrate.eventually (gt_mem_nhds heps)] with n hn x hx
    rw [dist_eq_norm, norm_sub_rev]
    have hinner : (⟪(dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) • x, t⟫ : ℝ) -
        ⟪L • x, t⟫ =
        (dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n)) - L) * ⟪x, t⟫ := by
      rw [← inner_sub_left, ← sub_smul, inner_smul_left]
      simp only [starRingEnd_apply, star_trivial, sub_mul]
    have hsub : ((⟪(dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) • x, t⟫ : ℝ) : ℂ) -
        ((⟪L • x, t⟫ : ℝ) : ℂ) =
        (((dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n)) - L) * ⟪x, t⟫ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, hinner]
    have hmul : ((⟪(dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) • x, t⟫ : ℝ) : ℂ) *
          Complex.I - ((⟪L • x, t⟫ : ℝ) : ℂ) * Complex.I =
        (((dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n)) - L) * ⟪x, t⟫ : ℝ) : ℂ) *
          Complex.I := by
      rw [← sub_mul, hsub]
    rw [hmul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hn
    exact (abs_real_inner_le_norm x t).trans
      (mul_le_mul_of_nonneg_right (hR' x hx) (norm_nonneg t))
  · intro x hx
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    calc |⟪L • x, t⟫| ≤ ‖L • x‖ * ‖t‖ := abs_real_inner_le_norm _ _
      _ = |L| * ‖x‖ * ‖t‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|L| + 1) * max R 0 * ‖t‖ := by
          have h1 : |L| ≤ |L| + 1 := by linarith
          have h2 : ‖x‖ ≤ max R 0 := hR' x hx
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (norm_nonneg x) (by positivity)) (norm_nonneg t)
  · have hbound_c : ∀ᶠ n : ℕ in atTop,
        |dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))| ≤ |L| + 1 := by
      have h1 := (Metric.tendsto_nhds.mp hscale) 1 one_pos
      filter_upwards [h1] with n hn
      rw [Real.dist_eq] at hn
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hn
      rw [abs_le]
      constructor <;> linarith [le_abs_self L, neg_abs_le L]
    filter_upwards [hbound_c] with n hn x hx
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    calc |⟪(dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) • x, t⟫|
        ≤ ‖(dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) • x‖ * ‖t‖ :=
          abs_real_inner_le_norm _ _
      _ = |dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))| * ‖x‖ * ‖t‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|L| + 1) * max R 0 * ‖t‖ := by
          gcongr
          exact hR' x hx

/-! ### 固定方向的一致特征函数极限（中心化统计量） -/

/-- 引擎 + 一致二阶矩 + 一致有界包络：中心化统计量
`γₙ (Cₙ − n q_{n,h})` 在固定方向 `t` 上的 `n(φₙ − 1)` 对 `h ∈ H` 一致收敛。 -/
theorem countState_tendstoUniformlyOn_nat_mul_charFun_centered_sub_one
    (q₀ : CategoricalParameter d) (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (t : E d) :
    TendstoUniformlyOn
      (fun (n : ℕ) (h : E d) => (n : ℂ) *
        (charFun ((categoricalLaw (countStateLocalParameter q₀
              (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h)).map
            (fun a => ⟪categoricalCenteredIndicator (countStateLocalParameter q₀
              (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) a, t⟫))
          (dpGamma (ε n) (δ n)) - 1))
      (fun _ => - (lambda_lim : ℂ) * ((‖A.adjoint t‖ ^ 2 : ℝ) : ℂ) / 2) atTop H := by
  have hγ0 : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
    apply countState_tendsto_zero_of_nat_mul_sq_tendsto (fun n => dpGamma (ε n) (δ n))
      (fun n => dpGamma_nonneg (hε n) (hδ n))
    simpa [dpLambda] using hlambda
  have hv := countStateCenteredIndicator_secondMoment_tendstoUniformlyOn q₀ hH ε δ hε hδ hτ t
  have hv' : TendstoUniformlyOn
      (fun n (h : E d) => ∫ a, ⟪categoricalCenteredIndicator (countStateLocalParameter q₀
          (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) a, t⟫ ^ 2
          ∂categoricalLaw (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h))
      (fun _ => ‖A.adjoint t‖ ^ 2) atTop H :=
    hv.congr_right fun _ _ => (hA t).symm
  exact countState_tendstoUniformlyOn_nat_mul_charFun_sub_one
    (P := fun n (h : E d) => categoricalLaw (countStateLocalParameter q₀
      (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h))
    (X := fun n (h : E d) => fun a => ⟪categoricalCenteredIndicator (countStateLocalParameter q₀
      (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) a, t⟫)
    (hX := fun n h => measurable_of_countable _)
    (B := 2 * ‖t‖) (hB := by positivity)
    (hb := fun n h => Filter.Eventually.of_forall fun a =>
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (categoricalCenteredIndicator_norm_le_two _ _) (norm_nonneg t)))
    (h0 := fun n h => by
      have hmem : Integrable (categoricalCenteredIndicator (countStateLocalParameter q₀
          (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h))
          (categoricalLaw (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h)) :=
        (categoricalLaw_memLp _ (categoricalCenteredIndicator _) 2).integrable (by norm_num)
      have hh := (innerSL ℝ t).integral_comp_comm hmem
      simpa only [innerSL_apply_apply, real_inner_comm, categoricalCenteredIndicator_mean,
        inner_zero_left, inner_zero_right] using hh)
    (u := fun n => dpGamma (ε n) (δ n)) hγ0
    (ha := by simpa [dpLambda] using hlambda) hv'

/-! ## 第 2 段：对 `H` 一致的特征函数 CLT（原文 `eq:multinomial-state-limit`）

`eq:multinomial-state-limit` 给出的状态极限是
`γₙ(Cₙ − n π₀) ⇒ √(1+λ) · B h + √λ · G_{π₀}`：
参数图是恒等图（所以 `B = id`），`G_{π₀}` 是协方差为计数协方差算子 `Σ_{π₀}` 的中心 Gauss 向量。
把尺度极限记作 `L := τₙσₙ → L`（在 regime 假设下 `L = √(1+λ)`），
则极限律就是「`stdGaussian` 经 `√λ • A` 推前、再平移 `L • h`」，
其中 `A` 是 `Σ_{π₀} = A ∘ A.adjoint` 的因子（见 `countStateLimitLaw`）。
`charFun_countStateLimitLaw` 给出它的特征函数；
`charFun_countStateLimitLaw_covariance` 把它改写成论文的协方差写法
`exp(−⟪t, λ Σ_{π₀} t⟫/2) · exp(i ⟪L • h, t⟫)`。

**一致性判据。** 固定维数的特征函数证明对 `H` 一致，
即对**每个**固定方向 `t`，特征函数之差在 `H` 上一致趋于 `0`。
`countStateLaw_charFun_tendstoUniformlyOn` 证的正是这条，
`countStateLaw_charFun_sub_tendstoUniformlyOn` 是它的「差」形式（极限为 `0`）。
「对每个有界连续检验函数一致」的判据记为 `countStateUniformTestConvergence`。
本文件证明「检验函数一致 ⇒ 特征函数一致」
（`countState_charFun_tendstoUniformlyOn_of_uniformTest`），
这里不使用反方向的一致 Lévy 连续性定理。 -/

/-- 两个 `ℂ` 值一致收敛族的乘积，在极限族于 `S` 上有界时仍对参数一致。

Mathlib 的 `TendstoUniformlyOn.mul` 只对 `IsUniformGroup`（群值函数）可用，而 `ℂ` 在乘法下
不是群，故这里显式给出。这是把「中心化统计量的一致特征函数极限」与「一致相位因子」
拼成 `γₙ(Cₙ − nπ₀)` 的一致特征函数极限的唯一一步。 -/
theorem countState_tendstoUniformlyOn_mul {α : Type*} {S : Set α}
    {f f' : ℕ → α → ℂ} {g g' : α → ℂ} {C C' : ℝ}
    (hf : TendstoUniformlyOn f g atTop S) (hg : ∀ x ∈ S, ‖g x‖ ≤ C)
    (hf' : TendstoUniformlyOn f' g' atTop S) (hg' : ∀ x ∈ S, ‖g' x‖ ≤ C') :
    TendstoUniformlyOn (fun n x => f n x * f' n x) (fun x => g x * g' x) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hf' ⊢
  intro eps heps
  have hCg : ∀ x ∈ S, ‖g x‖ ≤ max C 0 := fun x hx => (hg x hx).trans (le_max_left _ _)
  have hCg' : ∀ x ∈ S, ‖g' x‖ ≤ max C' 0 := fun x hx => (hg' x hx).trans (le_max_left _ _)
  have hdpos : 0 < min (eps / (2 * (max C' 0 + 1))) 1 := lt_min (by positivity) one_pos
  have hdpos' : 0 < min (eps / (2 * (max C 0 + 1))) 1 := lt_min (by positivity) one_pos
  filter_upwards [hf (min (eps / (2 * (max C' 0 + 1))) 1) hdpos,
    hf' (min (eps / (2 * (max C 0 + 1))) 1) hdpos'] with n hn hn' x hx
  have h1 : ‖f n x - g x‖ < min (eps / (2 * (max C' 0 + 1))) 1 := by
    have hh := hn x hx
    rw [dist_eq_norm] at hh
    rwa [norm_sub_rev] at hh
  have h2 : ‖f' n x - g' x‖ < min (eps / (2 * (max C 0 + 1))) 1 := by
    have hh := hn' x hx
    rw [dist_eq_norm] at hh
    rwa [norm_sub_rev] at hh
  have h1le : ‖f n x - g x‖ ≤ eps / (2 * (max C' 0 + 1)) :=
    h1.le.trans (min_le_left (eps / (2 * (max C' 0 + 1))) 1)
  have h2le : ‖f' n x - g' x‖ ≤ eps / (2 * (max C 0 + 1)) :=
    h2.le.trans (min_le_left (eps / (2 * (max C 0 + 1))) 1)
  have hfn : ‖f n x‖ ≤ max C 0 + 1 := by
    have hle1 : ‖f n x - g x‖ ≤ 1 :=
      h1.le.trans (min_le_right (eps / (2 * (max C' 0 + 1))) 1)
    have heq : f n x = g x + (f n x - g x) := by ring
    calc ‖f n x‖ = ‖g x + (f n x - g x)‖ := congrArg norm heq
      _ ≤ ‖g x‖ + ‖f n x - g x‖ := norm_add_le _ _
      _ ≤ max C 0 + 1 := by linarith [hCg x hx, hle1]
  have heq : f n x * f' n x - g x * g' x =
      f n x * (f' n x - g' x) + (f n x - g x) * g' x := by ring
  rw [dist_comm, dist_eq_norm, heq]
  calc ‖f n x * (f' n x - g' x) + (f n x - g x) * g' x‖
      ≤ ‖f n x‖ * ‖f' n x - g' x‖ + ‖f n x - g x‖ * ‖g' x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    _ ≤ (max C 0 + 1) * (eps / (2 * (max C 0 + 1))) +
          (eps / (2 * (max C' 0 + 1))) * max C' 0 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hfn h2le (norm_nonneg _) (by positivity)
        · exact mul_le_mul h1le (hCg' x hx) (norm_nonneg _) (by positivity)
    _ < eps := by
        have hA : (max C 0 + 1) * (eps / (2 * (max C 0 + 1))) = eps / 2 := by
          have hK : (max C 0 + 1) ≠ 0 := ne_of_gt (by positivity : (0 : ℝ) < max C 0 + 1)
          field_simp
        have hB : (eps / (2 * (max C' 0 + 1))) * max C' 0 < eps / 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (max C' 0 + 1))]
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          nlinarith [heps, le_max_right C' 0]
        linarith

/-- 从「一致收敛」到「差一致趋于零」：`fₙ − f → 0` 对参数一致。
这是把 `countStateLaw_charFun_tendstoUniformlyOn` 写成原文那种「差」形式的包装。 -/
theorem countState_tendstoUniformlyOn_sub_const_of_tendstoUniformlyOn {α : Type*} {S : Set α}
    {f : ℕ → α → ℂ} {g : α → ℂ}
    (hf : TendstoUniformlyOn f g atTop S) :
    TendstoUniformlyOn (fun n x => f n x - g x) (fun _ => 0) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
  intro eps heps
  filter_upwards [hf eps heps] with n hn x hx
  have hh := hn x hx
  rw [dist_eq_norm] at hh
  rw [dist_eq_norm, zero_sub, norm_neg]
  rwa [norm_sub_rev] at hh

/-- 极限律：`stdGaussian` 经 `√λ • A` 推前，再平移 `L • h`。

对应原文 `eq:multinomial-state-limit` 的右端
`√(1+λ) B h + √λ G_{π₀}`，其中 `B = id`、`L = √(1+λ)`（在 regime 假设下），
`A` 是 `Σ_{π₀} = A ∘ A.adjoint` 的因子（见 `charFun_countStateLimitLaw_covariance` 的 `hA`）。 -/
def countStateLimitLaw (A : E d →L[ℝ] E d) (lambda_lim L : ℝ) (h : E d) :
    ProbabilityMeasure (E d) :=
  translatedCategoricalGaussianLaw (Real.sqrt lambda_lim • A) (L • h)

/-- `stdGaussian` 经连续线性映射推前的特征函数。 -/
theorem charFun_countState_stdGaussian_map (B : E d →L[ℝ] E d) (t : E d) :
    charFun ((stdGaussian (E d)).map B) t = Complex.exp (- ‖B.adjoint t‖ ^ 2 / 2) := by
  have he : charFun ((stdGaussian (E d)).map B) t =
      charFun (stdGaussian (E d)) (B.adjoint t) := by
    rw [charFun_apply, charFun_apply, integral_map B.measurable.aemeasurable (by fun_prop)]
    simp only [← ContinuousLinearMap.adjoint_inner_right, RCLike.conj_to_real]
  rw [he, charFun_stdGaussian]

/-- 尺度化线性映射的伴随的范数平方：`‖(c • A)† t‖² = c² ‖A† t‖²`（`0 ≤ c`）。 -/
theorem countStateNorm_adjoint_smul_sq (A : E d →L[ℝ] E d) {c : ℝ} (hc : 0 ≤ c) (t : E d) :
    ‖(c • A).adjoint t‖ ^ 2 = c ^ 2 * ‖A.adjoint t‖ ^ 2 := by
  have hadj : (c • A).adjoint = c • A.adjoint := map_smul (ContinuousLinearMap.adjoint (𝕜 := ℝ)) c A
  rw [hadj, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow]

/-- `countStateLimitLaw` 的特征函数：中心 Gauss 因子 × 均值相位因子。 -/
theorem charFun_countStateLimitLaw (A : E d →L[ℝ] E d) {lambda_lim : ℝ}
    (hlam0 : 0 ≤ lambda_lim) (L : ℝ) (h t : E d) :
    charFun (countStateLimitLaw A lambda_lim L h : Measure (E d)) t =
      Complex.exp (- (lambda_lim : ℂ) * ((‖A.adjoint t‖ ^ 2 : ℝ) : ℂ) / 2) *
        Complex.exp ((⟪L • h, t⟫ : ℝ) * Complex.I) := by
  have hnorm : ‖(Real.sqrt lambda_lim • A).adjoint t‖ ^ 2 = lambda_lim * ‖A.adjoint t‖ ^ 2 := by
    rw [countStateNorm_adjoint_smul_sq A (c := Real.sqrt lambda_lim) (Real.sqrt_nonneg _) t,
      Real.sq_sqrt hlam0]
  have hstd := charFun_countState_stdGaussian_map (Real.sqrt lambda_lim • A) t
  rw [countStateLimitLaw, translatedCategoricalGaussianLaw_coe, charFun_map_const_add, hstd,
    ← Complex.ofReal_pow, hnorm]
  have harg : (- ((lambda_lim * ‖A.adjoint t‖ ^ 2 : ℝ) : ℂ)) / 2 =
      - (lambda_lim : ℂ) * ((‖A.adjoint t‖ ^ 2 : ℝ) : ℂ) / 2 := by
    push_cast
    ring
  rw [harg]

/-- 论文写法：极限律的特征函数是
`exp(−⟪t, λ Σ_{π₀} t⟫/2) · exp(i ⟪L • h, t⟫)`，
其中 `Σ_{π₀} = categoricalCountCovarianceOperator q₀` 就是原文的 `Σ_{π₀}`。 -/
theorem charFun_countStateLimitLaw_covariance (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {lambda_lim : ℝ} (hlam0 : 0 ≤ lambda_lim) (L : ℝ) (h t : E d) :
    charFun (countStateLimitLaw A lambda_lim L h : Measure (E d)) t =
      Complex.exp (- (⟪t, (lambda_lim • categoricalCountCovarianceOperator q₀) t⟫ : ℂ) / 2) *
        Complex.exp ((⟪L • h, t⟫ : ℝ) * Complex.I) := by
  rw [charFun_countStateLimitLaw A hlam0 L h t]
  congr 1
  rw [smul_apply, inner_smul_right, hA t]
  push_cast
  ring

/-- **对 `H` 一致的特征函数 CLT**
（`eq:multinomial-state-limit`）。

对**每个固定方向** `t`，`γₙ(Cₙ − n π₀)` 的律的特征函数在 `H` 上一致收敛到
`countStateLimitLaw` 的特征函数；数据来自局部替代 `π_{θ₀+σₙ h}`。
这里的量词是「`∀ t`，对 `h ∈ H` 一致」——不是「对每个固定 `h` 收敛」。 -/
theorem countStateLaw_charFun_tendstoUniformlyOn (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim L : ℝ} (hlam0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hscale : Tendsto
      (fun n : ℕ => dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 L))
    (t : E d) :
    TendstoUniformlyOn
      (fun (n : ℕ) (h : E d) => charFun (countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
        (dpGamma (ε n) (δ n)) n : Measure (E d)) t)
      (fun h => charFun (countStateLimitLaw A lambda_lim L h : Measure (E d)) t) atTop H := by
  have hσ : Tendsto (fun n : ℕ => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    have h0 := dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h0
  -- (i) 中心化统计量：`n(φₙ − 1) → −λ‖A†t‖²/2` 一致，故 `φₙⁿ → exp(−λ‖A†t‖²/2)` 一致
  have hcenter : TendstoUniformlyOn
      (fun (n : ℕ) (h : E d) => charFun (countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h)
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h)
        (dpGamma (ε n) (δ n)) n : Measure (E d)) t)
      (fun _ => Complex.exp (- (lambda_lim : ℂ) * ((‖A.adjoint t‖ ^ 2 : ℝ) : ℂ) / 2))
      atTop H :=
    (countState_tendstoUniformlyOn_pow_of_nat_mul_sub_one
      (φ := fun (n : ℕ) (h : E d) => charFun ((categoricalLaw
          (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h)).map
        (fun a => ⟪categoricalCenteredIndicator
          (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) a, t⟫))
        (dpGamma (ε n) (δ n)))
      (L := - (lambda_lim : ℂ) * ((‖A.adjoint t‖ ^ 2 : ℝ) : ℂ) / 2)
      (countState_tendstoUniformlyOn_nat_mul_charFun_centered_sub_one
        q₀ A hA hH ε δ hε hδ hτ hlambda t)).congr
      (Filter.Eventually.of_forall fun n => fun h _ =>
        (charFun_countStateLaw_self (countStateLocalParameter q₀
          (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) (dpGamma (ε n) (δ n)) n t).symm)
  -- (ii) 相位因子：`exp(i ⟪(τₙσₙ) • h, t⟫) → exp(i ⟪L • h, t⟫)` 一致
  have hgood := countState_eventually_forall_mem_openCategoricalSimplex_of_tendsto q₀ hH hσ
  have hphase : TendstoUniformlyOn
      (fun (n : ℕ) (h : E d) => Complex.exp
        (((⟪(dpGamma (ε n) (δ n) * (n : ℝ)) •
          ((countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h).val - q₀.val),
          t⟫ : ℝ) : ℂ) * Complex.I))
      (fun h => Complex.exp (((⟪L • h, t⟫ : ℝ) : ℂ) * Complex.I)) atTop H :=
    (countState_tendstoUniformlyOn_cexp_phase (d := d) hH ε δ hε hδ hscale t).congr
      (hgood.mono fun n hn => fun h hh => by
        change Complex.exp (((⟪(dpTau n (ε n) (δ n) *
            Real.sqrt (dpSigmaSq n (ε n) (δ n))) • h, t⟫ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((⟪(dpGamma (ε n) (δ n) * (n : ℝ)) •
              ((countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h).val -
                q₀.val), t⟫ : ℝ) : ℂ) * Complex.I)
        have hsub := countStateLocalParameter_sub_of_mem q₀
          (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h (hn h hh)
        have harg : (⟪(dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) • h, t⟫ : ℝ)
            = ⟪(dpGamma (ε n) (δ n) * (n : ℝ)) •
              ((countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h).val -
                q₀.val), t⟫ := by
          rw [hsub, smul_smul, inner_smul_left, inner_smul_left, dpTau_eq]
          simp only [starRingEnd_apply, star_trivial]
          ring
        rw [harg])
  -- (iii) 平移恒等式把两者乘起来，正好是 `charFun (countStateLaw q_{n,h} q₀ γₙ n) t`
  have hmul := countState_tendstoUniformlyOn_mul
    (C := ‖Complex.exp (- (lambda_lim : ℂ) * ((‖A.adjoint t‖ ^ 2 : ℝ) : ℂ) / 2)‖)
    hcenter (fun _ _ => le_refl _) hphase
    (fun x _ => by rw [Complex.norm_exp_ofReal_mul_I])
  have hmain : TendstoUniformlyOn
      (fun (n : ℕ) (h : E d) => charFun (countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
        (dpGamma (ε n) (δ n)) n : Measure (E d)) t)
      (fun h => Complex.exp (- (lambda_lim : ℂ) * ((‖A.adjoint t‖ ^ 2 : ℝ) : ℂ) / 2) *
        Complex.exp (((⟪L • h, t⟫ : ℝ) : ℂ) * Complex.I)) atTop H :=
    hmul.congr (Filter.Eventually.of_forall fun n => fun h _ =>
      (charFun_countStateLaw_shift (countStateLocalParameter q₀
        (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀ (dpGamma (ε n) (δ n)) n t).symm)
  exact hmain.congr_right fun h _ => (charFun_countStateLimitLaw A hlam0 L h t).symm

/-- 上一条的「差」形式：`charFun(γₙ(Cₙ − nπ₀)) − charFun(极限律) → 0` 对 `h ∈ H` 一致。
该一致性针对每个固定方向 `t`。 -/
theorem countStateLaw_charFun_sub_tendstoUniformlyOn (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim L : ℝ} (hlam0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hscale : Tendsto
      (fun n : ℕ => dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 L))
    (t : E d) :
    TendstoUniformlyOn
      (fun (n : ℕ) (h : E d) => charFun (countStateLaw
          (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
          (dpGamma (ε n) (δ n)) n : Measure (E d)) t -
        charFun (countStateLimitLaw A lambda_lim L h : Measure (E d)) t)
      (fun _ => 0) atTop H :=
  countState_tendstoUniformlyOn_sub_const_of_tendstoUniformlyOn
    (countStateLaw_charFun_tendstoUniformlyOn q₀ A hA hH ε δ hε hδ hτ hlam0 hlambda hscale t)

/-! ## 第 3 段：输出侧（原文 `eq:gaussian-kernel-output-mixture` 的接口）

### 采用的一致性判据，以及它与「检验函数一致」的关系

固定维数下，特征函数对参数 `h ∈ H` 一致收敛。
要求对每个有界连续检验函数一致收敛，涉及更广的检验函数类。
第 2 段给出一致特征函数收敛（`countStateLaw_charFun_tendstoUniformlyOn`），
而「检验函数一致」的抽象判据写成 `countStateUniformTestConvergence`。
`countState_charFun_tendstoUniformlyOn_of_uniformTest` 证明

> 检验函数一致 ⇒ 特征函数一致，

因为每个固定方向的特征函数都对应一个有界连续检验函数。
反方向需要证明关于参数一致的 Lévy 连续性定理。
论文中的输出侧论证还使用状态紧性、混合和
`eq:count-kernel-local-convergence`。

### 逐点弱收敛与有界 Lipschitz 距离

风险下界可以先对**每个固定 `h ∈ H`** 使用弱收敛，
再将所得的风险界对 `H` 取上确界。
下面给出两种等价的弱收敛表述。

* `countStateLaw_tendsto_of_local_alternative`：逐 `h` 弱收敛到 `countStateLimitLaw`；
* `countStateLaw_boundedLipschitzDist_tendsto_of_local_alternative`：逐 `h` 的有界 Lipschitz
  距离收敛（弱收敛的可度量强化，便于风险闭包直接取上确界）。

两者都从第 2 段的一致特征函数结论**取 `h` 处的值**得到（`TendstoUniformlyOn.tendsto_at`），
所以一致性信息被保留在更强的那条里，没有丢失。 -/

/-- 「对每个有界连续检验函数一致」判据（复值版本）。

对每个有界连续检验函数，积分的收敛对 `h ∈ H` 一致。
论文里检验函数是实值的。这里取复值检验函数，因为
特征函数 `x ↦ exp(i⟪x,t⟫)` 本身就是复值有界连续的（实值情形是其特例）。 -/
def countStateUniformTestConvergence {H : Set (E d)}
    (μ : ℕ → E d → ProbabilityMeasure (E d)) (μ_lim : E d → ProbabilityMeasure (E d)) : Prop :=
  ∀ F : E d → ℂ, Continuous F → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
    TendstoUniformlyOn (fun n (h : E d) => ∫ x, F x ∂(μ n h : Measure (E d)))
      (fun h => ∫ x, F x ∂(μ_lim h : Measure (E d))) atTop H

/-- 一致检验函数收敛蕴含一致特征函数收敛（取检验函数为 `x ↦ exp(i⟪x,t⟫)`）。

这说明本文件的特征函数判据不比论文输出侧的说法更强——
论文的输出侧命题（`countStateUniformTestConvergence`）本身就蕴含本文件的结论。 -/
theorem countState_charFun_tendstoUniformlyOn_of_uniformTest {H : Set (E d)}
    (μ : ℕ → E d → ProbabilityMeasure (E d)) (μ_lim : E d → ProbabilityMeasure (E d))
    (htest : countStateUniformTestConvergence (H := H) μ μ_lim) (t : E d) :
    TendstoUniformlyOn (fun n (h : E d) => charFun (μ n h : Measure (E d)) t)
      (fun h => charFun (μ_lim h : Measure (E d)) t) atTop H := by
  have hF := htest (fun x => Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I)) (by fun_prop)
    ⟨1, fun x => le_of_eq (Complex.norm_exp_ofReal_mul_I _)⟩
  refine (hF.congr (Filter.Eventually.of_forall fun n => fun h _ => ?_)).congr_right fun h _ => ?_
  · exact (charFun_apply (μ := (μ n h : Measure (E d))) t).symm
  · exact (charFun_apply (μ := (μ_lim h : Measure (E d))) t).symm

/-- Local categorical states with arbitrary query and parameter scales.
This supplies the actual calibrated state, not only the γ-scaled state.
No positivity of individual scales is needed for the weak limit. -/
theorem countStateLaw_tendsto_of_local_alternative_scales (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (σ γ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝 0))
    (hγ : Tendsto γ atTop (𝓝 0)) {lam L : ℝ} (hlam : 0 ≤ lam)
    (hvariance : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lam))
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * γ n * σ n) atTop (𝓝 L)) (h : E d) :
    Tendsto (fun n => countStateLaw (countStateLocalParameter q₀ (σ n) h) q₀ (γ n) n)
      atTop (𝓝 (countStateLimitLaw A lam L h)) := by
  let q := fun n => countStateLocalParameter q₀ (σ n) h
  have hb : ∃ R : ℝ, ∀ x ∈ ({h} : Set (E d)), ‖x‖ ≤ R := by
    exact ⟨‖h‖, fun x hx => by simpa only [Set.mem_singleton_iff.mp hx] using (le_refl ‖h‖)⟩
  have hq : Tendsto q atTop (𝓝 q₀) :=
    (countStateLocalParameter_tendstoUniformlyOn q₀ hb hσ).tendsto_at (by simp)
  let β := fun n => (γ n * (n : ℝ)) • ((q n).val - q₀.val)
  have hβ : Tendsto β atTop (𝓝 (L • h)) := by
    refine (hscale.smul_const h).congr' ?_
    filter_upwards [countState_eventually_forall_mem_openCategoricalSimplex_of_tendsto
      q₀ hb hσ] with n hn
    dsimp [β, q]
    rw [countStateLocalParameter_sub_of_mem q₀ (σ n) h (hn h (by simp)), smul_smul]
    congr 1
    ring
  have hclt := normalizedCategoricalCountLawVaryingScaledShifted_tendsto_gaussian_of_parameter_tendsto
    q q₀ hq A hA γ hγ lam hlam hvariance β (L • h) hβ
  refine hclt.congr' (Filter.Eventually.of_forall fun n => ?_)
  apply Subtype.ext
  change (normalizedCategoricalCountLawVaryingScaledShifted q γ β n : Measure (E d)) =
    (countStateLaw (q n) q₀ (γ n) n : Measure (E d))
  rw [normalizedCategoricalCountLawVaryingScaledShifted_coe,
    countStateLaw_center_eq, countStateLaw_self]
  congr 1
  funext x
  exact add_comm _ _

/-- Actual iid count coordinates coincide with the continuous half-L¹ image
of the free-coordinate count state, including the baseline category. -/
theorem countChannelStateLaw_eq_countStateLaw_map
    (q q₀ : CategoricalParameter d) (γ : ℕ → ℝ) (n : ℕ) :
    countChannelStateLaw ⟨categoricalLaw q, inferInstance⟩ γ
      (categoricalWeight q₀.val) (categoricalWeight_sum q₀.val) n =
      (countStateLaw q q₀ (γ n) n).map countStateCenteredEmbedding := by
  apply Subtype.ext
  change ((iidLaw (categoricalLaw q) n).map datasetCountProfile).map
      (countChannelLatticePoint γ (categoricalWeight q₀.val) (categoricalWeight_sum q₀.val)) =
    ((iidLaw (categoricalLaw q) n).map (countStateVector q₀ (γ n) n)).map
      countStateCenteredEmbedding
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map countStateCenteredEmbedding_measurable (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [] with S
  apply Subtype.ext
  exact (countStateCenteredEmbedding_countStateVector q₀ (γ n) n S).symm

/-- The full centered count state is the actual iid query image for any cell
law, including laws with zero-probability cells. -/
theorem countChannelStateLaw_eq_iidMap {d : ℕ}
    (P : ProbabilityMeasure (Option (Fin d))) (q₀ : CategoricalParameter d)
    (γ : ℕ → ℝ) (n : ℕ) :
    countChannelStateLaw P γ (categoricalWeight q₀.val) (categoricalWeight_sum q₀.val) n =
      ProbabilityMeasure.map (⟨iidLaw (P : Measure (Option (Fin d))) n, inferInstance⟩ :
        ProbabilityMeasure (Dataset (Option (Fin d)) n))
        (fun S => countStateCenteredEmbedding (countStateVector q₀ (γ n) n S)) := by
  apply Subtype.ext
  change ((iidLaw (P : Measure (Option (Fin d))) n).map datasetCountProfile).map
      (countChannelLatticePoint γ (categoricalWeight q₀.val) (categoricalWeight_sum q₀.val)) =
    (iidLaw (P : Measure (Option (Fin d))) n).map
      (fun S => countStateCenteredEmbedding (countStateVector q₀ (γ n) n S))
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [] with S
  apply Subtype.ext
  exact (countStateCenteredEmbedding_countStateVector q₀ (γ n) n S).symm

/-- A moving categorical parameter needs only convergence of its actual mean
shift. The covariance and envelope are obtained from the categorical model. -/
theorem countStateLaw_tendsto_of_parameter_and_shift
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (γ : ℕ → ℝ) (hγ : Tendsto γ atTop (𝓝 0))
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hvariance : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lam))
    (b : E d)
    (hshift : Tendsto (fun n => (γ n * (n : ℝ)) • ((q n).val - q₀.val)) atTop (𝓝 b)) :
    Tendsto (fun n => countStateLaw (q n) q₀ (γ n) n) atTop
      (𝓝 (translatedCategoricalGaussianLaw (Real.sqrt lam • categoricalCountCovarianceFactor q₀) b)) := by
  have hclt := normalizedCategoricalCountLawVaryingScaledShifted_tendsto_gaussian_of_parameter_tendsto
    q q₀ hq (categoricalCountCovarianceFactor q₀) (categoricalCountCovarianceFactor_spec q₀)
    γ hγ lam hlam hvariance _ b hshift
  refine hclt.congr' (Eventually.of_forall fun n => ?_)
  apply Subtype.ext
  change (normalizedCategoricalCountLawVaryingScaledShifted q γ
    (fun n => (γ n * (n : ℝ)) • ((q n).val - q₀.val)) n : Measure (E d)) =
      (countStateLaw (q n) q₀ (γ n) n : Measure (E d))
  rw [normalizedCategoricalCountLawVaryingScaledShifted_coe,
    countStateLaw_center_eq, countStateLaw_self]
  congr 1
  funext x
  exact add_comm _ _

/-- The actual centered count CLT for a general differentiable finite-alphabet
model. No full-rank assumption on the probability derivative is needed.
The Gaussian factor is constructed from the actual categorical covariance. -/
theorem countChannelStateLaw_tendsto_of_differentiable_model
    {p : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (h : E p) :
    Tendsto (fun n => countChannelStateLaw
      ⟨categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)), inferInstance⟩
      (fun n => dpGamma (ε n) (δ n))
      (categoricalWeight (q θ₀).val) (categoricalWeight_sum (q θ₀).val) n) atTop
      (𝓝 ((countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map countStateCenteredEmbedding)) := by
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let γ := fun n => dpGamma (ε n) (δ n)
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hγ : Tendsto γ atTop (𝓝 0) :=
    countState_tendsto_zero_of_nat_mul_sq_tendsto γ (fun n => dpGamma_nonneg (hε n) (hδ n)) hlam
  have hlam0 : 0 ≤ lam := ge_of_tendsto hlam
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγn
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγn)
  have hp : HasDerivAt (fun t : ℝ => θ₀ + t • h) h 0 := by
    convert! (hasDerivAt_const (0 : ℝ) θ₀).add
      ((hasDerivAt_id (0 : ℝ)).smul_const h) using 1 <;> simp
  have hd : HasDerivAt (fun t : ℝ => (q (θ₀ + t • h)).val) (B h) 0 := by
    exact (by simpa using hq : HasFDerivAt (fun θ => (q θ).val) B
      (θ₀ + (0 : ℝ) • h)).comp_hasDerivAt 0 hp
  have hσpunct : Tendsto σ atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hσ, hσpos.mono fun n hn => hn.ne'⟩
  have hdir : Tendsto (fun n => (σ n)⁻¹ •
      ((q (θ₀ + σ n • h)).val - (q θ₀).val)) atTop (𝓝 (B h)) := by
    simpa only [zero_add, zero_smul, add_zero, Function.comp_def] using
      hd.tendsto_slope_zero.comp hσpunct
  have hscale := dpTau_mul_sqrt_dpSigmaSq_tendsto_of_lambda ε δ hε hδ hτ hlam
  have hshift : Tendsto (fun n => (γ n * (n : ℝ)) •
      ((q (θ₀ + σ n • h)).val - (q θ₀).val)) atTop
      (𝓝 (Real.sqrt (1 + lam) • B h)) := by
    apply (hscale.smul hdir).congr'
    filter_upwards [hσpos] with n hn
    dsimp only [dpTau, σ] at *
    rw [smul_smul]
    congr 1
    dsimp [γ]
    field_simp
  have hparam : Tendsto (fun n => q (θ₀ + σ n • h)) atTop (𝓝 (q θ₀)) := by
    apply tendsto_subtype_rng.mpr
    apply hq.continuousAt.tendsto.comp
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hσ.smul_const h)
  have hfree := countStateLaw_tendsto_of_parameter_and_shift
    (fun n => q (θ₀ + σ n • h)) (q θ₀) hparam γ hγ hlam0 hlam _ hshift
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => countStateLaw (q (θ₀ + σ n • h)) (q θ₀) (γ n) n)
    (translatedCategoricalGaussianLaw (Real.sqrt lam • categoricalCountCovarianceFactor (q θ₀))
      (Real.sqrt (1 + lam) • B h)) hfree countStateCenteredEmbedding_lipschitz.continuous
  change Tendsto (fun n => countChannelStateLaw
    ⟨categoricalLaw (q (θ₀ + σ n • h)), inferInstance⟩ γ
    (categoricalWeight (q θ₀).val) (categoricalWeight_sum (q θ₀).val) n) atTop _
  simp_rw [countChannelStateLaw_eq_countStateLaw_map]
  exact hmap

/-- **逐 `h` 弱收敛**。`γₙ(Cₙ − n π₀)` 的律（数据来自 `π_{θ₀+σₙ h}`）
弱收敛到 `countStateLimitLaw A λ L h`。

风险下界使用固定 `h ∈ H` 的弱收敛，
由第 2 段的一致特征函数结论在 `h` 处取值得到。 -/
theorem countStateLaw_tendsto_of_local_alternative (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim L : ℝ} (hlam0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hscale : Tendsto
      (fun n : ℕ => dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 L))
    {h : E d} (hh : h ∈ H) :
    Tendsto (fun n : ℕ => countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
        (dpGamma (ε n) (δ n)) n) atTop (𝓝 (countStateLimitLaw A lambda_lim L h)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  exact (countStateLaw_charFun_tendstoUniformlyOn q₀ A hA hH ε δ hε hδ hτ hlam0 hlambda
    hscale t).tendsto_at hh

/-- 上一条的有界 Lipschitz 距离形式（弱收敛在可分度量空间上的**定量**强化）。
风险闭包需要「对每个检验函数取值」并取 `sup_{h∈H}`，这条给出可直接取上确界的量。 -/
theorem countStateLaw_boundedLipschitzDist_tendsto_of_local_alternative (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim L : ℝ} (hlam0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hscale : Tendsto
      (fun n : ℕ => dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 L))
    {h : E d} (hh : h ∈ H) :
    Tendsto (fun n : ℕ => boundedLipschitzDist
        (countStateLaw (countStateLocalParameter q₀
          (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀ (dpGamma (ε n) (δ n)) n)
        (countStateLimitLaw A lambda_lim L h)) atTop (𝓝 0) :=
  boundedLipschitzDist_tendsto_zero _ _
    (countStateLaw_tendsto_of_local_alternative q₀ A hA hH ε δ hε hδ hτ hlam0 hlambda hscale hh)

/-! ## 第 3 段（续）：`H` 一致的检验函数收敛

### 路线与检验函数类

论文比较每个有界连续检验函数的积分在 `h ∈ H` 上的一致收敛。本段证明
**有界 Lipschitz** 检验函数的一致版本（复值判据
`countStateUniformLipschitzTestConvergence`），理由如下：

* 「有界 Lipschitz ⇒ 有界连续」是平凡的（`LipschitzWith.continuous`），所以
  `countState_uniformLipschitzTest_of_uniformTest` 是一条**一步**推论：
  有界连续版（`countStateUniformTestConvergence`）**蕴含**有界 Lipschitz 版。
  也就是说本段的一致版本**弱于**原文的界面，是原文结论的一个推论。
* 对于如何将逐点结论推广到紧窗口上的一致收敛，
  逐点弱收敛只给「每个固定 `h`」的收敛，要把它在**紧集** `H` 上升级为一致收敛，
  必须知道 `h ↦ μ_{n,h}` 关于 `n` **最终等度连续**的定量模数；这个模数恰好只在
  有界 Lipschitz 的积分估计里（`countStateLaw_integral_sub_le`：
  `h ↦ ∫F dμ_{n,h}` 的 Lipschitz 常数 `4 d K (τₙσₙ)` 只通过乘积 `τₙσₙ` 依赖 `n`，
  而 `τₙσₙ → L`），对一般有界连续检验函数没有这样的模数。
* 风险下界与上界所需的收敛形式不同。风险下界
  使用**逐固定 `h`** 的弱收敛
  （`countStateLaw_tendsto_of_local_alternative`，以及其有界 Lipschitz 距离形式
  `countStateLaw_boundedLipschitzDist_tendsto_of_local_alternative`）；
  上界的风险迁移使用本段的一致版本，以便交换 `sup_{h∈H}` 与
  `n → ∞`。所用的风险泛函属于有界 Lipschitz 类。

### `H` 的假设：由「有界」加强为「紧」

有限 `ε`-网路线需要 `H` **紧**。因此本段的窗口假设是 `hHc : IsCompact H`，
紧性蕴含有界性 `hH : ∃ R, ∀ h ∈ H, ‖h‖ ≤ R`。
论文中的 `H` 是紧窗口。由 `countState_isBounded_of_isCompact`，
均值、特征函数和逐点弱收敛的结论均适用于这些窗口。

### 证明结构

1. `countStateLaw_integral_sub_le`：对 Lipschitz 检验函数，
   `‖∫F dμ_{n,h} − ∫F dμ_{n,h'}‖ ≤ 4 d K (τₙσₙ) ‖h − h'‖`。
   做法是沿 `mixedIIDLaw` 的插值链**逐坐标望远镜**
   （`countState_iidLaw_integral_sub_le_of_step`：把 `n` 重乘积律之间的积分差归约成
   `n ×` 单坐标积分差），单坐标差用 `categoricalLaw` 的显式有限和
   （`countState_categoricalLaw_integral_sub_le`）加权重向量的 ℓ¹ 偏差
   （`countState_categoricalWeight_l1_le_norm`）控制。
2. `countState_tendstoUniformlyOn_of_isCompact_of_equicontinuous`：紧集上的
   有限 `ε`-网挤压引理——「最终等度连续 + 逐点收敛 ⇒ 一致收敛」。极限族的连续性
   由这两条**自动得到**（引理证明的第一步），不必单独假设，这是它比教科书版本更省
   一条假设的地方。
3. 把 1 的模数（经 `τₙσₙ → L` 压成对 `n` 最终一致）当作 2 的等度连续性输入，
   以逐点弱收敛为输入，得到
   `countStateLaw_uniformLipschitzTest_of_local_alternative`。

**网外点是哪条引理压住的**：`countStateLaw_integral_sub_le`（即由它给出的最终等度
连续性）。取 `ε`-网半径 `min δ δ' / 2` 后，网外点 `x` 与其网心 `y` 的最近点
`g y ∈ H` 满足 `dist x (g y) < min δ δ'`；于是三项 `e/3` 分别是
（i）`Φ_lim x` 与 `Φ_lim (g y)` 的差，由极限族的连续性压住；
（ii）`Φ n x` 与 `Φ n (g y)` 的差，由等度连续性压住；
（iii）`Φ n (g y)` 与 `Φ_lim (g y)` 的差，由 `g y` 处的逐点收敛压住。 -/

/-- **单坐标比较**：`categoricalLaw` 的显式有限和把两律的积分差压成权重向量的
ℓ¹ 偏差乘检验函数的振荡。 -/
theorem countState_categoricalLaw_integral_sub_le (q q' : CategoricalParameter d)
    (g : Option (Fin d) → ℂ) (c : ℝ) (hosc : ∀ a b : Option (Fin d), ‖g a - g b‖ ≤ c) :
    ‖(∫ a, g a ∂categoricalLaw q) - (∫ a, g a ∂categoricalLaw q')‖ ≤
      (∑ a, |categoricalWeight q.val a - categoricalWeight q'.val a|) * c := by
  have hzero : (∑ a, (categoricalWeight q.val a - categoricalWeight q'.val a)) = 0 := by
    rw [Finset.sum_sub_distrib, categoricalWeight_sum, categoricalWeight_sum, sub_self]
  have hsub : (∑ a, (categoricalWeight q.val a - categoricalWeight q'.val a) • g a) =
      ∑ a, (categoricalWeight q.val a - categoricalWeight q'.val a) • (g a - g none) := by
    have hsplit : (∑ a, (categoricalWeight q.val a - categoricalWeight q'.val a) •
          (g a - g none)) =
        (∑ a, (categoricalWeight q.val a - categoricalWeight q'.val a) • g a) -
          ∑ a, (categoricalWeight q.val a - categoricalWeight q'.val a) • g none := by
      simp only [smul_sub, Finset.sum_sub_distrib]
    have hconst : (∑ a, (categoricalWeight q.val a - categoricalWeight q'.val a) • g none) =
        (∑ a, (categoricalWeight q.val a - categoricalWeight q'.val a)) • g none :=
      Finset.sum_smul.symm
    rw [hsplit, hconst, hzero, zero_smul, sub_zero]
  have hdiff : (∑ a, categoricalWeight q.val a • g a) -
      (∑ a, categoricalWeight q'.val a • g a) =
      ∑ a, (categoricalWeight q.val a - categoricalWeight q'.val a) • g a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => (sub_smul _ _ _).symm
  rw [categoricalLaw_integral q g, categoricalLaw_integral q' g, hdiff, hsub]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc ∑ a, ‖(categoricalWeight q.val a - categoricalWeight q'.val a) • (g a - g none)‖
      = ∑ a, |categoricalWeight q.val a - categoricalWeight q'.val a| * ‖g a - g none‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ a, |categoricalWeight q.val a - categoricalWeight q'.val a| * c :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hosc a none) (abs_nonneg _)
    _ = (∑ a, |categoricalWeight q.val a - categoricalWeight q'.val a|) * c := by
        rw [Finset.sum_mul]

/-- 单坐标更新的可测性（`Dataset X n × X → Dataset X n`）。 -/
theorem countState_measurable_update {X : Type*} [MeasurableSpace X] {n : ℕ} (i : Fin n) :
    Measurable (fun z : Dataset X n × X => Function.update z.1 i z.2) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j = i
  · subst hj
    simpa using (measurable_snd : Measurable (Prod.snd : Dataset X n × X → X))
  · simp only [Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_fst

/-- 换一个数据坐标，计数向量的差恰为一个指示向量之差。 -/
theorem countState_categoricalCountVector_update_sub {n : ℕ}
    (S : Dataset (Option (Fin d)) n) (i : Fin n) (z z' : Option (Fin d)) :
    categoricalCountVector (Function.update S i z) -
      categoricalCountVector (Function.update S i z') =
      categoricalIndicatorVector z - categoricalIndicatorVector z' := by
  rw [categoricalCountVector_sum, categoricalCountVector_sum, ← Finset.sum_sub_distrib]
  have h : ∀ x ∈ (Finset.univ : Finset (Fin n)), x ∉ ({i} : Finset (Fin n)) →
      (categoricalIndicatorVector ((Function.update S i z) x) -
        categoricalIndicatorVector ((Function.update S i z') x)) = 0 := by
    intro x _ hx
    simp only [Finset.mem_singleton] at hx
    simp [Function.update_of_ne hx]
  rw [← Finset.sum_subset (s₁ := ({i} : Finset (Fin n))) (s₂ := Finset.univ)
    (Finset.subset_univ {i}) h, Finset.sum_singleton]
  simp

/-- 状态统计量的单坐标差：换一个数据坐标只平移 `c • (e_z − e_{z'})`。 -/
theorem countStateVector_update_sub {n : ℕ}
    (qCenter : CategoricalParameter d) (c : ℝ)
    (S : Dataset (Option (Fin d)) n) (i : Fin n) (z z' : Option (Fin d)) :
    countStateVector qCenter c n (Function.update S i z) -
      countStateVector qCenter c n (Function.update S i z') =
      c • (categoricalIndicatorVector z - categoricalIndicatorVector z') := by
  have h := countState_categoricalCountVector_update_sub (d := d) S i z z'
  simp only [countStateVector]
  rw [← smul_sub]
  congr 1
  rw [← h]
  abel

/-- 权重向量的 ℓ¹ 偏差被参数差的范数控制（常数 `2d`）。 -/
theorem countState_categoricalWeight_l1_le_norm (v v' : E d) :
    (∑ a : Option (Fin d), |categoricalWeight v a - categoricalWeight v' a|) ≤
      (2 * d : ℝ) * ‖v - v'‖ := by
  have h1 : (∑ i : Fin d, |v i - v' i|) ≤ (d : ℝ) * ‖v - v'‖ := by
    have hb : ∀ i ∈ (Finset.univ : Finset (Fin d)), |v i - v' i| ≤ ‖v - v'‖ := by
      intro i _
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (v - v') i
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin d))
      (fun i => |v i - v' i|) ‖v - v'‖ hb
    simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have h2 : |∑ i : Fin d, (v i - v' i)| ≤ (d : ℝ) * ‖v - v'‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans h1
  have hnone : |categoricalWeight v none - categoricalWeight v' none| =
      |∑ i : Fin d, (v i - v' i)| := by
    have e1 : categoricalWeight v none = 1 - ∑ i, v i := rfl
    have e2 : categoricalWeight v' none = 1 - ∑ i, v' i := rfl
    rw [e1, e2, show (1 - ∑ i, v i) - (1 - ∑ i, v' i) = -(∑ i, (v i - v' i)) from by
      rw [Finset.sum_sub_distrib]; ring, abs_neg]
  have hsome : (∑ i : Fin d, |categoricalWeight v (some i) - categoricalWeight v' (some i)|) =
      ∑ i : Fin d, |v i - v' i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : categoricalWeight v (some i) = v i := rfl
    have e2 : categoricalWeight v' (some i) = v' i := rfl
    rw [e1, e2]
  rw [Fintype.sum_option, hsome, hnone]
  linarith

/-- **逐坐标望远镜**：若 `H` 在任一单坐标替换下的振荡不超过 `c`，且单坐标替换
`P → Q` 对振荡不超过 `c` 的复值函数给出的积分差不超过 `A`，则两个 `n` 重 iid
乘积律下 `H` 的积分差不超过 `n * A`。

这是不需要「对参数一致的 Lévy 连续性定理」就能拿到的、对 `n` 一致的定量控制：
沿 `mixedIIDLaw` 的插值链逐坐标换掉一个因子。 -/
theorem countState_iidLaw_integral_sub_le_of_step
    {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (H : Dataset X n → ℂ) {c A M : ℝ}
    (hHm : Measurable H) (hHb : ∀ S, ‖H S‖ ≤ M)
    (hosc : ∀ (k : Fin n) (y : Dataset X n) (z z' : X),
      ‖H (Function.update y k z) - H (Function.update y k z')‖ ≤ c)
    (hstep : ∀ g : X → ℂ, (∀ x y : X, ‖g x - g y‖ ≤ c) →
      ‖(∫ x, g x ∂P) - (∫ x, g x ∂Q)‖ ≤ A) :
    ‖(∫ S, H S ∂iidLaw P n) - (∫ S, H S ∂iidLaw Q n)‖ ≤ (n : ℝ) * A := by
  have hPn : iidLaw P n = mixedIIDLaw P Q n n :=
    congrArg Measure.pi (funext fun j => by rw [ite_eq_left j.isLt])
  have hQn : iidLaw Q n = mixedIIDLaw P Q 0 n :=
    congrArg Measure.pi (funext fun j => by rw [ite_eq_right (Nat.not_lt_zero j.val)])
  have htel : (∫ S, H S ∂(mixedIIDLaw P Q n n)) - (∫ S, H S ∂(mixedIIDLaw P Q 0 n)) =
      ∑ k ∈ Finset.range n,
        ((∫ S, H S ∂(mixedIIDLaw P Q (k + 1) n)) -
          (∫ S, H S ∂(mixedIIDLaw P Q k n))) :=
    (Finset.sum_range_sub (fun k => ∫ S, H S ∂(mixedIIDLaw P Q k n)) n).symm
  rw [hPn, hQn, htel]
  refine (norm_sum_le (Finset.range n) _).trans ?_
  have hterm : ∀ k ∈ Finset.range n,
      ‖(∫ S, H S ∂(mixedIIDLaw P Q (k + 1) n)) -
        (∫ S, H S ∂(mixedIIDLaw P Q k n))‖ ≤ A := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    haveI : ∀ j : Fin n, IsProbabilityMeasure
        ((fun j : Fin n => if j.val < k then P else Q) j) := by
      intro j
      dsimp only
      split <;> infer_instance
    have hopen : ((mixedIIDLaw P Q k n).prod P).map
        (fun z : Dataset X n × X => Function.update z.1 ⟨k, hkn⟩ z.2) =
        mixedIIDLaw P Q (k + 1) n :=
      mixedIIDLaw_update (P := P) (Q := Q) (k := k) (n := n) hkn
    have hclose : ((mixedIIDLaw P Q k n).prod Q).map
        (fun z : Dataset X n × X => Function.update z.1 ⟨k, hkn⟩ z.2) =
        mixedIIDLaw P Q k n := by
      have hνeq : Function.update (fun j : Fin n => if j.val < k then P else Q)
          ⟨k, hkn⟩ Q = (fun j : Fin n => if j.val < k then P else Q) := by
        funext j
        by_cases hj : j = ⟨k, hkn⟩
        · subst hj
          simp
        · simp only [Function.update_of_ne hj]
      have h := pi_update_replace (ν := fun j : Fin n => if j.val < k then P else Q)
        (R := Q) ⟨k, hkn⟩
      rw [hνeq] at h
      exact h
    have hmeas : Measurable
        (fun z : Dataset X n × X => Function.update z.1 ⟨k, hkn⟩ z.2) :=
      countState_measurable_update (X := X) ⟨k, hkn⟩
    have hinter (R : Measure X) [IsProbabilityMeasure R] :
        Integrable (fun z : Dataset X n × X => H (Function.update z.1 ⟨k, hkn⟩ z.2))
          ((mixedIIDLaw P Q k n).prod R) :=
      Integrable.of_bound (hHm.comp hmeas).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun z => hHb (Function.update z.1 ⟨k, hkn⟩ z.2))
    have hsplit (R : Measure X) [IsProbabilityMeasure R] :
        (∫ S, H S ∂(((mixedIIDLaw P Q k n).prod R).map
            (fun z : Dataset X n × X => Function.update z.1 ⟨k, hkn⟩ z.2))) =
          ∫ y, (∫ z, H (Function.update y ⟨k, hkn⟩ z) ∂R) ∂(mixedIIDLaw P Q k n) := by
      rw [integral_map hmeas.aemeasurable hHm.aestronglyMeasurable]
      exact integral_prod _ (hinter R)
    have hint (R : Measure X) [IsProbabilityMeasure R] :
        Integrable (fun y => ∫ z, H (Function.update y ⟨k, hkn⟩ z) ∂R)
          (mixedIIDLaw P Q k n) :=
      (hinter R).integral_prod_left
    have hKP : (∫ S, H S ∂(mixedIIDLaw P Q (k + 1) n)) =
        ∫ y, (∫ z, H (Function.update y ⟨k, hkn⟩ z) ∂P) ∂(mixedIIDLaw P Q k n) := by
      conv_lhs => rw [← hopen]
      exact hsplit P
    have hKQ : (∫ S, H S ∂(mixedIIDLaw P Q k n)) =
        ∫ y, (∫ z, H (Function.update y ⟨k, hkn⟩ z) ∂Q) ∂(mixedIIDLaw P Q k n) := by
      conv_lhs => rw [← hclose]
      exact hsplit Q
    rw [hKP, hKQ, ← integral_sub (hint P) (hint Q)]
    have hbd : ∀ y, ‖(∫ z, H (Function.update y ⟨k, hkn⟩ z) ∂P) -
        (∫ z, H (Function.update y ⟨k, hkn⟩ z) ∂Q)‖ ≤ A := fun y =>
      hstep (fun z => H (Function.update y ⟨k, hkn⟩ z))
        (fun z z' => hosc ⟨k, hkn⟩ y z z')
    calc ‖∫ y, ((∫ z, H (Function.update y ⟨k, hkn⟩ z) ∂P) -
            (∫ z, H (Function.update y ⟨k, hkn⟩ z) ∂Q)) ∂(mixedIIDLaw P Q k n)‖
        ≤ A * (mixedIIDLaw P Q k n).real univ :=
          norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hbd)
      _ = A := by simp
  calc ∑ k ∈ Finset.range n,
        ‖(∫ S, H S ∂(mixedIIDLaw P Q (k + 1) n)) - (∫ S, H S ∂(mixedIIDLaw P Q k n))‖
      ≤ ∑ _k ∈ Finset.range n, A := Finset.sum_le_sum hterm
    _ = (n : ℝ) * A := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **主估计：对 `n` 一致的局部 Lipschitz 性**。复值 Lipschitz 检验函数 `F` 下，
`γₙ(Cₙ − n π₀)` 的积分关于局部参数 `h` 是 Lipschitz 的，常数
`4 d K (τₙσₙ)` 只通过乘积 `τₙσₙ = n γₙ σₙ` 依赖 `n`。

证明路线：逐坐标望远镜（`countState_iidLaw_integral_sub_le_of_step`）
+ 单坐标 `categoricalLaw` 显式有限和（`countState_categoricalLaw_integral_sub_le`）。 -/
theorem countStateLaw_integral_sub_le {n : ℕ} (q : CategoricalParameter d)
    {σ γ : ℝ} {K : ℝ≥0} (hσ : 0 ≤ σ) (hγ : 0 ≤ γ)
    (F : E d → ℂ) (hF : LipschitzWith K F) {M : ℝ} (hFb : ∀ x, ‖F x‖ ≤ M)
    (h h' : E d) (hhmem : q.val + σ • h ∈ openCategoricalSimplex d)
    (h'mem : q.val + σ • h' ∈ openCategoricalSimplex d) :
    ‖(∫ x, F x ∂(countStateLaw (countStateLocalParameter q σ h) q γ n : Measure (E d))) -
      (∫ x, F x ∂(countStateLaw (countStateLocalParameter q σ h') q γ n : Measure (E d)))‖ ≤
      4 * (d : ℝ) * (K : ℝ) * ((n : ℝ) * γ * σ) * ‖h - h'‖ := by
  have hK : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  set H : Dataset (Option (Fin d)) n → ℂ := fun S => F (countStateVector q γ n S) with hHdef
  have hHm : Measurable H := hF.continuous.measurable.comp (measurable_of_countable _)
  have hHb : ∀ S, ‖H S‖ ≤ M := fun S => hFb _
  have hint_eq (hx : E d) :
      (∫ x, F x ∂(countStateLaw (countStateLocalParameter q σ hx) q γ n : Measure (E d))) =
        ∫ S, H S ∂(iidLaw (categoricalLaw (countStateLocalParameter q σ hx)) n) := by
    rw [show (countStateLaw (countStateLocalParameter q σ hx) q γ n : Measure (E d)) =
      (iidLaw (categoricalLaw (countStateLocalParameter q σ hx)) n).map
        (countStateVector q γ n) from rfl,
      integral_map (measurable_of_countable _).aemeasurable
        hF.continuous.measurable.aestronglyMeasurable]
  have hosc : ∀ (k : Fin n) (y : Dataset (Option (Fin d)) n) (z z' : Option (Fin d)),
      ‖H (Function.update y k z) - H (Function.update y k z')‖ ≤ 2 * (K : ℝ) * γ := by
    intro k y z z'
    have hvec := countStateVector_update_sub (d := d) q γ y k z z'
    have hnorm : ‖countStateVector q γ n (Function.update y k z) -
        countStateVector q γ n (Function.update y k z')‖ ≤ 2 * γ := by
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
      calc γ * ‖categoricalIndicatorVector z - categoricalIndicatorVector z'‖
          ≤ γ * (‖categoricalIndicatorVector z‖ + ‖categoricalIndicatorVector z'‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) hγ
        _ ≤ γ * (1 + 1) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (categoricalIndicatorVector_norm_le_one z)
                (categoricalIndicatorVector_norm_le_one z')) hγ
        _ = 2 * γ := by ring
    calc ‖H (Function.update y k z) - H (Function.update y k z')‖
        = ‖F (countStateVector q γ n (Function.update y k z)) -
            F (countStateVector q γ n (Function.update y k z'))‖ := rfl
      _ ≤ (K : ℝ) * ‖countStateVector q γ n (Function.update y k z) -
            countStateVector q γ n (Function.update y k z')‖ := by
          simpa only [dist_eq_norm] using hF.dist_le_mul
            (countStateVector q γ n (Function.update y k z))
            (countStateVector q γ n (Function.update y k z'))
      _ ≤ (K : ℝ) * (2 * γ) := mul_le_mul_of_nonneg_left hnorm hK
      _ = 2 * (K : ℝ) * γ := by ring
  have hstep : ∀ g : Option (Fin d) → ℂ,
      (∀ x y : Option (Fin d), ‖g x - g y‖ ≤ 2 * (K : ℝ) * γ) →
      ‖(∫ x, g x ∂categoricalLaw (countStateLocalParameter q σ h)) -
        (∫ x, g x ∂categoricalLaw (countStateLocalParameter q σ h'))‖ ≤
      (∑ a, |categoricalWeight (countStateLocalParameter q σ h).val a -
        categoricalWeight (countStateLocalParameter q σ h').val a|) * (2 * (K : ℝ) * γ) :=
    fun g hg => countState_categoricalLaw_integral_sub_le _ _ g _ hg
  have hmain := countState_iidLaw_integral_sub_le_of_step
    (P := categoricalLaw (countStateLocalParameter q σ h))
    (Q := categoricalLaw (countStateLocalParameter q σ h'))
    (H := H) (c := 2 * (K : ℝ) * γ) (A := (∑ a, |categoricalWeight
      (countStateLocalParameter q σ h).val a -
      categoricalWeight (countStateLocalParameter q σ h').val a|) * (2 * (K : ℝ) * γ)) (M := M)
    hHm hHb hosc hstep
  have hval : (countStateLocalParameter q σ h).val - (countStateLocalParameter q σ h').val =
      σ • (h - h') := by
    rw [countStateLocalParameter_val_of_mem q σ h hhmem,
      countStateLocalParameter_val_of_mem q σ h' h'mem, smul_sub]
    abel
  have hw : (∑ a, |categoricalWeight (countStateLocalParameter q σ h).val a -
      categoricalWeight (countStateLocalParameter q σ h').val a|) ≤
      (2 * (d : ℝ)) * (σ * ‖h - h'‖) := by
    refine (countState_categoricalWeight_l1_le_norm _ _).trans ?_
    rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
  rw [hint_eq h, hint_eq h']
  calc ‖(∫ S, H S ∂(iidLaw (categoricalLaw (countStateLocalParameter q σ h)) n)) -
        (∫ S, H S ∂(iidLaw (categoricalLaw (countStateLocalParameter q σ h')) n))‖
      ≤ (n : ℝ) * ((∑ a, |categoricalWeight (countStateLocalParameter q σ h).val a -
          categoricalWeight (countStateLocalParameter q σ h').val a|) * (2 * (K : ℝ) * γ)) :=
        hmain
    _ ≤ (n : ℝ) * (((2 * (d : ℝ)) * (σ * ‖h - h'‖)) * (2 * (K : ℝ) * γ)) := by
        gcongr
    _ = 4 * (d : ℝ) * (K : ℝ) * ((n : ℝ) * γ * σ) * ‖h - h'‖ := by ring

/-- 紧窗口有界，因而满足逐点弱收敛和一致特征函数收敛所用的假设
`hH : ∃ R, ∀ h ∈ H, ‖h‖ ≤ R`。 -/
theorem countState_isBounded_of_isCompact {H : Set (E d)} (hHc : IsCompact H) :
    ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R :=
  hHc.isBounded.exists_norm_le

/-- **紧集上的有限 `ε`-网挤压引理**：若族 `Φ n` 在紧集 `H` 上「最终等度连续」，
且逐点收敛，则在 `H` 上一致收敛。

极限族的连续性不需要单独假设：它由「最终等度连续 + 逐点收敛」自动得到
（证明的第一步用 `le_of_tendsto`）。 -/
theorem countState_tendstoUniformlyOn_of_isCompact_of_equicontinuous
    {α γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace γ]
    {H : Set α} (hHc : IsCompact H)
    (Φ : ℕ → α → γ) (Φ_lim : α → γ)
    (hequi : ∀ e > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ x ∈ H, ∀ y ∈ H, dist x y < δ → dist (Φ n x) (Φ n y) < e)
    (hpoint : ∀ x ∈ H, Tendsto (fun n => Φ n x) atTop (𝓝 (Φ_lim x))) :
    TendstoUniformlyOn Φ Φ_lim atTop H := by
  have hlim : ∀ e > 0, ∃ δ > 0, ∀ x ∈ H, ∀ y ∈ H,
      dist x y < δ → dist (Φ_lim x) (Φ_lim y) < e := by
    intro e he
    have h3 : 0 < e / 3 := by positivity
    obtain ⟨δ, hδpos, hδ⟩ := hequi (e / 3) h3
    refine ⟨δ, hδpos, fun x hx y hy hxy => ?_⟩
    have htr : Tendsto (fun m => dist (Φ m x) (Φ m y)) atTop
        (𝓝 (dist (Φ_lim x) (Φ_lim y))) :=
      (hpoint x hx).dist (hpoint y hy)
    have hle : dist (Φ_lim x) (Φ_lim y) ≤ e / 3 :=
      le_of_tendsto htr (hδ.mono fun m hm => le_of_lt (hm x hx y hy hxy))
    linarith
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  have h3 : 0 < e / 3 := by positivity
  obtain ⟨δ, hδpos, hδ⟩ := hequi (e / 3) h3
  obtain ⟨δ', hδ'pos, hδ'⟩ := hlim (e / 3) h3
  have hrpos : 0 < min δ δ' / 2 := by positivity
  obtain ⟨t, htfin, htcover⟩ :=
    Metric.totallyBounded_iff.mp hHc.totallyBounded (min δ δ' / 2) hrpos
  set S : Finset α := htfin.toFinset.filter
    (fun y => ∃ x ∈ H, dist x y < min δ δ' / 2) with hS
  have hSsub : ∀ y ∈ S, ∃ x ∈ H, dist x y < min δ δ' / 2 := fun y hy =>
    (Finset.mem_filter.mp hy).2
  set g : α → α := fun y =>
    if h : ∃ x ∈ H, dist x y < min δ δ' / 2 then h.choose else y with hg
  have hgH : ∀ y ∈ S, g y ∈ H := by
    intro y hy
    have h := hSsub y hy
    simp only [hg, dite_eq_left h]
    exact h.choose_spec.1
  have hgd : ∀ y ∈ S, dist (g y) y < min δ δ' / 2 := by
    intro y hy
    have h := hSsub y hy
    simp only [hg, dite_eq_left h]
    exact h.choose_spec.2
  have hev : ∀ᶠ n in atTop, ∀ y ∈ S, dist (Φ n (g y)) (Φ_lim (g y)) < e / 3 := by
    rw [Filter.eventually_all_finset]
    intro y hy
    exact (hpoint (g y) (hgH y hy)).eventually
      (Metric.ball_mem_nhds (Φ_lim (g y)) h3)
  filter_upwards [hδ, hev] with n hn hpn x hx
  have hxcover : x ∈ ⋃ y ∈ t, Metric.ball y (min δ δ' / 2) := htcover hx
  simp only [Set.mem_iUnion, Metric.mem_ball] at hxcover
  obtain ⟨y, hyt, hxy⟩ := hxcover
  have hyS : y ∈ S :=
    Finset.mem_filter.mpr ⟨htfin.mem_toFinset.mpr hyt, x, hx, hxy⟩
  have hzx : dist x (g y) < min δ δ' := by
    have hgy := hgd y hyS
    have h2 : dist x (g y) ≤ dist x y + dist (g y) y := by
      calc dist x (g y) ≤ dist x y + dist y (g y) := dist_triangle _ _ _
        _ = dist x y + dist (g y) y := by rw [dist_comm y (g y)]
    have hsum : dist x y + dist (g y) y < min δ δ' / 2 + min δ δ' / 2 :=
      add_lt_add hxy hgy
    have hhalf : min δ δ' / 2 + min δ δ' / 2 = min δ δ' := by ring
    linarith
  calc dist (Φ_lim x) (Φ n x)
      ≤ dist (Φ_lim x) (Φ_lim (g y)) + dist (Φ_lim (g y)) (Φ n (g y)) +
          dist (Φ n (g y)) (Φ n x) := dist_triangle4 _ _ _ _
    _ < e / 3 + e / 3 + e / 3 := by
        gcongr
        · exact hδ' x hx (g y) (hgH y hyS) (lt_of_lt_of_le hzx (min_le_right _ _))
        · rw [dist_comm]; exact hpn y hyS
        · rw [dist_comm]
          exact hn x hx (g y) (hgH y hyS) (lt_of_lt_of_le hzx (min_le_left _ _))
    _ = e := by ring

/-- 「对每个**有界 Lipschitz** 检验函数一致」判据（复值版本）。

有界连续与有界 Lipschitz 检验函数的一致收敛之间的关系见
`countState_uniformLipschitzTest_of_uniformTest`（有界连续 ⇒ 有界 Lipschitz，
单向）。 -/
def countStateUniformLipschitzTestConvergence {H : Set (E d)}
    (μ : ℕ → E d → ProbabilityMeasure (E d)) (μ_lim : E d → ProbabilityMeasure (E d)) : Prop :=
  ∀ F : E d → ℂ, (∃ K : ℝ≥0, LipschitzWith K F) → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
    TendstoUniformlyOn (fun n (h : E d) => ∫ x, F x ∂(μ n h : Measure (E d)))
      (fun h => ∫ x, F x ∂(μ_lim h : Measure (E d))) atTop H

/-- 有界连续检验函数的一致收敛蕴含有界 Lipschitz 检验函数的一致收敛
（「有界 Lipschitz ⇒ 有界连续」这一步：`LipschitzWith.continuous`）。

方向说明：这条使得本文件的 `countStateUniformTestConvergence`（有界连续，
即原文的界面）**蕴含** `countStateUniformLipschitzTestConvergence`；
这里不需要其逆命题。 -/
theorem countState_uniformLipschitzTest_of_uniformTest {H : Set (E d)}
    (μ : ℕ → E d → ProbabilityMeasure (E d)) (μ_lim : E d → ProbabilityMeasure (E d))
    (htest : countStateUniformTestConvergence (H := H) μ μ_lim) :
    countStateUniformLipschitzTestConvergence (H := H) μ μ_lim :=
  fun F ⟨_, hK⟩ => htest F hK.continuous

/-- **有界 Lipschitz 检验函数的一致收敛**。数据来自局部替代
`π_{θ₀+σₙ h}` 时，任意非负查询尺度 `γₙ` 下 `γₙ(Cₙ − n π₀)` 的律的积分
对 `h ∈ H` **一致**收敛到
`countStateLimitLaw A λ L h` 的积分。

此处假设窗口紧（`hHc : IsCompact H`）。论文中的 `H` 是紧窗口，
因而也有界（`countState_isBounded_of_isCompact`）。

上界的风险迁移需要交换 `sup_{h∈H}` 与 `n → ∞`。
风险下界使用 `countStateLaw_tendsto_of_local_alternative` 给出的逐点弱收敛。
本条由 `countStateLaw_integral_sub_le` 给出的等度连续性模数得到一致性。 -/
theorem countStateLaw_uniformLipschitzTest_of_local_alternative_scales
    (q₀ : CategoricalParameter d) (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (σ γ : ℕ → ℝ) (hσnonneg : ∀ n, 0 ≤ σ n) (hγnonneg : ∀ n, 0 ≤ γ n)
    (hσ0 : Tendsto σ atTop (𝓝 0)) (hγ0 : Tendsto γ atTop (𝓝 0))
    {lambda_lim L : ℝ} (hlam0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lambda_lim))
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * γ n * σ n) atTop (𝓝 L)) :
    countStateUniformLipschitzTestConvergence (H := H)
      (fun n h => countStateLaw (countStateLocalParameter q₀ (σ n) h) q₀ (γ n) n)
      (fun h => countStateLimitLaw A lambda_lim L h) := by
  intro F ⟨K, hKF⟩ ⟨C, hFC⟩
  refine countState_tendstoUniformlyOn_of_isCompact_of_equicontinuous (H := H) hHc
    (fun (n : ℕ) (h : E d) => ∫ x, F x ∂(countStateLaw
      (countStateLocalParameter q₀ (σ n) h) q₀
      (γ n) n : Measure (E d)))
    (fun (h : E d) => ∫ x, F x ∂(countStateLimitLaw A lambda_lim L h : Measure (E d))) ?_ ?_
  · intro e he
    have hC : Tendsto (fun n : ℕ => 4 * (d : ℝ) * (K : ℝ) *
        ((n : ℝ) * γ n * σ n)) atTop
        (𝓝 (4 * (d : ℝ) * (K : ℝ) * L)) := by
      have hconst : Tendsto (fun _ : ℕ => 4 * (d : ℝ) * (K : ℝ)) atTop
          (𝓝 (4 * (d : ℝ) * (K : ℝ))) := tendsto_const_nhds
      exact hconst.mul hscale
    have hBpos : 0 < |4 * (d : ℝ) * (K : ℝ) * L| + 1 := by positivity
    have hevC : ∀ᶠ (n : ℕ) in atTop, 4 * (d : ℝ) * (K : ℝ) *
        ((n : ℝ) * γ n * σ n) <
        |4 * (d : ℝ) * (K : ℝ) * L| + 1 :=
      hC.eventually_lt_const (by linarith [le_abs_self (4 * (d : ℝ) * (K : ℝ) * L)])
    have hmem := countState_eventually_forall_mem_openCategoricalSimplex_of_tendsto q₀
      (countState_isBounded_of_isCompact hHc) hσ0
    refine ⟨e / (|4 * (d : ℝ) * (K : ℝ) * L| + 1), div_pos he hBpos, ?_⟩
    filter_upwards [hevC, hmem] with n hnC hnmem
    intro x hx y hy hxy
    have hmain := countStateLaw_integral_sub_le (d := d) (n := n) (q := q₀)
      (σ := σ n) (γ := γ n) (K := K)
      (hσnonneg n) (hγnonneg n) F hKF (M := C) hFC
      x y (hnmem x hx) (hnmem y hy)
    have hbd : 4 * (d : ℝ) * (K : ℝ) *
        ((n : ℝ) * γ n * σ n) * ‖x - y‖ < e := by
      have h1 : 4 * (d : ℝ) * (K : ℝ) *
          ((n : ℝ) * γ n * σ n) * ‖x - y‖ ≤
          (|4 * (d : ℝ) * (K : ℝ) * L| + 1) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (le_of_lt hnC) (norm_nonneg _)
      have h2 : (|4 * (d : ℝ) * (K : ℝ) * L| + 1) * ‖x - y‖ <
          (|4 * (d : ℝ) * (K : ℝ) * L| + 1) *
            (e / (|4 * (d : ℝ) * (K : ℝ) * L| + 1)) :=
        mul_lt_mul_of_pos_left hxy hBpos
      have h3 : (|4 * (d : ℝ) * (K : ℝ) * L| + 1) *
          (e / (|4 * (d : ℝ) * (K : ℝ) * L| + 1)) = e := by
        field_simp
      linarith
    simpa only [dist_eq_norm] using lt_of_le_of_lt hmain hbd
  · intro h _hh
    have hw := countStateLaw_tendsto_of_local_alternative_scales q₀ A hA σ γ
      hσ0 hγ0 hlam0 hlambda hscale h
    have hiff := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto (Ω := E d) ℂ).mp
      hw (BoundedContinuousFunction.ofNormedAddCommGroup F hKF.continuous C hFC)
    simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hiff


/-- The theoretical γ-scaled state as a specialization of the arbitrary-scale limit. -/
theorem countStateLaw_uniformLipschitzTest_of_local_alternative (q₀ : CategoricalParameter d)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    {H : Set (E d)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim L : ℝ} (hlam0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda_lim))
    (hscale : Tendsto
      (fun n : ℕ => dpTau n (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 L)) :
    countStateUniformLipschitzTestConvergence (H := H)
      (fun (n : ℕ) (h : E d) => countStateLaw
        (countStateLocalParameter q₀ (Real.sqrt (dpSigmaSq n (ε n) (δ n))) h) q₀
        (dpGamma (ε n) (δ n)) n)
      (fun (h : E d) => countStateLimitLaw A lambda_lim L h) := by
  have hσ0 : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  exact countStateLaw_uniformLipschitzTest_of_local_alternative_scales q₀ A hA hHc
    (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)))
    (fun n => dpGamma (ε n) (δ n)) (fun _ => Real.sqrt_nonneg _)
    (fun n => dpGamma_nonneg (hε n) (hδ n)) hσ0
    (countState_tendsto_zero_of_nat_mul_sq_tendsto _
      (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda) hlam0 hlambda hscale

/-! ## 检验函数类与一致性

对所有有界连续检验函数的一致收敛（`countStateUniformTestConvergence`）
蕴含本节使用的有界 Lipschitz 版本。
这里的估计仅适用于后一类检验函数。

在紧集 `H` 上，仅有逐点弱收敛并不直接给出关于
`h` 的一致模数。对更一般的检验函数，需要额外的一致控制，
例如利用检验函数族的等度连续性或输出核的具体结构。
论文在讨论混合分布时使用了输出核的性质。 -/

end FormalDP
