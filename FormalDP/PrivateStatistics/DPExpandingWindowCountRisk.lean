import FormalDP.PrivateStatistics.CompactProfileSelection
import FormalDP.Statistics.Decision.OnePointRisk

/-!
# Expanding finite-configuration value (abstract)

The expanding-window argument in
`lem:expanding-window-count-risk`.

> If `B` has full column rank, then
> `sup_{R<∞} upC(π₀,B,J;W;R K₀) = upC(π₀,B,J;W)`
> for every `λ < ∞`.

Here `upC(·;H)` denotes the finite-window risk `eq:finite-window-count-risk`,
the infimum over the profile class `𝒦_κ^m(E_k)` of the
worst-case quadratic risk over the window `H`, where the kernel is applied to
the Gaussian input law `√(1+λ) B h + √λ G_{π₀}`.

This file is the **abstract layer** version.  The manuscript's data
`(π₀, B, J, W)` enters only through four abstract parameters:

* `input : Θ → ProbabilityMeasure E` — the state mixture, i.e.
  `h ↦ √(1+λ) B h + √λ G_{π₀}` (the paper's `E_k`-valued Gaussian mixture);
* `returnLoss : Θ → Z → ℝ≥0∞` — the action-side loss, i.e.
  `h ↦ ‖· − J h‖²_W`;
* `window : ℕ → Set Θ` — the windows `R K₀`, indexed by a
  monotone covering family (the paper's `R_j ↑ ∞`, `R K₀ ⊂ R_n K₀` eventually);
* the profile parameter `κ` together with the **whole** profile class, which
  at this level is `ProfileKernel κ E Z` itself.  Indeed
  `eq:ambient-profile` defines
  `𝒦_κ^m(E)` as exactly the Markov kernels `E → ℝ^m` obeying
  `K_x(C) ≤ e^{κ‖x−y‖} K_y(C) + Δ_κ(‖x−y‖)`, which is `ProfileKernel κ E Z`
  with `profileFactor κ d = e^{κd}` and `profileDefect κ d = Δ_κ(d)`.

Nothing about `E_k`, `dpPartitionProfileSpace`, `dpSetting` or the DP scale
asymptotics is used.

## Proof structure (mirroring the manuscript)

The left side is at most the right side by window inclusion.  If the left
side `V` is infinite the reverse inequality is immediate.  Otherwise we

1. choose `R_j ↑ ∞` and near-optimal kernels `K j` with risk at most
   `V + 1/(j+1)` on `window j`;
2. compactify the action space through an abstract compact metric model
   `W` (`emb`/`restore`), extract a common weak limit along a countable dense
   set of inputs (`exists_common_profile_subseq_dense_kernel`), and form the
   limiting ambient kernel `H.toProfileKernel` with locally uniform
   convergence on inputs (the profile TV modulus upgrades dense convergence
   to pointwise convergence: `dpExpandingWindow_fiber_tendsto_of_dense`);
3. for every **fixed** `h`, note that `h ∈ window j` eventually, so the
   Gaussian input mixture is the same for all large `j`; weak convergence of
   the output mixtures (`dpExpandingWindow_bind_tendsto`) and Portmanteau for
   the lower-semicontinuous loss
   (`dpExpandingWindow_lintegral_le_liminf_of_caps`) bound the limiting
   mixture risk by `V`;
4. restore the cemetery through `restore`
   (`dpExpandingWindow_pointRisk_restore`, whose concrete discharge is
   `onePointRestore_squaredRisk_le`) to get an honest `Z`-valued kernel with
   risk at most `V` for every `h`, and take the supremum.

## Quantifier discipline

The thresholds `R_j ↑ ∞` and the membership `h ∈ window j` are used
**pointwise in `h`**: `hmem` produces `∀ᶠ j, h ∈ window j` for each fixed `h`.
No uniformity over the window `H` is claimed or used; that is a separate
statement.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace FormalDP

/-! ## 1. The abstract finite-window value `upC` -/

section Value

variable {Θ E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  [MeasurableSpace Z]

/-- `upC(·;h)`: the extended point risk of one profile kernel at one parameter
value, against the given input law and loss.  This is the inner
`E ∫ ‖z − Jh‖²_W K_{√(1+λ)Bh+√λG_{π₀}}(dz)` of
`eq:finite-window-count-risk`. -/
def dpExpandingWindowPointRisk (κ : ℝ) (K : ProfileKernel κ E Z)
    (input : Θ → ProbabilityMeasure E) (loss : Θ → Z → ℝ≥0∞) (h : Θ) : ℝ≥0∞ :=
  ∫⁻ z, loss h z ∂((input h : Measure E).bind K.kernel)

/-- `sup_{h∈H}` of the point risk, i.e. the worst-case risk over the window. -/
def dpExpandingWindowRisk (κ : ℝ) (K : ProfileKernel κ E Z)
    (input : Θ → ProbabilityMeasure E) (loss : Θ → Z → ℝ≥0∞) (H : Set Θ) : ℝ≥0∞ :=
  ⨆ h ∈ H, dpExpandingWindowPointRisk κ K input loss h

/-- `upC(·;H)` of `eq:finite-window-count-risk`: the infimum of the window risk
over the profile class `𝒦_κ^m`.  At this level the class is the full
`ProfileKernel κ E Z`, as `eq:ambient-profile` prescribes. -/
def dpExpandingWindowValue (κ : ℝ) (input : Θ → ProbabilityMeasure E)
    (loss : Θ → Z → ℝ≥0∞) (H : Set Θ) : ℝ≥0∞ :=
  ⨅ K : ProfileKernel κ E Z, dpExpandingWindowRisk κ K input loss H

theorem dpExpandingWindowPointRisk_le_risk {κ : ℝ} {K : ProfileKernel κ E Z}
    {input : Θ → ProbabilityMeasure E} {loss : Θ → Z → ℝ≥0∞} {H : Set Θ} {h : Θ}
    (hh : h ∈ H) :
    dpExpandingWindowPointRisk κ K input loss h ≤
      dpExpandingWindowRisk κ K input loss H := by
  change dpExpandingWindowPointRisk κ K input loss h ≤
    ⨆ h ∈ H, dpExpandingWindowPointRisk κ K input loss h
  exact (le_iSup (fun _ : h ∈ H => dpExpandingWindowPointRisk κ K input loss h) hh).trans
    (le_iSup (fun h' => ⨆ _ : h' ∈ H, dpExpandingWindowPointRisk κ K input loss h') h)

/-- The window risk is monotone in the window.  This is the paper's
"the left side is at most the right side". -/
theorem dpExpandingWindowRisk_mono {κ : ℝ} {K : ProfileKernel κ E Z}
    {input : Θ → ProbabilityMeasure E} {loss : Θ → Z → ℝ≥0∞} {H H' : Set Θ}
    (hHH : H ⊆ H') :
    dpExpandingWindowRisk κ K input loss H ≤ dpExpandingWindowRisk κ K input loss H' := by
  change (⨆ h ∈ H, dpExpandingWindowPointRisk κ K input loss h) ≤
    ⨆ h ∈ H', dpExpandingWindowPointRisk κ K input loss h
  refine iSup_le fun h => iSup_le fun hh => ?_
  exact (le_iSup (fun _ : h ∈ H' => dpExpandingWindowPointRisk κ K input loss h)
      (hHH hh)).trans
    (le_iSup (fun h' => ⨆ _ : h' ∈ H', dpExpandingWindowPointRisk κ K input loss h') h)

/-- `upC(·;H)` is monotone in the window. -/
theorem dpExpandingWindowValue_mono {κ : ℝ} {input : Θ → ProbabilityMeasure E}
    {loss : Θ → Z → ℝ≥0∞} {H H' : Set Θ} (hHH : H ⊆ H') :
    dpExpandingWindowValue κ input loss H ≤ dpExpandingWindowValue κ input loss H' := by
  refine le_iInf fun K => ?_
  exact (iInf_le (fun K : ProfileKernel κ E Z => dpExpandingWindowRisk κ K input loss H)
    K).trans (dpExpandingWindowRisk_mono hHH)

/-- Near-optimal kernel selection: if the finite value is below `a`, some
profile kernel has window risk below `a`.  This is the paper's "choose a
kernel `K^{(j)}` whose risk on `R_j K₀` is at most `V + 1/j`". -/
theorem dpExpandingWindow_exists_risk_lt {κ : ℝ} {input : Θ → ProbabilityMeasure E}
    {loss : Θ → Z → ℝ≥0∞} {H : Set Θ} {a : ℝ≥0∞}
    (ha : dpExpandingWindowValue κ input loss H < a) :
    ∃ K : ProfileKernel κ E Z, dpExpandingWindowRisk κ K input loss H < a :=
  iInf_lt_iff.mp ha

end Value

/-! ## 2. Portmanteau for the lower-semicontinuous compactified loss

The manuscript's loss is `‖z − Jh‖²_W`, extended by `+∞` at the cemetery of
the compactification.  Its essential abstract property is that it is the
supremum of a monotone sequence of bounded continuous *caps*.  In the concrete
`OnePoint` setting this is `onePointSquaredLoss_eq_iSup_cap` with
`continuous_onePointSquaredLossCap`.

The `+∞`-valued loss makes this step incompatible with the library's
`lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure`,
which only accepts a continuous *real* test.  The caps route below is the
direct extended version; it needs no metric on the output beyond compactness
of the caps. -/

section Caps

variable {W : Type*} [PseudoMetricSpace W] [T2Space W] [MeasurableSpace W]
  [BorelSpace W] [SecondCountableTopology W] [CompactSpace W]

omit [T2Space W] [SecondCountableTopology W] in
/-- Cap Portmanteau for a lower-semicontinuous `ℝ≥0∞`-valued loss on a compact
metric space: the risk of a weak limit is at most the liminf of the risks.  No
moment or uniform integrability assumption is made; the infinite values are
handled by the monotone cap exhaustion. -/
theorem dpExpandingWindow_lintegral_le_liminf_of_caps
    {loss : W → ℝ≥0∞} {cap : ℕ → W → ℝ}
    (hcont : ∀ k, Continuous (cap k))
    (hnn : ∀ k w, 0 ≤ cap k w)
    (hmono : ∀ k w, cap k w ≤ cap (k + 1) w)
    (hsup : ∀ w, loss w = ⨆ k, ENNReal.ofReal (cap k w))
    (P : ℕ → ProbabilityMeasure W) (Q : ProbabilityMeasure W)
    (hP : Tendsto P atTop (𝓝 Q)) :
    (∫⁻ w, loss w ∂(Q : Measure W)) ≤
      liminf (fun n => ∫⁻ w, loss w ∂(P n : Measure W)) atTop := by
  have hcap_meas (k : ℕ) : Measurable (fun w : W => ENNReal.ofReal (cap k w)) :=
    ENNReal.measurable_ofReal.comp (hcont k).measurable
  have hcap_mono : Monotone (fun k : ℕ => fun w : W => ENNReal.ofReal (cap k w)) :=
    monotone_nat_of_le_succ fun k w => ENNReal.ofReal_le_ofReal (hmono k w)
  have hQ : (∫⁻ w, loss w ∂(Q : Measure W)) =
      ⨆ k, ∫⁻ w, ENNReal.ofReal (cap k w) ∂(Q : Measure W) := by
    rw [show loss = fun w => ⨆ k, ENNReal.ofReal (cap k w) from funext hsup]
    exact lintegral_iSup hcap_meas hcap_mono
  rw [hQ]
  refine iSup_le fun k => ?_
  let F : W →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨fun w => ⟨cap k w, hnn k w⟩, (hcont k).subtype_mk _⟩
  have hFcoe (w : W) : (F w : ℝ≥0∞) = ENNReal.ofReal (cap k w) :=
    ENNReal.ofReal_coe_nnreal.symm
  have htend := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hP) F
  have hQeq : (∫⁻ w, ENNReal.ofReal (cap k w) ∂(Q : Measure W)) =
      ∫⁻ w, (F w : ℝ≥0∞) ∂(Q : Measure W) :=
    lintegral_congr fun w => (hFcoe w).symm
  have hPeq (n : ℕ) : (∫⁻ w, ENNReal.ofReal (cap k w) ∂(P n : Measure W)) =
      ∫⁻ w, (F w : ℝ≥0∞) ∂(P n : Measure W) :=
    lintegral_congr fun w => (hFcoe w).symm
  have hQlim : (∫⁻ w, ENNReal.ofReal (cap k w) ∂(Q : Measure W)) =
      liminf (fun n => ∫⁻ w, ENNReal.ofReal (cap k w) ∂(P n : Measure W)) atTop := by
    have hcongr : (fun n => ∫⁻ w, (F w : ℝ≥0∞) ∂(P n : Measure W)) =
        (fun n => ∫⁻ w, ENNReal.ofReal (cap k w) ∂(P n : Measure W)) :=
      funext fun n => (hPeq n).symm
    rw [hQeq, ← htend.liminf_eq, hcongr]
  rw [hQlim]
  exact (liminf_le_liminf (Eventually.of_forall fun n =>
      lintegral_mono fun w => by
        rw [hsup w]
        exact le_iSup (fun k => ENNReal.ofReal (cap k w)) k)
    (by isBoundedDefault) (by isBoundedDefault))

/-- A uniform bound on the whole sequence bounds the liminf. -/
theorem dpExpandingWindow_liminf_le_of_eventually_le {u : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ᶠ n in atTop, u n ≤ b) : liminf u atTop ≤ b := by
  refine liminf_le_of_le ⟨0, Eventually.of_forall fun n => zero_le⟩ fun c hc => ?_
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hc.and h)
  exact (hn n le_rfl).1.trans (hn n le_rfl).2

end Caps

/-! ## 3. Weak convergence of output mixtures for a fixed input law -/

section Mixture

variable {E W : Type*} [MeasurableSpace W]

/-- The fibre of a profile kernel, viewed as a probability law. -/
def dpExpandingWindowFiber {κ : ℝ} {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (K : ProfileKernel κ E W) (x : E) : ProbabilityMeasure W :=
  ⟨K.kernel x, inferInstance⟩

@[simp] theorem dpExpandingWindowFiber_coe {κ : ℝ} {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (K : ProfileKernel κ E W) (x : E) :
    (dpExpandingWindowFiber K x : Measure W) = K.kernel x := rfl

/-- The output law of a profile kernel fed with a probability input law, i.e.
the paper's Gaussian kernel output mixture `∫ K_x N(dx)`. -/
def dpExpandingWindowOutputLaw {κ : ℝ} {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (K : ProfileKernel κ E W) (P : ProbabilityMeasure E) :
    ProbabilityMeasure W :=
  ⟨(P : Measure E).bind K.kernel, inferInstance⟩

@[simp] theorem dpExpandingWindowOutputLaw_coe {κ : ℝ} {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] (K : ProfileKernel κ E W)
    (P : ProbabilityMeasure E) :
    (dpExpandingWindowOutputLaw K P : Measure W) = (P : Measure E).bind K.kernel :=
  rfl

/-- `bind` commutes with a deterministic kernel postprocessing.  Stated here
because the compactification is a postprocessing of the near-optimal kernels. -/
theorem dpExpandingWindow_bind_map {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure α) (K : Kernel α β) (f : β → γ) (hf : Measurable f) :
    P.bind (K.map f) = (P.bind K).map f := by
  ext s hs
  rw [Measure.bind_apply hs (K.map f).aemeasurable, Measure.map_apply hf hs,
    Measure.bind_apply (hf hs) K.aemeasurable]
  exact lintegral_congr fun x => by
    rw [Kernel.map_apply K hf x, Measure.map_apply hf hs]

/-- Weak convergence of the fibres of a sequence of profile kernels, at a
**fixed** input law, gives weak convergence of the output mixtures.  Only
pointwise fibre convergence is needed for a fixed input law: the profile class
supplies the uniform domination through the Markov property. -/
theorem dpExpandingWindow_bind_tendsto {κ : ℝ} {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [TopologicalSpace W]
    [OpensMeasurableSpace W] [CompactSpace W]
    (P₀ : ProbabilityMeasure E) (Kseq : ℕ → ProfileKernel κ E W)
    (K_lim : ProfileKernel κ E W)
    (hfiber : ∀ x : E, Tendsto (fun n => dpExpandingWindowFiber (Kseq n) x) atTop
      (𝓝 (dpExpandingWindowFiber K_lim x))) :
    Tendsto (fun n => dpExpandingWindowOutputLaw (Kseq n) P₀) atTop
      (𝓝 (dpExpandingWindowOutputLaw K_lim P₀)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro F
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ w : W, F w ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range F.continuous).bddAbove
    exact ⟨C, fun w => hC ⟨w, rfl⟩⟩
  have hFmeas : Measurable fun w : W => (F w : ℝ≥0∞) :=
    F.continuous.measurable.coe_nnreal_ennreal
  have hmeas (n : ℕ) : Measurable
      (fun x : E => ∫⁻ w, (F w : ℝ≥0∞) ∂(Kseq n).kernel x) :=
    Measurable.lintegral_kernel (κ := (Kseq n).kernel) hFmeas
  have hbound (n : ℕ) : (fun x : E => ∫⁻ w, (F w : ℝ≥0∞) ∂(Kseq n).kernel x)
      ≤ᵐ[(P₀ : Measure E)] fun _ => (C : ℝ≥0∞) := by
    refine Eventually.of_forall fun x => ?_
    calc (∫⁻ w, (F w : ℝ≥0∞) ∂(Kseq n).kernel x)
        ≤ ∫⁻ _w, (C : ℝ≥0∞) ∂(Kseq n).kernel x :=
          lintegral_mono fun w => ENNReal.coe_le_coe.mpr (hC w)
      _ = (C : ℝ≥0∞) := by simp
  have hfin : (∫⁻ _x : E, (C : ℝ≥0∞) ∂(P₀ : Measure E)) ≠ ∞ := by
    rw [lintegral_const]
    simp [ENNReal.coe_ne_top]
  have hlim : ∀ᵐ x ∂(P₀ : Measure E), Tendsto
      (fun n => ∫⁻ w, (F w : ℝ≥0∞) ∂(Kseq n).kernel x) atTop
      (𝓝 (∫⁻ w, (F w : ℝ≥0∞) ∂K_lim.kernel x)) :=
    Eventually.of_forall fun x =>
      (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp (hfiber x)) F
  have hDCT := tendsto_lintegral_of_dominated_convergence
    (fun _ : E => (C : ℝ≥0∞)) hmeas hbound hfin hlim
  have hL (n : ℕ) :
      (∫⁻ w, (F w : ℝ≥0∞) ∂(dpExpandingWindowOutputLaw (Kseq n) P₀ : Measure W)) =
        ∫⁻ x, ∫⁻ w, (F w : ℝ≥0∞) ∂(Kseq n).kernel x ∂(P₀ : Measure E) := by
    rw [dpExpandingWindowOutputLaw_coe]
    exact Measure.lintegral_bind (Kseq n).kernel.aemeasurable hFmeas.aemeasurable
  have hLlim :
      (∫⁻ w, (F w : ℝ≥0∞) ∂(dpExpandingWindowOutputLaw K_lim P₀ : Measure W)) =
        ∫⁻ x, ∫⁻ w, (F w : ℝ≥0∞) ∂K_lim.kernel x ∂(P₀ : Measure E) := by
    rw [dpExpandingWindowOutputLaw_coe]
    exact Measure.lintegral_bind K_lim.kernel.aemeasurable hFmeas.aemeasurable
  rw [hLlim]
  exact hDCT.congr' (Eventually.of_forall fun n => (hL n).symm)

end Mixture

/-! ## 4. From dense-set convergence to pointwise fibre convergence

`exists_common_profile_subseq_dense_kernel` provides weak convergence only on a
countable dense set of inputs, and `DenseProfileKernelExtension` provides an
actual ambient kernel.  The profile TV modulus upgrades the dense convergence
to convergence at every input; this is the paper's "closedness of the profile
inequalities and the common profile TV modulus give a limiting compactified
ambient kernel with locally uniform weak convergence on input compact sets",
used below only pointwise. -/

section Dense

variable {E W : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [PseudoMetricSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W]

omit [BorelSpace E] [T2Space W] in
/-- Dense-set convergence plus the profile TV modulus gives convergence at
every input.  This is the paper's "locally uniform convergence on input compact
sets", used below only pointwise. -/
theorem dpExpandingWindow_fiber_tendsto_of_dense {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {D : Set E} (hDense : Dense D)
    (Kseq : ℕ → ProfileKernel κ E W)
    (H : DenseProfileKernelExtension (Z := W) κ D)
    (hQ : ∀ d : D, Tendsto (fun n => dpExpandingWindowFiber (Kseq n) (d : E)) atTop
      (𝓝 (H.law d))) :
    ∀ x : E, Tendsto (fun n => dpExpandingWindowFiber (Kseq n) x) atTop
      (𝓝 (H.limitLaw x)) := by
  intro x
  obtain ⟨dd, hdd⟩ := denseInput_exists_sequence hDense x
  have hε : Tendsto (fun j => dpProfileOmega κ (dist x (dd j : E))) atTop (𝓝 0) := by
    have hdist : Tendsto (fun j => dist x (dd j : E)) atTop (𝓝 0) := by
      have hp : Tendsto (fun j => (x, (dd j : E))) atTop (𝓝 (x, x)) :=
        tendsto_const_nhds.prodMk_nhds hdd
      simpa [Function.comp_def] using (continuous_dist.tendsto (x, x)).comp hp
    simpa [Function.comp_def, dpProfileOmega, dpProfilePhi_zero] using
      ((dpProfileOmega_continuous κ).tendsto 0).comp hdist
  have hεnn : ∀ j, 0 ≤ dpProfileOmega κ (dist x (dd j : E)) :=
    fun j => dpProfileOmega_nonneg hκ dist_nonneg
  have hTV : ∀ j, limsup (fun n => probabilityTV
      (dpExpandingWindowFiber (Kseq n) x : Measure W)
      (dpExpandingWindowFiber (Kseq n) (dd j : E) : Measure W)) atTop ≤
      ENNReal.ofReal (dpProfileOmega κ (dist x (dd j : E))) := by
    intro j
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
    exact (Kseq n).probabilityTV_le_profileOmega hκ hκ1 x (dd j : E)
  exact H.weak_tendsto_of_dense_approximation hκ hκ1
    (P := fun n => dpExpandingWindowFiber (Kseq n) x)
    (Q := fun d n => dpExpandingWindowFiber (Kseq n) (d : E))
    (hQ := hQ) (u := dd) (x := x) (hu := hdd)
    (ε := fun j => dpProfileOmega κ (dist x (dd j : E)))
    (hε_nonneg := hεnn) (hε := hε) (hTV := hTV)

end Dense

/-! ## 5. Compactification and restoration of the risk

The compactified loss is lower-semicontinuous because it is `+∞` at the
cemetery; the restoration map post-processes the cemetery to one fixed
action and never increases the risk.  In the `OnePoint` model these are
exactly `onePointSquaredLoss (J h)` and `onePointRestore fallback`, and the
restoration inequality is the pointwise core of
`onePointRestore_squaredRisk_le`. -/

section Transfer

variable {Θ E Z W : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  [MeasurableSpace Z] [MeasurableSpace W]

/-- Compactifying a kernel through `emb` does not change the risk, provided
`emb` is loss-preserving.  This is `onePointMap_squaredLoss` at the level of
output mixtures. -/
theorem dpExpandingWindow_pointRisk_compactify {κ : ℝ} (K : ProfileKernel κ E Z)
    (emb : Z → W) (hemb : Measurable emb)
    (input : Θ → ProbabilityMeasure E) (loss : Θ → W → ℝ≥0∞)
    (returnLoss : Θ → Z → ℝ≥0∞)
    (hloss : ∀ h, Measurable (loss h)) (hreturnLoss : ∀ h, Measurable (returnLoss h))
    (hloss_emb : ∀ h z, loss h (emb z) = returnLoss h z) (h : Θ) :
    dpExpandingWindowPointRisk κ (K.postprocess emb hemb) input loss h =
      dpExpandingWindowPointRisk κ K input returnLoss h := by
  rw [dpExpandingWindowPointRisk, dpExpandingWindowPointRisk]
  calc (∫⁻ w, loss h w ∂((input h : Measure E).bind (K.postprocess emb hemb).kernel))
      = ∫⁻ x, ∫⁻ w, loss h w ∂(K.postprocess emb hemb).kernel x ∂(input h : Measure E) :=
        Measure.lintegral_bind (K.postprocess emb hemb).kernel.aemeasurable
          (hloss h).aemeasurable
    _ = ∫⁻ x, ∫⁻ w, loss h w ∂(K.kernel x).map emb ∂(input h : Measure E) := by
        simp only [ProfileKernel.postprocess_kernel]
    _ = ∫⁻ x, ∫⁻ z, loss h (emb z) ∂K.kernel x ∂(input h : Measure E) :=
        lintegral_congr fun x => lintegral_map (hloss h) hemb
    _ = ∫⁻ x, ∫⁻ z, returnLoss h z ∂K.kernel x ∂(input h : Measure E) :=
        lintegral_congr fun x => lintegral_congr fun z => hloss_emb h z
    _ = ∫⁻ z, returnLoss h z ∂((input h : Measure E).bind K.kernel) :=
        (Measure.lintegral_bind K.kernel.aemeasurable (hreturnLoss h).aemeasurable).symm

/-- Restoring the cemetery through `restore` never increases the risk,
provided `restore` pulls the compactified loss back above the return loss.
This is the pointwise core of `onePointRestore_squaredRisk_le`. -/
theorem dpExpandingWindow_pointRisk_restore {κ : ℝ} (K : ProfileKernel κ E W)
    (restore : W → Z) (hrestore : Measurable restore)
    (input : Θ → ProbabilityMeasure E) (returnLoss : Θ → Z → ℝ≥0∞)
    (loss : Θ → W → ℝ≥0∞)
    (hloss : ∀ h, Measurable (loss h)) (hreturnLoss : ∀ h, Measurable (returnLoss h))
    (hloss_restore : ∀ h w, returnLoss h (restore w) ≤ loss h w) (h : Θ) :
    dpExpandingWindowPointRisk κ (K.postprocess restore hrestore) input returnLoss h ≤
      dpExpandingWindowPointRisk κ K input loss h := by
  rw [dpExpandingWindowPointRisk, dpExpandingWindowPointRisk]
  calc (∫⁻ z, returnLoss h z
          ∂((input h : Measure E).bind (K.postprocess restore hrestore).kernel))
      = ∫⁻ x, ∫⁻ z, returnLoss h z
          ∂(K.postprocess restore hrestore).kernel x ∂(input h : Measure E) :=
        Measure.lintegral_bind (K.postprocess restore hrestore).kernel.aemeasurable
          (hreturnLoss h).aemeasurable
    _ = ∫⁻ x, ∫⁻ z, returnLoss h z ∂(K.kernel x).map restore ∂(input h : Measure E) := by
        simp only [ProfileKernel.postprocess_kernel]
    _ = ∫⁻ x, ∫⁻ w, returnLoss h (restore w) ∂K.kernel x ∂(input h : Measure E) :=
        lintegral_congr fun x => lintegral_map (hreturnLoss h) hrestore
    _ ≤ ∫⁻ x, ∫⁻ w, loss h w ∂K.kernel x ∂(input h : Measure E) :=
        lintegral_mono fun x => lintegral_mono fun w => hloss_restore h w
    _ = ∫⁻ w, loss h w ∂((input h : Measure E).bind K.kernel) :=
        (Measure.lintegral_bind K.kernel.aemeasurable (hloss h).aemeasurable).symm

end Transfer

/-! ## 6. The expanding-window identity

This is `eq:expanding-window-risk-limit`.  All four abstract parameters enter:
the state mixture `input`, the return loss, the window family, and the profile
parameter.  The compact metric model `W` of the compactified action space, the
compactifying map `emb` and the restoring map `restore` are the only extra
data; the manuscript's "full column rank of `B`" is what guarantees that the
windows `R K₀` are monotone and cover the parameter space, which is stated
here directly as `hwindow_mono` and `hwindow_cover`. -/

section Main

variable {Θ E Z W : Type*}
  [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Z]
  [PseudoMetricSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W] [CompactSpace W]

/-- The compactification proof constructs an actual full-space kernel
below the supremum of finite window values. -/
theorem dpExpandingWindow_exists_risk_le_iSup_window
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (emb : Z → W) (hemb : Measurable emb)
    (restore : W → Z) (hrestore : Measurable restore)
    (returnLoss : Θ → Z → ℝ≥0∞) (hreturnLoss : ∀ h, Measurable (returnLoss h))
    (loss : Θ → W → ℝ≥0∞) (hloss : ∀ h, Measurable (loss h))
    (hloss_emb : ∀ h z, loss h (emb z) = returnLoss h z)
    (hloss_restore : ∀ h w, returnLoss h (restore w) ≤ loss h w)
    (hloss_caps : ∀ h, ∃ cap : ℕ → W → ℝ,
      (∀ k, Continuous (cap k)) ∧ (∀ k w, 0 ≤ cap k w) ∧
      (∀ k w, cap k w ≤ cap (k + 1) w) ∧
      (∀ w, loss h w = ⨆ k, ENNReal.ofReal (cap k w)))
    (input : Θ → ProbabilityMeasure E)
    (window : ℕ → Set Θ) (hwindow_mono : Monotone window)
    (hwindow_cover : (⋃ j, window j) = Set.univ)
    (hV : (⨆ j : ℕ, dpExpandingWindowValue κ input returnLoss (window j)) ≠ ∞) :
    ∃ K : ProfileKernel κ E Z, dpExpandingWindowRisk κ K input returnLoss Set.univ ≤
      ⨆ j : ℕ, dpExpandingWindowValue κ input returnLoss (window j) := by
  classical
  -- 近优核族
  have hnear : ∀ j : ℕ, ∃ K : ProfileKernel κ E Z,
      dpExpandingWindowRisk κ K input returnLoss (window j) <
        (⨆ j : ℕ, dpExpandingWindowValue κ input returnLoss (window j)) +
          ENNReal.ofReal ((j : ℝ) + 1)⁻¹ := by
    intro j
    refine dpExpandingWindow_exists_risk_lt ?_
    refine (le_iSup (fun j : ℕ =>
      dpExpandingWindowValue κ input returnLoss (window j)) j).trans_lt ?_
    refine ENNReal.lt_add_right hV ?_
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity : (0 : ℝ) < (j : ℝ) + 1))).ne'
  choose K hK using hnear
  -- 稠密输入集
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  -- 压实后的核族
  let Kc : ℕ → ProfileKernel κ E W := fun j => (K j).postprocess emb hemb
  let μD : D → ℕ → ProbabilityMeasure W := fun d j =>
    dpExpandingWindowFiber (Kc j) (d : E)
  have hineq : ∀ i j : D, ∀ᶠ n in atTop, ∀ A : Set W, MeasurableSet A →
      (μD i n : Measure W) A ≤
        profileFactor κ (dist (i : E) (j : E)) * (μD j n : Measure W) A +
          profileDefect κ (dist (i : E) (j : E)) :=
    fun i j => Eventually.of_forall fun n A hA => (Kc n).profile (i : E) (j : E) A hA
  obtain ⟨u, hu, law, hweak, Ktil, hKtil⟩ :=
    exists_common_profile_subseq_dense_kernel hDc hDd κ hκ hκ1 μD
      (fun i j _ => profileFactor κ (dist (i : E) (j : E)))
      (fun i j _ => profileDefect κ (dist (i : E) (j : E)))
      (fun i j => tendsto_const_nhds) (fun i j => tendsto_const_nhds) hineq
  have hlaw : ∀ x y : D, ∀ A : Set W, MeasurableSet A →
      (law x : Measure W) A ≤
        profileFactor κ (dist (x : E) (y : E)) * (law y : Measure W) A +
          profileDefect κ (dist (x : E) (y : E)) := by
    intro x y A hA
    rw [← hKtil x, ← hKtil y]
    exact Ktil.profile (x : E) (y : E) A hA
  let H := DenseProfileKernelExtension.ofDenseLaws hDd law hκ hκ1 hlaw
  have hweak' : ∀ d : D, Tendsto (fun n => μD d (u n)) atTop (𝓝 (H.law d)) := by
    intro d
    have hd := hweak d
    simpa only [Function.comp_def, H,
      DenseProfileKernelExtension.ofDenseLaws_law] using hd
  have hfiber : ∀ x : E, Tendsto (fun n => dpExpandingWindowFiber (Kc (u n)) x)
      atTop (𝓝 (H.limitLaw x)) :=
    dpExpandingWindow_fiber_tendsto_of_dense hκ hκ1 hDd
      (fun n => Kc (u n)) H hweak'
  -- 逐点的窗口最终包含
  have hmem : ∀ h : Θ, ∀ᶠ j in atTop, h ∈ window j := by
    intro h
    have hunion : h ∈ ⋃ j, window j := by simp [hwindow_cover]
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hunion
    exact eventually_atTop.mpr ⟨j₀, fun j hj => hwindow_mono hj hj₀⟩
  -- 每个固定 h 的风险上界
  have hpoint : ∀ h : Θ,
      dpExpandingWindowPointRisk κ H.toProfileKernel input loss h ≤
        (⨆ j : ℕ, dpExpandingWindowValue κ input returnLoss (window j)) := by
    intro h
    obtain ⟨cap, hcap_cont, hcap_nn, hcap_mono, hcap_sup⟩ := hloss_caps h
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hOut : Tendsto
        (fun n => dpExpandingWindowOutputLaw (Kc (u n)) (input h)) atTop
        (𝓝 (dpExpandingWindowOutputLaw H.toProfileKernel (input h))) :=
      dpExpandingWindow_bind_tendsto (input h) (fun n => Kc (u n))
        H.toProfileKernel hfiber
    refine (dpExpandingWindow_lintegral_le_liminf_of_caps hcap_cont hcap_nn
      hcap_mono hcap_sup _ _ hOut).trans ?_
    refine dpExpandingWindow_liminf_le_of_eventually_le ?_
    -- (u n + 1)⁻¹ → 0
    have hδreal : Tendsto (fun n : ℕ => ((u n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ)
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hu.tendsto_atTop))
    have hδ : Tendsto (fun n => ENNReal.ofReal ((u n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.tendsto_ofReal hδreal
    have hsmall : ∀ᶠ n in atTop,
        ENNReal.ofReal ((u n : ℝ) + 1)⁻¹ ≤ (ε : ℝ≥0∞) := by
      have hmemIio : ∀ᶠ n in atTop,
          ENNReal.ofReal ((u n : ℝ) + 1)⁻¹ ∈ Set.Iio (ε : ℝ≥0∞) :=
        hδ.eventually (Iio_mem_nhds (by exact_mod_cast hε))
      filter_upwards [hmemIio] with n hn using le_of_lt hn
    filter_upwards [hu.tendsto_atTop.eventually (hmem h), hsmall] with n hmn hδn
    calc dpExpandingWindowPointRisk κ (Kc (u n)) input loss h
        = dpExpandingWindowPointRisk κ (K (u n)) input returnLoss h :=
          dpExpandingWindow_pointRisk_compactify (K (u n)) emb hemb input loss
            returnLoss hloss hreturnLoss hloss_emb h
      _ ≤ dpExpandingWindowRisk κ (K (u n)) input returnLoss (window (u n)) :=
          dpExpandingWindowPointRisk_le_risk hmn
      _ ≤ (⨆ j : ℕ, dpExpandingWindowValue κ input returnLoss (window j)) +
            ENNReal.ofReal ((u n : ℝ) + 1)⁻¹ := le_of_lt (hK (u n))
      _ ≤ (⨆ j : ℕ, dpExpandingWindowValue κ input returnLoss (window j)) +
            (ε : ℝ≥0∞) :=
          add_le_add_right hδn
            (⨆ j : ℕ, dpExpandingWindowValue κ input returnLoss (window j))
  -- 限制回 Z
  refine ⟨H.toProfileKernel.postprocess restore hrestore, ?_⟩
  refine iSup₂_le fun h _ => ?_
  exact (dpExpandingWindow_pointRisk_restore H.toProfileKernel restore hrestore input
    returnLoss loss hloss hreturnLoss hloss_restore h).trans (hpoint h)

theorem dpExpandingWindow_iSup_window_eq_iInf
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (emb : Z → W) (hemb : Measurable emb)
    (restore : W → Z) (hrestore : Measurable restore)
    (returnLoss : Θ → Z → ℝ≥0∞) (hreturnLoss : ∀ h, Measurable (returnLoss h))
    (loss : Θ → W → ℝ≥0∞) (hloss : ∀ h, Measurable (loss h))
    (hloss_emb : ∀ h z, loss h (emb z) = returnLoss h z)
    (hloss_restore : ∀ h w, returnLoss h (restore w) ≤ loss h w)
    (hloss_caps : ∀ h, ∃ cap : ℕ → W → ℝ,
      (∀ k, Continuous (cap k)) ∧ (∀ k w, 0 ≤ cap k w) ∧
      (∀ k w, cap k w ≤ cap (k + 1) w) ∧
      (∀ w, loss h w = ⨆ k, ENNReal.ofReal (cap k w)))
    (input : Θ → ProbabilityMeasure E)
    (window : ℕ → Set Θ) (hwindow_mono : Monotone window)
    (hwindow_cover : (⋃ j, window j) = Set.univ) :
    (⨆ j : ℕ, dpExpandingWindowValue κ input returnLoss (window j)) =
      dpExpandingWindowValue κ input returnLoss Set.univ := by
  apply le_antisymm
  · exact iSup_le fun j => dpExpandingWindowValue_mono (Set.subset_univ _)
  · by_cases hV : (⨆ j : ℕ, dpExpandingWindowValue κ input returnLoss (window j)) = ∞
    · rw [hV]
      exact le_top
    obtain ⟨K, hK⟩ := dpExpandingWindow_exists_risk_le_iSup_window κ hκ hκ1
      emb hemb restore hrestore returnLoss hreturnLoss loss hloss hloss_emb hloss_restore
      hloss_caps input window hwindow_mono hwindow_cover hV
    exact (iInf_le (fun K : ProfileKernel κ E Z =>
      dpExpandingWindowRisk κ K input returnLoss Set.univ) K).trans hK

/-- Every finite full-space value with the stated compactifiable loss has
an actual minimizing profile kernel. No minimizing kernel is supplied. -/
theorem dpExpandingWindow_value_attained
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (emb : Z → W) (hemb : Measurable emb)
    (restore : W → Z) (hrestore : Measurable restore)
    (returnLoss : Θ → Z → ℝ≥0∞) (hreturnLoss : ∀ h, Measurable (returnLoss h))
    (loss : Θ → W → ℝ≥0∞) (hloss : ∀ h, Measurable (loss h))
    (hloss_emb : ∀ h z, loss h (emb z) = returnLoss h z)
    (hloss_restore : ∀ h w, returnLoss h (restore w) ≤ loss h w)
    (hloss_caps : ∀ h, ∃ cap : ℕ → W → ℝ,
      (∀ k, Continuous (cap k)) ∧ (∀ k w, 0 ≤ cap k w) ∧
      (∀ k w, cap k w ≤ cap (k + 1) w) ∧
      (∀ w, loss h w = ⨆ k, ENNReal.ofReal (cap k w)))
    (input : Θ → ProbabilityMeasure E)
    (hV : dpExpandingWindowValue κ input returnLoss Set.univ ≠ ∞) :
    ∃ K : ProfileKernel κ E Z,
      dpExpandingWindowRisk κ K input returnLoss Set.univ =
        dpExpandingWindowValue κ input returnLoss Set.univ := by
  obtain ⟨K, hK⟩ := dpExpandingWindow_exists_risk_le_iSup_window κ hκ hκ1
    emb hemb restore hrestore returnLoss hreturnLoss loss hloss hloss_emb hloss_restore
    hloss_caps input (fun _ : ℕ => Set.univ) (fun _ _ _ => Set.Subset.rfl)
    (by
      apply Set.eq_univ_of_forall
      intro h
      exact Set.mem_iUnion.mpr ⟨0, Set.mem_univ h⟩)
    (by simpa only [iSup_const] using hV)
  simp only [iSup_const] at hK
  exact ⟨K, hK.antisymm (iInf_le (fun K : ProfileKernel κ E Z =>
    dpExpandingWindowRisk κ K input returnLoss Set.univ) K)⟩

end Main

end FormalDP
