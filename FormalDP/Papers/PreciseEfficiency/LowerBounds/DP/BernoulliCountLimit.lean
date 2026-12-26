import FormalDP.Statistics.Models.Categorical.CountLimits
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.BernoulliRepresentation
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology RealInnerProductSpace NNReal

namespace FormalDP

/-- The interior one-coordinate categorical parameter used by the actual
Bernoulli count experiment.  This copy keeps the lower-bound module below
the application layer. -/
def bernoulliCountCategoricalParameter (q : Set.Ioo (0 : ℝ) 1) :
    CategoricalParameter 1 :=
  ⟨WithLp.toLp 2 (fun _ => q.val), (fun _ => q.property.1),
    by simpa using q.property.2⟩

@[simp] theorem bernoulliCountCategoricalParameter_coordinate
    (q : Set.Ioo (0 : ℝ) 1) :
    (bernoulliCountCategoricalParameter q).val 0 = q.val := rfl

/-! A scalar interface to the genuine two-category experiment.  The
observation is the indicator of `some 0`, centered at the row parameter. -/

def bernoulliCenteredAtom (q : CategoricalParameter 1)
    (a : Option (Fin 1)) : ℝ :=
  categoricalIndicator a 0 - q.val 0

theorem bernoulliCenteredAtom_measurable (q : CategoricalParameter 1) :
    Measurable (bernoulliCenteredAtom q) := measurable_of_countable _

theorem bernoulliCenteredAtom_bound (q : CategoricalParameter 1) (a : Option (Fin 1)) :
    |bernoulliCenteredAtom q a| ≤ 1 := by
  have hq0 : 0 ≤ q.val 0 := (q.property.1 0).le
  have hq1' : q.val 0 < 1 := by simpa using q.property.2
  have hq1 : q.val 0 ≤ 1 := hq1'.le
  cases a with
  | none =>
      simp [bernoulliCenteredAtom, categoricalIndicator, hq0]
      rw [abs_of_nonneg hq0]
      exact hq1
  | some i =>
      fin_cases i
      simp [bernoulliCenteredAtom, categoricalIndicator]
      rw [abs_of_nonneg (sub_nonneg.mpr hq1)]
      linarith

theorem bernoulliCenteredAtom_mean (q : CategoricalParameter 1) :
    ∫ a, bernoulliCenteredAtom q a ∂categoricalLaw q = 0 := by
  rw [categoricalLaw_integral]
  simp [bernoulliCenteredAtom, categoricalWeight, categoricalIndicator]
  ring

theorem bernoulliCenteredAtom_secondMoment (q : CategoricalParameter 1) :
    (∫ a, (bernoulliCenteredAtom q a)^2 ∂categoricalLaw q) =
      q.val 0 * (1 - q.val 0) := by
  rw [categoricalLaw_integral]
  simp [bernoulliCenteredAtom, categoricalWeight, categoricalIndicator]
  ring

/-! The direct scalar law of the actual count state, with a fixed center `p₀`.
The source measure is the finite iid categorical law; no external noise law is
used. -/

def bernoulliScaledCountLaw
  (q : ℕ → CategoricalParameter 1) (γ : ℕ → ℝ) (p₀ : ℝ) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨(iidLaw (categoricalLaw (q n)) n).map
      (fun S => γ n * ((datasetCounts S (some 0) : ℝ) - (n : ℝ) * p₀)),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance⟩

theorem bernoulliScaledCountLaw_eq_shifted_sum
    (q : ℕ → CategoricalParameter 1) (γ : ℕ → ℝ) (p₀ : ℝ) (n : ℕ) :
    (bernoulliScaledCountLaw q γ p₀ n : Measure ℝ) =
      (scalarIIDSumLaw (categoricalLaw (q n)) (bernoulliCenteredAtom (q n))
        (bernoulliCenteredAtom_measurable (q n)) n (γ n) : Measure ℝ).map
        (fun x => γ n * ((n : ℝ) * ((q n).val 0 - p₀)) + x) := by
  change (iidLaw (categoricalLaw (q n)) n).map (fun S : Dataset (Option (Fin 1)) n =>
      γ n * ((datasetCounts S (some 0) : ℝ) - (n : ℝ) * p₀)) =
    ((iidLaw (categoricalLaw (q n)) n).map
      (fun S => γ n * ∑ i, bernoulliCenteredAtom (q n) (S i))).map
      (fun x => γ n * ((n : ℝ) * ((q n).val 0 - p₀)) + x)
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
  apply Measure.map_congr
  · filter_upwards [] with S
    change γ n * ((datasetCounts S (some 0) : ℝ) - (n : ℝ) * p₀) =
      γ n * ((n : ℝ) * ((q n).val 0 - p₀)) +
        γ n * ∑ i, bernoulliCenteredAtom (q n) (S i)
    rw [datasetCounts_eq_sum]
    simp only [bernoulliCenteredAtom, categoricalIndicator]
    have hsum :
        ∑ i : Fin n, ((if S i = some 0 then (1 : ℝ) else 0) - (q n).val 0) =
          (∑ i : Fin n, (if S i = some 0 then (1 : ℝ) else 0)) -
            (n : ℝ) * (q n).val 0 := by
      rw [Finset.sum_sub_distrib]
      simp
    rw [hsum]
    norm_num
    ring

/-! The finite-sample count law converges directly to the scalar Gaussian
state.  The variance is computed from the actual categorical law row by row;
the only asymptotic inputs are the row-parameter convergence and the scaling
limits. -/

theorem bernoulliScaledCountLaw_tendsto_gaussian
    (q : ℕ → CategoricalParameter 1) (q₀ : CategoricalParameter 1)
    (γ : ℕ → ℝ) (p₀ μ_lim : ℝ)
    (hq : Tendsto q atTop (𝓝 q₀)) (hp₀ : q₀.val 0 = p₀)
    (hp₀_nonneg : 0 ≤ p₀) (hp₀_le_one : p₀ ≤ 1)
    (hγ : Tendsto γ atTop (𝓝 0)) {lambda_lim : ℝ} (hlambda0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lambda_lim))
    (hμ : Tendsto
      (fun n : ℕ => γ n * (n : ℝ) * ((q n).val 0 - p₀)) atTop (𝓝 μ_lim)) :
    Tendsto (fun n => bernoulliScaledCountLaw q γ p₀ n) atTop
      (𝓝 (⟨gaussianReal μ_lim
        ⟨lambda_lim * (p₀ * (1 - p₀)), by
          exact mul_nonneg hlambda0
            (mul_nonneg hp₀_nonneg (sub_nonneg.mpr hp₀_le_one))⟩,
        instIsProbabilityMeasureGaussianReal _ _⟩ : ProbabilityMeasure ℝ)) := by
  have hcoord : Tendsto (fun n : ℕ => (q n).val 0) atTop (𝓝 p₀) := by
    have hh : Tendsto (fun n : ℕ => (q n).val 0) atTop (𝓝 (q₀.val 0)) := by
      have hcontE : Continuous (fun x : E 1 => x 0) :=
        (continuous_apply (0 : Fin 1)).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin 1 => ℝ))
      have hcont : Continuous (fun q : CategoricalParameter 1 => q.val 0) :=
        hcontE.comp continuous_subtypeVal
      exact hcont.continuousAt.tendsto.comp hq
    simpa [hp₀] using hh
  have hvariance : Tendsto
      (fun n : ℕ => ∫ a, (bernoulliCenteredAtom (q n) a)^2
        ∂categoricalLaw (q n)) atTop (𝓝 (p₀ * (1 - p₀))) := by
    have hpoly : Tendsto
        (fun n : ℕ => (q n).val 0 * (1 - (q n).val 0)) atTop
        (𝓝 (p₀ * (1 - p₀))) := by
      have hc : Continuous (fun x : ℝ => x * (1 - x)) := by fun_prop
      exact hc.continuousAt.tendsto.comp hcoord
    apply hpoly.congr'
    filter_upwards [] with n
    exact (bernoulliCenteredAtom_secondMoment (q n)).symm
  let v₀ : NNReal := NNReal.mk (lambda_lim * (p₀ * (1 - p₀)))
    (mul_nonneg hlambda0 (mul_nonneg hp₀_nonneg (sub_nonneg.mpr hp₀_le_one)))
  have hclt := scalarIIDSumLaw_tendsto_gaussian
    (P := fun n : ℕ => categoricalLaw (q n))
    (X := fun n => bernoulliCenteredAtom (q n))
    (hX := fun n => bernoulliCenteredAtom_measurable (q n))
    (hB := by norm_num)
    (hb := fun n => Filter.Eventually.of_forall
      (bernoulliCenteredAtom_bound (q n)))
    (h0 := fun n => bernoulliCenteredAtom_mean (q n))
    γ hγ hlambda0 (by
      exact mul_nonneg hp₀_nonneg (sub_nonneg.mpr hp₀_le_one))
    hlambda hvariance
  change Tendsto
      (fun n => scalarIIDSumLaw (categoricalLaw (q n))
        (bernoulliCenteredAtom (q n)) (bernoulliCenteredAtom_measurable (q n)) n (γ n)) atTop
      (𝓝 (⟨gaussianReal 0 v₀, inferInstance⟩ : ProbabilityMeasure ℝ)) at hclt
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have hbase := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hclt t
  have hphase : Tendsto
      (fun n => Complex.exp
        (((γ n * (n : ℝ) * ((q n).val 0 - p₀)) * t : ℝ) * Complex.I)) atTop
        (𝓝 (Complex.exp ((μ_lim * t : ℝ) * Complex.I))) := by
    apply Complex.continuous_exp.tendsto _ |>.comp
    apply ((Complex.continuous_ofReal.tendsto _).comp (hμ.mul_const t)).mul_const
  have hprod := hbase.mul hphase
  have hleft :
      (fun n => charFun (bernoulliScaledCountLaw q γ p₀ n : Measure ℝ) t) =
        (fun n => charFun
          (scalarIIDSumLaw (categoricalLaw (q n)) (bernoulliCenteredAtom (q n))
            (bernoulliCenteredAtom_measurable (q n)) n (γ n) : Measure ℝ) t *
          Complex.exp (((γ n * (n : ℝ) * ((q n).val 0 - p₀)) * t : ℝ) * Complex.I)) := by
    funext n
    rw [bernoulliScaledCountLaw_eq_shifted_sum]
    rw [charFun_map_const_add]
    congr 1
    congr 1
    simp [real_inner_comm]
    ring
  have hright :
      charFun (gaussianReal μ_lim v₀) t =
        charFun (gaussianReal 0 v₀) t *
          Complex.exp ((μ_lim * t : ℝ) * Complex.I) := by
    have hgauss :
        Measure.map (fun x : ℝ => μ_lim + x) (gaussianReal 0 v₀) =
          gaussianReal μ_lim v₀ := by
      simpa only [zero_add] using
        (gaussianReal_map_const_add (μ := 0) (v := v₀) μ_lim)
    rw [← hgauss, charFun_map_const_add]
    congr 1
    congr 1
    simp [real_inner_comm]
    ring
  rw [hleft]
  change Tendsto _ _ (𝓝 (charFun (gaussianReal μ_lim v₀) t))
  change Tendsto
      (fun n => charFun
          (scalarIIDSumLaw (categoricalLaw (q n)) (bernoulliCenteredAtom (q n))
            (bernoulliCenteredAtom_measurable (q n)) n (γ n) : Measure ℝ) t *
          Complex.exp (((γ n * (n : ℝ) * ((q n).val 0 - p₀)) * t : ℝ) * Complex.I)) atTop
      (𝓝 (charFun (gaussianReal 0 v₀) t *
        Complex.exp ((μ_lim * t : ℝ) * Complex.I))) at hprod
  rw [hright]
  exact hprod

/-! Local-alternative specialization.  The row parameter is built from the
actual Bernoulli probabilities `p₀ + σₙ hₙ`; the theorem below reduces the
mean-shift obligation to the single scale limit
`γₙ n σₙ → sqrt (1 + λ)`. -/

theorem bernoulliScaledCountLaw_tendsto_gaussian_of_local_alternative
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (σ h γ : ℕ → ℝ) (h_lim : ℝ)
    (hp : ∀ n, p₀ + σ n * h n ∈ Ioo (0 : ℝ) 1)
    (hσ : Tendsto σ atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 h_lim))
    (hγ : Tendsto γ atTop (𝓝 0)) {lambda_lim : ℝ}
    (hlambda0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop (𝓝 lambda_lim))
    (hscale : Tendsto
      (fun n : ℕ => γ n * (n : ℝ) * σ n) atTop
        (𝓝 (Real.sqrt (1 + lambda_lim)))) :
    Tendsto
      (fun n => bernoulliScaledCountLaw
        (fun n => bernoulliCountCategoricalParameter
          ⟨p₀ + σ n * h n, hp n⟩) γ p₀ n) atTop
      (𝓝 (⟨gaussianReal (Real.sqrt (1 + lambda_lim) * h_lim)
        ⟨lambda_lim * (p₀ * (1 - p₀)), by
          exact mul_nonneg hlambda0
            (mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le))⟩,
        instIsProbabilityMeasureGaussianReal _ _⟩ : ProbabilityMeasure ℝ)) := by
  let q : ℕ → CategoricalParameter 1 := fun n => bernoulliCountCategoricalParameter
    ⟨p₀ + σ n * h n, hp n⟩
  let q₀ : CategoricalParameter 1 := bernoulliCountCategoricalParameter ⟨p₀, hp₀⟩
  have hpseq : Tendsto (fun n : ℕ => p₀ + σ n * h n) atTop (𝓝 p₀) := by
    have hprod : Tendsto (fun n : ℕ => σ n * h n) atTop (𝓝 (0 * h_lim)) := hσ.mul hh
    simpa using (tendsto_const_nhds.add hprod)
  have hq : Tendsto q atTop (𝓝 q₀) := by
    apply tendsto_subtype_rng.mpr
    have hfun : Tendsto (fun n : ℕ => fun _ : Fin 1 => p₀ + σ n * h n) atTop
        (𝓝 (fun _ : Fin 1 => p₀)) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      exact hpseq
    have hvec := (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).continuousAt.tendsto.comp hfun
    simpa [Function.comp_def, q, q₀, bernoulliCountCategoricalParameter] using hvec
  have hμ : Tendsto
      (fun n : ℕ => γ n * (n : ℝ) * ((q n).val 0 - p₀)) atTop
      (𝓝 (Real.sqrt (1 + lambda_lim) * h_lim)) := by
    have hprod : Tendsto
        (fun n : ℕ => (γ n * (n : ℝ) * σ n) * h n) atTop
        (𝓝 (Real.sqrt (1 + lambda_lim) * h_lim)) := hscale.mul hh
    apply hprod.congr'
    filter_upwards [] with n
    simp only [q, bernoulliCountCategoricalParameter_coordinate]
    ring
  apply bernoulliScaledCountLaw_tendsto_gaussian q q₀ γ p₀
    (Real.sqrt (1 + lambda_lim) * h_lim) hq (by
      simp [q₀, bernoulliCountCategoricalParameter_coordinate])
    hp₀.1.le hp₀.2.le hγ hlambda0 hlambda hμ

/-! The fallback version removes the artificial all-`n` interiority condition.
It is useful for windows whose local alternative is only eventually in the
Bernoulli parameter domain.  The fallback is the fixed interior center, so
the resulting sequence is eventually the intended experiment and has the
same weak limit. -/

def bernoulliLocalParameterTotal
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (σ h : ℕ → ℝ) (n : ℕ) : CategoricalParameter 1 :=
  if hn : p₀ + σ n * h n ∈ Ioo (0 : ℝ) 1 then
    bernoulliCountCategoricalParameter ⟨p₀ + σ n * h n, hn⟩
  else bernoulliCountCategoricalParameter ⟨p₀, hp₀⟩

@[simp] theorem bernoulliLocalParameterTotal_coordinate
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (σ h : ℕ → ℝ) (n : ℕ) :
    (bernoulliLocalParameterTotal p₀ hp₀ σ h n).val 0 =
      if p₀ + σ n * h n ∈ Ioo (0 : ℝ) 1 then p₀ + σ n * h n else p₀ := by
  classical
  by_cases hn : p₀ + σ n * h n ∈ Ioo (0 : ℝ) 1 <;>
    simp [bernoulliLocalParameterTotal, hn,
      bernoulliCountCategoricalParameter_coordinate]

theorem bernoulliScaledCountLaw_tendsto_gaussian_of_local_alternative_eventually
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (σ h γ : ℕ → ℝ) (h_lim : ℝ)
    (hp : ∀ᶠ n in atTop,
      p₀ + σ n * h n ∈ Ioo (0 : ℝ) 1)
    (hσ : Tendsto σ atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 h_lim))
    (hγ : Tendsto γ atTop (𝓝 0)) {lambda_lim : ℝ}
    (hlambda0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop
      (𝓝 lambda_lim))
    (hscale : Tendsto
      (fun n : ℕ => γ n * (n : ℝ) * σ n) atTop
        (𝓝 (Real.sqrt (1 + lambda_lim)))) :
    Tendsto
      (fun n => bernoulliScaledCountLaw
        (fun m => bernoulliLocalParameterTotal p₀ hp₀ σ h m) γ p₀ n) atTop
      (𝓝 (⟨gaussianReal (Real.sqrt (1 + lambda_lim) * h_lim)
        ⟨lambda_lim * (p₀ * (1 - p₀)), by
          exact mul_nonneg hlambda0
            (mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le))⟩,
        instIsProbabilityMeasureGaussianReal _ _⟩ : ProbabilityMeasure ℝ)) := by
  let q : ℕ → CategoricalParameter 1 :=
    fun n => bernoulliLocalParameterTotal p₀ hp₀ σ h n
  let q₀ : CategoricalParameter 1 := bernoulliCountCategoricalParameter ⟨p₀, hp₀⟩
  have hpseq : Tendsto (fun n : ℕ => p₀ + σ n * h n) atTop (𝓝 p₀) := by
    have hprod : Tendsto (fun n : ℕ => σ n * h n) atTop (𝓝 (0 * h_lim)) :=
      hσ.mul hh
    simpa using (tendsto_const_nhds.add hprod)
  have hqcand : Tendsto
      (fun n : ℕ => fun _ : Fin 1 => p₀ + σ n * h n) atTop
        (𝓝 (fun _ : Fin 1 => p₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    exact hpseq
  have hq : Tendsto q atTop (𝓝 q₀) := by
    apply tendsto_subtype_rng.mpr
    have hvecCand :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).continuousAt.tendsto.comp
        hqcand
    have hqunder : Tendsto (fun n : ℕ => (q n).val) atTop
        (𝓝 (WithLp.toLp 2 (fun _ : Fin 1 => p₀))) := by
      apply hvecCand.congr'
      filter_upwards [hp] with n hn
      ext i
      fin_cases i
      have hn' : 0 < p₀ + σ n * h n ∧ p₀ + σ n * h n < 1 := hn
      simp [q, bernoulliLocalParameterTotal, hn,
        hn', bernoulliCountCategoricalParameter]
    simpa [q, q₀, bernoulliCountCategoricalParameter] using hqunder
  have hμ : Tendsto
      (fun n : ℕ => γ n * (n : ℝ) * ((q n).val 0 - p₀)) atTop
      (𝓝 (Real.sqrt (1 + lambda_lim) * h_lim)) := by
    have hprod : Tendsto
        (fun n : ℕ => (γ n * (n : ℝ) * σ n) * h n) atTop
        (𝓝 (Real.sqrt (1 + lambda_lim) * h_lim)) := hscale.mul hh
    apply hprod.congr'
    filter_upwards [hp] with n hn
    simp only [q, bernoulliLocalParameterTotal_coordinate, hn, if_true,
      bernoulliCountCategoricalParameter_coordinate]
    ring
  apply bernoulliScaledCountLaw_tendsto_gaussian q q₀ γ p₀
    (Real.sqrt (1 + lambda_lim) * h_lim) hq (by
      simp [q₀, bernoulliCountCategoricalParameter_coordinate])
    hp₀.1.le hp₀.2.le hγ hlambda0 hlambda hμ

/-! ## Bool transport for the actual count law -/

def bernoulliBoolScaledCountLaw
    (p : ℕ → Set.Ioo (0 : ℝ) 1) (γ : ℕ → ℝ) (p₀ : ℝ) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨(iidLaw (dpBernoulliProbability (p n)) n).map
      (fun S => γ n * ((datasetCounts S true : ℝ) - (n : ℝ) * p₀)),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance⟩

theorem datasetCounts_comp_equiv_for_transport
    {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}
    (e : X ≃ Y) (S : Dataset X n) (y : Y) :
    datasetCounts (e ∘ S) y = datasetCounts S (e.symm y) := by
  classical
  unfold datasetCounts
  apply Fintype.card_congr
  exact (Equiv.refl (Fin n)).subtypeEquiv (fun i => by
    constructor
    · intro h
      have h' := congrArg e.symm h
      simpa [Function.comp_def] using h'
    · intro h
      change S i = e.symm y at h
      calc
        (e ∘ S) i = e (S i) := rfl
        _ = e (e.symm y) := congrArg e h
        _ = y := e.apply_symm_apply y)

theorem datasetCounts_boolOptionFinOneEquiv
    {n : ℕ} (S : Dataset Bool n) :
    datasetCounts (boolOptionFinOneEquiv.toEquiv ∘ S) (some (0 : Fin 1)) =
      datasetCounts S true := by
  have h := datasetCounts_comp_equiv_for_transport
    boolOptionFinOneEquiv.toEquiv S (some (0 : Fin 1))
  simpa using h

theorem bernoulliBoolScaledCountLaw_map_equiv
    (p : Set.Ioo (0 : ℝ) 1) (γ p₀ : ℝ) (n : ℕ) :
    (bernoulliBoolScaledCountLaw (fun _ => p) (fun _ => γ) p₀ n : Measure ℝ) =
      (bernoulliScaledCountLaw
        (fun _ => bernoulliCountCategoricalParameter p)
        (fun _ => γ) p₀ n : Measure ℝ) := by
  have hparam : dpBernoulliClosedParameter p =
      CategoricalParameter.toClosed (bernoulliCountCategoricalParameter p) := by
    rfl
  have hlaw : closedCategoricalLaw (dpBernoulliClosedParameter p) =
      categoricalLaw (bernoulliCountCategoricalParameter p) := by
    rw [hparam, closedCategoricalLaw_interior]
  have hiid := iidLaw_map_boolOptionFinOneEquiv p n
  rw [show (bernoulliBoolScaledCountLaw (fun _ => p) (fun _ => γ) p₀ n : Measure ℝ) =
      (iidLaw (dpBernoulliProbability p) n).map
        (fun S => γ * ((datasetCounts S true : ℝ) - (n : ℝ) * p₀)) by rfl]
  change (iidLaw (dpBernoulliProbability p) n).map
      (fun S => γ * ((datasetCounts S true : ℝ) - (n : ℝ) * p₀)) =
    (iidLaw (categoricalLaw (bernoulliCountCategoricalParameter p)) n).map
      (fun S => γ * ((datasetCounts S (some (0 : Fin 1)) : ℝ) -
        (n : ℝ) * p₀))
  rw [← hlaw, ← hiid]
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [] with S
  simp only [Function.comp_apply]
  have hc : datasetCounts (fun i => boolOptionFinOneEquiv (S i))
      (some (0 : Fin 1)) = datasetCounts S true := by
    simpa [Function.comp_def] using datasetCounts_boolOptionFinOneEquiv S
  rw [hc]

def bernoulliLocalProbabilityTotal
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (σ h : ℕ → ℝ) (n : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  if hn : p₀ + σ n * h n ∈ Ioo (0 : ℝ) 1 then
    ⟨p₀ + σ n * h n, hn⟩
  else ⟨p₀, hp₀⟩

@[simp] theorem bernoulliLocalProbabilityTotal_val
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (σ h : ℕ → ℝ) (n : ℕ) :
    (bernoulliLocalProbabilityTotal p₀ hp₀ σ h n).val =
      if p₀ + σ n * h n ∈ Ioo (0 : ℝ) 1 then p₀ + σ n * h n else p₀ := by
  classical
  by_cases hn : p₀ + σ n * h n ∈ Ioo (0 : ℝ) 1 <;>
    simp [bernoulliLocalProbabilityTotal, hn]

theorem bernoulliCountCategoricalParameter_total_eq
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (σ h : ℕ → ℝ) (n : ℕ) :
    bernoulliCountCategoricalParameter
        (bernoulliLocalProbabilityTotal p₀ hp₀ σ h n) =
      bernoulliLocalParameterTotal p₀ hp₀ σ h n := by
  apply Subtype.ext
  ext i
  fin_cases i
  simp [bernoulliCountCategoricalParameter,
    bernoulliLocalParameterTotal_coordinate,
    bernoulliLocalProbabilityTotal_val]

theorem bernoulliBoolScaledCountLaw_map_equiv_total
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (σ h γ : ℕ → ℝ) (n : ℕ) :
    (bernoulliBoolScaledCountLaw
      (fun m => bernoulliLocalProbabilityTotal p₀ hp₀ σ h m) γ p₀ n : Measure ℝ) =
      (bernoulliScaledCountLaw
        (fun m => bernoulliLocalParameterTotal p₀ hp₀ σ h m) γ p₀ n : Measure ℝ) := by
  have h := bernoulliBoolScaledCountLaw_map_equiv
    (bernoulliLocalProbabilityTotal p₀ hp₀ σ h n) (γ n) p₀ n
  simpa [bernoulliBoolScaledCountLaw, bernoulliScaledCountLaw,
    bernoulliCountCategoricalParameter_total_eq] using h

theorem bernoulliBoolScaledCountLaw_tendsto_gaussian_of_local_alternative_eventually
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (σ h γ : ℕ → ℝ) (h_lim : ℝ)
    (hp : ∀ᶠ n in atTop,
      p₀ + σ n * h n ∈ Ioo (0 : ℝ) 1)
    (hσ : Tendsto σ atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 h_lim))
    (hγ : Tendsto γ atTop (𝓝 0)) {lambda_lim : ℝ}
    (hlambda0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop
      (𝓝 lambda_lim))
    (hscale : Tendsto
      (fun n : ℕ => γ n * (n : ℝ) * σ n) atTop
        (𝓝 (Real.sqrt (1 + lambda_lim)))) :
    Tendsto
      (fun n => bernoulliBoolScaledCountLaw
        (fun m => bernoulliLocalProbabilityTotal p₀ hp₀ σ h m) γ p₀ n) atTop
      (𝓝 (⟨gaussianReal (Real.sqrt (1 + lambda_lim) * h_lim)
        ⟨lambda_lim * (p₀ * (1 - p₀)), by
          exact mul_nonneg hlambda0
            (mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le))⟩,
        instIsProbabilityMeasureGaussianReal _ _⟩ : ProbabilityMeasure ℝ)) := by
  have hopt := bernoulliScaledCountLaw_tendsto_gaussian_of_local_alternative_eventually
    p₀ hp₀ σ h γ h_lim hp hσ hh hγ hlambda0 hlambda hscale
  apply hopt.congr'
  filter_upwards [] with n
  exact Subtype.ext
    (bernoulliBoolScaledCountLaw_map_equiv_total p₀ hp₀ σ h γ n).symm

theorem tendsto_nonneg_of_nat_mul_sq_tendsto_finite
    (γ : ℕ → ℝ) (hγnonneg : ∀ n, 0 ≤ γ n) {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => (n : ℝ) * γ n ^ 2) atTop
      (𝓝 lambda_lim)) :
    Tendsto γ atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hsq : Tendsto (fun n : ℕ => γ n ^ 2) atTop (𝓝 0) := by
    have hprod := hlambda.mul hinv
    have hprod' : Tendsto
        (fun n : ℕ => ((n : ℝ) * γ n ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hprod
    apply hprod'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    field_simp
  have habs : Tendsto (fun n : ℕ => |γ n|) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
  apply habs.congr'
  filter_upwards [] with n
  exact abs_of_nonneg (hγnonneg n)

/-! Full DP-scale specialization.  The count is sampled from the row-wise
Bernoulli law with probability `p₀ + sqrt(dpSigmaSqₙ) hₙ`, and the previous
scale identity supplies the mean limit from `dpGamma`, `dpTau`, and
`dpLambda`; the CLT remains the actual finite categorical iid CLT. -/

theorem dpBernoulliScaledCountLaw_tendsto_gaussian_of_local_alternative
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (h : ℕ → ℝ) (h_lim : ℝ) (ε δ : ℕ → ℝ)
    (hp : ∀ n, p₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) * h n ∈
      Ioo (0 : ℝ) 1)
    (hh : Tendsto h atTop (𝓝 h_lim))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    {lambda_lim : ℝ}
    (hlambda0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop
      (𝓝 lambda_lim)) :
    Tendsto
      (fun n => bernoulliScaledCountLaw
        (fun n => bernoulliCountCategoricalParameter
          ⟨p₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) * h n, hp n⟩)
        (fun n => dpGamma (ε n) (δ n)) p₀ n) atTop
      (𝓝 (⟨gaussianReal (Real.sqrt (1 + lambda_lim) * h_lim)
        ⟨lambda_lim * (p₀ * (1 - p₀)), by
          exact mul_nonneg hlambda0
            (mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le))⟩,
        instIsProbabilityMeasureGaussianReal _ _⟩ : ProbabilityMeasure ℝ)) := by
  have hσsq : Tendsto (fun n : ℕ => dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) :=
    dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ
  have hσ : Tendsto
      (fun n : ℕ => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hσsq
  have hscale := dpGamma_mul_nat_mul_sqrt_dpSigmaSq_tendsto ε δ hε hδ hγ hlambda
  have hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
    apply tendsto_nonneg_of_nat_mul_sq_tendsto_finite
      (fun n => dpGamma (ε n) (δ n))
      (fun n => dpGamma_nonneg (hε n) (hδ n))
    simpa [dpLambda] using hlambda
  apply bernoulliScaledCountLaw_tendsto_gaussian_of_local_alternative
    p₀ hp₀ (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) h
    (fun n => dpGamma (ε n) (δ n)) h_lim
    (fun n => hp n) hσ hh hγ0 hlambda0 hlambda hscale

theorem dpBernoulliScaledCountLaw_tendsto_gaussian_of_local_alternative_eventually
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (h : ℕ → ℝ) (h_lim : ℝ) (ε δ : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop,
      p₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) * h n ∈
        Ioo (0 : ℝ) 1)
    (hh : Tendsto h atTop (𝓝 h_lim))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ} (hlambda0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop
      (𝓝 lambda_lim)) :
    Tendsto
      (fun n => bernoulliScaledCountLaw
        (fun m => bernoulliLocalParameterTotal p₀ hp₀
          (fun k => Real.sqrt (dpSigmaSq k (ε k) (δ k))) h m)
        (fun n => dpGamma (ε n) (δ n)) p₀ n) atTop
      (𝓝 (⟨gaussianReal (Real.sqrt (1 + lambda_lim) * h_lim)
        ⟨lambda_lim * (p₀ * (1 - p₀)), by
          exact mul_nonneg hlambda0
            (mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le))⟩,
        instIsProbabilityMeasureGaussianReal _ _⟩ : ProbabilityMeasure ℝ)) := by
  have hσsq : Tendsto (fun n : ℕ => dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) :=
    dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ
  have hσ : Tendsto
      (fun n : ℕ => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hσsq
  have hγpos : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) :=
    dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
    apply tendsto_nonneg_of_nat_mul_sq_tendsto_finite
      (fun n => dpGamma (ε n) (δ n))
      (fun n => dpGamma_nonneg (hε n) (hδ n))
    simpa [dpLambda] using hlambda
  have hscale := dpGamma_mul_nat_mul_sqrt_dpSigmaSq_tendsto ε δ
    hε hδ hγpos hlambda
  apply bernoulliScaledCountLaw_tendsto_gaussian_of_local_alternative_eventually
    p₀ hp₀ (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) h
    (fun n => dpGamma (ε n) (δ n)) h_lim hp hσ hh hγ0 hlambda0 hlambda hscale

theorem dpBernoulliBoolScaledCountLaw_tendsto_gaussian_of_local_alternative_eventually
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (h : ℕ → ℝ) (h_lim : ℝ) (ε δ : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop,
      p₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) * h n ∈
        Ioo (0 : ℝ) 1)
    (hh : Tendsto h atTop (𝓝 h_lim))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ} (hlambda0 : 0 ≤ lambda_lim)
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop
      (𝓝 lambda_lim)) :
    Tendsto
      (fun n => bernoulliBoolScaledCountLaw
        (fun m => bernoulliLocalProbabilityTotal p₀ hp₀
          (fun k => Real.sqrt (dpSigmaSq k (ε k) (δ k))) h m)
        (fun n => dpGamma (ε n) (δ n)) p₀ n) atTop
      (𝓝 (⟨gaussianReal (Real.sqrt (1 + lambda_lim) * h_lim)
        ⟨lambda_lim * (p₀ * (1 - p₀)), by
          exact mul_nonneg hlambda0
            (mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le))⟩,
        instIsProbabilityMeasureGaussianReal _ _⟩ : ProbabilityMeasure ℝ)) := by
  have hσsq : Tendsto (fun n : ℕ => dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) :=
    dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ
  have hσ : Tendsto
      (fun n : ℕ => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hσsq
  have hγpos : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) :=
    dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
    apply tendsto_nonneg_of_nat_mul_sq_tendsto_finite
      (fun n => dpGamma (ε n) (δ n))
      (fun n => dpGamma_nonneg (hε n) (hδ n))
    simpa [dpLambda] using hlambda
  have hscale := dpGamma_mul_nat_mul_sqrt_dpSigmaSq_tendsto ε δ
    hε hδ hγpos hlambda
  apply bernoulliBoolScaledCountLaw_tendsto_gaussian_of_local_alternative_eventually
    p₀ hp₀ (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) h
    (fun n => dpGamma (ε n) (δ n)) h_lim hp hσ hh hγ0 hlambda0 hlambda hscale

theorem dpLambda_tendsto_limit_nonneg
    (ε δ : ℕ → ℝ) {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop
      (𝓝 lambda_lim)) :
    0 ≤ lambda_lim := by
  apply ge_of_tendsto hlambda
  exact Eventually.of_forall (fun n => dpLambda_nonneg n (ε n) (δ n))

/-! The following entry point exposes the original budget hypotheses only.
The interior-window and nonnegative-`lambda` obligations are consequences of
the displayed limits, rather than extra assumptions on the experiment. -/

theorem dpBernoulliBoolScaledCountLaw_tendsto_gaussian
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (h : ℕ → ℝ) (h_lim : ℝ) (ε δ : ℕ → ℝ)
    (hh : Tendsto h atTop (𝓝 h_lim))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop
      (𝓝 lambda_lim)) :
    Tendsto
      (fun n => bernoulliBoolScaledCountLaw
        (fun m => bernoulliLocalProbabilityTotal p₀ hp₀
          (fun k => Real.sqrt (dpSigmaSq k (ε k) (δ k))) h m)
        (fun n => dpGamma (ε n) (δ n)) p₀ n) atTop
      (𝓝 (⟨gaussianReal (Real.sqrt (1 + lambda_lim) * h_lim)
        ⟨lambda_lim * (p₀ * (1 - p₀)), by
          exact mul_nonneg (dpLambda_tendsto_limit_nonneg ε δ hlambda)
            (mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le))⟩,
        instIsProbabilityMeasureGaussianReal _ _⟩ : ProbabilityMeasure ℝ)) := by
  have hσsq : Tendsto (fun n : ℕ => dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) :=
    dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ
  have hσ : Tendsto
      (fun n : ℕ => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hσsq
  have hp : ∀ᶠ n in atTop,
      p₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) * h n ∈ Ioo (0 : ℝ) 1 := by
    have hprob : Tendsto
        (fun n : ℕ => p₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) * h n) atTop
        (𝓝 p₀) := by
      simpa using (tendsto_const_nhds.add (hσ.mul hh))
    exact hprob.eventually (isOpen_Ioo.mem_nhds hp₀)
  have hγpos : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) :=
    dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
    apply tendsto_nonneg_of_nat_mul_sq_tendsto_finite
      (fun n => dpGamma (ε n) (δ n))
      (fun n => dpGamma_nonneg (hε n) (hδ n))
    simpa [dpLambda] using hlambda
  have hscale := dpGamma_mul_nat_mul_sqrt_dpSigmaSq_tendsto ε δ
    hε hδ hγpos hlambda
  apply dpBernoulliBoolScaledCountLaw_tendsto_gaussian_of_local_alternative_eventually
    p₀ hp₀ h h_lim ε δ hp hh hε hδ hτ
    (dpLambda_tendsto_limit_nonneg ε δ hlambda) hlambda

theorem bernoulliBoolScaledCountLaw_eq_iidCountLaw_map
    (p : Set.Ioo (0 : ℝ) 1) (γ p₀ : ℝ) (n : ℕ) :
    (bernoulliBoolScaledCountLaw (fun _ => p) (fun _ => γ) p₀ n : Measure ℝ) =
      (iidCountLaw (dpBernoulliProbability p) n).map
        (dpBernoulliScaledCount p₀ (fun _ => γ) n) := by
  rw [show (bernoulliBoolScaledCountLaw (fun _ => p) (fun _ => γ) p₀ n : Measure ℝ) =
      (iidLaw (dpBernoulliProbability p) n).map
        (fun S => γ * ((datasetCounts S true : ℝ) - (n : ℝ) * p₀)) by rfl]
  rw [iidCountLaw]
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [] with S
  rfl

theorem bernoulliBoolScaledCountLaw_eq_iidCountLaw_map_apply
    (p : ℕ → Set.Ioo (0 : ℝ) 1) (γ : ℕ → ℝ) (p₀ : ℝ) (n : ℕ) :
    (bernoulliBoolScaledCountLaw p γ p₀ n : Measure ℝ) =
      (iidCountLaw (dpBernoulliProbability (p n)) n).map
        (dpBernoulliScaledCount p₀ γ n) := by
  have h := bernoulliBoolScaledCountLaw_eq_iidCountLaw_map
    (p n) (γ n) p₀ n
  have hfun : dpBernoulliScaledCount p₀ (fun _ => γ n) n =
      dpBernoulliScaledCount p₀ γ n := by
    funext c
    rfl
  rw [hfun] at h
  simpa [bernoulliBoolScaledCountLaw] using h

end FormalDP
