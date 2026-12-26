import FormalDP.PrivateStatistics.ApproximateDPTV
import FormalDP.PrivateStatistics.Risk.ApproximateDP
import FormalDP.PrivateStatistics.Risk.TVModulus
import FormalDP.Privacy.ApproximateDPGroup
import FormalDP.Privacy.GDP.RelativeCalibration
import FormalDP.Statistics.Experiments.BernoulliComparison

/-! Three finite-sample vector mean experiments.
Privacy ranges over the full record type in each experiment. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace FormalDP

abbrev VectorSignRecord (d : ℕ) := Fin d → Bool
abbrev VectorCubeRecord (d : ℕ) := {x : E d // ∀ j : Fin d, |x j| ≤ 1}
abbrev VectorBallRecord (d : ℕ) := {x : E d // ‖x‖ ≤ 1}

/-- Effective central budget in the vector rates, denoted by Λ. -/
def vectorMeanPrivacyScale (n : ℕ) (ε δ : ℝ) : ℝ :=
  (n : ℝ) * (Real.exp ε - 1 + δ)

/-- The dimension-capped relative logarithm, with the separate pure-DP branch. -/
def vectorMeanPrivacyLog (d : ℕ) (ε δ : ℝ) : ℝ :=
  if δ = 0 then (d : ℝ) else min d (relativeGaussianLog ε δ)

/-- Positive and negative signs in Euclidean coordinates. -/
def vectorSignRecordValue {d : ℕ} (x : VectorSignRecord d) : E d :=
  WithLp.toLp 2 (fun j : Fin d => if x j then (1 : ℝ) else -1)

variable {X : Type*} [MeasurableSpace X] {d n : ℕ}

/-- Minimax squared Euclidean risk over all iid laws on the record domain. -/
def vectorMeanMinimaxRisk (f : X → E d) (n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  approxDPMinimaxRisk (fun P : ProbabilityMeasure X => (P : Measure X))
    (fun P => ∫ x, f x ∂(P : Measure X)) n ε δ (ContinuousLinearMap.id ℝ (E d)) Set.univ

/-- The unscaled sign-cube experiment. -/
def vectorSignMinimaxRisk (d n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  vectorMeanMinimaxRisk (vectorSignRecordValue (d := d)) n ε δ

/-- The closed coordinate cube experiment. -/
def vectorCubeMinimaxRisk (d n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  vectorMeanMinimaxRisk (fun x : VectorCubeRecord d => x.val) n ε δ

/-- The closed Euclidean unit-ball experiment. -/
def vectorBallMinimaxRisk (d n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  vectorMeanMinimaxRisk (fun x : VectorBallRecord d => x.val) n ε δ

private theorem vectorQuadraticLoss_eq (a z : E d) :
    quadraticLoss (ContinuousLinearMap.id ℝ (E d)) a z = ENNReal.ofReal (‖z - a‖ ^ 2) := by
  simp [quadraticLoss]

/-- Any actual private mechanism with a uniform risk bound gives a minimax bound. -/
theorem vectorMeanMinimaxRisk_le_release (f : X → E d) (M : Mechanism X (E d) n)
    {ε δ : ℝ} (hM : IsApproxDP M ε δ) (b : ℝ≥0∞)
    (hb : ∀ P : ProbabilityMeasure X,
      mechanismRisk M (iidLaw (P : Measure X) n)
        (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤ b) :
    vectorMeanMinimaxRisk f n ε δ ≤ b := by
  unfold vectorMeanMinimaxRisk
  apply (approxDPMinimaxRisk_le _ _ M hM _ _).trans
  apply iSup_le
  intro P
  unfold iidQuadraticRisk quadraticRisk
  rw [show quadraticLoss (ContinuousLinearMap.id ℝ (E d))
    (∫ x, f x ∂((P.val : ProbabilityMeasure X) : Measure X)) =
      _ from funext (vectorQuadraticLoss_eq _)]
  exact hb P.val

/-- The actual constant-zero estimator gives the radius cap. -/
theorem vectorMeanMinimaxRisk_le_radius (f : X → E d) {r ε δ : ℝ}
    (hr : 0 ≤ r) (hf : ∀ x, ‖f x‖ ≤ r) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    vectorMeanMinimaxRisk f n ε δ ≤ ENNReal.ofReal (r ^ 2) := by
  apply vectorMeanMinimaxRisk_le_release f
    (Mechanism.deterministic (fun _ : Dataset X n => 0) measurable_const)
    (isApproxDP_constant 0 ε δ hε hδ)
  intro P
  rw [mechanismRisk_deterministic _ measurable_const _ _ (by fun_prop)]
  simp only [lintegral_const, measure_univ, mul_one, zero_sub, norm_neg]
  apply ENNReal.ofReal_le_ofReal
  have hm : ‖∫ x, f x ∂(P : Measure X)‖ ≤ r := by
    simpa using norm_integral_le_of_norm_le_const (μ := (P : Measure X)) (ae_of_all _ hf)
  exact (sq_le_sq₀ (norm_nonneg _) hr).2 hm

private theorem vector_zero_budget_kernel_eq {Y : Type*} [MeasurableSpace Y]
    (M : Mechanism X Y n) (hM : IsApproxDP M 0 0) (S T : Dataset X n) :
    M.kernel S = M.kernel T := by
  ext A hA
  apply le_antisymm
  · simpa [approxDPDefect] using hM.dataset_chain_bound_zero_epsilon M le_rfl S T A hA
  · simpa [approxDPDefect] using hM.dataset_chain_bound_zero_epsilon M le_rfl T S A hA

/-- At zero budget, antipodal realizable means attain the full radius risk. -/
theorem vectorMeanMinimaxRisk_zero_of_antipodes [MeasurableSingletonClass X] (f : X → E d)
    {r : ℝ} (hr : 0 ≤ r) (hf : ∀ x, ‖f x‖ ≤ r) (u v : X)
    (huv : f v = -f u) (hu : ‖f u‖ = r) :
    vectorMeanMinimaxRisk f n 0 0 = ENNReal.ofReal (r ^ 2) := by
  refine le_antisymm (vectorMeanMinimaxRisk_le_radius f hr hf le_rfl le_rfl) ?_
  unfold vectorMeanMinimaxRisk approxDPMinimaxRisk
  refine le_iInf fun M => ?_
  let μ := M.val.kernel (fun _ => u)
  let P (x : X) : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩
  let L (a z : E d) := ENNReal.ofReal (‖z - a‖ ^ 2)
  have hR (x : X) : (∫⁻ z, L (f x) z ∂μ) ≤
      worstCaseQuadraticRisk (fun P : ProbabilityMeasure X => (P : Measure X))
        (fun P => ∫ a, f a ∂(P : Measure X)) M.val (ContinuousLinearMap.id ℝ (E d)) Set.univ := by
    have h := le_worstCaseQuadraticRisk (fun P : ProbabilityMeasure X => (P : Measure X))
      (fun P => ∫ a, f a ∂(P : Measure X)) M.val (ContinuousLinearMap.id ℝ (E d))
      Set.univ (P x) (Set.mem_univ _)
    unfold iidQuadraticRisk quadraticRisk mechanismRisk at h
    change (∫⁻ S, ∫⁻ z, _ ∂M.val.kernel S ∂iidLaw (Measure.dirac x) n) ≤ _ at h
    simp_rw [vector_zero_budget_kernel_eq M.val M.property _ (fun _ => u),
      vectorQuadraticLoss_eq, lintegral_const, measure_univ, mul_one] at h
    simpa [P, L, μ] using h
  have hpoint (z : E d) : 2 * ENNReal.ofReal (r ^ 2) ≤ L (f u) z + L (f v) z := by
    unfold L
    have hd : ENNReal.ofReal (2 * r ^ 2) = 2 * ENNReal.ofReal (r ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← hd, huv, sub_neg_eq_add, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hp := parallelogram_law_with_norm ℝ z (f u)
    rw [hu] at hp
    nlinarith [sq_nonneg ‖z‖]
  have hm (x : X) : Measurable (L (f x)) := by
    unfold L
    fun_prop
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).mp
  calc
    _ = ∫⁻ _ : E d, 2 * ENNReal.ofReal (r ^ 2) ∂μ := by simp [μ]
    _ ≤ ∫⁻ z, L (f u) z + L (f v) z ∂μ := lintegral_mono hpoint
    _ ≤ _ := by
      rw [lintegral_add_left (hm u), two_mul]
      exact add_le_add (hR u) (hR v)

@[simp] theorem vectorSignRecordValue_apply (x : VectorSignRecord d) (j : Fin d) :
    vectorSignRecordValue x j = if x j then 1 else -1 := rfl

theorem vectorSignRecordValue_abs (x : VectorSignRecord d) (j : Fin d) :
    |vectorSignRecordValue x j| = 1 := by
  simp only [vectorSignRecordValue_apply]
  split <;> norm_num

theorem vectorSignRecordValue_norm (x : VectorSignRecord d) :
    ‖vectorSignRecordValue x‖ = Real.sqrt d := by
  have hsq : ‖vectorSignRecordValue x‖ ^ 2 = (Real.sqrt d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs]
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 hsq.le)
    ((sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1 hsq.ge)

theorem vectorCubeRecord_norm_le (x : VectorCubeRecord d) : ‖x.val‖ ≤ Real.sqrt d := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by positivity)]
  calc
    (∑ j : Fin d, ‖x.val j‖ ^ 2) ≤ ∑ _ : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Real.norm_eq_abs, one_pow] using
        (sq_le_sq₀ (abs_nonneg (x.val j)) (by norm_num : (0 : ℝ) ≤ 1)).2 (x.property j)
    _ = _ := by simp

private theorem vectorSignRecordValue_false :
    vectorSignRecordValue (fun _ : Fin d => false) = -vectorSignRecordValue (fun _ => true) := by
  ext j
  simp [PiLp.neg_apply]

/-- The exact zero-budget risk on the sign cube. -/
theorem vectorSignMinimaxRisk_zero (d n : ℕ) :
    vectorSignMinimaxRisk d n 0 0 = (d : ℝ≥0∞) := by
  unfold vectorSignMinimaxRisk
  rw [vectorMeanMinimaxRisk_zero_of_antipodes _ (Real.sqrt_nonneg _) (fun x => (vectorSignRecordValue_norm x).le)
    (fun _ => true) (fun _ => false) vectorSignRecordValue_false (vectorSignRecordValue_norm _),
    Real.sq_sqrt (by positivity), ENNReal.ofReal_natCast]

/-- The exact zero-budget risk on the closed coordinate cube. -/
theorem vectorCubeMinimaxRisk_zero (d n : ℕ) :
    vectorCubeMinimaxRisk d n 0 0 = (d : ℝ≥0∞) := by
  let u : VectorCubeRecord d := ⟨vectorSignRecordValue (fun _ => true),
    fun j => (vectorSignRecordValue_abs _ j).le⟩
  let v : VectorCubeRecord d := ⟨vectorSignRecordValue (fun _ => false),
    fun j => (vectorSignRecordValue_abs _ j).le⟩
  unfold vectorCubeMinimaxRisk
  rw [vectorMeanMinimaxRisk_zero_of_antipodes _ (Real.sqrt_nonneg _) vectorCubeRecord_norm_le
    u v vectorSignRecordValue_false (vectorSignRecordValue_norm _),
    Real.sq_sqrt (by positivity), ENNReal.ofReal_natCast]

/-- The exact zero-budget risk on the closed unit ball in positive dimension. -/
theorem vectorBallMinimaxRisk_zero (d n : ℕ) (hd : 0 < d) :
    vectorBallMinimaxRisk d n 0 0 = 1 := by
  let e : E d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let u : VectorBallRecord d := ⟨e, he.le⟩
  let v : VectorBallRecord d := ⟨-e, by simpa using he.le⟩
  simpa [vectorBallMinimaxRisk] using
    vectorMeanMinimaxRisk_zero_of_antipodes (n := n) (fun x : VectorBallRecord d => x.val)
      zero_le_one (fun x => x.property) u v rfl he

/-- A measurable embedding which scales observations by `s` scales the
transported lower bound by `s²`. Output rescaling preserves both budgets. -/
theorem vectorMeanMinimaxRisk_scaled_embedding {Y : Type*} [MeasurableSpace Y]
    (f : X → E d) (g : Y → E d) (hg : Measurable g) (u : X → Y) (hu : Measurable u)
    {s ε δ : ℝ} (hs : 0 < s) (hfg : ∀ x, g (u x) = s • f x)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ENNReal.ofReal (s ^ 2) * vectorMeanMinimaxRisk f n ε δ ≤ vectorMeanMinimaxRisk g n ε δ := by
  let e (P : ProbabilityMeasure X) := P.map u
  have hmap (P : ProbabilityMeasure X) : (P : Measure X).map u = (e P : Measure Y) := rfl
  have htarget (P : ProbabilityMeasure X) :
      (∫ y, g y ∂(e P : Measure Y)) = s • ∫ x, f x ∂(P : Measure X) := by
    rw [← hmap, integral_map hu.aemeasurable hg.aestronglyMeasurable]
    simp_rw [hfg, integral_smul]
  unfold vectorMeanMinimaxRisk
  apply approxDPMinimaxRisk_embedding_le (e := e) (f := u) (hf := hu) (hlaw := hmap)
    (F := fun z => s⁻¹ • z) (hF := by fun_prop)
    (hset := fun _ _ => Set.mem_univ _) (hε := hε) (hδ := hδ)
  intro P _ z
  rw [htarget, vectorQuadraticLoss_eq, vectorQuadraticLoss_eq, ← ENNReal.ofReal_mul (sq_nonneg s)]
  apply ENNReal.ofReal_le_ofReal
  have hz : s • (s⁻¹ • z - ∫ x, f x ∂(P : Measure X)) = z - s • ∫ x, f x ∂(P : Measure X) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [← hz, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]

/-- The sign cube is an unscaled measurable subexperiment of the coordinate cube. -/
theorem vectorSignMinimaxRisk_le_cube (d n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    vectorSignMinimaxRisk d n ε δ ≤ vectorCubeMinimaxRisk d n ε δ := by
  let u (x : VectorSignRecord d) : VectorCubeRecord d :=
    ⟨vectorSignRecordValue x, fun j => (vectorSignRecordValue_abs x j).le⟩
  simpa [vectorSignMinimaxRisk, vectorCubeMinimaxRisk] using
    vectorMeanMinimaxRisk_scaled_embedding (n := n) vectorSignRecordValue Subtype.val
      measurable_subtypeVal u (measurable_of_finite u) zero_lt_one (fun x => by simp [u]) hε hδ

/-- Scaling sign vectors by `1/√d` embeds them in the full unit-ball experiment. -/
theorem vectorSignMinimaxRisk_scaled_le_ball (d n : ℕ) (hd : 0 < d)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (d : ℝ≥0∞)⁻¹ * vectorSignMinimaxRisk d n ε δ ≤ vectorBallMinimaxRisk d n ε δ := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hdR
  let s := (Real.sqrt (d : ℝ))⁻¹
  let u (x : VectorSignRecord d) : VectorBallRecord d := ⟨s • vectorSignRecordValue x, by
    rw [norm_smul, vectorSignRecordValue_norm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (inv_mul_cancel₀ hs.ne').le⟩
  have h := vectorMeanMinimaxRisk_scaled_embedding (n := n) vectorSignRecordValue Subtype.val
    measurable_subtypeVal u (measurable_of_finite u) (inv_pos.mpr hs) (fun _ => rfl) hε hδ
  have hscale : ENNReal.ofReal (s ^ 2) = (d : ℝ≥0∞)⁻¹ := by
    rw [show s ^ 2 = (d : ℝ)⁻¹ by dsimp [s]; rw [inv_pow, Real.sq_sqrt hdR.le],
      ENNReal.ofReal_inv_of_pos hdR, ENNReal.ofReal_natCast]
  rw [hscale] at h
  exact h

private theorem vector_ofReal_half : ENNReal.ofReal (1 / 2) = 1 / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
  norm_num

/-- A two-law comparison gives a lower bound in the full globally private
class. The event TV bound is only required after applying eligible releases. -/
theorem vectorMeanMinimaxRisk_twoPoint (f : X → E d) (P Q : ProbabilityMeasure X)
    {ε δ : ℝ} (hTV : ∀ M : Mechanism X (E d) n, IsApproxDP M ε δ →
      probabilityTV (iidOutputLaw M P) (iidOutputLaw M Q) ≤ 1 / 2) :
    ENNReal.ofReal (dist (∫ x, f x ∂(P : Measure X)) (∫ x, f x ∂(Q : Measure X)) ^ 2 / 16) ≤
      vectorMeanMinimaxRisk f n ε δ := by
  unfold vectorMeanMinimaxRisk approxDPMinimaxRisk
  refine le_iInf fun K => ?_
  let t (P : ProbabilityMeasure X) := ∫ x, f x ∂(P : Measure X)
  let W := ContinuousLinearMap.id ℝ (E d)
  let R := worstCaseQuadraticRisk (fun P : ProbabilityMeasure X => (P : Measure X)) t K.val W Set.univ
  have hR (p : ProbabilityMeasure X) :
      (∫⁻ z, metricSquaredLoss (t p) z ∂iidOutputLaw K.val p) ≤ R := by
    rw [← mechanismRisk_iidOutputLaw _ _ _ (measurable_metricSquaredLoss _)]
    have h := le_worstCaseQuadraticRisk (fun P : ProbabilityMeasure X => (P : Measure X))
      t K.val W Set.univ p (Set.mem_univ _)
    unfold iidQuadraticRisk quadraticRisk at h
    convert h using 2
    funext z
    rw [metricSquaredLoss, dist_eq_norm]
    exact (vectorQuadraticLoss_eq (t p) z).symm
  have hp := metricSquaredLoss_pair_lower_of_probabilityTV_le
    (iidOutputLaw K.val P) (iidOutputLaw K.val Q) (t P) (t Q) (hTV K.val K.property)
  have hsum : ENNReal.ofReal (dist (t P) (t Q) ^ 2 / 4) * (1 - 1 / 2) ≤ 2 * R :=
    hp.trans (by rw [two_mul]; exact add_le_add (hR P) (hR Q))
  have hh : (1 - 1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [← vector_ofReal_half, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    congr 1
    norm_num
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).mp
  rw [hh, ← ENNReal.ofReal_mul (by positivity)] at hsum
  have he : 2 * ENNReal.ofReal (dist (t P) (t Q) ^ 2 / 16) =
      ENNReal.ofReal (dist (t P) (t Q) ^ 2 / 4 * (1 / 2)) := by
    let x : ℝ := dist (t P) (t Q)
    change 2 * ENNReal.ofReal (x ^ 2 / 16) = ENNReal.ofReal (x ^ 2 / 4 * (1 / 2))
    have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  exact he.trans_le hsum

private def vectorAntipodalLaw [MeasurableSingletonClass X] (u v : X) (t : ℝ) (ht : |t| ≤ 1) :
    ProbabilityMeasure X := ⟨bernoulliMeasure u v (bernoulliSignParameter t ht), inferInstance⟩

private theorem vectorAntipodalLaw_mean [MeasurableSingletonClass X]
    (f : X → E d) (u v : X) (huv : f v = -f u) (t : ℝ) (ht : |t| ≤ 1) :
    (∫ x, f x ∂(vectorAntipodalLaw u v t ht : Measure X)) = t • f u := by
  change (∫ x, f x ∂bernoulliMeasure u v (bernoulliSignParameter t ht)) = _
  rw [integral_bernoulliMeasure, huv, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  change (((1 + t) / 2) - (1 - (1 + t) / 2)) • f u = _
  congr 1
  ring

private theorem vectorAntipodalLaw_sampleTV [MeasurableSingletonClass X]
    (u v : X) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (n : ℕ) :
    probabilityTV (iidLaw (vectorAntipodalLaw u v t (by rw [abs_of_nonneg ht]; linarith) : Measure X) n)
        (iidLaw (vectorAntipodalLaw u v (-t) (by rw [abs_neg, abs_of_nonneg ht]; linarith) : Measure X) n) ≤
      ENNReal.ofReal (Real.sqrt (n : ℝ) * (2 * t)) := by
  let a (b : Bool) := if b then u else v
  have ha : Measurable a := measurable_of_finite a
  let A (S : Dataset Bool n) : Dataset X n := fun i => a (S i)
  have hA : Measurable A := Measurable.of_eval (fun i => ha.comp (measurable_pi_apply i))
  have hmap (q : ℝ) (hq : |q| ≤ 1) :
      (iidLaw (bernoulliSignLaw q hq) n).map A =
        iidLaw (vectorAntipodalLaw u v q hq : Measure X) n := by
    rw [iidLaw_map _ _ _ ha]
    have h : (bernoulliSignLaw q hq).map a = (vectorAntipodalLaw u v q hq : Measure X) := by
      simp [bernoulliSignLaw, vectorAntipodalLaw, a,
        map_bernoulliMeasure' true false ha (bernoulliSignParameter q hq)]
    rw [h]
  have hp : |t| ≤ 1 := by rw [abs_of_nonneg ht]; linarith
  have hq : |-t| ≤ 1 := by rwa [abs_neg]
  letI : IsProbabilityMeasure ((iidLaw (bernoulliSignLaw t hp) n).map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure ((iidLaw (bernoulliSignLaw (-t) hq) n).map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  rw [probabilityTV_congr_measure (hmap t hp).symm (hmap (-t) hq).symm]
  exact (probabilityTV_map_le _ _ _ hA).trans (bernoulliSignLaw_iidTV_le t ht ht1 n)

/-- Antipodal Bernoulli populations give the sampling lower bound regardless
of privacy budgets, using actual iid laws on the full record domain. -/
theorem vectorMeanMinimaxRisk_sampling_lower [MeasurableSingletonClass X]
    (f : X → E d) (u v : X) (huv : f v = -f u) (hn : 0 < n) (ε δ : ℝ) :
    ENNReal.ofReal (‖f u‖ ^ 2 / (64 * n)) ≤ vectorMeanMinimaxRisk f n ε δ := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let R := Real.sqrt (n : ℝ)
  have hR : 0 < R := Real.sqrt_pos.2 hN
  let t := 1 / (4 * R)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 / 2 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity : 0 < 4 * R)).2
    change 1 ≤ 1 / 2 * (4 * R)
    linarith [Real.one_le_sqrt.mpr hn1]
  let P := vectorAntipodalLaw u v t (by rw [abs_of_nonneg ht]; linarith)
  let Q := vectorAntipodalLaw u v (-t) (by rw [abs_neg, abs_of_nonneg ht]; linarith)
  have hTV (M : Mechanism X (E d) n) (_ : IsApproxDP M ε δ) :
      probabilityTV (iidOutputLaw M P) (iidOutputLaw M Q) ≤ 1 / 2 := by
    refine (probabilityTV_bind_le (iidLaw (P : Measure X) n) (iidLaw (Q : Measure X) n) M.kernel).trans
      ((vectorAntipodalLaw_sampleTV u v t ht ht1 n).trans_eq ?_)
    have he : R * (2 * t) = 1 / 2 := by dsimp [t]; field_simp; ring
    change ENNReal.ofReal (R * (2 * t)) = _
    rw [he, vector_ofReal_half]
  have h := vectorMeanMinimaxRisk_twoPoint f P Q hTV
  rw [vectorAntipodalLaw_mean _ _ _ huv, vectorAntipodalLaw_mean _ _ _ huv] at h
  have hd : dist (t • f u) ((-t) • f u) ^ 2 / 16 = ‖f u‖ ^ 2 / (64 * n) := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ t - -t), mul_pow]
    have ht2 : t ^ 2 = 1 / (16 * n) := by
      dsimp [t, R]
      rw [div_pow, mul_pow, Real.sq_sqrt hN.le]
      norm_num
    rw [show t - -t = 2 * t by ring, mul_pow, ht2]
    ring
  rwa [hd] at h

/-- The full sign cube has a sampling lower bound of order `d/n`. -/
theorem vectorSignMinimaxRisk_sampling_lower (d n : ℕ) (hn : 0 < n) (ε δ : ℝ) :
    ENNReal.ofReal ((d : ℝ) / (64 * n)) ≤ vectorSignMinimaxRisk d n ε δ := by
  have h := vectorMeanMinimaxRisk_sampling_lower vectorSignRecordValue (fun _ : Fin d => true)
    (fun _ => false) vectorSignRecordValue_false hn ε δ
  rwa [vectorSignRecordValue_norm, Real.sq_sqrt (by positivity)] at h

/-- The full coordinate cube has a sampling lower bound of order `d/n`. -/
theorem vectorCubeMinimaxRisk_sampling_lower (d n : ℕ) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ENNReal.ofReal ((d : ℝ) / (64 * n)) ≤ vectorCubeMinimaxRisk d n ε δ :=
  (vectorSignMinimaxRisk_sampling_lower d n hn ε δ).trans
    (vectorSignMinimaxRisk_le_cube d n hε hδ)

/-- The full unit ball has a sampling lower bound of order `1/n`. -/
theorem vectorBallMinimaxRisk_sampling_lower (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (ε δ : ℝ) :
    ENNReal.ofReal (1 / (64 * (n : ℝ))) ≤ vectorBallMinimaxRisk d n ε δ := by
  let e : E d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let u : VectorBallRecord d := ⟨e, he.le⟩
  let v : VectorBallRecord d := ⟨-e, by simpa using he.le⟩
  have h := vectorMeanMinimaxRisk_sampling_lower (fun x : VectorBallRecord d => x.val) u v rfl hn ε δ
  simpa [vectorBallMinimaxRisk, u, he] using h

/-- Exact minimax risks for all three domains at zero budget. -/
theorem vectorMinimaxRisk_zero_scale (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hΛ : (n : ℝ) * (Real.exp ε - 1 + δ) = 0) :
    vectorSignMinimaxRisk d n ε δ = (d : ℝ≥0∞) ∧
      vectorCubeMinimaxRisk d n ε δ = (d : ℝ≥0∞) ∧ vectorBallMinimaxRisk d n ε δ = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have htotal := (mul_eq_zero.mp hΛ).resolve_left hnR
  have hv : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hδ0 : δ = 0 := by linarith
  have he : Real.exp ε = Real.exp 0 := by rw [Real.exp_zero]; linarith
  rw [Real.exp_injective he, hδ0]
  exact ⟨vectorSignMinimaxRisk_zero d n, vectorCubeMinimaxRisk_zero d n, vectorBallMinimaxRisk_zero d n hd⟩

/-- Antipodal Bernoulli populations also yield the dimension-independent
privacy scale on the ball and its unnormalized counterpart on the cube. -/
theorem vectorMeanMinimaxRisk_transport_lower [MeasurableSingletonClass X]
    (f : X → E d) (u v : X) (huv : f v = -f u) (n : ℕ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ENNReal.ofReal (‖f u‖ ^ 2 / (64 * max 1 (vectorMeanPrivacyScale n ε δ) ^ 2)) ≤
      vectorMeanMinimaxRisk f n ε δ := by
  let B := max 1 (vectorMeanPrivacyScale n ε δ)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le hB1
  let t := 1 / (4 * B)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * B)).2
    linarith
  let P := vectorAntipodalLaw u v t (by rw [abs_of_nonneg ht]; linarith)
  let Q := vectorAntipodalLaw u v (-t) (by rw [abs_neg, abs_of_nonneg ht]; linarith)
  have h1 : probabilityTV (P : Measure X) (Q : Measure X) ≤ ENNReal.ofReal (2 * t) := by
    let g (S : Dataset X 1) := S 0
    have hm : Measurable g := measurable_pi_apply 0
    letI : IsProbabilityMeasure ((iidLaw (P : Measure X) 1).map g) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    letI : IsProbabilityMeasure ((iidLaw (Q : Measure X) 1).map g) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    have hg := probabilityTV_map_le (iidLaw (P : Measure X) 1)
      (iidLaw (Q : Measure X) 1) g hm
    rw [probabilityTV_congr_measure (iidLaw_coordinate _ (0 : Fin 1))
      (iidLaw_coordinate _ (0 : Fin 1))] at hg
    exact hg.trans (by simpa using vectorAntipodalLaw_sampleTV u v t ht ht1 1)
  let κ := Real.exp ε - 1 + δ
  have hκ : 0 ≤ κ := by dsimp [κ]; linarith [Real.one_le_exp hε]
  have hb : approxDPAdjacentTVBound ε δ ≤ κ := by
    unfold approxDPAdjacentTVBound
    apply (div_le_iff₀ (show 0 < Real.exp ε + 1 by positivity)).2
    have hexp := Real.one_le_exp hε
    dsimp [κ] at hκ ⊢
    nlinarith [mul_nonneg hκ (sub_nonneg.mpr hexp)]
  have hTV (M : Mechanism X (E d) n) (hM : IsApproxDP M ε δ) :
      probabilityTV (iidOutputLaw M P) (iidOutputLaw M Q) ≤ 1 / 2 := by
    have h := probabilityTV_pi_bind_approxDP_le
      (fun _ : Fin n => (P : Measure X)) (fun _ : Fin n => (Q : Measure X)) M hM hε hδ
    change probabilityTV (iidOutputLaw M P) (iidOutputLaw M Q) ≤ _ at h
    apply h.trans
    refine (min_le_right _ _).trans ?_
    have hs : (∑ _ : Fin n, probabilityTV (P : Measure X) (Q : Measure X)) ≤
        (n : ℝ≥0∞) * ENNReal.ofReal (2 * t) := by
      refine (Finset.sum_le_sum (fun _ _ => h1)).trans_eq ?_
      simp [nsmul_eq_mul]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hb) hs).trans ?_
    rw [mul_left_comm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ)),
      ← vector_ofReal_half]
    apply ENNReal.ofReal_le_ofReal
    have hscale : (n : ℝ) * κ ≤ B := le_max_right _ _
    calc
      _ ≤ B * (2 * t) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = 1 / 2 := by dsimp [t]; field_simp; ring
  have h := vectorMeanMinimaxRisk_twoPoint f P Q hTV
  rw [vectorAntipodalLaw_mean _ _ _ huv, vectorAntipodalLaw_mean _ _ _ huv] at h
  have hd : dist (t • f u) ((-t) • f u) ^ 2 / 16 = ‖f u‖ ^ 2 / (64 * B ^ 2) := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ t - -t), show t - -t = 2 * t by ring]
    dsimp [t]
    field_simp
    ring
  rwa [hd] at h

/-- All three domains admit the record-TV lower scale, including zero budget. -/
theorem vectorMinimaxRisk_transport_lower (d n : ℕ) (hd : 0 < d)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    let B := max 1 (vectorMeanPrivacyScale n ε δ)
    ENNReal.ofReal ((d : ℝ) / (64 * B ^ 2)) ≤ vectorSignMinimaxRisk d n ε δ ∧
      ENNReal.ofReal ((d : ℝ) / (64 * B ^ 2)) ≤ vectorCubeMinimaxRisk d n ε δ ∧
      ENNReal.ofReal (1 / (64 * B ^ 2)) ≤ vectorBallMinimaxRisk d n ε δ := by
  dsimp
  have hc := vectorMeanMinimaxRisk_transport_lower vectorSignRecordValue
    (fun _ : Fin d => true) (fun _ => false) vectorSignRecordValue_false n hε hδ
  rw [vectorSignRecordValue_norm, Real.sq_sqrt (by positivity)] at hc
  refine ⟨hc, hc.trans (vectorSignMinimaxRisk_le_cube d n hε hδ), ?_⟩
  let e : E d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let u : VectorBallRecord d := ⟨e, he.le⟩
  let v : VectorBallRecord d := ⟨-e, by simpa using he.le⟩
  have h := vectorMeanMinimaxRisk_transport_lower (fun x : VectorBallRecord d => x.val) u v rfl n hε hδ
  simpa [vectorBallMinimaxRisk, u, he] using h

end FormalDP
end
