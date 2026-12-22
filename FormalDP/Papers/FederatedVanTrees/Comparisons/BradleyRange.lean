import FormalDP.Statistics.Decision.FiniteObservation
import FormalDP.PrivateStatistics.FederatedTesting
import FormalDP.Papers.FederatedVanTrees.Comparisons.BradleyLower
import FormalDP.Papers.FederatedVanTrees.Comparisons.LogisticCriterion
import FormalDP.Papers.FederatedVanTrees.Comparisons.GraphSpectrum

/-!
# Dynamic range in Bradley–Terry estimation

On every strict-order ray, the probability of the single outcome in
which the higher-scored item always wins tends to one. The risk along
the ray diverges for every randomized estimator, without any privacy
requirement. With a fixed edge bound, boundedness instead depends on
connectivity of the underlying graph, including all zero-weight edges.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Filter Directional CenteredCoordinates LogisticCriterion
open scoped Topology
namespace ComparisonGraph
variable {p : ℕ} {ι : Type*} [Fintype ι] (e : ι → Edge p) (n : ι → ℕ)
local notation "Scores" => E (p+1)
local notation "Data" => HiddenProtocol.Family (fun i => Dataset Bool (n i))

omit [Fintype ι] in
theorem loss_rate (θ : Scores) (i : ι) :
    (law e θ i).real {false} = logisticMean (θ (e i).2 - θ (e i).1) := by
  have he : ({false} : Set Bool) = {true}ᶜ := by ext x; cases x <;> simp
  rw [he,probReal_compl_eq_one_sub (measurableSet_singleton _),win_rate]
  rw [logisticMean,logisticMean,show θ (e i).2 - θ (e i).1 =
    -(θ (e i).1 - θ (e i).2) by ring,Real.exp_neg]
  field_simp
  ring

private theorem win_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t : ℝ => logisticMean (t*d)) atTop (𝓝 1) := by
  have he : Tendsto (fun t : ℝ => (Real.exp (t*d))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hd)).inv_tendsto_atTop
  have h := (he.add_const 1).inv₀ (by norm_num)
  have heq (x : ℝ) : ((Real.exp x)⁻¹ + 1)⁻¹ = logisticMean x := by
    unfold logisticMean
    field_simp
  simpa only [heq,zero_add,inv_one] using h

/-- All records on an edge show a win for its higher-scored endpoint. -/
def favored (θ : Scores) : Data := fun i _ => decide (θ (e i).2 < θ (e i).1)

omit [Fintype ι] in
private theorem favored_edge (θ : Scores) (i : ι)
    (hi : θ (e i).1 ≠ θ (e i).2) :
    Tendsto (fun t : ℝ => (law e (t • θ) i).real {decide (θ (e i).2 < θ (e i).1)})
      atTop (𝓝 1) := by
  rcases hi.lt_or_gt with h|h
  · simp only [decide_eq_false h.not_gt,loss_rate,PiLp.smul_apply,smul_eq_mul,← mul_sub]
    exact win_limit (sub_pos.mpr h)
  · simp only [decide_eq_true h,win_rate,PiLp.smul_apply,smul_eq_mul,← mul_sub]
    exact win_limit (sub_pos.mpr h)

theorem favored_probability (θ : Scores) (h : ∀ i, θ (e i).1 ≠ θ (e i).2) :
    Tendsto (fun t : ℝ => (Measure.pi (records e n (t • θ))).real {favored e n θ})
      atTop (𝓝 1) := by
  haveI prob (t : ℝ) (i : ι) : IsProbabilityMeasure (records e n (t • θ) i) :=
    iidLaw_isProbability _ _
  have ht := tendsto_finsetProd Finset.univ fun i (_ : i ∈ Finset.univ) =>
    (favored_edge e θ i (h i)).pow (n i)
  simpa only [Measure.real_def,records,iidLaw,Measure.pi_singleton,ENNReal.toReal_prod,ENNReal.toReal_pow,
    favored,Finset.prod_const, Finset.card_univ,Fintype.card_fin,one_pow,Finset.prod_const_one]
    using ht

theorem unbounded_risk_ray (θ : Scores) (hθ : θ ≠ 0) (K : Kernel Data Scores)
    [IsMarkovKernel K] :
    Tendsto (fun t : ℝ => ∫⁻ y, ENNReal.ofReal (‖y - t • θ‖^2)
      ∂(Measure.pi (records e n (t • θ))).bind K) atTop (𝓝 ∞) := by
  haveI prob (t : ℝ) (i : ι) : IsProbabilityMeasure (records e n (t • θ) i) :=
    iidLaw_isProbability _ _
  refine finiteObservation_risk_tendsto K (fun t : ℝ => Measure.pi (records e n (t • θ)))
    (fun t => t • θ) ?_
  apply tendsto_atTop_mono' atTop _ (tendsto_id.atTop_mul_const (norm_pos_iff.mpr hθ))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [norm_smul,Real.norm_of_nonneg ht]

private theorem unbounded_of_ray {U : Set Scores} {x : Scores} (hx : x ≠ 0)
    (hu : ∀ t : ℝ, t • x ∈ U) : ¬ Bornology.IsBounded U := by
  intro h
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Scores)).mp h
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_id.atTop_mul_const (norm_pos_iff.mpr hx)).eventually (eventually_gt_atTop R))).exists
  have he := Metric.mem_closedBall.mp (hR (hu t))
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg ht] at he
  exact ht'.not_ge he

/-- Without an edge cap, even a nonprivate randomized estimator from
all raw comparisons has infinite worst-case risk on centered scores. -/
theorem unrestricted_risk (hp : 0 < p) (K : Kernel Data Scores) [IsMarkovKernel K] :
    (⨆ θ ∈ space (p+1), ∫⁻ y, ENNReal.ofReal (‖y - θ‖^2)
      ∂(Measure.pi (records e n θ)).bind K) = ∞ := by
  haveI prob (θ : Scores) (i : ι) : IsProbabilityMeasure (records e n θ i) := iidLaw_isProbability _ _
  refine finiteObservation_risk_unbounded K (fun θ => Measure.pi (records e n θ))
    id (U := (space (p+1) : Set Scores)) ?_
  rw [Set.image_id]
  letI : NeZero p := ⟨hp.ne'⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : E p)
  apply unbounded_of_ray (x := frame p x) _ (fun t => (space (p+1)).smul_mem t (frame_mem x))
  exact norm_ne_zero_iff.mp (by rw [frame_norm]; exact norm_ne_zero_iff.mpr hx)

/-- The edge-bounded centered score set is compact even when some
or all edges have zero privacy weight. -/
theorem compact_region (hg : connected e 1) (B : ℝ) : IsCompact (region e B) := by
  let w := (1 : ι → ℝ)
  let u := vector e w ∘ e
  have hw : ∀ i, 0 ≤ w i := fun _ => zero_le_one
  have he : region e B = chart e w '' domain u B := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,rfl⟩ := chart_surjective e w ((connected_iff e w hw).mp hg) hx.1
      refine ⟨t,fun i => ?_,rfl⟩
      simpa only [u, Function.comp_apply, vector_inner] using hx.2 i
    · rintro ⟨t,ht,rfl⟩
      exact ⟨chart_mem e w t, fun i => by
        simpa only [u,Function.comp_apply,vector_inner] using ht i⟩
  rw [he]
  exact (compact_domain u w hw (whitened e w hw hg) B).image (chart e w).continuous

/-- A disconnected graph leaves arbitrary relative shifts of components. -/
theorem region_bounded_iff {B : ℝ} (hB : 0 ≤ B) :
    Bornology.IsBounded (region e B) ↔ connected e 1 := by
  refine ⟨fun hb f hf j k => ?_,fun hg => (compact_region e hg B).isBounded⟩
  let x := WithLp.toLp 2 f
  by_contra hn
  have hn' : center x ≠ 0 := by
    intro he
    have hh := center_sub x j k
    rw [he,PiLp.zero_apply,PiLp.zero_apply,sub_self] at hh
    exact hn (sub_eq_zero.mp hh.symm)
  refine unbounded_of_ray (U := region e B) hn' (fun t => ⟨(space (p+1)).smul_mem t (center_mem x),?_⟩) hb
  intro i
  rw [PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,center_sub]
  change |t * (f (e i).1 - f (e i).2)| ≤ B
  rwa [hf i zero_lt_one, sub_self, mul_zero, abs_zero]

omit [Fintype ι] in
/-- Positive weight requires both a record and a positive privacy budget. -/
theorem weights_pos_iff (ρ : ι → ℝ) (i : ι) :
    0 < weights n ρ i ↔ 0 < n i ∧ 0 < ρ i := by
  unfold weights weight
  split
  · rename_i h
    obtain ⟨hn,hρ⟩ := h
    exact iff_of_true (by positivity) ⟨hn,hρ⟩
  · rename_i h
    simp [h]

omit [Fintype ι] in
/-- A nontrivial cut crossed only by zero-weight edges. -/
theorem disconnected_cut (w : ι → ℝ) :
    ¬connected e w ↔ ∃ S : Finset (Fin (p+1)), 0 < S.card ∧ S.card ≤ p ∧
      ∀ i, 0 < w i → ((e i).1 ∈ S ↔ (e i).2 ∈ S) := by
  classical
  constructor
  · intro hn
    unfold connected at hn
    push Not at hn
    obtain ⟨f,hf,a,b,hab⟩ := hn
    let S := Finset.univ.filter (fun j => f j = f a)
    have ha : a ∈ S := by simp [S]
    have hb : b ∉ S := by simp [S, Ne.symm hab]
    have hc := Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.subset_univ S) |>.mpr
      ⟨b,Finset.mem_univ _,hb⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    exact ⟨S,Finset.card_pos.mpr ⟨a,ha⟩,Nat.le_of_lt_succ hc,
      fun i hi => by simp [S,hf i hi]⟩
  · rintro ⟨S,hs,hc,he⟩ hg
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hs
    obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show S.card < (Finset.univ : Finset (Fin (p+1))).card by
        simpa using Nat.lt_succ_of_le hc)
    have h := hg (fun j => if j ∈ S then 1 else 0)
      (fun i hi => by simp only [he i hi]) a b
    simp [ha,hb] at h

def cutScore (B : ℝ) (S : Finset (Fin (p+1))) : Scores :=
  center (WithLp.toLp 2 fun j => if j ∈ S then B else 0)

omit [Fintype ι] in
theorem cutScore_mem {B : ℝ} (hB : 0 ≤ B) (S : Finset (Fin (p+1))) :
    cutScore B S ∈ region e B := by
  refine ⟨center_mem _,fun i => ?_⟩
  unfold cutScore
  rw [center_sub]
  simp only
  split_ifs <;> simp [hB,abs_of_nonneg hB]

theorem cutScore_norm (B : ℝ) (S : Finset (Fin (p+1))) :
    ‖cutScore B S‖^2 = B^2 * S.card * (p + 1 - S.card : ℝ) / (p+1) := by
  let x : Scores := WithLp.toLp 2 fun j => if j ∈ S then B else 0
  have he : ∑ j, x j = S.card * B := by
    simp only [x, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  have hs : ∑ j, x j ^ 2 = S.card * B^2 := by
    have h (j) : x j ^ 2 = if j ∈ S then B^2 else 0 := by
      by_cases hj : j ∈ S <;> simp [x,hj]
    simp only [h, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul]
  change ‖center x‖^2 = _
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [center,WithLp.ofLp_toLp,sub_sq, Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum,he,hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
include hρ

theorem risk_ne_top_iff {B : ℝ} (hB : 0 ≤ B) : risk e n ρ B ≠ ∞ ↔ connected e 1 := by
  haveI prob (θ : Scores) (i : ι) : IsProbabilityMeasure (records e n θ i) := iidLaw_isProbability _ _
  rw [risk,federatedMinimaxRisk_ne_top_iff n id hρ,Set.image_id,region_bounded_iff e hB]

theorem risk_no_information (hz : ∀ i, n i = 0 ∨ ρ i = 0) (B : ℝ) :
    risk e n ρ B = ⨆ θ ∈ region e B, ENNReal.ofReal (‖θ‖^2) := by
  haveI prob (θ : Scores) (i : ι) : IsProbabilityMeasure (records e n θ i) := iidLaw_isProbability _ _
  refine federatedMinimaxRisk_symmetric_zero n id hρ hz fun θ hθ =>
    ⟨-θ,⟨(space (p+1)).neg_mem hθ.1,fun i => ?_⟩,rfl⟩
  rw [PiLp.neg_apply,PiLp.neg_apply,neg_sub_neg,abs_sub_comm]
  exact hθ.2 i

/-- A cut with no active crossing leaves an unidentified between-group
contrast even when some of the inactive edges cross the cut. -/
theorem risk_cut {B : ℝ} (hB : 0 ≤ B) (S : Finset (Fin (p+1)))
    (hs : ∀ i, 0 < weights n ρ i → ((e i).1 ∈ S ↔ (e i).2 ∈ S)) :
    ENNReal.ofReal (B^2 * S.card * (p + 1 - S.card : ℝ) / (p+1)) ≤ risk e n ρ B := by
  let x : Scores := cutScore B S
  have hx : x ∈ region e B := cutScore_mem e hB S
  have hn : -x ∈ region e B := by
    refine ⟨(space (p+1)).neg_mem hx.1,fun i => ?_⟩
    rw [PiLp.neg_apply,PiLp.neg_apply,neg_sub_neg,abs_sub_comm]
    exact hx.2 i
  haveI prob (θ : Scores) (i : ι) : IsProbabilityMeasure (records e n θ i) := iidLaw_isProbability _ _
  have he (i) (hi : 0 < n i) (h : 0 < ρ i) : records e n x i = records e n (-x) i := by
    have hc := hs i ((weights_pos_iff n ρ i).mpr ⟨hi,h⟩)
    have hd : x (e i).1 - x (e i).2 = 0 := by
      unfold x cutScore
      rw [center_sub]
      simp only [hc,sub_self]
    have hw : BinaryExperiment.win (contrast (e i)) x = BinaryExperiment.win (contrast (e i)) (-x) := by
      apply Subtype.ext
      simp only [BinaryExperiment.win,inner_neg_right,contrast_inner,hd,neg_zero]
    rw [records,records,law,law,hw]
  have h := federatedMinimaxRisk_two_point_active (X := fun _ => Bool) n
    (μ := records e n) id hρ hx hn he
  rw [id_eq,id_eq,sub_neg_eq_add,← two_smul ℝ,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),mul_pow,
    show (2 : ℝ)^2 * ‖x‖^2 / 4 = ‖x‖^2 by ring, show ‖x‖^2 = _ from cutScore_norm B S] at h
  exact h

/-- At least (K-1)/K times the squared edge cap remains when the
positive-weight graph is disconnected, where K is the number of items. -/
theorem risk_disconnected {B : ℝ} (hB : 0 ≤ B) (hg : ¬connected e (weights n ρ)) :
    ENNReal.ofReal (B^2 * p / (p+1)) ≤ risk e n ρ B := by
  obtain ⟨S,hs,hc,he⟩ := (disconnected_cut e _).mp hg
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (risk_cut e n hρ hB S he)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ha : (1 : ℝ) ≤ S.card := by exact_mod_cast hs
  have hb : (S.card : ℝ) ≤ p := by exact_mod_cast hc
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- When all edge differences must vanish and the underlying graph is
connected, the score vector is zero even if no comparison is observed. -/
theorem risk_zero_range (hg : connected e 1) : risk e n ρ 0 = 0 := by
  haveI prob (θ : Scores) (i : ι) : IsProbabilityMeasure (records e n θ i) := iidLaw_isProbability _ _
  refine federatedMinimaxRisk_constant_target (X := fun _ => Bool) n id hρ 0 ?_
  intro θ hθ
  have he := hg (fun j => θ j) fun i _ => sub_eq_zero.mp (abs_nonpos_iff.mp (hθ.2 i))
  exact eq_zero_of_constant hθ.1 he

/-- With at least two items and finite budgets, zero risk is possible
precisely when the graph and edge cap force a singleton parameter set. -/
theorem risk_zero_iff (hp : 0 < p) {B : ℝ} (hB : 0 ≤ B) :
    risk e n ρ B = 0 ↔ B = 0 ∧ connected e 1 := by
  refine ⟨fun hz => ⟨?_,(risk_ne_top_iff e n hρ hB).mp (by simp [hz])⟩,?_⟩
  · haveI prob (θ : Scores) (i : ι) : IsProbabilityMeasure (records e n θ i) := iidLaw_isProbability _ _
    by_contra hb
    let x := cutScore B ({0} : Finset (Fin (p+1)))
    have hx : 0 < ‖x‖^2 := by
      unfold x
      rw [cutScore_norm, Finset.card_singleton,Nat.cast_one,add_sub_cancel_right]
      have h := hB.lt_of_ne (Ne.symm hb)
      positivity
    have h₀ : (0 : Scores) ∈ region e B :=
      ⟨(space (p+1)).zero_mem,fun _ => by simpa using hB⟩
    have h := federatedMinimaxRisk_testing (X := fun _ => Bool) n (μ := records e n)
      id hρ (cutScore_mem e hB {0}) h₀
    rw [id_eq,id_eq,sub_zero,← risk,hz] at h
    exact (not_lt_of_ge h) (ENNReal.div_pos
      (mul_ne_zero (ENNReal.ofReal_pos.mpr (div_pos hx (by norm_num))).ne' (testingMass_pos _).ne')
      (by norm_num))
  · rintro ⟨rfl,hg⟩
    exact risk_zero_range e n hρ hg

end ComparisonGraph
end FormalDP
end
