import FormalDP.Papers.FederatedVanTrees.Design.FeatureLower
import FormalDP.Papers.FederatedVanTrees.Protocol.OneRound

/-!
# One vector per client for partially observed signs

Each site transmits its empirical vector with Gaussian noise. Coordinates
are embedded by zero padding for the analysis. Only the s observed
entries are sent. The readout averages only the q relevant messages. For the diameter
cap the same transcript can be read as the constant zero estimator.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior
namespace FeatureRecords
variable {p s q N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {β C : ℝ} (S : ι → Finset (Fin p)) (M : ∀ i, Site (S i) (X i))
    (hρ : ∀ i, 0 ≤ ρ i) (hβ : 0 ≤ β)
    (hsite : ∀ i, (S i).Nonempty → (S i).card = s ∧ n i = N ∧ ρ i = β)
    (hq : ∀ j, (Finset.univ.filter fun i => j ∈ S i).card = q)

def release (n : ι → ℕ) (ρ : ι → ℝ) (i : ι) : Mechanism (X i) (E p) (n i) :=
  privateAverage (M i).stat (M i).measurable (2 * Real.sqrt (S i).card) (n i) (ρ i)

include hρ in
omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem private_release (n : ι → ℕ) (i : ι) : IsZCDP (release S M n ρ i) (ρ i) :=
  privateAverage_zcdp (M i).measurable (by positivity) (M i).diameter _ (hρ i)

def coordinate (j : Fin p) (i : ι) (x : E p) : ℝ := if j ∈ S i then x j else 0

def estimate (q : ℕ) (z : ι → E p) : E p := WithLp.toLp 2 fun j =>
  (q : ℝ)⁻¹ * ∑ i, coordinate S j i (z i)

omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem measurable_estimate (q : ℕ) : Measurable (estimate S q) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro j
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  unfold coordinate
  split <;> fun_prop

variable (μ : E p → (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (hμ : ∀ θ ∈ cube p (1/2), ∀ i, (S i).Nonempty → μ θ i = (sample S M n).law θ i)
local notation "msg" => (fun θ i => Measure.bind (μ θ i) (Mechanism.kernel (release S M n ρ i)))

def error (s N : ℕ) (β : ℝ) := 1 / (N : ℝ) + 2 * s / (β * N^2)

include hsite hμ in
omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem coordinate_bound (hn : 0 < N) (hb : 0 < β)
    (θ : E p) (hθ : θ ∈ cube p (1/2)) (j : Fin p) (i : ι) :
    MeanVariance (msg θ i) (fun z => coordinate S j i z)
      (if j ∈ S i then θ j else 0) (if j ∈ S i then error s N β else 0) := by
  by_cases hj : j ∈ S i
  · obtain ⟨hw,he,hc⟩ := hsite i ⟨j,hj⟩
    have hu := boundedGaussianMean_moments (D := 2 * Real.sqrt (S i).card)
      (M i).measurable (he.symm ▸ hn : 0 < n i) (hc.symm ▸ hb : 0 < ρ i)
      j ((M i).moments θ hθ j hj)
    have heq : error s N β = 1 / (n i : ℝ) +
        (2 * Real.sqrt (S i).card)^2 / (2 * (n i : ℝ)^2 * ρ i) := by
      rw [error, hw, he, hc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp
    simp only [coordinate, hj, ↓reduceIte, release, privateAverage, ite_eq_left (show 0 < ρ i by rwa [hc]),
      heq]
    rw [hμ θ hθ i ⟨j,hj⟩]
    exact hu
  · simp only [coordinate, hj, ↓reduceIte]
    exact MeanVariance.constant _ _

include hsite hq hμ in
omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem estimate_moments (hn : 0 < N) (hb : 0 < β) (hc : 0 < q)
    (θ : E p) (hθ : θ ∈ cube p (1/2)) (j : Fin p) :
    MeanVariance (Measure.pi (msg θ)) (fun z => estimate S q z j)
      (θ j) (error s N β / q) := by
  have hh := (MeanVariance.sum_pi
    (coordinate_bound S M hsite μ hμ hn hb θ hθ j)).scale (q : ℝ)⁻¹
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hq] at hh
  change MeanVariance _ (fun z : ι → E p => (q : ℝ)⁻¹ * ∑ i, coordinate S j i (z i)) _ _
  convert! hh using 1 <;> field_simp

include hsite hq hμ in
omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem exists_supported_readout :
    ∃ T : (ι → E p) → E p, Measurable T ∧
      (∀ z z' : ι → E p, (∀ i, ∀ j ∈ S i, z i j = z' i j) → T z = T z') ∧ ∀ θ ∈ cube p (1/2),
      (∫⁻ z, ENNReal.ofReal (‖T z - θ‖^2) ∂Measure.pi (msg θ)) ≤
        ENNReal.ofReal (2 * rate p s q N β) := by
  by_cases h : rate p s q N β = p
  · refine ⟨fun _ => 0, measurable_const, fun _ _ _ => rfl, fun θ hθ => ?_⟩
    rw [lintegral_const, measure_univ, mul_one, zero_sub, norm_neg, h]
    apply ENNReal.ofReal_le_ofReal
    linarith [norm_sq_le p (1/2) hθ, Nat.cast_nonneg (α := ℝ) p]
  have hpos : 0 < q ∧ 0 < N ∧ 0 < β := by
    by_contra ht
    exact h (ite_eq_right ht)
  rw [rate, ite_eq_left hpos] at h ⊢
  obtain ⟨hc,hn,hb⟩ := hpos
  refine ⟨estimate S q, measurable_estimate S q, ?_, fun θ hθ => ?_⟩
  · intro z z' hz
    ext j
    change (q : ℝ)⁻¹ * ∑ i, coordinate S j i (z i) = (q : ℝ)⁻¹ * ∑ i, coordinate S j i (z' i)
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hj : j ∈ S i
    · simp [coordinate, hj, hz i j hj]
    simp [coordinate, hj]
  have he := MeanVariance.vector_risk
    (T := estimate S q) (e := fun _ => error s N β / q)
    (estimate_moments S M hsite hq μ hμ hn hb hc θ hθ)
  refine he.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    min_eq_right (le_of_not_ge (fun hge => h (min_eq_left hge))), error]
  field_simp
  nlinarith [show 0 ≤ (p : ℝ) * N * β by positivity]

include hsite hq hμ in
omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem exists_readout :
    ∃ T : (ι → E p) → E p, Measurable T ∧ ∀ θ ∈ cube p (1/2),
      (∫⁻ z, ENNReal.ofReal (‖T z - θ‖^2) ∂Measure.pi (msg θ)) ≤
        ENNReal.ofReal (2 * rate p s q N β) := by
  obtain ⟨T,hm,_,hu⟩ := exists_supported_readout S M hsite hq μ hμ
  exact ⟨T,hm,hu⟩

/-- Send only the observed entries, in their original order. Inactive
sites send the zero vector. -/
def pack (V : Finset (Fin p)) (s : ℕ) (x : E p) : E s :=
  if h : V.card = s then WithLp.toLp 2 fun j => x (V.orderIsoOfFin h j) else 0

def unpack (V : Finset (Fin p)) (s : ℕ) (x : E s) : E p :=
  if h : V.card = s then WithLp.toLp 2 fun j =>
    if hj : j ∈ V then x ((V.orderIsoOfFin h).symm ⟨j,hj⟩) else 0
  else 0

private theorem pack_measurable (V : Finset (Fin p)) (s : ℕ) : Measurable (pack V s) := by
  unfold pack
  by_cases h : V.card = s
  · simp only [dite_eq_left h]
    exact (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun _ => (PiLp.continuous_apply 2 _ _).measurable)
  simp only [dite_eq_right h]
  exact measurable_const

private theorem unpack_measurable (V : Finset (Fin p)) (s : ℕ) : Measurable (unpack V s) := by
  unfold unpack
  by_cases h : V.card = s
  · simp only [dite_eq_left h]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun j => ?_)
    by_cases hj : j ∈ V
    · simp only [dite_eq_left hj]
      exact (PiLp.continuous_apply 2 _ _).measurable
    simp only [dite_eq_right hj]
    exact measurable_const
  simp only [dite_eq_right h]
  exact measurable_const

theorem unpack_pack (V : Finset (Fin p)) (s : ℕ) (h : V.card = s)
    (x : E p) (j : Fin p) (hj : j ∈ V) : unpack V s (pack V s x) j = x j := by
  simp only [pack, unpack, dite_eq_left h, WithLp.ofLp_toLp, dite_eq_left hj]
  rw [OrderIso.apply_symm_apply]

include hρ hsite hq hμ in
/-- The noninteractive vector upper bound in IV.3. Only s coordinates
are transmitted per site. The bound also covers the zero readout. -/
theorem vector_achieves :
    OneRound.Achieves (E s) n ρ (cube p (1/2)) μ id (ENNReal.ofReal (2 * rate p s q N β)) := by
  obtain ⟨T,hm,hl,hu⟩ := exists_supported_readout S M hsite hq μ hμ
  let K := fun i => (release S M n ρ i).postprocess (pack (S i) s) (pack_measurable _ _)
  let f (z : ι → E p) (i : ι) := pack (S i) s (z i)
  let g (z : ι → E s) (i : ι) := unpack (S i) s (z i)
  have hf : Measurable f := Measurable.of_eval fun i =>
    (pack_measurable _ _).comp (measurable_pi_apply i)
  have hg : Measurable g := Measurable.of_eval fun i =>
    (unpack_measurable _ _).comp (measurable_pi_apply i)
  have he (z : ι → E p) : T (g (f z)) = T z :=
    hl _ _ fun i j hj => unpack_pack (S i) s (hsite i ⟨j,hj⟩).1 (z i) j hj
  have hk (i : ι) : IsZCDP (K i) (ρ i) :=
    (private_release S M hρ n i).postprocess _ _ (pack_measurable _ _)
  apply OneRound.achieves K hk (T ∘ g) (hm.comp hg)
  intro θ hθ
  have hlaw : (Measure.pi (msg θ)).map f =
      Measure.pi (fun i => (μ θ i).bind (K i).kernel) := by
    letI (i : ι) : SigmaFinite ((msg θ i).map (pack (S i) s)) :=
      (Measure.isFiniteMeasure_map _ _).toSigmaFinite
    rw [show f = (fun z i => pack (S i) s (z i)) from rfl, Measure.pi_map_pi
      (f := fun i => pack (S i) s) (fun _ => (pack_measurable _ _).aemeasurable)]
    congr 1
    funext i
    rw [map_bind_output _ _ (Kernel.measurable _) _ (pack_measurable _ _)]
    apply congrArg (Measure.bind (μ θ i))
    funext x
    exact (Mechanism.postprocess_apply _ _ _ x).symm
  have hr : Measurable fun z => ENNReal.ofReal (‖T (g z) - θ‖^2) :=
    (((hm.comp hg).sub measurable_const).norm.pow_const _).ennreal_ofReal
  simp only [Function.comp_apply, id_eq]
  rw [← hlaw, lintegral_map hr hf]
  simpa only [he] using hu θ hθ

include hρ hsite hq hμ in
theorem upper :
    federatedMinimaxRisk n ρ (cube p (1/2)) μ id ≤
      ENNReal.ofReal (2 * rate p s q N β) :=
  (vector_achieves S M hρ hsite hq μ hμ).minimax_le

end FeatureRecords
end FormalDP
end
