import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.Ambient
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.ProfileSequence
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.SequencePair
import FormalDP.Papers.PreciseEfficiency.Setup.DPFiniteProfileLimit

/-!
# Papers / PreciseEfficiency / LowerBounds / DP / TangentPair

Sequence adapters for the central `L¹` tangent pair certificate.  The
adapters expose the half-`L¹` directional scale and the finite DP pair-risk
bound on one common sequence of local alternatives.  They do not assert a
profile-kernel limit, an ambient extension, or a minimax conclusion.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace FormalDP

namespace CentralL1DensityModel

/-! ### Sequential tangent scale -/

/-- The one-record TV ratio along any sequence of nonzero local parameters
converging to the center is the half norm of the represented central tangent.
This is the sequential form consumed by moving-profile arguments. -/
theorem localLineLaw_tv_ratio_tendsto_tangent_halfNorm
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (h : E p) (t : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) :
    Tendsto
      (fun n =>
        (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal /
          |t n|) atTop
      (𝓝 (TangentL1.halfNorm (M.derivativeTangent h))) := by
  simpa [Function.comp_def, CentralL1DensityModel.localLineLaw,
    CentralL1DensityModel.centerLaw] using
    (M.probabilityTV_directional_ratio_eq_tangent_halfNorm h).comp ht

/- The local-line TV derivative becomes the normalized DP profile coordinate
after multiplying by the record scale.  The hypothesis on
`dpTau * |t|` is intentionally a sequence-level scale condition: unlike an
eventual exact identity, it is compatible with the `L¹` derivative supplied
by the central model. -/
theorem localLineLaw_dpTau_mul_probabilityTV_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (h : E p) (ε δ : ℕ → ℝ) (t : ℕ → ℝ) (s : ℝ)
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (hs : Tendsto (fun n => dpTau n (ε n) (δ n) * |t n|) atTop (𝓝 s)) :
    Tendsto
      (fun n => dpTau n (ε n) (δ n) *
        (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal)
      atTop
      (𝓝 (TangentL1.halfNorm (M.derivativeTangent h) * s)) := by
  have hratio := M.localLineLaw_tv_ratio_tendsto_tangent_halfNorm h t ht
  have hprod := hratio.mul hs
  have htn : ∀ᶠ n in atTop, t n ≠ 0 := by
    filter_upwards [ht.eventually self_mem_nhdsWithin] with n hn
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hn
  apply hprod.congr'
  filter_upwards [htn] with n hn
  have habs : |t n| ≠ 0 := abs_ne_zero.mpr hn
  calc
    ((probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal / |t n|) *
        (dpTau n (ε n) (δ n) * |t n|) =
        dpTau n (ε n) (δ n) *
          (((probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal /
            |t n|) * |t n|) := by ring
    _ = dpTau n (ε n) (δ n) *
        (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal := by
      rw [div_mul_cancel₀ _ habs]

/- The preceding derivative bridge also closes the numerical finite-profile
coefficient limit for a central local line.  This is the strict interface
needed before feeding a line into a profile pair lower bound: all TV and
budget limits remain visible, while no weak kernel or full tangent extension
is inferred. -/
theorem localLineLaw_recordContraction_profile_factor_defect_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (h : E p) (ε δ : ℕ → ℝ) (t : ℕ → ℝ) (s κ₀ : ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (hs : Tendsto (fun n => dpTau n (ε n) (δ n) * |t n|) atTop (𝓝 s))
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0) :
    Tendsto
      (fun n =>
        (recordContractionFactor (ε n)
            (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal ^ n,
          recordContractionDefect (ε n) (δ n)
            (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal n))
      atTop
      (𝓝 (profileFactor κ₀
          (TangentL1.halfNorm (M.derivativeTangent h) * s),
        profileDefect κ₀
          (TangentL1.halfNorm (M.derivativeTangent h) * s))) := by
  let v : ℕ → ℝ := fun n =>
    (probabilityTV (M.localLineLaw h (t n)) M.centerLaw).toReal
  let d : ℕ → ℝ := fun n => dpTau n (ε n) (δ n) * v n
  have hdlim : Tendsto d atTop
      (𝓝 (TangentL1.halfNorm (M.derivativeTangent h) * s)) := by
    simpa [d, v] using
      (M.localLineLaw_dpTau_mul_probabilityTV_tendsto h ε δ t s ht hs)
  have hd : ∀ n, 0 ≤ d n := by
    intro n
    exact mul_nonneg (dpTau_nonneg n (hε n) (hδ n)) ENNReal.toReal_nonneg
  have hfinite :=
    dpFiniteProfile_factor_defect_tendsto_of_positive_share
      (ε := ε) (δ := δ) (d := d) hκ₀ hκ hκne hdlim
  have hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 := by
    filter_upwards [hκne] with n hn hγ
    exact hn (dpKappa_eq_zero_of_gamma_zero hγ)
  have heq : ∀ᶠ n in atTop,
      (recordContractionFactor (ε n) (v n) ^ n,
        recordContractionDefect (ε n) (δ n) (v n) n) =
        (ENNReal.ofReal (dpFiniteProfileFactor n (ε n) (δ n) (d n)),
          ENNReal.ofReal (dpFiniteProfileDefect n (ε n) (δ n) (d n))) := by
    filter_upwards [hγne, eventually_gt_atTop (0 : ℕ)] with n hγ hn
    have hτ : 0 < dpTau n (ε n) (δ n) :=
      dpTau_pos_of_pos hn (hε n) (hδ n) hγ
    have htv : v n = d n / dpTau n (ε n) (δ n) := by
      dsimp [d]
      field_simp [ne_of_gt hτ]
    have hfactor := recordContractionFactor_eq_dpFiniteProfileFactor
      (n := n) (ε := ε n) (δ := δ n) (d := d n) hn
      (hε n) (hδ n) (hd n) hγ
    have hdefect := recordContractionDefect_eq_dpFiniteProfileDefect
      (n := n) (ε := ε n) (δ := δ n) (d := d n) hn
      (hε n) (hδ n) (hd n) hγ
    have hfactor' : recordContractionFactor (ε n) (v n) ^ n =
        ENNReal.ofReal (dpFiniteProfileFactor n (ε n) (δ n) (d n)) := by
      rw [htv]
      exact hfactor
    have hdefect' : recordContractionDefect (ε n) (δ n) (v n) n =
        ENNReal.ofReal (dpFiniteProfileDefect n (ε n) (δ n) (d n)) := by
      rw [htv]
      exact hdefect
    exact Prod.ext hfactor' hdefect'
  have hresult := hfinite.congr' (heq.mono fun n hn => hn.symm)
  simpa [v] using hresult

/-! ### Sequential finite pair certificate -/

/-- The finite record-level DP pair-risk bound holds eventually along every
nonzero local sequence converging to the center.  The tangent quadratic
separation is retained exactly, while the finite record-contraction factor
continues to use the actual one-record TV distance. -/
theorem iid_localPair_quadraticRisk_lower_tangent_sequence
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {p : ℕ} {U : Set (E p)} {n : ℕ}
    (M₀ : CentralL1DensityModel μ U)
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h : E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (g : Z → E p) (hg : Measurable g)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) :
    ∀ᶠ k in atTop,
      ENNReal.ofReal (t k ^ 2 * (⟪h, W h⟫) / 4) *
          (1 - ENNReal.ofReal
            ((recordContractionFactor ε
                (probabilityTV (M₀.localLineLaw h (t k)) M₀.centerLaw).toReal ^ n).toReal - 1 +
              (recordContractionDefect ε δ
                (probabilityTV (M₀.localLineLaw h (t k)) M₀.centerLaw).toReal n).toReal)) ≤
        quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (M₀.localLineLaw h (t k)) M₀.centerLaw n n) W
            (M₀.localLinePoint h (t k)) +
          quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (M₀.localLineLaw h (t k)) M₀.centerLaw 0 n) W M₀.center := by
  have hlocal := M₀.iid_localPair_quadraticRisk_lower_tangent
    M hM hε hδ h W hW g hg
  exact ht.eventually hlocal

/-! ### Finite uniformity -/

/-- A finite family of tangent directions and PSD targets has one common
eventual index for the preceding pair-risk certificate.  The family is
allowed to use a different direction and loss weight at each index, while
the local scale sequence, private mechanism, and readout remain common.
This is finite uniformity only; no compactness or uniform control over the
whole tangent space is asserted. -/
theorem iid_localPair_quadraticRisk_lower_tangent_sequence_finset
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {p : ℕ} {U : Set (E p)} {n : ℕ}
    (M₀ : CentralL1DensityModel μ U)
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {ι : Type*} (I : Finset ι) (h : ι → E p)
    (W : ι → E p →L[ℝ] E p)
    (hW : ∀ i ∈ I, PositiveSemidefinite (W i))
    (g : Z → E p) (hg : Measurable g)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) :
    ∀ᶠ k in atTop, ∀ i ∈ I,
      ENNReal.ofReal (t k ^ 2 * (⟪h i, W i (h i)⟫) / 4) *
          (1 - ENNReal.ofReal
            ((recordContractionFactor ε
                (probabilityTV (M₀.localLineLaw (h i) (t k)) M₀.centerLaw).toReal ^ n).toReal - 1 +
              (recordContractionDefect ε δ
                (probabilityTV (M₀.localLineLaw (h i) (t k)) M₀.centerLaw).toReal n).toReal)) ≤
        quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (M₀.localLineLaw (h i) (t k)) M₀.centerLaw n n) (W i)
            (M₀.localLinePoint (h i) (t k)) +
          quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (M₀.localLineLaw (h i) (t k)) M₀.centerLaw 0 n) (W i) M₀.center := by
  refine (Filter.eventually_all_finset I).2 ?_
  intro i hi
  exact M₀.iid_localPair_quadraticRisk_lower_tangent_sequence
    M hM hε hδ (h i) (W i) (hW i hi) g hg t ht

/-- The preceding finite family certificate also controls the worst member of
the finite slice.  This is the risk-level form useful before taking a
minimax infimum: the left side is the largest tangent-pair lower term and the
right side is the largest corresponding pair of actual risks.  No uniformity
over an infinite tangent family is inferred. -/
theorem iid_localPair_quadraticRisk_lower_tangent_sequence_finset_sup
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {p : ℕ} {U : Set (E p)} {n : ℕ}
    (M₀ : CentralL1DensityModel μ U)
    (M : Mechanism X Z n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (h : ι → E p)
    (W : ι → E p →L[ℝ] E p)
    (hW : ∀ i ∈ I, PositiveSemidefinite (W i))
    (g : Z → E p) (hg : Measurable g)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) :
    ∀ᶠ k in atTop,
      I.sup' hI (fun i =>
        ENNReal.ofReal (t k ^ 2 * (⟪h i, W i (h i)⟫) / 4) *
          (1 - ENNReal.ofReal
            ((recordContractionFactor ε
                (probabilityTV (M₀.localLineLaw (h i) (t k)) M₀.centerLaw).toReal ^ n).toReal - 1 +
              (recordContractionDefect ε δ
                (probabilityTV (M₀.localLineLaw (h i) (t k)) M₀.centerLaw).toReal n).toReal))) ≤
      I.sup' hI (fun i =>
        quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (M₀.localLineLaw (h i) (t k)) M₀.centerLaw n n) (W i)
            (M₀.localLinePoint (h i) (t k)) +
          quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (M₀.localLineLaw (h i) (t k)) M₀.centerLaw 0 n) (W i) M₀.center) := by
  have hev := M₀.iid_localPair_quadraticRisk_lower_tangent_sequence_finset
    M hM hε hδ I h W hW g hg t ht
  filter_upwards [hev] with k hk
  apply Finset.sup'_le hI
  intro i hi
  have hsup :
      quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (M₀.localLineLaw (h i) (t k)) M₀.centerLaw n n) (W i)
            (M₀.localLinePoint (h i) (t k)) +
          quadraticRisk (M.postprocess g hg)
            (mixedIIDLaw (M₀.localLineLaw (h i) (t k)) M₀.centerLaw 0 n) (W i)
            M₀.center ≤
        I.sup' hI (fun j =>
          quadraticRisk (M.postprocess g hg)
              (mixedIIDLaw (M₀.localLineLaw (h j) (t k)) M₀.centerLaw n n) (W j)
              (M₀.localLinePoint (h j) (t k)) +
            quadraticRisk (M.postprocess g hg)
              (mixedIIDLaw (M₀.localLineLaw (h j) (t k)) M₀.centerLaw 0 n) (W j)
              M₀.center) :=
    Finset.le_sup' (fun j =>
      quadraticRisk (M.postprocess g hg)
          (mixedIIDLaw (M₀.localLineLaw (h j) (t k)) M₀.centerLaw n n) (W j)
          (M₀.localLinePoint (h j) (t k)) +
        quadraticRisk (M.postprocess g hg)
          (mixedIIDLaw (M₀.localLineLaw (h j) (t k)) M₀.centerLaw 0 n) (W j)
          M₀.center) hi
  exact (hk i hi).trans hsup


end CentralL1DensityModel

end FormalDP
