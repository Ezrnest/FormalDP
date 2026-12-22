import FormalDP.PrivateStatistics.Risk.CountProfileMechanism
import FormalDP.PrivateStatistics.Risk.ProfileNoise

/-!
# PrivateStatistics / Risk / CountProfileNoise

This file connects the abstract finite-dimensional centred-noise object to the
normalized categorical sampling experiment.  The profile certificate for each
scaled noise law is kept explicit, while the finite risk decomposition is
derived from the actual translated-law identity.  The resulting sequence
lemma is the finite-dimensional sampling endpoint interface: sampling error
and scaled noise energy are separate terms, and their limits are then
assembled without assuming a CLT for a varying profile kernel.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace FormalDP

variable {d p : ℕ}

/-! ## Exact finite-sample profile-risk decomposition -/

/-- A scaled finite-dimensional centred noise law, applied after a linear
normalized-count query, has an exact profile-risk decomposition.  The first
term is the sampling/linearization error under the actual iid categorical
law; the second term is the scaled noise energy.  The profile inequality is
an explicit hypothesis on the scaled noise kernel and is not inferred from
centering or second moments. -/
theorem normalizedCategoricalCount_profileRisk_scaledNoise_quadratic
    (q : CategoricalParameter d)
    (N : FiniteDimensionalCenteredNoise p)
    (L : E d →L[ℝ] E p) (c κ : ℝ)
    (hprofile : ∀ x y : E p, ∀ A : Set (E p), MeasurableSet A →
      (N.scaledNoise c).noiseKernel x A ≤
        profileFactor κ (dist x y) * (N.scaledNoise c).noiseKernel y A +
          profileDefect κ (dist x y))
    (n : ℕ)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ : E p) :
    profileRisk ((N.scaledNoise c).toProfileKernel κ hprofile)
        ((iidLaw (categoricalLaw q) n).map
          (fun S => L (normalizedCategoricalCountVector q n S)))
        (quadraticLoss W θ) =
      (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
        ⟪θ - L (normalizedCategoricalCountVector q n S),
          W (θ - L (normalizedCategoricalCountVector q n S))⟫
        ∂iidLaw (categoricalLaw q) n) +
        ENNReal.ofReal (c ^ 2 * N.weightedSecondMoment W) := by
  have hq : Measurable (fun S : Dataset (Option (Fin d)) n =>
      L (normalizedCategoricalCountVector q n S)) := by
    exact L.continuous.measurable.comp
      (normalizedCategoricalCountVector_measurable q n)
  have h := (N.scaledNoise c).profileRisk_noise_quadratic κ hprofile
    (iidLaw (categoricalLaw q) n) W hW
    (fun S : Dataset (Option (Fin d)) n =>
      L (normalizedCategoricalCountVector q n S)) hq θ
  rw [N.weightedSecondMoment_scaledLaw] at h
  exact h

/-! ## Linear-image noise and affine target -/

/- A linear image of the profile noise can be paired with a linear count query
   and an affine target.  The displayed sampling term is pulled back to the
   source coordinates, including when either the image or the PSD weight is
   rank deficient. -/
theorem normalizedCategoricalCount_profileRisk_mapLinearScaledNoise_affine_quadratic
    (q : CategoricalParameter d)
    (N : FiniteDimensionalCenteredNoise p)
    {e : ℕ} (B : E d →L[ℝ] E p) (L : E p →L[ℝ] E e) (b : E e)
    (c κ : ℝ)
    (hprofile : ∀ x y : E e, ∀ A : Set (E e), MeasurableSet A →
      ((N.mapLinearNoise L).scaledNoise c).noiseKernel x A ≤
        profileFactor κ (dist x y) *
            ((N.mapLinearNoise L).scaledNoise c).noiseKernel y A +
          profileDefect κ (dist x y))
    (n : ℕ) (W : E e →L[ℝ] E e) (hW : PositiveSemidefinite W)
    (θ : E p) :
    profileRisk
        (((N.mapLinearNoise L).scaledNoise c).toProfileKernel κ hprofile)
        ((iidLaw (categoricalLaw q) n).map
          (fun S => b + L (B (normalizedCategoricalCountVector q n S))))
        (quadraticLoss W (b + L θ)) =
      (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
        ⟪θ - B (normalizedCategoricalCountVector q n S),
          pullbackWeight L W
            (θ - B (normalizedCategoricalCountVector q n S))⟫
        ∂iidLaw (categoricalLaw q) n) +
        ENNReal.ofReal
          (c ^ 2 * N.weightedSecondMoment (pullbackWeight L W)) := by
  have hq : Measurable (fun S : Dataset (Option (Fin d)) n =>
      b + L (B (normalizedCategoricalCountVector q n S))) := by
    fun_prop
  have h := N.profileRisk_mapLinearScaledNoise_quadratic L c κ hprofile
    (iidLaw (categoricalLaw q) n) W hW
    (fun S : Dataset (Option (Fin d)) n =>
      b + L (B (normalizedCategoricalCountVector q n S))) hq (b + L θ)
  have hquad :
      (fun S : Dataset (Option (Fin d)) n => ENNReal.ofReal
        ⟪b + L θ - (b + L (B (normalizedCategoricalCountVector q n S))),
          W (b + L θ - (b + L (B (normalizedCategoricalCountVector q n S))))⟫) =
      (fun S : Dataset (Option (Fin d)) n => ENNReal.ofReal
        ⟪θ - B (normalizedCategoricalCountVector q n S),
          pullbackWeight L W
            (θ - B (normalizedCategoricalCountVector q n S))⟫) := by
    funext S
    have hdiff : b + L θ - (b + L (B (normalizedCategoricalCountVector q n S))) =
        L (θ - B (normalizedCategoricalCountVector q n S)) := by
      rw [map_sub]
      abel
    rw [hdiff, pullbackWeight_quadratic]
  rw [hquad] at h
  exact h

/- The corresponding sequence bridge separates the normalized count error and
   the image-noise energy.  Its assumptions are exactly the finite-risk and
   profile-certificate obligations needed before taking `toReal`. -/
theorem normalizedCategoricalCount_profileRisk_mapLinearScaledNoise_affine_tendsto_of_sampling_noise
    (q : CategoricalParameter d)
    (N : ∀ _n : ℕ, FiniteDimensionalCenteredNoise p)
    {e : ℕ} (B : E d →L[ℝ] E p) (L : E p →L[ℝ] E e) (b : E e)
    (κ : ℝ) (c : ℕ → ℝ)
    (hprofile : ∀ n : ℕ, ∀ x y : E e, ∀ A : Set (E e), MeasurableSet A →
      (((N n).mapLinearNoise L).scaledNoise (c n)).noiseKernel x A ≤
        profileFactor κ (dist x y) *
            (((N n).mapLinearNoise L).scaledNoise (c n)).noiseKernel y A +
          profileDefect κ (dist x y))
    (W : E e →L[ℝ] E e) (hW : PositiveSemidefinite W) (θ : E p)
    (a : ℕ → ℝ) (Cs Cn : ℝ)
    (hfinite : ∀ n : ℕ,
      (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
        ⟪θ - B (normalizedCategoricalCountVector q n S),
          pullbackWeight L W
            (θ - B (normalizedCategoricalCountVector q n S))⟫
        ∂iidLaw (categoricalLaw q) n) ≠ ∞)
    (hsampling : Tendsto
      (fun n : ℕ => a n *
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - B (normalizedCategoricalCountVector q n S),
            pullbackWeight L W
              (θ - B (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n).toReal)
      atTop (𝓝 Cs))
    (hnoise : Tendsto
      (fun n : ℕ => a n * (c n) ^ 2 *
        (N n).weightedSecondMoment (pullbackWeight L W))
      atTop (𝓝 Cn)) :
    Tendsto
      (fun n : ℕ => a n *
        (profileRisk
          ((((N n).mapLinearNoise L).scaledNoise (c n)).toProfileKernel κ
            (hprofile n))
          ((iidLaw (categoricalLaw q) n).map
            (fun S => b + L (B (normalizedCategoricalCountVector q n S))))
          (quadraticLoss W (b + L θ))).toReal)
      atTop (𝓝 (Cs + Cn)) := by
  have hsum : Tendsto
      (fun n : ℕ => a n *
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - B (normalizedCategoricalCountVector q n S),
            pullbackWeight L W
              (θ - B (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n).toReal +
        a n * (c n) ^ 2 *
          (N n).weightedSecondMoment (pullbackWeight L W))
      atTop (𝓝 (Cs + Cn)) := by
    simpa only [mul_add] using hsampling.add hnoise
  have heq : ∀ n : ℕ,
      (profileRisk
          ((((N n).mapLinearNoise L).scaledNoise (c n)).toProfileKernel κ
            (hprofile n))
          ((iidLaw (categoricalLaw q) n).map
            (fun S => b + L (B (normalizedCategoricalCountVector q n S))))
          (quadraticLoss W (b + L θ))).toReal =
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - B (normalizedCategoricalCountVector q n S),
            pullbackWeight L W
              (θ - B (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n).toReal +
          (c n) ^ 2 * (N n).weightedSecondMoment (pullbackWeight L W) := by
    intro n
    have hRisk :=
      normalizedCategoricalCount_profileRisk_mapLinearScaledNoise_affine_quadratic
        q (N n) B L b (c n) κ (hprofile n) n W hW θ
    have hWpb : PositiveSemidefinite (pullbackWeight L W) :=
      pullbackWeight_positiveSemidefinite L hW
    have hnoise_nonneg : 0 ≤ (c n) ^ 2 *
        (N n).weightedSecondMoment (pullbackWeight L W) :=
      mul_nonneg (sq_nonneg _)
        ((N n).weightedSecondMoment_nonneg _ hWpb)
    have hnoise_top :
        ENNReal.ofReal ((c n) ^ 2 *
          (N n).weightedSecondMoment (pullbackWeight L W)) ≠ ∞ :=
      ENNReal.ofReal_ne_top
    have hsum_top :
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - B (normalizedCategoricalCountVector q n S),
            pullbackWeight L W
              (θ - B (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n) +
          ENNReal.ofReal ((c n) ^ 2 *
            (N n).weightedSecondMoment (pullbackWeight L W)) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨hfinite n, hnoise_top⟩
    rw [hRisk, ENNReal.toReal_add (hfinite n) hnoise_top,
      ENNReal.toReal_ofReal hnoise_nonneg]
  apply hsum.congr'
  filter_upwards [] with n
  rw [heq n]
  ring

/-! ## Sequence-level sampling endpoint -/

/-- If the sampling part and the scaled centred-noise energy have separate
limits, the corresponding normalized categorical profile risks have their
sum as the limit.  The output dimension, linear query, noise law, and noise
scale are all finite-dimensional and may vary with the sample size through
`N n` and `c n`.  Finiteness of the sampling integral is retained because it
is needed to pass from the extended risk identity to `toReal`. -/
theorem normalizedCategoricalCount_profileRisk_scaledNoise_tendsto_of_sampling_noise
    (q : CategoricalParameter d)
    (N : ∀ _n : ℕ, FiniteDimensionalCenteredNoise p)
    (L : E d →L[ℝ] E p) (κ : ℝ) (c : ℕ → ℝ)
    (hprofile : ∀ n : ℕ, ∀ x y : E p, ∀ A : Set (E p), MeasurableSet A →
      ((N n).scaledNoise (c n)).noiseKernel x A ≤
        profileFactor κ (dist x y) * ((N n).scaledNoise (c n)).noiseKernel y A +
          profileDefect κ (dist x y))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ : E p)
    (a : ℕ → ℝ) (Cs Cn : ℝ)
    (hfinite : ∀ n : ℕ,
      (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
        ⟪θ - L (normalizedCategoricalCountVector q n S),
          W (θ - L (normalizedCategoricalCountVector q n S))⟫
        ∂iidLaw (categoricalLaw q) n) ≠ ∞)
    (hsampling : Tendsto
      (fun n : ℕ => a n *
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - L (normalizedCategoricalCountVector q n S),
            W (θ - L (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n).toReal)
      atTop (𝓝 Cs))
    (hnoise : Tendsto
      (fun n : ℕ => a n * (c n) ^ 2 *
        (N n).weightedSecondMoment W)
      atTop (𝓝 Cn)) :
    Tendsto
      (fun n : ℕ => a n *
        (profileRisk
          (((N n).scaledNoise (c n)).toProfileKernel κ (hprofile n))
          ((iidLaw (categoricalLaw q) n).map
            (fun S => L (normalizedCategoricalCountVector q n S)))
          (quadraticLoss W θ)).toReal)
      atTop (𝓝 (Cs + Cn)) := by
  have hsum : Tendsto
      (fun n : ℕ => a n *
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - L (normalizedCategoricalCountVector q n S),
            W (θ - L (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n).toReal +
        a n * (c n) ^ 2 * (N n).weightedSecondMoment W)
      atTop (𝓝 (Cs + Cn)) := by
    simpa only [mul_add] using hsampling.add hnoise
  have heq : ∀ n : ℕ,
      (profileRisk
          (((N n).scaledNoise (c n)).toProfileKernel κ (hprofile n))
          ((iidLaw (categoricalLaw q) n).map
            (fun S => L (normalizedCategoricalCountVector q n S)))
          (quadraticLoss W θ)).toReal =
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - L (normalizedCategoricalCountVector q n S),
            W (θ - L (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n).toReal +
          (c n) ^ 2 * (N n).weightedSecondMoment W := by
    intro n
    have hRisk := normalizedCategoricalCount_profileRisk_scaledNoise_quadratic
      q (N n) L (c n) κ (hprofile n) n W hW θ
    have hnoise_nonneg : 0 ≤ (c n) ^ 2 * (N n).weightedSecondMoment W :=
      mul_nonneg (sq_nonneg _) ((N n).weightedSecondMoment_nonneg W hW)
    have hnoise_top :
        ENNReal.ofReal ((c n) ^ 2 * (N n).weightedSecondMoment W) ≠ ∞ :=
      ENNReal.ofReal_ne_top
    have hsum_top :
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - L (normalizedCategoricalCountVector q n S),
            W (θ - L (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n) +
          ENNReal.ofReal ((c n) ^ 2 * (N n).weightedSecondMoment W) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨hfinite n, hnoise_top⟩
    rw [hRisk, ENNReal.toReal_add (hfinite n) hnoise_top,
      ENNReal.toReal_ofReal hnoise_nonneg]
  apply hsum.congr'
  filter_upwards [] with n
  rw [heq n]
  ring

/-! The asymptotic endpoint only needs finite sampling risk after a finite
prefix.  This variant keeps that distinction explicit: exceptional early
indices are ignored by `Tendsto`, while every profile, scaling, PSD weight,
and noise-energy term remains the same as in the pointwise identity above. -/

/-- If the sampling integral is finite eventually, eventual sampling/noise
limits still identify the scaled profile-risk endpoint.  No finite-risk claim
is made for the exceptional initial indices. -/
theorem normalizedCategoricalCount_profileRisk_scaledNoise_tendsto_of_eventually_sampling_noise
    (q : CategoricalParameter d)
    (N : ∀ _n : ℕ, FiniteDimensionalCenteredNoise p)
    (L : E d →L[ℝ] E p) (κ : ℝ) (c : ℕ → ℝ)
    (hprofile : ∀ n : ℕ, ∀ x y : E p, ∀ A : Set (E p), MeasurableSet A →
      ((N n).scaledNoise (c n)).noiseKernel x A ≤
        profileFactor κ (dist x y) * ((N n).scaledNoise (c n)).noiseKernel y A +
          profileDefect κ (dist x y))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (θ : E p)
    (a : ℕ → ℝ) (Cs Cn : ℝ)
    (hfinite : ∀ᶠ n in atTop,
      (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
        ⟪θ - L (normalizedCategoricalCountVector q n S),
          W (θ - L (normalizedCategoricalCountVector q n S))⟫
        ∂iidLaw (categoricalLaw q) n) ≠ ∞)
    (hsampling : Tendsto
      (fun n : ℕ => a n *
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - L (normalizedCategoricalCountVector q n S),
            W (θ - L (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n).toReal)
      atTop (𝓝 Cs))
    (hnoise : Tendsto
      (fun n : ℕ => a n * (c n) ^ 2 *
        (N n).weightedSecondMoment W)
      atTop (𝓝 Cn)) :
    Tendsto
      (fun n : ℕ => a n *
        (profileRisk
          (((N n).scaledNoise (c n)).toProfileKernel κ (hprofile n))
          ((iidLaw (categoricalLaw q) n).map
            (fun S => L (normalizedCategoricalCountVector q n S)))
          (quadraticLoss W θ)).toReal)
      atTop (𝓝 (Cs + Cn)) := by
  have hsum : Tendsto
      (fun n : ℕ => a n *
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - L (normalizedCategoricalCountVector q n S),
            W (θ - L (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n).toReal +
        a n * (c n) ^ 2 * (N n).weightedSecondMoment W)
      atTop (𝓝 (Cs + Cn)) := by
    simpa only [mul_add] using hsampling.add hnoise
  have heq : ∀ᶠ n : ℕ in atTop,
      (profileRisk
          (((N n).scaledNoise (c n)).toProfileKernel κ (hprofile n))
          ((iidLaw (categoricalLaw q) n).map
            (fun S => L (normalizedCategoricalCountVector q n S)))
          (quadraticLoss W θ)).toReal =
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - L (normalizedCategoricalCountVector q n S),
            W (θ - L (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n).toReal +
          (c n) ^ 2 * (N n).weightedSecondMoment W := by
    filter_upwards [hfinite] with n hn
    have hRisk := normalizedCategoricalCount_profileRisk_scaledNoise_quadratic
      q (N n) L (c n) κ (hprofile n) n W hW θ
    have hnoise_nonneg : 0 ≤ (c n) ^ 2 * (N n).weightedSecondMoment W :=
      mul_nonneg (sq_nonneg _) ((N n).weightedSecondMoment_nonneg W hW)
    have hnoise_top :
        ENNReal.ofReal ((c n) ^ 2 * (N n).weightedSecondMoment W) ≠ ∞ :=
      ENNReal.ofReal_ne_top
    have hsum_top :
        (∫⁻ S : Dataset (Option (Fin d)) n, ENNReal.ofReal
          ⟪θ - L (normalizedCategoricalCountVector q n S),
            W (θ - L (normalizedCategoricalCountVector q n S))⟫
          ∂iidLaw (categoricalLaw q) n) +
          ENNReal.ofReal ((c n) ^ 2 *
            (N n).weightedSecondMoment W) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨hn, hnoise_top⟩
    rw [hRisk, ENNReal.toReal_add hn hnoise_top,
      ENNReal.toReal_ofReal hnoise_nonneg]
  apply hsum.congr'
  filter_upwards [heq] with n hn
  rw [hn]
  ring

end FormalDP
