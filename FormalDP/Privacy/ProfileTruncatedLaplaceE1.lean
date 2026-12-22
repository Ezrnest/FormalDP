import FormalDP.Privacy.ProfilePullback
import FormalDP.Privacy.ProfileTruncatedLaplace
import FormalDP.Probability.ProfileNoise

/-!
# Privacy / ProfileTruncatedLaplaceE1

The scalar canonical truncated-Laplace profile kernel is represented on `E 1`
by the project's measurable coordinate equivalence.  The input coordinate is
pulled back and the scalar output is mapped into `E 1`; the resulting kernel is
identified with the additive noise kernel of `truncatedLaplaceProfileNoise`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

/-- The scalar coordinate of a vector in the one-dimensional Euclidean space. -/
def truncatedLaplaceProfileCoord : E 1 → ℝ :=
  fun x => (euclideanCoordinateEquiv 1).symm x 0

/-- The one-dimensional Euclidean vector with a prescribed scalar coordinate. -/
def truncatedLaplaceProfileEmbed : ℝ → E 1 :=
  fun x => euclideanCoordinateEquiv 1 (fun _ => x)

theorem truncatedLaplaceProfileCoord_measurable :
    Measurable truncatedLaplaceProfileCoord := by
  unfold truncatedLaplaceProfileCoord
  fun_prop

theorem truncatedLaplaceProfileEmbed_measurable :
    Measurable truncatedLaplaceProfileEmbed := by
  unfold truncatedLaplaceProfileEmbed
  fun_prop

@[simp] theorem truncatedLaplaceProfileCoord_embed (x : ℝ) :
    truncatedLaplaceProfileCoord (truncatedLaplaceProfileEmbed x) = x := by
  simp [truncatedLaplaceProfileCoord, truncatedLaplaceProfileEmbed]

@[simp] theorem truncatedLaplaceProfileEmbed_coord (x : E 1) :
    truncatedLaplaceProfileEmbed (truncatedLaplaceProfileCoord x) = x := by
  change euclideanCoordinateEquiv 1
      (fun _ => (euclideanCoordinateEquiv 1).symm x 0) = x
  rw [← (euclideanCoordinateEquiv 1).apply_symm_apply x]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The coordinate equivalence preserves the Euclidean distance in dimension one. -/
theorem truncatedLaplaceProfileCoord_dist (x y : E 1) :
    dist (truncatedLaplaceProfileCoord x) (truncatedLaplaceProfileCoord y) =
      dist x y := by
  rw [Real.dist_eq]
  rw [PiLp.dist_eq_of_L2]
  simp [truncatedLaplaceProfileCoord, euclideanCoordinateEquiv, Real.dist_eq,
    ← Real.sqrt_sq_eq_abs]

/-- The coordinate embedding commutes with scalar translation. -/
theorem truncatedLaplaceProfileEmbed_add (x : E 1) (z : ℝ) :
    truncatedLaplaceProfileEmbed
        (truncatedLaplaceProfileCoord x + z) =
      x + truncatedLaplaceProfileEmbed z := by
  rw [show truncatedLaplaceProfileCoord x + z =
      truncatedLaplaceProfileCoord x +
        truncatedLaplaceProfileCoord (truncatedLaplaceProfileEmbed z) by
        rw [truncatedLaplaceProfileCoord_embed]]
  apply PiLp.ext
  intro i
  fin_cases i
  simp [truncatedLaplaceProfileCoord, truncatedLaplaceProfileEmbed,
    euclideanCoordinateEquiv, PiLp.add_apply]

/-- The canonical scalar profile kernel transported to `E 1`. -/
def truncatedLaplaceProfileKernelE1
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    ProfileKernel κ (E 1) (E 1) :=
  let K := truncatedLaplaceProfileKernel_of_profileRadius hκ hκlt
  (K.pullback truncatedLaplaceProfileCoord
      truncatedLaplaceProfileCoord_measurable hκ.le hκlt.le
      (fun u v => (truncatedLaplaceProfileCoord_dist u v).le)).postprocess
    truncatedLaplaceProfileEmbed truncatedLaplaceProfileEmbed_measurable

@[simp] theorem truncatedLaplaceProfileKernelE1_kernel_apply
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (x : E 1) :
    (truncatedLaplaceProfileKernelE1 hκ hκlt).kernel x =
      Measure.map truncatedLaplaceProfileEmbed
        ((truncatedLaplaceProfileKernel_of_profileRadius hκ hκlt).kernel
          (truncatedLaplaceProfileCoord x)) := by
  unfold truncatedLaplaceProfileKernelE1
  rw [ProfileKernel.postprocess_kernel,
    ProfileKernel.pullback_kernel_apply]

/-- The transported canonical profile kernel is the additive truncated-Laplace
noise kernel on `E 1`. -/
theorem truncatedLaplaceProfileKernelE1_kernel_eq_noise
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    (truncatedLaplaceProfileKernelE1 hκ hκlt).kernel =
      (truncatedLaplaceProfileNoise κ (truncatedLaplaceProfileRadius κ)
        hκ (truncatedLaplaceProfileRadius_pos hκ hκlt)).noiseKernel := by
  apply ProbabilityTheory.Kernel.ext
  intro x
  rw [truncatedLaplaceProfileKernelE1_kernel_apply hκ hκlt x,
    truncatedLaplaceProfileKernel_of_profileRadius_kernel hκ hκlt,
    truncatedLaplaceKernel_apply κ (truncatedLaplaceProfileRadius κ)
      (truncatedLaplaceProfileCoord x) hκ
      (truncatedLaplaceProfileRadius_pos hκ hκlt),
    FiniteDimensionalCenteredNoise.noiseKernel_apply]
  unfold FiniteDimensionalCenteredNoise.translatedLaw
  change Measure.map truncatedLaplaceProfileEmbed
      (Measure.map
        (fun z : ℝ => truncatedLaplaceProfileCoord x + z)
        (truncatedLaplaceLaw κ (truncatedLaplaceProfileRadius κ))) =
    Measure.map (fun z : E 1 => x + z)
      (Measure.map truncatedLaplaceProfileEmbed
        (truncatedLaplaceLaw κ (truncatedLaplaceProfileRadius κ)))
  rw [Measure.map_map truncatedLaplaceProfileEmbed_measurable
      (by fun_prop)]
  rw [Measure.map_map (by fun_prop)
      truncatedLaplaceProfileEmbed_measurable]
  apply Measure.map_congr
  filter_upwards [] with z
  exact truncatedLaplaceProfileEmbed_add x z

/-- The additive noise kernel of the transported canonical candidate satisfies
the same interior profile inequality.  This is the privacy certificate needed
by the generic finite-dimensional noise adapter; the kernel identification
above keeps the proof at the concrete `E 1` representation. -/
theorem truncatedLaplaceProfileNoise_profile
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    ∀ x y : E 1, ∀ A : Set (E 1), MeasurableSet A →
      (truncatedLaplaceProfileNoise κ (truncatedLaplaceProfileRadius κ) hκ
        (truncatedLaplaceProfileRadius_pos hκ hκlt)).noiseKernel x A ≤
        profileFactor κ (dist x y) *
            (truncatedLaplaceProfileNoise κ (truncatedLaplaceProfileRadius κ) hκ
              (truncatedLaplaceProfileRadius_pos hκ hκlt)).noiseKernel y A +
          profileDefect κ (dist x y) := by
  intro x y A hA
  have hK := (truncatedLaplaceProfileKernelE1 hκ hκlt).profile x y A hA
  rw [truncatedLaplaceProfileKernelE1_kernel_eq_noise hκ hκlt] at hK
  exact hK

/-! ## The manuscript's smaller interior radius -/

/- The two-step scalar profile construction also transports through the same
coordinate equivalence.  This version is kept separate from the canonical
profile-radius kernel because the two radii have different second moments. -/
def truncatedLaplaceInteriorProfileKernelE1
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    ProfileKernel κ (E 1) (E 1) :=
  let K := truncatedLaplaceProfileKernel_of_interior_radius hκ hκlt
  (K.pullback truncatedLaplaceProfileCoord
      truncatedLaplaceProfileCoord_measurable hκ.le hκlt.le
      (fun u v => (truncatedLaplaceProfileCoord_dist u v).le)).postprocess
    truncatedLaplaceProfileEmbed truncatedLaplaceProfileEmbed_measurable

@[simp] theorem truncatedLaplaceInteriorProfileKernelE1_kernel_apply
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (x : E 1) :
    (truncatedLaplaceInteriorProfileKernelE1 hκ hκlt).kernel x =
      Measure.map truncatedLaplaceProfileEmbed
        ((truncatedLaplaceProfileKernel_of_interior_radius hκ hκlt).kernel
          (truncatedLaplaceProfileCoord x)) := by
  unfold truncatedLaplaceInteriorProfileKernelE1
  rw [ProfileKernel.postprocess_kernel,
    ProfileKernel.pullback_kernel_apply]

theorem truncatedLaplaceInteriorProfileKernelE1_kernel_eq_noise
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    (truncatedLaplaceInteriorProfileKernelE1 hκ hκlt).kernel =
      (truncatedLaplaceProfileNoise κ
        (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ (by
          have hden : 0 < 2 * (1 - κ) := by linarith
          have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
          have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
            Real.log_pos (by linarith)
          exact div_pos hlog hκ)).noiseKernel := by
  have hL : 0 < Real.log (1 + κ / (2 * (1 - κ))) / κ := by
    have hden : 0 < 2 * (1 - κ) := by linarith
    have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
    have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
      Real.log_pos (by linarith)
    exact div_pos hlog hκ
  apply ProbabilityTheory.Kernel.ext
  intro x
  rw [truncatedLaplaceInteriorProfileKernelE1_kernel_apply hκ hκlt x,
    show (truncatedLaplaceProfileKernel_of_interior_radius hκ hκlt).kernel
        (truncatedLaplaceProfileCoord x) =
      truncatedLaplaceKernel κ
        (Real.log (1 + κ / (2 * (1 - κ))) / κ)
        (truncatedLaplaceProfileCoord x) by rfl,
    truncatedLaplaceKernel_apply κ
      (Real.log (1 + κ / (2 * (1 - κ))) / κ)
      (truncatedLaplaceProfileCoord x) hκ hL,
    FiniteDimensionalCenteredNoise.noiseKernel_apply]
  unfold FiniteDimensionalCenteredNoise.translatedLaw
  change Measure.map truncatedLaplaceProfileEmbed
      (Measure.map
        (fun z : ℝ => truncatedLaplaceProfileCoord x + z)
        (truncatedLaplaceLaw κ
          (Real.log (1 + κ / (2 * (1 - κ))) / κ))) =
    Measure.map (fun z : E 1 => x + z)
      (Measure.map truncatedLaplaceProfileEmbed
        (truncatedLaplaceLaw κ
          (Real.log (1 + κ / (2 * (1 - κ))) / κ)))
  rw [Measure.map_map truncatedLaplaceProfileEmbed_measurable
      (by fun_prop),
    Measure.map_map (by fun_prop) truncatedLaplaceProfileEmbed_measurable]
  apply Measure.map_congr
  filter_upwards [] with z
  exact truncatedLaplaceProfileEmbed_add x z

theorem truncatedLaplaceInteriorProfileNoise_profile
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    ∀ x y : E 1, ∀ A : Set (E 1), MeasurableSet A →
      (truncatedLaplaceProfileNoise κ
        (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ (by
          have hden : 0 < 2 * (1 - κ) := by linarith
          have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
          have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
            Real.log_pos (by linarith)
          exact div_pos hlog hκ)).noiseKernel x A ≤
        profileFactor κ (dist x y) *
            (truncatedLaplaceProfileNoise κ
              (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ (by
                have hden : 0 < 2 * (1 - κ) := by linarith
                have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
                have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
                  Real.log_pos (by linarith)
                exact div_pos hlog hκ)).noiseKernel y A +
          profileDefect κ (dist x y) := by
  intro x y A hA
  have hK := (truncatedLaplaceInteriorProfileKernelE1 hκ hκlt).profile x y A hA
  rw [truncatedLaplaceInteriorProfileKernelE1_kernel_eq_noise hκ hκlt] at hK
  exact hK

end FormalDP
