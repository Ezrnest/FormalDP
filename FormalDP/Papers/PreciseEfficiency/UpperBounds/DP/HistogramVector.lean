import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramRelease
import FormalDP.Papers.PreciseEfficiency.Setup.DPCalibration
import FormalDP.PrivateStatistics.ProfileRisk
import FormalDP.Privacy.ProfilePullback
import FormalDP.Privacy.ProfileScaling

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramVector

This file records the joint finite histogram interface at the level that is
currently proved.  A profile kernel on the Euclidean count space induces a
dataset mechanism and a count-profile channel by exact pullback along the
count vector.  The privacy theorem exposes the full vector sensitivity
condition; the categorical replacement bound supplies the concrete
`Real.sqrt 2` certificate.  No joint noise law or efficiency statement is
asserted here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

variable {d n : ℕ} {Z : Type*} [MeasurableSpace Z] {κ : ℝ}

/-! ## Count-vector map and exact count-profile factorization -/

/-- The nonbaseline count vector read from an attainable full count profile. -/
def categoricalCountProfileVector :
    DatasetCountProfile (Option (Fin d)) n → E d :=
  fun c => WithLp.toLp 2 (fun i => (c.val (some i) : ℝ))

theorem categoricalCountVector_measurable :
    Measurable (categoricalCountVector (d := d) (n := n)) := by
  exact measurable_of_countable _

/-- The finite histogram profile mechanism after a nonnegative calibration
scale has been applied to the count vector.  This is the paper-level wrapper
for releases of the form `r • H_n`; the profile kernel itself remains
defined on the unscaled Euclidean count space. -/
def categoricalCountVectorScaledProfileMechanism
    (K : ProfileKernel κ (E d) Z) (r : ℝ) :
    Mechanism (Option (Fin d)) Z n :=
  K.mechanism (fun S => r • categoricalCountVector S)
    (categoricalCountVector_measurable.const_smul r)

@[simp] theorem categoricalCountVectorScaledProfileMechanism_apply
    (K : ProfileKernel κ (E d) Z) (r : ℝ)
    (S : Dataset (Option (Fin d)) n) :
    (categoricalCountVectorScaledProfileMechanism (n := n) K r).kernel S =
      K.kernel (r • categoricalCountVector S) := by
  rw [categoricalCountVectorScaledProfileMechanism, ProfileKernel.mechanism_apply]

/-! ## Finite iid risk factorization -/

/-- The scaled count-vector mechanism has exactly the profile risk obtained by
mapping the iid categorical sample law through the same scaled query.  The
identity is purely measure-theoretic, so it does not require integrability or
any particular noise construction. -/
theorem categoricalCountVectorScaledProfileMechanism_iidRisk_eq_profileRisk_map
    (K : ProfileKernel κ (E d) Z) (q : CategoricalParameter d) (r : ℝ)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk
        (categoricalCountVectorScaledProfileMechanism (n := n) K r)
        (iidLaw (categoricalLaw q) n) loss =
      profileRisk K
        ((iidLaw (categoricalLaw q) n).map
          (fun S : Dataset (Option (Fin d)) n =>
            r • categoricalCountVector S)) loss := by
  exact K.mechanismRisk_eq_profileRisk_map
    (fun S : Dataset (Option (Fin d)) n => r • categoricalCountVector S)
    ((categoricalCountVector_measurable (d := d) (n := n)).const_smul r)
    (iidLaw (categoricalLaw q) n) loss hloss

/-- A nonnegative rescaling of the histogram query transports any profile
factor/defect bound at the rescaled sensitivity to record-level DP. -/
theorem isApproxDP_categoricalCountVectorScaledProfileMechanism_of_sensitivity
    (K : ProfileKernel κ (E d) Z) {r γ ε δ : ℝ}
    (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hfactor : profileFactor κ (r * γ) ≤ approxDPFactor ε)
    (hdefect : profileDefect κ (r * γ) ≤ approxDPDefect δ)
    (hSens : ∀ S T : Dataset (Option (Fin d)) n, Adjacent S T →
      dist (categoricalCountVector S) (categoricalCountVector T) ≤ γ) :
    IsApproxDP
      (categoricalCountVectorScaledProfileMechanism (n := n) K r) ε δ := by
  simpa [categoricalCountVectorScaledProfileMechanism] using
    (isApproxDP_of_nonneg_scaled_profileKernel K categoricalCountVector
      categoricalCountVector_measurable r γ ε δ hr hκ hκ1 hSens hfactor hdefect)

theorem categoricalCountProfileVector_measurable :
    Measurable (categoricalCountProfileVector (d := d) (n := n)) := by
  exact measurable_of_countable _

@[simp] theorem categoricalCountProfileVector_dataset
    (S : Dataset (Option (Fin d)) n) :
    categoricalCountProfileVector (datasetCountProfile S) =
      categoricalCountVector S := by
  rfl

/-- The profile channel obtained by evaluating a vector profile kernel on the
attainable count-profile representation. -/
def categoricalCountVectorProfileChannel
    (K : ProfileKernel κ (E d) Z) :
    Kernel (DatasetCountProfile (Option (Fin d)) n) Z :=
  K.kernel.comap categoricalCountProfileVector
    categoricalCountProfileVector_measurable

instance categoricalCountVectorProfileChannel_isMarkov
    (K : ProfileKernel κ (E d) Z) :
    IsMarkovKernel (categoricalCountVectorProfileChannel (n := n) K) := by
  unfold categoricalCountVectorProfileChannel
  infer_instance

@[simp] theorem categoricalCountVectorProfileChannel_apply
    (K : ProfileKernel κ (E d) Z)
    (c : DatasetCountProfile (Option (Fin d)) n) :
    categoricalCountVectorProfileChannel (n := n) K c =
      K.kernel (categoricalCountProfileVector c) := by
  rw [categoricalCountVectorProfileChannel, Kernel.comap_apply]

/-- A profile kernel on Euclidean count space, evaluated at the observed
dataset count vector. -/
def categoricalCountVectorProfileMechanism
    (K : ProfileKernel κ (E d) Z) :
    Mechanism (Option (Fin d)) Z n :=
  K.mechanism categoricalCountVector categoricalCountVector_measurable

@[simp] theorem categoricalCountVectorProfileMechanism_apply
    (K : ProfileKernel κ (E d) Z)
    (S : Dataset (Option (Fin d)) n) :
    (categoricalCountVectorProfileMechanism (n := n) K).kernel S =
      K.kernel (categoricalCountVector S) := by
  rw [categoricalCountVectorProfileMechanism, ProfileKernel.mechanism_apply]

theorem categoricalCountVectorProfileMechanism_kernel_eq_channel
    (K : ProfileKernel κ (E d) Z)
    (S : Dataset (Option (Fin d)) n) :
    (categoricalCountVectorProfileMechanism (n := n) K).kernel S =
      categoricalCountVectorProfileChannel (n := n) K
        (datasetCountProfile S) := by
  rw [categoricalCountVectorProfileMechanism_apply,
    categoricalCountVectorProfileChannel_apply,
    categoricalCountProfileVector_dataset]

/-! ## Sensitivity and the privacy bridge -/

theorem categoricalCountVector_adjacent_norm_le_sqrt_two
    (S T : Dataset (Option (Fin d)) n) (hST : Adjacent S T) :
    ‖categoricalCountVector S - categoricalCountVector T‖ ≤ Real.sqrt 2 := by
  obtain ⟨i, y, hy, rfl⟩ := (adjacent_iff_update S T).mp hST
  simpa [norm_sub_rev] using
    (categoricalCountVector_update_norm_le_sqrt_two S i y)

/-- The vector release is private once its profile factor and defect are
bounded on the exact adjacent count-vector displacement.  This keeps the
joint privacy interface independent of any particular noise construction. -/
theorem isApproxDP_categoricalCountVectorProfileMechanism_of_sensitivity
    (K : ProfileKernel κ (E d) Z) {ε δ η : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hfactor : profileFactor κ η ≤ approxDPFactor ε)
    (hdefect : profileDefect κ η ≤ approxDPDefect δ)
    (hSens : ∀ S T : Dataset (Option (Fin d)) n, Adjacent S T →
      dist (categoricalCountVector S) (categoricalCountVector T) ≤ η) :
    IsApproxDP
      (categoricalCountVectorProfileMechanism (n := n) K) ε δ := by
  apply isApproxDP_of_profileKernel K categoricalCountVector
    categoricalCountVector_measurable
  · intro S T hST
    exact (profileFactor_mono_of_le hκ (hSens S T hST)).trans hfactor
  · intro S T hST
    exact (profileDefect_mono_of_le hκ hκ1 dist_nonneg (hSens S T hST)).trans hdefect

/- The preceding theorem is intentionally parameterized by the profile range;
this specialized form makes the concrete `sqrt 2` histogram sensitivity
available without claiming that a joint vector noise kernel has been built. -/
theorem isApproxDP_categoricalCountVectorProfileMechanism_of_sqrt_two
    (K : ProfileKernel κ (E d) Z) {ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hfactor : profileFactor κ (Real.sqrt 2) ≤ approxDPFactor ε)
    (hdefect : profileDefect κ (Real.sqrt 2) ≤ approxDPDefect δ) :
    IsApproxDP
      (categoricalCountVectorProfileMechanism (n := n) K) ε δ := by
  apply isApproxDP_categoricalCountVectorProfileMechanism_of_sensitivity K
    hκ hκ1 hfactor hdefect
  intro S T hST
  change ‖categoricalCountVector S - categoricalCountVector T‖ ≤ Real.sqrt 2
  exact categoricalCountVector_adjacent_norm_le_sqrt_two S T hST

/-! The calibration layer packages the same sensitivity argument with the
paper's `(κ, ε, δ)` budget, so callers need not repeat the factor/defect
inequalities. -/
theorem isApproxDP_categoricalCountVectorProfileMechanism_of_calibration
    (K : ProfileKernel κ (E d) Z) {ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hSens : ∀ S T : Dataset (Option (Fin d)) n, Adjacent S T →
      dist (categoricalCountVector S) (categoricalCountVector T) ≤
        dpCalibratedEta κ ε δ) :
    IsApproxDP
      (categoricalCountVectorProfileMechanism (n := n) K) ε δ := by
  exact isApproxDP_of_profileKernel_of_calibration K categoricalCountVector
    categoricalCountVector_measurable hκ hκ1 hε hδ hSens

theorem isApproxDP_categoricalCountVectorProfileMechanism_of_calibration_sqrt_two
    (K : ProfileKernel κ (E d) Z) {ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hη : Real.sqrt 2 ≤ dpCalibratedEta κ ε δ) :
    IsApproxDP
      (categoricalCountVectorProfileMechanism (n := n) K) ε δ := by
  apply isApproxDP_categoricalCountVectorProfileMechanism_of_calibration K
    hκ hκ1 hε hδ
  intro S T hST
  exact (categoricalCountVector_adjacent_norm_le_sqrt_two S T hST).trans hη

end FormalDP
end
