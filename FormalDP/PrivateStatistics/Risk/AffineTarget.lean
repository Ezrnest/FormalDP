import FormalDP.PrivateStatistics.Risk.Minimax

/-! # Exact finite-sample equivalence for affine targets
Both estimator transformations are deterministic postprocessings. Rank-deficient
maps, singular weights, zero sample size, and infinite risk are retained. -/
noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {n p m : ℕ}

theorem quadraticLoss_affine (B : E p →L[ℝ] E m) (W : E m →L[ℝ] E m)
    (c : E m) (θ z : E p) :
    quadraticLoss W (c+B θ) (c+B z) = quadraticLoss (pullbackWeight B W) θ z := by
  have he : c+B z-(c+B θ) = B (z-θ) := by rw [map_sub]; abel
  unfold quadraticLoss
  rw [he, pullbackWeight_quadratic]

theorem quadraticRisk_affine_postprocess (K : EstimatorKernel X n p) (P : Measure (Dataset X n))
    (B : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (c : E m) (θ : E p) :
    quadraticRisk (K.postprocess (fun z => c+B z) (measurable_const.add B.measurable)) P W (c+B θ) =
      quadraticRisk K P (pullbackWeight B W) θ := by
  rw [quadraticRisk_postprocess]
  simp only [quadraticLoss_affine]
  rfl

/-- A weighted range lift transports every target estimator to a parameter estimator. -/
theorem exists_affine_risk_lift (B : E p →L[ℝ] E m) {W : E m →L[ℝ] E m}
    (hW : PositiveSemidefinite W) (c : E m) :
    ∃ L : E m →L[ℝ] E p, ∀ (K : EstimatorKernel X n m) (P : Measure (Dataset X n)) (θ : E p),
      quadraticRisk (K.postprocess (fun z => L (z-c))
        (L.measurable.comp (measurable_id.sub measurable_const))) P (pullbackWeight B W) θ ≤
        quadraticRisk K P W (c+B θ) := by
  obtain ⟨L, hL⟩ := exists_weighted_range_lift B hW
  refine ⟨L, ?_⟩
  intro K P θ
  rw [quadraticRisk_postprocess]
  unfold quadraticRisk mechanismRisk
  apply lintegral_mono
  intro S
  apply lintegral_mono
  intro z
  apply ENNReal.ofReal_le_ofReal
  have hh := hL (z-c) θ
  have he : z-c-B θ = z-(c+B θ) := by abel
  rwa [he] at hh

/-- Affine-target minimax is exactly parameter minimax with the pullback loss,
over all globally private kernels in both output dimensions. -/
theorem privateMinimaxRisk_affine (P : E p → Measure X) (B : E p →L[ℝ] E m)
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W) (c : E m)
    (n : ℕ) (ρ : ℝ) (T : Set (E p)) :
    privateMinimaxRisk P (fun θ => c+B θ) n ρ W T =
      privateMinimaxRisk P id n ρ (pullbackWeight B W) T := by
  apply le_antisymm
  · apply le_iInf
    intro K
    let f := fun z => c+B z
    have hf : Measurable f := measurable_const.add B.measurable
    calc
      _ ≤ worstCaseQuadraticRisk P (fun θ => c+B θ) (K.val.postprocess f hf) W T :=
        privateMinimaxRisk_le P _ _ (K.property.postprocess K.val f hf) W T
      _ = worstCaseQuadraticRisk P id K.val (pullbackWeight B W) T := by
        unfold worstCaseQuadraticRisk
        apply iSup_congr
        intro θ
        exact quadraticRisk_affine_postprocess K.val (iidLaw (P θ.val) n) B W c θ.val
  · obtain ⟨L, hL⟩ := exists_affine_risk_lift (X := X) (n := n) B hW c
    apply le_iInf
    intro K
    let f := fun z => L (z-c)
    have hf : Measurable f := L.measurable.comp (measurable_id.sub measurable_const)
    calc
      _ ≤ worstCaseQuadraticRisk P id (K.val.postprocess f hf) (pullbackWeight B W) T :=
        privateMinimaxRisk_le P id _ (K.property.postprocess K.val f hf) _ T
      _ ≤ worstCaseQuadraticRisk P (fun θ => c+B θ) K.val W T := by
        apply iSup_mono
        intro θ
        exact hL K.val (iidLaw (P θ.val) n) θ.val

end FormalDP
