import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Representation

/-! # Reductions / TwoPoint -/

section

/-! Any statistic separating two sample points linearly recovers every centered score.
This is the structural step for the Bernoulli sampling boundary example. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {d p : ℕ}

/-- Every scalar function on two points is affine in a separating vector statistic. -/
theorem twoPoint_affine_representation (F : Bool → E d) (g : Bool → ℝ)
    (hF : F true ≠ F false) :
    ∃ (u : E d) (c : ℝ), ∀ x, g x = ⟪F x, u⟫ + c := by
  let v := F true - F false
  have hv : v ≠ 0 := sub_ne_zero.mpr hF
  let u := ((g true - g false) / ‖v‖^2) • v
  have he : ⟪F true, u⟫ - ⟪F false, u⟫ = g true - g false := by
    rw [← inner_sub_left]
    change ⟪v, ((g true - g false) / ‖v‖^2) • v⟫ = _
    rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))]
  refine ⟨u, g false - ⟪F false, u⟫, ?_⟩
  intro x
  cases x <;> linarith

variable [MeasurableSpace Bool] {μ : Measure Bool} [IsProbabilityMeasure μ]

/-- Centering removes the affine constant without any full-support assumption. -/
theorem twoPoint_score_recovery (s : Score μ p) (Φ : UnitDiameterStatistic Bool (E d))
    (hΦ : Φ.toFun true ≠ Φ.toFun false) (h : E p) :
    ∃ u : E d, (fun x => ⟪s.toFun x, h⟫) =ᵐ[μ]
      (fun x => ⟪centeredStatistic Φ μ x, u⟫) := by
  obtain ⟨u, c, he⟩ := twoPoint_affine_representation Φ.toFun (fun x => ⟪s.toFun x, h⟫) hΦ
  have hm : ⟪∫ x, Φ.toFun x ∂μ, u⟫ + c = 0 := by
    have hi : Integrable (fun x => ⟪Φ.toFun x, u⟫) μ :=
      ((Φ.memLp μ 2).inner_const (𝕜 := ℝ) u).integrable (by norm_num)
    have hh := score_mean_inner s h
    have hf : (fun x => ⟪s.toFun x, h⟫) = (fun x => ⟪Φ.toFun x, u⟫ + c) := funext he
    rw [hf, integral_add hi (integrable_const c), integral_const] at hh
    have hm' : (∫ x, ⟪Φ.toFun x, u⟫ ∂μ) = ⟪∫ x, Φ.toFun x ∂μ, u⟫ := by
      simpa only [real_inner_comm u] using integral_inner ((Φ.memLp μ 2).integrable (by norm_num)) u
    simpa only [hm', probReal_univ, one_smul] using hh
  refine ⟨u, Filter.Eventually.of_forall fun x => ?_⟩
  dsimp only
  rw [he, centeredStatistic, inner_sub_left]
  linarith

theorem twoPoint_nonconstant_sampling_information (s : Score μ p) (Φ : UnitDiameterStatistic Bool (E d))
    (hΦ : Φ.toFun true ≠ Φ.toFun false) :
    unifiedStatisticInformation s Φ (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
      operatorMatrix p (fisherInformation s) :=
  unifiedStatisticInformation_one_eq_fisher_of_recovery s Φ (twoPoint_score_recovery s Φ hΦ)

theorem twoPoint_constant_sampling_information (s : Score μ p) (Φ : UnitDiameterStatistic Bool (E d))
    (hΦ : Φ.toFun true = Φ.toFun false) :
    unifiedStatisticInformation s Φ (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = 0 := by
  have hf : Φ.toFun = fun _ => Φ.toFun false := by
    funext x
    cases x
    · rfl
    · exact hΦ
  have hA : scoreOperator s Φ.toFun (Φ.memLp μ 2) = 0 := by
    apply ContinuousLinearMap.ext
    intro h
    rw [scoreOperator_apply]
    change (∫ x, ⟪s.toFun x, h⟫ • Φ.toFun x ∂μ) = 0
    calc
      _ = ∫ x, ⟪s.toFun x, h⟫ • Φ.toFun false ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => congrArg (fun z => ⟪s.toFun x, h⟫ • z) (congrFun hf x)
      _ = 0 := by rw [integral_smul_const, score_mean_inner, zero_smul]
  rw [← samplingInformationOperator_matrix]
  simp [samplingInformationOperator, hA]

/-- The only possible sampling generators on a two-point sample space are zero and Fisher. -/
theorem twoPoint_sampling_generators_subset (s : Score μ p) :
    unifiedInformationGenerators s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) ⊆
      {0, operatorMatrix p (fisherInformation s)} := by
  rintro J ⟨d, Φ, rfl⟩
  by_cases hΦ : Φ.toFun true = Φ.toFun false
  · simp [twoPoint_constant_sampling_information s Φ hΦ]
  · simp [twoPoint_nonconstant_sampling_information s Φ hΦ]

/-- Taking the closure creates no additional sampling information values. -/
theorem twoPoint_sampling_region_subset (s : Score μ p) :
    unifiedInformationRegion s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) ⊆
      {0, operatorMatrix p (fisherInformation s)} :=
  closure_minimal (twoPoint_sampling_generators_subset s) (Set.toFinite _).isClosed

variable [DiscreteMeasurableSpace Bool]

/-- A globally measurable diameter-one statistic distinguishing the two inputs. -/
def twoPointIndicator : UnitDiameterStatistic Bool ℝ where
  toFun := fun x => if x then 1 else 0
  measurable_toFun := measurable_of_finite _
  diameter_le := by intro x y; cases x <;> cases y <;> norm_num

theorem twoPoint_fisher_mem_sampling_generators (s : Score μ p) :
    operatorMatrix p (fisherInformation s) ∈
      unifiedInformationGenerators s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) := by
  have hn : twoPointIndicator.euclidean.toFun true ≠ twoPointIndicator.euclidean.toFun false := by
    change (stdOrthonormalBasis ℝ ℝ).repr 1 ≠ (stdOrthonormalBasis ℝ ℝ).repr 0
    exact (stdOrthonormalBasis ℝ ℝ).repr.injective.ne (by norm_num)
  exact ⟨_, twoPointIndicator.euclidean, (twoPoint_nonconstant_sampling_information s _ hn).symm⟩

/-- Exact sampling region for any centered square-integrable score on two discrete points. -/
theorem twoPoint_sampling_region_eq (s : Score μ p) :
    unifiedInformationRegion s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
      {0, operatorMatrix p (fisherInformation s)} := by
  apply Set.Subset.antisymm (twoPoint_sampling_region_subset s)
  intro J hJ
  rcases Set.mem_insert_iff.mp hJ with hz | hI
  · subst J
    exact zero_mem_unifiedInformationRegion s _
  · have he := Set.mem_singleton_iff.mp hI
    subst J
    exact subset_closure (twoPoint_fisher_mem_sampling_generators s)

/-- The midpoint is a missing positive-semidefinite information value. -/
theorem twoPoint_sampling_midpoint_not_mem (s : Score μ p)
    (hI : operatorMatrix p (fisherInformation s) ≠ 0) :
    (1 / 2 : ℝ) • operatorMatrix p (fisherInformation s) ∉
      unifiedInformationRegion s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) := by
  rw [twoPoint_sampling_region_eq]
  intro hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hz | he
  · rcases smul_eq_zero.mp hz with hc | hi
    · norm_num at hc
    · exact hI hi
  · have hz : ((1 / 2 : ℝ) - 1) • operatorMatrix p (fisherInformation s) = 0 := by
      rw [sub_smul, one_smul, he, sub_self]
    rcases smul_eq_zero.mp hz with hc | hi
    · norm_num at hc
    · exact hI hi
/-- Nonzero Fisher information makes the two-point sampling region nonconvex. -/
theorem twoPoint_sampling_region_not_convex (s : Score μ p)
    (hI : operatorMatrix p (fisherInformation s) ≠ 0) :
    ¬ Convex ℝ (unifiedInformationRegion s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) := by
  intro hc
  have hm := hc (zero_mem_unifiedInformationRegion s _)
    (subset_closure (twoPoint_fisher_mem_sampling_generators s))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  apply twoPoint_sampling_midpoint_not_mem s hI
  simpa only [smul_zero, zero_add] using hm

/-- Downward closure also fails at the sampling endpoint. -/
theorem twoPoint_sampling_region_not_downward_closed (s : Score μ p)
    (hI : operatorMatrix p (fisherInformation s) ≠ 0) :
    ¬ (∀ J ∈ unifiedInformationRegion s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1),
      ∀ K : Matrix (Fin p) (Fin p) ℝ, K.PosSemidef → (J - K).PosSemidef →
        K ∈ unifiedInformationRegion s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) := by
  intro hd
  have hF := (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite s)
  have hhalf := hF.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  apply twoPoint_sampling_midpoint_not_mem s hI
  apply hd _ (subset_closure (twoPoint_fisher_mem_sampling_generators s)) _ hhalf
  have he : operatorMatrix p (fisherInformation s) - (1 / 2 : ℝ) • operatorMatrix p (fisherInformation s) =
      (1 / 2 : ℝ) • operatorMatrix p (fisherInformation s) := by module
  rw [he]
  exact hhalf
end FormalDP
end

end
