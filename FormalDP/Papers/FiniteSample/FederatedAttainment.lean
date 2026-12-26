import FormalDP.PrivateStatistics.FederatedParallel
import FormalDP.Papers.FiniteSample.FederatedRates

/-! Attainment in the actual public protocol class by one exchange of local releases. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {X : ι → Type} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {Θ : Type v}

/-- A genuine single-exchange public protocol with a uniform squared-risk
bound. Its seeds and local message spaces may be chosen for the release. -/
def FederatedParallelAttainable (laws : Θ → (i : ι) → Measure (Dataset (X i) (n i)))
    (target : Θ → ℝ) (ε δ : ι → ℝ) (r : ℝ) : Prop :=
  ∃ (Seed Y : ι → Type) (ms : ∀ i, MeasurableSpace (Seed i)) (my : ∀ i, MeasurableSpace (Y i)),
    letI := ms
    letI := my
    ∃ (order : ι ≃ Fin (Fintype.card ι)) (tail : ι) (base : ∀ i, Y i)
      (seed : ∀ i, ProbabilityMeasure (Seed i))
      (send : ∀ i, Dataset (X i) (n i) × Seed i → Y i)
      (hm : ∀ i, Measurable (send i))
      (g : (∀ i, Y i) → ℝ),
      Measurable g ∧
      (FederatedProtocol.parallel order tail base seed send hm).IsPrivate ε δ ∧
      ∀ t, (FederatedProtocol.parallel order tail base seed send hm).readoutRisk (laws t)
        (g ∘ FederatedProtocol.parallelDecoder order) (target t) ≤ ENNReal.ofReal r

omit [MeasurableSingletonClass ι] in
/-- Increasing a verified uniform risk bound preserves the witness. -/
theorem federatedParallelAttainable_mono
    (laws : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (target : Θ → ℝ) (ε δ : ι → ℝ) :
    Monotone (FederatedParallelAttainable laws target ε δ) := by
  intro r r' h
  rintro ⟨Seed, Y, ms, my, order, tail, base, seed, send, hm, g, hg, hP, hr⟩
  exact ⟨Seed, Y, ms, my, order, tail, base, seed, send, hm, g, hg, hP,
    fun t => (hr t).trans (ENNReal.ofReal_le_ofReal h)⟩

/-- A private local release family with a uniform squared-error bound under
its product output law realizes the same bound on the complete transcript. -/
theorem federatedParallelAttainable_of_local [Nonempty ι]
    (laws : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (target : Θ → ℝ)
    [∀ t i, IsProbabilityMeasure (laws t i)] (ε δ : ι → ℝ)
    {Seed Y : ι → Type} [∀ i, MeasurableSpace (Seed i)] [∀ i, MeasurableSpace (Y i)]
    (base : ∀ i, Y i) (seed : ∀ i, ProbabilityMeasure (Seed i))
    (send : ∀ i, Dataset (X i) (n i) × Seed i → Y i) (hm : ∀ i, Measurable (send i))
    (g : (∀ i, Y i) → ℝ) (hg : Measurable g) (r : ℝ)
    (hP : ∀ i, IsApproxDPKernel (FederatedProtocol.parallelLocalKernel seed send hm i)
      Adjacent (ε i) (δ i))
    (hR : ∀ t,
      let law : Measure (∀ i, Y i) := Measure.pi fun i => (laws t i).bind
        (FederatedProtocol.parallelLocalKernel seed send hm i)
      Integrable (fun y => (g y - target t)^2) law ∧
        (∫ y, (g y - target t)^2 ∂law) ≤ r) :
    FederatedParallelAttainable laws target ε δ r := by
  classical
  let order := Fintype.equivFin ι
  let tail : ι := Classical.choice inferInstance
  refine ⟨Seed, Y, inferInstance, inferInstance, order, tail, base, seed, send, hm, g, hg,
    FederatedProtocol.parallel_isPrivate order tail base seed send hm hP, ?_⟩
  intro t
  rw [FederatedProtocol.parallel_readoutRisk _ _ _ _ _ _ _ _ hg]
  have h : (fun y => metricSquaredLoss (target t) (g y)) =
      fun y => ENNReal.ofReal ((g y - target t)^2) := by
    funext y
    rw [metricSquaredLoss, Real.dist_eq, sq_abs]
  rw [h, ← ofReal_integral_eq_lintegral_ofReal (hR t).1 (ae_of_all _ (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hR t).2

/-- The center report has the squared interval-radius risk for any protocol
budgets, including two vanishing budget vectors. -/
theorem federatedParallelAttainable_center [Nonempty ι]
    (laws : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (target : Θ → ℝ)
    [∀ t i, IsProbabilityMeasure (laws t i)] (ε δ : ι → ℝ)
    (hε : ∀ i, 0 ≤ ε i)
    (center h : ℝ) (ht : ∀ t, target t ∈ Set.Icc (center - h) (center + h)) :
    FederatedParallelAttainable laws target ε δ (h ^ 2) := by
  let seed (i : ι) : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩
  let send (i : ι) (_ : Dataset (X i) (n i) × Unit) := ()
  have hsend (i : ι) : Measurable (send i) := measurable_const
  refine federatedParallelAttainable_of_local laws target ε δ (fun _ => ()) seed send hsend
    (fun _ => center) measurable_const _ ?_ ?_
  · intro i s t _ B hB
    have he : FederatedProtocol.parallelLocalKernel seed send hsend i s =
        FederatedProtocol.parallelLocalKernel seed send hsend i t := by
      rw [FederatedProtocol.parallelLocalKernel_apply, FederatedProtocol.parallelLocalKernel_apply]
    rw [he]
    have hmul := mul_le_mul_left (approxDPFactor_ge_one (hε i))
      (FederatedProtocol.parallelLocalKernel seed send hsend i t B)
    rw [one_mul] at hmul
    exact hmul.trans (le_add_of_nonneg_right bot_le)
  · intro t
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    have hh : 0 ≤ h := by linarith [(ht t).1, (ht t).2]
    have he : |center - target t| ≤ h := abs_le.2 ⟨by linarith [(ht t).2], by linarith [(ht t).1]⟩
    rw [← sq_abs (center - target t)]
    exact (sq_le_sq₀ (abs_nonneg _) hh).2 he

section BranchSelection

omit [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Combine the center, multiplicative and additive attainable bounds.
The chosen branch depends on the interval and public budget profile only. -/
theorem federatedUpper_from_branch_bounds (A : ℝ → Prop)
    (hmono : Monotone A) (b w a : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (h Cp Ca : ℝ) (hh : 0 ≤ h)
    (hZero : A (h ^ 2))
    (hPure : (0 < ∑ i, b i) → A (Cp * min (h ^ 2) ((∑ i, b i)⁻¹)))
    (hAdd : ∀ r > 0, federatedRateProfile 0 w a r = 1 → A (Ca * min (h ^ 2) (r ^ 2))) :
    A (4 * max 1 (max Cp Ca) * federatedCappedRadius b w a h ^ 2) := by
  let C := max 1 (max Cp Ca)
  let Rp := federatedCappedRadius b 0 0 h
  let Ra := federatedCappedRadius 0 w a h
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : Cp ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCa : Ca ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hp : A (C * Rp ^ 2) := by
    have he := federatedCappedRadius_quadratic_sq b hb h hh
    change Rp ^ 2 = _ at he
    by_cases hz : (∑ i, b i) = 0
    · rw [he, ite_eq_left hz]
      exact hmono (by simpa using mul_le_mul_of_nonneg_right hC (sq_nonneg h)) hZero
    rw [he, ite_eq_right hz]
    have hp : 0 < ∑ i, b i := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hb i) (Ne.symm hz)
    exact hmono (mul_le_mul_of_nonneg_right hCp
      (le_min (sq_nonneg _) (inv_nonneg.2 hp.le))) (hPure hp)
  have hd : A (C * Ra ^ 2) := by
    by_cases hz : federatedRateThreshold (0 : ι → ℝ) w a = ⊤
    · have he : Ra = h := by
        unfold Ra federatedCappedRadius
        rw [hz, min_eq_left le_top, ENNReal.toReal_ofReal hh]
      rw [he]
      exact hmono (by simpa using mul_le_mul_of_nonneg_right hC (sq_nonneg h)) hZero
    obtain ⟨r, hr, hroot, ht⟩ :=
      exists_federatedRateThreshold_root_of_finite 0 w a (fun _ => le_rfl) hw hz
    have he := federatedCappedRadius_sq_of_threshold_eq (0 : ι → ℝ) w a hr.le hh ht
    change Ra ^ 2 = _ at he
    rw [he]
    exact hmono (mul_le_mul_of_nonneg_right hCa (le_min (sq_nonneg _) (sq_nonneg _)))
      (hAdd r hr hroot)
  have haux : A (C * min (Rp ^ 2) (Ra ^ 2)) := by
    rcases le_total (Rp ^ 2) (Ra ^ 2) with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  have hbound := (federatedCappedRadius_sq_combined b w a hb hw ha h).1
  apply hmono _ haux
  convert mul_le_mul_of_nonneg_left hbound (zero_le_one.trans hC) using 1
  ring

end BranchSelection

/-- A measurable decoding of the local report vector preserves the moments
of the released experiment used by the estimator. -/
theorem federatedParallelAttainable_of_decoded [Nonempty ι]
    (laws : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (target : Θ → ℝ)
    [∀ t i, IsProbabilityMeasure (laws t i)] (ε δ : ι → ℝ)
    {Seed Y : ι → Type} [∀ i, MeasurableSpace (Seed i)] [∀ i, MeasurableSpace (Y i)]
    (base : ∀ i, Y i) (seed : ∀ i, ProbabilityMeasure (Seed i))
    (send : ∀ i, Dataset (X i) (n i) × Seed i → Y i) (hm : ∀ i, Measurable (send i))
    (hP : ∀ i, IsApproxDPKernel (FederatedProtocol.parallelLocalKernel seed send hm i)
      Adjacent (ε i) (δ i))
    {W : Type*} [MeasurableSpace W] (μ : Θ → Measure W)
    (dec : ((i : ι) → Y i) → W) (hd : Measurable dec)
    (hLaw : ∀ t, (Measure.pi (fun i => (laws t i).bind
      (FederatedProtocol.parallelLocalKernel seed send hm i))).map dec = μ t)
    (g : W → ℝ) (hg : Measurable g) (r : ℝ)
    (hR : ∀ t, Integrable (fun y => (g y - target t)^2) (μ t) ∧
      (∫ y, (g y - target t)^2 ∂μ t) ≤ r) :
    FederatedParallelAttainable laws target ε δ r := by
  refine federatedParallelAttainable_of_local laws target ε δ base seed send hm (g ∘ dec) (hg.comp hd)
    r hP fun t => ?_
  have hG : Measurable (fun y : W => (g y - target t)^2) := by fun_prop
  have hI := (hR t).1
  have hbound := (hR t).2
  rw [← hLaw t] at hI hbound
  refine ⟨(integrable_map_measure hG.aestronglyMeasurable hd.aemeasurable).1 hI, ?_⟩
  rw [integral_map hd.aemeasurable hG.aestronglyMeasurable] at hbound
  exact hbound

end FormalDP
end
