import FormalDP.Privacy.IndependentSiteProduct
import FormalDP.PrivateStatistics.FederatedMinimax

/-!
# Bayes lower bounds under parameter-independent mixing

A common prior lower bound, conditional on any value of an auxiliary
variable, survives averaging over the auxiliary variable. In particular
one can freeze ancillary data sets, retaining all original privacy units.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open HiddenProtocol
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Y Θ A : Type*}
    [MeasurableSpace Y] [NormedAddCommGroup Y] [MeasurableSpace Θ] [MeasurableSpace A]

variable {U : Set Θ} {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))} {ψ : Θ → Y}
    {C : ℝ≥0∞} (π₀ : Measure Θ) [IsProbabilityMeasure π₀]

/-- No regularity of the risk as a function of the protocol is required. -/
theorem federatedMinimaxRisk_lower_of_bayes (hU : ∀ᵐ θ ∂π₀, θ ∈ U)
    (h : ∀ P : InteractiveEstimator X n ρ Y, C ≤ ∫⁻ θ, P.risk (μ θ) (ψ θ) ∂π₀) :
    C ≤ federatedMinimaxRisk n ρ U μ ψ := by
  refine le_iInf fun P => (h P).trans ?_
  calc
    _ ≤ ∫⁻ _θ, (⨆ θ ∈ U, P.risk (μ θ) (ψ θ)) ∂π₀ := by
      apply lintegral_mono_ae
      filter_upwards [hU] with θ hθ
      exact le_iSup₂_of_le θ hθ le_rfl
    _ = _ := by simp

variable [BorelSpace Y] [SecondCountableTopology Y]

/-- Measurability of the extended risk on the original histories. -/
theorem InteractiveEstimator.measurable_risk (P : InteractiveEstimator X n ρ Y)
    [∀ θ i, IsProbabilityMeasure (μ θ i)] (hm : ∀ i, Measurable fun θ => μ θ i)
    (hψ : Measurable ψ) : Measurable (fun θ => P.risk (μ θ) (ψ θ)) := by
  let K : Kernel Θ ((i : ι) → Dataset (X i) (n i)) := ⟨_,measurable_pi_probability μ hm⟩
  letI : IsMarkovKernel K := ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (Measure.pi (μ θ)))⟩
  have he : Measurable (fun z : Θ × RoundHorizon.Output P.G (Batch ι P.M P.A) P.rounds =>
      ENNReal.ofReal (‖P.read z.2 - ψ z.1‖^2)) :=
    (((P.measurable.comp measurable_snd).sub (hψ.comp measurable_fst)).norm.pow_const _).ennreal_ofReal
  have h := he.lintegral_kernel_prod_right' (κ := P.protocol.releaseKernel P.rounds ∘ₖ K)
  simp only [Kernel.comp_apply] at h
  exact h

/-- Average the conditional, extended-valued original risk. Only the data
laws are mixed. No transcript randomizations are modified. -/
theorem InteractiveEstimator.mixture_risk (P : InteractiveEstimator X n ρ Y)
    (ν : Measure A) (Q : A → (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ a i, IsProbabilityMeasure (Q a i)] (hm : ∀ i, Measurable fun a => Q a i)
    (R : (i : ι) → Measure (Dataset (X i) (n i)))
    (he : Measure.pi R = ν.bind (fun a => Measure.pi (Q a))) (y : Y) :
    P.risk R y = ∫⁻ a, P.risk (Q a) y ∂ν := by
  let K := P.protocol.releaseKernel P.rounds
  have hf : Measurable (fun g => ENNReal.ofReal (‖P.read g - y‖^2)) :=
    ((P.measurable.sub measurable_const).norm.pow_const _).ennreal_ofReal
  unfold risk
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, he,
    Measure.lintegral_bind (measurable_pi_probability Q hm).aemeasurable
      (hf.lintegral_kernel (κ := K)).aemeasurable]
  apply lintegral_congr
  intro a
  exact (Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable).symm

/-- A common conditional Bayes guarantee is a minimax lower bound for
the mixture. The argument includes infinite risks. -/
theorem federatedMinimaxRisk_lower_of_mixture (hU : ∀ᵐ θ ∂π₀, θ ∈ U)
    (ν : Measure A) [IsProbabilityMeasure ν]
    (Q : Θ → A → (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ θ a i, IsProbabilityMeasure (Q θ a i)]
    (hm : ∀ i, Measurable fun z : Θ × A => Q z.1 z.2 i) (hψ : Measurable ψ)
    (he : ∀ θ ∈ U, Measure.pi (μ θ) = ν.bind (fun a => Measure.pi (Q θ a)))
    (h : ∀ a, ∀ P : InteractiveEstimator X n ρ Y, C ≤ ∫⁻ θ, P.risk (Q θ a) (ψ θ) ∂π₀) :
    C ≤ federatedMinimaxRisk n ρ U μ ψ := by
  refine federatedMinimaxRisk_lower_of_bayes π₀ hU fun P => ?_
  have hme : Measurable (fun z : Θ × A => P.risk (Q z.1 z.2) (ψ z.1)) :=
    P.measurable_risk (μ := fun z : Θ × A => Q z.1 z.2) hm (hψ.comp measurable_fst)
  calc
    C = ∫⁻ _a, C ∂ν := by simp
    _ ≤ ∫⁻ a, ∫⁻ θ, P.risk (Q θ a) (ψ θ) ∂π₀ ∂ν := lintegral_mono fun a => h a P
    _ = ∫⁻ θ, ∫⁻ a, P.risk (Q θ a) (ψ θ) ∂ν ∂π₀ :=
      (lintegral_lintegral_swap (f := fun θ a => P.risk (Q θ a) (ψ θ)) hme.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hU] with θ hθ
      exact (P.mixture_risk ν (Q θ) (fun i => (hm i).comp measurable_prodMk_left)
        (μ θ) (he θ hθ) (ψ θ)).symm

/-- When the joint law of each ancillary site is independent of the
parameter, fix the entire site, including any dependence between its
records. The original classification of records for privacy is unchanged.
The predicate `relevant` selects the sites to keep random. -/
theorem federatedMinimaxRisk_lower_of_ancillary (hU : ∀ᵐ θ ∂π₀, θ ∈ U)
    [∀ θ i, IsProbabilityMeasure (μ θ i)] (hm : ∀ i, Measurable fun θ => μ θ i)
    (hψ : Measurable ψ) (relevant : ι → Prop) [DecidablePred relevant] (θ₀ : Θ)
    (he : ∀ θ ∈ U, ∀ i, ¬ relevant i → μ θ i = μ θ₀ i)
    (h : ∀ x : (i : ι) → Dataset (X i) (n i), ∀ P : InteractiveEstimator X n ρ Y,
      C ≤ ∫⁻ θ, P.risk (fun i => if relevant i then μ θ i else Measure.dirac (x i)) (ψ θ) ∂π₀) :
    C ≤ federatedMinimaxRisk n ρ U μ ψ := by
  let D := fun i => Dataset (X i) (n i)
  let Q (θ : Θ) (x : ∀ i, D i) (i : ι) := if relevant i then μ θ i else Measure.dirac (x i)
  haveI hp : ∀ θ x i, IsProbabilityMeasure (Q θ x i) := by
    intro θ x i
    unfold Q
    split <;> infer_instance
  refine federatedMinimaxRisk_lower_of_mixture π₀ hU (Measure.pi (μ θ₀)) Q ?_ hψ ?_ h
  · intro i
    by_cases h : relevant i
    · simp only [Q, ite_eq_left h]
      exact (hm i).comp measurable_fst
    simp only [Q, ite_eq_right h]
    exact Measure.measurable_dirac.comp ((measurable_pi_apply i).comp measurable_snd)
  intro θ hθ
  let K (i : ι) : Kernel (D i) (D i) := if relevant i then Kernel.const _ (μ θ i) else Kernel.id
  haveI hk : ∀ i, IsMarkovKernel (K i) := by
    intro i
    unfold K
    split <;> infer_instance
  have hK (x : ∀ i, D i) : Measure.pi (Q θ x) = independentSiteKernel K x := by
    change Measure.pi _ = Measure.pi (fun i => K i (x i))
    congr 1
    funext i
    by_cases hi : relevant i <;> simp [Q,K,hi,Kernel.id_apply]
  simp_rw [hK]
  rw [independentSiteKernel_product_bind]
  congr 1
  funext i
  by_cases hi : relevant i
  · rw [show K i = Kernel.const _ (μ θ i) by simp [K,hi]]
    change μ θ i = (μ θ₀ i).bind (fun _ => μ θ i)
    rw [Measure.bind_const, measure_univ, one_smul]
  rw [show K i = Kernel.id by simp [K,hi], he θ hθ i hi]
  exact Measure.bind_dirac.symm

end FormalDP
end
