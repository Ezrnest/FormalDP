import FormalDP.PrivateStatistics.SingleSiteVanTrees
import FormalDP.Papers.FederatedVanTrees.Records.SingleSite
import FormalDP.Papers.FederatedVanTrees.Likelihood.LikelihoodTrace
import FormalDP.Statistics.DensityModels.FiniteMixture
import FormalDP.Probability.ConditionalTransport
import FormalDP.Probability.MarkovTrajectory

/-!
# A given single-site likelihood, its matrix allocation and trace risk

The scalar risk bound applies to arbitrary measurable outputs. The matrix
comparison uses the original transcript and one allocation independent of
the readout. Its countable generation hypothesis remains explicit.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Matrix MatrixOrder Matrix.Norms.Elementwise

namespace FormalDP.DominatedSite
noncomputable section
section Likelihood

variable {N p : ℕ} {D : Fin N → Type*} [∀ j, MeasurableSpace (D j)]
    {Y : Type*} [MeasurableSpace Y] {Θ : Set (E p)}
    (F : DominatedSite Θ D) (K : Kernel (∀ j, D j) Y) [IsMarkovKernel K]

/-- Use the given output density and its given reference, without any
change induced by the single-client presentation of the records. -/
def recordLikelihood (ν : Measure Y) (q : E p → Y → ℝ≥0)
    (hm : ∀ θ ∈ Θ, Measurable (q θ))
    (hl : ∀ θ ∈ Θ, ν.withDensity (fun y => (q θ y : ℝ≥0∞)) = (F.law θ).bind K) :
    (recordSite F).Likelihood (recordSiteKernel K) where
  ref := ν
  density := q
  measurable := hm
  law θ hθ := (hl θ hθ).trans (recordSiteKernel_law K F hθ).symm

variable {θ : E p}

theorem recordSite_joint (hθ : θ ∈ Θ) :
    MeasurePreserving (Prod.map (Function.eval ()) id)
      (Measure.pi ((recordSite F).law θ) ⊗ₘ recordSiteKernel K) (F.law θ ⊗ₘ K) := by
  let : ∀ i, IsProbabilityMeasure ((recordSite F).law θ i) := (recordSite F).probability hθ
  refine ⟨(measurable_pi_apply ()).prodMap measurable_id, ?_⟩
  rw [recordSiteKernel, map_compProd_comap,
    (measurePreserving_eval ((recordSite F).law θ) ()).map_eq]
  rfl

theorem recordSite_projection (hθ : θ ∈ Θ)
    (L : (recordSite F).Likelihood (recordSiteKernel K))
    (hi : Integrable (F.gradientSum θ) (F.law θ))
    (hp : let J := F.law θ ⊗ₘ K
          L.score θ ∘ Prod.snd =ᵐ[J] J[F.gradientSum θ ∘ Prod.fst |
            MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›]) :
    L.Projects θ := by
  let : ∀ i, IsProbabilityMeasure ((recordSite F).law θ i) := (recordSite F).probability hθ
  let : IsProbabilityMeasure (F.law θ) := (recordSite F).probability hθ ()
  have hf : MeasurePreserving Prod.fst (F.law θ ⊗ₘ K) (F.law θ) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hπ := recordSite_joint F K hθ
  have h := condExp_pullback hπ measurable_snd.comap_le
    (show Integrable (F.gradientSum θ ∘ Prod.fst) (F.law θ ⊗ₘ K) from
      hf.integrable_comp_of_integrable hi)
  have he : (recordSite F).fullGradient θ =
      F.gradientSum θ ∘ (Function.eval ()) := by
    funext z
    simp only [RecordSample.fullGradient, Fintype.sum_unique]
    rfl
  rw [MeasurableSpace.comap_comp] at h
  unfold RecordSample.Likelihood.Projects
  rw [he]
  exact (hπ.quasiMeasurePreserving.ae_eq_comp hp).trans h

variable [∀ j, Finite (D j)] [∀ j, MeasurableSingletonClass (D j)]

theorem recordSite_regular (hθ : θ ∈ Θ)
    (hc : ∀ j, ∫ y, F.recordGradient θ j y ∂F.recordLaw θ j = 0) :
    (recordSite F).RegularAt θ := by
  let : ∀ i, IsProbabilityMeasure ((recordSite F).law θ i) := (recordSite F).probability hθ
  let : ∀ i j, IsProbabilityMeasure (((recordSite F) i).recordLaw θ j) :=
    fun i j => ((recordSite F) i).probability j θ hθ
  exact ⟨hθ, fun _ _ => Integrable.of_finite, fun _ => hc, fun _ _ => Integrable.of_finite⟩

/-- Raw regularity needs centering on the whole parameter domain. The
supplied likelihood and score projection also include boundary points. -/
theorem recordLikelihood_assumptionOne (π : CompactPrior Θ)
    (L : (recordSite F).Likelihood (recordSiteKernel K))
    (hc : ∀ θ ∈ Θ, ∀ j, ∫ y, F.recordGradient θ j y ∂F.recordLaw θ j = 0)
    (hi : Integrable (fun θ => ‖F.information θ‖) π.law)
    (hd : ∀ θ ∈ Θ, ∀ y, DifferentiableAt ℝ (fun t => (L.density t y : ℝ)) θ)
    (hp : ∀ θ ∈ Θ, let J := F.law θ ⊗ₘ K
          L.score θ ∘ Prod.snd =ᵐ[J] J[F.gradientSum θ ∘ Prod.fst |
            MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›]) :
    L.AssumptionOne π := by
  refine ⟨fun t ht => recordSite_regular F ht (hc t ht), fun _ => hi,
    fun t ht => ae_of_all _ (hd t ht), fun t ht => ?_⟩
  let : IsProbabilityMeasure (F.law t) := (recordSite F).probability ht ()
  exact recordSite_projection F K ht L Integrable.of_finite (hp t ht)

end Likelihood

section Finite
variable {N p : ℕ} {D : Fin N → Type*} [∀ j, MeasurableSpace (D j)]
    [∀ j, Fintype (D j)] [∀ j, StandardBorelSpace (D j)] [∀ j, Nonempty (D j)]
    {Y : Type*} [MeasurableSpace Y] {Θ : Set (E p)}
    (F : DominatedSite Θ D) (K : Kernel (∀ j, D j) Y) [IsMarkovKernel K]

/-- Finite records admit the sum of all conditional output laws as reference. -/
def finiteLikelihood : (recordSite F).Likelihood (recordSiteKernel K) :=
  recordLikelihood F K (∑ x, K x) (fun t => FiniteMixture.density K (F.law t))
    (fun _ _ => FiniteMixture.density_measurable _ _) (fun θ hθ => by
      let : ∀ j, IsProbabilityMeasure (F.recordLaw θ j) := fun j => F.probability j θ hθ
      let : IsProbabilityMeasure (F.law θ) :=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi (F.recordLaw θ)))
      exact FiniteMixture.density_law _ _)

/-- Centering, integrability and the mass derivative identity on the full
parameter set give Assumption 1 for the actual channel. No lower bound on
the individual masses or countability condition on the output is used. -/
theorem finiteLikelihood_assumptionOne (π : CompactPrior Θ)
    (hc : ∀ θ ∈ Θ, ∀ j, ∫ y, F.recordGradient θ j y ∂F.recordLaw θ j = 0)
    (hi : Integrable (fun θ => ‖F.information θ‖) π.law)
    (hd : ∀ θ ∈ Θ, ∀ x, HasGradientAt (fun t => (F.law t).real {x})
      ((F.law θ).real {x} • F.gradientSum θ x) θ) :
    (finiteLikelihood F K).AssumptionOne π := by
  refine recordLikelihood_assumptionOne F K π _ hc hi ?_ ?_
  · intro θ hθ y
    exact (FiniteMixture.density_gradient K F.law (F.gradientSum θ)
      (hd θ hθ) y).hasFDerivAt.differentiableAt
  · intro θ hθ
    let : ∀ j, IsProbabilityMeasure (F.recordLaw θ j) := fun j => F.probability j θ hθ
    let : IsProbabilityMeasure (F.law θ) :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi (F.recordLaw θ)))
    exact FiniteMixture.score_projection K F.law (F.gradientSum θ) (hd θ hθ)

end Finite

section Trace
variable {N p : ℕ} {D : Fin N → Type*} [∀ j, MeasurableSpace (D j)]
    {Y : Type*} [MeasurableSpace Y]
    {Θ : Set (E p)} {ρ : ℝ} (K : Kernel (∀ j, D j) Y) [IsMarkovKernel K]

/-- A supplied likelihood gives the finite-information hypotheses for
the direct scalar bound, even on general measurable spaces. -/
theorem private_trace_of_likelihood (F : DominatedSite Θ D) (π : CompactPrior Θ)
    {L : (recordSite F).Likelihood (recordSiteKernel K)} (h : L.AssumptionOne π)
    (hρ : 0 ≤ ρ) (hK : IsSampleZCDP K ρ) (f : Y → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace +
      ∫ θ, min (Matrix.trace (operatorMatrix p (F.information θ)))
        ((Real.exp (2 * ρ) - 1) * (N : ℝ) * ‖F.information θ‖) ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(F.law θ).bind K ∂π.law :=
  private_trace K F (h.finite ()) π (h.integrable ()) hρ hK f hf

end Trace

variable {p N : ℕ} {ρ : ℝ}

local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

/-- The single-site specialization of the trace bound. -/
theorem trace_inverse_cauchy {S : Mat} (hS : S.PosDef) :
    (p : ℝ)^2 / S.trace ≤ S⁻¹.trace :=
  FormalDP.dim_sq_div_trace_le_trace_inv hS

/-- The raw and private bounds for a feasible, possibly singular, allocation.
The norm is the operator norm of the given raw Fisher map. -/
theorem allocation_trace_bounds {I : E p →L[ℝ] E p} {B : Mat} {t : ℝ}
    (hI : (operatorMatrix p I).PosSemidef)
    (hB : B.PosSemidef) (hc : (1 - B).PosSemidef)
    (hr : ∀ v, ∃ u, operatorMatrix p I *ᵥ u = B *ᵥ v) (ht : B.trace ≤ t) :
    let J := operatorMatrix p I
    let A := CFC.sqrt J * B * CFC.sqrt J
    A.trace ≤ J.trace ∧ A.trace ≤ t * ‖I‖ := by
  intro J A
  have h := (informationAllocation_iff (A := A) hI t).mpr
    ⟨B, hB, (allocation_range_iff hI hB).mpr ⟨hc, hr⟩, ht, rfl⟩
  have ha := clientTraceCap_bound hI h.1 h.2.1 h.2.2
  rw [clientTraceCap, ContinuousLinearEquiv.symm_apply_apply] at ha
  exact (le_min_iff.mp ha).symm

variable {D : Fin N → Type*} [∀ j, MeasurableSpace (D j)]
    [∀ j, StandardBorelSpace (D j)] {Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {Θ : Set (E p)}
    (K : Kernel (∀ j, D j) Y) [IsMarkovKernel K]
    (F : DominatedSite Θ D) (π : CompactPrior Θ)
    {L : (recordSite F).Likelihood (recordSiteKernel K)}
    (h : L.AssumptionOne π) (hρ : 0 ≤ ρ) (hK : IsSampleZCDP K ρ)

include h hρ hK

/-- A common measurable choice of B. Both trace bounds hold everywhere
on the domain, while its Fisher representation is needed only almost
everywhere under the prior. -/
theorem record_matrix_allocation :
    ∃ B : E p → Mat,
      StronglyMeasurable (fun θ : Θ => B θ) ∧
      (∀ θ ∈ Θ, let J := operatorMatrix p (F.information θ)
                let A := CFC.sqrt J * B θ * CFC.sqrt J
                (B θ).PosSemidef ∧ (1 - B θ).PosSemidef ∧
                  (∀ v, ∃ u, J *ᵥ u = B θ *ᵥ v) ∧
                  (B θ).trace ≤ (Real.exp (2 * ρ) - 1) * N ∧
                  A.trace ≤ J.trace ∧
                  A.trace ≤ (Real.exp (2 * ρ) - 1) * N * ‖F.information θ‖) ∧
      ∀ᵐ θ ∂π.law, let J := operatorMatrix p (F.information θ)
                   L.information θ = CFC.sqrt J * B θ * CFC.sqrt J := by
  have ht := recordSiteKernel_private K hK
  have ha := (L.allocation h.finite π h.integrable h.ae_projects (fun _ => hρ) ht).1 ()
  refine ⟨fun θ => (recordSite F).allocation (recordSiteKernel K) h.finite π θ (),
    ha.1, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨hb,hc,hr,htr⟩ := ha.2 θ hθ
    have hI := (recordSite F).info_posSemidef h.finite (h.regular θ hθ) ()
    exact ⟨hb,hc,hr,htr,allocation_trace_bounds (I := F.information θ) hI hb hc hr htr⟩
  · filter_upwards [π.ae_interior] with θ hθ
    have hm := interior_subset hθ
    have he := (L.matrix_contraction h.finite (h.regular θ hm)
      (h.projects θ hm) (fun _ => hρ) ht).1
    rw [Fintype.sum_unique] at he
    exact he.trans ((recordSite F).allocation_site (recordSiteKernel K) h.finite π
      (fun _ => hρ) ht hθ ())

/-- The prior information plus the integrated transcript Fisher matrix.
The same positive definite S works for all measurable estimates, with
the extended Bayes risk of the original kernel. The pointwise minimum
in the denominator is taken before integration. -/
theorem private_trace_matrix :
    let d := π.information.trace +
      ∫ θ, min (Matrix.trace (operatorMatrix p (F.information θ)))
        ((Real.exp (2 * ρ) - 1) * (N : ℝ) * ‖F.information θ‖) ∂π.law
    ∃ S : Mat, S = π.information + (∫ θ, L.information θ ∂π.law) ∧
      S.PosDef ∧ S.trace ≤ d ∧
      (p : ℝ)^2 / d ≤ (p : ℝ)^2 / S.trace ∧ (p : ℝ)^2 / S.trace ≤ S⁻¹.trace ∧
      ∀ f : Y → E p, Measurable f → ENNReal.ofReal S⁻¹.trace ≤
        ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(F.law θ).bind K ∂π.law := by
  intro d
  let S := π.information + ∫ θ, L.information θ ∂π.law
  have hs : S.PosDef := h.total_posDef
  have ht : S.trace ≤ d := by
    obtain ⟨B, _, hb, he⟩ := record_matrix_allocation K F π h hρ hK
    let tr := (Matrix.traceLinearMap (Fin p) ℝ ℝ).toContinuousLinearMap
    have heq : Matrix.trace (∫ θ, L.information θ ∂π.law) =
        ∫ θ, (L.information θ).trace ∂π.law := (tr.integral_comp_comm h.integrable_information).symm
    unfold S
    rw [Matrix.trace_add, heq]
    refine add_le_add le_rfl (integral_mono_ae (tr.integrable_comp h.integrable_information)
      (private_trace_cap_integrable F (h.finite ()) π (h.integrable ()) ρ) ?_)
    filter_upwards [π.concentrated, he] with θ hθ hθ'
    obtain ⟨_, _, _, _, h₁, h₂⟩ := hb θ hθ
    change (L.information θ).trace ≤ _
    rw [hθ']
    exact le_min h₁ h₂
  refine ⟨S, rfl, hs, ht, ?_, trace_inverse_cauchy hs, ?_⟩
  · rcases Nat.eq_zero_or_pos p with hp | hp
    · simp [hp]
    · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
      exact div_le_div_of_nonneg_left (sq_nonneg _) hs.trace_pos ht
  · intro f hf
    refine (h.identity_risk.2 f hf).trans_eq (lintegral_congr_ae ?_)
    filter_upwards [π.concentrated] with θ hθ
    rw [recordSiteKernel_law K F hθ]

end
end FormalDP.DominatedSite
