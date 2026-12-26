import FormalDP.Probability.ObservationEncoding
import FormalDP.PrivateStatistics.PublicMinimax

/-!
# Real auxiliary slots for general original records

Preserve the estimator law for every input distribution, even when
record spaces differ within a site. This identifies the minimax
criterion without any nonemptiness or numbering of the sites.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {ρ : ι → ℝ}
    {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    {Y : Type*} [MeasurableSpace Y] {Θ : Type*}
variable {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)]
    [StandardBorelSpace G]
    [∀ t i, StandardBorelSpace (M t i)] [∀ t, StandardBorelSpace (A t)]
    (P : IndexedProtocol G (fun i => ∀ j, D i j) H M A)
    (O : PublicObservation G (IndexedBatch M A))
/-- The same data types with one real value in every auxiliary slot. -/
abbrev RealAuxProtocol {ι : Type*} {n : ι → ℕ}
    (D : (i : ι) → Fin (n i) → Type*) [∀ i j, MeasurableSpace (D i j)] :=
  IndexedProtocol ℝ (fun i => ∀ j, D i j) (fun _ _ => ℝ) (fun _ _ => ℝ) (fun _ => ℝ)
local notation "RealView" => PublicObservation ℝ (fun _ => Batch ι ℝ ℝ)

namespace IndexedEncoding
variable (E : IndexedEncoding G H M A)

theorem observe_divergence (a : RenyiOrder) (x y : RecordData D) :
    renyiDivergence a
      ((E.protocol P).asIndexed.observe (O.recode E.initial E.batch) x)
      ((E.protocol P).asIndexed.observe (O.recode E.initial E.batch) y) =
      renyiDivergence a (P.observe O x) (P.observe O y) := by
  let c := O.encoding E.initial E.batch
  rw [E.observe,E.observe]
  apply le_antisymm
  · exact renyiDivergence_map_le a _ _ _ c.measurable_encode
  · letI (z : RecordData D) : IsProbabilityMeasure ((P.observe O z).map c.encode) :=
      (Measure.isProbabilityMeasure_map_iff c.measurable_encode.aemeasurable).mpr inferInstance
    have h := renyiDivergence_map_le a ((P.observe O x).map c.encode)
      ((P.observe O y).map c.encode) _ c.measurable_decode
    rw [c.map_decode,c.map_decode] at h
    exact h

theorem observe_private_iff :
    IsRecordPrivate ((E.protocol P).asIndexed.observe (O.recode E.initial E.batch)) ρ ↔
      IsRecordPrivate (P.observe O) ρ := by
  simp only [IsRecordPrivate,E.observe_divergence]

end IndexedEncoding

private def nullRealProtocol {ι : Type*} {n : ι → ℕ}
    (D : (i : ι) → Fin (n i) → Type*) [∀ i j, MeasurableSpace (D i j)] :
    RealAuxProtocol D where
  publicLaw := ⟨Measure.dirac 0, inferInstance⟩
  initial _ := Kernel.const _ (Measure.dirac 0)
  initial_markov _ := inferInstance
  localStep _ _ := Kernel.const _ (Measure.dirac (0,0))
  local_markov _ _ := inferInstance
  server _ := Kernel.const _ (Measure.dirac 0)
  server_markov _ := inferInstance

variable [∀ t i, StandardBorelSpace (H t i)]

/-- All public and private auxiliary variables can be chosen real,
leaving each record unchanged and preserving every estimator law. -/
theorem IndexedProtocol.exists_real_observation [Nonempty Y]
    (hs : P.Terminates O) (hp : IsRecordPrivate (P.observe O) ρ)
    (f : O.Output → Y) (hf : Measurable f) :
    ∃ (Q : RealAuxProtocol D) (V : RealView), Q.Terminates V ∧ IsRecordPrivate (Q.observe V) ρ ∧
      ∃ g : V.Output → Y, Measurable g ∧
        ∀ μ : Measure (RecordData D), (μ.bind (Q.observe V)).map g = (μ.bind (P.observe O)).map f := by
  rcases isEmpty_or_nonempty (RecordData D) with he | hne
  · refine ⟨nullRealProtocol D, .finite 0, trivial, fun _ x => isEmptyElim x,
      fun _ => Classical.arbitrary Y, measurable_const, fun μ => ?_⟩
    rw [Measure.eq_zero_of_isEmpty μ]
    simp
  obtain ⟨x⟩ := hne
  letI : ∀ t i, Nonempty (H t i) := P.state_nonempty x
  letI : ∀ t i, Nonempty (M t i) := P.message_nonempty x
  letI : ∀ t, Nonempty (A t) := P.response_nonempty x
  let e := P.realEncoding
  let c := O.encoding e.initial e.batch
  refine ⟨(e.protocol P).asIndexed,O.recode e.initial e.batch,(e.terminates_iff P O).mpr hs,
    (e.observe_private_iff P O).mpr hp, f ∘ c.decode, hf.comp c.measurable_decode, fun μ => ?_⟩
  rw [e.bind_observe, Measure.map_map (hf.comp c.measurable_decode) c.measurable_encode,
    Function.comp_assoc, c.leftInverse.id, Function.comp_id]

variable [NormedAddCommGroup Y] [BorelSpace Y]
    (U : Set Θ) (μ : Θ → ∀ i, Measure (∀ j, D i j)) (ψ : Θ → Y)

/-- Minimax risk when only the auxiliary variables are required to be real. -/
def realPublicRisk (ρ : ι → ℝ) (U : Set Θ) (μ : Θ → ∀ i, Measure (∀ j, D i j)) (ψ : Θ → Y) :=
  ⨅ Q : RealAuxProtocol D, ⨅ V : RealView, ⨅ _ : Q.Terminates V,
    ⨅ _ : IsRecordPrivate (Q.observe V) ρ, ⨅ g : V.Output → Y, ⨅ _ : Measurable g,
    ⨆ θ ∈ U, ∫⁻ v, ENNReal.ofReal (‖g v - ψ θ‖^2) ∂(Measure.pi (μ θ)).bind (Q.observe V)

theorem realPublicRisk_le (hs : P.Terminates O) (hp : IsRecordPrivate (P.observe O) ρ)
    (f : O.Output → Y) (hf : Measurable f) :
    realPublicRisk ρ U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (P.observe O) := by
  obtain ⟨Q,V,ht,hq,g,hg,he⟩ := P.exists_real_observation O hs hp f hf
  refine iInf_le_of_le Q (iInf_le_of_le V (iInf_le_of_le ht
    (iInf_le_of_le hq (iInf_le_of_le g (iInf_le_of_le hg ?_)))))
  refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ hθ ?_
  have hl : Measurable (fun y : Y => ENNReal.ofReal (‖y - ψ θ‖^2)) :=
    (show Continuous (fun y : Y => ‖y - ψ θ‖^2) by fun_prop).measurable.ennreal_ofReal
  rw [← lintegral_map hl hg,he,lintegral_map hl hf]

theorem publicMinimaxRisk_eq_real (ρ : ι → ℝ) :
    publicMinimaxRisk ρ U μ ψ = realPublicRisk ρ U μ ψ := by
  apply le_antisymm
  · exact le_iInf fun Q => le_iInf fun V => le_iInf fun ht => le_iInf fun hp =>
      le_iInf fun g => le_iInf fun hg => publicMinimaxRisk_le_observation U μ ψ Q V ht hp g hg
  exact le_iInf fun R => realPublicRisk_le R.protocol R.observation U μ ψ R.stops R.privacy
    R.read R.measurable

/-- Direct comparison for auxiliary spaces at any universe levels. -/
theorem publicMinimaxRisk_le_arbitrary (hs : P.Terminates O) (hp : IsRecordPrivate (P.observe O) ρ)
    (f : O.Output → Y) (hf : Measurable f) :
    publicMinimaxRisk ρ U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (P.observe O) :=
  (publicMinimaxRisk_eq_real U μ ψ ρ).trans_le (realPublicRisk_le P O U μ ψ hs hp f hf)

end FormalDP
end
