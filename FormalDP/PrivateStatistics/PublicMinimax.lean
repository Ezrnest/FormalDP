import FormalDP.PrivateStatistics.PublicEstimator
import FormalDP.PrivateStatistics.IndexedStopped
import FormalDP.PrivateStatistics.TerminalPrivacy

/-!
# Equality of the public and fixed-alphabet minimax risks

Every original observation, including the record at an unbounded
and possibly infinite public stopping time, can be compared with the interactive minimax
criterion. Conversely each fixed-alphabet estimator can be read from
an original public observation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {ρ : ι → ℝ}
    {Y : Type*} [MeasurableSpace Y] [NormedAddCommGroup Y] {Θ : Type*}

section
variable {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
variable {G : Type} {H M : ℕ → ι → Type} {A : ℕ → Type}
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)]
    [StandardBorelSpace G] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)] [∀ t, StandardBorelSpace (A t)]

theorem publicMinimaxRisk_le_observation (U : Set Θ) (μ : Θ → ∀ i, Measure (∀ j, D i j))
    (ψ : Θ → Y) (Q : IndexedProtocol G (fun i => ∀ j, D i j) H M A)
    (O : PublicObservation G (IndexedBatch M A)) (hs : Q.Terminates O)
    (hp : IsRecordPrivate (Q.observe O) ρ) (f : O.Output → Y) (hf : Measurable f) :
    publicMinimaxRisk ρ U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (Q.observe O) := by
  let P : PublicEstimator D ρ Y :=
    { G := G, M := M, A := A, H := H, protocol := Q, observation := O,
      stops := hs, privacy := hp, read := f, measurable := hf }
  exact iInf_le (fun R : PublicEstimator D ρ Y => ⨆ θ ∈ U, R.risk (μ θ) (ψ θ)) P

end

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (ψ : Θ → Y)
local notation "Inputs" => (fun i (_ : Fin (n i)) => X i)

section
variable {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)]
    [StandardBorelSpace G] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)] [∀ t, StandardBorelSpace (A t)]
    (Q : IndexedProtocol G (fun i => Dataset (X i) (n i)) H M A)

section
variable [∀ t i, Nonempty (M t i)] [∀ t i, Nonempty (H t i)] [∀ t, Nonempty (A t)]

theorem IndexedProtocol.observed_finite (t : ℕ) :
    Q.publicKernel t = Q.releaseKernel (.finite t) :=
  (Q.publicKernel_eq_history t).trans (Q.history_eq_release _)

theorem IndexedProtocol.observed_path : Q.publicPath = Q.pathKernel :=
  Q.publicPath_eq_history.trans (Q.history_eq_release .all)

theorem IndexedProtocol.observed_stop (S : IndexedStopping G (IndexedBatch M A)) :
    S.release Q.publicPath = Q.stoppedKernel S :=
  (Q.release_eq_history S).trans (Q.stoppedHistory_eq_stopped S)

end

/-- The auxiliary spaces may be in arbitrary universes. If a data tuple
exists, the protocol itself supplies the required nonempty alphabets. -/
theorem federatedMinimaxRisk_le_observation [BorelSpace Y] (hρ : ∀ i, 0 ≤ ρ i)
    (O : PublicObservation G (IndexedBatch M A)) (hs : Q.Terminates O)
    (hp : IsRecordPrivate (D := fun i (_ : Fin (n i)) => X i) (Q.observe O) ρ)
    (f : O.Output → Y) (hf : Measurable f) :
    federatedMinimaxRisk n ρ U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (Q.observe O) := by
  rcases isEmpty_or_nonempty (∀ i, Dataset (X i) (n i)) with he | hne
  · refine iInf_le_of_le (InteractiveEstimator.constant n hρ (0 : Y)) ?_
    refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ hθ ?_
    rw [InteractiveEstimator.risk, Measure.eq_zero_of_isEmpty (Measure.pi (μ θ))]
    simp
  obtain ⟨x⟩ := hne
  letI : ∀ t i, Nonempty (H t i) := Q.state_nonempty x
  letI : ∀ t i, Nonempty (M t i) := Q.message_nonempty x
  letI : ∀ t, Nonempty (A t) := Q.response_nonempty x
  cases O with
  | finite t =>
    have he : Q.observe (.finite t) = Q.releaseKernel (.finite t) := Q.observed_finite t
    rw [he] at hp ⊢
    exact federatedMinimaxRisk_le_indexed Q U μ ψ hp f hf
  | all =>
    have he : Q.observe .all = Q.releaseKernel .all := Q.observed_path
    rw [he] at hp ⊢
    exact federatedMinimaxRisk_le_indexed Q U μ ψ hp f hf
  | stopped S =>
    have he : Q.observe (.stopped S) = Q.stoppedKernel S := Q.observed_stop S
    rw [he] at hp ⊢
    have hu : Q.Stops S := by
      intro y
      rw [← Q.observed_path]
      exact hs y
    exact federatedMinimaxRisk_le_indexed_stopped Q S U μ ψ hu hp f hf
  | terminal S =>
    let c := Q.realEncoding
    let T := c.terminalProtocol Q S
    let r := S.readTerminal c.initial c.batch
    have hr := S.measurable_readTerminal c.initial c.batch
    have hp' : IsRecordPrivate (D := Inputs) T.publicPath ρ :=
      (Q.terminal_private_iff S c).mp hp
    have he : T.publicPath = T.releaseKernel .all := T.observed_path
    rw [he] at hp'
    have hq : T.IsPrivate .all ρ := hp'
    refine (federatedMinimaxRisk_le_indexed (T := .all) T U μ ψ hq (f ∘ r) (hf.comp hr)).trans ?_
    refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ hθ ?_
    have hl := c.terminalPath_loss Q S (Measure.pi (μ θ))
      (fun z => ENNReal.ofReal (‖f z - ψ θ‖^2))
      (((show Continuous (fun z : Y => ‖z - ψ θ‖^2) by fun_prop).measurable.comp hf).ennreal_ofReal)
    rw [← he]
    exact hl.le

end
/-- Every fixed-alphabet estimator is an admissible original protocol,
with exactly the same observation law and readout. -/
theorem publicMinimaxRisk_le_interactive (P : InteractiveEstimator X n ρ Y) :
    publicMinimaxRisk (D := Inputs) ρ U μ ψ ≤ ⨆ θ ∈ U, P.risk (μ θ) (ψ θ) := by
  let Q := P.protocol.asIndexed
  have hp := (P.protocol.asIndexed_private_iff P.rounds ρ).mpr P.privacy
  unfold InteractiveEstimator.risk
  simp_rw [← P.protocol.asIndexed_releaseKernel]
  suffices hh : ∀ (T : RoundHorizon), Q.IsPrivate T ρ →
      ∀ f : RoundHorizon.Output P.G (Batch ι P.M P.A) T → Y, Measurable f →
        publicMinimaxRisk (D := Inputs) ρ U μ ψ ≤
          ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
            ∂(Measure.pi (μ θ)).bind (Q.releaseKernel T) from hh _ hp _ P.measurable
  intro T hp f hf
  unfold IndexedProtocol.IsPrivate at hp
  cases T with
  | finite t =>
    have hu := Q.observed_finite t
    rw [← hu] at hp ⊢
    exact publicMinimaxRisk_le_observation U μ ψ Q (.finite t) trivial hp f hf
  | all =>
    have hu : Q.publicPath = Q.releaseKernel .all := Q.observed_path
    rw [← hu] at hp ⊢
    exact publicMinimaxRisk_le_observation U μ ψ Q .all trivial hp f hf

/-- Adding the actual stops and arbitrary varying private and public
alphabets leaves the full interactive minimax value unchanged. -/
theorem federatedMinimaxRisk_eq_public [BorelSpace Y] (hρ : ∀ i, 0 ≤ ρ i) :
    federatedMinimaxRisk n ρ U μ ψ = publicMinimaxRisk (D := Inputs) ρ U μ ψ := by
  refine le_antisymm (le_iInf fun P => ?_) (le_iInf (publicMinimaxRisk_le_interactive U μ ψ))
  exact federatedMinimaxRisk_le_observation U μ ψ P.protocol hρ P.observation
    P.stops P.privacy P.read P.measurable

/-- Equality with the chapter's minimax criterion after embedding
the records of a given site into a common alphabet. -/
theorem federatedMinimaxRisk_eq_public_encoded [BorelSpace Y] (hρ : ∀ i, 0 ≤ ρ i)
    {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    (ν : Θ → ∀ i, Measure (∀ j, D i j))
    (e : ∀ i j, MeasurableEncoding (D i j) (X i))
    (hm : ∀ θ ∈ U, ∀ i, IsProbabilityMeasure (ν θ i))
    (he : ∀ θ ∈ U, ∀ i, (ν θ i).map (MeasurableEncoding.pi (e i)).encode = μ θ i) :
    federatedMinimaxRisk n ρ U μ ψ = publicMinimaxRisk ρ U ν ψ := by
  rw [federatedMinimaxRisk_eq_public U μ ψ hρ]
  exact (publicMinimaxRisk_encode (X := Inputs) hρ U ν μ ψ e hm he).symm

/-- For independent, possibly nonidentical records it suffices to
verify the observation model one record at a time. Every replacement
is tested on the entire input alphabet, also outside the sampling support. -/
theorem federatedMinimaxRisk_encode_product [BorelSpace Y] (hρ : ∀ i, 0 ≤ ρ i)
    {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    (P : Θ → (i : ι) → Fin (n i) → Measure (X i))
    (Q : Θ → (i : ι) → (j : Fin (n i)) → Measure (D i j))
    (e : ∀ i j, MeasurableEncoding (X i) (D i j))
    (hm : ∀ θ ∈ U, ∀ i j, IsProbabilityMeasure (P θ i j))
    (he : ∀ θ ∈ U, ∀ i j, (P θ i j).map (e i j).encode = Q θ i j) :
    federatedMinimaxRisk (X := X) n ρ U (fun θ i => Measure.pi (P θ i)) ψ =
      publicMinimaxRisk ρ U (fun θ i => Measure.pi (Q θ i)) ψ := by
  rw [federatedMinimaxRisk_eq_public U _ ψ hρ]
  refine publicMinimaxRisk_encode (D := Inputs) hρ U _ _ ψ e ?_ ?_
  · intro θ hθ i
    letI := hm θ hθ i
    exact Measure.pi.instIsProbabilityMeasure _
  · intro θ hθ i
    letI := hm θ hθ i
    exact (MeasurableEncoding.pi_map (e i) (P θ i)).trans
      (congrArg Measure.pi (funext (he θ hθ i)))

end FormalDP
end
