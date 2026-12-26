import FormalDP.Statistics.Decision.Minimax
import FormalDP.PrivateStatistics.FederatedMinimax

/-!
# Measurable transformations of whole records

The raw experiment may reveal more information than the statistician
receives. A measurable, client-specific map acts on each record before
the protocol, preserving every transcript budget even if the image
of a pair of adjacent samples coincides.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol
variable {ι : Type*} [Fintype ι] {X Z : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Z i)]
    {n : ι → ℕ} {ρ : ι → ℝ} (f : ∀ i, Z i → X i) (hf : ∀ i, Measurable (f i))
local notation "Data" => Family (fun i => Dataset (Z i) (n i))

namespace RoundProtocol
variable {G M A : Type*} {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)

def datasetMap (i : ι) (x : Dataset (Z i) (n i)) : Dataset (X i) (n i) :=
  fun j => f i (x j)

include hf in
omit [Fintype ι] in
theorem datasetMap_measurable (n : ι → ℕ) (i : ι) : Measurable (datasetMap (n := n) f i) :=
  Measurable.of_eval fun j => (hf i).comp (measurable_pi_apply j)

def preprocess : RoundProtocol G (fun i => Dataset (Z i) (n i)) H M A where
  publicLaw := P.publicLaw
  null := P.null
  blank := P.blank
  initial i := (P.initial i).comap (fun z => (z.1,datasetMap f i z.2))
    (measurable_fst.prodMk ((datasetMap_measurable f hf n i).comp measurable_snd))
  initial_markov := by intros; infer_instance
  localStep t i := (P.localStep t i).comap (fun z => (z.1,datasetMap f i z.2.1,z.2.2))
    (measurable_fst.prodMk (((datasetMap_measurable f hf n i).comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  local_markov := by intros; infer_instance
  server := P.server
  server_markov := P.server_markov

theorem stateLaw_preprocess (x : Data) (t : ℕ) :
    (P.preprocess f hf).stateLaw x t = P.stateLaw (fun i => datasetMap f i (x i)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stateLaw, stateLaw, ih]
    rfl

theorem publicAt_preprocess (x : Data) (t : ℕ) :
    (P.preprocess f hf).publicAt x t = P.publicAt (fun i => datasetMap f i (x i)) t := by
  rw [publicAt, publicAt, stateLaw_preprocess]

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [StandardBorelSpace M] [StandardBorelSpace A] [Nonempty M] [Nonempty A]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]

theorem releaseLaw_preprocess (x : Data) (T : RoundHorizon) :
    (P.preprocess f hf).releaseLaw x T = P.releaseLaw (fun i => datasetMap f i (x i)) T := by
  cases T with
  | finite t => exact P.publicAt_preprocess f hf x t
  | all =>
      refine (P.preprocess f hf).pathKernel_unique x _ fun t => ?_
      exact (P.pathKernel_take _ t).trans (P.publicAt_preprocess f hf x t).symm

theorem privacy_preprocess (hρ : ∀ i, 0 ≤ ρ i) {t : RoundHorizon} (h : P.IsPrivate t ρ) :
    (P.preprocess f hf).IsPrivate t ρ := by
  intro i x y hxy hrest a
  rw [releaseLaw_preprocess, releaseLaw_preprocess]
  obtain ⟨j,_,hj⟩ := hxy
  by_cases he : f i (x i j) = f i (y i j)
  · have hm : (fun k => datasetMap f k (x k)) = fun k => datasetMap f k (y k) := by
      funext k
      by_cases hk : k = i
      · subst k
        funext l
        by_cases hl : l = j
        · subst l; exact he
        exact congrArg (f i) (hj l hl)
      exact congrArg (datasetMap f k) (hrest k hk)
    rw [hm, renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (lt_trans zero_lt_one a.property).le (hρ i))
  exact h i _ _ ⟨j,he,fun l hl => congrArg (f i) (hj l hl)⟩
    (fun k hk => congrArg (datasetMap f k) (hrest k hk)) a

end RoundProtocol


variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Y : Type*} [MeasurableSpace Y] (hρ : ∀ i, 0 ≤ ρ i)
open RoundProtocol

namespace InteractiveEstimator
variable (P : InteractiveEstimator X n ρ Y)

def preprocess : InteractiveEstimator Z n ρ Y where
  G := P.G
  M := P.M
  A := P.A
  H := P.H
  protocol := P.protocol.preprocess f hf
  rounds := P.rounds
  privacy := P.protocol.privacy_preprocess f hf hρ P.privacy
  read := P.read
  measurable := P.measurable

theorem preprocess_risk [NormedAddCommGroup Y] (μ : (i : ι) → Measure (Dataset (Z i) (n i)))
    [∀ i, IsProbabilityMeasure (μ i)] (y : Y) :
    (P.preprocess f hf hρ).risk μ y = P.risk
      (fun i => (μ i).map (datasetMap f i)) y := by
  let F : Data → Family (fun i => Dataset (X i) (n i)) := fun x i => datasetMap f i (x i)
  have hm : Measurable F := Measurable.of_eval fun i =>
    (datasetMap_measurable f hf n i).comp (measurable_pi_apply i)
  have he : (Measure.pi μ).map F = Measure.pi (fun i => (μ i).map (datasetMap f i)) :=
    Measure.pi_map_pi (μ := μ) (f := datasetMap f)
      (fun i => (datasetMap_measurable f hf n i).aemeasurable)
  have hk : ∀ x, (P.protocol.preprocess f hf).releaseKernel P.rounds x =
      P.protocol.releaseKernel P.rounds (F x) := by
    intro x
    rw [RoundProtocol.releaseKernel_apply, RoundProtocol.releaseKernel_apply, releaseLaw_preprocess]
  unfold risk
  rw [← he, bind_map_input _ _ hm _ (Kernel.measurable _)]
  exact congrArg (fun K => ∫⁻ g, ENNReal.ofReal (‖P.read g - y‖^2) ∂(Measure.pi μ).bind K)
    (funext hk)

end InteractiveEstimator

variable [NormedAddCommGroup Y] {Θ : Type*}

include hf hρ in
theorem federatedMinimaxRisk_preprocess {U : Set Θ} {ψ : Θ → Y}
    {μ : Θ → (i : ι) → Measure (Dataset (Z i) (n i))}
    {ν : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (h : ∀ θ ∈ U, ∀ i, (μ θ i).map (datasetMap f i) = ν θ i) :
    federatedMinimaxRisk n ρ U μ ψ ≤ federatedMinimaxRisk n ρ U ν ψ := by
  refine Minimax.compareOn_same _ _ (fun P => P.preprocess f hf hρ) ?_
  intro P θ hθ
  rw [InteractiveEstimator.preprocess_risk, funext (h θ hθ)]

include hf hρ in
theorem federatedMinimaxRisk_preprocess_iid {U : Set Θ} {ψ : Θ → Y} (n : ι → ℕ)
    {μ : Θ → (i : ι) → Measure (Z i)} {ν : Θ → (i : ι) → Measure (X i)}
    [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (h : ∀ θ ∈ U, ∀ i, (μ θ i).map (f i) = ν θ i) :
    federatedMinimaxRisk (X := Z) n ρ U (fun θ i => iidLaw (μ θ i) (n i)) ψ ≤
      federatedMinimaxRisk (X := X) n ρ U (fun θ i => iidLaw (ν θ i) (n i)) ψ := by
  apply federatedMinimaxRisk_preprocess f hf hρ
  intro θ hθ i
  rw [← h θ hθ i]
  exact Measure.pi_map_pi (μ := fun _ : Fin (n i) => μ θ i) (f := fun _ => f i)
    fun _ => (hf i).aemeasurable

end FormalDP
end
