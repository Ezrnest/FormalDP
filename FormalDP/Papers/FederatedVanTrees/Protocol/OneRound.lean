import FormalDP.PrivateStatistics.FederatedMinimax
import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease
import FormalDP.Privacy.IndependentSiteProduct
import FormalDP.Papers.FederatedVanTrees.Protocol.ProtocolExamples

/-!
# One simultaneous private message per client

The independent product of the site releases is the exact readout law
of an admissible one-round protocol. This supplies upper bounds for the
same class of estimators used in the minimax lower bounds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol
namespace OneRound

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {M : Type} [MeasurableSpace M] [StandardBorelSpace M]
    [Inhabited M] (K : ∀ i, Mechanism (X i) M (n i)) (hk : ∀ i, IsZCDP (K i) (ρ i))
local notation "Data" => Family (fun i => Dataset (X i) (n i))
local notation "Hist" => History Unit (Batch ι M Unit)

def protocol : RoundProtocol Unit (fun i => Dataset (X i) (n i)) (fun _ => Unit) M Unit :=
  RoundProtocol.withoutHistory ⟨Measure.dirac (), inferInstance⟩ default ()
    (fun _ i => (K i).kernel.comap Prod.snd measurable_snd)
    (fun _ => Kernel.const _ (Measure.dirac ()))

omit [Fintype ι] [StandardBorelSpace M] in
theorem message (t : ℕ) (i : ι) (g : Hist t) (x : Dataset (X i) (n i)) :
    ((protocol K).message t i g).kernel x = (K i).kernel x := by
  exact RoundProtocol.withoutHistory_message (X := X) (n := n)
    ⟨Measure.dirac (), inferInstance⟩ default ()
    (fun _ i => (K i).kernel.comap Prod.snd measurable_snd)
    (fun _ => Kernel.const _ (Measure.dirac ())) t i g x

omit [StandardBorelSpace M] in
include hk in
theorem privacy : (protocol K).IsZCDP 1 ρ := by
  have hb : (protocol K).LocalBudgets 1 (fun _ i => ρ i) := by
    intro t _ i x
    filter_upwards [] with g
    intro d d' hd a
    rw [message, message]
    exact hk i d d' hd a
  simpa using (protocol K).roundwise_zcdp 1 _ hb

def read (g : Hist 1) : ι → M := (g.2 0).1

omit [Fintype ι] [Inhabited M] [StandardBorelSpace M] in
theorem measurable_read : Measurable (read (ι := ι) (M := M)) := by unfold read; fun_prop

private theorem bind_constant {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) [IsProbabilityMeasure μ] (ν : Measure V) :
    μ.bind (fun _ => ν) = ν := by
  ext s hs
  rw [Measure.bind_apply hs measurable_const.aemeasurable]
  simp

omit [StandardBorelSpace M] in
theorem message_law (x : Data) :
    ((protocol K).publicAt x 1).map read = Measure.pi (fun i => (K i).kernel (x i)) := by
  let P := protocol K
  let f : Configuration Unit (Batch ι M Unit) (fun _ : ι => Unit) 1 → ι → M := read ∘ Prod.fst
  have hf : Measurable f := measurable_read.comp measurable_fst
  change ((P.stateLaw x (0+1)).map Prod.fst).map read = _
  rw [Measure.map_map measurable_read measurable_fst, RoundProtocol.stateLaw,
    map_bind_output _ _ (Kernel.measurable _) _ hf]
  refine Eq.trans ?_ (bind_constant (P.stateLaw x 0) _)
  refine congrArg (Measure.bind _) (funext fun s => ?_)
  have hr := (P.finishKernel 0).measurable.comp (measurable_prodMk_left (x := s))
  change Measurable (fun r => P.finishKernel 0 (s,r)) at hr
  simp only [P.finishKernel_apply] at hr
  rw [P.step_apply x 0 s, map_bind_output (P.drawKernel x 0 s) _ hr _ hf]
  let pick : Draws M (fun _ : ι => Unit) → ι → M := fun r i => (r i).1
  have hp : Measurable pick := by unfold pick; fun_prop
  have he (r : Draws M (fun _ : ι => Unit)) :
      ((P.response s r).map (RoundProtocol.finish s r)).map f = Measure.dirac (pick r) := by
    have hg : Measurable (RoundProtocol.finish s r) :=
      RoundProtocol.measurable_finish.comp (measurable_prodMk_left (x := (s,r)))
    rw [Measure.map_map hf hg, show f ∘ RoundProtocol.finish s r = (fun _ => pick r) from
      funext (fun _ => rfl), Measure.map_const]
    simp
  simp_rw [he]
  rw [Measure.bind_dirac_eq_map _ hp]
  let m := fun i => P.localStep 0 i (s.1, x i, s.2 i)
  have he' (i : ι) : (m i).map Prod.fst = (K i).kernel (x i) := by
    unfold m
    rw [P.localStep_eq, Measure.map_map measurable_fst (by fun_prop),
      show Prod.fst ∘ (fun y : M => (y, (default : Unit))) = id from rfl, Measure.map_id]
    exact message K _ _ _ _
  letI (i : ι) : SigmaFinite ((m i).map Prod.fst) := by rw [he']; infer_instance
  exact (Measure.pi_map_pi (μ := m) (f := fun _ => Prod.fst)
    (fun _ => measurable_fst.aemeasurable)).trans (congrArg Measure.pi (funext he'))

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Y : Type*} [MeasurableSpace Y] (T : (ι → M) → Y) (hT : Measurable T)

def estimator : InteractiveEstimator X n ρ Y where
  G := Unit
  M := M
  A := Unit
  H := fun _ => Unit
  protocol := protocol K
  rounds := .finite 1
  privacy := privacy K hk
  read := T ∘ read
  measurable := hT.comp measurable_read

theorem risk [NormedAddCommGroup Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (μ i)] (y : Y) :
    (estimator K hk T hT).risk μ y = ∫⁻ m, ENNReal.ofReal (‖T m - y‖^2)
      ∂Measure.pi (fun i => (μ i).bind (K i).kernel) := by
  have he : ((Measure.pi μ).bind ((protocol K).publicKernel 1)).map read =
      Measure.pi (fun i => (μ i).bind (K i).kernel) := by
    rw [map_bind_output _ _ (Kernel.measurable _) _ measurable_read,
      ← independentSiteKernel_product_bind (fun i => (K i).kernel) μ]
    refine congrArg (Measure.bind _) (funext fun x => ?_)
    rw [RoundProtocol.publicKernel_apply, message_law]
    rfl
  have hm : Measurable (fun m => ENNReal.ofReal (‖T m - y‖^2)) :=
    ((hT.sub measurable_const).norm.pow_const _).ennreal_ofReal
  rw [← he, lintegral_map hm measurable_read]
  rfl

/-- Witness that a single private message in M from each client, followed
by one measurable readout, has the stated uniform risk on the original
public history. The witness includes the local mechanisms, their privacy
proofs and the readout, also when the bound is zero. -/
def Achieves (M : Type) [MeasurableSpace M] [StandardBorelSpace M] [Inhabited M]
    {Θ : Type*} [NormedAddCommGroup Y] (n : ι → ℕ) (ρ : ι → ℝ)
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (ψ : Θ → Y)
    (C : ℝ≥0∞) : Prop :=
  ∃ (K : ∀ i, Mechanism (X i) M (n i)) (hk : ∀ i, IsZCDP (K i) (ρ i))
    (T : (ι → M) → Y) (hT : Measurable T),
    ∀ θ ∈ U, (estimator K hk T hT).risk (μ θ) (ψ θ) ≤ C

section Witness
variable {Θ : Type*} [NormedAddCommGroup Y]
    {U : Set Θ} {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    {ψ : Θ → Y} {C D : ℝ≥0∞}

theorem Achieves.mono (h : Achieves M n ρ U μ ψ C) (hC : C ≤ D) :
    Achieves M n ρ U μ ψ D := by
  obtain ⟨K,hk,T,hT,hr⟩ := h
  exact ⟨K,hk,T,hT,fun θ hθ => (hr θ hθ).trans hC⟩

theorem Achieves.minimax_le (h : Achieves M n ρ U μ ψ C) :
    federatedMinimaxRisk n ρ U μ ψ ≤ C := by
  obtain ⟨K,hk,T,hT,hr⟩ := h
  exact iInf_le_of_le (estimator K hk T hT) (iSup₂_le hr)

theorem Achieves.map {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V]
    (h : Achieves M n ρ U μ ψ C) (L : Y → V) (hL : Measurable L) {φ : Θ → V}
    (hl : ∀ θ ∈ U, ∀ y, ‖L y - φ θ‖ ≤ ‖y - ψ θ‖) :
    Achieves M n ρ U μ φ C := by
  obtain ⟨K,hk,T,hT,hr⟩ := h
  refine ⟨K,hk,L ∘ T,hL.comp hT,fun θ hθ => le_trans ?_ (hr θ hθ)⟩
  apply lintegral_mono
  intro g
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (hl θ hθ (T (read g))))

include hk hT in
theorem achieves [BorelSpace Y] [SecondCountableTopology Y]
    [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (h : ∀ θ ∈ U, (∫⁻ m, ENNReal.ofReal (‖T m - ψ θ‖^2)
      ∂Measure.pi (fun i => (μ θ i).bind (K i).kernel)) ≤ C) :
    Achieves M n ρ U μ ψ C := by
  refine ⟨K,hk,T,hT,fun θ hθ => ?_⟩
  rw [risk]
  exact h θ hθ

/-- Recordwise transformations preserve a one-round witness, with the
same message space, budgets and server readout. -/
theorem Achieves.mapRecords [BorelSpace Y] [SecondCountableTopology Y]
    (h : Achieves M n ρ U μ ψ C) {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
    (f : ∀ i, Z i → X i) (hf : ∀ i, Measurable (f i)) (hρ : ∀ i, 0 ≤ ρ i)
    {ν : Θ → (i : ι) → Measure (Dataset (Z i) (n i))}
    [∀ θ i, IsProbabilityMeasure (ν θ i)] [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (he : ∀ θ ∈ U, ∀ i, (ν θ i).map (fun x j => f i (x j)) = μ θ i) :
    Achieves M n ρ U ν ψ C := by
  obtain ⟨K,hk,T,hT,hr⟩ := h
  let L := fun i => (K i).mapRecords (f i) (hf i)
  have hl (i : ι) : IsZCDP (L i) (ρ i) :=
    (K i).mapRecords_isZCDP _ _ (hρ i) (hk i)
  apply achieves L hl T hT
  intro θ hθ
  have hb (i : ι) : (ν θ i).bind (L i).kernel = (μ θ i).bind (K i).kernel := by
    have hm : Measurable (fun x : Dataset (Z i) (n i) => fun j => f i (x j)) :=
      Measurable.of_eval fun j => (hf i).comp (measurable_pi_apply j)
    rw [← he θ hθ i, bind_map_input _ _ hm _ (Kernel.measurable _)]
    rfl
  have hu := hr θ hθ
  rw [risk] at hu
  rw [funext hb]
  exact hu


/-- For a fixed message type the better of two bounds is attainable.
This choice only uses the two deterministic guarantees. -/
theorem Achieves.min (h : Achieves M n ρ U μ ψ C) (h' : Achieves M n ρ U μ ψ D) :
    Achieves M n ρ U μ ψ (min C D) := by
  rcases le_total C D with he | he
  · rwa [min_eq_left he]
  · rwa [min_eq_right he]

theorem achieves_zero [BorelSpace Y] [SecondCountableTopology Y]
    [∀ θ i, IsProbabilityMeasure (μ θ i)] (hρ : ∀ i, 0 ≤ ρ i)
    {R : ℝ} (h : ∀ θ ∈ U, ‖ψ θ‖^2 ≤ R) :
    Achieves M n ρ U μ ψ (ENNReal.ofReal R) := by
  let L (i : ι) : Mechanism (X i) M (n i) :=
    Mechanism.deterministic (fun _ => default) measurable_const
  have hl (i : ι) : IsZCDP (L i) (ρ i) := by
    intro x x' _ a
    unfold L
    rw [Mechanism.deterministic_apply,Mechanism.deterministic_apply,renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (zero_lt_one.trans a.property).le (hρ i))
  refine achieves L hl (fun _ => 0) measurable_const (fun θ hθ => ?_)
  rw [lintegral_const,measure_univ,mul_one,zero_sub,norm_neg]
  exact ENNReal.ofReal_le_ofReal (h θ hθ)

end Witness


include hk hT in
/-- Uniform risk of the independent releases bounds the infimum over
all interactive protocols. -/
theorem minimax_le {Θ : Type*} [NormedAddCommGroup Y] [BorelSpace Y] [SecondCountableTopology Y]
    {U : Set Θ} {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    [∀ θ i, IsProbabilityMeasure (μ θ i)] {ψ : Θ → Y} {C : ℝ≥0∞}
    (h : ∀ θ ∈ U, (∫⁻ m, ENNReal.ofReal (‖T m - ψ θ‖^2)
      ∂Measure.pi (fun i => (μ θ i).bind (K i).kernel)) ≤ C) :
    federatedMinimaxRisk n ρ U μ ψ ≤ C :=
  (achieves K hk T hT h).minimax_le

end OneRound
end FormalDP
end
