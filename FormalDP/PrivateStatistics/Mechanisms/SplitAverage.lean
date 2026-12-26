import FormalDP.PrivateStatistics.Mechanisms.GaussianMeanMoments
import FormalDP.Probability.SubgaussianMaximum

/-!
# Sampling and perturbation in a private vector average

The decoder can charge a weighted sum of squared sampling errors and
a multiple of the largest squared noise coordinate. The proof uses
the joint law of the actual independent site releases, with one
calibration for simultaneous release of the entire vector.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace SplitAverage
open SubgaussianMaximum
variable {p n : ℕ} {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {m : E p}
    {f : X → E p} {ρ D : ℝ}

def energy (w : Fin p → ℝ) (x : E p) := ∑ j, (w j * x j)^2

theorem energy_nonneg (w : Fin p → ℝ) (x : E p) : 0 ≤ energy w x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_sub (w : Fin p → ℝ) (x y : E p) :
    energy w (x-y) ≤ 2*energy w x + 2*energy w y := by
  simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib,PiLp.sub_apply,mul_sub]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (w i*x i+w i*y i)]

variable (ι : Type*) [Fintype ι] [Nonempty ι]

def seed (μ : Measure X) (p n : ℕ) (v : ℝ≥0) :=
  (iidLaw μ n).prod (coordinateGaussian (0 : E p) v)

instance (p n : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (seed μ p n v) := by
  unfold seed
  infer_instance

def sample (n : ℕ) (f : X → E p) (x : Dataset X n × E p) := empiricalAverage f n x.1

theorem measurable_sample (hf : Measurable f) (n : ℕ) : Measurable (sample n f) :=
  (empiricalAverage_measurable f hf n).comp measurable_fst

theorem sampling_coordinate (v : ℝ≥0) (hn : 0 < n) (j : Fin p)
    (hi : MemLp (fun x => f x j) 2 μ) (hm : (∫ x, f x j ∂μ) = m j) :
    MeanVariance (Measure.pi fun _ : ι => seed μ p n v)
      (fun z => mean ι (sample n f) z j) (m j)
      ((∫ x, (f x j)^2 ∂μ) / n / Fintype.card ι) := by
  let V := ∫ x, (f x j)^2 ∂μ
  have hh : MeanVariance μ (fun x => f x j) (m j) V := by
    refine ⟨hi,hm,?_⟩
    rw [variance_eq_sub hi]
    exact sub_le_self _ (sq_nonneg _)
  have he : MeanVariance (iidLaw μ n) (fun x => empiricalAverage f n x j) (m j) (V/n) := by
    simpa only [iidLaw,empiricalAverage,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_sum,
      Finset.sum_apply] using hh.average hn
  have hs : MeanVariance (seed μ p n v) (fun x => sample n f x j) (m j) (V/n) :=
    he.comp measurePreserving_fst
  have ht := (MeanVariance.sum_pi (P := fun _ : ι => seed μ p n v)
    (F := fun _ x => sample n f x j) (a := fun _ => m j) (s := fun _ => V/n)
    (fun _ => hs)).scale (Fintype.card ι : ℝ)⁻¹
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  simp only [mean,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_sum,Finset.sum_apply]
  unfold V at ht
  convert! ht using 1 <;> field_simp

theorem sampling (v : ℝ≥0) (hn : 0 < n)
    (hi : ∀ j, MemLp (fun x => f x j) 2 μ) (hm : ∀ j, (∫ x, f x j ∂μ) = m j)
    (w : Fin p → ℝ) :
    let P := Measure.pi fun _ : ι => seed μ p n v
    Integrable (fun z => energy w (mean ι (sample n f) z - m)) P ∧
      (∫ z, energy w (mean ι (sample n f) z - m) ∂P) ≤
        (∫ x, energy w (f x) ∂μ) / n / Fintype.card ι := by
  let P := Measure.pi fun _ : ι => seed μ p n v
  let H := mean ι (sample n f)
  have ht j := sampling_coordinate ι v hn j (hi j) (hm j)
  have ha (j) : Integrable (fun z => (w j * ((H z - m) j))^2) P :=
    (((ht j).memLp.sub (memLp_const (m j))).const_mul (w j)).integrable_sq
  have hb (j) : Integrable (fun x => (w j * f x j)^2) μ :=
    ((hi j).const_mul (w j)).integrable_sq
  refine ⟨integrable_finsetSum _ (fun j _ => ha j),?_⟩
  unfold energy
  rw [integral_finsetSum _ (fun j _ => ha j),integral_finsetSum _ (fun j _ => hb j),
    Finset.sum_div,Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [PiLp.sub_apply,mul_pow,integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (ht j).sq_error (sq_nonneg _)

omit [Nonempty ι] in
theorem message_law (hf : Measurable f) (D : ℝ) (n : ℕ) (ρ : ℝ) :
    let v := Real.toNNReal (D^2/(2*(n:ℝ)^2*ρ))
    let g (x : Dataset X n × E p) := sample n f x + x.2
    (Measure.pi fun _ : ι => seed μ p n v).map (fun z i => g (z i)) =
      Measure.pi (fun _ : ι => (iidLaw μ n).bind (boundedGaussianMean f hf D n ρ).kernel) := by
  intro v g
  have hg : Measurable g := (measurable_sample hf n).add measurable_snd
  haveI : IsProbabilityMeasure ((seed μ p n v).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  refine (Measure.pi_map_pi (μ := fun _ : ι => seed μ p n v)
    (f := fun _ => g) (fun _ => hg.aemeasurable)).trans ?_
  apply congrArg Measure.pi
  funext _
  exact (iidOutputLaw_gaussianMechanism (P := μ) n _ (empiricalAverage_measurable f hf n) v).symm

omit [MeasurableSpace X] [Nonempty ι] in
theorem mean_message (n : ℕ) (f : X → E p) (z : ι → Dataset X n × E p) :
    mean ι id (fun i => sample n f (z i) + (z i).2) =
      mean ι (sample n f) z + mean ι Prod.snd z := by
  simp only [mean,id,Finset.sum_add_distrib,smul_add]

def cost (p m n : ℕ) (D ρ V A B C ε : ℝ) :=
  A * (B + V / n / m + C * (24 * factor p * (D^2 / (2 * (n:ℝ)^2 * ρ) / m))) + ε

/-- Only the average of the received messages is used by T. The
sampling and noise arguments on the right of the deterministic
inequality are not supplied to the estimator. -/
theorem risk (hf : Measurable f) (hn : 0 < n) (hρ : 0 < ρ) (hD : 0 < D)
    (hi : ∀ j, MemLp (fun x => f x j) 2 μ) (hm : ∀ j, (∫ x, f x j ∂μ) = m j)
    (w : Fin p → ℝ) {V A B C ε : ℝ} (hv : (∫ x, energy w (f x) ∂μ) ≤ V)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (a : Y) (T : E p → Y) (ht : Measurable T)
    (he : ∀ x y, ‖T (m+x+y) - a‖^2 ≤ A * (B + energy w x + C * ‖y.ofLp‖^2) + ε) :
    (∫⁻ z, ENNReal.ofReal (‖T (mean ι id z) - a‖^2)
      ∂Measure.pi (fun _ : ι => (iidLaw μ n).bind (boundedGaussianMean f hf D n ρ).kernel)) ≤
      ENNReal.ofReal (cost p (Fintype.card ι) n D ρ V A B C ε) := by
  let v := Real.toNNReal (D^2/(2*(n:ℝ)^2*ρ))
  have hv' : (v:ℝ) = D^2/(2*(n:ℝ)^2*ρ) := Real.coe_toNNReal _ (by positivity)
  have hv0 : 0 < v := Real.toNNReal_pos.mpr (by positivity)
  let P := Measure.pi fun _ : ι => seed μ p n v
  let s (z : ι → Dataset X n × E p) := mean ι (sample n f) z - m
  let g (z : ι → Dataset X n × E p) := mean ι Prod.snd z
  let E' (z : ι → Dataset X n × E p) := A * (B + energy w (s z) + C * ‖(g z).ofLp‖^2) + ε
  have hp : MeasurePreserving Prod.snd (seed μ p n v) (coordinateGaussian 0 v) :=
    measurePreserving_snd
  obtain ⟨hg,hu⟩ := mean_gaussian ι hp hv0
  obtain ⟨hs,hl⟩ := sampling ι v hn hi hm w
  have h₁ : Integrable (fun z => B + energy w (s z)) P := (integrable_const B).add hs
  have h₂ : Integrable (fun z => B + energy w (s z) + C * ‖(g z).ofLp‖^2) P :=
    h₁.add (hg.const_mul C)
  have hE : Integrable E' P := (h₂.const_mul A).add (integrable_const ε)
  have hr (z : ι → Dataset X n × E p) :
      ‖T (mean ι id (fun i => sample n f (z i) + (z i).2)) - a‖^2 ≤ E' z := by
    rw [mean_message]
    have h := he (s z) (g z)
    simp only [s,add_sub_cancel] at h
    exact h
  have hb : (∫ z, E' z ∂P) ≤ cost p (Fintype.card ι) n D ρ V A B C ε := by
    unfold E' cost
    rw [integral_add (h₂.const_mul A) (integrable_const ε),integral_const_mul,
      integral_add h₁ (hg.const_mul C),integral_add (integrable_const _) hs,integral_const_mul,
      integral_const,integral_const,probReal_univ,one_smul,one_smul]
    rw [hv'] at hu
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (hl.trans (by gcongr))) (mul_le_mul_of_nonneg_left hu hc)) ha) le_rfl
  have hmsg : Measurable (fun z : ι → Dataset X n × E p =>
      fun i => sample n f (z i) + (z i).2) := Measurable.of_eval fun i =>
    ((measurable_sample hf n).add measurable_snd).comp (measurable_pi_apply i)
  have hm' := measurable_mean ι (measurable_id (α := E p))
  rw [← message_law ι (μ := μ) hf D n ρ,lintegral_map (by fun_prop) hmsg]
  refine le_trans (b := ∫⁻ z, ENNReal.ofReal (E' z) ∂P)
    (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hr z)) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ fun z => (sq_nonneg _).trans (hr z))]
  exact ENNReal.ofReal_le_ofReal hb

end SplitAverage
end FormalDP
end
