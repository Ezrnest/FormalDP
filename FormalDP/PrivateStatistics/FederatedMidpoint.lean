import FormalDP.PrivateStatistics.FederatedProtocol
import FormalDP.PrivateStatistics.FederatedTranscriptComparison

/-! Exact midpoint densities for heterogeneous finite site experiments. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP.PublicTranscript

variable {A : Type*} [MeasurableSpace A]

/-- The arithmetic mean of the two endpoint input measures at one site. -/
def midpointMeasure (P Q : Measure A) : Measure A := (2 : ℝ≥0∞)⁻¹ • (P + Q)

instance (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (midpointMeasure P Q) := by
  constructor
  rw [midpointMeasure, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul]
  rw [show (1 + 1 : ℝ≥0∞) = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- The signed tilt of one endpoint pair relative to its arithmetic midpoint. -/
def midpointTilt (P Q : Measure A) (a : A) : ℝ :=
  (P.real {a} - Q.real {a}) / (P.real {a} + Q.real {a})

theorem midpointTilt_mem_Icc (P Q : Measure A) (a : A) :
    midpointTilt P Q a ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold midpointTilt
  have hp : 0 ≤ P.real {a} := measureReal_nonneg
  have hq : 0 ≤ Q.real {a} := measureReal_nonneg
  rcases (add_nonneg hp hq).eq_or_lt with h | h
  · simp [← h]
  exact ⟨(le_div_iff₀ h).2 (by linarith), (div_le_iff₀ h).2 (by linarith)⟩

private theorem midpointMeasure_real_singleton (P Q : Measure A) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (a : A) :
    (midpointMeasure P Q).real {a} = (P.real {a} + Q.real {a}) / 2 := by
  rw [measureReal_def, midpointMeasure, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_inv]
  simp [measureReal_def, div_eq_mul_inv, mul_comm]

private theorem midpointMeasure_finite (P Q : Measure A) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] : IsFiniteMeasure (midpointMeasure P Q) := by
  constructor
  rw [midpointMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

private theorem withDensity_singleton [MeasurableSingletonClass A] (m : Measure A)
    (f : A → ℝ≥0∞) (a : A) : m.withDensity f {a} = f a * m {a} := by
  rw [withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, mul_comm, smul_eq_mul]

/-- The two exact endpoint density identities, including empty atoms. -/
theorem midpointMeasure_withDensity [Finite A] [MeasurableSingletonClass A]
    (P Q : Measure A) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (midpointMeasure P Q).withDensity (fun a => ENNReal.ofReal (1 + midpointTilt P Q a)) = P ∧
      (midpointMeasure P Q).withDensity (fun a => ENNReal.ofReal (1 - midpointTilt P Q a)) = Q := by
  haveI : IsFiniteMeasure (midpointMeasure P Q) := midpointMeasure_finite P Q
  have hp (a : A) : (1 + midpointTilt P Q a) * ((P.real {a} + Q.real {a}) / 2) = P.real {a} := by
    have hP : 0 ≤ P.real {a} := measureReal_nonneg
    have hQ : 0 ≤ Q.real {a} := measureReal_nonneg
    unfold midpointTilt
    rcases (add_nonneg hP hQ).eq_or_lt with h | h
    · rw [← h]
      have : P.real {a} = 0 := by linarith
      simp [this]
    field_simp
    ring
  have hq (a : A) : (1 - midpointTilt P Q a) * ((P.real {a} + Q.real {a}) / 2) = Q.real {a} := by
    have hP : 0 ≤ P.real {a} := measureReal_nonneg
    have hQ : 0 ≤ Q.real {a} := measureReal_nonneg
    unfold midpointTilt
    rcases (add_nonneg hP hQ).eq_or_lt with h | h
    · rw [← h]
      have : Q.real {a} = 0 := by linarith
      simp [this]
    field_simp
    ring
  constructor
  · apply Measure.ext_of_singleton
    intro a
    rw [withDensity_singleton,
      ← ofReal_measureReal, ← ofReal_measureReal (μ := P),
      midpointMeasure_real_singleton, ← ENNReal.ofReal_mul (by linarith [(midpointTilt_mem_Icc P Q a).1]),
      hp]
  · apply Measure.ext_of_singleton
    intro a
    rw [withDensity_singleton,
      ← ofReal_measureReal, ← ofReal_measureReal (μ := Q),
      midpointMeasure_real_singleton, ← ENNReal.ofReal_mul (by linarith [(midpointTilt_mem_Icc P Q a).2]),
      hq]

variable {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, Fintype (D i)]
  [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)]

/-- Factorwise tilting of finite site laws is the genuine product of tilted site laws. -/
theorem finite_pi_withDensity_prod (m : (i : ι) → Measure (D i))
    [∀ i, IsFiniteMeasure (m i)] (f : (i : ι) → D i → ℝ≥0∞) (hf : ∀ i x, f i x ≠ ⊤) :
    (Measure.pi m).withDensity (fun x => ∏ i, f i (x i)) =
      Measure.pi (fun i => (m i).withDensity (f i)) := by
  let d (i : ι) := (m i).withDensity (f i)
  letI (i : ι) : IsFiniteMeasure (d i) := by
    constructor
    change (m i).withDensity (f i) Set.univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype]
    exact ENNReal.sum_lt_top.2 (fun a _ => ENNReal.mul_lt_top (hf i a).lt_top (measure_lt_top _ _))
  apply Measure.ext_of_singleton
  intro x
  change (Measure.pi m).withDensity _ {x} = Measure.pi d {x}
  rw [withDensity_singleton,
    Measure.pi_singleton, Measure.pi_singleton, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_singleton]

/-- The densities of the two actual heterogeneous product laws relative to
the product of their sitewise midpoints. -/
theorem finite_pi_midpoint_withDensity (P Q : (i : ι) → Measure (D i))
    [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)] :
    let μ := Measure.pi (fun i => midpointMeasure (P i) (Q i))
    μ.withDensity (fun x => ENNReal.ofReal (∏ i, (1 + midpointTilt (P i) (Q i) (x i)))) = Measure.pi P ∧
      μ.withDensity (fun x => ENNReal.ofReal (∏ i, (1 - midpointTilt (P i) (Q i) (x i)))) = Measure.pi Q := by
  letI (i : ι) : IsFiniteMeasure (midpointMeasure (P i) (Q i)) :=
    midpointMeasure_finite (P i) (Q i)
  dsimp
  constructor
  · have he (x : (i : ι) → D i) :
        ENNReal.ofReal (∏ i, (1 + midpointTilt (P i) (Q i) (x i))) =
          ∏ i, ENNReal.ofReal (1 + midpointTilt (P i) (Q i) (x i)) :=
      ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        by linarith [(midpointTilt_mem_Icc (P i) (Q i) (x i)).1])
    simp only [he]
    rw [finite_pi_withDensity_prod (fun i => midpointMeasure (P i) (Q i))
      (fun i a => ENNReal.ofReal (1 + midpointTilt (P i) (Q i) a))
      (fun _ _ => ENNReal.ofReal_ne_top)]
    congr 1
    funext i
    exact (midpointMeasure_withDensity (P i) (Q i)).1
  · have he (x : (i : ι) → D i) :
        ENNReal.ofReal (∏ i, (1 - midpointTilt (P i) (Q i) (x i))) =
          ∏ i, ENNReal.ofReal (1 - midpointTilt (P i) (Q i) (x i)) :=
      ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        by linarith [(midpointTilt_mem_Icc (P i) (Q i) (x i)).2])
    simp only [he]
    rw [finite_pi_withDensity_prod (fun i => midpointMeasure (P i) (Q i))
      (fun i a => ENNReal.ofReal (1 - midpointTilt (P i) (Q i) a))
      (fun _ _ => ENNReal.ofReal_ne_top)]
    congr 1
    funext i
    exact (midpointMeasure_withDensity (P i) (Q i)).2


/-- Tilting only one of the finite site experiments leaves the other site
marginals at their arithmetic midpoints. -/
theorem finite_pi_midpoint_withDensity_site [DecidableEq ι] (P Q : (i : ι) → Measure (D i))
    [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)] (i : ι) :
    let mid (j : ι) := midpointMeasure (P j) (Q j)
    let μ := Measure.pi mid
    μ.withDensity (fun x => ENNReal.ofReal (1 + midpointTilt (P i) (Q i) (x i))) =
        Measure.pi (Function.update mid i (P i)) ∧
      μ.withDensity (fun x => ENNReal.ofReal (1 - midpointTilt (P i) (Q i) (x i))) =
        Measure.pi (Function.update mid i (Q i)) := by
  classical
  let mid (j : ι) := midpointMeasure (P j) (Q j)
  letI (j : ι) : IsFiniteMeasure (mid j) := midpointMeasure_finite (P j) (Q j)
  have h (R : (j : ι) → Measure (D j)) (f : (j : ι) → D j → ℝ≥0∞)
      (hf : ∀ j a, f j a ≠ ⊤) (hRf : (mid i).withDensity (f i) = R i) :
      (Measure.pi mid).withDensity (fun x => f i (x i)) =
        Measure.pi (Function.update mid i (R i)) := by
    let g (j : ι) (a : D j) := if j = i then f j a else 1
    have hg (j : ι) (a : D j) : g j a ≠ ⊤ := by
      unfold g
      split
      · exact hf _ _
      · simp
    have he (x : (j : ι) → D j) : (∏ j, g j (x j)) = f i (x i) := by
      rw [Finset.prod_eq_single i]
      · simp [g]
      · intro j _ hj
        simp [g, hj]
      · simp
    simp_rw [← he]
    rw [finite_pi_withDensity_prod mid g hg]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simpa [g] using hRf
    · simp [g, hj]
  exact ⟨h P (fun j a => ENNReal.ofReal (1 + midpointTilt (P j) (Q j) a))
      (fun _ _ => ENNReal.ofReal_ne_top) (midpointMeasure_withDensity (P i) (Q i)).1,
    h Q (fun j a => ENNReal.ofReal (1 - midpointTilt (P j) (Q j) a))
      (fun _ _ => ENNReal.ofReal_ne_top) (midpointMeasure_withDensity (P i) (Q i)).2⟩

end FormalDP.PublicTranscript
end

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

variable {ι : Type*} [Fintype ι]

namespace FederatedProtocol

open PublicTranscript

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, Fintype (X i)]
  [∀ i, MeasurableSingletonClass (X i)]
  {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)] {n : ι → ℕ}
  (P : FederatedProtocol PublicSeed PrivateSeed X Message n)

set_option maxHeartbeats 1800000 in
/-- The actual full transcript laws at finite-site endpoint experiments
obey the additive comparison of hybrid Hellinger deficits. -/
theorem outputLaw_affinity_product_midpoint [DecidableEq ι]
    (L R : (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ i, IsProbabilityMeasure (L i)] [∀ i, IsProbabilityMeasure (R i)] :
    let A (i : ι) := midpointMeasure (L i) (R i)
    1 - transcriptAffinity (P.outputLaw A) (P.outputLaw L) (P.outputLaw R) ≤
      ∑ i, (1 - transcriptAffinity (P.outputLaw A)
        (P.outputLaw (Function.update A i (L i))) (P.outputLaw (Function.update A i (R i)))) := by
  let D (i : ι) := Dataset (X i) (n i)
  let Ω := ((i : ι) → D i) × (PublicSeed × ((i : ι) → PrivateSeed i))
  let A (i : ι) := midpointMeasure (L i) (R i)
  let μ : Measure Ω := (Measure.pi A).prod P.seedLaw
  let seed (z : Ω) := z.2.1
  let sites (z : Ω) (i : ι) := (z.1 i, z.2.2 i)
  let state (i : ι) (z : Ω) := sites z i
  have hseed : Measurable seed := measurable_fst.comp measurable_snd
  have hstate (i : ι) : Measurable (state i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  obtain ⟨hind, hpub⟩ := P.independentStates A
  let f (i : ι) := midpointTilt (L i) (R i)
  have hcmp := P.protocol.affinity_product_midpoint (μ := μ) seed state hseed hstate hind hpub
    (fun i => (Prod.fst : D i × PrivateSeed i → D i)) (fun _ => measurable_fst) f
    (fun i a => midpointTilt_mem_Icc (L i) (R i) a)
  have hfull : P.protocol.completeWithSenders seed state = P.fullTranscript := rfl
  rw [hfull] at hcmp
  have hs (F : ((i : ι) → D i) → ℝ≥0∞) (hF : Measurable F)
      (N : (i : ι) → Measure (D i)) [∀ i, IsProbabilityMeasure (N i)]
      (hF' : (Measure.pi A).withDensity F = Measure.pi N) :
      (μ.withDensity (fun x : Ω => F x.1)).map P.fullTranscript = P.outputLaw N := by
    rw [show μ = (Measure.pi A).prod P.seedLaw from rfl, ← prod_withDensity_left hF,
      hF', P.outputLaw_eq_map]
  have hlaw := finite_pi_midpoint_withDensity L R
  have hLlift := hs (fun x => ENNReal.ofReal (∏ i, (1 + f i (x i))))
    (measurable_of_finite _) L hlaw.1
  have hRlift := hs (fun x => ENNReal.ofReal (∏ i, (1 - f i (x i))))
    (measurable_of_finite _) R hlaw.2
  have hlocal (i : ι) :
      (μ.withDensity (fun x : Ω => ENNReal.ofReal (1 + f i (x.1 i)))).map P.fullTranscript =
          P.outputLaw (Function.update A i (L i)) ∧
      (μ.withDensity (fun x : Ω => ENNReal.ofReal (1 - f i (x.1 i)))).map P.fullTranscript =
          P.outputLaw (Function.update A i (R i)) := by
    have htilt := finite_pi_midpoint_withDensity_site L R i
    letI (j : ι) : IsProbabilityMeasure (Function.update A i (L i) j) := by
      by_cases h : j = i
      · subst j; exact (by simpa using (inferInstance : IsProbabilityMeasure (L i)))
      · simp only [Function.update_of_ne h]; infer_instance
    letI (j : ι) : IsProbabilityMeasure (Function.update A i (R i) j) := by
      by_cases h : j = i
      · subst j; exact (by simpa using (inferInstance : IsProbabilityMeasure (R i)))
      · simp only [Function.update_of_ne h]; infer_instance
    let Fleft (x : (j : ι) → D j) := ENNReal.ofReal (1 + f i (x i))
    let Fright (x : (j : ι) → D j) := ENNReal.ofReal (1 - f i (x i))
    have htiltLeft : (Measure.pi A).withDensity Fleft =
        Measure.pi (Function.update A i (L i)) := htilt.1
    have htiltRight : (Measure.pi A).withDensity Fright =
        Measure.pi (Function.update A i (R i)) := htilt.2
    exact ⟨hs Fleft (measurable_of_finite Fleft) (Function.update A i (L i)) htiltLeft,
      hs Fright (measurable_of_finite Fright) (Function.update A i (R i)) htiltRight⟩
  change 1 - transcriptAffinity (μ.map P.fullTranscript)
      ((μ.withDensity (fun x : Ω => ENNReal.ofReal (∏ i, (1 + f i (x.1 i))))).map P.fullTranscript)
      ((μ.withDensity (fun x : Ω => ENNReal.ofReal (∏ i, (1 - f i (x.1 i))))).map P.fullTranscript) ≤
    ∑ i, (1 - transcriptAffinity (μ.map P.fullTranscript)
      ((μ.withDensity (fun x : Ω => ENNReal.ofReal (1 + f i (x.1 i)))).map P.fullTranscript)
      ((μ.withDensity (fun x : Ω => ENNReal.ofReal (1 - f i (x.1 i)))).map P.fullTranscript)) at hcmp
  rw [hLlift, hRlift, ← P.outputLaw_eq_map A] at hcmp
  simp_rw [(hlocal _).1, (hlocal _).2] at hcmp
  exact hcmp

end FederatedProtocol
end FormalDP
end
