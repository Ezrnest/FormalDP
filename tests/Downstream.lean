import FormalDP

/-!
# Interoperability after importing the full library

The coordinate maps and the Gaussian law must use the same measurable space
as Mathlib, even when the client has no FormalDP namespace or scope open.
-/

variable (p : ℕ)

example : Measurable (fun x : EuclideanSpace ℝ (Fin p) => x.ofLp) :=
  WithLp.measurable_ofLp 2 (Fin p → ℝ)

example : Measurable (WithLp.toLp 2 : (Fin p → ℝ) → FormalDP.E p) :=
  WithLp.measurable_toLp 2 (Fin p → ℝ)

example : BorelSpace (FormalDP.E p) := PiLp.borelSpace 2

noncomputable example : MeasureTheory.Measure (EuclideanSpace ℝ (Fin p)) :=
  FormalDP.coordinateGaussian (0 : FormalDP.E p) 1

open FormalDP

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {M : Mechanism X Y n}

example {ρ ρ' : ℝ} (h : IsZCDP M ρ) (hρ : ρ ≤ ρ') : IsZCDP M ρ' :=
  h.mono hρ

example {ε ε' δ δ' : ℝ} (h : IsApproxDP M ε δ) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    IsApproxDP M ε' δ' :=
  h.mono hε hδ

example {μ ν : ℝ} (h : IsGDP M μ) (hμ : 0 ≤ μ) (hμν : μ ≤ ν) : IsGDP M ν :=
  h.mono hμ hμν

section RelationPrivacy
open ProbabilityTheory MeasureTheory InformationTheory
open scoped ENNReal
variable {R : X → X → Prop} {K : Kernel X Y} [IsMarkovKernel K] {ρ δ : ℝ}

example (h : IsZCDP M ρ) : IsZCDPKernel M.kernel Adjacent ρ :=
  (isZCDPKernel_iff M).mpr h

example (h : IsZCDPKernel K R 0) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    IsApproxDPKernel K R 0 δ := by
  simpa using h.toApproxDP le_rfl hδ

example (h : IsZCDPKernel K R ρ) (hρ : 0 ≤ ρ) {x y : X} (hxy : R x y)
    {s : Set Y} (hs : MeasurableSet s) :
    ENNReal.ofReal (Real.exp (-ρ) / 2) ≤ K x sᶜ + K y s :=
  h.testing_lower hρ hxy hs

example (h : IsZCDP M ρ) (hρ : 0 ≤ ρ)
    (μ ν : Measure (Dataset X n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set Y} (hs : MeasurableSet s) :
    ENNReal.ofReal (Real.exp (-((n : ℝ)^2 * ρ)) / 2) ≤
      (ν.bind M.kernel) s + (μ.bind M.kernel) sᶜ :=
  h.testing_lower_exp M hρ μ ν hs

example {d : ℝ} (hd : 0 < d) :
    testingMass d < ENNReal.ofReal (Real.exp (-(d^2)) / 2) :=
  testingMass_lt_exp d hd

example {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hρ : 0 ≤ ρ) (h : klDiv P Q ≤ ENNReal.ofReal ρ) :
    ENNReal.ofReal (Real.exp (-ρ) / 2) ≤ 1 - probabilityTV P Q := by
  rw [← BinaryTesting.testingError_eq_one_sub_tv]
  exact BinaryTesting.bretagnolleHuber hρ h

example {x y : X} (h : IsZCDPKernel K R ρ) (hρ : 0 ≤ ρ) (hxy : R x y)
    (g : Y → ℝ) (hg : Measurable g) (a b : ℝ) :
    ENNReal.ofReal ((a - b)^2 * Real.exp (-ρ) / 4) ≤ (1 / 2 : ℝ≥0∞) *
      ((∫⁻ z, ENNReal.ofReal ((g z - a)^2) ∂K x) + ∫⁻ z, ENNReal.ofReal ((g z - b)^2) ∂K y) :=
  BinaryTesting.paired_squared_direct hρ (h.klDiv_le hρ hxy) g hg a b

-- Coincident laws and the midpoint estimate give equality at zero cost.
example (P : Measure Y) [IsProbabilityMeasure P] (a b : ℝ) :
    ENNReal.ofReal ((a - b)^2 / 4) = (1 / 2 : ℝ≥0∞) *
      ((∫⁻ _ : Y, ENNReal.ofReal (((a + b) / 2 - a)^2) ∂P) +
        ∫⁻ _ : Y, ENNReal.ofReal (((a + b) / 2 - b)^2) ∂P) := by
  rw [show ((a + b) / 2 - a)^2 = (a - b)^2 / 4 by ring,
    show ((a + b) / 2 - b)^2 = (a - b)^2 / 4 by ring, lintegral_const,
    measure_univ, mul_one, ← two_mul, ← mul_assoc,
    ENNReal.div_mul_cancel (by norm_num) (by norm_num), one_mul]

example {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : klDiv P Q ≤ ENNReal.ofReal ρ) (hρ : 0 ≤ ρ)
    (g : Y → E n) (hg : Measurable g) (a b : E n) :
    ENNReal.ofReal (‖a - b‖^2 * Real.exp (-ρ) / 4) ≤ (1 / 2 : ℝ≥0∞) *
      ((∫⁻ z, ENNReal.ofReal (‖g z - a‖^2) ∂P) + ∫⁻ z, ENNReal.ofReal (‖g z - b‖^2) ∂Q) := by
  simpa only [dist_eq_norm] using BinaryTesting.paired_squared_dist hρ h g hg a b

example {ι : Type*} [Fintype ι] {m : ι → ℕ} {b : ι → ℝ}
    {D : (i : ι) → Fin (m i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    (L : Kernel (RecordData D) Y) [IsMarkovKernel L]
    (h : IsRecordPrivate L b) (hb : ∀ i, 0 ≤ b i)
    (μ ν : Measure (RecordData D)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set Y} (hs : MeasurableSet s) :
    ENNReal.ofReal (Real.exp (-((∑ i, (m i : ℝ) * Real.sqrt (b i))^2)) / 2) ≤
      (ν.bind L) s + (μ.bind L) sᶜ :=
  h.testing_lower_exp L hb μ ν hs
end RelationPrivacy

section Parallel
open ProbabilityTheory MeasureTheory
variable {R : X → X → Prop} {ρ : ℝ} {ι : Type*} [Fintype ι]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)]

example (K : ∀ i, Kernel X (D i)) [∀ i, IsMarkovKernel (K i)]
    (hρ : 0 ≤ ρ) (hp : ∀ i, IsZCDPKernel (K i) R ρ)
    (hs : ∀ x y, R x y → (∀ i, K i x = K i y) ∨ ∃ k, ∀ i, i ≠ k → K i x = K i y) :
    IsZCDPKernel (independentReleases K) R ρ :=
  IsZCDPKernel.parallel K hρ hp hs

example (K : Empty → Kernel X Y) [∀ i, IsMarkovKernel (K i)] :
    IsZCDPKernel (independentReleases K) R 0 :=
  IsZCDPKernel.parallel K le_rfl (fun i => i.elim) (fun _ _ _ => Or.inl fun i => i.elim)

example (K : Bool → Kernel (X × Y) Y) [∀ i, IsMarkovKernel (K i)] (init : Y) (hρ : 0 ≤ ρ)
    (hp : ∀ i, ∀ s : Y, IsZCDPKernel ((K i).comap (fun x => (x,s)) (by fun_prop)) R ρ)
    (hd : ∀ x y, R x y →
      (∀ s, K true (x,s) = K true (y,s)) ∨ (∀ s, K false (x,s) = K false (y,s))) :
    IsZCDPKernel (PrivateChain.run K init [true, false]) R ρ := by
  apply PrivateChain.run_private K init _ hρ (fun i _ => hp i)
  simpa using hd

example (r : ℕ) (ρ : ℝ) : SparseGaussian.sparseVariance r ρ 0 = 0 := by
  simp [SparseGaussian.sparseVariance]

example (u : ι → ℝ) (hρ : 0 < ρ) :
    IsZCDPKernel (SparseGaussian.release (fun _ : X => u) measurable_const (fun _ => 0) 0 ρ) R ρ :=
  SparseGaussian.private_release measurable_const hρ (by simp)
    (fun _ _ _ => ⟨∅, by simp, fun _ _ => rfl⟩)

example (u : X → ι → ℝ) (hu : Measurable u) (δ : ι → ℝ) (r : ℕ) (hρ : 0 < ρ)
    (h : ∀ x y, R x y → ∀ i, |u x i - u y i| ≤ δ i)
    (hs : ∀ x y, R x y → ∃ S : Finset ι, S.card ≤ r ∧ ∀ i ∉ S, u x i = u y i) :
    IsZCDPKernel (SparseGaussian.release u hu δ r ρ) R ρ :=
  SparseGaussian.private_release hu hρ h hs
end Parallel

section SingleSite
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {N p : ℕ} {D : Fin N → Type*} [∀ j, MeasurableSpace (D j)]
    {Θ : Set (E p)} {ρ : ℝ}
    (F : DominatedSite Θ D) (K : Kernel (∀ j, D j) Y) [IsMarkovKernel K]
    (π : CompactPrior Θ) (f : Y → E p)

-- The output is only measurable. Each record can have a different sample space.
example (hF : F.HasFiniteInformation) (hi : Integrable (fun θ => ‖F.information θ‖) π.law)
    (hρ : 0 ≤ ρ) (hK : IsSampleZCDP K ρ) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace +
      ∫ θ, min (Matrix.trace (operatorMatrix p (F.information θ)))
        ((Real.exp (2 * ρ) - 1) * (N : ℝ) * ‖F.information θ‖) ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(F.law θ).bind K ∂π.law :=
  F.private_trace K hF π hi hρ hK f hf

example (G : DominatedSite Θ (fun _ : Fin n => X))
    (hG : G.HasFiniteInformation) (hi : Integrable (fun θ => ‖G.information θ‖) π.law)
    (hM : IsZCDP M 0) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 / (π.information.trace +
      ∫ θ, min (Matrix.trace (operatorMatrix p (G.information θ)))
        ((Real.exp (2 * 0) - 1) * (n : ℝ) * ‖G.information θ‖) ∂π.law)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(G.law θ).bind M.kernel ∂π.law :=
  G.private_trace_mechanism hG π hi M le_rfl hM f hf

example [∀ j, StandardBorelSpace (D j)] [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    (hc : ∀ θ ∈ Θ, ∀ j, ∫ y, F.recordGradient θ j y ∂F.recordLaw θ j = 0)
    (hi : Integrable (fun θ => ‖F.information θ‖) π.law)
    (hd : ∀ θ ∈ Θ, ∀ x, HasGradientAt (fun t => (F.law t).real {x})
      ((F.law θ).real {x} • F.gradientSum θ x) θ) :
    (F.finiteLikelihood K).AssumptionOne π :=
  F.finiteLikelihood_assumptionOne K π hc hi hd

example (p : ℕ) :
    (CompactPrior.cosine p (show (0 : ℝ) < 1 by norm_num)).information.trace = Real.pi ^ 2 * p := by
  simpa using CompactPrior.cosine_trace p (show (0 : ℝ) < 1 by norm_num)

-- Opening the single-site namespace alongside FormalDP should keep this name unambiguous.
open FormalDP.DominatedSite in
example {q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosDef) :
    (q : ℝ)^2 / S.trace ≤ S⁻¹.trace :=
  trace_inverse_cauchy hS

end SingleSite

section FederatedEndpoint
open MeasureTheory CosinePrior
open scoped ENNReal

-- The exponential two-corner bound reaches the radius when the total cost vanishes.
example {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {p : ℕ} {m : ι → ℕ} {ρ : ι → ℝ} {a : ℝ}
    (μ : E p → (i : ι) → Measure (Dataset (X i) (m i))) [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (ha : 0 ≤ a) (hρ : ∀ i, 0 ≤ ρ i) (hz : ∀ i, m i = 0 ∨ ρ i = 0) :
    ENNReal.ofReal (p * a^2) ≤ federatedMinimaxRisk m ρ (cube p a) μ id := by
  have he : (∑ i, m i * Real.sqrt (ρ i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hz i with h|h <;> simp [h]
  simpa [he] using FedGaussian.cube_testing_exp μ ha hρ

end FederatedEndpoint

section MinimaxComparison
open MeasureTheory
open scoped ENNReal

variable {Θ : Type*} {d : ℕ} (P : Θ → Measure X) (ψ : Θ → E d)
    (W : E d →L[ℝ] E d) (S : Set Θ)

-- Global constraints are imposed on the candidate, even if the risk set is empty.
example (b : ℝ) : gdpMinimaxRisk P ψ n b W S =
    Minimax.value (fun (K : {K : EstimatorKernel X n d // IsGDP K b}) (θ : S) =>
      iidQuadraticRisk P ψ K.val W θ.val) := rfl

example (b : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let ρ := b ^ 2 / 2
    approxDPMinimaxRisk P ψ n (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) δ W S ≤
      gdpMinimaxRisk P ψ n b W S :=
  (approxDPMinimaxRisk_le_privateMinimaxRisk P ψ n (by positivity) hδ W S).trans
    (privateMinimaxRisk_le_gdpMinimaxRisk P ψ n b W S)

-- The subtype restriction is equivalent to the infimum over all proofs of pure privacy.
example {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    [NormedAddCommGroup Y] (m : ι → ℕ) (ε : ι → ℝ)
    (μ : Θ → (i : ι) → Measure (Dataset (D i) (m i))) (f : Θ → Y) :
    federatedPureMinimaxRisk m ε S μ f =
      ⨅ M : InteractiveEstimator D m (fun i => (ε i)^2 / 2) Y,
        ⨅ _ : M.protocol.IsPure M.rounds ε, ⨆ θ ∈ S, M.risk (μ θ) (f θ) := by
  simp only [federatedPureMinimaxRisk, Minimax.valueOn, iInf_subtype]

end MinimaxComparison
