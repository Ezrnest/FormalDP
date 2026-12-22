import FormalDP.Papers.FederatedVanTrees.Records.RecordRisk
import FormalDP.Papers.FederatedVanTrees.Sites.SiteCoverage

/-!
# Coverage on record-specific sample spaces

An information bound supplies prior integrability. This includes
arbitrary incidences and costs as well as both statements of III.7.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace RecordSample

variable {p d : ℕ} {ι : Type*} {n : ι → ℕ} {D : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (D i j)] {Θ : Set (E p)} {ρ : ι → ℝ}
    (F : RecordSample Θ D)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ
variable [∀ i j, StandardBorelSpace (D i j)]
variable (h : F.HasFiniteInformation) (π : CompactPrior Θ)

include h

theorem integrable_of_bound (i : ι) (C : Mat)
    (hc : ∀ᵐ θ ∂π.law, (C - F.info θ i).PosSemidef) :
    Integrable (fun θ => ‖(F i).information θ‖) π.law := by
  let c := F.code (π.nonempty.mono interior_subset)
  have he : ∀ᵐ θ ∂π.law, (C - (F.encode c).info θ i).PosSemidef := by
    filter_upwards [π.ae_interior,hc] with θ hθ hb
    rwa [F.encode_info c (interior_subset hθ)]
  refine ((F.encode c).integrable_of_bound ((F.encode_finite c).mpr h) π i C he).congr ?_
  filter_upwards [π.ae_interior] with θ hθ
  exact congrArg norm ((F i).encode_information (c i) (interior_subset hθ))

theorem integrable_of_constant (J : ι → Mat)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = J i) (i : ι) :
    Integrable (fun θ => ‖(F i).information θ‖) π.law :=
  F.integrable_of_bound h π i (J i)
    (he.mono fun _ hx => by rw [hx i,sub_self]; exact Matrix.PosSemidef.zero)

variable [Fintype ι] (hρ : ∀ i, 0 ≤ ρ i)
include hρ

omit [Fintype ι] in
/-- Exact reduction on the parameter domain when all raw client
matrices are constant up to a prior-null set. -/
theorem problem_constant (J : ι → Mat) (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = J i) :
    ∀ᵐ θ ∂π.law, ∀ i, (F.problem h π (F.integrable_of_constant h π J he) hρ).J θ i = J i := by
  filter_upwards [π.ae_interior,he] with θ hθ ha i
  exact (F.problem_information h π _ hρ hθ i).trans (ha i)

/-- The isotropic formula after III.6 needs no common data type,
common record law, or common client budget. -/
theorem isotropic_value (hp : 0 < p) {r : ℝ} (hr : 0 < r)
    (hj : π.information = r • (1 : Mat)) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = c i • (1 : Mat)) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)) =
      ENNReal.ofReal ((p : ℝ) / (r + ∑ i, c i * min 1
        ((Real.exp (2 * ρ i) - 1) * (n i : ℝ) / p))) := by
  let J := fun i => c i • (1 : Mat)
  let A := F.design h π (F.integrable_of_constant h π J he) hρ
  exact (A.value (extendedInverseLoss 1)).symm.trans
    (A.data.isotropic_value hp hr (A.fisher.trans hj) c hc (F.problem_constant h π hρ J he))

/-- The diagonal reduction in Section III. A common basis, including
the prior, is obtained from the commutation hypotheses. -/
theorem commuting_value (J : ι → Mat)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = J i)
    (hc : ∀ i, Commute π.information (J i)) (hh : ∀ i j, Commute (J i) (J j)) :
    ∃ U : Mat, Uᴴ * U = 1 ∧ ∃ (u : Fin p → ℝ) (a : ι → Fin p → ℝ),
      Uᴴ * π.information * U = Matrix.diagonal u ∧ (∀ i, Uᴴ * J i * U = Matrix.diagonal (a i)) ∧
      (∀ j, 0 < u j) ∧ (∀ i j, 0 ≤ a i j) ∧
      (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)) =
        ⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
          (∀ j, 0 ≤ b i j ∧ b i j ≤ if 0 < a i j then 1 else 0) ∧
            ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
          ENNReal.ofReal (∑ j, 1 / (u j + ∑ i, a i j * b i j)) := by
  let A := F.design h π (F.integrable_of_constant h π J he) hρ
  obtain ⟨U,hU,u,a,h₁,h₂,hu,ha,hv⟩ :=
    A.data.commuting_value A.positive J (F.problem_constant h π hρ J he)
      (by rw [A.fisher]; exact hc) hh
  rw [A.fisher] at h₁
  refine ⟨U,hU,u,a,h₁,h₂,hu,ha,(A.value (extendedInverseLoss 1)).symm.trans ?_⟩
  simp only [AllocationData.fractions, Set.mem_setOf, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv
  exact hv

/-- The same coordinate program in a specified basis for a rectangular
target. The diagonal condition concerns the Gram matrix. -/
theorem target_in_basis (J : ι → Mat)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = J i) {U : Mat} (hU : Uᴴ * U = 1)
    (u : Fin p → ℝ) (hj : Uᴴ * π.information * U = Matrix.diagonal u)
    (a : ι → Fin p → ℝ) (ha : ∀ i, Uᴴ * J i * U = Matrix.diagonal (a i))
    (L : Matrix (Fin d) (Fin p) ℝ) (w : Fin p → ℝ)
    (hL : Uᴴ * (Lᵀ * L) * U = Matrix.diagonal w) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ENNReal.ofReal (F.loss π L B)) =
      ⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
        (∀ j, 0 ≤ b i j ∧ b i j ≤ if 0 < a i j then 1 else 0) ∧
          ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
        ENNReal.ofReal (∑ j, w j / (u j + ∑ i, a i j * b i j)) := by
  let A := F.design h π (F.integrable_of_constant h π J he) hρ
  refine (A.value (fun M => ENNReal.ofReal (Matrix.trace (L * M⁻¹ * Lᵀ)))).symm.trans ?_
  have hv := A.data.target_in_basis hU A.positive u (by rw [A.fisher]; exact hj)
    a ((F.problem_constant h π hρ J he).mono fun _ hθ i =>
      (congrArg (fun M => Uᴴ * M * U) (hθ i)).trans (ha i)) L w hL
  simp only [AllocationData.fractions, Set.mem_setOf, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv
  exact hv

/-- The unbalanced coordinate formula preceding III.7 is the exact
matrix value. The records at a site may all have distinct laws. -/
theorem target_value (u : Fin p → ℝ) (hj : π.information = Matrix.diagonal u)
    (T : Finset (Fin p)) (S : ι → Finset (Fin p)) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = c i • coordinateMask (S i)) :
    let R := rectangularOperatorMatrix (coordinateRestriction T)
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ENNReal.ofReal (F.loss π R B)) =
      ⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
        (∀ j, 0 ≤ b i j ∧ b i j ≤ if j ∈ S i then 1 else 0) ∧
          ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
        ENNReal.ofReal (∑ j ∈ T,
          1 / (u j + ∑ i ∈ Finset.univ.filter (fun i => j ∈ S i), c i * b i j)) := by
  intro R
  let J := fun i => c i • coordinateMask (S i)
  let A := F.design h π (F.integrable_of_constant h π J he) hρ
  have hu (j : Fin p) : 0 < u j := by
    simpa [hj] using π.posDef.diag_pos (i := j)
  exact (A.value (fun M => ENNReal.ofReal (Matrix.trace (R * M⁻¹ * Rᵀ)))).symm.trans
    (A.data.target_value u hu (A.fisher.trans hj) T S c hc (F.problem_constant h π hρ J he))

theorem balanced_value (T : Finset (Fin p)) (S : ι → Finset (Fin p))
    {j₀ c t : ℝ} {count r : ℕ} (hj : 0 < j₀) (hprior : π.information = j₀ • (1 : Mat))
    (hc : 0 ≤ c)
    (hbudget : ∀ i, (T ∩ S i).Nonempty → (Real.exp (2 * ρ i) - 1) * (n i : ℝ) = t)
    (hT : T.Nonempty)
    (hw : ∀ i, (T ∩ S i).Nonempty → (T ∩ S i).card = r)
    (hq : ∀ j ∈ T, (Finset.univ.filter fun i => j ∈ S i).card = count)
    (hraw : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = c • coordinateMask (S i)) :
    let R := rectangularOperatorMatrix (coordinateRestriction T)
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ENNReal.ofReal (F.loss π R B)) =
      ENNReal.ofReal ((T.card : ℝ) / (j₀ + c * count * min 1 (t / r))) := by
  intro R
  have hi := F.integrable_of_constant h π (fun i => c • coordinateMask (S i)) hraw
  let D := F.problem h π hi hρ
  refine ((F.design h π hi hρ).value
    (fun J => ENNReal.ofReal (Matrix.trace (R * J⁻¹ * Rᵀ)))).symm.trans ?_
  exact D.balanced_value T S hj (π.fisher.trans hprior) hc hbudget hT hw hq
    (F.problem_constant h π hρ _ hraw)

variable {Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (K : Kernel (RecordData D) Ω) [IsMarkovKernel K] (hK : IsRecordTranscript K ρ)

include hK

/-- Linear targets are evaluated using the raw matrices on the original domain. -/
theorem linearVanTrees (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)
    (L : E p →L[ℝ] E d) (f : Ω → E d) (hf : Measurable f) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (F.loss π (rectangularOperatorMatrix L) B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - L θ‖^2)
        ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  have he : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  have hv := F.functionalVanTrees K h π hi hρ hK L L.contDiff.contDiffOn f hf
  simp only [he, integral_const, probReal_univ, one_smul] at hv
  exact hv

/-- The lower bound preceding III.7 on the actual transcript, before
the simplification using balanced coordinate counts. -/
theorem coordinateTarget (u : Fin p → ℝ) (hj : π.information = Matrix.diagonal u)
    (T : Finset (Fin p)) (S : ι → Finset (Fin p)) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂π.law, ∀ i, F.info θ i = c i • coordinateMask (S i))
    (f : Ω → E T.card) (hf : Measurable f) :
    (⨅ b : ι → Fin p → ℝ, ⨅ _ : ∀ i,
      (∀ j, 0 ≤ b i j ∧ b i j ≤ if j ∈ S i then 1 else 0) ∧
        ∑ j, b i j ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ),
      ENNReal.ofReal (∑ j ∈ T,
        1 / (u j + ∑ i ∈ Finset.univ.filter (fun i => j ∈ S i), c i * b i j))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction T θ‖^2)
        ∂(Measure.pi (F.law θ)).bind K ∂π.law :=
  (F.target_value h π hρ u hj T S c hc he).symm.trans_le
    (F.linearVanTrees h π hρ K hK (F.integrable_of_constant h π _ he)
      (coordinateRestriction T) f hf)

/-- No width, balance or equal-budget assumption is needed for this bound. -/
theorem target_coverage (T : Finset (Fin p)) (S : ι → Finset (Fin p))
    {j₀ b : ℝ} (hj : 0 < j₀) (hprior : (j₀ • (1 : Mat) - π.information).PosSemidef)
    (hT : T.Nonempty) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hb : 0 ≤ b)
    (hcap : ∑ i, c i * min ((T ∩ S i).card : ℝ) ((Real.exp (2 * ρ i) - 1) * (n i : ℝ))
      ≤ (T.card : ℝ) * b)
    (hraw : ∀ᵐ θ ∂π.law, ∀ i, (c i • coordinateMask (S i) - F.info θ i).PosSemidef)
    (f : Ω → E T.card) (hf : Measurable f) :
    ENNReal.ofReal ((T.card : ℝ) / (j₀ + b)) ≤ ∫⁻ θ, ∫⁻ g,
      ENNReal.ofReal (‖f g - coordinateRestriction T θ‖^2)
      ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  have hi (i) := F.integrable_of_bound h π i (c i • coordinateMask (S i)) (hraw.mono fun _ hx => hx i)
  let D := F.problem h π hi hρ
  have he : D.J₀ = π.information := π.fisher
  let R := rectangularOperatorMatrix (coordinateRestriction T)
  refine le_trans ?_ (F.linearVanTrees h π hρ K hK hi (coordinateRestriction T) f hf)
  refine le_trans ?_ ((F.design h π hi hρ).value
    (fun J => ENNReal.ofReal (Matrix.trace (R * J⁻¹ * Rᵀ)))).le
  refine D.target_coverage T S (he.symm ▸ π.posDef) hj (he.symm ▸ hprior) hT c hc hb hcap ?_
  filter_upwards [π.ae_interior,hraw] with θ hθ hu i
  rw [F.problem_information h π hi hρ hθ]
  exact hu i

section Balanced
variable (V : Finset (Fin p)) (S : ι → Finset (Fin p)) {r count : ℕ}
    {j₀ σ ρ₀ : ℝ} {n₀ : ℕ} (hj : 0 < j₀) (hσ : 0 < σ)
    (hprior : (j₀ • (1 : Matrix (Fin p) (Fin p) ℝ) -
      π.information).PosSemidef)
    (hsize : ∀ i, n i ≤ n₀) (hcost : ∀ i, ρ i ≤ ρ₀)
    (hv : V.Nonempty) (hr : 0 < r)
    (hwidth : ∀ i, (V ∩ S i).Nonempty → (V ∩ S i).card = r)
    (hcount : ∀ j ∈ V, (Finset.univ.filter fun i => j ∈ S i).card = count)
    (hraw : ∀ᵐ θ ∂π.law, ∀ i,
      (((n₀ : ℝ) / σ^2) • coordinateMask (S i) - F.info θ i).PosSemidef)
include hj hσ hprior hsize hcost hv hr hwidth hcount hraw

/-- Corollary III.7 on the original histories. Upper bounds on the client
sizes, costs and raw information suffice. The raw matrices can vary with
the parameter, and no separate integrability hypothesis is needed. -/
theorem balancedTarget (f : Ω → E V.card) (hf : Measurable f) :
    ENNReal.ofReal ((V.card : ℝ) /
      (j₀ + (n₀ : ℝ) / σ^2 * count * min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  let c := F.code (π.nonempty.mono interior_subset)
  have hc := (F.encode_finite c).mpr h
  have hk := decode_private K c hρ hK
  rw [← F.encode_risk K c π (fun θ y => ENNReal.ofReal (‖f y - coordinateRestriction V θ‖^2))]
  refine (F.encode c).balancedTarget hc π hρ (decoded K c) hk V S hj hσ hprior hsize hcost hv hr
    hwidth hcount ?_ f hf
  filter_upwards [π.ae_interior,hraw] with θ hθ hb
  rwa [F.encode_info c (interior_subset hθ)]

/-- When the prior term is dominated, the second display of III.7 holds
with constant one half. Dominance forces positive coverage and a positive sample size cap. -/
theorem balancedTarget_rate (hdom : j₀ ≤ (n₀ : ℝ) / σ^2 * count *
    min 1 ((Real.exp (2 * ρ₀) - 1) * n₀ / r)) (f : Ω → E V.card) (hf : Measurable f) :
    ENNReal.ofReal (σ^2 / 2 * max ((V.card : ℝ) / (count * (n₀ : ℝ)))
      ((V.card : ℝ) * r / (count * (Real.exp (2 * ρ₀) - 1) * (n₀ : ℝ)^2))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - coordinateRestriction V θ‖^2)
        ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  let c := F.code (π.nonempty.mono interior_subset)
  have hc := (F.encode_finite c).mpr h
  have hk := decode_private K c hρ hK
  rw [← F.encode_risk K c π (fun θ y => ENNReal.ofReal (‖f y - coordinateRestriction V θ‖^2))]
  refine (F.encode c).balancedTarget_rate hc π hρ (decoded K c) hk V S hj hσ hprior hsize hcost hv hr
    hwidth hcount ?_ hdom f hf
  filter_upwards [π.ae_interior,hraw] with θ hθ hb
  rwa [F.encode_info c (interior_subset hθ)]

end Balanced

end RecordSample
end FormalDP
end
