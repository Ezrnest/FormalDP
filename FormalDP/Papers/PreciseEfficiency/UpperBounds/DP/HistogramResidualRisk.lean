import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramJoint

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramResidualRisk

Finite histogram/profile risk with an explicit query residual.  The index set
`H` is a finite-window placeholder: no topology or measurability on the index
is needed, so callers can instantiate it with a parameter window and keep the
uniformity as `∀ i ∈ H`.  The residual is part of the query, and its
measurability and eventual size are explicit hypotheses.

These are finite-sample identities and upper bounds.  They do not assert
privacy-regime attainment, convergence of profile kernels, or minimax
optimality.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace

namespace FormalDP

variable {d n : ℕ} {ι : Type*}

/-! ## Exact residual risk on a finite window -/

/-- A weighted centered histogram with an explicitly added measurable query
residual has the exact additive profile-noise risk identity, uniformly as a
pointwise statement over an arbitrary index window `H`.

The sample law may depend on the index.  This keeps the theorem usable for
fixed categorical laws as well as for a finite family of local laws, while the
profile certificate remains attached to one fixed noise law. -/
theorem finiteHistogram_profileRisk_quadratic_of_query_residual
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (H : Set ι)
    (P : ι → Measure (Dataset (Option (Fin d)) n))
    [∀ i, IsProbabilityMeasure (P i)]
    (q : CategoricalParameter d) (w : Fin d → ℝ)
    (a : ι → E d)
    (residual : ι → Dataset (Option (Fin d)) n → E d)
    (hresidual : ∀ i, Measurable (residual i))
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    ∀ i ∈ H,
      profileRisk (N.toProfileKernel κ hprofile)
          ((P i).map (fun S =>
            CategoricalHistogram.Weighted.centeredCount q w S + residual i S))
          (quadraticLoss W (a i)) =
        (∫⁻ S, ENNReal.ofReal
          ⟪a i - (CategoricalHistogram.Weighted.centeredCount q w S + residual i S),
            W (a i - (CategoricalHistogram.Weighted.centeredCount q w S + residual i S))⟫
          ∂P i) +
          ENNReal.ofReal (N.weightedSecondMoment W) := by
  intro i hi
  have hquery : Measurable (fun S : Dataset (Option (Fin d)) n =>
      CategoricalHistogram.Weighted.centeredCount q w S + residual i S) :=
    (CategoricalHistogram.Weighted.measurable q w).add (hresidual i)
  exact FiniteDimensionalCenteredNoise.profileRisk_noise_quadratic
    N κ hprofile (P i) W hW
    (fun S : Dataset (Option (Fin d)) n =>
      CategoricalHistogram.Weighted.centeredCount q w S + residual i S)
    hquery (a i)

/-! ## A uniform finite-window upper bound -/

/-- The preceding identity yields a uniform finite-window bound when the
query residual is bounded in Euclidean norm.  The residual contribution is
kept explicit as `2 ‖W‖ R²`; the factor two is the elementary inequality
`(u-v)^T W (u-v) ≤ 2 u^T W u + 2 v^T W v` for a PSD weight. -/
theorem finiteHistogram_profileRisk_quadratic_le_of_query_residual
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (H : Set ι)
    (P : ι → Measure (Dataset (Option (Fin d)) n))
    [∀ i, IsProbabilityMeasure (P i)]
    (q : CategoricalParameter d) (w : Fin d → ℝ)
    (a : ι → E d)
    (residual : ι → Dataset (Option (Fin d)) n → E d)
    (hresidual : ∀ i, Measurable (residual i))
    (R : ℝ) (hR : 0 ≤ R)
    (hresidual_bound : ∀ i S, ‖residual i S‖ ≤ R)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    ∀ i ∈ H,
      profileRisk (N.toProfileKernel κ hprofile)
          ((P i).map (fun S =>
            CategoricalHistogram.Weighted.centeredCount q w S + residual i S))
          (quadraticLoss W (a i)) ≤
        2 * (∫⁻ S, ENNReal.ofReal
          ⟪a i - CategoricalHistogram.Weighted.centeredCount q w S,
            W (a i - CategoricalHistogram.Weighted.centeredCount q w S)⟫ ∂P i) +
          2 * ENNReal.ofReal (‖W‖ * R ^ 2) +
          ENNReal.ofReal (N.weightedSecondMoment W) := by
  obtain ⟨A, hA⟩ := positiveSemidefinite_exists_gram hW
  have hquad_split : ∀ (u v : E d),
      ⟪u - v, W (u - v)⟫ ≤
        2 * ⟪u, W u⟫ + 2 * ⟪v, W v⟫ := by
    intro u v
    have hnorm : ‖A (u - v)‖ ≤ ‖A u‖ + ‖A v‖ := by
      rw [map_sub]
      exact norm_sub_le _ _
    have hsq := (sq_le_sq₀ (norm_nonneg (A (u - v)))
      (add_nonneg (norm_nonneg (A u)) (norm_nonneg (A v)))).mpr hnorm
    calc
      ⟪u - v, W (u - v)⟫ = ‖A (u - v)‖ ^ 2 := by
        rw [← hA, gram_inner, real_inner_self_eq_norm_sq]
      _ ≤ (‖A u‖ + ‖A v‖) ^ 2 := hsq
      _ ≤ 2 * ‖A u‖ ^ 2 + 2 * ‖A v‖ ^ 2 := by
        nlinarith [sq_nonneg (‖A u‖ - ‖A v‖)]
      _ = 2 * ⟪u, W u⟫ + 2 * ⟪v, W v⟫ := by
        simp only [← hA, gram_inner, real_inner_self_eq_norm_sq]

  have hquad_residual : ∀ i S,
      ⟪residual i S, W (residual i S)⟫ ≤ ‖W‖ * R ^ 2 := by
    intro i S
    have hinner : ‖residual i S‖ * ‖W (residual i S)‖ ≤
        ‖residual i S‖ * (‖W‖ * ‖residual i S‖) :=
      mul_le_mul_of_nonneg_left (W.le_opNorm (residual i S))
        (norm_nonneg (residual i S))
    have hsq : ‖residual i S‖ ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ (norm_nonneg (residual i S)) hR).mpr
        (hresidual_bound i S)
    calc
      ⟪residual i S, W (residual i S)⟫ ≤
          ‖residual i S‖ * ‖W (residual i S)‖ :=
        real_inner_le_norm _ _
      _ ≤ ‖residual i S‖ * (‖W‖ * ‖residual i S‖) := hinner
      _ = ‖W‖ * ‖residual i S‖ ^ 2 := by ring
      _ ≤ ‖W‖ * R ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (norm_nonneg W)

  have hpoint : ∀ i S,
      ENNReal.ofReal
          ⟪a i - (CategoricalHistogram.Weighted.centeredCount q w S + residual i S),
            W (a i - (CategoricalHistogram.Weighted.centeredCount q w S + residual i S))⟫ ≤
        2 * ENNReal.ofReal
            ⟪a i - CategoricalHistogram.Weighted.centeredCount q w S,
              W (a i - CategoricalHistogram.Weighted.centeredCount q w S)⟫ +
          2 * ENNReal.ofReal (‖W‖ * R ^ 2) := by
    intro i S
    let u : E d := a i - CategoricalHistogram.Weighted.centeredCount q w S
    let v : E d := residual i S
    have hreal :
        ⟪u - v, W (u - v)⟫ ≤
          2 * ⟪u, W u⟫ + 2 * (‖W‖ * R ^ 2) := by
      have hres : 2 * ⟪v, W v⟫ ≤ 2 * (‖W‖ * R ^ 2) :=
        mul_le_mul_of_nonneg_left (hquad_residual i S)
          (by positivity : (0 : ℝ) ≤ 2)
      linarith [hquad_split u v]
    have hrewrite :
        a i - (CategoricalHistogram.Weighted.centeredCount q w S + residual i S) =
          u - v := by
      dsimp [u, v]
      abel
    have hbase :
        a i - CategoricalHistogram.Weighted.centeredCount q w S = u := by
      rfl
    rw [hrewrite, hbase]
    calc
      ENNReal.ofReal ⟪u - v, W (u - v)⟫ ≤
          ENNReal.ofReal (2 * ⟪u, W u⟫ + 2 * (‖W‖ * R ^ 2)) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = 2 * ENNReal.ofReal ⟪u, W u⟫ +
          2 * ENNReal.ofReal (‖W‖ * R ^ 2) := by
        rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (hW.2 u))
          (mul_nonneg (by positivity)
            (mul_nonneg (norm_nonneg W) (sq_nonneg R))),
          ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num)]
        norm_num

  intro i hi
  have hquery : Measurable (fun S : Dataset (Option (Fin d)) n =>
      CategoricalHistogram.Weighted.centeredCount q w S + residual i S) :=
    (CategoricalHistogram.Weighted.measurable q w).add (hresidual i)
  have hlintegral :
      (∫⁻ S, ENNReal.ofReal
          ⟪a i - (CategoricalHistogram.Weighted.centeredCount q w S + residual i S),
            W (a i - (CategoricalHistogram.Weighted.centeredCount q w S + residual i S))⟫
        ∂P i) ≤
        2 * (∫⁻ S, ENNReal.ofReal
          ⟪a i - CategoricalHistogram.Weighted.centeredCount q w S,
            W (a i - CategoricalHistogram.Weighted.centeredCount q w S)⟫ ∂P i) +
          2 * ENNReal.ofReal (‖W‖ * R ^ 2) := by
    calc
      _ ≤ ∫⁻ S, 2 * ENNReal.ofReal
            ⟪a i - CategoricalHistogram.Weighted.centeredCount q w S,
              W (a i - CategoricalHistogram.Weighted.centeredCount q w S)⟫ +
            2 * ENNReal.ofReal (‖W‖ * R ^ 2) ∂P i :=
        lintegral_mono (hpoint i)
      _ = 2 * (∫⁻ S, ENNReal.ofReal
            ⟪a i - CategoricalHistogram.Weighted.centeredCount q w S,
              W (a i - CategoricalHistogram.Weighted.centeredCount q w S)⟫ ∂P i) +
            2 * ENNReal.ofReal (‖W‖ * R ^ 2) := by
        have hbase_meas : Measurable (fun S : Dataset (Option (Fin d)) n =>
            ENNReal.ofReal
              ⟪a i - CategoricalHistogram.Weighted.centeredCount q w S,
                W (a i - CategoricalHistogram.Weighted.centeredCount q w S)⟫) := by
          have hm := (measurable_quadraticLoss W (a i)).comp
            (CategoricalHistogram.Weighted.measurable (n := n) q w)
          have heq : (fun S : Dataset (Option (Fin d)) n =>
              quadraticLoss W (a i)
                (CategoricalHistogram.Weighted.centeredCount q w S)) =
              (fun S : Dataset (Option (Fin d)) n =>
                ENNReal.ofReal
                  ⟪a i - CategoricalHistogram.Weighted.centeredCount q w S,
                    W (a i - CategoricalHistogram.Weighted.centeredCount q w S)⟫) := by
            funext S
            unfold quadraticLoss
            congr 1
            rw [show CategoricalHistogram.Weighted.centeredCount q w S - a i =
                -(a i - CategoricalHistogram.Weighted.centeredCount q w S) by abel,
              map_neg, inner_neg_left, inner_neg_right]
            simp
          rw [← heq]
          exact hm
        have hscaled_meas : Measurable (fun S : Dataset (Option (Fin d)) n =>
            2 * ENNReal.ofReal
              ⟪a i - CategoricalHistogram.Weighted.centeredCount q w S,
                W (a i - CategoricalHistogram.Weighted.centeredCount q w S)⟫) :=
          hbase_meas.const_mul _
        rw [lintegral_add_left hscaled_meas]
        rw [lintegral_const_mul (2 : ℝ≥0∞) hbase_meas]
        simp [measure_univ]
  calc
    _ = (∫⁻ S, ENNReal.ofReal
          ⟪a i - (CategoricalHistogram.Weighted.centeredCount q w S + residual i S),
            W (a i - (CategoricalHistogram.Weighted.centeredCount q w S + residual i S))⟫
        ∂P i) + ENNReal.ofReal (N.weightedSecondMoment W) := by
      rw [FiniteDimensionalCenteredNoise.profileRisk_noise_quadratic
        N κ hprofile (P i) W hW
        (fun S : Dataset (Option (Fin d)) n =>
          CategoricalHistogram.Weighted.centeredCount q w S + residual i S)
        hquery (a i)]
    _ ≤ (2 * (∫⁻ S, ENNReal.ofReal
          ⟪a i - CategoricalHistogram.Weighted.centeredCount q w S,
            W (a i - CategoricalHistogram.Weighted.centeredCount q w S)⟫ ∂P i) +
          2 * ENNReal.ofReal (‖W‖ * R ^ 2)) +
        ENNReal.ofReal (N.weightedSecondMoment W) :=
      add_le_add_left hlintegral _

/-! ## Source-space finite-partition bridge -/

/-- The same residual identity can be used before pushing the data through a
finite partition.  The recordwise label map is kept in the query, so the
statement applies to an arbitrary source-space sample law and does not
silently replace it by an iid categorical law. -/
theorem finitePartition_profileRisk_quadratic_of_source_query_residual
    {X : Type*} [MeasurableSpace X]
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : CategoricalParameter d) (w : Fin d → ℝ)
    (residual : Dataset X n → E d) (hresidual : Measurable residual)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) (a : E d) :
    profileRisk (N.toProfileKernel κ hprofile)
        (P.map (fun S =>
          CategoricalHistogram.Weighted.centeredCount q w (fun i => f (S i)) +
            residual S))
        (quadraticLoss W a) =
      (∫⁻ S, ENNReal.ofReal
        ⟪a - (CategoricalHistogram.Weighted.centeredCount q w (fun i => f (S i)) +
            residual S),
          W (a - (CategoricalHistogram.Weighted.centeredCount q w (fun i => f (S i)) +
            residual S))⟫ ∂P) +
        ENNReal.ofReal (N.weightedSecondMoment W) := by
  have hlabel : Measurable (fun S : Dataset X n =>
      fun i => f (S i)) := by
    exact Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
  have hquery : Measurable (fun S : Dataset X n =>
      CategoricalHistogram.Weighted.centeredCount q w (fun i => f (S i)) + residual S) := by
    exact (CategoricalHistogram.Weighted.measurable q w).comp hlabel |>.add hresidual
  exact N.profileRisk_noise_quadratic κ hprofile P W hW
    (fun S : Dataset X n =>
      CategoricalHistogram.Weighted.centeredCount q w (fun i => f (S i)) + residual S)
    hquery a

/-! ## Source-law upper bound through a fixed partition -/

/-- A residual which factors through the finite partition can be fed directly
to the finite-histogram upper bound after pushing each source sample through
its recordwise labels.  The source law is arbitrary: no categorical-law
identification, partition attainment, or limit is inferred here. -/
theorem finitePartition_profileRisk_quadratic_le_of_source_factorized_residual
    {X : Type*} [MeasurableSpace X]
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (H : Set ι)
    (P : ι → Measure (Dataset X n))
    [∀ i, IsProbabilityMeasure (P i)]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : CategoricalParameter d) (w : Fin d → ℝ)
    (a : ι → E d)
    (residual : Dataset (Option (Fin d)) n → E d)
    (hresidual : Measurable residual)
    (R : ℝ) (hR : 0 ≤ R)
    (hresidual_bound : ∀ S, ‖residual S‖ ≤ R)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    ∀ i ∈ H,
      profileRisk (N.toProfileKernel κ hprofile)
          (((P i).map (fun S => fun j => f (S j))).map (fun S =>
            CategoricalHistogram.Weighted.centeredCount q w S + residual S))
          (quadraticLoss W (a i)) ≤
        2 * (∫⁻ S, ENNReal.ofReal
          ⟪a i - CategoricalHistogram.Weighted.centeredCount q w S,
            W (a i - CategoricalHistogram.Weighted.centeredCount q w S)⟫
          ∂(P i).map (fun S => fun j => f (S j))) +
          2 * ENNReal.ofReal (‖W‖ * R ^ 2) +
          ENNReal.ofReal (N.weightedSecondMoment W) := by
  let F : Dataset X n → Dataset (Option (Fin d)) n := fun S j => f (S j)
  have hF : Measurable F := by
    exact Measurable.of_eval (fun j => hf.comp (measurable_pi_apply j))
  let P' : ι → Measure (Dataset (Option (Fin d)) n) := fun i => (P i).map F
  letI (i : ι) : IsProbabilityMeasure (P' i) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have h := finiteHistogram_profileRisk_quadratic_le_of_query_residual
    N κ hprofile H P' q w a (fun _ S => residual S)
      (fun _ => hresidual) R hR (fun _ S => hresidual_bound S) W hW
  simpa only [P', F] using h

/-! ## Explicit iid categorical specialization -/

/-- An explicit one-record law identity upgrades the source-space bridge to an
iid categorical sample law.  The identity is a premise: this theorem does
not infer categoricality, partition attainment, or a projective limit. -/
theorem finitePartition_profileRisk_quadratic_le_of_source_iid_factorized_residual
    {X : Type*} [MeasurableSpace X]
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (H : Set ι)
    (P : ι → Measure X)
    [∀ i, IsProbabilityMeasure (P i)]
    (f : X → Option (Fin d)) (hf : Measurable f)
    (q : CategoricalParameter d)
    (hLaw : ∀ i, (P i).map f = categoricalLaw q)
    (w : Fin d → ℝ)
    (a : ι → E d)
    (residual : Dataset (Option (Fin d)) n → E d)
    (hresidual : Measurable residual)
    (R : ℝ) (hR : 0 ≤ R)
    (hresidual_bound : ∀ S, ‖residual S‖ ≤ R)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    ∀ i ∈ H,
      profileRisk (N.toProfileKernel κ hprofile)
          (((iidLaw (P i) n).map (fun S => fun j => f (S j))).map (fun S =>
            CategoricalHistogram.Weighted.centeredCount q w S + residual S))
          (quadraticLoss W (a i)) ≤
        2 * (∫⁻ S, ENNReal.ofReal
          ⟪a i - CategoricalHistogram.Weighted.centeredCount q w S,
            W (a i - CategoricalHistogram.Weighted.centeredCount q w S)⟫
          ∂iidLaw (categoricalLaw q) n) +
          2 * ENNReal.ofReal (‖W‖ * R ^ 2) +
          ENNReal.ofReal (N.weightedSecondMoment W) := by
  have hLaw' : ∀ i,
      (iidLaw (P i) n).map (fun S => fun j => f (S j)) =
        iidLaw (categoricalLaw q) n := by
    intro i
    calc
      (iidLaw (P i) n).map (fun S => fun j => f (S j)) =
          iidLaw ((P i).map f) n := iidLaw_map (P i) n f hf
      _ = iidLaw (categoricalLaw q) n := by rw [hLaw i]
  have h := finiteHistogram_profileRisk_quadratic_le_of_query_residual
    N κ hprofile H (fun _ => iidLaw (categoricalLaw q) n) q w a
      (fun _ S => residual S) (fun _ => hresidual) R hR
      (fun _ S => hresidual_bound S) W hW
  intro i hi
  have hmap :
      (((iidLaw (P i) n).map (fun S => fun j => f (S j))).map (fun S =>
        CategoricalHistogram.Weighted.centeredCount q w S + residual S)) =
        (iidLaw (categoricalLaw q) n).map (fun S =>
          CategoricalHistogram.Weighted.centeredCount q w S + residual S) := by
    exact congrArg (fun μ : Measure (Dataset (Option (Fin d)) n) =>
      μ.map (fun S => CategoricalHistogram.Weighted.centeredCount q w S + residual S))
      (hLaw' i)
  rw [hmap]
  exact h i hi

end FormalDP
end
