import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.Configuration
import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.EuclideanLoss

/-!
# Papers / PreciseEfficiency / Applications / Categorical / ThreeInfoRegion

The three-category specialization of the finite-alphabet diameter region.
The result records the exact matrix constraints used in the manuscript.  The
loss-specific matrices below are certified feasible candidates; this module
does not claim their optimality for every loss.
-/

noncomputable section
open scoped Matrix
namespace FormalDP

/-- The symmetric matrix with diagonal entries `a,b` and off-diagonal entry `c`. -/
def categoricalThreeGram (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, c; c, b]

/-- Entrywise form of the three-category Gram constraints. -/
theorem categoricalThreeGram_mem_iff (a b c : ℝ) :
    categoricalThreeGram a b c ∈ categoricalGramRegion 2 ↔
      (categoricalThreeGram a b c).PosSemidef ∧ a ≤ 1 ∧ b ≤ 1 ∧
        a + b - 2 * c ≤ 1 := by
  constructor
  · intro h
    refine ⟨h.1, ?_, ?_, ?_⟩
    · simpa [categoricalThreeGram] using h.2.1 (0 : Fin 2)
    · simpa [categoricalThreeGram] using h.2.1 (1 : Fin 2)
    · simpa [categoricalThreeGram] using h.2.2 (0 : Fin 2) (1 : Fin 2)
  · rintro ⟨hp, ha, hb, hc⟩
    refine ⟨hp, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [categoricalThreeGram] using ha
      · simpa [categoricalThreeGram] using hb
    · intro i j
      fin_cases i <;> fin_cases j
      · simp [categoricalThreeGram]
        ring_nf
        norm_num
      · simp [categoricalThreeGram]
        nlinarith [hc]
      · simp [categoricalThreeGram]
        nlinarith [hc]
      · simp [categoricalThreeGram]
        ring_nf
        norm_num

/-- Every feasible three-category Gram has the displayed symmetric form. -/
theorem categoricalGramRegion_two_eq :
    categoricalGramRegion 2 =
      {J | ∃ a b c : ℝ, J = categoricalThreeGram a b c ∧
        (categoricalThreeGram a b c).PosSemidef ∧ a ≤ 1 ∧ b ≤ 1 ∧
          a + b - 2 * c ≤ 1} := by
  ext J
  constructor
  · intro hJ
    let a : ℝ := J 0 0
    let b : ℝ := J 1 1
    let c : ℝ := J 0 1
    have hsym : J 1 0 = J 0 1 := by
      have h := congrFun (congrFun hJ.1.isHermitian (0 : Fin 2)) (1 : Fin 2)
      simpa [Matrix.conjTranspose] using h
    have hmatrix : J = categoricalThreeGram a b c := by
      ext i j
      fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · change J 1 0 = J 0 1
        exact hsym
      · rfl
    refine ⟨a, b, c, hmatrix, ?_⟩
    have hcat : categoricalThreeGram a b c ∈ categoricalGramRegion 2 := by
      rw [← hmatrix]
      exact hJ
    exact categoricalThreeGram_mem_iff a b c |>.mp hcat
  · rintro ⟨a, b, c, rfl, h⟩
    exact categoricalThreeGram_mem_iff a b c |>.mpr h

/-- The actual three-category information region has the manuscript's explicit form. -/
theorem categorical_diameterInformationRegion_two (q : CategoricalParameter 2) :
    diameterMatrixInformationRegion (categoricalProbabilityScore q) =
      {J | ∃ a b c : ℝ, J = categoricalThreeGram a b c ∧
        (categoricalThreeGram a b c).PosSemidef ∧ a ≤ 1 ∧ b ≤ 1 ∧
          a + b - 2 * c ≤ 1} := by
  rw [categorical_diameterInformationRegion q, categoricalGramRegion_two_eq]

/-- Isotropic loss candidate from the regular three-category simplex. -/
def categoricalThreeIsoGram : Matrix (Fin 2) (Fin 2) ℝ :=
  categoricalThreeGram 1 1 (1 / 2)

/-- An anisotropic loss candidate from the indicated two-dimensional realization. -/
def categoricalThreeAnisoGram : Matrix (Fin 2) (Fin 2) ℝ :=
  categoricalThreeGram 1 (2 / 3) (1 / 3)

/-- The isotropic candidate is the regular-simplex Gram. -/
theorem categoricalThreeIsoGram_eq_simplex :
    categoricalThreeIsoGram = categoricalSimplexGram 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [categoricalThreeIsoGram, categoricalThreeGram, categoricalSimplexGram,
      categoricalFullProbabilityWeight, Matrix.vecMulVec_apply]

/-- Vectors realizing the anisotropic candidate Gram. -/
def categoricalThreeAnisoVectors : Fin 2 → E 2 := fun i => match i with
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![(1 : ℝ) / 3, Real.sqrt 5 / 3]

/-- The anisotropic candidate has the advertised Gram factorization. -/
theorem categoricalThreeAnisoGram_eq_gram :
    categoricalThreeAnisoGram = Matrix.gram ℝ categoricalThreeAnisoVectors := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [categoricalThreeAnisoGram, categoricalThreeGram, categoricalThreeAnisoVectors,
      Matrix.gram, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  · simp [categoricalThreeAnisoGram, categoricalThreeGram, categoricalThreeAnisoVectors,
      Matrix.gram, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  · simp [categoricalThreeAnisoGram, categoricalThreeGram, categoricalThreeAnisoVectors,
      Matrix.gram, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  · simp [categoricalThreeAnisoGram, categoricalThreeGram, categoricalThreeAnisoVectors,
      Matrix.gram, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num

/-- Both manuscript candidate matrices are feasible points of the region. -/
theorem categoricalThreeIsoGram_mem :
    categoricalThreeIsoGram ∈ categoricalGramRegion 2 := by
  rw [categoricalThreeIsoGram_eq_simplex]
  exact categoricalSimplexGram_mem 2

theorem categoricalThreeAnisoGram_posSemidef :
    categoricalThreeAnisoGram.PosSemidef := by
  rw [categoricalThreeAnisoGram_eq_gram]
  exact Matrix.posSemidef_gram ℝ _

theorem categoricalThreeAnisoGram_posDef :
    categoricalThreeAnisoGram.PosDef := by
  apply categoricalThreeAnisoGram_posSemidef.posDef_iff_det_ne_zero.mpr
  norm_num [categoricalThreeAnisoGram, categoricalThreeGram, Matrix.det_fin_two]

theorem categoricalThreeAnisoGram_mem :
    categoricalThreeAnisoGram ∈ categoricalGramRegion 2 := by
  refine ⟨categoricalThreeAnisoGram_posSemidef, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [categoricalThreeAnisoGram, categoricalThreeGram]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [categoricalThreeAnisoGram, categoricalThreeGram]

end FormalDP
