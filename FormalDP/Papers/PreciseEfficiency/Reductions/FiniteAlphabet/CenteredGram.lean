import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.Configuration

/-!
# Centered finite-alphabet configurations

The manuscript SDP uses the probability-centered Gram matrix rather than the
anchored categorical coordinates. All singular Grams are retained.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace Matrix Matrix.Norms.Elementwise
namespace FormalDP
variable {m d : ℕ}

/-- Exactly the centered, diameter-one Gram inequalities of the manuscript. -/
def finiteAlphabetGramRegion (π : Fin m → ℝ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  {G | G.PosSemidef ∧ G *ᵥ π = 0 ∧ ∀ i j, G i i+G j j-2*G i j ≤ 1}

/-- A centered finite configuration gives a feasible SDP Gram. -/
theorem finiteAlphabetGram_mem {π : Fin m → ℝ} (v : Fin m → E d)
    (hc : ∑ i, π i • v i = 0) (hd : DiameterLE v 1) :
    Matrix.gram ℝ v ∈ finiteAlphabetGramRegion π := by
  refine ⟨Matrix.posSemidef_gram ℝ v, ?_, ?_⟩
  · ext i
    change (∑ j, ⟪v i,v j⟫*π j) = 0
    have hh := congrArg (fun z => ⟪v i,z⟫) hc
    simpa only [inner_sum, inner_smul_right, inner_zero_right, mul_comm] using hh
  · intro i j
    rw [categoricalGram_distance]
    nlinarith [hd i j, norm_nonneg (v i-v j)]

/-- Every PSD Gram, including a singular one, has a realization in alphabet dimension. -/
theorem finiteAlphabetGram_exists_realization {π : Fin m → ℝ}
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G ∈ finiteAlphabetGramRegion π) :
    ∃ v : Fin m → E m, (∑ i, π i • v i) = 0 ∧ DiameterLE v 1 ∧ Matrix.gram ℝ v = G := by
  have hp : PositiveSemidefinite ((operatorMatrix m).symm G) :=
    (operatorMatrix_posSemidef_iff _).mp (by simpa using hG.1)
  obtain ⟨B, hB⟩ := positiveSemidefinite_exists_gram hp
  let v := fun i : Fin m => B (EuclideanSpace.basisFun (Fin m) ℝ i)
  have he : Matrix.gram ℝ v = G := by
    have hb : operatorMatrix m (gram B) = G := by rw [hB]; simp
    rw [← hb]
    ext i j
    rw [operatorMatrix_apply, gram_inner]
    rfl
  have hc : ∑ i, π i • v i = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [sum_inner, inner_sum, real_inner_smul_left, inner_smul_right]
    have hz (i : Fin m) : (∑ j, ⟪v i,v j⟫*π j) = 0 := by
      have hh := congrFun hG.2.1 i
      rw [← he] at hh
      exact hh
    simp_rw [mul_comm (π _) ⟪_,_⟫, real_inner_comm (v _) (v _), hz, mul_zero, Finset.sum_const_zero]
  refine ⟨v, hc, ?_, he⟩
  intro i j
  have hh := hG.2.2 i j
  rw [← he, categoricalGram_distance] at hh
  nlinarith [norm_nonneg (v i-v j)]


/-- Probability centering and diameter one place every point in the unit ball. -/
theorem finiteAlphabet_centered_norm_le {π : Fin m → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hπsum : ∑ i, π i = 1) {v : Fin m → E d}
    (hc : ∑ i, π i • v i = 0) (hd : DiameterLE v 1) (i : Fin m) : ‖v i‖ ≤ 1 := by
  have he : v i = ∑ j, π j • (v i-v j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hπsum, one_smul, hc, sub_zero]
  rw [he]
  calc
    _ ≤ ∑ j, ‖π j • (v i-v j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, π j := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hπ j)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hd i j) (hπ j)
    _ = 1 := hπsum

/-- The centered region is a closed slice of the already compact anchored region. -/
theorem finiteAlphabetGramRegion_eq_inter {π : Fin m → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hπsum : ∑ i, π i = 1) :
    finiteAlphabetGramRegion π = categoricalGramRegion m ∩ {G | G *ᵥ π = 0} := by
  ext G
  constructor
  · intro hG
    obtain ⟨v, hc, hd, he⟩ := finiteAlphabetGram_exists_realization hG
    refine ⟨⟨hG.1, ?_, hG.2.2⟩, hG.2.1⟩
    intro i
    rw [← he]
    change ⟪v i,v i⟫ ≤ 1
    rw [real_inner_self_eq_norm_sq]
    nlinarith [finiteAlphabet_centered_norm_le hπ hπsum hc hd i, norm_nonneg (v i)]
  · rintro ⟨hG, hc⟩
    exact ⟨hG.1, hc, hG.2.2⟩

/-- Compactness includes singular configurations and requires only probability weights. -/
theorem finiteAlphabetGramRegion_isCompact {π : Fin m → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hπsum : ∑ i, π i = 1) : IsCompact (finiteAlphabetGramRegion π) := by
  rw [finiteAlphabetGramRegion_eq_inter hπ hπsum]
  apply (categoricalGramRegion_isCompact m).inter_right
  exact isClosed_eq (by unfold Matrix.mulVec dotProduct; fun_prop) continuous_const

end FormalDP
