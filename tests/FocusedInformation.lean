import FormalDP.PrivateStatistics.MatrixClient

/-! Single-client information without transcript or posterior assumptions. -/
open FormalDP MeasureTheory ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {p n : ℕ} {ρ : ℝ}

-- The scalar bound has a zero-budget endpoint, regardless of the readout.
example {P : Measure X} [IsProbabilityMeasure P] (s : Score P p)
    (M : Mechanism X Y n) (h : IsZCDP M 0) :
    Matrix.trace (operatorMatrix p (fisherInformation (kernelScore (iidScore s n) M.kernel))) ≤ 0 := by
  simpa using singleClient_zcdp_information M s le_rfl h

-- General records can have different sample spaces, and J may be singular.
example {D : Fin n → Type*} [∀ i, MeasurableSpace (D i)]
    (ν : (i : Fin n) → Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : (i : Fin n) → Score (ν i) p) (K : Kernel (∀ i, D i) Y) [IsMarkovKernel K]
    (hρ : 0 ≤ ρ) (h : IsSampleZCDP K ρ) :
    let S := independentScore ν s
    let J := operatorMatrix p (fisherInformation S)
    let A := operatorMatrix p (fisherInformation (kernelScore S K))
    let hJ : J.PosSemidef := (operatorMatrix_posSemidef_iff _).mpr
      (fisherInformation_positiveSemidefinite S)
    Matrix.trace (rangeInverse hJ.isHermitian * A) ≤ (Real.exp (2 * ρ) - 1) * n := by
  simpa only [Fintype.card_fin] using
    (singleClient_matrix_zcdp_information ν s K hρ (isProductZCDP_iff_sample.mpr h)).2.2
