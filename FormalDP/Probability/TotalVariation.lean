import FormalDP.Probability.IID
import FormalDP.Probability.TestingDivergence

/-! Event total variation, kernel contraction and iid comparison. -/

section

/-! Probability TV, normalized as the supremum of measurable-event probability differences. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Event-based total variation; no density representation occurs in this definition. -/
def probabilityTV (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : ℝ≥0∞ :=
  ⨆ (A : Set X) (_ : MeasurableSet A), ENNReal.ofReal |P.real A - Q.real A|

/-- `probabilityTV` only depends on the two measures.  This is the transport that lets a
bound stated with one spelling of a probability law be used with another; `rw` cannot do it
directly because the probability instances sit in the arguments. -/
theorem probabilityTV_congr_measure {P Q P' Q' : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] (hP : P = P') (hQ : Q = Q') :
    probabilityTV P Q = probabilityTV P' Q' := by
  subst hP
  subst hQ
  rfl

/-- Every measurable event is bounded by probability TV. -/
theorem probabilityTV_event_le (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set X) (hA : MeasurableSet A) :
    ENNReal.ofReal |P.real A - Q.real A| ≤ probabilityTV P Q := by
  exact le_iSup_of_le A (le_iSup_of_le hA le_rfl)

/-- Probability TV is finite and at most one. -/
theorem probabilityTV_le_one (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probabilityTV P Q ≤ 1 := by
  apply iSup_le
  intro A
  apply iSup_le
  intro hA
  have habs : |P.real A - Q.real A| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := P) (s := A),
      measureReal_nonneg (μ := Q) (s := A), measureReal_le_one (μ := P) (s := A),
      measureReal_le_one (μ := Q) (s := A)]
  simpa using ENNReal.ofReal_le_ofReal habs

/-- The event-based convention is symmetric. -/
theorem probabilityTV_symm (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probabilityTV P Q = probabilityTV Q P := by
  simp only [probabilityTV, abs_sub_comm]

theorem probabilityTV_self (P : Measure X) [IsProbabilityMeasure P] :
    probabilityTV P P = 0 := by
  simp [probabilityTV]

/-- The one-sided event comparison used to lift TV bounds through randomized tests. -/
theorem probabilityTV_event_oneSided_le (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Set X) (hA : MeasurableSet A) :
    P A ≤ Q A + probabilityTV P Q := by
  have htop : probabilityTV P Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one P Q)
  rw [← ofReal_measureReal, ← ofReal_measureReal]
  rw [← ENNReal.ofReal_toReal htop]
  rw [← ENNReal.ofReal_add (measureReal_nonneg) (ENNReal.toReal_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  calc
    P.real A ≤ Q.real A + |P.real A - Q.real A| := by linarith [le_abs_self (P.real A - Q.real A)]
    _ ≤ Q.real A + (probabilityTV P Q).toReal := by
      gcongr
      simpa using ENNReal.toReal_mono htop (probabilityTV_event_le P Q A hA)

/-- TV controls the expectation of every measurable `[0,1]`-valued randomized test,
without a common dominating measure. -/
theorem RandomizedTest.rejection_le_add_probabilityTV (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (φ : RandomizedTest X) :
    φ.rejection P ≤ φ.rejection Q + probabilityTV P Q := by
  simpa only [one_mul] using
    randomizedTest_rejection_le_of_event_le Q P 1 (probabilityTV P Q)
      (fun A hA => by simpa using probabilityTV_event_oneSided_le P Q A hA) φ

/-! A bounded-test form of the TV variational inequality.  This is the
oscillation estimate needed when a pointwise privacy comparison is averaged
over a random record. -/

/-- A measurable real function with pointwise bounds `m ≤ g ≤ M` has
expectation difference at most its oscillation times probability TV.  The
proof normalizes the function to a `[0,1]` randomized test, so no common
dominating measure is required. -/
theorem integral_sub_le_probabilityTV_of_bounds
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (g : X → ℝ) (hg : Measurable g) (m M : ℝ)
    (hm : ∀ x, m ≤ g x) (hM : ∀ x, g x ≤ M) :
    (∫ x, g x ∂P) - (∫ x, g x ∂Q) ≤
      (M - m) * (probabilityTV P Q).toReal := by
  have hwidth : 0 ≤ M - m := by
    haveI : Nonempty X := nonempty_of_isProbabilityMeasure P
    obtain ⟨x⟩ := ‹Nonempty X›
    linarith [hm x, hM x]
  let B : ℝ := |m| + |M| + 1
  have hg_bound : ∀ x, ‖g x‖ ≤ B := by
    intro x
    rw [Real.norm_eq_abs, abs_le]
    dsimp [B]
    constructor
    · have hm' : -|m| ≤ g x := (neg_abs_le m).trans (hm x)
      linarith [le_abs_self M, abs_nonneg m, abs_nonneg M]
    · have hM' : g x ≤ |M| := (hM x).trans (le_abs_self M)
      linarith [le_abs_self m, abs_nonneg m, abs_nonneg M]
  have hg_int (R : Measure X) [IsProbabilityMeasure R] : Integrable g R :=
    Integrable.of_bound hg.aestronglyMeasurable B
      (Filter.Eventually.of_forall hg_bound)
  by_cases hzero : M = m
  · have hgeq : ∀ x, g x = m := by
      intro x
      exact le_antisymm (by simpa [hzero] using hM x) (hm x)
    simp_rw [show g = fun _ => m from funext hgeq]
    simp [hzero]
  · have hpos : 0 < M - m :=
      lt_of_le_of_ne hwidth (Ne.symm (sub_ne_zero.mpr hzero))
    let u : X → ℝ := fun x => (g x - m) / (M - m)
    have hu_meas : Measurable u := (hg.sub measurable_const).div_const _
    have hu0 : ∀ x, 0 ≤ u x := fun x =>
      div_nonneg (sub_nonneg.mpr (hm x)) hpos.le
    have hu1 : ∀ x, u x ≤ 1 := by
      intro x
      apply (div_le_iff₀ hpos).mpr
      linarith [hM x]
    have hu_int (R : Measure X) [IsProbabilityMeasure R] : Integrable u R :=
      Integrable.of_bound hu_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hu0 x)]
          exact hu1 x)
    let φ : RandomizedTest X := {
      toFun := fun x => ENNReal.ofReal (u x)
      measurable := ENNReal.measurable_ofReal.comp hu_meas
      le_one := fun x => by
        rw [ENNReal.ofReal_le_one]
        exact hu1 x }
    have hφ := φ.rejection_le_add_probabilityTV P Q
    have htv : probabilityTV P Q ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one P Q)
    have hsum : φ.rejection Q + probabilityTV P Q ≠ ∞ := by
      exact ENNReal.add_ne_top.mpr
        ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (φ.rejection_le_one Q), htv⟩
    have hreal := ENNReal.toReal_mono hsum hφ
    have hRP : φ.rejection P = ENNReal.ofReal (∫ x, u x ∂P) := by
      rw [RandomizedTest.rejection]
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hu_int P)
        (Filter.Eventually.of_forall hu0)).symm
    have hRQ : φ.rejection Q = ENNReal.ofReal (∫ x, u x ∂Q) := by
      rw [RandomizedTest.rejection]
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hu_int Q)
        (Filter.Eventually.of_forall hu0)).symm
    rw [hRP, hRQ] at hreal
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top htv,
      ENNReal.toReal_ofReal
        (integral_nonneg_of_ae (Filter.Eventually.of_forall hu0)),
      ENNReal.toReal_ofReal
        (integral_nonneg_of_ae (Filter.Eventually.of_forall hu0))] at hreal
    have hureal : (∫ x, u x ∂P) - (∫ x, u x ∂Q) ≤
        (probabilityTV P Q).toReal := by
      linarith
    have heq (R : Measure X) [IsProbabilityMeasure R] :
        (∫ x, g x ∂R) = m + (M - m) * (∫ x, u x ∂R) := by
      have hpoint : g = fun x => m + (M - m) * u x := by
        funext x
        dsimp [u]
        field_simp
        ring
      rw [hpoint,
        integral_add (integrable_const m) ((hu_int R).const_mul (M - m)),
        integral_const, integral_const_mul]
      simp
    rw [heq P, heq Q]
    calc
      m + (M - m) * ∫ (x : X), u x ∂P -
          (m + (M - m) * ∫ (x : X), u x ∂Q) =
          (M - m) * ((∫ x, u x ∂P) - (∫ x, u x ∂Q)) := by ring
      _ ≤ (M - m) * (probabilityTV P Q).toReal :=
        mul_le_mul_of_nonneg_left hureal hwidth

theorem probabilityTV_bind_event_le_add {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure X) (K : Kernel X Y)
    [IsMarkovKernel K] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set Y) (hA : MeasurableSet A) :
    (P.bind K) A ≤ (Q.bind K) A + probabilityTV P Q := by
  let φ := RandomizedTest.indicator A hA
  have h := φ.kernelComap K |>.rejection_le_add_probabilityTV P Q
  simpa [φ, RandomizedTest.rejection_kernelComap, RandomizedTest.rejection_indicator] using h

/-- A Markov kernel cannot increase probability TV. This is the measure-level
single-coordinate comparison needed before any product-law iteration. -/
theorem probabilityTV_bind_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure X) (K : Kernel X Y) [IsMarkovKernel K]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probabilityTV (P.bind K) (Q.bind K) ≤ probabilityTV P Q := by
  have htop : probabilityTV P Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one P Q)
  apply iSup_le
  intro A
  apply iSup_le
  intro hA
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  have hPQ := probabilityTV_bind_event_le_add P Q K A hA
  have hQP := probabilityTV_bind_event_le_add Q P K A hA
  rw [probabilityTV_symm] at hQP
  have hsumP : (Q.bind K) A + probabilityTV P Q ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htop⟩
  have hsumQ : (P.bind K) A + probabilityTV P Q ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htop⟩
  have hPQreal := ENNReal.toReal_mono hsumP hPQ
  have hQPreal := ENNReal.toReal_mono hsumQ hQP
  rw [ENNReal.toReal_add (measure_ne_top _ _) htop] at hPQreal hQPreal
  change |((P.bind K) A).toReal - ((Q.bind K) A).toReal| ≤ (probabilityTV P Q).toReal
  rw [abs_le]
  constructor <;> linarith

/-- Deterministic measurable maps are a special case of Markov-kernel
contraction for probability TV. -/
theorem probabilityTV_map_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure X) (f : X → Y) (hf : Measurable f)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    @probabilityTV Y _ (P.map f) (Q.map f)
      (Measure.isProbabilityMeasure_map hf.aemeasurable)
      (Measure.isProbabilityMeasure_map hf.aemeasurable) ≤ probabilityTV P Q := by
  letI : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure (Q.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  let K : Kernel X Y := Kernel.deterministic f hf
  have hmap (R : Measure X) [IsProbabilityMeasure R] : R.bind K = R.map f := by
    ext A hA
    rw [Measure.bind_apply hA K.aemeasurable]
    dsimp [K]
    simp_rw [Kernel.deterministic_apply]
    simp_rw [Measure.dirac_apply' _ hA]
    rw [Measure.map_apply hf hA]
    have hindicator : (fun a : X => A.indicator (1 : Y → ℝ≥0∞) (f a)) =
        (f ⁻¹' A).indicator (1 : X → ℝ≥0∞) := by
      funext a
      by_cases ha : f a ∈ A <;> simp [ha]
    change (∫⁻ a : X, A.indicator (1 : Y → ℝ≥0∞) (f a) ∂R) = R (f ⁻¹' A)
    rw [hindicator]
    exact lintegral_indicator_one (μ := R) (hf hA)
  have htv := probabilityTV_bind_le P Q K
  simpa only [hmap P, hmap Q] using htv

/-! A measurable measure-preserving equivalence preserves event-based TV. -/
theorem probabilityTV_measurePreserving_equiv_eq
    {Y : Type*} [MeasurableSpace Y] (e : X ≃ᵐ Y)
    (P Q : Measure X) (P' Q' : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hP : MeasurePreserving e P P') (hQ : MeasurePreserving e Q Q') :
    probabilityTV P' Q' = probabilityTV P Q := by
  apply le_antisymm
  · have h := probabilityTV_map_le P Q e e.measurable
    simpa only [hP.map_eq, hQ.map_eq] using h
  · have h := probabilityTV_map_le P' Q' e.symm e.symm.measurable
    simpa only [hP.symm.map_eq, hQ.symm.map_eq] using h

/-- A common product factor cannot increase event-based total variation. -/
theorem probabilityTV_prod_left_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν] :
    probabilityTV (P.prod ν) (Q.prod ν) ≤ probabilityTV P Q := by
  let K : Kernel X (X × Y) := Kernel.id ×ₖ Kernel.const X ν
  have hprod (R : Measure X) [IsProbabilityMeasure R] : R.bind K = R.prod ν := by
    ext A hA
    rw [Measure.bind_apply hA K.aemeasurable]
    dsimp [K]
    simp_rw [Kernel.id_prod_apply' (Kernel.const X ν) _ hA]
    simp only [Kernel.const_apply]
    rw [Measure.prod_apply hA]
  have htv := probabilityTV_bind_le P Q K
  simpa only [hprod P, hprod Q] using htv

/-- A common product factor on the left cannot increase event-based total
variation. -/
theorem probabilityTV_prod_right_le {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν] :
    probabilityTV (ν.prod P) (ν.prod Q) ≤ probabilityTV P Q := by
  let K : Kernel X (Y × X) := Kernel.const X ν ×ₖ Kernel.id
  have hprod (R : Measure X) [IsProbabilityMeasure R] : R.bind K = ν.prod R := by
    ext A hA
    rw [Measure.bind_apply hA K.aemeasurable]
    dsimp [K]
    simp_rw [Kernel.prod_apply]
    simp only [Kernel.const_apply, Kernel.id_apply]
    simp_rw [Measure.prod_apply_symm hA]
    simp_rw [MeasureTheory.lintegral_dirac' _ (measurable_measure_prodMk_right hA)]
  have htv := probabilityTV_bind_le P Q K
  simpa only [hprod P, hprod Q] using htv

/-- Probability TV obeys the triangle inequality on probability laws. -/
theorem probabilityTV_triangle (P Q R : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    probabilityTV P R ≤ probabilityTV P Q + probabilityTV Q R := by
  have hPQtop : probabilityTV P Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one P Q)
  have hQRtop : probabilityTV Q R ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one Q R)
  have hsum : probabilityTV P Q + probabilityTV Q R ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hPQtop, hQRtop⟩
  apply iSup_le
  intro A
  apply iSup_le
  intro hA
  rw [← ENNReal.ofReal_toReal hsum]
  apply ENNReal.ofReal_le_ofReal
  calc
    |P.real A - R.real A| ≤ |P.real A - Q.real A| + |Q.real A - R.real A| := by
      rw [show P.real A - R.real A =
        (P.real A - Q.real A) + (Q.real A - R.real A) by ring]
      exact abs_add_le _ _
    _ ≤ (probabilityTV P Q).toReal + (probabilityTV Q R).toReal := by
      gcongr
      · simpa using ENNReal.toReal_mono hPQtop (probabilityTV_event_le P Q A hA)
      · simpa using ENNReal.toReal_mono hQRtop (probabilityTV_event_le Q R A hA)
    _ = (probabilityTV P Q + probabilityTV Q R).toReal := by
      rw [ENNReal.toReal_add hPQtop hQRtop]

/-- One telescoping step for two independent product laws. Iterating this step
over coordinates is the finite-product TV bound required by record arguments. -/
theorem probabilityTV_prod_telescope_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure X) (R S : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    probabilityTV (P.prod R) (Q.prod S) ≤ probabilityTV P Q + probabilityTV R S := by
  calc
    probabilityTV (P.prod R) (Q.prod S) ≤
        probabilityTV (P.prod R) (Q.prod R) + probabilityTV (Q.prod R) (Q.prod S) :=
      probabilityTV_triangle _ _ _
    _ ≤ probabilityTV P Q + probabilityTV R S := by
      gcongr
      · exact probabilityTV_prod_left_le P Q R
      · exact probabilityTV_prod_right_le Q R S

/-! The finite iid product interface. The equivalences below make the
coordinate split explicit, so the product telescope can be iterated without
identifying product measures only up to an informal reindexing. -/
def iidSplitEquiv (n m : ℕ) : Dataset X (n + m) ≃ᵐ (Dataset X n × Dataset X m) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => X)
    (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m))).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => X))

theorem iidSplitEquiv_apply (n m : ℕ) (S : Dataset X (n + m)) :
    iidSplitEquiv n m S =
      (S ∘ Fin.castAddEmb m, S ∘ Fin.natAddEmb n) := by
  apply Prod.ext
  · funext i
    change (Equiv.piCongrLeft (fun _ : Fin (n + m) => X) finSumFinEquiv).symm S
        (Sum.inl i) = _
    simp only [Equiv.piCongrLeft_symm_apply, finSumFinEquiv_apply_left,
      Function.comp_apply]
    rfl
  · funext i
    change (Equiv.piCongrLeft (fun _ : Fin (n + m) => X) finSumFinEquiv).symm S
        (Sum.inr i) = _
    simp only [Equiv.piCongrLeft_symm_apply, finSumFinEquiv_apply_right,
      Function.comp_apply]
    rfl

theorem iidLaw_split_measurePreserving_equiv (P : Measure X) [SigmaFinite P]
    (n m : ℕ) :
    MeasurePreserving (iidSplitEquiv n m) (iidLaw P (n + m))
      ((iidLaw P n).prod (iidLaw P m)) := by
  change MeasurePreserving (fun S : Dataset X (n + m) =>
      (S ∘ Fin.castAddEmb m, S ∘ Fin.natAddEmb n))
      (iidLaw P (n + m)) ((iidLaw P n).prod (iidLaw P m))
  exact iidLaw_split_measurePreserving P n m

theorem iidLaw_split_probabilityTV_eq (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n m : ℕ) :
    probabilityTV (iidLaw P (n + m)) (iidLaw Q (n + m)) =
      probabilityTV ((iidLaw P n).prod (iidLaw P m))
        ((iidLaw Q n).prod (iidLaw Q m)) := by
  symm
  apply probabilityTV_measurePreserving_equiv_eq (iidSplitEquiv n m)
  · exact iidLaw_split_measurePreserving_equiv P n m
  · exact iidLaw_split_measurePreserving_equiv Q n m

def iidOneEquiv : Dataset X 1 ≃ᵐ X :=
  MeasurableEquiv.piUnique (fun _ : Fin 1 => X)

theorem iidLaw_one_measurePreserving (P : Measure X) [SigmaFinite P] :
    MeasurePreserving (iidOneEquiv (X := X)) (iidLaw P 1) P := by
  change MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 => X))
    (Measure.pi (fun _ : Fin 1 => P)) P
  exact measurePreserving_piUnique (fun _ : Fin 1 => P)

theorem iidLaw_one_probabilityTV_eq (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probabilityTV (iidLaw P 1) (iidLaw Q 1) = probabilityTV P Q := by
  simpa only using
    (probabilityTV_measurePreserving_equiv_eq (e := iidOneEquiv (X := X))
      (P := iidLaw P 1) (Q := iidLaw Q 1) (P' := P) (Q' := Q)
      (iidLaw_one_measurePreserving P) (iidLaw_one_measurePreserving Q)).symm

theorem probabilityTV_iidLaw_le (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    probabilityTV (iidLaw P n) (iidLaw Q n) ≤
      (n : ℝ≥0∞) * probabilityTV P Q := by
  induction n with
  | zero =>
      simp [iidLaw_zero, probabilityTV_self]
  | succ n ih =>
      rw [show n + 1 = n.succ by omega]
      rw [iidLaw_split_probabilityTV_eq P Q n 1]
      calc
        probabilityTV ((iidLaw P n).prod (iidLaw P 1))
            ((iidLaw Q n).prod (iidLaw Q 1)) ≤
            probabilityTV (iidLaw P n) (iidLaw Q n) +
              probabilityTV (iidLaw P 1) (iidLaw Q 1) :=
          probabilityTV_prod_telescope_le _ _ _ _
        _ = probabilityTV (iidLaw P n) (iidLaw Q n) + probabilityTV P Q := by
          rw [iidLaw_one_probabilityTV_eq]
        _ ≤ (n : ℝ≥0∞) * probabilityTV P Q + probabilityTV P Q :=
          by simpa [add_comm] using add_le_add_right ih (probabilityTV P Q)
        _ = (n.succ : ℝ≥0∞) * probabilityTV P Q := by
          rw [show (n.succ : ℝ≥0∞) = (n : ℝ≥0∞) + 1 by norm_num]
          ring

/-! A randomized observation kernel preserves the same finite iid TV bound. -/
theorem probabilityTV_iidLaw_bind_le {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure X) (K : Kernel (Dataset X n) Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsMarkovKernel K] :
    probabilityTV ((iidLaw P n).bind K) ((iidLaw Q n).bind K) ≤
      (n : ℝ≥0∞) * probabilityTV P Q := by
  calc
    probabilityTV ((iidLaw P n).bind K) ((iidLaw Q n).bind K) ≤
        probabilityTV (iidLaw P n) (iidLaw Q n) :=
      probabilityTV_bind_le (iidLaw P n) (iidLaw Q n) K
    _ ≤ (n : ℝ≥0∞) * probabilityTV P Q := probabilityTV_iidLaw_le P Q n

end FormalDP
end

end

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

variable {X : Type*} [MeasurableSpace X]

/-- A finite affine comparison in both directions controls event-TV.

The bound is the direct event-wise modulus
`(c.toReal - 1) + d.toReal`.  This is intentionally a simple uniform bound;
the sharper hockey-stick optimization belongs to the testing-divergence
layer. -/
theorem probabilityTV_le_of_event_affine
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (c d : ℝ≥0∞) (hc : 1 ≤ c) (hc_top : c ≠ ∞) (hd_top : d ≠ ∞)
    (hPQ : ∀ A : Set X, MeasurableSet A → P A ≤ c * Q A + d)
    (hQP : ∀ A : Set X, MeasurableSet A → Q A ≤ c * P A + d) :
    probabilityTV P Q ≤ ENNReal.ofReal (c.toReal - 1 + d.toReal) := by
  have hc_real : 1 ≤ c.toReal := by
    exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hc_top).mpr hc
  apply iSup_le
  intro A
  apply iSup_le
  intro hA
  have hPtop : P A ≠ ∞ := measure_ne_top _ _
  have hQtop : Q A ≠ ∞ := measure_ne_top _ _
  have hsumP : c * Q A + d ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hc_top hQtop, hd_top⟩
  have hsumQ : c * P A + d ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hc_top hPtop, hd_top⟩
  have hPQ' := ENNReal.toReal_mono hsumP (hPQ A hA)
  have hQP' := ENNReal.toReal_mono hsumQ (hQP A hA)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hc_top hQtop) hd_top,
    ENNReal.toReal_mul] at hPQ'
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hc_top hPtop) hd_top,
    ENNReal.toReal_mul] at hQP'
  have hPQ : P.real A ≤ c.toReal * Q.real A + d.toReal := hPQ'
  have hQP : Q.real A ≤ c.toReal * P.real A + d.toReal := hQP'
  have hQle : Q.real A ≤ 1 := measureReal_le_one
  have hPle : P.real A ≤ 1 := measureReal_le_one
  have hfirst : P.real A - Q.real A ≤ c.toReal - 1 + d.toReal := by
    calc
      P.real A - Q.real A ≤ (c.toReal - 1) * Q.real A + d.toReal := by
        linarith
      _ ≤ (c.toReal - 1) * 1 + d.toReal := by
        exact add_le_add_left
          (mul_le_mul_of_nonneg_left hQle (sub_nonneg.mpr hc_real)) _
      _ = c.toReal - 1 + d.toReal := by ring
  have hsecond : Q.real A - P.real A ≤ c.toReal - 1 + d.toReal := by
    calc
      Q.real A - P.real A ≤ (c.toReal - 1) * P.real A + d.toReal := by
        linarith
      _ ≤ (c.toReal - 1) * 1 + d.toReal := by
        exact add_le_add_left
          (mul_le_mul_of_nonneg_left hPle (sub_nonneg.mpr hc_real)) _
      _ = c.toReal - 1 + d.toReal := by ring
  have hmod : |P.real A - Q.real A| ≤ c.toReal - 1 + d.toReal := by
    rw [abs_le]
    exact ⟨by linarith, hfirst⟩
  exact ENNReal.ofReal_le_ofReal hmod

 theorem probabilityTV_le_of_event_affine_chain
    (P Q : Measure X) (μ ν : ℕ → Measure X) (c d : ℝ≥0∞) (r : ℕ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hc : 1 ≤ c) (hc_top : c ≠ ∞) (hd_top : d ≠ ∞)
    (hμ0 : μ 0 = Q) (hμr : μ r = P)
    (hν0 : ν 0 = P) (hνr : ν r = Q)
    (hμstep : ∀ i < r, ∀ A : Set X, MeasurableSet A →
      μ (i + 1) A ≤ c * μ i A + d)
    (hνstep : ∀ i < r, ∀ A : Set X, MeasurableSet A →
      ν (i + 1) A ≤ c * ν i A + d) :
    probabilityTV P Q ≤
      ENNReal.ofReal ((c ^ r).toReal - 1 +
        (d * (∑ i ∈ Finset.range r, c ^ i)).toReal) := by
  have hsum_top : (∑ i ∈ Finset.range r, c ^ i) ≠ ∞ := by
    rw [ENNReal.sum_ne_top]
    intro i hi
    exact ENNReal.pow_ne_top hc_top
  have hD_top : d * (∑ i ∈ Finset.range r, c ^ i) ≠ ∞ :=
    ENNReal.mul_ne_top hd_top hsum_top
  have hgeom : ∀ k : ℕ,
      c * (∑ i ∈ Finset.range k, c ^ i) + 1 =
        c ^ k + ∑ i ∈ Finset.range k, c ^ i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        calc
          c * (∑ i ∈ Finset.range k, c ^ i + c ^ k) + 1 =
              (c * (∑ i ∈ Finset.range k, c ^ i) + 1) + c * c ^ k := by
                rw [mul_add]
                ac_rfl
          _ = (c ^ k + ∑ i ∈ Finset.range k, c ^ i) + c * c ^ k := by rw [ih]
          _ = c ^ k * c + (∑ i ∈ Finset.range k, c ^ i + c ^ k) := by ac_rfl
  have hrec : ∀ (u : ℕ → ℝ≥0∞), ∀ k : ℕ,
      (∀ i < k, u (i + 1) ≤ c * u i + d) →
      u k ≤ c ^ k * u 0 + d * (∑ i ∈ Finset.range k, c ^ i) := by
    intro u k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro h
        calc
          u (k + 1) ≤ c * u k + d := h k (Nat.lt_succ_self k)
          _ ≤ c * (c ^ k * u 0 + d * (∑ i ∈ Finset.range k, c ^ i)) + d :=
            add_le_add (mul_le_mul_right (ih (fun i hi => h i
              (Nat.lt_trans hi (Nat.lt_succ_self k)))) c) le_rfl
          _ = c ^ (k + 1) * u 0 + d * (∑ i ∈ Finset.range (Nat.succ k), c ^ i) := by
            rw [Finset.sum_range_succ]
            rw [mul_add]
            have hgeom_d :
                c * (d * (∑ i ∈ Finset.range k, c ^ i)) + d =
                  d * (c ^ k + ∑ i ∈ Finset.range k, c ^ i) := by
              calc
                c * (d * (∑ i ∈ Finset.range k, c ^ i)) + d =
                    d * (c * (∑ i ∈ Finset.range k, c ^ i) + 1) := by
                      rw [mul_add]
                      simp only [mul_one]
                      ac_rfl
                _ = d * (c ^ k + ∑ i ∈ Finset.range k, c ^ i) := by rw [hgeom k]
            calc
              c * (c ^ k * u 0) + c * (d * (∑ i ∈ Finset.range k, c ^ i)) + d =
                  c * (c ^ k * u 0) +
                    (c * (d * (∑ i ∈ Finset.range k, c ^ i)) + d) := by ac_rfl
              _ = c * (c ^ k * u 0) +
                    d * (c ^ k + ∑ i ∈ Finset.range k, c ^ i) := by rw [hgeom_d]
              _ = c ^ (k + 1) * u 0 + d *
                    (∑ i ∈ Finset.range k, c ^ i + c ^ k) := by
                simp only [pow_succ]
                ac_rfl
  have hC : 1 ≤ c ^ r := one_le_pow₀ hc
  have hCtop : c ^ r ≠ ∞ := ENNReal.pow_ne_top hc_top
  have hforward : ∀ A : Set X, MeasurableSet A →
      P A ≤ c ^ r * Q A + d * (∑ i ∈ Finset.range r, c ^ i) := by
    intro A hA
    have h := hrec (fun i => μ i A) r (fun i hi => hμstep i hi A hA)
    simpa [hμ0, hμr] using h
  have hbackward : ∀ A : Set X, MeasurableSet A →
      Q A ≤ c ^ r * P A + d * (∑ i ∈ Finset.range r, c ^ i) := by
    intro A hA
    have h := hrec (fun i => ν i A) r (fun i hi => hνstep i hi A hA)
    simpa [hν0, hνr] using h
  have htv := probabilityTV_le_of_event_affine P Q (c ^ r)
    (d * (∑ i ∈ Finset.range r, c ^ i)) hC hCtop hD_top hforward hbackward
  simpa using htv

end FormalDP
end
