import FormalDP.Privacy.ProfileTV
import FormalDP.Privacy.ProfilePullback
import FormalDP.Statistics.Decision.Risk

/-!
# Profile-risk transfer under total variation

This file isolates the risk part of the finite-profile limit interface.  A
fixed profile kernel sends an input law to an output law; for a measurable,
bounded nonnegative loss, probability-TV control of either the output laws or
the input laws controls the resulting real-valued risks.  The limit theorems
below therefore require the relevant TV convergence explicitly.  They do not
construct a count limit, invoke a central limit theorem, or promote a zCDP
statement to an approximate-DP statement.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators
namespace FormalDP

variable {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
  [PseudoMetricSpace E]

def profileRisk {κ : ℝ} (K : ProfileKernel κ E Z)
    (P : Measure E) (loss : Z → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, loss z ∂K.kernel x ∂P

/-- A profile risk is the output-law lintegral of the same loss. -/
theorem profileRisk_eq_bind {κ : ℝ} (K : ProfileKernel κ E Z)
    (P : Measure E) (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    profileRisk K P loss = ∫⁻ z, loss z ∂(P.bind K.kernel) := by
  unfold profileRisk
  rw [Measure.lintegral_bind K.kernel.aemeasurable hloss.aemeasurable]

/-- A contractive input pullback preserves every measurable nonnegative risk
under the corresponding pushed-forward input law, including infinite risks. -/
theorem ProfileKernel.pullback_risk {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    {κ : ℝ} (K : ProfileKernel κ E Z) (f : F → E) (hf : Measurable f)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hLip : ∀ u v, dist (f u) (f v) ≤ dist u v)
    (P : Measure F) (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    profileRisk (K.pullback f hf hκ hκ1 hLip) P loss = profileRisk K (P.map f) loss := by
  unfold profileRisk
  rw [lintegral_map (Measurable.lintegral_kernel hloss) hf]
  simp only [ProfileKernel.pullback_kernel_apply]

/-- An isometric measurable change of input coordinates preserves the full
profile minimax class. The loss need not be bounded or integrable. -/
theorem profileMinimaxRisk_isometryEquiv
    {F Θ : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    {κ : ℝ} (e : E ≃ᵢ F) (he : Measurable e) (he' : Measurable e.symm)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : Θ → Measure E) (loss : Θ → Z → ℝ≥0∞) (hloss : ∀ θ, Measurable (loss θ)) :
    (⨅ K : ProfileKernel κ F Z, ⨆ θ, profileRisk K ((P θ).map e) (loss θ)) =
      ⨅ K : ProfileKernel κ E Z, ⨆ θ, profileRisk K (P θ) (loss θ) := by
  apply le_antisymm
  · apply le_iInf
    intro K
    let L := K.pullback e.symm he' hκ hκ1 (fun x y => (e.symm.dist_eq x y).le)
    refine (iInf_le_of_le L le_rfl).trans ?_
    apply iSup_mono
    intro θ
    rw [show L = K.pullback e.symm he' hκ hκ1
      (fun x y => (e.symm.dist_eq x y).le) from rfl,
      ProfileKernel.pullback_risk, Measure.map_map he' he]
    have hid : e.symm ∘ e = id := funext e.symm_apply_apply
    rw [hid, Measure.map_id]
    exact hloss θ
  · apply le_iInf
    intro K
    let L := K.pullback e he hκ hκ1 (fun x y => (e.dist_eq x y).le)
    refine (iInf_le_of_le L le_rfl).trans ?_
    apply iSup_mono
    intro θ
    rw [show L = K.pullback e he hκ hκ1
      (fun x y => (e.dist_eq x y).le) from rfl,
      ProfileKernel.pullback_risk _ _ _ _ _ _ _ _ (hloss θ)]

/-- Scaling both the actual output and target multiplies the extended
quadratic risk by the square of the scale, without a finite-risk assumption. -/
theorem profileRisk_postprocess_smul {κ : ℝ} {d : ℕ}
    (K : ProfileKernel κ E (FormalDP.E d)) (P : Measure E)
    (W : FormalDP.E d →L[ℝ] FormalDP.E d) (θ : FormalDP.E d) (c : ℝ) :
    profileRisk (K.postprocess (fun z => c • z) (by fun_prop)) P
      (quadraticLoss W (c • θ)) = ENNReal.ofReal (c ^ 2) * profileRisk K P (quadraticLoss W θ) := by
  unfold profileRisk
  simp_rw [ProfileKernel.postprocess_kernel,
    lintegral_map (measurable_quadraticLoss _ _) (show Measurable (fun z : FormalDP.E d => c • z) by fun_prop)]
  have hloss (z : FormalDP.E d) : quadraticLoss W (c • θ) (c • z) =
      ENNReal.ofReal (c ^ 2) * quadraticLoss W θ z := by
    simpa only [centeredScaledReadout, sub_zero] using
      centeredScaledReadout_quadraticLoss 0 θ z c W
  simp_rw [hloss, lintegral_const_mul _ (measurable_quadraticLoss _ _)]
  exact lintegral_const_mul _ (Measurable.lintegral_kernel (measurable_quadraticLoss W θ))

/-- Pulling a profile kernel back along a measurable dataset query gives the
same risk as evaluating `profileRisk` under the pushed-forward query law. -/
theorem ProfileKernel.mechanismRisk_eq_profileRisk_map
    {X : Type*} [MeasurableSpace X] {n : ℕ} {κ : ℝ}
    (K : ProfileKernel κ E Z) (q : Dataset X n → E) (hq : Measurable q)
    (P : Measure (Dataset X n)) (loss : Z → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (K.mechanism q hq) P loss =
      profileRisk K (P.map q) loss := by
  unfold mechanismRisk profileRisk
  have hinner : Measurable
      (fun x : E => ∫⁻ z, loss z ∂K.kernel x) :=
    Measurable.lintegral_kernel (κ := K.kernel) hloss
  rw [MeasureTheory.lintegral_map' hinner.aemeasurable hq.aemeasurable]
  rfl

/-! A bounded loss can itself be viewed as a randomized test.  This is the
profile analogue of the event inequality and is the pointwise risk estimate
used when a noisy profile input is compared with an ideal one. -/
theorem ProfileKernel.loss_lintegral_le_of_profile
    {κ : ℝ} (K : ProfileKernel κ E Z) (x y : E)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    (∫⁻ z, loss z ∂K.kernel x) ≤
      profileFactor κ (dist x y) * (∫⁻ z, loss z ∂K.kernel y) +
        (B : ℝ≥0∞) * profileDefect κ (dist x y) := by
  by_cases hB0 : B = 0
  · have hloss0 : ∀ z, loss z = 0 := by
      intro z
      exact nonpos_iff_eq_zero.mp (by simpa [hB0] using hB z)
    simp_rw [hloss0]
    simp
  · let φ : RandomizedTest Z :=
      { toFun := fun z => loss z / (B : ℝ≥0∞)
        measurable := hloss.div_const _
        le_one := by
          intro z
          apply (ENNReal.div_le_iff (by
            exact (ENNReal.coe_ne_zero.mpr hB0)
            ) ENNReal.coe_ne_top).mpr
          simpa using hB z }
    have htest := randomizedTest_rejection_le_of_event_le
      (K.kernel y) (K.kernel x)
      (profileFactor κ (dist x y)) (profileDefect κ (dist x y))
      (fun A hA => K.profile x y A hA) φ
    have hscale (R : Measure Z) :
        (B : ℝ≥0∞) * (∫⁻ z, loss z / (B : ℝ≥0∞) ∂R) =
          ∫⁻ z, loss z ∂R := by
      calc
        (B : ℝ≥0∞) * (∫⁻ z, loss z / (B : ℝ≥0∞) ∂R) =
            (∫⁻ z, loss z / (B : ℝ≥0∞) ∂R) * (B : ℝ≥0∞) := by
              rw [mul_comm]
        _ = ∫⁻ z, (loss z / (B : ℝ≥0∞)) * (B : ℝ≥0∞) ∂R := by
              rw [lintegral_mul_const]
              exact hloss.div_const _
        _ = ∫⁻ z, loss z ∂R := by
              apply lintegral_congr
              intro z
              exact ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.mpr hB0)
                ENNReal.coe_ne_top
    have hscaled := mul_le_mul_left htest (B : ℝ≥0∞)
    have hscale' (R : Measure Z) :
        (∫⁻ z, loss z / (B : ℝ≥0∞) ∂R) * (B : ℝ≥0∞) =
          ∫⁻ z, loss z ∂R := by
      rw [mul_comm]
      exact hscale R
    rw [show φ.rejection (K.kernel x) =
      ∫⁻ z, loss z / (B : ℝ≥0∞) ∂K.kernel x from rfl,
      hscale' (K.kernel x)] at hscaled
    calc
      (∫⁻ z, loss z ∂K.kernel x) ≤
          (B : ℝ≥0∞) *
            (profileFactor κ (dist x y) * φ.rejection (K.kernel y) +
              profileDefect κ (dist x y)) := by
            simpa [mul_comm] using hscaled
      _ = profileFactor κ (dist x y) *
            (∫⁻ z, loss z ∂K.kernel y) +
            (B : ℝ≥0∞) * profileDefect κ (dist x y) := by
          change (B : ℝ≥0∞) *
              (profileFactor κ (dist x y) *
                (∫⁻ z, loss z / (B : ℝ≥0∞) ∂K.kernel y) +
                profileDefect κ (dist x y)) = _
          calc
            _ = profileFactor κ (dist x y) *
                ((∫⁻ z, loss z / (B : ℝ≥0∞) ∂K.kernel y) *
                  (B : ℝ≥0∞)) +
                (B : ℝ≥0∞) * profileDefect κ (dist x y) := by ring
            _ = _ := by rw [hscale' (K.kernel y)]

/-! The same affine recursion can be iterated along a finite profile path.
This is the risk-level counterpart of `ProfileKernel.chain_event_le`; the
bounded loss supplies the factor multiplying each accumulated defect. -/

theorem ProfileKernel.loss_lintegral_chain_le
    {κ : ℝ} (K : ProfileKernel κ E Z) (x : ℕ → E) (d : ℝ) (r : ℕ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (_hd : 0 ≤ d)
    (hstep : ∀ i : ℕ, dist (x i) (x (i + 1)) ≤ d)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    (∫⁻ z, loss z ∂K.kernel (x 0)) ≤
      profileFactor κ d ^ r * (∫⁻ z, loss z ∂K.kernel (x r)) +
        (B : ℝ≥0∞) * profileDefect κ d *
          (∑ j ∈ Finset.range r, profileFactor κ d ^ j) := by
  let c : ℝ≥0∞ := profileFactor κ d
  let e : ℝ≥0∞ := (B : ℝ≥0∞) * profileDefect κ d
  have hc : ∀ i : ℕ, profileFactor κ (dist (x i) (x (i + 1))) ≤ c := by
    intro i
    exact profileFactor_mono_of_le hκ (hstep i)
  have he : ∀ i : ℕ,
      (B : ℝ≥0∞) * profileDefect κ (dist (x i) (x (i + 1))) ≤ e := by
    intro i
    exact mul_le_mul_of_nonneg_left
      (profileDefect_mono_of_le hκ hκ1 dist_nonneg (hstep i)) (by exact bot_le)
  have hgeom : ∀ q : ℕ,
      c * (∑ j ∈ Finset.range q, c ^ j) + 1 =
        ∑ j ∈ Finset.range (q + 1), c ^ j := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      calc
        c * (∑ j ∈ Finset.range (q + 1), c ^ j) + 1 =
            (c * (∑ j ∈ Finset.range q, c ^ j) + 1) + c * c ^ q := by
              rw [Finset.sum_range_succ, mul_add]
              ac_rfl
        _ = (∑ j ∈ Finset.range (q + 1), c ^ j) + c * c ^ q := by rw [ih]
        _ = (∑ j ∈ Finset.range (q + 1), c ^ j) + c ^ (q + 1) := by
              congr 1
              rw [pow_succ, mul_comm]
        _ = ∑ j ∈ Finset.range (q + 1 + 1), c ^ j := by
              symm
              rw [Finset.sum_range_succ]
  have aux : ∀ s q : ℕ,
      (∫⁻ z, loss z ∂K.kernel (x s)) ≤
        c ^ q * (∫⁻ z, loss z ∂K.kernel (x (s + q))) +
          e * (∑ j ∈ Finset.range q, c ^ j) := by
    intro s q
    induction q generalizing s with
    | zero => simp
    | succ q ih =>
      have hp := K.loss_lintegral_le_of_profile
        (x s) (x (s + 1)) loss hloss B hB
      have hp' : (∫⁻ z, loss z ∂K.kernel (x s)) ≤
          c * (∫⁻ z, loss z ∂K.kernel (x (s + 1))) + e := by
        exact hp.trans <| add_le_add
          (mul_le_mul_of_nonneg_right (hc s) (by exact bot_le)) (he s)
      calc
        (∫⁻ z, loss z ∂K.kernel (x s)) ≤
            c * (∫⁻ z, loss z ∂K.kernel (x (s + 1))) + e := hp'
        _ ≤ c * (c ^ q * (∫⁻ z, loss z ∂K.kernel (x (s + 1 + q))) +
            e * (∑ j ∈ Finset.range q, c ^ j)) + e := by
          exact add_le_add (mul_le_mul_right (ih (s + 1)) c) le_rfl
        _ = c * (c ^ q * (∫⁻ z, loss z ∂K.kernel (x (s + (q + 1))))) +
            e * (c * (∑ j ∈ Finset.range q, c ^ j) + 1) := by
          have hs : s + 1 + q = s + (q + 1) := by omega
          rw [hs]
          simp only [mul_add]
          ac_rfl
        _ = c ^ (q + 1) * (∫⁻ z, loss z ∂K.kernel (x (s + (q + 1)))) +
            e * (∑ j ∈ Finset.range (q + 1), c ^ j) := by
          rw [hgeom q, pow_succ]
          ac_rfl
  simpa [c, e] using aux 0 r

/-! The pointwise chain also integrates over a common sample law.  This is
the finite mechanism form used when a data-dependent input is replaced by an
ideal input through a bounded profile path. -/

theorem ProfileKernel.mechanismRisk_chain_le
    {X : Type*} [MeasurableSpace X] {n : ℕ} {κ : ℝ}
    (K : ProfileKernel κ E Z)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : ℕ → Dataset X n → E) (hq : ∀ i, Measurable (q i))
    (d : ℝ) (r : ℕ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : 0 ≤ d)
    (hstep : ∀ i S, dist (q i S) (q (i + 1) S) ≤ d)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    mechanismRisk (K.mechanism (q 0) (hq 0)) P loss ≤
      profileFactor κ d ^ r *
          mechanismRisk (K.mechanism (q r) (hq r)) P loss +
        (B : ℝ≥0∞) * profileDefect κ d *
          (∑ j ∈ Finset.range r, profileFactor κ d ^ j) := by
  have hinner : Measurable
      (fun x : E => ∫⁻ z, loss z ∂K.kernel x) :=
    Measurable.lintegral_kernel (κ := K.kernel) hloss
  have hqrinner : Measurable
      (fun S : Dataset X n => ∫⁻ z, loss z ∂K.kernel (q r S)) :=
    hinner.comp (hq r)
  unfold mechanismRisk
  simp_rw [ProfileKernel.mechanism_apply]
  calc
    (∫⁻ S, ∫⁻ z, loss z ∂K.kernel (q 0 S) ∂P) ≤
        ∫⁻ S, profileFactor κ d ^ r *
            (∫⁻ z, loss z ∂K.kernel (q r S)) +
          (B : ℝ≥0∞) * profileDefect κ d *
            (∑ j ∈ Finset.range r, profileFactor κ d ^ j) ∂P := by
      apply lintegral_mono
      intro S
      exact K.loss_lintegral_chain_le (fun i => q i S) d r hκ hκ1 hd
        (fun i => hstep i S) loss hloss B hB
    _ = profileFactor κ d ^ r *
          (∫⁻ S, ∫⁻ z, loss z ∂K.kernel (q r S) ∂P) +
        (B : ℝ≥0∞) * profileDefect κ d *
          (∑ j ∈ Finset.range r, profileFactor κ d ^ j) := by
      rw [lintegral_add_left (hqrinner.const_mul _)
        (fun S => (B : ℝ≥0∞) * profileDefect κ d *
          (∑ j ∈ Finset.range r, profileFactor κ d ^ j))]
      rw [lintegral_const_mul _ hqrinner, lintegral_const]
      simp

/-! The pointwise profile inequality can be integrated along two measurable
queries whose inputs stay within a fixed profile radius.  This is the finite
sample risk interface used before any limit or count-law argument. -/
theorem ProfileKernel.mechanismRisk_le_of_query_dist_bound
    {X : Type*} [MeasurableSpace X] {n : ℕ} {κ : ℝ}
    (K : ProfileKernel κ E Z)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q r : Dataset X n → E) (hq : Measurable q) (hr : Measurable r)
    (d : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hqr : ∀ S, dist (q S) (r S) ≤ d)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    mechanismRisk (K.mechanism q hq) P loss ≤
      profileFactor κ d * mechanismRisk (K.mechanism r hr) P loss +
        (B : ℝ≥0∞) * profileDefect κ d := by
  have hinner : Measurable
      (fun x : E => ∫⁻ z, loss z ∂K.kernel x) :=
    Measurable.lintegral_kernel (κ := K.kernel) hloss
  have hrinner : Measurable
      (fun S : Dataset X n => ∫⁻ z, loss z ∂K.kernel (r S)) :=
    hinner.comp hr
  unfold mechanismRisk
  simp_rw [ProfileKernel.mechanism_apply]
  calc
    (∫⁻ S, ∫⁻ z, loss z ∂K.kernel (q S) ∂P) ≤
        ∫⁻ S, profileFactor κ d *
            (∫⁻ z, loss z ∂K.kernel (r S)) +
          (B : ℝ≥0∞) * profileDefect κ d ∂P := by
      apply lintegral_mono
      intro S
      calc
        (∫⁻ z, loss z ∂K.kernel (q S)) ≤
            profileFactor κ (dist (q S) (r S)) *
                (∫⁻ z, loss z ∂K.kernel (r S)) +
              (B : ℝ≥0∞) * profileDefect κ (dist (q S) (r S)) :=
          K.loss_lintegral_le_of_profile (q S) (r S) loss hloss B hB
        _ ≤ profileFactor κ d *
              (∫⁻ z, loss z ∂K.kernel (r S)) +
            (B : ℝ≥0∞) * profileDefect κ d := by
          gcongr
          · exact profileFactor_mono_of_le hκ (hqr S)
          · exact profileDefect_mono_of_le hκ hκ1 dist_nonneg (hqr S)
    _ = profileFactor κ d *
          (∫⁻ S, ∫⁻ z, loss z ∂K.kernel (r S) ∂P) +
        (B : ℝ≥0∞) * profileDefect κ d := by
      rw [lintegral_add_left (hrinner.const_mul _),
        lintegral_const_mul _ hrinner, lintegral_const]
      simp [measure_univ]

/-! A random finite-sample input is handled by the same pointwise profile
comparison.  Keeping the distance field inside the lintegral avoids imposing
an artificial boundedness or integrability assumption before a concrete
histogram argument supplies one. -/

theorem ProfileKernel.mechanismRisk_le_of_query_dist_field
    {X : Type*} [MeasurableSpace X] {n : ℕ} {κ : ℝ}
    (K : ProfileKernel κ E Z)
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q r : Dataset X n → E) (hq : Measurable q)
    (d : Dataset X n → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hqr : ∀ S, dist (q S) (r S) ≤ d S)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    mechanismRisk (K.mechanism q hq) P loss ≤
      ∫⁻ S, profileFactor κ (d S) *
          (∫⁻ z, loss z ∂K.kernel (r S)) +
        (B : ℝ≥0∞) * profileDefect κ (d S) ∂P := by
  unfold mechanismRisk
  simp_rw [ProfileKernel.mechanism_apply]
  apply lintegral_mono
  intro S
  calc
    (∫⁻ z, loss z ∂K.kernel (q S)) ≤
        profileFactor κ (dist (q S) (r S)) *
            (∫⁻ z, loss z ∂K.kernel (r S)) +
          (B : ℝ≥0∞) * profileDefect κ (dist (q S) (r S)) :=
      K.loss_lintegral_le_of_profile (q S) (r S) loss hloss B hB
    _ ≤ profileFactor κ (d S) *
          (∫⁻ z, loss z ∂K.kernel (r S)) +
        (B : ℝ≥0∞) * profileDefect κ (d S) := by
      have hd : 0 ≤ d S := (dist_nonneg.trans (hqr S))
      gcongr
      · exact profileFactor_mono_of_le hκ (hqr S)
      · exact profileDefect_mono_of_le hκ hκ1 dist_nonneg (hqr S)

/-- Bounded profile risks differ by at most the output probability-TV distance. -/
theorem profileRisk_toReal_sub_le_output_probabilityTV
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    |(profileRisk K P loss).toReal - (profileRisk K Q loss).toReal| ≤
      (B : ℝ) * (probabilityTV (P.bind K.kernel) (Q.bind K.kernel)).toReal := by
  let P' : Measure Z := P.bind K.kernel
  let Q' : Measure Z := Q.bind K.kernel
  let g : Z → ℝ := fun z => (loss z).toReal
  have hPprob : IsProbabilityMeasure P' := by infer_instance
  have hQprob : IsProbabilityMeasure Q' := by infer_instance
  have hgm : Measurable g := hloss.ennreal_toReal
  have hg0 : ∀ z, 0 ≤ g z := fun z => ENNReal.toReal_nonneg
  have hgB : ∀ z, g z ≤ (B : ℝ) := by
    intro z
    have hcoerce : (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := by simp
    have hBnonneg : 0 ≤ (B : ℝ) := by positivity
    calc
      g z = (loss z).toReal := rfl
      _ ≤ (B : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.coe_ne_top (hB z)
      _ = (B : ℝ) := by rw [hcoerce, ENNReal.toReal_ofReal hBnonneg]
  have hgf (R : Measure Z) [IsProbabilityMeasure R] (z : Z) :
      loss z ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hB z)
  have he (R : Measure Z) [IsProbabilityMeasure R] :
      (∫⁻ z, loss z ∂R).toReal = ∫ z, g z ∂R := by
    exact (integral_toReal hloss.aemeasurable
      (Filter.Eventually.of_forall (fun z => (hgf R z).lt_top))).symm
  have hforward : (∫ z, g z ∂P') - (∫ z, g z ∂Q') ≤
      (B : ℝ) * (probabilityTV P' Q').toReal := by
    simpa using
      (integral_sub_le_probabilityTV_of_bounds P' Q' g hgm 0 (B : ℝ)
        hg0 hgB)
  have hbackward : (∫ z, g z ∂Q') - (∫ z, g z ∂P') ≤
      (B : ℝ) * (probabilityTV Q' P').toReal := by
    simpa using
      (integral_sub_le_probabilityTV_of_bounds Q' P' g hgm 0 (B : ℝ)
        hg0 hgB)
  have htv_symm : probabilityTV Q' P' = probabilityTV P' Q' :=
    probabilityTV_symm _ _
  have hbound : |(∫ z, g z ∂P') - (∫ z, g z ∂Q')| ≤
      (B : ℝ) * (probabilityTV P' Q').toReal := by
    rw [abs_le]
    exact ⟨by simpa [sub_eq_add_neg, htv_symm] using hbackward, hforward⟩
  rw [profileRisk_eq_bind K P loss hloss, profileRisk_eq_bind K Q loss hloss,
    he P', he Q']
  exact hbound

/-- The same bounded-loss estimate allows the two profile kernels to differ.
The only comparison made is between their output laws, so this bridge keeps
kernel variation explicit rather than assuming a continuity property of a
kernel family. -/
theorem profileRisk_toReal_sub_le_output_probabilityTV_of_kernels
    {κ₁ κ₂ : ℝ} (K : ProfileKernel κ₁ E Z) (L : ProfileKernel κ₂ E Z)
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    |(profileRisk K P loss).toReal - (profileRisk L Q loss).toReal| ≤
      (B : ℝ) * (probabilityTV (P.bind K.kernel) (Q.bind L.kernel)).toReal := by
  let P' : Measure Z := P.bind K.kernel
  let Q' : Measure Z := Q.bind L.kernel
  let g : Z → ℝ := fun z => (loss z).toReal
  have hPprob : IsProbabilityMeasure P' := by infer_instance
  have hQprob : IsProbabilityMeasure Q' := by infer_instance
  have hgm : Measurable g := hloss.ennreal_toReal
  have hg0 : ∀ z, 0 ≤ g z := fun z => ENNReal.toReal_nonneg
  have hgB : ∀ z, g z ≤ (B : ℝ) := by
    intro z
    have hcoerce : (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := by simp
    have hBnonneg : 0 ≤ (B : ℝ) := by positivity
    calc
      g z = (loss z).toReal := rfl
      _ ≤ (B : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.coe_ne_top (hB z)
      _ = (B : ℝ) := by rw [hcoerce, ENNReal.toReal_ofReal hBnonneg]
  have hgf (R : Measure Z) [IsProbabilityMeasure R] (z : Z) :
      loss z ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hB z)
  have he (R : Measure Z) [IsProbabilityMeasure R] :
      (∫⁻ z, loss z ∂R).toReal = ∫ z, g z ∂R := by
    exact (integral_toReal hloss.aemeasurable
      (Filter.Eventually.of_forall (fun z => (hgf R z).lt_top))).symm
  have hforward : (∫ z, g z ∂P') - (∫ z, g z ∂Q') ≤
      (B : ℝ) * (probabilityTV P' Q').toReal := by
    simpa using
      (integral_sub_le_probabilityTV_of_bounds P' Q' g hgm 0 (B : ℝ)
        hg0 hgB)
  have hbackward : (∫ z, g z ∂Q') - (∫ z, g z ∂P') ≤
      (B : ℝ) * (probabilityTV Q' P').toReal := by
    simpa using
      (integral_sub_le_probabilityTV_of_bounds Q' P' g hgm 0 (B : ℝ)
        hg0 hgB)
  have htv_symm : probabilityTV Q' P' = probabilityTV P' Q' :=
    probabilityTV_symm _ _
  have hbound : |(∫ z, g z ∂P') - (∫ z, g z ∂Q')| ≤
      (B : ℝ) * (probabilityTV P' Q').toReal := by
    rw [abs_le]
    exact ⟨by simpa [sub_eq_add_neg, htv_symm] using hbackward, hforward⟩
  rw [profileRisk_eq_bind K P loss hloss, profileRisk_eq_bind L Q loss hloss,
    he P', he Q']
  exact hbound

/-! The preceding kernel-level estimate has a useful law-level form.  Keeping
the statement independent of `ProfileKernel` lets dense-input extension
arguments apply it directly to their supplied output laws. -/

/-- Bounded measurable loss expectations converge under event-TV convergence
of probability laws.  The output space needs only a measurable structure;
neither a topology nor absolute continuity is hidden in this bridge. -/
theorem bounded_lintegral_toReal_tendsto_of_probabilityTV
    {Y : Type*} [MeasurableSpace Y]
    (P : ℕ → Measure Y) (P_lim : Measure Y)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    (loss : Y → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ y, loss y ≤ B)
    (hTV : Tendsto (fun n => probabilityTV (P n) P_lim) atTop (𝓝 0)) :
    Tendsto (fun n => (∫⁻ y, loss y ∂P n).toReal) atTop
      (𝓝 ((∫⁻ y, loss y ∂P_lim).toReal)) := by
  have hTVfin : ∀ n, probabilityTV (P n) P_lim ≠ ∞ := by
    intro n
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (probabilityTV_le_one _ _)
  have hTVreal : Tendsto
      (fun n => (probabilityTV (P n) P_lim).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff hTVfin).mpr hTV
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto
    (fun n => |(∫⁻ y, loss y ∂P n).toReal -
      (∫⁻ y, loss y ∂P_lim).toReal|) atTop (𝓝 0)
  have hbound : ∀ n,
      |(∫⁻ y, loss y ∂P n).toReal -
        (∫⁻ y, loss y ∂P_lim).toReal| ≤
      (B : ℝ) * (probabilityTV (P n) P_lim).toReal := by
    intro n
    let g : Y → ℝ := fun y => (loss y).toReal
    have hgm : Measurable g := hloss.ennreal_toReal
    have hg0 : ∀ y, 0 ≤ g y := fun y => ENNReal.toReal_nonneg
    have hgB : ∀ y, g y ≤ (B : ℝ) := by
      intro y
      have hcoerce : (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := by simp
      have hBnonneg : 0 ≤ (B : ℝ) := by positivity
      calc
        g y = (loss y).toReal := rfl
        _ ≤ (B : ℝ≥0∞).toReal :=
          ENNReal.toReal_mono ENNReal.coe_ne_top (hB y)
        _ = (B : ℝ) := by
          rw [hcoerce, ENNReal.toReal_ofReal hBnonneg]
    have hgf (R : Measure Y) [IsProbabilityMeasure R] (y : Y) :
        loss y ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hB y)
    have he (R : Measure Y) [IsProbabilityMeasure R] :
        (∫⁻ y, loss y ∂R).toReal = ∫ y, g y ∂R := by
      exact (integral_toReal hloss.aemeasurable
        (Filter.Eventually.of_forall (fun y => (hgf R y).lt_top))).symm
    have hforward : (∫ y, g y ∂P n) - (∫ y, g y ∂P_lim) ≤
        (B : ℝ) * (probabilityTV (P n) P_lim).toReal := by
      simpa using
        (integral_sub_le_probabilityTV_of_bounds (P n) P_lim g hgm 0 (B : ℝ)
          hg0 hgB)
    have hbackward : (∫ y, g y ∂P_lim) - (∫ y, g y ∂P n) ≤
        (B : ℝ) * (probabilityTV P_lim (P n)).toReal := by
      simpa using
        (integral_sub_le_probabilityTV_of_bounds P_lim (P n) g hgm 0 (B : ℝ)
          hg0 hgB)
    have htv_symm : probabilityTV P_lim (P n) = probabilityTV (P n) P_lim :=
      probabilityTV_symm _ _
    have hbound' : |(∫ y, g y ∂P n) - (∫ y, g y ∂P_lim)| ≤
        (B : ℝ) * (probabilityTV (P n) P_lim).toReal := by
      rw [abs_le]
      exact ⟨by simpa [sub_eq_add_neg, htv_symm] using hbackward, hforward⟩
    rw [he (P n), he P_lim]
    exact hbound'
  have hBnonneg : 0 ≤ (B : ℝ) := by positivity
  have hmul : Tendsto
      (fun n => (B : ℝ) * (probabilityTV (P n) P_lim).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using hTVreal.const_mul (B : ℝ)
  exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (Filter.Eventually.of_forall hbound) hmul

/-- Bounded profile risk converges when the full output laws converge in TV,
even if both the input laws and the profile kernels vary with the index. -/
theorem profileRisk_toReal_tendsto_of_varying_output_probabilityTV
    {κ : ℕ → ℝ} (K : ∀ n, ProfileKernel (κ n) E Z)
    {κ_lim : ℝ} (K_lim : ProfileKernel κ_lim E Z)
    (P : ℕ → Measure E) (P_lim : Measure E)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (hTV : Tendsto
      (fun n => probabilityTV ((P n).bind (K n).kernel)
        (P_lim.bind K_lim.kernel)) atTop (𝓝 0)) :
    Tendsto (fun n => (profileRisk (K n) (P n) loss).toReal) atTop
      (𝓝 (profileRisk K_lim P_lim loss).toReal) := by
  have hTVfin : ∀ n, probabilityTV ((P n).bind (K n).kernel)
      (P_lim.bind K_lim.kernel) ≠ ∞ := by
    intro n
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (probabilityTV_le_one _ _)
  have hTVreal : Tendsto
      (fun n => (probabilityTV ((P n).bind (K n).kernel)
        (P_lim.bind K_lim.kernel)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff hTVfin).mpr hTV
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto
    (fun n => |(profileRisk (K n) (P n) loss).toReal -
      (profileRisk K_lim P_lim loss).toReal|) atTop (𝓝 0)
  have hbound : ∀ n,
      |(profileRisk (K n) (P n) loss).toReal -
        (profileRisk K_lim P_lim loss).toReal| ≤
        (B : ℝ) * (probabilityTV ((P n).bind (K n).kernel)
          (P_lim.bind K_lim.kernel)).toReal := by
    intro n
    exact profileRisk_toReal_sub_le_output_probabilityTV_of_kernels
      (K n) K_lim (P n) P_lim loss hloss B hB
  have hBnonneg : 0 ≤ (B : ℝ) := by positivity
  have hmul : Tendsto
      (fun n => (B : ℝ) * (probabilityTV ((P n).bind (K n).kernel)
        (P_lim.bind K_lim.kernel)).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using hTVreal.const_mul (B : ℝ)
  exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (Filter.Eventually.of_forall hbound) hmul

/-- Output-law TV convergence gives convergence of bounded profile risks. -/
theorem profileRisk_toReal_tendsto_of_output_probabilityTV
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P : ℕ → Measure E) (P_lim : Measure E)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (hTV : Tendsto
      (fun n => probabilityTV ((P n).bind K.kernel) (P_lim.bind K.kernel))
      atTop (𝓝 0)) :
    Tendsto (fun n => (profileRisk K (P n) loss).toReal) atTop
      (𝓝 (profileRisk K P_lim loss).toReal) := by
  have hTVfin : ∀ n, probabilityTV ((P n).bind K.kernel) (P_lim.bind K.kernel) ≠ ∞ := by
    intro n
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (probabilityTV_le_one _ _)
  have hTVreal : Tendsto
      (fun n => (probabilityTV ((P n).bind K.kernel)
        (P_lim.bind K.kernel)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff hTVfin).mpr hTV
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto
    (fun n => |(profileRisk K (P n) loss).toReal -
      (profileRisk K P_lim loss).toReal|) atTop (𝓝 0)
  have hbound : ∀ n,
      |(profileRisk K (P n) loss).toReal -
        (profileRisk K P_lim loss).toReal| ≤
        (B : ℝ) * (probabilityTV ((P n).bind K.kernel)
          (P_lim.bind K.kernel)).toReal := by
    intro n
    exact profileRisk_toReal_sub_le_output_probabilityTV K (P n) P_lim loss hloss B hB
  have hBnonneg : 0 ≤ (B : ℝ) := by positivity
  have hmul : Tendsto
      (fun n => (B : ℝ) * (probabilityTV ((P n).bind K.kernel)
        (P_lim.bind K.kernel)).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using hTVreal.const_mul (B : ℝ)
  exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (Filter.Eventually.of_forall hbound) hmul

/-- A uniform finite-profile lower bound survives an output-TV limit. -/
theorem profileRisk_toReal_ge_of_output_probabilityTV
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P : ℕ → Measure E) (P_lim : Measure E)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (c : ℝ) (hRisk : ∀ n, c ≤ (profileRisk K (P n) loss).toReal)
    (hTV : Tendsto
      (fun n => probabilityTV ((P n).bind K.kernel) (P_lim.bind K.kernel))
      atTop (𝓝 0)) :
    c ≤ (profileRisk K P_lim loss).toReal := by
  apply ge_of_tendsto
    (profileRisk_toReal_tendsto_of_output_probabilityTV K P P_lim loss hloss B hB hTV)
  exact Filter.Eventually.of_forall hRisk

/-! A finite pair lower bound is the form used by two-point and finite-window
arguments.  The two losses may be different, as they are for a quadratic
loss centered at the two respective target points. -/

/-- Two bounded profile risks converge jointly through output probability-TV,
and hence a uniform lower bound on their pointwise maximum passes to the
limiting pair.  The output laws are kept explicit so this theorem does not
infer a weak or projective limit. -/
theorem profileRisk_toReal_pair_max_ge_of_output_probabilityTV
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P Q : ℕ → Measure E) (P_lim Q_lim : Measure E)
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    [IsProbabilityMeasure P_lim] [IsProbabilityMeasure Q_lim]
    (lossP lossQ : Z → ℝ≥0∞)
    (hlossP : Measurable lossP) (hlossQ : Measurable lossQ)
    (BP BQ : NNReal)
    (hBP : ∀ z, lossP z ≤ BP) (hBQ : ∀ z, lossQ z ≤ BQ)
    (c : ℝ)
    (hRisk : ∀ n, c ≤ max
      (profileRisk K (P n) lossP).toReal
      (profileRisk K (Q n) lossQ).toReal)
    (hPTV : Tendsto
      (fun n => probabilityTV ((P n).bind K.kernel) (P_lim.bind K.kernel))
      atTop (𝓝 0))
    (hQTV : Tendsto
      (fun n => probabilityTV ((Q n).bind K.kernel) (Q_lim.bind K.kernel))
      atTop (𝓝 0)) :
    c ≤ max
      (profileRisk K P_lim lossP).toReal
      (profileRisk K Q_lim lossQ).toReal := by
  have hP := profileRisk_toReal_tendsto_of_output_probabilityTV
    K P P_lim lossP hlossP BP hBP hPTV
  have hQ := profileRisk_toReal_tendsto_of_output_probabilityTV
    K Q Q_lim lossQ hlossQ BQ hBQ hQTV
  have hmax : Tendsto
      (fun n => max (profileRisk K (P n) lossP).toReal
        (profileRisk K (Q n) lossQ).toReal) atTop
      (𝓝 (max (profileRisk K P_lim lossP).toReal
        (profileRisk K Q_lim lossQ).toReal)) := by
    exact hP.max hQ
  exact ge_of_tendsto hmax (Filter.Eventually.of_forall hRisk)

/-- Input probability-TV contracts through a Markov profile kernel. -/
theorem profileRisk_toReal_sub_le_input_probabilityTV
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    |(profileRisk K P loss).toReal - (profileRisk K Q loss).toReal| ≤
      (B : ℝ) * (probabilityTV P Q).toReal := by
  have htv : probabilityTV (P.bind K.kernel) (Q.bind K.kernel) ≤
      probabilityTV P Q := probabilityTV_bind_le P Q K.kernel
  exact (profileRisk_toReal_sub_le_output_probabilityTV K P Q loss hloss B hB).trans
    (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
        (probabilityTV_le_one P Q)) htv)
      (by positivity))
/-- Input-law TV convergence gives convergence of bounded profile risks. -/
theorem profileRisk_toReal_tendsto_of_input_probabilityTV
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P : ℕ → Measure E) (P_lim : Measure E)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (hTV : Tendsto (fun n => probabilityTV (P n) P_lim) atTop (𝓝 0)) :
    Tendsto (fun n => (profileRisk K (P n) loss).toReal) atTop
      (𝓝 (profileRisk K P_lim loss).toReal) := by
  have hTVfin : ∀ n, probabilityTV (P n) P_lim ≠ ∞ := by
    intro n
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (probabilityTV_le_one _ _)
  have hTVreal : Tendsto
      (fun n => (probabilityTV (P n) P_lim).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff hTVfin).mpr hTV
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto
    (fun n => |(profileRisk K (P n) loss).toReal -
      (profileRisk K P_lim loss).toReal|) atTop (𝓝 0)
  have hbound : ∀ n,
      |(profileRisk K (P n) loss).toReal -
        (profileRisk K P_lim loss).toReal| ≤
        (B : ℝ) * (probabilityTV (P n) P_lim).toReal := by
    intro n
    exact profileRisk_toReal_sub_le_input_probabilityTV K (P n) P_lim loss hloss B hB
  have hBnonneg : 0 ≤ (B : ℝ) := by positivity
  have hmul : Tendsto
      (fun n => (B : ℝ) * (probabilityTV (P n) P_lim).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using hTVreal.const_mul (B : ℝ)
  exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (Filter.Eventually.of_forall hbound) hmul

/-- A uniform finite-profile lower bound survives an input-TV limit. -/
theorem profileRisk_toReal_ge_of_input_probabilityTV
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P : ℕ → Measure E) (P_lim : Measure E)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P_lim]
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B)
    (c : ℝ) (hRisk : ∀ n, c ≤ (profileRisk K (P n) loss).toReal)
    (hTV : Tendsto (fun n => probabilityTV (P n) P_lim) atTop (𝓝 0)) :
    c ≤ (profileRisk K P_lim loss).toReal := by
  apply ge_of_tendsto
    (profileRisk_toReal_tendsto_of_input_probabilityTV K P P_lim loss hloss B hB hTV)
  exact Filter.Eventually.of_forall hRisk

/-- One exponential-moment bound controls both factor and defect uniformly in κ. -/
theorem lintegral_profile_bounds_of_integral_exp_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} {κ x : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hDnn : ∀ᵐ ω ∂P, 0 ≤ D ω) (hDint : Integrable (fun ω => Real.exp (D ω)) P)
    (hmgf : ∫ ω, Real.exp (D ω) ∂P ≤ Real.exp x) :
    (∫⁻ ω, profileFactor κ (D ω) ∂P ≤ ENNReal.ofReal (Real.exp x)) ∧
    (∫⁻ ω, profileDefect κ (D ω) ∂P ≤ ENNReal.ofReal (Real.exp x - 1)) := by
  have he : ∫⁻ ω, ENNReal.ofReal (Real.exp (D ω)) ∂P =
      ENNReal.ofReal (∫ ω, Real.exp (D ω) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hDint
      (Eventually.of_forall fun ω => (Real.exp_pos _).le)).symm
  constructor
  · refine (lintegral_mono_ae ?_).trans (he.le.trans (ENNReal.ofReal_le_ofReal hmgf))
    filter_upwards [hDnn] with ω hω
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_right hκ1 hω)
  · have hexpnn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (D ω) - 1 :=
      hDnn.mono fun ω hω => sub_nonneg.mpr (Real.one_le_exp hω)
    have he' : ∫⁻ ω, ENNReal.ofReal (Real.exp (D ω) - 1) ∂P =
        ENNReal.ofReal ((∫ ω, Real.exp (D ω) ∂P) - 1) := by
      calc _ = ENNReal.ofReal (∫ ω, (Real.exp (D ω) - 1) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal (hDint.sub (integrable_const 1)) hexpnn).symm
        _ = _ := by
          rw [integral_sub hDint (integrable_const 1)]
          simp
    refine (lintegral_mono_ae ?_).trans
      (he'.le.trans (ENNReal.ofReal_le_ofReal (sub_le_sub_right hmgf 1)))
    filter_upwards [hDnn] with ω hω
    exact ENNReal.ofReal_le_ofReal (dpProfileDelta_le_exp_sub_one hκ hκ1 hω)


end FormalDP
