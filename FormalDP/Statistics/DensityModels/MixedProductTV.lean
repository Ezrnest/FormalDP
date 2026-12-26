import FormalDP.Statistics.DensityModels.MixedKernelTV
import FormalDP.Probability.TotalVariation

/-!
# Statistics / DensityModels / MixedProductTV

Finite recursion interfaces for mixed Markov experiments.  The additive
interface is obtained from the measure-level mixed-kernel TV bound.  The
affine interface keeps the one-step DP input as an explicit hypothesis: the
pointwise event comparison alone gives an additive `probabilityTV` term after
mixing, and does not by itself imply the manuscript's affine coefficient.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace FormalDP

variable {X : Type*} [MeasurableSpace X]

/-- The law after applying the first `n` kernels in a finite homogeneous
Markov chain.  The kernel at step `n` is applied when passing from `n` to
`n + 1`. -/
def mixedKernelChain (P : Measure X) (K : ℕ → Kernel X X) : ℕ → Measure X
  | 0 => P
  | n + 1 => (mixedKernelChain P K n).bind (K n)

@[simp] theorem mixedKernelChain_zero (P : Measure X) (K : ℕ → Kernel X X) :
    mixedKernelChain P K 0 = P := rfl

@[simp] theorem mixedKernelChain_succ (P : Measure X) (K : ℕ → Kernel X X) (n : ℕ) :
    mixedKernelChain P K (n + 1) = (mixedKernelChain P K n).bind (K n) := rfl

/-- Every finite prefix of a Markov chain started from a probability law is a
probability law.  This instance is local to the homogeneous chain interface;
it does not impose any additional regularity on the kernels. -/
instance mixedKernelChain.isProbabilityMeasure (P : Measure X) (K : ℕ → Kernel X X)
    [IsProbabilityMeasure P] [hK : ∀ i, IsMarkovKernel (K i)] (n : ℕ) :
    IsProbabilityMeasure (mixedKernelChain P K n) := by
  induction n with
  | zero => simpa [mixedKernelChain] using (inferInstance : IsProbabilityMeasure P)
  | succ n ih =>
      rw [mixedKernelChain]
      infer_instance

/-- One mixed-kernel step under a pointwise event comparison.  The term
`probabilityTV` of the two input laws is explicit: this is exactly the
information supplied by `probabilityTV_bind_event_le_of_kernel_event_le`.
Thus this lemma does not silently turn a pointwise DP comparison into a
record-level affine TV recursion. -/
theorem mixedKernelChain_event_le_of_kernel_event_le
    (P Q : Measure X) (K L : ℕ → Kernel X X) (i : ℕ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [hK : ∀ j, IsMarkovKernel (K j)] [hL : ∀ j, IsMarkovKernel (L j)]
    (c d : ℝ≥0∞)
    (hKL : ∀ x (A : Set X), MeasurableSet A → K i x A ≤ c * L i x A + d)
    (A : Set X) (hA : MeasurableSet A) :
    mixedKernelChain P K (i + 1) A ≤
      c * mixedKernelChain Q L (i + 1) A +
        probabilityTV (mixedKernelChain P K i) (mixedKernelChain Q L i) + d := by
  simpa only [mixedKernelChain] using
    probabilityTV_bind_event_le_of_kernel_event_le
      (mixedKernelChain P K i) (mixedKernelChain Q L i) (K i) (L i) c d hKL A hA

/-- Finite additive TV recursion for two homogeneous mixed Markov chains.
At step `i`, the two transition kernels may differ, but their probability TV
is bounded pointwise by `d i`.  The bound pays the initial TV once and the
finite sum of the one-step kernel errors. -/
theorem probabilityTV_mixedKernelChain_le_sum
    (P Q : Measure X) (K L : ℕ → Kernel X X) (d : ℕ → ℝ≥0∞) (r : ℕ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [hK : ∀ i, IsMarkovKernel (K i)] [hL : ∀ i, IsMarkovKernel (L i)]
    (hd : ∀ i < r, d i ≠ ∞)
    (hKL : ∀ i < r, ∀ x, probabilityTV (K i x) (L i x) ≤ d i) :
    probabilityTV (mixedKernelChain P K r) (mixedKernelChain Q L r) ≤
      probabilityTV P Q + ∑ i ∈ Finset.range r, d i := by
  induction r with
  | zero => simp [mixedKernelChain]
  | succ r ih =>
      simp only [mixedKernelChain]
      calc
        probabilityTV ((mixedKernelChain P K r).bind (K r))
            ((mixedKernelChain Q L r).bind (L r)) ≤
            probabilityTV (mixedKernelChain P K r) (mixedKernelChain Q L r) + d r :=
          probabilityTV_bind_le_add_of_kernel_probabilityTV_le
            _ _ _ _ (d r) (hd r (Nat.lt_succ_self r))
            (hKL r (Nat.lt_succ_self r))
        _ ≤ (probabilityTV P Q + ∑ i ∈ Finset.range r, d i) + d r :=
          add_le_add_left (ih
            (fun i hi => hd i (Nat.lt_trans hi (Nat.lt_succ_self r)))
            (fun i hi x => hKL i (Nat.lt_trans hi (Nat.lt_succ_self r)) x)) (d r)
        _ = probabilityTV P Q + ∑ i ∈ Finset.range (Nat.succ r), d i := by
          rw [Finset.sum_range_succ]
          ring

/-- A common transition kernel is a special case of the additive recursion:
finite Markov postprocessing cannot increase probability TV. -/
theorem probabilityTV_mixedKernelChain_same_kernel_le
    (P Q : Measure X) (K : ℕ → Kernel X X) (r : ℕ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [hK : ∀ i, IsMarkovKernel (K i)] :
    probabilityTV (mixedKernelChain P K r) (mixedKernelChain Q K r) ≤
      probabilityTV P Q := by
  have h := probabilityTV_mixedKernelChain_le_sum P Q K K
      (fun _ => 0) r
      (fun _ _ => ENNReal.zero_ne_top)
      (fun i _ x => by simpa using (probabilityTV_self (K i x)))
  simpa using h

/-- Conditional finite affine TV recursion.  The hypothesis `hstep` is kept
at the exact one-step level, so an eventual instantiation must prove the
record-level comparison for each mixed experiment.  A kernel-wise event
comparison such as `mixedKernelChain_event_le_of_kernel_event_le` supplies an
additive input-law TV term, but does not prove `hstep` without a separate
oscillation or coupling argument. -/
theorem probabilityTV_mixedKernelChain_affine_bound
    (P Q : Measure X) (K L : ℕ → Kernel X X) (c d : ℝ≥0∞) (r : ℕ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [hK : ∀ i, IsMarkovKernel (K i)] [hL : ∀ i, IsMarkovKernel (L i)]
    (hstep : ∀ i < r,
      probabilityTV (mixedKernelChain P K (i + 1))
          (mixedKernelChain Q L (i + 1)) ≤
        c * probabilityTV (mixedKernelChain P K i)
          (mixedKernelChain Q L i) + d) :
    probabilityTV (mixedKernelChain P K r) (mixedKernelChain Q L r) ≤
      c ^ r * probabilityTV P Q + d * (∑ i ∈ Finset.range r, c ^ i) := by
  have hgeom : ∀ n : ℕ,
      c * (∑ i ∈ Finset.range n, c ^ i) + 1 =
        c ^ n + ∑ i ∈ Finset.range n, c ^ i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, pow_succ]
        calc
          c * (∑ i ∈ Finset.range n, c ^ i + c ^ n) + 1 =
              (c * (∑ i ∈ Finset.range n, c ^ i) + 1) + c * c ^ n := by
            rw [mul_add]
            ac_rfl
          _ = (c ^ n + ∑ i ∈ Finset.range n, c ^ i) + c * c ^ n := by
            rw [ih]
          _ = c ^ n * c + (∑ i ∈ Finset.range n, c ^ i + c ^ n) := by
            ac_rfl
  have hrec : ∀ (u : ℕ → ℝ≥0∞), ∀ r : ℕ,
      (∀ i < r, u (i + 1) ≤ c * u i + d) →
      u r ≤ c ^ r * u 0 + d * (∑ i ∈ Finset.range r, c ^ i) := by
    intro u n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
        intro h
        calc
          u (n + 1) ≤ c * u n + d := h n (Nat.lt_succ_self n)
          _ ≤ c * (c ^ n * u 0 + d * (∑ i ∈ Finset.range n, c ^ i)) + d :=
            add_le_add (mul_le_mul_right (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))) c) le_rfl
          _ = c ^ (n + 1) * u 0 + d * (∑ i ∈ Finset.range (Nat.succ n), c ^ i) := by
            rw [Finset.sum_range_succ]
            calc
              c * (c ^ n * u 0 + d * (∑ i ∈ Finset.range n, c ^ i)) + d =
                  c ^ (n + 1) * u 0 +
                    d * (c * (∑ i ∈ Finset.range n, c ^ i) + 1) := by
                rw [pow_succ]
                simp only [mul_add]
                ac_rfl
              _ = c ^ (n + 1) * u 0 +
                    d * (c ^ n + ∑ i ∈ Finset.range n, c ^ i) := by
                rw [hgeom n]
              _ = c ^ (n + 1) * u 0 +
                    d * (∑ i ∈ Finset.range n, c ^ i + c ^ n) := by
                ac_rfl
  have h := hrec
    (fun i => probabilityTV (mixedKernelChain P K i) (mixedKernelChain Q L i))
    r hstep
  simpa only [mixedKernelChain_zero] using h

/-! ### Varying affine coefficients -/

/-- The multiplicative coefficient contributed by the transitions strictly
after index `j` in a finite affine recursion. -/
def affineTailProduct (c : ℕ → ℝ≥0∞) (j r : ℕ) : ℝ≥0∞ :=
  ∏ i ∈ Finset.Ico (j + 1) r, c i

/-- The accumulated additive term in a finite affine recursion with varying
coefficients.  The empty sum at `r = 0` is zero. -/
def affineTailError (c d : ℕ → ℝ≥0∞) (r : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range r, d j * affineTailProduct c j r

/-- Finite mixed-chain TV recursion with coefficients that may vary at every
step.  If `u (i+1) ≤ c i * u i + d i`, the exact unrolling is
`u r ≤ (∏ i<r c i) * u 0 +
  Σ j<r d j * (∏ j<i<r c i)`.
This is the heterogeneous form needed when stage privacy budgets vary. -/
theorem probabilityTV_mixedKernelChain_affine_bound_varying
    (P Q : Measure X) (K L : ℕ → Kernel X X) (c d : ℕ → ℝ≥0∞) (r : ℕ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [hK : ∀ i, IsMarkovKernel (K i)] [hL : ∀ i, IsMarkovKernel (L i)]
    (hstep : ∀ i < r,
      probabilityTV (mixedKernelChain P K (i + 1))
          (mixedKernelChain Q L (i + 1)) ≤
        c i * probabilityTV (mixedKernelChain P K i)
          (mixedKernelChain Q L i) + d i) :
    probabilityTV (mixedKernelChain P K r) (mixedKernelChain Q L r) ≤
      (∏ i ∈ Finset.range r, c i) * probabilityTV P Q +
        affineTailError c d r := by
  have htail : ∀ n : ℕ,
      affineTailError c d (n + 1) = affineTailError c d n * c n + d n := by
    intro n
    unfold affineTailError
    rw [Finset.sum_range_succ]
    have hsum :
        (∑ j ∈ Finset.range n,
          d j * affineTailProduct c j (n + 1)) =
          (∑ j ∈ Finset.range n,
            d j * affineTailProduct c j n) * c n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < n := Finset.mem_range.mp hj
      unfold affineTailProduct
      rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt hjlt)]
      ring
    rw [hsum]
    simp [affineTailProduct]
  have hbound : ∀ n ≤ r,
      probabilityTV (mixedKernelChain P K n) (mixedKernelChain Q L n) ≤
        (∏ i ∈ Finset.range n, c i) * probabilityTV P Q +
          affineTailError c d n := by
    intro n hn
    induction n with
    | zero => simp [affineTailError]
    | succ n ih =>
        calc
          probabilityTV (mixedKernelChain P K (n + 1))
              (mixedKernelChain Q L (n + 1)) ≤
              c n * probabilityTV (mixedKernelChain P K n)
                (mixedKernelChain Q L n) + d n :=
            hstep n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)
          _ ≤ c n *
                ((∏ i ∈ Finset.range n, c i) * probabilityTV P Q +
                  affineTailError c d n) + d n := by
            exact add_le_add
              (mul_le_mul_right (ih (Nat.le_of_succ_le hn)) (c n)) le_rfl
          _ = (∏ i ∈ Finset.range (n + 1), c i) * probabilityTV P Q +
                affineTailError c d (n + 1) := by
            rw [Finset.prod_range_succ, htail n]
            ring
  exact hbound r le_rfl

/-! A pointwise affine comparison of the transition kernels yields an
additive TV recursion after mixing.  The extra current-law TV term is
explicit: without an oscillation or coupling hypothesis it cannot be
absorbed into the affine coefficient of the previous TV. -/

theorem probabilityTV_bind_le_event_affine_add
    (P Q : Measure X) (K L : Kernel X X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsMarkovKernel K] [IsMarkovKernel L]
    (c d : ℝ≥0∞) (hc : 1 ≤ c) (hc_top : c ≠ ∞) (hd_top : d ≠ ∞)
    (hKL : ∀ x (A : Set X), MeasurableSet A → K x A ≤ c * L x A + d)
    (hLK : ∀ x (A : Set X), MeasurableSet A → L x A ≤ c * K x A + d) :
    probabilityTV (P.bind K) (Q.bind L) ≤
      probabilityTV P Q + ENNReal.ofReal (c.toReal - 1 + d.toReal) := by
  have htv_top : probabilityTV P Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one P Q)
  have hsum_top : probabilityTV P Q + d ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨htv_top, hd_top⟩
  have hforward : ∀ A : Set X, MeasurableSet A →
      (P.bind K) A ≤ c * (Q.bind L) A + (probabilityTV P Q + d) := by
    intro A hA
    simpa only [add_assoc] using
      (probabilityTV_bind_event_le_of_kernel_event_le P Q K L c d hKL A hA)
  have hbackward : ∀ A : Set X, MeasurableSet A →
      (Q.bind L) A ≤ c * (P.bind K) A + (probabilityTV P Q + d) := by
    intro A hA
    simpa only [probabilityTV_symm, add_assoc] using
      (probabilityTV_bind_event_le_of_kernel_event_le Q P L K c d hLK A hA)
  have htv := probabilityTV_le_of_event_affine
    (P.bind K) (Q.bind L) c (probabilityTV P Q + d) hc hc_top hsum_top
    hforward hbackward
  have hnonneg : 0 ≤ c.toReal - 1 + d.toReal := by
    have hc_real : 1 ≤ c.toReal :=
      (ENNReal.toReal_le_toReal ENNReal.one_ne_top hc_top).mpr hc
    linarith [ENNReal.toReal_nonneg (a := d)]
  have hsplit : ENNReal.ofReal (c.toReal - 1 +
      (probabilityTV P Q + d).toReal) =
      probabilityTV P Q + ENNReal.ofReal (c.toReal - 1 + d.toReal) := by
    calc
      ENNReal.ofReal (c.toReal - 1 +
          (probabilityTV P Q + d).toReal) =
          ENNReal.ofReal (c.toReal - 1 + d.toReal +
            (probabilityTV P Q).toReal) := by
        rw [ENNReal.toReal_add htv_top hd_top]
        congr 1
        ring
      _ = ENNReal.ofReal (c.toReal - 1 + d.toReal) +
          ENNReal.ofReal (probabilityTV P Q).toReal := by
        rw [ENNReal.ofReal_add hnonneg ENNReal.toReal_nonneg]
      _ = ENNReal.ofReal (probabilityTV P Q).toReal +
          ENNReal.ofReal (c.toReal - 1 + d.toReal) := by
        exact add_comm _ _
      _ = probabilityTV P Q + ENNReal.ofReal (c.toReal - 1 + d.toReal) := by
        rw [ENNReal.ofReal_toReal htv_top]
  rw [hsplit] at htv
  exact htv

/-- Finite mixed-chain TV bound from pointwise affine event comparisons.
Each Markov step contributes the direct event-TV cost
`ofReal (c.toReal - 1 + d.toReal)` in addition to the initial mixing-law TV.
This is the measure-level finite-chain interface available without a separate
oscillation/coupling argument. -/
theorem probabilityTV_mixedKernelChain_event_affine_add_le
    (P Q : Measure X) (K L : ℕ → Kernel X X) (c d : ℝ≥0∞) (r : ℕ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [hK : ∀ i, IsMarkovKernel (K i)] [hL : ∀ i, IsMarkovKernel (L i)]
    (hc : 1 ≤ c) (hc_top : c ≠ ∞) (hd_top : d ≠ ∞)
    (hKL : ∀ i < r, ∀ x (A : Set X), MeasurableSet A →
      K i x A ≤ c * L i x A + d)
    (hLK : ∀ i < r, ∀ x (A : Set X), MeasurableSet A →
      L i x A ≤ c * K i x A + d) :
    probabilityTV (mixedKernelChain P K r) (mixedKernelChain Q L r) ≤
      probabilityTV P Q + (r : ℝ≥0∞) *
        ENNReal.ofReal (c.toReal - 1 + d.toReal) := by
  let b : ℝ≥0∞ := ENNReal.ofReal (c.toReal - 1 + d.toReal)
  have hb : b ≠ ∞ := ENNReal.ofReal_ne_top
  have hstep : ∀ i < r,
      probabilityTV (mixedKernelChain P K (i + 1))
          (mixedKernelChain Q L (i + 1)) ≤
        probabilityTV (mixedKernelChain P K i)
          (mixedKernelChain Q L i) + b := by
    intro i hi
    simpa only [mixedKernelChain] using
      (probabilityTV_bind_le_event_affine_add
        (mixedKernelChain P K i) (mixedKernelChain Q L i) (K i) (L i)
        c d hc hc_top hd_top (hKL i hi) (hLK i hi))
  have hrec : ∀ (u : ℕ → ℝ≥0∞), ∀ r : ℕ,
      (∀ i < r, u (i + 1) ≤ u i + b) →
      u r ≤ u 0 + (r : ℝ≥0∞) * b := by
    intro u n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
        intro h
        calc
          u (n + 1) ≤ u n + b := h n (Nat.lt_succ_self n)
          _ ≤ (u 0 + (n : ℝ≥0∞) * b) + b := by
            simpa [add_comm] using
              (add_le_add_right (ih (fun i hi => h i (Nat.lt_trans hi
                (Nat.lt_succ_self n)))) b)
          _ = u 0 + ((n + 1 : ℕ) : ℝ≥0∞) * b := by
            push_cast
            ring
  have h := hrec
    (fun i => probabilityTV (mixedKernelChain P K i)
      (mixedKernelChain Q L i)) r hstep
  simpa only [mixedKernelChain_zero, b] using h

end FormalDP
