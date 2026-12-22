import FormalDP.Probability.CountableWeakCompactness
import FormalDP.Privacy.ApproximateDPClosure
import FormalDP.Privacy.Profile
import FormalDP.PrivateStatistics.DenseProfileExtension

/-!
# Common compact-output subsequences for profile laws

This file performs the countable diagonal step needed before constructing an
ambient profile kernel.  The output laws and their common subsequence are
chosen here; no limiting law or kernel is supplied by the caller.  The
event-wise profile inequalities are then passed to the chosen laws by the
weak-closure theorem with varying affine coefficients.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace FormalDP

/-!
The coefficient functions are deliberately `ENNReal` valued.  Thus the
finite-sample hypothesis is exactly the affine event inequality used by the
privacy layer, and the theorem does not hide a conversion from real
probabilities or densities.
-/

/-- A countable compact-output family with eventually affine profile bounds
has a common strictly increasing subsequence whose weak limit laws satisfy
the limiting profile inequalities on every pair and every measurable event.

The laws in the conclusion are existentially constructed by the common weak
compactness step.  In particular, this theorem does not assume a limiting law
family or a Markov kernel as input. -/
theorem exists_common_profile_subseq_of_eventually_affine
    {I Z : Type*} [Countable I] [PseudoMetricSpace I]
    [PseudoMetricSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [CompactSpace Z]
    (κ : ℝ) (μ : I → ℕ → ProbabilityMeasure Z)
    (c b : I → I → ℕ → ENNReal)
    (hc : ∀ i j, Tendsto (c i j) atTop
      (𝓝 (profileFactor κ (dist i j))))
    (hb : ∀ i j, Tendsto (b i j) atTop
      (𝓝 (profileDefect κ (dist i j))))
    (hineq : ∀ i j, ∀ᶠ n in atTop,
      ∀ A : Set Z, MeasurableSet A →
        (μ i n : Measure Z) A ≤ c i j n * (μ j n : Measure Z) A + b i j n) :
    ∃ (u : ℕ → ℕ), StrictMono u ∧
      ∃ law : I → ProbabilityMeasure Z,
        (∀ i, Tendsto ((μ i) ∘ u) atTop (𝓝 (law i))) ∧
        (∀ i j A, MeasurableSet A →
          (law i : Measure Z) A ≤
            profileFactor κ (dist i j) * (law j : Measure Z) A +
              profileDefect κ (dist i j)) := by
  obtain ⟨u, law, hu, hweak⟩ :=
    probabilityMeasure_exists_common_subseq_tendsto_of_compactSpace μ
  refine ⟨u, hu, law, hweak, ?_⟩
  intro i j A hA
  have hu_atTop : Tendsto u atTop atTop := hu.tendsto_atTop
  have hPi : Tendsto (fun n => μ i (u n)) atTop (𝓝 (law i)) := by
    simpa [Function.comp_def] using hweak i
  have hPj : Tendsto (fun n => μ j (u n)) atTop (𝓝 (law j)) := by
    simpa [Function.comp_def] using hweak j
  have hci : Tendsto (fun n => c i j (u n)) atTop
      (𝓝 (profileFactor κ (dist i j))) :=
    (hc i j).comp hu_atTop
  have hbi : Tendsto (fun n => b i j (u n)) atTop
      (𝓝 (profileDefect κ (dist i j))) :=
    (hb i j).comp hu_atTop
  have hineq' : ∀ᶠ n in atTop, ∀ A : Set Z, MeasurableSet A →
      (μ i (u n) : Measure Z) A ≤
        c i j (u n) * (μ j (u n) : Measure Z) A + b i j (u n) :=
    hu_atTop.eventually (hineq i j)
  exact (measure_affine_le_of_weak_tendsto_of_tendsto
    (fun n => μ i (u n)) (fun n => μ j (u n)) (law i) (law j)
    hPi hPj (c i j ∘ u) (b i j ∘ u)
    (profileFactor κ (dist i j)) (profileDefect κ (dist i j)) hci hbi
    ENNReal.ofReal_ne_top hineq') A hA

/-!
The dense-input wrapper below is the point at which the automatically chosen
laws become an actual ambient profile kernel.  The common subsequence and the
dense laws are still existentially produced by the compactness theorem; the
only supplied input law data are the finite-sample laws on the countable dense
set.
-/

/-- On a countable dense input set, the common compact-output subsequence and
its limiting laws produce an actual ambient profile kernel.

The returned kernel is obtained by `DenseProfileKernelExtension.ofDenseLaws`.
It agrees with the automatically selected limiting law on every dense input,
while the same strictly increasing subsequence witnesses weak convergence of
the finite-sample laws there. -/
theorem exists_common_profile_subseq_dense_kernel
    {E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [CompactSpace Z]
    {D : Set E} (hD : D.Countable) (hDense : Dense D)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (μ : D → ℕ → ProbabilityMeasure Z)
    (c b : D → D → ℕ → ENNReal)
    (hc : ∀ i j, Tendsto (c i j) atTop
      (𝓝 (profileFactor κ (dist (i : E) (j : E)))))
    (hb : ∀ i j, Tendsto (b i j) atTop
      (𝓝 (profileDefect κ (dist (i : E) (j : E)))))
    (hineq : ∀ i j, ∀ᶠ n in atTop,
      ∀ A : Set Z, MeasurableSet A →
        (μ i n : Measure Z) A ≤ c i j n * (μ j n : Measure Z) A + b i j n) :
    ∃ (u : ℕ → ℕ), StrictMono u ∧
      ∃ law : D → ProbabilityMeasure Z,
        (∀ i, Tendsto ((μ i) ∘ u) atTop (𝓝 (law i))) ∧
        ∃ K : ProfileKernel κ E Z,
          ∀ d : D, K.kernel (d : E) = (law d : Measure Z) := by
  letI : Countable D := hD
  obtain ⟨u, hu, law, hweak, hprofile⟩ :=
    exists_common_profile_subseq_of_eventually_affine κ μ c b
      (fun i j => by
        simpa only [Subtype.dist_eq] using hc i j)
      (fun i j => by
        simpa only [Subtype.dist_eq] using hb i j)
      hineq
  have hprofile' : ∀ x y : D, ∀ A : Set Z, MeasurableSet A →
      (law x : Measure Z) A ≤
        profileFactor κ (dist (x : E) (y : E)) * (law y : Measure Z) A +
          profileDefect κ (dist (x : E) (y : E)) := by
    intro x y A hA
    simpa only [Subtype.dist_eq] using hprofile x y A hA
  let H := DenseProfileKernelExtension.ofDenseLaws hDense law hκ hκ1 hprofile'
  refine ⟨u, hu, law, hweak, H.toProfileKernel, ?_⟩
  intro d
  exact H.dense_kernel d


/-! Dense laws and an independently indexed model slice share the same
extended profile kernel. Only asymptotic TV control is required. -/

set_option maxHeartbeats 800000 in
theorem exists_common_profile_subseq_dense_kernel_of_approximating_family
    {E Θ Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [CompactSpace Z]
    {D : Set E} (hD : D.Countable) (hDense : Dense D)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (μD : D → ℕ → ProbabilityMeasure Z)
    (c b : D → D → ℕ → ENNReal)
    (hc : ∀ i j, Tendsto (c i j) atTop
      (𝓝 (profileFactor κ (dist (i : E) (j : E)))))
    (hb : ∀ i j, Tendsto (b i j) atTop
      (𝓝 (profileDefect κ (dist (i : E) (j : E)))))
    (hineq : ∀ (i j : D), ∀ᶠ n in atTop,
      ∀ A : Set Z, MeasurableSet A →
        (μD i n : Measure Z) A ≤ c i j n * (μD j n : Measure Z) A + b i j n)
    (a : Θ → E) (ν : Θ → ℕ → ProbabilityMeasure Z)
    (hTV : ∀ θ d, limsup
      (fun n => probabilityTV (ν θ n : Measure Z) (μD d n : Measure Z)) atTop ≤
        ENNReal.ofReal (dpProfileOmega κ (dist (a θ) (d : E)))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ E Z,
        (∀ d : D, Tendsto (fun n => μD d (u n)) atTop
          (𝓝 (⟨K.kernel (d : E), inferInstance⟩ : ProbabilityMeasure Z))) ∧
        (∀ θ : Θ, Tendsto (fun n => ν θ (u n)) atTop
          (𝓝 (⟨K.kernel (a θ), inferInstance⟩ : ProbabilityMeasure Z))) := by
  obtain ⟨u, hu, law, hweak, K, hK⟩ :=
    exists_common_profile_subseq_dense_kernel hD hDense κ hκ hκ1 μD c b hc hb hineq
  have hprofile : ∀ x y : D, ∀ A : Set Z, MeasurableSet A →
      (law x : Measure Z) A ≤
        profileFactor κ (dist (x : E) (y : E)) * (law y : Measure Z) A +
          profileDefect κ (dist (x : E) (y : E)) := by
    intro x y A hA
    rw [← hK x, ← hK y]
    exact K.profile x y A hA
  let H := DenseProfileKernelExtension.ofDenseLaws hDense law hκ hκ1 hprofile
  have hQ : ∀ d : D, Tendsto (fun n => μD d (u n)) atTop (𝓝 (H.law d)) := by
    intro d
    have hd := hweak d
    change Tendsto (fun n => μD d (u n)) atTop (𝓝 (law d))
    simpa [Function.comp_def] using hd
  have hdense : ∀ d : D, Tendsto (fun n => μD d (u n)) atTop
      (𝓝 (⟨K.kernel (d : E), inferInstance⟩ : ProbabilityMeasure Z)) := by
    intro d
    have hlaw : (law d : ProbabilityMeasure Z) =
        (⟨K.kernel (d : E), inferInstance⟩ : ProbabilityMeasure Z) := by
      apply Subtype.ext
      exact (hK d).symm
    rw [← hlaw]
    exact hQ d
  have hall : ∀ θ : Θ, Tendsto (fun n => ν θ (u n)) atTop
      (𝓝 (H.limitLaw (a θ))) := by
    intro θ
    obtain ⟨ad, had⟩ := denseInput_exists_sequence hDense (a θ)
    let ε : ℕ → ℝ := fun j => dpProfileOmega κ (dist (a θ) (ad j : E))
    have hε_nonneg : ∀ j, 0 ≤ ε j := by
      intro j
      exact dpProfileOmega_nonneg hκ (dist_nonneg)
    have hdist : Tendsto (fun j => dist (a θ) (ad j : E)) atTop (𝓝 0) := by
      have hp : Tendsto (fun j => ((a θ, (ad j : E)))) atTop
          (𝓝 (a θ, a θ)) :=
        tendsto_const_nhds.prodMk_nhds had
      simpa [Function.comp_def] using
        (continuous_dist.tendsto (a θ, a θ)).comp hp
    have hε : Tendsto ε atTop (𝓝 0) := by
      simpa [ε, Function.comp_def, dpProfileOmega, dpProfilePhi_zero] using
        ((dpProfileOmega_continuous κ).tendsto 0).comp hdist
    have hTV' : ∀ j, limsup
        (fun n => probabilityTV (ν θ (u n) : Measure Z)
          (μD (ad j) (u n) : Measure Z)) atTop ≤ ENNReal.ofReal (ε j) := by
      intro j
      have hcomp : limsup (fun n => probabilityTV (ν θ (u n) : Measure Z)
          (μD (ad j) (u n) : Measure Z)) atTop ≤
          limsup (fun n => probabilityTV (ν θ n : Measure Z)
            (μD (ad j) n : Measure Z)) atTop := by
        simpa only [Function.comp_def] using hu.tendsto_atTop.limsup_comp_le_limsup
          (u := fun n => probabilityTV (ν θ n : Measure Z)
            (μD (ad j) n : Measure Z))
      have hlim := hcomp.trans (hTV θ (ad j))
      simpa only [Function.comp_def, ε] using hlim
    exact H.weak_tendsto_of_dense_approximation hκ hκ1
      (fun n => ν θ (u n)) (fun d n => μD d (u n)) hQ
      ad (a θ) had ε hε_nonneg hε hTV'
  have hK' : K.kernel = H.kernel := by
    apply ProfileKernel.eq_of_eq_on_dense K H.toProfileKernel hκ hκ1 hDense
    intro d hd
    calc
      K.kernel d = (law ⟨d, hd⟩ : Measure Z) := hK ⟨d, hd⟩
      _ = H.kernel d := (H.dense_kernel ⟨d, hd⟩).symm
  refine ⟨u, hu, K, hdense, ?_⟩
  intro θ
  have hθ := hall θ
  have hKθ : (⟨H.limitLaw (a θ), inferInstance⟩ : ProbabilityMeasure Z) =
      (⟨K.kernel (a θ), inferInstance⟩ : ProbabilityMeasure Z) := by
    apply Subtype.ext
    calc
      (H.limitLaw (a θ) : Measure Z) = H.kernel (a θ) :=
        (H.kernel_eq_limitLaw (a θ)).symm
      _ = K.kernel (a θ) := congrArg (fun k : ProbabilityTheory.Kernel E Z => k (a θ)) hK'.symm
  rw [← hKθ]
  exact hθ

/-! The same bridge after an already chosen strictly increasing sample-size
subsequence.  All families are composed with `v` before compact selection,
so the returned sequence indexes the original laws at `v (u n)`. -/

set_option maxHeartbeats 800000 in
theorem exists_common_profile_subseq_dense_kernel_of_approximating_family_along
    {E Θ Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [CompactSpace Z]
    {D : Set E} (hD : D.Countable) (hDense : Dense D)
    (v : ℕ → ℕ) (hv : StrictMono v)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (μD : D → ℕ → ProbabilityMeasure Z)
    (c b : D → D → ℕ → ENNReal)
    (hc : ∀ i j, Tendsto (c i j) atTop
      (𝓝 (profileFactor κ (dist (i : E) (j : E)))))
    (hb : ∀ i j, Tendsto (b i j) atTop
      (𝓝 (profileDefect κ (dist (i : E) (j : E)))))
    (hineq : ∀ (i j : D), ∀ᶠ n in atTop,
      ∀ A : Set Z, MeasurableSet A →
        (μD i n : Measure Z) A ≤ c i j n * (μD j n : Measure Z) A + b i j n)
    (a : Θ → E) (ν : Θ → ℕ → ProbabilityMeasure Z)
    (hTV : ∀ θ d, limsup
      (fun n => probabilityTV (ν θ n : Measure Z) (μD d n : Measure Z)) atTop ≤
        ENNReal.ofReal (dpProfileOmega κ (dist (a θ) (d : E)))) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ E Z,
        (∀ d : D, Tendsto (fun n => μD d (v (u n))) atTop
          (𝓝 (⟨K.kernel (d : E), inferInstance⟩ : ProbabilityMeasure Z))) ∧
        (∀ θ : Θ, Tendsto (fun n => ν θ (v (u n))) atTop
          (𝓝 (⟨K.kernel (a θ), inferInstance⟩ : ProbabilityMeasure Z))) := by
  let μDv : D → ℕ → ProbabilityMeasure Z := fun d n => μD d (v n)
  let νv : Θ → ℕ → ProbabilityMeasure Z := fun θ n => ν θ (v n)
  let cv : D → D → ℕ → ENNReal := fun i j n => c i j (v n)
  let bv : D → D → ℕ → ENNReal := fun i j n => b i j (v n)
  have hcv : ∀ i j, Tendsto (cv i j) atTop
      (𝓝 (profileFactor κ (dist (i : E) (j : E)))) := by
    intro i j
    exact (hc i j).comp hv.tendsto_atTop
  have hbv : ∀ i j, Tendsto (bv i j) atTop
      (𝓝 (profileDefect κ (dist (i : E) (j : E)))) := by
    intro i j
    exact (hb i j).comp hv.tendsto_atTop
  have hineqv : ∀ (i j : D), ∀ᶠ n in atTop,
      ∀ A : Set Z, MeasurableSet A →
        (μDv i n : Measure Z) A ≤ cv i j n * (μDv j n : Measure Z) A + bv i j n := by
    intro i j
    filter_upwards [hv.tendsto_atTop.eventually (hineq i j)] with n hn
    exact hn
  have hTVv : ∀ θ d, limsup
      (fun n => probabilityTV (νv θ n : Measure Z) (μDv d n : Measure Z)) atTop ≤
        ENNReal.ofReal (dpProfileOmega κ (dist (a θ) (d : E))) := by
    intro θ d
    have hcomp : limsup (fun n => probabilityTV (ν θ (v n) : Measure Z)
        (μD d (v n) : Measure Z)) atTop ≤
        limsup (fun n => probabilityTV (ν θ n : Measure Z)
          (μD d n : Measure Z)) atTop := by
      simpa only [Function.comp_def] using hv.tendsto_atTop.limsup_comp_le_limsup
        (u := fun n => probabilityTV (ν θ n : Measure Z)
          (μD d n : Measure Z))
    exact hcomp.trans (hTV θ d)
  obtain ⟨u, hu, K, hdense, hall⟩ :=
    exists_common_profile_subseq_dense_kernel_of_approximating_family
      hD hDense κ hκ hκ1 μDv cv bv hcv hbv hineqv a νv hTVv
  refine ⟨u, hu, K, ?_, ?_⟩
  · intro d
    simpa [μDv] using hdense d
  · intro θ
    simpa [νv] using hall θ

/-- Pointwise tightness on the full input space constructs one subsequence
and one actual profile kernel with weak convergence at every input. The output
space need not be compact, and no limiting kernel is supplied. -/
theorem ProfileKernel.exists_common_subseq_of_tight
    {E Z : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [PseudoMetricSpace Z] [T2Space Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {κ : ℝ} (K : ℕ → ProfileKernel κ E Z) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hT : ∀ x : E, IsTightMeasureSet {μ : Measure Z | ∃ n, (K n).kernel x = μ}) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ A : ProfileKernel κ E Z,
      ∀ x : E, Tendsto (β := ProbabilityMeasure Z)
        (fun n => ⟨(K (u n)).kernel x, inferInstance⟩) atTop
        (𝓝 (⟨A.kernel x, inferInstance⟩ : ProbabilityMeasure Z)) := by
  let μ : E → ℕ → ProbabilityMeasure Z := fun x n => ⟨(K n).kernel x, inferInstance⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  obtain ⟨u, law, hu, hweak⟩ :=
    probabilityMeasure_exists_common_subseq_tendsto_of_tight_on_countable μ D hDc
      (fun x _ => hT x)
  have hp : ∀ x y : D, ∀ S : Set Z, MeasurableSet S →
      (law x : Measure Z) S ≤ profileFactor κ (dist (x : E) (y : E)) *
        (law y : Measure Z) S + profileDefect κ (dist (x : E) (y : E)) := by
    intro x y S hS
    exact measure_affine_le_of_weak_tendsto
      (fun n => μ x (u n)) (fun n => μ y (u n)) (law x) (law y)
      (hweak x x.property) (hweak y y.property)
      (profileFactor κ (dist (x : E) (y : E)))
      (profileDefect κ (dist (x : E) (y : E))) ENNReal.ofReal_ne_top
      (fun n => (K (u n)).profile x y) S hS
  let H := DenseProfileKernelExtension.ofDenseLaws hDd (fun d : D => law d) hκ hκ1 hp
  refine ⟨u, hu, H.toProfileKernel, ?_⟩
  intro x
  obtain ⟨dd, hdd⟩ := denseInput_exists_sequence hDd x
  have hQ : ∀ d : D, Tendsto (fun n => μ d (u n)) atTop (𝓝 (H.law d)) :=
    fun d => hweak d d.property
  have hdist : Tendsto (fun j => dist x (dd j : E)) atTop (𝓝 0) := by
    simpa only [dist_self] using
      (tendsto_const_nhds (x := x)).dist hdd
  have hε : Tendsto (fun j => dpProfileOmega κ (dist x (dd j : E))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, dpProfileOmega, dpProfilePhi_zero, min_eq_right zero_le_one] using
      ((dpProfileOmega_continuous κ).tendsto 0).comp hdist
  have hTV : ∀ j, limsup (fun n => probabilityTV
      (μ x (u n) : Measure Z) (μ (dd j) (u n) : Measure Z)) atTop ≤
        ENNReal.ofReal (dpProfileOmega κ (dist x (dd j : E))) := by
    intro j
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
    exact (K (u n)).probabilityTV_le_profileOmega hκ hκ1 x (dd j : E)
  have hx := H.weak_tendsto_of_dense_approximation hκ hκ1
    (fun n => μ x (u n)) (fun d n => μ d (u n)) hQ dd x hdd
    (fun j => dpProfileOmega κ (dist x (dd j : E)))
    (fun _ => dpProfileOmega_nonneg hκ dist_nonneg) hε hTV
  have he : (⟨H.toProfileKernel.kernel x, inferInstance⟩ : ProbabilityMeasure Z) =
      H.limitLaw x := by
    apply Subtype.ext
    exact H.kernel_eq_limitLaw x
  rw [he]
  exact hx

end FormalDP
