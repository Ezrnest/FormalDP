import FormalDP.Privacy.Profile
import FormalDP.Privacy.ProfileComposition
import FormalDP.Privacy.ApproximateDPFiniteProduct

/-!
# Product profile kernels

Independent releases can spend separate pieces of the same profile distance.
This file records binary and arbitrary finite input-map constructions. The
source distances are kept explicit: a product profile kernel is available
whenever the component displacements sum to at most the target displacement.
This is the finite-coordinate interface used by product noise and partition
releases; it does not identify an arbitrary product mechanism with such a
split without the displayed metric hypothesis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

variable {G E F Z W : Type*}
  [MeasurableSpace G] [MeasurableSpace E] [MeasurableSpace F]
  [MeasurableSpace Z] [MeasurableSpace W]
  [PseudoMetricSpace G] [PseudoMetricSpace E] [PseudoMetricSpace F]

private theorem prod_event_le_left_profile
    (μ μ' : Measure Z) (ν : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν]
    (c d : ℝ≥0∞)
    (h : ∀ B : Set Z, MeasurableSet B → μ B ≤ c * μ' B + d)
    {A : Set (Z × W)} (hA : MeasurableSet A) :
    μ.prod ν A ≤ c * μ'.prod ν A + d := by
  rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
  let f : W → ℝ≥0∞ := fun w => μ ((fun z => (z, w)) ⁻¹' A)
  let g : W → ℝ≥0∞ := fun w => μ' ((fun z => (z, w)) ⁻¹' A)
  have hf : Measurable f := measurable_measure_prodMk_right hA
  have hg : Measurable g := measurable_measure_prodMk_right hA
  calc
    (∫⁻ w, f w ∂ν) ≤ ∫⁻ w, c * g w + d ∂ν := by
      exact lintegral_mono fun w => h _ (measurable_prodMk_right hA)
    _ = c * (∫⁻ w, g w ∂ν) + d := by
      rw [lintegral_add_left (hg.const_mul c), lintegral_const_mul c hg]
      simp

private theorem prod_event_le_right_profile
    (μ : Measure Z) (ν ν' : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (c d : ℝ≥0∞)
    (h : ∀ B : Set W, MeasurableSet B → ν B ≤ c * ν' B + d)
    {A : Set (Z × W)} (hA : MeasurableSet A) :
    μ.prod ν A ≤ c * μ.prod ν' A + d := by
  rw [Measure.prod_apply hA, Measure.prod_apply hA]
  let f : Z → ℝ≥0∞ := fun z => ν (Prod.mk z ⁻¹' A)
  let g : Z → ℝ≥0∞ := fun z => ν' (Prod.mk z ⁻¹' A)
  have hf : Measurable f := measurable_measure_prodMk_left hA
  have hg : Measurable g := measurable_measure_prodMk_left hA
  calc
    (∫⁻ z, f z ∂μ) ≤ ∫⁻ z, c * g z + d ∂μ := by
      exact lintegral_mono fun z => h _ (measurable_prodMk_left hA)
    _ = c * (∫⁻ z, g z ∂μ) + d := by
      rw [lintegral_add_left (hg.const_mul c), lintegral_const_mul c hg]
      simp

namespace ProfileKernel

/-- Independent profile releases on two measurable input maps.

The component profile distances are added before comparison with the target
distance.  Consequently the resulting factor and defect are the original
profile terms at `dist u v`, including the exact affine transport of the
first component's defect through the second component's factor.
-/
def productPullback
    (K : ProfileKernel κ E Z) (L : ProfileKernel κ F W)
    (f : G → E) (g : G → F) (hf : Measurable f) (hg : Measurable g)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hsplit : ∀ u v : G,
      dist (f u) (f v) + dist (g u) (g v) ≤ dist u v) :
    ProfileKernel κ G (Z × W) where
  kernel := K.kernel.comap f hf ×ₖ L.kernel.comap g hg
  markov := inferInstance
  profile := by
    intro u v A hA
    rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
      Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
    let d₁ : ℝ := dist (f u) (f v)
    let d₂ : ℝ := dist (g u) (g v)
    let c₁ : ℝ≥0∞ := profileFactor κ d₁
    let c₂ : ℝ≥0∞ := profileFactor κ d₂
    let e₁ : ℝ≥0∞ := profileDefect κ d₁
    let e₂ : ℝ≥0∞ := profileDefect κ d₂
    have hd₁ : 0 ≤ d₁ := dist_nonneg
    have hd₂ : 0 ≤ d₂ := dist_nonneg
    have hK : ∀ B : Set Z, MeasurableSet B →
        K.kernel (f u) B ≤ c₁ * K.kernel (f v) B + e₁ := by
      intro B hB
      exact K.profile (f u) (f v) B hB
    have hL : ∀ B : Set W, MeasurableSet B →
        L.kernel (g u) B ≤ c₂ * L.kernel (g v) B + e₂ := by
      intro B hB
      exact L.profile (g u) (g v) B hB
    have hleft := prod_event_le_left_profile
      (K.kernel (f u)) (K.kernel (f v)) (L.kernel (g v)) c₁ e₁ hK hA
    have hright := prod_event_le_right_profile
      (K.kernel (f u)) (L.kernel (g u)) (L.kernel (g v)) c₂ e₂ hL hA
    have hprod :
        (K.kernel (f u)).prod (L.kernel (g u)) A ≤
          c₂ * c₁ * ((K.kernel (f v)).prod (L.kernel (g v)) A) +
            (c₂ * e₁ + e₂) := by
      calc
        (K.kernel (f u)).prod (L.kernel (g u)) A ≤
            c₂ * (K.kernel (f u)).prod (L.kernel (g v)) A + e₂ := hright
        _ ≤ c₂ * (c₁ * (K.kernel (f v)).prod (L.kernel (g v)) A + e₁) + e₂ := by
          exact add_le_add
            (by simpa only [mul_comm] using mul_le_mul_left hleft c₂) le_rfl
        _ = c₂ * c₁ * ((K.kernel (f v)).prod (L.kernel (g v)) A) +
            (c₂ * e₁ + e₂) := by ring
    have hsum :
        c₂ * c₁ = profileFactor κ (d₁ + d₂) := by
      dsimp [c₁, c₂]
      rw [mul_comm, profileFactor_mul_add]
    have hdef :
        c₂ * e₁ + e₂ = profileDefect κ (d₁ + d₂) := by
      dsimp [c₁, c₂, e₁, e₂]
      calc
        profileFactor κ d₂ * profileDefect κ d₁ + profileDefect κ d₂ =
            profileDefect κ d₂ + profileFactor κ d₂ *
              profileDefect κ d₁ := by ring
        _ = profileDefect κ (d₂ + d₁) :=
          profileDefect_add hκ hκ1 hd₂ hd₁
        _ = profileDefect κ (d₁ + d₂) := by rw [add_comm]
    have hdist : d₁ + d₂ ≤ dist u v := hsplit u v
    have hfactor : profileFactor κ (d₁ + d₂) ≤ profileFactor κ (dist u v) :=
      profileFactor_mono_of_le hκ hdist
    have hdefect : profileDefect κ (d₁ + d₂) ≤ profileDefect κ (dist u v) :=
      profileDefect_mono_of_le hκ hκ1 (add_nonneg hd₁ hd₂) hdist
    calc
      (K.kernel (f u)).prod (L.kernel (g u)) A ≤
          c₂ * c₁ * ((K.kernel (f v)).prod (L.kernel (g v)) A) +
            (c₂ * e₁ + e₂) := hprod
      _ = profileFactor κ (d₁ + d₂) *
          ((K.kernel (f v)).prod (L.kernel (g v)) A) +
            profileDefect κ (d₁ + d₂) := by rw [hsum, hdef]
      _ ≤ profileFactor κ (dist u v) *
          ((K.kernel (f v)).prod (L.kernel (g v)) A) +
            profileDefect κ (dist u v) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hfactor (by exact bot_le)) hdefect

@[simp] theorem productPullback_kernel_apply
    (K : ProfileKernel κ E Z) (L : ProfileKernel κ F W)
    (f : G → E) (g : G → F) (hf : Measurable f) (hg : Measurable g)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hsplit : ∀ u v : G,
      dist (f u) (f v) + dist (g u) (g v) ≤ dist u v) (u : G) :
    (K.productPullback L f g hf hg hκ hκ1 hsplit).kernel u =
      (K.kernel (f u)).prod (L.kernel (g u)) := by
  rw [productPullback, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]

/-! ## Dataset mechanism bridge -/

/-- A split product profile kernel gives an approximate-DP dataset mechanism
once its *total* profile factor and defect are bounded on adjacent query
pairs.  The split-distance premise belongs to the kernel construction, while
the final budget inequalities belong to the chosen dataset query; keeping
these obligations separate lets the same product kernel be reused for several
finite-partition releases. -/
theorem isApproxDP_of_productProfileKernel
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (K : ProfileKernel κ E Z) (L : ProfileKernel κ F W)
    (q : Dataset X n → G) (hq : Measurable q)
    (f : G → E) (g : G → F) (hf : Measurable f) (hg : Measurable g)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hsplit : ∀ u v : G,
      dist (f u) (f v) + dist (g u) (g v) ≤ dist u v)
    {ε δ : ℝ}
    (hfactor : ∀ S T : Dataset X n, Adjacent S T →
      profileFactor κ (dist (q S) (q T)) ≤ approxDPFactor ε)
    (hdefect : ∀ S T : Dataset X n, Adjacent S T →
      profileDefect κ (dist (q S) (q T)) ≤ approxDPDefect δ) :
    IsApproxDP
      ((K.productPullback L f g hf hg hκ hκ1 hsplit).mechanism q hq) ε δ := by
  exact isApproxDP_of_profileKernel
    (K.productPullback L f g hf hg hκ hκ1 hsplit) q hq hfactor hdefect

end ProfileKernel

/-- A finite independent product has the exact profile at the sum of its
coordinate displacements. No coordinate receives a separate fraction of κ;
the affine defects compose to the original profile defect. -/
theorem Kernel.finiteProd_profile_event {D : Type*} [MeasurableSpace D]
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (m : ℕ) (K : Fin m → Kernel D Z) (hmarkov : ∀ i, IsMarkovKernel (K i))
    (x y : D) (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hstep : ∀ i A, MeasurableSet A →
      K i x A ≤ profileFactor κ (d i) * K i y A + profileDefect κ (d i))
    (A : Set (Fin m → Z)) (hA : MeasurableSet A) :
    Kernel.finiteProd m K x A ≤ profileFactor κ (∑ i, d i) *
      Kernel.finiteProd m K y A + profileDefect κ (∑ i, d i) := by
  have hc (i : Fin m) : IsApproxDPKernel (K i)
      (fun u v : D => u = x ∧ v = y) (κ*d i) (dpProfileDelta κ (d i)) := by
    intro u v huv
    rcases huv with ⟨rfl, rfl⟩
    exact hstep i
  have hp := Kernel.isApproxDPKernel_finiteProd m K
    (fun i => κ*d i) (fun i => dpProfileDelta κ (d i)) hmarkov
    (fun i => dpProfileDelta_nonneg hκ hκ1 (hd i)) hc x y ⟨rfl, rfl⟩ A hA
  simpa only [approxDPBudgetFin_profile, profileFactor, profileDefect,
    approxDPFactor, approxDPDefect] using hp

namespace ProfileKernel

/-- Independent profile releases on a finite collection of measurable input
maps whose total displacement is controlled by the original input distance.
The output is the ordinary finite function space, including dimension zero. -/
def finiteProductPullback {κ : ℝ} (m : ℕ) (K : Fin m → ProfileKernel κ E Z)
    (f : Fin m → G → E) (hf : ∀ i, Measurable (f i))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hsplit : ∀ x y : G, (∑ i, dist (f i x) (f i y)) ≤ dist x y) :
    ProfileKernel κ G (Fin m → Z) where
  kernel := Kernel.finiteProd m (fun i => (K i).kernel.comap (f i) (hf i))
  markov := Kernel.finiteProd_isMarkov m _ (fun _ => inferInstance)
  profile := by
    intro x y A hA
    have he := Kernel.finiteProd_profile_event hκ hκ1 m
      (fun i => (K i).kernel.comap (f i) (hf i)) (fun _ => inferInstance)
      x y (fun i => dist (f i x) (f i y)) (fun _ => dist_nonneg)
      (fun i B hB => (K i).profile (f i x) (f i y) B hB) A hA
    exact he.trans (add_le_add
      (mul_le_mul_of_nonneg_right (profileFactor_mono_of_le hκ (hsplit x y)) bot_le)
      (profileDefect_mono_of_le hκ hκ1 (Finset.sum_nonneg (fun _ _ => dist_nonneg))
        (hsplit x y)))

/-- The constructed finite profile kernel has precisely the independent
coordinate product law, not only the same marginal laws. -/
@[simp] theorem finiteProductPullback_apply {κ : ℝ}
    (m : ℕ) (K : Fin m → ProfileKernel κ E Z)
    (f : Fin m → G → E) (hf : ∀ i, Measurable (f i))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hsplit : ∀ x y : G, (∑ i, dist (f i x) (f i y)) ≤ dist x y) (x : G) :
    (finiteProductPullback m K f hf hκ hκ1 hsplit).kernel x =
      Measure.pi (fun i => (K i).kernel (f i x)) := by
  rw [finiteProductPullback, Kernel.finiteProd_apply_eq_pi m _ (fun _ => inferInstance)]
  rfl

end ProfileKernel
end FormalDP
