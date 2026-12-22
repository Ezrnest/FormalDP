import FormalDP.Analysis.LocalInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Analysis / MeanSquare

Integrated remainder bounds give uniform mean-square expansions for local inverses.
-/

section

/-! Integrating the deterministic local-inverse remainder under actual noise laws.
Moment assumptions are explicit; this module does not assume a Gaussian or iid representation. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace FormalDP
variable {p : ℕ}

/-- A second moment suffices for integrability of the squared nonlinear remainder. -/
theorem localInverse_remainder_integrable {m : ℕ} {F : E p → E m} {y : E p} {θ : E m}
    {B : E p →L[ℝ] E m} {K : ℝ≥0} (hF : LipschitzWith K F) (hl : F y = θ)
    (ν : Measure (E p)) (h2 : Integrable (fun z : E p => ‖z‖ ^ 2) ν) :
    Integrable (fun z => ‖F (y + z) - θ - B z‖ ^ 2) ν := by
  have hc := hF.continuous
  apply (h2.const_mul (((K : ℝ) + ‖B‖) ^ 2)).mono'
  · exact (by fun_prop : Continuous (fun z => ‖F (y + z) - θ - B z‖ ^ 2)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb := localInverse_global_remainder (g := fun _ => y) hF hl B z
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
    simpa only [mul_pow] using hs

/-- The same neighborhood and radius control the integrated remainder for every
noise law with second and fourth moments. No parameterwise measure choice enters the radius. -/
theorem localInverse_integrated_remainder {g F : E p → E p} {a : E p}
    {B : E p →L[ℝ] E p} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hg : ContinuousAt g a) (hleft : ∀ᶠ θ in 𝓝 a, F (g θ) = θ)
    (hd : HasStrictFDerivAt F B (g a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ θ in 𝓝 a, ∀ ν : Measure (E p),
      Integrable (fun z : E p => ‖z‖ ^ 2) ν →
      Integrable (fun z : E p => ‖z‖ ^ 4) ν →
      r ^ 2 * (∫ z, ‖F (g θ + z) - θ - B z‖ ^ 2 ∂ν) ≤
        r ^ 2 * ε * (∫ z, ‖z‖ ^ 2 ∂ν) +
          ((K : ℝ) + ‖B‖) ^ 2 * (∫ z, ‖z‖ ^ 4 ∂ν) := by
  obtain ⟨r, hr, hb⟩ := localInverse_squared_remainder_bound hF hg hleft hd (Real.sqrt_pos.mpr hε)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hb, hleft] with θ hθ hl
  intro ν h2 h4
  have hi := integral_mono
    ((localInverse_remainder_integrable hF hl ν h2).const_mul (r ^ 2))
    ((h2.const_mul (r ^ 2 * ε)).add (h4.const_mul (((K : ℝ) + ‖B‖) ^ 2)))
    (fun z => by simpa only [Pi.add_apply, Real.sq_sqrt hε.le] using hθ z)
  simp only [Pi.add_apply] at hi
  simpa only [integral_add (h2.const_mul (r ^ 2 * ε))
      (h4.const_mul (((K : ℝ) + ‖B‖) ^ 2)), integral_const_mul] using hi
/-- Moving centers and varying noise laws admit a mean-square delta method.
The second moment is O(v), and the fourth moment is o(v); these conditions are
explicit and are weaker than assuming a fourth moment of order v². -/
theorem localInverse_meanSquare_tendsto {ι : Type*} {l : Filter ι}
    {g F : E p → E p} {a : E p} {B : E p →L[ℝ] E p} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hg : ContinuousAt g a)
    (hleft : ∀ᶠ θ in 𝓝 a, F (g θ) = θ) (hd : HasStrictFDerivAt F B (g a))
    (θ : ι → E p) (ν : ι → Measure (E p)) (v : ι → ℝ)
    (hθ : Tendsto θ l (𝓝 a)) (hv : ∀ᶠ i in l, 0 < v i)
    (h2 : ∀ i, Integrable (fun z : E p => ‖z‖ ^ 2) (ν i))
    (h4 : ∀ i, Integrable (fun z : E p => ‖z‖ ^ 4) (ν i))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ i in l, (∫ z, ‖z‖ ^ 2 ∂ν i) ≤ C * v i)
    (ht : Tendsto (fun i => (∫ z, ‖z‖ ^ 4 ∂ν i) / v i) l (𝓝 0)) :
    Tendsto (fun i => (∫ z, ‖F (g (θ i) + z) - θ i - B z‖ ^ 2 ∂ν i) / v i)
      l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb0
    filter_upwards [hv] with i hi
    exact hb0.trans_le (div_nonneg (integral_nonneg fun z => sq_nonneg _) hi.le)
  · intro ε hε
    let δ := ε / (2 * (C + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδC : δ * C < ε / 2 := by
      dsimp [δ]
      apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      have he : ε / (2 * (C + 1)) * C * 2 = ε * C / (C + 1) := by field_simp
      rw [he]
      apply (div_lt_iff₀ (by linarith : 0 < C + 1)).mpr
      nlinarith
    obtain ⟨r, hr, he⟩ := localInverse_integrated_remainder hF hg hleft hd hδ
    let D := ((K : ℝ) + ‖B‖) ^ 2 / r ^ 2
    have htail : Tendsto (fun i => D * ((∫ z, ‖z‖ ^ 4 ∂ν i) / v i)) l (𝓝 0) := by
      simpa using ht.const_mul D
    filter_upwards [hv, hb, hθ.eventually he,
      htail.eventually (eventually_lt_nhds (half_pos hε))] with i hvi hbi hei hti
    have hmain := hei (ν i) (h2 i) (h4 i)
    have hm := mul_le_mul_of_nonneg_left hbi (show 0 ≤ r ^ 2 * δ by positivity)
    have halg : r ^ 2 * ((δ * C + D * ((∫ z, ‖z‖ ^ 4 ∂ν i) / v i)) * v i) =
        r ^ 2 * δ * (C * v i) + ((K : ℝ) + ‖B‖) ^ 2 * (∫ z, ‖z‖ ^ 4 ∂ν i) := by
      dsimp [D]
      field_simp
    have hratio : (∫ z, ‖F (g (θ i) + z) - θ i - B z‖ ^ 2 ∂ν i) / v i ≤
        δ * C + D * ((∫ z, ‖z‖ ^ 4 ∂ν i) / v i) := by
      apply (div_le_iff₀ hvi).mpr
      nlinarith [sq_pos_of_pos hr]
    exact hratio.trans_lt (by linarith)
/-- The usual O(v) second and O(v²) fourth moment bounds imply the normalized
mean-square expansion when the variance scale v tends to zero. Initial nonpositive
scales are allowed; positivity is required only eventually. -/
theorem localInverse_meanSquare_of_moment_bounds {ι : Type*} {l : Filter ι}
    {g F : E p → E p} {a : E p} {B : E p →L[ℝ] E p} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hg : ContinuousAt g a)
    (hleft : ∀ᶠ θ in 𝓝 a, F (g θ) = θ) (hd : HasStrictFDerivAt F B (g a))
    (θ : ι → E p) (ν : ι → Measure (E p)) (v : ι → ℝ)
    (hθ : Tendsto θ l (𝓝 a)) (hv : ∀ᶠ i in l, 0 < v i)
    (hv0 : Tendsto v l (𝓝 0))
    (h2 : ∀ i, Integrable (fun z : E p => ‖z‖ ^ 2) (ν i))
    (h4 : ∀ i, Integrable (fun z : E p => ‖z‖ ^ 4) (ν i))
    {C₂ C₄ : ℝ} (hC₂ : 0 ≤ C₂)
    (hb₂ : ∀ᶠ i in l, (∫ z, ‖z‖ ^ 2 ∂ν i) ≤ C₂ * v i)
    (hb₄ : ∀ᶠ i in l, (∫ z, ‖z‖ ^ 4 ∂ν i) ≤ C₄ * (v i) ^ 2) :
    Tendsto (fun i => (∫ z, ‖F (g (θ i) + z) - θ i - B z‖ ^ 2 ∂ν i) / v i)
      l (𝓝 0) := by
  apply localInverse_meanSquare_tendsto hF hg hleft hd θ ν v hθ hv h2 h4 hC₂ hb₂
  apply squeeze_zero' (g := fun i => C₄ * v i)
  · filter_upwards [hv] with i hi
    exact div_nonneg (integral_nonneg (fun z => by positivity)) hi.le
  · filter_upwards [hv, hb₄] with i hi hb
    apply (div_le_iff₀ hi).mpr
    simpa only [pow_two, mul_assoc] using hb
  · simpa using hv0.const_mul C₄
end FormalDP
end

end

section

/-! Uniform mean-square approximation with derivatives at varying centers.
Uniform deterministic control and actual second/fourth moments are separate inputs. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace FormalDP
variable {p : ℕ}

/-- Small-increment approximation and global Lipschitz control give an integrated
second/fourth-moment bound with a uniform bound on the moving derivative. -/
theorem integrated_remainder_of_uniform_bounds {m : ℕ} {F : E p → E m} {L : ℝ≥0}
    (hF : LipschitzWith L F) {y : E p} {θ : E m} (hl : F y = θ)
    (B : E p →L[ℝ] E m) {C : ℝ} (hC : 0 ≤ C) (hB : ‖B‖ ≤ C)
    {r e : ℝ} (hr : 0 < r) (he : 0 < e)
    (hsmall : ∀ z : E p, ‖z‖ < r → ‖F (y + z) - θ - B z‖ ≤ Real.sqrt e * ‖z‖)
    (ν : Measure (E p)) (h2 : Integrable (fun z : E p => ‖z‖ ^ 2) ν)
    (h4 : Integrable (fun z : E p => ‖z‖ ^ 4) ν) :
    r ^ 2 * (∫ z, ‖F (y + z) - θ - B z‖ ^ 2 ∂ν) ≤
      r ^ 2 * e * (∫ z, ‖z‖ ^ 2 ∂ν) +
        ((L : ℝ) + C) ^ 2 * (∫ z, ‖z‖ ^ 4 ∂ν) := by
  have hpoint (z : E p) : r ^ 2 * ‖F (y + z) - θ - B z‖ ^ 2 ≤
      r ^ 2 * e * ‖z‖ ^ 2 + ((L : ℝ) + C) ^ 2 * ‖z‖ ^ 4 := by
    by_cases hz : ‖z‖ < r
    · have hb := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hsmall z hz)
      rw [mul_pow, Real.sq_sqrt he.le] at hb
      have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg r)
      nlinarith [mul_nonneg (sq_nonneg ((L : ℝ) + C)) (show 0 ≤ ‖z‖ ^ 4 by positivity)]
    · have hb := (localInverse_global_remainder (g := fun _ => y) hF hl B z).trans
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl hB) (norm_nonneg z))
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
      have hrz : r ^ 2 ≤ ‖z‖ ^ 2 := (sq_le_sq₀ hr.le (norm_nonneg z)).mpr (le_of_not_gt hz)
      have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg r)
      have h2 := mul_le_mul_of_nonneg_right hrz (show 0 ≤ ((L : ℝ) + C) ^ 2 * ‖z‖ ^ 2 by positivity)
      nlinarith [show 0 ≤ r ^ 2 * e * ‖z‖ ^ 2 by positivity]
  have hi := integral_mono ((localInverse_remainder_integrable hF hl ν h2).const_mul (r ^ 2))
    ((h2.const_mul (r ^ 2 * e)).add (h4.const_mul (((L : ℝ) + C) ^ 2))) hpoint
  simp only [Pi.add_apply] at hi
  simpa only [integral_add (h2.const_mul (r ^ 2 * e)) (h4.const_mul (((L : ℝ) + C) ^ 2)),
    integral_const_mul] using hi

/-- Uniform delta method over an arbitrary center set and arbitrary noise laws.
The derivative is allowed to vary with the center; no convergence of centers to
one base point is required. -/
theorem uniform_meanSquare_of_moment_bounds {T : Type*} {m : ℕ} (A : Set T)
    {F : E p → E m} {L : ℝ≥0} (hF : LipschitzWith L F)
    (y : T → E p) (θ : T → E m) (B : T → E p →L[ℝ] E m)
    (hl : ∀ t ∈ A, F (y t) = θ t) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ t ∈ A, ‖B t‖ ≤ C)
    (hsmall : ∀ e : ℝ, 0 < e → ∃ r > 0, ∀ t ∈ A, ∀ z : E p, ‖z‖ < r →
      ‖F (y t + z) - θ t - B t z‖ ≤ e * ‖z‖)
    (ν : ℕ → T → Measure (E p)) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 0)) (hspos : ∀ᶠ n in atTop, 0 < s n)
    (h2 : ∀ n t, Integrable (fun z : E p => ‖z‖ ^ 2) (ν n t))
    (h4 : ∀ n t, Integrable (fun z : E p => ‖z‖ ^ 4) (ν n t))
    {C₂ C₄ : ℝ} (hC₂ : 0 ≤ C₂)
    (hb₂ : ∀ᶠ n in atTop, ∀ t ∈ A, (∫ z, ‖z‖ ^ 2 ∂ν n t) ≤ C₂ * s n)
    (hb₄ : ∀ᶠ n in atTop, ∀ t ∈ A, (∫ z, ‖z‖ ^ 4 ∂ν n t) ≤ C₄ * (s n) ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A,
      (∫ z, ‖F (y t + z) - θ t - B t z‖ ^ 2 ∂ν n t) / s n < ε := by
  intro ε hε
  let e := ε / (2 * (C₂ + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have heC : e * C₂ < ε / 2 := by
    dsimp [e]
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have heq : ε / (2 * (C₂ + 1)) * C₂ * 2 = ε * C₂ / (C₂ + 1) := by field_simp
    rw [heq]
    apply (div_lt_iff₀ (by linarith : 0 < C₂ + 1)).mpr
    nlinarith
  obtain ⟨r, hr, hloc⟩ := hsmall (Real.sqrt e) (Real.sqrt_pos.mpr he)
  let D := ((L : ℝ) + C) ^ 2 / r ^ 2
  have htail : Tendsto (fun n => D * (C₄ * s n)) atTop (𝓝 0) := by
    simpa using (hs.const_mul C₄).const_mul D
  filter_upwards [hspos, hb₂, hb₄, htail.eventually (eventually_lt_nhds (half_pos hε))] with n hn hn2 hn4 hnt
  intro t ht
  have hi := integrated_remainder_of_uniform_bounds hF (hl t ht) (B t) hC (hB t ht)
    hr he (hloc t ht) (ν n t) (h2 n t) (h4 n t)
  have hm2 := mul_le_mul_of_nonneg_left (hn2 t ht) (show 0 ≤ r ^ 2 * e by positivity)
  have hm4 := mul_le_mul_of_nonneg_left (hn4 t ht) (sq_nonneg ((L : ℝ) + C))
  have halg : r ^ 2 * ((e * C₂ + D * (C₄ * s n)) * s n) =
      r ^ 2 * e * (C₂ * s n) + ((L : ℝ) + C) ^ 2 * (C₄ * (s n) ^ 2) := by
    dsimp [D]
    field_simp
  have hb : (∫ z, ‖F (y t + z) - θ t - B t z‖ ^ 2 ∂ν n t) / s n ≤ e * C₂ + D * (C₄ * s n) := by
    apply (div_le_iff₀ hn).mpr
    nlinarith [sq_pos_of_pos hr]
  exact hb.trans_lt (by linarith)
end FormalDP
end

end
