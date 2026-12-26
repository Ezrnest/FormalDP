import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Identifying pointwise derivatives by measurable tests

If the integrals of a sequence on every fixed measurable set tend
to zero, any pointwise limit where it exists is almost surely zero.
A countable exhaustion by sets of eventually strict sign suffices.
The measure need not be finite or sigma-finite.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem ae_nonpos_of_setIntegral {f : ℕ → X → ℝ} (hm : ∀ n, Measurable (f n))
    (hi : ∀ n, Integrable (f n) μ)
    (ht : ∀ A, MeasurableSet A → Tendsto (fun n => ∫ x in A, f n x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ b : ℝ, Tendsto (fun n => f n x) atTop (𝓝 b) → b ≤ 0 := by
  let c (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hc (k : ℕ) : 0 < c k := by unfold c; positivity
  have hh (k N : ℕ) : ∀ᵐ x ∂μ, ¬∀ n ≥ N, c k ≤ f n x := by
    let A := {x | ∀ n ≥ N, c k ≤ f n x}
    have hA : MeasurableSet A := by
      unfold A
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun n => by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun _ => measurableSet_le measurable_const (hm n)
    have hb (n : ℕ) (hn : N ≤ n) : ∀ᵐ x ∂μ.restrict A, c k ≤ f n x :=
      (ae_restrict_iff' hA).mpr (Eventually.of_forall fun _ hx => hx n hn)
    have hci : Integrable (fun _ => c k) (μ.restrict A) :=
      (hi N).restrict.mono' aestronglyMeasurable_const (by
        simpa only [Real.norm_eq_abs, abs_of_pos (hc k)] using hb N le_rfl)
    have hz : (∫ _ in A, c k ∂μ) ≤ 0 := by
      apply ge_of_tendsto (ht A hA)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact integral_mono_ae hci (hi n).restrict (hb n hn)
    have hn : (fun _ : X => c k) =ᵐ[μ.restrict A] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => (hc k).le)
        hci).mp (le_antisymm hz (integral_nonneg (fun _ => (hc k).le)))
    filter_upwards [(ae_restrict_iff' hA).mp hn] with x hx h using (hc k).ne' (hx h)
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (hh k))] with x hx b hb
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.eventually (lt_mem_nhds hk))
  exact hx k N (fun n hn => (hN n hn).le)

/-- Almost sure uniqueness only at points where the limit exists.
Convergence of the set integrals need not imply pointwise convergence. -/
theorem ae_limit_of_setIntegral_zero {f : ℕ → X → ℝ} (hi : ∀ᶠ n in atTop, Integrable (f n) μ)
    (ht : ∀ A, MeasurableSet A → Tendsto (fun n => ∫ x in A, f n x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ b : ℝ, Tendsto (fun n => f n x) atTop (𝓝 b) → b = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hi
  have ha (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
  let g (n : ℕ) := (ha n).aestronglyMeasurable.mk (f (n + N))
  have hg (n : ℕ) : Measurable (g n) := (ha n).aestronglyMeasurable.measurable_mk
  have he (n : ℕ) : f (n + N) =ᵐ[μ] g n := (ha n).aestronglyMeasurable.ae_eq_mk
  have hgi (n : ℕ) : Integrable (g n) μ := (ha n).congr (he n)
  have hl (A) (hA : MeasurableSet A) :
      Tendsto (fun n => ∫ x in A, g n x ∂μ) atTop (𝓝 0) := by
    refine ((ht A hA).comp (tendsto_add_atTop_nat N)).congr' ?_
    exact Eventually.of_forall fun n => integral_congr_ae (ae_restrict_of_ae (he n))
  have hl' (A) (hA : MeasurableSet A) :
      Tendsto (fun n => ∫ x in A, -g n x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_neg, neg_zero] using (hl A hA).neg
  filter_upwards [ae_all_iff.mpr he, ae_nonpos_of_setIntegral hg hgi hl,
    ae_nonpos_of_setIntegral (f := fun n x => -g n x) (fun n => (hg n).neg)
      (fun n => (hgi n).neg) hl'] with x hx hp hn b hb
  have hb' : Tendsto (fun n => g n x) atTop (𝓝 b) :=
    (hb.comp (tendsto_add_atTop_nat N)).congr (fun n => hx n)
  exact le_antisymm (hp b hb') (neg_nonpos.mp (hn (-b) hb'.neg))

/-- If all event integrals differentiate against a given function,
every existing pointwise derivative agrees with that function a.e.
Only local integrability of the individual slices is used. -/
theorem ae_deriv_of_setIntegral {f : ℝ → X → ℝ} {d : X → ℝ}
    (hi : ∀ᶠ t in 𝓝 0, Integrable (f t) μ) (hd : Integrable d μ)
    (ht : ∀ A, MeasurableSet A →
      HasDerivAt (fun t => ∫ x in A, f t x ∂μ) (∫ x in A, d x ∂μ) 0) :
    ∀ᵐ x ∂μ, ∀ b, HasDerivAt (fun t => f t x) b 0 → b = d x := by
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  have h : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => (by change 1 / ((n : ℝ) + 1) ≠ 0; positivity)
  have he := h.mono_right nhdsWithin_le_nhds |>.eventually hi
  let g (n : ℕ) (x : X) := (t n)⁻¹ * (f (t n) x - f 0 x) - d x
  have hgi : ∀ᶠ n in atTop, Integrable (g n) μ :=
    he.mono fun n hn => ((hn.sub hi.self_of_nhds).const_mul _).sub hd
  have hl (A) (hA : MeasurableSet A) :
      Tendsto (fun n => ∫ x in A, g n x ∂μ) atTop (𝓝 0) := by
    have hu := ((ht A hA).tendsto_slope_zero.comp h).sub_const (∫ x in A, d x ∂μ)
    rw [sub_self] at hu
    refine hu.congr' ?_
    filter_upwards [he] with n hn
    simp only [Function.comp_def, zero_add, smul_eq_mul, g]
    rw [← integral_sub hn.restrict hi.self_of_nhds.restrict, ← integral_const_mul]
    exact (integral_sub ((hn.restrict.sub hi.self_of_nhds.restrict).const_mul _) hd.restrict).symm
  filter_upwards [ae_limit_of_setIntegral_zero hgi hl] with x hx b hb
  apply sub_eq_zero.mp
  apply hx
  simpa only [Function.comp_def, zero_add, smul_eq_mul, g] using
    (hb.tendsto_slope_zero.comp h).sub_const (d x)

end FormalDP
end
