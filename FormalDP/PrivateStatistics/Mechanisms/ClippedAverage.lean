import FormalDP.PrivateStatistics.Mechanisms.GaussianMeanMoments
import FormalDP.PrivateStatistics.Risk.Minimax

/-!
# Private averaging of possibly biased estimates

Each record contains enough information to give a preliminary estimator
of a bounded target. Clip once per record and release the empirical mean
plus Gaussian noise. The preliminary estimate can be unbounded, and the
argument charges the bias introduced by clipping.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace ClippedAverage

variable {p n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {ρ D R : ℝ} {a : E p}

/-- The sampling variance decreases by n. The squared bias is unchanged. -/
theorem coordinate (f : X → E p) (hf : Measurable f) (hn : 0 < n) (hρ : 0 < ρ)
    (j : Fin p) (h : MemLp (fun x => f x j) 2 μ) (b D : ℝ) :
    let m := ∫ x, f x j ∂μ
    Var[fun x => f x j; μ] / n + D^2 / (2 * (n:ℝ)^2 * ρ) + (m - b)^2 ≤
        (∫ x, (f x j - b)^2 ∂μ) + D^2 / (2 * (n:ℝ)^2 * ρ) ∧
      MeanVariance ((iidLaw μ n).bind (boundedGaussianMean f hf D n ρ).kernel)
        (fun z => z j) m (Var[fun x => f x j; μ] / n + D^2 / (2 * (n:ℝ)^2 * ρ)) := by
  refine ⟨?_,boundedGaussianMean_moments hf hn hρ j ⟨h,rfl,le_rfl⟩⟩
  have he := variance_eq_sub (show MemLp (fun x => f x j - b) 2 μ from h.sub (memLp_const b))
  rw [variance_sub_const h.aestronglyMeasurable,integral_sub
    (h.integrable (by norm_num)) (integrable_const b),integral_const,probReal_univ,one_smul] at he
  simp only [Pi.pow_apply] at he
  have hh := div_le_self (variance_nonneg (fun x => f x j) μ)
    (by exact_mod_cast hn : 1 ≤ (n:ℝ))
  dsimp
  linarith

theorem risk (f : X → E p) (hf : Measurable f) (hn : 0 < n) (hρ : 0 < ρ)
    (h : ∀ j, MemLp (fun x => f x j) 2 μ) (a : E p) (D : ℝ) :
    (∫⁻ y, ENNReal.ofReal (‖y - a‖^2)
      ∂(iidLaw μ n).bind (boundedGaussianMean f hf D n ρ).kernel) ≤
        (∫⁻ x, ENNReal.ofReal (‖f x - a‖^2) ∂μ) +
          ENNReal.ofReal (p * (D^2 / (2 * (n:ℝ)^2 * ρ))) := by
  have hm (j : Fin p) := coordinate f hf hn hρ j (h j) (a j) D
  have hi (j : Fin p) : Integrable (fun x => (f x j - a j)^2) μ :=
    ((h j).sub (memLp_const _)).integrable_sq
  have he : (fun x => ‖f x - a‖^2) = fun x => ∑ j, (f x j - a j)^2 := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hi' : Integrable (fun x => ‖f x - a‖^2) μ := by
    rw [he]
    exact integrable_finsetSum _ fun i _ => hi i
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ => sq_nonneg _)]
  refine le_trans (MeanVariance.vector_biased_risk (T := id) (fun j => (hm j).2) a)
    (le_trans (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum (fun j _ => (hm j).1))) ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    he,integral_finsetSum _ (fun j _ => hi j)]
  exact ENNReal.ofReal_add_le

def clip (R : ℝ) (z : E p) := radialClipFactor R ‖z‖ • z

theorem measurable_clip (R : ℝ) : Measurable (clip (p := p) R) := by
  unfold clip radialClipFactor
  exact (Measurable.ite (measurableSet_le measurable_norm measurable_const)
    measurable_const (measurable_const.div measurable_norm)).smul measurable_id

theorem radius (hR : 0 ≤ R) (z : E p) : ‖clip R z‖ ≤ R := by
  rw [clip,norm_smul,Real.norm_of_nonneg (radialClipFactor_nonneg hR (norm_nonneg _))]
  exact radialClipFactor_mul_le hR (norm_nonneg _)

variable (f : X → E p) (hf : Measurable f)

def release (R : ℝ) (n : ℕ) (ρ : ℝ) :=
  boundedGaussianMean (clip R ∘ f) ((measurable_clip R).comp hf) (2*R) n ρ

theorem zcdp (hR : 0 ≤ R) (n : ℕ) (hρ : 0 < ρ) :
    IsZCDP (release f hf R n ρ) ρ := by
  refine boundedGaussianMean_isZCDP _ _ (by positivity) ?_ n hρ
  exact fun x y => (norm_sub_le _ _).trans
    ((add_le_add (radius hR _) (radius hR _)).trans_eq (two_mul _).symm)

theorem error (ha : ‖a‖ ≤ R) (hn : 0 < n) (hρ : 0 < ρ) :
    (∫⁻ y, ENNReal.ofReal (‖y - a‖^2) ∂(iidLaw μ n).bind (release f hf R n ρ).kernel) ≤
      (∫⁻ x, ENNReal.ofReal (‖f x - a‖^2) ∂μ) +
        ENNReal.ofReal (2*p*R^2 / ((n:ℝ)^2 * ρ)) := by
  have hR := (norm_nonneg _).trans ha
  have hc := (measurable_clip R).comp hf
  have h (j : Fin p) : MemLp (fun x => (clip R ∘ f) x j) 2 μ :=
    MemLp.of_bound (((show Measurable (fun z : E p => z j) by fun_prop).comp hc).aestronglyMeasurable) R
      (ae_of_all _ fun x => (PiLp.norm_apply_le _ _).trans (radius hR _))
  refine le_trans (risk _ hc hn hρ h a (2*R)) (add_le_add (lintegral_mono fun x => ?_) ?_)
  · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (radialClip_norm_sub_le _ hR _ _ ha) _)
  · exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end ClippedAverage
end FormalDP
end
