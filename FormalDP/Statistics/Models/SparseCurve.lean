import FormalDP.Analysis.EqualEnergy
import FormalDP.Statistics.Models.RandomCurve

/-!
# Curves supported on one randomly selected cell

Choose a cell of a partition with equal L² energy, uniformly among
the cells. Amplify the signal on that cell and set it to zero elsewhere.
The mean is the given function at every point. Every sample path has
exactly the same L² distance from it.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace SparseCurve

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}

def uniform (m : ℕ) : Measure (Fin m) := (m : ℝ≥0∞)⁻¹ • Measure.count

instance [NeZero m] : IsProbabilityMeasure (uniform m) := by
  have hm := NeZero.ne m
  constructor
  rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.count_apply_finite _ (Set.finite_univ)]
  simpa using ENNReal.inv_mul_cancel (by positivity : (m:ℝ≥0∞) ≠ 0) (by simp)

theorem mass (i : Fin m) : uniform m {i} = (m:ℝ≥0∞)⁻¹ := by
  simp [uniform,Measure.smul_apply]

variable (f : RegressionFunction μ) {c : X → Fin m} (hc : Measurable c)

def path (hc : Measurable c) (i : Fin m) : RegressionFunction μ where
  eval x := if c x = i then m * f.eval x else 0
  measurable := Measurable.ite (measurableSet_eq_fun hc (measurable_const (a := i)))
    (measurable_const.mul f.measurable) measurable_const
  memLp := by
    have h := (f.memLp.const_mul (m:ℝ)).indicator (measurableSet_eq_fun hc (measurable_const (a := i))).nullMeasurableSet
    convert! h using 1
    funext x
    by_cases hx : c x = i <;> simp [hx]

variable [NeZero m]

def law (hc : Measurable c) : RandomCurve μ where
  Ω := Fin m
  law := uniform m
  path := path f hc
  joint := Measurable.ite (measurableSet_eq_fun (hc.comp measurable_snd) measurable_fst)
    (measurable_const.mul (f.measurable.comp measurable_snd)) measurable_const
  mean := f
  integrable x := by
    have hh := (integrable_const (μ := uniform m) (m * f.eval x)).indicator
      (measurableSet_singleton (c x))
    convert! hh using 1
    funext i
    by_cases hi : c x = i
    · simp [path,hi]
    · simp [path,hi,Ne.symm hi]
  mean_eq x := by
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have he : (fun i => (path f hc i).eval x) =
        ({c x} : Set (Fin m)).indicator (fun _ => (m:ℝ)*f.eval x) := by
      ext i
      simp [path,Set.indicator,eq_comm]
    rw [he,integral_indicator (measurableSet_singleton _),setIntegral_const,
      Measure.real,mass,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
    field_simp

theorem error (he : ∀ i, (∫ x, if c x = i then (f.eval x)^2 else 0 ∂μ) =
      (∫ x, (f.eval x)^2 ∂μ) / m) (i : Fin m) :
    ‖(path f hc i).toLp - f.toLp‖^2 = ((m:ℝ)-1) * ‖f.toLp‖^2 := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have ht : Integrable (fun x => if c x = i then (f.eval x)^2 else 0) μ := by
    have h := f.memLp.integrable_sq.indicator (measurableSet_eq_fun hc (measurable_const (a := i)))
    convert! h using 1
    funext x
    by_cases hx : c x = i <;> simp [hx]
  have he' : ‖f.toLp‖^2 = ∫ x, (f.eval x)^2 ∂μ := by
    rw [real_l2_norm_sq]
    exact integral_congr_ae (f.memLp.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h)
  rw [he',real_l2_norm_sq]
  calc
    _ = ∫ x, (f.eval x)^2 + ((m:ℝ)^2 - 2*m) *
        (if c x = i then (f.eval x)^2 else 0) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (path f hc i).toLp f.toLp,
        (path f hc i).memLp.coeFn_toLp,f.memLp.coeFn_toLp] with x hs hp hf
      rw [hs,Pi.sub_apply]
      change ((path f hc i).memLp.toLp _ x - f.memLp.toLp _ x)^2 = _
      rw [hp,hf]
      by_cases h : c x = i <;> simp [path,h]
      ring
    _ = _ := by
      rw [integral_add f.memLp.integrable_sq (ht.const_mul _),integral_const_mul,he]
      field_simp
      ring

/-- The path constraint holds for every label, with equality of the
squared fluctuation and (m-1) times the squared norm of the mean. -/
theorem exists_admissible {S : Set (RegressionFunction μ)} (hf : f ∈ S)
    {w : X → ℝ} (hw : Measurable w) (h0 : ∀ t, ∀ᵐ x ∂μ, w x ≠ t)
    (hu : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) {B : ℝ} (hB : 0 ≤ B)
    (hs : ((m:ℝ)-1) * ‖f.toLp‖^2 ≤ B^2) :
    ∃ (c : X → Fin m) (hc : Measurable c),
      law f hc ∈ RandomCurve.admissible S B ∧
        ∀ i, ‖(path f hc i).toLp - f.toLp‖^2 = ((m:ℝ)-1) * ‖f.toLp‖^2 := by
  obtain ⟨c,hc,he⟩ := EqualEnergy.partition hw h0 hu f.memLp.integrable_sq
    (fun x => sq_nonneg _) (Nat.pos_of_ne_zero (NeZero.ne m))
  exact ⟨c,hc,⟨hf,ae_of_all _ fun i => (sq_le_sq₀ (norm_nonneg _) hB).mp
    ((error f hc he i).trans_le hs)⟩,error f hc he⟩

end SparseCurve
end FormalDP
end
