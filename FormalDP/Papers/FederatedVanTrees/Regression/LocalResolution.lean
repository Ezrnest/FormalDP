import FormalDP.Papers.FederatedVanTrees.Regression.LocalRelease

/-!
# Optimizing the two terms in the regression rate of IV.8

The resolution is a single integer chosen before seeing any data.
The upper bound tracks both logarithms, one for the list of clipping
thresholds and one for the maximum Gaussian coordinate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace LocalRelease
open DyadicCover SubgaussianMaximum

def rate (α N S : ℝ) :=
  N^(-(2*α/(2*α+1))) + S^(-(α/(α+1)))

def levels (α N S : ℝ) :=
  min (N^(1/(2*α+1))) (S^(1/(2*α+2)))

def logFactor (N : ℝ) := 1 + Real.log N

def dimensionFactor (r : ℕ) := 2 + Real.log (2*r+1)

variable {α N S K C R σ ρ : ℝ} {m n p r : ℕ}

theorem logFactor_ge (hN : 1 ≤ N) : 1 ≤ logFactor N :=
  le_add_of_nonneg_right (Real.log_nonneg hN)

theorem dimensionFactor_ge (r : ℕ) : 2 ≤ dimensionFactor r :=
  le_add_of_nonneg_right (Real.log_nonneg (by simp))

theorem levels_ge (hα : 0 < α) (hN : 1 ≤ N) (hs : 1 ≤ S) : 1 ≤ levels α N S :=
  le_min (Real.one_le_rpow hN (by positivity)) (Real.one_le_rpow hs (by positivity))

theorem rate_pos (α : ℝ) (hN : 0 < N) (hs : 0 < S) : 0 < rate α N S := by
  unfold rate
  positivity

theorem levels_le (hα : 0 < α) (hN : 1 ≤ N) (S : ℝ) : levels α N S ≤ N := by
  refine (min_le_left _ _).trans ?_
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN
    (show 1/(2*α+1) ≤ 1 by rw [div_le_iff₀ (by positivity)]; linarith)

theorem bias_le (hα : 0 < α) (hN : 0 < N) (hs : 0 < S) (hp : levels α N S ≤ p) :
    (p:ℝ)^(-(2*α)) ≤ rate α N S := by
  refine (Real.rpow_le_rpow_of_nonpos (by unfold levels; positivity) hp
    (by linarith : -(2*α) ≤ 0)).trans ?_
  unfold levels rate
  rcases le_total (N^(1/(2*α+1))) (S^(1/(2*α+2))) with h | h
  · rw [min_eq_left h,← Real.rpow_mul hN.le,show 1/(2*α+1) * (-(2*α)) = -(2*α/(2*α+1)) by ring]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h,← Real.rpow_mul hs.le,show 1/(2*α+2) * (-(2*α)) = -(α/(α+1)) by
      field_simp]
    exact le_add_of_nonneg_left (by positivity)

theorem sample_le (hα : 0 < α) (hN : 0 < N) (hs : 0 < S) (hp : (p:ℝ) ≤ 2*levels α N S) :
    (p:ℝ) / N ≤ 2 * rate α N S := by
  have hh := hp.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have he : N^(1/(2*α+1)) / N = N^(-(2*α/(2*α+1))) := by
    rw [← Real.rpow_sub_one hN.ne']
    congr 1
    field_simp
    ring
  refine (div_le_div_of_nonneg_right hh hN.le).trans ?_
  rw [mul_div_assoc,he]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)

theorem privacy_le (hα : 0 < α) (hN : 0 < N) (hs : 0 < S) (hp : (p:ℝ) ≤ 2*levels α N S) :
    (p:ℝ)^2 / S ≤ 4 * rate α N S := by
  have hh := hp.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have he : (S^(1/(2*α+2)))^2 / S = S^(-(α/(α+1))) := by
    rw [← Real.rpow_mul_natCast hs.le,← Real.rpow_sub_one hs.ne']
    congr 1
    push_cast
    field_simp
    ring
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) hs.le).trans ?_
  rw [mul_pow,mul_div_assoc,he,show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)

theorem depth_upper (hp : 0 < p) (hu : (p:ℝ) ≤ N) :
    (depth p : ℝ) ≤ 2 * logFactor N :=
  (depth_log hp).trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (Real.log_le_log (by positivity) hu) _) (by norm_num))

theorem factor_upper (hp : 0 < p) (hu : (p:ℝ) ≤ N) (r : ℕ) :
    factor (p*(depth p*r)) ≤ dimensionFactor r * logFactor N := by
  have hN : 1 ≤ N := (show (1:ℝ) ≤ p by exact_mod_cast hp).trans hu
  have hn := zero_lt_one.trans_le hN
  have hk : (depth p : ℝ) ≤ 2*N :=
    (show (depth p : ℝ) ≤ 2*p by exact_mod_cast depth_le hp).trans (by gcongr)
  have he : ((p*(depth p*r) : ℕ):ℝ)+1 ≤ (2*r+1)*N^2 := by
    push_cast
    have hh : (p:ℝ)*(depth p*r) ≤ N*(2*N*r) := by gcongr
    nlinarith
  unfold factor dimensionFactor logFactor
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
  push_cast at hl ⊢
  nlinarith [Real.log_nonneg hN,Real.log_nonneg (show (1:ℝ) ≤ 2*r+1 by simp)]

def noiseFactor (r : ℕ) (K C R σ : ℝ) :=
  240*r*(LocalFeatures.radius K C R σ)^2*K^2

def constant (r : ℕ) (K C R σ : ℝ) :=
  (192*C+1)*R^2 + 192*C*(4*K^2*(R^2+σ^2) + 8*dimensionFactor r*noiseFactor r K C R σ)

theorem noiseFactor_nonneg (r : ℕ) (K C R σ : ℝ) : 0 ≤ noiseFactor r K C R σ := by
  unfold noiseFactor
  positivity

theorem constant_ge (hC : 0 ≤ C) (r : ℕ) (K R σ : ℝ) : R^2 ≤ constant r K C R σ := by
  have hh : 0 ≤ dimensionFactor r := (by norm_num : (0:ℝ) ≤ 2).trans (dimensionFactor_ge r)
  have := noiseFactor_nonneg r K C R σ
  unfold constant
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)

theorem bound_eq (hm : 0 < m) (hn : 0 < n) (hρ : 0 < ρ)
    (p r : ℕ) (K C R σ B : ℝ) :
    let N := (m:ℝ)*n
    let S := ρ*m*(n:ℝ)^2
    bound p r m n K C R σ B ρ B =
      (192*C+1)*B + 192*C*((depth p*(p/N)) * (K^2*(R^2+σ^2)) +
        (depth p * factor (p*(depth p*r)) * ((p:ℝ)^2/S)) * noiseFactor r K C R σ) := by
  intro N S
  unfold bound SplitAverage.cost multiplier noiseFactor N S
  rw [mul_pow (2:ℝ),Real.sq_sqrt (size_nonneg _ _ _)]
  unfold size
  field_simp
  ring

theorem bound_le (hα : 0 < α) (hC : 0 ≤ C) (hm : 0 < m) (hn : 0 < n) (hρ : 0 < ρ)
    (hs : 1 ≤ ρ*m*(n:ℝ)^2) (r : ℕ) (K R σ : ℝ) :
    let N := (m:ℝ)*n
    let S := ρ*m*(n:ℝ)^2
    let p := ⌈levels α N S⌉₊
    let B := R^2 * (p:ℝ)^(-(2*α))
    bound p r m n K C R σ B ρ B ≤ constant r K C R σ * (logFactor N)^2 * rate α N S := by
  intro N S p B
  have hN : 1 ≤ N := by unfold N; exact_mod_cast Nat.mul_pos hm hn
  have hN' := zero_lt_one.trans_le hN
  have hS : 0 < S := by unfold S; positivity
  have ht := levels_ge hα hN hs
  have hp : 0 < p := Nat.ceil_pos.mpr (zero_lt_one.trans_le ht)
  have hu : (p:ℝ) ≤ N := by
    have hh : p ≤ m*n := Nat.ceil_le.mpr (by push_cast; exact levels_le hα hN S)
    unfold N
    exact_mod_cast hh
  have hl : (p:ℝ) ≤ 2 * levels α N S := by
    have hi : (p:ℝ) < levels α N S + 1 := Nat.ceil_lt_add_one (zero_le_one.trans ht)
    linarith
  have hr := rate_pos α hN' hS
  have hd := logFactor_ge hN
  have hd' := zero_lt_one.trans_le hd
  have hc : 0 ≤ dimensionFactor r := (by norm_num : (0:ℝ) ≤ 2).trans (dimensionFactor_ge r)
  have hk : 0 ≤ factor (p*(depth p*r)) := zero_le_one.trans (one_le_factor _)
  have hz := noiseFactor_nonneg r K C R σ
  have hb : B ≤ R^2 * ((logFactor N)^2 * rate α N S) := by
    refine mul_le_mul_of_nonneg_left ((bias_le hα hN' hS (Nat.le_ceil _)).trans ?_) (sq_nonneg _)
    exact le_mul_of_one_le_left hr.le (one_le_pow₀ hd)
  have hx : depth p * (p/N) ≤ 4*((logFactor N)^2*rate α N S) := by
    refine (mul_le_mul (depth_upper hp hu) (sample_le hα hN' hS hl)
      (by positivity) (by positivity)).trans ?_
    have ht' : logFactor N ≤ (logFactor N)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ht' hr.le]
  have hy : depth p * factor (p*(depth p*r)) * ((p:ℝ)^2/S) ≤
      8*dimensionFactor r * ((logFactor N)^2*rate α N S) := by
    refine (mul_le_mul (mul_le_mul (depth_upper hp hu) (factor_upper hp hu r) hk (by positivity))
      (privacy_le hα hN' hS hl) (by positivity) (by positivity)).trans_eq ?_
    ring
  rw [bound_eq hm hn hρ]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 192*C+1))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hx
      (by positivity : 0 ≤ K^2*(R^2+σ^2))) (mul_le_mul_of_nonneg_right hy hz))
      (by positivity : 0 ≤ 192*C))).trans_eq ?_
  unfold constant N S
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A common choice of local dimension and frame constants for all
positive resolutions. The coefficients may depend on the signal. -/
def Approximation (U : Set (RegressionFunction μ)) (α R K C : ℝ) (r : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ V : LocalFeatures μ p r K C, ∀ f ∈ U,
    V.Approximates f (R^2 * (p:ℝ)^(-(2*α)))

variable (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] [MeasurableSpace (Lp ℝ 2 μ)]
    [BorelSpace (Lp ℝ 2 μ)] [SecondCountableTopology (Lp ℝ 2 μ)]

/-- Noninteractive, with the exact radius cap and no lower bound on
the positive privacy budget. The constant is independent of m,n,ρ. -/
theorem rate_achieves (hα : 0 < α) (hR : 0 < R) (hσ : 0 < σ)
    (U : Set (RegressionFunction μ)) (hu : ∀ f ∈ U, ‖f.toLp‖^2 ≤ R^2)
    (ha : Approximation U α R K C r) (hn : 0 < n) (hρ : 0 < ρ) :
    let m := Fintype.card ι
    let N := (m:ℝ)*n
    let S := ρ*m*(n:ℝ)^2
    let p := ⌈levels α N S⌉₊
    OneRound.Achieves (X := fun _ : ι => X × E 1) (E (p*(depth p*r)))
      (fun _ => n) (fun _ => ρ) U (fun f _ => iidLaw (FeatureRegression.law μ σ f.eval) n)
      RegressionFunction.toLp
      (min (ENNReal.ofReal (R^2))
        (ENNReal.ofReal (constant r K C R σ * (logFactor N)^2 * rate α N S))) := by
  intro m N S p
  have hm : 0 < m := Fintype.card_pos
  have hN : 1 ≤ N := by unfold N; exact_mod_cast Nat.mul_pos hm hn
  have hn' := zero_lt_one.trans_le hN
  have hs : 0 < S := by unfold S; positivity
  have hp : 0 < p := Nat.ceil_pos.mpr (by unfold levels; positivity)
  obtain ⟨V,hV⟩ := ha p hp
  haveI prob (f : RegressionFunction μ) : IsProbabilityMeasure (FeatureRegression.law μ σ f.eval) :=
    (Measure.isProbabilityMeasure_map_iff (FeatureRegression.observe_measurable f.measurable).aemeasurable).mpr inferInstance
  have hz : OneRound.Achieves (X := fun _ : ι => X × E 1) (E (p*(depth p*r)))
      (fun _ => n) (fun _ => ρ) U (fun f _ => iidLaw (FeatureRegression.law μ σ f.eval) n)
      RegressionFunction.toLp (ENNReal.ofReal (R^2)) :=
    OneRound.achieves_zero (fun _ => hρ.le) hu
  refine hz.min ?_
  rcases le_total 1 S with hh | hh
  · have hb : R^2 * (p:ℝ)^(-(2*α)) ≤ R^2 := mul_le_of_le_one_right (sq_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by linarith))
    have ht : 0 < R^2 * (p:ℝ)^(-(2*α)) := by positivity
    exact (achieves V ι hp hσ hb ht.le U hu hV hn hρ ht).mono
      (ENNReal.ofReal_le_ofReal (bound_le hα V.C_pos.le hm hn hρ hh r K R σ))
  · have ht : 1 ≤ rate α N S :=
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hh
        (neg_nonpos.mpr (by positivity : 0 ≤ α/(α+1)))).trans (le_add_of_nonneg_left (by positivity))
    have hc := constant_ge V.C_pos.le r K R σ
    have hc' := (sq_nonneg R).trans hc
    exact hz.mono (ENNReal.ofReal_le_ofReal (hc.trans
      ((le_mul_of_one_le_right hc' (one_le_pow₀ (logFactor_ge hN))).trans
        (le_mul_of_one_le_right (by positivity) ht))))

end LocalRelease
end FormalDP
end
