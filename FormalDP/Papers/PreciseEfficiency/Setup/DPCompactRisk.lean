import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits
import FormalDP.PrivateStatistics.Risk.ApproximateDP

/-!
# Compact relative risks under the original DP budgets

The parameter-dependent normalization belongs to the common risk interface,
independently of the lower bound and the attaining construction.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP
variable {X Θ : Type*} [MeasurableSpace X] {d n : ℕ}

def dpCompactRelativeMaxRisk (P : Θ → Measure X) (ψ : Θ → E d)
    (K : Set Θ) (C : Θ → ℝ) (W : E d →L[ℝ] E d)
    (n : ℕ) (ε δ : ℝ) (Q : EstimatorKernel X n d) : ℝ≥0∞ :=
  ⨆ θ : K, ENNReal.ofReal ((dpSigmaSq n ε δ * C θ.val)⁻¹) *
    iidQuadraticRisk P ψ Q W θ.val

def dpCompactRelativeMinimaxRisk (P : Θ → Measure X) (ψ : Θ → E d)
    (K : Set Θ) (C : Θ → ℝ) (W : E d →L[ℝ] E d)
    (n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ Q : {Q : EstimatorKernel X n d // IsApproxDP Q ε δ},
    dpCompactRelativeMaxRisk P ψ K C W n ε δ Q.val

/-- Uniform pointwise physical bounds imply the manuscript's maximal
relative-risk bound, preserving the supremum inside each sample size. -/
theorem dpCompactRelativeMaxRisk_le_of_pointwise
    (P : Θ → Measure X) (ψ : Θ → E d) (K : Set Θ) (C : Θ → ℝ)
    (W : E d →L[ℝ] E d) (Q : EstimatorKernel X n d) {ε δ D : ℝ}
    (hs : 0 < dpSigmaSq n ε δ) (hC : ∀ θ ∈ K, 0 < C θ)
    (hbound : ∀ θ ∈ K, iidQuadraticRisk P ψ Q W θ ≤
      ENNReal.ofReal (dpSigmaSq n ε δ * C θ * D)) :
    dpCompactRelativeMaxRisk P ψ K C W n ε δ Q ≤ ENNReal.ofReal D := by
  apply iSup_le
  intro θ
  have hc : 0 < dpSigmaSq n ε δ * C θ.val := mul_pos hs (hC θ.val θ.property)
  apply (mul_le_mul' le_rfl (hbound θ.val θ.property)).trans_eq
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  congr 1
  field_simp [(hC θ.val θ.property).ne']

/-- A common physical-risk bound controls full-sample normalized maximum
risk without assuming finiteness of the risks at other sample sizes. -/
theorem dpCompact_scaled_maxRisk_le_of_pointwise
    (P : Θ → Measure X) (ψ : Θ → E d) (K : Set Θ)
    (W : E d →L[ℝ] E d) (Q : EstimatorKernel X n d) {ε δ D : ℝ}
    (hs : 0 < dpSigmaSq n ε δ)
    (hbound : ∀ θ ∈ K, iidQuadraticRisk P ψ Q W θ ≤
      ENNReal.ofReal (dpSigmaSq n ε δ * D)) :
    ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹) * worstCaseQuadraticRisk P ψ Q W K ≤
      ENNReal.ofReal D := by
  rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
  apply iSup_le
  intro θ
  apply (mul_le_mul' le_rfl (hbound θ.val θ.property)).trans_eq
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  congr 1
  field_simp

/-- Local absolute risk is bounded by compact relative risk whenever the
normalizing constant is bounded above on the local set. -/
theorem scaled_localRisk_le_dpCompactRelativeMaxRisk
    (P : Θ → Measure X) (ψ : Θ → E d) {S K : Set Θ} (hSK : S ⊆ K)
    (C : Θ → ℝ) (W : E d →L[ℝ] E d) (Q : EstimatorKernel X n d)
    {ε δ D : ℝ} (hs : 0 < dpSigmaSq n ε δ) (hD : 0 < D)
    (hC : ∀ θ ∈ S, 0 < C θ ∧ C θ ≤ D) :
    ENNReal.ofReal ((dpSigmaSq n ε δ * D)⁻¹) *
      worstCaseQuadraticRisk P ψ Q W S ≤
    dpCompactRelativeMaxRisk P ψ K C W n ε δ Q := by
  rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
  apply iSup_le
  intro θ
  have hc := hC θ.val θ.property
  apply le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    ((inv_le_inv₀ (mul_pos hs hD) (mul_pos hs hc.1)).mpr
      (mul_le_mul_of_nonneg_left hc.2 hs.le))) _)
  exact le_iSup_of_le (⟨θ.val, hSK θ.property⟩ : K) le_rfl

/-- The same comparison optimizes over all globally private kernels and
retains extended, possibly infinite, risks. -/
theorem scaled_localMinimax_le_dpCompactRelativeMinimax
    (P : Θ → Measure X) (ψ : Θ → E d) {S K : Set Θ} (hSK : S ⊆ K)
    (C : Θ → ℝ) (W : E d →L[ℝ] E d)
    {ε δ D : ℝ} (hs : 0 < dpSigmaSq n ε δ) (hD : 0 < D)
    (hC : ∀ θ ∈ S, 0 < C θ ∧ C θ ≤ D) :
    ENNReal.ofReal ((dpSigmaSq n ε δ * D)⁻¹) *
      approxDPMinimaxRisk P ψ n ε δ W S ≤
    dpCompactRelativeMinimaxRisk P ψ K C W n ε δ := by
  apply le_iInf
  intro Q
  exact (mul_le_mul_right (approxDPMinimaxRisk_le P ψ Q.val Q.property W S) _).trans
    (scaled_localRisk_le_dpCompactRelativeMaxRisk P ψ hSK C W Q.val hs hD hC)

/-- Compact relative risk is unchanged by representing parameters inside
an open model domain containing the compact risk set. -/
theorem dpCompactRelativeMaxRisk_subtype
    (P : Θ → Measure X) (ψ : Θ → E d) (C : Θ → ℝ)
    (W : E d →L[ℝ] E d) (Q : EstimatorKernel X n d) {U K : Set Θ} (hK : K ⊆ U) (ε δ : ℝ) :
    dpCompactRelativeMaxRisk (fun t : U => P t.val) (fun t : U => ψ t.val)
      {t : U | t.val ∈ K} (fun t : U => C t.val) W n ε δ Q =
      dpCompactRelativeMaxRisk P ψ K C W n ε δ Q := by
  apply le_antisymm
  · apply iSup_le
    intro t
    exact le_iSup_of_le (⟨t.val.val, t.property⟩ : K) le_rfl
  · apply iSup_le
    intro t
    exact le_iSup_of_le (⟨⟨t.val, hK t.property⟩, t.property⟩ : {t : U | t.val ∈ K}) le_rfl

/-- The same representation identity holds after optimizing over all
globally private kernels, including kernels with infinite risk. -/
theorem dpCompactRelativeMinimaxRisk_subtype
    (P : Θ → Measure X) (ψ : Θ → E d) (C : Θ → ℝ)
    (n : ℕ) (ε δ : ℝ) (W : E d →L[ℝ] E d) {U K : Set Θ} (hK : K ⊆ U) :
    dpCompactRelativeMinimaxRisk (fun t : U => P t.val) (fun t : U => ψ t.val)
      {t : U | t.val ∈ K} (fun t : U => C t.val) W n ε δ =
      dpCompactRelativeMinimaxRisk P ψ K C W n ε δ := by
  unfold dpCompactRelativeMinimaxRisk
  apply iInf_congr
  intro Q
  exact dpCompactRelativeMaxRisk_subtype P ψ C W Q.val hK ε δ

/-- Quantitative normalization of the localization tail. The chart output
radius grows only linearly in `R`, so fourth pilot risk of order `σ⁴` leaves
an error of order `R⁻²` after division by the main variance. -/
theorem dpCompact_twoStage_tail_le {σ B R A : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hR : 1 ≤ R) (hA : 0 ≤ A) (D c β : ℝ) :
    (2 * D ^ 2 / (σ * R / B) ^ 2 +
      (2 * (σ * β) ^ 2 * (c * (1 + R)) ^ 2) / (σ * R / B) ^ 4) * (A * σ ^ 4) ≤
      σ ^ 2 * (A * (2 * D ^ 2 * B ^ 2 + 8 * β ^ 2 * c ^ 2 * B ^ 4) / R ^ 2) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hr : (1 + R) ^ 2 ≤ 4 * R ^ 2 := by nlinarith
  have hh : 2 * β ^ 2 * c ^ 2 * B ^ 4 * (1 + R) ^ 2 ≤
      8 * β ^ 2 * c ^ 2 * B ^ 4 * R ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ 2 * β ^ 2 * c ^ 2 * B ^ 4)]
  have hi : (2 * D ^ 2 * B ^ 2 * R ^ 2 + 2 * β ^ 2 * c ^ 2 * B ^ 4 * (1 + R) ^ 2) / R ^ 4 ≤
      (2 * D ^ 2 * B ^ 2 + 8 * β ^ 2 * c ^ 2 * B ^ 4) / R ^ 2 := by
    apply (div_le_iff₀ (pow_pos hR0 4)).mpr
    have hid : ((2 * D ^ 2 * B ^ 2 + 8 * β ^ 2 * c ^ 2 * B ^ 4) / R ^ 2) * R ^ 4 =
        (2 * D ^ 2 * B ^ 2 + 8 * β ^ 2 * c ^ 2 * B ^ 4) * R ^ 2 := by field_simp
    rw [hid]
    nlinarith
  calc
    _ = σ ^ 2 * A * ((2 * D ^ 2 * B ^ 2 * R ^ 2 +
        2 * β ^ 2 * c ^ 2 * B ^ 4 * (1 + R) ^ 2) / R ^ 4) := by
      field_simp
    _ ≤ σ ^ 2 * A * ((2 * D ^ 2 * B ^ 2 + 8 * β ^ 2 * c ^ 2 * B ^ 4) / R ^ 2) :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg (sq_nonneg _) hA)
    _ = _ := by ring

variable {p m : ℕ}

/-- One actual compact pilot program, indexed by the original budget index
and its block size separately. Its fourth-moment constant is fixed before
all sample-size schedules, including the schedule selected by the main
release. This interface carries actual risks, not an external rate premise. -/
structure DPCompactPilotFamily (P : E p → Measure X) (K : Set (E p)) (ε δ : ℕ → ℝ) where
  pilot : (n u : ℕ) → Mechanism X K u
  isPrivate : ∀ n u, IsApproxDP (pilot n u) (ε n) (δ n)
  momentConstant : ℝ
  momentConstant_nonneg : 0 ≤ momentConstant
  fourthMoment : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
    Tendsto (fun n => dpTau (u n) (ε n) (δ n)) atTop atTop →
    ∀ᶠ n in atTop,
      (⨆ θ : K, mechanismRisk (pilot n (u n)) (iidLaw (P θ.val) (u n))
        (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) ≤
      ENNReal.ofReal (momentConstant * ((u n : ℝ)⁻¹ ^ 2 +
        ((u n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4))

/-- Transfer the family's actual uniform fourth risk to any nonnegative
normalizer whose explicit fourth-moment envelope vanishes. -/
theorem DPCompactPilotFamily.normalizedFourthMoment_tendsto
    {P : E p → Measure X} {K : Set (E p)} {ε δ : ℕ → ℝ}
    (F : DPCompactPilotFamily P K ε δ)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (ht : Tendsto (fun n => dpTau (u n) (ε n) (δ n)) atTop atTop)
    (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n)
    (henv : Tendsto (fun n => F.momentConstant *
      ((u n : ℝ)⁻¹ ^ 2 + ((u n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4) / v n)
      atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal ((v n)⁻¹) *
      (⨆ θ : K, mechanismRisk (F.pilot n (u n)) (iidLaw (P θ.val) (u n))
        (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4)))) atTop (𝓝 0) := by
  have he : Tendsto (fun n => ENNReal.ofReal (F.momentConstant *
      ((u n : ℝ)⁻¹ ^ 2 + ((u n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4) / v n))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp henv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [F.fourthMoment u hu ht] with n hn
  apply (mul_le_mul' le_rfl hn).trans_eq
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hv n))]
  congr 1
  simp only [div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 1600000 in
/-- A common slow diagonal turns actual fixed-split compact risk bounds into
one original-budget, full-sample sequence. The tail constant may depend on
the split and is chosen before the radius; it need not be uniformly bounded.
This shared assembly is used by both compact efficiency constructions. -/
theorem exists_dpCompact_uniform_upper_of_fixedSplit
    (P : E p → Measure X) (ψ : E p → E m)
    {K : Set (E p)} (hK : IsCompact K)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (W : E m →L[ℝ] E m)
    (hrows : ∀ a : ℝ, 0 < a → a < 1 →
    ∃ H ≥ 0, ∀ R ≥ 1, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism X (E m) n,
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (P θ.val) n)
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (dpMainBlock a n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2) + H / R ^ 2))) :
    ∃ Est : (n : ℕ) → Mechanism X (E m) n,
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
        mechanismRisk (Est n) (iidLaw (P θ.val) n)
            (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + e)) := by
  classical
  have hlam : 0 ≤ lam := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  let a := fun j : ℕ => 1 - 1 / ((j : ℝ) + 2)
  let v := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have ha (j : ℕ) : 0 < a j := by
    have hd : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hi : 1 / ((j : ℝ) + 2) < 1 := (div_lt_one hd).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    dsimp [a]; linarith
  have ha1 (j : ℕ) : a j < 1 := by
    have hi : 0 < 1 / ((j : ℝ) + 2) := by positivity
    dsimp [a]; linarith
  have hv (j : ℕ) : 0 < v j := by dsimp [v]; positivity
  have hat : Tendsto a atTop (𝓝 1) := by
    have hj : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [a, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp hj)
  have hvt : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (j : ℕ) := hrows (a j) (ha j) (ha1 j)
  choose H hH hrow using hex
  let R := fun j => 1 + (H j + 1) / v j
  have hR (j : ℕ) : 1 ≤ R j := by
    dsimp [R]
    have hi : 0 ≤ (H j + 1) / v j := div_nonneg (by linarith [hH j]) (hv j).le
    linarith
  have htail (j : ℕ) : H j / R j ^ 2 ≤ v j := by
    have hR0 : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
    apply (div_le_iff₀ (pow_pos hR0 2)).mpr
    have hid : v j * R j = v j + H j + 1 := by dsimp [R]; field_simp [(hv j).ne']; ring
    have hprod := mul_le_mul_of_nonneg_left (hR j) (mul_nonneg (hv j).le hR0.le)
    nlinarith [hv j]
  choose Est hprivate hrisk using fun j => hrow j (R j) (hR j) (v j) (hv j)
  let r := fun j => (1 + a j * lam) / (a j ^ 2 * (1 + lam))
  let β := fun j => dpBlockOutputScale (a j) lam
  have hr0 (j : ℕ) : 0 ≤ r j := by dsimp [r]; positivity [ha j]
  have hrt : Tendsto r atTop (𝓝 1) := by
    have hi := ((tendsto_const_nhds (x := (1 : ℝ))).add (hat.mul_const lam)).div
      ((hat.pow 2).mul_const (1 + lam)) (by positivity : (1 : ℝ) ^ 2 * (1 + lam) ≠ 0)
    simp only [one_mul, one_pow, div_self (by positivity : 1 + lam ≠ 0)] at hi
    apply hi.congr
    intro j
    change (1 + a j * lam) / (a j ^ 2 * (1 + lam)) = r j
    rfl
  have hβt : Tendsto (fun j => β j ^ 2) atTop (𝓝 1) :=
    (dpBlockOutputScale_sq_tendsto hlam).comp hat
  let α := fun j => (r j + v j) * (1 + v j) * β j ^ 2
  let z := fun j => (r j + v j) * ((1 + v j) * β j ^ 2 * (3 * v j) + (2 * v j + v j ^ 2))
  have hαt : Tendsto α atTop (𝓝 1) := by
    simpa only [add_zero, mul_one] using
      ((hrt.add hvt).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hvt)).mul hβt
  have hzt : Tendsto z atTop (𝓝 0) := by
    have hi := (hrt.add hvt).mul
      (((((tendsto_const_nhds (x := (1 : ℝ))).add hvt).mul hβt).mul (hvt.const_mul 3)).add
        ((hvt.const_mul 2).add (hvt.pow 2)))
    simpa only [add_zero, mul_zero, zero_add, zero_pow (by decide : 2 ≠ 0)] using hi
  obtain ⟨B₀, hbound⟩ := hK.exists_bound_of_continuousOn hC
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hCB (θ : K) : C θ.val ≤ B := by
    have hi : |C θ.val| ≤ B₀ := by simpa only [Real.norm_eq_abs] using hbound θ.val θ.property
    exact (le_abs_self _).trans (hi.trans (le_max_left _ _))
  let err := fun j => |α j - 1| * B + z j
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul, zero_add] using
      (((hαt.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).mul_const B).add hzt
  have hstage (j : ℕ) : ∀ᶠ n in atTop, ∀ θ : K,
      mechanismRisk (Est j n) (iidLaw (P θ.val) n)
        (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + err j)) := by
    have hratio := dpBlock_varianceRatio_tendsto (dpMainBlock (a j)) (ha j)
      (dpMainBlock_fraction_tendsto (ha j).le (ha1 j).le) ε δ hε hδ hτ hlambda
    have hrl : r j < r j + v j := lt_add_of_pos_right _ (hv j)
    filter_upwards [hrisk j (v j) (hv j), hratio.eventually (eventually_lt_nhds hrl),
      eventually_gt_atTop (0 : ℕ)] with n hn hratioN hnpos
    intro θ
    have hσ : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
      unfold dpSigmaSq; positivity
    have hscale : dpSigmaSq (dpMainBlock (a j) n) (ε n) (δ n) ≤
        dpSigmaSq n (ε n) (δ n) * (r j + v j) := by
      simpa only [mul_comm] using (div_le_iff₀ hσ).mp hratioN.le
    have ht0 : 0 ≤ (1 + v j) * (β j ^ 2 * (C θ.val + v j + 2 * v j)) +
        (v j + v j ^ 2) + H j / R j ^ 2 := by positivity [hv j, hC0 θ.val θ.property, hH j]
    have hupper : (1 + v j) * (β j ^ 2 * (C θ.val + v j + 2 * v j)) +
        (v j + v j ^ 2) + H j / R j ^ 2 ≤
          (1 + v j) * β j ^ 2 * (C θ.val + 3 * v j) + (2 * v j + v j ^ 2) := by
      nlinarith [htail j]
    have hboundN : dpSigmaSq (dpMainBlock (a j) n) (ε n) (δ n) *
        ((1 + v j) * (β j ^ 2 * (C θ.val + v j + 2 * v j)) +
          (v j + v j ^ 2) + H j / R j ^ 2) ≤
        dpSigmaSq n (ε n) (δ n) * (α j * C θ.val + z j) := by
      calc
        _ ≤ (dpSigmaSq n (ε n) (δ n) * (r j + v j)) *
            ((1 + v j) * β j ^ 2 * (C θ.val + 3 * v j) + (2 * v j + v j ^ 2)) :=
          mul_le_mul hscale hupper ht0 (mul_nonneg hσ.le (add_nonneg (hr0 j) (hv j).le))
        _ = _ := by dsimp [α, z]; ring
    have herror : α j * C θ.val + z j ≤ C θ.val + err j := by
      have hi := mul_le_mul_of_nonneg_right (le_abs_self (α j - 1)) (hC0 θ.val θ.property)
      have hb := mul_le_mul_of_nonneg_left (hCB θ) (abs_nonneg (α j - 1))
      dsimp [err]
      nlinarith
    exact (hn θ).trans (ENNReal.ofReal_le_ofReal (hboundN.trans
      (mul_le_mul_of_nonneg_left herror hσ.le)))
  obtain ⟨k, hk, hdiag⟩ := exists_eventual_diagonal
    (fun j n => ∀ θ : K, mechanismRisk (Est j n) (iidLaw (P θ.val) n)
      (quadraticLoss W (ψ θ.val)) ≤
        ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + err j))) hstage
  refine ⟨fun n => Est (k n) n, fun n => hprivate (k n) n, ?_⟩
  intro e he
  filter_upwards [hdiag, (herr.comp hk).eventually (eventually_lt_nhds he)] with n hn hen
  intro θ
  apply (hn θ).trans
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hen.le) (by unfold dpSigmaSq; positivity)

set_option maxHeartbeats 1600000 in
/-- A single monotone diagonal retains every fixed-stage construction
certificate, the same pilot program and both compact auxiliary rates while
attaining the full-sample uniform upper bound. The fixed-split tail constant
may diverge with the stage. Concrete model constructors supply `hrows`;
this shared assembly does not infer an estimator from a risk certificate. -/
theorem exists_dpCompact_uniform_upper_with_construction
    (P : E p → Measure X) (ψ : E p → E m)
    {K : Set (E p)} (hK : IsCompact K)
    (C : E p → ℝ) (hC : ContinuousOn C K) (hC0 : ∀ t ∈ K, 0 ≤ C t)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (W : E m →L[ℝ] E m)
    (F : DPCompactPilotFamily P K ε δ)
    (Construction : ℝ → ℝ → ((n : ℕ) → Mechanism X (E m) n) → Prop)
    (hrows : ∀ a : ℝ, 0 < a → a < 1 →
    ∃ H ≥ 0, ∀ R ≥ 1, ∀ ξ > 0,
      ∃ E : (n : ℕ) → Mechanism X (E m) n,
        (∀ n, IsApproxDP (E n) (ε n) (δ n)) ∧ Construction a R E ∧
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (E n) (iidLaw (P θ.val) n)
              (quadraticLoss W (ψ θ.val)) ≤
            ENNReal.ofReal (dpSigmaSq (dpMainBlock a n) (ε n) (δ n) *
              ((1 + e) * (dpBlockOutputScale a lam ^ 2 * (C θ.val + ξ + 2 * e)) +
                (e + e ^ 2) + H / R ^ 2))) :
    ∃ R : ℕ → ℝ, (∀ j, 1 ≤ R j) ∧ Monotone R ∧ Tendsto R atTop atTop ∧
      Tendsto (fun j : ℕ => ((j : ℝ) + 2) ^ 2 / R j) atTop (𝓝 0) ∧
      ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
        Tendsto (fun n => dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) atTop atTop ∧
        Tendsto (fun n => dpTau (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) (ε n) (δ n))
          atTop atTop ∧
        Tendsto (fun n => (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ) / (n : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)) * R (k n) ^ 2) atTop (𝓝 0) ∧
        ∃ Est : ℕ → (n : ℕ) → Mechanism X (E m) n,
          (∀ j : ℕ, Construction (1 - 1 / ((j : ℝ) + 2)) (R j) (Est j)) ∧
          (∀ j n, IsApproxDP (Est j n) (ε n) (δ n)) ∧
          (∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
            mechanismRisk (Est (k n) n) (iidLaw (P θ.val) n)
              (quadraticLoss W (ψ θ.val)) ≤
              ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + e))) ∧
          Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2)⁻¹) *
            (⨆ θ : K, mechanismRisk (F.pilot n (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (iidLaw (P θ.val) (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4)))) atTop (𝓝 0) := by
  classical
  have hlam : 0 ≤ lam := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  let a := fun j : ℕ => 1 - 1 / ((j : ℝ) + 2)
  let v := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have ha (j : ℕ) : 0 < a j := by
    have hd : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hi : 1 / ((j : ℝ) + 2) < 1 := (div_lt_one hd).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    dsimp [a]; linarith
  have ha1 (j : ℕ) : a j < 1 := by
    have hi : 0 < 1 / ((j : ℝ) + 2) := by positivity
    dsimp [a]; linarith
  have hv (j : ℕ) : 0 < v j := by dsimp [v]; positivity
  have hat : Tendsto a atTop (𝓝 1) := by
    have hj : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [a, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp hj)
  have hvt : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (j : ℕ) := hrows (a j) (ha j) (ha1 j)
  choose H hH hrow using hex
  let G := fun j => H j + F.momentConstant *
    ((2 * ((j : ℝ) + 2)) ^ 2 + (2 * ((j : ℝ) + 2)) ^ 4)
  have hG (j : ℕ) : 0 ≤ G j := by dsimp [G]; positivity [hH j, F.momentConstant_nonneg]
  obtain ⟨R, hR, hRm, hRt, hratioR, hGt⟩ := exists_dpCompact_window_growth G hG
  have htail : Tendsto (fun j => H j / R j ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun j => div_nonneg (hH j) (sq_nonneg _)) (fun j => ?_) hGt
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact le_add_of_nonneg_right (by positivity [F.momentConstant_nonneg])
  have hcoef : Tendsto (fun j : ℕ => F.momentConstant *
      ((2 * ((j : ℝ) + 2)) ^ 2 + (2 * ((j : ℝ) + 2)) ^ 4) / R j ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun j => by positivity [F.momentConstant_nonneg]) (fun j => ?_) hGt
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact le_add_of_nonneg_left (hH j)
  choose Est hprivate hconstruction hrisk using fun j => hrow j (R j) (hR j) (v j) (hv j)
  let r := fun j => (1 + a j * lam) / (a j ^ 2 * (1 + lam))
  let β := fun j => dpBlockOutputScale (a j) lam
  have hr0 (j : ℕ) : 0 ≤ r j := by dsimp [r]; positivity [ha j]
  have hrt : Tendsto r atTop (𝓝 1) := by
    have hi := ((tendsto_const_nhds (x := (1 : ℝ))).add (hat.mul_const lam)).div
      ((hat.pow 2).mul_const (1 + lam)) (by positivity : (1 : ℝ) ^ 2 * (1 + lam) ≠ 0)
    simp only [one_mul, one_pow, div_self (by positivity : 1 + lam ≠ 0)] at hi
    apply hi.congr
    intro j
    change (1 + a j * lam) / (a j ^ 2 * (1 + lam)) = r j
    rfl
  have hβt : Tendsto (fun j => β j ^ 2) atTop (𝓝 1) :=
    (dpBlockOutputScale_sq_tendsto hlam).comp hat
  let α := fun j => (r j + v j) * (1 + v j) * β j ^ 2
  let z := fun j => (r j + v j) * ((1 + v j) * β j ^ 2 * (3 * v j) + (v j + v j ^ 2 + H j / R j ^ 2))
  have hαt : Tendsto α atTop (𝓝 1) := by
    simpa only [add_zero, mul_one] using
      ((hrt.add hvt).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hvt)).mul hβt
  have hzt : Tendsto z atTop (𝓝 0) := by
    have hi := (hrt.add hvt).mul
      (((((tendsto_const_nhds (x := (1 : ℝ))).add hvt).mul hβt).mul (hvt.const_mul 3)).add
        ((hvt.add (hvt.pow 2)).add htail))
    simpa only [add_zero, mul_zero, zero_add, zero_pow (by decide : 2 ≠ 0)] using hi
  obtain ⟨B₀, hbound⟩ := hK.exists_bound_of_continuousOn hC
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hCB (θ : K) : C θ.val ≤ B := by
    have hi : |C θ.val| ≤ B₀ := by simpa only [Real.norm_eq_abs] using hbound θ.val θ.property
    exact (le_abs_self _).trans (hi.trans (le_max_left _ _))
  let err := fun j => |α j - 1| * B + z j
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul, zero_add] using
      (((hαt.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).mul_const B).add hzt
  have hstage (j : ℕ) : ∀ᶠ n in atTop, ∀ θ : K,
      mechanismRisk (Est j n) (iidLaw (P θ.val) n)
        (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + err j)) := by
    have hratio := dpBlock_varianceRatio_tendsto (dpMainBlock (a j)) (ha j)
      (dpMainBlock_fraction_tendsto (ha j).le (ha1 j).le) ε δ hε hδ hτ hlambda
    have hrl : r j < r j + v j := lt_add_of_pos_right _ (hv j)
    filter_upwards [hrisk j (v j) (hv j), hratio.eventually (eventually_lt_nhds hrl),
      eventually_gt_atTop (0 : ℕ)] with n hn hratioN hnpos
    intro θ
    have hσ : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
      unfold dpSigmaSq; positivity
    have hscale : dpSigmaSq (dpMainBlock (a j) n) (ε n) (δ n) ≤
        dpSigmaSq n (ε n) (δ n) * (r j + v j) := by
      simpa only [mul_comm] using (div_le_iff₀ hσ).mp hratioN.le
    have ht0 : 0 ≤ (1 + v j) * (β j ^ 2 * (C θ.val + v j + 2 * v j)) +
        (v j + v j ^ 2) + H j / R j ^ 2 := by positivity [hv j, hC0 θ.val θ.property, hH j]
    have hupper : (1 + v j) * (β j ^ 2 * (C θ.val + v j + 2 * v j)) +
        (v j + v j ^ 2) + H j / R j ^ 2 ≤
          (1 + v j) * β j ^ 2 * (C θ.val + 3 * v j) + (v j + v j ^ 2 + H j / R j ^ 2) := by
      apply le_of_eq; ring
    have hboundN : dpSigmaSq (dpMainBlock (a j) n) (ε n) (δ n) *
        ((1 + v j) * (β j ^ 2 * (C θ.val + v j + 2 * v j)) +
          (v j + v j ^ 2) + H j / R j ^ 2) ≤
        dpSigmaSq n (ε n) (δ n) * (α j * C θ.val + z j) := by
      calc
        _ ≤ (dpSigmaSq n (ε n) (δ n) * (r j + v j)) *
            ((1 + v j) * β j ^ 2 * (C θ.val + 3 * v j) + (v j + v j ^ 2 + H j / R j ^ 2)) :=
          mul_le_mul hscale hupper ht0 (mul_nonneg hσ.le (add_nonneg (hr0 j) (hv j).le))
        _ = _ := by dsimp [α, z]; ring
    have herror : α j * C θ.val + z j ≤ C θ.val + err j := by
      have hi := mul_le_mul_of_nonneg_right (le_abs_self (α j - 1)) (hC0 θ.val θ.property)
      have hb := mul_le_mul_of_nonneg_left (hCB θ) (abs_nonneg (α j - 1))
      dsimp [err]
      nlinarith
    exact (hn θ).trans (ENNReal.ofReal_le_ofReal (hboundN.trans
      (mul_le_mul_of_nonneg_left herror hσ.le)))
  obtain ⟨k, hkm, hk, hdiag, hpilot, hprivacy, hfrac, hwindow, henv⟩ :=
    exists_dpCompact_pilot_window_diagonal ε δ hτ R (fun _ => F.momentConstant)
      (fun j => lt_of_lt_of_le zero_lt_one (hR j)) (fun _ => F.momentConstant_nonneg) hcoef
      (fun j n => ∀ θ : K, mechanismRisk (Est j n) (iidLaw (P θ.val) n)
        (quadraticLoss W (ψ θ.val)) ≤
          ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * (C θ.val + err j))) hstage
  refine ⟨R, hR, hRm, hRt, hratioR, k, hkm, hk, hpilot, hprivacy, hfrac, hwindow,
    Est, hconstruction, hprivate, ?_, ?_⟩
  · intro e he
    filter_upwards [hdiag, (herr.comp hk).eventually (eventually_lt_nhds he)] with n hn hen
    intro θ
    apply (hn θ).trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hen.le) (by unfold dpSigmaSq; positivity)
  · exact F.normalizedFourthMoment_tendsto _ hpilot hprivacy
      (fun n => dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2) (fun _ => by positivity) henv

variable {T : Type*} [MeasurableSpace T]

/-- Use a prescribed constant output exactly when the release scale is zero. -/
def dpCompactZeroScale (η : ℝ) (t : T) (M : Mechanism X T n) : Mechanism X T n :=
  if η = 0 then Mechanism.deterministic (fun _ => t) measurable_const else M

theorem dpCompactZeroScale_zero (t : T) (M : Mechanism X T n) :
    dpCompactZeroScale 0 t M = Mechanism.deterministic (fun _ => t) measurable_const := by
  simp [dpCompactZeroScale]

theorem dpCompactZeroScale_of_ne_zero {η : ℝ} (hη : η ≠ 0) (t : T)
    (M : Mechanism X T n) : dpCompactZeroScale η t M = M := by
  simp [dpCompactZeroScale, hη]

theorem dpCompactZeroScale_isApproxDP (η : ℝ) (t : T) (M : Mechanism X T n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ) :
    IsApproxDP (dpCompactZeroScale η t M) ε δ := by
  classical
  unfold dpCompactZeroScale
  split_ifs
  · exact isApproxDP_constant t ε δ hε hδ
  · exact hM

/-- Fix one prescribed anchor at every zero-scale index and every block size.
The same positive-scale pilot program and common fourth-moment constant remain. -/
def DPCompactPilotFamily.withZeroScale {P : E p → Measure X} {K : Set (E p)}
    {ε δ : ℕ → ℝ} (F : DPCompactPilotFamily P K ε δ)
    (η : ℕ → ℝ) (hη : ∀ᶠ n in atTop, η n ≠ 0) (t : K)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) : DPCompactPilotFamily P K ε δ where
  pilot n u := dpCompactZeroScale (η n) t (F.pilot n u)
  isPrivate n u := dpCompactZeroScale_isApproxDP _ _ _ (hε n) (hδ n) (F.isPrivate n u)
  momentConstant := F.momentConstant
  momentConstant_nonneg := F.momentConstant_nonneg
  fourthMoment u hu ht := by
    filter_upwards [F.fourthMoment u hu ht, hη] with n hn hηn
    simpa only [dpCompactZeroScale_of_ne_zero hηn] using hn

theorem DPCompactPilotFamily.withZeroScale_pilot_zero
    {P : E p → Measure X} {K : Set (E p)} {ε δ : ℕ → ℝ}
    (F : DPCompactPilotFamily P K ε δ) (η : ℕ → ℝ)
    (hη : ∀ᶠ n in atTop, η n ≠ 0) (t : K)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) (n u : ℕ) (hn : η n = 0) :
    (F.withZeroScale η hη t hε hδ).pilot n u =
      Mechanism.deterministic (fun _ => t) measurable_const := by
  simp [DPCompactPilotFamily.withZeroScale, hn, dpCompactZeroScale]

theorem DPCompactPilotFamily.withZeroScale_pilot_of_ne_zero
    {P : E p → Measure X} {K : Set (E p)} {ε δ : ℕ → ℝ}
    (F : DPCompactPilotFamily P K ε δ) (η : ℕ → ℝ)
    (hη : ∀ᶠ n in atTop, η n ≠ 0) (t : K)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) (n u : ℕ) (hn : η n ≠ 0) :
    (F.withZeroScale η hη t hε hδ).pilot n u = F.pilot n u := by
  simp [DPCompactPilotFamily.withZeroScale, hn, dpCompactZeroScale]

theorem DPCompactPilotFamily.withZeroScale_momentConstant
    {P : E p → Measure X} {K : Set (E p)} {ε δ : ℕ → ℝ}
    (F : DPCompactPilotFamily P K ε δ) (η : ℕ → ℝ)
    (hη : ∀ᶠ n in atTop, η n ≠ 0) (t : K)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) :
    (F.withZeroScale η hη t hε hδ).momentConstant = F.momentConstant := rfl

/-- The source construction at nonzero scales, with the specified deterministic
output at zero scales. The raw construction is retained as an exact witness. -/
def DPCompactZeroScaleConstruction (η : ℕ → ℝ) (t : T)
    (Construction : ((n : ℕ) → Mechanism X T n) → Prop)
    (Est : (n : ℕ) → Mechanism X T n) : Prop :=
  ∃ raw, Construction raw ∧ ∀ n, Est n = dpCompactZeroScale (η n) t (raw n)

theorem DPCompactZeroScaleConstruction.zero {η : ℕ → ℝ} {t : T}
    {Construction : ((n : ℕ) → Mechanism X T n) → Prop}
    {Est : (n : ℕ) → Mechanism X T n}
    (h : DPCompactZeroScaleConstruction η t Construction Est) (n : ℕ) (hn : η n = 0) :
    Est n = Mechanism.deterministic (fun _ => t) measurable_const := by
  obtain ⟨raw, _, he⟩ := h
  rw [he n, hn, dpCompactZeroScale_zero]

/-- The very same raw construction agrees with every nonzero-scale release. -/
theorem DPCompactZeroScaleConstruction.nonzero {η : ℕ → ℝ} {t : T}
    {Construction : ((n : ℕ) → Mechanism X T n) → Prop}
    {Est : (n : ℕ) → Mechanism X T n}
    (h : DPCompactZeroScaleConstruction η t Construction Est) :
    ∃ raw, Construction raw ∧ ∀ n, η n ≠ 0 → Est n = raw n := by
  obtain ⟨raw, hc, he⟩ := h
  exact ⟨raw, hc, fun n hn => (he n).trans (dpCompactZeroScale_of_ne_zero hn t (raw n))⟩

end FormalDP
