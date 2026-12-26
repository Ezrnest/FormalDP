import FormalDP.Statistics.Models.RegressionResponse
import FormalDP.PrivateStatistics.Mechanisms.BlockAverage
import FormalDP.Papers.FederatedVanTrees.Protocol.PrivateRecovery

/-!
# A private local series estimator for IV.8

All clients send a single vector with all clipping scales at once.
The server uses the same measurable readout for every function in
the class. The proof charges the selected scales only in the error
comparison. There is no data-dependent choice in the mechanism.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace LocalRelease
open FeatureRegression ClippedLocation DyadicCover BlockAverage SplitAverage
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p r k : ℕ} {K C R B σ : ℝ} (V : LocalFeatures μ p r K C)

def vector (b : Fin k → ℝ) (z : X × E 1) : E (p*(k*r)) :=
  pack fun j l i => V.piece j i z.1 * (clip (b l) (z.2 0) / b l)

def population (σ : ℝ) (b : Fin k → ℝ) (f : RegressionFunction μ) : E (p*(k*r)) :=
  pack fun j l i => V.localMoment (errorLaw σ) (b l) f j i

theorem measurable_vector (b : Fin k → ℝ) : Measurable (vector V b) := by
  apply measurable_pack
  intro j l i
  exact ((V.measurable_piece j i).comp measurable_fst).mul (by fun_prop)

def size (p k : ℕ) (K : ℝ) := (p:ℝ)*k*K^2

theorem size_nonneg (p k : ℕ) (K : ℝ) : 0 ≤ size p k K := by unfold size; positivity

theorem frame_sq (x : X) : ‖V.v x‖^2 ≤ p * K^2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (V.bound x) 2
  rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hh

variable {b : Fin k → ℝ}

theorem vector_norm (hb : ∀ l, 0 < b l) (z : X × E 1) :
    ‖vector V b z‖ ≤ Real.sqrt (size p k K) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (size_nonneg _ _ _),vector]
  unfold LocalFeatures.piece
  rw [sparse_norm]
  have hu : ∑ l, (clip (b l) (z.2 0)/b l)^2 ≤ (k:ℝ) := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun l _ => ?_)) (by simp)
    rw [div_pow,div_le_iff₀ (pow_pos (hb l) 2),one_mul]
    exact sq_le_sq.mpr ((clip_le (hb l).le _).trans (le_abs_self _))
  refine (mul_le_mul (frame_sq V _) hu (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq ?_
  unfold size
  ring

theorem diameter (hb : ∀ l, 0 < b l) :
    DiameterLE (vector V b) (2 * Real.sqrt (size p k K)) := by
  intro x y
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (vector_norm V hb _) (vector_norm V hb _))

theorem vector_energy (hb : ∀ l, 0 < b l) (z : X × E 1) :
    energy (weights p r b) (vector V b z) ≤ size p k K * (z.2 0)^2 := by
  unfold vector LocalFeatures.piece
  rw [sparse_energy]
  have hu : ∑ l, (b l * (clip (b l) (z.2 0) / b l))^2 ≤ k * (z.2 0)^2 := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => (z.2 0)^2) (fun l _ => ?_)) (by simp)
    rw [mul_div_cancel₀ _ (hb l).ne']
    exact sq_le_sq.mpr (clip_abs (hb l).le _)
  refine (mul_le_mul (frame_sq V _) hu (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq ?_
  unfold size
  ring

theorem coordinate_memLp (hb : ∀ l, 0 < b l) (P : Measure (X × E 1)) [IsProbabilityMeasure P]
    (i : Fin (p*(k*r))) : MemLp (fun z => vector V b z i) 2 P := by
  have hf : Measurable (fun z => vector V b z i) :=
    (show Measurable (fun z : E (p*(k*r)) => z i) by fun_prop).comp (measurable_vector V b)
  refine MemLp.of_bound hf.aestronglyMeasurable (Real.sqrt (size p k K)) (ae_of_all _ fun z => ?_)
  exact (PiLp.norm_apply_le _ _).trans (vector_norm V hb _)

variable [IsProbabilityMeasure μ]

theorem vector_mean (hb : ∀ l, 0 < b l) (σ : ℝ) (f : RegressionFunction μ)
    (t : Fin (p*(k*r))) :
    (∫ z, vector V b z t ∂law μ σ f.eval) = population V σ b f t := by
  obtain ⟨⟨j,l,i⟩,rfl⟩ := (index p k r).surjective t
  simpa only [vector,population,pack_apply] using clipped_moment σ f V (hb l) j i

theorem sampling_energy (hb : ∀ l, 0 < b l) (σ : ℝ)
    {f : RegressionFunction μ} (hf : ‖f.toLp‖^2 ≤ R^2) :
    (∫ z, energy (weights p r b) (vector V b z) ∂law μ σ f.eval) ≤ size p k K * (R^2+σ^2) := by
  calc
    _ ≤ ∫ z, size p k K * (z.2 0)^2 ∂law μ σ f.eval :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => energy_nonneg _ _)
        ((response_memLp σ f).integrable_sq.const_mul _) (ae_of_all _ (vector_energy V hb))
    _ ≤ _ := by
      rw [integral_const_mul,response_second]
      exact mul_le_mul_of_nonneg_left (by gcongr) (size_nonneg _ _ _)

omit [IsProbabilityMeasure μ] in
theorem contrast_eq (σ : ℝ) (b : Fin k → ℝ) (l : Fin p → Fin k) (f g : RegressionFunction μ) :
    (∑ j, ∑ i, (V.contrast (errorLaw σ) (b ∘ l) f g j i)^2) =
      selected b l (population V σ b f - population V σ b g) := by
  simp only [selected,LocalFeatures.contrast,Function.comp_apply,PiLp.sub_apply,
    population,pack_apply]

def multiplier (p r : ℕ) (T : ℝ) := r * (5*p*T^2)

theorem deterministic (hp : 0 < p) (hσ : 0 < σ) (hb : B ≤ R^2) (hb' : 0 ≤ B)
    {f g : RegressionFunction μ} (hf : ‖f.toLp‖^2 ≤ R^2) (hg : ‖g.toLp‖^2 ≤ R^2)
    (hf' : V.Approximates f B) (hg' : V.Approximates g B) :
    let T := LocalFeatures.radius K C R σ
    let b := scale p T
    ∀ x y z u, population V σ b f+x+y = population V σ b g+z+u →
      ‖f.toLp - g.toLp‖^2 ≤
        48*C * (B + energy (weights p r b) x + multiplier p r T * ‖y.ofLp‖^2) +
        48*C * (B + energy (weights p r b) z + multiplier p r T * ‖u.ofLp‖^2) := by
  intro T b x y z u he
  obtain ⟨l,hl,hh⟩ := V.compare hp hσ (error_memLp σ) (error_second σ).le hb hf hg hf' hg'
  rw [contrast_eq] at hh
  have hc := comparison b l hl (population V σ b f) (population V σ b g) x y z u he
  refine hh.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hc
    (mul_nonneg (by norm_num) V.C_pos.le)) _).trans ?_)
  unfold multiplier
  linarith [mul_le_mul_of_nonneg_right V.C_ge hb']

def bound (p r m n : ℕ) (K C R σ B ρ ε : ℝ) :=
  cost (p*(depth p*r)) m n (2 * Real.sqrt (size p (depth p) K)) ρ
    (size p (depth p) K * (R^2+σ^2)) (4*(48*C)) B
    (multiplier p r (LocalFeatures.radius K C R σ)) ε

variable (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    [SecondCountableTopology (Lp ℝ 2 μ)] {n : ℕ} {ρ ε : ℝ}

/-- One round on the actual records, uniform over the full approximation
class. The decoding accuracy ε may be chosen arbitrarily small. -/
theorem achieves (hp : 0 < p) (hσ : 0 < σ) (hb : B ≤ R^2) (hb' : 0 ≤ B)
    (U : Set (RegressionFunction μ)) (hu : ∀ f ∈ U, ‖f.toLp‖^2 ≤ R^2)
    (ha : ∀ f ∈ U, V.Approximates f B) (hn : 0 < n) (hρ : 0 < ρ) (hε : 0 < ε) :
    OneRound.Achieves (X := fun _ : ι => X × E 1) (E (p*(depth p*r)))
      (fun _ => n) (fun _ => ρ) U (fun f _ => iidLaw (law μ σ f.eval) n)
      RegressionFunction.toLp
      (ENNReal.ofReal (bound p r (Fintype.card ι) n K C R σ B ρ ε)) := by
  let T := LocalFeatures.radius K C R σ
  let b := scale p T
  have hC := V.C_pos
  have hK := V.K_pos
  have ht (l) : 0 < b l := scale_pos p (LocalFeatures.radius_pos hC.le K R σ) l
  have hd : 0 < 2 * Real.sqrt (size p (depth p) K) := by
    have := depth_pos p
    unfold size
    positivity
  haveI prob (f : RegressionFunction μ) : IsProbabilityMeasure (law μ σ f.eval) :=
    (Measure.isProbabilityMeasure_map_iff (observe_measurable f.measurable).aemeasurable).mpr inferInstance
  refine PrivateRecovery.achieves ι U (fun f => law μ σ f.eval) RegressionFunction.toLp
    (population V σ b) (vector V b) (measurable_vector V b) hn hρ hd (diameter V ht)
    (fun f _ => coordinate_memLp V ht _) (fun f _ => vector_mean V ht σ f) (weights p r b)
    (fun f hf => sampling_energy V ht σ (hu f hf)) (by positivity) hb'
    (by unfold multiplier; positivity) ?_ hε
  intro f hf g hg
  exact deterministic V hp hσ hb hb' (hu f hf) (hu g hg) (ha f hf) (ha g hg)

end LocalRelease
end FormalDP
end
