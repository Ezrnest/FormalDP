import FormalDP.PrivateStatistics.ClientPrivacy
import FormalDP.Papers.FederatedVanTrees.Protocol.OneRound
import FormalDP.Privacy.AdaptiveRecords

/-!
# Sharpness of the privacy unit comparison after Definition II.2

In one simultaneous round each site releases an independent Gaussian
perturbation of a scaled count of true bits. We compute the divergence
on the entire transcript, including the public records. This attains
the quadratic cost of whole-client replacements at every order.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace CountTranscript
variable {N : ℕ} {β : ℝ}

def count (x : Dataset Bool N) : ℝ := ∑ j, if x j then (1:ℝ) else 0

def mechanism (N : ℕ) (β : ℝ) : Mechanism Bool ℝ N :=
  scalarGaussianMechanism (fun x => Real.sqrt (2*β) * count x) (measurable_of_countable _) 1

theorem private_count (N : ℕ) (hβ : 0 ≤ β) : IsZCDP (mechanism N β) β := by
  apply isZCDP_scalarGaussian_of_sq_bound _ _ _ (by norm_num)
  rintro x y ⟨i,hi,he⟩
  have hh : (count x - count y)^2 = 1 := by
    rw [count,count,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · cases hx : x i <;> cases hy : y i <;> simp_all
    · intro j _ hj
      rw [he j hj,sub_self]
    · simp
  rw [← mul_sub,mul_pow,hh,Real.sq_sqrt (by positivity)]
  simp

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (n : ι → ℕ) {ρ τ : ι → ℝ}
local notation "Data" => RecordData (n := n) (fun _ _ => Bool)

def transcript (ρ : ι → ℝ) :=
  (OneRound.protocol (X := fun _ => Bool) (n := n) (fun i => mechanism (n i) (ρ i))).publicKernel 1

instance (ρ : ι → ℝ) : IsMarkovKernel (transcript n ρ) := by
  unfold transcript
  infer_instance

theorem sample_private (hρ : ∀ i, 0 ≤ ρ i) :
    IsRecordPrivate (D := fun _ _ => Bool) (n := n) (transcript n ρ) ρ := by
  intro i x y hxy he a
  rw [transcript,RoundProtocol.publicKernel_apply,RoundProtocol.publicKernel_apply]
  exact OneRound.privacy (X := fun _ => Bool) (n := n)
    (fun i => mechanism (n i) (ρ i)) (fun i => private_count _ (hρ i)) i x y hxy he a

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
def zero : Data := fun _ _ => false

def ones (i : ι) (S : Finset (Fin (n i))) : Data :=
  Function.update (zero n) i (fun j => decide (j ∈ S))

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem elsewhere (i : ι) (S : Finset (Fin (n i))) (j : ι) (hj : j ≠ i) :
    ones n i S j = zero n j :=
  Function.update_of_ne hj _ _

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem count_ones (i : ι) (S : Finset (Fin (n i))) :
    count (ones n i S i) = (S.card : ℝ) := by
  simp [count,ones]

theorem divergence (hρ : ∀ i, 0 ≤ ρ i) (i : ι) (S : Finset (Fin (n i))) (a : RenyiOrder) :
    renyiDivergence a (transcript n ρ (ones n i S)) (transcript n ρ (zero n)) =
      ((a : ℝ) * ((S.card : ℝ)^2 * ρ i) : ℝ) := by
  apply le_antisymm
  · apply (sample_private n hρ).group_on hρ i _ _ (elsewhere n i S) S
    intro j hj
    simp [ones,hj,zero]
  · have hh := renyiDivergence_map_le a (transcript n ρ (ones n i S)) (transcript n ρ (zero n))
      (OneRound.read (ι := ι) (M := ℝ)) OneRound.measurable_read
    rw [transcript,RoundProtocol.publicKernel_apply,RoundProtocol.publicKernel_apply,
      OneRound.message_law,OneRound.message_law,renyiDivergence_pi_single _ _ _ i
        (fun j hj => by rw [elsewhere n i S j hj])] at hh
    rw [transcript,RoundProtocol.publicKernel_apply,RoundProtocol.publicKernel_apply]
    refine le_trans ?_ hh
    rw [mechanism,scalarGaussianMechanism_apply,scalarGaussianMechanism_apply,
      renyiDivergence_gaussianReal _ _ _ _ (by norm_num),count_ones,
      show count (zero n i) = 0 by simp [count,zero],mul_zero,sub_zero,mul_pow,
      Real.sq_sqrt (mul_nonneg (by norm_num) (hρ i)),NNReal.coe_one]
    apply EReal.coe_le_coe
    exact le_of_eq (by ring)

/-- For nonempty sites the sample budgets themselves are exact too. -/
theorem sample_iff (hρ : ∀ i, 0 ≤ ρ i) :
    IsRecordPrivate (D := fun _ _ => Bool) (n := n) (transcript n ρ) τ ↔
      ∀ i, 0 < n i → ρ i ≤ τ i := by
  constructor
  · intro h i hi
    let j : Fin (n i) := ⟨0,hi⟩
    have hu : RecordAdjacent (ones n i {j} i) (zero n i) := by
      refine ⟨j,by simp [ones,zero],?_⟩
      intro k hk
      simp [ones,zero,hk]
    have hh := h i _ _ hu (elsewhere n i _) renyiOrderTwo
    rw [divergence n hρ,Finset.card_singleton,Nat.cast_one,one_pow,one_mul,
      EReal.coe_le_coe_iff] at hh
    exact le_of_mul_le_mul_left hh (zero_lt_one.trans renyiOrderTwo.property)
  · intro ht i x y hxy he a
    have hn := hxy.choose.isLt
    exact (sample_private n hρ i x y hxy he a).trans
      (EReal.coe_le_coe (mul_le_mul_of_nonneg_left (ht i (Nat.zero_le _ |>.trans_lt hn))
        (zero_lt_one.trans a.property).le))

/-- No smaller nonnegative budget works, including in the presence of
arbitrary other clients running their own count releases. -/
theorem client_iff (hρ : ∀ i, 0 ≤ ρ i) (hτ : ∀ i, 0 ≤ τ i) :
    IsClientPrivate (transcript n ρ) τ ↔ ∀ i, (n i : ℝ)^2 * ρ i ≤ τ i := by
  constructor
  · intro h i
    by_cases hn : n i = 0
    · simpa only [hn,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] using hτ i
    have hu : ones n i Finset.univ i ≠ zero n i := by
      intro he
      have hh := count_ones n i Finset.univ
      rw [he] at hh
      simp [zero,count] at hh
      exact hn (by exact_mod_cast hh.symm)
    have hh := h i _ _ hu (elsewhere n i _) renyiOrderTwo
    rw [divergence n hρ,Finset.card_univ,Fintype.card_fin,EReal.coe_le_coe_iff] at hh
    exact le_of_mul_le_mul_left hh (zero_lt_one.trans renyiOrderTwo.property)
  · intro ht i x y hxy he a
    exact ((sample_private n hρ).client hρ i x y hxy he a).trans
      (EReal.coe_le_coe (mul_le_mul_of_nonneg_left (ht i) (zero_lt_one.trans a.property).le))

theorem strict (hρ : ∀ i, 0 ≤ ρ i) (i : ι) (hn : 1 < n i) (hi : 0 < ρ i) :
    IsRecordPrivate (D := fun _ _ => Bool) (n := n) (transcript n ρ) ρ ∧
      ¬ IsClientPrivate (transcript n ρ) ρ := by
  refine ⟨sample_private n hρ,fun h => ?_⟩
  have hh := (client_iff n hρ hρ).mp h i
  have ht : (1:ℝ) < n i := by exact_mod_cast hn
  exact not_lt_of_ge hh (lt_mul_of_one_lt_left hi (one_lt_pow₀ ht (by decide)))

end CountTranscript
end FormalDP
end
