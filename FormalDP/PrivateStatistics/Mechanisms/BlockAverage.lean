import FormalDP.PrivateStatistics.Mechanisms.SplitAverage

/-!
# Simultaneously released blocks at several scales

A vector is indexed by a cell, a scale, and a coordinate in that cell.
For a comparison using just one scale per cell we may charge sampling
errors to the energy of the whole vector and Gaussian errors to the
supremum norm times only the selected weights.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace BlockAverage
open SplitAverage
variable {p k r : ℕ}

def index (p k r : ℕ) : Fin p × Fin k × Fin r ≃ Fin (p*(k*r)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

def pack (z : Fin p → Fin k → Fin r → ℝ) : E (p*(k*r)) :=
  WithLp.toLp 2 (fun t =>
    let u := (index p k r).symm t
    z u.1 u.2.1 u.2.2)

theorem pack_apply (z : Fin p → Fin k → Fin r → ℝ) (j : Fin p) (l : Fin k) (i : Fin r) :
    pack z (index p k r (j,l,i)) = z j l i := by
  simp [pack]

theorem measurable_pack {X : Type*} [MeasurableSpace X] {z : X → Fin p → Fin k → Fin r → ℝ}
    (h : ∀ j l i, Measurable (fun x => z x j l i)) :
    Measurable (fun x => pack (z x)) := by
  unfold pack
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  exact measurable_pi_lambda _ fun t => h _ _ _

def weights (p r : ℕ) (b : Fin k → ℝ) (t : Fin (p*(k*r))) :=
  b ((index p k r).symm t).2.1

theorem weights_apply (b : Fin k → ℝ) (j : Fin p) (l : Fin k) (i : Fin r) :
    weights p r b (index p k r (j,l,i)) = b l := by
  simp [weights]

theorem energy_sum (b : Fin k → ℝ) (x : E (p*(k*r))) :
    energy (weights p r b) x = ∑ j, ∑ l, ∑ i, (b l * x (index p k r (j,l,i)))^2 := by
  unfold energy
  rw [← (index p k r).sum_comp]
  simp only [Fintype.sum_prod_type,weights_apply]

theorem norm_sq (z : Fin p → Fin k → Fin r → ℝ) :
    ‖pack z‖^2 = ∑ j, ∑ l, ∑ i, (z j l i)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,← (index p k r).sum_comp]
  simp only [Fintype.sum_prod_type,pack_apply]

theorem sparse_energy (b : Fin k → ℝ) (j : Fin p) (v : E r) (a : Fin k → ℝ) :
    energy (weights p r b) (pack fun t l i => (if j = t then v i else 0)*a l) =
      ‖v‖^2 * ∑ l, (b l * a l)^2 := by
  rw [energy_sum,Finset.sum_eq_single j]
  · simp only [pack_apply,if_true,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro t _ ht
    simp [pack_apply,Ne.symm ht]
  · simp

theorem sparse_norm (j : Fin p) (v : E r) (a : Fin k → ℝ) :
    ‖pack (fun t l i => (if j = t then v i else 0)*a l)‖^2 = ‖v‖^2 * ∑ l, (a l)^2 := by
  simpa only [energy,weights,one_mul,EuclideanSpace.real_norm_sq_eq]
    using sparse_energy (fun _ => 1) j v a

def selected (b : Fin k → ℝ) (l : Fin p → Fin k) (x : E (p*(k*r))) :=
  ∑ j, ∑ i, (b (l j) * x (index p k r (j,l j,i)))^2

theorem selected_le (b : Fin k → ℝ) (l : Fin p → Fin k) (x : E (p*(k*r))) :
    selected b l x ≤ energy (weights p r b) x := by
  rw [energy_sum]
  exact Finset.sum_le_sum fun j _ =>
    Finset.single_le_sum (f := fun u => ∑ i, (b u * x (index p k r (j,u,i)))^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ (l j))

theorem selected_max (b : Fin k → ℝ) (l : Fin p → Fin k) (x : E (p*(k*r))) {H : ℝ}
    (h : ∑ j, (b (l j))^2 ≤ H) :
    selected b l x ≤ r * H * ‖x.ofLp‖^2 := by
  calc
    _ ≤ ∑ j, ∑ _ : Fin r, (b (l j))^2 * ‖x.ofLp‖^2 := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr
        ((norm_le_pi_norm x.ofLp _).trans (le_abs_self _))) (sq_nonneg _)
    _ = r * (∑ j, (b (l j))^2) * ‖x.ofLp‖^2 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,
        ← Finset.sum_mul,mul_assoc]
    _ ≤ _ := by gcongr

theorem selected_add (b : Fin k → ℝ) (l : Fin p → Fin k) (x y : E (p*(k*r))) :
    selected b l (x+y) ≤ 2*selected b l x + 2*selected b l y := by
  simp only [selected,Finset.mul_sum,← Finset.sum_add_distrib,PiLp.add_apply,mul_add]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (b (l j)*x (index p k r (j,l j,i)) - b (l j)*y (index p k r (j,l j,i)))]

theorem comparison (b : Fin k → ℝ) (l : Fin p → Fin k) {H : ℝ} (h : ∑ j, (b (l j))^2 ≤ H)
    (m n x y z u : E (p*(k*r))) (he : m+x+y = n+z+u) :
    selected b l (m-n) ≤
      4 * (energy (weights p r b) x + r*H*‖y.ofLp‖^2) +
      4 * (energy (weights p r b) z + r*H*‖u.ofLp‖^2) := by
  have hh : m-n = (z+u) + -(x+y) := by
    calc
      _ = (m+x+y) - (n+z+u) + ((z+u) + -(x+y)) := by abel
      _ = _ := by rw [he,sub_self,zero_add]
  have hn : selected b l (-(x+y)) = selected b l (x+y) := by
    simp only [selected,PiLp.neg_apply,mul_neg,neg_sq]
  rw [hh]
  refine (selected_add b l _ _).trans ?_
  rw [hn]
  linarith [selected_add b l x y,selected_add b l z u,selected_le b l x,selected_le b l z,
    selected_max b l y h,selected_max b l u h]

end BlockAverage
end FormalDP
end
