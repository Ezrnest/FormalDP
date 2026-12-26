import FormalDP.Privacy.RenyiKL

/-!
# Group privacy for a relation and KL under random input couplings

The distance is directed and can be infinite. Only the coupling needs
to have finite squared distance. A pairwise information bound does not
require a measurable choice of coupling.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace FormalDP
noncomputable section
namespace RelationPrivacy
open KernelKL

variable {X Y : Type*} {A : X → X → Prop} {x y : X} {m : ℕ}

/-- A path consists of exactly the indicated number of adjacency steps. -/
inductive AdjPath (A : X → X → Prop) : X → X → ℕ → Prop
  | nil (x : X) : AdjPath A x x 0
  | snoc {x y z : X} {m : ℕ} : AdjPath A x y m → A y z → AdjPath A x z (m + 1)

open scoped Classical in
/-- Shortest path length, with value infinity between disconnected points. -/
def pathDistance (A : X → X → Prop) (x y : X) : ℝ≥0∞ :=
  if h : ∃ k, AdjPath A x y k then (Nat.find h : ℝ≥0∞) else ∞

theorem AdjPath.distance_le (h : AdjPath A x y m) : pathDistance A x y ≤ m := by
  classical
  have he : ∃ k, AdjPath A x y k := ⟨m, h⟩
  rw [pathDistance, dite_eq_left he]
  exact Nat.cast_le.mpr (Nat.find_min' he h)

theorem pathDistance_self (A : X → X → Prop) (x : X) : pathDistance A x x = 0 := by
  simpa using (AdjPath.nil (A := A) x).distance_le

theorem pathDistance_finite (h : pathDistance A x y ≠ ∞) :
    ∃ k, AdjPath A x y k ∧ pathDistance A x y = k := by
  classical
  by_cases he : ∃ k, AdjPath A x y k
  · exact ⟨Nat.find he, Nat.find_spec he, dite_eq_left he⟩
  · exact False.elim (h (dite_eq_right he))

variable [MeasurableSpace X] [MeasurableSpace Y] (K : Kernel X Y) [IsMarkovKernel K] {ρ : ℝ}

theorem path_renyi_le (hρ : 0 ≤ ρ) (hk : IsZCDPKernel K A ρ) (h : AdjPath A x y m) :
    ∀ a : RenyiOrder, renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * ((m : ℝ) * Real.sqrt ρ)^2 : ℝ) := by
  induction h with
  | nil => intro a; simp [renyiDivergence_self]
  | snoc _ hy ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact zcdp_triangle (by positivity) (Real.sqrt_nonneg _) ih
      (fun a => by rw [Real.sq_sqrt hρ]; exact hk _ _ hy a)

theorem path_kl_le (hρ : 0 ≤ ρ) (hk : IsZCDPKernel K A ρ) (h : pathDistance A x y ≠ ∞) :
    klDiv (K x) (K y) ≤ ENNReal.ofReal ρ * pathDistance A x y ^ 2 := by
  obtain ⟨m, hp, hm⟩ := pathDistance_finite h
  have hb := klDiv_le_of_zcdp (sq_nonneg _) (path_renyi_le K hρ hk hp)
  rw [hm]
  rwa [mul_pow, Real.sq_sqrt hρ, mul_comm, ENNReal.ofReal_mul hρ,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast] at hb

variable [MeasurableSpace.CountableOrCountablyGenerated (X × X) Y]
    {μ ν : Measure X} [IsProbabilityMeasure μ] {γ : Measure (X × X)}

private theorem coupling_prob (hγ : γ.fst = μ) : IsProbabilityMeasure γ := by
  rw [isProbabilityMeasure_iff, ← Set.preimage_univ (f := (Prod.fst : X × X → X)),
    ← Measure.fst_apply MeasurableSet.univ, hγ, measure_univ]

/-- Couplings with finite second moment may have an unbounded, random distance. -/
theorem klDiv_path_coupling (hρ : 0 ≤ ρ) (hk : IsZCDPKernel K A ρ)
    (hd : Measurable (Function.uncurry (pathDistance A))) (h₁ : γ.fst = μ) (h₂ : γ.snd = ν)
    (hf : (∫⁻ z, pathDistance A z.1 z.2 ^ 2 ∂γ) < ∞) :
    klDiv (μ.bind K) (ν.bind K) ≤ ENNReal.ofReal ρ * ∫⁻ z, pathDistance A z.1 z.2 ^ 2 ∂γ := by
  refine (klDiv_coupled_le K h₁ h₂).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_lt_top (hd.pow_const (2 : ℕ)) hf.ne] with z hz
  exact path_kl_le K hρ hk (fun h => hz.ne (ENNReal.pow_eq_top_iff.mpr ⟨h, by decide⟩))

theorem klDiv_path_bounded (hρ : 0 ≤ ρ) (hk : IsZCDPKernel K A ρ)
    (hd : Measurable (Function.uncurry (pathDistance A))) (h₁ : γ.fst = μ) (h₂ : γ.snd = ν)
    {g : ℝ} (hg : ∀ᵐ z ∂γ, pathDistance A z.1 z.2 ≤ ENNReal.ofReal g) :
    klDiv (μ.bind K) (ν.bind K) ≤ ENNReal.ofReal ρ * ENNReal.ofReal g ^ 2 := by
  have := coupling_prob h₁
  have hle : (∫⁻ z, pathDistance A z.1 z.2 ^ 2 ∂γ) ≤ ENNReal.ofReal g ^ 2 :=
    (lintegral_mono_ae (hg.mono fun _ hz => pow_le_pow_left₀ (by positivity) hz 2)).trans_eq
      (by simp)
  exact (klDiv_path_coupling K hρ hk hd h₁ h₂
    (hle.trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))).trans (mul_le_mul_right hle _)

end RelationPrivacy

open RelationPrivacy KernelKL
variable {U X Y : Type*} [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (π : Measure U) [IsProbabilityMeasure π]
    (Q : Kernel U X) [IsMarkovKernel Q] (K : Kernel X Y) [IsMarkovKernel K]
    {A : X → X → Prop} {ρ : ℝ}

theorem IsZCDPKernel.channelInfo_le_of_path_bound (hρ : 0 ≤ ρ) (hk : IsZCDPKernel K A ρ)
    (hd : Measurable (Function.uncurry (pathDistance A))) {g : ℝ}
    (hg : ∀ u v, ∃ γ : Measure (X × X), γ.fst = Q u ∧ γ.snd = Q v ∧
      ∀ᵐ z ∂γ, pathDistance A z.1 z.2 ≤ ENNReal.ofReal g) :
    channelInfo π (K ∘ₖ Q) ≤ ENNReal.ofReal (ρ * g^2) := by
  apply channelInfo_le_const
  intro u v
  obtain ⟨γ, h₁, h₂, hb⟩ := hg u v
  refine (klDiv_path_bounded K hρ hk hd h₁ h₂ hb).trans ?_
  rw [ENNReal.ofReal_mul hρ]
  apply mul_le_mul_right
  rcases le_total 0 g with h | h
  · exact (ENNReal.ofReal_pow h 2).ge
  · simp [ENNReal.ofReal_of_nonpos h]

end
end FormalDP
