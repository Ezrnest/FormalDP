import Mathlib.Basic.ENNReal.Inv

/-!
# Comparing minimax risks

The candidate type carries all global constraints. A comparison chooses a single
candidate before seeing the parameter. Only the witness for the supremum may
depend on the parameter. No attainment, finiteness or nonemptiness is required.
-/

noncomputable section
open scoped ENNReal

namespace FormalDP.Minimax

variable {C D Θ Ξ : Type*}

/-- Worst risk of the best candidate, with extended values even for empty classes. -/
def value (r : C → Θ → ℝ≥0∞) : ℝ≥0∞ := ⨅ c, ⨆ θ, r c θ

theorem value_le (r : C → Θ → ℝ≥0∞) (c : C) : value r ≤ ⨆ θ, r c θ :=
  iInf_le _ c

theorem le_value_iff (r : C → Θ → ℝ≥0∞) (b : ℝ≥0∞) :
    b ≤ value r ↔ ∀ c, b ≤ ⨆ θ, r c θ := le_iInf_iff

/-- A uniform affine bound for each candidate descends to its infimum.
A positive finite multiplier also covers an empty class on the right. -/
theorem le_mul_value_add {r : C → Θ → ℝ≥0∞} {a b x : ℝ≥0∞}
    (ha : a ≠ 0) (ha' : a ≠ ⊤) (h : ∀ c, x ≤ a * (⨆ θ, r c θ) + b) :
    x ≤ a * value r + b := by
  rw [value, ENNReal.mul_iInf_of_ne ha ha', ENNReal.iInf_add]
  exact le_iInf h

/-- Transport a lower bound with an arbitrary loss factor, including zero and infinity.
Multiplication need only preserve suprema, since we first fix a candidate. -/
theorem mul_compare (r : C → Θ → ℝ≥0∞) (s : D → Ξ → ℝ≥0∞)
    (a : ℝ≥0∞) (convert : D → C) (h : ∀ d θ, ∃ ξ, a * r (convert d) θ ≤ s d ξ) :
    a * value r ≤ value s := by
  refine (le_value_iff s _).mpr fun d => (mul_le_mul_right (value_le r (convert d)) a).trans ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun θ => ?_
  obtain ⟨ξ, hξ⟩ := h d θ
  exact le_iSup_of_le ξ hξ

/-- A simulation of each candidate suffices, even across different parameter spaces. -/
theorem compare (r : C → Θ → ℝ≥0∞) (s : D → Ξ → ℝ≥0∞)
    (convert : D → C) (h : ∀ d θ, ∃ ξ, r (convert d) θ ≤ s d ξ) :
    value r ≤ value s := by
  simpa only [one_mul] using mul_compare r s 1 convert (by simpa only [one_mul] using h)

theorem compare_same (r : C → Θ → ℝ≥0∞) (s : D → Θ → ℝ≥0∞)
    (convert : D → C) (h : ∀ d θ, r (convert d) θ ≤ s d θ) :
    value r ≤ value s :=
  compare r s convert fun d θ => ⟨θ, h d θ⟩

/-- Set-indexed form for experiments whose risks are defined on an ambient space. -/
def valueOn (r : C → Θ → ℝ≥0∞) (S : Set Θ) : ℝ≥0∞ := ⨅ c, ⨆ θ ∈ S, r c θ

theorem valueOn_eq (r : C → Θ → ℝ≥0∞) (S : Set Θ) :
    valueOn r S = value (fun c (θ : S) => r c θ.val) := by
  simp only [valueOn, value, iSup_subtype]

/-- A single candidate with a uniform pointwise guarantee bounds the minimax risk. -/
theorem valueOn_le (r : C → Θ → ℝ≥0∞) {S : Set Θ} {b : ℝ≥0∞}
    (c : C) (h : ∀ θ ∈ S, r c θ ≤ b) : valueOn r S ≤ b :=
  iInf_le_of_le c (iSup₂_le h)

/-- Even one parameter at which all candidates incur loss gives a lower bound. -/
theorem le_valueOn_of_fixed (r : C → Θ → ℝ≥0∞) {S : Set Θ} {b : ℝ≥0∞}
    {θ : Θ} (hθ : θ ∈ S) (h : ∀ c, b ≤ r c θ) : b ≤ valueOn r S :=
  le_iInf fun c => le_iSup₂_of_le θ hθ (h c)

theorem valueOn_le_of_le (r : C → Θ → ℝ≥0∞) (s : Θ → ℝ≥0∞) {S : Set Θ}
    (c : C) (h : ∀ θ ∈ S, r c θ ≤ s θ) : valueOn r S ≤ ⨆ θ ∈ S, s θ :=
  iInf_le_of_le c (iSup_mono fun θ => iSup_mono (h θ))

theorem compareOn (r : C → Θ → ℝ≥0∞) (s : D → Ξ → ℝ≥0∞) {S : Set Θ} {T : Set Ξ}
    (convert : D → C) (h : ∀ d θ, θ ∈ S → ∃ ξ ∈ T, r (convert d) θ ≤ s d ξ) :
    valueOn r S ≤ valueOn s T := by
  rw [valueOn_eq, valueOn_eq]
  exact compare _ _ convert fun d θ => by
    obtain ⟨ξ, hξ, hle⟩ := h d θ.val θ.property
    exact ⟨⟨ξ, hξ⟩, hle⟩

theorem compareOn_same (r : C → Θ → ℝ≥0∞) (s : D → Θ → ℝ≥0∞) {S : Set Θ}
    (convert : D → C) (h : ∀ d θ, θ ∈ S → r (convert d) θ ≤ s d θ) :
    valueOn r S ≤ valueOn s S :=
  compareOn r s convert fun d θ hθ => ⟨θ, hθ, h d θ hθ⟩

theorem valueOn_mono_set (r : C → Θ → ℝ≥0∞) {S T : Set Θ} (h : S ⊆ T) :
    valueOn r S ≤ valueOn r T :=
  compareOn r r id fun _ θ hθ => ⟨θ, h hθ, le_rfl⟩

end FormalDP.Minimax
