import FormalDP.Statistics.Decision.MinimaxApproximation
import FormalDP.Statistics.Decision.MinimaxBayes

/-! Candidate choice precedes the worst-case parameter, including at the empty boundaries. -/

open scoped ENNReal
noncomputable section
namespace FormalDP.Minimax

example (r : Unit → Bool → ℝ≥0∞) : valueOn r ∅ = 0 := by
  rw [valueOn, iInf_unique, iSup_emptyset, ENNReal.bot_eq_zero]

-- Even an empty parameter set cannot supply a missing estimator.
example (r : Empty → Bool → ℝ≥0∞) (S : Set Bool) : valueOn r S = ⊤ := by
  rw [valueOn, iInf_of_empty]

example (r : Bool → Bool → ℝ≥0∞) (h : ∀ c, r c (!c) = ⊤) : value r = ⊤ := by
  unfold value
  exact top_unique (le_iInf fun c => le_iSup_of_le (!c) (h c).ge)

private def guess (c θ : Bool) : ℝ≥0∞ := if c = θ then 0 else 1

-- Pointwise perfect guesses cannot be combined into a single perfect estimator.
example : (∀ θ, ∃ c, guess c θ = 0) ∧ value guess = 1 := by
  refine ⟨fun θ => ⟨θ, by simp [guess]⟩, ?_⟩
  unfold value
  apply le_antisymm
  · refine iInf_le_of_le false (iSup_le fun θ => ?_)
    cases θ <;> simp [guess]
  · refine le_iInf fun c => le_iSup_of_le (!c) ?_
    cases c <;> simp [guess]

-- An observed tag selects one of two guesses. Fixing the tag simulates a single guess.
private def taggedGuess (d ξ : Bool × Bool) : ℝ≥0∞ :=
  guess (if ξ.2 then d.2 else d.1) ξ.1

example : value guess ≤ value taggedGuess :=
  FormalDP.Minimax.compare guess taggedGuess Prod.snd fun _ θ => ⟨(θ, true), le_rfl⟩

example (S : Set Bool) : valueOn guess S ≤ valueOn taggedGuess {ξ | ξ.1 ∈ S} :=
  compareOn guess taggedGuess Prod.fst fun _ θ hθ => ⟨(θ, false), hθ, le_rfl⟩

-- The loss scale can be zero or infinite, including on correct guesses.
example (a : ℝ≥0∞) : a * value guess ≤ value (fun d ξ => a * taggedGuess d ξ) :=
  mul_compare guess (fun d ξ => a * taggedGuess d ξ) a Prod.snd fun _ θ =>
    ⟨(θ, true), le_rfl⟩

-- A uniform price for simulating each rule is paid only once.
example (S : Set Bool) (p : ℝ≥0∞) :
    valueOn (fun c θ => guess c θ + p) S ≤ valueOn guess S + p :=
  compareOn_add _ _ id fun _ _ _ => le_rfl

-- A prior on a different type requires only almost sure membership of its image.
open MeasureTheory in
example {U : Type*} [MeasurableSpace U] (π : Measure U) [IsProbabilityMeasure π]
    (F : U → Bool) (S : Set Bool) (h : ∀ᵐ u ∂π, F u ∈ S)
    (b : ℝ≥0∞) (hb : ∀ c, b ≤ ∫⁻ u, guess c (F u) ∂π) :
    b ≤ valueOn guess S :=
  le_valueOn_of_bayes guess (f := F) h hb

open Filter in
example (R : ℝ → ℝ≥0∞) (hR : Antitone R) (b : ℝ≥0∞) (hl : ∀ ρ ≥ 0, b ≤ R ρ)
    (hu : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ ≥ 0, R ρ ≤ b + ENNReal.ofReal t) :
    Tendsto R atTop (nhds b) :=
  tendsto_of_iInf hR (iInf_eq_of_approx (S := Set.Ici 0) hl hu)

end FormalDP.Minimax
end
