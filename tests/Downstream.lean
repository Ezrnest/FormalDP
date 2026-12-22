import FormalDP

/-!
# Interoperability after importing the full library

The coordinate maps and the Gaussian law must use the same measurable space
as Mathlib, even when the client has no FormalDP namespace or scope open.
-/

variable (p : ℕ)

example : Measurable (fun x : EuclideanSpace ℝ (Fin p) => x.ofLp) :=
  WithLp.measurable_ofLp 2 (Fin p → ℝ)

example : Measurable (WithLp.toLp 2 : (Fin p → ℝ) → FormalDP.E p) :=
  WithLp.measurable_toLp 2 (Fin p → ℝ)

example : BorelSpace (FormalDP.E p) := PiLp.borelSpace 2

noncomputable example : MeasureTheory.Measure (EuclideanSpace ℝ (Fin p)) :=
  FormalDP.coordinateGaussian (0 : FormalDP.E p) 1

open FormalDP

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {M : Mechanism X Y n}

example {ρ ρ' : ℝ} (h : IsZCDP M ρ) (hρ : ρ ≤ ρ') : IsZCDP M ρ' :=
  h.mono hρ

example {ε ε' δ δ' : ℝ} (h : IsApproxDP M ε δ) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    IsApproxDP M ε' δ' :=
  h.mono hε hδ

example {μ ν : ℝ} (h : IsGDP M μ) (hμ : 0 ≤ μ) (hμν : μ ≤ ν) : IsGDP M ν :=
  h.mono hμ hμν
