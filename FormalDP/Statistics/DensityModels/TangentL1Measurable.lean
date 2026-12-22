import FormalDP.Statistics.DensityModels.TangentL1

/-!
# Statistics / DensityModels / TangentL1Measurable

Measurable structure on the centered tangent space `E₀`.

Mathlib provides no `MeasurableSpace` instance for `Lp`: the measurable structure
is only recorded for the algebraic wrappers `WithLp` and `PiLp`.  The
privacy-regime construction needs `Measurable` maps *into* `L¹(P₀)`: the histogram
input of `eq:finite-histogram-input` is a random element of the tangent space, and
`prop:finite-histogram-profile-release` pulls a profile kernel back along
`S ↦ rₙ • Hₙ(S)`.  This file supplies the missing structure.

Contents:

* the Borel σ-algebra on `Lp ℝ 1 μ`, its `BorelSpace` record, and the
  measurability of multiplication by a fixed scalar (continuous, hence
  measurable);
* the same `MeasurableConstSMul` record on the subtype `TangentL1 μ`, whose
  σ-algebra is the comap structure inherited from the ambient `L¹` space — the one
  used when measurability is proved by `Measurable.subtype_mk`.

Only the `ℝ`-valued `L¹` space is covered, which is the tangent space `E₀`; no
general `Lp E p μ` statement is claimed.

These are global orphan instances, since the classes have no instance to
override.  They do not fix more than the norm topology: if a future Mathlib
revision supplies its own `MeasurableSpace (Lp …)`, this file has to be
reconciled with it rather than silently shadow it.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The Borel σ-algebra of the norm topology on the scalar `L¹` space. -/
instance instMeasurableSpaceLp (μ : Measure X) : MeasurableSpace (Lp ℝ 1 μ) :=
  borel (Lp ℝ 1 μ)

/-- The instance above is the Borel structure by construction. -/
instance instBorelSpaceLp (μ : Measure X) : BorelSpace (Lp ℝ 1 μ) := ⟨rfl⟩

/-- Multiplication by a fixed scalar is continuous on `L¹`, hence measurable for
the Borel structure supplied above. -/
instance instMeasurableConstSMulLp (μ : Measure X) :
    MeasurableConstSMul ℝ (Lp ℝ 1 μ) :=
  ⟨fun c => (continuous_const_smul c).measurable⟩

/-- Multiplication by a fixed scalar preserves the centered tangent space and is
measurable for the σ-algebra inherited from the ambient `L¹` space. -/
instance instMeasurableConstSMulTangentL1 :
    MeasurableConstSMul ℝ (TangentL1 μ) :=
  ⟨fun c => by
    have hcoe : Measurable fun x : TangentL1 μ => (x : Lp ℝ 1 μ) := measurable_subtype_coe
    have hsmul : Measurable fun x : TangentL1 μ => c • (x : Lp ℝ 1 μ) :=
      (continuous_const_smul c).measurable.comp hcoe
    exact hsmul.subtype_mk (h := fun x => Submodule.smul_mem _ c x.property)⟩

end FormalDP
