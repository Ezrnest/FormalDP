import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Finite-dimensional real Euclidean spaces

The coordinate and Borel structures come from Mathlib's `WithLp` and `PiLp` instances.
This keeps measurable maps and probability laws compatible with `EuclideanSpace`.
-/

namespace FormalDP

/-- Real Euclidean space indexed by the first `p` natural numbers. -/
abbrev E (p : ℕ) := EuclideanSpace ℝ (Fin p)

end FormalDP
