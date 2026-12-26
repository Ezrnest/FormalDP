import FormalDP.Papers.PreciseEfficiency.Applications.BinomialDPCount

/-!
# Full conditional-noise families in the Binomial count experiment

`eq:binomial-conditional-profile` is imposed on every pair of ancillary
coordinates and every scalar shift. A Borel probability kernel on the ancillary
space reconstructs an actual equivariant kernel on the full count space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP

/-- The source norm `q(Ba+D(s-r))`, expressed through the already verified
inverse coordinates of the full zero-sum count space. -/
def binomialDPConditionalDistance (r s : E 2) (a : ℝ) : ℝ :=
  ‖binomialDPCountFromCoordinates (WithLp.toLp 2 ![a, s 0-r 0, s 1-r 1])‖

theorem binomialDPCount_dist_coordinates (r s : E 2) (u v : ℝ) :
    dist (binomialDPCountFromCoordinates (WithLp.toLp 2 ![u,r 0,r 1]))
      (binomialDPCountFromCoordinates (WithLp.toLp 2 ![v,s 0,s 1])) =
        binomialDPConditionalDistance r s (v-u) := by
  change dist (binomialDPCountCoordinateEquiv.symm (WithLp.toLp 2 ![u,r 0,r 1]))
    (binomialDPCountCoordinateEquiv.symm (WithLp.toLp 2 ![v,s 0,s 1])) = _
  rw [dist_eq_norm', ← map_sub]
  congr 2

/-- Exact conditional profile inequalities. The translated event is `A-a`,
written as the preimage under addition of a. -/
def BinomialDPConditionalFeasible (κ : ℝ) (μ : Kernel (E 2) ℝ) : Prop :=
  ∀ (r s : E 2) (a : ℝ) (A : Set ℝ), MeasurableSet A →
    μ r A ≤ profileFactor κ (binomialDPConditionalDistance r s a) *
      μ s ((fun z : ℝ => a+z) ⁻¹' A) +
        profileDefect κ (binomialDPConditionalDistance r s a)

/-- Add the effective coordinate to the conditional residual noise. -/
def binomialDPConditionalKernel (μ : Kernel (E 2) ℝ) :
    Kernel (CountChannelCentered (Option (Fin 3))) ℝ :=
  ((Kernel.deterministic (fun x => binomialDPCountCoordinates x 0)
    ((show Measurable (fun v : E 3 => v 0) by fun_prop).comp binomialDPCountCoordinates.measurable)) ×ₖ
    μ.comap (fun x => WithLp.toLp 2 ![binomialDPCountCoordinates x 1,
      binomialDPCountCoordinates x 2])
      ((show Measurable (fun v : E 3 => WithLp.toLp 2 ![v 1,v 2]) by fun_prop).comp
        binomialDPCountCoordinates.measurable)).map (fun p : ℝ × ℝ => p.1+p.2)

instance binomialDPConditionalKernel_markov (μ : Kernel (E 2) ℝ) [IsMarkovKernel μ] :
    IsMarkovKernel (binomialDPConditionalKernel μ) := by
  unfold binomialDPConditionalKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp] theorem binomialDPConditionalKernel_apply
    (μ : Kernel (E 2) ℝ) [IsSFiniteKernel μ] (r : E 2) (u : ℝ) :
    binomialDPConditionalKernel μ
      (binomialDPCountFromCoordinates (WithLp.toLp 2 ![u,r 0,r 1])) =
        (μ r).map (fun z : ℝ => u+z) := by
  have hr : WithLp.toLp 2 ![r 0,r 1] = r := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  rw [binomialDPConditionalKernel, Kernel.map_apply _ (by fun_prop),
    Kernel.prod_apply, Kernel.deterministic_apply
      (show Measurable (fun x => binomialDPCountCoordinates x 0) from
        (show Measurable (fun v : E 3 => v 0) by fun_prop).comp
          binomialDPCountCoordinates.measurable), Kernel.comap_apply,
    binomialDPCountCoordinates_from]
  change Measure.map (fun p : ℝ × ℝ => p.1+p.2)
    ((Measure.dirac u).prod (μ (WithLp.toLp 2 ![r 0,r 1]))) = _
  rw [hr, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The conditional inequalities are exactly full-input feasibility of the
reconstructed kernel; neither auxiliary coordinate is omitted. -/
theorem binomialDPConditionalKernel_profile_iff
    (κ : ℝ) (μ : Kernel (E 2) ℝ) [IsMarkovKernel μ] :
    (∀ x y A, MeasurableSet A →
      binomialDPConditionalKernel μ x A ≤ profileFactor κ (dist x y) *
        binomialDPConditionalKernel μ y A + profileDefect κ (dist x y)) ↔
      BinomialDPConditionalFeasible κ μ := by
  constructor
  · intro hp r s a A hA
    have h := hp
      (binomialDPCountFromCoordinates (WithLp.toLp 2 ![0,r 0,r 1]))
      (binomialDPCountFromCoordinates (WithLp.toLp 2 ![a,s 0,s 1])) A hA
    simpa only [binomialDPConditionalKernel_apply, zero_add, Measure.map_id',
      binomialDPCount_dist_coordinates, sub_zero, Measure.map_apply (show Measurable (fun z : ℝ => a+z) by fun_prop) hA] using h
  · intro hp x y A hA
    let cx := binomialDPCountCoordinates x
    let cy := binomialDPCountCoordinates y
    let r : E 2 := WithLp.toLp 2 ![cx 1,cx 2]
    let s : E 2 := WithLp.toLp 2 ![cy 1,cy 2]
    have hx : x = binomialDPCountFromCoordinates (WithLp.toLp 2 ![cx 0,r 0,r 1]) := by
      rw [← binomialDPCountFrom_coordinates x]
      congr 1
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    have hy : y = binomialDPCountFromCoordinates (WithLp.toLp 2 ![cy 0,s 0,s 1]) := by
      rw [← binomialDPCountFrom_coordinates y]
      congr 1
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    have h := hp r s (cy 0-cx 0) ((fun z : ℝ => cx 0+z) ⁻¹' A)
      (hA.preimage (by fun_prop))
    have hs : (fun z : ℝ => cy 0-cx 0+z) ⁻¹' ((fun z : ℝ => cx 0+z) ⁻¹' A) =
        (fun z : ℝ => cy 0+z) ⁻¹' A := by
      ext z
      change (cx 0+(cy 0-cx 0+z) ∈ A) ↔ cy 0+z ∈ A
      rw [show cx 0+(cy 0-cx 0+z) = cy 0+z by ring]
    rw [hs] at h
    rw [hx, hy, binomialDPConditionalKernel_apply, binomialDPConditionalKernel_apply,
      Measure.map_apply (by fun_prop) hA, Measure.map_apply (by fun_prop) hA,
      binomialDPCount_dist_coordinates]
    exact h

/-- Every Borel probability family satisfying the source conditional profile
is admitted, with no moment, symmetry, or centering restriction. -/
structure BinomialDPConditionalNoise (κ : ℝ) where
  kernel : Kernel (E 2) ℝ
  markov : IsMarkovKernel kernel
  feasible : BinomialDPConditionalFeasible κ kernel

attribute [instance] BinomialDPConditionalNoise.markov

/-- Reconstruct the actual full-input feasible kernel from a conditional family. -/
def BinomialDPConditionalNoise.toProfile {κ : ℝ} (N : BinomialDPConditionalNoise κ) :
    ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ where
  kernel := binomialDPConditionalKernel N.kernel
  markov := inferInstance
  profile := (binomialDPConditionalKernel_profile_iff κ N.kernel).mpr N.feasible

@[simp] theorem BinomialDPConditionalNoise.toProfile_apply {κ : ℝ}
    (N : BinomialDPConditionalNoise κ) (r : E 2) (u : ℝ) :
    N.toProfile.kernel (binomialDPCountFromCoordinates (WithLp.toLp 2 ![u,r 0,r 1])) =
      (N.kernel r).map (fun z : ℝ => u+z) := binomialDPConditionalKernel_apply _ _ _

@[simp] theorem BinomialDPConditionalNoise.residualLaw {κ : ℝ}
    (N : BinomialDPConditionalNoise κ) (r : E 2) :
    binomialDPCountResidualLaw N.toProfile r = N.kernel r := by
  simp [binomialDPCountResidualLaw]

theorem BinomialDPConditionalNoise.equivariant {κ : ℝ} (N : BinomialDPConditionalNoise κ) :
    BinomialDPCountEquivariant N.toProfile := by
  intro r u
  simp

/-- The residual laws of any equivariant profile form a Borel conditional
family satisfying the exact source inequalities. -/
def binomialDPCountConditionalNoise {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (hK : BinomialDPCountEquivariant K) : BinomialDPConditionalNoise κ where
  kernel := K.kernel.comap
    (fun r : E 2 => binomialDPCountFromCoordinates (WithLp.toLp 2 ![0,r 0,r 1]))
    (binomialDPCountCoordinateEquiv.symm.continuous.measurable.comp (by fun_prop))
  markov := ⟨fun _ => K.markov.isProbabilityMeasure _⟩
  feasible := by
    intro r s a A hA
    have h := K.profile
      (binomialDPCountFromCoordinates (WithLp.toLp 2 ![0,r 0,r 1]))
      (binomialDPCountFromCoordinates (WithLp.toLp 2 ![a,s 0,s 1])) A hA
    rw [hK s a, Measure.map_apply (by fun_prop) hA,
      binomialDPCount_dist_coordinates, sub_zero] at h
    exact h

@[simp] theorem binomialDPCountConditionalNoise_apply {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (hK : BinomialDPCountEquivariant K) (r : E 2) :
    (binomialDPCountConditionalNoise K hK).kernel r = binomialDPCountResidualLaw K r := rfl

/-- Extracting and reconstructing retains the original kernel on every input. -/
theorem binomialDPCountConditionalNoise_reconstruct {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin 3))) ℝ)
    (hK : BinomialDPCountEquivariant K) :
    (binomialDPCountConditionalNoise K hK).toProfile.kernel = K.kernel := by
  apply Kernel.ext
  intro x
  let c := binomialDPCountCoordinates x
  have hc : WithLp.toLp 2 ![c 0,c 1,c 2] = c := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have h := (binomialDPCountConditionalNoise K hK).toProfile_apply
    (WithLp.toLp 2 ![c 1,c 2]) (c 0)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc, c,
    binomialDPCountFrom_coordinates, binomialDPCountConditionalNoise_apply] at h
  rw [h]
  have hk := hK (WithLp.toLp 2 ![c 1,c 2]) (c 0)
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hc, c,
    binomialDPCountFrom_coordinates] using hk.symm

/-- Reconstruction followed by extraction also retains the original family. -/
@[simp] theorem BinomialDPConditionalNoise.extract_toProfile {κ : ℝ}
    (N : BinomialDPConditionalNoise κ) :
    (binomialDPCountConditionalNoise N.toProfile N.equivariant).kernel = N.kernel := by
  apply Kernel.ext
  intro r
  simp

/-- The conditional family inherits the full profile TV modulus, including
both privacy endpoints. -/
theorem BinomialDPConditionalNoise.probabilityTV_le {κ : ℝ}
    (N : BinomialDPConditionalNoise κ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (r s : E 2) :
    probabilityTV (N.kernel r) (N.kernel s) ≤
      ENNReal.ofReal (dpProfileOmega κ (binomialDPConditionalDistance r s 0)) := by
  have ht := N.toProfile.probabilityTV_le_profileOmega hκ hκ1
    (binomialDPCountFromCoordinates (WithLp.toLp 2 ![0,r 0,r 1]))
    (binomialDPCountFromCoordinates (WithLp.toLp 2 ![0,s 0,s 1]))
  simpa only [N.toProfile_apply, zero_add, Measure.map_id',
    binomialDPCount_dist_coordinates, sub_self] using ht

/-- TV continuity follows from feasibility; it is not an extra restriction
on the Borel families in the source variational problem. -/
theorem BinomialDPConditionalNoise.probabilityTV_tendsto_zero {κ : ℝ}
    (N : BinomialDPConditionalNoise κ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (r : E 2) :
    Tendsto (fun s : E 2 => probabilityTV (N.kernel s) (N.kernel r)) (𝓝 r) (𝓝 0) := by
  let f : E 2 → CountChannelCentered (Option (Fin 3)) := fun s =>
    binomialDPCountFromCoordinates (WithLp.toLp 2 ![0,s 0,s 1])
  have hf : Continuous f := binomialDPCountCoordinateEquiv.symm.continuous.comp (by fun_prop)
  have hw : Tendsto (fun s => ENNReal.ofReal (dpProfileOmega κ (dist (f s) (f r))))
      (𝓝 r) (𝓝 0) := by
    simpa [Function.comp_def, dpProfileOmega, dpProfilePhi_zero] using
      (ENNReal.continuous_ofReal.comp ((dpProfileOmega_continuous κ).comp
        (hf.dist (show Continuous (fun _ : E 2 => f r) from continuous_const)))).tendsto r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw (fun _ => bot_le)
  intro s
  simpa only [f, binomialDPCount_dist_coordinates, sub_self] using
    N.probabilityTV_le hκ hκ1 s r

end FormalDP
