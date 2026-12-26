import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace FormalDP

/-- The row-count contribution to the tracing master profile. -/
def vectorTracingValue (c₁ c₃ D q : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * max 0 (Real.log
    ((c₃ / (m : ℝ) + q) / (Real.exp (-c₁ * D / (m : ℝ) ^ 2) + q)))

/-- The capped logarithmic factor indexed by the relative additive allowance. -/
def vectorTracingLogCap (D q : ℝ) : ℝ :=
  if q = 0 then D else min D (1 + max 0 (Real.log (1 / q)))

private theorem tracing_log_lower {a b c t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hct : c ≤ 2 * Real.exp (-t)) :
    t + Real.log (a / 2) ≤ Real.log (b / c) := by
  have h₂ : (0 : ℝ) < 2 * Real.exp (-t) := by positivity
  have he : a / (2 * Real.exp (-t)) = Real.exp t * (a / 2) := by
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  rw [← Real.log_exp t, ← Real.log_mul (Real.exp_pos t).ne' (by positivity : a / 2 ≠ 0),
    ← he]
  apply Real.log_le_log (by positivity)
  exact (div_le_div_of_nonneg_left ha.le hc hct).trans
    (div_le_div_of_nonneg_right hab hc.le)

private theorem tracing_floor_choice {b₁ b₂ D A L : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hD : 0 < D) (hA : 0 < A) (hL : 1 ≤ L)
    (hD₂ : 2 ≤ b₂ * Real.sqrt D) (hSmallL : L < b₁ * D / 8) :
    let b := min 1 (min b₂ (Real.sqrt (b₁ / 2)))
    let v := min (Real.sqrt (D / L)) (A / L)
    ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) ≤ b₂ * Real.sqrt D ∧
      2 * L ≤ b₁ * D / (m : ℝ)^2 ∧
      (b / 2) * v ≤ m ∧ (m : ℝ) ≤ 2 * (1 + min (Real.sqrt D) A) := by
  intro b v
  have hLp : 0 < L := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hb1 : b ≤ 1 := min_le_left _ _
  have hb2 : b ≤ b₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hbS : b ≤ Real.sqrt (b₁ / 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hDL : D / L ≤ D := div_le_self hD.le hL
  have hAL : A / L ≤ A := div_le_self hA.le hL
  have hvs : v ≤ Real.sqrt (D / L) := min_le_left _ _
  have hvD : v ≤ Real.sqrt D := hvs.trans (Real.sqrt_le_sqrt hDL)
  have hvA : v ≤ A := (min_le_right _ _).trans hAL
  have hBv : 0 ≤ b * v := by positivity
  let m := max 2 ⌊b*v⌋₊
  have hm₂ : 2 ≤ m := le_max_left _ _
  have hm₂r : (2 : ℝ) ≤ m := by exact_mod_cast hm₂
  have hmplus : b * v < (m : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (by
      have h : (⌊b*v⌋₊ : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show ⌊b*v⌋₊ ≤ m from le_max_right _ _)
      linarith)
  have hmup : (m : ℝ) ≤ 2 * (1 + min (Real.sqrt D) A) := by
    have hh : b*v ≤ min (Real.sqrt D) A :=
      (mul_le_of_le_one_left hv.le hb1).trans (le_min hvD hvA)
    have he : (m : ℝ) = max 2 (⌊b*v⌋₊ : ℝ) := by simp [m, Nat.cast_max]
    rw [he]
    apply max_le
    · have : 0 ≤ min (Real.sqrt D) A := by positivity
      linarith
    · linarith [Nat.floor_le hBv, min_le_left (Real.sqrt D) A, show 0 ≤ min (Real.sqrt D) A by positivity]
  refine ⟨m, hm₂, ?_, ?_, ?_, hmup⟩
  · have he : (m : ℝ) = max 2 (⌊b*v⌋₊ : ℝ) := by simp [m, Nat.cast_max]
    rw [he]
    exact max_le hD₂ ((Nat.floor_le hBv).trans (mul_le_mul hb2 hvD hv.le hb₂.le))
  · rcases eq_or_lt_of_le hm₂ with he | hlt
    · rw [← he]
      norm_num
      linarith
    · have he : m = ⌊b*v⌋₊ := by dsimp [m] at hlt ⊢; omega
      have hmB : (m : ℝ) ≤ b * Real.sqrt (D / L) := by
        rw [he]
        exact (Nat.floor_le hBv).trans (mul_le_mul_of_nonneg_left hvs hb.le)
      have hBsq := (sq_le_sq₀ hb.le (Real.sqrt_nonneg _)).2 hbS
      rw [Real.sq_sqrt (by positivity : 0 ≤ b₁ / 2)] at hBsq
      have hMpos : (0 : ℝ) < m := by linarith
      have hmBS := (sq_le_sq₀ hMpos.le (by positivity)).2 hmB
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ D / L)] at hmBS
      have hBound := mul_le_mul_of_nonneg_right hBsq (by positivity : 0 ≤ D / L)
      have hMult := mul_le_mul_of_nonneg_left (hmBS.trans hBound) (show 0 ≤ 2 * L by positivity)
      have he' : 2 * L * (b₁ / 2 * (D / L)) = b₁ * D := by
        field_simp
      rw [he'] at hMult
      exact (le_div_iff₀ (sq_pos_of_pos hMpos)).2 hMult
  · nlinarith

private theorem tracing_small_L {b₁ b₂ b₃ D A L ω : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (hD : 0 < D) (hA : 0 < A) (hL : 1 ≤ L) (hω : 0 < ω)
    (hD₂ : 2 ≤ b₂ * Real.sqrt D) (hSmallL : L < b₁ * D / 8)
    (hcond : (1 + ω) * (Real.log (1 + min (Real.sqrt D) A) - Real.log (b₃/4)) ≤ L) :
    let b := min 1 (min b₂ (Real.sqrt (b₁ / 2)))
    ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) ≤ b₂ * Real.sqrt D ∧
      (b * (ω / (1 + ω)) / 4) *
        min A (Real.sqrt (D * vectorTracingLogCap D (Real.exp (-L)))) ≤
      vectorTracingValue b₁ b₃ D (Real.exp (-L)) m := by
  intro b
  let v := min (Real.sqrt (D / L)) (A / L)
  obtain ⟨m, hm₂, hmD, hmL, hmb, hmup⟩ :=
    tracing_floor_choice hb₁ hb₂ hD hA hL hD₂ hSmallL
  have hm₂r : (2 : ℝ) ≤ m := by exact_mod_cast hm₂
  have hm : (0 : ℝ) < m := by linarith
  let θ := ω / (1 + ω)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hLp : 0 < L := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hφ : Real.exp (-b₁ * D / (m : ℝ) ^ 2) ≤ Real.exp (-L) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_div]
    linarith
  have hLog := tracing_log_lower (a := b₃ / m) (b := b₃ / m + Real.exp (-L))
    (c := Real.exp (-b₁ * D / (m : ℝ) ^ 2) + Real.exp (-L)) (t := L)
    (by positivity) (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity) (by linarith)
  have hLogm := Real.log_le_log hm hmup
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 1 + min (Real.sqrt D) A ≠ 0)] at hLogm
  have hEq : Real.log (b₃ / (m : ℝ) / 2) =
      Real.log (b₃ / 4) + Real.log 2 - Real.log m := by
    rw [show b₃ / (m : ℝ) / 2 = (b₃ / 4 * 2) / (m : ℝ) by ring,
      Real.log_div (by positivity) hm.ne',
      Real.log_mul (by positivity) (by norm_num)]
  rw [hEq] at hLog
  have hh : Real.log (1 + min (Real.sqrt D) A) - Real.log (b₃ / 4) ≤ L / (1 + ω) :=
    (le_div_iff₀ (show 0 < 1 + ω by positivity)).2 (by simpa only [mul_comm (1 + ω)] using hcond)
  have hq : L / (1 + ω) + θ * L = L := by
    dsimp [θ]
    field_simp
  have hValue : (m : ℝ) * (θ * L) ≤ vectorTracingValue b₁ b₃ D (Real.exp (-L)) m := by
    unfold vectorTracingValue
    refine mul_le_mul_of_nonneg_left (le_max_of_le_right ?_) hm.le
    linarith
  have hJ : vectorTracingLogCap D (Real.exp (-L)) ≤ 2 * L := by
    unfold vectorTracingLogCap
    rw [ite_eq_right (Real.exp_ne_zero _), div_eq_mul_inv, one_mul, ← Real.exp_neg, neg_neg,
      Real.log_exp, max_eq_right hLp.le]
    exact (min_le_right _ _).trans (by linarith)
  have hs : Real.sqrt (D * vectorTracingLogCap D (Real.exp (-L))) ≤ 2 * Real.sqrt (D * L) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    have hJ₀ : 0 ≤ vectorTracingLogCap D (Real.exp (-L)) := by
      unfold vectorTracingLogCap
      split <;> positivity
    rw [Real.sq_sqrt (mul_nonneg hD.le hJ₀), mul_pow, Real.sq_sqrt (by positivity : 0 ≤ D * L)]
    nlinarith [mul_le_mul_of_nonneg_left hJ hD.le]
  have hLv : L * v = min (Real.sqrt (D * L)) A := by
    dsimp [v]
    rw [mul_min_of_nonneg _ _ hLp.le]
    congr 1
    · calc
        L * Real.sqrt (D / L) = Real.sqrt (L^2) * Real.sqrt (D / L) := by
          rw [Real.sqrt_sq hLp.le]
        _ = Real.sqrt (L^2 * (D / L)) := (Real.sqrt_mul (sq_nonneg L) _).symm
        _ = Real.sqrt (D * L) := by congr 1; field_simp
    · field_simp
  have hMin : min A (Real.sqrt (D * vectorTracingLogCap D (Real.exp (-L)))) ≤ 2 * (L * v) := by
    rw [hLv, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact le_min ((min_le_right _ _).trans hs) ((min_le_left _ _).trans (by linarith))
  refine ⟨m, hm₂, hmD, ?_⟩
  calc
    _ ≤ (b * θ / 4) * (2 * (L * v)) := mul_le_mul_of_nonneg_left hMin (by positivity)
    _ = ((b / 2) * v) * (θ * L) := by ring
    _ ≤ (m : ℝ) * (θ * L) := mul_le_mul_of_nonneg_right hmb (by positivity)
    _ ≤ _ := hValue

private theorem tracing_large_L {b₁ b₂ b₃ D A q : ℝ}
    (hb₁ : 0 < b₁) (hb₃ : 0 < b₃) (hD : 0 < D) (hq : 0 ≤ q)
    (hD₂ : 2 ≤ b₂ * Real.sqrt D)
    (hqL : q ≤ Real.exp (-(b₁ / 8 * D)))
    (hDL : -Real.log (b₃ / 4) ≤ (b₁ / 8) * D / 2) :
    ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) ≤ b₂ * Real.sqrt D ∧
      (b₁ / 8) * min A (Real.sqrt (D * vectorTracingLogCap D q)) ≤
        vectorTracingValue b₁ b₃ D q m := by
  refine ⟨2, le_rfl, by exact_mod_cast hD₂, ?_⟩
  have hE : Real.exp (-b₁ * D / 2^2) ≤ Real.exp (-((b₁ / 8) * D)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hb₁.le hD.le]
  have hLog := tracing_log_lower (a := b₃ / 2) (b := b₃ / 2 + q)
    (c := Real.exp (-b₁ * D / 2^2) + q) (t := (b₁ / 8) * D)
    (by positivity) (le_add_of_nonneg_right hq) (by positivity) (by linarith only [hE, hqL])
  have hDiv : b₃ / 2 / 2 = b₃ / 4 := by ring
  rw [hDiv] at hLog
  have hJ : vectorTracingLogCap D q ≤ D := by
    unfold vectorTracingLogCap
    split
    · exact le_rfl
    · exact min_le_left _ _
  have hMin : min A (Real.sqrt (D * vectorTracingLogCap D q)) ≤ D :=
    (min_le_right _ _).trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJ hD.le)).trans_eq
      (by rw [← sq, Real.sqrt_sq hD.le]))
  unfold vectorTracingValue
  change _ ≤ (2 : ℝ) * max 0 (Real.log ((b₃ / 2 + q) / (Real.exp (-b₁ * D / 2^2) + q)))
  calc
    _ ≤ (b₁ / 8) * D := mul_le_mul_of_nonneg_left hMin (by positivity)
    _ ≤ 2 * Real.log ((b₃ / 2 + q) / (Real.exp (-b₁ * D / 2 ^ 2) + q)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

/-- The master tracing profile with the zero value at an empty index set. -/
def vectorTracingMasterProfile (b₁ b₂ b₃ D q : ℝ) : ℝ :=
  sSup (insert 0 (vectorTracingValue b₁ b₃ D q '' (↑(Finset.Icc 2 ⌊b₂ * Real.sqrt D⌋₊) : Set ℕ)))

private theorem vectorTracingValue_le_master {b₁ b₂ b₃ D q : ℝ} {m : ℕ}
    (hm₂ : 2 ≤ m) (hmD : (m : ℝ) ≤ b₂ * Real.sqrt D) :
    vectorTracingValue b₁ b₃ D q m ≤ vectorTracingMasterProfile b₁ b₂ b₃ D q := by
  apply le_csSup
  · exact ((Finset.finite_toSet _).image _).insert _ |>.bddAbove
  · apply Set.mem_insert_of_mem
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm₂, (Nat.le_floor_iff' (by omega)).mpr hmD⟩, rfl⟩

/-- Numerical comparison for the tracing master profile under the small
relative additive allowance. The dimension threshold depends
only on the fixed code constants. -/
theorem vectorTracingMasterProfile_meaningful_defect
    {b₁ b₂ b₃ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) :
    ∃ d₀ : ℕ, ∀ ω : ℝ, 0 < ω →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (d : ℕ) (A q : ℝ), d₀ ≤ d → 0 < A → 0 ≤ q →
    q ≤ c * (1 + min (Real.sqrt (d : ℝ)) A) ^ (-(1+ω)) →
    C * min 1 ((d : ℝ) * vectorTracingLogCap d q / A^2) ≤
      min 1 (vectorTracingMasterProfile b₁ b₂ b₃ d q ^ 2 / A^2) := by
  let α := b₁ / 8
  let D₀ := max 1 (max ((2 / b₂)^2) (2 * max 0 (-Real.log (b₃ / 4)) / α))
  let d₀ := ⌈D₀⌉₊
  have hα : 0 < α := by dsimp [α]; positivity
  have hD₀ : 1 ≤ D₀ := le_max_left _ _
  refine ⟨d₀, fun ω hω => ?_⟩
  let b := min 1 (min b₂ (Real.sqrt (b₁ / 2)))
  let K := min 1 (min α (b * (ω / (1 + ω)) / 4))
  let X := max 1 ((1+ω) * max 0 (-Real.log (b₃ / 4)))
  have hK : 0 < K := by dsimp [K, b]; positivity
  have hK₁ : K ≤ 1 := min_le_left _ _
  refine ⟨Real.exp (-X), K^2, Real.exp_pos _, sq_pos_of_pos hK, ?_⟩
  intro d A q hd hA hq hcond
  let D : ℝ := d
  have hdcast : (d₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hDD : D₀ ≤ D := (Nat.le_ceil D₀).trans hdcast
  have hD : 0 < D := by linarith [hD₀, hDD]
  have hD₂ : 2 ≤ b₂ * Real.sqrt D := by
    have h : (2 / b₂)^2 ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hDD
    have hs : 2 / b₂ ≤ Real.sqrt D := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rwa [Real.sq_sqrt hD.le]
    exact (div_le_iff₀ hb₂).mp hs |>.trans_eq (mul_comm _ _)
  have hDL : -Real.log (b₃ / 4) ≤ α * D / 2 := by
    have h : 2 * max 0 (-Real.log (b₃ / 4)) / α ≤ D :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hDD
    have h' := (div_le_iff₀ hα).mp h
    linarith [le_max_right (0 : ℝ) (-Real.log (b₃ / 4))]
  have hJ₀ : 0 ≤ vectorTracingLogCap D q := by
    unfold vectorTracingLogCap
    split <;> positivity
  let S := min A (Real.sqrt (D * vectorTracingLogCap D q))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hProfile : K * S ≤ vectorTracingMasterProfile b₁ b₂ b₃ D q := by
    by_cases hsmall : q ≤ Real.exp (-(α * D))
    · obtain ⟨m, hm₂, hmD, hm⟩ := tracing_large_L hb₁ hb₃ hD hq hD₂ hsmall hDL (A := A)
      have hKα : K ≤ α := (min_le_right _ _).trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right hKα hS).trans (hm.trans (vectorTracingValue_le_master hm₂ hmD))
    · have hqP : 0 < q := (Real.exp_pos _).trans_le (le_of_not_ge hsmall)
      let L := -Real.log q
      have hBase : 0 < 1 + min (Real.sqrt D) A := by positivity
      have hlog := Real.log_le_log hqP hcond
      rw [Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hBase _).ne',
        Real.log_exp, Real.log_rpow hBase] at hlog
      have hBaseLog : 0 ≤ Real.log (1 + min (Real.sqrt D) A) :=
        Real.log_nonneg (by
          have h : 0 ≤ min (Real.sqrt D) A := by positivity
          linarith)
      have hL : 1 ≤ L := by
        have hX₁ : 1 ≤ X := le_max_left _ _
        have hz := mul_nonneg (show 0 ≤ 1 + ω by positivity) hBaseLog
        linarith only [show L = -Real.log q from rfl, hlog, hX₁, hz]
      have hSmallL : L < b₁ * D / 8 := by
        have hqE : Real.exp (-L) = q := by simp [L, Real.exp_log hqP]
        have hh : Real.exp (-(α * D)) < Real.exp (-L) := by rw [hqE]; exact lt_of_not_ge hsmall
        have hh' := Real.exp_lt_exp.mp hh
        dsimp [α] at hh'
        linarith only [hh']
      have hcond' : (1 + ω) * (Real.log (1 + min (Real.sqrt D) A) - Real.log (b₃/4)) ≤ L := by
        have hX := (mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (-Real.log (b₃/4)))
          (show 0 ≤ 1 + ω by positivity)).trans (le_max_right (1 : ℝ) _)
        linarith only [show L = -Real.log q from rfl, hlog, hX]
      obtain ⟨m, hm₂, hmD, hm⟩ := tracing_small_L hb₁ hb₂ hb₃ hD hA hL hω hD₂ hSmallL hcond'
      have hqE : Real.exp (-L) = q := by simp [L, Real.exp_log hqP]
      rw [hqE] at hm
      have hKC : K ≤ b * (ω / (1 + ω)) / 4 :=
        (min_le_right _ _).trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right hKC hS).trans (hm.trans (vectorTracingValue_le_master hm₂ hmD))
  have hG : 0 ≤ vectorTracingMasterProfile b₁ b₂ b₃ D q :=
    (mul_nonneg hK.le hS).trans hProfile
  have hsq := (sq_le_sq₀ (mul_nonneg hK.le hS) hG).mpr hProfile
  have hSsq : S^2 = min (A^2) (D * vectorTracingLogCap D q) := by
    dsimp [S]
    by_cases hh : A ≤ Real.sqrt (D * vectorTracingLogCap D q)
    · rw [min_eq_left hh, min_eq_left]
      simpa only [Real.sq_sqrt (mul_nonneg hD.le hJ₀)] using
        (sq_le_sq₀ hA.le (Real.sqrt_nonneg _)).mpr hh
    · have hm := (sq_le_sq₀ (Real.sqrt_nonneg _) hA.le).mpr (le_of_not_ge hh)
      rw [Real.sq_sqrt (mul_nonneg hD.le hJ₀)] at hm
      rw [min_eq_right (le_of_not_ge hh), min_eq_right hm, Real.sq_sqrt (mul_nonneg hD.le hJ₀)]
  have hB : S^2 / A^2 = min 1 (D * vectorTracingLogCap D q / A^2) := by
    rw [hSsq, div_eq_mul_inv, min_mul_of_nonneg _ _ (by positivity)]
    rw [div_eq_mul_inv, mul_inv_cancel₀ (by positivity : A^2 ≠ 0)]
  change K^2 * min 1 (D * vectorTracingLogCap D q / A^2) ≤ min 1 _
  rw [← hB]
  refine le_min ?_ ?_
  · exact (mul_le_of_le_one_right (sq_nonneg K) (by rw [hB]; exact min_le_left _ _)).trans
      (by nlinarith [sq_nonneg K, mul_nonneg hK.le (sub_nonneg.mpr hK₁)])
  · rw [← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right hsq (sq_nonneg A)

/-- The pure-budget master-profile comparison has a universal constant
once the code constants are fixed. -/
theorem vectorTracingMasterProfile_pure
    {b₁ b₂ b₃ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) :
    ∃ d₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (A : ℝ), d₀ ≤ d → 0 < A →
      C * min 1 ((d : ℝ)^2 / A^2) ≤
        min 1 (vectorTracingMasterProfile b₁ b₂ b₃ d 0 ^ 2 / A^2) := by
  obtain ⟨d₀, h⟩ := vectorTracingMasterProfile_meaningful_defect hb₁ hb₂ hb₃
  obtain ⟨c, C, hc, hC, h⟩ := h 1 zero_lt_one
  refine ⟨d₀, C, hC, fun d A hd hA => ?_⟩
  have hb : 0 ≤ c * (1 + min (Real.sqrt (d : ℝ)) A) ^ (-(1 + (1 : ℝ))) := by positivity
  simpa [vectorTracingLogCap, pow_two] using h d A 0 hd hA le_rfl hb

end FormalDP
