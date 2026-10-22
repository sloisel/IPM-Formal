module

public import Formal.Barriers

/-!
# The averaged Hessian on a segment

`W̄ = ∫₀¹ ∇²F(u + τ h) dτ` is symmetric, satisfies `∇F(u + h) - ∇F(u) = W̄ h`, and, when `‖h‖_u ≤ r
< 1`, compares with `∇²F(u)` within the factors `(1 - r)^{±2}` (proof of Lemma `l:distance`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Set

namespace IPM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → ℝ} {ϑ : ℝ}

/-- The averaged Hessian `∫₀¹ ∇²F(u + τ h) dτ` on the segment from `u` to `u + h`. -/
def avgHess (F : E → ℝ) (u h : E) : E →L[ℝ] E := ∫ τ in (0 : ℝ)..1, hessOp F (u + τ • h)

/-- The segment from `u` to `u + h` lies in `int K` when `‖h‖_u < 1`. -/
lemma segment_mem (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u h : E}
    (hu : u ∈ interior K) {r : ℝ} (hr : localNorm F u h ≤ r) (hr1 : r < 1) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : u + τ • h ∈ interior K := by
  have hn : localNorm F u (τ • h) ≤ r := by
    rw [localNorm_smul, abs_of_nonneg hτ.1]
    calc τ * localNorm F u h ≤ 1 * localNorm F u h :=
          mul_le_mul_of_nonneg_right hτ.2 (wNorm_nonneg _ _)
      _ ≤ r := by linarith
  exact (barrier_dikin hK hF hu (by linarith)).1

lemma continuousOn_hessOp_segment (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u h : E}
    (hu : u ∈ interior K) {r : ℝ} (hr : localNorm F u h ≤ r) (hr1 : r < 1) :
    ContinuousOn (fun τ : ℝ => hessOp F (u + τ • h)) (Icc 0 1) :=
  (continuousOn_hessOp isOpen_interior hF.contDiff).comp
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    fun _ hτ => segment_mem hK hF hu hr hr1 hτ

/-- `⟨W̄ v, w⟩ = ∫₀¹ ⟨∇²F(u + τ h) v, w⟩ dτ`. -/
lemma inner_avgHess (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u h : E}
    (hu : u ∈ interior K) {r : ℝ} (hr : localNorm F u h ≤ r) (hr1 : r < 1) (v w : E) :
    inner ℝ (avgHess F u h v) w = ∫ τ in (0 : ℝ)..1, inner ℝ (hessOp F (u + τ • h) v) w := by
  have hc := continuousOn_hessOp_segment hK hF hu hr hr1
  have hi : IntervalIntegrable (fun τ : ℝ => hessOp F (u + τ • h)) volume 0 1 :=
    hc.intervalIntegrable_of_Icc zero_le_one
  have hcv : ContinuousOn (fun τ : ℝ => hessOp F (u + τ • h) v) (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ E v).continuous.comp_continuousOn hc
  have hiv : IntervalIntegrable (fun τ : ℝ => hessOp F (u + τ • h) v) volume 0 1 :=
    hcv.intervalIntegrable_of_Icc zero_le_one
  have hcomm := (innerSL ℝ w).intervalIntegral_comp_comm hiv
  simp only [innerSL_apply_apply] at hcomm
  rw [avgHess, ContinuousLinearMap.intervalIntegral_apply hi v, real_inner_comm, ← hcomm]
  exact intervalIntegral.integral_congr fun τ _ => real_inner_comm _ _

/-- **The averaged Hessian.**  For `‖h‖_u ≤ r < 1`: `∇F(u + h) - ∇F(u) = W̄ h`, `W̄` is symmetric,
and `(1 - r)² ∇²F(u) ⪯ W̄ ⪯ (1 - r)⁻² ∇²F(u)`. -/
theorem avgHess_props (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u h : E}
    (hu : u ∈ interior K) {r : ℝ} (hr : localNorm F u h ≤ r) (hr1 : r < 1) :
    gradient F (u + h) - gradient F u = avgHess F u h h ∧
      (∀ v w, inner ℝ (avgHess F u h v) w = inner ℝ (avgHess F u h w) v) ∧
      ∀ v, (1 - r) ^ 2 * hess F u v ≤ inner ℝ (avgHess F u h v) v ∧
        inner ℝ (avgHess F u h v) v ≤ hess F u v / (1 - r) ^ 2 := by
  have hU : IsOpen (interior K) := isOpen_interior
  have hseg := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) => segment_mem hK hF hu hr hr1 hτ
  have hc := continuousOn_hessOp_segment hK hF hu hr hr1
  -- continuity of the scalar integrands
  have hcs : ∀ v w, ContinuousOn (fun τ : ℝ => inner ℝ (hessOp F (u + τ • h) v) w) (Icc 0 1) :=
    fun v w => ((ContinuousLinearMap.apply ℝ E v).continuous.comp_continuousOn hc).inner
      continuousOn_const
  have his : ∀ v w, IntervalIntegrable (fun τ : ℝ => inner ℝ (hessOp F (u + τ • h) v) w)
      volume 0 1 := fun v w => (hcs v w).intervalIntegrable_of_Icc zero_le_one
  have hr0 : 0 ≤ r := (wNorm_nonneg _ _).trans hr
  refine ⟨?_, fun v w => ?_, fun v => ?_⟩
  · -- the fundamental theorem of calculus along the segment
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_sub_left, inner_avgHess hK hF hu hr hr1]
    have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => inner ℝ (gradient F (u + s • h)) w)
        (inner ℝ (hessOp F (u + τ • h) h) w) τ := fun τ hτ => by
      rw [uIcc_of_le zero_le_one] at hτ
      exact hasDerivAt_line_grad hU hF.contDiff w (hseg τ hτ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (his h w)]
    simp
  · rw [inner_avgHess hK hF hu hr hr1, inner_avgHess hK hF hu hr hr1]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le zero_le_one] at hτ
    exact hessOp_symm' hU hF.contDiff (hseg τ hτ) v w
  · have hq : 0 ≤ hess F u v := barrier_hess_nonneg hF hu v
    have hpt : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - r) ^ 2 * hess F u v ≤
        inner ℝ (hessOp F (u + τ • h) v) v ∧
        inner ℝ (hessOp F (u + τ • h) v) v ≤ hess F u v / (1 - r) ^ 2 := by
      intro τ hτ
      have hn : localNorm F u (τ • h) ≤ r := by
        rw [localNorm_smul, abs_of_nonneg hτ.1]
        calc τ * localNorm F u h ≤ 1 * localNorm F u h :=
              mul_le_mul_of_nonneg_right hτ.2 (wNorm_nonneg _ _)
          _ ≤ r := by linarith
      have hn0 : 0 ≤ localNorm F u (τ • h) := wNorm_nonneg _ _
      obtain ⟨-, hH, -, -⟩ := barrier_dikin hK hF hu (lt_of_le_of_lt hn hr1)
      obtain ⟨h1, h2⟩ := hH v
      have e1 : (1 - r) ^ 2 ≤ (1 - localNorm F u (τ • h)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      exact ⟨(mul_le_mul_of_nonneg_right e1 hq).trans h1,
        h2.trans (div_le_div_of_nonneg_left hq (pow_pos (by linarith) 2) e1)⟩
    rw [inner_avgHess hK hF hu hr hr1]
    constructor
    · calc (1 - r) ^ 2 * hess F u v = ∫ τ in (0 : ℝ)..1, (1 - r) ^ 2 * hess F u v := by simp
        _ ≤ ∫ τ in (0 : ℝ)..1, inner ℝ (hessOp F (u + τ • h) v) v :=
          intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const (his v v)
            fun τ hτ => (hpt τ hτ).1
    · calc ∫ τ in (0 : ℝ)..1, inner ℝ (hessOp F (u + τ • h) v) v
          ≤ ∫ τ in (0 : ℝ)..1, hess F u v / (1 - r) ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one (his v v) intervalIntegrable_const
            fun τ hτ => (hpt τ hτ).2
        _ = hess F u v / (1 - r) ^ 2 := by simp

/-- The averaged Hessian is positive definite. -/
lemma avgHess_posDef (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u h : E}
    (hu : u ∈ interior K) {r : ℝ} (hr : localNorm F u h ≤ r) (hr1 : r < 1) :
    IsPosDef (avgHess F u h) := by
  obtain ⟨-, hs, hb⟩ := avgHess_props hK hF hu hr hr1
  refine ⟨fun v w => (hs v w).trans (real_inner_comm _ _), fun v hv => ?_⟩
  have h1 := (hb v).1
  have h2 := barrier_hess_pos hF hu hv
  have hr0 : 0 ≤ r := (wNorm_nonneg _ _).trans hr
  have : 0 < (1 - r) ^ 2 := pow_pos (by linarith) 2
  exact lt_of_lt_of_le (mul_pos this h2) h1

end IPM
