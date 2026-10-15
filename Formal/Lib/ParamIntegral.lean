module

public import Mathlib

/-!
# Smoothness of integrals depending on a parameter

If `Φ` is `Cⁿ` on an open set `W ⊆ E × ℝ` containing `V × [0, 1]`, with `E` finite-dimensional and
`V` open, then `x ↦ ∫₀¹ Φ(x, τ) dτ` is `Cⁿ` on `V`, with derivative `∫₀¹ ∂ₓΦ(x, τ) dτ`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Filter Topology Set MeasureTheory Metric
open scoped Interval

namespace IPM

universe u

section ParamIntegral

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed ball around `x₀` times `[0, 1]` inside an open neighborhood of `{x₀} × [0, 1]`. -/
lemma exists_closedBall_prod_subset {W : Set (E × ℝ)} (hW : IsOpen W) {x₀ : E}
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, (x₀, τ) ∈ W) :
    ∃ r > 0, closedBall x₀ r ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
  obtain ⟨u, v, hu, hv, hxu, htv, huv⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x₀))
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)) hW (by
      rintro ⟨x, τ⟩ ⟨hx, hτ⟩
      obtain rfl : x = x₀ := hx
      exact h τ hτ)
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 hu x₀ (hxu rfl)
  refine ⟨r / 2, by positivity, ?_⟩
  rintro ⟨x, τ⟩ ⟨hx, hτ⟩
  exact huv ⟨hru (Metric.closedBall_subset_ball (by linarith) hx), htv hτ⟩

lemma uIoc_zero_one_subset : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
  rw [uIoc_of_le zero_le_one]
  exact Ioc_subset_Icc_self

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Continuity of the parametric integral.** -/
lemma continuousOn_integral_param {Φ : E → ℝ → F} {W : Set (E × ℝ)} (hW : IsOpen W)
    (hΦ : ContinuousOn (Function.uncurry Φ) W) {V : Set E}
    (hVW : ∀ x ∈ V, ∀ τ ∈ Icc (0 : ℝ) 1, (x, τ) ∈ W) :
    ContinuousOn (fun x => ∫ τ in (0 : ℝ)..1, Φ x τ) V := by
  intro x₀ hx₀
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_prod_subset hW (hVW x₀ hx₀)
  have hK : IsCompact (closedBall x₀ r ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ r).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hΦ.mono hsub)
  have hslice : ∀ x ∈ closedBall x₀ r, ContinuousOn (Φ x) (Icc 0 1) := fun x hx =>
    (hΦ.mono hsub).comp (continuousOn_const.prodMk continuousOn_id) (fun τ hτ => ⟨hx, hτ⟩)
  refine (intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M) ?_ ?_
    intervalIntegrable_const ?_).continuousWithinAt
  · filter_upwards [Metric.closedBall_mem_nhds x₀ hr] with x hx
    exact ((hslice x hx).mono uIoc_zero_one_subset).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [Metric.closedBall_mem_nhds x₀ hr] with x hx
    exact Eventually.of_forall fun τ hτ => hM (x, τ) ⟨hx, uIoc_zero_one_subset hτ⟩
  · refine Eventually.of_forall fun τ hτ => ?_
    have hmem : (x₀, τ) ∈ W :=
      hsub ⟨Metric.mem_closedBall_self hr.le, uIoc_zero_one_subset hτ⟩
    have := (hΦ (x₀, τ) hmem).continuousAt (hW.mem_nhds hmem)
    exact ContinuousAt.comp (f := fun x : E => (x, τ)) this
      (continuousAt_id.prodMk continuousAt_const)

/-- The partial derivative `∂ₓΦ(x, τ)`. -/
def pderiv1 (Φ : E → ℝ → F) (x : E) (τ : ℝ) : E →L[ℝ] F :=
  (fderiv ℝ (Function.uncurry Φ) (x, τ)).comp (ContinuousLinearMap.inl ℝ E ℝ)

/-- **Differentiation under the integral sign.** -/
lemma hasFDerivAt_integral_param {Φ : E → ℝ → F} {W : Set (E × ℝ)} (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) W) {x₀ : E}
    (hx₀ : ∀ τ ∈ Icc (0 : ℝ) 1, (x₀, τ) ∈ W) :
    HasFDerivAt (fun x => ∫ τ in (0 : ℝ)..1, Φ x τ) (∫ τ in (0 : ℝ)..1, pderiv1 Φ x₀ τ) x₀ := by
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_prod_subset hW hx₀
  have hK : IsCompact (closedBall x₀ r ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ r).prod isCompact_Icc
  have hcont' : ContinuousOn (fun p : E × ℝ => pderiv1 Φ p.1 p.2) W :=
    (hΦ.continuousOn_fderiv_of_isOpen hW le_rfl).clm_comp continuousOn_const
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcont'.mono hsub)
  have hslice : ∀ x ∈ closedBall x₀ r, ContinuousOn (Φ x) (Icc 0 1) := fun x hx =>
    (hΦ.continuousOn.mono hsub).comp (continuousOn_const.prodMk continuousOn_id)
      (fun τ hτ => ⟨hx, hτ⟩)
  have hslice' : ContinuousOn (pderiv1 Φ x₀) (Icc 0 1) :=
    (hcont'.mono hsub).comp (continuousOn_const.prodMk continuousOn_id)
      (fun τ hτ => ⟨Metric.mem_closedBall_self hr.le, hτ⟩)
  have hdiff : ∀ x ∈ ball x₀ r, ∀ τ ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (Φ · τ) (pderiv1 Φ x τ) x := by
    intro x hx τ hτ
    have hmem : (x, τ) ∈ W := hsub ⟨Metric.ball_subset_closedBall hx, hτ⟩
    have h1 : HasFDerivAt (Function.uncurry Φ) (fderiv ℝ (Function.uncurry Φ) (x, τ)) (x, τ) :=
      (((hΦ.differentiableOn one_ne_zero) _ hmem).differentiableAt
        (hW.mem_nhds hmem)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : E => (y, τ)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const τ x)
    exact h1.comp x h2
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (bound := fun _ => M)
    (Metric.ball_mem_nhds x₀ hr) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Metric.closedBall_mem_nhds x₀ hr] with x hx
    exact ((hslice x hx).mono uIoc_zero_one_subset).aestronglyMeasurable measurableSet_uIoc
  · exact (hslice x₀ (Metric.mem_closedBall_self hr.le)).intervalIntegrable_of_Icc zero_le_one
  · exact (hslice'.mono uIoc_zero_one_subset).aestronglyMeasurable measurableSet_uIoc
  · refine (ae_restrict_mem measurableSet_uIoc).mono fun τ hτ x hx => ?_
    exact hM (x, τ) ⟨Metric.ball_subset_closedBall hx, uIoc_zero_one_subset hτ⟩
  · refine (ae_restrict_mem measurableSet_uIoc).mono fun τ hτ x hx => ?_
    exact hdiff x hx τ (uIoc_zero_one_subset hτ)

/-- **Smoothness of the parametric integral.** -/
theorem contDiffOn_integral_param (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {Φ : E → ℝ → F} {W : Set (E × ℝ)}, IsOpen W → ContDiffOn ℝ n (Function.uncurry Φ) W →
      ∀ {V : Set E}, IsOpen V → (∀ x ∈ V, ∀ τ ∈ Icc (0 : ℝ) 1, (x, τ) ∈ W) →
        ContDiffOn ℝ n (fun x => ∫ τ in (0 : ℝ)..1, Φ x τ) V := by
  induction n with
  | zero =>
    intro F _ _ _ Φ W hW hΦ V hV hVW
    simp only [CharP.cast_eq_zero, contDiffOn_zero] at hΦ ⊢
    exact continuousOn_integral_param hW hΦ hVW
  | succ n ih =>
    intro F _ _ _ Φ W hW hΦ V hV hVW
    have hΦ1 : ContDiffOn ℝ 1 (Function.uncurry Φ) W := hΦ.of_le (by exact_mod_cast (by omega))
    have hder : ∀ x ∈ V, HasFDerivAt (fun x => ∫ τ in (0 : ℝ)..1, Φ x τ)
        (∫ τ in (0 : ℝ)..1, pderiv1 Φ x τ) x :=
      fun x hx => hasFDerivAt_integral_param hW hΦ1 (hVW x hx)
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have heq : EqOn (fderiv ℝ (fun x => ∫ τ in (0 : ℝ)..1, Φ x τ))
        (fun x => ∫ τ in (0 : ℝ)..1, pderiv1 Φ x τ) V := fun x hx => (hder x hx).fderiv
    refine ContDiffOn.congr ?_ heq
    refine ih (Φ := pderiv1 Φ) hW ?_ hV hVW
    have h1 : ContDiffOn ℝ n (fun p => fderiv ℝ (Function.uncurry Φ) p) W :=
      hΦ.fderiv_of_isOpen hW (by push_cast; exact le_rfl)
    exact h1.clm_comp contDiffOn_const

end ParamIntegral

end IPM
