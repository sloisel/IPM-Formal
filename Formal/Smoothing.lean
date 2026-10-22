module

public import Formal.RegGrad
public import Formal.Lib.Implicit

/-!
# Smoothing near regular gradients (Lemma `l:smoothing`)

The coefficient `ν` of the logarithm is determined by the barrier, the regular gradients form an
open set, and near a regular gradient the minimizer in the slack is `s = ℰ(q) + μ σ*(q, μ)` with
`σ*` continuously differentiable up to `μ = 0`, where `σ* = ν`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology Set Metric

namespace IPM

variable {d : ℕ} {K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))}
  {F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} {ϑ0 : ℝ}

/-- **The coefficient of the logarithm is determined by the barrier**: two charts with the
defining function `ρ_E` at the same boundary point have the same `ν`, since
`(ν' - ν) log r = F̃'(u + r e_s) - F̃(u + r e_s)` stays bounded as `r → 0⁺`. -/
lemma nu_unique {u : EuclideanSpace ℝ (Fin (d + 2))} {V V' : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    {ν ν' : ℝ} {Ft Ft' : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hc : IsRegularChart K0 F0 u V ν (rhoE K0) Ft)
    (hc' : IsRegularChart K0 F0 u V' ν' (rhoE K0) Ft') : ν = ν' := by
  by_contra hne
  have hρu : rhoE K0 u = 0 := hc.2.2.1
  have hline : Tendsto (fun r : ℝ => u + r • eS) (𝓝[>] 0) (𝓝 u) := by
    have hcont : Continuous fun r : ℝ => u + r • eS := by fun_prop
    have := hcont.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), u + r • eS ∈ interior V ∧ u + r • eS ∈ interior V' ∧ 0 < r :=
    ((hline.eventually (isOpen_interior.mem_nhds hc.mem_interior)).and
      ((hline.eventually (isOpen_interior.mem_nhds hc'.mem_interior)).and self_mem_nhdsWithin))
  have hne' : ν' - ν ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (Ft' (u + r • eS) - Ft (u + r • eS)) / (ν' - ν) = Real.log r := by
    filter_upwards [hev] with r ⟨h1, h2, hr⟩
    have hρ : rhoE K0 (u + r • eS) = r := by rw [rhoE_add_eS, hρu, zero_add]
    have hK : u + r • eS ∈ interior K0 := hc.interior_of_pos h1 (by rw [hρ]; exact hr)
    have e1 := hc.2.2.2.2.2.2.2 _ ⟨interior_subset h1, hK⟩
    have e2 := hc'.2.2.2.2.2.2.2 _ ⟨interior_subset h2, hK⟩
    rw [hρ] at e1 e2
    rw [div_eq_iff hne']
    linarith
  have hcFt : ContinuousAt Ft u :=
    hc.contDiffOn_Ft.continuousOn.continuousAt (isOpen_interior.mem_nhds hc.mem_interior)
  have hcFt' : ContinuousAt Ft' u :=
    hc'.contDiffOn_Ft.continuousOn.continuousAt (isOpen_interior.mem_nhds hc'.mem_interior)
  have hlim : Tendsto (fun r : ℝ => (Ft' (u + r • eS) - Ft (u + r • eS)) / (ν' - ν)) (𝓝[>] 0)
      (𝓝 ((Ft' u - Ft u) / (ν' - ν))) :=
    ((hcFt'.tendsto.comp hline).sub (hcFt.tendsto.comp hline)).div_const _
  exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _
    (hlim.congr' heq)

/-- The Hessian is continuous at a point where the function is `C³`. -/
lemma continuousAt_hessOp_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    ContinuousAt (hessOp f) x := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 2 (gradient f) x := by
    rw [gradient_eq_dualSymm]
    exact dualSymm.contDiff.contDiffAt.comp x h1
  exact (h2.fderiv_right (m := 1) (by norm_num)).continuousAt

/-- **Regular gradients form an open set.** -/
theorem EnergyHyp.regular_open (h : EnergyHyp K0) {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsRegularGradient K0 F0 q₀) : ∀ᶠ q in 𝓝 q₀, IsRegularGradient K0 F0 q := by
  obtain ⟨⟨U, ν, ρ, Ft, hch, hρ3, hF3, hs⟩, hpd⟩ := hq₀
  rw [stq_one_zero_zero] at hs
  obtain ⟨R, hR, hballU, hpos, hev⟩ := h.energy_local hch hρ3 hs
  -- the Hessian of `ℰ` is positive definite near `q₀`
  have hC3 : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ 3 (energy K0) q := hev.mono fun q hq => hq.1
  obtain ⟨B, hB, hBo, hq₀B⟩ := _root_.eventually_nhds_iff.1 hC3
  have hBC : ContDiffOn ℝ 2 (energy K0) B := fun q hq => ((hB q hq).of_le (by norm_num)).contDiffWithinAt
  have hsym : ∀ v w, inner ℝ (hessOp (energy K0) q₀ v) w = inner ℝ v (hessOp (energy K0) q₀ w) :=
    fun v w => by rw [hessOp_symm₂ hBo hBC hq₀B v w, real_inner_comm]
  obtain ⟨c, hc, hcoer⟩ := IsPosDef.coercive (W := hessOp (energy K0) q₀) ⟨hsym, hpd⟩
  have hHc := continuousAt_hessOp_of_contDiffAt (hB q₀ hq₀B)
  have hnear : ∀ᶠ q in 𝓝 q₀, ‖hessOp (energy K0) q - hessOp (energy K0) q₀‖ < c / 2 := by
    have := hHc.eventually (ball_mem_nhds (hessOp (energy K0) q₀) (half_pos hc))
    filter_upwards [this] with q hq
    rwa [dist_eq_norm] at hq
  filter_upwards [hev, hnear] with q ⟨hq1, hq2, hq3, hq4⟩ hq5
  refine ⟨⟨ball (stq (energy K0 q₀) 1 q₀) R, ν, ρ, Ft, ⟨?_, hch.2.1, hq3, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩, ?_⟩
  · exact isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hq2)
  · exact hch.2.2.2.1.mono (hballU.trans interior_subset)
  · exact hch.2.2.2.2.1.mono (hballU.trans interior_subset)
  · exact fun y hy => hch.2.2.2.2.2.1 y (interior_subset (hballU hy))
  · ext y
    constructor
    · rintro ⟨hyK, hyB⟩
      exact ⟨hyB, hch.nonneg hyK (interior_subset (hballU hyB))⟩
    · rintro ⟨hyB, hy⟩
      exact ⟨hch.mem_of_nonneg (interior_subset (hballU hyB)) hy, hyB⟩
  · rintro y ⟨hyB, hyK⟩
    exact hch.2.2.2.2.2.2.2 y ⟨interior_subset (hballU hyB), hyK⟩
  · exact hρ3.mono (hballU.trans interior_subset)
  · exact hF3.mono (hballU.trans interior_subset)
  · rw [stq_one_zero_zero]
    exact (hpos _ (ball_subset_ball (by linarith) hq2)).ne'
  · intro v hv
    have h1 := hcoer v
    have h2 : |inner ℝ ((hessOp (energy K0) q - hessOp (energy K0) q₀) v) v| ≤
        c / 2 * ‖v‖ ^ 2 := by
      calc |inner ℝ ((hessOp (energy K0) q - hessOp (energy K0) q₀) v) v|
          ≤ ‖(hessOp (energy K0) q - hessOp (energy K0) q₀) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖hessOp (energy K0) q - hessOp (energy K0) q₀‖ * ‖v‖ * ‖v‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ c / 2 * ‖v‖ ^ 2 := by rw [mul_assoc, ← sq]; gcongr
    have h3 : hess (energy K0) q v = hess (energy K0) q₀ v +
        inner ℝ ((hessOp (energy K0) q - hessOp (energy K0) q₀) v) v := by
      unfold hess; rw [ContinuousLinearMap.sub_apply, inner_sub_left]; ring
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    unfold hess at h1 ⊢
    rw [show inner ℝ (hessOp (energy K0) q v) v = hess (energy K0) q v from rfl, h3]
    unfold hess
    have := abs_le.1 h2
    nlinarith [pow_pos hv' 2]

/-- A stationary slack is the minimizer, by convexity of `F₀`. -/
lemma smoothedEnergy_eq_of_stationary (hK0 : IsRegularCone K0) (hF0 : IsLHSCBarrier K0 F0 ϑ0)
    {μ : ℝ} (hμ : 0 < μ) {q : EuclideanSpace ℝ (Fin d)} {s : ℝ} (hs : stq s 1 q ∈ interior K0)
    (hst : 1 + μ * inner ℝ (gradient F0 (stq s 1 q)) eS = 0) :
    smoothedEnergy K0 F0 μ q = s + μ * F0 (stq s 1 q) := by
  apply smoothedEnergy_eq
  refine ⟨hs, fun s' hs' => ?_⟩
  have h := barrier_tangent' hK0 hF0 hs hs'
  have e : stq s' 1 q - stq s 1 q = (s' - s) • eS := by
    rw [← stq_add_eS s', ← stq_add_eS s]; module
  rw [e, real_inner_smul_right] at h
  have h2 := mul_le_mul_of_nonneg_left h hμ.le
  have h3 : μ * ((s' - s) * inner ℝ (gradient F0 (stq s 1 q)) eS) = -(s' - s) := by
    have h1 : μ * inner ℝ (gradient F0 (stq s 1 q)) eS = -1 := by linarith
    rw [show μ * ((s' - s) * inner ℝ (gradient F0 (stq s 1 q)) eS) =
      (s' - s) * (μ * inner ℝ (gradient F0 (stq s 1 q)) eS) by ring, h1]
    ring
  rw [mul_add, h3] at h2
  linarith

/-- The point `(ℰ(q) + μσ, 1, q)` of the slack. -/
def slackPt (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (q : EuclideanSpace ℝ (Fin d))
    (μ σ : ℝ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  stq (energy K0 q + μ * σ) 1 q

/-- **The slack in a chart:** if `σ > 0` solves `σ (1 + μ ∂ₛF̃) = ν` at a point of the chart with
`μ > 0`, the slack `ℰ(q) + μσ` is the minimizer, and
`g(q; μ) = ℰ(q) - νμ log μ + μ (σ - ν log σ + F̃(ℰ(q) + μσ, 1, q))`. -/
lemma smoothedEnergy_chart (hK0 : IsRegularCone K0) (hF0 : IsLHSCBarrier K0 F0 ϑ0)
    {u₀ : EuclideanSpace ℝ (Fin (d + 2))} {V : Set (EuclideanSpace ℝ (Fin (d + 2)))} {ν : ℝ}
    {Ft : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hV : IsOpen V)
    (hc : IsRegularChart K0 F0 u₀ V ν (rhoE K0) Ft) {q : EuclideanSpace ℝ (Fin d)} {μ σ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hU : slackPt K0 q μ σ ∈ V)
    (heq : σ * (1 + μ * fderiv ℝ Ft (slackPt K0 q μ σ) eS) = ν) :
    slackPt K0 q μ σ ∈ interior K0 ∧
      smoothedEnergy K0 F0 μ q = energy K0 q - ν * μ * Real.log μ +
        μ * (σ - ν * Real.log σ + Ft (slackPt K0 q μ σ)) := by
  have hρ : rhoE K0 (slackPt K0 q μ σ) = μ * σ := by
    rw [slackPt, rhoE_stq_one]; ring
  have hμσ : 0 < μ * σ := mul_pos hμ hσ
  have hUi : slackPt K0 q μ σ ∈ interior V := hV.interior_eq.symm ▸ hU
  have hK : slackPt K0 q μ σ ∈ interior K0 := hc.interior_of_pos hUi (by rw [hρ]; exact hμσ)
  refine ⟨hK, ?_⟩
  have hgrad := hc.gradient_eq hUi hK
  have hd : DifferentiableAt ℝ (rhoE K0) (slackPt K0 q μ σ) :=
    differentiableAt₂ isOpen_interior hc.contDiffOn hUi
  have hst : 1 + μ * inner ℝ (gradient F0 (slackPt K0 q μ σ)) eS = 0 := by
    rw [hgrad, inner_add_left, real_inner_smul_left, inner_gradient, inner_gradient,
      fderiv_rhoE_eS hd, hρ]
    have hσ' := hσ.ne'
    have hμ' := hμ.ne'
    field_simp
    linarith
  rw [slackPt] at hst hK
  rw [smoothedEnergy_eq_of_stationary hK0 hF0 hμ hK hst]
  have hF := hc.2.2.2.2.2.2.2 _ ⟨interior_subset hUi, by rw [slackPt]; exact hK⟩
  rw [hρ] at hF
  rw [show stq (energy K0 q + μ * σ) 1 q = slackPt K0 q μ σ from rfl, hF,
    Real.log_mul hμ.ne' hσ.ne']
  ring

lemma contDiffAt_slackPt {x : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ} {n : WithTop ℕ∞}
    (hE : ContDiffAt ℝ n (energy K0) x.1.1) :
    ContDiffAt ℝ n (fun x : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ =>
      slackPt K0 x.1.1 x.1.2 x.2) x := by
  have h1 : ContDiffAt ℝ n (fun x : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ =>
      (x.1.1, energy K0 x.1.1 + x.1.2 * x.2)) x := by
    refine (contDiffAt_fst.fst).prodMk ?_
    exact (hE.comp x contDiffAt_fst.fst).add (contDiffAt_fst.snd.mul contDiffAt_snd)
  exact (contDiff_stq_pair.contDiffAt.of_le le_top).comp x h1

/-- **The implicit function near `μ = 0`:** the equation `σ (1 + μ ∂ₛF̃(ℰ(q) + μσ, 1, q)) = ν`
has a `C¹` solution `σ(q, μ) > 0` near `(q₀, 0)`, with `σ(q, 0) = ν`. -/
theorem local_sigma {q₀ : EuclideanSpace ℝ (Fin d)} {V : Set (EuclideanSpace ℝ (Fin (d + 2)))}
    {ν : ℝ} {Ft : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (hV : IsOpen V)
    (hc : IsRegularChart K0 F0 (stq (energy K0 q₀) 1 q₀) V ν (rhoE K0) Ft)
    (hVE : ∀ v ∈ V, 0 < v 1 ∧ ContDiffAt ℝ 3 (energy K0) ((v 1)⁻¹ • qOf v)) :
    ∃ r > 0, ∃ σ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, ∀ p ∈ ball (q₀, (0 : ℝ)) r,
      ContDiffAt ℝ 1 σ p ∧ slackPt K0 p.1 p.2 (σ p) ∈ V ∧ 0 < σ p ∧
        σ p * (1 + p.2 * fderiv ℝ Ft (slackPt K0 p.1 p.2 (σ p)) eS) = ν := by
  have hu₀V : stq (energy K0 q₀) 1 q₀ ∈ V := hc.mem
  have hE₀ : ContDiffAt ℝ 3 (energy K0) q₀ := by
    have := (hVE _ hu₀V).2
    rwa [stq_apply_one, inv_one, one_smul, qOf_stq] at this
  have hν := hc.2.1
  have hFt1 : ContDiffOn ℝ 1 (fderiv ℝ Ft) V :=
    hc.2.2.2.2.1.fderiv_of_isOpen hV (by norm_num)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ, x₀ = ((q₀, 0), ν) := ⟨_, rfl⟩
  have hm₀ : slackPt K0 x₀.1.1 x₀.1.2 x₀.2 = stq (energy K0 q₀) 1 q₀ := by
    rw [hx₀, slackPt, zero_mul, add_zero]
  obtain ⟨G, hG⟩ : ∃ G : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ → ℝ, G = fun x =>
      x.2 * (1 + x.1.2 * fderiv ℝ Ft (slackPt K0 x.1.1 x.1.2 x.2) eS) - ν := ⟨_, rfl⟩
  have hm : ContDiffAt ℝ 1 (fun x : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ =>
      slackPt K0 x.1.1 x.1.2 x.2) x₀ :=
    contDiffAt_slackPt (by rw [hx₀]; exact hE₀.of_le (by norm_num))
  have hGc : ContDiffAt ℝ 1 G x₀ := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ Ft) (slackPt K0 x₀.1.1 x₀.1.2 x₀.2) := by
      rw [hm₀]; exact hFt1.contDiffAt (hV.mem_nhds hu₀V)
    have h2 : ContDiffAt ℝ 1 (fun x : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ =>
        fderiv ℝ Ft (slackPt K0 x.1.1 x.1.2 x.2) eS) x₀ :=
      (ContDiffAt.comp (g := fderiv ℝ Ft) x₀ h1 hm).clm_apply contDiffAt_const
    rw [hG]
    exact (contDiffAt_snd.mul (contDiffAt_const.add (contDiffAt_fst.snd.mul h2))).sub
      contDiffAt_const
  obtain ⟨w, hw⟩ : ∃ w : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ,
      w = ((0 : EuclideanSpace ℝ (Fin d) × ℝ), (1 : ℝ)) := ⟨_, rfl⟩
  have hline : ∀ t : ℝ, G (x₀ + t • w) = t := by
    intro t
    rw [hG, hx₀, hw]
    simp
  have hGs : fderiv ℝ G x₀ w = 1 := by
    have hl : HasDerivAt (fun t : ℝ => x₀ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
    have h1 : HasDerivAt (fun t : ℝ => G (x₀ + t • w)) (fderiv ℝ G x₀ w) 0 := by
      have h0 : HasFDerivAt G (fderiv ℝ G x₀) (x₀ + (0 : ℝ) • w) := by
        rw [zero_smul, add_zero]; exact (hGc.differentiableAt (by norm_num)).hasFDerivAt
      exact h0.comp_hasDerivAt (0 : ℝ) hl
    have h2 : HasDerivAt (fun t : ℝ => G (x₀ + t • w)) 1 0 := by
      rw [funext hline]; exact hasDerivAt_id 0
    exact h1.unique h2
  obtain ⟨σ, hσc, hσ₀, hσG, -⟩ := implicit_scalar (by norm_num) hGc
    (by rw [← hw, hGs]; exact one_ne_zero)
  have hG₀ : G x₀ = 0 := by rw [hG, hx₀]; simp
  rw [hG₀] at hσG
  rw [hx₀] at hσc hσ₀ hσG
  simp only at hσc hσ₀ hσG
  -- the eventual properties
  have hσev : ∀ᶠ p in 𝓝 ((q₀, (0 : ℝ))), ContDiffAt ℝ 1 σ p := hσc.eventually (by simp)
  have hmc : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ => slackPt K0 p.1 p.2 (σ p))
      (q₀, 0) := by
    have := (contDiffAt_slackPt (K0 := K0) (x := ((q₀, (0 : ℝ)), σ (q₀, 0)))
      (n := 1) (by exact hE₀.of_le (by norm_num))).continuousAt
    exact this.comp (f := fun p => (p, σ p)) (continuousAt_id.prodMk hσc.continuousAt)
  have hmV : ∀ᶠ p in 𝓝 ((q₀, (0 : ℝ))), slackPt K0 p.1 p.2 (σ p) ∈ V := by
    have h0 : (fun p : EuclideanSpace ℝ (Fin d) × ℝ => slackPt K0 p.1 p.2 (σ p)) (q₀, 0) ∈ V := by
      show slackPt K0 q₀ 0 (σ (q₀, 0)) ∈ V
      rw [show slackPt K0 q₀ 0 (σ (q₀, 0)) = stq (energy K0 q₀) 1 q₀ by simp [slackPt]]
      exact hu₀V
    exact hmc.eventually (hV.mem_nhds h0)
  have hpos : ∀ᶠ p in 𝓝 ((q₀, (0 : ℝ))), 0 < σ p :=
    hσc.continuousAt.eventually (lt_mem_nhds (hσ₀ ▸ hν))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hσev.and (hmV.and (hpos.and hσG)))
  refine ⟨r, hr, σ, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hball p hp
  refine ⟨h1, h2, h3, ?_⟩
  have h4' : σ p * (1 + p.2 * fderiv ℝ Ft (slackPt K0 p.1 p.2 (σ p)) eS) - ν = 0 := by
    rw [hG] at h4; exact h4
  linarith

lemma IsRegularChart.recenter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {F : E → ℝ} {u₀ u : E} {U : Set E} {ν : ℝ} {ρ Ft : E → ℝ}
    (hc : IsRegularChart K F u₀ U ν ρ Ft) (hU : IsOpen U) (hu : u ∈ U) (hρ : ρ u = 0) :
    IsRegularChart K F u U ν ρ Ft :=
  ⟨hU.mem_nhds hu, hc.2.1, hρ, hc.2.2.2⟩

/-- The linear map `w ↦ (∇ℰ(q)·w, 0, w)`. -/
def gradLift (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (q : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  (innerSL ℝ (gradient (energy K0) q)).smulRight eS + shiftQ

lemma gradLift_apply (q w : EuclideanSpace ℝ (Fin d)) :
    gradLift K0 q w = inner ℝ (gradient (energy K0) q) w • eS + shiftQ w := rfl

/-- **The local representation at a regular gradient** (proof of Lemma `l:smoothing`): near `(q₀,
0)`, `g(q; μ) = ℰ(q) - νμ log μ + μ χ(q, μ)` for `μ > 0`, where `χ` is continuous and has the
partial derivative `Γ` in `q`, of class `C¹` in `(q, μ)`. -/
theorem EnergyHyp.local_rep (h : EnergyHyp K0) (hK0 : IsRegularCone K0)
    (hF0 : IsLHSCBarrier K0 F0 ϑ0) {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsRegularGradient K0 F0 q₀) :
    ∃ r > 0, ∃ ν : ℝ, 0 < ν ∧ ∃ χl : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      ∃ Γ : EuclideanSpace ℝ (Fin d) × ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        (∀ p ∈ ball (q₀, (0 : ℝ)) r, HasFDerivAt (fun q => χl (q, p.2)) (Γ p) p.1) ∧
        ContDiffOn ℝ 1 Γ (ball (q₀, (0 : ℝ)) r) ∧
        ContinuousOn χl (ball (q₀, (0 : ℝ)) r) ∧
        (∀ p ∈ ball (q₀, (0 : ℝ)) r, 0 < p.2 →
          smoothedEnergy K0 F0 p.2 p.1 = energy K0 p.1 - ν * p.2 * Real.log p.2 + p.2 * χl p) ∧
        (∀ q ∈ ball q₀ r, ContDiffAt ℝ 3 (energy K0) q ∧
          ∃ V Ft, IsRegularChart K0 F0 (stq (energy K0 q) 1 q) V ν (rhoE K0) Ft) := by
  obtain ⟨⟨U, ν, ρ, Ft₀, hc₀, hρ3, hF3, hs⟩, -⟩ := hq₀
  rw [stq_one_zero_zero] at hs
  obtain ⟨V, hVo, Ft, hc, hρE3, hVE⟩ := h.chart_rhoE hc₀ hρ3 hF3 hs
  obtain ⟨r, hr, σ, hσ⟩ := local_sigma hVo hc hVE
  have hν := hc.2.1
  have hFt2 : ContDiffOn ℝ 2 Ft V := hc.2.2.2.2.1
  have hFt1 : ContDiffOn ℝ 1 (fderiv ℝ Ft) V := hFt2.fderiv_of_isOpen hVo (by norm_num)
  -- `ℰ` is `C³` along the slack points
  have hEat : ∀ p ∈ ball (q₀, (0 : ℝ)) r, ContDiffAt ℝ 3 (energy K0) p.1 := by
    intro p hp
    have := (hVE _ (hσ p hp).2.1).2
    rwa [slackPt, stq_apply_one, inv_one, one_smul, qOf_stq] at this
  have hball0 : ∀ q ∈ ball q₀ r, (q, (0 : ℝ)) ∈ ball (q₀, (0 : ℝ)) r := by
    intro q hq
    rw [mem_ball, Prod.dist_eq, dist_self]
    simpa [mem_ball] using hq
  refine ⟨r, hr, ν, hν, fun p => σ p - ν * Real.log (σ p) + Ft (slackPt K0 p.1 p.2 (σ p)),
    fun p => (fderiv ℝ Ft (slackPt K0 p.1 p.2 (σ p))).comp (gradLift K0 p.1),
    ?_, ?_, ?_, ?_, ?_⟩
  · -- the partial derivative in `q`
    rintro ⟨q, μ⟩ hp
    obtain ⟨hσc, hU, hσpos, heq⟩ := hσ (q, μ) hp
    simp only at hσc hU hσpos heq ⊢
    have hσd : HasFDerivAt σ (fderiv ℝ σ (q, μ)) (q, μ) :=
      (hσc.differentiableAt (by norm_num)).hasFDerivAt
    have hσq : HasFDerivAt (fun q' => σ (q', μ))
        ((fderiv ℝ σ (q, μ)).comp ((ContinuousLinearMap.id ℝ _).prod 0)) q :=
      hσd.comp q ((hasFDerivAt_id q).prodMk (hasFDerivAt_const μ q))
    have hEd : HasFDerivAt (energy K0) (fderiv ℝ (energy K0) q) q :=
      ((hEat (q, μ) hp).differentiableAt (by norm_num)).hasFDerivAt
    have hpair : HasFDerivAt (fun q' => (q', energy K0 q' + μ * σ (q', μ)))
        ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ (energy K0) q +
          μ • (fderiv ℝ σ (q, μ)).comp ((ContinuousLinearMap.id ℝ _).prod 0))) q :=
      (hasFDerivAt_id q).prodMk (hEd.add (hσq.const_smul μ))
    have hU' : HasFDerivAt (fun q' => slackPt K0 q' μ (σ (q', μ)))
        (slackLin.comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ (energy K0) q +
          μ • (fderiv ℝ σ (q, μ)).comp ((ContinuousLinearMap.id ℝ _).prod 0)))) q :=
      (hasFDerivAt_stq_pair _).comp q hpair
    have hFtd : HasFDerivAt Ft (fderiv ℝ Ft (slackPt K0 q μ (σ (q, μ))))
        (slackPt K0 q μ (σ (q, μ))) :=
      ((hFt2.contDiffAt (hVo.mem_nhds hU)).differentiableAt (by norm_num)).hasFDerivAt
    have hlog := hσq.log hσpos.ne'
    have hall := (hσq.sub (hlog.const_mul ν)).add
      (HasFDerivAt.comp (g := Ft) (f := fun q' => slackPt K0 q' μ (σ (q', μ))) q hFtd hU')
    refine hall.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.zero_apply, slackLin_apply, gradLift_apply, map_add, map_smul]
    rw [← inner_gradient]
    have hσ' := hσpos.ne'
    field_simp
    linear_combination (fderiv ℝ σ (q, μ) (w, 0)) * heq
  · -- `Γ` is `C¹`
    intro p hp
    obtain ⟨hσc, hU, -, -⟩ := hσ p hp
    have hS : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ => slackPt K0 p.1 p.2 (σ p)) p :=
      (contDiffAt_slackPt (K0 := K0) (x := (p, σ p)) ((hEat p hp).of_le (by norm_num))).comp
        (f := fun p => (p, σ p)) p (contDiffAt_id.prodMk hσc)
    have h1 : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        fderiv ℝ Ft (slackPt K0 p.1 p.2 (σ p))) p :=
      ContDiffAt.comp (g := fderiv ℝ Ft) p (hFt1.contDiffAt (hVo.mem_nhds hU)) hS
    have hg : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        gradient (energy K0) p.1) p := by
      have h3 := hEat p hp
      have h4 : ContDiffAt ℝ 2 (fderiv ℝ (energy K0)) p.1 := h3.fderiv_right (by norm_num)
      have h5 : ContDiffAt ℝ 1 (gradient (energy K0)) p.1 := by
        rw [gradient_eq_dualSymm]
        exact (dualSymm.contDiff.contDiffAt.comp p.1 h4).of_le (by norm_num)
      exact h5.comp p contDiffAt_fst
    have h2 : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ => gradLift K0 p.1) p := by
      unfold gradLift
      exact ((((innerSL ℝ).contDiff.contDiffAt).comp p hg).smulRight contDiffAt_const).add
        contDiffAt_const
    exact (h1.clm_comp h2).contDiffWithinAt
  · -- continuity of `χ`
    intro p hp
    obtain ⟨hσc, hU, hσpos, -⟩ := hσ p hp
    have hS : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ => slackPt K0 p.1 p.2 (σ p)) p :=
      ((contDiffAt_slackPt (K0 := K0) (x := (p, σ p)) ((hEat p hp).of_le (by norm_num))).comp
        (f := fun p => (p, σ p)) p (contDiffAt_id.prodMk hσc)).continuousAt
    have hFtc : ContinuousAt Ft (slackPt K0 p.1 p.2 (σ p)) :=
      hFt2.continuousOn.continuousAt (hVo.mem_nhds hU)
    exact ((hσc.continuousAt.sub (continuousAt_const.mul
      (hσc.continuousAt.log hσpos.ne'))).add
      (ContinuousAt.comp (f := fun p : EuclideanSpace ℝ (Fin d) × ℝ => slackPt K0 p.1 p.2 (σ p))
        hFtc hS)).continuousWithinAt
  · -- the representation of `g`
    rintro ⟨q, μ⟩ hp hμ
    obtain ⟨-, hU, hσpos, heq⟩ := hσ (q, μ) hp
    exact (smoothedEnergy_chart hK0 hF0 hVo hc hμ hσpos hU heq).2
  · -- `ℰ` and the chart at nearby boundary points
    intro q hq
    obtain ⟨-, hU, -, heq⟩ := hσ (q, 0) (hball0 q hq)
    have hU' : stq (energy K0 q) 1 q ∈ V := by
      simpa [slackPt] using hU
    refine ⟨hEat (q, 0) (hball0 q hq), V, Ft, hc.recenter hVo hU' ?_⟩
    rw [rhoE_stq_one, sub_self]

/-- The local data at a regular gradient `x` with radius `r`, as given by `local_rep`. -/
def LocalRep (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r ν : ℝ) (χl : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin d) × ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) : Prop :=
  0 < r ∧ 0 < ν ∧
  (∀ p ∈ ball (x, (0 : ℝ)) r, HasFDerivAt (fun q => χl (q, p.2)) (Γ p) p.1) ∧
  ContDiffOn ℝ 1 Γ (ball (x, (0 : ℝ)) r) ∧ ContinuousOn χl (ball (x, (0 : ℝ)) r) ∧
  (∀ p ∈ ball (x, (0 : ℝ)) r, 0 < p.2 →
    smoothedEnergy K0 F0 p.2 p.1 = energy K0 p.1 - ν * p.2 * Real.log p.2 + p.2 * χl p) ∧
  (∀ q ∈ ball x r, ContDiffAt ℝ 3 (energy K0) q ∧
    ∃ V Ft, IsRegularChart K0 F0 (stq (energy K0 q) 1 q) V ν (rhoE K0) Ft) ∧
  ∀ q ∈ ball x r, IsRegularGradient K0 F0 q

lemma exists_pos_le_of_finset {α : Type*} (t : Finset α) (f : α → ℝ) (hf : ∀ x ∈ t, 0 < f x) :
    ∃ c > 0, ∀ x ∈ t, c ≤ f x := by
  by_cases ht : t.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := t.exists_min_image f ht
    exact ⟨f x₀, hf x₀ hx₀, hmin⟩
  · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ ht⟩

/-- **The covering of a compact set of regular gradients by local representations.** -/
theorem EnergyHyp.cover (h : EnergyHyp K0) (hK0 : IsRegularCone K0)
    (hF0 : IsLHSCBarrier K0 F0 ϑ0) {R : Set (EuclideanSpace ℝ (Fin d))} (hR : IsCompact R)
    (hreg : ∀ q ∈ R, IsRegularGradient K0 F0 q) :
    ∃ δ > 0, ∃ μbar > 0, ∀ q ∈ cthickening δ R, ∃ x r ν χl Γ, LocalRep K0 F0 x r ν χl Γ ∧
      ball q (2 * μbar) ⊆ ball x r ∧ 2 * μbar ≤ r := by
  classical
  have hloc : ∀ x ∈ R, ∃ r ν χl Γ, LocalRep K0 F0 x r ν χl Γ := by
    intro x hx
    obtain ⟨r, hr, ν, hν, χl, Γ, h1, h2, h3, h4, h5⟩ := h.local_rep hK0 hF0 (hreg x hx)
    obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff_ball.1 (h.regular_open (hreg x hx))
    refine ⟨min r r', ν, χl, Γ, lt_min hr hr', hν, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; exact h1 p (ball_subset_ball (min_le_left _ _) hp)
    · exact h2.mono (ball_subset_ball (min_le_left _ _))
    · exact h3.mono (ball_subset_ball (min_le_left _ _))
    · intro p hp; exact h4 p (ball_subset_ball (min_le_left _ _) hp)
    · intro q hq; exact h5 q (ball_subset_ball (min_le_left _ _) hq)
    · intro q hq; exact hball' q (ball_subset_ball (min_le_right _ _) hq)
  choose r ν χl Γ hrep using hloc
  obtain ⟨t, htR, hcov⟩ := hR.elim_nhds_subcover
    (fun x => if hx : x ∈ R then ball x (r x hx / 2) else univ) (fun x hx => by
      rw [dif_pos hx]; exact ball_mem_nhds x (half_pos (hrep x hx).1))
  have hopen : IsOpen (⋃ x ∈ t, if hx : x ∈ R then ball x (r x hx / 2) else univ) :=
    isOpen_biUnion fun x _ => by split_ifs; exacts [isOpen_ball, isOpen_univ]
  obtain ⟨δ, hδ, hsub⟩ := hR.exists_cthickening_subset_open hopen hcov
  obtain ⟨c, hc, hcle⟩ := exists_pos_le_of_finset t
    (fun x => if hx : x ∈ R then r x hx / 2 else 1) (fun x hx => by
      rw [dif_pos (htR x hx)]; exact half_pos (hrep x (htR x hx)).1)
  refine ⟨δ, hδ, c / 2, half_pos hc, fun q hq => ?_⟩
  obtain ⟨x, hxt, hqx⟩ := mem_iUnion₂.1 (hsub hq)
  have hxR := htR x hxt
  rw [dif_pos hxR] at hqx
  have hcx := hcle x hxt
  rw [dif_pos hxR] at hcx
  refine ⟨x, r x hxR, ν x hxR, χl x hxR, Γ x hxR, hrep x hxR, fun y hy => ?_, by linarith⟩
  rw [mem_ball] at hy hqx ⊢
  calc dist y x ≤ dist y q + dist q x := dist_triangle _ _ _
    _ < 2 * (c / 2) + r x hxR / 2 := add_lt_add hy hqx
    _ ≤ r x hxR := by linarith

/-! ### The global `ν` and `χ` -/

/-- The coefficient `ν(q)` of the logarithm in the charts `ρ_E` at `(ℰ(q), 1, q)`. -/
def nuE (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  open Classical in
  if h : ∃ ν, ∃ V Ft, IsRegularChart K0 F0 (stq (energy K0 q) 1 q) V ν (rhoE K0) Ft then
    Classical.choose h else 0

lemma nuE_eq {q : EuclideanSpace ℝ (Fin d)} {V : Set (EuclideanSpace ℝ (Fin (d + 2)))} {ν : ℝ}
    {Ft : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hc : IsRegularChart K0 F0 (stq (energy K0 q) 1 q) V ν (rhoE K0) Ft) : nuE K0 F0 q = ν := by
  have h : ∃ ν, ∃ V Ft, IsRegularChart K0 F0 (stq (energy K0 q) 1 q) V ν (rhoE K0) Ft :=
    ⟨ν, V, Ft, hc⟩
  rw [nuE, dif_pos h]
  obtain ⟨V', Ft', hc'⟩ := Classical.choose_spec h
  exact nu_unique hc' hc

/-- `(g(q; μ) - ℰ(q) + ν(q) μ log μ) / μ`. -/
def chiPos (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (μ : ℝ) : ℝ :=
  (smoothedEnergy K0 F0 μ q - energy K0 q + nuE K0 F0 q * μ * Real.log μ) / μ

/-- The function `χ` of Lemma `l:smoothing`: `chiPos` for `μ > 0`, extended by its limit at `μ = 0`.
-/
def chiE (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) (μ : ℝ) : ℝ :=
  if 0 < μ then chiPos K0 F0 q μ else limUnder (𝓝[>] 0) (chiPos K0 F0 q)

lemma mem_ball_pair {x q : EuclideanSpace ℝ (Fin d)} {r μ : ℝ} (hq : q ∈ ball x r) (hμ0 : 0 ≤ μ)
    (hμ : μ < r) : (q, μ) ∈ ball (x, (0 : ℝ)) r := by
  rw [mem_ball, Prod.dist_eq]
  refine max_lt (mem_ball.1 hq) ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hμ0]
  exact hμ

/-- **`χ` agrees with every local representation.** -/
lemma LocalRep.chiE_eq {x : EuclideanSpace ℝ (Fin d)} {r ν : ℝ}
    {χl : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {Γ : EuclideanSpace ℝ (Fin d) × ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    (hrep : LocalRep K0 F0 x r ν χl Γ) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ ball x r)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < r) : chiE K0 F0 q μ = χl (q, μ) := by
  obtain ⟨hr, hν, h1, h2, h3, h4, h5, h6⟩ := hrep
  have hnu : nuE K0 F0 q = ν := by
    obtain ⟨-, V, Ft, hc⟩ := h5 q hq
    exact nuE_eq hc
  have hpos : ∀ μ', 0 < μ' → μ' < r → chiPos K0 F0 q μ' = χl (q, μ') := by
    intro μ' hμ' hμ'r
    rw [chiPos, h4 (q, μ') (mem_ball_pair hq hμ'.le hμ'r) hμ', hnu]
    field_simp
    ring
  rcases hμ0.lt_or_eq with hlt | heq
  · rw [chiE, if_pos hlt, hpos μ hlt hμ]
  · subst heq
    rw [chiE, if_neg (lt_irrefl 0)]
    have hc : ContinuousAt (fun μ' => χl (q, μ')) 0 := by
      have := (h3.continuousAt (isOpen_ball.mem_nhds (mem_ball_pair hq le_rfl hr)))
      exact this.comp (f := fun μ' : ℝ => (q, μ')) (continuousAt_const.prodMk continuousAt_id)
    have ht : Tendsto (chiPos K0 F0 q) (𝓝[>] 0) (𝓝 (χl (q, 0))) := by
      refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with μ' hμ'
      exact (hpos μ' hμ'.1 hμ'.2).symm
    exact ht.limUnder_eq

section LocalRepCalc

variable {x : EuclideanSpace ℝ (Fin d)} {r ν : ℝ} {χl : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
  {Γ : EuclideanSpace ℝ (Fin d) × ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}

lemma LocalRep.chiE_eventuallyEq (hrep : LocalRep K0 F0 x r ν χl Γ)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ ball x r) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < r) :
    (fun q' => chiE K0 F0 q' μ) =ᶠ[𝓝 q] fun q' => χl (q', μ) := by
  filter_upwards [isOpen_ball.mem_nhds hq] with q' hq'
  exact hrep.chiE_eq hq' hμ0 hμ

lemma LocalRep.hasFDerivAt_chiE (hrep : LocalRep K0 F0 x r ν χl Γ)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ ball x r) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < r) :
    HasFDerivAt (fun q' => chiE K0 F0 q' μ) (Γ (q, μ)) q :=
  (hrep.2.2.1 (q, μ) (mem_ball_pair hq hμ0 hμ)).congr_of_eventuallyEq
    (hrep.chiE_eventuallyEq hq hμ0 hμ)

lemma LocalRep.gradient_chiE (hrep : LocalRep K0 F0 x r ν χl Γ)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ ball x r) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < r) :
    gradient (fun q' => chiE K0 F0 q' μ) q = dualSymm (Γ (q, μ)) := by
  show dualSymm (fderiv ℝ (fun q' => chiE K0 F0 q' μ) q) = _
  rw [(hrep.hasFDerivAt_chiE hq hμ0 hμ).fderiv]

lemma LocalRep.hasFDerivAt_Γ (hrep : LocalRep K0 F0 x r ν χl Γ)
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p ∈ ball (x, (0 : ℝ)) r) :
    HasFDerivAt Γ (fderiv ℝ Γ p) p :=
  ((hrep.2.2.2.1.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt
    (by norm_num)).hasFDerivAt

lemma LocalRep.hessOp_chiE (hrep : LocalRep K0 F0 x r ν χl Γ)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ ball x r) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < r) :
    hessOp (fun q' => chiE K0 F0 q' μ) q =
      dualSymm.comp ((fderiv ℝ Γ (q, μ)).comp (ContinuousLinearMap.inl ℝ _ ℝ)) := by
  have hev : gradient (fun q' => chiE K0 F0 q' μ) =ᶠ[𝓝 q] fun q' => dualSymm (Γ (q', μ)) := by
    filter_upwards [isOpen_ball.mem_nhds hq] with q' hq'
    exact hrep.gradient_chiE hq' hμ0 hμ
  have hd : HasFDerivAt (fun q' => dualSymm (Γ (q', μ)))
      (dualSymm.comp ((fderiv ℝ Γ (q, μ)).comp (ContinuousLinearMap.inl ℝ _ ℝ))) q :=
    dualSymm.hasFDerivAt.comp q ((hrep.hasFDerivAt_Γ (mem_ball_pair hq hμ0 hμ)).comp q
      ((hasFDerivAt_id q).prodMk (hasFDerivAt_const μ q)))
  unfold hessOp
  rw [hev.fderiv_eq, hd.fderiv]

lemma LocalRep.hasDerivAt_Γ_mu (hrep : LocalRep K0 F0 x r ν χl Γ)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ ball x r) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < r) :
    HasDerivAt (fun μ' => dualSymm (Γ (q, μ')))
      (dualSymm (fderiv ℝ Γ (q, μ) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)))) μ := by
  have h1 : HasDerivAt (fun μ' : ℝ => (q, μ')) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) μ :=
    (hasDerivAt_const μ q).prodMk (hasDerivAt_id μ)
  have h2 := (hrep.hasFDerivAt_Γ (mem_ball_pair hq hμ0 hμ)).comp_hasDerivAt μ h1
  exact dualSymm.hasFDerivAt.comp_hasDerivAt μ h2

lemma LocalRep.derivWithin_grad_chiE (hrep : LocalRep K0 F0 x r ν χl Γ)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ ball x r) {μbar : ℝ} (hμbar : 0 < μbar)
    (hμr : μbar < r) {μ : ℝ} (hμ : μ ∈ Icc 0 μbar) :
    HasDerivWithinAt (fun μ' => gradient (fun q' => chiE K0 F0 q' μ') q)
      (dualSymm (fderiv ℝ Γ (q, μ) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)))) (Icc 0 μbar) μ ∧
    derivWithin (fun μ' => gradient (fun q' => chiE K0 F0 q' μ') q) (Icc 0 μbar) μ =
      dualSymm (fderiv ℝ Γ (q, μ) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))) := by
  have h1 := (hrep.hasDerivAt_Γ_mu hq hμ.1 (lt_of_le_of_lt hμ.2 hμr)).hasDerivWithinAt
    (s := Icc 0 μbar)
  have h2 : HasDerivWithinAt (fun μ' => gradient (fun q' => chiE K0 F0 q' μ') q)
      (dualSymm (fderiv ℝ Γ (q, μ) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)))) (Icc 0 μbar) μ :=
    h1.congr (fun μ' hμ' => hrep.gradient_chiE hq hμ'.1 (lt_of_le_of_lt hμ'.2 hμr))
      (hrep.gradient_chiE hq hμ.1 (lt_of_le_of_lt hμ.2 hμr))
  exact ⟨h2, h2.derivWithin ((uniqueDiffOn_Icc hμbar) μ hμ)⟩

/-- The gradient of `g(·; μ)` in the local representation. -/
lemma LocalRep.hasFDerivAt_smoothed (hrep : LocalRep K0 F0 x r ν χl Γ)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ ball x r) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < r) :
    HasFDerivAt (smoothedEnergy K0 F0 μ) (fderiv ℝ (energy K0) q + μ • Γ (q, μ)) q := by
  have hev : smoothedEnergy K0 F0 μ =ᶠ[𝓝 q]
      fun q' => energy K0 q' - ν * μ * Real.log μ + μ * χl (q', μ) := by
    filter_upwards [isOpen_ball.mem_nhds hq] with q' hq'
    exact hrep.2.2.2.2.2.1 (q', μ) (mem_ball_pair hq' hμ0.le hμ) hμ0
  have hE : HasFDerivAt (energy K0) (fderiv ℝ (energy K0) q) q :=
    (((hrep.2.2.2.2.2.2.1 q hq).1).differentiableAt (by norm_num)).hasFDerivAt
  have hχ := hrep.2.2.1 (q, μ) (mem_ball_pair hq hμ0.le hμ)
  have := (hE.sub_const (ν * μ * Real.log μ)).add (hχ.const_mul μ)
  exact this.congr_of_eventuallyEq hev

lemma LocalRep.gradient_smoothed (hrep : LocalRep K0 F0 x r ν χl Γ)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ ball x r) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < r) :
    gradient (smoothedEnergy K0 F0 μ) q = gradient (energy K0) q + μ • dualSymm (Γ (q, μ)) := by
  show dualSymm (fderiv ℝ (smoothedEnergy K0 F0 μ) q) = _
  rw [(hrep.hasFDerivAt_smoothed hq hμ0 hμ).fderiv, map_add, map_smul]
  rfl

lemma LocalRep.hessOp_smoothed (hrep : LocalRep K0 F0 x r ν χl Γ)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ ball x r) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < r) :
    hessOp (smoothedEnergy K0 F0 μ) q =
      hessOp (energy K0) q + μ • hessOp (fun q' => chiE K0 F0 q' μ) q := by
  have hev : gradient (smoothedEnergy K0 F0 μ) =ᶠ[𝓝 q]
      fun q' => gradient (energy K0) q' + μ • dualSymm (Γ (q', μ)) := by
    filter_upwards [isOpen_ball.mem_nhds hq] with q' hq'
    exact hrep.gradient_smoothed hq' hμ0 hμ
  have hgE : HasFDerivAt (gradient (energy K0)) (hessOp (energy K0) q) q :=
    (differentiableAt_gradient_of_contDiffAt
      (((hrep.2.2.2.2.2.2.1 q hq).1).of_le (by norm_num))).hasFDerivAt
  have hd : HasFDerivAt (fun q' => dualSymm (Γ (q', μ)))
      (dualSymm.comp ((fderiv ℝ Γ (q, μ)).comp (ContinuousLinearMap.inl ℝ _ ℝ))) q :=
    dualSymm.hasFDerivAt.comp q ((hrep.hasFDerivAt_Γ (mem_ball_pair hq hμ0.le hμ)).comp q
      ((hasFDerivAt_id q).prodMk (hasFDerivAt_const μ q)))
  have hall : HasFDerivAt (fun q' => gradient (energy K0) q' + μ • dualSymm (Γ (q', μ)))
      (hessOp (energy K0) q + μ • (dualSymm.comp ((fderiv ℝ Γ (q, μ)).comp
        (ContinuousLinearMap.inl ℝ _ ℝ)))) q := hgE.add (hd.const_smul μ)
  show fderiv ℝ (gradient (smoothedEnergy K0 F0 μ)) q = _
  rw [hev.fderiv_eq, hall.fderiv, hrep.hessOp_chiE hq hμ0.le hμ]

/-- The derivative in `μ` of `∇g(q; μ)` in the local representation. -/
lemma LocalRep.hasDerivAt_grad_smoothed (hrep : LocalRep K0 F0 x r ν χl Γ)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ ball x r) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < r) :
    HasDerivAt (fun μ' => gradient (smoothedEnergy K0 F0 μ') q)
      (dualSymm (Γ (q, μ)) + μ • dualSymm (fderiv ℝ Γ (q, μ)
        ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)))) μ := by
  have hev : (fun μ' => gradient (smoothedEnergy K0 F0 μ') q) =ᶠ[𝓝 μ]
      fun μ' => gradient (energy K0) q + μ' • dualSymm (Γ (q, μ')) := by
    filter_upwards [Ioo_mem_nhds hμ0 hμ] with μ' hμ'
    exact hrep.gradient_smoothed hq hμ'.1 hμ'.2
  have h1 := ((hasDerivAt_id μ).smul (hrep.hasDerivAt_Γ_mu hq hμ0.le hμ)).const_add
    (gradient (energy K0) q)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq hev
  simp [add_comm]

end LocalRepCalc

lemma hess_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (q v : E) (c : ℝ) : hess f q (c • v) = c ^ 2 * hess f q v := by
  unfold hess
  rw [map_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

/-- **A uniform lower bound for `∇²ℰ`** on a compact set where it is positive definite and
continuous. -/
lemma exists_hess_lower {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C)
    (hE3 : ∀ q ∈ C, ContDiffAt ℝ 3 (energy K0) q)
    (hpd : ∀ q ∈ C, ∀ v, v ≠ 0 → 0 < hess (energy K0) q v) :
    ∃ lam > 0, ∀ q ∈ C, ∀ v, lam * ‖v‖ ^ 2 ≤ hess (energy K0) q v := by
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      hess (energy K0) p.1 p.2) (C ×ˢ sphere 0 1) := by
    intro p hp
    have h1 : ContinuousAt (hessOp (energy K0)) p.1 :=
      continuousAt_hessOp_of_contDiffAt (hE3 p.1 hp.1)
    have h2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        hessOp (energy K0) p.1 p.2) p :=
      (h1.comp (f := Prod.fst) continuousAt_fst).clm_apply continuousAt_snd
    exact (h2.inner continuousAt_snd).continuousWithinAt
  have hunit : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro v hv
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hscale : ∀ q (v : EuclideanSpace ℝ (Fin d)), v ≠ 0 →
      hess (energy K0) q v = ‖v‖ ^ 2 * hess (energy K0) q (‖v‖⁻¹ • v) := by
    intro q v hv
    rw [hess_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_pow,
      one_mul]
  rcases (C ×ˢ sphere (0 : EuclideanSpace ℝ (Fin d)) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun q hq v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp [hess]
    · exfalso
      have : (q, ‖v‖⁻¹ • v) ∈ C ×ˢ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨hq, hunit v hv⟩
      rw [he] at this
      exact this
  · obtain ⟨p₀, hp₀, hmin⟩ := (hC.prod (isCompact_sphere 0 1)).exists_isMinOn hne hcont
    have hp₀ne : p₀.2 ≠ 0 := ne_of_mem_sphere hp₀.2 one_ne_zero
    refine ⟨hess (energy K0) p₀.1 p₀.2, hpd p₀.1 hp₀.1 p₀.2 hp₀ne, fun q hq v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp [hess]
    · have := hmin (show (q, ‖v‖⁻¹ • v) ∈ C ×ˢ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 from
        ⟨hq, hunit v hv⟩)
      rw [hscale q v hv, mul_comm]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

/-- Continuity on a set from local agreement with continuous functions. -/
lemma continuousOn_of_local {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    {S : Set X} {F : X → α}
    (hloc : ∀ p₀ ∈ S, ∃ G : X → α, ∃ U ∈ 𝓝 p₀, ContinuousAt G p₀ ∧ ∀ p ∈ U ∩ S, F p = G p) :
    ContinuousOn F S := by
  intro p₀ hp₀
  obtain ⟨G, U, hU, hG, heq⟩ := hloc p₀ hp₀
  refine hG.continuousWithinAt.congr_of_eventuallyEq ?_ (heq p₀ ⟨mem_of_mem_nhds hU, hp₀⟩)
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with p hpU hpS
  exact heq p ⟨hpU, hpS⟩

/-- **Lemma `l:smoothing`: smoothing near regular gradients.** -/
theorem smoothing_main (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (ϑ0 : ℝ) (hK0 : IsRegularCone K0)
    (hF0 : IsLHSCBarrier K0 F0 ϑ0) (hneg : stq (-1) 0 0 ∉ K0)
    (R : Set (EuclideanSpace ℝ (Fin d))) (hR : IsCompact R)
    (hreg : ∀ q ∈ R, IsRegularGradient K0 F0 q) :
    ∃ δ > 0, ∃ μbar > 0, (∀ q ∈ Metric.cthickening δ R, IsRegularGradient K0 F0 q) ∧
      (∃ (ν : EuclideanSpace ℝ (Fin d) → ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
        (∀ q ∈ Metric.cthickening δ R, ∀ᶠ q' in 𝓝 q, ν q' = ν q) ∧
        (∀ μ ∈ Set.Icc 0 μbar, ContDiffOn ℝ 2 (fun q => χ q μ) (Metric.cthickening δ R)) ∧
        (∀ q ∈ Metric.cthickening δ R,
          DifferentiableOn ℝ (fun μ => gradient (fun q' => χ q' μ) q) (Set.Icc 0 μbar)) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => χ p.1 p.2)
          (Metric.cthickening δ R ×ˢ Set.Icc 0 μbar) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => gradient (fun q => χ q p.2) p.1)
          (Metric.cthickening δ R ×ˢ Set.Icc 0 μbar) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => hessOp (fun q => χ q p.2) p.1)
          (Metric.cthickening δ R ×ˢ Set.Icc 0 μbar) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
            derivWithin (fun μ => gradient (fun q => χ q μ) p.1) (Set.Icc 0 μbar) p.2)
          (Metric.cthickening δ R ×ˢ Set.Icc 0 μbar) ∧
        ∀ q ∈ Metric.cthickening δ R, ∀ μ, 0 < μ → μ ≤ μbar →
          smoothedEnergy K0 F0 μ q = energy K0 q - ν q * μ * Real.log μ + μ * χ q μ) ∧
      ∃ L1 L2 : ℝ, ∀ q ∈ Metric.cthickening δ R, ∀ μ, 0 < μ → μ ≤ μbar →
        ‖deriv (fun μ' => gradient (smoothedEnergy K0 F0 μ') q) μ‖ ≤ L1 ∧
        ‖gradient (smoothedEnergy K0 F0 μ) q - gradient (energy K0) q‖ ≤ L1 * μ ∧
        ∀ v, (1 - L2 * μ) * hess (energy K0) q v ≤ hess (smoothedEnergy K0 F0 μ) q v ∧
          hess (smoothedEnergy K0 F0 μ) q v ≤ (1 + L2 * μ) * hess (energy K0) q v := by
  have h : EnergyHyp K0 := ⟨hK0, hneg⟩
  obtain ⟨δ, hδ, μbar, hμbar, hcov⟩ := h.cover hK0 hF0 hR hreg
  have hrec : ∀ q ∈ cthickening δ R, ∃ x r ν χl Γ, LocalRep K0 F0 x r ν χl Γ ∧
      q ∈ ball x r ∧ ball q (2 * μbar) ⊆ ball x r ∧ μbar < r := fun q hq => by
    obtain ⟨x, r, ν, χl, Γ, hrep, hb, hle⟩ := hcov q hq
    exact ⟨x, r, ν, χl, Γ, hrep, hb (mem_ball_self (by linarith)), hb, by linarith⟩
  have hSc : IsCompact (cthickening δ R ×ˢ Icc (0 : ℝ) μbar) :=
    hR.cthickening.prod isCompact_Icc
  have hnbhd : ∀ (p₀ : EuclideanSpace ℝ (Fin d) × ℝ),
      {p : EuclideanSpace ℝ (Fin d) × ℝ | p.1 ∈ ball p₀.1 (2 * μbar)} ∈ 𝓝 p₀ := fun p₀ =>
    (continuous_fst.tendsto p₀) (ball_mem_nhds p₀.1 (by linarith))
  have hΓc : ∀ {x r ν χl Γ}, LocalRep K0 F0 x r ν χl Γ → ∀ {p : EuclideanSpace ℝ (Fin d) × ℝ},
      p ∈ ball (x, (0 : ℝ)) r → ContinuousAt Γ p ∧ ContinuousAt (fderiv ℝ Γ) p ∧
        ContinuousAt χl p := by
    intro x r ν χl Γ hrep p hp
    have hn := isOpen_ball.mem_nhds hp
    exact ⟨hrep.2.2.2.1.continuousOn.continuousAt hn,
      (hrep.2.2.2.1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt hn,
      hrep.2.2.2.2.1.continuousAt hn⟩
  -- continuity of the derivatives of `χ`
  have hcontG : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      gradient (fun q => chiE K0 F0 q p.2) p.1) (cthickening δ R ×ˢ Icc 0 μbar) := by
    apply continuousOn_of_local
    rintro ⟨q₀, μ₀⟩ ⟨hq₀, hμ₀⟩
    obtain ⟨x, r, ν, χl, Γ, hrep, hq₀x, hb, hμr⟩ := hrec q₀ hq₀
    refine ⟨fun p => dualSymm (Γ p), _, hnbhd (q₀, μ₀), ?_, ?_⟩
    · exact dualSymm.continuous.continuousAt.comp
        (hΓc hrep (mem_ball_pair hq₀x hμ₀.1 (lt_of_le_of_lt hμ₀.2 hμr))).1
    · rintro ⟨q, μ⟩ ⟨hq, -, hμ⟩
      exact hrep.gradient_chiE (hb hq) hμ.1 (lt_of_le_of_lt hμ.2 hμr)
  have hcontH : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      hessOp (fun q => chiE K0 F0 q p.2) p.1) (cthickening δ R ×ˢ Icc 0 μbar) := by
    apply continuousOn_of_local
    rintro ⟨q₀, μ₀⟩ ⟨hq₀, hμ₀⟩
    obtain ⟨x, r, ν, χl, Γ, hrep, hq₀x, hb, hμr⟩ := hrec q₀ hq₀
    refine ⟨fun p => dualSymm.comp ((fderiv ℝ Γ p).comp (ContinuousLinearMap.inl ℝ _ ℝ)), _,
      hnbhd (q₀, μ₀), ?_, ?_⟩
    · have h1 := (hΓc hrep (mem_ball_pair hq₀x hμ₀.1 (lt_of_le_of_lt hμ₀.2 hμr))).2.1
      exact continuousAt_const.clm_comp (h1.clm_comp continuousAt_const)
    · rintro ⟨q, μ⟩ ⟨hq, -, hμ⟩
      exact hrep.hessOp_chiE (hb hq) hμ.1 (lt_of_le_of_lt hμ.2 hμr)
  have hcontD : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      derivWithin (fun μ => gradient (fun q => chiE K0 F0 q μ) p.1) (Icc 0 μbar) p.2)
      (cthickening δ R ×ˢ Icc 0 μbar) := by
    apply continuousOn_of_local
    rintro ⟨q₀, μ₀⟩ ⟨hq₀, hμ₀⟩
    obtain ⟨x, r, ν, χl, Γ, hrep, hq₀x, hb, hμr⟩ := hrec q₀ hq₀
    refine ⟨fun p => dualSymm (fderiv ℝ Γ p ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))), _,
      hnbhd (q₀, μ₀), ?_, ?_⟩
    · have h1 := (hΓc hrep (mem_ball_pair hq₀x hμ₀.1 (lt_of_le_of_lt hμ₀.2 hμr))).2.1
      exact dualSymm.continuous.continuousAt.comp (h1.clm_apply continuousAt_const)
    · rintro ⟨q, μ⟩ ⟨hq, -, hμ⟩
      exact (hrep.derivWithin_grad_chiE (hb hq) hμbar hμr hμ).2
  obtain ⟨M1, hM1⟩ := hSc.exists_bound_of_continuousOn hcontG
  obtain ⟨M2, hM2⟩ := hSc.exists_bound_of_continuousOn hcontD
  obtain ⟨M3, hM3⟩ := hSc.exists_bound_of_continuousOn hcontH
  obtain ⟨lam, hlam, hlow⟩ := exists_hess_lower (K0 := K0) hR.cthickening
    (fun q hq => by
      obtain ⟨x, r, ν, χl, Γ, hrep, hqx, -, -⟩ := hrec q hq
      exact (hrep.2.2.2.2.2.2.1 q hqx).1)
    (fun q hq => by
      obtain ⟨x, r, ν, χl, Γ, hrep, hqx, -, -⟩ := hrec q hq
      exact (hrep.2.2.2.2.2.2.2 q hqx).2)
  refine ⟨δ, hδ, μbar, hμbar, fun q hq => ?_, ⟨nuE K0 F0, chiE K0 F0, ?_, ?_, ?_, ?_, hcontG,
    hcontH, hcontD, ?_⟩, max M1 0 + μbar * max M2 0, max M3 0 / lam, ?_⟩
  · obtain ⟨x, r, ν, χl, Γ, hrep, hqx, -, -⟩ := hrec q hq
    exact hrep.2.2.2.2.2.2.2 q hqx
  · -- `ν` is locally constant
    intro q hq
    obtain ⟨x, r, ν, χl, Γ, hrep, hqx, -, -⟩ := hrec q hq
    have hν : ∀ q' ∈ ball x r, nuE K0 F0 q' = ν := fun q' hq' => by
      obtain ⟨-, V, Ft, hc⟩ := hrep.2.2.2.2.2.2.1 q' hq'
      exact nuE_eq hc
    filter_upwards [isOpen_ball.mem_nhds hqx] with q' hq'
    rw [hν q' hq', hν q hqx]
  · -- `χ(·, μ)` is `C²`
    intro μ hμ q hq
    obtain ⟨x, r, ν, χl, Γ, hrep, hqx, -, hμr⟩ := hrec q hq
    have hμr' : μ < r := lt_of_le_of_lt hμ.2 hμr
    have : ContDiffAt ℝ (1 + 1) (fun q => chiE K0 F0 q μ) q := by
      rw [show ((1 : WithTop ℕ∞) + 1) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
        contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun q' => Γ (q', μ), ⟨ball x r, isOpen_ball.mem_nhds hqx, fun q' hq' =>
        hrep.hasFDerivAt_chiE hq' hμ.1 hμr'⟩, ?_⟩
      have h1 := hrep.2.2.2.1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_pair hqx hμ.1 hμr'))
      exact h1.comp (f := fun q' => (q', μ)) q (contDiffAt_id.prodMk contDiffAt_const)
    exact (show ContDiffAt ℝ 2 (fun q => chiE K0 F0 q μ) q by
      convert this using 2; norm_num).contDiffWithinAt
  · -- differentiability in `μ`
    intro q hq μ hμ
    obtain ⟨x, r, ν, χl, Γ, hrep, hqx, -, hμr⟩ := hrec q hq
    exact (hrep.derivWithin_grad_chiE hqx hμbar hμr hμ).1.differentiableWithinAt
  · -- continuity of `χ`
    apply continuousOn_of_local
    rintro ⟨q₀, μ₀⟩ ⟨hq₀, hμ₀⟩
    obtain ⟨x, r, ν, χl, Γ, hrep, hq₀x, hb, hμr⟩ := hrec q₀ hq₀
    refine ⟨χl, _, hnbhd (q₀, μ₀), (hΓc hrep (mem_ball_pair hq₀x hμ₀.1
      (lt_of_le_of_lt hμ₀.2 hμr))).2.2, ?_⟩
    rintro ⟨q, μ⟩ ⟨hq, -, hμ⟩
    exact hrep.chiE_eq (hb hq) hμ.1 (lt_of_le_of_lt hμ.2 hμr)
  · -- the representation of `g`
    intro q hq μ hμ0 hμ
    rw [chiE, if_pos hμ0, chiPos]
    field_simp
    ring
  · -- the bounds
    intro q hq μ hμ0 hμ
    obtain ⟨x, r, ν, χl, Γ, hrep, hqx, -, hμr⟩ := hrec q hq
    have hμr' : μ < r := lt_of_le_of_lt hμ hμr
    have hS : (q, μ) ∈ cthickening δ R ×ˢ Icc (0 : ℝ) μbar := ⟨hq, hμ0.le, hμ⟩
    have hG := hM1 (q, μ) hS
    have hD := hM2 (q, μ) hS
    have hH := hM3 (q, μ) hS
    simp only at hG hD hH
    rw [hrep.gradient_chiE hqx hμ0.le hμr'] at hG
    rw [(hrep.derivWithin_grad_chiE hqx hμbar hμr ⟨hμ0.le, hμ⟩).2] at hD
    refine ⟨?_, ?_, fun v => ?_⟩
    · rw [(hrep.hasDerivAt_grad_smoothed hqx hμ0 hμr').deriv]
      calc ‖dualSymm (Γ (q, μ)) + μ • dualSymm (fderiv ℝ Γ (q, μ)
            ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)))‖
          ≤ ‖dualSymm (Γ (q, μ))‖ + μ * ‖dualSymm (fderiv ℝ Γ (q, μ)
            ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)))‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ0]
        _ ≤ max M1 0 + μbar * max M2 0 := by
            gcongr
            · exact hG.trans (le_max_left _ _)
            · exact hD.trans (le_max_left _ _)
    · rw [hrep.gradient_smoothed hqx hμ0 hμr', add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hμ0]
      have hL : max M1 0 ≤ max M1 0 + μbar * max M2 0 :=
        le_add_of_nonneg_right (mul_nonneg hμbar.le (le_max_right _ _))
      calc μ * ‖dualSymm (Γ (q, μ))‖ ≤ μ * max M1 0 :=
            mul_le_mul_of_nonneg_left (hG.trans (le_max_left _ _)) hμ0.le
        _ ≤ (max M1 0 + μbar * max M2 0) * μ := by nlinarith
    · have hhess : hess (smoothedEnergy K0 F0 μ) q v =
          hess (energy K0) q v + μ * hess (fun q' => chiE K0 F0 q' μ) q v := by
        unfold hess
        rw [hrep.hessOp_smoothed hqx hμ0 hμr', ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, inner_add_left, real_inner_smul_left]
      have hχ : |hess (fun q' => chiE K0 F0 q' μ) q v| ≤ max M3 0 * ‖v‖ ^ 2 := by
        unfold hess
        calc |inner ℝ (hessOp (fun q' => chiE K0 F0 q' μ) q v) v|
            ≤ ‖hessOp (fun q' => chiE K0 F0 q' μ) q v‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖hessOp (fun q' => chiE K0 F0 q' μ) q‖ * ‖v‖ * ‖v‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ max M3 0 * ‖v‖ ^ 2 := by
              rw [mul_assoc, ← sq]; gcongr; exact hH.trans (le_max_left _ _)
      have hE := hlow q hq v
      have hM3' : 0 ≤ max M3 0 := le_max_right _ _
      have hk : μ * (max M3 0 * ‖v‖ ^ 2) ≤ max M3 0 / lam * μ * hess (energy K0) q v := by
        have : max M3 0 * ‖v‖ ^ 2 ≤ max M3 0 / lam * hess (energy K0) q v := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
          nlinarith
        nlinarith
      have habs := abs_le.1 hχ
      rw [hhess]
      constructor <;> nlinarith

end IPM
