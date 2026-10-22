module

public import Formal.Slack
public import Formal.SolutionPath
public import Formal.Lib.ParamIntegral
public import Formal.Lib.Implicit

/-!
# Regular gradients (Section `s:varproblems`)

At a regular gradient `q*`, the boundary of `K₀` near `u* = (ℰ(q*), 1, q*)` is the graph
`s = t ℰ(q / t)`: the integrand `ℰ` is `C³` near `q*`, and `K₀` has, near `u*`, the chart with the
defining function `ρ(s, t, q) = s - t ℰ(q / t)` and a new smooth part `F̃`, of class `C²`, obtained
by dividing the given defining function by `ρ` (Hadamard's lemma).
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

/-! ### Coordinates -/

lemma stq_one_zero_zero : stq 1 0 (0 : EuclideanSpace ℝ (Fin d)) = eS := by
  simp [stq, eS]

lemma stq_apply_zero (s t : ℝ) (q : EuclideanSpace ℝ (Fin d)) : stq s t q 0 = s := by
  simp [stq, shiftQ, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

lemma stq_apply_one (s t : ℝ) (q : EuclideanSpace ℝ (Fin d)) : stq s t q 1 = t := by
  simp [stq, shiftQ, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

lemma eS_apply_zero : (eS : EuclideanSpace ℝ (Fin (d + 2))) 0 = 1 := by
  rw [← stq_one_zero_zero]; exact stq_apply_zero 1 0 0

lemma eS_apply_one : (eS : EuclideanSpace ℝ (Fin (d + 2))) 1 = 0 := by
  rw [← stq_one_zero_zero]; exact stq_apply_one 1 0 0

lemma qOf_eS : qOf (eS : EuclideanSpace ℝ (Fin (d + 2))) = 0 := by
  rw [← stq_one_zero_zero, qOf_stq]

/-- `q` as a continuous linear map of `(s, t, q)`. -/
def qOfL : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := qOf
      map_add' := fun v w => by ext j; simp [qOf]
      map_smul' := fun c v => by ext j; simp [qOf] }

lemma qOfL_apply (v : EuclideanSpace ℝ (Fin (d + 2))) : qOfL v = qOf v := rfl

/-- The coordinate `s`. -/
def sOfL : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- The coordinate `t`. -/
def tOfL : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ := EuclideanSpace.proj 1

lemma sOfL_apply (v : EuclideanSpace ℝ (Fin (d + 2))) : sOfL v = v 0 := rfl

lemma tOfL_apply (v : EuclideanSpace ℝ (Fin (d + 2))) : tOfL v = v 1 := rfl

lemma stq_sub_eS (a b c : ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    stq a b q - c • eS = stq (a - c) b q := by
  simp only [stq, eS, sub_smul]
  abel

lemma stq_smul (c a b : ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    c • stq a b q = stq (c * a) (c * b) (c • q) := by
  simp only [stq, smul_add, smul_smul, map_smul]

/-! ### Slices of the cone -/

/-- The hypotheses on `K₀` under which `ℰ` is finite: a regular cone not containing `(-1, 0, 0)`. -/
structure EnergyHyp (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) : Prop where
  cone : IsRegularCone K0
  neg : stq (-1) 0 (0 : EuclideanSpace ℝ (Fin d)) ∉ K0

lemma stq_add (a b a' b' : ℝ) (q q' : EuclideanSpace ℝ (Fin d)) :
    stq a b q + stq a' b' q' = stq (a + a') (b + b') (q + q') := by
  simp only [stq, add_smul, map_add]
  abel

/-- A strictly feasible dual excludes `(-1, 0, 0)` from `K₀`. -/
lemma SlackHyp.energyHyp (h : SlackHyp K0 F0 ϑ0) : EnergyHyp K0 := by
  refine ⟨h.cone, fun hmem => ?_⟩
  obtain ⟨l, hl, hle⟩ := h.dual
  have := interior_subset hl _ hmem
  have e : stq (-1) 0 (0 : EuclideanSpace ℝ (Fin d)) = -eS := by
    rw [← stq_one_zero_zero]; simp [stq]
  rw [e, inner_neg_right, hle] at this
  linarith

lemma EnergyHyp.bddBelow_slice (h : EnergyHyp K0) (q : EuclideanSpace ℝ (Fin d)) :
    BddBelow {s : ℝ | stq s 1 q ∈ K0} := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.cone.1.isOpen_compl _ h.neg
  refine ⟨-(‖stq 0 1 q‖ / ε), fun s hs => ?_⟩
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hs0 : s < 0 := lt_of_lt_of_le hlt (neg_nonpos.2 (div_nonneg (norm_nonneg _) hε.le))
  have hpos : 0 < (-s)⁻¹ := inv_pos.2 (neg_pos.2 hs0)
  have hmem : (-s)⁻¹ • stq s 1 q ∈ K0 := h.cone.smul_mem hs hpos
  have he : (-s)⁻¹ • stq s 1 q = stq (-1) 0 0 + (-s)⁻¹ • stq 0 1 q := by
    have hc : (-s)⁻¹ * s = -1 := by rw [inv_mul_eq_div, div_neg, div_self hs0.ne]
    rw [stq_smul, stq_smul, stq_add, hc]
    simp
  have hd : dist ((-s)⁻¹ • stq s 1 q) (stq (-1) 0 0) < ε := by
    rw [he, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_lt_iff₀ (neg_pos.2 hs0)]
    have := (div_lt_iff₀ hε).1 (by linarith : ‖stq 0 1 q‖ / ε < -s)
    linarith [mul_comm ε (-s)]
  exact hball hd hmem

lemma EnergyHyp.energy_le (h : EnergyHyp K0) {q : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : stq s 1 q ∈ K0) : energy K0 q ≤ s :=
  csInf_le (h.bddBelow_slice q) hs

lemma continuous_stq_s (t : ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    Continuous fun s : ℝ => stq s t q := by
  unfold stq; fun_prop

lemma EnergyHyp.energy_mem (h : EnergyHyp K0) {q : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : stq s 1 q ∈ K0) : stq (energy K0 q) 1 q ∈ K0 :=
  (h.cone.1.preimage (continuous_stq_s 1 q)).csInf_mem ⟨s, hs⟩ (h.bddBelow_slice q)

lemma EnergyHyp.convex_slice (h : EnergyHyp K0) (q : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {s : ℝ | stq s 1 q ∈ K0} := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have := h.cone.2.1 hs₁ hs₂ ha hb hab
  have e : a • q + (1 - a) • q = q := by rw [← add_smul]; simp
  rw [stq_comb, e] at this
  simpa [smul_eq_mul] using this

/-- The multiples `t (ℰ(q), 1, q)`, `t > 0`, are not interior to `K₀`. -/
lemma EnergyHyp.smul_energy_not_mem_interior (h : EnergyHyp K0)
    (q : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    t • stq (energy K0 q) 1 q ∉ interior K0 := by
  intro hmem
  have h1 : stq (energy K0 q) 1 q ∈ interior K0 := by
    have := h.cone.smul_mem_interior hmem (inv_pos.2 ht)
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  obtain ⟨δ, hδ, hline⟩ := exists_line_mem isOpen_interior h1 (-eS)
  have h2 := hline δ ⟨by linarith, le_rfl⟩
  have h3 : stq (energy K0 q) 1 q + δ • -eS = stq (energy K0 q - δ) 1 q := by
    rw [← stq_add_eS (energy K0 q - δ), ← stq_add_eS (energy K0 q)]
    module
  rw [h3] at h2
  have := h.energy_le (interior_subset h2)
  linarith

/-! ### The defining function `ρ(s, t, q) = s - t ℰ(q / t)` -/

/-- The defining function `ρ(s, t, q) = s - t ℰ(q / t)` of the boundary of `K₀`. -/
def rhoE (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) (v : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  v 0 - v 1 * energy K0 ((v 1)⁻¹ • qOf v)

lemma rhoE_stq (s t : ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    rhoE K0 (stq s t q) = s - t * energy K0 (t⁻¹ • q) := by
  rw [rhoE, stq_apply_zero, stq_apply_one, qOf_stq]

lemma rhoE_stq_one (s : ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    rhoE K0 (stq s 1 q) = s - energy K0 q := by
  rw [rhoE_stq, inv_one, one_smul, one_mul]

lemma rhoE_add_eS (v : EuclideanSpace ℝ (Fin (d + 2))) (r : ℝ) :
    rhoE K0 (v + r • eS) = rhoE K0 v + r := by
  have h0 : (v + r • eS : EuclideanSpace ℝ (Fin (d + 2))) 0 = v 0 + r := by
    simp [eS_apply_zero]
  have h1 : (v + r • eS : EuclideanSpace ℝ (Fin (d + 2))) 1 = v 1 := by
    simp [eS_apply_one]
  have hq : qOf (v + r • eS) = qOf v := by
    rw [← qOfL_apply, map_add, map_smul, qOfL_apply, qOfL_apply, qOf_eS, smul_zero, add_zero]
  rw [rhoE, rhoE, h0, h1, hq]
  ring

lemma rhoE_eq_fun (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) :
    rhoE K0 = fun v => sOfL v - tOfL v * energy K0 ((tOfL v)⁻¹ • qOfL v) := rfl

/-! ### The implicit function at a regular gradient -/

/-- The derivative of a chart's defining function in the slack direction is positive at
`(ℰ(q), 1, q)`. -/
lemma EnergyHyp.chart_ds_pos (h : EnergyHyp K0) {q : EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {ν : ℝ} {ρ Ft : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hch : IsRegularChart K0 F0 (stq (energy K0 q) 1 q) U ν ρ Ft)
    (hs : fderiv ℝ ρ (stq (energy K0 q) 1 q) eS ≠ 0) :
    0 < fderiv ℝ ρ (stq (energy K0 q) 1 q) eS := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · exfalso
    have hd : HasDerivAt (fun t : ℝ => ρ (stq (energy K0 q) 1 q + t • -eS))
        (-fderiv ℝ ρ (stq (energy K0 q) 1 q) eS) 0 := by
      have := hasDerivAt_line_F₂ isOpen_interior hch.contDiffOn
        (y := stq (energy K0 q) 1 q) (v := -eS) (t := 0) (by simpa using hch.mem_interior)
      rw [zero_smul, add_zero, inner_gradient, map_neg] at this
      exact this
    have hev := eventually_pos_of_hasDerivAt hd (by simpa using hch.2.2.1) (by linarith)
    have hU := eventually_line_mem (v := -eS) hch.1
    obtain ⟨t, ht1, ht2, ht3⟩ := (hev.and (hU.and self_mem_nhdsWithin)).exists
    have hmem := hch.mem_of_nonneg ht2 ht1.le
    have e : stq (energy K0 q) 1 q + t • -eS = stq (energy K0 q - t) 1 q := by
      rw [← stq_add_eS (energy K0 q - t), ← stq_add_eS (energy K0 q)]
      module
    rw [e] at hmem
    have := h.energy_le hmem
    have ht : 0 < t := ht3
    linarith
  · exact hpos

lemma norm_eS : ‖(eS : EuclideanSpace ℝ (Fin (d + 2)))‖ = 1 := by
  simp [eS]

lemma contDiff_stq_pair :
    ContDiff ℝ ⊤ fun p : EuclideanSpace ℝ (Fin d) × ℝ => stq p.2 1 p.1 := by
  unfold stq; fun_prop

lemma hasFDerivAt_stq_pair (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ => stq p.2 1 p.1) slackLin p := by
  have : (fun p : EuclideanSpace ℝ (Fin d) × ℝ => stq p.2 1 p.1) =
      fun p => slackLin p + stq 0 1 0 := funext stq_eq_slackLin
  rw [this]
  exact slackLin.hasFDerivAt.add_const _

/-- Along the slack direction, a function with a positive slack derivative on an open convex set
is strictly increasing. -/
lemma strictMono_line_eS {ρ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hBc : Convex ℝ B)
    (hd : ∀ v ∈ B, DifferentiableAt ℝ ρ v) (hpos : ∀ v ∈ B, 0 < fderiv ℝ ρ v eS)
    {v : EuclideanSpace ℝ (Fin (d + 2))} {r₁ r₂ : ℝ} (h₁ : v + r₁ • eS ∈ B)
    (h₂ : v + r₂ • eS ∈ B) (hr : r₁ < r₂) : ρ (v + r₁ • eS) < ρ (v + r₂ • eS) := by
  have hmem : ∀ r ∈ Icc r₁ r₂, v + r • eS ∈ B := by
    intro r hr'
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = (r - r₁) / (r₂ - r₁) := ⟨_, rfl⟩
    have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by linarith [hr'.1]) (by linarith)
    have hθ1 : θ ≤ 1 := by rw [hθ]; exact (div_le_one (by linarith)).2 (by linarith [hr'.2])
    have hcoef : (1 - θ) * r₁ + θ * r₂ = r := by
      have hne : r₂ - r₁ ≠ 0 := by linarith
      rw [hθ]; field_simp; ring
    have e : (1 - θ) • (v + r₁ • eS) + θ • (v + r₂ • eS) = v + ((1 - θ) * r₁ + θ * r₂) • eS := by
      module
    rw [hcoef] at e
    rw [← e]
    exact hBc h₁ h₂ (by linarith) hθ0 (by ring)
  have hderiv : ∀ r ∈ Icc r₁ r₂, HasDerivAt (fun r => ρ (v + r • eS))
      (fderiv ℝ ρ (v + r • eS) eS) r := fun r hr' =>
    (hd _ (hmem r hr')).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_line v eS r)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun r => ρ (v + r • eS))
    (fun r => fderiv ℝ ρ (v + r • eS) eS) hr
    (fun r hr' => (hderiv r hr').continuousAt.continuousWithinAt)
    (fun r hr' => hderiv r (Ioo_subset_Icc_self hr'))
  have hpc := hpos _ (hmem c (Ioo_subset_Icc_self hc))
  rw [hcd] at hpc
  have := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < r₂ - r₁)).1 hpc
  linarith

/-- **Near a regular boundary point, the boundary of `K₀` is the graph of `ℰ`, which is `C³`.** -/
theorem EnergyHyp.energy_local (h : EnergyHyp K0) {q₀ : EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {ν : ℝ} {ρ Ft : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hch : IsRegularChart K0 F0 (stq (energy K0 q₀) 1 q₀) U ν ρ Ft) (hρ3 : ContDiffOn ℝ 3 ρ U)
    (hs : fderiv ℝ ρ (stq (energy K0 q₀) 1 q₀) eS ≠ 0) :
    ∃ R > 0, ball (stq (energy K0 q₀) 1 q₀) R ⊆ interior U ∧
      (∀ v ∈ ball (stq (energy K0 q₀) 1 q₀) R, 0 < fderiv ℝ ρ v eS) ∧
      ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ 3 (energy K0) q ∧
        stq (energy K0 q) 1 q ∈ ball (stq (energy K0 q₀) 1 q₀) (R / 2) ∧
        ρ (stq (energy K0 q) 1 q) = 0 ∧ stq (energy K0 q) 1 q ∈ K0 := by
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = stq (energy K0 q₀) 1 q₀ := ⟨_, rfl⟩
  rw [← hu₀] at hch hs ⊢
  have ha : 0 < fderiv ℝ ρ u₀ eS := by rw [hu₀] at hs ⊢; exact h.chart_ds_pos (hu₀ ▸ hch) hs
  have hρ3' : ContDiffAt ℝ 3 ρ u₀ := hρ3.contDiffAt hch.1
  have hcont : ContinuousAt (fun v => fderiv ℝ ρ v eS) u₀ :=
    ((hρ3'.fderiv_right (m := 2) (by norm_num)).continuousAt).clm_apply continuousAt_const
  have hev : ∀ᶠ v in 𝓝 u₀, v ∈ interior U ∧ 0 < fderiv ℝ ρ v eS :=
    Filter.Eventually.and (isOpen_interior.mem_nhds hch.mem_interior : ∀ᶠ v in 𝓝 u₀, v ∈ interior U)
      (hcont.eventually (lt_mem_nhds ha))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨R, hR, fun v hv => (hball hv).1, fun v hv => (hball hv).2, ?_⟩
  have hdiffB : ∀ v ∈ ball u₀ R, DifferentiableAt ℝ ρ v := fun v hv =>
    (hρ3.contDiffAt (mem_interior_iff_mem_nhds.1 (hball hv).1)).differentiableAt (by norm_num)
  -- the implicit function
  obtain ⟨G, hG⟩ : ∃ G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, G = fun p => ρ (stq p.2 1 p.1) :=
    ⟨_, rfl⟩
  have hGc : ContDiffAt ℝ 3 G (q₀, energy K0 q₀) := by
    rw [hG]
    have h1 : ContDiffAt ℝ 3 ρ ((fun p : EuclideanSpace ℝ (Fin d) × ℝ => stq p.2 1 p.1)
        (q₀, energy K0 q₀)) := by
      show ContDiffAt ℝ 3 ρ (stq (energy K0 q₀) 1 q₀); rw [← hu₀]; exact hρ3'
    exact h1.comp (q₀, energy K0 q₀) (contDiff_stq_pair.contDiffAt.of_le le_top)
  have hGd : fderiv ℝ G (q₀, energy K0 q₀) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) =
      fderiv ℝ ρ u₀ eS := by
    have h1 : HasFDerivAt ρ (fderiv ℝ ρ u₀) (stq (energy K0 q₀) 1 q₀) := by
      rw [← hu₀]; exact (hρ3'.differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ρ (stq p.2 1 p.1))
        ((fderiv ℝ ρ u₀).comp slackLin) (q₀, energy K0 q₀) :=
      h1.comp (q₀, energy K0 q₀) (hasFDerivAt_stq_pair (q₀, energy K0 q₀))
    rw [hG, h2.fderiv]
    simp [slackLin_apply]
  obtain ⟨σ, hσc, hσ₀, hσG, -⟩ := implicit_scalar (by norm_num) hGc (by rw [hGd]; exact ha.ne')
  simp only at hσc hσ₀ hσG
  have hG0 : G (q₀, energy K0 q₀) = 0 := by rw [hG]; show ρ (stq _ 1 _) = 0; rw [← hu₀]; exact hch.2.2.1
  rw [hG0] at hσG
  -- the graph point tends to `u₀`
  have hσt : Tendsto (fun q => stq (σ q) 1 q) (𝓝 q₀) (𝓝 u₀) := by
    have : ContinuousAt (fun q => stq (σ q) 1 q) q₀ :=
      (contDiff_stq_pair.continuous.continuousAt).comp
        (f := fun q => (q, σ q)) (continuousAt_id.prodMk hσc.continuousAt)
    have e : stq (σ q₀) 1 q₀ = u₀ := by rw [hσ₀, hu₀]
    rw [← e]; exact this
  have hnear : ∀ᶠ q in 𝓝 q₀, stq (σ q) 1 q ∈ ball u₀ (R / 2) :=
    hσt.eventually (ball_mem_nhds u₀ (by linarith))
  -- `ℰ = σ` near `q₀`
  have heq : energy K0 =ᶠ[𝓝 q₀] σ := by
    filter_upwards [hσG, hnear] with q hq1 hq2
    have hq1' : ρ (stq (σ q) 1 q) = 0 := by rw [hG] at hq1; exact hq1
    have hinU : stq (σ q) 1 q ∈ U :=
      interior_subset (hball (ball_subset_ball (by linarith) hq2)).1
    have hmem : stq (σ q) 1 q ∈ K0 := hch.mem_of_nonneg hinU hq1'.ge
    refine IsLeast.csInf_eq ⟨hmem, fun s hs => ?_⟩
    by_contra hlt
    replace hlt := not_le.1 hlt
    obtain ⟨s', hs'⟩ : ∃ s', s' = max s (σ q - R / 2) := ⟨_, rfl⟩
    have hs'lt : s' < σ q := by rw [hs']; exact max_lt hlt (by linarith)
    have hs'ge : σ q - R / 2 ≤ s' := by rw [hs']; exact le_max_right _ _
    have hs'mem : s' ∈ {s : ℝ | stq s 1 q ∈ K0} :=
      (h.convex_slice q).ordConnected.out hs hmem ⟨by rw [hs']; exact le_max_left _ _, hs'lt.le⟩
    have e1 : stq s' 1 q = stq (σ q) 1 q + (s' - σ q) • eS := by
      rw [← stq_add_eS s', ← stq_add_eS (σ q)]; module
    have e2 : stq (σ q) 1 q = stq (σ q) 1 q + (0 : ℝ) • eS := by rw [zero_smul, add_zero]
    have hin1 : stq (σ q) 1 q + (s' - σ q) • eS ∈ ball u₀ R := by
      rw [mem_ball] at hq2 ⊢
      calc dist (stq (σ q) 1 q + (s' - σ q) • eS) u₀
          ≤ dist (stq (σ q) 1 q + (s' - σ q) • eS) (stq (σ q) 1 q) +
            dist (stq (σ q) 1 q) u₀ := dist_triangle _ _ _
        _ = |s' - σ q| + dist (stq (σ q) 1 q) u₀ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eS, mul_one, Real.norm_eq_abs]
        _ < R := by rw [abs_of_neg (by linarith)]; linarith
    have hin2 : stq (σ q) 1 q + (0 : ℝ) • eS ∈ ball u₀ R := by
      rw [zero_smul, add_zero]; exact ball_subset_ball (by linarith) hq2
    have hlt' := strictMono_line_eS (convex_ball u₀ R) hdiffB (fun v hv => (hball hv).2) hin1 hin2
      (by linarith : s' - σ q < 0)
    rw [← e1, ← e2, hq1'] at hlt'
    have := hch.nonneg hs'mem (interior_subset (hball (by rw [e1]; exact hin1)).1)
    linarith
  have hσev : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ 3 σ q := hσc.eventually (by simp)
  filter_upwards [heq.eventuallyEq_nhds, hσev, heq, hnear, hσG] with q hq1 hq2 hq3 hq4 hq5
  refine ⟨hq2.congr_of_eventuallyEq hq1, by rw [hq3]; exact hq4, ?_, ?_⟩
  · rw [hq3]; rw [hG] at hq5; exact hq5
  · rw [hq3]
    have hq5' : ρ (stq (σ q) 1 q) = 0 := by rw [hG] at hq5; exact hq5
    exact hch.mem_of_nonneg (interior_subset (hball (ball_subset_ball (by linarith) hq4)).1)
      hq5'.ge

/-! ### The chart with `ρ = s - t ℰ(q / t)` -/

lemma eq_stq (v : EuclideanSpace ℝ (Fin (d + 2))) : v = stq (v 0) (v 1) (qOf v) := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rw [stq_apply_zero]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [Fin.succ_zero_eq_one, stq_apply_one]
  · have e : (j.succ.succ : Fin (d + 2)) = j.addNat 2 := by ext; simp
    rw [e]
    simp [stq, shiftQ_apply_addNat, qOf, Fin.ext_iff, Fin.val_addNat]

lemma IsRegularChart.interior_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : Set E} {F : E → ℝ} {u₀ : E} {U : Set E} {ν : ℝ} {ρ Ft : E → ℝ}
    (h : IsRegularChart K F u₀ U ν ρ Ft) {y : E} (hyU : y ∈ interior U) (hy : 0 < ρ y) :
    y ∈ interior K := by
  have hopen : IsOpen (interior U ∩ ρ ⁻¹' Ioi 0) :=
    h.contDiffOn.continuousOn.isOpen_inter_preimage isOpen_interior isOpen_Ioi
  have hsub : interior U ∩ ρ ⁻¹' Ioi 0 ⊆ K := fun z hz =>
    h.mem_of_nonneg (interior_subset hz.1) (le_of_lt hz.2)
  exact interior_maximal hsub hopen ⟨hyU, hy⟩

lemma continuousOn_proj_q :
    ContinuousOn (fun v : EuclideanSpace ℝ (Fin (d + 2)) => (v 1)⁻¹ • qOf v) {v | 0 < v 1} :=
  ((tOfL.continuous.continuousOn).inv₀ (fun v hv => ne_of_gt hv)).smul
    qOfL.continuous.continuousOn

lemma contDiffAt_proj_q {v : EuclideanSpace ℝ (Fin (d + 2))} (hv : v 1 ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin (d + 2)) => (v 1)⁻¹ • qOf v) v :=
  (tOfL.contDiff.contDiffAt.inv hv).smul qOfL.contDiff.contDiffAt

lemma contDiffAt_rhoE {v : EuclideanSpace ℝ (Fin (d + 2))} (hv : v 1 ≠ 0) {n : WithTop ℕ∞}
    (hE : ContDiffAt ℝ n (energy K0) ((v 1)⁻¹ • qOf v)) : ContDiffAt ℝ n (rhoE K0) v := by
  rw [rhoE_eq_fun]
  exact sOfL.contDiff.contDiffAt.sub (tOfL.contDiff.contDiffAt.mul
    (ContDiffAt.comp (g := energy K0) (f := fun v : EuclideanSpace ℝ (Fin (d + 2)) =>
      (tOfL v)⁻¹ • qOfL v) v hE (contDiffAt_proj_q hv)))

/-- The derivative of `ρ_E` in the slack direction is `1`. -/
lemma fderiv_rhoE_eS {v : EuclideanSpace ℝ (Fin (d + 2))} (hd : DifferentiableAt ℝ (rhoE K0) v) :
    fderiv ℝ (rhoE K0) v eS = 1 := by
  have h1 : HasDerivAt (fun r : ℝ => rhoE K0 (v + r • eS)) (fderiv ℝ (rhoE K0) v eS) 0 := by
    have h0 : HasFDerivAt (rhoE K0) (fderiv ℝ (rhoE K0) v) (v + (0 : ℝ) • eS) := by
      rw [zero_smul, add_zero]; exact hd.hasFDerivAt
    exact h0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line v eS 0)
  have h2 : HasDerivAt (fun r : ℝ => rhoE K0 (v + r • eS)) 1 0 := by
    have : (fun r : ℝ => rhoE K0 (v + r • eS)) = fun r => rhoE K0 v + r :=
      funext fun r => rhoE_add_eS v r
    rw [this]
    exact (hasDerivAt_id (0 : ℝ)).const_add _
  exact h1.unique h2

/-- **The chart `ρ = s - t ℰ(q / t)` at a regular gradient** (Section `s:varproblems`): the given
chart's defining function is `ρ_E` times a positive `C²` function `h`, by Hadamard's lemma, and `F̃'
= F̃ - ν log h`. -/
theorem EnergyHyp.chart_rhoE (h : EnergyHyp K0) {q₀ : EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin (d + 2)))} {ν : ℝ} {ρ Ft : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hch : IsRegularChart K0 F0 (stq (energy K0 q₀) 1 q₀) U ν ρ Ft) (hρ3 : ContDiffOn ℝ 3 ρ U)
    (hF3 : ContDiffOn ℝ 3 Ft U) (hs : fderiv ℝ ρ (stq (energy K0 q₀) 1 q₀) eS ≠ 0) :
    ∃ V : Set (EuclideanSpace ℝ (Fin (d + 2))), IsOpen V ∧
      ∃ Ft' : EuclideanSpace ℝ (Fin (d + 2)) → ℝ,
        IsRegularChart K0 F0 (stq (energy K0 q₀) 1 q₀) V ν (rhoE K0) Ft' ∧
        ContDiffOn ℝ 3 (rhoE K0) V ∧
        ∀ v ∈ V, 0 < v 1 ∧ ContDiffAt ℝ 3 (energy K0) ((v 1)⁻¹ • qOf v) := by
  obtain ⟨R, hR, hballU, hpos, hev⟩ := h.energy_local hch hρ3 hs
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = stq (energy K0 q₀) 1 q₀ := ⟨_, rfl⟩
  rw [← hu₀] at hch hballU hpos hev ⊢
  obtain ⟨N₀, hN₀, hN₀o, hq₀N⟩ := _root_.eventually_nhds_iff.1 hev
  have hu₀1 : u₀ 1 = 1 := by rw [hu₀, stq_apply_one]
  have hu₀q : (u₀ 1)⁻¹ • qOf u₀ = q₀ := by rw [hu₀1, inv_one, one_smul, hu₀, qOf_stq]
  have hρE0 : rhoE K0 u₀ = 0 := by rw [hu₀, rhoE_stq_one, sub_self]
  -- the open set `V₁` where `ρ_E` is `C³`
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : Set (EuclideanSpace ℝ (Fin (d + 2))),
      V₁ = {v | 0 < v 1} ∩ (fun v => (v 1)⁻¹ • qOf v) ⁻¹' N₀ := ⟨_, rfl⟩
  have hV₁o : IsOpen V₁ := by
    rw [hV₁]
    exact continuousOn_proj_q.isOpen_inter_preimage
      (isOpen_lt continuous_const tOfL.continuous) hN₀o
  have hu₀V₁ : u₀ ∈ V₁ := by
    rw [hV₁]; refine ⟨?_, ?_⟩
    · show 0 < u₀ 1; rw [hu₀1]; exact one_pos
    · show (u₀ 1)⁻¹ • qOf u₀ ∈ N₀; rw [hu₀q]; exact hq₀N
  have hV₁prop : ∀ v ∈ V₁, 0 < v 1 ∧ ContDiffAt ℝ 3 (energy K0) ((v 1)⁻¹ • qOf v) := by
    intro v hv; rw [hV₁] at hv; exact ⟨hv.1, (hN₀ _ hv.2).1⟩
  have hρE3 : ContDiffOn ℝ 3 (rhoE K0) V₁ := fun v hv =>
    (contDiffAt_rhoE (hV₁prop v hv).1.ne' (hV₁prop v hv).2).contDiffWithinAt
  -- the foot of `v` on the boundary
  have hfoot : ∀ v ∈ V₁, v - rhoE K0 v • eS ∈ ball u₀ R → ρ (v - rhoE K0 v • eS) = 0 := by
    intro v hv hvb
    rw [hV₁] at hv
    obtain ⟨ht, hq⟩ := hv
    have ht' : 0 < v 1 := ht
    obtain ⟨-, -, -, hwK⟩ := hN₀ _ hq
    have e : v - rhoE K0 v • eS = v 1 • stq (energy K0 ((v 1)⁻¹ • qOf v)) 1 ((v 1)⁻¹ • qOf v) := by
      rw [stq_smul, mul_one, smul_smul, mul_inv_cancel₀ ht'.ne', one_smul]
      have ev := eq_stq v
      calc v - rhoE K0 v • eS = stq (v 0) (v 1) (qOf v) - rhoE K0 v • eS := by rw [← ev]
        _ = _ := by rw [stq_sub_eS, rhoE]; congr 1; ring
    have hK : v - rhoE K0 v • eS ∈ K0 := by rw [e]; exact h.cone.smul_mem hwK ht'
    have hnot : v - rhoE K0 v • eS ∉ interior K0 := by
      rw [e]; exact h.smul_energy_not_mem_interior _ ht'
    have hU : v - rhoE K0 v • eS ∈ interior U := hballU hvb
    have h0 := hch.nonneg hK (interior_subset hU)
    rcases h0.lt_or_eq with hlt | heq
    · exact absurd (hch.interior_of_pos hU hlt) hnot
    · exact heq.symm
  -- the segment and the integrand
  obtain ⟨m, hm⟩ : ∃ m : EuclideanSpace ℝ (Fin (d + 2)) × ℝ → EuclideanSpace ℝ (Fin (d + 2)),
      m = fun p => p.1 - ((1 - p.2) * rhoE K0 p.1) • eS := ⟨_, rfl⟩
  have hmc : ContDiffOn ℝ 3 m (V₁ ×ˢ univ) := by
    rw [hm]
    refine contDiffOn_fst.sub (ContDiffOn.smul_const ?_ eS)
    exact (contDiffOn_const.sub contDiffOn_snd).mul (hρE3.comp contDiffOn_fst fun p hp => hp.1)
  obtain ⟨W, hW⟩ : ∃ W : Set (EuclideanSpace ℝ (Fin (d + 2)) × ℝ),
      W = (V₁ ×ˢ univ) ∩ m ⁻¹' ball u₀ R := ⟨_, rfl⟩
  have hWo : IsOpen W := by
    rw [hW]; exact hmc.continuousOn.isOpen_inter_preimage (hV₁o.prod isOpen_univ) isOpen_ball
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ → ℝ,
      Φ = fun v τ => fderiv ℝ ρ (m (v, τ)) eS := ⟨_, rfl⟩
  have hρ3B : ContDiffOn ℝ 3 ρ (ball u₀ R) := hρ3.mono (hballU.trans interior_subset)
  have hdρ : ContDiffOn ℝ 2 (fderiv ℝ ρ) (ball u₀ R) :=
    hρ3B.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hΦc : ContDiffOn ℝ 2 (Function.uncurry Φ) W := by
    have hm2 : ContDiffOn ℝ 2 m W :=
      (hmc.mono (by rw [hW]; exact inter_subset_left)).of_le (by norm_num)
    have h1 : ContDiffOn ℝ 2 (fun p => fderiv ℝ ρ (m p)) W :=
      hdρ.comp hm2 (fun p hp => by rw [hW] at hp; exact hp.2)
    have h2 := h1.clm_apply (contDiffOn_const (c := (eS : EuclideanSpace ℝ (Fin (d + 2)))))
    rw [hΦ]
    exact h2
  -- the neighborhood where the segments lie in the ball
  obtain ⟨V₃, hV₃⟩ : ∃ V₃ : Set (EuclideanSpace ℝ (Fin (d + 2))),
      V₃ = (V₁ ∩ ball u₀ (R / 2)) ∩ rhoE K0 ⁻¹' ball 0 (R / 2) := ⟨_, rfl⟩
  have hV₃o : IsOpen V₃ := by
    rw [hV₃]
    exact (hρE3.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hV₁o.inter isOpen_ball) isOpen_ball
  have hu₀V₃ : u₀ ∈ V₃ := by
    rw [hV₃]
    refine ⟨⟨hu₀V₁, mem_ball_self (by linarith)⟩, ?_⟩
    show rhoE K0 u₀ ∈ ball 0 (R / 2)
    rw [hρE0]; exact mem_ball_self (by linarith)
  have hV₃sub : V₃ ⊆ V₁ := by rw [hV₃]; exact fun v hv => hv.1.1
  have hVW : ∀ v ∈ V₃, ∀ τ ∈ Icc (0 : ℝ) 1, (v, τ) ∈ W := by
    intro v hv τ hτ
    rw [hV₃] at hv
    obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hv
    rw [hW]
    refine ⟨⟨hv1, mem_univ _⟩, ?_⟩
    show m (v, τ) ∈ ball u₀ R
    rw [hm, mem_ball]
    have hr : |rhoE K0 v| < R / 2 := by
      have := mem_ball.1 hv3; rwa [Real.dist_eq, sub_zero] at this
    have hc : |(1 - τ) * rhoE K0 v| < R / 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hτ.2])]
      nlinarith [abs_nonneg (rhoE K0 v), hτ.1, hτ.2]
    calc dist ((v, τ).1 - ((1 - (v, τ).2) * rhoE K0 (v, τ).1) • eS) u₀
        ≤ dist (v - ((1 - τ) * rhoE K0 v) • eS) v + dist v u₀ := dist_triangle _ _ _
      _ = |(1 - τ) * rhoE K0 v| + dist v u₀ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_eS, mul_one,
            Real.norm_eq_abs]
      _ < R := by have := mem_ball.1 hv2; linarith
  have hmW : ∀ v ∈ V₃, ∀ τ ∈ Icc (0 : ℝ) 1, m (v, τ) ∈ ball u₀ R := fun v hv τ hτ => by
    have := hVW v hv τ hτ; rw [hW] at this; exact this.2
  -- the factor `h`
  have hhc : ContDiffOn ℝ 2 (fun v => ∫ τ in (0 : ℝ)..1, Φ v τ) V₃ := by
    have := contDiffOn_integral_param (E := EuclideanSpace ℝ (Fin (d + 2))) 2 (Φ := Φ) hWo
      (by simpa using hΦc) hV₃o hVW
    simpa using this
  have hΦu₀ : ∀ τ, Φ u₀ τ = fderiv ℝ ρ u₀ eS := fun τ => by rw [hΦ, hm]; simp [hρE0]
  have hh₀ : 0 < ∫ τ in (0 : ℝ)..1, Φ u₀ τ := by
    simp only [hΦu₀, intervalIntegral.integral_const, sub_zero, one_smul]
    exact hpos u₀ (mem_ball_self hR)
  obtain ⟨V₄, hV₄⟩ : ∃ V₄ : Set (EuclideanSpace ℝ (Fin (d + 2))),
      V₄ = V₃ ∩ (fun v => ∫ τ in (0 : ℝ)..1, Φ v τ) ⁻¹' Ioi 0 := ⟨_, rfl⟩
  have hV₄o : IsOpen V₄ := by
    rw [hV₄]; exact hhc.continuousOn.isOpen_inter_preimage hV₃o isOpen_Ioi
  have hu₀V₄ : u₀ ∈ V₄ := by rw [hV₄]; exact ⟨hu₀V₃, hh₀⟩
  have hV₄sub : V₄ ⊆ V₃ := by rw [hV₄]; exact inter_subset_left
  have hV₄pos : ∀ v ∈ V₄, 0 < ∫ τ in (0 : ℝ)..1, Φ v τ := by
    intro v hv; rw [hV₄] at hv; exact hv.2
  have hV₄U : ∀ v ∈ V₄, v ∈ interior U := fun v hv => by
    have := hmW v (hV₄sub hv) 1 ⟨zero_le_one, le_rfl⟩
    rw [hm] at this; simp only [sub_self, zero_mul, zero_smul, sub_zero] at this
    exact hballU this
  -- Hadamard's lemma: `ρ = ρ_E h`
  have hfact : ∀ v ∈ V₃, ρ v = rhoE K0 v * ∫ τ in (0 : ℝ)..1, Φ v τ := by
    intro v hv
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ => ρ (m (v, τ))) (rhoE K0 v * Φ v τ) τ := by
      intro τ hτ
      rw [uIcc_of_le zero_le_one] at hτ
      have hmem := hmW v hv τ hτ
      have hdρ' : HasFDerivAt ρ (fderiv ℝ ρ (m (v, τ))) (m (v, τ)) :=
        ((hρ3B.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt
          (by norm_num)).hasFDerivAt
      have hline : HasDerivAt (fun τ : ℝ => m (v, τ)) (rhoE K0 v • eS) τ := by
        have := ((((hasDerivAt_id τ).const_sub 1).mul_const (rhoE K0 v)).smul_const
          (eS : EuclideanSpace ℝ (Fin (d + 2)))).const_sub v
        rw [hm]
        convert this using 1
        · rfl
        · rw [neg_one_mul, neg_smul, neg_neg]
      have := hdρ'.comp_hasDerivAt τ hline
      rw [map_smul, smul_eq_mul] at this
      rw [hΦ]
      exact this
    have hint : IntervalIntegrable (fun τ => rhoE K0 v * Φ v τ) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (hΦc.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun τ hτ => hVW v hv τ hτ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    have h1 : m (v, 1) = v := by rw [hm]; simp
    have h0 : m (v, 0) = v - rhoE K0 v • eS := by rw [hm]; simp
    have hfoot0 : ρ (m (v, 0)) = 0 := by
      rw [h0]
      exact hfoot v (hV₃sub hv) (by rw [← h0]; exact hmW v hv 0 ⟨le_rfl, zero_le_one⟩)
    simp only [h1, hfoot0, sub_zero] at hftc
    exact hftc.symm
  -- the chart
  refine ⟨V₄, hV₄o, fun v => Ft v - ν * Real.log (∫ τ in (0 : ℝ)..1, Φ v τ),
    ⟨hV₄o.mem_nhds hu₀V₄, hch.2.1, hρE0, ?_, ?_, ?_, ?_, ?_⟩,
    hρE3.mono (hV₄sub.trans hV₃sub), fun v hv => hV₁prop v (hV₃sub (hV₄sub hv))⟩
  · exact (hρE3.mono (hV₄sub.trans hV₃sub)).of_le (by norm_num)
  · refine ((hF3.mono fun v hv => interior_subset (hV₄U v hv)).of_le (by norm_num)).sub
      (contDiffOn_const.mul ?_)
    exact (hhc.mono hV₄sub).log fun v hv => (hV₄pos v hv).ne'
  · intro y hy h0
    have hd : DifferentiableAt ℝ (rhoE K0) y :=
      ((hρE3.mono (hV₄sub.trans hV₃sub)).contDiffAt (hV₄o.mem_nhds hy)).differentiableAt
        (by norm_num)
    have := fderiv_rhoE_eS hd
    rw [h0] at this
    simp at this
  · ext y
    constructor
    · rintro ⟨hyK, hyV⟩
      refine ⟨hyV, ?_⟩
      have h1 := hch.nonneg hyK (interior_subset (hV₄U y hyV))
      rw [hfact y (hV₄sub hyV)] at h1
      by_contra hneg
      have := mul_neg_of_neg_of_pos (not_le.1 hneg) (hV₄pos y hyV)
      linarith
    · rintro ⟨hyV, hy0⟩
      refine ⟨hch.mem_of_nonneg (interior_subset (hV₄U y hyV)) ?_, hyV⟩
      rw [hfact y (hV₄sub hyV)]
      exact mul_nonneg hy0 (hV₄pos y hyV).le
  · rintro y ⟨hyV, hyK⟩
    have hF := hch.2.2.2.2.2.2.2 y ⟨interior_subset (hV₄U y hyV), hyK⟩
    have hρpos := hch.pos (hV₄U y hyV) hyK
    have hhpos := hV₄pos y hyV
    rw [hfact y (hV₄sub hyV)] at hρpos hF
    have hrpos : 0 < rhoE K0 y := pos_of_mul_pos_left hρpos hhpos.le
    rw [hF, Real.log_mul hrpos.ne' hhpos.ne']
    ring

/-! ### Derivatives of `ρ_E` -/

lemma rhoE_line (w v : EuclideanSpace ℝ (Fin (d + 2))) (τ : ℝ) :
    rhoE K0 (w + τ • v) = (w 0 + τ * v 0) -
      (w 1 + τ * v 1) * energy K0 ((w 1 + τ * v 1)⁻¹ • (qOf w + τ • qOf v)) := by
  have h0 : (w + τ • v : EuclideanSpace ℝ (Fin (d + 2))) 0 = w 0 + τ * v 0 := by simp
  have h1 : (w + τ • v : EuclideanSpace ℝ (Fin (d + 2))) 1 = w 1 + τ * v 1 := by simp
  have hq : qOf (w + τ • v) = qOf w + τ • qOf v := by
    rw [← qOfL_apply, map_add, map_smul]; rfl
  rw [rhoE, h0, h1, hq]

/-- The derivative of `ρ_E` along a line:
`Dρ_E(w) v = v_s - v_t ℰ(q') - ∇ℰ(q') · (v_q - v_t q')` with `q' = q_w / t_w`. -/
lemma hasDerivAt_rhoE_line {w v : EuclideanSpace ℝ (Fin (d + 2))} (hw : w 1 ≠ 0)
    (hE : DifferentiableAt ℝ (energy K0) ((w 1)⁻¹ • qOf w)) :
    HasDerivAt (fun τ : ℝ => rhoE K0 (w + τ • v))
      (v 0 - v 1 * energy K0 ((w 1)⁻¹ • qOf w) -
        inner ℝ (gradient (energy K0) ((w 1)⁻¹ • qOf w)) (qOf v - v 1 • ((w 1)⁻¹ • qOf w))) 0 := by
  have hfun : (fun τ : ℝ => rhoE K0 (w + τ • v)) = fun τ => (w 0 + τ * v 0) -
      (w 1 + τ * v 1) * energy K0 ((w 1 + τ * v 1)⁻¹ • (qOf w + τ • qOf v)) :=
    funext (rhoE_line w v)
  rw [hfun]
  have ha : HasDerivAt (fun τ : ℝ => w 0 + τ * v 0) (v 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (w 0)
  have hb : HasDerivAt (fun τ : ℝ => w 1 + τ * v 1) (v 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (w 1)
  have hb0 : w 1 + (0 : ℝ) * v 1 ≠ 0 := by simpa using hw
  have hbinv : HasDerivAt (fun τ : ℝ => (w 1 + τ * v 1)⁻¹) (-(v 1) / (w 1) ^ 2) 0 := by
    have := hb.fun_inv hb0
    simpa using this
  have hc : HasDerivAt (fun τ : ℝ => qOf w + τ • qOf v) (qOf v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (qOf v)).const_add (qOf w)
  have hπ : HasDerivAt (fun τ : ℝ => (w 1 + τ * v 1)⁻¹ • (qOf w + τ • qOf v))
      ((w 1)⁻¹ • qOf v + (-(v 1) / (w 1) ^ 2) • qOf w) 0 := by
    have := hbinv.fun_smul hc
    simpa using this
  have hE' : HasFDerivAt (energy K0) (fderiv ℝ (energy K0) ((w 1)⁻¹ • qOf w))
      ((w 1 + (0 : ℝ) * v 1)⁻¹ • (qOf w + (0 : ℝ) • qOf v)) := by
    simpa using hE.hasFDerivAt
  have hcomp := hE'.comp_hasDerivAt (0 : ℝ) hπ
  have hall := ha.fun_sub (hb.fun_mul hcomp)
  refine hall.congr_deriv ?_
  simp only [Function.comp_apply, zero_mul, add_zero, zero_smul]
  rw [← inner_gradient]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
  field_simp
  ring

lemma fderiv_rhoE_apply {w : EuclideanSpace ℝ (Fin (d + 2))} (hw : w 1 ≠ 0)
    (hd : DifferentiableAt ℝ (rhoE K0) w)
    (hE : DifferentiableAt ℝ (energy K0) ((w 1)⁻¹ • qOf w)) (v : EuclideanSpace ℝ (Fin (d + 2))) :
    fderiv ℝ (rhoE K0) w v = v 0 - v 1 * energy K0 ((w 1)⁻¹ • qOf w) -
      inner ℝ (gradient (energy K0) ((w 1)⁻¹ • qOf w)) (qOf v - v 1 • ((w 1)⁻¹ • qOf w)) := by
  have h1 : HasDerivAt (fun τ : ℝ => rhoE K0 (w + τ • v)) (fderiv ℝ (rhoE K0) w v) 0 := by
    have h0 : HasFDerivAt (rhoE K0) (fderiv ℝ (rhoE K0) w) (w + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hd.hasFDerivAt
    exact h0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line w v 0)
  exact h1.unique (hasDerivAt_rhoE_line hw hE)

lemma differentiableAt_gradient_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (gradient f) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (gradient f) x := by
    rw [gradient_eq_dualSymm]
    exact dualSymm.contDiff.contDiffAt.comp x h1
  exact h2.differentiableAt (by norm_num)

/-- **The Hessian of `ρ_E`** at a point with `t = 1`:
`D²ρ_E(u)[v, v] = -∇²ℰ(q)[v_q - v_t q, v_q - v_t q]`. -/
lemma hess_rhoE {V : Set (EuclideanSpace ℝ (Fin (d + 2)))} (hV : IsOpen V)
    (hρ : ContDiffOn ℝ 2 (rhoE K0) V)
    (hVE : ∀ w ∈ V, 0 < w 1 ∧ ContDiffAt ℝ 2 (energy K0) ((w 1)⁻¹ • qOf w))
    {u : EuclideanSpace ℝ (Fin (d + 2))} (hu : u ∈ V) (hu1 : u 1 = 1)
    (v : EuclideanSpace ℝ (Fin (d + 2))) :
    hess (rhoE K0) u v = -hess (energy K0) (qOf u) (qOf v - v 1 • qOf u) := by
  have hL : HasDerivAt (fun τ : ℝ => inner ℝ (gradient (rhoE K0) (u + τ • v)) v)
      (inner ℝ (hessOp (rhoE K0) u v) v) 0 := by
    have := hasDerivAt_line_grad₂ hV hρ (y := u) (v := v) v (t := 0) (by simpa using hu)
    rwa [zero_smul, add_zero] at this
  have hline : Tendsto (fun τ : ℝ => u + τ • v) (𝓝 0) (𝓝 u) := by
    have hc : Continuous fun τ : ℝ => u + τ • v := by fun_prop
    simpa using hc.tendsto 0
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), u + τ • v ∈ V := hline.eventually (hV.mem_nhds hu)
  have heq : (fun τ : ℝ => inner ℝ (gradient (rhoE K0) (u + τ • v)) v) =ᶠ[𝓝 0] fun τ =>
      v 0 - v 1 * energy K0 (((u + τ • v) 1)⁻¹ • qOf (u + τ • v)) -
        inner ℝ (gradient (energy K0) (((u + τ • v) 1)⁻¹ • qOf (u + τ • v)))
          (qOf v - v 1 • (((u + τ • v) 1)⁻¹ • qOf (u + τ • v))) := by
    filter_upwards [hev] with τ hτ
    obtain ⟨ht, hE⟩ := hVE _ hτ
    rw [inner_gradient, fderiv_rhoE_apply ht.ne' ((hρ.contDiffAt (hV.mem_nhds hτ)).differentiableAt
      (by norm_num)) (hE.differentiableAt (by norm_num))]
  -- the projection along the line
  have hπ : HasDerivAt (fun τ : ℝ => ((u + τ • v) 1)⁻¹ • qOf (u + τ • v)) (qOf v - v 1 • qOf u) 0 := by
    have e : (fun τ : ℝ => ((u + τ • v) 1)⁻¹ • qOf (u + τ • v)) =
        fun τ => (1 + τ * v 1)⁻¹ • (qOf u + τ • qOf v) := by
      funext τ
      have h1 : (u + τ • v : EuclideanSpace ℝ (Fin (d + 2))) 1 = 1 + τ * v 1 := by simp [hu1]
      have h2 : qOf (u + τ • v) = qOf u + τ • qOf v := by
        rw [← qOfL_apply, map_add, map_smul]; rfl
      rw [h1, h2]
    rw [e]
    have hb : HasDerivAt (fun τ : ℝ => 1 + τ * v 1) (v 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (1 : ℝ)
    have hbinv := hb.fun_inv (by simp)
    have hc : HasDerivAt (fun τ : ℝ => qOf u + τ • qOf v) (qOf v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (qOf v)).const_add (qOf u)
    refine (hbinv.fun_smul hc).congr_deriv ?_
    simp only [zero_mul, add_zero, inv_one, one_smul, zero_smul, one_pow, div_one]
    rw [neg_smul, sub_eq_add_neg, add_comm]
  have hπ0 : ((u + (0 : ℝ) • v) 1)⁻¹ • qOf (u + (0 : ℝ) • v) = qOf u := by
    simp [hu1]
  have hE2 : ContDiffAt ℝ 2 (energy K0) (qOf u) := by
    have := (hVE u hu).2; rwa [hu1, inv_one, one_smul] at this
  have hEd : HasFDerivAt (energy K0) (fderiv ℝ (energy K0) (qOf u))
      (((u + (0 : ℝ) • v) 1)⁻¹ • qOf (u + (0 : ℝ) • v)) := by
    rw [hπ0]; exact (hE2.differentiableAt (by norm_num)).hasFDerivAt
  have hgd : HasFDerivAt (gradient (energy K0)) (hessOp (energy K0) (qOf u))
      (((u + (0 : ℝ) • v) 1)⁻¹ • qOf (u + (0 : ℝ) • v)) := by
    rw [hπ0]; exact (differentiableAt_gradient_of_contDiffAt hE2).hasFDerivAt
  have h2 := (hEd.comp_hasDerivAt (0 : ℝ) hπ).const_mul (v 1)
  have h3 := (hgd.comp_hasDerivAt (0 : ℝ) hπ).inner ℝ
    ((hasDerivAt_const (0 : ℝ) (qOf v)).sub (hπ.const_smul (v 1)))
  have hR := ((hasDerivAt_const (0 : ℝ) (v 0)).sub h2).sub h3
  have huniq := hL.unique (hR.congr_of_eventuallyEq heq)
  unfold hess
  rw [huniq]
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, zero_smul, add_zero, hu1, inv_one,
    one_smul]
  rw [← inner_gradient]
  simp only [zero_sub, inner_neg_right, real_inner_smul_right, inner_sub_right]
  ring

end IPM
