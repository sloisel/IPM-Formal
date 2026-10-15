module

public import Formal.PerNodeLemmas
public import Formal.Reduction
public import Formal.Lib.SecondOrder

/-!
# Eliminating the slack (Lemma 6.3): the minimizer in the slack

For `μ > 0` and `q` with `(s, 1, q) ∈ int K₀` for some `s`, the function `s ↦ s + μ F₀(s, 1, q)`
has a unique minimizer, the unique `s` with `1 + μ ∂_s F₀(s, 1, q) = 0`: it is the central point
of the one-node conic program `min s` over `(s, 1, q) ∈ K₀`, to which the results of Section 2
apply.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology

namespace IPM

variable {d : ℕ}

lemma stq_add_eS (s t : ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    s • eS + stq 0 t q = stq s t q := by
  simp [stq, eS, add_assoc]

/-- The one-node conic program `min s` over `(s, 1, q) ∈ K₀`. -/
@[reducible] def slackProg (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (ϑ0 : ℝ) (q : EuclideanSpace ℝ (Fin d)) :
    ConicProgram ℝ where
  n := 1
  N := fun _ => d + 2
  K := fun _ => K0
  F := fun _ => F0
  ϑ := fun _ => ϑ0
  θ := fun _ => 1
  G := fun _ => (1 : ℝ →L[ℝ] ℝ).smulRight eS
  a := fun _ => stq 0 1 q
  c := 1

variable {K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))} {F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
  {ϑ0 : ℝ}

lemma slackProg_u (q : EuclideanSpace ℝ (Fin d)) (s : ℝ) (k : Fin 1) :
    (slackProg K0 F0 ϑ0 q).u s k = stq s 1 q := by
  show (1 : ℝ →L[ℝ] ℝ).smulRight eS s + stq 0 1 q = stq s 1 q
  rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, stq_add_eS]

lemma slackProg_θmin (q : EuclideanSpace ℝ (Fin d)) : (slackProg K0 F0 ϑ0 q).θmin = 1 := by
  simp [ConicProgram.θmin]

lemma slackProg_standing (hK0 : IsRegularCone K0) (hF0 : IsLHSCBarrier K0 F0 ϑ0) (hϑ : 1 ≤ ϑ0)
    {l : EuclideanSpace ℝ (Fin (d + 2))} (hl : l ∈ interior (dualCone K0))
    (hle : inner ℝ l eS = 1) {q : EuclideanSpace ℝ (Fin d)}
    (hq : ∃ s, stq s 1 q ∈ interior K0) : (slackProg K0 F0 ϑ0 q).Standing where
  pos := one_pos
  cone := fun _ => hK0
  barrier := fun _ => hF0
  ϑ_ge_one := fun _ => hϑ
  θ_pos := fun _ => one_pos
  θ_sum := by simp
  injective := fun x hx => by
    have h := congrFun hx 0
    change (1 : ℝ →L[ℝ] ℝ).smulRight eS x = 0 at h
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self] at h
    exact (smul_eq_zero.1 h).resolve_right eS_ne_zero
  primal := by
    obtain ⟨s, hs⟩ := hq
    exact ⟨s, fun k => by rw [slackProg_u]; exact hs⟩
  dual := ⟨fun _ => l, fun _ => hl, fun x => by
    change ∑ _k : Fin 1, inner ℝ l ((1 : ℝ →L[ℝ] ℝ).smulRight eS x) = (1 : ℝ →L[ℝ] ℝ) x
    simp [real_inner_smul_right, hle]⟩

lemma slackProg_φ (q : EuclideanSpace ℝ (Fin d)) (μ s : ℝ) :
    (slackProg K0 F0 ϑ0 q).φ μ s = s / μ + F0 (stq s 1 q) := by
  unfold ConicProgram.φ
  rw [slackProg_θmin, div_one]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
  rw [slackProg_u]
  rfl

lemma slackProg_gradPhi (q : EuclideanSpace ℝ (Fin d)) (μ s v : ℝ) :
    (slackProg K0 F0 ϑ0 q).gradPhi μ s v =
      v * (1 / μ + inner ℝ (gradient F0 (stq s 1 q)) eS) := by
  unfold ConicProgram.gradPhi
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
  rw [slackProg_u]
  change (1 : ℝ →L[ℝ] ℝ) v / μ + inner ℝ (gradient F0 (stq s 1 q))
    ((1 : ℝ →L[ℝ] ℝ).smulRight eS v) = _
  rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, real_inner_smul_right]
  ring

/-- The hypotheses on `K₀` and `F₀` used for the slack. -/
structure SlackHyp (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (ϑ0 : ℝ) : Prop where
  cone : IsRegularCone K0
  barrier : IsLHSCBarrier K0 F0 ϑ0
  ϑ_ge_one : 1 ≤ ϑ0
  dual : ∃ l ∈ interior (dualCone K0), inner ℝ l (eS : EuclideanSpace ℝ (Fin (d + 2))) = 1

lemma SlackHyp.standing (h : SlackHyp K0 F0 ϑ0) {q : EuclideanSpace ℝ (Fin d)}
    (hq : ∃ s, stq s 1 q ∈ interior K0) : (slackProg K0 F0 ϑ0 q).Standing := by
  obtain ⟨l, hl, hle⟩ := h.dual
  exact slackProg_standing h.cone h.barrier h.ϑ_ge_one hl hle hq

/-- `s` minimizes `s + μ F₀(s, 1, q)` exactly when it is the central point of the slack program. -/
lemma slack_isCentral_iff {q : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hμ : 0 < μ) (s : ℝ) :
    (slackProg K0 F0 ϑ0 q).IsCentral μ s ↔ stq s 1 q ∈ interior K0 ∧
      ∀ s', stq s' 1 q ∈ interior K0 → s + μ * F0 (stq s 1 q) ≤ s' + μ * F0 (stq s' 1 q) := by
  have hint : ∀ x : ℝ, (slackProg K0 F0 ϑ0 q).Interior x ↔ stq x 1 q ∈ interior K0 := fun x =>
    ⟨fun h => by have := h 0; rwa [slackProg_u] at this,
      fun h k => by rw [slackProg_u]; exact h⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hint s).1 h1, fun s' hs' => ?_⟩
    have := h2 s' ((hint s').2 hs')
    rw [slackProg_φ, slackProg_φ] at this
    have := mul_le_mul_of_nonneg_left this hμ.le
    field_simp at this
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨(hint s).2 h1, fun s' hs' => ?_⟩
    have := h2 s' ((hint s').1 hs')
    rw [slackProg_φ, slackProg_φ]
    rw [div_add' _ _ _ hμ.ne', div_add' _ _ _ hμ.ne', div_le_div_iff_of_pos_right hμ]
    linarith

/-- **The slack minimizer exists.** -/
lemma SlackHyp.exists_min (h : SlackHyp K0 F0 ϑ0) {q : EuclideanSpace ℝ (Fin d)}
    (hq : ∃ s, stq s 1 q ∈ interior K0) {μ : ℝ} (hμ : 0 < μ) :
    ∃ s, stq s 1 q ∈ interior K0 ∧
      ∀ s', stq s' 1 q ∈ interior K0 → s + μ * F0 (stq s 1 q) ≤ s' + μ * F0 (stq s' 1 q) := by
  obtain ⟨s, hs⟩ := ConicProgram.exists_central (h.standing hq) hμ
  exact ⟨s, (slack_isCentral_iff hμ s).1 hs⟩

/-- **The slack minimizer is unique.** -/
lemma SlackHyp.min_unique (h : SlackHyp K0 F0 ϑ0) {q : EuclideanSpace ℝ (Fin d)}
    (hq : ∃ s, stq s 1 q ∈ interior K0) {μ : ℝ} (hμ : 0 < μ) {s₁ s₂ : ℝ}
    (h₁ : stq s₁ 1 q ∈ interior K0 ∧
      ∀ s', stq s' 1 q ∈ interior K0 → s₁ + μ * F0 (stq s₁ 1 q) ≤ s' + μ * F0 (stq s' 1 q))
    (h₂ : stq s₂ 1 q ∈ interior K0 ∧
      ∀ s', stq s' 1 q ∈ interior K0 → s₂ + μ * F0 (stq s₂ 1 q) ≤ s' + μ * F0 (stq s' 1 q)) :
    s₁ = s₂ :=
  ConicProgram.isCentral_unique (h.standing hq) ((slack_isCentral_iff hμ s₁).2 h₁)
    ((slack_isCentral_iff hμ s₂).2 h₂)

/-- **A stationary point is the minimizer.** -/
lemma SlackHyp.min_of_stationary (h : SlackHyp K0 F0 ϑ0) {q : EuclideanSpace ℝ (Fin d)}
    {μ : ℝ} (hμ : 0 < μ) {s : ℝ} (hs : stq s 1 q ∈ interior K0)
    (hst : 1 + μ * inner ℝ (gradient F0 (stq s 1 q)) eS = 0) :
    ∀ s', stq s' 1 q ∈ interior K0 → s + μ * F0 (stq s 1 q) ≤ s' + μ * F0 (stq s' 1 q) := by
  have hc := ConicProgram.isCentral_of_stationary (h.standing ⟨s, hs⟩) (μ := μ) (x := s)
    (fun k => by rw [slackProg_u]; exact hs) (fun v => by
      rw [slackProg_gradPhi]
      have : 1 / μ + inner ℝ (gradient F0 (stq s 1 q)) eS = 0 := by
        field_simp; linarith
      rw [this, mul_zero])
  exact ((slack_isCentral_iff hμ s).1 hc).2

/-- **The minimizer is stationary.** -/
lemma SlackHyp.stationary_of_min (h : SlackHyp K0 F0 ϑ0) {q : EuclideanSpace ℝ (Fin d)}
    {μ : ℝ} (hμ : 0 < μ) {s : ℝ}
    (hs : stq s 1 q ∈ interior K0 ∧
      ∀ s', stq s' 1 q ∈ interior K0 → s + μ * F0 (stq s 1 q) ≤ s' + μ * F0 (stq s' 1 q)) :
    1 + μ * inner ℝ (gradient F0 (stq s 1 q)) eS = 0 := by
  have hc := (slack_isCentral_iff (ϑ0 := ϑ0) hμ s).2 hs
  have := hc.gradPhi_eq_zero (h.standing ⟨s, hs.1⟩) 1
  rw [slackProg_gradPhi, one_mul] at this
  field_simp at this
  linarith

/-! ### The smoothed energy as a minimum -/

lemma shiftQ_apply_addNat (q : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    shiftQ q (j.addNat 2) = q j := by
  simp [shiftQ, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.val_addNat, Fin.val_inj]

lemma qOf_stq (s t : ℝ) (q : EuclideanSpace ℝ (Fin d)) : qOf (stq s t q) = q := by
  ext j
  simp [qOf, stq, shiftQ_apply_addNat, Fin.ext_iff, Fin.val_addNat]

lemma stq_comb (a s₁ s₂ : ℝ) (q₁ q₂ : EuclideanSpace ℝ (Fin d)) :
    a • stq s₁ 1 q₁ + (1 - a) • stq s₂ 1 q₂ =
      stq (a * s₁ + (1 - a) * s₂) 1 (a • q₁ + (1 - a) • q₂) := by
  simp only [stq, map_add, map_smul]
  module

lemma smoothedEnergy_eq {μ : ℝ} {q : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : stq s 1 q ∈ interior K0 ∧
      ∀ s', stq s' 1 q ∈ interior K0 → s + μ * F0 (stq s 1 q) ≤ s' + μ * F0 (stq s' 1 q)) :
    smoothedEnergy K0 F0 μ q = s + μ * F0 (stq s 1 q) := by
  unfold smoothedEnergy
  exact IsLeast.csInf_eq ⟨⟨s, hs.1, rfl⟩, by rintro _ ⟨s', hs', rfl⟩; exact hs.2 s' hs'⟩

/-- The domain `{q : ∃ s, (s, 1, q) ∈ int K₀}` of the smoothed energy. -/
def slackDom (K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {q | ∃ s, stq s 1 q ∈ interior K0}

lemma isOpen_slackDom : IsOpen (slackDom K0) := by
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ => stq p.2 1 p.1 := by
    unfold stq; fun_prop
  have ho : IsOpen {p : EuclideanSpace ℝ (Fin d) × ℝ | stq p.2 1 p.1 ∈ interior K0} :=
    isOpen_interior.preimage hc
  have : slackDom K0 = Prod.fst '' {p : EuclideanSpace ℝ (Fin d) × ℝ | stq p.2 1 p.1 ∈ interior K0} := by
    ext q
    constructor
    · rintro ⟨s, hs⟩; exact ⟨(q, s), hs, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩
  rw [this]
  exact isOpenMap_fst _ ho

lemma SlackHyp.convex_slackDom (h : SlackHyp K0 F0 ϑ0) : Convex ℝ (slackDom K0) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  obtain ⟨s₁, hs₁⟩ := hq₁
  obtain ⟨s₂, hs₂⟩ := hq₂
  obtain rfl : b = 1 - a := by linarith
  refine ⟨a * s₁ + (1 - a) * s₂, ?_⟩
  rw [← stq_comb]
  exact h.cone.convex_interior hs₁ hs₂ ha hb hab

/-- **`g(·; μ)` is strictly convex.** -/
theorem SlackHyp.strictConvexOn (h : SlackHyp K0 F0 ϑ0) {μ : ℝ} (hμ : 0 < μ) :
    StrictConvexOn ℝ (slackDom K0) (smoothedEnergy K0 F0 μ) := by
  refine ⟨h.convex_slackDom, fun q₁ hq₁ q₂ hq₂ hne a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  obtain ⟨s₁, hs₁⟩ := h.exists_min hq₁ hμ
  obtain ⟨s₂, hs₂⟩ := h.exists_min hq₂ hμ
  have hq₃ : a • q₁ + (1 - a) • q₂ ∈ slackDom K0 := h.convex_slackDom hq₁ hq₂ ha.le hb.le hab
  obtain ⟨s₃, hs₃⟩ := h.exists_min hq₃ hμ
  rw [smoothedEnergy_eq hs₁, smoothedEnergy_eq hs₂, smoothedEnergy_eq hs₃]
  have hu : stq s₁ 1 q₁ ≠ stq s₂ 1 q₂ := fun he => hne (by
    have := congrArg qOf he; rwa [qOf_stq, qOf_stq] at this)
  have hF := h.barrier.strictConvex.2 hs₁.1 hs₂.1 hu ha hb hab
  rw [stq_comb] at hF
  have hmem : stq (a * s₁ + (1 - a) * s₂) 1 (a • q₁ + (1 - a) • q₂) ∈ interior K0 := by
    rw [← stq_comb]; exact h.cone.convex_interior hs₁.1 hs₂.1 ha.le hb.le hab
  have h3 := hs₃.2 _ hmem
  simp only [smul_eq_mul] at hF ⊢
  nlinarith [mul_lt_mul_of_pos_left hF hμ]

/-! ### The smoothed energy is `C²`, with Hessian `μ S` -/

/-- The linear part `(q, s) ↦ (s, 0, q)` of `(q, s) ↦ (s, 1, q)`. -/
def slackLin : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).smulRight eS +
    shiftQ.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ)

lemma slackLin_apply (p : EuclideanSpace ℝ (Fin d) × ℝ) : slackLin p = p.2 • eS + shiftQ p.1 :=
  rfl

lemma stq_eq_slackLin (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    stq p.2 1 p.1 = slackLin p + stq 0 1 0 := by
  rw [slackLin_apply]
  simp only [stq, eS, zero_smul, map_zero, zero_add, add_zero]
  abel

/-- **`g(·; μ)` is `C²` near a point `q₀` of its domain, with `∇²g(q₀; μ) = μ S(u₀)`**, where
`u₀ = (s₀, 1, q₀)` is the point of the minimizer `s₀` of the slack. -/
theorem SlackHyp.smoothed_local (h : SlackHyp K0 F0 ϑ0) {μ : ℝ} (hμ : 0 < μ)
    {q₀ : EuclideanSpace ℝ (Fin d)} {s₀ : ℝ} (hs₀ : stq s₀ 1 q₀ ∈ interior K0)
    (hst : 1 + μ * inner ℝ (gradient F0 (stq s₀ 1 q₀)) eS = 0) :
    ContDiffAt ℝ 2 (smoothedEnergy K0 F0 μ) q₀ ∧
      (∀ v, hess (smoothedEnergy K0 F0 μ) q₀ v = μ * schurB (hessOp F0 (stq s₀ 1 q₀)) v v) ∧
      ∀ w, fderiv ℝ (smoothedEnergy K0 F0 μ) q₀ w =
        μ * inner ℝ (gradient F0 (stq s₀ 1 q₀)) (shiftQ w) := by
  have hU : IsOpen (interior K0) := isOpen_interior
  have hF3 : ContDiffOn ℝ 3 F0 (interior K0) := h.barrier.contDiff
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : EuclideanSpace ℝ (Fin (d + 2)), c₁ = stq 0 1 0 := ⟨_, rfl⟩
  have hu : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, stq p.2 1 p.1 = slackLin p + c₁ := fun p => by
    rw [hc₁]; exact stq_eq_slackLin p
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = stq s₀ 1 q₀ := ⟨_, rfl⟩
  have hu₀int : u₀ ∈ interior K0 := hu₀ ▸ hs₀
  obtain ⟨H, hH⟩ : ∃ H, H = hessOp F0 u₀ := ⟨_, rfl⟩
  rw [← hu₀, ← hH]
  have hHpd : IsPosDef H := hH ▸ barrier_hessOp_posDef h.barrier hu₀int
  have hp₀ : slackLin (q₀, s₀) + c₁ = u₀ := by rw [← hu (q₀, s₀), hu₀]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ,
      Φ = fun p => (p.1, inner ℝ eS (gradient F0 (slackLin p + c₁))) := ⟨_, rfl⟩
  -- `Φ` is `C²` near `(q₀, s₀)`
  have hg : ContDiffAt ℝ 2 (gradient F0) (slackLin (q₀, s₀) + c₁) := by
    rw [hp₀]; exact (contDiffOn_gradient hU hF3).contDiffAt (hU.mem_nhds hu₀int)
  have hsmooth : ContDiffAt ℝ 2 Φ (q₀, s₀) := by
    rw [hΦ]
    refine contDiffAt_fst.prodMk ?_
    have hL : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin d) × ℝ => slackLin p + c₁) (q₀, s₀) :=
      (slackLin.contDiff.add contDiff_const).contDiffAt
    exact contDiffAt_const.inner ℝ
      (ContDiffAt.comp (g := gradient F0) (f := fun p => slackLin p + c₁) (q₀, s₀) hg hL)
  -- its derivative
  obtain ⟨Dm, hDm⟩ : ∃ Dm : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ),
      Dm = (ContinuousLinearMap.fst ℝ _ ℝ).prod ((innerSL ℝ eS).comp (H.comp slackLin)) :=
    ⟨_, rfl⟩
  have hgd : HasFDerivAt (gradient F0) H u₀ :=
    hH ▸ (differentiableAt_gradient hU hF3 hu₀int).hasFDerivAt
  have hΦd : HasFDerivAt Φ Dm (q₀, s₀) := by
    rw [hΦ, hDm]
    refine hasFDerivAt_fst.prodMk ?_
    have hL : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ => slackLin p + c₁) slackLin
        (q₀, s₀) := slackLin.hasFDerivAt.add_const c₁
    have hgd' : HasFDerivAt (gradient F0) H (slackLin (q₀, s₀) + c₁) := by rw [hp₀]; exact hgd
    exact (innerSL ℝ eS).hasFDerivAt.comp (q₀, s₀)
      (HasFDerivAt.comp (g := gradient F0) (q₀, s₀) hgd' hL)
  have ha := schur_a_pos hHpd
  have hinj : Function.Injective Dm := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : w.1 = 0 := by
      have := congrArg Prod.fst hw; rw [hDm] at this; simpa using this
    have h2 : inner ℝ eS (H (slackLin w)) = 0 := by
      have := congrArg Prod.snd hw; rw [hDm] at this; simpa using this
    rw [slackLin_apply, h1, map_zero, add_zero, map_smul, inner_smul_right, real_inner_comm] at h2
    have h3 : w.2 = 0 := by
      rcases mul_eq_zero.1 h2 with h' | h'
      · exact h'
      · linarith
    exact Prod.ext h1 h3
  have hsurj : Function.Surjective Dm :=
    LinearMap.injective_iff_surjective (f := Dm.toLinearMap) |>.1 hinj
  obtain ⟨E, hE⟩ : ∃ E : (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ),
      (E : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ)) = Dm :=
    ⟨(LinearEquiv.ofBijective Dm.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, by
      ext v <;> rfl⟩
  have hΦE : HasFDerivAt Φ (E : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] _) (q₀, s₀) := by
    rw [hE]; exact hΦd
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hstrict := hsmooth.hasStrictFDerivAt' hΦE hn
  have hψ := hsmooth.to_localInverse hΦE hn
  have hψ₀ := hsmooth.localInverse_apply_image hΦE hn
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = hsmooth.localInverse hΦE hn := ⟨_, rfl⟩
  rw [← hψdef] at hψ hψ₀
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = inner ℝ eS (gradient F0 u₀) := ⟨_, rfl⟩
  have hΦp₀ : Φ (q₀, s₀) = (q₀, c₀) := by
    rw [hΦ, hc₀]
    show (q₀, inner ℝ eS (gradient F0 (slackLin (q₀, s₀) + c₁))) = _
    rw [hp₀]
  rw [hΦp₀] at hψ hψ₀
  have hpath : Tendsto (fun q => (q, c₀)) (𝓝 q₀) (𝓝 (Φ (q₀, s₀))) := by
    rw [hΦp₀]; exact (continuous_id.prodMk continuous_const).tendsto q₀
  have ev1 : ∀ᶠ q in 𝓝 q₀, Φ (ψ (q, c₀)) = (q, c₀) := by
    rw [hψdef]; exact hpath.eventually hstrict.eventually_right_inverse
  have hV : IsOpen {p : EuclideanSpace ℝ (Fin d) × ℝ | slackLin p + c₁ ∈ interior K0} :=
    hU.preimage (slackLin.continuous.add continuous_const)
  have ev2 : ∀ᶠ q in 𝓝 q₀,
      ψ (q, c₀) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | slackLin p + c₁ ∈ interior K0} := by
    have ht := hstrict.localInverse_tendsto.comp hpath
    have hmem : (q₀, s₀) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | slackLin p + c₁ ∈ interior K0} := by
      show slackLin (q₀, s₀) + c₁ ∈ interior K0
      rw [hp₀]; exact hu₀int
    rw [hψdef]; exact ht.eventually (hV.mem_nhds hmem)
  -- the minimizer of the slack near `q₀`
  obtain ⟨σf, hσf⟩ : ∃ σf : EuclideanSpace ℝ (Fin d) → ℝ, σf = fun q => (ψ (q, c₀)).2 :=
    ⟨_, rfl⟩
  have hσ₀ : σf q₀ = s₀ := by rw [hσf]; simp only [hψ₀]
  have hũ : ∀ q, stq (σf q) 1 q = slackLin (q, σf q) + c₁ := fun q => hu (q, σf q)
  have good : ∀ᶠ q in 𝓝 q₀, stq (σf q) 1 q ∈ interior K0 ∧
      inner ℝ (gradient F0 (stq (σf q) 1 q)) eS = c₀ := by
    filter_upwards [ev1, ev2] with q h1 h2
    have e1 : (ψ (q, c₀)).1 = q := by
      have := congrArg Prod.fst h1; rw [hΦ] at this; exact this
    have e2 : inner ℝ eS (gradient F0 (slackLin (ψ (q, c₀)) + c₁)) = c₀ := by
      have := congrArg Prod.snd h1; rw [hΦ] at this; exact this
    have e3 : stq (σf q) 1 q = slackLin (ψ (q, c₀)) + c₁ := by
      have := hu (ψ (q, c₀)); rw [e1] at this; rw [hσf]; exact this
    rw [e3, real_inner_comm, e2]
    exact ⟨h2, rfl⟩
  have hc₀μ : 1 + μ * c₀ = 0 := by rw [hc₀, real_inner_comm, hu₀]; exact hst
  have hstat : ∀ q, inner ℝ (gradient F0 (stq (σf q) 1 q)) eS = c₀ →
      1 + μ * inner ℝ (gradient F0 (stq (σf q) 1 q)) eS = 0 := fun q hq => by rw [hq]; exact hc₀μ
  have hgeq : smoothedEnergy K0 F0 μ =ᶠ[𝓝 q₀] fun q => σf q + μ * F0 (stq (σf q) 1 q) := by
    filter_upwards [good] with q hq
    exact smoothedEnergy_eq ⟨hq.1, h.min_of_stationary hμ hq.1 (hstat q hq.2)⟩
  -- smoothness
  have hσ : ContDiffAt ℝ 2 σf q₀ := by
    rw [hσf]
    exact (hψ.comp q₀ (contDiffAt_id.prodMk contDiffAt_const)).snd
  have hũc : ContDiffAt ℝ 2 (fun q => stq (σf q) 1 q) q₀ := by
    have : (fun q => stq (σf q) 1 q) = fun q => slackLin (q, σf q) + c₁ := funext hũ
    rw [this]
    exact (slackLin.contDiff.contDiffAt.comp q₀ (contDiffAt_id.prodMk hσ)).add contDiffAt_const
  have hF2 : ContDiffAt ℝ 2 F0 (stq (σf q₀) 1 q₀) := by
    rw [hσ₀, ← hu₀]; exact (hF3.contDiffAt (hU.mem_nhds hu₀int)).of_le (by norm_num)
  have hgt : ContDiffAt ℝ 2 (fun q => σf q + μ * F0 (stq (σf q) 1 q)) q₀ :=
    hσ.add (contDiffAt_const.mul (ContDiffAt.comp (g := F0) q₀ hF2 hũc))
  have hC2 : ContDiffAt ℝ 2 (smoothedEnergy K0 F0 μ) q₀ := hgt.congr_of_eventuallyEq hgeq
  -- the derivative of `g` near `q₀`: `Dg(q) w = μ ⟨∇F₀(u(q)), (0, 0, w)⟩`
  have hσev : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ 2 σf q := hσ.eventually (by simp)
  have hgrad : ∀ᶠ q in 𝓝 q₀, ∀ w, fderiv ℝ (smoothedEnergy K0 F0 μ) q w =
      μ * inner ℝ (gradient F0 (stq (σf q) 1 q)) (shiftQ w) := by
    filter_upwards [hgeq.eventuallyEq_nhds, good, hσev] with q hq1 hq2 hq3 w
    rw [hq1.fderiv_eq]
    have hσd : HasFDerivAt σf (fderiv ℝ σf q) q := (hq3.differentiableAt (by norm_num)).hasFDerivAt
    have hũd : HasFDerivAt (fun q => stq (σf q) 1 q)
        (slackLin.comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ σf q))) q := by
      have : (fun q => stq (σf q) 1 q) = fun q => slackLin (q, σf q) + c₁ := funext hũ
      rw [this]
      exact (slackLin.hasFDerivAt.comp q ((hasFDerivAt_id q).prodMk hσd)).add_const c₁
    have hFd : HasFDerivAt F0 (fderiv ℝ F0 (stq (σf q) 1 q)) (stq (σf q) 1 q) :=
      (differentiableAt_of_C3 hU hF3 hq2.1).hasFDerivAt
    have hall : HasFDerivAt (fun q => σf q + μ * F0 (stq (σf q) 1 q))
        (fderiv ℝ σf q + μ • ((fderiv ℝ F0 (stq (σf q) 1 q)).comp
          (slackLin.comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ σf q))))) q :=
      hσd.add ((HasFDerivAt.comp (g := F0) (f := fun q => stq (σf q) 1 q) q hFd hũd).const_mul μ)
    rw [hall.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← inner_gradient F0, slackLin_apply]
    simp only [inner_add_right, inner_smul_right]
    linear_combination (fderiv ℝ σf q w) * hstat q hq2.2
  refine ⟨hC2, fun v => ?_, fun w => ?_⟩
  swap
  · have := hgrad.self_of_nhds w
    rw [hσ₀, ← hu₀] at this
    exact this
  -- `∇g` is differentiable at `q₀`
  have hgC1 : DifferentiableAt ℝ (gradient (smoothedEnergy K0 F0 μ)) q₀ := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ (smoothedEnergy K0 F0 μ)) q₀ :=
      hC2.fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 1 (gradient (smoothedEnergy K0 F0 μ)) q₀ := by
      rw [gradient_eq_dualSymm]
      exact dualSymm.contDiff.contDiffAt.comp q₀ h1
    exact h2.differentiableAt (by norm_num)
  have hline : Tendsto (fun t : ℝ => q₀ + t • v) (𝓝 0) (𝓝 q₀) := by
    have hc : Continuous (fun t : ℝ => q₀ + t • v) := by fun_prop
    simpa using hc.tendsto 0
  -- the point `u` along the line
  have hσd₀ : HasFDerivAt σf (fderiv ℝ σf q₀) (q₀ + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact (hσ.differentiableAt (by norm_num)).hasFDerivAt
  have hσline : HasDerivAt (fun t : ℝ => σf (q₀ + t • v)) (fderiv ℝ σf q₀ v) 0 :=
    hσd₀.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line q₀ v 0)
  have hũline : HasDerivAt (fun t : ℝ => slackLin (q₀ + t • v, σf (q₀ + t • v)) + c₁)
      (slackLin (v, fderiv ℝ σf q₀ v)) 0 :=
    (slackLin.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_line q₀ v 0).prodMk hσline)).add_const c₁
  have hgd' : HasFDerivAt (gradient F0) H
      (slackLin (q₀ + (0 : ℝ) • v, σf (q₀ + (0 : ℝ) • v)) + c₁) := by
    rw [zero_smul, add_zero, hσ₀, hp₀]; exact hgd
  have hdir : ∀ w, HasDerivAt
      (fun t : ℝ => inner ℝ (gradient F0 (stq (σf (q₀ + t • v)) 1 (q₀ + t • v))) w)
      (inner ℝ (H (slackLin (v, fderiv ℝ σf q₀ v))) w) 0 := fun w => by
    have h2 := (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hgd' hũline).inner ℝ
      (hasDerivAt_const (0 : ℝ) w)
    simp only [inner_zero_right, zero_add] at h2
    simp_rw [hũ]
    exact h2
  -- the stationarity along the line
  have hconst : (fun t : ℝ => inner ℝ (gradient F0 (stq (σf (q₀ + t • v)) 1 (q₀ + t • v))) eS)
      =ᶠ[𝓝 0] fun _ => c₀ := by
    filter_upwards [hline.eventually good] with t ht
    exact ht.2
  have h0 : inner ℝ (H (slackLin (v, fderiv ℝ σf q₀ v))) eS = 0 :=
    (hdir eS).unique ((hasDerivAt_const (0 : ℝ) c₀).congr_of_eventuallyEq hconst)
  -- the gradient of `g` along the line
  have hgline : (fun t : ℝ => inner ℝ (gradient (smoothedEnergy K0 F0 μ) (q₀ + t • v)) v)
      =ᶠ[𝓝 0] fun t =>
        μ * inner ℝ (gradient F0 (stq (σf (q₀ + t • v)) 1 (q₀ + t • v))) (shiftQ v) := by
    filter_upwards [hline.eventually hgrad] with t ht
    rw [inner_gradient, ht]
  have hL : HasDerivAt (fun t : ℝ => inner ℝ (gradient (smoothedEnergy K0 F0 μ) (q₀ + t • v)) v)
      (inner ℝ (hessOp (smoothedEnergy K0 F0 μ) q₀ v) v) 0 := by
    have h1 : HasFDerivAt (gradient (smoothedEnergy K0 F0 μ))
        (hessOp (smoothedEnergy K0 F0 μ) q₀) (q₀ + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hgC1.hasFDerivAt
    have h2 := (h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line q₀ v 0)).inner ℝ
      (hasDerivAt_const (0 : ℝ) v)
    simp only [inner_zero_right, zero_add] at h2
    exact h2
  have hval : inner ℝ (hessOp (smoothedEnergy K0 F0 μ) q₀ v) v =
      μ * inner ℝ (H (slackLin (v, fderiv ℝ σf q₀ v))) (shiftQ v) :=
    hL.unique (((hdir (shiftQ v)).const_mul μ).congr_of_eventuallyEq hgline)
  -- the Schur complement
  rw [slackLin_apply] at h0 hval
  have e1 := pair_expand hHpd (fderiv ℝ σf q₀ v) 1 v 0
  have e2 := pair_expand hHpd (fderiv ℝ σf q₀ v) 0 v v
  simp only [one_smul, map_zero, add_zero, zero_smul, zero_add, inner_zero_right, mul_zero,
    one_mul, zero_mul] at e1 e2
  simp only at h0 hval
  rw [e1] at h0
  unfold hess
  rw [hval, e2]
  have hσ' : fderiv ℝ σf q₀ v = -(inner ℝ (H eS) (shiftQ v)) / inner ℝ (H eS) eS := by
    field_simp; linarith
  rw [hσ']
  unfold schurB
  field_simp
  ring

/-- **`g(·; μ)` is `C²` on its domain.** -/
theorem SlackHyp.contDiffOn (h : SlackHyp K0 F0 ϑ0) {μ : ℝ} (hμ : 0 < μ) :
    ContDiffOn ℝ 2 (smoothedEnergy K0 F0 μ) (slackDom K0) := fun q hq => by
  obtain ⟨s, hs⟩ := h.exists_min hq hμ
  exact (h.smoothed_local hμ hs.1 (h.stationary_of_min hμ hs)).1.contDiffWithinAt

/-! ### The discretization -/

namespace Discretization

variable {D : Discretization d}

lemma u_toConic (x : D.Var) (k : Fin D.n) :
    (D.toConic K0 F0 ϑ0).u x k = stq (x.2 k) 1 (D.nodalGrad x k) := by
  show (D.toConic K0 F0 ϑ0).G k x + stq 0 1 (D.gradBd k) = _
  rw [toConic_G]
  simp only [stq, nodalGrad, map_add, zero_smul, zero_add, add_zero, one_smul]
  abel

lemma c_toConic (x : D.Var) :
    (D.toConic K0 F0 ϑ0).c x = D.load x.1 + ∑ k, D.ω k * x.2 k := by
  simp [toConic, ConicProgram.uniform]

lemma c_single (k : Fin D.n) :
    (D.toConic K0 F0 ϑ0).c ((0 : EuclideanSpace ℝ (Fin D.m)), (Pi.single k 1 : Fin D.n → ℝ)) =
      D.ω k := by
  rw [c_toConic]
  simp [Pi.single_apply]

lemma toConic_G_single (k j : Fin D.n) :
    (D.toConic K0 F0 ϑ0).G j ((0 : EuclideanSpace ℝ (Fin D.m)), (Pi.single k 1 : Fin D.n → ℝ)) =
      (Pi.single k (1 : ℝ) : Fin D.n → ℝ) j • eS := by
  rw [toConic_G, stq_zero]
  simp

lemma sum_single {f : Fin D.n → EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
    (hf : ∀ j, f j 0 = 0) (k : Fin D.n) :
    ∑ j, f j ((D.toConic K0 F0 ϑ0).G j
      ((0 : EuclideanSpace ℝ (Fin D.m)), (Pi.single k 1 : Fin D.n → ℝ))) = f k eS := by
  rw [Finset.sum_eq_single k (fun j _ hj => by
      rw [toConic_G_single, Pi.single_eq_of_ne hj, zero_smul, hf])
    (fun h => absurd (Finset.mem_univ k) h), toConic_G_single, Pi.single_eq_same, one_smul]

/-- The hypotheses on `K₀` and `F₀` for the slack follow from the standing hypotheses. -/
lemma slackHyp (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k) :
    SlackHyp K0 F0 ϑ0 := by
  obtain ⟨k₀⟩ : Nonempty (Fin D.n) := ⟨⟨0, hP.pos⟩⟩
  obtain ⟨l, hl, hdual⟩ := hP.dual
  refine ⟨hP.cone k₀, hP.barrier k₀, hP.ϑ_ge_one k₀, ⟨(D.ω k₀)⁻¹ • l k₀,
    ConicProgram.smul_mem_interior_dualCone (hl k₀) (inv_pos.2 (hω k₀)), ?_⟩⟩
  have h := hdual ((0 : EuclideanSpace ℝ (Fin D.m)), Pi.single k₀ 1)
  rw [c_single, sum_single (f := fun j v => inner ℝ (l j) v) (fun j => inner_zero_right _)] at h
  rw [real_inner_smul_left, h]
  field_simp [(hω k₀).ne']

/-- At a central point the slack `s_k` is stationary for `g(q_k; μ_k)`, `μ_k = μ θ_k / ω_k`. -/
lemma central_slack_stationary (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k)
    {μ : ℝ} (hμ : 0 < μ) {x : D.Var} (hx : (D.toConic K0 F0 ϑ0).IsCentral μ x) (k : Fin D.n) :
    1 + μ * D.θ k / D.ω k * inner ℝ (gradient F0 (stq (x.2 k) 1 (D.nodalGrad x k))) eS = 0 := by
  have h := hx.gradPhi_eq_zero hP ((0 : EuclideanSpace ℝ (Fin D.m)), Pi.single k 1)
  unfold ConicProgram.gradPhi at h
  rw [c_single, sum_single (f := fun j v => (D.toConic K0 F0 ϑ0).θ j *
      inner ℝ (gradient ((D.toConic K0 F0 ϑ0).F j) ((D.toConic K0 F0 ϑ0).u x j)) v)
    (fun j => by simp only [inner_zero_right, mul_zero]), u_toConic] at h
  have hωk := hω k
  have h2 : D.ω k / μ + D.θ k * inner ℝ (gradient F0 (stq (x.2 k) 1 (D.nodalGrad x k))) eS = 0 :=
    h
  field_simp
  field_simp at h2
  linarith

/-- The Hessian of the smoothed energy at a central point is `μ` times the Schur complement. -/
lemma hess_smoothed_central (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k)
    {μ : ℝ} (hμ : 0 < μ) {x : D.Var} (hx : (D.toConic K0 F0 ϑ0).IsCentral μ x) (k : Fin D.n)
    (v : EuclideanSpace ℝ (Fin d)) :
    D.ω k / D.θ k * hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v =
      μ * schur F0 ((D.toConic K0 F0 ϑ0).u x k) v := by
  have hS := D.slackHyp hP hω
  have hθ := hP.θ_pos k
  have hωk := hω k
  have hint : stq (x.2 k) 1 (D.nodalGrad x k) ∈ interior K0 := by
    rw [← u_toConic]; exact hx.1 k
  have hμk : 0 < μ * D.θ k / D.ω k := div_pos (mul_pos hμ hθ) hωk
  rw [(hS.smoothed_local hμk hint (central_slack_stationary hP hω hμ hx k)).2.1 v, u_toConic,
    schur_eq_schurB (barrier_hessOp_posDef hS.barrier hint)]
  field_simp

/-- **The central point minimizes the reduced objective.** -/
theorem reduced_min (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k) {μ : ℝ}
    (hμ : 0 < μ) {x : D.Var} (hx : (D.toConic K0 F0 ϑ0).IsCentral μ x)
    (z : EuclideanSpace ℝ (Fin D.m))
    (hz : ∀ k, ∃ s, stq s 1 (D.gradBd k + D.grad k z) ∈ interior K0) :
    D.reduced K0 F0 μ x.1 ≤ D.reduced K0 F0 μ z := by
  have hS := D.slackHyp hP hω
  have hμk : ∀ k, 0 < μ * D.θ k / D.ω k := fun k => div_pos (mul_pos hμ (hP.θ_pos k)) (hω k)
  choose s' hs' using fun k => hS.exists_min (hz k) (hμk k)
  have hx' : (D.toConic K0 F0 ϑ0).Interior (z, s') := fun k => by
    rw [u_toConic]; exact (hs' k).1
  have hle : (D.load x.1 + ∑ k, D.ω k * x.2 k) / μ +
      ∑ k, D.θ k * F0 (stq (x.2 k) 1 (D.nodalGrad x k)) ≤
      (D.load z + ∑ k, D.ω k * s' k) / μ +
        ∑ k, D.θ k * F0 (stq (s' k) 1 (D.gradBd k + D.grad k z)) := by
    have := hx.2 (z, s') hx'
    unfold ConicProgram.φ at this
    rw [div_le_div_iff_of_pos_right hP.θmin_pos, c_toConic, c_toConic] at this
    simp only [u_toConic] at this
    exact this
  have hgx : ∀ k, smoothedEnergy K0 F0 (μ * D.θ k / D.ω k) (D.gradBd k + D.grad k x.1) =
      x.2 k + μ * D.θ k / D.ω k * F0 (stq (x.2 k) 1 (D.nodalGrad x k)) := fun k => by
    have hint : stq (x.2 k) 1 (D.nodalGrad x k) ∈ interior K0 := by
      rw [← u_toConic]; exact hx.1 k
    exact smoothedEnergy_eq
      ⟨hint, hS.min_of_stationary (hμk k) hint (central_slack_stationary hP hω hμ hx k)⟩
  have hgz : ∀ k, smoothedEnergy K0 F0 (μ * D.θ k / D.ω k) (D.gradBd k + D.grad k z) =
      s' k + μ * D.θ k / D.ω k * F0 (stq (s' k) 1 (D.gradBd k + D.grad k z)) :=
    fun k => smoothedEnergy_eq (hs' k)
  have e : ∀ (s Fv : Fin D.n → ℝ), ∑ k, D.ω k * (s k + μ * D.θ k / D.ω k * Fv k) =
      ∑ k, D.ω k * s k + μ * ∑ k, D.θ k * Fv k := by
    intro s Fv
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (hω k).ne'
    field_simp
  unfold reduced
  simp only [hgx, hgz]
  rw [e (fun k => x.2 k) (fun k => F0 (stq (x.2 k) 1 (D.nodalGrad x k))),
    e s' (fun k => F0 (stq (s' k) 1 (D.gradBd k + D.grad k z)))]
  have := mul_le_mul_of_nonneg_left hle hμ.le
  rw [mul_add, mul_add, mul_div_cancel₀ _ hμ.ne', mul_div_cancel₀ _ hμ.ne'] at this
  linarith

/-- `Λ_{∞,𝒬}(W)` does not change when all the `W_k` are multiplied by the same `c > 0`. -/
lemma gradStab_smul (W : Fin D.n → EuclideanSpace ℝ (Fin d) → ℝ) {c : ℝ} (hc : 0 < c) :
    D.gradStab (fun k v => c * W k v) = D.gradStab W := by
  unfold gradStab
  congr 1
  ext L
  simp only [Set.mem_setOf_eq]
  refine and_congr_right fun _ => ?_
  unfold GradStabBound IsGradProj
  have hsc := Real.sqrt_pos.2 hc
  have hsum : ∀ (q : Fin D.n → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin D.m)),
      ∑ k, D.θ k * (c * W k (D.grad k z - q k)) = c * ∑ k, D.θ k * W k (D.grad k z - q k) :=
    fun q z => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  have hsup : ∀ f : Fin D.n → ℝ,
      (⨆ k, Real.sqrt (c * f k)) = Real.sqrt c * ⨆ k, Real.sqrt (f k) := fun f => by
    simp_rw [Real.sqrt_mul hc.le]
    exact (Real.mul_iSup_of_nonneg (Real.sqrt_nonneg c) _).symm
  simp only [hsum, hsup, mul_le_mul_iff_right₀ hc]
  refine forall_congr' fun q => forall_congr' fun z => imp_congr_right fun _ => ?_
  rw [mul_left_comm L, mul_le_mul_iff_right₀ hsc]

end Discretization

end IPM
