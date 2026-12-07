module

public import Formal.Initial

/-!
# Theorem `t:initial`: Algorithm `alg:start` along stages

A stage `(i, μ)` of Algorithm `alg:start` approximates the minimizer `x̂_i(μ)` of `φ(·; μ)` over `x₀
+ V i`. Theorem `t:initial` (a) bounds the loop of a resolved stage that follows a resolved stage
with a change of level, a short reduction of `μ`, or both at once; the gap at its start is bounded
through the central path (`transition_gap_n`), where `cᵀx(μ)` grows at rate at most `ϑ̄`
(`central_cost_le`). (b) and (c) count the default stages and the descending stages. The proofs work
in the normalized units of `F_θ / θ_min` (`Formal/Normalized.lean`), and the statements are in the
units of the paper.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

section StageTools

variable {P : ConicProgram X}

/-- The local norms at two points within per-node distance `1/4` agree up to the factor `4/3`
(Theorem `t:facts` (a) at each node). -/
lemma localNorm_near (hP : P.Standing) {y y' : P.Y} (hy : ∀ k, y k ∈ interior (P.K k))
    (hρ : P.maxNorm y (y' - y) < 1 / 4) (k : Fin P.n) (w : EuclideanSpace ℝ (Fin (P.N k))) :
    localNorm (P.F k) (y' k) w ≤ 4 / 3 * localNorm (P.F k) (y k) w ∧
      localNorm (P.F k) (y k) w ≤ 4 / 3 * localNorm (P.F k) (y' k) w := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = P.maxNorm y (y' - y) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρdef ▸ wMax_nonneg _ _
  have hρ4 : ρ < 1 / 4 := hρdef ▸ hρ
  have hcmp := hess_cmp hP hy hρdef (by linarith)
  have h916 : (9 / 16 : ℝ) ≤ (1 - ρ) ^ 2 := by nlinarith
  have h1ρ : 0 < (1 - ρ) ^ 2 := by positivity
  obtain ⟨c1, c2⟩ := hcmp k w
  have hq : 0 ≤ inner ℝ (P.H y k w) w := barrier_hess_nonneg (hP.barrier k) (hy k) w
  have e : localNorm (P.F k) (y k) w = Real.sqrt (inner ℝ (P.H y k w) w) := rfl
  have e' : localNorm (P.F k) (y' k) w = Real.sqrt (inner ℝ (P.H y' k w) w) := rfl
  have hsq : ∀ a : ℝ, 0 ≤ a → Real.sqrt ((4 / 3) ^ 2 * a) = 4 / 3 * Real.sqrt a := fun a _ => by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e, e']
  constructor
  · have : inner ℝ (P.H y' k w) w ≤ (4 / 3) ^ 2 * inner ℝ (P.H y k w) w := by
      refine c2.trans ?_
      rw [div_le_iff₀ h1ρ]
      nlinarith [mul_le_mul_of_nonneg_left h916 hq]
    exact (Real.sqrt_le_sqrt this).trans_eq (hsq _ hq)
  · have hq' : 0 ≤ inner ℝ (P.H y' k w) w := le_trans (by positivity) c1
    have : inner ℝ (P.H y k w) w ≤ (4 / 3) ^ 2 * inner ℝ (P.H y' k w) w := by
      nlinarith [mul_le_mul_of_nonneg_left h916 hq]
    exact (Real.sqrt_le_sqrt this).trans_eq (hsq _ hq')

/-- **The lower bound of (e:twosided) on a level:** if `κ > 0` bounds `κ_i` at `x` (in the
normalized units) and `y - x ∈ V`, then `∇φ(x)ᵀ(y - x)/θ_min + κ⁻² ϖ(κ s) ≤ φn(y) - φn(x)`, where `s
= ‖G(y - x)‖_{u,2}`, normalized. -/
lemma level_lower_k (hP : P.Standing) (μ : ℝ) {V : Submodule ℝ X} {x y : X} (hx : P.Interior x)
    (hy : P.Interior y) (hyx : y - x ∈ V) {κ : ℝ} (hκ : 0 < κ)
    (hb : P.KappaBoundn V (P.u x) κ) :
    P.gradPhi μ x (y - x) / P.θmin + varpi (κ * P.norm2n (P.u x) (P.Gv (y - x))) / κ ^ 2 ≤
      P.φn μ y - P.φn μ x := by
  have hθ := hP.θmin_pos
  have hlow := level_lower hP μ hx hy
  obtain ⟨sn, hsn⟩ : ∃ sn, sn = P.norm2n (P.u x) (P.Gv (y - x)) := ⟨_, rfl⟩
  rw [← hsn]
  have hsn0 : 0 ≤ sn := hsn ▸ Real.sqrt_nonneg _
  obtain ⟨R, hR⟩ : ∃ R, R = κ * sn := ⟨_, rfl⟩
  rw [← hR]
  have hR0 : 0 ≤ R := hR ▸ mul_nonneg hκ.le hsn0
  have hrk : ∀ k, localNorm (P.F k) (P.u x k) (P.G k (y - x)) ≤ R := fun k =>
    (wNorm_le_wMax (P.H (P.u x)) (P.Gv (y - x)) k).trans (by rw [hR, hsn]; exact hb _ hyx)
  have hsum : P.θmin * (varpi R / κ ^ 2) ≤
      ∑ k, P.θ k * varpi (localNorm (P.F k) (P.u x k) (P.G k (y - x))) := by
    rcases hR0.lt_or_eq with hRpos | hRzero
    · have hnode : ∀ k, varpi R / R ^ 2 * localNorm (P.F k) (P.u x k) (P.G k (y - x)) ^ 2 ≤
          varpi (localNorm (P.F k) (P.u x k) (P.G k (y - x))) := by
        intro k
        obtain ⟨r, hrdef⟩ : ∃ r, r = localNorm (P.F k) (P.u x k) (P.G k (y - x)) := ⟨_, rfl⟩
        rw [← hrdef]
        have hr0 : 0 ≤ r := hrdef ▸ wNorm_nonneg _ _
        rcases hr0.lt_or_eq with hrpos | hrzero
        · have := varpi_div_sq_anti hrpos (hrdef ▸ hrk k)
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
        · rw [← hrzero]; simp [varpi_zero]
      have hB : ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k (y - x)) ^ 2 =
          P.θmin * sn ^ 2 := by
        rw [hsn, norm2_sq hP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
        rfl
      have hsnpos : 0 < sn := by
        rcases hsn0.lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at hR; linarith
      calc P.θmin * (varpi R / κ ^ 2) = varpi R / R ^ 2 * (P.θmin * sn ^ 2) := by
            rw [hR]; field_simp
        _ = ∑ k, P.θ k * (varpi R / R ^ 2 *
              localNorm (P.F k) (P.u x k) (P.G k (y - x)) ^ 2) := by
            rw [← hB, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hnode k) (hP.θ_pos k).le
    · rw [← hRzero, varpi_zero, zero_div, mul_zero]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hP.θ_pos k).le
        (varpi_nonneg (wNorm_nonneg _ _))
  have h1 : P.gradPhi μ x (y - x) + P.θmin * (varpi R / κ ^ 2) ≤
      (P.φn μ y - P.φn μ x) * P.θmin := by linarith
  have e : P.gradPhi μ x (y - x) / P.θmin + varpi R / κ ^ 2 =
      (P.gradPhi μ x (y - x) + P.θmin * (varpi R / κ ^ 2)) / P.θmin := by
    field_simp
  rw [e, div_le_iff₀ hθ]
  exact h1

/-- Cauchy–Schwarz for the Newton step `d` on `V`: `∇φ(x)ᵀh ≥ -θ_min δ ‖Gh‖_{u,2}`, normalized,
for every `h ∈ V`. -/
lemma gradPhi_ge_on (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X} (hx : P.Interior x)
    (hd : P.IsNewtonStepOn V μ x d) {h : X} (hh : h ∈ V) :
    -(P.θmin * (P.decrementn μ x d * P.norm2n (P.u x) (P.Gv h))) ≤ P.gradPhi μ x h := by
  obtain ⟨-, hneq⟩ := (isNewtonStepOn_iff hP hx).1 hd
  have h1 := hneq h hh
  have h2 := mForm_le_norm2 hP hx d h
  rw [← decrement_eq_norm2_on hP hx hd] at h2
  linarith

/-- **The gap from the decrement on a level:** if `κ > 0` bounds `κ_i` at `x` (normalized), `d`
is the Newton step on `V` at `x` and `κδ < 1`, then `φn(x) - κ⁻² ϖ_*(κδ) ≤ φn(y)` for every
strictly feasible `y ∈ x + V`. -/
lemma gap_le_k (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X} (hx : P.Interior x)
    (hd : P.IsNewtonStepOn V μ x d) {κ : ℝ} (hκ : 0 < κ) (hb : P.KappaBoundn V (P.u x) κ)
    (hκδ : κ * P.decrementn μ x d < 1) {y : X} (hy : P.Interior y) (hyx : y - x ∈ V) :
    P.φn μ x - varpiStar (κ * P.decrementn μ x d) / κ ^ 2 ≤ P.φn μ y := by
  have hθ := hP.θmin_pos
  have hlow := level_lower_k hP μ hx hy hyx hκ hb
  have hg := gradPhi_ge_on hP hx hd hyx
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = P.decrementn μ x d := ⟨_, rfl⟩
  obtain ⟨sn, hsn⟩ : ∃ sn, sn = P.norm2n (P.u x) (P.Gv (y - x)) := ⟨_, rfl⟩
  rw [← hδ] at hg hκδ ⊢
  rw [← hsn] at hg hlow
  have hsn0 : 0 ≤ sn := hsn ▸ Real.sqrt_nonneg _
  have hg' : -(δ * sn) ≤ P.gradPhi μ x (y - x) / P.θmin := by
    rw [le_div_iff₀ hθ]; linarith
  have hconj := varpi_conj (mul_nonneg hκ.le hsn0) hκδ
  have hκ2 : 0 < κ ^ 2 := by positivity
  have h3 : -(varpiStar (κ * δ)) / κ ^ 2 ≤ (varpi (κ * sn) - κ * δ * (κ * sn)) / κ ^ 2 :=
    div_le_div_of_nonneg_right hconj hκ2.le
  have e1 : (varpi (κ * sn) - κ * δ * (κ * sn)) / κ ^ 2 = varpi (κ * sn) / κ ^ 2 - δ * sn := by
    field_simp
  rw [e1, neg_div] at h3
  linarith

/-- The gradient term of `∇φ` is bounded by the barrier parameter:
`|∑_k θ_k ⟨∇F_k(u_k), v_k⟩| ≤ θ_min ϑ̂^{1/2} ‖v‖_{u,2}`, normalized (Theorem `t:facts` (b)). -/
lemma abs_sum_grad_le (hP : P.Standing) {x : X} (hx : P.Interior x) (h : X) :
    |∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k h)| ≤
      P.θmin * (Real.sqrt P.ϑhat * P.norm2n (P.u x) (P.Gv h)) := by
  have hθ := hP.θmin_pos
  have hw : ∀ k, 0 ≤ P.θ k := fun k => (hP.θ_pos k).le
  have hnode : ∀ k, |inner ℝ (gradient (P.F k) (P.u x k)) (P.G k h)| ≤
      Real.sqrt (P.ϑ k) * localNorm (P.F k) (P.u x k) (P.G k h) := by
    intro k
    have h1 := abs_inner_le_wDualNorm_mul (hP.posDef_u hx k) (gradient (P.F k) (P.u x k))
      (P.G k h)
    have h2 := (barrier_homogeneity (hP.cone k) (hP.barrier k) (hx k)).2.2.1
    have e : wDualNorm (P.H (P.u x) k) (gradient (P.F k) (P.u x k)) = Real.sqrt (P.ϑ k) := h2
    rw [e] at h1
    exact h1
  have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ P.θ (fun k => Real.sqrt (P.ϑ k))
    (fun k => localNorm (P.F k) (P.u x k) (P.G k h)) hw
  have hA : ∑ k, P.θ k * Real.sqrt (P.ϑ k) ^ 2 = P.ϑbar := by
    unfold ϑbar
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.sq_sqrt (hP.ϑ_pos k).le]
  have hB : ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k h) ^ 2 =
      P.θmin * P.norm2n (P.u x) (P.Gv h) ^ 2 := by
    rw [norm2_sq hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    rfl
  rw [hA, hB, Real.sqrt_mul hθ.le,
    Real.sqrt_sq (show 0 ≤ P.norm2n (P.u x) (P.Gv h) from Real.sqrt_nonneg _)] at hcs
  have habs : |∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k h)| ≤
      ∑ k, P.θ k * Real.sqrt (P.ϑ k) * localNorm (P.F k) (P.u x k) (P.G k h) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw k), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hnode k) (hw k)
  have hϑ : Real.sqrt P.ϑbar * Real.sqrt P.θmin = P.θmin * Real.sqrt P.ϑhat := by
    rw [← ϑhat_eq hP]
    calc Real.sqrt P.θmin * Real.sqrt P.ϑhat * Real.sqrt P.θmin
        = (Real.sqrt P.θmin * Real.sqrt P.θmin) * Real.sqrt P.ϑhat := by ring
      _ = P.θmin * Real.sqrt P.ϑhat := by rw [Real.mul_self_sqrt hθ.le]
  calc |∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k h)|
      ≤ Real.sqrt P.ϑbar * (Real.sqrt P.θmin * P.norm2n (P.u x) (P.Gv h)) := habs.trans hcs
    _ = P.θmin * (Real.sqrt P.ϑhat * P.norm2n (P.u x) (P.Gv h)) := by
        rw [← mul_assoc, hϑ, mul_assoc]

/-- Along the central path, `d/dμ cᵀx(μ) = ‖Q_u u‖²_{u,2}` lies in `[0, ϑ̄]`: with
`z = μ ẋ(μ)`, `Gz = Q_u u` (Proposition `p:path`), `cᵀz = μ ‖Gz‖²_{u,2}` by the normal equations and
`c / μ = -Gᵀ Θ ∇F(u) = Gᵀ Θ H(u) u`, and `‖Gz‖²_{u,2} ≤ ‖u‖²_{u,2} = ϑ̄`. -/
lemma central_cost_deriv (hP : P.Standing) (xc : ℝ → X)
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) {t : ℝ} (ht : 0 < t) :
    0 ≤ P.c (deriv xc t) ∧ P.c (deriv xc t) ≤ P.ϑbar := by
  have hz := central_deriv_proj hP xc hxc ht
  obtain ⟨z, hzdef⟩ : ∃ z, z = t • deriv xc t := ⟨_, rfl⟩
  rw [← hzdef] at hz
  have hy := (hxc t ht).1
  have hW : ∀ k, IsPosDef (P.H (P.u (xc t)) k) := fun k => hP.posDef_u hy k
  have hn := (isProjW_iff' hP.θ_pos hW (P.u (xc t)) z).1 hz z
  have hfoc := (hxc t ht).gradPhi_eq_zero hP z
  unfold gradPhi at hfoc
  have hhom : ∀ k, P.H (P.u (xc t)) k (P.u (xc t) k) = -gradient (P.F k) (P.u (xc t) k) :=
    fun k => (barrier_homogeneity (hP.cone k) (hP.barrier k) (hy k)).1
  -- `‖Gz‖²_{u,2} = -⟨Θ ∇F(u), Gz⟩ = cᵀz / t`
  have hsplit : ∀ k, P.θ k * inner ℝ (P.H (P.u (xc t)) k (P.G k z - P.u (xc t) k)) (P.G k z) =
      P.θ k * inner ℝ (P.H (P.u (xc t)) k (P.G k z)) (P.G k z) +
        P.θ k * inner ℝ (gradient (P.F k) (P.u (xc t) k)) (P.G k z) := by
    intro k
    rw [map_sub, inner_sub_left, hhom k, inner_neg_left]
    ring
  rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib] at hn
  have hwf : P.wForm (P.H (P.u (xc t))) (P.Gv z) =
      ∑ k, P.θ k * inner ℝ (P.H (P.u (xc t)) k (P.G k z)) (P.G k z) := rfl
  have hcz : P.c z / t = P.wForm (P.H (P.u (xc t))) (P.Gv z) := by
    rw [hwf]; linarith
  -- `0 ≤ ‖Gz‖²_{u,2} ≤ ϑ̄`
  have hle := wForm_proj_le hP.θ_pos hW hz
  have hself : P.wForm (P.H (P.u (xc t))) (P.u (xc t)) = P.ϑbar := by
    unfold wForm ϑbar
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hhom k, inner_neg_left,
      (barrier_homogeneity (hP.cone k) (hP.barrier k) (hy k)).2.1, neg_neg]
  have hnn : 0 ≤ P.wForm (P.H (P.u (xc t))) (P.Gv z) := by
    unfold wForm
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (hP.θ_pos k).le ((hW k).nonneg _)
  have e : P.c z / t = P.c (deriv xc t) := by
    rw [hzdef, map_smul, smul_eq_mul]; field_simp
  rw [← e, hcz]
  exact ⟨hnn, hle.trans_eq hself⟩

/-- Along the central path `μ ↦ cᵀx(μ)` grows at rate at most `ϑ̄`: for `0 < μ ≤ μ'`,
`cᵀx(μ') - cᵀx(μ) ≤ ϑ̄ (μ' - μ)`. -/
lemma central_cost_le (hP : P.Standing) {μ μ' : ℝ} (hμ : 0 < μ) (hμμ' : μ ≤ μ') {x x' : X}
    (hx : P.IsCentral μ x) (hx' : P.IsCentral μ' x') :
    P.c x' - P.c x ≤ P.ϑbar * (μ' - μ) := by
  have hex : ∀ t : ℝ, ∃ y, 0 < t → P.IsCentral t y := by
    intro t
    by_cases ht : 0 < t
    · obtain ⟨y, hy⟩ := ((central_path P hP).1 t ht).exists
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose xc hxc using hex
  have e1 : xc μ = x := isCentral_unique hP (hxc μ hμ) hx
  have e2 : xc μ' = x' := isCentral_unique hP (hxc μ' (lt_of_lt_of_le hμ hμμ')) hx'
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => P.ϑbar * t - P.c (xc t))
      (P.ϑbar - P.c (deriv xc t)) t := by
    intro t ht
    have hd : HasDerivAt xc (deriv xc t) t :=
      ((central_contDiffAt hP xc hxc ht).differentiableAt (by norm_num)).hasDerivAt
    have h1 : HasDerivAt (fun t => P.c (xc t)) (P.c (deriv xc t)) t :=
      P.c.hasFDerivAt.comp_hasDerivAt t hd
    have h2 : HasDerivAt (fun t => P.ϑbar * t) P.ϑbar t := by
      simpa using (hasDerivAt_id t).const_mul P.ϑbar
    exact h2.sub h1
  have hmono : MonotoneOn (fun t => P.ϑbar * t - P.c (xc t)) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hderiv t ht).deriv]
      linarith [(central_cost_deriv hP xc (fun t ht => hxc t ht) ht).2]
  have := hmono hμ (lt_of_lt_of_le hμ hμμ') hμμ'
  simp only [e1, e2] at this
  linarith

/-- **The path term:** for `μ = (1 - α) μ'` the old central point exceeds the new one by at most
`φn(x(μ'); μ) - φn(x(μ); μ) ≤ ϑ̂ α² / (1 - α)`: by the optimality of `x(μ')` the difference is
at most `(1/μ - 1/μ') (cᵀx(μ') - cᵀx(μ))`, and `cᵀx` grows at rate at most `ϑ̄`. -/
lemma central_path_gap (hP : P.Standing) {μ' α : ℝ} (hμ' : 0 < μ') (hα0 : 0 ≤ α)
    (hα1 : α < 1) {x x' : X} (hx : P.IsCentral ((1 - α) * μ') x) (hx' : P.IsCentral μ' x') :
    P.φn ((1 - α) * μ') x' - P.φn ((1 - α) * μ') x ≤ P.ϑhat * α ^ 2 / (1 - α) := by
  have hθ := hP.θmin_pos
  have h1α : 0 < 1 - α := by linarith
  have hμ : 0 < (1 - α) * μ' := mul_pos h1α hμ'
  have hL := central_cost_le hP hμ (by nlinarith) hx hx'
  have hL' : P.c x' - P.c x ≤ P.ϑbar * (α * μ') := by
    have e : μ' - (1 - α) * μ' = α * μ' := by ring
    rw [e] at hL
    exact hL
  have hopt := hx'.2 x hx.1
  unfold φ at hopt
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, P.θ k * P.F k (P.u x k) := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = ∑ k, P.θ k * P.F k (P.u x' k) := ⟨_, rfl⟩
  rw [← hS, ← hS'] at hopt
  have e : P.φn ((1 - α) * μ') x' - P.φn ((1 - α) * μ') x =
      ((P.c x' - P.c x) / ((1 - α) * μ') + (S' - S)) / P.θmin := by
    unfold φn
    rw [← hS, ← hS']
    ring
  rw [e, div_le_iff₀ hθ]
  have hSS : S' - S ≤ (P.c x - P.c x') / μ' := by
    rw [sub_div]; linarith
  have e2 : (P.c x' - P.c x) / ((1 - α) * μ') + (P.c x - P.c x') / μ' =
      (P.c x' - P.c x) * α / ((1 - α) * μ') := by
    field_simp
    ring
  have h3 : (P.c x' - P.c x) * α / ((1 - α) * μ') ≤
      P.ϑbar * (α * μ') * α / ((1 - α) * μ') :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL' hα0) hμ.le
  have e3 : P.ϑbar * (α * μ') * α / ((1 - α) * μ') = P.ϑhat * α ^ 2 / (1 - α) * P.θmin := by
    unfold ϑhat
    field_simp
  linarith

/-- The Bregman distance of a barrier dominates `ϖ` of the local norm (Theorem `t:facts` (e)). -/
lemma varpi_le_bregman {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {F : E → ℝ} {ϑ : ℝ} (hK : IsRegularCone K)
    (hF : IsLHSCBarrier K F ϑ) {y₀ y : E} (hy₀ : y₀ ∈ interior K) (hy : y ∈ interior K) :
    varpi (localNorm F y₀ (y - y₀)) ≤ bregman F y₀ y := by
  have e : y₀ + (y - y₀) = y := by abel
  have h := (barrier_value_bounds hK hF hy₀ (v := y - y₀)).2 (by rw [e]; exact hy)
  rw [e] at h
  unfold bregman
  linarith

/-- **The end of a loop:** if the loop for `φ(·; μ)` on `V` stops at `x ∈ x₀ + V` with the radius
`β' ≤ 1/10` (normalized decrement at most `β'`), then `φn(x) - φn(x̂) ≤ β'²` and `x` lies within
per-node distance `1/4` of the minimizer `x̂` of the level. -/
lemma stage_end_n (hP : P.Standing) {μ : ℝ} (hμ : 0 < μ) {V : Submodule ℝ X} {x₀ x xh : X}
    {β' : ℝ} (hβ' : β' ≤ 1 / 10) (hx : P.Interior x) (hxV : x - x₀ ∈ V)
    (hxh : P.IsLevelMinn μ x₀ V xh) (hdone : P.LevelDonen V μ β' x) :
    P.φn μ x - P.φn μ xh ≤ β' ^ 2 ∧ P.maxNorm (P.u xh) (P.u x - P.u xh) < 1 / 4 := by
  obtain ⟨d, hd, hdec⟩ := hdone
  have hδ0 : 0 ≤ P.decrementn μ x d := Real.sqrt_nonneg _
  have hxhx : xh - x ∈ V := by
    rw [show xh - x = (xh - x₀) - (x - x₀) by abel]; exact V.sub_mem hxh.2.1 hxV
  have hgap := gap_le_k hP hx hd one_pos (kappaBound_one hP V (P.u x)) (by linarith) hxh.1 hxhx
  rw [one_mul, one_pow, div_one] at hgap
  have hst : varpiStar (P.decrementn μ x d) ≤ β' ^ 2 :=
    (varpiStar_le_sq hδ0 (by linarith)).trans (pow_le_pow_left₀ hδ0 hdec 2)
  have h1 : P.φn μ x - P.φn μ xh ≤ β' ^ 2 := by linarith
  refine ⟨h1, ?_⟩
  obtain ⟨xc, hxc⟩ := ((central_path P hP).1 μ hμ).exists
  obtain ⟨-, -, hlc⟩ := level_starts_n P hP hμ hxc
  have hv := hlc V x₀ xh hxh x (β' ^ 2) hx hxV (by linarith)
  have e : P.u x - P.u xh = P.Gv (x - xh) := funext fun k => u_sub_u x xh k
  rw [e]
  have hk1 : P.kappan V (P.u xh) ≤ 1 := kappa_le (kappaBound_one hP V _) zero_le_one
  have hk0 := kappa_nonneg hP V (P.u xh)
  have hβ'2 : β' ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ (le_trans hδ0 hdec) hβ' 2
    norm_num at this ⊢
    linarith
  by_contra hcon
  push Not at hcon
  have h2 := varpi_mono (by norm_num) hcon
  have h3 : P.kappan V (P.u xh) ^ 2 * β' ^ 2 ≤ 1 / 100 := by
    have : P.kappan V (P.u xh) ^ 2 ≤ 1 := pow_le_one₀ hk0 hk1
    nlinarith [sq_nonneg β']
  linarith [varpi_quarter]

/-- **A resolved stage (proof of Theorem `t:initial`):** if `c_I > 0` bounds `κ_i(u(μ))`
(normalized), and some `w ∈ x₀ + V` has per-node distances `r_k ≤ 1/10` to `u(μ)` with `∑_k
(θ_k/θ_min) r_k² ≤ M²` and `c_I M ≤ 1/100`, then `(16/9) c_I` bounds `κ_i(û)` at the minimizer `x̂`
of the level, `φn(x̂) - φn(x(μ)) ≤ M²`, and `û` lies within per-node distance `1/4` of `u(μ)`. -/
lemma resolved_center_n (hP : P.Standing) {μ : ℝ} (hμ : 0 < μ) {xc : X} (hxc : P.IsCentral μ xc)
    {V : Submodule ℝ X} {x₀ xh : X} (hxh : P.IsLevelMinn μ x₀ V xh) {cI M : ℝ} (hcI : 0 < cI)
    (hI : P.KappaBoundn V (P.u xc) cI) {w : X} (hwV : w - x₀ ∈ V)
    (hr : ∀ k, localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) ≤ 1 / 10)
    (hM : ∑ k, P.θ k / P.θmin * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) ^ 2 ≤ M ^ 2)
    (hM0 : 0 ≤ M) (hsmall : cI * M ≤ 1 / 100) :
    P.KappaBoundn V (P.u xh) (16 / 9 * cI) ∧ P.φn μ xh - P.φn μ xc ≤ M ^ 2 ∧
      P.maxNorm (P.u xc) (P.u xh - P.u xc) < 1 / 4 := by
  have hθ := hP.θmin_pos
  have hw0 : ∀ k, 0 ≤ P.θ k := fun k => (hP.θ_pos k).le
  -- `w` is strictly feasible, with Bregman distances at most `r_k²`
  have hwk : ∀ k, P.u w k ∈ interior (P.K k) ∧ bregman (P.F k) (P.u xc k) (P.u w k) ≤
      localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) ^ 2 := fun k =>
    bregman_le_sq (hP.cone k) (hP.barrier k) (hxc.1 k) ((hr k).trans (by norm_num))
  have hw : P.Interior w := fun k => (hwk k).1
  obtain ⟨ha, -, -⟩ := level_starts_n P hP hμ hxc
  have hsumr : ∑ k, P.θ k * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) ^ 2 ≤
      P.θmin * M ^ 2 := by
    have e : ∑ k, P.θ k * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) ^ 2 =
        P.θmin * ∑ k, P.θ k / P.θmin * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hM hθ.le
  -- the gap
  have hgap : P.φn μ xh - P.φn μ xc ≤ M ^ 2 := by
    have h1 := hxh.2.2 w hw hwV
    have h2 := ha w hw
    have h3 : P.bbarn xc w ≤ M ^ 2 := by
      unfold bbarn
      rw [div_le_iff₀ hθ]
      calc ∑ k, P.θ k * bregman (P.F k) (P.u xc k) (P.u w k)
          ≤ ∑ k, P.θ k * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hwk k).2 (hw0 k)
        _ ≤ P.θmin * M ^ 2 := hsumr
        _ = M ^ 2 * P.θmin := by ring
    linarith
  suffices hρh : P.maxNorm (P.u xc) (P.u xh - P.u xc) < 1 / 4 from
    ⟨hI.near hP hxc.1 hcI.le hρh, hgap, hρh⟩
  -- `u(w)` is within per-node distance `1/10` of `u(μ)`
  have hρw : P.maxNorm (P.u xc) (P.u w - P.u xc) < 1 / 4 :=
    lt_of_le_of_lt (wMax_le' (by norm_num) fun k => hr k) (by norm_num)
  have hloc := localNorm_near hP hxc.1 hρw
  have hKw : P.KappaBoundn V (P.u w) (16 / 9 * cI) := hI.near hP hxc.1 hcI.le hρw
  -- the Newton step at `w`, whose decrement is at most `(16/9) M`
  obtain ⟨d, hd⟩ := exists_newtonStepOn hP V μ hw
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ w d := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  have hδn : δ = P.norm2n (P.u w) (P.Gv d) := hδdef.trans (decrement_eq_norm2_on hP hw hd)
  have hδM : δ ≤ 16 / 9 * M := by
    have hdV : d ∈ V := hd.1
    have hδsq : -P.gradPhi μ w d = P.θmin * δ ^ 2 := by
      obtain ⟨-, hneq⟩ := (isNewtonStepOn_iff hP hw).1 hd
      have h1 := hneq d hdV
      rw [mForm_self hP hw d, ← hδn] at h1
      linarith
    have hgrad : P.gradPhi μ w d = ∑ k, P.θ k *
        inner ℝ (gradient (P.F k) (P.u w k) - gradient (P.F k) (P.u xc k)) (P.G k d) := by
      have h0 := hxc.gradPhi_eq_zero hP d
      unfold gradPhi at h0 ⊢
      simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib]
      linarith
    have hnode : ∀ k, |inner ℝ (gradient (P.F k) (P.u w k) - gradient (P.F k) (P.u xc k))
        (P.G k d)| ≤ 16 / 9 * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) *
          localNorm (P.F k) (P.u w k) (P.G k d) := by
      intro k
      obtain ⟨r, hrdef⟩ : ∃ r, r = localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) :=
        ⟨_, rfl⟩
      rw [← hrdef]
      have hr0 : 0 ≤ r := hrdef ▸ wNorm_nonneg _ _
      have hr10 : r ≤ 1 / 10 := hrdef ▸ hr k
      have hrem := barrier_gradient_remainder (hP.cone k) (hP.barrier k) (hxc.1 k)
        (v := P.u w k - P.u xc k) (by rw [← hrdef]; linarith)
      rw [← hrdef, show P.u xc k + (P.u w k - P.u xc k) = P.u w k by abel] at hrem
      obtain ⟨η, hη⟩ : ∃ η, η = gradient (P.F k) (P.u w k) - gradient (P.F k) (P.u xc k) -
          hessOp (P.F k) (P.u xc k) (P.u w k - P.u xc k) := ⟨_, rfl⟩
      rw [← hη] at hrem
      have hsplit : gradient (P.F k) (P.u w k) - gradient (P.F k) (P.u xc k) =
          hessOp (P.F k) (P.u xc k) (P.u w k - P.u xc k) + η := by rw [hη]; abel
      rw [hsplit, inner_add_left]
      have hpd := hP.posDef_u hxc.1 k
      have h1 := abs_inner_le_wNorm hpd (P.u w k - P.u xc k) (P.G k d)
      have h2 := abs_inner_le_wDualNorm_mul hpd η (P.G k d)
      have e1 : wNorm (P.H (P.u xc) k) (P.u w k - P.u xc k) = r := hrdef.symm
      have e2 : wDualNorm (P.H (P.u xc) k) η = dualLocalNorm (P.F k) (P.u xc k) η := rfl
      rw [e1] at h1
      rw [e2] at h2
      have hcmp : wNorm (P.H (P.u xc) k) (P.G k d) ≤
          4 / 3 * localNorm (P.F k) (P.u w k) (P.G k d) := (hloc k (P.G k d)).2
      have hn0 : 0 ≤ wNorm (P.H (P.u xc) k) (P.G k d) := wNorm_nonneg _ _
      have hr1 : r ^ 2 / (1 - r) ≤ r / 9 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h3 : dualLocalNorm (P.F k) (P.u xc k) η * wNorm (P.H (P.u xc) k) (P.G k d) ≤
          r / 9 * wNorm (P.H (P.u xc) k) (P.G k d) :=
        mul_le_mul_of_nonneg_right (hrem.trans hr1) hn0
      have hln0 : 0 ≤ localNorm (P.F k) (P.u w k) (P.G k d) := wNorm_nonneg _ _
      have h4 : 10 / 9 * r * wNorm (P.H (P.u xc) k) (P.G k d) ≤
          10 / 9 * r * (4 / 3 * localNorm (P.F k) (P.u w k) (P.G k d)) :=
        mul_le_mul_of_nonneg_left hcmp (by positivity)
      have h5 : 10 / 9 * r * (4 / 3 * localNorm (P.F k) (P.u w k) (P.G k d)) ≤
          16 / 9 * r * localNorm (P.F k) (P.u w k) (P.G k d) := by
        have := mul_nonneg hr0 hln0
        nlinarith
      calc |inner ℝ (hessOp (P.F k) (P.u xc k) (P.u w k - P.u xc k)) (P.G k d) +
            inner ℝ η (P.G k d)|
          ≤ |inner ℝ (hessOp (P.F k) (P.u xc k) (P.u w k - P.u xc k)) (P.G k d)| +
              |inner ℝ η (P.G k d)| := abs_add_le _ _
        _ ≤ r * wNorm (P.H (P.u xc) k) (P.G k d) +
              r / 9 * wNorm (P.H (P.u xc) k) (P.G k d) := by
            have h1' : |inner ℝ (hessOp (P.F k) (P.u xc k) (P.u w k - P.u xc k)) (P.G k d)| ≤
                r * wNorm (P.H (P.u xc) k) (P.G k d) := h1
            linarith
        _ = 10 / 9 * r * wNorm (P.H (P.u xc) k) (P.G k d) := by ring
        _ ≤ 16 / 9 * r * localNorm (P.F k) (P.u w k) (P.G k d) := h4.trans h5
    have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ P.θ
      (fun k => localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k))
      (fun k => localNorm (P.F k) (P.u w k) (P.G k d)) hw0
    have hB : ∑ k, P.θ k * localNorm (P.F k) (P.u w k) (P.G k d) ^ 2 = P.θmin * δ ^ 2 := by
      rw [hδn, norm2_sq hP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
      rfl
    rw [hB, Real.sqrt_mul hθ.le, Real.sqrt_sq hδ0] at hcs
    have hA : Real.sqrt (∑ k, P.θ k * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) ^ 2) ≤
        Real.sqrt P.θmin * M := by
      calc _ ≤ Real.sqrt (P.θmin * M ^ 2) := Real.sqrt_le_sqrt hsumr
        _ = Real.sqrt P.θmin * M := by rw [Real.sqrt_mul hθ.le, Real.sqrt_sq hM0]
    have habs : |P.gradPhi μ w d| ≤ 16 / 9 * ∑ k, P.θ k *
        localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) *
          localNorm (P.F k) (P.u w k) (P.G k d) := by
      rw [hgrad, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_of_nonneg (hw0 k)]
      have := mul_le_mul_of_nonneg_left (hnode k) (hw0 k)
      calc P.θ k * |inner ℝ (gradient (P.F k) (P.u w k) - gradient (P.F k) (P.u xc k))
            (P.G k d)| ≤ P.θ k * (16 / 9 * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) *
              localNorm (P.F k) (P.u w k) (P.G k d)) := this
        _ = 16 / 9 * (P.θ k * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) *
              localNorm (P.F k) (P.u w k) (P.G k d)) := by ring
    have hsθ2 : Real.sqrt P.θmin * Real.sqrt P.θmin = P.θmin := Real.mul_self_sqrt hθ.le
    have hchain : P.θmin * δ ^ 2 ≤ 16 / 9 * P.θmin * M * δ := by
      have h1 : P.θmin * δ ^ 2 ≤ |P.gradPhi μ w d| := by rw [← hδsq]; exact neg_le_abs _
      have h3 : ∑ k, P.θ k * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) *
          localNorm (P.F k) (P.u w k) (P.G k d) ≤
            Real.sqrt P.θmin * M * (Real.sqrt P.θmin * δ) :=
        hcs.trans (mul_le_mul_of_nonneg_right hA (by positivity))
      have e : Real.sqrt P.θmin * M * (Real.sqrt P.θmin * δ) = P.θmin * M * δ := by
        calc _ = (Real.sqrt P.θmin * Real.sqrt P.θmin) * M * δ := by ring
          _ = P.θmin * M * δ := by rw [hsθ2]
      rw [e] at h3
      nlinarith
    rcases hδ0.lt_or_eq with hδpos | hδz
    · have h1 : P.θmin * δ * δ ≤ P.θmin * δ * (16 / 9 * M) := by nlinarith
      exact le_of_mul_le_mul_left h1 (mul_pos hθ hδpos)
    · rw [← hδz]; positivity
  -- the lower bound of (e:twosided) at `w` towards `x̂`
  have hxhw : xh - w ∈ V := by
    rw [show xh - w = (xh - x₀) - (w - x₀) by abel]; exact V.sub_mem hxh.2.1 hwV
  have hκw : 0 < 16 / 9 * cI := by positivity
  have hlow := level_lower_k hP μ hw hxh.1 hxhw hκw hKw
  have hle := hxh.2.2 w hw hwV
  have hg := gradPhi_ge_on hP hw hd hxhw
  rw [← hδdef] at hg
  obtain ⟨s, hsdef⟩ : ∃ s, s = P.norm2n (P.u w) (P.Gv (xh - w)) := ⟨_, rfl⟩
  rw [← hsdef] at hg hlow
  have hs0 : 0 ≤ s := hsdef ▸ Real.sqrt_nonneg _
  obtain ⟨t, htdef⟩ : ∃ t, t = 16 / 9 * cI * s := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := htdef ▸ mul_nonneg hκw.le hs0
  have hvt : varpi t ≤ 16 / 9 * cI * δ * t := by
    have h1 : -(δ * s) ≤ P.gradPhi μ w (xh - w) / P.θmin := by
      rw [le_div_iff₀ hθ]; linarith
    have hκ2 : 0 < (16 / 9 * cI) ^ 2 := by positivity
    rw [← htdef] at hlow
    have h4 : varpi t / (16 / 9 * cI) ^ 2 ≤ δ * s := by linarith
    rw [div_le_iff₀ hκ2] at h4
    have e : δ * s * (16 / 9 * cI) ^ 2 = 16 / 9 * cI * δ * t := by rw [htdef]; ring
    linarith
  have hκδ : 16 / 9 * cI * δ ≤ 1 / 30 := by
    have h1 := mul_le_mul_of_nonneg_left hδM hκw.le
    nlinarith
  have ht14 : t ≤ 1 / 14 := by
    have h1 := sq_div_le_two_varpi ht0
    have h2 : varpi t ≤ t / 30 := by nlinarith
    rcases ht0.lt_or_eq with htpos | htz
    · rw [div_le_iff₀ (by linarith)] at h1
      nlinarith
    · rw [← htz]; norm_num
  -- `û` is within per-node distance `1/4` of `u(μ)`
  have hmw : P.maxNorm (P.u w) (P.Gv (xh - w)) ≤ t := by
    rw [htdef, hsdef]; exact hKw (xh - w) hxhw
  have hρh : P.maxNorm (P.u xc) (P.u xh - P.u xc) < 1 / 4 := by
    have hle' : P.maxNorm (P.u xc) (P.u xh - P.u xc) ≤ 4 / 3 * t + 1 / 10 := by
      refine wMax_le' (by positivity) fun k => ?_
      have e : (P.u xh - P.u xc) k = P.G k (xh - w) + (P.u w k - P.u xc k) := by
        rw [Pi.sub_apply, ← u_sub_u xh w k]; abel
      rw [e]
      have hpd := hP.posDef_u hxc.1 k
      have h1 := wNorm_add_le hpd (P.G k (xh - w)) (P.u w k - P.u xc k)
      have h2 : wNorm (P.H (P.u xc) k) (P.G k (xh - w)) ≤
          4 / 3 * localNorm (P.F k) (P.u w k) (P.G k (xh - w)) := (hloc k _).2
      have h3 : localNorm (P.F k) (P.u w k) (P.G k (xh - w)) ≤ t :=
        (wNorm_le_wMax (P.H (P.u w)) (P.Gv (xh - w)) k).trans hmw
      have h4 : wNorm (P.H (P.u xc) k) (P.u w k - P.u xc k) ≤ 1 / 10 := hr k
      linarith
    linarith
  exact hρh

/-- **One stage (the last step of the proof of Theorem `t:initial` (a)):** a loop for `φ(·; μ)` on
`V` with a radius `β_c ≤ β' ≤ 1/4`, from `xs ∈ x₀ + V` whose gap to the minimizer `x̂` of the level
satisfies `κ̂² Δ ≤ 1/50` for some `κ̂` bounding `κ_i(û)` (normalized), takes at most `12 + log₂
log(θ_min^{-1/2}/β_c)` Newton steps. -/
lemma stage_steps_n (hP : P.Standing) {μ : ℝ} (hμ : 0 < μ) {V : Submodule ℝ X} {x₀ xs xh : X}
    (hxs : P.Interior xs) (hxsV : xs - x₀ ∈ V) (hxh : P.IsLevelMinn μ x₀ V xh)
    {βc β' : ℝ} (hβc : 0 < βc) (hβcβ' : βc ≤ β') (hβ'4 : β' ≤ 1 / 4)
    {κh : ℝ} (hKb : P.KappaBoundn V (P.u xh) κh)
    (hfinal : κh ^ 2 * (P.φn μ xs - P.φn μ xh) ≤ 1 / 50) :
    ∀ mi x, P.LevelRunn V μ β' xs mi x →
      (mi : ℝ) ≤ 12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc)) := by
  intro mi x hrun
  have hsθ : 0 < Real.sqrt P.θmin := hP.sqrt_θmin_pos
  have hsθ1 : Real.sqrt P.θmin ≤ 1 :=
    (Real.sqrt_le_sqrt hP.θmin_le_one).trans_eq Real.sqrt_one
  have hβc4 : βc ≤ 1 / 4 := hβcβ'.trans hβ'4
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc)) := ⟨_, rfl⟩
  rw [← hL]
  have hlog : ∀ κ βi : ℝ, Real.sqrt P.θmin ≤ κ → κ ≤ 1 → βc ≤ βi → βi ≤ 1 / 4 →
      Real.logb 2 (Real.log (1 / (κ * βi))) ≤ L := by
    intro κ βi hκ hκ1 hβi hβi4
    have hκ0 : 0 < κ := lt_of_lt_of_le hsθ hκ
    have hβi0 : 0 < βi := lt_of_lt_of_le hβc hβi
    have h1 : 1 < 1 / (κ * βi) := by
      rw [lt_div_iff₀ (mul_pos hκ0 hβi0)]; nlinarith
    have h2 : 1 / (κ * βi) ≤ 1 / Real.sqrt P.θmin / βc := by
      rw [div_div]
      exact one_div_le_one_div_of_le (mul_pos hsθ hβc) (mul_le_mul hκ hβi hβc.le hκ0.le)
    rw [hL]
    exact Real.logb_le_logb_of_le (by norm_num) (Real.log_pos h1)
      (Real.log_le_log (by linarith) h2)
  have hL0 : 0 ≤ L := by
    refine le_trans ?_ (hlog 1 (1 / 4) hsθ1 le_rfl hβc4 le_rfl)
    exact Real.logb_nonneg (by norm_num)
      (by rw [one_mul]; exact one_le_log_inv (by norm_num) le_rfl)
  by_cases hVi : V = ⊥
  · have := levelRun_bot hVi (hβc.le.trans hβcβ') mi x hrun
    subst this
    rw [Nat.cast_zero]
    linarith
  have hκhge : Real.sqrt P.θmin ≤ κh := hKb.sqrt_θmin_le hP hVi hxh.1
  have hκh0 : 0 < κh := lt_of_lt_of_le hsθ hκhge
  have hkappa : P.kappan V (P.u xh) ≤ κh := kappa_le hKb hκh0.le
  have hΔ0 : 0 ≤ P.φn μ xs - P.φn μ xh := sub_nonneg.2 (hxh.2.2 xs hxs hxsV)
  obtain ⟨xc, hxc⟩ := ((central_path P hP).1 μ hμ).exists
  obtain ⟨-, -, hlc⟩ := level_starts_n P hP hμ hxc
  have hnear : ∀ p y, P.LevelRunn V μ β' xs p y →
      P.maxNorm (P.u xh) (P.u y - P.u xh) < 1 / 4 := by
    intro p y hp
    obtain ⟨hy, hyV, hyφ⟩ := levelRun_basic hxs p y hp
    have hyV0 : y - x₀ ∈ V := by
      rw [show y - x₀ = (y - xs) + (xs - x₀) by abel]
      exact V.add_mem hyV hxsV
    have hv := hlc V x₀ xh hxh y (P.φn μ xs - P.φn μ xh) hy hyV0 (by linarith)
    have e : P.u y - P.u xh = P.Gv (y - xh) := funext fun k => u_sub_u y xh k
    rw [e]
    by_contra hcon
    push Not at hcon
    have h1 := varpi_mono (by norm_num) hcon
    have h2 : P.kappan V (P.u xh) ^ 2 * (P.φn μ xs - P.φn μ xh) ≤
        κh ^ 2 * (P.φn μ xs - P.φn μ xh) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (kappa_nonneg hP _ _) hkappa 2) hΔ0
    linarith [varpi_quarter]
  have hS : ∀ p y, P.LevelRunn V μ β' xs p y →
      P.KappaBoundn V (P.u y) (min 1 (16 / 9 * κh)) := fun p y hp =>
    (kappaBound_one hP _ _).min (hKb.near hP hxh.1 hκh0.le (hnear p y hp))
  have hκge : Real.sqrt P.θmin ≤ min 1 (16 / 9 * κh) :=
    (hS 0 xs LevelRunn.start).sqrt_θmin_le hP hVi hxs
  have hκpos : 0 < min 1 (16 / 9 * κh) := lt_of_lt_of_le hsθ hκge
  obtain ⟨a', p', hmi, ha', hp'⟩ := one_level_split P hP hμ (lt_of_lt_of_le hβc hβcβ')
    hβ'4 hκpos (min_le_left _ _) hxs hS mi x hrun
  rw [hxh.affMin_eq hxsV] at ha'
  have ha10 : (a' : ℝ) < 11 := by
    have hk : (min 1 (16 / 9 * κh)) ^ 2 ≤ (16 / 9) ^ 2 * κh ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hκpos.le (min_le_right _ _) 2
    have : (min 1 (16 / 9 * κh)) ^ 2 * (P.φn μ xs - P.φn μ xh) ≤ (16 / 9) ^ 2 * (1 / 50) := by
      calc (min 1 (16 / 9 * κh)) ^ 2 * (P.φn μ xs - P.φn μ xh)
          ≤ (16 / 9) ^ 2 * κh ^ 2 * (P.φn μ xs - P.φn μ xh) :=
            mul_le_mul_of_nonneg_right hk hΔ0
        _ = (16 / 9) ^ 2 * (κh ^ 2 * (P.φn μ xs - P.φn μ xh)) := by ring
        _ ≤ (16 / 9) ^ 2 * (1 / 50) := mul_le_mul_of_nonneg_left hfinal (by norm_num)
    linarith
  have ha10' : a' ≤ 10 := by
    have : a' < 11 := by exact_mod_cast ha10
    omega
  have hlg := hlog _ _ hκge (min_le_left _ _) hβcβ' hβ'4
  have h10 : (a' : ℝ) ≤ 10 := by exact_mod_cast ha10'
  rw [hmi]
  push_cast
  linarith

end StageTools

/-! ### Runs along stages -/

section StageRuns

variable {P : ConicProgram X}

/-- The levels of a hierarchy are nested. -/
lemma levels_mono {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ J) : V i ≤ V j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hV.2.1 j (by omega) (by omega))

/-- Every state of a run along stages is in a stage `1 ≤ s ≤ S`, in `x₀ + V (lev s)`. -/
lemma alg2S_mem {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {lev : ℕ → ℕ}
    {mu : ℕ → ℝ} {S : ℕ} (hS : IsStages lev mu S J) {βc β : ℝ} {x₀ : X} :
    ∀ m t, P.Alg2SReach V lev mu S βc β x₀ m t →
      1 ≤ t.1 ∧ t.1 ≤ S ∧ t.2.2 - x₀ ∈ V (lev t.1) := by
  intro m t ht
  induction ht with
  | start => exact ⟨le_rfl, hS.1, by simp⟩
  | @step m s ms x x' _ hstep ih =>
    obtain ⟨d, hd, -, m', -, -, rfl⟩ := hstep
    refine ⟨ih.1, ih.2.1, ?_⟩
    rw [show x + (1 / 2 : ℝ) ^ m' • d - x₀ = (x - x₀) + (1 / 2 : ℝ) ^ m' • d by abel]
    exact (V (lev s)).add_mem ih.2.2 ((V (lev s)).smul_mem _ hd.1)
  | @next m s ms x _ _ hsS ih =>
    obtain ⟨h1, -, h3⟩ := ih
    dsimp only at h1 h3 ⊢
    have hl := hS.2.2.2 s h1 hsS
    have hs := hS.2.2.1 (s + 1) (by omega) (by omega)
    exact ⟨by omega, by omega, levels_mono hV (hS.2.2.1 s h1 hsS.le).1 hl.1 hs.2.1 h3⟩

/-- Every state of a run along stages is reached by the loop of its stage, run from the point
where the stage starts. -/
lemma alg2S_levelRun {V : ℕ → Submodule ℝ X} {lev : ℕ → ℕ} {mu : ℕ → ℝ} {S : ℕ} {βc β : ℝ}
    {x₀ : X} : ∀ m t, P.Alg2SReach V lev mu S βc β x₀ m t → ∃ m' xs,
      P.Alg2SReach V lev mu S βc β x₀ m' (t.1, 0, xs) ∧
      P.LevelRun (V (lev t.1)) (mu t.1) (levelRad S βc β t.1) xs t.2.1 t.2.2 ∧
      m = m' + t.2.1 := by
  intro m t ht
  induction ht with
  | start => exact ⟨0, x₀, Alg2SReach.start, LevelRun.start, rfl⟩
  | @step m s ms x x' _ hstep ih =>
    obtain ⟨m', xs, h1, h2, h3⟩ := ih
    dsimp only at h1 h2 h3 ⊢
    exact ⟨m', xs, h1, LevelRun.step h2 hstep, by omega⟩
  | @next m s ms x hr hdone hsS ih =>
    exact ⟨m, x, Alg2SReach.next hr hdone hsS, LevelRun.start, rfl⟩

/-- A stage `s ≥ 2` starts where the loop of the stage `s - 1` has stopped, with the radius
`β_c`. -/
lemma alg2S_stage_start {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {lev : ℕ → ℕ}
    {mu : ℕ → ℝ} {S : ℕ} (hS : IsStages lev mu S J) {βc β : ℝ} {x₀ : X} :
    ∀ m t, P.Alg2SReach V lev mu S βc β x₀ m t → t.2.1 = 0 → 2 ≤ t.1 →
      t.2.2 - x₀ ∈ V (lev (t.1 - 1)) ∧
        P.LevelDone (V (lev (t.1 - 1))) (mu (t.1 - 1)) βc t.2.2 := by
  intro m t ht
  induction ht with
  | start => intro _ h; simp at h
  | step => intro h; simp at h
  | @next m s ms x hprev hdone hsS ih =>
    intro _ _
    refine ⟨by simpa using (alg2S_mem hV hS m _ hprev).2.2, ?_⟩
    simpa [levelRad, hsS] using hdone

/-- Algorithm `alg:start` along the default stages is Algorithm `alg:start` with the default stages.
-/
lemma alg2Reach_of_stages {V : ℕ → Submodule ℝ X} {J : ℕ} {βc β μ₀ : ℝ} {x₀ : X} :
    ∀ m t, P.Alg2SReach V (fun i => i) (fun _ => μ₀) J βc β x₀ m t →
      P.Alg2Reach V J βc β μ₀ x₀ m t := by
  intro m t ht
  induction ht with
  | start => exact Alg2Reach.start
  | step _ hstep ih => exact Alg2Reach.step ih hstep
  | next _ hdone hlt ih => exact Alg2Reach.next ih hdone hlt

/-- **The count along stages:** if the runs that are still in the first `s₀` stages take at most
`N₀` Newton steps, and the loop of every later stage at most `B`, then a run that has reached the
stage `s` has taken at most `N₀ + (s - s₀) B` Newton steps. -/
lemma alg2S_total {V : ℕ → Submodule ℝ X} {lev : ℕ → ℕ} {mu : ℕ → ℝ} {S : ℕ} {βc β : ℝ}
    {x₀ : X} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {N₀ B : ℝ}
    (hfirst : ∀ m t, P.Alg2SReach V lev mu S βc β x₀ m t → t.1 ≤ s₀ → (m : ℝ) ≤ N₀)
    (hlater : ∀ m s ms x, P.Alg2SReach V lev mu S βc β x₀ m (s, ms, x) → s₀ < s →
      (ms : ℝ) ≤ B) :
    ∀ m t, P.Alg2SReach V lev mu S βc β x₀ m t → (m : ℝ) ≤ N₀ + ((t.1 - s₀ : ℕ) : ℝ) * B := by
  have hinv : ∀ m t, P.Alg2SReach V lev mu S βc β x₀ m t → s₀ < t.1 →
      (m : ℝ) ≤ N₀ + ((t.1 - 1 - s₀ : ℕ) : ℝ) * B + t.2.1 := by
    intro m t ht
    induction ht with
    | start => intro h; dsimp only at h; omega
    | @step m s ms x x' _ _ ih =>
      intro h
      have h1 := ih h
      dsimp only at h1 ⊢
      push_cast
      linarith
    | @next m s ms x hr _ _ ih =>
      intro h
      dsimp only at h ⊢
      rcases Nat.lt_or_ge s₀ s with h' | h'
      · have h1 := ih h'
        have h2 := hlater m s ms x hr h'
        dsimp only at h1
        have e : (s + 1 - 1 - s₀ : ℕ) = (s - 1 - s₀) + 1 := by omega
        rw [e]
        push_cast
        linarith
      · have h1 := hfirst m _ hr (by dsimp only; omega)
        have e : (s + 1 - 1 - s₀ : ℕ) = 0 := by omega
        rw [e]
        push_cast
        linarith
  intro m t ht
  rcases Nat.lt_or_ge s₀ t.1 with h | h
  · have h1 := hinv m t ht h
    obtain ⟨s, ms, x⟩ := t
    have h2 := hlater m s ms x ht h
    dsimp only at h h1 ⊢
    have e : (s - s₀ : ℕ) = (s - 1 - s₀) + 1 := by omega
    rw [e]
    push_cast
    linarith
  · have h1 := hfirst m t ht h
    have e : (t.1 - s₀ : ℕ) = 0 := by omega
    rw [e]
    push_cast
    linarith

/-- `ℓ = log₂ log(θ_min^{-1/2} / β_c) ≥ 0` for `0 < β_c ≤ 1/4`. -/
lemma ell_nonneg (hP : P.Standing) {βc : ℝ} (hβc : 0 < βc) (hβc4 : βc ≤ 1 / 4) :
    0 ≤ Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc)) := by
  have hsθ : 0 < Real.sqrt P.θmin := hP.sqrt_θmin_pos
  have hsθ1 : Real.sqrt P.θmin ≤ 1 :=
    (Real.sqrt_le_sqrt hP.θmin_le_one).trans_eq Real.sqrt_one
  have h4 : 1 / (1 / 4 : ℝ) ≤ 1 / Real.sqrt P.θmin / βc := by
    rw [div_div, one_div_one_div]
    rw [le_div_iff₀ (mul_pos hsθ hβc)]
    nlinarith
  refine Real.logb_nonneg (by norm_num) ?_
  exact (one_le_log_inv (by norm_num) le_rfl).trans (Real.log_le_log (by norm_num) h4)

end StageRuns

/-! ### Resolved stages -/

section Resolved

variable {P : ConicProgram X}

/-- **Resolved stages, normalized:** with `c = θ_min^{1/2} C_I m_i^{1/2} > 0`, the normalized
`κ_i` at `û_i(μ)` of a resolved stage `(i, μ)` is at most `(16/9) c`, the gap from `x̂_i(μ)` to
`x(μ)` is at most `M²` for some `M ≥ 0` with `ρ^{1/2} c M ≤ 1/100`, and `û_i(μ)` lies within
per-node distance `1/4` of `u(μ)`. -/
lemma resolved_n (hP : P.Standing) {V : ℕ → Submodule ℝ X} {x₀ : X} {CI CA CR ρ : ℝ}
    (hCI : 1 ≤ CI) (hCA : 0 < CA) (hρ1 : 1 ≤ ρ) (hCR : 100 * Real.sqrt ρ * CI * CA ≤ CR)
    {i : ℕ} {μ : ℝ} (hμ : 0 < μ) (hres : P.Resolved V x₀ CI CA CR i μ) {xh : X}
    (hxh : P.IsLevelMinn μ x₀ (V i) xh) :
    0 < Real.sqrt P.θmin * CI * Real.sqrt (Module.finrank ℝ (V i)) ∧
    ∃ xc M, P.IsCentral μ xc ∧ 0 ≤ M ∧
      Real.sqrt ρ * (Real.sqrt P.θmin * CI * Real.sqrt (Module.finrank ℝ (V i))) * M ≤ 1 / 100 ∧
      P.KappaBoundn (V i) (P.u xh)
        (16 / 9 * (Real.sqrt P.θmin * CI * Real.sqrt (Module.finrank ℝ (V i)))) ∧
      P.φn μ xh - P.φn μ xc ≤ M ^ 2 ∧ P.maxNorm (P.u xc) (P.u xh - P.u xc) < 1 / 4 := by
  obtain ⟨hCRm, xc, hxc, hI, w, hwV, hmax, hnorm⟩ := hres
  have hθ := hP.θmin_pos
  have hsθ := hP.sqrt_θmin_pos
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Module.finrank ℝ (V i) := ⟨_, rfl⟩
  rw [← hm] at hCRm hI hnorm ⊢
  have hm0 : 0 ≤ m := hm ▸ Nat.cast_nonneg _
  have hsρ : 1 ≤ Real.sqrt ρ := Real.one_le_sqrt.2 hρ1
  have hCR0 : 0 < CR := by
    have : 0 < 100 * Real.sqrt ρ * CI * CA := by
      have : (0 : ℝ) < CI := by linarith
      positivity
    linarith
  have hmpos : 0 < m := by
    rcases hm0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hCRm
      nlinarith
  have hsm := Real.sqrt_pos.2 hmpos
  have hCRle : CR ≤ μ * Real.sqrt m := by
    have h1 : CR ^ 2 ≤ (μ * Real.sqrt m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm0]; exact hCRm
    nlinarith [mul_pos hμ hsm]
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt P.θmin * CI * Real.sqrt m := ⟨_, rfl⟩
  rw [← hc]
  have hcpos : 0 < c := by
    rw [hc]
    have : (0 : ℝ) < CI := by linarith
    positivity
  have hI' : P.KappaBoundn (V i) (P.u xc) c := by
    have := (kappaBound_iff hP).1 hI
    rwa [← mul_assoc, ← hc] at this
  -- the normalized distance `M` of `u(w)` to `u(μ)`
  obtain ⟨N, hN⟩ : ∃ N, N = P.norm2 (P.u xc) (P.u w - P.u xc) := ⟨_, rfl⟩
  rw [← hN] at hnorm
  have hN0 : 0 ≤ N := hN ▸ Real.sqrt_nonneg _
  have hNsq : N ^ 2 = ∑ k, P.θ k * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) ^ 2 := by
    rw [hN]
    unfold norm2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => mul_nonneg (hP.θ_pos k).le (sq_nonneg _))]
    rfl
  refine ⟨hcpos, xc, N / Real.sqrt P.θmin, hxc, div_nonneg hN0 hsθ.le, ?_⟩
  have hsmall : Real.sqrt ρ * c * (N / Real.sqrt P.θmin) ≤ 1 / 100 := by
    have e1 : Real.sqrt ρ * c * (N / Real.sqrt P.θmin) = Real.sqrt ρ * CI * Real.sqrt m * N := by
      rw [hc]; field_simp
    have h2 : Real.sqrt ρ * CI * Real.sqrt m * N ≤
        Real.sqrt ρ * CI * Real.sqrt m * (CA / (μ * m)) :=
      mul_le_mul_of_nonneg_left hnorm (by have : (0 : ℝ) ≤ CI := (by linarith); positivity)
    have e2 : Real.sqrt ρ * CI * Real.sqrt m * (CA / (μ * m)) =
        Real.sqrt ρ * CI * CA / (μ * Real.sqrt m) := by
      have h : μ * m = μ * Real.sqrt m * Real.sqrt m := by
        rw [mul_assoc, Real.mul_self_sqrt hm0]
      rw [h]
      field_simp
    have h3 : Real.sqrt ρ * CI * CA / (μ * Real.sqrt m) ≤ 1 / 100 := by
      rw [div_le_iff₀ (mul_pos hμ hsm)]
      linarith
    rw [e1]
    linarith
  refine ⟨hsmall, ?_⟩
  have hcM : c * (N / Real.sqrt P.θmin) ≤ 1 / 100 := by
    have : c * (N / Real.sqrt P.θmin) ≤ Real.sqrt ρ * c * (N / Real.sqrt P.θmin) := by
      have := mul_nonneg hcpos.le (div_nonneg hN0 hsθ.le)
      nlinarith
    linarith
  have hr : ∀ k, localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) ≤ 1 / 10 := fun k =>
    (wNorm_le_wMax (P.H (P.u xc)) (P.u w - P.u xc) k).trans hmax
  have hM : ∑ k, P.θ k / P.θmin * localNorm (P.F k) (P.u xc k) (P.u w k - P.u xc k) ^ 2 ≤
      (N / Real.sqrt P.θmin) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hθ.le, hNsq, Finset.sum_div]
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    ring
  exact resolved_center_n hP hμ hxc hxh hcpos hI' hwV hr hM (div_nonneg hN0 hsθ.le) hcM

/-- A level whose `c m^{1/2}` is positive has dimension at least `1`. -/
lemma one_le_finrank_of_pos {V : Submodule ℝ X} {a : ℝ}
    (h : 0 < a * Real.sqrt (Module.finrank ℝ V)) : (1 : ℝ) ≤ Module.finrank ℝ V := by
  have h0 : Module.finrank ℝ V ≠ 0 := by
    intro h'
    rw [h', Nat.cast_zero, Real.sqrt_zero, mul_zero] at h
    exact lt_irrefl 0 h
  exact_mod_cast Nat.one_le_iff_ne_zero.2 h0

/-- **The gap at the start of a stage, through the central path (proof of Theorem `t:initial`
(a)):** let the loop for `φ(·; μ')` on a level `V'` stop at `x ∈ x₀ + V'` with the radius `β_c ≤
1/10`, let the minimizer `x̂'` of that level lie within per-node distance `1/4` of `x(μ')`, with
`φn(x̂') - φn(x(μ')) ≤ M'²`, and let `μ = (1 - α) μ'` with `0 ≤ α < 1`. Then the gap `Δ` from `x` to
the minimizer `x̂` of `φ(·; μ)` on any level satisfies `Δ ≤ b + α (1 - α)⁻¹ ϑ̂^{1/2} s + ϑ̂ α² / (1
- α)`, where `b ≤ β_c² + M'²` is the gap from `x` to `x(μ')` and `s = ‖u - u(μ')‖_{u(μ'),2}`
(normalized) satisfies `s² ≤ (19/6) b`: the gap to `x(μ)` is `b`, plus a cross term, plus the path
term (`central_path_gap`); `u` lies within per-node distance `7/12` of `u(μ')`. -/
lemma transition_gap_n (hP : P.Standing) {μ' α : ℝ} (hμ' : 0 < μ') (hα0 : 0 ≤ α) (hα1 : α < 1)
    {V' V : Submodule ℝ X} {x₀ x xh' xc' xc xh : X} (hx : P.Interior x) (hxV : x - x₀ ∈ V')
    {βc : ℝ} (hβc10 : βc ≤ 1 / 10) (hdone : P.LevelDonen V' μ' βc x)
    (hxh' : P.IsLevelMinn μ' x₀ V' xh') (hxc' : P.IsCentral μ' xc') {M' : ℝ}
    (hgap' : P.φn μ' xh' - P.φn μ' xc' ≤ M' ^ 2)
    (hρ' : P.maxNorm (P.u xc') (P.u xh' - P.u xc') < 1 / 4)
    (hxc : P.IsCentral ((1 - α) * μ') xc) (hxh : P.IsLevelMinn ((1 - α) * μ') x₀ V xh) :
    ∃ b s, 0 ≤ s ∧ b ≤ βc ^ 2 + M' ^ 2 ∧ s ^ 2 ≤ 19 / 6 * b ∧
      P.φn ((1 - α) * μ') x - P.φn ((1 - α) * μ') xh ≤
        b + α / (1 - α) * (Real.sqrt P.ϑhat * s) + P.ϑhat * α ^ 2 / (1 - α) := by
  have hθ := hP.θmin_pos
  have h1α : 0 < 1 - α := by linarith
  obtain ⟨hend, hnear⟩ := stage_end_n hP hμ' hβc10 hx hxV hxh' hdone
  -- the gap `b` from `x` to `x(μ')`
  obtain ⟨ha, -, -⟩ := level_starts_n P hP hμ' hxc'
  obtain ⟨b, hbdef⟩ : ∃ b, b = P.φn μ' x - P.φn μ' xc' := ⟨_, rfl⟩
  have hb : b ≤ βc ^ 2 + M' ^ 2 := by rw [hbdef]; linarith
  have hbb : b = P.bbarn xc' x := hbdef.trans (ha x hx)
  -- `u` lies within per-node distance `7/12` of `u(μ')`
  have hloc := localNorm_near hP hxc'.1 hρ'
  have hr : ∀ k, localNorm (P.F k) (P.u xc' k) (P.u x k - P.u xc' k) ≤ 7 / 12 := by
    intro k
    have e : P.u x k - P.u xc' k = (P.u x k - P.u xh' k) + (P.u xh' k - P.u xc' k) := by abel
    rw [e]
    have hpd := hP.posDef_u hxc'.1 k
    have h1 := wNorm_add_le hpd (P.u x k - P.u xh' k) (P.u xh' k - P.u xc' k)
    have h2 : wNorm (P.H (P.u xc') k) (P.u x k - P.u xh' k) ≤
        4 / 3 * wNorm (P.H (P.u xh') k) (P.u x k - P.u xh' k) := (hloc k _).2
    have h3 : wNorm (P.H (P.u xh') k) (P.u x k - P.u xh' k) ≤ 1 / 4 :=
      (wNorm_le_wMax (P.H (P.u xh')) (P.u x - P.u xh') k).trans hnear.le
    have h4 : wNorm (P.H (P.u xc') k) (P.u xh' k - P.u xc' k) ≤ 1 / 4 :=
      (wNorm_le_wMax (P.H (P.u xc')) (P.u xh' - P.u xc') k).trans hρ'.le
    show wNorm (P.H (P.u xc') k) ((P.u x k - P.u xh' k) + (P.u xh' k - P.u xc' k)) ≤ 7 / 12
    linarith
  -- `s² = ‖u - u(μ')‖²_{u(μ'),2} ≤ (19/6) b`, from `r² ≤ 2 (1 + r) ϖ(r)` and `ϖ(r_k) ≤ b_k`
  have hnode : ∀ k, localNorm (P.F k) (P.u xc' k) (P.Gv (x - xc') k) ^ 2 ≤
      19 / 6 * bregman (P.F k) (P.u xc' k) (P.u x k) := by
    intro k
    have e : P.Gv (x - xc') k = P.u x k - P.u xc' k := (u_sub_u x xc' k).symm
    rw [e]
    obtain ⟨r, hrdef⟩ : ∃ r, r = localNorm (P.F k) (P.u xc' k) (P.u x k - P.u xc' k) :=
      ⟨_, rfl⟩
    rw [← hrdef]
    have hr0 : 0 ≤ r := hrdef ▸ wNorm_nonneg _ _
    have hr712 : r ≤ 7 / 12 := hrdef ▸ hr k
    have hv := varpi_le_bregman (hP.cone k) (hP.barrier k) (hxc'.1 k) (hx k)
    rw [← hrdef] at hv
    have h1 := sq_div_le_two_varpi hr0
    rw [div_le_iff₀ (by linarith)] at h1
    have hvn := varpi_nonneg hr0
    nlinarith
  obtain ⟨s, hsdef⟩ : ∃ s, s = P.norm2n (P.u xc') (P.Gv (x - xc')) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hsdef ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 ≤ 19 / 6 * b := by
    rw [hsdef, norm2_sq hP, hbb]
    unfold bbarn
    have h1 : ∑ k, P.θ k / P.θmin * localNorm (P.F k) (P.u xc' k) (P.Gv (x - xc') k) ^ 2 ≤
        ∑ k, P.θ k / P.θmin * (19 / 6 * bregman (P.F k) (P.u xc' k) (P.u x k)) :=
      Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hnode k) (div_nonneg (hP.θ_pos k).le hθ.le)
    have e : ∑ k, P.θ k / P.θmin * (19 / 6 * bregman (P.F k) (P.u xc' k) (P.u x k)) =
        19 / 6 * ((∑ k, P.θ k * bregman (P.F k) (P.u xc' k) (P.u x k)) / P.θmin) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    linarith
  refine ⟨b, s, hs0, hb, hs2, ?_⟩
  -- the cross term
  have hfoc := hxc'.gradPhi_eq_zero hP (x - xc')
  unfold gradPhi at hfoc
  have hg := abs_sum_grad_le hP hxc'.1 (x - xc')
  rw [← hsdef] at hg
  obtain ⟨g, hgdef⟩ : ∃ g, g = ∑ k, P.θ k *
      inner ℝ (gradient (P.F k) (P.u xc' k)) (P.G k (x - xc')) := ⟨_, rfl⟩
  rw [← hgdef] at hfoc hg
  have hcx : P.c x - P.c xc' = -(μ' * g) := by
    have h1 : P.c (x - xc') / μ' = -g := by linarith
    rw [div_eq_iff hμ'.ne'] at h1
    rw [← map_sub]
    linarith
  have e1 : P.φn ((1 - α) * μ') x - P.φn ((1 - α) * μ') xc' - b =
      ((P.c x - P.c xc') / ((1 - α) * μ') - (P.c x - P.c xc') / μ') / P.θmin := by
    rw [hbdef]
    unfold φn
    ring
  have e2 : (P.c x - P.c xc') / ((1 - α) * μ') - (P.c x - P.c xc') / μ' =
      α / (1 - α) * (-g) := by
    rw [hcx]
    field_simp
    ring
  have hgs : -g / P.θmin ≤ Real.sqrt P.ϑhat * s := by
    rw [div_le_iff₀ hθ]
    have := neg_le_abs g
    linarith
  have hcross : P.φn ((1 - α) * μ') x - P.φn ((1 - α) * μ') xc' ≤
      b + α / (1 - α) * (Real.sqrt P.ϑhat * s) := by
    have h1 : P.φn ((1 - α) * μ') x - P.φn ((1 - α) * μ') xc' - b =
        α / (1 - α) * (-g / P.θmin) := by
      rw [e1, e2]; ring
    have h2 := mul_le_mul_of_nonneg_left hgs (div_nonneg hα0 h1α.le)
    linarith
  -- the path term, and `φ(x̂; μ) ≥ φ(x(μ); μ)`
  have hpath := central_path_gap hP hμ' hα0 hα1 hxc hxc'
  have hcen := hxc.φn_le hP hxh.1
  linarith

/-- The numbers of the proof of Theorem `t:initial` (a): with `κ = min(1, (16/9) c)`, `c M' ≤ 1/99`,
`c α ϑ̂^{1/2} ≤ 1/160` and `α ≤ 1/160`, the bound of `transition_gap_n` times `κ²` is at most
`1/50`; here `κ s ≤ 1/5` and `κ α ϑ̂^{1/2} ≤ 1/90`. -/
lemma transition_num {κ c b s α ϑ M' βc : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκc : κ ≤ 16 / 9 * c) (hc : 0 ≤ c) (hM0' : 0 ≤ M') (hcM : c * M' ≤ 1 / 99)
    (hβc0 : 0 ≤ βc) (hβc10 : βc ≤ 1 / 10) (hb : b ≤ βc ^ 2 + M' ^ 2) (hs0 : 0 ≤ s)
    (hs2 : s ^ 2 ≤ 19 / 6 * b) (hα0 : 0 ≤ α) (hα160 : α ≤ 1 / 160) (hϑ0 : 0 ≤ ϑ)
    (hcα : c * α * Real.sqrt ϑ ≤ 1 / 160) :
    κ ^ 2 * (b + α / (1 - α) * (Real.sqrt ϑ * s) + ϑ * α ^ 2 / (1 - α)) ≤ 1 / 50 := by
  have h1α : 0 < 1 - α := by linarith
  have hκ2 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ0 hκ1
  have hκc2 : κ ^ 2 ≤ (16 / 9 * c) ^ 2 := pow_le_pow_left₀ hκ0 hκc 2
  have hcM0 : 0 ≤ c * M' := mul_nonneg hc hM0'
  have hcM2 : (c * M') ^ 2 ≤ (1 / 99) ^ 2 := pow_le_pow_left₀ hcM0 hcM 2
  have hβc2 : βc ^ 2 ≤ 1 / 100 := by nlinarith
  have hB : κ ^ 2 * b ≤ 1 / 100 + 256 / 81 * (1 / 99) ^ 2 := by
    calc κ ^ 2 * b ≤ κ ^ 2 * (βc ^ 2 + M' ^ 2) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = κ ^ 2 * βc ^ 2 + κ ^ 2 * M' ^ 2 := by ring
      _ ≤ 1 * βc ^ 2 + (16 / 9 * c) ^ 2 * M' ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hκ2 (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hκc2 (sq_nonneg _))
      _ = βc ^ 2 + 256 / 81 * (c * M') ^ 2 := by ring
      _ ≤ 1 / 100 + 256 / 81 * (1 / 99) ^ 2 :=
          add_le_add hβc2 (mul_le_mul_of_nonneg_left hcM2 (by norm_num))
  -- `κ s ≤ 1/5`
  have hT : κ * s ≤ 1 / 5 := by
    have h1 : (κ * s) ^ 2 ≤ 19 / 6 * (κ ^ 2 * b) := by
      have := mul_le_mul_of_nonneg_left hs2 (sq_nonneg κ)
      rw [mul_pow]
      linarith
    have h2 : 19 / 6 * (κ ^ 2 * b) ≤ 19 / 6 * (1 / 100 + 256 / 81 * (1 / 99) ^ 2) :=
      mul_le_mul_of_nonneg_left hB (by norm_num)
    have h3 : (κ * s) ^ 2 ≤ (1 / 5) ^ 2 := by
      have : 19 / 6 * (1 / 100 + 256 / 81 * (1 / 99 : ℝ) ^ 2) ≤ (1 / 5) ^ 2 := by norm_num
      linarith
    exact le_of_sq_le_sq_of_nonneg (by norm_num) h3
  -- `κ α ϑ^{1/2} ≤ 1/90`
  have hsϑ0 : 0 ≤ Real.sqrt ϑ := Real.sqrt_nonneg _
  have hK0 : 0 ≤ κ * α * Real.sqrt ϑ := mul_nonneg (mul_nonneg hκ0 hα0) hsϑ0
  have hK : κ * α * Real.sqrt ϑ ≤ 1 / 90 := by
    have h1 : κ * (α * Real.sqrt ϑ) ≤ 16 / 9 * c * (α * Real.sqrt ϑ) :=
      mul_le_mul_of_nonneg_right hκc (mul_nonneg hα0 hsϑ0)
    have e : 16 / 9 * c * (α * Real.sqrt ϑ) = 16 / 9 * (c * α * Real.sqrt ϑ) := by ring
    have e' : κ * α * Real.sqrt ϑ = κ * (α * Real.sqrt ϑ) := by ring
    rw [e']
    linarith
  have hinv : 1 / (1 - α) ≤ 160 / 159 := by
    rw [div_le_div_iff₀ h1α (by norm_num)]; linarith
  -- the cross term and the path term
  have hcross : κ ^ 2 * (α / (1 - α) * (Real.sqrt ϑ * s)) ≤ 1 / 450 * (160 / 159) := by
    have e : κ ^ 2 * (α / (1 - α) * (Real.sqrt ϑ * s)) =
        (κ * α * Real.sqrt ϑ) * (κ * s) * (1 / (1 - α)) := by
      field_simp
    rw [e]
    have h1 : (κ * α * Real.sqrt ϑ) * (κ * s) ≤ 1 / 90 * (1 / 5) :=
      mul_le_mul hK hT (mul_nonneg hκ0 hs0) (by norm_num)
    calc (κ * α * Real.sqrt ϑ) * (κ * s) * (1 / (1 - α))
        ≤ 1 / 90 * (1 / 5) * (160 / 159) :=
          mul_le_mul h1 hinv (by positivity) (by norm_num)
      _ = 1 / 450 * (160 / 159) := by norm_num
  have hpath : κ ^ 2 * (ϑ * α ^ 2 / (1 - α)) ≤ (1 / 90) ^ 2 * (160 / 159) := by
    have e : κ ^ 2 * (ϑ * α ^ 2 / (1 - α)) = (κ * α * Real.sqrt ϑ) ^ 2 * (1 / (1 - α)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hϑ0]
      field_simp
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ hK0 hK 2) hinv (by positivity) (by positivity)
  have e : κ ^ 2 * (b + α / (1 - α) * (Real.sqrt ϑ * s) + ϑ * α ^ 2 / (1 - α)) =
      κ ^ 2 * b + κ ^ 2 * (α / (1 - α) * (Real.sqrt ϑ * s)) + κ ^ 2 * (ϑ * α ^ 2 / (1 - α)) := by
    ring
  have hnum : 1 / 100 + 256 / 81 * (1 / 99 : ℝ) ^ 2 + 1 / 450 * (160 / 159) +
      (1 / 90) ^ 2 * (160 / 159) ≤ 1 / 50 := by norm_num
  rw [e]
  linarith

/-- **Consecutive stages (proof of Theorem `t:initial` (a)):** under the hypotheses of
`transition_gap_n`, with `0 ≤ α ≤ 1/160`, if `c ≥ 0`, `c M' ≤ 1/99` and `c α ϑ̂^{1/2} ≤ 1/160`, then
`min(1, (16/9) c)² Δ ≤ 1/50`. -/
lemma transition_n (hP : P.Standing) {μ' α : ℝ} (hμ' : 0 < μ') (hα0 : 0 ≤ α)
    (hα160 : α ≤ 1 / 160) {V' V : Submodule ℝ X} {x₀ x xh' xc' xc xh : X} (hx : P.Interior x)
    (hxV : x - x₀ ∈ V') {βc : ℝ} (hβc0 : 0 ≤ βc) (hβc10 : βc ≤ 1 / 10)
    (hdone : P.LevelDonen V' μ' βc x) (hxh' : P.IsLevelMinn μ' x₀ V' xh')
    (hxc' : P.IsCentral μ' xc') {M' : ℝ} (hM0' : 0 ≤ M')
    (hgap' : P.φn μ' xh' - P.φn μ' xc' ≤ M' ^ 2)
    (hρ' : P.maxNorm (P.u xc') (P.u xh' - P.u xc') < 1 / 4)
    (hxc : P.IsCentral ((1 - α) * μ') xc) (hxh : P.IsLevelMinn ((1 - α) * μ') x₀ V xh)
    {c : ℝ} (hc : 0 ≤ c) (hcM : c * M' ≤ 1 / 99)
    (hcα : c * α * Real.sqrt P.ϑhat ≤ 1 / 160) :
    min 1 (16 / 9 * c) ^ 2 * (P.φn ((1 - α) * μ') x - P.φn ((1 - α) * μ') xh) ≤ 1 / 50 := by
  obtain ⟨b, s, hs0, hb, hs2, hΔ⟩ := transition_gap_n hP hμ' hα0 (by linarith) hx hxV hβc10
    hdone hxh' hxc' hgap' hρ' hxc hxh
  have hκ0 : 0 ≤ min 1 (16 / 9 * c) := le_min zero_le_one (by positivity)
  exact (mul_le_mul_of_nonneg_left hΔ (sq_nonneg _)).trans
    (transition_num hκ0 (min_le_left _ _) (min_le_right _ _) hc hM0' hcM hβc0 hβc10 hb hs0 hs2
      hα0 hα160 (le_trans zero_le_one hP.ϑhat_ge_one) hcα)

/-- The parameters of a short reduction: if `(1 - ᾱ m^{-1/2}) μ' ≤ μ ≤ μ'` with `m ≥ 1`,
`C_I ≥ 1` and `ᾱ ≤ 1/(160 C_I ϑ̄^{1/2})`, then `μ = (1 - α) μ'` with `0 ≤ α ≤ 1/160` and
`c α ϑ̂^{1/2} ≤ 1/160`, where `c = θ_min^{1/2} C_I m^{1/2}`. -/
lemma short_reduction_params (hP : P.Standing) {μ μ' ᾱ CI m : ℝ} (hμ' : 0 < μ')
    (hmu : μ ≤ μ') (hCI : 1 ≤ CI) (hm : 1 ≤ m) (hᾱ : ᾱ ≤ 1 / (160 * CI * Real.sqrt P.ϑbar))
    (hmv : (1 - ᾱ / Real.sqrt m) * μ' ≤ μ) :
    ∃ α, μ = (1 - α) * μ' ∧ 0 ≤ α ∧ α ≤ 1 / 160 ∧
      Real.sqrt P.θmin * CI * Real.sqrt m * α * Real.sqrt P.ϑhat ≤ 1 / 160 := by
  obtain ⟨α, hαdef⟩ : ∃ α, α = 1 - μ / μ' := ⟨_, rfl⟩
  have hμα : μ = (1 - α) * μ' := by rw [hαdef, sub_sub_cancel, div_mul_cancel₀ μ hμ'.ne']
  have hα0 : 0 ≤ α := by rw [hαdef, sub_nonneg, div_le_one hμ']; exact hmu
  have hsm : 1 ≤ Real.sqrt m := Real.one_le_sqrt.2 hm
  have hsm0 : 0 < Real.sqrt m := by linarith
  have hαm : α * Real.sqrt m ≤ ᾱ := by
    have h1 : 1 - ᾱ / Real.sqrt m ≤ μ / μ' := by rw [le_div_iff₀ hμ']; exact hmv
    have h2 : α ≤ ᾱ / Real.sqrt m := by rw [hαdef]; linarith
    rwa [le_div_iff₀ hsm0] at h2
  have hϑ1 : 1 ≤ Real.sqrt P.ϑbar := Real.one_le_sqrt.2 hP.ϑbar_ge_one
  have hpos : 0 < 160 * CI * Real.sqrt P.ϑbar := by
    have : (0 : ℝ) < CI := by linarith
    positivity
  have hᾱ1 : ᾱ * (160 * CI * Real.sqrt P.ϑbar) ≤ 1 := by rwa [le_div_iff₀ hpos] at hᾱ
  have hCIϑ : 1 ≤ CI * Real.sqrt P.ϑbar := one_le_mul_of_one_le_of_one_le hCI hϑ1
  have hα : α ≤ ᾱ := calc
    α = α * 1 := (mul_one α).symm
    _ ≤ α * Real.sqrt m := mul_le_mul_of_nonneg_left hsm hα0
    _ ≤ ᾱ := hαm
  have hᾱ0 : 0 ≤ ᾱ := hα0.trans hα
  refine ⟨α, hμα, hα0, ?_, ?_⟩
  · have h4 := mul_le_mul_of_nonneg_left hCIϑ (by positivity : (0 : ℝ) ≤ 160 * ᾱ)
    linarith
  · have e : Real.sqrt P.θmin * CI * Real.sqrt m * α * Real.sqrt P.ϑhat =
        CI * Real.sqrt P.ϑbar * (α * Real.sqrt m) := by
      rw [← ϑhat_eq hP]; ring
    rw [e]
    have h1 : CI * Real.sqrt P.ϑbar * (α * Real.sqrt m) ≤ CI * Real.sqrt P.ϑbar * ᾱ :=
      mul_le_mul_of_nonneg_left hαm (by linarith)
    linarith

end Resolved

/-! ### Lemma `l:levelstart` (b) for any stages -/

/-- **Lemma `l:levelstart` (b) for any stages.**  Let `0 ≤ β_c ≤ 1/4`.  If the loop of a stage for
`φ(·; μ)` on a level `V'` stops at `x ∈ x₀ + V'` with the radius `β_c`, then
`φ(x; μ) - φ(x̂'; μ) ≤ θ_min ϖ_*(β_c) ≤ θ_min β_c²` for the minimizer `x̂'` of `φ(·; μ)` on
`x₀ + V'`, `x` lies within per-node distance `ϖ⁻¹(ϖ_*(β_c))` of `x̂'` (that is,
`ϖ(‖u - û'‖_{û',∞}) ≤ ϖ_*(β_c)`); these two are the paper's (b).  Moreover, beyond the paper,
`φ(x; μ) - φ(x̂; μ) ≤ b̄(w) + θ_min β_c²` for the minimizer `x̂` of `φ(·; μ)` on any level and every
strictly feasible `w ∈ x₀ + V'`, and the first stage starts with `Δ ≤ b̄(x₀)`:
`φ(x₀; μ) - φ(x̂; μ) ≤ b̄(x₀)`. -/
theorem stage_starts (P : ConicProgram X) (hP : P.Standing) {μ : ℝ} (hμ : 0 < μ) {xc : X}
    (hxc : P.IsCentral μ xc) {V' V : Submodule ℝ X} {x₀ x xh' xh : X} (hx₀ : P.Interior x₀)
    {βc : ℝ} (hβc0 : 0 ≤ βc) (hβc : βc ≤ 1 / 4) (hx : P.Interior x) (hxV : x - x₀ ∈ V')
    (hdone : P.LevelDone V' μ βc x) (hxh' : P.IsLevelMin μ x₀ V' xh')
    (hxh : P.IsLevelMin μ x₀ V xh) :
    P.φ μ x - P.φ μ xh' ≤ P.θmin * varpiStar βc ∧ varpiStar βc ≤ βc ^ 2 ∧
      varpi (P.maxNorm (P.u xh') (P.u x - P.u xh')) ≤ varpiStar βc ∧
      (∀ w, P.Interior w → w - x₀ ∈ V' →
        P.φ μ x - P.φ μ xh ≤ P.bbar xc w + P.θmin * βc ^ 2) ∧
      P.φ μ x₀ - P.φ μ xh ≤ P.bbar xc x₀ := by
  have hθ := hP.θmin_pos
  rw [isLevelMin_iff hP] at hxh' hxh
  obtain ⟨d, hd, hdec⟩ := (levelDone_iff hP).1 hdone
  have hδ0 : 0 ≤ P.decrementn μ x d := Real.sqrt_nonneg _
  have hxhx : xh' - x ∈ V' := by
    rw [show xh' - x = (xh' - x₀) - (x - x₀) by abel]; exact V'.sub_mem hxh'.2.1 hxV
  have hgap := gap_le_k hP hx hd one_pos (kappaBound_one hP V' (P.u x)) (by linarith) hxh'.1
    hxhx
  rw [one_mul, one_pow, div_one] at hgap
  have hst : varpiStar (P.decrementn μ x d) ≤ varpiStar βc :=
    varpiStar_mono hδ0 hdec (by linarith)
  have hsq : varpiStar βc ≤ βc ^ 2 := varpiStar_le_sq hβc0 (by linarith)
  have hst0 : 0 ≤ varpiStar βc := varpiStar_zero ▸ varpiStar_mono le_rfl hβc0 (by linarith)
  have hn : P.φn μ x - P.φn μ xh' ≤ varpiStar βc := by linarith
  have h1 : P.φ μ x - P.φ μ xh' ≤ P.θmin * varpiStar βc := by
    rw [φ_eq hP, φ_eq hP, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hn hθ.le
  obtain ⟨ha, -, -⟩ := level_starts P hP hμ hxc
  have h4 := hxc.2 xh hxh.1
  refine ⟨h1, hsq, ?_, ?_, by linarith [ha x₀ hx₀]⟩
  · obtain ⟨-, -, hlc⟩ := level_starts_n P hP hμ hxc
    have hv := hlc V' x₀ xh' hxh' x (varpiStar βc) hx hxV (by linarith)
    have e : P.u x - P.u xh' = P.Gv (x - xh') := funext fun k => u_sub_u x xh' k
    rw [e]
    have hk1 : P.kappan V' (P.u xh') ≤ 1 := kappa_le (kappaBound_one hP V' _) zero_le_one
    have hk0 := kappa_nonneg hP V' (P.u xh')
    have hk : P.kappan V' (P.u xh') ^ 2 ≤ 1 := pow_le_one₀ hk0 hk1
    have := mul_le_mul_of_nonneg_right hk hst0
    linarith
  · intro w hw hwV
    have h2 := ha w hw
    have h3 : P.φ μ xh' ≤ P.φ μ w := by
      rw [φ_eq hP, φ_eq hP]
      exact mul_le_mul_of_nonneg_left (hxh'.2.2 w hw hwV) hθ.le
    have h5 := mul_le_mul_of_nonneg_left hsq hθ.le
    linarith

/-! ### Theorem `t:initial` (a) and (b) -/

/-- **Theorem `t:initial` (a): a resolved stage after a resolved stage.** Let `0 < β_c ≤ β ≤ 1/4`
with `β_c ≤ 1/10`, let the levels have dimensions `m_i = dim V i` with `m_{i+1} ≤ ρ m_i`, let `C_I ≥
1`, `C_A > 0`, `C_R ≥ 100 ρ^{1/2} C_I C_A` and `ᾱ ≤ 1/(160 C_I ϑ̄^{1/2})`, and let the stages `s`
and `s + 1` of Algorithm `alg:start` be resolved, with `μ_{s+1} ≥ (1 - ᾱ m_{i_{s+1}}^{-1/2}) μ_s`
and `μ_{s+1}² m_{i_{s+1}} ≤ ρ μ_s² m_{i_s}`: a change of level, a short reduction of `μ`, or both at
once. Then the loop of the stage `s + 1` takes at most `12 + log₂ log(θ_min^{-1/2} / β_c)` Newton
steps. -/
theorem multigrid_initial_phase_a (P : ConicProgram X) (hP : P.Standing)
    {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {lev : ℕ → ℕ} {mu : ℕ → ℝ} {S : ℕ}
    (hS : IsStages lev mu S J) {x₀ : X} (hx₀ : P.Interior x₀) {βc β : ℝ} (hβc : 0 < βc)
    (hβcβ : βc ≤ β) (hβ : β ≤ 1 / 4) (hβc10 : βc ≤ 1 / 10) {CI CA CR ρ ᾱ : ℝ} (hCI : 1 ≤ CI)
    (hCA : 0 < CA) (hρ1 : 1 ≤ ρ) (hCR : 100 * Real.sqrt ρ * CI * CA ≤ CR)
    (hᾱ : ᾱ ≤ 1 / (160 * CI * Real.sqrt P.ϑbar))
    {s : ℕ} (hs : 1 ≤ s) (hsS : s < S) (hres : P.Resolved V x₀ CI CA CR (lev s) (mu s))
    (hres' : P.Resolved V x₀ CI CA CR (lev (s + 1)) (mu (s + 1)))
    (hred : (1 - ᾱ / Real.sqrt (Module.finrank ℝ (V (lev (s + 1))))) * mu s ≤ mu (s + 1))
    (hdim : mu (s + 1) ^ 2 * Module.finrank ℝ (V (lev (s + 1))) ≤
      ρ * (mu s ^ 2 * Module.finrank ℝ (V (lev s)))) :
    ∀ m ms x, P.Alg2SReach V lev mu S βc β x₀ m (s + 1, ms, x) →
      (ms : ℝ) ≤ 12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc)) := by
  open ConicProgram in
  intro m ms x hrun
  have hθ := hP.θmin_pos
  have hsθ := hP.sqrt_θmin_pos
  have hβc2 : βc ^ 2 ≤ 1 / 100 := by nlinarith
  obtain ⟨hl1, hlJ, hμ⟩ := hS.2.2.1 (s + 1) (by omega) (by omega)
  obtain ⟨hl1', hlJ', hμ'⟩ := hS.2.2.1 s hs hsS.le
  obtain ⟨hlev, hmu⟩ := hS.2.2.2 s hs hsS
  -- the start of the stage `s + 1`, where the loop of the stage `s` has stopped
  obtain ⟨m', xs, hstart, hlr, -⟩ := alg2S_levelRun m _ hrun
  dsimp only at hstart hlr
  have hxs : P.Interior xs := alg2S_interior hx₀ m' _ hstart
  obtain ⟨hxsV', hdone⟩ := alg2S_stage_start hV hS m' _ hstart rfl (by dsimp only; omega)
  simp only [Nat.add_sub_cancel] at hxsV' hdone
  have hdonen := (levelDone_iff hP).1 hdone
  have hxsV : xs - x₀ ∈ V (lev (s + 1)) := levels_mono hV hl1' hlev hlJ hxsV'
  -- the minimizer of the level of the stage `s + 1`
  obtain ⟨xh, hxh⟩ := exists_levelMin hP hμ hx₀ (V (lev (s + 1)))
  rw [isLevelMin_iff hP] at hxh
  obtain ⟨hc, xc, M, hxc, -, -, hK, -, -⟩ := resolved_n hP hCI hCA hρ1 hCR hμ hres' hxh
  obtain ⟨c, hcdef⟩ : ∃ c, c = Real.sqrt P.θmin * CI *
      Real.sqrt (Module.finrank ℝ (V (lev (s + 1)))) := ⟨_, rfl⟩
  have hm1 : (1 : ℝ) ≤ Module.finrank ℝ (V (lev (s + 1))) := one_le_finrank_of_pos hc
  rw [← hcdef] at hc hK
  have hKb : P.KappaBoundn (V (lev (s + 1))) (P.u xh) (min 1 (16 / 9 * c)) :=
    (kappaBound_one hP _ _).min hK
  have hfinal : min 1 (16 / 9 * c) ^ 2 * (P.φn (mu (s + 1)) xs - P.φn (mu (s + 1)) xh) ≤
      1 / 50 := by
    -- the stage `s`
    obtain ⟨xh', hxh'⟩ := exists_levelMin hP hμ' hx₀ (V (lev s))
    rw [isLevelMin_iff hP] at hxh'
    obtain ⟨-, xc', M', hxc', hM0', hρM', -, hgap', hρ'⟩ :=
      resolved_n hP hCI hCA hρ1 hCR hμ' hres hxh'
    -- the reduction `μ_{s+1} = (1 - α) μ_s`
    obtain ⟨α, hμα, hα0, hα160, hcα⟩ := short_reduction_params hP hμ' hmu hCI hm1 hᾱ hred
    rw [← hcdef] at hcα
    -- `(1 - α) c ≤ ρ^{1/2} c'` by `μ_{s+1}² m_{i_{s+1}} ≤ ρ μ_s² m_{i_s}`, so that `c M' ≤ 1/99`
    have hsq : (1 - α) * Real.sqrt (Module.finrank ℝ (V (lev (s + 1)))) ≤
        Real.sqrt ρ * Real.sqrt (Module.finrank ℝ (V (lev s))) := by
      have h1 := Real.sqrt_le_sqrt hdim
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ.le,
        Real.sqrt_mul (show (0 : ℝ) ≤ ρ by linarith), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hμ'.le, hμα] at h1
      have h2 : mu s * ((1 - α) * Real.sqrt (Module.finrank ℝ (V (lev (s + 1))))) ≤
          mu s * (Real.sqrt ρ * Real.sqrt (Module.finrank ℝ (V (lev s)))) := by linarith
      exact le_of_mul_le_mul_left h2 hμ'
    have hcc' : (1 - α) * c ≤ Real.sqrt ρ * (Real.sqrt P.θmin * CI *
        Real.sqrt (Module.finrank ℝ (V (lev s)))) := by
      have h2 : (0 : ℝ) ≤ Real.sqrt P.θmin * CI := by
        have : (0 : ℝ) ≤ CI := by linarith
        positivity
      have h3 := mul_le_mul_of_nonneg_left hsq h2
      rw [hcdef]
      linarith
    have hcM : c * M' ≤ 1 / 99 := by
      have h1 : (1 - α) * c * M' ≤ 1 / 100 :=
        (mul_le_mul_of_nonneg_right hcc' hM0').trans hρM'
      have hcM0 : 0 ≤ c * M' := mul_nonneg hc.le hM0'
      have h2 : (1 - 1 / 160) * (c * M') ≤ (1 - α) * (c * M') :=
        mul_le_mul_of_nonneg_right (by linarith) hcM0
      linarith
    rw [hμα] at hxh hxc ⊢
    exact transition_n hP hμ' hα0 hα160 hxs hxsV' hβc.le hβc10 hdonen hxh' hxc' hM0' hgap' hρ'
      hxc hxh hc.le hcM hcα
  have hrad : βc ≤ levelRad S βc β (s + 1) ∧ levelRad S βc β (s + 1) ≤ 1 / 4 := by
    unfold levelRad
    split_ifs
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨hβcβ, hβ⟩
  exact stage_steps_n hP hμ hxs hxsV hxh hβc hrad.1 hrad.2 hKb hfinal ms x
    ((levelRun_iff hP).1 hlr)

/-- **Theorem `t:initial` (b): the default stages.** Under the hypotheses of (a), if the default
stages `(i, μ₀)` are resolved for `i₀ ≤ i ≤ J`, and the runs of Algorithm `alg:start` that are still
on the levels `i ≤ i₀` take at most `N₀` Newton steps, then Algorithm `alg:start` stops after at
most `N₀ + (J - i₀) (12 + log₂ log(θ_min^{-1/2} / β_c))` Newton steps. -/
theorem multigrid_initial_phase_b (P : ConicProgram X) (hP : P.Standing)
    {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {x₀ : X} (hx₀ : P.Interior x₀)
    {βc β μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hβc : 0 < βc) (hβcβ : βc ≤ β) (hβ : β ≤ 1 / 4)
    (hβc10 : βc ≤ 1 / 10) {CI CA CR ρ : ℝ} (hCI : 1 ≤ CI) (hCA : 0 < CA) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i, 1 ≤ i → i < J → (Module.finrank ℝ (V (i + 1)) : ℝ) ≤ ρ * Module.finrank ℝ (V i))
    (hCR : 100 * Real.sqrt ρ * CI * CA ≤ CR) {i₀ : ℕ} (hi₀ : 1 ≤ i₀) (hi₀J : i₀ ≤ J)
    (hres : ∀ i, i₀ ≤ i → i ≤ J → P.Resolved V x₀ CI CA CR i μ₀) {N₀ : ℝ}
    (hN₀ : ∀ m t, P.Alg2Reach V J βc β μ₀ x₀ m t → t.1 ≤ i₀ → (m : ℝ) ≤ N₀) :
    ∀ m t, P.Alg2Reach V J βc β μ₀ x₀ m t →
      (m : ℝ) ≤ N₀ + ((J - i₀ : ℕ) : ℝ) *
        (12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc))) := by
  open ConicProgram in
  have hS := isStages_default hV.1 hμ₀
  have hL := ell_nonneg hP hβc (by linarith)
  have hᾱ : (0 : ℝ) ≤ 1 / (160 * CI * Real.sqrt P.ϑbar) :=
    one_div_nonneg.2 (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _))
  have htot := alg2S_total (P := P) (V := V) (lev := fun i => i) (mu := fun _ => μ₀) (S := J)
    (βc := βc) (β := β) (x₀ := x₀) hi₀ (N₀ := N₀)
    (B := 12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc)))
    (fun m t ht h => hN₀ m t (alg2Reach_of_stages m t ht) h) (by
      intro m s ms x hr hs
      have hsJ := (alg2S_mem hV hS m _ hr).2.1
      dsimp only at hsJ
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hdim : μ₀ ^ 2 * (Module.finrank ℝ (V (s' + 1)) : ℝ) ≤
          ρ * (μ₀ ^ 2 * Module.finrank ℝ (V s')) := by
        have := mul_le_mul_of_nonneg_left (hρ s' (by omega) (by omega)) (sq_nonneg μ₀)
        linarith
      exact multigrid_initial_phase_a P hP hV hS hx₀ hβc hβcβ hβ hβc10 hCI hCA hρ1 hCR hᾱ
        (by omega) (by omega) (hres s' (by omega) (by omega)) (hres (s' + 1) (by omega) hsJ)
        (by simp) hdim m ms x hr)
  intro m t ht
  have ht' := alg2Reach_stages m t ht
  have h1 := htot m t ht'
  have h2 := (alg2S_mem hV hS m t ht').2.1
  have h3 : ((t.1 - i₀ : ℕ) : ℝ) ≤ ((J - i₀ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : t.1 - i₀ ≤ J - i₀)
  have := mul_le_mul_of_nonneg_right h3
    (by linarith : (0 : ℝ) ≤ 12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc)))
  linarith

/-! ### The stages of Theorem `t:initial` (c) -/

section Descending

variable {V : ℕ → Submodule ℝ X} {J : ℕ} {CR : ℝ}

/-- If the level `J` resolves `μ₀ ≥ 0`, then for `μ ≥ μ₀` the coarsest level `i(μ)` that resolves
`μ` exists: `1 ≤ i(μ) ≤ J`, `μ² m_{i(μ)} ≥ C_R²`, and the coarser levels do not resolve `μ`. -/
lemma resLevel_spec (hJ1 : 1 ≤ J) {μ₀ : ℝ} (hJ : CR ^ 2 ≤ μ₀ ^ 2 * Module.finrank ℝ (V J))
    (hμ₀ : 0 ≤ μ₀) {μ : ℝ} (hμ : μ₀ ≤ μ) :
    1 ≤ resLevel V CR μ ∧ resLevel V CR μ ≤ J ∧
      CR ^ 2 ≤ μ ^ 2 * Module.finrank ℝ (V (resLevel V CR μ)) ∧
      ∀ i, 1 ≤ i → i < resLevel V CR μ → μ ^ 2 * Module.finrank ℝ (V i) < CR ^ 2 := by
  have hmem : J ∈ {i : ℕ | 1 ≤ i ∧ CR ^ 2 ≤ μ ^ 2 * Module.finrank ℝ (V i)} :=
    And.intro hJ1 (hJ.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ₀ hμ 2) (Nat.cast_nonneg _)))
  have hin : 1 ≤ resLevel V CR μ ∧
      CR ^ 2 ≤ μ ^ 2 * Module.finrank ℝ (V (resLevel V CR μ)) :=
    Nat.sInf_mem (Set.nonempty_of_mem hmem)
  refine ⟨hin.1, Nat.sInf_le hmem, hin.2, fun i hi hlt => ?_⟩
  by_contra h
  push Not at h
  exact absurd (Nat.sInf_le (s := {i : ℕ | 1 ≤ i ∧ CR ^ 2 ≤ μ ^ 2 * Module.finrank ℝ (V i)})
    (And.intro hi h)) (not_le.2 hlt)

/-- The coarsest level that resolves `μ` does not decrease as `μ` decreases. -/
lemma resLevel_anti (hJ1 : 1 ≤ J) {μ₀ : ℝ} (hJ : CR ^ 2 ≤ μ₀ ^ 2 * Module.finrank ℝ (V J))
    (hμ₀ : 0 ≤ μ₀) {μ μ' : ℝ} (hμ : μ₀ ≤ μ) (hμμ' : μ ≤ μ') :
    resLevel V CR μ' ≤ resLevel V CR μ := by
  obtain ⟨h1, -, h3, -⟩ := resLevel_spec hJ1 hJ hμ₀ hμ
  exact Nat.sInf_le (s := {i : ℕ | 1 ≤ i ∧ CR ^ 2 ≤ μ' ^ 2 * Module.finrank ℝ (V i)})
    (And.intro h1 (h3.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hμ₀.trans hμ) hμμ' 2) (Nat.cast_nonneg _))))

/-- The coarsest level that resolves `μ ≤ μ°` resolves it at most `ρ` times over:
`μ² m_{i(μ)} ≤ ρ C_R²`, if `μ°² m_1 ≤ C_R²` and `m_{i+1} ≤ ρ m_i`. -/
lemma resLevel_le (hJ1 : 1 ≤ J) {μ₀ μc ρ : ℝ} (hJ : CR ^ 2 ≤ μ₀ ^ 2 * Module.finrank ℝ (V J))
    (hμ₀ : 0 ≤ μ₀) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i, 1 ≤ i → i < J → (Module.finrank ℝ (V (i + 1)) : ℝ) ≤ ρ * Module.finrank ℝ (V i))
    (h1 : μc ^ 2 * Module.finrank ℝ (V 1) ≤ CR ^ 2) {μ : ℝ} (hμ : μ₀ ≤ μ) (hμc : μ ≤ μc) :
    μ ^ 2 * Module.finrank ℝ (V (resLevel V CR μ)) ≤ ρ * CR ^ 2 := by
  obtain ⟨hi1, hiJ, -, hcoarse⟩ := resLevel_spec hJ1 hJ hμ₀ hμ
  rcases Nat.lt_or_ge 1 (resLevel V CR μ) with h | h
  · -- the level below does not resolve `μ`
    obtain ⟨j, hj⟩ : ∃ j, resLevel V CR μ = j + 1 := ⟨resLevel V CR μ - 1, by omega⟩
    have h2 := hcoarse j (by omega) (by omega)
    have h3 := hρ j (by omega) (by omega)
    rw [hj]
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg μ)
    have h5 := mul_le_mul_of_nonneg_left h2.le (show (0 : ℝ) ≤ ρ by linarith)
    linarith
  · -- the first level
    rw [show resLevel V CR μ = 1 by omega]
    have h5 : μ ^ 2 * Module.finrank ℝ (V 1) ≤ μc ^ 2 * Module.finrank ℝ (V 1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hμ₀.trans hμ) hμc 2) (Nat.cast_nonneg _)
    have h6 := mul_le_mul_of_nonneg_right hρ1 (sq_nonneg CR)
    linarith

/-- The short-step condition of Theorem `t:initial` (a): if `1/μ ≤ 1/μ' + δ` with
`0 < δ ≤ ᾱ / (ρ^{1/2} C_R)` and `μ² m ≤ ρ C_R²`, then `μ ≥ (1 - ᾱ m^{-1/2}) μ'`. -/
lemma short_step_of {ᾱ ρ δ μ μ' m : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ') (hm : 0 < m)
    (hCR : 0 < CR) (hρ1 : 1 ≤ ρ) (hδ0 : 0 < δ) (hδ : δ ≤ ᾱ / (Real.sqrt ρ * CR))
    (ht : 1 / μ ≤ 1 / μ' + δ) (hm' : μ ^ 2 * m ≤ ρ * CR ^ 2) :
    (1 - ᾱ / Real.sqrt m) * μ' ≤ μ := by
  have hsm := Real.sqrt_pos.2 hm
  have hsρ := Real.sqrt_pos.2 (show (0 : ℝ) < ρ by linarith)
  have hρCR : 0 < Real.sqrt ρ * CR := mul_pos hsρ hCR
  -- `μ m^{1/2} ≤ ρ^{1/2} C_R`
  have h1 : μ * Real.sqrt m ≤ Real.sqrt ρ * CR := by
    refine le_of_sq_le_sq_of_nonneg hρCR.le ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt (by linarith)]
    exact hm'
  -- `μ' ≤ μ + δ μ μ'`
  have h2 : μ' ≤ μ + δ * (μ * μ') := by
    have h := mul_le_mul_of_nonneg_left ht (mul_pos hμ hμ').le
    have e1 : μ * μ' * (1 / μ) = μ' := by field_simp
    have e2 : μ * μ' * (1 / μ' + δ) = μ + δ * (μ * μ') := by field_simp
    rw [e1, e2] at h
    exact h
  -- `δ μ μ' ≤ ᾱ μ' / m^{1/2}`
  have hᾱ0 : 0 ≤ ᾱ := by
    have := hδ0.trans_le hδ
    rw [lt_div_iff₀ hρCR, zero_mul] at this
    exact this.le
  have h3 : δ * (μ * μ') ≤ ᾱ * μ' / Real.sqrt m := by
    have h4 : δ * (μ * μ') ≤ ᾱ / (Real.sqrt ρ * CR) * (μ * μ') :=
      mul_le_mul_of_nonneg_right hδ (mul_pos hμ hμ').le
    have h5 : μ / (Real.sqrt ρ * CR) ≤ 1 / Real.sqrt m := by
      rw [div_le_div_iff₀ hρCR hsm]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hᾱ0 hμ'.le)
    have e3 : ᾱ / (Real.sqrt ρ * CR) * (μ * μ') = ᾱ * μ' * (μ / (Real.sqrt ρ * CR)) := by ring
    have e4 : ᾱ * μ' * (1 / Real.sqrt m) = ᾱ * μ' / Real.sqrt m := by ring
    linarith
  have e5 : (1 - ᾱ / Real.sqrt m) * μ' = μ' - ᾱ * μ' / Real.sqrt m := by ring
  rw [e5]
  linarith

variable {μ₀ μc δ : ℝ}

/-- `1/μ_s = min(1/μ° + (s - 1) δ, 1/μ₀)`, with `μ₀ ≤ μ_s ≤ μ°`. -/
lemma descMu_bounds (hμ₀ : 0 < μ₀) (hμc : μ₀ < μc) (hδ0 : 0 < δ) (s : ℕ) :
    0 < min (1 / μc + ((s - 1 : ℕ) : ℝ) * δ) (1 / μ₀) ∧
      descMu μ₀ μc δ s = 1 / min (1 / μc + ((s - 1 : ℕ) : ℝ) * δ) (1 / μ₀) ∧
      μ₀ ≤ descMu μ₀ μc δ s ∧ descMu μ₀ μc δ s ≤ μc := by
  have hμc0 : 0 < μc := hμ₀.trans hμc
  have hs0 : (0 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0.le
  have hmin : 0 < min (1 / μc + ((s - 1 : ℕ) : ℝ) * δ) (1 / μ₀) :=
    lt_min (by positivity) (by positivity)
  refine ⟨hmin, rfl, ?_, ?_⟩
  · unfold descMu
    rw [le_div_iff₀ hmin]
    have h := mul_le_mul_of_nonneg_left (min_le_right (1 / μc + ((s - 1 : ℕ) : ℝ) * δ) (1 / μ₀))
      hμ₀.le
    rw [mul_one_div_cancel hμ₀.ne'] at h
    exact h
  · unfold descMu
    rw [div_le_iff₀ hmin]
    have h2 : 1 / μc ≤ min (1 / μc + ((s - 1 : ℕ) : ℝ) * δ) (1 / μ₀) :=
      le_min (by linarith) (one_div_le_one_div_of_le hμ₀ hμc.le)
    have h := mul_le_mul_of_nonneg_left h2 hμc0.le
    rw [mul_one_div_cancel hμc0.ne'] at h
    exact h

/-- `μ_s` does not increase, and `1/μ_{s+1} ≤ 1/μ_s + δ`. -/
lemma descMu_step (hμ₀ : 0 < μ₀) (hμc : μ₀ < μc) (hδ0 : 0 < δ) {s : ℕ} (hs : 1 ≤ s) :
    descMu μ₀ μc δ (s + 1) ≤ descMu μ₀ μc δ s ∧
      1 / descMu μ₀ μc δ (s + 1) ≤ 1 / descMu μ₀ μc δ s + δ := by
  obtain ⟨hm, e, -, -⟩ := descMu_bounds hμ₀ hμc hδ0 s
  obtain ⟨hm', e', -, -⟩ := descMu_bounds hμ₀ hμc hδ0 (s + 1)
  have hc : ((s + 1 - 1 : ℕ) : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 := by
    rw [show s + 1 - 1 = (s - 1) + 1 by omega]; push_cast; ring
  rw [hc] at e' hm'
  rw [e, e', one_div_one_div, one_div_one_div]
  constructor
  · exact one_div_le_one_div_of_le hm (min_le_min (by nlinarith) le_rfl)
  · rcases le_total (1 / μc + ((s - 1 : ℕ) : ℝ) * δ) (1 / μ₀) with h | h
    · rw [min_eq_left h]
      have := min_le_left (1 / μc + (((s - 1 : ℕ) : ℝ) + 1) * δ) (1 / μ₀)
      linarith
    · rw [min_eq_right h]
      have := min_le_right (1 / μc + (((s - 1 : ℕ) : ℝ) + 1) * δ) (1 / μ₀)
      linarith

/-- From the stage `K + 1` on, `μ_s = μ₀`. -/
lemma descMu_eq (hμ₀ : 0 < μ₀) (hμc : μ₀ < μc) (hδ0 : 0 < δ) {s : ℕ}
    (hs : descK μ₀ μc δ + 1 ≤ s) : descMu μ₀ μc δ s = μ₀ := by
  obtain ⟨-, e, -, -⟩ := descMu_bounds hμ₀ hμc hδ0 s
  rw [e]
  have hK := Nat.le_ceil ((1 / μ₀ - 1 / μc) / δ)
  have h1 : ((descK μ₀ μc δ : ℕ) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : descK μ₀ μc δ ≤ s - 1)
  have h2 : (1 / μ₀ - 1 / μc) / δ ≤ ((s - 1 : ℕ) : ℝ) := hK.trans h1
  rw [div_le_iff₀ hδ0] at h2
  rw [min_eq_right (by linarith), one_div_one_div]

end Descending

/-- **Theorem `t:initial` (c): lowering `μ` on the coarse levels.** Under the hypotheses of (a),
with `m_{i+1} ≤ ρ m_i`, let `0 < μ₀ < μ°` with `μ°² m_1 ≤ C_R² ≤ μ₀² m_J`, let `i(μ)` be the
coarsest level that resolves `μ` (`resLevel`), and let `0 < δ ≤ ᾱ / (ρ^{1/2} C_R)` (the paper's
increment `θ`; the Lean keeps the name `δ`, since `θ` denotes the averaging weights here). The stages
`(i(μ̂_s), μ̂_s)`, with `1/μ̂_s = min(1/μ° + (s - 1) δ, 1/μ₀)` (`descMu`), followed, once `μ` has
reached `μ₀`, by the levels up to `J` at `μ₀` (`descLev`), are stages of Algorithm `alg:start` that
end at `(J, μ₀)`. If they are resolved, and the runs of Algorithm `alg:start` along them that are
still in the first stage take at most `N₀` Newton steps, then Algorithm `alg:start` stops after at
most `N₀ + (J + 1/(δ μ₀)) (12 + log₂ log(θ_min^{-1/2} / β_c))` Newton steps; for `δ = ᾱ / (ρ^{1/2}
C_R)`, `1/(δ μ₀) = ρ^{1/2} C_R / (ᾱ μ₀)`. -/
theorem multigrid_initial_phase_c (P : ConicProgram X) (hP : P.Standing)
    {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {x₀ : X} (hx₀ : P.Interior x₀)
    {βc β : ℝ} (hβc : 0 < βc) (hβcβ : βc ≤ β) (hβ : β ≤ 1 / 4) (hβc10 : βc ≤ 1 / 10)
    {CI CA CR ρ ᾱ : ℝ} (hCI : 1 ≤ CI) (hCA : 0 < CA) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i, 1 ≤ i → i < J → (Module.finrank ℝ (V (i + 1)) : ℝ) ≤ ρ * Module.finrank ℝ (V i))
    (hCR : 100 * Real.sqrt ρ * CI * CA ≤ CR) (hᾱ : ᾱ ≤ 1 / (160 * CI * Real.sqrt P.ϑbar))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ ᾱ / (Real.sqrt ρ * CR)) {μ₀ μc : ℝ} (hμ₀ : 0 < μ₀)
    (hμc : μ₀ < μc) (h1 : μc ^ 2 * Module.finrank ℝ (V 1) ≤ CR ^ 2)
    (hJ : CR ^ 2 ≤ μ₀ ^ 2 * Module.finrank ℝ (V J))
    (hres : ∀ s, 1 ≤ s → descLev V CR μ₀ μc δ s ≤ J →
      P.Resolved V x₀ CI CA CR (descLev V CR μ₀ μc δ s) (descMu μ₀ μc δ s)) :
    ∃ S, IsStages (descLev V CR μ₀ μc δ) (descMu μ₀ μc δ) S J ∧ descMu μ₀ μc δ S = μ₀ ∧
      ∀ N₀ : ℝ, (∀ m t, P.Alg2SReach V (descLev V CR μ₀ μc δ) (descMu μ₀ μc δ) S βc β x₀ m t →
          t.1 ≤ 1 → (m : ℝ) ≤ N₀) →
        ∀ m t, P.Alg2SReach V (descLev V CR μ₀ μc δ) (descMu μ₀ μc δ) S βc β x₀ m t →
          (m : ℝ) ≤ N₀ + (J + 1 / (δ * μ₀)) *
            (12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc))) := by
  open ConicProgram in
  have hJ1 := hV.1
  have hCR0 : 0 < CR := by
    have : 0 < 100 * Real.sqrt ρ * CI * CA := by
      have : (0 : ℝ) < CI := by linarith
      have := Real.sqrt_pos.2 (show (0 : ℝ) < ρ by linarith)
      positivity
    linarith
  have hᾱ0 : 0 < ᾱ := by
    have := hδ0.trans_le hδ
    rwa [lt_div_iff₀ (mul_pos (Real.sqrt_pos.2 (by linarith)) hCR0), zero_mul] at this
  obtain ⟨K, hKdef⟩ : ∃ K, K = descK μ₀ μc δ := ⟨_, rfl⟩
  have hlev : ∀ s, descLev V CR μ₀ μc δ s = resLevel V CR (descMu μ₀ μc δ s) + (s - 1 - K) :=
    fun s => by rw [hKdef]; rfl
  have hge : ∀ s, μ₀ ≤ descMu μ₀ μc δ s := fun s => (descMu_bounds hμ₀ hμc hδ0 s).2.2.1
  have hle : ∀ s, descMu μ₀ μc δ s ≤ μc := fun s => (descMu_bounds hμ₀ hμc hδ0 s).2.2.2
  have hpos : ∀ s, 0 < descMu μ₀ μc δ s := fun s => hμ₀.trans_le (hge s)
  have heq : ∀ s, K + 1 ≤ s → descMu μ₀ μc δ s = μ₀ := fun s hs =>
    descMu_eq hμ₀ hμc hδ0 (by rw [← hKdef]; exact hs)
  obtain ⟨hr1, hrJ, -, -⟩ := resLevel_spec hJ1 hJ hμ₀.le (le_refl μ₀)
  -- the number of stages
  obtain ⟨S, hSdef⟩ : ∃ S, S = K + 1 + (J - resLevel V CR μ₀) := ⟨_, rfl⟩
  have hlevle : ∀ s, 1 ≤ s → s ≤ S → descLev V CR μ₀ μc δ s ≤ J := by
    intro s hs hsS
    rw [hlev]
    rcases Nat.lt_or_ge (K + 1) s with h | h
    · rw [heq s h.le]; omega
    · have := (resLevel_spec hJ1 hJ hμ₀.le (hge s)).2.1
      omega
  have hstages : IsStages (descLev V CR μ₀ μc δ) (descMu μ₀ μc δ) S J := by
    refine ⟨by omega, ?_, fun s hs hsS => ?_, fun s hs hsS => ?_⟩
    · rw [hlev, heq S (by omega)]; omega
    · exact ⟨(resLevel_spec hJ1 hJ hμ₀.le (hge s)).1.trans (by rw [hlev]; omega),
        hlevle s hs hsS, hpos s⟩
    · obtain ⟨hstep, -⟩ := descMu_step hμ₀ hμc hδ0 hs
      refine ⟨?_, hstep⟩
      rw [hlev, hlev]
      have := resLevel_anti hJ1 hJ hμ₀.le (hge (s + 1)) hstep (CR := CR) (V := V)
      omega
  refine ⟨S, hstages, heq S (by omega), fun N₀ hN₀ => ?_⟩
  have hL := ell_nonneg hP hβc (by linarith)
  have htot := alg2S_total (P := P) (V := V) (lev := descLev V CR μ₀ μc δ)
    (mu := descMu μ₀ μc δ) (S := S) (βc := βc) (β := β) (x₀ := x₀) le_rfl (N₀ := N₀)
    (B := 12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc))) hN₀ (by
      intro m s ms x hr hs
      have hsS := (alg2S_mem hV hstages m _ hr).2.1
      dsimp only at hsS
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      obtain ⟨hstep, ht⟩ := descMu_step hμ₀ hμc hδ0 (show 1 ≤ s' by omega)
      -- the conditions of (a) for the stages `s'` and `s' + 1`
      have hlev' := hlev s'
      have hlev'' := hlev (s' + 1)
      have hdimred : (1 - ᾱ / Real.sqrt (Module.finrank ℝ (V (descLev V CR μ₀ μc δ (s' + 1))))) *
            descMu μ₀ μc δ s' ≤ descMu μ₀ μc δ (s' + 1) ∧
          descMu μ₀ μc δ (s' + 1) ^ 2 * Module.finrank ℝ (V (descLev V CR μ₀ μc δ (s' + 1))) ≤
            ρ * (descMu μ₀ μc δ s' ^ 2 * Module.finrank ℝ (V (descLev V CR μ₀ μc δ s'))) := by
        rcases Nat.lt_or_ge s' (K + 1) with h | h
        · -- `μ` decreases, on the coarsest levels that resolve it
          have hl1 : descLev V CR μ₀ μc δ s' = resLevel V CR (descMu μ₀ μc δ s') := by
            rw [hlev']; omega
          have hl2 : descLev V CR μ₀ μc δ (s' + 1) = resLevel V CR (descMu μ₀ μc δ (s' + 1)) := by
            rw [hlev'']; omega
          rw [hl1, hl2]
          have hm := resLevel_le hJ1 hJ hμ₀.le hρ1 hρ h1 (hge (s' + 1)) (hle (s' + 1))
          have hr := (resLevel_spec hJ1 hJ hμ₀.le (hge s')).2.2.1
          have hpm : 0 < (Module.finrank ℝ (V (resLevel V CR (descMu μ₀ μc δ (s' + 1)))) : ℝ) := by
            have := (resLevel_spec hJ1 hJ hμ₀.le (hge (s' + 1))).2.2.1
            by_contra hc
            push Not at hc
            have h0 : (Module.finrank ℝ (V (resLevel V CR (descMu μ₀ μc δ (s' + 1)))) : ℝ) = 0 :=
              le_antisymm hc (Nat.cast_nonneg _)
            rw [h0, mul_zero] at this
            nlinarith
          refine ⟨short_step_of (hpos (s' + 1)) (hpos s') hpm hCR0 hρ1 hδ0 hδ ht hm, ?_⟩
          have := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ ρ by linarith)
          linarith
        · -- `μ = μ₀`: a change of level
          rw [heq s' h, heq (s' + 1) (by omega)]
          rw [heq s' h] at hlev'
          rw [heq (s' + 1) (by omega)] at hlev''
          have hJ' : descLev V CR μ₀ μc δ s' < J := by
            have := hlevle (s' + 1) (by omega) hsS
            omega
          have hs1 : descLev V CR μ₀ μc δ (s' + 1) = descLev V CR μ₀ μc δ s' + 1 := by omega
          rw [hs1]
          have hd := hρ (descLev V CR μ₀ μc δ s') (by omega) hJ'
          refine ⟨?_, ?_⟩
          · have : 0 ≤ ᾱ / Real.sqrt (Module.finrank ℝ (V (descLev V CR μ₀ μc δ s' + 1))) :=
              div_nonneg hᾱ0.le (Real.sqrt_nonneg _)
            nlinarith
          · have := mul_le_mul_of_nonneg_left hd (sq_nonneg μ₀)
            linarith
      exact multigrid_initial_phase_a P hP hV hstages hx₀ hβc hβcβ hβ hβc10 hCI hCA hρ1 hCR hᾱ
        (s := s') (by omega) (by omega)
        (hres s' (by omega) (hlevle s' (by omega) (by omega)))
        (hres (s' + 1) (by omega) (hlevle (s' + 1) (by omega) hsS)) hdimred.1 hdimred.2 m ms x
        hr)
  intro m t ht
  have h1' := htot m t ht
  have h2 := (alg2S_mem hV hstages m t ht).2.1
  -- `S - 1 ≤ J + 1/(δ μ₀)`
  have hK : (K : ℝ) ≤ 1 / (δ * μ₀) + 1 := by
    have h3 : (K : ℝ) < (1 / μ₀ - 1 / μc) / δ + 1 := by
      rw [hKdef]
      exact Nat.ceil_lt_add_one (div_nonneg (by
        have := one_div_le_one_div_of_le hμ₀ hμc.le
        linarith) hδ0.le)
    have h4 : (1 / μ₀ - 1 / μc) / δ ≤ 1 / (δ * μ₀) := by
      rw [div_le_div_iff₀ hδ0 (mul_pos hδ0 hμ₀)]
      have : 0 < 1 / μc := by have := hμ₀.trans hμc; positivity
      have e : 1 / μ₀ * (δ * μ₀) = δ := by field_simp
      have := mul_pos this (mul_pos hδ0 hμ₀)
      linarith
    linarith
  have h3 : ((t.1 - 1 : ℕ) : ℝ) ≤ J + 1 / (δ * μ₀) := by
    have h4 : t.1 - 1 ≤ K + (J - 1) := by omega
    have h5 : ((t.1 - 1 : ℕ) : ℝ) ≤ (K : ℝ) + ((J - 1 : ℕ) : ℝ) := by exact_mod_cast h4
    have h6 : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
      rw [Nat.cast_sub hJ1]; push_cast; ring
    linarith
  have := mul_le_mul_of_nonneg_right h3
    (by linarith : (0 : ℝ) ≤ 12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc)))
  linarith

end ConicProgram

end IPM
