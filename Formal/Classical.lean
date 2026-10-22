module

public import Formal.PerNodeLemmas

/-!
# The classical bounds (Section `s:classical`)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-! ### Helpers -/

section ClassicalHelpers

variable {P : ConicProgram X}

/-- `j a < log(C/ε)` when `ε < C (1 - a)^j`. -/
lemma count_log {ε C a : ℝ} (j : ℕ) (hε : 0 < ε) (hC : 0 < C) (ha : 0 < a) (ha1 : a < 1)
    (h : ε < C * (1 - a) ^ j) : (j : ℝ) * a < Real.log (C / ε) := by
  have h1a : 0 < 1 - a := by linarith
  have hpow : 0 < (1 - a) ^ j := pow_pos h1a j
  have hlog := Real.log_lt_log hε h
  rw [Real.log_mul hC.ne' hpow.ne', Real.log_pow] at hlog
  have hla : Real.log (1 - a) ≤ -a := by
    have := Real.log_le_sub_one_of_pos h1a
    linarith
  rw [Real.log_div hC.ne' hε.ne']
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_le_mul_of_nonneg_left hla hj]

/-- The normalized `N_2(β; μ)` lies in `N_∞(β; μ)`; in the paper's units,
`N_2(θ_min^{1/2} β; μ) ⊆ N_∞(β; μ)`. -/
lemma inNbhd_of_inNbhd2 (hP : P.Standing) {β μ : ℝ} {x : X} {l : P.Y}
    (h : P.InNbhd2n β μ x l) : P.InNbhd β μ x l :=
  ⟨h.1, fun k => (prox_le_proxTwo hP x l μ k).trans h.2⟩

lemma Standing.ϑhat_ge_one (hP : P.Standing) : 1 ≤ P.ϑhat := by
  unfold ϑhat
  rw [one_le_div hP.θmin_pos]
  exact hP.θmin_le_one.trans hP.ϑbar_ge_one

lemma rbar_one_25 : rbar (1 / 25) = 2 / 7 := by
  unfold rbar
  rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- `zᵀM(u)z = θ_min ‖Gz‖²_{u,2}`. -/
lemma mForm_self (hP : P.Standing) {x : X} (hx : P.Interior x) (d : X) :
    P.mForm (P.u x) d d = P.θmin * P.norm2n (P.u x) (P.Gv d) ^ 2 := by
  rw [norm2_sq hP, Finset.mul_sum]
  simp only [mForm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [localNorm_sq (hP.barrier k) (hx k)]
  have := hP.θmin_pos
  field_simp
  rfl

/-- The decrement of a Newton step is `‖Gd‖_{u,2}`. -/
lemma decrement_eq_norm2 (hP : P.Standing) {μ : ℝ} {x d : X} (hx : P.Interior x)
    (hd : P.IsNewtonStep μ x d) : P.decrementn μ x d = P.norm2n (P.u x) (P.Gv d) := by
  have hneq := (isNewtonStep_iff hP hx).1 hd d
  have hm := mForm_self hP hx d
  unfold decrementn
  rw [show -P.gradPhi μ x d = P.mForm (P.u x) d d by linarith, hm,
    mul_div_cancel_left₀ _ hP.θmin_pos.ne',
    Real.sqrt_sq (show 0 ≤ P.norm2n (P.u x) (P.Gv d) from Real.sqrt_nonneg _)]

/-- The residual of the Newton pair at its own point: `ψ = -H(u) G d`. -/
lemma resid_newtonDual_self (hP : P.Standing) {μ : ℝ} (hμ : μ ≠ 0) (x d : X) (k : Fin P.n) :
    P.resid x (P.newtonDual μ x d) μ k = -(hessOp (P.F k) (P.u x k) (P.G k d)) := by
  have hθ : P.θ k ≠ 0 := (hP.θ_pos k).ne'
  simp only [resid, newtonDual, smul_smul, smul_add]
  rw [show (P.θ k * μ)⁻¹ * -(μ * P.θ k) = -1 by field_simp]
  simp only [neg_smul, one_smul]
  abel

lemma prox_newtonDual_self (hP : P.Standing) {μ : ℝ} (hμ : μ ≠ 0) {x : X} (hx : P.Interior x)
    (d : X) (k : Fin P.n) :
    P.prox x (P.newtonDual μ x d) μ k = localNorm (P.F k) (P.u x k) (P.G k d) := by
  unfold prox dualLocalNorm
  have hW : IsPosDef (hessOp (P.F k) (P.u x k)) := hP.posDef_u hx k
  rw [resid_newtonDual_self hP hμ, wDualNorm_neg hW]
  exact wDualNorm_apply hW (P.G k d)

lemma proxTwo_newtonDual_self (hP : P.Standing) {μ : ℝ} (hμ : μ ≠ 0) {x : X}
    (hx : P.Interior x) (d : X) :
    P.proxTwon x (P.newtonDual μ x d) μ = P.norm2n (P.u x) (P.Gv d) := by
  unfold proxTwon dualNorm2n norm2n
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := prox_newtonDual_self hP hμ hx d k
  unfold prox at this
  rw [this]
  rfl

/-- Change of the point in the weighted `ℓ²` norm: `‖z‖_{y',2} ≤ ‖z‖_{y,2} / (1 - R)` for
`R = ‖y' - y‖_{y,2} < 1`. -/
lemma norm2_change (hP : P.Standing) {y y' : P.Y} (hy : ∀ k, y k ∈ interior (P.K k))
    (hR : P.norm2n y (y' - y) < 1) (z : P.Y) :
    P.norm2n y' z ≤ P.norm2n y z / (1 - P.norm2n y (y' - y)) := by
  obtain ⟨R, hRdef⟩ : ∃ R, R = P.norm2n y (y' - y) := ⟨_, rfl⟩
  rw [← hRdef] at hR ⊢
  have hR0 : 0 ≤ R := hRdef ▸ Real.sqrt_nonneg _
  have h1R : 0 < 1 - R := by linarith
  have hnode : ∀ k, localNorm (P.F k) (y' k) (z k) ≤ localNorm (P.F k) (y k) (z k) / (1 - R) := by
    intro k
    have hrk : localNorm (P.F k) (y k) (y' k - y k) ≤ R := by
      rw [hRdef]; exact localNorm_le_norm2 hP y (y' - y) k
    have hr0 : 0 ≤ localNorm (P.F k) (y k) (y' k - y k) := wNorm_nonneg _ _
    obtain ⟨-, -, hD, -⟩ := barrier_dikin (hP.cone k) (hP.barrier k) (hy k) (by linarith)
    have := (hD (z k)).2
    rw [show y k + (y' k - y k) = y' k by abel] at this
    exact this.trans (div_le_div_of_nonneg_left (wNorm_nonneg _ _) h1R (by linarith))
  have hw : ∀ k, 0 ≤ P.θ k / P.θmin := fun k => div_nonneg (hP.θ_pos k).le hP.θmin_pos.le
  unfold norm2n
  rw [le_div_iff₀ h1R, ← Real.sqrt_sq h1R.le, ← Real.sqrt_mul (Finset.sum_nonneg fun k _ =>
    mul_nonneg (hw k) (sq_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h2 : localNorm (P.F k) (y' k) (z k) ^ 2 * (1 - R) ^ 2 ≤
      localNorm (P.F k) (y k) (z k) ^ 2 := by
    have := hnode k
    rw [le_div_iff₀ h1R] at this
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (wNorm_nonneg _ _) h1R.le) this 2
  calc P.θ k / P.θmin * localNorm (P.F k) (y' k) (z k) ^ 2 * (1 - R) ^ 2
      = P.θ k / P.θmin * (localNorm (P.F k) (y' k) (z k) ^ 2 * (1 - R) ^ 2) := by ring
    _ ≤ P.θ k / P.θmin * localNorm (P.F k) (y k) (z k) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (hw k)

/-- The distance from a point to the central point in the norm at the point (Nesterov's
estimate): `‖u - u(μ)‖_{u,2} ≤ δ/(1 - δ)` for the decrement `δ < 1` of the Newton step. -/
lemma central_distance (hP : P.Standing) {μ : ℝ} {x d xc : X} (hx : P.Interior x)
    (hd : P.IsNewtonStep μ x d) (hxc : P.IsCentral μ xc) (hδ : P.decrementn μ x d < 1) :
    P.norm2n (P.u x) (P.u xc - P.u x) ≤ P.decrementn μ x d / (1 - P.decrementn μ x d) := by
  have hθ := hP.θmin_pos
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ x d := ⟨_, rfl⟩
  rw [← hδdef] at hδ ⊢
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  have hδn : δ = P.norm2n (P.u x) (P.Gv d) := hδdef.trans (decrement_eq_norm2 hP hx hd)
  have hGv : P.u xc - P.u x = P.Gv (xc - x) := by
    ext k : 1
    rw [Pi.sub_apply, u_sub_u]
    rfl
  rw [hGv]
  obtain ⟨R, hRdef⟩ : ∃ R, R = P.norm2n (P.u x) (P.Gv (xc - x)) := ⟨_, rfl⟩
  rw [← hRdef]
  have hR0 : 0 ≤ R := hRdef ▸ Real.sqrt_nonneg _
  have hw : ∀ k, 0 ≤ P.θ k := fun k => (hP.θ_pos k).le
  -- `M d h = -∇φ(x)ᵀh = (∇φ(xc) - ∇φ(x))ᵀh`
  have hneq := (isNewtonStep_iff hP hx).1 hd (xc - x)
  have hcen := hxc.gradPhi_eq_zero hP (xc - x)
  have hdiff : P.mForm (P.u x) d (xc - x) = ∑ k, P.θ k *
      inner ℝ (gradient (P.F k) (P.u xc k) - gradient (P.F k) (P.u x k)) (P.G k (xc - x)) := by
    rw [hneq]
    unfold gradPhi at hcen ⊢
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib]
    linarith
  -- the lower bound by monotonicity of the gradients
  have hlow : P.θmin * (R ^ 2 / (1 + R)) ≤ P.mForm (P.u x) d (xc - x) := by
    rw [hdiff]
    have hnode : ∀ k, P.θ k * (localNorm (P.F k) (P.u x k) (P.G k (xc - x)) ^ 2 / (1 + R)) ≤
        P.θ k * inner ℝ (gradient (P.F k) (P.u xc k) - gradient (P.F k) (P.u x k))
          (P.G k (xc - x)) := by
      intro k
      have hrk : localNorm (P.F k) (P.u x k) (P.G k (xc - x)) ≤ R := by
        rw [hRdef]; exact localNorm_le_norm2 hP (P.u x) (P.Gv (xc - x)) k
      have hr0 : 0 ≤ localNorm (P.F k) (P.u x k) (P.G k (xc - x)) := wNorm_nonneg _ _
      have hm := barrier_grad_monotone (hP.cone k) (hP.barrier k) (hx k)
        (v := P.G k (xc - x)) (by rw [← u_sub_u, add_sub_cancel]; exact hxc.1 k)
      rw [← u_sub_u, add_sub_cancel] at hm
      rw [u_sub_u] at hm
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hm) (hw k)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hnode k
    have hB : ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k (xc - x)) ^ 2 =
        P.θmin * R ^ 2 := by
      rw [hRdef, norm2_sq hP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
      rfl
    have e : ∑ k, P.θ k * (localNorm (P.F k) (P.u x k) (P.G k (xc - x)) ^ 2 / (1 + R)) =
        P.θmin * (R ^ 2 / (1 + R)) := by
      rw [← mul_div_assoc, ← hB, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    linarith
  -- the upper bound by Cauchy–Schwarz
  have hup : P.mForm (P.u x) d (xc - x) ≤ P.θmin * (δ * R) := by
    have h1 : P.mForm (P.u x) d (xc - x) ≤ ∑ k, P.θ k *
        localNorm (P.F k) (P.u x k) (P.G k d) * localNorm (P.F k) (P.u x k) (P.G k (xc - x)) := by
      unfold mForm
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (inner_le_wNorm (hP.posDef_u hx k) _ _) (hw k)
    have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ P.θ
      (fun k => localNorm (P.F k) (P.u x k) (P.G k d))
      (fun k => localNorm (P.F k) (P.u x k) (P.G k (xc - x))) hw
    have hA : ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k d) ^ 2 = P.θmin * δ ^ 2 := by
      rw [hδn, norm2_sq hP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
      rfl
    have hB : ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k (xc - x)) ^ 2 =
        P.θmin * R ^ 2 := by
      rw [hRdef, norm2_sq hP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
      rfl
    rw [hA, hB, Real.sqrt_mul hθ.le, Real.sqrt_mul hθ.le, Real.sqrt_sq hδ0,
      Real.sqrt_sq hR0] at hcs
    have hs : Real.sqrt P.θmin * δ * (Real.sqrt P.θmin * R) = P.θmin * (δ * R) := by
      calc Real.sqrt P.θmin * δ * (Real.sqrt P.θmin * R)
          = (Real.sqrt P.θmin * Real.sqrt P.θmin) * (δ * R) := by ring
        _ = P.θmin * (δ * R) := by rw [Real.mul_self_sqrt hθ.le]
    linarith
  have key : R ^ 2 / (1 + R) ≤ δ * R := le_of_mul_le_mul_left (hlow.trans hup) hθ
  rw [div_le_iff₀ (by positivity)] at key
  rw [le_div_iff₀ (by linarith)]
  rcases hR0.lt_or_eq with hpos | hzero
  · have : R ≤ δ * (1 + R) := by nlinarith
    linarith
  · rw [← hzero]; linarith

end ClassicalHelpers

/-- Theorem `t:classical` in the normalized units of `F_θ / θ_min`. -/
theorem classical_bound_n (P : ConicProgram X) (hP : P.Standing) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hε : 0 < ε) (hεμ : ε ≤ (1 + 1 / 25) * P.ϑbar * μ₀) {s₀ : P.State} (hs₀μ : s₀.μ = μ₀)
    (hs₀ : P.InNbhd2n (1 / 25) μ₀ s₀.x s₀.l) :
    (∀ j s, P.Reach (1 / 25) ε {1 / (25 * Real.sqrt P.ϑhat)} s₀ j s →
      (ε < P.gap s.x s.l → ∃ s', P.Step (1 / 25) {1 / (25 * Real.sqrt P.ϑhat)} s s') ∧
      s.μ = (1 - 1 / (25 * Real.sqrt P.ϑhat)) ^ j * μ₀ ∧ P.InNbhd2n (1 / 25) s.μ s.x s.l ∧
      (∀ x', P.Feasible x' → P.c s.x - P.c x' ≤ P.c s.x + P.dualVal s.l) ∧
      P.c s.x + P.dualVal s.l = P.gap s.x s.l ∧
      P.gap s.x s.l ≤ (1 + 1 / 25) * P.ϑbar * μ₀ * (1 - 1 / (25 * Real.sqrt P.ϑhat)) ^ j ∧
      (j : ℝ) ≤ 25 * Real.sqrt P.ϑhat * Real.log ((1 + 1 / 25) * P.ϑbar * μ₀ / ε) + 1) ∧
    ∃ j s, P.Reach (1 / 25) ε {1 / (25 * Real.sqrt P.ϑhat)} s₀ j s ∧ P.gap s.x s.l ≤ ε := by
  have hs1 : 1 ≤ Real.sqrt P.ϑhat := Real.one_le_sqrt.2 hP.ϑhat_ge_one
  obtain ⟨α, hα⟩ : ∃ α, α = 1 / (25 * Real.sqrt P.ϑhat) := ⟨_, rfl⟩
  rw [← hα]
  have hα0 : 0 < α := by rw [hα]; positivity
  have hα25 : α ≤ 1 / 25 := by
    rw [hα]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hα1 : α < 1 := by linarith
  have hαs : α * Real.sqrt P.ϑhat = 1 / 25 := by
    rw [hα]; field_simp
  have hϑbar := hP.ϑbar_pos
  -- one step from `N_2(1/25; μ)`
  have hstep : ∀ s : P.State, 0 < s.μ → P.InNbhd2n (1 / 25) s.μ s.x s.l →
      ∀ d, P.IsNewtonStep ((1 - α) * s.μ) s.x d →
        P.InNbhd2n (1 / 25) ((1 - α) * s.μ) (s.x + d) (P.newtonDual ((1 - α) * s.μ) s.x d) ∧
        P.Passes (1 / 25) s.μ α s.x d := by
    intro s hμ hN d hd
    have hμ' : 0 < (1 - α) * s.μ := mul_pos (by linarith) hμ
    obtain ⟨-, h2, h3⟩ := one_newton_step_n P hP hN.1 hμ' hd
    have hred := (reducing_target_n P hP hN.1 hμ hα0.le hα1).2
    have hr : P.norm2n (P.u s.x) (P.Gv d) ≤ 1 / 12 := by
      calc P.norm2n (P.u s.x) (P.Gv d) ≤ P.proxTwon s.x s.l ((1 - α) * s.μ) := h3
        _ ≤ (P.proxTwon s.x s.l s.μ + α * Real.sqrt P.ϑhat) / (1 - α) := hred
        _ ≤ (1 / 25 + 1 / 25) / (1 - 1 / 25) := by
            rw [hαs]
            exact div_le_div₀ (by norm_num) (by linarith [hN.2]) (by norm_num) (by linarith)
        _ = 1 / 12 := by norm_num
    have hr0 : 0 ≤ P.norm2n (P.u s.x) (P.Gv d) := Real.sqrt_nonneg _
    obtain ⟨hsf, hπ2⟩ := h2 (by linarith)
    have hπ2' : P.proxTwon (s.x + d) (P.newtonDual ((1 - α) * s.μ) s.x d) ((1 - α) * s.μ) ≤
        1 / 25 := by
      refine hπ2.trans ((sq_div_one_sub_sq_mono hr0 hr (by norm_num)).trans ?_)
      norm_num
    refine ⟨⟨hsf, hπ2'⟩, hd, fun k => ⟨?_, (prox_le_proxTwo hP _ _ _ k).trans hπ2'⟩⟩
    rw [rbar_one_25]
    exact (localNorm_le_norm2 hP (P.u s.x) (P.Gv d) k).trans (hr.trans (by norm_num))
  have hL : 0 ≤ Real.log ((1 + 1 / 25) * P.ϑbar * μ₀ / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  -- the invariant
  have inv : ∀ j s, P.Reach (1 / 25) ε {α} s₀ j s → s.μ = (1 - α) ^ j * μ₀ ∧
      P.InNbhd2n (1 / 25) s.μ s.x s.l ∧
      (j : ℝ) ≤ 25 * Real.sqrt P.ϑhat * Real.log ((1 + 1 / 25) * P.ϑbar * μ₀ / ε) + 1 := by
    intro j s hs
    induction hs with
    | start =>
      refine ⟨by rw [hs₀μ, pow_zero, one_mul], by rw [hs₀μ]; exact hs₀, ?_⟩
      simp only [Nat.cast_zero]
      positivity
    | @step j s s' _ hgap hst ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hμpos : 0 < s.μ := by rw [h1]; exact mul_pos (pow_pos (by linarith) j) hμ₀
      obtain ⟨α', hα'A, d, hpass, -, rfl⟩ := hst
      have hα' : α' = α := hα'A
      rw [hα'] at hpass ⊢
      obtain ⟨hN', -⟩ := hstep s hμpos h2 d hpass.1
      refine ⟨by rw [h1]; ring, hN', ?_⟩
      have hgapb := (duality_gap P hP (by norm_num) (by norm_num) hμpos
        (inNbhd_of_inNbhd2 hP h2)).2.1
      have hc := count_log (C := (1 + 1 / 25) * P.ϑbar * μ₀) j hε (by positivity) hα0 hα1
        (hgap.trans_le (hgapb.trans_eq (by rw [h1]; ring)))
      have hj : (j : ℝ) < 25 * Real.sqrt P.ϑhat *
          Real.log ((1 + 1 / 25) * P.ϑbar * μ₀ / ε) := by
        calc (j : ℝ) = (j * α) * (25 * Real.sqrt P.ϑhat) := by rw [hα]; field_simp
          _ < Real.log ((1 + 1 / 25) * P.ϑbar * μ₀ / ε) * (25 * Real.sqrt P.ϑhat) :=
              mul_lt_mul_of_pos_right hc (by positivity)
          _ = _ := by ring
      push_cast
      linarith
  have main : ∀ j s, P.Reach (1 / 25) ε {α} s₀ j s →
      (ε < P.gap s.x s.l → ∃ s', P.Step (1 / 25) {α} s s') ∧
      s.μ = (1 - α) ^ j * μ₀ ∧ P.InNbhd2n (1 / 25) s.μ s.x s.l ∧
      (∀ x', P.Feasible x' → P.c s.x - P.c x' ≤ P.c s.x + P.dualVal s.l) ∧
      P.c s.x + P.dualVal s.l = P.gap s.x s.l ∧
      P.gap s.x s.l ≤ (1 + 1 / 25) * P.ϑbar * μ₀ * (1 - α) ^ j ∧
      (j : ℝ) ≤ 25 * Real.sqrt P.ϑhat * Real.log ((1 + 1 / 25) * P.ϑbar * μ₀ / ε) + 1 := by
    intro j s hs
    obtain ⟨h1, h2, h3⟩ := inv j s hs
    have hμpos : 0 < s.μ := by rw [h1]; exact mul_pos (pow_pos (by linarith) j) hμ₀
    obtain ⟨-, hup, hfeas, heq⟩ :=
      duality_gap P hP (by norm_num) (by norm_num) hμpos (inNbhd_of_inNbhd2 hP h2)
    refine ⟨fun _ => ?_, h1, h2, hfeas, heq, ?_, h3⟩
    · obtain ⟨d, hd⟩ := exists_newtonStep hP ((1 - α) * s.μ) h2.1.1
      exact ⟨_, α, rfl, d, (hstep s hμpos h2 d hd).2, fun α' hα' _ _ => le_of_eq hα', rfl⟩
    · calc P.gap s.x s.l ≤ (1 + 1 / 25) * P.ϑbar * s.μ := hup
        _ = (1 + 1 / 25) * P.ϑbar * μ₀ * (1 - α) ^ j := by rw [h1]; ring
  refine ⟨main, ?_⟩
  -- the algorithm never fails and its runs are bounded, so some run reaches a gap of at most `ε`
  by_contra hno
  have hno' : ∀ j s, P.Reach (1 / 25) ε {α} s₀ j s → ε < P.gap s.x s.l := fun j s hs =>
    lt_of_not_ge fun h => hno ⟨j, s, hs, h⟩
  have hall : ∀ n : ℕ, ∃ s, P.Reach (1 / 25) ε {α} s₀ n s := by
    intro n
    induction n with
    | zero => exact ⟨s₀, Reach.start⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨s', hs'⟩ := (main n s hs).1 (hno' n s hs)
      exact ⟨s', Reach.step hs (hno' n s hs) hs'⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = 25 * Real.sqrt P.ϑhat * Real.log ((1 + 1 / 25) * P.ϑbar * μ₀ / ε) + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hall (⌈B⌉₊ + 1)
  have h1 := (main _ s hs).2.2.2.2.2.2
  rw [← hB] at h1
  have h2 := Nat.le_ceil B
  push_cast at h1
  linarith

/-- Proposition `p:start` in the normalized units of `F_θ / θ_min`. -/
theorem starting_pair_n (P : ConicProgram X) (hP : P.Standing) {x₀ d : X} {μ₀ : ℝ}
    (hx₀ : P.Interior x₀) (hμ₀ : 0 < μ₀) (hd : P.IsNewtonStep μ₀ x₀ d) :
    P.DualEq (P.newtonDual μ₀ x₀ d) ∧
      P.proxTwon x₀ (P.newtonDual μ₀ x₀ d) μ₀ = P.decrementn μ₀ x₀ d ∧
      (P.decrementn μ₀ x₀ d < 1 →
        P.StrictlyFeasible x₀ (P.newtonDual μ₀ x₀ d) ∧
          P.InNbhd2n (P.decrementn μ₀ x₀ d) μ₀ x₀ (P.newtonDual μ₀ x₀ d)) ∧
      (P.decrementn μ₀ x₀ d < 1 / 2 → ∀ xc, P.IsCentral μ₀ xc →
        P.norm2n (P.u xc) (P.u x₀ - P.u xc) ≤
          P.decrementn μ₀ x₀ d / (1 - 2 * P.decrementn μ₀ x₀ d)) := by
  have hdual := newtonDual_dualEq hP hμ₀.ne' hx₀ hd
  have hPi : P.proxTwon x₀ (P.newtonDual μ₀ x₀ d) μ₀ = P.decrementn μ₀ x₀ d := by
    rw [proxTwo_newtonDual_self hP hμ₀.ne' hx₀, decrement_eq_norm2 hP hx₀ hd]
  have hsf : P.decrementn μ₀ x₀ d < 1 → P.StrictlyFeasible x₀ (P.newtonDual μ₀ x₀ d) := by
    intro hδ
    refine ⟨hx₀, fun k => ?_, hdual⟩
    have hθμ : 0 < P.θ k * μ₀ := mul_pos (hP.θ_pos k) hμ₀
    have hπk : P.prox x₀ (P.newtonDual μ₀ x₀ d) μ₀ k < 1 :=
      lt_of_le_of_lt ((prox_le_proxTwo hP _ _ _ k).trans hPi.le) hδ
    have hc := (barrier_dual_interior (hP.cone k) (hP.barrier k) (hx₀ k)).2
      ((P.θ k * μ₀)⁻¹ • P.newtonDual μ₀ x₀ d k) hπk
    have := smul_mem_interior_dualCone hc hθμ
    rwa [smul_smul, mul_inv_cancel₀ hθμ.ne', one_smul] at this
  refine ⟨hdual, hPi, fun hδ => ⟨hsf hδ, hsf hδ, hPi.le⟩, fun hδ xc hxc => ?_⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ₀ x₀ d := ⟨_, rfl⟩
  rw [← hδdef] at hδ ⊢
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  have hdist := central_distance hP hx₀ hd hxc (by rw [← hδdef]; linarith)
  rw [← hδdef] at hdist
  obtain ⟨R, hRdef⟩ : ∃ R, R = P.norm2n (P.u x₀) (P.u xc - P.u x₀) := ⟨_, rfl⟩
  rw [← hRdef] at hdist
  have hR0 : 0 ≤ R := hRdef ▸ Real.sqrt_nonneg _
  have h1δ : 0 < 1 - δ := by linarith
  have hR1 : R ≤ δ / (1 - δ) := hdist
  have hRlt : R < 1 := hR1.trans_lt (by rw [div_lt_one h1δ]; linarith)
  have hchg := norm2_change hP (y := P.u x₀) (y' := P.u xc) hx₀ (by rw [← hRdef]; exact hRlt)
    (P.u x₀ - P.u xc)
  rw [← hRdef] at hchg
  have hneg : P.norm2n (P.u x₀) (P.u x₀ - P.u xc) = R := by
    rw [hRdef]
    unfold norm2n
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.sub_apply, Pi.sub_apply, ← neg_sub, show localNorm (P.F k) (P.u x₀ k)
      (-(P.u xc k - P.u x₀ k)) = localNorm (P.F k) (P.u x₀ k) (P.u xc k - P.u x₀ k) from
      wNorm_neg _ _]
  rw [hneg] at hchg
  refine hchg.trans ?_
  have h12 : 0 < 1 - 2 * δ := by linarith
  rw [div_le_div_iff₀ (by linarith) h12]
  have : R * (1 - δ) ≤ δ := by rwa [le_div_iff₀ h1δ] at hR1
  nlinarith

/-! ### Newton steps on a level -/

section Levels

variable {P : ConicProgram X}

/-- A quadratic `t a + t² b` that is nonnegative for every `t` has `a = 0`. -/
lemma quad_nonneg_zero {a b : ℝ} (hb : 0 ≤ b) (h : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * b) : a = 0 := by
  have := h (-a / (2 * (b + 1)))
  have hb1 : 0 < b + 1 := by linarith
  have e : -a / (2 * (b + 1)) * a + (-a / (2 * (b + 1))) ^ 2 * b =
      -a ^ 2 * (b + 2) / (4 * (b + 1) ^ 2) := by
    field_simp; ring
  rw [e, le_div_iff₀ (by positivity), zero_mul] at this
  have : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
  exact pow_eq_zero_iff two_ne_zero |>.1 this

/-- The normal equations of the Newton step on the level `V`. -/
lemma isNewtonStepOn_iff (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X}
    (hx : P.Interior x) :
    P.IsNewtonStepOn V μ x d ↔ d ∈ V ∧ ∀ w ∈ V, P.mForm (P.u x) d w = -P.gradPhi μ x w := by
  have hW := hP.posDef_u hx
  have hsymm := wBilin_symm (P := P) hW
  constructor
  · rintro ⟨hdV, hmin⟩
    refine ⟨hdV, fun w hw => ?_⟩
    have key : ∀ t : ℝ, 0 ≤ t * (P.wBilin (P.H (P.u x)) d w - P.negGradPhi μ x w) +
        t ^ 2 * (P.wBilin (P.H (P.u x)) w w / 2) := by
      intro t
      have := hmin (d + t • w) (V.add_mem hdV (V.smul_mem t hw))
      rw [newtonModel_eq, newtonModel_eq] at this
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        at this
      rw [hsymm w d] at this
      nlinarith
    have := quad_nonneg_zero (by have := wBilin_nonneg hP.θ_pos hW w; linarith) key
    rw [mForm_eq_wBilin, ← negGradPhi_apply]
    linarith
  · rintro ⟨hdV, hneq⟩
    refine ⟨hdV, fun d' hd' => ?_⟩
    rw [newtonModel_eq, newtonModel_eq]
    have h1 : P.wBilin (P.H (P.u x)) d d' = P.negGradPhi μ x d' := by
      have := hneq d' hd'
      rw [mForm_eq_wBilin] at this
      rw [this, negGradPhi_apply]
    have h1' : P.wBilin (P.H (P.u x)) d d = P.negGradPhi μ x d := by
      have := hneq d hdV
      rw [mForm_eq_wBilin] at this
      rw [this, negGradPhi_apply]
    have h2 := wBilin_nonneg hP.θ_pos hW (d' - d)
    have e : P.wBilin (P.H (P.u x)) (d' - d) (d' - d) = P.wBilin (P.H (P.u x)) d' d' -
        2 * P.wBilin (P.H (P.u x)) d d' + P.wBilin (P.H (P.u x)) d d := by
      simp only [map_sub, LinearMap.sub_apply]
      rw [hsymm d' d]
      ring
    linarith

/-- The Newton step on a level exists. -/
lemma exists_newtonStepOn (hP : P.Standing) (V : Submodule ℝ X) (μ : ℝ) {x : X}
    (hx : P.Interior x) : ∃ d, P.IsNewtonStepOn V μ x d := by
  have hW := hP.posDef_u hx
  obtain ⟨z, hz, -⟩ := exists_unique_rep ((P.wBilin (P.H (P.u x))).compl₁₂ V.subtype V.subtype)
    (fun z hz => wBilin_pos hP.θ_pos hP.injective hW (by
      intro h; apply hz; exact Subtype.ext h)) ((P.negGradPhi μ x).comp V.subtype)
  refine ⟨z, (isNewtonStepOn_iff hP hx).2 ⟨z.2, fun w hw => ?_⟩⟩
  have := hz ⟨w, hw⟩
  simp only [LinearMap.compl₁₂_apply, Submodule.subtype_apply, LinearMap.coe_comp,
    Function.comp_apply] at this
  rw [mForm_eq_wBilin, this, negGradPhi_apply]

/-- The decrement of the Newton step on a level is `‖Gd‖_{u,2}`. -/
lemma decrement_eq_norm2_on (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X}
    (hx : P.Interior x) (hd : P.IsNewtonStepOn V μ x d) :
    P.decrementn μ x d = P.norm2n (P.u x) (P.Gv d) := by
  obtain ⟨hdV, hneq⟩ := (isNewtonStepOn_iff hP hx).1 hd
  have h1 := hneq d hdV
  have hm := mForm_self hP hx d
  unfold decrementn
  rw [show -P.gradPhi μ x d = P.mForm (P.u x) d d by linarith, hm,
    mul_div_cancel_left₀ _ hP.θmin_pos.ne',
    Real.sqrt_sq (show 0 ≤ P.norm2n (P.u x) (P.Gv d) from Real.sqrt_nonneg _)]

/-- On the level `⊤` the Newton step is the Newton step. -/
lemma isNewtonStepOn_top_iff {μ : ℝ} {x d : X} :
    P.IsNewtonStepOn ⊤ μ x d ↔ P.IsNewtonStep μ x d :=
  ⟨fun h d' => h.2 d' Submodule.mem_top, fun h => ⟨Submodule.mem_top, fun d' _ => h d'⟩⟩

/-- **Descent along a Newton step on a level.**  With `δ` the decrement and `s = γδ < 1`, the
point `x + γd` is strictly feasible and `φ(x + γd) ≤ φ(x) - γδ² + s²/2 + s³/(3(1 - s))`. -/
lemma descent (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X} (hx : P.Interior x)
    (hd : P.IsNewtonStepOn V μ x d) {γ : ℝ} (hγ : 0 ≤ γ) (hs : γ * P.decrementn μ x d < 1) :
    P.Interior (x + γ • d) ∧
    P.φn μ (x + γ • d) ≤ P.φn μ x - γ * P.decrementn μ x d ^ 2 +
      ((γ * P.decrementn μ x d) ^ 2 / 2 +
        (γ * P.decrementn μ x d) ^ 3 / (3 * (1 - γ * P.decrementn μ x d))) := by
  have hθ := hP.θmin_pos
  have hδn := decrement_eq_norm2_on hP hx hd
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ x d := ⟨_, rfl⟩
  rw [← hδdef] at hs ⊢
  rw [← hδdef] at hδn
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  obtain ⟨sv, hsv⟩ : ∃ sv, sv = γ * δ := ⟨_, rfl⟩
  rw [← hsv] at hs ⊢
  have hs0 : 0 ≤ sv := hsv ▸ mul_nonneg hγ hδ0
  have h1s : 0 < 1 - sv := by linarith
  have hrk : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ δ := fun k => by
    rw [hδn]; exact localNorm_le_norm2 hP (P.u x) (P.Gv d) k
  have hγr : ∀ k, localNorm (P.F k) (P.u x k) (γ • P.G k d) =
      γ * localNorm (P.F k) (P.u x k) (P.G k d) := fun k => by
    rw [localNorm_smul, abs_of_nonneg hγ]
  have hγrs : ∀ k, γ * localNorm (P.F k) (P.u x k) (P.G k d) ≤ sv := fun k => by
    rw [hsv]; exact mul_le_mul_of_nonneg_left (hrk k) hγ
  have hlt : ∀ k, localNorm (P.F k) (P.u x k) (γ • P.G k d) < 1 := fun k => by
    rw [hγr]; linarith [hγrs k]
  have hu : ∀ k, P.u (x + γ • d) k = P.u x k + γ • P.G k d := fun k => u_add_smul x d γ k
  refine ⟨fun k => by rw [hu]; exact (barrier_dikin (hP.cone k) (hP.barrier k) (hx k) (hlt k)).1,
    ?_⟩
  -- the nodal upper bounds
  have hnode : ∀ k, P.F k (P.u x k + γ • P.G k d) ≤ P.F k (P.u x k) +
      γ * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k d) +
      (γ * localNorm (P.F k) (P.u x k) (P.G k d)) ^ 2 * (1 / 2 + sv / (3 * (1 - sv))) := by
    intro k
    have h1 := (barrier_value_bounds (hP.cone k) (hP.barrier k) (hx k)).1 (hlt k)
    rw [hγr, real_inner_smul_right] at h1
    set t := γ * localNorm (P.F k) (P.u x k) (P.G k d) with ht
    have ht0 : 0 ≤ t := mul_nonneg hγ (wNorm_nonneg _ _)
    have hts : t ≤ sv := hγrs k
    have h2 := varpiStar_le ht0 (by linarith)
    have h3 : t ^ 3 / (3 * (1 - t)) ≤ t ^ 2 * (sv / (3 * (1 - sv))) := by
      have h1t : 0 < 1 - t := by linarith
      rw [div_le_iff₀ (by positivity)]
      have : t * (3 * (1 - sv)) ≤ sv * (3 * (1 - t)) := by nlinarith
      have e : t ^ 2 * (sv / (3 * (1 - sv))) * (3 * (1 - t)) =
          t ^ 2 * (sv * (3 * (1 - t))) / (3 * (1 - sv)) := by ring
      rw [e, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left this (sq_nonneg t)
      nlinarith
    nlinarith
  -- summing over the nodes
  have hsum : ∑ k, P.θ k * P.F k (P.u (x + γ • d) k) ≤ ∑ k, P.θ k * P.F k (P.u x k) +
      γ * ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k d) +
      γ ^ 2 * (1 / 2 + sv / (3 * (1 - sv))) * (P.θmin * δ ^ 2) := by
    have hB : ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k d) ^ 2 = P.θmin * δ ^ 2 := by
      rw [hδn, norm2_sq hP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
      rfl
    rw [← hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hu]
    have := mul_le_mul_of_nonneg_left (hnode k) (hP.θ_pos k).le
    nlinarith
  -- the gradient term is `-θ_min δ²`
  obtain ⟨hdV, hneq⟩ := (isNewtonStepOn_iff hP hx).1 hd
  have hg : P.gradPhi μ x d = -(P.θmin * δ ^ 2) := by
    have := hneq d hdV
    rw [mForm_self hP hx, ← hδn] at this
    linarith
  unfold gradPhi at hg
  have hc : P.c (x + γ • d) / μ = P.c x / μ + γ * (P.c d / μ) := by
    rw [map_add, map_smul, smul_eq_mul, add_div, mul_div_assoc]
  have e2 : (sv ^ 2 / 2 + sv ^ 3 / (3 * (1 - sv))) =
      γ ^ 2 * (1 / 2 + sv / (3 * (1 - sv))) * δ ^ 2 := by
    rw [hsv]; field_simp
  have hg' : γ * (P.c d / μ) + γ * ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k d) =
      -(γ * (P.θmin * δ ^ 2)) := by
    rw [← mul_add, hg]; ring
  have key : P.c (x + γ • d) / μ + ∑ k, P.θ k * P.F k (P.u (x + γ • d) k) ≤
      (P.c x / μ + ∑ k, P.θ k * P.F k (P.u x k)) - γ * δ ^ 2 * P.θmin +
        (sv ^ 2 / 2 + sv ^ 3 / (3 * (1 - sv))) * P.θmin := by
    rw [hc, e2]
    linarith
  unfold φn
  rw [div_le_iff₀ hθ]
  refine key.trans (le_of_eq ?_)
  field_simp

/-- **Armijo for short steps:** the condition holds for every `0 ≤ γ ≤ 1/(1 + δ)`. -/
lemma armijo_of_le (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X} (hx : P.Interior x)
    (hd : P.IsNewtonStepOn V μ x d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / (1 + P.decrementn μ x d)) :
    P.Armijon μ x d (P.decrementn μ x d) γ := by
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ x d := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  rw [← hδdef] at hγ1 ⊢
  have h1δ : 0 < 1 + δ := by linarith
  have hsle : γ * δ ≤ δ / (1 + δ) := by
    rw [le_div_iff₀ h1δ]
    have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h1δ).1 hγ1) hδ0
    nlinarith
  have hs1 : γ * δ < 1 := hsle.trans_lt (by rw [div_lt_one h1δ]; linarith)
  obtain ⟨hint, hval⟩ := descent hP hx hd hγ (by rw [← hδdef]; exact hs1)
  rw [← hδdef] at hval
  refine ⟨hint, hval.trans ?_⟩
  -- `s²/2 + s³/(3(1 - s)) ≤ (3/4) γ δ²` for `s = γδ ≤ δ/(1 + δ)`
  set sv := γ * δ with hsv
  have hs0 : 0 ≤ sv := mul_nonneg hγ hδ0
  have h1s : 0 < 1 - sv := by linarith
  have hk : sv ^ 3 / (3 * (1 - sv)) ≤ sv ^ 2 * δ / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : sv * (1 + δ) ≤ δ := by rwa [le_div_iff₀ h1δ] at hsle
    nlinarith [mul_nonneg hs0 hs0]
  have hk2 : sv / 2 ≤ δ / (2 * (1 + δ)) := by
    rw [le_div_iff₀ (by positivity)]
    have : sv * (1 + δ) ≤ δ := by rwa [le_div_iff₀ h1δ] at hsle
    nlinarith
  have hk3 : δ / (2 * (1 + δ)) + sv * δ / 3 ≤ 3 / 4 * δ := by
    have : sv ≤ δ / (1 + δ) := hsle
    have h4 : δ / (2 * (1 + δ)) + δ / (1 + δ) * δ / 3 = δ * (3 + 2 * δ) / (6 * (1 + δ)) := by
      field_simp; ring
    have h5 : δ * (3 + 2 * δ) / (6 * (1 + δ)) ≤ 3 / 4 * δ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h6 : sv * δ / 3 ≤ δ / (1 + δ) * δ / 3 := by
      have := mul_le_mul_of_nonneg_right this hδ0
      linarith
    linarith
  have : sv ^ 2 / 2 + sv ^ 3 / (3 * (1 - sv)) ≤ γ * δ ^ 2 * (3 / 4) := by
    have e : γ * δ ^ 2 * (3 / 4) = sv * (3 / 4 * δ) := by rw [hsv]; ring
    rw [e]
    have : sv ^ 2 / 2 + sv ^ 2 * δ / 3 ≤ sv * (3 / 4 * δ) := by
      have := mul_le_mul_of_nonneg_left (hk2.trans' le_rfl |>.trans
        (by linarith [hk3] : δ / (2 * (1 + δ)) ≤ 3 / 4 * δ - sv * δ / 3)) hs0
      nlinarith
    linarith
  linarith

/-- **The full step is accepted** when `δ ≤ 1/4`. -/
lemma armijo_one (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X} (hx : P.Interior x)
    (hd : P.IsNewtonStepOn V μ x d) (hδ : P.decrementn μ x d ≤ 1 / 4) :
    P.Armijon μ x d (P.decrementn μ x d) 1 := by
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ x d := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  rw [← hδdef] at hδ ⊢
  obtain ⟨hint, hval⟩ := descent hP hx hd zero_le_one (by rw [← hδdef, one_mul]; linarith)
  rw [← hδdef] at hval
  simp only [one_mul] at hval
  refine ⟨hint, hval.trans ?_⟩
  have h1 : 0 < 1 - δ := by linarith
  have : δ ^ 3 / (3 * (1 - δ)) ≤ δ ^ 2 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) hδ0]
  nlinarith

/-- **Backtracking:** the step `(1/2)^m` of a level step is at least `1/(2(1 + δ))`. -/
lemma backtrack_ge (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X} (hx : P.Interior x)
    (hd : P.IsNewtonStepOn V μ x d) {m : ℕ}
    (hmin : ∀ m' < m, ¬ P.Armijon μ x d (P.decrementn μ x d) ((1 / 2) ^ m')) :
    1 / (2 * (1 + P.decrementn μ x d)) ≤ (1 / 2 : ℝ) ^ m := by
  have hδ0 : 0 ≤ P.decrementn μ x d := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, div_le_one (by positivity)]; linarith
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h := hmin m' (by omega)
    have hlt : 1 / (1 + P.decrementn μ x d) < (1 / 2 : ℝ) ^ m' := by
      by_contra hcon
      exact h (armijo_of_le hP hx hd (by positivity) (le_of_not_gt hcon))
    rw [pow_succ]
    have : 1 / (2 * (1 + P.decrementn μ x d)) = 1 / (1 + P.decrementn μ x d) * (1 / 2) := by
      field_simp
    rw [this]
    nlinarith

/-- The full Newton step on a level with `δ < 1` stays strictly feasible. -/
lemma interior_add_of_decrement_lt (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X}
    (hx : P.Interior x) (hd : P.IsNewtonStepOn V μ x d) (hδ : P.decrementn μ x d < 1) :
    P.Interior (x + d) := by
  have := (descent hP hx hd zero_le_one (by rwa [one_mul])).1
  rwa [one_smul] at this

/-- **Quadratic convergence on a level** (Nesterov): after the full Newton step on `V` from a
point with decrement `δ < 1`, the decrement is at most `(δ/(1 - δ))²`. -/
lemma quadratic_on (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d d' : X}
    (hx : P.Interior x) (hd : P.IsNewtonStepOn V μ x d) (hδ : P.decrementn μ x d < 1)
    (hd' : P.IsNewtonStepOn V μ (x + d) d') :
    P.decrementn μ (x + d) d' ≤ (P.decrementn μ x d / (1 - P.decrementn μ x d)) ^ 2 := by
  have hθ := hP.θmin_pos
  have hx' := interior_add_of_decrement_lt hP hx hd hδ
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ x d := ⟨_, rfl⟩
  rw [← hδdef] at hδ ⊢
  have hδn : δ = P.norm2n (P.u x) (P.Gv d) := hδdef.trans (decrement_eq_norm2_on hP hx hd)
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  have h1δ : 0 < 1 - δ := by linarith
  have hrk : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ δ := fun k => by
    rw [hδn]; exact localNorm_le_norm2 hP (P.u x) (P.Gv d) k
  have hlt : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) < 1 := fun k =>
    lt_of_le_of_lt (hrk k) hδ
  have hu : ∀ k, P.u (x + d) k = P.u x k + P.G k d := fun k => by
    simp only [u, map_add]; abel
  obtain ⟨δ', hδ'def⟩ : ∃ δ', δ' = P.decrementn μ (x + d) d' := ⟨_, rfl⟩
  rw [← hδ'def]
  have hδ'n : δ' = P.norm2n (P.u (x + d)) (P.Gv d') :=
    hδ'def.trans (decrement_eq_norm2_on hP hx' hd')
  have hδ'0 : 0 ≤ δ' := hδ'def ▸ Real.sqrt_nonneg _
  obtain ⟨hdV, hneq⟩ := (isNewtonStepOn_iff hP hx).1 hd
  obtain ⟨hd'V, hneq'⟩ := (isNewtonStepOn_iff hP hx').1 hd'
  have h1 : P.θmin * δ' ^ 2 = -P.gradPhi μ (x + d) d' := by
    have := hneq' d' hd'V
    rw [mForm_self hP hx', ← hδ'n] at this
    linarith
  have h2 : P.gradPhi μ (x + d) d' = ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u (x + d) k) -
      gradient (P.F k) (P.u x k) - hessOp (P.F k) (P.u x k) (P.G k d)) (P.G k d') := by
    have := hneq d' hd'V
    unfold gradPhi at this ⊢
    unfold mForm at this
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib]
    linarith
  -- the nodal bounds
  have hnode : ∀ k, -(P.θ k * (δ / (1 - δ) ^ 2 * (localNorm (P.F k) (P.u x k) (P.G k d) *
      localNorm (P.F k) (P.u (x + d) k) (P.G k d')))) ≤
      P.θ k * inner ℝ (gradient (P.F k) (P.u (x + d) k) - gradient (P.F k) (P.u x k) -
        hessOp (P.F k) (P.u x k) (P.G k d)) (P.G k d') := by
    intro k
    obtain ⟨r, hr⟩ : ∃ r, r = localNorm (P.F k) (P.u x k) (P.G k d) := ⟨_, rfl⟩
    rw [← hr]
    have hr0 : 0 ≤ r := hr ▸ wNorm_nonneg _ _
    have h1r : 0 < 1 - r := by have := hlt k; rw [← hr] at this; linarith
    have hrem := barrier_gradient_remainder (hP.cone k) (hP.barrier k) (hx k) (hlt k)
    obtain ⟨-, -, -, hD⟩ := barrier_dikin (hP.cone k) (hP.barrier k) (hx k) (hlt k)
    rw [← hr] at hrem hD
    have hD2 := (hD (gradient (P.F k) (P.u x k + P.G k d) - gradient (P.F k) (P.u x k) -
      hessOp (P.F k) (P.u x k) (P.G k d))).2
    rw [← hu] at hD2 hrem
    have hWp : IsPosDef (hessOp (P.F k) (P.u (x + d) k)) := hP.posDef_u hx' k
    have hcs := abs_inner_le_wDualNorm_mul hWp (gradient (P.F k) (P.u (x + d) k) -
      gradient (P.F k) (P.u x k) - hessOp (P.F k) (P.u x k) (P.G k d)) (P.G k d')
    have hdual : dualLocalNorm (P.F k) (P.u (x + d) k) (gradient (P.F k) (P.u (x + d) k) -
        gradient (P.F k) (P.u x k) - hessOp (P.F k) (P.u x k) (P.G k d)) ≤
        δ / (1 - δ) ^ 2 * r := by
      refine hD2.trans ?_
      rw [div_le_iff₀ h1r]
      refine hrem.trans ?_
      -- `r²/(1 - r) ≤ δ r (1 - r)/(1 - δ)²`
      rw [div_le_iff₀ h1r]
      have hr1 : r ≤ δ := hr ▸ hrk k
      have hδr : 0 ≤ 1 - δ * r := by nlinarith
      have hq : r * (1 - δ) ^ 2 ≤ δ * (1 - r) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hr1) hδr]
      have e : δ / (1 - δ) ^ 2 * r * (1 - r) * (1 - r) = r * (δ * (1 - r) ^ 2) / (1 - δ) ^ 2 := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hq hr0]
    have hb : 0 ≤ localNorm (P.F k) (P.u (x + d) k) (P.G k d') := wNorm_nonneg _ _
    have h3 : |inner ℝ (gradient (P.F k) (P.u (x + d) k) - gradient (P.F k) (P.u x k) -
        hessOp (P.F k) (P.u x k) (P.G k d)) (P.G k d')| ≤
        δ / (1 - δ) ^ 2 * r * localNorm (P.F k) (P.u (x + d) k) (P.G k d') :=
      hcs.trans (mul_le_mul_of_nonneg_right hdual hb)
    have h4 := neg_abs_le (inner ℝ (gradient (P.F k) (P.u (x + d) k) -
      gradient (P.F k) (P.u x k) - hessOp (P.F k) (P.u x k) (P.G k d)) (P.G k d'))
    have h5 := mul_le_mul_of_nonneg_left (le_trans (neg_le_neg h3) h4) (hP.θ_pos k).le
    nlinarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hnode k
  -- Cauchy–Schwarz
  have hw : ∀ k, 0 ≤ P.θ k := fun k => (hP.θ_pos k).le
  have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ P.θ
    (fun k => localNorm (P.F k) (P.u x k) (P.G k d))
    (fun k => localNorm (P.F k) (P.u (x + d) k) (P.G k d')) hw
  have hA : ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k d) ^ 2 = P.θmin * δ ^ 2 := by
    rw [hδn, norm2_sq hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    rfl
  have hB : ∑ k, P.θ k * localNorm (P.F k) (P.u (x + d) k) (P.G k d') ^ 2 = P.θmin * δ' ^ 2 := by
    rw [hδ'n, norm2_sq hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    rfl
  rw [hA, hB, Real.sqrt_mul hθ.le, Real.sqrt_mul hθ.le, Real.sqrt_sq hδ0,
    Real.sqrt_sq hδ'0] at hcs
  have hs : Real.sqrt P.θmin * δ * (Real.sqrt P.θmin * δ') = P.θmin * (δ * δ') := by
    calc Real.sqrt P.θmin * δ * (Real.sqrt P.θmin * δ')
        = (Real.sqrt P.θmin * Real.sqrt P.θmin) * (δ * δ') := by ring
      _ = P.θmin * (δ * δ') := by rw [Real.mul_self_sqrt hθ.le]
  have e1 : ∑ k, -(P.θ k * (δ / (1 - δ) ^ 2 * (localNorm (P.F k) (P.u x k) (P.G k d) *
      localNorm (P.F k) (P.u (x + d) k) (P.G k d')))) =
      -(δ / (1 - δ) ^ 2 * ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k d) *
        localNorm (P.F k) (P.u (x + d) k) (P.G k d')) := by
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, ← h2] at hsum
  have hq0 : 0 ≤ δ / (1 - δ) ^ 2 := by positivity
  have key : P.θmin * δ' ^ 2 ≤ P.θmin * (δ / (1 - δ) ^ 2 * (δ * δ')) := by
    have := mul_le_mul_of_nonneg_left (hcs.trans_eq hs) hq0
    nlinarith
  have key2 : δ' ^ 2 ≤ δ / (1 - δ) ^ 2 * (δ * δ') := le_of_mul_le_mul_left key hθ
  rcases hδ'0.lt_or_eq with hpos | hzero
  · have : δ' ≤ δ / (1 - δ) ^ 2 * δ := by nlinarith
    calc δ' ≤ δ / (1 - δ) ^ 2 * δ := this
      _ = (δ / (1 - δ)) ^ 2 := by field_simp
  · rw [← hzero]; positivity

/-! ### Counting the steps of Algorithm `alg:start` -/

/-- `1 ≤ log(1/βc)` for `βc ≤ 1/4`. -/
lemma one_le_log_inv {βc : ℝ} (hβc : 0 < βc) (hβc4 : βc ≤ 1 / 4) :
    1 ≤ Real.log (1 / βc) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 : 4 ≤ 1 / βc := by rw [le_div_iff₀ hβc]; linarith
  have h2 := Real.exp_one_lt_d9
  linarith

/-- The constant `K = 2 + log₂ log(1/βc)` is at least `2`. -/
lemma two_le_K {βc : ℝ} (hβc : 0 < βc) (hβc4 : βc ≤ 1 / 4) :
    2 ≤ 2 + Real.logb 2 (Real.log (1 / βc)) := by
  have := Real.logb_nonneg (b := 2) (by norm_num) (one_le_log_inv hβc hβc4)
  linarith

/-- The count of the steps with `βc < δ ≤ β`: if `βc < (4/9)^(2^p)`, then
`p + 1 < 2 + log₂ log(1/βc)`. -/
lemma phase2_count {βc : ℝ} (hβc : 0 < βc) (hβc4 : βc ≤ 1 / 4) {p : ℕ}
    (h : βc < (4 / 9 : ℝ) ^ (2 ^ p)) :
    (p : ℝ) + 1 < 2 + Real.logb 2 (Real.log (1 / βc)) := by
  have hlog := Real.log_lt_log hβc h
  rw [Real.log_pow] at hlog
  have h94 : (5 : ℝ) / 9 ≤ Real.log (9 / 4) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 4)
    norm_num at this ⊢
    linarith
  have h49 : Real.log (4 / 9) = -Real.log (9 / 4) := by
    rw [show (4 / 9 : ℝ) = (9 / 4)⁻¹ by norm_num, Real.log_inv]
  have hinv : Real.log (1 / βc) = -Real.log βc := by rw [one_div, Real.log_inv]
  have hpos : (0 : ℝ) < 2 ^ p := by positivity
  have hcast : ((2 ^ p : ℕ) : ℝ) = (2 : ℝ) ^ p := by push_cast; ring
  rw [hcast, h49] at hlog
  have hL : (2 : ℝ) ^ p / 2 < Real.log (1 / βc) := by
    rw [hinv]; nlinarith
  have hlb := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hL
  rw [Real.logb_div (by positivity) (by norm_num), Real.logb_pow, Real.logb_self_eq_one
    (by norm_num)] at hlb
  linarith

/-- `t ↦ t²/(1 + t)` is monotone on `[0, ∞)`. -/
lemma sq_div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 / (8 * (1 + a)) ≤ b ^ 2 / (8 * (1 + b)) := by
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [mul_nonneg (mul_nonneg ha (by linarith : (0 : ℝ) ≤ b)) (sub_nonneg.2 hab)]

/-- **The counting invariant of Algorithm `alg:start`.** -/
lemma alg2_inv (hP : P.Standing) {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J)
    {βc β μ₀ : ℝ} (hβc : 0 < βc) (hβcβ : βc ≤ β) (hβ : β ≤ 1 / 4) {x₀ : X}
    (hx₀ : P.Interior x₀) :
    ∀ m t, P.Alg2Reachn V J βc β μ₀ x₀ m t → P.Interior t.2.2 ∧ 1 ≤ t.1 ∧ t.1 ≤ J ∧
      ∃ a b p : ℕ, m = a + b ∧
        (a : ℝ) * (β ^ 2 / (8 * (1 + β))) ≤ P.φn μ₀ x₀ - P.φn μ₀ t.2.2 ∧
        (b : ℝ) ≤ ((t.1 : ℝ) - 1) * (2 + Real.logb 2 (Real.log (1 / βc))) + p ∧
        (p : ℝ) ≤ 2 + Real.logb 2 (Real.log (1 / βc)) ∧ (t.1 = J → p = 0) ∧
        (0 < p → ∀ d, P.IsNewtonStepOn (V t.1) μ₀ t.2.2 d → P.decrementn μ₀ t.2.2 d ≤ β ∧
          16 / 9 * P.decrementn μ₀ t.2.2 d ≤ (4 / 9 : ℝ) ^ (2 ^ p)) := by
  have hβ0 : 0 < β := lt_of_lt_of_le hβc hβcβ
  have hβc4 : βc ≤ 1 / 4 := hβcβ.trans hβ
  have hK := two_le_K hβc hβc4
  intro m t ht
  induction ht with
  | start =>
    dsimp only
    refine ⟨hx₀, le_rfl, hV.1, 0, 0, 0, rfl, by simp, by simp, by rw [Nat.cast_zero]; linarith,
      fun _ => rfl, fun h => absurd h (lt_irrefl 0)⟩
  | @step m i mi x x' _ hstep ih =>
    obtain ⟨hx, hi1, hiJ, a, b, p, hm, ha, hb, hpK, hpJ, hpdec⟩ := ih
    dsimp only at hx hi1 hiJ ha hb hpJ hpdec ⊢
    obtain ⟨d, hd, hrad, m', hArm, hmin, rfl⟩ := hstep
    set δ := P.decrementn μ₀ x d with hδdef
    have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
    refine ⟨hArm.1, hi1, hiJ, ?_⟩
    by_cases hδβ : β < δ
    · -- a step with `δ > β` decreases `φ` by at least `β²/(8(1 + β))`
      have hp0 : p = 0 := by
        by_contra hp
        exact absurd (hpdec (Nat.pos_of_ne_zero hp) d hd).1 (not_le.2 hδβ)
      subst hp0
      have hγ := backtrack_ge hP hx hd hmin
      have hdec : β ^ 2 / (8 * (1 + β)) ≤ (1 / 2 : ℝ) ^ m' * δ ^ 2 / 4 := by
        refine (sq_div_one_add_mono hβ0.le hδβ.le).trans ?_
        have : δ ^ 2 / (8 * (1 + δ)) = 1 / (2 * (1 + δ)) * δ ^ 2 / 4 := by field_simp; ring
        rw [this]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ (sq_nonneg δ))
          (by norm_num)
      have hφ := hArm.2
      refine ⟨a + 1, b, 0, by rw [hm]; ring, ?_, by rw [Nat.cast_zero] at hb ⊢; exact hb,
        by rw [Nat.cast_zero]; linarith, fun _ => rfl, fun h => absurd h (lt_irrefl 0)⟩
      push_cast
      nlinarith
    · -- a step with `βc < δ ≤ β`: the full step, and the decrement is squared
      have hδβ' : δ ≤ β := le_of_not_gt hδβ
      have hiJ' : i < J := by
        by_contra h
        have hiJ'' : i = J := le_antisymm hiJ (le_of_not_gt h)
        simp only [levelRad, hiJ'', lt_irrefl, ite_false] at hrad
        linarith
      have hrad' : βc < δ := by simpa [levelRad, hiJ'] using hrad
      have hδ4 : δ ≤ 1 / 4 := hδβ'.trans hβ
      have hm0 : m' = 0 := by
        by_contra hm'
        exact hmin 0 (Nat.pos_of_ne_zero hm') (by simpa using armijo_one hP hx hd hδ4)
      subst hm0
      simp only [pow_zero, one_smul] at hArm ⊢
      have hφ : P.φn μ₀ (x + d) ≤ P.φn μ₀ x := by
        have := hArm.2; simp only [one_mul, one_smul] at this; nlinarith [sq_nonneg δ]
      refine ⟨a, b + 1, p + 1, by rw [hm]; ring, by linarith, ?_, ?_,
        fun h => absurd h (ne_of_lt hiJ'), fun _ d' hd' => ?_⟩
      · push_cast; linarith
      · rcases Nat.eq_zero_or_pos p with hp | hp
        · subst hp; rw [zero_add, Nat.cast_one]; linarith
        · have h1 := (hpdec hp d hd).2
          have h2 : βc < (4 / 9 : ℝ) ^ (2 ^ p) := by
            have : (0 : ℝ) < (4 / 9) ^ (2 ^ p) := by positivity
            nlinarith
          push_cast
          exact (phase2_count hβc hβc4 h2).le
      · have hq := quadratic_on hP hx hd (by linarith) hd'
        set δ' := P.decrementn μ₀ (x + d) d'
        have h1δ : 0 < 1 - δ := by linarith
        have hq' : δ' ≤ 16 / 9 * δ ^ 2 := by
          refine hq.trans ?_
          rw [div_pow, div_le_iff₀ (by positivity)]
          have : 9 / 16 ≤ (1 - δ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg δ]
        refine ⟨by nlinarith, ?_⟩
        rw [pow_succ, pow_mul]
        rcases Nat.eq_zero_or_pos p with hp | hp
        · subst hp
          norm_num
          nlinarith
        · have h1 := (hpdec hp d hd).2
          have h3 : 0 ≤ 16 / 9 * δ := by positivity
          calc 16 / 9 * δ' ≤ (16 / 9 * δ) ^ 2 := by nlinarith
            _ ≤ ((4 / 9 : ℝ) ^ 2 ^ p) ^ 2 := pow_le_pow_left₀ h3 h1 2
  | @next m i mi x _ hdone hiJ ih =>
    obtain ⟨hx, hi1, hiJ', a, b, p, hm, ha, hb, hpK, hpJ, hpdec⟩ := ih
    dsimp only at hx hi1 hiJ' ha hb hpJ hpdec ⊢
    refine ⟨hx, by omega, hiJ, a, b, 0, hm, ha, ?_, by rw [Nat.cast_zero]; linarith,
      fun _ => rfl, fun h => absurd h (lt_irrefl 0)⟩
    push_cast
    linarith

/-! ### Algorithm `alg:start` along stages -/

/-- The points that Algorithm `alg:start` reaches along any stages are strictly feasible. -/
lemma alg2S_interior {V : ℕ → Submodule ℝ X} {lev : ℕ → ℕ} {mu : ℕ → ℝ} {S : ℕ} {βc β : ℝ}
    {x₀ : X} (hx₀ : P.Interior x₀) :
    ∀ m t, P.Alg2SReach V lev mu S βc β x₀ m t → P.Interior t.2.2 := by
  intro m t ht
  induction ht with
  | start => exact hx₀
  | step _ hstep _ =>
    obtain ⟨d, -, -, m', hArm, -, rfl⟩ := hstep
    exact hArm.1
  | next _ _ _ ih => exact ih

/-- The default stages `(1, μ₀), …, (J, μ₀)` are stages. -/
lemma isStages_default {J : ℕ} (hJ : 1 ≤ J) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    IsStages (fun i => i) (fun _ => μ₀) J J :=
  ⟨hJ, rfl, fun _ hs1 hsJ => ⟨hs1, hsJ, hμ₀⟩, fun s _ _ => ⟨Nat.le_succ s, le_rfl⟩⟩

/-- Algorithm `alg:start` with the default stages runs along these stages. -/
lemma alg2Reach_stages {V : ℕ → Submodule ℝ X} {J : ℕ} {βc β μ₀ : ℝ} {x₀ : X} :
    ∀ m t, P.Alg2Reach V J βc β μ₀ x₀ m t →
      P.Alg2SReach V (fun i => i) (fun _ => μ₀) J βc β x₀ m t := by
  intro m t ht
  induction ht with
  | start => exact Alg2SReach.start
  | step _ hstep ih => exact Alg2SReach.step ih hstep
  | next _ hdone hlt ih => exact Alg2SReach.next ih hdone hlt

/-- An output of Algorithm `alg:start` with the default stages is an output along stages that end at
`(J, μ₀)`. -/
lemma Alg2Out.anyOut {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {βc β μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) {x₀ : X} {m : ℕ} {s : P.State} (h : P.Alg2Out V J βc β μ₀ x₀ m s) :
    P.Alg2AnyOut V J βc β μ₀ x₀ m s := by
  obtain ⟨mi, d, hr, hd, hdec, hl, hμ⟩ := h
  exact ⟨fun i => i, fun _ => μ₀, J, isStages_default hV.1 hμ₀, rfl,
    mi, d, alg2Reach_stages m _ hr, hd, hdec, hl, hμ⟩

/-- The final state of an output along stages that end at `(J, μ₀)`: the decrement of the
Newton step of the last stage, on the level `J`, is at most `θ_min^{1/2} β`, and the dual is
formed from it at `μ₀`. -/
lemma Alg2AnyOut.final {V : ℕ → Submodule ℝ X} {J : ℕ} {βc β μ₀ : ℝ} {x₀ : X} {m : ℕ}
    {s : P.State} (h : P.Alg2AnyOut V J βc β μ₀ x₀ m s) :
    ∃ d, P.IsNewtonStepOn (V J) μ₀ s.x d ∧ P.decrement μ₀ s.x d ≤ Real.sqrt P.θmin * β ∧
      s.l = P.newtonDual μ₀ s.x d ∧ s.μ = μ₀ := by
  obtain ⟨lev, mu, S, hst, hmu, ms, d, -, hd, hdec, hl, hμ⟩ := h
  rw [hst.2.1, hmu] at hd
  rw [hmu] at hdec hl hμ
  exact ⟨d, hd, hdec, hl, hμ⟩

/-- The point of an output along stages is strictly feasible. -/
lemma Alg2AnyOut.interior {V : ℕ → Submodule ℝ X} {J : ℕ} {βc β μ₀ : ℝ} {x₀ : X}
    (hx₀ : P.Interior x₀) {m : ℕ} {s : P.State} (h : P.Alg2AnyOut V J βc β μ₀ x₀ m s) :
    P.Interior s.x := by
  obtain ⟨lev, mu, S, -, -, ms, d, hr, -⟩ := h
  exact alg2S_interior hx₀ m _ hr

/-- The value of `μ` at an output along stages that end at `(J, μ₀)`. -/
lemma Alg2AnyOut.mu_eq {V : ℕ → Submodule ℝ X} {J : ℕ} {βc β μ₀ : ℝ} {x₀ : X} {m : ℕ}
    {s : P.State} (h : P.Alg2AnyOut V J βc β μ₀ x₀ m s) : s.μ = μ₀ :=
  h.final.choose_spec.2.2.2

end Levels

/-- Proposition `p:output` in the normalized units of `F_θ / θ_min`. -/
theorem initial_phase_output_n (P : ConicProgram X) (hP : P.Standing) {V : ℕ → Submodule ℝ X}
    {J : ℕ} (hV : IsHierarchy V J) {βc β μ₀ : ℝ} (hβc : 0 < βc) (hβcβ : βc ≤ β) (hβ : β ≤ 1 / 4)
    (hμ₀ : 0 < μ₀) {x₀ xc : X} (hx₀ : P.Interior x₀) (hxc : P.IsCentral μ₀ xc) :
    (∀ m t, P.Alg2Reachn V J βc β μ₀ x₀ m t →
      (m : ℝ) ≤ 8 * (1 + β) / β ^ 2 * (P.φn μ₀ x₀ - P.φn μ₀ xc) +
        ((J : ℝ) - 1) * (2 + Real.logb 2 (Real.log (1 / βc)))) ∧
      (∃ m s, P.Alg2Outn V J βc β μ₀ x₀ m s) ∧
      ∀ m s, P.Alg2AnyOut V J βc β μ₀ x₀ m s →
        P.StrictlyFeasible s.x s.l ∧ P.proxTwon s.x s.l μ₀ ≤ β ∧
        P.norm2n (P.u xc) (P.u s.x - P.u xc) ≤ β / (1 - 2 * β) ∧
        ∀ Λbar : ℝ, 1 ≤ Λbar → β ≤ 1 / (150 * Λbar ^ 2) →
          (∀ k, P.prox s.x s.l μ₀ k ≤ β) ∧
          P.maxNorm (P.u xc) (P.u s.x - P.u xc) ≤ β / (1 - 2 * β) ∧
          β / (1 - 2 * β) ≤ 1 / (20 * Λbar) := by
  have hβ0 : 0 < β := lt_of_lt_of_le hβc hβcβ
  have hβc4 : βc ≤ 1 / 4 := hβcβ.trans hβ
  have hK := two_le_K hβc hβc4
  -- the step count
  have hcount : ∀ m t, P.Alg2Reachn V J βc β μ₀ x₀ m t →
      (m : ℝ) ≤ 8 * (1 + β) / β ^ 2 * (P.φn μ₀ x₀ - P.φn μ₀ xc) +
        ((J : ℝ) - 1) * (2 + Real.logb 2 (Real.log (1 / βc))) := by
    intro m t ht
    obtain ⟨hx, hi1, hiJ, a, b, p, hm, ha, hb, hpK, hpJ, hpdec⟩ :=
      alg2_inv hP hV hβc hβcβ hβ hx₀ m t ht
    have hφ : P.φn μ₀ xc ≤ P.φn μ₀ t.2.2 := hxc.φn_le hP hx
    have hc : 0 < β ^ 2 / (8 * (1 + β)) := by positivity
    have ha' : (a : ℝ) ≤ 8 * (1 + β) / β ^ 2 * (P.φn μ₀ x₀ - P.φn μ₀ xc) := by
      have h1 : (a : ℝ) * (β ^ 2 / (8 * (1 + β))) ≤ P.φn μ₀ x₀ - P.φn μ₀ xc := ha.trans (by linarith)
      rw [← le_div_iff₀ hc] at h1
      refine h1.trans (le_of_eq ?_)
      field_simp
    have hb' : (b : ℝ) ≤ ((J : ℝ) - 1) * (2 + Real.logb 2 (Real.log (1 / βc))) := by
      rcases lt_or_eq_of_le hiJ with hlt | heq
      · have h1 : (t.1 : ℝ) + 1 ≤ J := by exact_mod_cast hlt
        nlinarith
      · rw [hpJ heq, Nat.cast_zero, add_zero, heq] at hb
        exact hb
    rw [hm]
    push_cast
    linarith
  -- termination: the run reaches an output
  have hexists : ∃ m s, P.Alg2Outn V J βc β μ₀ x₀ m s := by
    classical
    obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = ⌊8 * (1 + β) / β ^ 2 * (P.φn μ₀ x₀ - P.φn μ₀ xc) +
        ((J : ℝ) - 1) * (2 + Real.logb 2 (Real.log (1 / βc)))⌋₊ := ⟨_, rfl⟩
    have hmB : ∀ m t, P.Alg2Reachn V J βc β μ₀ x₀ m t → m ≤ B := fun m t ht => by
      rw [hBdef]; exact Nat.le_floor (hcount m t ht)
    have key : ∀ n : ℕ, ∀ m i mi x, P.Alg2Reachn V J βc β μ₀ x₀ m (i, mi, x) →
        (B - m) * (J + 1) + (J - i) ≤ n → ∃ m' s, P.Alg2Outn V J βc β μ₀ x₀ m' s := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro m i mi x hr hn
        obtain ⟨hx, hi1, hiJ, -⟩ := alg2_inv hP hV hβc hβcβ hβ hx₀ m _ hr
        simp only at hx hi1 hiJ
        obtain ⟨d, hd⟩ := exists_newtonStepOn hP (V i) μ₀ hx
        by_cases hdone : P.decrementn μ₀ x d ≤ levelRad J βc β i
        · by_cases hiJ' : i = J
          · subst hiJ'
            refine ⟨m, ⟨x, P.newtonDual μ₀ x d, μ₀⟩, mi, d, hr, hd, ?_, rfl, rfl⟩
            simpa [levelRad] using hdone
          · have hlt : i < J := lt_of_le_of_ne hiJ hiJ'
            have hr' := Alg2Reachn.next hr ⟨d, hd, hdone⟩ hlt
            refine ih ((B - m) * (J + 1) + (J - (i + 1))) ?_ m (i + 1) 0 x hr' le_rfl
            have : J - (i + 1) < J - i := by omega
            omega
        · have hdone' : levelRad J βc β i < P.decrementn μ₀ x d := lt_of_not_ge hdone
          have hex : ∃ k : ℕ, P.Armijon μ₀ x d (P.decrementn μ₀ x d) ((1 / 2) ^ k) := by
            have hδ0 : 0 ≤ P.decrementn μ₀ x d := Real.sqrt_nonneg _
            obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
              (show (0 : ℝ) < 1 / (1 + P.decrementn μ₀ x d) by positivity)
              (show (1 / 2 : ℝ) < 1 by norm_num)
            exact ⟨k, armijo_of_le hP hx hd (by positivity) hk.le⟩
          have hstep : P.LevelStepn (V i) μ₀ (levelRad J βc β i) x
              (x + ((1 : ℝ) / 2) ^ (Nat.find hex) • d) :=
            ⟨d, hd, hdone', Nat.find hex, Nat.find_spec hex,
              fun k' hk' => Nat.find_min hex hk', rfl⟩
          have hr' := Alg2Reachn.step hr hstep
          have hmB' := hmB _ _ hr'
          refine ih ((B - (m + 1)) * (J + 1) + (J - i)) ?_ (m + 1) i (mi + 1) _ hr' le_rfl
          have h1 : B - (m + 1) < B - m := by omega
          have h2 : (B - (m + 1)) * (J + 1) < (B - m) * (J + 1) :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos J)
          omega
    exact key _ 0 1 0 x₀ Alg2Reachn.start le_rfl
  refine ⟨hcount, hexists, fun m s hs => ?_⟩
  have hx := hs.interior hx₀
  obtain ⟨d, hd, hdec', hl, -⟩ := hs.final
  have hdec : P.decrementn μ₀ s.x d ≤ β :=
    (sqrt_θmin_mul_le_iff hP).1 (by rw [← decrement_eq hP]; exact hdec')
  rw [hV.2.2] at hd
  have hd' := isNewtonStepOn_top_iff.1 hd
  obtain ⟨-, hPi, h1, h2⟩ := starting_pair_n P hP hx hμ₀ hd'
  have hδ0 : 0 ≤ P.decrementn μ₀ s.x d := Real.sqrt_nonneg _
  obtain ⟨hsf, -⟩ := h1 (by linarith)
  have hdist := h2 (by linarith) xc hxc
  have hmono : P.decrementn μ₀ s.x d / (1 - 2 * P.decrementn μ₀ s.x d) ≤ β / (1 - 2 * β) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  rw [hl]
  refine ⟨hsf, by rw [hPi]; exact hdec, hdist.trans hmono, fun Λbar hΛ hβΛ => ⟨fun k => ?_, ?_, ?_⟩⟩
  · exact (prox_le_proxTwo hP _ _ _ k).trans (by rw [hPi]; exact hdec)
  · exact ((wMax_le_wTwo hP _ _).trans hdist).trans hmono
  · have hΛ2 : Λbar ^ 2 * β ≤ 1 / 150 := by
      rw [le_div_iff₀ (by positivity)] at hβΛ
      nlinarith
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith

/-! ### The statements in the units of the paper -/

/-- **Theorem `t:classical`: the classical bound.** With `β = 1/25` and `α = (θ_min / ϑ̄)^{1/2} /
25`, Algorithm `alg:main` run with `A = {α}` from a pair in `N_2(θ_min^{1/2} β; μ₀)` never fails;
its iterates satisfy `μ_j = (1 - α)^j μ₀` and `(x_j, λ_j) ∈ N_2(θ_min^{1/2} β; μ_j)`, and `cᵀx_j -
c_opt ≤ cᵀx_j + ⟨a, λ_j⟩ = ⟨λ_j, u_j⟩ ≤ (1 + β) ϑ̄ μ₀ (1 - α)^j`; in particular it stops after at
most `25 (ϑ̄ / θ_min)^{1/2} log((1 + β) ϑ̄ μ₀ / ε) + 1` iterations. (For `ε ≥ (1 + β) ϑ̄ μ₀` the
algorithm stops at once; the hypothesis `ε ≤ (1 + β) ϑ̄ μ₀` keeps the logarithm nonnegative.) -/
theorem classical_bound (P : ConicProgram X) (hP : P.Standing) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hε : 0 < ε) (hεμ : ε ≤ (1 + 1 / 25) * P.ϑbar * μ₀) {s₀ : P.State} (hs₀μ : s₀.μ = μ₀)
    (hs₀ : P.InNbhd2 (Real.sqrt P.θmin * (1 / 25)) μ₀ s₀.x s₀.l) :
    (∀ j s, P.Reach (1 / 25) ε {1 / 25 * Real.sqrt (P.θmin / P.ϑbar)} s₀ j s →
      (ε < P.gap s.x s.l → ∃ s', P.Step (1 / 25) {1 / 25 * Real.sqrt (P.θmin / P.ϑbar)} s s') ∧
      s.μ = (1 - 1 / 25 * Real.sqrt (P.θmin / P.ϑbar)) ^ j * μ₀ ∧
      P.InNbhd2 (Real.sqrt P.θmin * (1 / 25)) s.μ s.x s.l ∧
      (∀ x', P.Feasible x' → P.c s.x - P.c x' ≤ P.c s.x + P.dualVal s.l) ∧
      P.c s.x + P.dualVal s.l = P.gap s.x s.l ∧
      P.gap s.x s.l ≤
        (1 + 1 / 25) * P.ϑbar * μ₀ * (1 - 1 / 25 * Real.sqrt (P.θmin / P.ϑbar)) ^ j ∧
      (j : ℝ) ≤ 25 * Real.sqrt (P.ϑbar / P.θmin) * Real.log ((1 + 1 / 25) * P.ϑbar * μ₀ / ε) + 1) ∧
    ∃ j s, P.Reach (1 / 25) ε {1 / 25 * Real.sqrt (P.θmin / P.ϑbar)} s₀ j s ∧
      P.gap s.x s.l ≤ ε := by
  have hα : 1 / 25 * Real.sqrt (P.θmin / P.ϑbar) = 1 / (25 * Real.sqrt P.ϑhat) := by
    have hs : 0 < Real.sqrt P.ϑhat := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hP.ϑhat_ge_one)
    have e : Real.sqrt (P.θmin / P.ϑbar) = (Real.sqrt P.ϑhat)⁻¹ := by
      unfold ϑhat
      rw [← Real.sqrt_inv, inv_div]
    rw [e]
    field_simp
  rw [hα]
  obtain ⟨h1, h2⟩ := classical_bound_n P hP hμ₀ hε hεμ hs₀μ ((inNbhd2_iff hP).1 hs₀)
  refine ⟨fun j s hr => ?_, h2⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 j s hr
  exact ⟨a1, a2, (inNbhd2_iff hP).2 a3, a4, a5, a6, a7⟩

/-- **Proposition `p:start`: the starting pair.**  Let `x₀` be strictly feasible, `μ₀ > 0`, `d` the
Newton step for `φ(·; μ₀)` at `x₀`, `δ` its Newton decrement, which is
`‖∇φ(x₀; μ₀)‖_{M(u₀)⁻¹}`, and `λ₀ = -μ₀ Θ (∇F(u₀) + H(u₀) G d)`, which is
`-μ₀ Θ ∇F(u₀) + μ₀ Θ H(u₀) G M(u₀)⁻¹ ∇φ(x₀; μ₀)`.  Then `Gᵀλ₀ = c` and `Π_2(x₀, λ₀; μ₀) = δ`;
if `δ < θ_min^{1/2}`, the pair is strictly feasible and lies in `N_2(δ; μ₀)`; and if
`δ < θ_min^{1/2} / 2`, `‖u₀ - u(μ₀)‖_{u(μ₀),2} ≤ δ / (1 - 2 θ_min^{-1/2} δ)` (e:startdist). -/
theorem starting_pair (P : ConicProgram X) (hP : P.Standing) {x₀ d : X} {μ₀ : ℝ}
    (hx₀ : P.Interior x₀) (hμ₀ : 0 < μ₀) (hd : P.IsNewtonStep μ₀ x₀ d) :
    P.DualEq (P.newtonDual μ₀ x₀ d) ∧
      P.proxTwo x₀ (P.newtonDual μ₀ x₀ d) μ₀ = P.decrement μ₀ x₀ d ∧
      (P.decrement μ₀ x₀ d < Real.sqrt P.θmin →
        P.StrictlyFeasible x₀ (P.newtonDual μ₀ x₀ d) ∧
          P.InNbhd2 (P.decrement μ₀ x₀ d) μ₀ x₀ (P.newtonDual μ₀ x₀ d)) ∧
      (P.decrement μ₀ x₀ d < Real.sqrt P.θmin / 2 → ∀ xc, P.IsCentral μ₀ xc →
        P.norm2 (P.u xc) (P.u x₀ - P.u xc) ≤
          P.decrement μ₀ x₀ d / (1 - 2 * P.decrement μ₀ x₀ d / Real.sqrt P.θmin)) := by
  have hs := hP.sqrt_θmin_pos
  obtain ⟨h1, h2, h3, h4⟩ := starting_pair_n P hP hx₀ hμ₀ hd
  have hδ : P.decrement μ₀ x₀ d = Real.sqrt P.θmin * P.decrementn μ₀ x₀ d := decrement_eq hP _ _ _
  refine ⟨h1, by rw [proxTwo_eq hP, h2, hδ], fun hlt => ?_, fun hlt xc hxc => ?_⟩
  · have hn : P.decrementn μ₀ x₀ d < 1 := by
      rw [hδ] at hlt
      exact lt_of_mul_lt_mul_left (by rwa [mul_one]) hs.le
    obtain ⟨hsf, hN⟩ := h3 hn
    exact ⟨hsf, by rw [hδ]; exact (inNbhd2_iff hP).2 hN⟩
  · have hn : P.decrementn μ₀ x₀ d < 1 / 2 := by
      rw [hδ] at hlt
      have : Real.sqrt P.θmin * P.decrementn μ₀ x₀ d < Real.sqrt P.θmin * (1 / 2) := by linarith
      exact lt_of_mul_lt_mul_left this hs.le
    have hb := h4 hn xc hxc
    have e : 2 * P.decrement μ₀ x₀ d / Real.sqrt P.θmin = 2 * P.decrementn μ₀ x₀ d := by
      rw [hδ]; field_simp
    rw [norm2_eq hP, e, hδ, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hb hs.le

/-- **Proposition `p:output`: the output of the initial phase.** Algorithm `alg:start`, run from a
strictly feasible `x₀` with radii `0 < β_c ≤ β ≤ 1/4`, any levels, the default stages and any `μ₀ >
0` (given or computed), stops after at most `8(1 + β)/(θ_min β²) (φ(x₀; μ₀) - φ(x(μ₀); μ₀)) + (J -
1)(2 + log₂ log(1/β_c))` Newton steps in all, and returns. Along any stages that end at `(J, μ₀)`,
its output `(x, λ)` is a strictly feasible pair with `Π_2(x, λ; μ₀) ≤ θ_min^{1/2} β` and `‖u -
u(μ₀)‖_{u(μ₀),2} ≤ θ_min^{1/2} β / (1 - 2β)`. In particular, if `β ≤ 1/(150 Λ̄²)` with `Λ̄ ≥ 1`,
then `max_k π_k ≤ β` and `max_k ‖u_k - u_k(μ₀)‖_{u_k(μ₀)} ≤ β / (1 - 2β) ≤ 1/(20 Λ̄)`. -/
theorem initial_phase_output (P : ConicProgram X) (hP : P.Standing) {V : ℕ → Submodule ℝ X}
    {J : ℕ} (hV : IsHierarchy V J) {βc β μ₀ : ℝ} (hβc : 0 < βc) (hβcβ : βc ≤ β) (hβ : β ≤ 1 / 4)
    (hμ₀ : 0 < μ₀) {x₀ xc : X} (hx₀ : P.Interior x₀) (hxc : P.IsCentral μ₀ xc) :
    (∀ m t, P.Alg2Reach V J βc β μ₀ x₀ m t →
      (m : ℝ) ≤ 8 * (1 + β) / (P.θmin * β ^ 2) * (P.φ μ₀ x₀ - P.φ μ₀ xc) +
        ((J : ℝ) - 1) * (2 + Real.logb 2 (Real.log (1 / βc)))) ∧
      (∃ m s, P.Alg2Out V J βc β μ₀ x₀ m s) ∧
      ∀ m s, P.Alg2AnyOut V J βc β μ₀ x₀ m s →
        P.StrictlyFeasible s.x s.l ∧ P.proxTwo s.x s.l μ₀ ≤ Real.sqrt P.θmin * β ∧
        P.norm2 (P.u xc) (P.u s.x - P.u xc) ≤ Real.sqrt P.θmin * β / (1 - 2 * β) ∧
        ∀ Λbar : ℝ, 1 ≤ Λbar → β ≤ 1 / (150 * Λbar ^ 2) →
          (∀ k, P.prox s.x s.l μ₀ k ≤ β) ∧
          P.maxNorm (P.u xc) (P.u s.x - P.u xc) ≤ β / (1 - 2 * β) ∧
          β / (1 - 2 * β) ≤ 1 / (20 * Λbar) := by
  have hθ := hP.θmin_pos
  have hs := hP.sqrt_θmin_pos
  obtain ⟨h1, h2, h3⟩ := initial_phase_output_n P hP hV hβc hβcβ hβ hμ₀ hx₀ hxc
  refine ⟨fun m t ht => ?_, ?_, fun m s hs' => ?_⟩
  · have e : 8 * (1 + β) / (P.θmin * β ^ 2) * (P.φ μ₀ x₀ - P.φ μ₀ xc) =
        8 * (1 + β) / β ^ 2 * (P.φn μ₀ x₀ - P.φn μ₀ xc) := by
      rw [φ_eq hP, φ_eq hP]
      field_simp
    rw [e]
    exact h1 m t ((alg2Reach_iff hP).1 ht)
  · obtain ⟨m, s, hs'⟩ := h2
    exact ⟨m, s, (alg2Out_iff hP).2 hs'⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h3 m s hs'
    refine ⟨a1, ?_, ?_, a4⟩
    · rw [proxTwo_eq hP]
      exact mul_le_mul_of_nonneg_left a2 hs.le
    · rw [norm2_eq hP, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left a3 hs.le


end ConicProgram

end IPM
