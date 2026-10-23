module

public import Formal.Classical

/-!
# The multigrid initial phase (Section `s:initial`)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-! ### Damped Newton steps with the constant `κ` -/

section KappaSteps

variable {P : ConicProgram X}

/-- The real inequality behind the Armijo condition: for `s(1 + D) ≤ D`,
`s²/2 + s³/(3(1 - s)) ≤ (3/4) s D`. -/
lemma armijo_ineq {s D : ℝ} (hD : 0 ≤ D) (hs0 : 0 ≤ s) (hsle : s * (1 + D) ≤ D) :
    s ^ 2 / 2 + s ^ 3 / (3 * (1 - s)) ≤ 3 / 4 * s * D := by
  have h1D : 0 < 1 + D := by linarith
  have hs1 : s < 1 := by nlinarith
  have h1s : 0 < 1 - s := by linarith
  have hk : s ^ 3 / (3 * (1 - s)) ≤ s ^ 2 * D / 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs0 hs0]
  have hk2 : s / 2 ≤ D / (2 * (1 + D)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hsD : s ≤ D / (1 + D) := by rw [le_div_iff₀ h1D]; exact hsle
  have hk3 : D / (2 * (1 + D)) + s * D / 3 ≤ 3 / 4 * D := by
    have h4 : D / (2 * (1 + D)) + D / (1 + D) * D / 3 = D * (3 + 2 * D) / (6 * (1 + D)) := by
      field_simp; ring
    have h5 : D * (3 + 2 * D) / (6 * (1 + D)) ≤ 3 / 4 * D := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h6 : s * D / 3 ≤ D / (1 + D) * D / 3 := by
      have := mul_le_mul_of_nonneg_right hsD hD
      linarith
    linarith
  have : s ^ 2 / 2 + s ^ 2 * D / 3 ≤ 3 / 4 * s * D := by
    have := mul_le_mul_of_nonneg_left (by linarith [hk3] : s / 2 ≤ 3 / 4 * D - s * D / 3) hs0
    nlinarith
  linarith

/-- The full-step version: `D²/2 + D³/(3(1 - D)) ≤ (3/4) D²` for `0 ≤ D ≤ 1/4`. -/
lemma armijo_ineq_one {D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 4) :
    D ^ 2 / 2 + D ^ 3 / (3 * (1 - D)) ≤ 3 / 4 * D * D := by
  have h1 : 0 < 1 - D := by linarith
  have : D ^ 3 / (3 * (1 - D)) ≤ D ^ 2 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg D, mul_nonneg (sq_nonneg D) hD0]
  nlinarith

/-- **Descent with `κ`:** if every nodal step is at most `κ δ` (`δ` the decrement) and
`s = γκδ < 1`, then `φ(x + γd) ≤ φ(x) - γδ² + κ⁻²(s²/2 + s³/(3(1 - s)))`. -/
lemma descent_k (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X} (hx : P.Interior x)
    (hd : P.IsNewtonStepOn V μ x d) {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ κ * P.decrementn μ x d)
    {γ : ℝ} (hγ : 0 ≤ γ) (hs : γ * (κ * P.decrementn μ x d) < 1) :
    P.Interior (x + γ • d) ∧
    P.φn μ (x + γ • d) ≤ P.φn μ x - γ * P.decrementn μ x d ^ 2 +
      ((γ * (κ * P.decrementn μ x d)) ^ 2 / 2 + (γ * (κ * P.decrementn μ x d)) ^ 3 /
        (3 * (1 - γ * (κ * P.decrementn μ x d)))) / κ ^ 2 := by
  have hθ := hP.θmin_pos
  have hδn := decrement_eq_norm2_on hP hx hd
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ x d := ⟨_, rfl⟩
  rw [← hδdef] at hs hr ⊢
  rw [← hδdef] at hδn
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  obtain ⟨sv, hsv⟩ : ∃ sv, sv = γ * (κ * δ) := ⟨_, rfl⟩
  rw [← hsv] at hs ⊢
  have hs0 : 0 ≤ sv := hsv ▸ mul_nonneg hγ (mul_nonneg hκ.le hδ0)
  have h1s : 0 < 1 - sv := by linarith
  have hγr : ∀ k, localNorm (P.F k) (P.u x k) (γ • P.G k d) =
      γ * localNorm (P.F k) (P.u x k) (P.G k d) := fun k => by
    rw [localNorm_smul, abs_of_nonneg hγ]
  have hγrs : ∀ k, γ * localNorm (P.F k) (P.u x k) (P.G k d) ≤ sv := fun k => by
    rw [hsv]; exact mul_le_mul_of_nonneg_left (hr k) hγ
  have hlt : ∀ k, localNorm (P.F k) (P.u x k) (γ • P.G k d) < 1 := fun k => by
    rw [hγr]; linarith [hγrs k]
  have hu : ∀ k, P.u (x + γ • d) k = P.u x k + γ • P.G k d := fun k => u_add_smul x d γ k
  refine ⟨fun k => by rw [hu]; exact (barrier_dikin (hP.cone k) (hP.barrier k) (hx k) (hlt k)).1,
    ?_⟩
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
  obtain ⟨hdV, hneq⟩ := (isNewtonStepOn_iff hP hx).1 hd
  have hg : P.gradPhi μ x d = -(P.θmin * δ ^ 2) := by
    have := hneq d hdV
    rw [mForm_self hP hx, ← hδn] at this
    linarith
  unfold gradPhi at hg
  have hc : P.c (x + γ • d) / μ = P.c x / μ + γ * (P.c d / μ) := by
    rw [map_add, map_smul, smul_eq_mul, add_div, mul_div_assoc]
  have e2 : (sv ^ 2 / 2 + sv ^ 3 / (3 * (1 - sv))) / κ ^ 2 =
      γ ^ 2 * (1 / 2 + sv / (3 * (1 - sv))) * δ ^ 2 := by
    rw [hsv]; field_simp
  have hg' : γ * (P.c d / μ) + γ * ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k d) =
      -(γ * (P.θmin * δ ^ 2)) := by
    rw [← mul_add, hg]; ring
  have key : P.c (x + γ • d) / μ + ∑ k, P.θ k * P.F k (P.u (x + γ • d) k) ≤
      (P.c x / μ + ∑ k, P.θ k * P.F k (P.u x k)) - γ * δ ^ 2 * P.θmin +
        (sv ^ 2 / 2 + sv ^ 3 / (3 * (1 - sv))) / κ ^ 2 * P.θmin := by
    rw [hc, e2]
    linarith
  unfold φn
  rw [div_le_iff₀ hθ]
  refine key.trans (le_of_eq ?_)
  field_simp

/-- Armijo with `κ` for every `0 ≤ γ ≤ 1/(1 + κδ)`. -/
lemma armijo_of_le_k (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X}
    (hx : P.Interior x) (hd : P.IsNewtonStepOn V μ x d) {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ κ * P.decrementn μ x d)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / (1 + κ * P.decrementn μ x d)) :
    P.Armijon μ x d (P.decrementn μ x d) γ := by
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ x d := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  rw [← hδdef] at hγ1 hr ⊢
  have hD0 : 0 ≤ κ * δ := mul_nonneg hκ.le hδ0
  have h1D : 0 < 1 + κ * δ := by linarith
  have hsle : γ * (κ * δ) * (1 + κ * δ) ≤ κ * δ := by
    have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h1D).1 hγ1) hD0
    nlinarith
  have hs0 : 0 ≤ γ * (κ * δ) := mul_nonneg hγ hD0
  have hs1 : γ * (κ * δ) < 1 := by nlinarith
  obtain ⟨hint, hval⟩ := descent_k hP hx hd hκ (by rw [← hδdef]; exact hr) hγ
    (by rw [← hδdef]; exact hs1)
  rw [← hδdef] at hval
  refine ⟨hint, hval.trans ?_⟩
  have hineq := armijo_ineq hD0 hs0 hsle
  have : (γ * (κ * δ)) ^ 2 / 2 + (γ * (κ * δ)) ^ 3 / (3 * (1 - γ * (κ * δ))) ≤
      3 / 4 * γ * δ ^ 2 * κ ^ 2 := by
    calc _ ≤ 3 / 4 * (γ * (κ * δ)) * (κ * δ) := hineq
      _ = 3 / 4 * γ * δ ^ 2 * κ ^ 2 := by ring
  have h2 : ((γ * (κ * δ)) ^ 2 / 2 + (γ * (κ * δ)) ^ 3 / (3 * (1 - γ * (κ * δ)))) / κ ^ 2 ≤
      3 / 4 * γ * δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- The full step is accepted when `κδ ≤ 1/4`. -/
lemma armijo_one_k (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X}
    (hx : P.Interior x) (hd : P.IsNewtonStepOn V μ x d) {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ κ * P.decrementn μ x d)
    (hδ : κ * P.decrementn μ x d ≤ 1 / 4) :
    P.Armijon μ x d (P.decrementn μ x d) 1 := by
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ x d := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  rw [← hδdef] at hδ hr ⊢
  have hD0 : 0 ≤ κ * δ := mul_nonneg hκ.le hδ0
  obtain ⟨hint, hval⟩ := descent_k hP hx hd hκ (by rw [← hδdef]; exact hr) zero_le_one
    (by rw [← hδdef, one_mul]; linarith)
  rw [← hδdef] at hval
  simp only [one_mul] at hval
  refine ⟨hint, hval.trans ?_⟩
  have hineq := armijo_ineq_one hD0 hδ
  have : (κ * δ) ^ 2 / 2 + (κ * δ) ^ 3 / (3 * (1 - κ * δ)) ≤ 3 / 4 * δ ^ 2 * κ ^ 2 := by
    calc _ ≤ 3 / 4 * (κ * δ) * (κ * δ) := hineq
      _ = 3 / 4 * δ ^ 2 * κ ^ 2 := by ring
  have h2 : ((κ * δ) ^ 2 / 2 + (κ * δ) ^ 3 / (3 * (1 - κ * δ))) / κ ^ 2 ≤ 3 / 4 * δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- Backtracking with `κ`: the step is at least `1/(2(1 + κδ))`. -/
lemma backtrack_ge_k (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d : X}
    (hx : P.Interior x) (hd : P.IsNewtonStepOn V μ x d) {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ κ * P.decrementn μ x d) {m : ℕ}
    (hmin : ∀ m' < m, ¬ P.Armijon μ x d (P.decrementn μ x d) ((1 / 2) ^ m')) :
    1 / (2 * (1 + κ * P.decrementn μ x d)) ≤ (1 / 2 : ℝ) ^ m := by
  have hδ0 : 0 ≤ κ * P.decrementn μ x d := mul_nonneg hκ.le (Real.sqrt_nonneg _)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, div_le_one (by positivity)]; linarith
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h := hmin m' (by omega)
    have hlt : 1 / (1 + κ * P.decrementn μ x d) < (1 / 2 : ℝ) ^ m' := by
      by_contra hcon
      exact h (armijo_of_le_k hP hx hd hκ hr (by positivity) (le_of_not_gt hcon))
    rw [pow_succ]
    have : 1 / (2 * (1 + κ * P.decrementn μ x d)) = 1 / (1 + κ * P.decrementn μ x d) * (1 / 2) := by
      field_simp
    rw [this]
    nlinarith

/-- **Quadratic convergence with `κ`:** after the full step, `δ⁺ ≤ κδ·δ/(1 - κδ)²`. -/
lemma quadratic_on_k (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d d' : X}
    (hx : P.Interior x) (hd : P.IsNewtonStepOn V μ x d) {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ κ * P.decrementn μ x d)
    (hδ : κ * P.decrementn μ x d < 1) (hd' : P.IsNewtonStepOn V μ (x + d) d') :
    P.decrementn μ (x + d) d' ≤
      κ * P.decrementn μ x d * P.decrementn μ x d / (1 - κ * P.decrementn μ x d) ^ 2 := by
  have hθ := hP.θmin_pos
  have hx' : P.Interior (x + d) := by
    have := (descent_k hP hx hd hκ hr zero_le_one (by rwa [one_mul])).1
    rwa [one_smul] at this
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ x d := ⟨_, rfl⟩
  rw [← hδdef] at hδ hr ⊢
  have hδn : δ = P.norm2n (P.u x) (P.Gv d) := hδdef.trans (decrement_eq_norm2_on hP hx hd)
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  have hD0 : 0 ≤ κ * δ := mul_nonneg hκ.le hδ0
  have h1δ : 0 < 1 - κ * δ := by linarith
  have hrk : ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ κ * δ := hr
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
  have hnode : ∀ k, -(P.θ k * (κ * δ / (1 - κ * δ) ^ 2 * (localNorm (P.F k) (P.u x k) (P.G k d) *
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
        κ * δ / (1 - κ * δ) ^ 2 * r := by
      refine hD2.trans ?_
      rw [div_le_iff₀ h1r]
      refine hrem.trans ?_
      -- `r²/(1 - r) ≤ δ r (1 - r)/(1 - δ)²`
      rw [div_le_iff₀ h1r]
      have hr1 : r ≤ κ * δ := hr ▸ hrk k
      have hδr : 0 ≤ 1 - κ * δ * r := by nlinarith
      have hq : r * (1 - κ * δ) ^ 2 ≤ κ * δ * (1 - r) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hr1) hδr]
      have e : κ * δ / (1 - κ * δ) ^ 2 * r * (1 - r) * (1 - r) =
          r * (κ * δ * (1 - r) ^ 2) / (1 - κ * δ) ^ 2 := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hq hr0]
    have hb : 0 ≤ localNorm (P.F k) (P.u (x + d) k) (P.G k d') := wNorm_nonneg _ _
    have h3 : |inner ℝ (gradient (P.F k) (P.u (x + d) k) - gradient (P.F k) (P.u x k) -
        hessOp (P.F k) (P.u x k) (P.G k d)) (P.G k d')| ≤
        κ * δ / (1 - κ * δ) ^ 2 * r * localNorm (P.F k) (P.u (x + d) k) (P.G k d') :=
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
  have e1 : ∑ k, -(P.θ k * (κ * δ / (1 - κ * δ) ^ 2 * (localNorm (P.F k) (P.u x k) (P.G k d) *
      localNorm (P.F k) (P.u (x + d) k) (P.G k d')))) =
      -(κ * δ / (1 - κ * δ) ^ 2 * ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k d) *
        localNorm (P.F k) (P.u (x + d) k) (P.G k d')) := by
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, ← h2] at hsum
  have hq0 : 0 ≤ κ * δ / (1 - κ * δ) ^ 2 := by positivity
  have key : P.θmin * δ' ^ 2 ≤ P.θmin * (κ * δ / (1 - κ * δ) ^ 2 * (δ * δ')) := by
    have := mul_le_mul_of_nonneg_left (hcs.trans_eq hs) hq0
    nlinarith
  have key2 : δ' ^ 2 ≤ κ * δ / (1 - κ * δ) ^ 2 * (δ * δ') := le_of_mul_le_mul_left key hθ
  rcases hδ'0.lt_or_eq with hpos | hzero
  · have : δ' ≤ κ * δ / (1 - κ * δ) ^ 2 * δ := by nlinarith
    calc δ' ≤ κ * δ / (1 - κ * δ) ^ 2 * δ := this
      _ = κ * δ * δ / (1 - κ * δ) ^ 2 := by ring
  · rw [← hzero]; positivity

end KappaSteps

/-- **Lemma `l:level`, with the two kinds of steps counted apart:** the `m` Newton steps of the loop
split as `m = a + p`, with `a ≤ 160 κ² Δ_i` damped steps and `p ≤ 2 + log₂ log(1/(κ β_i))` full
steps (the integer count `a` is used in the proofs of Theorem `t:initial` and of
`multigrid_initial_phase_euclid`). -/
theorem one_level_split (P : ConicProgram X) (hP : P.Standing) {V : Submodule ℝ X}
    {μ₀ βi κ : ℝ} (hμ₀ : 0 < μ₀) (hβi : 0 < βi) (hβi4 : βi ≤ 1 / 4) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {xs : X} (hxs : P.Interior xs)
    (hS : ∀ m x, P.LevelRunn V μ₀ βi xs m x → P.KappaBoundn V (P.u x) κ) :
    ∀ m x, P.LevelRunn V μ₀ βi xs m x → ∃ a p : ℕ, m = a + p ∧
      (a : ℝ) ≤ 160 * κ ^ 2 * (P.φn μ₀ xs - P.affMinn μ₀ xs V) ∧
      (p : ℝ) ≤ 2 + Real.logb 2 (Real.log (1 / (κ * βi))) := by
  have hκβ : 0 < κ * βi := mul_pos hκ hβi
  have hκβ4 : κ * βi ≤ 1 / 4 := by nlinarith
  have hK := two_le_K hκβ hκβ4
  -- the nodal steps are at most `κ δ`
  have hrk : ∀ m x, P.LevelRunn V μ₀ βi xs m x → P.Interior x → ∀ d,
      P.IsNewtonStepOn V μ₀ x d →
      ∀ k, localNorm (P.F k) (P.u x k) (P.G k d) ≤ κ * P.decrementn μ₀ x d := by
    intro m x hr hx d hd k
    have h1 := hS m x hr d hd.1
    rw [← decrement_eq_norm2_on hP hx hd] at h1
    exact (wNorm_le_wMax (P.H (P.u x)) (P.Gv d) k).trans h1
  -- the invariant
  have inv : ∀ m x, P.LevelRunn V μ₀ βi xs m x → P.Interior x ∧ x - xs ∈ V ∧
      ∃ a p : ℕ, m = a + p ∧ (a : ℝ) / (160 * κ ^ 2) ≤ P.φn μ₀ xs - P.φn μ₀ x ∧
        (p : ℝ) ≤ 2 + Real.logb 2 (Real.log (1 / (κ * βi))) ∧
        (0 < p → ∀ d, P.IsNewtonStepOn V μ₀ x d → κ * P.decrementn μ₀ x d ≤ 1 / 4 ∧
          16 / 9 * (κ * P.decrementn μ₀ x d) ≤ (4 / 9 : ℝ) ^ (2 ^ p)) := by
    intro m x hr
    induction hr with
    | start =>
      refine ⟨hxs, by simp, 0, 0, rfl, by simp, by rw [Nat.cast_zero]; linarith,
        fun h => absurd h (lt_irrefl 0)⟩
    | @step m x x' hr' hstep ih =>
      obtain ⟨hx, hxV, a, p, hm, ha, hpK, hpdec⟩ := ih
      obtain ⟨d, hd, hrad, m', hArm, hmin, rfl⟩ := hstep
      have hr := hrk m x hr' hx d hd
      set δ := P.decrementn μ₀ x d with hδdef
      have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
      have hD0 : 0 ≤ κ * δ := mul_nonneg hκ.le hδ0
      refine ⟨hArm.1, ?_, ?_⟩
      · rw [show x + (1 / 2 : ℝ) ^ m' • d - xs = (x - xs) + (1 / 2 : ℝ) ^ m' • d by abel]
        exact V.add_mem hxV (V.smul_mem _ hd.1)
      by_cases hD : 1 / 4 < κ * δ
      · -- a damped step decreases `φ` by at least `κ⁻²/160`
        have hp0 : p = 0 := by
          by_contra hp
          exact absurd (hpdec (Nat.pos_of_ne_zero hp) d hd).1 (not_le.2 hD)
        subst hp0
        have hγ := backtrack_ge_k hP hx hd hκ hr hmin
        have hdec : 1 / (160 * κ ^ 2) ≤ (1 / 2 : ℝ) ^ m' * δ ^ 2 / 4 := by
          have h1 : 1 / (160 * κ ^ 2) ≤ δ ^ 2 / (8 * (1 + κ * δ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg (κ * δ - 1 / 4), mul_pos hκ hκ]
          refine h1.trans ?_
          have : δ ^ 2 / (8 * (1 + κ * δ)) = 1 / (2 * (1 + κ * δ)) * δ ^ 2 / 4 := by
            field_simp; ring
          rw [this]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ (sq_nonneg δ))
            (by norm_num)
        have hφ := hArm.2
        refine ⟨a + 1, 0, by omega, ?_, by rw [Nat.cast_zero]; linarith,
          fun h => absurd h (lt_irrefl 0)⟩
        have e : ((a + 1 : ℕ) : ℝ) / (160 * κ ^ 2) = (a : ℝ) / (160 * κ ^ 2) + 1 / (160 * κ ^ 2) := by
          push_cast; ring
        rw [e]
        linarith
      · -- a full step
        have hD' : κ * δ ≤ 1 / 4 := le_of_not_gt hD
        have hm0 : m' = 0 := by
          by_contra hm'
          exact hmin 0 (Nat.pos_of_ne_zero hm') (by simpa using armijo_one_k hP hx hd hκ hr hD')
        subst hm0
        simp only [pow_zero, one_smul] at hArm ⊢
        have hφ : P.φn μ₀ (x + d) ≤ P.φn μ₀ x := by
          have := hArm.2; simp only [one_mul, one_smul] at this; nlinarith [sq_nonneg δ]
        refine ⟨a, p + 1, by omega, by linarith, ?_, fun _ d' hd' => ?_⟩
        · rcases Nat.eq_zero_or_pos p with hp | hp
          · subst hp; rw [zero_add, Nat.cast_one]; linarith
          · have h1 := (hpdec hp d hd).2
            have h2 : κ * βi < (4 / 9 : ℝ) ^ (2 ^ p) := by
              have : (0 : ℝ) < (4 / 9) ^ (2 ^ p) := by positivity
              have hβδ : κ * βi < κ * δ := mul_lt_mul_of_pos_left hrad hκ
              nlinarith
            push_cast
            exact (phase2_count hκβ hκβ4 h2).le
        · have hq := quadratic_on_k hP hx hd hκ hr (by linarith) hd'
          set δ' := P.decrementn μ₀ (x + d) d'
          have h1δ : 0 < 1 - κ * δ := by linarith
          have hq' : κ * δ' ≤ 16 / 9 * (κ * δ) ^ 2 := by
            have h3 : κ * δ' ≤ κ * δ * (κ * δ) / (1 - κ * δ) ^ 2 := by
              have := mul_le_mul_of_nonneg_left hq hκ.le
              calc κ * δ' ≤ κ * (κ * δ * δ / (1 - κ * δ) ^ 2) := this
                _ = κ * δ * (κ * δ) / (1 - κ * δ) ^ 2 := by ring
            refine h3.trans ?_
            rw [div_le_iff₀ (by positivity)]
            have : 9 / 16 ≤ (1 - κ * δ) ^ 2 := by nlinarith
            nlinarith [mul_nonneg hD0 hD0]
          refine ⟨by nlinarith, ?_⟩
          rw [pow_succ, pow_mul]
          rcases Nat.eq_zero_or_pos p with hp | hp
          · subst hp
            norm_num
            nlinarith
          · have h1 := (hpdec hp d hd).2
            have h3 : 0 ≤ 16 / 9 * (κ * δ) := by positivity
            calc 16 / 9 * (κ * δ') ≤ (16 / 9 * (κ * δ)) ^ 2 := by nlinarith
              _ ≤ ((4 / 9 : ℝ) ^ 2 ^ p) ^ 2 := pow_le_pow_left₀ h3 h1 2
  -- the bound
  intro m x hr
  obtain ⟨hx, hxV, a, p, hm, ha, hpK, -⟩ := inv m x hr
  obtain ⟨xc, hxc⟩ := exists_central hP hμ₀
  have hmin : P.affMinn μ₀ xs V ≤ P.φn μ₀ x :=
    csInf_le ⟨P.φn μ₀ xc, by rintro _ ⟨y, hy, rfl⟩; exact hxc.φn_le hP hy.1⟩ ⟨x, ⟨hx, hxV⟩, rfl⟩
  have ha' : (a : ℝ) ≤ 160 * κ ^ 2 * (P.φn μ₀ xs - P.affMinn μ₀ xs V) := by
    rw [div_le_iff₀ (by positivity)] at ha
    nlinarith [mul_pos hκ hκ]
  exact ⟨a, p, hm, ha', hpK⟩

/-- Lemma `l:level` in the normalized units of `F_θ / θ_min`. -/
theorem one_level_n (P : ConicProgram X) (hP : P.Standing) {V : Submodule ℝ X} {μ₀ βi κ : ℝ}
    (hμ₀ : 0 < μ₀) (hβi : 0 < βi) (hβi4 : βi ≤ 1 / 4) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {xs : X}
    (hxs : P.Interior xs) (hS : ∀ m x, P.LevelRunn V μ₀ βi xs m x → P.KappaBoundn V (P.u x) κ) :
    ∀ m x, P.LevelRunn V μ₀ βi xs m x →
      (m : ℝ) ≤ 160 * κ ^ 2 * (P.φn μ₀ xs - P.affMinn μ₀ xs V) + 2 +
        Real.logb 2 (Real.log (1 / (κ * βi))) := by
  intro m x hr
  obtain ⟨a, p, hm, ha, hp⟩ := one_level_split P hP hμ₀ hβi hβi4 hκ hκ1 hxs hS m x hr
  rw [hm]
  push_cast
  linarith

/-- **Lemma `l:level`: one stage.**  Let `0 < β_i ≤ 1/4` be the radius of the loop of a stage of
Algorithm `alg:start` on the level `V`, at the value `μ₀` of `μ`, started at `x^{(i)}`, and let
`κ ≤ θ_min^{-1/2}` bound `κ_i(Gx + a)` at every iterate `x` of the loop.  Then the loop takes at
most
`160 κ² Δ_i + 2 + log₂ log(1/(θ_min^{1/2} κ β_i))` Newton steps, where
`Δ_i = φ(x^{(i)}; μ₀) - φ(x̂_i; μ₀)` and `x̂_i` minimizes `φ(·; μ₀)` over `x^{(i)} + V`. -/
theorem one_level (P : ConicProgram X) (hP : P.Standing) {V : Submodule ℝ X} {μ₀ βi κ : ℝ}
    (hμ₀ : 0 < μ₀) (hβi : 0 < βi) (hβi4 : βi ≤ 1 / 4) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1 / Real.sqrt P.θmin) {xs : X} (hxs : P.Interior xs)
    (hS : ∀ m x, P.LevelRun V μ₀ βi xs m x → P.KappaBound V (P.u x) κ) :
    ∀ m x, P.LevelRun V μ₀ βi xs m x →
      (m : ℝ) ≤ 160 * κ ^ 2 * (P.φ μ₀ xs - P.affMin μ₀ xs V) + 2 +
        Real.logb 2 (Real.log (1 / (Real.sqrt P.θmin * κ * βi))) := by
  have hs := hP.sqrt_θmin_pos
  have hκn : 0 < Real.sqrt P.θmin * κ := mul_pos hs hκ
  have hκn1 : Real.sqrt P.θmin * κ ≤ 1 := by
    rw [le_div_iff₀ hs] at hκ1
    linarith
  intro m x hr
  have h := one_level_n P hP hμ₀ hβi hβi4 hκn hκn1 hxs
    (fun m x hr => (kappaBound_iff hP).1 (hS m x ((levelRun_iff hP).2 hr))) m x
    ((levelRun_iff hP).1 hr)
  have e : 160 * κ ^ 2 * (P.φ μ₀ xs - P.affMin μ₀ xs V) =
      160 * (Real.sqrt P.θmin * κ) ^ 2 * (P.φn μ₀ xs - P.affMinn μ₀ xs V) := by
    rw [φ_eq hP, affMin_eq hP, mul_pow, Real.sq_sqrt hP.θmin_pos.le]
    ring
  rw [e]
  exact h

/-! ### The functions `ϖ` and `ϖ_*` -/

/-- The conjugacy inequality `ϖ(r) - zr ≥ -ϖ_*(z)` for `r ≥ 0`, `0 ≤ z < 1`. -/
lemma varpi_conj {r z : ℝ} (hr : 0 ≤ r) (hz : z < 1) : -varpiStar z ≤ varpi r - z * r := by
  have ht : 0 < (1 + r) * (1 - z) := mul_pos (by linarith) (by linarith)
  have := Real.log_le_sub_one_of_pos ht
  rw [Real.log_mul (by linarith) (by linarith)] at this
  unfold varpi varpiStar
  nlinarith

/-- `ϖ` is nondecreasing on `[0, ∞)`. -/
lemma varpi_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : varpi a ≤ varpi b := by
  have hc := comparison (f := fun _ => varpi a) (g := fun s => varpi (s * 1))
    (f' := fun _ => 0) (g' := fun s => 1 - 1 / (1 + s * 1)) (a := a) (b := b)
    continuousOn_const
    (fun s hs => (hasDerivAt_varpi_line (r := 1) (t := s) (by
      nlinarith [hs.2, hs.1])).continuousAt.continuousWithinAt)
    (fun s _ => hasDerivAt_const s _)
    (fun s hs => hasDerivAt_varpi_line (by nlinarith [hs.2, hs.1]))
    (fun s hs => by
      have h1 : 0 < 1 + s * 1 := by nlinarith [hs.1]
      have h2 : 1 / (1 + s * 1) ≤ 1 := by
        rw [div_le_one h1]; nlinarith [hs.1]
      linarith)
    (by simp)
    b ⟨hab, le_rfl⟩
  simpa using hc

lemma varpi_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ varpi r := by
  have := varpi_mono le_rfl hr
  rwa [varpi_zero] at this

/-- `r²/(1 + r) ≤ 2ϖ(r)` for `r ≥ 0`. -/
lemma sq_div_le_two_varpi {r : ℝ} (hr : 0 ≤ r) : r ^ 2 / (1 + r) ≤ 2 * varpi r := by
  have hN : ∀ s ∈ Set.Icc (0 : ℝ) r, HasDerivAt (fun s : ℝ => s ^ 2 / (1 + s) - 2 * varpi (s * 1))
      ((2 * s * (1 + s) - s ^ 2) / (1 + s) ^ 2 - 2 * (1 - 1 / (1 + s * 1))) s := by
    intro s hs
    have h1 : 0 < 1 + s := by linarith [hs.1]
    have hq : HasDerivAt (fun s : ℝ => s ^ 2 / (1 + s)) ((2 * s * (1 + s) - s ^ 2) / (1 + s) ^ 2) s := by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have h3 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by
        simpa using (hasDerivAt_id s).const_add 1
      have := h2.div h3 h1.ne'
      convert this using 1
      ring
    exact hq.sub ((hasDerivAt_varpi_line (r := 1) (t := s) (by linarith)).const_mul 2)
  have hc := comparison (f := fun s : ℝ => s ^ 2 / (1 + s) - 2 * varpi (s * 1))
    (g := fun _ => 0) (f' := fun s => (2 * s * (1 + s) - s ^ 2) / (1 + s) ^ 2 -
      2 * (1 - 1 / (1 + s * 1))) (g' := fun _ => 0) (a := 0) (b := r)
    (continuousOn_of_hasDerivAt hN) continuousOn_const
    (fun s hs => hN s (Set.Ico_subset_Icc_self hs)) (fun s _ => hasDerivAt_const s _)
    (fun s hs => by
      have h1 : 0 < 1 + s := by linarith [hs.1]
      have : (2 * s * (1 + s) - s ^ 2) / (1 + s) ^ 2 - 2 * (1 - 1 / (1 + s * 1)) =
          -(s ^ 2 / (1 + s) ^ 2) := by
        field_simp; ring
      rw [this]
      have : 0 ≤ s ^ 2 / (1 + s) ^ 2 := by positivity
      linarith)
    (by simp [varpi_zero]) r ⟨hr, le_rfl⟩
  simp only [mul_one] at hc
  linarith

/-- `ϖ(r)/r²` is nonincreasing: `ϖ(b) a² ≤ ϖ(a) b²` for `0 < a ≤ b`. -/
lemma varpi_div_sq_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    varpi b * a ^ 2 ≤ varpi a * b ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hd : ∀ s ∈ Set.Icc a b, HasDerivAt (fun s : ℝ => varpi (s * 1) / s ^ 2)
      (((1 - 1 / (1 + s * 1)) * s ^ 2 - varpi (s * 1) * (2 * s)) / (s ^ 2) ^ 2) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
    have := (hasDerivAt_varpi_line (r := 1) (t := s) (by linarith)).div
      (by simpa using hasDerivAt_pow 2 s) (by positivity)
    convert this using 1
  have hc := comparison (f := fun s : ℝ => varpi (s * 1) / s ^ 2) (g := fun _ => varpi a / a ^ 2)
    (f' := fun s => ((1 - 1 / (1 + s * 1)) * s ^ 2 - varpi (s * 1) * (2 * s)) / (s ^ 2) ^ 2)
    (g' := fun _ => 0) (a := a) (b := b)
    (continuousOn_of_hasDerivAt hd) continuousOn_const
    (fun s hs => hd s (Set.Ico_subset_Icc_self hs)) (fun s _ => hasDerivAt_const s _)
    (fun s hs => by
      have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
      have hN := sq_div_le_two_varpi hs0.le
      simp only [mul_one]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have e : (1 - 1 / (1 + s)) * s ^ 2 = s * (s ^ 2 / (1 + s)) := by
        field_simp; ring
      rw [e]
      nlinarith)
    (by simp) b ⟨hab, le_rfl⟩
  simp only [mul_one] at hc
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hc
  linarith

/-! ### Lower bounds on a level -/

section LevelBounds

variable {P : ConicProgram X}

/-- Cauchy–Schwarz for the Newton form: `aᵀM(u)b ≤ θ_min ‖Ga‖_{u,2} ‖Gb‖_{u,2}`. -/
lemma mForm_le_norm2 (hP : P.Standing) {x : X} (hx : P.Interior x) (a b : X) :
    P.mForm (P.u x) a b ≤ P.θmin * (P.norm2n (P.u x) (P.Gv a) * P.norm2n (P.u x) (P.Gv b)) := by
  have hθ := hP.θmin_pos
  have hw : ∀ k, 0 ≤ P.θ k := fun k => (hP.θ_pos k).le
  have h1 : P.mForm (P.u x) a b ≤ ∑ k, P.θ k *
      localNorm (P.F k) (P.u x k) (P.G k a) * localNorm (P.F k) (P.u x k) (P.G k b) := by
    unfold mForm
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (inner_le_wNorm (hP.posDef_u hx k) _ _) (hw k)
  have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ P.θ
    (fun k => localNorm (P.F k) (P.u x k) (P.G k a))
    (fun k => localNorm (P.F k) (P.u x k) (P.G k b)) hw
  have hA : ∀ c : X, ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k c) ^ 2 =
      P.θmin * P.norm2n (P.u x) (P.Gv c) ^ 2 := fun c => by
    rw [norm2_sq hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    rfl
  rw [hA, hA, Real.sqrt_mul hθ.le, Real.sqrt_mul hθ.le,
    Real.sqrt_sq (show 0 ≤ P.norm2n (P.u x) (P.Gv a) from Real.sqrt_nonneg _),
    Real.sqrt_sq (show 0 ≤ P.norm2n (P.u x) (P.Gv b) from Real.sqrt_nonneg _)] at hcs
  have hs : Real.sqrt P.θmin * P.norm2n (P.u x) (P.Gv a) *
      (Real.sqrt P.θmin * P.norm2n (P.u x) (P.Gv b)) =
      P.θmin * (P.norm2n (P.u x) (P.Gv a) * P.norm2n (P.u x) (P.Gv b)) := by
    calc _ = (Real.sqrt P.θmin * Real.sqrt P.θmin) *
          (P.norm2n (P.u x) (P.Gv a) * P.norm2n (P.u x) (P.Gv b)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hθ.le]
  linarith

/-- The lower bound of Theorem `t:facts` (e) summed over the nodes:
`θ_min (φn(y) - φn(x)) = φ(y) - φ(x) ≥ ∇φ(x)ᵀ(y - x) + ∑_k θ_k ϖ(‖G_k(y - x)‖_{u_k})`. -/
lemma level_lower (hP : P.Standing) (μ : ℝ) {x y : X} (hx : P.Interior x) (hy : P.Interior y) :
    P.gradPhi μ x (y - x) + ∑ k, P.θ k * varpi (localNorm (P.F k) (P.u x k) (P.G k (y - x))) ≤
      (P.φn μ y - P.φn μ x) * P.θmin := by
  have hθ := hP.θmin_pos
  have hnode : ∀ k, P.θ k * P.F k (P.u x k) +
      P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k (y - x)) +
      P.θ k * varpi (localNorm (P.F k) (P.u x k) (P.G k (y - x))) ≤ P.θ k * P.F k (P.u y k) := by
    intro k
    have he : P.u x k + P.G k (y - x) = P.u y k := by rw [← u_sub_u]; abel
    have := (barrier_value_bounds (hP.cone k) (hP.barrier k) (hx k)).2 (by rw [he]; exact hy k)
    rw [he] at this
    have := mul_le_mul_of_nonneg_left this (hP.θ_pos k).le
    linarith
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hnode k
  simp only [Finset.sum_add_distrib] at hs
  unfold gradPhi φn
  rw [sub_mul, div_mul_cancel₀ _ hθ.ne', div_mul_cancel₀ _ hθ.ne', map_sub, sub_div]
  linarith

/-- The first-order condition at a minimizer on a level. -/
lemma IsLevelMinn.gradPhi_eq_zero (hP : P.Standing) {μ₀ : ℝ} {x₀ xh : X} {V : Submodule ℝ X}
    (h : P.IsLevelMinn μ₀ x₀ V xh) {d : X} (hd : d ∈ V) : P.gradPhi μ₀ xh d = 0 := by
  have hder : HasDerivAt (fun t : ℝ => P.φn μ₀ (xh + t • d)) (P.gradPhi μ₀ xh d / P.θmin) 0 :=
    (hasDerivAt_φ_line hP μ₀ h.1 d).div_const P.θmin
  have hmin : IsLocalMin (fun t : ℝ => P.φn μ₀ (xh + t • d)) 0 := by
    have hcont : Continuous fun t : ℝ => xh + t • d :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hopen := (isOpen_interior_set (P := P)).preimage hcont
    have h0 : (0 : ℝ) ∈ (fun t : ℝ => xh + t • d) ⁻¹' {x | P.Interior x} := by simpa using h.1
    filter_upwards [hopen.mem_nhds h0] with t ht
    have hmem : xh + t • d - x₀ ∈ V := by
      rw [show xh + t • d - x₀ = (xh - x₀) + t • d by abel]
      exact V.add_mem h.2.1 (V.smul_mem t hd)
    simpa using h.2.2 _ ht hmem
  rcases div_eq_zero_iff.1 (hmin.hasDerivAt_eq_zero hder) with h0 | h0
  · exact h0
  · exact absurd h0 hP.θmin_pos.ne'

/-- `κ(y)` is itself a bound for the level. -/
lemma kappaBound_kappa (hP : P.Standing) (V : Submodule ℝ X) (y : P.Y) :
    P.KappaBoundn V y (P.kappan V y) := by
  have hne : {κ | 0 ≤ κ ∧ P.KappaBoundn V y κ}.Nonempty :=
    ⟨1, zero_le_one, fun d _ => by rw [one_mul]; exact wMax_le_wTwo hP _ _⟩
  intro d hd
  have hb : 0 ≤ P.norm2n y (P.Gv d) := Real.sqrt_nonneg _
  rcases hb.lt_or_eq with hpos | hzero
  · have : P.maxNorm y (P.Gv d) / P.norm2n y (P.Gv d) ≤ P.kappan V y :=
      le_csInf hne fun κ hκ => by rw [div_le_iff₀ hpos]; exact hκ.2 d hd
    rwa [div_le_iff₀ hpos] at this
  · have h1 : P.maxNorm y (P.Gv d) ≤ P.norm2n y (P.Gv d) := wMax_le_wTwo hP _ _
    rw [← hzero] at h1 ⊢
    rw [mul_zero]
    exact h1

/-- **Lower bound after a Newton step on a level:** if the decrement of the Newton step on `V`
at `x` is `δ < 1`, then `φ(y) ≥ φ(x) - δ²(1/2 + δ/(3(1 - δ)))` on `x + V`. -/
lemma newton_lower (hP : P.Standing) {V : Submodule ℝ X} {μ : ℝ} {x d y : X}
    (hx : P.Interior x) (hd : P.IsNewtonStepOn V μ x d) (hδ : P.decrementn μ x d < 1)
    (hy : P.Interior y) (hyx : y - x ∈ V) :
    P.φn μ x - P.decrementn μ x d ^ 2 * (1 / 2 + P.decrementn μ x d / (3 * (1 - P.decrementn μ x d)))
      ≤ P.φn μ y := by
  have hθ := hP.θmin_pos
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = P.decrementn μ x d := ⟨_, rfl⟩
  rw [← hδdef] at hδ ⊢
  have hδ0 : 0 ≤ δ := hδdef ▸ Real.sqrt_nonneg _
  have hδn : δ = P.norm2n (P.u x) (P.Gv d) := hδdef.trans (decrement_eq_norm2_on hP hx hd)
  have h1δ : 0 < 1 - δ := by linarith
  have hQ : 0 ≤ 1 / 2 + δ / (3 * (1 - δ)) := by positivity
  obtain ⟨sn, hsn⟩ : ∃ sn, sn = P.norm2n (P.u x) (P.Gv (y - x)) := ⟨_, rfl⟩
  have hsn0 : 0 ≤ sn := hsn ▸ Real.sqrt_nonneg _
  have hrk : ∀ k, localNorm (P.F k) (P.u x k) (P.G k (y - x)) ≤ sn := fun k => by
    rw [hsn]; exact localNorm_le_norm2 hP (P.u x) (P.Gv (y - x)) k
  have hlow := level_lower hP μ hx hy
  obtain ⟨-, hneq⟩ := (isNewtonStepOn_iff hP hx).1 hd
  have hg : -(P.θmin * (δ * sn)) ≤ P.gradPhi μ x (y - x) := by
    have h1 := hneq (y - x) hyx
    have h2 := mForm_le_norm2 hP hx d (y - x)
    rw [← hδn, ← hsn] at h2
    linarith
  have hB : ∑ k, P.θ k * localNorm (P.F k) (P.u x k) (P.G k (y - x)) ^ 2 = P.θmin * sn ^ 2 := by
    rw [hsn, norm2_sq hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    rfl
  suffices key : -(P.θmin * (δ ^ 2 * (1 / 2 + δ / (3 * (1 - δ))))) ≤
      (P.φn μ y - P.φn μ x) * P.θmin by
    have : -(δ ^ 2 * (1 / 2 + δ / (3 * (1 - δ)))) ≤ P.φn μ y - P.φn μ x := by
      have := key
      rw [neg_le, ← neg_mul, ← le_div_iff₀ hθ] at this
      rw [neg_le]
      calc -(P.φn μ y - P.φn μ x) = -((P.φn μ y - P.φn μ x) * P.θmin) / P.θmin := by
            field_simp
        _ ≤ δ ^ 2 * (1 / 2 + δ / (3 * (1 - δ))) := by
            rw [div_le_iff₀ hθ]; linarith
    linarith
  rcases hsn0.lt_or_eq with hpos | hzero
  · -- the nodal conjugacy with `z_k = δ r_k / s`
    have hnode : ∀ k, -(P.θ k * ((δ * localNorm (P.F k) (P.u x k) (P.G k (y - x)) / sn) ^ 2 *
        (1 / 2 + δ / (3 * (1 - δ))))) ≤ P.θ k *
        (varpi (localNorm (P.F k) (P.u x k) (P.G k (y - x))) -
          δ * localNorm (P.F k) (P.u x k) (P.G k (y - x)) / sn *
            localNorm (P.F k) (P.u x k) (P.G k (y - x))) := by
      intro k
      set r := localNorm (P.F k) (P.u x k) (P.G k (y - x))
      have hr0 : 0 ≤ r := wNorm_nonneg _ _
      have hz0 : 0 ≤ δ * r / sn := by positivity
      have hzδ : δ * r / sn ≤ δ := by
        rw [div_le_iff₀ hpos]; exact mul_le_mul_of_nonneg_left (hrk k) hδ0
      have hz1 : δ * r / sn < 1 := by linarith
      have hc := varpi_conj hr0 hz1
      have hv := varpiStar_le hz0 hz1
      have hv2 : (δ * r / sn) ^ 3 / (3 * (1 - δ * r / sn)) ≤
          (δ * r / sn) ^ 2 * (δ / (3 * (1 - δ))) := by
        have h1z : 0 < 1 - δ * r / sn := by linarith
        rw [div_le_iff₀ (by positivity)]
        have : (δ * r / sn) * (3 * (1 - δ)) ≤ δ * (3 * (1 - δ * r / sn)) := by nlinarith
        have e : (δ * r / sn) ^ 2 * (δ / (3 * (1 - δ))) * (3 * (1 - δ * r / sn)) =
            (δ * r / sn) ^ 2 * (δ * (3 * (1 - δ * r / sn))) / (3 * (1 - δ)) := by ring
        rw [e, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (δ * r / sn))]
      have := mul_le_mul_of_nonneg_left (show -((δ * r / sn) ^ 2 * (1 / 2 + δ / (3 * (1 - δ)))) ≤
        varpi r - δ * r / sn * r by linarith) (hP.θ_pos k).le
      linarith
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hnode k
    have e1 : ∑ k, -(P.θ k * ((δ * localNorm (P.F k) (P.u x k) (P.G k (y - x)) / sn) ^ 2 *
        (1 / 2 + δ / (3 * (1 - δ))))) = -(P.θmin * (δ ^ 2 * (1 / 2 + δ / (3 * (1 - δ))))) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      have : ∀ k, P.θ k * ((δ * localNorm (P.F k) (P.u x k) (P.G k (y - x)) / sn) ^ 2 *
          (1 / 2 + δ / (3 * (1 - δ)))) = (δ ^ 2 * (1 / 2 + δ / (3 * (1 - δ))) / sn ^ 2) *
          (P.θ k * localNorm (P.F k) (P.u x k) (P.G k (y - x)) ^ 2) := fun k => by
        field_simp
      simp only [this]
      rw [← Finset.mul_sum, hB]
      field_simp
    have e2 : ∑ k, P.θ k * (varpi (localNorm (P.F k) (P.u x k) (P.G k (y - x))) -
        δ * localNorm (P.F k) (P.u x k) (P.G k (y - x)) / sn *
          localNorm (P.F k) (P.u x k) (P.G k (y - x))) =
        ∑ k, P.θ k * varpi (localNorm (P.F k) (P.u x k) (P.G k (y - x))) -
          P.θmin * (δ * sn) := by
      have : ∀ k, P.θ k * (varpi (localNorm (P.F k) (P.u x k) (P.G k (y - x))) -
          δ * localNorm (P.F k) (P.u x k) (P.G k (y - x)) / sn *
            localNorm (P.F k) (P.u x k) (P.G k (y - x))) =
          P.θ k * varpi (localNorm (P.F k) (P.u x k) (P.G k (y - x))) -
            δ / sn * (P.θ k * localNorm (P.F k) (P.u x k) (P.G k (y - x)) ^ 2) := fun k => by
        ring
      simp only [this, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hB]
      field_simp
    rw [e1, e2] at hsum
    linarith
  · -- `s = 0`: the step and the gradient term vanish
    have hr0 : ∀ k, localNorm (P.F k) (P.u x k) (P.G k (y - x)) = 0 := fun k =>
      le_antisymm ((hrk k).trans hzero.symm.le) (wNorm_nonneg _ _)
    simp only [hr0, varpi_zero, mul_zero, Finset.sum_const_zero, add_zero] at hlow
    rw [← hzero, mul_zero, mul_zero, neg_zero] at hg
    have : 0 ≤ P.θmin * (δ ^ 2 * (1 / 2 + δ / (3 * (1 - δ)))) := by positivity
    linarith

end LevelBounds

/-! ### Runs of Algorithm `alg:start`: the affine spaces and the ends of the levels -/

section Runs

variable {P : ConicProgram X}

lemma alg2_mem {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {βc β μ₀ : ℝ}
    {x₀ : X} : ∀ m t, P.Alg2Reachn V J βc β μ₀ x₀ m t → 1 ≤ t.1 ∧ t.2.2 - x₀ ∈ V t.1 := by
  intro m t ht
  induction ht with
  | start => exact ⟨le_rfl, by simp⟩
  | @step m i mi x x' _ hstep ih =>
    obtain ⟨d, hd, -, m', -, -, rfl⟩ := hstep
    refine ⟨ih.1, ?_⟩
    rw [show x + (1 / 2 : ℝ) ^ m' • d - x₀ = (x - x₀) + (1 / 2 : ℝ) ^ m' • d by abel]
    exact (V i).add_mem ih.2 ((V i).smul_mem _ hd.1)
  | @next m i mi x _ _ hiJ ih =>
    exact ⟨by simp, hV.2.1 i ih.1 hiJ ih.2⟩

lemma alg2_level_start {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {βc β μ₀ : ℝ}
    {x₀ : X} :
    ∀ m t, P.Alg2Reachn V J βc β μ₀ x₀ m t → t.2.1 = 0 → 2 ≤ t.1 →
      t.2.2 - x₀ ∈ V (t.1 - 1) ∧
      ∃ d, P.IsNewtonStepOn (V (t.1 - 1)) μ₀ t.2.2 d ∧ P.decrementn μ₀ t.2.2 d ≤ βc := by
  intro m t ht
  induction ht with
  | start => intro _ h; simp at h
  | step => intro h; simp at h
  | @next m i mi x hprev hdone hiJ ih =>
    intro _ _
    obtain ⟨d, hd, hdec⟩ := hdone
    refine ⟨by simpa using (alg2_mem hV m _ hprev).2, d, by simpa using hd, ?_⟩
    simpa [levelRad, hiJ] using hdec

end Runs

/-- Lemma `l:levelstart` in the normalized units of `F_θ / θ_min`. -/
theorem level_starts_n (P : ConicProgram X) (hP : P.Standing) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {xc : X}
    (hxc : P.IsCentral μ₀ xc) :
    (∀ x, P.Interior x → P.φn μ₀ x - P.φn μ₀ xc = P.bbarn xc x) ∧
    (∀ (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β : ℝ) (x₀ : X), IsHierarchy V J → 0 < βc →
      βc ≤ β → β ≤ 1 / 4 → P.Interior x₀ →
      (∀ xh, P.IsLevelMinn μ₀ x₀ (V 1) xh → P.φn μ₀ x₀ - P.φn μ₀ xh ≤ P.bbarn xc x₀) ∧
      ∀ m i x, P.Alg2Reachn V J βc β μ₀ x₀ m (i, 0, x) → 2 ≤ i →
        (∀ xh, P.IsLevelMinn μ₀ x₀ (V (i - 1)) xh → P.φn μ₀ x ≤ P.φn μ₀ xh + βc ^ 2) ∧
        ∀ xh, P.IsLevelMinn μ₀ x₀ (V i) xh → ∀ w, P.Interior w → w - x₀ ∈ V (i - 1) →
          P.φn μ₀ x - P.φn μ₀ xh ≤ P.bbarn xc w + βc ^ 2) ∧
    ∀ (V : Submodule ℝ X) (x₀ xh : X), P.IsLevelMinn μ₀ x₀ V xh →
      ∀ (x : X) (Δ : ℝ), P.Interior x → x - x₀ ∈ V → P.φn μ₀ x ≤ P.φn μ₀ xh + Δ →
        varpi (P.maxNorm (P.u xh) (P.Gv (x - xh))) ≤ P.kappan V (P.u xh) ^ 2 * Δ := by
  have hθ := hP.θmin_pos
  -- (a) the Bregman identity
  have ha : ∀ x, P.Interior x → P.φn μ₀ x - P.φn μ₀ xc = P.bbarn xc x := by
    intro x hx
    have hfoc := hxc.gradPhi_eq_zero hP (x - xc)
    unfold gradPhi at hfoc
    unfold φn bbarn bregman
    rw [eq_div_iff hθ.ne', sub_mul, div_mul_cancel₀ _ hθ.ne', div_mul_cancel₀ _ hθ.ne']
    have hu : ∀ k, P.u x k - P.u xc k = P.G k (x - xc) := fun k => u_sub_u x xc k
    simp only [hu, mul_sub, Finset.sum_sub_distrib]
    rw [map_sub, sub_div] at hfoc
    linarith
  refine ⟨ha, fun V J βc β x₀ hV hβc hβcβ hβ hx₀ => ⟨fun xh hxh => ?_, fun m i x hr hi => ?_⟩, ?_⟩
  · -- (b) on the first level
    have h1 := hxc.φn_le hP hxh.1
    have h2 := ha x₀ hx₀
    linarith
  · -- (b) at the start of the level `i ≥ 2`
    obtain ⟨hxmem, d, hd, hdec⟩ := alg2_level_start hV m _ hr rfl hi
    simp only at hxmem hd hdec
    have hx : P.Interior x :=
      (alg2_inv hP hV hβc hβcβ hβ hx₀ m _ hr).1
    have hδ0 : 0 ≤ P.decrementn μ₀ x d := Real.sqrt_nonneg _
    have hδ4 : P.decrementn μ₀ x d ≤ 1 / 4 := hdec.trans (hβcβ.trans hβ)
    have key : ∀ y, P.Interior y → y - x₀ ∈ V (i - 1) → P.φn μ₀ x ≤ P.φn μ₀ y + βc ^ 2 := by
      intro y hy hyV
      have hyx : y - x ∈ V (i - 1) := by
        rw [show y - x = (y - x₀) - (x - x₀) by abel]
        exact (V (i - 1)).sub_mem hyV hxmem
      have hl := newton_lower hP hx hd (by linarith) hy hyx
      set δ := P.decrementn μ₀ x d
      have h1δ : 0 < 1 - δ := by linarith
      have hq : δ ^ 2 * (1 / 2 + δ / (3 * (1 - δ))) ≤ βc ^ 2 := by
        have h3 : δ / (3 * (1 - δ)) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        calc δ ^ 2 * (1 / 2 + δ / (3 * (1 - δ))) ≤ δ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
          _ ≤ βc ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ hδ0 hdec 2
      linarith
    refine ⟨fun xh hxh => key xh hxh.1 hxh.2.1, fun xh hxh w hw hwV => ?_⟩
    have h1 := key w hw hwV
    have h2 := hxc.φn_le hP hxh.1
    have h3 := ha w hw
    linarith
  · -- (c) the distance to the minimizer on a level
    intro V x₀ xh hxh x Δ hx hxV hφ
    have hhV : x - xh ∈ V := by
      rw [show x - xh = (x - x₀) - (xh - x₀) by abel]
      exact V.sub_mem hxV hxh.2.1
    have hκb := kappaBound_kappa hP V (P.u xh)
    have hκ0 : 0 ≤ P.kappan V (P.u xh) :=
      le_csInf ⟨1, zero_le_one, fun d _ => by rw [one_mul]; exact wMax_le_wTwo hP _ _⟩
        fun _ h => h.1
    have hlow := level_lower hP μ₀ hxh.1 hx
    rw [hxh.gradPhi_eq_zero hP hhV, zero_add] at hlow
    have hΔ : 0 ≤ Δ := by have := hxh.2.2 x hx hxV; linarith
    obtain ⟨M, hMdef⟩ : ∃ M, M = P.maxNorm (P.u xh) (P.Gv (x - xh)) := ⟨_, rfl⟩
    rw [← hMdef]
    have hM0 : 0 ≤ M := hMdef ▸ wMax_nonneg _ _
    rcases hM0.lt_or_eq with hMpos | hMzero
    · obtain ⟨sn, hsn⟩ : ∃ sn, sn = P.norm2n (P.u xh) (P.Gv (x - xh)) := ⟨_, rfl⟩
      have hMs : M ≤ P.kappan V (P.u xh) * sn := by rw [hMdef, hsn]; exact hκb _ hhV
      set κ := P.kappan V (P.u xh)
      set R := κ * sn with hR
      have hRpos : 0 < R := lt_of_lt_of_le hMpos hMs
      have hκpos : 0 < κ := by
        rcases hκ0.lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at hR; linarith
      have hrk : ∀ k, localNorm (P.F k) (P.u xh k) (P.G k (x - xh)) ≤ R := fun k =>
        ((wNorm_le_wMax (P.H (P.u xh)) (P.Gv (x - xh)) k).trans hMdef.symm.le).trans hMs
      have hnode : ∀ k, varpi R / R ^ 2 * localNorm (P.F k) (P.u xh k) (P.G k (x - xh)) ^ 2 ≤
          varpi (localNorm (P.F k) (P.u xh k) (P.G k (x - xh))) := by
        intro k
        set r := localNorm (P.F k) (P.u xh k) (P.G k (x - xh))
        have hr0 : 0 ≤ r := wNorm_nonneg _ _
        rcases hr0.lt_or_eq with hrpos | hrzero
        · have := varpi_div_sq_anti hrpos (hrk k)
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
        · rw [← hrzero]; simp [varpi_zero]
      have hsum : P.θmin * (varpi R / κ ^ 2) ≤
          ∑ k, P.θ k * varpi (localNorm (P.F k) (P.u xh k) (P.G k (x - xh))) := by
        have hB : ∑ k, P.θ k * localNorm (P.F k) (P.u xh k) (P.G k (x - xh)) ^ 2 =
            P.θmin * sn ^ 2 := by
          rw [hsn, norm2_sq hP, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
          rfl
        have hsnpos : 0 < sn := by
          rcases le_or_gt sn 0 with h | h
          · nlinarith
          · exact h
        have hsnne : sn ≠ 0 := hsnpos.ne'
        have hκne : κ ≠ 0 := hκpos.ne'
        calc P.θmin * (varpi R / κ ^ 2) = varpi R / R ^ 2 * (P.θmin * sn ^ 2) := by
              rw [hR]; field_simp
          _ = ∑ k, P.θ k * (varpi R / R ^ 2 *
                localNorm (P.F k) (P.u xh k) (P.G k (x - xh)) ^ 2) := by
              rw [← hB, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
          _ ≤ _ := Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hnode k) (hP.θ_pos k).le
      have h1 : varpi R / κ ^ 2 ≤ Δ := by
        have : P.θmin * (varpi R / κ ^ 2) ≤ P.θmin * Δ := by nlinarith
        exact le_of_mul_le_mul_left this hθ
      have h2 : varpi M ≤ varpi R := varpi_mono hM0 hMs
      rw [div_le_iff₀ (by positivity)] at h1
      nlinarith
    · rw [← hMzero, varpi_zero]
      positivity

/-! ### Tools for Theorem `t:initial` -/

/-- **Lemma `l:levelstart`: the starting points of the stages**, with (b) for the default stages
(`stage_starts` in `Formal/Stages.lean` is (b) for any stages).  Let `u° = u(μ₀)` and
`b̄(x) = ∑_k θ_k b_k(x)`, with `b_k` the Bregman distance of `F_k` from `u°_k`.
(a) `φ(x; μ₀) - φ(x(μ₀); μ₀) = b̄(x)` for every strictly feasible `x`.
(b) In a run of Algorithm `alg:start` with `0 < β_c ≤ 1/4`, the point `x^{(i)}` at which the level
`i ≥ 2` starts satisfies `φ(x^{(i)}; μ₀) ≤ φ(x̂_{i-1}; μ₀) + θ_min β_c²`; hence `Δ_1 ≤ b̄(x₀)`, and
`Δ_i ≤ b̄(w) + θ_min β_c²` for every strictly feasible `w ∈ x₀ + V (i - 1)`.
(c) If `x̂` minimizes `φ(·; μ₀)` on `x₀ + V`, `û = Gx̂ + a`, then every strictly feasible
`x ∈ x₀ + V` with `φ(x; μ₀) ≤ φ(x̂; μ₀) + Δ` satisfies `‖G(x - x̂)‖_{û,∞} ≤ ϖ⁻¹(κ(û)² Δ)`, that is,
`ϖ(‖G(x - x̂)‖_{û,∞}) ≤ κ(û)² Δ`, `ϖ` being increasing. -/
theorem level_starts (P : ConicProgram X) (hP : P.Standing) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {xc : X}
    (hxc : P.IsCentral μ₀ xc) :
    (∀ x, P.Interior x → P.φ μ₀ x - P.φ μ₀ xc = P.bbar xc x) ∧
    (∀ (V : ℕ → Submodule ℝ X) (J : ℕ) (βc β : ℝ) (x₀ : X), IsHierarchy V J → 0 < βc →
      βc ≤ β → β ≤ 1 / 4 → P.Interior x₀ →
      (∀ xh, P.IsLevelMin μ₀ x₀ (V 1) xh → P.φ μ₀ x₀ - P.φ μ₀ xh ≤ P.bbar xc x₀) ∧
      ∀ m i x, P.Alg2Reach V J βc β μ₀ x₀ m (i, 0, x) → 2 ≤ i →
        (∀ xh, P.IsLevelMin μ₀ x₀ (V (i - 1)) xh →
          P.φ μ₀ x ≤ P.φ μ₀ xh + P.θmin * βc ^ 2) ∧
        ∀ xh, P.IsLevelMin μ₀ x₀ (V i) xh → ∀ w, P.Interior w → w - x₀ ∈ V (i - 1) →
          P.φ μ₀ x - P.φ μ₀ xh ≤ P.bbar xc w + P.θmin * βc ^ 2) ∧
    ∀ (V : Submodule ℝ X) (x₀ xh : X), P.IsLevelMin μ₀ x₀ V xh →
      ∀ (x : X) (Δ : ℝ), P.Interior x → x - x₀ ∈ V → P.φ μ₀ x ≤ P.φ μ₀ xh + Δ →
        varpi (P.maxNorm (P.u xh) (P.Gv (x - xh))) ≤ P.kappa V (P.u xh) ^ 2 * Δ := by
  have hθ := hP.θmin_pos
  obtain ⟨ha, hb, hc⟩ := level_starts_n P hP hμ₀ hxc
  refine ⟨fun x hx => ?_, fun V J βc β x₀ hV hβc hβcβ hβ hx₀ => ?_, ?_⟩
  · rw [φ_eq hP, φ_eq hP, bbar_eq hP, ← ha x hx]
    ring
  · obtain ⟨hb1, hb2⟩ := hb V J βc β x₀ hV hβc hβcβ hβ hx₀
    refine ⟨fun xh hxh => ?_, fun m i x hr hi => ?_⟩
    · have := hb1 xh ((isLevelMin_iff hP).1 hxh)
      rw [φ_eq hP, φ_eq hP, bbar_eq hP]
      nlinarith
    · obtain ⟨h1, h2⟩ := hb2 m i x ((alg2Reach_iff hP).1 hr) hi
      refine ⟨fun xh hxh => ?_, fun xh hxh w hw hwV => ?_⟩
      · have := h1 xh ((isLevelMin_iff hP).1 hxh)
        rw [φ_eq hP, φ_eq hP]
        nlinarith
      · have := h2 xh ((isLevelMin_iff hP).1 hxh) w hw hwV
        rw [φ_eq hP, φ_eq hP, bbar_eq hP]
        nlinarith
  · intro V x₀ xh hxh x Δ hx hxV hφ
    have hφn : P.φn μ₀ x ≤ P.φn μ₀ xh + Δ / P.θmin := by
      rw [φ_eq hP, φ_eq hP] at hφ
      have : P.θmin * P.φn μ₀ x ≤ P.θmin * (P.φn μ₀ xh + Δ / P.θmin) := by
        rw [mul_add, mul_div_cancel₀ _ hθ.ne']
        exact hφ
      exact le_of_mul_le_mul_left this hθ
    have h := hc V x₀ xh ((isLevelMin_iff hP).1 hxh) x (Δ / P.θmin) hx hxV hφn
    rw [kappa_eq hP, mul_pow, inv_pow, Real.sq_sqrt hθ.le]
    calc varpi (P.maxNorm (P.u xh) (P.Gv (x - xh)))
        ≤ P.kappan V (P.u xh) ^ 2 * (Δ / P.θmin) := h
      _ = P.θmin⁻¹ * P.kappan V (P.u xh) ^ 2 * Δ := by ring

section InitialTools

variable {P : ConicProgram X}

/-- The iterates of the loop on a level stay strictly feasible and in `xs + V`, and `φ`
decreases along them. -/
lemma levelRun_basic {V : Submodule ℝ X} {μ βi : ℝ} {xs : X} (hxs : P.Interior xs) :
    ∀ m x, P.LevelRunn V μ βi xs m x → P.Interior x ∧ x - xs ∈ V ∧ P.φn μ x ≤ P.φn μ xs := by
  intro m x hr
  induction hr with
  | start => exact ⟨hxs, by simp, le_rfl⟩
  | @step m x x' _ hstep ih =>
    obtain ⟨hx, hxV, hφ⟩ := ih
    obtain ⟨d, hd, -, m', hArm, -, rfl⟩ := hstep
    refine ⟨hArm.1, ?_, ?_⟩
    · rw [show x + (1 / 2 : ℝ) ^ m' • d - xs = (x - xs) + (1 / 2 : ℝ) ^ m' • d by abel]
      exact V.add_mem hxV (V.smul_mem _ hd.1)
    · have h2 := hArm.2
      have : 0 ≤ (1 / 2 : ℝ) ^ m' * P.decrementn μ x d ^ 2 / 4 := by positivity
      linarith

/-- On the zero level the loop takes no step. -/
lemma levelRun_bot {V : Submodule ℝ X} (hV : V = ⊥) {μ βi : ℝ} (hβi : 0 ≤ βi) {xs : X} :
    ∀ m x, P.LevelRunn V μ βi xs m x → m = 0 := by
  intro m x hr
  cases hr with
  | start => rfl
  | @step m' y y' _ hstep =>
    exfalso
    obtain ⟨d, hd, hrad, -⟩ := hstep
    have hd0 : d = 0 := by rw [hV] at hd; exact (Submodule.mem_bot ℝ).1 hd.1
    subst hd0
    have h0 : P.decrementn μ y 0 = 0 := by simp [decrementn, gradPhi]
    linarith

/-- Every state of a run of Algorithm `alg:start` is reached by the loop on its level, run from the
point at which the level starts. -/
lemma alg2_levelRun {V : ℕ → Submodule ℝ X} {J : ℕ} {βc β μ₀ : ℝ} {x₀ : X} :
    ∀ m t, P.Alg2Reachn V J βc β μ₀ x₀ m t → ∃ m' xs,
      P.Alg2Reachn V J βc β μ₀ x₀ m' (t.1, 0, xs) ∧
      P.LevelRunn (V t.1) μ₀ (levelRad J βc β t.1) xs t.2.1 t.2.2 ∧ m = m' + t.2.1 := by
  intro m t ht
  induction ht with
  | start => exact ⟨0, x₀, Alg2Reachn.start, LevelRunn.start, rfl⟩
  | @step m i mi x x' _ hstep ih =>
    obtain ⟨m', xs, h1, h2, h3⟩ := ih
    dsimp only at h1 h2 h3 ⊢
    exact ⟨m', xs, h1, LevelRunn.step h2 hstep, by omega⟩
  | @next m i mi x hr hdone hiJ ih =>
    exact ⟨m, x, Alg2Reachn.next hr hdone hiJ, LevelRunn.start, rfl⟩

/-- Conversely, a run of the loop on the level from a reached state is reached. -/
lemma alg2_of_levelRun {V : ℕ → Submodule ℝ X} {J : ℕ} {βc β μ₀ : ℝ} {x₀ : X} {m' i mi' : ℕ}
    {xs : X} (h : P.Alg2Reachn V J βc β μ₀ x₀ m' (i, mi', xs)) :
    ∀ p x, P.LevelRunn (V i) μ₀ (levelRad J βc β i) xs p x →
      P.Alg2Reachn V J βc β μ₀ x₀ (m' + p) (i, mi' + p, x) := by
  intro p x hr
  induction hr with
  | start => simpa using h
  | @step p x x' _ hstep ih => exact Alg2Reachn.step ih hstep

/-- The first level starts at `x₀`. -/
lemma alg2_first {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {βc β μ₀ : ℝ} {x₀ : X} :
    ∀ m t, P.Alg2Reachn V J βc β μ₀ x₀ m t → t.1 = 1 → t.2.1 = 0 → t.2.2 = x₀ := by
  intro m t ht
  induction ht with
  | start => intro _ _; rfl
  | step => intro _ h; simp at h
  | @next m i mi x hr _ _ _ =>
    intro h _
    have := (alg2_mem hV _ _ hr).1
    simp only at h this
    omega

/-- The infimum of `φ` over a level is the value at a minimizer. -/
lemma IsLevelMinn.affMin_eq {μ₀ : ℝ} {x₀ xh xs : X} {V : Submodule ℝ X}
    (h : P.IsLevelMinn μ₀ x₀ V xh) (hxs : xs - x₀ ∈ V) : P.affMinn μ₀ xs V = P.φn μ₀ xh := by
  have hmem : xh ∈ {x | P.Interior x ∧ x - xs ∈ V} := ⟨h.1, by
    rw [show xh - xs = (xh - x₀) - (xs - x₀) by abel]; exact V.sub_mem h.2.1 hxs⟩
  have hleast : IsLeast (P.φn μ₀ '' {x | P.Interior x ∧ x - xs ∈ V}) (P.φn μ₀ xh) := by
    refine ⟨⟨xh, hmem, rfl⟩, ?_⟩
    rintro _ ⟨y, ⟨hy, hyV⟩, rfl⟩
    refine h.2.2 y hy ?_
    rw [show y - x₀ = (y - xs) + (xs - x₀) by abel]
    exact V.add_mem hyV hxs
  exact hleast.csInf_eq

lemma kappaBound_one (hP : P.Standing) (V : Submodule ℝ X) (y : P.Y) : P.KappaBoundn V y 1 :=
  fun _ _ => by rw [one_mul]; exact wMax_le_wTwo hP _ _

lemma KappaBoundn.min {V : Submodule ℝ X} {y : P.Y} {κ₁ κ₂ : ℝ} (h₁ : P.KappaBoundn V y κ₁)
    (h₂ : P.KappaBoundn V y κ₂) : P.KappaBoundn V y (min κ₁ κ₂) := by
  intro d hd
  have hn : 0 ≤ P.norm2n y (P.Gv d) := Real.sqrt_nonneg _
  rw [min_mul_of_nonneg _ _ hn]
  exact le_min (h₁ d hd) (h₂ d hd)

lemma kappa_le {V : Submodule ℝ X} {y : P.Y} {κ : ℝ} (h : P.KappaBoundn V y κ) (hκ : 0 ≤ κ) :
    P.kappan V y ≤ κ :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hκ, h⟩

lemma kappa_nonneg (hP : P.Standing) (V : Submodule ℝ X) (y : P.Y) : 0 ≤ P.kappan V y :=
  le_csInf ⟨1, zero_le_one, kappaBound_one hP V y⟩ fun _ h => h.1

/-- A nonzero level carries a field with a nonzero nodal value. -/
lemma exists_node_ne (hP : P.Standing) {V : Submodule ℝ X} (hV : V ≠ ⊥) :
    ∃ d ∈ V, ∃ k, P.G k d ≠ 0 := by
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  refine ⟨d, hd, ?_⟩
  by_contra h
  push_neg at h
  exact hd0 (hP.injective d (funext h))

/-- On a nonzero level every bound for `κ_i` is at least `θ_min^{1/2}`. -/
lemma KappaBoundn.sqrt_θmin_le (hP : P.Standing) {V : Submodule ℝ X} (hV : V ≠ ⊥) {y : P.Y}
    (hy : ∀ k, y k ∈ interior (P.K k)) {κ : ℝ} (h : P.KappaBoundn V y κ) :
    Real.sqrt P.θmin ≤ κ := by
  obtain ⟨d, hd, k, hk⟩ := exists_node_ne hP hV
  have hpos : 0 < P.maxNorm y (P.Gv d) :=
    lt_of_lt_of_le (localNorm_pos (hP.barrier k) (hy k) hk) (wNorm_le_wMax (P.H y) (P.Gv d) k)
  have h2 : P.norm2n y (P.Gv d) ≤ 1 / Real.sqrt P.θmin * P.maxNorm y (P.Gv d) :=
    wTwo_le_wMax hP (P.H y) (P.Gv d)
  have h1 := h d hd
  have hs : 0 < Real.sqrt P.θmin := Real.sqrt_pos.2 hP.θmin_pos
  have hn : 0 ≤ P.norm2n y (P.Gv d) := Real.sqrt_nonneg _
  have hκ : 0 ≤ κ := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have h3 : P.maxNorm y (P.Gv d) * Real.sqrt P.θmin ≤ κ * P.maxNorm y (P.Gv d) := by
    have := h1.trans (mul_le_mul_of_nonneg_left h2 hκ)
    calc P.maxNorm y (P.Gv d) * Real.sqrt P.θmin
        ≤ κ * (1 / Real.sqrt P.θmin * P.maxNorm y (P.Gv d)) * Real.sqrt P.θmin :=
          mul_le_mul_of_nonneg_right this hs.le
      _ = κ * P.maxNorm y (P.Gv d) := by field_simp
  nlinarith

/-- **The bound on `κ_i` from a norm equivalence and an inverse inequality**, as in the discussion
of the hypotheses of Theorem `t:initial` (Section `s:initial`): if `c |w| ≤ ‖w‖_{y_k} ≤ C |w|` at
every node and `|v_k| ≤ C_I m^{1/2} (∑_j θ_j |v_j|²)^{1/2}` on the level, then `κ_i(y) ≤ (C/c) C_I
(m θ_min)^{1/2}`. -/
lemma kappaBound_of_equiv (hP : P.Standing) {V : Submodule ℝ X} {y : P.Y} {c C CI m : ℝ}
    (hc : 0 < c) (hm : 0 ≤ m)
    (hy : ∀ k w, c * ‖w‖ ≤ localNorm (P.F k) (y k) w ∧ localNorm (P.F k) (y k) w ≤ C * ‖w‖)
    (hI : ∀ d ∈ V, ∀ k, ‖P.G k d‖ ≤ CI * Real.sqrt m * Real.sqrt (∑ j, P.θ j * ‖P.G j d‖ ^ 2)) :
    P.KappaBoundn V y (C / c * CI * Real.sqrt (m * P.θmin)) := by
  intro d hd
  have hθ := hP.θmin_pos
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (∑ j, P.θ j * ‖P.G j d‖ ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hn0 : 0 ≤ P.norm2n y (P.Gv d) := Real.sqrt_nonneg _
  by_cases hz : ∀ k, P.G k d = 0
  · -- the zero field
    have hGd : P.Gv d = 0 := funext hz
    have hm0 : P.maxNorm y (P.Gv d) = 0 := by
      refine le_antisymm (wMax_le' le_rfl fun k => ?_) (wMax_nonneg _ _)
      rw [hGd]
      exact (localNorm_zero_right (P.F k) (y k)).le
    rw [hm0]
    have : 0 ≤ C / c * CI * Real.sqrt (m * P.θmin) * P.norm2n y (P.Gv d) := by
      rw [hGd]
      have : P.norm2n y 0 = 0 := by
        unfold norm2n
        simp only [Pi.zero_apply]
        simp [localNorm_zero_right]
      rw [this, mul_zero]
    exact this
  · push_neg at hz
    obtain ⟨k₀, hk₀⟩ := hz
    have hk₀' : 0 < ‖P.G k₀ d‖ := norm_pos_iff.2 hk₀
    have hcC : c ≤ C := by
      have h := (hy k₀ (P.G k₀ d)).1.trans (hy k₀ (P.G k₀ d)).2
      exact le_of_mul_le_mul_right h hk₀'
    have hC : 0 ≤ C := hc.le.trans hcC
    have hI0 : 0 < CI * Real.sqrt m * s := hs ▸ lt_of_lt_of_le hk₀' (hI d hd k₀)
    have hCIm : 0 ≤ CI * Real.sqrt m := by
      by_contra hneg
      push_neg at hneg
      nlinarith
    -- the maximum over the nodes
    have hmax : P.maxNorm y (P.Gv d) ≤ C * (CI * Real.sqrt m * s) := by
      refine wMax_le' (mul_nonneg hC hI0.le) fun k => ?_
      show localNorm (P.F k) (y k) (P.G k d) ≤ C * (CI * Real.sqrt m * s)
      exact (hy k _).2.trans (mul_le_mul_of_nonneg_left (hs ▸ hI d hd k) hC)
    -- the weighted `ℓ²` norm
    have hl2 : c * s ≤ Real.sqrt P.θmin * P.norm2n y (P.Gv d) := by
      have hb : 0 ≤ Real.sqrt P.θmin * P.norm2n y (P.Gv d) := mul_nonneg (Real.sqrt_nonneg _) hn0
      apply le_of_sq_le_sq_of_nonneg hb
      rw [mul_pow, mul_pow, Real.sq_sqrt hθ.le, norm2_sq hP, hs,
        Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (hP.θ_pos j).le (sq_nonneg _)),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := (hy j (P.G j d)).1
      have hsq : c ^ 2 * ‖P.G j d‖ ^ 2 ≤ localNorm (P.F j) (y j) (P.Gv d j) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
      have e : P.θmin * (P.θ j / P.θmin * localNorm (P.F j) (y j) (P.Gv d j) ^ 2) =
          P.θ j * localNorm (P.F j) (y j) (P.Gv d j) ^ 2 := by field_simp
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hsq (hP.θ_pos j).le]
    rw [Real.sqrt_mul hm]
    calc P.maxNorm y (P.Gv d) ≤ C * (CI * Real.sqrt m * s) := hmax
      _ = C / c * (CI * Real.sqrt m) * (c * s) := by field_simp
      _ ≤ C / c * (CI * Real.sqrt m) * (Real.sqrt P.θmin * P.norm2n y (P.Gv d)) :=
          mul_le_mul_of_nonneg_left hl2 (mul_nonneg (div_nonneg hC hc.le) hCIm)
      _ = C / c * CI * (Real.sqrt m * Real.sqrt P.θmin) * P.norm2n y (P.Gv d) := by ring

/-- **Moving the point within `1/4` in the per-node local norm costs at most the factor `16/9`
in `κ_i`** (Theorem `t:facts`(a) at each node). -/
lemma KappaBoundn.near (hP : P.Standing) {V : Submodule ℝ X} {y y' : P.Y}
    (hy : ∀ k, y k ∈ interior (P.K k)) {κ : ℝ} (hκ : 0 ≤ κ) (h : P.KappaBoundn V y κ)
    (hρ : P.maxNorm y (y' - y) < 1 / 4) : P.KappaBoundn V y' (16 / 9 * κ) := by
  intro d hd
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = P.maxNorm y (y' - y) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρdef ▸ wMax_nonneg _ _
  have hρ4 : ρ < 1 / 4 := hρdef ▸ hρ
  have hcmp := hess_cmp hP hy hρdef (by linarith)
  have h916 : (9 / 16 : ℝ) ≤ (1 - ρ) ^ 2 := by nlinarith
  have h1ρ : 0 < (1 - ρ) ^ 2 := by positivity
  have hloc : ∀ k (w : EuclideanSpace ℝ (Fin (P.N k))),
      localNorm (P.F k) (y' k) w ≤ 4 / 3 * localNorm (P.F k) (y k) w ∧
      localNorm (P.F k) (y k) w ≤ 4 / 3 * localNorm (P.F k) (y' k) w := by
    intro k w
    obtain ⟨c1, c2⟩ := hcmp k w
    have hq : 0 ≤ inner ℝ (P.H y k w) w := barrier_hess_nonneg (hP.barrier k) (hy k) w
    have e : localNorm (P.F k) (y k) w = Real.sqrt (inner ℝ (P.H y k w) w) := rfl
    have e' : localNorm (P.F k) (y' k) w = Real.sqrt (inner ℝ (P.H y' k w) w) := rfl
    have hsq : ∀ a : ℝ, 0 ≤ a → Real.sqrt ((4 / 3) ^ 2 * a) = 4 / 3 * Real.sqrt a := fun a ha => by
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
  have hmax : P.maxNorm y' (P.Gv d) ≤ 4 / 3 * P.maxNorm y (P.Gv d) :=
    wMax_le' (mul_nonneg (by norm_num) (wMax_nonneg _ _)) fun k =>
      (hloc k _).1.trans (mul_le_mul_of_nonneg_left (wNorm_le_wMax (P.H y) (P.Gv d) k)
        (by norm_num))
  have hn2 : P.norm2n y (P.Gv d) ≤ 4 / 3 * P.norm2n y' (P.Gv d) := by
    have hb : 0 ≤ 4 / 3 * P.norm2n y' (P.Gv d) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    apply le_of_sq_le_sq_of_nonneg hb
    rw [norm2_sq hP, mul_pow, norm2_sq hP, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h0 : 0 ≤ localNorm (P.F k) (y k) (P.Gv d k) := Real.sqrt_nonneg _
    have hsq : localNorm (P.F k) (y k) (P.Gv d k) ^ 2 ≤
        (4 / 3) ^ 2 * localNorm (P.F k) (y' k) (P.Gv d k) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ h0 (hloc k _).2 2
    have hw : 0 ≤ P.θ k / P.θmin := div_nonneg (hP.θ_pos k).le hP.θmin_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hsq hw]
  have hn0 : 0 ≤ P.norm2n y (P.Gv d) := Real.sqrt_nonneg _
  calc P.maxNorm y' (P.Gv d) ≤ 4 / 3 * P.maxNorm y (P.Gv d) := hmax
    _ ≤ 4 / 3 * (κ * P.norm2n y (P.Gv d)) := mul_le_mul_of_nonneg_left (h d hd) (by norm_num)
    _ ≤ 4 / 3 * (κ * (4 / 3 * P.norm2n y' (P.Gv d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn2 hκ) (by norm_num)
    _ = 16 / 9 * κ * P.norm2n y' (P.Gv d) := by ring

end InitialTools

end ConicProgram

/-! ### Barrier facts on compact sets (for `multigrid_initial_phase_euclid`) -/

section BarrierTools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → ℝ} {ϑ : ℝ}

lemma varpi_quarter : 1 / 50 < varpi (1 / 4) := by
  have := ConicProgram.sq_div_le_two_varpi (r := 1 / 4) (by norm_num)
  norm_num at this
  linarith

/-- `ϖ_*(r) ≤ r²` for `0 ≤ r ≤ 1/2`. -/
lemma varpiStar_le_sq {r : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) : varpiStar r ≤ r ^ 2 := by
  have h := varpiStar_le hr (by linarith)
  have h3 : r ^ 3 / (3 * (1 - r)) ≤ r ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) hr]
  linarith

/-- The Bregman distance of a barrier is nonnegative. -/
lemma bregman_nonneg (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {y₀ y : E}
    (hy₀ : y₀ ∈ interior K) (hy : y ∈ interior K) : 0 ≤ bregman F y₀ y := by
  have e : y₀ + (y - y₀) = y := by abel
  have h := (barrier_value_bounds hK hF hy₀ (v := y - y₀)).2 (by rw [e]; exact hy)
  rw [e] at h
  have := ConicProgram.varpi_nonneg (wNorm_nonneg (hessOp F y₀) (y - y₀))
  unfold bregman
  unfold localNorm at h
  linarith

/-- If `‖y - y₀‖_{y₀} ≤ 1/2`, then `y ∈ int K` and `b(y) ≤ ‖y - y₀‖²_{y₀}` (Theorem `t:facts`(a),
(e)). -/
lemma bregman_le_sq (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {y₀ y : E}
    (hy₀ : y₀ ∈ interior K) (hr : localNorm F y₀ (y - y₀) ≤ 1 / 2) :
    y ∈ interior K ∧ bregman F y₀ y ≤ localNorm F y₀ (y - y₀) ^ 2 := by
  have e : y₀ + (y - y₀) = y := by abel
  have hr1 : localNorm F y₀ (y - y₀) < 1 := by linarith
  have hin := (barrier_dikin hK hF hy₀ hr1).1
  rw [e] at hin
  refine ⟨hin, ?_⟩
  have h := (barrier_value_bounds hK hF hy₀ (v := y - y₀)).1 hr1
  rw [e] at h
  have := varpiStar_le_sq (wNorm_nonneg (hessOp F y₀) (y - y₀)) hr
  unfold bregman
  unfold localNorm at h this ⊢
  linarith

/-- **Norm equivalence on a compact set:** on a compact `S ⊆ int K` the local norms of a
barrier are uniformly equivalent to the norm of `E`. -/
theorem exists_localNorm_equiv (hF : IsLHSCBarrier K F ϑ) {S : Set E} (hS : IsCompact S)
    (hSK : S ⊆ interior K) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ y ∈ S, ∀ w, c * ‖w‖ ≤ localNorm F y w ∧ localNorm F y w ≤ C * ‖w‖ := by
  set T := S ×ˢ Metric.sphere (0 : E) 1 with hTdef
  have hT : IsCompact T := hS.prod (isCompact_sphere 0 1)
  have hcont : ContinuousOn (fun p : E × E => hess F p.1 p.2) T := by
    have h1 : ContinuousOn (fun p : E × E => hessOp F p.1) T :=
      (continuousOn_hessOp isOpen_interior hF.contDiff).comp continuous_fst.continuousOn
        fun p hp => hSK hp.1
    exact (h1.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  have hscale : ∀ y w, w ≠ 0 → hess F y w = ‖w‖ ^ 2 * hess F y (‖w‖⁻¹ • w) := by
    intro y w hw
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    simp only [hess, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hmemT : ∀ y ∈ S, ∀ w : E, w ≠ 0 → (y, ‖w‖⁻¹ • w) ∈ T := fun y hy w hw =>
    ⟨hy, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)⟩
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · refine ⟨1, 0, one_pos, le_rfl, fun y hy w => ?_⟩
    rcases eq_or_ne w 0 with rfl | hw
    · simp [localNorm_zero_right]
    · have := hmemT y hy w hw
      rw [hTe] at this
      exact absurd this (Set.notMem_empty _)
  · obtain ⟨p₀, hp₀, hmin⟩ := hT.exists_isMinOn hTne hcont
    obtain ⟨p₁, hp₁, hmax⟩ := hT.exists_isMaxOn hTne hcont
    have hp₀ne : p₀.2 ≠ 0 := by
      intro h
      have := mem_sphere_zero_iff_norm.1 hp₀.2
      rw [h, norm_zero] at this
      norm_num at this
    have hm0 : 0 < hess F p₀.1 p₀.2 := barrier_hess_pos hF (hSK hp₀.1) hp₀ne
    refine ⟨Real.sqrt (hess F p₀.1 p₀.2), Real.sqrt (hess F p₁.1 p₁.2), Real.sqrt_pos.2 hm0,
      Real.sqrt_nonneg _, fun y hy w => ?_⟩
    rcases eq_or_ne w 0 with rfl | hw
    · simp [localNorm_zero_right]
    · have hm := hmemT y hy w hw
      have h1 : hess F p₀.1 p₀.2 ≤ hess F y (‖w‖⁻¹ • w) := isMinOn_iff.1 hmin _ hm
      have h2 : hess F y (‖w‖⁻¹ • w) ≤ hess F p₁.1 p₁.2 := isMaxOn_iff.1 hmax _ hm
      have hnw : 0 ≤ ‖w‖ := norm_nonneg w
      rw [localNorm_eq_sqrt_hess, hscale y w hw, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnw]
      constructor
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hnw
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) hnw

/-- The Bregman distance of a barrier is bounded on a compact subset of `int K × int K`. -/
theorem exists_bregman_bound (hF : IsLHSCBarrier K F ϑ) {S₀ S₁ : Set E} (hS₀ : IsCompact S₀)
    (hS₀K : S₀ ⊆ interior K) (hS₁ : IsCompact S₁) (hS₁K : S₁ ⊆ interior K) :
    ∃ B, ∀ y₀ ∈ S₀, ∀ y ∈ S₁, bregman F y₀ y ≤ B := by
  have hcF : ContinuousOn F (interior K) := hF.contDiff.continuousOn
  have hcg : ContinuousOn (gradient F) (interior K) :=
    continuousOn_gradient isOpen_interior hF.contDiff
  have hc : ContinuousOn (fun p : E × E => bregman F p.1 p.2) (S₀ ×ˢ S₁) := by
    unfold bregman
    have h1 : ContinuousOn (fun p : E × E => F p.2) (S₀ ×ˢ S₁) :=
      hcF.comp continuous_snd.continuousOn fun p hp => hS₁K hp.2
    have h2 : ContinuousOn (fun p : E × E => F p.1) (S₀ ×ˢ S₁) :=
      hcF.comp continuous_fst.continuousOn fun p hp => hS₀K hp.1
    have h3 : ContinuousOn (fun p : E × E => gradient F p.1) (S₀ ×ˢ S₁) :=
      hcg.comp continuous_fst.continuousOn fun p hp => hS₀K hp.1
    exact (h1.sub h2).sub (h3.inner (continuous_snd.sub continuous_fst).continuousOn)
  obtain ⟨B, hB⟩ := (hS₀.prod hS₁).exists_bound_of_continuousOn hc
  refine ⟨B, fun y₀ hy₀ y hy => (le_abs_self _).trans ?_⟩
  have := hB (y₀, y) ⟨hy₀, hy⟩
  rwa [Real.norm_eq_abs] at this

end BarrierTools

set_option maxHeartbeats 400000 in
/-- `multigrid_initial_phase_euclid` in the normalized units of `F_θ / θ_min`. -/
theorem multigrid_initial_phase_euclid_n {N₀ : ℕ} (K0 : Set (EuclideanSpace ℝ (Fin N₀)))
    (F0 : EuclideanSpace ℝ (Fin N₀) → ℝ) (ϑ0 : ℝ) (Kc Kc' : Set (EuclideanSpace ℝ (Fin N₀)))
    (hKc : IsCompact Kc) (hKc' : IsCompact Kc') (hKcK : Kc ⊆ interior K0)
    (hKc'K : Kc' ⊆ interior K0) {cK CK CI CA ρ : ℝ} (hcK : 0 < cK)
    (hnorm : ∀ y ∈ Kc, ∀ w, cK * ‖w‖ ≤ localNorm F0 y w ∧ localNorm F0 y w ≤ CK * ‖w‖)
    (mdim : ℕ → ℕ) (hm : StrictMono mdim) (hρ : ∀ i, (mdim (i + 1) : ℝ) ≤ ρ * mdim i) (i₀ : ℕ)
    (hi₀1 : 1 ≤ i₀)
    (hi₀ : (CK ^ 2 * CI * CA / cK) ^ 2 * ρ / mdim i₀ ≤ 1 / 100 ∧ CK * CA / mdim i₀ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ (dX n : ℕ) (θ : Fin n → ℝ)
      (G : Fin n → EuclideanSpace ℝ (Fin dX) →L[ℝ] EuclideanSpace ℝ (Fin N₀))
      (a : Fin n → EuclideanSpace ℝ (Fin N₀)) (c : EuclideanSpace ℝ (Fin dX) →L[ℝ] ℝ),
      let P := ConicProgram.uniform (EuclideanSpace ℝ (Fin dX)) n N₀ K0 F0 ϑ0 θ G a c
      P.Standing →
      ∀ (V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin dX))) (J : ℕ), IsHierarchy V J →
      (∀ i, 1 ≤ i → i ≤ J → Module.finrank ℝ (V i) = mdim i) →
      ∀ (x₀ xc : EuclideanSpace ℝ (Fin dX)) (μ₀ βc β : ℝ), 0 < μ₀ → P.Interior x₀ →
      P.IsCentral μ₀ xc → 0 < βc → βc ≤ β → β ≤ 1 / 4 → βc ≤ 1 / 10 →
      -- (H1)
      (∀ k, P.u xc k ∈ Kc) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ xh, P.IsLevelMinn μ₀ x₀ (V i) xh → ∀ k, P.u xh k ∈ Kc) →
      -- (H2)
      (∀ i, 1 ≤ i → i ≤ J → ∀ d ∈ V i, ∀ k,
        ‖P.G k d‖ ≤ CI * Real.sqrt (mdim i) * Real.sqrt (∑ j, θ j * ‖P.G j d‖ ^ 2)) →
      -- (H3)
      (∀ i, 1 ≤ i → i ≤ J → ∃ w, w - x₀ ∈ V i ∧ ∀ k, ‖P.u w k - P.u xc k‖ ≤ CA / mdim i) →
      -- (H4)
      (∀ m i mi x, P.Alg2Reachn V J βc β μ₀ x₀ m (i, mi, x) → i ≤ i₀ → ∀ k, P.u x k ∈ Kc') →
      (∀ m i mi x, P.Alg2Reachn V J βc β μ₀ x₀ m (i, mi, x) → i₀ < i →
        (mi : ℝ) ≤ 12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc))) ∧
      (∀ m i mi x, P.Alg2Reachn V J βc β μ₀ x₀ m (i, mi, x) → i ≤ i₀ →
        (mi : ℝ) ≤ C + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc))) ∧
      ∀ m t, P.Alg2Reachn V J βc β μ₀ x₀ m t →
        (m : ℝ) ≤ i₀ * C + J * (12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc))) := by
  open ConicProgram in
  by_cases hbar : IsRegularCone K0 ∧ IsLHSCBarrier K0 F0 ϑ0
  swap
  · refine ⟨0, fun dX n θ G a c => ?_⟩
    intro P hP
    exact (hbar ⟨hP.cone ⟨0, hP.pos⟩, hP.barrier ⟨0, hP.pos⟩⟩).elim
  obtain ⟨hK0, hF0⟩ := hbar
  -- the constants of the compact sets
  obtain ⟨c', C', hc', hC', hequiv'⟩ := exists_localNorm_equiv hF0 hKc' hKc'K
  obtain ⟨B, hB⟩ := exists_bregman_bound hF0 hKc hKcK hKc' hKc'K
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ,
      Cs = 160 * ((C' / c') ^ 2 * CI ^ 2 * mdim i₀ * max B 0 + 1 / 100) + 2 := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by
    have : 0 ≤ (C' / c') ^ 2 * CI ^ 2 * mdim i₀ * max B 0 := mul_nonneg (by positivity) hB0
    rw [hCs]; linarith
  refine ⟨Cs, ?_⟩
  intro dX n θ G a c P hP V J hV hdim x₀ xc μ₀ βc β hμ₀ hx₀ hxc hβc hβcβ hβ hβc10 hH1a hH1b hH2
    hH3 hH4
  have hθ := hP.θmin_pos
  have hsθ : 0 < Real.sqrt P.θmin := Real.sqrt_pos.2 hθ
  have hsθ1 : Real.sqrt P.θmin ≤ 1 :=
    (Real.sqrt_le_sqrt hP.θmin_le_one).trans_eq Real.sqrt_one
  have hβc4 : βc ≤ 1 / 4 := hβcβ.trans hβ
  have hβc2 : βc ^ 2 ≤ 1 / 100 := by nlinarith
  -- the logarithmic term
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc)) := ⟨_, rfl⟩
  rw [← hL]
  have hrad : ∀ i, βc ≤ levelRad J βc β i ∧ levelRad J βc β i ≤ 1 / 4 := by
    intro i
    unfold levelRad
    split_ifs
    · exact ⟨le_rfl, hβc4⟩
    · exact ⟨hβcβ, hβ⟩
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
    exact Real.logb_nonneg (by norm_num) (by rw [one_mul]; exact one_le_log_inv (by norm_num) le_rfl)
  -- the dimensions
  have hmpos : ∀ i, 1 ≤ i → (0 : ℝ) < mdim i := fun i hi => by
    have : i ≤ mdim i := hm.id_le i
    exact_mod_cast (show 0 < mdim i by omega)
  have hρ0 : 0 ≤ ρ := by
    by_contra h
    push_neg at h
    have h1 := hρ i₀
    have h2 : ρ * mdim i₀ < 0 := mul_neg_of_neg_of_pos h (hmpos i₀ hi₀1)
    have h3 : (0 : ℝ) ≤ mdim (i₀ + 1) := Nat.cast_nonneg _
    linarith
  obtain ⟨-, hlb, hlc⟩ := level_starts_n P hP hμ₀ hxc
  obtain ⟨hlb1, hlb2⟩ := hlb V J βc β x₀ hV hβc hβcβ hβ hx₀
  /- The levels `i ≤ i₀`. -/
  have hlow : ∀ m i mi x, P.Alg2Reachn V J βc β μ₀ x₀ m (i, mi, x) → i ≤ i₀ →
      (mi : ℝ) ≤ Cs + L := by
    intro m i mi x hr hii₀
    obtain ⟨m', xs, hstart, hrun, -⟩ := alg2_levelRun m _ hr
    dsimp only at hstart hrun
    obtain ⟨hxs, hi1, hiJ, -⟩ := alg2_inv hP hV hβc hβcβ hβ hx₀ m' _ hstart
    dsimp only at hxs hi1 hiJ
    have hxsV : xs - x₀ ∈ V i := (alg2_mem hV m' _ hstart).2
    have hβi := hrad i
    by_cases hVi : V i = ⊥
    · have := levelRun_bot hVi (hβc.le.trans hβi.1) mi x hrun
      subst this
      rw [Nat.cast_zero]
      linarith
    -- the iterates of the level have their nodal values in `𝒦'`
    have hiter : ∀ p y, P.LevelRunn (V i) μ₀ (levelRad J βc β i) xs p y → ∀ k, P.u y k ∈ Kc' :=
      fun p y hp k => hH4 _ _ _ _ (alg2_of_levelRun hstart p y hp) hii₀ k
    obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : ℝ, κ₂ = C' / c' * CI * Real.sqrt (mdim i * P.θmin) := ⟨_, rfl⟩
    have hS : ∀ p y, P.LevelRunn (V i) μ₀ (levelRad J βc β i) xs p y →
        P.KappaBoundn (V i) (P.u y) (min 1 κ₂) := by
      intro p y hp
      refine (kappaBound_one hP _ _).min ?_
      rw [hκ₂]
      exact kappaBound_of_equiv hP hc' (Nat.cast_nonneg _)
        (fun k w => hequiv' _ (hiter p y hp k) w) (hH2 i hi1 hiJ)
    have hκge : Real.sqrt P.θmin ≤ min 1 κ₂ :=
      (hS 0 xs LevelRunn.start).sqrt_θmin_le hP hVi hxs
    have hκpos : 0 < min 1 κ₂ := lt_of_lt_of_le hsθ hκge
    obtain ⟨xh, hxh⟩ := exists_levelMin hP hμ₀ hx₀ (V i)
    replace hxh := (isLevelMin_iff hP).1 hxh
    obtain ⟨a', p', hmi, ha', hp'⟩ := one_level_split P hP hμ₀ (lt_of_lt_of_le hβc hβi.1)
      hβi.2 hκpos (min_le_left _ _) hxs hS mi x hrun
    rw [hxh.affMin_eq hxsV] at ha'
    -- the gap `Δ_i ≤ B/θ_min + β_c²`, with `w = x₀` in Lemma `l:levelstart`(b)
    have hΔ : P.φn μ₀ xs - P.φn μ₀ xh ≤ max B 0 / P.θmin + βc ^ 2 := by
      have hb : P.bbarn xc x₀ ≤ max B 0 / P.θmin := by
        unfold bbarn
        apply div_le_div_of_nonneg_right _ hθ.le
        calc ∑ k, P.θ k * bregman (P.F k) (P.u xc k) (P.u x₀ k) ≤ ∑ k, P.θ k * max B 0 :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                ((hB _ (hH1a k) _ (hH4 0 1 0 x₀ Alg2Reachn.start hi₀1 k)).trans
                  (le_max_left _ _)) (hP.θ_pos k).le
          _ = max B 0 := by rw [← Finset.sum_mul, hP.θ_sum, one_mul]
      rcases (show i = 1 ∨ 2 ≤ i by omega) with h1 | h2
      · subst h1
        have hxs0 : xs = x₀ := alg2_first hV m' _ hstart rfl rfl
        subst hxs0
        have := hlb1 xh hxh
        nlinarith [sq_nonneg βc]
      · have := (hlb2 m' i xs hstart h2).2 xh hxh x₀ hx₀ (by simp)
        linarith
    have hΔ0 : 0 ≤ P.φn μ₀ xs - P.φn μ₀ xh := sub_nonneg.2 (hxh.2.2 xs hxs hxsV)
    have hκ₂sq : κ₂ ^ 2 = (C' / c') ^ 2 * CI ^ 2 * (mdim i * P.θmin) := by
      rw [hκ₂, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hmi_le : (mdim i : ℝ) ≤ mdim i₀ := Nat.cast_le.2 (hm.monotone hii₀)
    have key : (min 1 κ₂) ^ 2 * (P.φn μ₀ xs - P.φn μ₀ xh) ≤
        (C' / c') ^ 2 * CI ^ 2 * mdim i₀ * max B 0 + 1 / 100 := by
      obtain ⟨κ, hκdef⟩ : ∃ κ, κ = min 1 κ₂ := ⟨_, rfl⟩
      rw [← hκdef]
      have hκ0 : 0 ≤ κ := hκdef ▸ hκpos.le
      have hk2 : κ ^ 2 ≤ κ₂ ^ 2 := pow_le_pow_left₀ hκ0 (hκdef ▸ min_le_right _ _) 2
      have hk1 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ0 (hκdef ▸ min_le_left _ _)
      have e1 : κ ^ 2 * (P.φn μ₀ xs - P.φn μ₀ xh) ≤ κ ^ 2 * (max B 0 / P.θmin + βc ^ 2) :=
        mul_le_mul_of_nonneg_left hΔ (sq_nonneg κ)
      have e2 : κ ^ 2 * (max B 0 / P.θmin) ≤ κ₂ ^ 2 * (max B 0 / P.θmin) :=
        mul_le_mul_of_nonneg_right hk2 (div_nonneg hB0 hθ.le)
      have e3 : κ₂ ^ 2 * (max B 0 / P.θmin) = (C' / c') ^ 2 * CI ^ 2 * mdim i * max B 0 := by
        rw [hκ₂sq]; field_simp
      have e4 : (C' / c') ^ 2 * CI ^ 2 * mdim i * max B 0 ≤
          (C' / c') ^ 2 * CI ^ 2 * mdim i₀ * max B 0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmi_le (by positivity)) hB0
      have e5 : κ ^ 2 * βc ^ 2 ≤ 1 / 100 := by
        have := mul_le_mul_of_nonneg_right hk1 (sq_nonneg βc)
        linarith
      linarith
    have hlg := hlog (min 1 κ₂) _ hκge (min_le_left _ _) hβi.1 hβi.2
    rw [hmi]
    push_cast
    rw [hCs]
    linarith
  /- The levels `i > i₀`. -/
  have hhigh : ∀ m i mi x, P.Alg2Reachn V J βc β μ₀ x₀ m (i, mi, x) → i₀ < i →
      (mi : ℝ) ≤ 12 + L := by
    intro m i mi x hr hii₀
    obtain ⟨m', xs, hstart, hrun, -⟩ := alg2_levelRun m _ hr
    dsimp only at hstart hrun
    obtain ⟨hxs, hi1, hiJ, -⟩ := alg2_inv hP hV hβc hβcβ hβ hx₀ m' _ hstart
    dsimp only at hxs hi1 hiJ
    have hxsV : xs - x₀ ∈ V i := (alg2_mem hV m' _ hstart).2
    have hβi := hrad i
    by_cases hVi : V i = ⊥
    · have := levelRun_bot hVi (hβc.le.trans hβi.1) mi x hrun
      subst this
      rw [Nat.cast_zero]
      linarith
    have hi2 : 2 ≤ i := by omega
    obtain ⟨xh, hxh⟩ := exists_levelMin hP hμ₀ hx₀ (V i)
    replace hxh := (isLevelMin_iff hP).1 hxh
    have hû : ∀ k, P.u xh k ∈ Kc := hH1b i hi1 hiJ xh hxh
    -- `C_𝒦 > 0`
    obtain ⟨d₀, hd₀, k₀, hk₀⟩ := exists_node_ne hP hVi
    have hCK : cK ≤ CK := by
      have h := hnorm _ (hû k₀) (P.G k₀ d₀)
      exact le_of_mul_le_mul_right (h.1.trans h.2) (norm_pos_iff.2 hk₀)
    have hCKpos : 0 < CK := lt_of_lt_of_le hcK hCK
    -- the bound `κ̂_i ≤ (C_𝒦/c_𝒦) C_I (m_i θ_min)^{1/2}` at the minimizer
    obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : ℝ, κ₁ = CK / cK * CI * Real.sqrt (mdim i * P.θmin) := ⟨_, rfl⟩
    have hKb : P.KappaBoundn (V i) (P.u xh) (min 1 κ₁) := by
      refine (kappaBound_one hP _ _).min ?_
      rw [hκ₁]
      exact kappaBound_of_equiv hP hcK (Nat.cast_nonneg _) (fun k w => hnorm _ (hû k) w)
        (hH2 i hi1 hiJ)
    obtain ⟨κh, hκhdef⟩ : ∃ κh, κh = min 1 κ₁ := ⟨_, rfl⟩
    rw [← hκhdef] at hKb
    have hκhge : Real.sqrt P.θmin ≤ κh := hKb.sqrt_θmin_le hP hVi hxh.1
    have hκh0 : 0 < κh := lt_of_lt_of_le hsθ hκhge
    have hκh1 : κh ≤ 1 := hκhdef ▸ min_le_left _ _
    have hκhκ₁ : κh ≤ κ₁ := hκhdef ▸ min_le_right _ _
    have hkappa : P.kappan (V i) (P.u xh) ≤ κh := kappa_le hKb hκh0.le
    -- the point `w` of (H3) on the level `i - 1`
    obtain ⟨w, hwV, hw⟩ := hH3 (i - 1) (by omega) (by omega)
    have hmi1 : (mdim i₀ : ℝ) ≤ mdim (i - 1) := Nat.cast_le.2 (hm.monotone (by omega))
    have hmi₀pos := hmpos i₀ hi₀1
    have hmpos' : (0 : ℝ) < mdim (i - 1) := lt_of_lt_of_le hmi₀pos hmi1
    have hCA : 0 ≤ CA := by
      have h : 0 ≤ CA / mdim (i - 1) := (norm_nonneg _).trans (hw ⟨0, hP.pos⟩)
      have := mul_nonneg h hmpos'.le
      rwa [div_mul_cancel₀ _ hmpos'.ne'] at this
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = CK * CA / mdim (i - 1) := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := hR ▸ div_nonneg (mul_nonneg hCKpos.le hCA) hmpos'.le
    have hR2 : R ≤ 1 / 2 := by
      rw [hR]
      exact (div_le_div_of_nonneg_left (mul_nonneg hCKpos.le hCA) hmi₀pos hmi1).trans hi₀.2
    have hrk : ∀ k, localNorm F0 (P.u xc k) (P.u w k - P.u xc k) ≤ R := by
      intro k
      calc localNorm F0 (P.u xc k) (P.u w k - P.u xc k) ≤ CK * ‖P.u w k - P.u xc k‖ :=
            (hnorm _ (hH1a k) _).2
        _ ≤ CK * (CA / mdim (i - 1)) := mul_le_mul_of_nonneg_left (hw k) hCKpos.le
        _ = R := by rw [hR]; ring
    have hwk : ∀ k, P.u w k ∈ interior K0 ∧ bregman F0 (P.u xc k) (P.u w k) ≤ R ^ 2 := by
      intro k
      obtain ⟨h1, h2⟩ := bregman_le_sq hK0 hF0 (hxc.1 k) ((hrk k).trans hR2)
      exact ⟨h1, h2.trans (pow_le_pow_left₀ (wNorm_nonneg _ _) (hrk k) 2)⟩
    have hwint : P.Interior w := fun k => (hwk k).1
    have hbw : P.bbarn xc w ≤ R ^ 2 / P.θmin := by
      unfold bbarn
      apply div_le_div_of_nonneg_right _ hθ.le
      calc ∑ k, P.θ k * bregman (P.F k) (P.u xc k) (P.u w k) ≤ ∑ k, P.θ k * R ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hwk k).2 (hP.θ_pos k).le
        _ = R ^ 2 := by rw [← Finset.sum_mul, hP.θ_sum, one_mul]
    have hbw0 : 0 ≤ P.bbarn xc w := by
      unfold bbarn
      exact div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hP.θ_pos k).le
        (bregman_nonneg hK0 hF0 (hxc.1 k) (hwk k).1)) hθ.le
    have hΔ : P.φn μ₀ xs - P.φn μ₀ xh ≤ P.bbarn xc w + βc ^ 2 :=
      (hlb2 m' i xs hstart hi2).2 xh hxh w hwint (by simpa using hwV)
    have hΔ0 : 0 ≤ P.φn μ₀ xs - P.φn μ₀ xh := sub_nonneg.2 (hxh.2.2 xs hxs hxsV)
    -- `κ̂_i² Δ_i ≤ C̄ρ/m_{i-1} + β_c² ≤ 1/50`
    have hκ₁sq : κ₁ ^ 2 = (CK / cK) ^ 2 * CI ^ 2 * (mdim i * P.θmin) := by
      rw [hκ₁, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hρi : (mdim i : ℝ) ≤ ρ * mdim (i - 1) := by
      have := hρ (i - 1)
      rwa [show i - 1 + 1 = i by omega] at this
    have hCbar : (CK / cK) ^ 2 * CI ^ 2 * (mdim i * P.θmin) * (R ^ 2 / P.θmin) ≤ 1 / 100 := by
      have e : (CK / cK) ^ 2 * CI ^ 2 * (mdim i * P.θmin) * (R ^ 2 / P.θmin) =
          (CK ^ 2 * CI * CA / cK) ^ 2 * mdim i / (mdim (i - 1) : ℝ) ^ 2 := by
        rw [hR]; field_simp
      rw [e]
      have hC0 : 0 ≤ (CK ^ 2 * CI * CA / cK) ^ 2 := sq_nonneg _
      calc (CK ^ 2 * CI * CA / cK) ^ 2 * mdim i / (mdim (i - 1) : ℝ) ^ 2
          ≤ (CK ^ 2 * CI * CA / cK) ^ 2 * (ρ * mdim (i - 1)) / (mdim (i - 1) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρi hC0) (sq_nonneg _)
        _ = (CK ^ 2 * CI * CA / cK) ^ 2 * ρ / mdim (i - 1) := by field_simp
        _ ≤ (CK ^ 2 * CI * CA / cK) ^ 2 * ρ / mdim i₀ :=
            div_le_div_of_nonneg_left (mul_nonneg hC0 hρ0) hmi₀pos hmi1
        _ ≤ 1 / 100 := hi₀.1
    have hfinal : κh ^ 2 * (P.φn μ₀ xs - P.φn μ₀ xh) ≤ 1 / 50 := by
      have hk2 : κh ^ 2 ≤ κ₁ ^ 2 := pow_le_pow_left₀ hκh0.le hκhκ₁ 2
      have hk1 : κh ^ 2 ≤ 1 := pow_le_one₀ hκh0.le hκh1
      have e1 : κh ^ 2 * (P.φn μ₀ xs - P.φn μ₀ xh) ≤ κh ^ 2 * (P.bbarn xc w + βc ^ 2) :=
        mul_le_mul_of_nonneg_left hΔ (sq_nonneg _)
      have e2 : κh ^ 2 * P.bbarn xc w ≤ κ₁ ^ 2 * (R ^ 2 / P.θmin) :=
        mul_le_mul hk2 hbw hbw0 (sq_nonneg _)
      have e3 : κh ^ 2 * βc ^ 2 ≤ 1 / 100 := by
        have := mul_le_mul_of_nonneg_right hk1 (sq_nonneg βc)
        linarith
      rw [hκ₁sq] at e2
      linarith
    -- every iterate of the level is within per-node distance `1/4` of `x̂_i`
    have hnear : ∀ p y, P.LevelRunn (V i) μ₀ (levelRad J βc β i) xs p y →
        P.maxNorm (P.u xh) (P.u y - P.u xh) < 1 / 4 := by
      intro p y hp
      obtain ⟨hy, hyV, hyφ⟩ := levelRun_basic hxs p y hp
      have hyV0 : y - x₀ ∈ V i := by
        rw [show y - x₀ = (y - xs) + (xs - x₀) by abel]
        exact (V i).add_mem hyV hxsV
      have hv := hlc (V i) x₀ xh hxh y (P.φn μ₀ xs - P.φn μ₀ xh) hy hyV0 (by linarith)
      have e : P.u y - P.u xh = P.Gv (y - xh) := funext fun k => u_sub_u y xh k
      rw [e]
      by_contra hcon
      push_neg at hcon
      have h1 := varpi_mono (by norm_num) hcon
      have h2 : P.kappan (V i) (P.u xh) ^ 2 * (P.φn μ₀ xs - P.φn μ₀ xh) ≤
          κh ^ 2 * (P.φn μ₀ xs - P.φn μ₀ xh) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (kappa_nonneg hP _ _) hkappa 2) hΔ0
      linarith [varpi_quarter]
    have hS : ∀ p y, P.LevelRunn (V i) μ₀ (levelRad J βc β i) xs p y →
        P.KappaBoundn (V i) (P.u y) (min 1 (16 / 9 * κh)) := fun p y hp =>
      (kappaBound_one hP _ _).min (hKb.near hP hxh.1 hκh0.le (hnear p y hp))
    have hκge : Real.sqrt P.θmin ≤ min 1 (16 / 9 * κh) :=
      (hS 0 xs LevelRunn.start).sqrt_θmin_le hP hVi hxs
    have hκpos : 0 < min 1 (16 / 9 * κh) := lt_of_lt_of_le hsθ hκge
    obtain ⟨a', p', hmi, ha', hp'⟩ := one_level_split P hP hμ₀ (lt_of_lt_of_le hβc hβi.1)
      hβi.2 hκpos (min_le_left _ _) hxs hS mi x hrun
    rw [hxh.affMin_eq hxsV] at ha'
    have ha10 : (a' : ℝ) < 11 := by
      have hk : (min 1 (16 / 9 * κh)) ^ 2 ≤ (16 / 9) ^ 2 * κh ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hκpos.le (min_le_right _ _) 2
      have : (min 1 (16 / 9 * κh)) ^ 2 * (P.φn μ₀ xs - P.φn μ₀ xh) ≤ (16 / 9) ^ 2 * (1 / 50) := by
        calc (min 1 (16 / 9 * κh)) ^ 2 * (P.φn μ₀ xs - P.φn μ₀ xh)
            ≤ (16 / 9) ^ 2 * κh ^ 2 * (P.φn μ₀ xs - P.φn μ₀ xh) :=
              mul_le_mul_of_nonneg_right hk hΔ0
          _ = (16 / 9) ^ 2 * (κh ^ 2 * (P.φn μ₀ xs - P.φn μ₀ xh)) := by ring
          _ ≤ (16 / 9) ^ 2 * (1 / 50) := mul_le_mul_of_nonneg_left hfinal (by norm_num)
      linarith
    have ha10' : a' ≤ 10 := by
      have : a' < 11 := by exact_mod_cast ha10
      omega
    have hlg := hlog _ _ hκge (min_le_left _ _) hβi.1 hβi.2
    have h10 : (a' : ℝ) ≤ 10 := by exact_mod_cast ha10'
    rw [hmi]
    push_cast
    linarith
  /- The total count. -/
  have hlev : ∀ m i mi x, P.Alg2Reachn V J βc β μ₀ x₀ m (i, mi, x) →
      (mi : ℝ) ≤ (if i ≤ i₀ then Cs else 0) + (12 + L) := by
    intro m i mi x hr
    split_ifs with h
    · linarith [hlow m i mi x hr h]
    · linarith [hhigh m i mi x hr (by omega)]
  have hinv : ∀ m t, P.Alg2Reachn V J βc β μ₀ x₀ m t → ∃ j : ℕ, t.1 = j + 1 ∧
      (m : ℝ) ≤ ((min j i₀ : ℕ) : ℝ) * Cs + (j : ℝ) * (12 + L) + t.2.1 := by
    intro m t ht
    induction ht with
    | start => exact ⟨0, rfl, by simp⟩
    | @step m i mi x x' _ _ ih =>
      obtain ⟨j, hj, hmj⟩ := ih
      exact ⟨j, hj, by dsimp only at hmj ⊢; push_cast at hmj ⊢; linarith⟩
    | @next m i mi x hr _ _ ih =>
      obtain ⟨j, hj, hmj⟩ := ih
      dsimp only at hj hmj ⊢
      subst hj
      refine ⟨j + 1, rfl, ?_⟩
      have hl := hlev m (j + 1) mi x hr
      rcases le_or_gt (j + 1) i₀ with h | h
      · rw [if_pos h] at hl
        rw [min_eq_left (by omega : j ≤ i₀)] at hmj
        rw [min_eq_left h]
        push_cast at hmj ⊢
        linarith
      · rw [if_neg (not_le.2 h)] at hl
        rw [min_eq_right (by omega : i₀ ≤ j)] at hmj
        rw [min_eq_right (by omega : i₀ ≤ j + 1)]
        push_cast at hmj ⊢
        linarith
  refine ⟨hhigh, hlow, fun m t ht => ?_⟩
  obtain ⟨i, mi, x⟩ := t
  obtain ⟨j, hj, hmj⟩ := hinv m _ ht
  dsimp only at hj hmj
  subst hj
  have hl := hlev m (j + 1) mi x ht
  have hiJ := (alg2_inv hP hV hβc hβcβ hβ hx₀ m _ ht).2.2.1
  dsimp only at hiJ
  have hJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast hiJ
  have hJ' := mul_le_mul_of_nonneg_right hJ (by linarith : (0 : ℝ) ≤ 12 + L)
  rcases le_or_gt (j + 1) i₀ with h | h
  · rw [if_pos h] at hl
    rw [min_eq_left (by omega : j ≤ i₀)] at hmj
    have hi₀' : (j : ℝ) + 1 ≤ i₀ := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hi₀' hCs0
    push_cast at hmj
    linarith
  · rw [if_neg (not_le.2 h)] at hl
    rw [min_eq_right (by omega : i₀ ≤ j)] at hmj
    push_cast at hmj
    linarith

/-- **The default stages under Euclidean conditions at a fixed `μ₀`**, beyond the paper: an earlier
version sketched these claims after Theorem `t:initial` in Section `s:initial` (Theorem `t:initial`
itself is formalized in `Formal/Stages.lean`). Consider the conic programs with the same cone `K₀ ⊆ ℝ^N` and barrier `F₀` at
every node, with levels `V 1 ⊆ ⋯ ⊆ V J = X` of dimensions `m i` that increase with `i`, depend only
on `i` and satisfy `m (i + 1) ≤ ρ m i`, and suppose, with constants independent of the problem:
(H1) the nodal values of `u° = u(μ₀)` and of every `û_i = Gx̂_i + a` lie in a compact set
`𝒦 ⊆ int K₀`, on which `c_𝒦 |w| ≤ ‖w‖_u ≤ C_𝒦 |w|`;
(H2) `|v_k| ≤ C_I m_i^{1/2} (∑_j θ_j |v_j|²)^{1/2}` for every node `k`, level `i` and `v ∈ G V i`;
(H3) every level `i` contains a `w ∈ x₀ + V i` with `|(Gw + a - u°)_k| ≤ C_A / m_i` at every node;
(H4) on the levels `i ≤ i₀`, where `C̄ ρ / m_{i₀} ≤ 1/100` and `C_𝒦 C_A / m_{i₀} ≤ 1/2` with
`C̄ = (C_𝒦² C_I C_A / c_𝒦)²`, the nodal values of every iterate of Algorithm `alg:start` lie in a
compact set `𝒦' ⊆ int K₀`. Let `0 < β_c ≤ β ≤ 1/4` and `β_c ≤ 1/10`. Then the loop on each level `i
> i₀` takes at most `12 + log₂ log(θ_min^{-1/2} / β_c)` Newton steps, the loop on each level `i ≤
i₀` at most `C + log₂ log(θ_min^{-1/2} / β_c)`, with `C` independent of the problem, and Algorithm
`alg:start` stops after at most `i₀ C + J (12 + log₂ log(θ_min^{-1/2} / β_c))` Newton steps, for any
level `i₀ ≥ 1` that satisfies the two inequalities (the levels are numbered from `1`). -/
theorem multigrid_initial_phase_euclid {N₀ : ℕ} (K0 : Set (EuclideanSpace ℝ (Fin N₀)))
    (F0 : EuclideanSpace ℝ (Fin N₀) → ℝ) (ϑ0 : ℝ) (Kc Kc' : Set (EuclideanSpace ℝ (Fin N₀)))
    (hKc : IsCompact Kc) (hKc' : IsCompact Kc') (hKcK : Kc ⊆ interior K0)
    (hKc'K : Kc' ⊆ interior K0) {cK CK CI CA ρ : ℝ} (hcK : 0 < cK)
    (hnorm : ∀ y ∈ Kc, ∀ w, cK * ‖w‖ ≤ localNorm F0 y w ∧ localNorm F0 y w ≤ CK * ‖w‖)
    (mdim : ℕ → ℕ) (hm : StrictMono mdim) (hρ : ∀ i, (mdim (i + 1) : ℝ) ≤ ρ * mdim i) (i₀ : ℕ)
    (hi₀1 : 1 ≤ i₀)
    (hi₀ : (CK ^ 2 * CI * CA / cK) ^ 2 * ρ / mdim i₀ ≤ 1 / 100 ∧ CK * CA / mdim i₀ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ (dX n : ℕ) (θ : Fin n → ℝ)
      (G : Fin n → EuclideanSpace ℝ (Fin dX) →L[ℝ] EuclideanSpace ℝ (Fin N₀))
      (a : Fin n → EuclideanSpace ℝ (Fin N₀)) (c : EuclideanSpace ℝ (Fin dX) →L[ℝ] ℝ),
      let P := ConicProgram.uniform (EuclideanSpace ℝ (Fin dX)) n N₀ K0 F0 ϑ0 θ G a c
      P.Standing →
      ∀ (V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin dX))) (J : ℕ), IsHierarchy V J →
      (∀ i, 1 ≤ i → i ≤ J → Module.finrank ℝ (V i) = mdim i) →
      ∀ (x₀ xc : EuclideanSpace ℝ (Fin dX)) (μ₀ βc β : ℝ), 0 < μ₀ → P.Interior x₀ →
      P.IsCentral μ₀ xc → 0 < βc → βc ≤ β → β ≤ 1 / 4 → βc ≤ 1 / 10 →
      -- (H1)
      (∀ k, P.u xc k ∈ Kc) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ xh, P.IsLevelMin μ₀ x₀ (V i) xh → ∀ k, P.u xh k ∈ Kc) →
      -- (H2)
      (∀ i, 1 ≤ i → i ≤ J → ∀ d ∈ V i, ∀ k,
        ‖P.G k d‖ ≤ CI * Real.sqrt (mdim i) * Real.sqrt (∑ j, θ j * ‖P.G j d‖ ^ 2)) →
      -- (H3)
      (∀ i, 1 ≤ i → i ≤ J → ∃ w, w - x₀ ∈ V i ∧ ∀ k, ‖P.u w k - P.u xc k‖ ≤ CA / mdim i) →
      -- (H4)
      (∀ m i mi x, P.Alg2Reach V J βc β μ₀ x₀ m (i, mi, x) → i ≤ i₀ → ∀ k, P.u x k ∈ Kc') →
      (∀ m i mi x, P.Alg2Reach V J βc β μ₀ x₀ m (i, mi, x) → i₀ < i →
        (mi : ℝ) ≤ 12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc))) ∧
      (∀ m i mi x, P.Alg2Reach V J βc β μ₀ x₀ m (i, mi, x) → i ≤ i₀ →
        (mi : ℝ) ≤ C + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc))) ∧
      ∀ m t, P.Alg2Reach V J βc β μ₀ x₀ m t →
        (m : ℝ) ≤ i₀ * C + J * (12 + Real.logb 2 (Real.log (1 / Real.sqrt P.θmin / βc))) := by
  obtain ⟨C, hC⟩ := multigrid_initial_phase_euclid_n K0 F0 ϑ0 Kc Kc' hKc hKc' hKcK hKc'K hcK hnorm
    mdim hm hρ i₀ hi₀1 hi₀
  refine ⟨C, fun dX n θ G a c => ?_⟩
  intro P hP V J hV hdim x₀ xc μ₀ βc β hμ₀ hx₀ hxc hβc hβcβ hβ hβc10 hH1a hH1b hH2 hH3 hH4
  obtain ⟨r1, r2, r3⟩ := hC dX n θ G a c hP V J hV hdim x₀ xc μ₀ βc β hμ₀ hx₀ hxc hβc hβcβ hβ
    hβc10 hH1a (fun i h1 h2 xh hxh => hH1b i h1 h2 xh ((ConicProgram.isLevelMin_iff hP).2 hxh))
    hH2 hH3 (fun m i mi x hr hi => hH4 m i mi x ((ConicProgram.alg2Reach_iff hP).2 hr) hi)
  exact ⟨fun m i mi x hr hi => r1 m i mi x ((ConicProgram.alg2Reach_iff hP).1 hr) hi,
    fun m i mi x hr hi => r2 m i mi x ((ConicProgram.alg2Reach_iff hP).1 hr) hi,
    fun m t hr => r3 m t ((ConicProgram.alg2Reach_iff hP).1 hr)⟩

end IPM
