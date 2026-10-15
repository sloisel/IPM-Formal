module

public import Formal.Lib.BarrierCalculus

/-!
# Functions of class `C²`, second-order tests, and bounded sublevel sets

For `F` twice continuously differentiable on an open set: the derivatives of `F` and `∇F` along
lines, and the one-sided second-order test (if `F(u) = 0`, `∇F(u)ᵀv = 0` and `F(u + tv) ≥ 0` for
small `t > 0`, then `D²F(u)[v, v] ≥ 0`).  Also: a linear function with a unique minimizer on a
closed convex set of a finite-dimensional space has bounded sublevel sets there.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Filter Topology InnerProductSpace Set

namespace IPM

section C2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : E → ℝ} {U : Set E}

lemma contDiffOn_gradient₂ (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    ContDiffOn ℝ 1 (gradient F) U := by
  rw [gradient_eq_dualSymm]
  exact dualSymm.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen hU (by norm_num))

lemma differentiableAt₂ (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {y : E} (hy : y ∈ U) :
    DifferentiableAt ℝ F y :=
  (hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hy)

lemma differentiableAt_gradient₂ (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {y : E}
    (hy : y ∈ U) : DifferentiableAt ℝ (gradient F) y :=
  ((contDiffOn_gradient₂ hU hF).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)

lemma continuousOn_gradient₂ (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    ContinuousOn (gradient F) U :=
  (contDiffOn_gradient₂ hU hF).continuousOn

lemma continuousOn_hessOp₂ (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    ContinuousOn (hessOp F) U :=
  (contDiffOn_gradient₂ hU hF).continuousOn_fderiv_of_isOpen hU le_rfl

lemma hasDerivAt_line_F₂ (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {y v : E} {t : ℝ}
    (ht : y + t • v ∈ U) :
    HasDerivAt (fun s => F (y + s • v)) (inner ℝ (gradient F (y + t • v)) v) t := by
  have h := (differentiableAt₂ hU hF ht).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line y v t)
  rw [inner_gradient]
  exact h

lemma hasDerivAt_line_grad₂ (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {y v : E} (w : E)
    {t : ℝ} (ht : y + t • v ∈ U) :
    HasDerivAt (fun s => inner ℝ (gradient F (y + s • v)) w)
      (inner ℝ (hessOp F (y + t • v) v) w) t := by
  have h1 := (differentiableAt_gradient₂ hU hF ht).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_line y v t)
  have h2 := h1.inner ℝ (hasDerivAt_const t w)
  simpa [hessOp] using h2

/-- The Hessian of a `C²` function is symmetric. -/
lemma hessOp_symm₂ (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {y : E} (hy : y ∈ U) (v w : E) :
    inner ℝ (hessOp F y v) w = inner ℝ (hessOp F y w) v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) y :=
    ((hF.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hy)
  have h : HasFDerivAt (gradient F) (dualSymm.comp (fderiv ℝ (fderiv ℝ F) y)) y := by
    rw [gradient_eq_dualSymm]
    exact dualSymm.hasFDerivAt.comp y hd.hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ F y :=
    (hF.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by simp)
  unfold hessOp
  rw [h.fderiv, ContinuousLinearMap.comp_apply, inner_dualSymm, ContinuousLinearMap.comp_apply,
    inner_dualSymm, hs]

end C2

/-! ### The one-sided second-order test -/

/-- If `f(0) = f'(0) = 0`, `f''` is continuous at `0` and `f ≥ 0` on `(0, r₀)`, then
`f''(0) ≥ 0` (two mean value theorems). -/
lemma second_deriv_nonneg {f f' f'' : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf : ∀ t ∈ Icc 0 r₀, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Icc 0 r₀, HasDerivAt f' (f'' t) t)
    (hc : ContinuousAt f'' 0) (h0 : f 0 = 0) (h0' : f' 0 = 0)
    (hpos : ∀ t ∈ Ioo 0 r₀, 0 ≤ f t) : 0 ≤ f'' 0 := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ t, |t| < δ → f'' t < 0 := by
    have := hc.eventually (gt_mem_nhds hneg)
    rw [Metric.eventually_nhds_iff] at this
    obtain ⟨δ, hδ, h⟩ := this
    exact ⟨δ, hδ, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩
  obtain ⟨r, hr⟩ : ∃ r, r = min (r₀ / 2) (δ / 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrr₀ : r < r₀ := by rw [hr]; linarith [min_le_left (r₀ / 2) (δ / 2)]
  have hrδ : r < δ := by rw [hr]; linarith [min_le_right (r₀ / 2) (δ / 2)]
  obtain ⟨ξ₁, hξ₁, hf1⟩ := exists_hasDerivAt_eq_slope f f' hr0
    (fun t ht => (hf t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
    (fun t ht => hf t ⟨ht.1.le, by linarith [ht.2]⟩)
  obtain ⟨ξ₂, hξ₂, hf2⟩ := exists_hasDerivAt_eq_slope f' f'' hξ₁.1
    (fun t ht => (hf' t ⟨ht.1, by linarith [ht.2, hξ₁.2]⟩).continuousAt.continuousWithinAt)
    (fun t ht => hf' t ⟨ht.1.le, by linarith [ht.2, hξ₁.2]⟩)
  have hneg2 : f'' ξ₂ < 0 := hδf ξ₂ (by rw [abs_of_pos hξ₂.1]; linarith [hξ₂.2, hξ₁.2])
  rw [h0', sub_zero, sub_zero] at hf2
  rw [h0, sub_zero, sub_zero] at hf1
  have hξ₁0 : 0 < ξ₁ := hξ₁.1
  have e1 : f' ξ₁ = ξ₁ * f'' ξ₂ := by rw [hf2]; field_simp
  have e2 : f r = r * f' ξ₁ := by rw [hf1]; field_simp
  have hfr := hpos r ⟨hr0, hrr₀⟩
  have : r * (ξ₁ * f'' ξ₂) < 0 := mul_neg_of_pos_of_neg hr0 (mul_neg_of_pos_of_neg hξ₁0 hneg2)
  rw [e2, e1] at hfr
  linarith

section C2Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : E → ℝ} {U : Set E}

/-- **The second-order test along a line.**  If `F` is `C²` near `u`, `F(u) = 0`,
`∇F(u)ᵀv = 0` and `F(u + tv) ≥ 0` for small `t > 0`, then `D²F(u)[v, v] ≥ 0`. -/
lemma hess_nonneg_of_line (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {u v : E} (hu : u ∈ U)
    (h0 : F u = 0) (h0' : inner ℝ (gradient F u) v = 0)
    (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ F (u + t • v)) : 0 ≤ hess F u v := by
  have hcont : Continuous fun t : ℝ => u + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen {t : ℝ | u + t • v ∈ U} := hU.preimage hcont
  have h0mem : (0 : ℝ) ∈ {t : ℝ | u + t • v ∈ U} := by simpa using hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0mem
  obtain ⟨ε', hε', hpos'⟩ : ∃ ε' > 0, ∀ t ∈ Ioo (0 : ℝ) ε', 0 ≤ F (u + t • v) := by
    obtain ⟨b, hb, hsub⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hpos
    exact ⟨b, hb, fun t ht => hsub ht⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = min (ε / 2) ε' := ⟨_, rfl⟩
  have hr0 : 0 < r₀ := by rw [hr₀]; positivity
  have hmem : ∀ t ∈ Icc (0 : ℝ) r₀, u + t • v ∈ U := fun t ht => by
    have : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left (ε / 2) ε']
    exact hball this
  have hcH : ContinuousAt (fun t : ℝ => hess F (u + t • v) v) 0 := by
    have h1 : ContinuousAt (fun t : ℝ => hessOp F (u + t • v)) 0 := by
      have hu0 : u + (0 : ℝ) • v ∈ U := by simpa using hu
      exact ContinuousAt.comp (g := hessOp F) (f := fun t : ℝ => u + t • v)
        ((continuousOn_hessOp₂ hU hF).continuousAt (hU.mem_nhds hu0)) hcont.continuousAt
    exact (h1.clm_apply continuousAt_const).inner continuousAt_const
  have := second_deriv_nonneg (f := fun t => F (u + t • v))
    (f' := fun t => inner ℝ (gradient F (u + t • v)) v)
    (f'' := fun t => hess F (u + t • v) v) hr0
    (fun t ht => hasDerivAt_line_F₂ hU hF (hmem t ht))
    (fun t ht => hasDerivAt_line_grad₂ hU hF v (hmem t ht)) hcH (by simpa using h0)
    (by simpa using h0')
    (fun t ht => hpos' t ⟨ht.1, lt_of_lt_of_le ht.2 (by rw [hr₀]; exact min_le_right _ _)⟩)
  simpa using this

/-- The second-order test with the opposite sign. -/
lemma hess_nonpos_of_line (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {u v : E} (hu : u ∈ U)
    (h0 : F u = 0) (h0' : inner ℝ (gradient F u) v = 0)
    (hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (u + t • v) ≤ 0) : hess F u v ≤ 0 := by
  have hF' : ContDiffOn ℝ 2 (fun y => -F y) U := hF.neg
  have hg : gradient (fun y => -F y) = fun y => -gradient F y := by
    funext y
    simp only [gradient, fderiv_fun_neg, map_neg]
  have hh : hessOp (fun y => -F y) u = -hessOp F u := by
    unfold hessOp
    rw [hg]
    exact fderiv_fun_neg
  have := hess_nonneg_of_line (u := u) (v := v) hU hF' hu (by simp [h0])
    (by rw [hg]; simp only [inner_neg_left, h0', neg_zero])
    (hneg.mono fun t ht => by simpa using ht)
  unfold hess at this ⊢
  rw [hh] at this
  simpa using this

end C2Line

/-! ### Bounded sublevel sets -/

/-- **Bounded sublevel sets from a unique minimizer.**  If the linear function `f` has the unique
minimizer `x₀` on the closed convex set `S` of a finite-dimensional space, then its sublevel sets
on `S` are bounded (a recession direction would give other minimizers). -/
theorem isBounded_sublevel_of_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsClosed S) (hSc : Convex ℝ S) (f : E →L[ℝ] ℝ)
    {x₀ : E} (hx₀ : x₀ ∈ S) (huniq : ∀ x ∈ S, f x ≤ f x₀ → x = x₀) (C : ℝ) :
    Bornology.IsBounded {x | x ∈ S ∧ f x ≤ C} := by
  by_contra hunb
  have hfar : ∀ n : ℕ, ∃ x, x ∈ S ∧ f x ≤ C ∧ (n : ℝ) + 1 ≤ ‖x - x₀‖ := by
    intro n
    by_contra h
    push_neg at h
    apply hunb
    refine (Metric.isBounded_closedBall (x := x₀) (r := (n : ℝ) + 1)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (h x hx.1 hx.2).le
  choose x hxS hxC hxfar using hfar
  have hr : ∀ n, 0 < ‖x n - x₀‖ := fun n =>
    lt_of_lt_of_le (by positivity) (hxfar n)
  obtain ⟨d, hd⟩ : ∃ d : ℕ → E, d = fun n => ‖x n - x₀‖⁻¹ • (x n - x₀) := ⟨_, rfl⟩
  have hdS : ∀ n, d n ∈ Metric.sphere (0 : E) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm, hd]
    simp only
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hr n).ne']
  obtain ⟨d₀, hd₀, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hdS
  have hyS : ∀ n, x₀ + d n ∈ S := fun n => by
    have h1 : ‖x n - x₀‖⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        (hxfar n))
    have := hSc hx₀ (hxS n) (sub_nonneg.2 h1) (inv_nonneg.2 (norm_nonneg _)) (by ring)
    convert this using 1
    rw [hd]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hfy : ∀ n, f (x₀ + d n) ≤ f x₀ + |C - f x₀| / ((n : ℝ) + 1) := fun n => by
    rw [hd]
    simp only [map_add, map_smul, smul_eq_mul, map_sub]
    have h1 : f (x n) - f x₀ ≤ |C - f x₀| := (sub_le_sub_right (hxC n) _).trans (le_abs_self _)
    have h2 : ‖x n - x₀‖⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (hxfar n)
    have h3 : ‖x n - x₀‖⁻¹ * (f (x n) - f x₀) ≤ ((n : ℝ) + 1)⁻¹ * |C - f x₀| :=
      (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    rw [div_eq_inv_mul]
    linarith
  have hlim2 : Tendsto (fun n => x₀ + d (φ n)) atTop (𝓝 (x₀ + d₀)) :=
    tendsto_const_nhds.add hlim
  have hmem : x₀ + d₀ ∈ S := hS.mem_of_tendsto hlim2 (Eventually.of_forall fun n => hyS (φ n))
  have hle : f (x₀ + d₀) ≤ f x₀ := by
    have h1 : Tendsto (fun n => f (x₀ + d (φ n))) atTop (𝓝 (f (x₀ + d₀))) :=
      (f.continuous.tendsto _).comp hlim2
    have h2 : Tendsto (fun n : ℕ => f x₀ + |C - f x₀| / ((φ n : ℝ) + 1)) atTop (𝓝 (f x₀)) := by
      have : Tendsto (fun n : ℕ => |C - f x₀| / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
        apply tendsto_const_nhds.div_atTop
        exact tendsto_atTop_add_const_right _ 1
          (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      simpa using tendsto_const_nhds.add this
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hfy (φ n)
  have h := huniq _ hmem hle
  have hd0 : d₀ = 0 := by
    have := congrArg (fun y => y - x₀) h
    simpa using this
  rw [hd0, mem_sphere_zero_iff_norm, norm_zero] at hd₀
  norm_num at hd₀

end IPM
