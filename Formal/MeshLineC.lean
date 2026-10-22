module

public import Formal.MeshGrad

/-!
# Theorem `t:mesh1d` (c): the stability constant along the path in one dimension

For `μ ≤ μ₁` the bound comes from Theorem `t:endpath` and Theorem `t:mesh1d` (a); for `μ₁ ≤ μ ≤ μ₀`
from Lemma `l:reduction` and Proposition `p:1d` at `u(μ)`, with the fluxes of the central point and
uniform bounds on the smoothed energy `g(ζ; μ)` for `μ` in a compact interval `[μ₋, μ₊]`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology Set Metric

namespace IPM

/-! ### Existence of a solution -/

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {P : ConicProgram X}

/-- **(P) has a solution** under the standing hypotheses: the sublevel sets of `cᵀx` on the feasible
set are bounded, since `cᵀx = ∑_k ⟨λ_k, u_k⟩ - ⟨a, λ⟩ ≥ γ ∑_k ‖u_k‖ - ⟨a, λ⟩` at a strictly feasible
dual `λ`, and `G` is injective. -/
theorem exists_solution (hP : P.Standing) : ∃ xs, P.IsSolution xs := by
  obtain ⟨x₀, hx₀⟩ := hP.primal
  obtain ⟨l, hl, hdual⟩ := hP.dual
  have hγ : ∀ k, ∃ γ > 0, ∀ v ∈ P.K k, γ * ‖v‖ ≤ inner ℝ (l k) v := fun k =>
    dual_interior_coercive (hl k)
  choose γ hγpos hγ using hγ
  have hlK : ∀ k, l k ∈ dualCone (P.K k) := fun k => interior_subset (hl k)
  have hcx : ∀ x, P.c x = ∑ k, inner ℝ (l k) (P.u x k) - ∑ k, inner ℝ (l k) (P.a k) := by
    intro x
    rw [← hdual x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [u, inner_add_right]
    ring
  obtain ⟨A, hA⟩ : ∃ A, A = P.c x₀ + ∑ k, inner ℝ (l k) (P.a k) := ⟨_, rfl⟩
  set S : Set X := {x | P.Feasible x ∧ P.c x ≤ P.c x₀} with hS
  -- the cone points are bounded on `S`
  have hu : ∀ x ∈ S, ∀ k, ‖P.u x k‖ ≤ A / γ k := by
    intro x hx k
    rw [le_div_iff₀ (hγpos k), mul_comm]
    have h1 := hγ k _ (hx.1 k)
    have h2 : inner ℝ (l k) (P.u x k) ≤ ∑ j, inner ℝ (l j) (P.u x j) :=
      Finset.single_le_sum (f := fun j => inner ℝ (l j) (P.u x j))
        (fun j _ => hlK j _ (hx.1 j)) (Finset.mem_univ k)
    have h3 := hcx x
    have h4 := hx.2
    linarith
  -- `G` is antilipschitz
  let Gl : X →ₗ[ℝ] P.Y := (ContinuousLinearMap.pi fun k => P.G k).toLinearMap
  have hker : LinearMap.ker Gl = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact hP.injective x (funext fun k => congrFun hx k)
  obtain ⟨KG, -, hKG⟩ := Gl.exists_antilipschitzWith hker
  obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ S, ‖Gl x‖ ≤ B := by
    refine ⟨∑ k, (A / γ k + ‖P.a k‖), fun x hx => ?_⟩
    have h0 : 0 ≤ ∑ k, (A / γ k + ‖P.a k‖) := by
      refine Finset.sum_nonneg fun k _ => ?_
      have := (norm_nonneg _).trans (hu x hx k)
      positivity
    refine (pi_norm_le_iff_of_nonneg h0).2 fun k => ?_
    have hk : Gl x k = P.u x k - P.a k := by simp [Gl, u]
    rw [hk]
    calc ‖P.u x k - P.a k‖ ≤ ‖P.u x k‖ + ‖P.a k‖ := norm_sub_le _ _
      _ ≤ A / γ k + ‖P.a k‖ := by linarith [hu x hx k]
      _ ≤ ∑ k, (A / γ k + ‖P.a k‖) := Finset.single_le_sum (f := fun k => A / γ k + ‖P.a k‖)
          (fun j _ => by have := (norm_nonneg _).trans (hu x hx j); positivity)
          (Finset.mem_univ k)
  have hbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨KG * B, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff]
    have := hKG.le_mul_dist x 0
    simp only [dist_zero_right, map_zero] at this
    calc ‖x‖ ≤ KG * ‖Gl x‖ := this
      _ ≤ KG * B := mul_le_mul_of_nonneg_left (hB x hx) KG.2
  have hclosed : IsClosed S :=
    (isClosed_feasible hP).inter (isClosed_le P.c.continuous continuous_const)
  have hcpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨xs, hxsS, hmin⟩ := hcpt.exists_isMinOn ⟨x₀, Interior.feasible hx₀, le_rfl⟩
    P.c.continuous.continuousOn
  refine ⟨xs, hxsS.1, fun x' hx' => ?_⟩
  by_cases h : P.c x' ≤ P.c x₀
  · exact isMinOn_iff.1 hmin x' ⟨hx', h⟩
  · exact (hxsS.2).trans (le_of_not_ge h)

end ConicProgram

/-! ### The tangent-line inequality -/

/-- A convex function lies above its tangent line at a point of differentiability. -/
lemma convex_tangent {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {x d : ℝ} (hd : HasDerivAt f d x)
    (y : ℝ) : f x + d * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have := hf.le_slope_of_hasDerivAt (mem_univ x) (mem_univ y) hxy hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := hf.slope_le_of_hasDerivAt (mem_univ y) (mem_univ x) hxy hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

/-! ### The smoothed energy in one dimension -/

/-- The Schur form of a positive definite operator is positive at `q ≠ 0`. -/
lemma schurB_pos {d : ℕ} {H : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2))}
    (hH : IsPosDef H) {q : EuclideanSpace ℝ (Fin d)} (hq : q ≠ 0) : 0 < schurB H q q := by
  rw [schurB_eq_quad hH]
  refine hH.2 _ fun h0 => hq ?_
  have := congrArg qOf h0
  rw [← stq_zero, qOf_stq] at this
  rw [this]
  ext i
  simp [qOf]

section OneDimSlack

variable {K0 : Set (EuclideanSpace ℝ (Fin (1 + 2)))} {F0 : EuclideanSpace ℝ (Fin (1 + 2)) → ℝ}
  {ϑ0 : ℝ}

/-- Every gradient has interior slack points, once one has and all slices are nonempty: the
midpoint of an interior point and a point of a slice is interior. -/
lemma slackDom_all (hE : EnergyHyp K0) (hconv : StrictConvexOn ℝ univ (energy1 K0))
    {s₁ ζ₁ : ℝ} (h₁ : stq s₁ 1 (EuclideanSpace.single (0 : Fin 1) ζ₁) ∈ interior K0) (ζ : ℝ) :
    ∃ s, stq s 1 (EuclideanSpace.single (0 : Fin 1) ζ) ∈ interior K0 := by
  obtain ⟨s₂, h₂⟩ := slices_nonempty hE hconv (interior_subset h₁) (2 * ζ - ζ₁)
  refine ⟨1 / 2 * s₁ + (1 - 1 / 2) * s₂, ?_⟩
  have := hE.cone.2.1.combo_interior_closure_mem_interior h₁ (subset_closure h₂)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num)
  rw [stq_comb] at this
  convert this using 2
  ext i
  fin_cases i
  simp
  ring

/-- `g(q; μ) ≤ s + μ F₀(s, 1, q)` at any interior slack point. -/
lemma smoothed_le (hS : SlackHyp K0 F0 ϑ0) {μ : ℝ} (hμ : 0 < μ) {q : EuclideanSpace ℝ (Fin 1)}
    {s : ℝ} (hs : stq s 1 q ∈ interior K0) : smoothedEnergy K0 F0 μ q ≤ s + μ * F0 (stq s 1 q) := by
  obtain ⟨s', hs'⟩ := hS.exists_min ⟨s, hs⟩ hμ
  rw [smoothedEnergy_eq hs']
  exact hs'.2 s hs

/-- An upper bound for `g(q; μ)`, uniform in `0 < μ ≤ μ₊`. -/
lemma smoothed_upper (hS : SlackHyp K0 F0 ϑ0) {q : EuclideanSpace ℝ (Fin 1)} {s : ℝ}
    (hs : stq s 1 q ∈ interior K0) {μp μ : ℝ} (hμ : 0 < μ) (hμp : μ ≤ μp) :
    smoothedEnergy K0 F0 μ q ≤ s + μp * |F0 (stq s 1 q)| := by
  refine (smoothed_le hS hμ hs).trans ?_
  have h1 : μ * F0 (stq s 1 q) ≤ μ * |F0 (stq s 1 q)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hμ.le
  have h2 : μ * |F0 (stq s 1 q)| ≤ μp * |F0 (stq s 1 q)| :=
    mul_le_mul_of_nonneg_right hμp (abs_nonneg _)
  linarith

/-- `log y ≤ a y + |1 + log a|` for `y ≥ 0` and `a > 0`. -/
lemma log_le_lin {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) : Real.log y ≤ a * y + |1 + Real.log a| := by
  rcases hy.lt_or_eq with hy | rfl
  · have := Real.log_le_sub_one_of_pos (mul_pos ha hy)
    rw [Real.log_mul ha.ne' hy.ne'] at this
    linarith [neg_abs_le (1 + Real.log a)]
  · simp only [Real.log_zero, mul_zero, zero_add]
    exact abs_nonneg _

/-- The norm of `(s, 1, q)`. -/
lemma norm_stq_le (s : ℝ) (q : EuclideanSpace ℝ (Fin 1)) :
    ‖stq s 1 q‖ ≤ |s| + 1 + ‖(shiftQ : EuclideanSpace ℝ (Fin 1) →L[ℝ] _)‖ * ‖q‖ := by
  unfold stq
  refine (norm_add₃_le).trans ?_
  have h1 : ‖s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (1 + 2)))‖ = |s| := by
    rw [norm_smul]; simp
  have h2 : ‖(1 : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin (1 + 2)))‖ = 1 := by
    rw [norm_smul]; simp
  rw [h1, h2]
  linarith [(shiftQ : EuclideanSpace ℝ (Fin 1) →L[ℝ] _).le_opNorm q]

/-- **A superlinear lower bound for `g(q; μ)`, uniform in `0 < μ ≤ μ₊`:**
`g(ζ; μ) ≥ ℰ(ζ)/2 - c`, from `F₀ ≥ C - ϑ₀ log ‖u‖` and the superlinear growth of `ℰ`. -/
lemma smoothed_lower (hS : SlackHyp K0 F0 ϑ0) (hE : EnergyHyp K0) (h : Argmin.Hyp (energy1 K0))
    {μp : ℝ} (hμp : 0 < μp) :
    ∃ c, ∀ ζ μ, 0 < μ → μ ≤ μp → (∃ s, stq s 1 (EuclideanSpace.single (0 : Fin 1) ζ) ∈ interior K0) →
      energy1 K0 ζ / 2 - c ≤ smoothedEnergy K0 F0 μ (EuclideanSpace.single 0 ζ) := by
  have hϑ : 0 < ϑ0 := lt_of_lt_of_le one_pos hS.ϑ_ge_one
  obtain ⟨C₀, hC₀⟩ := barrier_lower_log hS.cone hS.barrier hϑ.ne'
  set Cq := ‖(shiftQ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 2)))‖ with hCq
  have hCq0 : 0 ≤ Cq := norm_nonneg _
  set m₀ := energy1 K0 (h.m 0) with hm₀
  -- `ℰ(ζ) ≥ C_q |ζ| - c₂`
  obtain ⟨R₁, hR₁⟩ := h.coercive Cq 0
  obtain ⟨R₂, hR₂⟩ := h.coercive (-Cq) 0
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, ∀ ζ, Cq * |ζ| - c₂ ≤ energy1 K0 ζ := by
    refine ⟨Cq * max |R₁| |R₂| + |m₀|, fun ζ => ?_⟩
    by_cases hζ : max |R₁| |R₂| ≤ |ζ|
    · have h1 := hR₁ ζ (le_trans (le_abs_self R₁) ((le_max_left _ _).trans hζ))
      have h2 := hR₂ ζ (le_trans (le_abs_self R₂) ((le_max_right _ _).trans hζ))
      have h3 : 0 ≤ Cq * max |R₁| |R₂| + |m₀| := by positivity
      rcases le_total 0 ζ with hz | hz
      · rw [abs_of_nonneg hz]; linarith
      · rw [abs_of_nonpos hz]; linarith
    · have h1 := h.le_E ζ
      have h2 : Cq * |ζ| ≤ Cq * max |R₁| |R₂| :=
        mul_le_mul_of_nonneg_left (le_of_not_ge hζ) hCq0
      linarith [neg_abs_le m₀]
  set a := 1 / (4 * μp * ϑ0) with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  set ca := |1 + Real.log a| with hca
  refine ⟨μp * |C₀| + (2 * |m₀| + 1 + c₂) / 4 + μp * ϑ0 * ca, fun ζ μ hμ hμμp hdom => ?_⟩
  obtain ⟨s, hs⟩ := hS.exists_min hdom hμ
  rw [smoothedEnergy_eq hs]
  set u := stq s 1 (EuclideanSpace.single (0 : Fin 1) ζ) with hu
  have hsE : energy1 K0 ζ ≤ s := hE.energy_le (interior_subset hs.1)
  have hm₀s : m₀ ≤ s := (h.le_E ζ).trans hsE
  have hnu : ‖u‖ ≤ 2 * s + (2 * |m₀| + 1 + c₂) := by
    have h1 := norm_stq_le s (EuclideanSpace.single (0 : Fin 1) ζ)
    have hq : ‖(EuclideanSpace.single (0 : Fin 1) ζ : EuclideanSpace ℝ (Fin 1))‖ = |ζ| := by simp
    rw [hq] at h1
    have h2 := hc₂ ζ
    have h3 : |s| ≤ s + 2 * |m₀| := by
      rcases le_total 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0]; linarith [abs_nonneg m₀]
      · rw [abs_of_nonpos hs0]; linarith [neg_abs_le m₀]
    linarith
  have hF := hC₀ u hs.1
  have hlog := log_le_lin ha0 (norm_nonneg u)
  -- `μ F₀(u) ≥ -μ₊|C₀| - ‖u‖/4 - μ₊ ϑ₀ c_a`
  have hμF : -(μp * |C₀|) - ‖u‖ / 4 - μp * ϑ0 * ca ≤ μ * F0 u := by
    have h1 : μ * (C₀ - ϑ0 * Real.log ‖u‖) ≤ μ * F0 u := mul_le_mul_of_nonneg_left hF hμ.le
    have h2 : μ * ϑ0 * Real.log ‖u‖ ≤ μ * ϑ0 * (a * ‖u‖ + ca) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have h3 : μ * ϑ0 * (a * ‖u‖ + ca) ≤ μp * ϑ0 * (a * ‖u‖ + ca) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμμp hϑ.le) (by positivity)
    have h4 : μp * ϑ0 * (a * ‖u‖) = ‖u‖ / 4 := by rw [ha]; field_simp
    have h5 : -(μp * |C₀|) ≤ μ * C₀ := by
      have := neg_abs_le C₀
      nlinarith [abs_nonneg C₀]
    nlinarith
  linarith

/-- `(ζ) = ζ e₀` in `ℝ¹`. -/
lemma single_one_eq_smul (ζ : ℝ) :
    EuclideanSpace.single (0 : Fin 1) ζ = ζ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i; simp

set_option maxHeartbeats 800000 in
/-- **The second derivative `g''(ζ; μ)` is continuous in `(μ, ζ)` and positive**, for `μ > 0`:
near `(μ₀, ζ₀)` the optimal slack is a continuous function of `(μ, ζ)` by the implicit function
theorem applied to `μ ⟨e_s, ∇F₀(s, 1, ζ)⟩ = -1`, and `g'' = μ S(∇²F₀(s, 1, ζ))`. -/
lemma continuousAt_hess_smoothed (hS : SlackHyp K0 F0 ϑ0)
    (hdom : ∀ ζ, ∃ s, stq s 1 (EuclideanSpace.single (0 : Fin 1) ζ) ∈ interior K0)
    {μ₀ ζ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ContinuousAt (fun p : ℝ × ℝ => hess (smoothedEnergy K0 F0 p.1)
      (EuclideanSpace.single 0 p.2) (EuclideanSpace.single 0 1)) (μ₀, ζ₀) ∧
    0 < hess (smoothedEnergy K0 F0 μ₀) (EuclideanSpace.single 0 ζ₀)
      (EuclideanSpace.single (0 : Fin 1) 1) := by
  have hU : IsOpen (interior K0) := isOpen_interior
  have hF3 : ContDiffOn ℝ 3 F0 (interior K0) := hS.barrier.contDiff
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he
  have he0 : e ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
    simp [he] at this
  obtain ⟨s₀, hs₀⟩ := hS.exists_min (hdom ζ₀) hμ₀
  have hst₀ := hS.stationary_of_min hμ₀ hs₀
  set q₀ := EuclideanSpace.single (0 : Fin 1) ζ₀ with hq₀
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = stq s₀ 1 q₀ := ⟨_, rfl⟩
  have hu₀int : u₀ ∈ interior K0 := hu₀ ▸ hs₀.1
  obtain ⟨H, hH⟩ : ∃ H, H = hessOp F0 u₀ := ⟨_, rfl⟩
  have hHpd : IsPosDef H := hH ▸ barrier_hessOp_posDef hS.barrier hu₀int
  have ha := schur_a_pos hHpd
  -- positivity at `(μ₀, ζ₀)`
  have hpos : 0 < hess (smoothedEnergy K0 F0 μ₀) q₀ e := by
    rw [(hS.smoothed_local hμ₀ hs₀.1 hst₀).2.1 e, ← hu₀, ← hH]
    exact mul_pos hμ₀ (schurB_pos hHpd he0)
  refine ⟨?_, hpos⟩
  -- the line `p ↦ (s, 1, ζ)` and the function `G`
  have hlineE : ∀ p : (ℝ × ℝ) × ℝ, stq p.2 1 (EuclideanSpace.single (0 : Fin 1) p.1.2) =
      p.2 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (1 + 2))) +
        (1 : ℝ) • EuclideanSpace.single 1 1 + p.1.2 • shiftQ e := fun p => by
    simp only [stq, single_one_eq_smul p.1.2, map_smul, he]
  have hline : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ =>
      stq p.2 1 (EuclideanSpace.single (0 : Fin 1) p.1.2)) := by
    rw [funext hlineE]
    fun_prop
  obtain ⟨G, hG⟩ : ∃ G : (ℝ × ℝ) × ℝ → ℝ, G = fun p =>
      p.1.1 * inner ℝ eS (gradient F0 (stq p.2 1 (EuclideanSpace.single (0 : Fin 1) p.1.2))) :=
    ⟨_, rfl⟩
  have hg2 : ContDiffAt ℝ 2 (gradient F0) u₀ :=
    (contDiffOn_gradient hU hF3).contDiffAt (hU.mem_nhds hu₀int)
  have hGc : ContDiffAt ℝ 1 G ((μ₀, ζ₀), s₀) := by
    rw [hG]
    have h1 : ContDiffAt ℝ 1 (gradient F0)
        ((fun p : (ℝ × ℝ) × ℝ => stq p.2 1 (EuclideanSpace.single (0 : Fin 1) p.1.2))
          ((μ₀, ζ₀), s₀)) := by
      show ContDiffAt ℝ 1 (gradient F0) (stq s₀ 1 q₀)
      rw [← hu₀]; exact hg2.of_le (by norm_num)
    exact (contDiffAt_fst.fst).mul (contDiffAt_const.inner ℝ
      (ContDiffAt.comp (g := gradient F0) ((μ₀, ζ₀), s₀) h1 hline.contDiffAt))
  have hgd : HasFDerivAt (gradient F0) H u₀ :=
    hH ▸ (differentiableAt_gradient hU hF3 hu₀int).hasFDerivAt
  have hGs : fderiv ℝ G ((μ₀, ζ₀), s₀) ((0 : ℝ × ℝ), (1 : ℝ)) =
      μ₀ * inner ℝ (H eS) eS := by
    have hl : HasDerivAt (fun t : ℝ => ((μ₀, ζ₀), s₀) + t • ((0 : ℝ × ℝ), (1 : ℝ)))
        ((0 : ℝ × ℝ), (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ × ℝ), (1 : ℝ))).const_add
        ((μ₀, ζ₀), s₀)
    have h1 : HasDerivAt (fun t : ℝ => G (((μ₀, ζ₀), s₀) + t • ((0 : ℝ × ℝ), (1 : ℝ))))
        (fderiv ℝ G ((μ₀, ζ₀), s₀) ((0 : ℝ × ℝ), (1 : ℝ))) 0 := by
      have h0 : HasFDerivAt G (fderiv ℝ G ((μ₀, ζ₀), s₀))
          (((μ₀, ζ₀), s₀) + (0 : ℝ) • ((0 : ℝ × ℝ), (1 : ℝ))) := by
        rw [zero_smul, add_zero]; exact (hGc.differentiableAt (by norm_num)).hasFDerivAt
      exact h0.comp_hasDerivAt (0 : ℝ) hl
    have h2 : HasDerivAt (fun t : ℝ => G (((μ₀, ζ₀), s₀) + t • ((0 : ℝ × ℝ), (1 : ℝ))))
        (μ₀ * inner ℝ (H eS) eS) 0 := by
      have hu : HasDerivAt (fun t : ℝ => stq (s₀ + t) 1 q₀) eS 0 := by
        have : (fun t : ℝ => stq (s₀ + t) 1 q₀) = fun t => u₀ + t • eS := by
          funext t; rw [hu₀, ← stq_add_eS (s₀ + t) 1 q₀, ← stq_add_eS s₀ 1 q₀]
          module
        rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eS).const_add u₀
      have hgd' : HasFDerivAt (gradient F0) H (stq (s₀ + 0) 1 q₀) := by
        rw [add_zero, ← hu₀]; exact hgd
      have h3 := ((hasDerivAt_const (0 : ℝ) eS).inner ℝ
        (hgd'.comp_hasDerivAt (0 : ℝ) hu)).const_mul μ₀
      have e' : (fun t : ℝ => G (((μ₀, ζ₀), s₀) + t • ((0 : ℝ × ℝ), (1 : ℝ)))) =
          fun t => μ₀ * inner ℝ eS (gradient F0 (stq (s₀ + t) 1 q₀)) := by
        funext t; rw [hG]; simp [hq₀]
      rw [e']
      refine h3.congr_deriv ?_
      simp only [inner_zero_left, add_zero]
      rw [real_inner_comm]
    exact h1.unique h2
  obtain ⟨σ, hσc, hσ₀, hσG, -⟩ := implicit_scalar (by norm_num) hGc
    (by rw [hGs]; exact (mul_pos hμ₀ ha).ne')
  simp only at hσc hσ₀ hσG
  have hG₀ : G ((μ₀, ζ₀), s₀) = -1 := by
    rw [hG]; simp only
    rw [real_inner_comm]
    change μ₀ * inner ℝ (gradient F0 (stq s₀ 1 q₀)) eS = -1
    linarith
  rw [hG₀] at hσG
  -- the optimal slack near `(μ₀, ζ₀)`
  have hσcont : ContinuousAt σ (μ₀, ζ₀) := hσc.continuousAt
  have hpc : ContinuousAt (fun p : ℝ × ℝ => stq (σ p) 1 (EuclideanSpace.single (0 : Fin 1) p.2))
      (μ₀, ζ₀) := by
    have := hline.continuous.continuousAt (x := ((μ₀, ζ₀), σ (μ₀, ζ₀)))
    exact this.comp (f := fun p : ℝ × ℝ => (p, σ p)) (continuousAt_id.prodMk hσcont)
  have hp₀ : stq (σ (μ₀, ζ₀)) 1 (EuclideanSpace.single (0 : Fin 1) (μ₀, ζ₀).2) = u₀ := by
    rw [hσ₀, hu₀]
  have hp₀int : stq (σ (μ₀, ζ₀)) 1 (EuclideanSpace.single (0 : Fin 1) (μ₀, ζ₀).2) ∈
      interior K0 := by rw [hp₀]; exact hu₀int
  have hint : ∀ᶠ p in 𝓝 (μ₀, ζ₀), stq (σ p) 1 (EuclideanSpace.single (0 : Fin 1) p.2) ∈
      interior K0 := hpc.eventually (hU.mem_nhds hp₀int)
  have hstat : ∀ᶠ p in 𝓝 (μ₀, ζ₀), 1 + p.1 * inner ℝ (gradient F0
      (stq (σ p) 1 (EuclideanSpace.single (0 : Fin 1) p.2))) eS = 0 := by
    filter_upwards [hσG] with p hp
    rw [hG] at hp; simp only at hp
    rw [real_inner_comm]; linarith
  have hμpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (μ₀, ζ₀), 0 < p.1 :=
    continuousAt_fst.eventually (lt_mem_nhds hμ₀)
  have heq : (fun p : ℝ × ℝ => p.1 * schurB (hessOp F0
      (stq (σ p) 1 (EuclideanSpace.single (0 : Fin 1) p.2))) e e) =ᶠ[𝓝 (μ₀, ζ₀)]
      fun p : ℝ × ℝ => hess (smoothedEnergy K0 F0 p.1) (EuclideanSpace.single 0 p.2)
        (EuclideanSpace.single 0 1) := by
    filter_upwards [hint, hstat, hμpos] with p h1 h2 h3
    exact ((hS.smoothed_local h3 h1 h2).2.1 e).symm
  refine ContinuousAt.congr ?_ heq
  -- continuity of `p ↦ p.1 S(∇²F₀(s(p), 1, ζ))`
  have hHc : ContinuousAt (fun p : ℝ × ℝ => hessOp F0
      (stq (σ p) 1 (EuclideanSpace.single (0 : Fin 1) p.2))) (μ₀, ζ₀) := by
    have := (continuousOn_hessOp hU hF3).continuousAt (x := u₀) (hU.mem_nhds hu₀int)
    rw [← hp₀] at this
    exact ContinuousAt.comp (g := hessOp F0)
      (f := fun p : ℝ × ℝ => stq (σ p) 1 (EuclideanSpace.single (0 : Fin 1) p.2)) this hpc
  have hden : inner ℝ (hessOp F0 (stq (σ (μ₀, ζ₀)) 1
      (EuclideanSpace.single (0 : Fin 1) (μ₀, ζ₀).2)) eS) eS ≠ 0 := by
    rw [hp₀, ← hH]; exact ha.ne'
  unfold schurB
  exact continuousAt_fst.mul
    ((((hHc.clm_apply continuousAt_const).inner continuousAt_const)).sub
      ((((hHc.clm_apply continuousAt_const).inner continuousAt_const).mul
        ((hHc.clm_apply continuousAt_const).inner continuousAt_const)).div
        ((hHc.clm_apply continuousAt_const).inner continuousAt_const) hden))

/-- The one-dimensional smoothed energy is convex on `ℝ`, once every gradient has interior slack
points. -/
lemma convexOn_smoothed1 (hS : SlackHyp K0 F0 ϑ0)
    (hdom : ∀ ζ, ∃ s, stq s 1 (EuclideanSpace.single (0 : Fin 1) ζ) ∈ interior K0)
    {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ univ (fun ζ => smoothedEnergy K0 F0 μ (EuclideanSpace.single (0 : Fin 1) ζ)) := by
  have h1 := (hS.strictConvexOn hμ).convexOn.comp_linearMap
    ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).toLinearMap
  have hpre : ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).toLinearMap ⁻¹' slackDom K0 = univ := by
    ext ζ
    simp only [mem_preimage, mem_univ, iff_true]
    have : ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).toLinearMap ζ =
        EuclideanSpace.single (0 : Fin 1) ζ := by
      simp [single_one_eq_smul ζ]
    rw [this]
    exact hdom ζ
  rw [hpre] at h1
  refine h1.congr fun ζ _ => ?_
  simp [single_one_eq_smul ζ]

/-- The one-dimensional smoothed energy is differentiable on `ℝ`. -/
lemma hasDerivAt_smoothed1 (hS : SlackHyp K0 F0 ϑ0)
    (hdom : ∀ ζ, ∃ s, stq s 1 (EuclideanSpace.single (0 : Fin 1) ζ) ∈ interior K0)
    {μ : ℝ} (hμ : 0 < μ) (ζ : ℝ) :
    HasDerivAt (fun ζ => smoothedEnergy K0 F0 μ (EuclideanSpace.single (0 : Fin 1) ζ))
      (deriv (fun ζ => smoothedEnergy K0 F0 μ (EuclideanSpace.single (0 : Fin 1) ζ)) ζ) ζ := by
  obtain ⟨s, hs⟩ := hS.exists_min (hdom ζ) hμ
  have hd := ((hS.smoothed_local hμ hs.1 (hS.stationary_of_min hμ hs)).1.differentiableAt
    (by norm_num))
  have hsd : DifferentiableAt ℝ (fun ζ : ℝ => EuclideanSpace.single (0 : Fin 1) ζ) ζ := by
    have : (fun ζ : ℝ => EuclideanSpace.single (0 : Fin 1) ζ) =
        fun ζ => ζ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext single_one_eq_smul
    rw [this]
    exact differentiableAt_id.smul_const _
  exact (hd.comp ζ hsd).hasDerivAt

end OneDimSlack

/-! ### The fluxes of the central point -/

section Fluxes

variable {K0 : Set (EuclideanSpace ℝ (Fin (1 + 2)))} {F0 : EuclideanSpace ℝ (Fin (1 + 2)) → ℝ}
  {ϑ0 : ℝ}

/-- **The fluxes of a central point**: with the element parameters `μ_e = 2μθ_e/|e|`, the
derivatives `σ_e = g'(ζ_e; μ_e)` at the element gradients satisfy `σ_e = C + P_e`. -/
theorem central_flux (T : Mesh1) (f : ℝ → ℝ) (yl yr : ℝ) (θe : Fin (T.K + 1) → ℝ)
    (hP : ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing)
    (hdom : ∀ ζ, ∃ s, stq s 1 (EuclideanSpace.single (0 : Fin 1) ζ) ∈ interior K0)
    {μ : ℝ} (hμ : 0 < μ) {x : (T.disc f yl yr θe).Var}
    (hx : ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsCentral μ x) :
    ∃ C, ∀ e, deriv (fun ζ => smoothedEnergy K0 F0 (μ * θe e / (T.len e / 2))
      (EuclideanSpace.single (0 : Fin 1) ζ)) (T.bslope yl yr e + T.slope e x.1) = C + T.Pf f e := by
  have hω : ∀ k, 0 < (T.disc f yl yr θe).ω k := fun k => by
    change 0 < T.len (T.elemOf k) / 2
    exact half_pos (T.len_pos _)
  have hθe : ∀ e, 0 < θe e := fun e => by
    have h := hP.θ_pos (⟨2 * e, by omega⟩ : Fin (2 * (T.K + 1)))
    change 0 < θe (T.elemOf _) at h
    rwa [Mesh1.elemOf_two_mul] at h
  have hS := (T.disc f yl yr θe).slackHyp hP hω
  set μe : Fin (T.K + 1) → ℝ := fun e => μ * θe e / (T.len e / 2) with hμe
  have hμe0 : ∀ e, 0 < μe e := fun e => div_pos (mul_pos hμ (hθe e)) (half_pos (T.len_pos e))
  set g : Fin (T.K + 1) → ℝ → ℝ := fun e ζ =>
    smoothedEnergy K0 F0 (μe e) (EuclideanSpace.single (0 : Fin 1) ζ) with hg
  set ζ : Fin (T.K + 1) → EuclideanSpace ℝ (Fin T.K) → ℝ := fun e z =>
    T.bslope yl yr e + T.slope e z with hζ
  set σ : Fin (T.K + 1) → ℝ := fun e => deriv (g e) (ζ e x.1) with hσ
  have hgd : ∀ e, HasDerivAt (g e) (σ e) (ζ e x.1) := fun e =>
    hasDerivAt_smoothed1 hS hdom (hμe0 e) _
  -- the reduced objective along the elements
  have hred : ∀ z, (T.disc f yl yr θe).reduced K0 F0 μ z =
      ∑ e, T.len e * g e (ζ e z) + (T.disc f yl yr θe).load z := by
    intro z
    unfold Discretization.reduced
    congr 1
    have hk : ∀ k, (T.disc f yl yr θe).ω k * smoothedEnergy K0 F0 (μ * (T.disc f yl yr θe).θ k /
        (T.disc f yl yr θe).ω k) ((T.disc f yl yr θe).gradBd k + (T.disc f yl yr θe).grad k z) =
        T.len (T.elemOf k) / 2 * g (T.elemOf k) (ζ (T.elemOf k) z) := fun k => by
      have hng := Mesh1.disc_nodalGrad (f := f) (yl := yl) (yr := yr) (θe := θe)
        ((z, 0) : (T.disc f yl yr θe).Var) k
      simp only [Discretization.nodalGrad] at hng
      rw [hng]
    rw [Finset.sum_congr rfl fun k _ => hk k,
      T.sum_elemOf (fun e => T.len e / 2 * g e (ζ e z)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hmin : ∀ z, (T.disc f yl yr θe).reduced K0 F0 μ x.1 ≤
      (T.disc f yl yr θe).reduced K0 F0 μ z := fun z =>
    Discretization.reduced_min hP hω hμ hx z fun k => by
      have hng := Mesh1.disc_nodalGrad (f := f) (yl := yl) (yr := yr) (θe := θe)
        ((z, 0) : (T.disc f yl yr θe).Var) k
      simp only [Discretization.nodalGrad] at hng
      rw [hng]
      exact hdom _
  -- the first-order condition in every direction
  have hfoc : ∀ w, ∑ e, T.len e * σ e * T.slope e w + (T.disc f yl yr θe).load w = 0 := by
    intro w
    have hΦ : HasDerivAt (fun t : ℝ => (T.disc f yl yr θe).reduced K0 F0 μ (x.1 + t • w))
        (∑ e, T.len e * σ e * T.slope e w + (T.disc f yl yr θe).load w) 0 := by
      have he : ∀ e, HasDerivAt (fun t : ℝ => T.len e * g e (ζ e (x.1 + t • w)))
          (T.len e * σ e * T.slope e w) 0 := fun e => by
        have hl : HasDerivAt (fun t : ℝ => ζ e (x.1 + t • w)) (T.slope e w) 0 := by
          have : (fun t : ℝ => ζ e (x.1 + t • w)) = fun t => ζ e x.1 + t * T.slope e w := by
            funext t; simp only [hζ, map_add, map_smul, smul_eq_mul]; ring
          rw [this]
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (T.slope e w)).const_add (ζ e x.1)
        have hg0 : HasDerivAt (g e) (σ e) (ζ e (x.1 + (0 : ℝ) • w)) := by
          rw [zero_smul, add_zero]; exact hgd e
        have := (hg0.comp (0 : ℝ) hl).const_mul (T.len e)
        exact this.congr_deriv (by ring)
      have hload : HasDerivAt (fun t : ℝ => (T.disc f yl yr θe).load (x.1 + t • w))
          ((T.disc f yl yr θe).load w) 0 := by
        have : (fun t : ℝ => (T.disc f yl yr θe).load (x.1 + t • w)) =
            fun t => (T.disc f yl yr θe).load x.1 + t * (T.disc f yl yr θe).load w := by
          funext t; rw [map_add, map_smul, smul_eq_mul]
        rw [this]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add ((T.disc f yl yr θe).load x.1)
      have := (HasDerivAt.sum (u := Finset.univ) fun e _ => he e).add hload
      convert this using 1
      funext t
      rw [hred]
      simp
    have hlm : IsLocalMin (fun t : ℝ => (T.disc f yl yr θe).reduced K0 F0 μ (x.1 + t • w)) 0 :=
      Filter.Eventually.of_forall fun t => by simpa using hmin (x.1 + t • w)
    exact hlm.hasDerivAt_eq_zero hΦ
  -- `σ_e - P_e` is constant
  set D : Fin (T.K + 1) → ℝ := fun e => σ e - T.Pf f e with hD
  have hDorth : ∀ w, ∑ e, T.len e * D e * T.slope e w = 0 := fun w => by
    have := hfoc w
    rw [Mesh1.load_eq_flux] at this
    rw [← this, hD]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hlen0 : 0 < ∑ e, T.len e := Finset.sum_pos (fun e _ => T.len_pos e) Finset.univ_nonempty
  set mD := (∑ e, T.len e * D e) / ∑ e, T.len e with hmD
  obtain ⟨w, hw⟩ := T.exists_slope (fun e => D e - mD) (by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hmD]
    field_simp
    ring)
  have hsq : ∑ e, T.len e * (D e - mD) ^ 2 = 0 := by
    have h1 := hDorth w
    simp only [hw] at h1
    have h2 : ∑ e, T.len e * (D e - mD) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hmD]
      field_simp
      ring
    have : ∑ e, T.len e * (D e - mD) ^ 2 =
        ∑ e, T.len e * D e * (D e - mD) - mD * ∑ e, T.len e * (D e - mD) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [this, h1, h2]
    ring
  refine ⟨mD, fun e => ?_⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
    mul_nonneg (T.len_pos e).le (sq_nonneg (D e - mD))).1 hsq e (Finset.mem_univ e)
  rcases mul_eq_zero.1 h0 with hl | hz
  · exact absurd hl (T.len_pos e).ne'
  · have : D e = mD := by nlinarith [sq_nonneg (D e - mD)]
    change σ e = mD + T.Pf f e
    rw [hD] at this
    simp only at this
    linarith

end Fluxes

/-! ### The gradients of the central points are bounded -/

/-- **A uniform bound for the gradients**: for convex `g_e` above `ℰ/2 - c` and bounded at `0`,
`ζ̄ ± 1`, differentiable at `ζ_e` with derivatives `σ_e = C + P_e`, `|P_e| ≤ P_m`, and
`∑ |e| ζ_e = ζ̄ ∑ |e|`, every `|ζ_e|` is at most a constant that depends only on these bounds:
some `ζ_e` lies on each side of `ζ̄`, which bounds `C`, hence all the `σ_e`, and the tangent at
`ζ_e` and the superlinear growth of `ℰ` bound `ζ_e`. -/
lemma uniform_bound {E : ℝ → ℝ} (h : Argmin.Hyp E) (c Pm U₀ U₂ U₃ ζbar : ℝ) (hPm : 0 ≤ Pm) :
    ∃ Z, ∀ (m : ℕ) (len ζ σ P : Fin m → ℝ) (g : Fin m → ℝ → ℝ),
      (∀ e, 0 < len e) → 0 < m → ∑ e, len e * ζ e = ζbar * ∑ e, len e →
      (∀ e, ConvexOn ℝ univ (g e)) → (∀ e, HasDerivAt (g e) (σ e) (ζ e)) →
      (∃ C, ∀ e, σ e = C + P e) → (∀ e, |P e| ≤ Pm) →
      (∀ e z, E z / 2 - c ≤ g e z) → (∀ e, g e 0 ≤ U₀) → (∀ e, g e (ζbar - 1) ≤ U₂) →
      (∀ e, g e (ζbar + 1) ≤ U₃) → ∀ e, |ζ e| ≤ Z := by
  set m₀ := E (h.m 0) with hm₀
  set Lmin := m₀ / 2 - c with hLmin
  set A := min 0 (Lmin - U₂) with hA
  set B := max 0 (U₃ - Lmin) with hB
  set M := max |A| |B| + 2 * Pm with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨R₁, hR₁⟩ := h.coercive (2 * M) (2 * (U₀ + c) + 1)
  obtain ⟨R₂, hR₂⟩ := h.coercive (-(2 * M)) (2 * (U₀ + c) + 1)
  refine ⟨max |R₁| |R₂|, fun m len ζ σ P g hlen hm hsum hconv hder ⟨C, hC⟩ hP hlow hU₀ hU₂ hU₃ => ?_⟩
  have hLmin : ∀ e z, Lmin ≤ g e z := fun e z => by
    have := hlow e z
    have := h.le_E z
    rw [hLmin]
    linarith
  -- some `ζ_e` lies on each side of `ζ̄`
  obtain ⟨e₁, he₁⟩ : ∃ e₁, ζbar ≤ ζ e₁ := by
    by_contra hno
    push Not at hno
    have : ∑ e, len e * ζ e < ∑ e, len e * ζbar :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun e _ =>
        mul_lt_mul_of_pos_left (hno e) (hlen e)
    rw [← Finset.sum_mul, mul_comm] at this
    linarith
  obtain ⟨e₂, he₂⟩ : ∃ e₂, ζ e₂ ≤ ζbar := by
    by_contra hno
    push Not at hno
    have : ∑ e, len e * ζbar < ∑ e, len e * ζ e :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun e _ =>
        mul_lt_mul_of_pos_left (hno e) (hlen e)
    rw [← Finset.sum_mul, mul_comm] at this
    linarith
  -- bounds on `σ_{e₁}` and `σ_{e₂}`
  have hσ₁ : A ≤ σ e₁ := by
    have ht := convex_tangent (hconv e₁) (hder e₁) (ζbar - 1)
    have h1 := hLmin e₁ (ζ e₁)
    have h2 := hU₂ e₁
    rcases le_or_gt 0 (σ e₁) with hs | hs
    · exact (min_le_left _ _).trans hs
    · refine (min_le_right _ _).trans ?_
      nlinarith
  have hσ₂ : σ e₂ ≤ B := by
    have ht := convex_tangent (hconv e₂) (hder e₂) (ζbar + 1)
    have h1 := hLmin e₂ (ζ e₂)
    have h2 := hU₃ e₂
    rcases le_or_gt (σ e₂) 0 with hs | hs
    · exact hs.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith
  have hCl : A - Pm ≤ C := by
    have := hC e₁; have := (abs_le.1 (hP e₁)).2; linarith
  have hCu : C ≤ B + Pm := by
    have := hC e₂; have := (abs_le.1 (hP e₂)).1; linarith
  intro e
  have hσe : |σ e| ≤ M := by
    have hPe := abs_le.1 (hP e)
    rw [hC e, abs_le, hM]
    have hA' : -|A| ≤ A := neg_abs_le A
    have hB' : B ≤ |B| := le_abs_self B
    constructor
    · linarith [le_max_left |A| |B|]
    · linarith [le_max_right |A| |B|]
  -- the tangent at `ζ_e` at `0`
  have ht := convex_tangent (hconv e) (hder e) 0
  have hge := hlow e (ζ e)
  have h0 := hU₀ e
  have hEle : E (ζ e) ≤ 2 * (U₀ + c) + 2 * M * |ζ e| := by
    have : σ e * ζ e ≤ M * |ζ e| :=
      calc σ e * ζ e ≤ |σ e * ζ e| := le_abs_self _
        _ = |σ e| * |ζ e| := abs_mul _ _
        _ ≤ M * |ζ e| := mul_le_mul_of_nonneg_right hσe (abs_nonneg _)
    linarith
  by_contra hZ
  have hZ' : max |R₁| |R₂| < |ζ e| := lt_of_not_ge hZ
  have h1 := hR₁ (ζ e) (by linarith [le_abs_self R₁, le_max_left |R₁| |R₂|])
  have h2 := hR₂ (ζ e) (by linarith [le_abs_self R₂, le_max_right |R₁| |R₂|])
  rcases le_total 0 (ζ e) with hz | hz
  · rw [abs_of_nonneg hz] at hEle; linarith
  · rw [abs_of_nonpos hz] at hEle; linarith

/-! ### Proposition `p:1d` for element weights in `[m₁, m₂]` -/

/-- **The stability bound of Proposition `p:1d`** on a one-dimensional mesh, for the weights
`W_k(v) = (ω_k/θ_k) E_{e(k)} v₀²` with `m₁ ≤ E_e ≤ m₂`:
`Λ_{∞,𝒬}(W) ≤ √2 (1 + κ_θ^{1/2} m₂/m₁)`, `κ_θ = max_k (ω_k/θ_k) / |Ω|`. -/
theorem Mesh1.gradStabBound_of_bounds (T : Mesh1) {f : ℝ → ℝ} {yl yr : ℝ}
    {θe : Fin (T.K + 1) → ℝ} (hθ : ∀ k, 0 < (T.disc f yl yr θe).θ k)
    (hθsum : ∑ k, (T.disc f yl yr θe).θ k = 1) {E : Fin (T.K + 1) → ℝ} {m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hE : ∀ e, m₁ ≤ E e ∧ E e ≤ m₂)
    (W : Fin (2 * (T.K + 1)) → EuclideanSpace ℝ (Fin 1) → ℝ)
    (hW : ∀ k v, W k v = (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k *
      E (T.elemOf k) * v 0 ^ 2) :
    (T.disc f yl yr θe).GradStabBound W (Real.sqrt 2 * (1 + Real.sqrt ((⨆ k,
      (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) / ∑ e, T.len e) * (m₂ / m₁))) := by
  have hθe : ∀ e, 0 < θe e := fun e => by
    have h := hθ (⟨2 * e, by omega⟩ : Fin (2 * (T.K + 1)))
    change 0 < θe (T.elemOf _) at h
    rwa [Mesh1.elemOf_two_mul] at h
  have hω : ∀ k, 0 < (T.disc f yl yr θe).ω k := fun k => by
    change 0 < T.len (T.elemOf k) / 2
    exact half_pos (T.len_pos _)
  have hθsum' : ∑ e, θe e = 1 / 2 := by
    have h := hθsum
    change ∑ k, θe (T.elemOf k) = 1 at h
    rw [T.sum_elemOf] at h
    linarith
  have hEpos : ∀ e, 0 < E e := fun e => lt_of_lt_of_le hm₁ (hE e).1
  obtain ⟨S, hS⟩ : ∃ S : Fin (2 * (T.K + 1)) → ℝ, S = fun k =>
      (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k * E (T.elemOf k) := ⟨_, rfl⟩
  have hSpos : ∀ k, 0 < S k := fun k => by
    rw [hS]; exact mul_pos (div_pos (hω k) (hθ k)) (hEpos _)
  have hW' : ∀ k v, W k v = S k * v 0 ^ 2 := fun k v => by rw [hW, hS]
  have hne : ∀ e, (OneDimProj.nodes T.elemOf e).Nonempty := fun e =>
    Finset.card_pos.1 (by rw [OneDimProj.nodes, T.card_elemOf]; norm_num)
  have hcard : ∀ e, (OneDimProj.nodes T.elemOf e).card ≤ 2 := fun e => by
    rw [OneDimProj.nodes, T.card_elemOf]
  have hA : ∀ e, OneDimProj.A T.elemOf S e = T.len e * E e / θe e := fun e => by
    have hc : ∀ k ∈ OneDimProj.nodes T.elemOf e, S k = T.len e / 2 / θe e * E e := by
      intro k hk
      have hke : T.elemOf k = e := (Finset.mem_filter.1 hk).2
      rw [hS]
      change T.len (T.elemOf k) / 2 / θe (T.elemOf k) * E (T.elemOf k) = _
      rw [hke]
    unfold OneDimProj.A
    rw [Finset.sum_congr rfl hc, Finset.sum_const, OneDimProj.nodes, T.card_elemOf, nsmul_eq_mul]
    have := hθe e
    field_simp
    ring
  obtain ⟨RH, hRH⟩ : ∃ RH, RH = (⨆ e, OneDimProj.b T.len T.elemOf S e / θe e) *
      (∑ e, OneDimProj.b T.len T.elemOf S e) / OneDimProj.Sb T.len T.elemOf θe S := ⟨_, rfl⟩
  have hRHle : RH ≤ Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) /
      ∑ e, T.len e) * (m₂ / m₁) := by
    have h := OneDimProj.RH_le (Nat.succ_pos _) T.len_pos hθe hSpos hne hm₁ hE hA
    rw [← hRH] at h
    refine h.trans (le_of_eq ?_)
    have hsup : (⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) =
        1 / 2 * ⨆ e, T.len e / θe e := by
      have hsurj : Function.Surjective T.elemOf := fun e => ⟨_, T.elemOf_two_mul e⟩
      change (⨆ k, T.len (T.elemOf k) / 2 / θe (T.elemOf k)) = _
      rw [hsurj.iSup_comp (fun e => T.len e / 2 / θe e), Real.mul_iSup_of_nonneg (by norm_num)]
      congr 1
      funext e
      ring
    rw [hsup, hθsum', mul_comm]
    congr 2
    ring
  have hRH0 : 0 ≤ RH := by
    rw [hRH]
    have : Nonempty (Fin (T.K + 1)) := ⟨0⟩
    refine div_nonneg (mul_nonneg ?_ (Finset.sum_nonneg fun e _ =>
      (OneDimProj.b_pos T.len_pos hSpos hne e).le)) (OneDimProj.Sb_pos T.len_pos hθe hSpos hne
        (Nat.succ_pos _)).le
    exact le_trans (div_nonneg (OneDimProj.b_pos T.len_pos hSpos hne 0).le (hθe _).le)
      (le_ciSup (f := fun e => OneDimProj.b T.len T.elemOf S e / θe e)
        (Finite.bddAbove_range _) 0)
  intro q z hqz
  obtain ⟨M, hMdef⟩ : ∃ M, M = ⨆ k, Real.sqrt (W k (q k)) := ⟨_, rfl⟩
  rw [← hMdef]
  have hsq : ∀ k (v : EuclideanSpace ℝ (Fin 1)), Real.sqrt (W k v) = Real.sqrt (S k) * |v 0| :=
    fun k v => by rw [hW', Real.sqrt_mul (hSpos k).le, Real.sqrt_sq_eq_abs]
  have hM : ∀ k, Real.sqrt (S k) * |q k 0| ≤ M := fun k => by
    rw [← hsq, hMdef]
    exact le_ciSup (f := fun k => Real.sqrt (W k (q k))) (Finite.bddAbove_range _) k
  have hM0 : 0 ≤ M := le_trans (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (hM 0)
  have hgk : ∀ (k : Fin (2 * (T.K + 1))) (z' : EuclideanSpace ℝ (Fin T.K)),
      ((T.disc f yl yr θe).grad k z' - q k) 0 = T.slope (T.elemOf k) z' - q k 0 := fun k z' => by
    rw [Mesh1.disc_grad]
    simp
  have hF : ∀ z' : EuclideanSpace ℝ (Fin T.K),
      ∑ k, (T.disc f yl yr θe).θ k * W k ((T.disc f yl yr θe).grad k z' - q k) =
      OneDimProj.F T.elemOf θe S (fun k => q k 0) (fun e => T.slope e z') := fun z' => by
    unfold OneDimProj.F
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hW', hgk]
    change θe (T.elemOf k) * (S k * _) = _
    ring
  have hproj : OneDimProj.IsProj T.len T.elemOf θe S (fun k => q k 0)
      (fun e => T.slope e z) := by
    refine ⟨T.sum_len_slope z, fun ζ' hζ' => ?_⟩
    obtain ⟨z', hz'⟩ := T.exists_slope ζ' hζ'
    have h := hqz z'
    rw [hF, hF] at h
    have e' : (fun e => T.slope e z') = ζ' := funext hz'
    rwa [e'] at h
  have hζ0 := OneDimProj.isProj_unique T.len_pos hθe hSpos hne hproj
  refine ciSup_le fun k => ?_
  rw [hsq, Mesh1.disc_grad]
  have hup := OneDimProj.upper T.len_pos hθe hSpos hne (Nat.succ_pos _) hcard hM k
  rw [← hζ0, ← hRH] at hup
  simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
  calc Real.sqrt (S k) * |T.slope (T.elemOf k) z| ≤ Real.sqrt ((2 : ℕ) : ℝ) * (1 + RH) * M :=
        hup
    _ ≤ Real.sqrt 2 * (1 + Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k /
          (T.disc f yl yr θe).θ k) / ∑ e, T.len e) * (m₂ / m₁)) * M := by
        rw [Nat.cast_ofNat]
        gcongr

/-! ### The constants of Theorem `t:endpath` in one dimension -/

section EndConst

variable {K0 : Set (EuclideanSpace ℝ (Fin (1 + 2)))} {F0 : EuclideanSpace ℝ (Fin (1 + 2)) → ℝ}
  {ϑ0 : ℝ}

/-- The quadratic form of the Hessian of `ℰ` is `C¹` at a regular gradient. -/
lemma contDiffAt_hessE (hE : EnergyHyp K0) {q : EuclideanSpace ℝ (Fin 1)}
    (hq : IsRegularGradient K0 F0 q) (v : EuclideanSpace ℝ (Fin 1)) :
    ContDiffAt ℝ 1 (fun q => hess (energy K0) q v) q := by
  have h3 := hE.contDiffAt_energy (F0 := F0) hq
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ (energy K0)) q := h3.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 2 (gradient (energy K0)) q := by
    rw [gradient_eq_dualSymm]
    exact dualSymm.contDiff.contDiffAt.comp q h1
  have hH : ContDiffAt ℝ 1 (hessOp (energy K0)) q := h2.fderiv_right (m := 1) (by norm_num)
  exact (hH.clm_apply contDiffAt_const).inner ℝ contDiffAt_const

/-- **The constants of Theorem `t:endpath` exist** for a compact set of regular gradients in one
dimension: `δ, μ̄, L₁, L₂` by Lemma `l:smoothing`, `λ₋` as the minimum of `ℰ''` on `R_δ`, and `L₃`
from the mean value inequality for `ℰ''` on the balls of radius `δ` around `R`. -/
theorem endConstants_exist (hS : SlackHyp K0 F0 ϑ0) (hE : EnergyHyp K0) {R : Set ℝ}
    (hR : IsCompact R) (hRreg : ∀ r ∈ R, IsRegularGradient K0 F0 (EuclideanSpace.single 0 r)) :
    ∃ δ μbar L1 L2 lam L3, EndConstants K0 F0
      ((fun r => EuclideanSpace.single (0 : Fin 1) r) '' R) δ μbar L1 L2 lam L3 := by
  set R' := (fun r => EuclideanSpace.single (0 : Fin 1) r) '' R with hR'
  have hR'c : IsCompact R' := hR.image continuous_single_one
  have hreg' : ∀ q ∈ R', IsRegularGradient K0 F0 q := by
    rintro _ ⟨r, hr, rfl⟩; exact hRreg r hr
  obtain ⟨δ, hδ, μbar, hμbar, hregδ, -, L1, L2, hL⟩ :=
    smoothing K0 F0 ϑ0 hS.cone hS.barrier hE.neg R' hR'c hreg'
  set Rδ := cthickening δ R' with hRδ
  have hRδc : IsCompact Rδ := hR'c.cthickening
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he
  have he0 : e ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
    simp [he] at this
  set E2 : EuclideanSpace ℝ (Fin 1) → ℝ := fun q => hess (energy K0) q e with hE2
  have hE2c : ∀ q ∈ Rδ, ContDiffAt ℝ 1 E2 q := fun q hq => contDiffAt_hessE hE (hregδ q hq) e
  have hE2pos : ∀ q ∈ Rδ, 0 < E2 q := fun q hq => (hregδ q hq).2 e he0
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 = v 0 ^ 2 := fun v => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp
  have hhess : ∀ q v, hess (energy K0) q v = v 0 ^ 2 * E2 q := fun q v => hess_one_dim _ q v
  -- `λ₋` and the bound on the derivative of `ℰ''`
  obtain ⟨lam, hlam, hlamle⟩ : ∃ lam > 0, ∀ q ∈ Rδ, lam ≤ E2 q := by
    rcases Rδ.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun q hq => by rw [h0] at hq; exact hq.elim⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hRδc.exists_isMinOn hne
        (fun q hq => (hE2c q hq).continuousAt.continuousWithinAt)
      exact ⟨E2 q₀, hE2pos q₀ hq₀, fun q hq => isMinOn_iff.1 hmin q hq⟩
  obtain ⟨M3, hM3⟩ : ∃ M3, ∀ q ∈ Rδ, ‖fderiv ℝ E2 q‖ ≤ M3 :=
    hRδc.exists_bound_of_continuousOn fun q hq =>
      ((hE2c q hq).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hM30 : 0 ≤ M3 ∨ Rδ = ∅ := by
    rcases Rδ.eq_empty_or_nonempty with h0 | ⟨q, hq⟩
    · exact Or.inr h0
    · exact Or.inl ((norm_nonneg _).trans (hM3 q hq))
  refine ⟨δ, μbar, L1, L2, lam, max M3 0 / lam, ⟨hδ, hμbar, hlam⟩, hregδ,
    fun q hq μ hμ hμb => (hL q hq μ hμ hμb).1, fun q hq μ hμ hμb => (hL q hq μ hμ hμb).2.1,
    fun q hq μ hμ hμb => (hL q hq μ hμ hμb).2.2, fun q hq v => ?_, fun q hq q' hq' v => ?_⟩
  · rw [hhess, hnorm, mul_comm]
    exact mul_le_mul_of_nonneg_left (hlamle q hq) (sq_nonneg _)
  · -- the mean value inequality on the ball `B(q, δ) ⊆ R_δ`
    have hball : closedBall q δ ⊆ Rδ := fun y hy =>
      mem_cthickening_of_dist_le y q δ R' hq (by rwa [mem_closedBall] at hy)
    have hq'b : q' ∈ closedBall q δ := by rwa [mem_closedBall, dist_eq_norm]
    have hqb : q ∈ closedBall q δ := mem_closedBall_self hδ.le
    have hmv := (convex_closedBall q δ).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => ((hE2c y (hball hy)).differentiableAt (by norm_num)))
      (fun y hy => (hM3 y (hball hy)).trans (le_max_left M3 0)) hqb hq'b
    rw [Real.norm_eq_abs] at hmv
    have hqR : q ∈ Rδ := self_subset_cthickening R' hq
    have hlq := hlamle q hqR
    have hpos := hE2pos q hqR
    -- `|ℰ''(q') - ℰ''(q)| ≤ M₃ ‖q' - q‖ ≤ (M₃/λ₋) ‖q' - q‖ ℰ''(q)`
    have hkey : max M3 0 * ‖q' - q‖ ≤ max M3 0 / lam * ‖q' - q‖ * E2 q := by
      have h1 : max M3 0 * ‖q' - q‖ = max M3 0 / lam * ‖q' - q‖ * lam := by
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left hlq (by positivity)
    simp only [hhess]
    have hv := sq_nonneg (v 0)
    have habs := abs_le.1 hmv
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (show E2 q - max M3 0 / lam * ‖q' - q‖ * E2 q ≤ E2 q'
        by linarith) hv]
    · nlinarith [mul_le_mul_of_nonneg_left (show E2 q' ≤ E2 q + max M3 0 / lam * ‖q' - q‖ * E2 q
        by linarith) hv]

end EndConst

/-! ### Theorem `t:mesh1d` (c) -/

/-- `GradStabBound` is monotone in the bound. -/
lemma Discretization.gradStabBound_mono {d : ℕ} {D : Discretization d}
    {W : Fin D.n → EuclideanSpace ℝ (Fin d) → ℝ} {L L' : ℝ} (hL : D.GradStabBound W L)
    (hLL : L ≤ L') : D.GradStabBound W L' := fun q z hz =>
  (hL q z hz).trans (mul_le_mul_of_nonneg_right hLL
    (Real.iSup_nonneg fun k => Real.sqrt_nonneg _))

/-- `|P_e| ≤ |Ω| max |f|`. -/
lemma Mesh1.abs_Pf_le (T : Mesh1) {f : ℝ → ℝ} {Mf : ℝ}
    (hMf : ∀ t ∈ Icc (T.v 0) (T.v (Fin.last _)), |f t| ≤ Mf) (e : Fin (T.K + 1)) :
    |T.Pf f e| ≤ (T.v (Fin.last _) - T.v 0) * Mf := by
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf (T.v 0) ⟨le_rfl, T.mono.monotone (Fin.zero_le _)⟩)
  have hvw : ∀ j : Fin T.K, |T.vw f j| ≤ (T.len j.castSucc + T.len j.succ) / 2 * Mf := fun j => by
    have hp : 0 ≤ (T.len j.castSucc + T.len j.succ) / 2 := by
      have := T.len_pos j.castSucc
      have := T.len_pos j.succ
      positivity
    rw [Mesh1.vw, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hMf _ ⟨T.mono.monotone (Fin.zero_le _),
      T.mono.monotone (Fin.le_last _)⟩) hp
  have hsum : ∑ j : Fin T.K, (T.len j.castSucc + T.len j.succ) / 2 ≤ ∑ e, T.len e := by
    have h1 : ∑ j : Fin T.K, T.len j.castSucc ≤ ∑ e, T.len e := by
      rw [Fin.sum_univ_castSucc (f := T.len)]
      linarith [T.len_pos (Fin.last T.K)]
    have h2 : ∑ j : Fin T.K, T.len j.succ ≤ ∑ e, T.len e := by
      rw [Fin.sum_univ_succ (f := T.len)]
      linarith [T.len_pos 0]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith
  rw [← T.sum_len]
  calc |T.Pf f e| ≤ ∑ j : Fin T.K, |if (j : ℕ) < (e : ℕ) then T.vw f j else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin T.K, (T.len j.castSucc + T.len j.succ) / 2 * Mf := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact hvw j
        · rw [abs_zero]
          have := T.len_pos j.castSucc; have := T.len_pos j.succ
          positivity
    _ = (∑ j : Fin T.K, (T.len j.castSucc + T.len j.succ) / 2) * Mf := by rw [Finset.sum_mul]
    _ ≤ (∑ e, T.len e) * Mf := mul_le_mul_of_nonneg_right hsum hMf0

/-- The Schur form vanishes at `0`. -/
lemma schur_zero {d : ℕ} (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (d + 2))) (hH : IsPosDef (hessOp F0 y)) : schur F0 y 0 = 0 := by
  rw [schur_eq_schurB hH]
  simp [schurB]

section Far

variable {K0 : Set (EuclideanSpace ℝ (Fin (1 + 2)))} {F0 : EuclideanSpace ℝ (Fin (1 + 2)) → ℝ}
  {ϑ0 : ℝ}

/-- **Away from the end of the path:** if `g''(ζ_e; μ_e)` lies in `[G₋, G₊]` at the gradients of
the central point, then Lemma `l:slack`, Proposition `p:1d` and Lemma `l:reduction` give
`Λ_∞(u(μ)) ≤ 1 + √2 (1 + κ_θ^{1/2} G₊/G₋)`. -/
lemma stab_far (T : Mesh1) {f : ℝ → ℝ} {yl yr : ℝ} {θe : Fin (T.K + 1) → ℝ}
    (hP : ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing) {μ : ℝ} (hμ : 0 < μ)
    {x : (T.disc f yl yr θe).Var} (hx : ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsCentral μ x)
    {Gm GM : ℝ} (hGm0 : 0 < Gm)
    (hEb : ∀ e, Gm ≤ hess (smoothedEnergy K0 F0 (μ * θe e / (T.len e / 2)))
        (EuclideanSpace.single 0 (T.bslope yl yr e + T.slope e x.1))
        (EuclideanSpace.single (0 : Fin 1) 1) ∧
      hess (smoothedEnergy K0 F0 (μ * θe e / (T.len e / 2)))
        (EuclideanSpace.single 0 (T.bslope yl yr e + T.slope e x.1))
        (EuclideanSpace.single (0 : Fin 1) 1) ≤ GM) :
    ((T.disc f yl yr θe).toConic K0 F0 ϑ0).StabBound (((T.disc f yl yr θe).toConic K0 F0 ϑ0).u x)
      (1 + Real.sqrt 2 * (1 + Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k /
        (T.disc f yl yr θe).θ k) / ∑ e, T.len e) * (GM / Gm))) := by
  have hθ : ∀ k, 0 < (T.disc f yl yr θe).θ k := hP.θ_pos
  have hω : ∀ k, 0 < (T.disc f yl yr θe).ω k := fun k => by
    change 0 < T.len (T.elemOf k) / 2
    exact half_pos (T.len_pos _)
  have hy : ∀ k, ((T.disc f yl yr θe).toConic K0 F0 ϑ0).u x k ∈ interior K0 := hx.1
  obtain ⟨W, hW⟩ : ∃ W : Fin (2 * (T.K + 1)) → EuclideanSpace ℝ (Fin 1) → ℝ, W = fun k v =>
      (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k * hess (smoothedEnergy K0 F0
        (μ * (T.disc f yl yr θe).θ k / (T.disc f yl yr θe).ω k))
        ((T.disc f yl yr θe).nodalGrad x k) v := ⟨_, rfl⟩
  have hW' : ∀ k v, W k v = (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k *
      hess (smoothedEnergy K0 F0 (μ * θe (T.elemOf k) / (T.len (T.elemOf k) / 2)))
        (EuclideanSpace.single 0 (T.bslope yl yr (T.elemOf k) + T.slope (T.elemOf k) x.1))
        (EuclideanSpace.single (0 : Fin 1) 1) * v 0 ^ 2 := fun k v => by
    rw [hW]
    simp only
    rw [Mesh1.disc_nodalGrad, hess_one_dim]
    ring
  have hP71 := Mesh1.gradStabBound_of_bounds T hθ hP.θ_sum hGm0 hEb W hW'
  have hWs : W = fun k v => μ * schur F0 (((T.disc f yl yr θe).toConic K0 F0 ϑ0).u x k) v := by
    funext k v
    rw [hW]
    exact Discretization.hess_smoothed_central hP hω hμ hx k v
  rw [hWs] at hP71
  have hschur := (Discretization.gradStabBound_smul (D := T.disc f yl yr θe)
    (fun k => schur F0 (((T.disc f yl yr θe).toConic K0 F0 ϑ0).u x k)) hμ _).1 hP71
  have hsup0 : 0 ≤ ⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k :=
    Real.iSup_nonneg fun k => (div_pos (hω k) (hθ k)).le
  have hGM : 0 ≤ GM / Gm := div_nonneg (hGm0.le.trans ((hEb 0).1.trans (hEb 0).2)) hGm0.le
  exact (reduction_to_gradients K0 F0 ϑ0 (T.disc f yl yr θe) hP hy).2 _ (by positivity) hschur

end Far

set_option maxHeartbeats 1600000 in
/-- **Theorem `t:mesh1d` (c).** -/
theorem one_dimension_mesh_c (K0 : Set (EuclideanSpace ℝ (Fin (1 + 2))))
    (F0 : EuclideanSpace ℝ (Fin (1 + 2)) → ℝ) (ϑ0 : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    {ξl ξr yl yr : ℝ} (hξ : ξl < ξr) {R : Set ℝ} (hR : IsCompact R)
    (hRreg : ∀ r ∈ R, IsRegularGradient K0 F0 (EuclideanSpace.single 0 r))
    (hconv : StrictConvexOn ℝ Set.univ (energy1 K0))
    (hsuper : Tendsto (fun r => energy1 K0 r / |r|) (cocompact ℝ) atTop) {h₀ : ℝ}
    (hgrad : ∀ (T : Mesh1) (θe : Fin (T.K + 1) → ℝ), T.v 0 = ξl → T.v (Fin.last _) = ξr →
      (∀ e, T.len e ≤ h₀) → ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing →
      ∀ xs, ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsSolution xs →
        ∀ k, (T.disc f yl yr θe).nodalGrad xs k 0 ∈ R) :
    ∀ r₀ μp : ℝ, 0 < μp → ∃ Λbar : ℝ, 1 ≤ Λbar ∧
      ∀ (T : Mesh1) (θe : Fin (T.K + 1) → ℝ), T.v 0 = ξl → T.v (Fin.last _) = ξr →
        (∀ e, T.len e ≤ h₀) → ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing →
        (T.disc f yl yr θe).rθ ≤ r₀ → ∀ μ₀, 0 < μ₀ → μ₀ ≤ μp * (T.disc f yl yr θe).ωθ →
          (∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsCentral μ x →
            ((T.disc f yl yr θe).toConic K0 F0 ϑ0).StabBound
              (((T.disc f yl yr θe).toConic K0 F0 ϑ0).u x) Λbar) ∧
          ((T.disc f yl yr θe).toConic K0 F0 ϑ0).ϑbar * μ₀ ≤ ϑ0 * μp * (ξr - ξl) := by
  intro r₀ μp hμp
  by_cases hex : ∃ (T : Mesh1) (θe : Fin (T.K + 1) → ℝ),
      ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing
  swap
  · exact ⟨1, le_rfl, fun T θe _ _ _ hP => absurd ⟨T, θe, hP⟩ hex⟩
  obtain ⟨T₀, θe₀, hP₀⟩ := hex
  have hω₀ : ∀ k, 0 < (T₀.disc f yl yr θe₀).ω k := fun k => by
    change 0 < T₀.len (T₀.elemOf k) / 2
    exact half_pos (T₀.len_pos _)
  have hS : SlackHyp K0 F0 ϑ0 := (T₀.disc f yl yr θe₀).slackHyp hP₀ hω₀
  have hE : EnergyHyp K0 := hS.energyHyp
  have h : Argmin.Hyp (energy1 K0) := ⟨hconv, hsuper⟩
  have hdom : ∀ ζ, ∃ s, stq s 1 (EuclideanSpace.single (0 : Fin 1) ζ) ∈ interior K0 := by
    obtain ⟨x₀, hx₀⟩ := hP₀.primal
    have h1 := hx₀ (⟨0, by positivity⟩ : Fin (2 * (T₀.K + 1)))
    rw [Discretization.u_toConic, Mesh1.disc_nodalGrad] at h1
    exact slackDom_all hE hconv h1
  clear hω₀ hP₀
  -- the constants of Theorem `t:endpath`
  obtain ⟨δ, μbar, L1, L2, lam, L3, hEC⟩ := endConstants_exist hS hE hR hRreg
  have hR'c : IsCompact ((fun r => EuclideanSpace.single (0 : Fin 1) r) '' R) :=
    hR.image continuous_single_one
  obtain ⟨c₀, hc₀, hend⟩ := end_of_path (d := 1) δ μbar L1 L2 lam L3
  -- the constant `Q` of (a)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = sSup ((fun r => hess (energy K0) (EuclideanSpace.single 0 r)
      (EuclideanSpace.single (0 : Fin 1) 1)) '' R) / sInf ((fun r => hess (energy K0)
      (EuclideanSpace.single 0 r) (EuclideanSpace.single (0 : Fin 1) 1)) '' R) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    have hpos : ∀ r ∈ R, 0 < hess (energy K0) (EuclideanSpace.single 0 r)
        (EuclideanSpace.single (0 : Fin 1) 1) := fun r hr' =>
      (hRreg r hr').2 _ (by
        intro h0
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
        simp at this)
    rw [hQ]
    exact div_nonneg (Real.sSup_nonneg fun _ ⟨r, hr', hrr⟩ => hrr ▸ (hpos r hr').le)
      (Real.sInf_nonneg fun _ ⟨r, hr', hrr⟩ => hrr ▸ (hpos r hr').le)
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = max r₀ 1 := ⟨_, rfl⟩
  have hr₁1 : 1 ≤ r₁ := hr₁ ▸ le_max_right _ _
  have hr₀r₁ : r₀ ≤ r₁ := hr₁ ▸ le_max_left _ _
  obtain ⟨μm, hμm⟩ : ∃ μm, μm = c₀ / (4 * r₁ * (1 + Real.sqrt r₁ * Q) ^ 2) := ⟨_, rfl⟩
  have hμm0 : 0 < μm := by rw [hμm]; positivity
  obtain ⟨μlo, hμlo⟩ : ∃ μlo, μlo = min μm μp := ⟨_, rfl⟩
  have hμlo0 : 0 < μlo := hμlo ▸ lt_min hμm0 hμp
  have hμlom : μlo ≤ μm := hμlo ▸ min_le_left _ _
  have hμlop : μlo ≤ μp := hμlo ▸ min_le_right _ _
  -- uniform bounds on the smoothed energy and on the gradients
  obtain ⟨ζbar, hζbar⟩ : ∃ ζbar, ζbar = (yr - yl) / (ξr - ξl) := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ := hdom 0
  obtain ⟨s2, hs2⟩ := hdom (ζbar - 1)
  obtain ⟨s3, hs3⟩ := hdom (ζbar + 1)
  obtain ⟨cL, hcL⟩ := smoothed_lower hS hE h hμp
  obtain ⟨Mf₀, hMf₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc ξl ξr))
  have hMfb : ∀ t ∈ Icc ξl ξr, |f t| ≤ max Mf₀ 0 := fun t ht => by
    have := hMf₀ t ht; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hPm0 : 0 ≤ (ξr - ξl) * max Mf₀ 0 := mul_nonneg (by linarith) (le_max_right _ _)
  obtain ⟨Z, hZ⟩ := uniform_bound h cL ((ξr - ξl) * max Mf₀ 0)
    (s0 + μp * |F0 (stq s0 1 (EuclideanSpace.single 0 0))|)
    (s2 + μp * |F0 (stq s2 1 (EuclideanSpace.single 0 (ζbar - 1)))|)
    (s3 + μp * |F0 (stq s3 1 (EuclideanSpace.single 0 (ζbar + 1)))|) ζbar hPm0
  -- bounds on `g''` over `[μ₋, μ₊] × [-Z, Z]`
  have hboxc : IsCompact (Icc μlo μp ×ˢ Icc (-max Z 0) (max Z 0)) :=
    isCompact_Icc.prod isCompact_Icc
  have hboxne : (Icc μlo μp ×ˢ Icc (-max Z 0) (max Z 0)).Nonempty :=
    ⟨(μlo, 0), ⟨⟨le_rfl, hμlop⟩, ⟨by linarith [le_max_right Z 0], le_max_right _ _⟩⟩⟩
  have hG2c : ContinuousOn (fun p : ℝ × ℝ => hess (smoothedEnergy K0 F0 p.1)
      (EuclideanSpace.single 0 p.2) (EuclideanSpace.single (0 : Fin 1) 1))
      (Icc μlo μp ×ˢ Icc (-max Z 0) (max Z 0)) := fun p hp =>
    (continuousAt_hess_smoothed hS hdom (μ₀ := p.1) (ζ₀ := p.2)
      (lt_of_lt_of_le hμlo0 hp.1.1)).1.continuousWithinAt
  obtain ⟨p₁, hp₁, hmin₁⟩ := hboxc.exists_isMinOn hboxne hG2c
  obtain ⟨p₂, hp₂, hmax₂⟩ := hboxc.exists_isMaxOn hboxne hG2c
  have hGm0 : 0 < hess (smoothedEnergy K0 F0 p₁.1) (EuclideanSpace.single 0 p₁.2)
      (EuclideanSpace.single (0 : Fin 1) 1) :=
    (continuousAt_hess_smoothed hS hdom (μ₀ := p₁.1) (ζ₀ := p₁.2)
      (lt_of_lt_of_le hμlo0 hp₁.1.1)).2
  obtain ⟨Gm, hGm⟩ : ∃ Gm, Gm = hess (smoothedEnergy K0 F0 p₁.1) (EuclideanSpace.single 0 p₁.2)
      (EuclideanSpace.single (0 : Fin 1) 1) := ⟨_, rfl⟩
  obtain ⟨GM, hGM⟩ : ∃ GM, GM = hess (smoothedEnergy K0 F0 p₂.1) (EuclideanSpace.single 0 p₂.2)
      (EuclideanSpace.single (0 : Fin 1) 1) := ⟨_, rfl⟩
  rw [← hGm] at hGm0
  have hGMGm : 0 ≤ GM / Gm := by
    refine div_nonneg (hGm0.le.trans ?_) hGm0.le
    rw [hGm, hGM]; exact isMinOn_iff.1 hmin₁ p₂ hp₂
  have hminb : ∀ a b, a ∈ Icc μlo μp → b ∈ Icc (-max Z 0) (max Z 0) →
      Gm ≤ hess (smoothedEnergy K0 F0 a) (EuclideanSpace.single 0 b)
        (EuclideanSpace.single (0 : Fin 1) 1) := fun a b ha hb => by
    have := isMinOn_iff.1 hmin₁ (a, b) ⟨ha, hb⟩
    rw [hGm]
    exact this
  have hmaxb : ∀ a b, a ∈ Icc μlo μp → b ∈ Icc (-max Z 0) (max Z 0) →
      hess (smoothedEnergy K0 F0 a) (EuclideanSpace.single 0 b)
        (EuclideanSpace.single (0 : Fin 1) 1) ≤ GM := fun a b ha hb => by
    have := isMaxOn_iff.1 hmax₂ (a, b) ⟨ha, hb⟩
    rw [hGM]
    exact this
  clear hmin₁ hmax₂ hG2c
  refine ⟨max (1 + 3 / 2 * (Real.sqrt 2 * (1 + Real.sqrt r₁ * Q)))
    (1 + Real.sqrt 2 * (1 + Real.sqrt r₁ * (GM / Gm))), ?_,
    fun T θe hl hr hlenh hP hrθ μ₀ hμ₀ hμ₀p => ?_⟩
  · have : 0 ≤ Real.sqrt 2 * (1 + Real.sqrt r₁ * (GM / Gm)) := by positivity
    exact le_trans (by linarith) (le_max_right _ _)
  -- facts about the mesh
  have hθ : ∀ k, 0 < (T.disc f yl yr θe).θ k := hP.θ_pos
  have hθsum : ∑ k, (T.disc f yl yr θe).θ k = 1 := hP.θ_sum
  have hω : ∀ k, 0 < (T.disc f yl yr θe).ω k := fun k => by
    change 0 < T.len (T.elemOf k) / 2
    exact half_pos (T.len_pos _)
  have hθe : ∀ e, 0 < θe e := fun e => by
    have h' := hθ (⟨2 * e, by omega⟩ : Fin (2 * (T.K + 1)))
    change 0 < θe (T.elemOf _) at h'
    rwa [Mesh1.elemOf_two_mul] at h'
  have hlen0 : ∑ e, T.len e = ξr - ξl := by rw [T.sum_len, hl, hr]
  have hn : 0 < (T.disc f yl yr θe).n := by change 0 < 2 * (T.K + 1); omega
  have hωθ : 0 < (T.disc f yl yr θe).ωθ := Discretization.ωθ_pos hn hθ hω
  have hωsum : ∑ k, (T.disc f yl yr θe).ω k = ξr - ξl := by
    change ∑ k, T.len (T.elemOf k) / 2 = _
    rw [T.sum_elemOf (fun e => T.len e / 2), ← hlen0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hωθle : (T.disc f yl yr θe).ωθ ≤ ξr - ξl :=
    hωsum ▸ Discretization.ωθ_le_sum (D := T.disc f yl yr θe) hθ hθsum
  refine ⟨fun μ hμ hμμ₀ x hx => ?_, ?_⟩
  swap
  · -- `ϑ̄ μ₀ ≤ ϑ₀ μ₊ |Ω|`
    have hϑbar : ((T.disc f yl yr θe).toConic K0 F0 ϑ0).ϑbar = ϑ0 := by
      simp only [ConicProgram.ϑbar]
      rw [← Finset.sum_mul, hθsum, one_mul]
    rw [hϑbar]
    have : μ₀ ≤ μp * (ξr - ξl) := hμ₀p.trans (mul_le_mul_of_nonneg_left hωθle hμp.le)
    have hϑ0 : 1 ≤ ϑ0 := hS.ϑ_ge_one
    nlinarith
  have hy : ∀ k, ((T.disc f yl yr θe).toConic K0 F0 ϑ0).u x k ∈ interior K0 := hx.1
  have hsup0 : 0 ≤ ⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k :=
    Real.iSup_nonneg fun k => (div_pos (hω k) (hθ k)).le
  have hκ : (⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) / (ξr - ξl) ≤ r₁ :=
    (div_le_div_of_nonneg_left hsup0 hωθ hωθle).trans (hrθ.trans hr₀r₁)
  have hsκ : Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) /
      (ξr - ξl)) ≤ Real.sqrt r₁ := Real.sqrt_le_sqrt hκ
  rcases Nat.eq_zero_or_pos T.K with hK | hK
  · -- no interior vertex: `𝒬 = 0`, and `Λ_∞ ≤ 1` by Lemma `l:reduction`
    have hzero : (T.disc f yl yr θe).GradStabBound
        (fun k => schur F0 (((T.disc f yl yr θe).toConic K0 F0 ϑ0).u x k)) 0 := by
      intro q z _
      have hz : ∀ k, (T.disc f yl yr θe).grad k z = 0 := fun k => by
        have : z = 0 := by
          ext i
          have hi : (i : ℕ) < T.K := i.2
          omega
        rw [this, map_zero]
      simp only [hz]
      have h0 : ∀ k, schur F0 (((T.disc f yl yr θe).toConic K0 F0 ϑ0).u x k) 0 = 0 := fun k =>
        schur_zero F0 _ (barrier_hessOp_posDef hS.barrier (hy k))
      simp only [h0, Real.sqrt_zero, zero_mul]
      exact Real.iSup_le (fun _ => le_rfl) le_rfl
    refine ConicProgram.StabBoundW.mono
      ((reduction_to_gradients K0 F0 ϑ0 (T.disc f yl yr θe) hP hy).2 0 le_rfl hzero) ?_
    have : 0 ≤ Real.sqrt 2 * (1 + Real.sqrt r₁ * (GM / Gm)) := by positivity
    exact le_trans (by linarith) (le_max_right _ _)
  -- a solution, the central path, and parts (a) and (b)
  obtain ⟨xs, hxs⟩ := ConicProgram.exists_solution hP
  have hxR : ∀ k, (T.disc f yl yr θe).nodalGrad xs k ∈
      (fun r => EuclideanSpace.single (0 : Fin 1) r) '' R := fun k =>
    ⟨_, hgrad T θe hl hr hlenh hP xs hxs k, by ext i; fin_cases i; simp⟩
  choose! xc hxc using fun μ (hμ : 0 < μ) =>
    ((ConicProgram.central_path ((T.disc f yl yr θe).toConic K0 F0 ϑ0) hP).1 μ hμ).exists
  have hab := one_dimension_mesh_ab K0 F0 ϑ0 f hR hRreg hgrad T θe hl hr hlenh hP xs hxs
  dsimp only at hab
  rw [← hQ] at hab
  obtain ⟨hA, hB⟩ := hab
  have hΛsle : (T.disc f yl yr θe).gradStab ((T.disc f yl yr θe).wStar K0 xs) ≤
      Real.sqrt 2 * (1 + Real.sqrt r₁ * Q) := by
    refine (Discretization.gradStab_le (by positivity) hA).trans ?_
    gcongr
  have hendT := hend K0 F0 ϑ0 _ hR'c hEC (T.disc f yl yr θe) hP hω xs hxs hxR xc hxc
  dsimp only at hendT
  obtain ⟨h1, -⟩ := hendT
  by_cases hμ1 : μ ≤ c₀ * (T.disc f yl yr θe).ωθ /
      ((T.disc f yl yr θe).gradStab ((T.disc f yl yr θe).wStar K0 xs) *
        (1 + (T.disc f yl yr θe).gradStab ((T.disc f yl yr θe).wStar K0 xs)))
  · -- the end of the path: Theorem `t:endpath`
    have hst := (h1 μ hμ hμ1).2
    rw [ConicProgram.isCentral_unique hP hx (hxc μ hμ)]
    refine ConicProgram.StabBoundW.mono hst ?_
    exact le_trans (by linarith) (le_max_left _ _)
  -- away from the end of the path
  push Not at hμ1
  have hμ1' := (hB hK c₀ hc₀).trans hμ1.le
  have hωθe : ∀ e, (T.disc f yl yr θe).ωθ ≤ T.len e / 2 / θe e := fun e => by
    have := Discretization.ωθ_le (D := T.disc f yl yr θe) (⟨2 * e, by omega⟩ : Fin (2 * (T.K + 1)))
    change _ ≤ T.len (T.elemOf _) / 2 / θe (T.elemOf _) at this
    rwa [Mesh1.elemOf_two_mul] at this
  have hsupe : ∀ e, T.len e / 2 / θe e ≤ r₁ * (T.disc f yl yr θe).ωθ := fun e => by
    have h1 : T.len e / 2 / θe e ≤ ⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k := by
      have := le_ciSup (f := fun k => (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k)
        (Finite.bddAbove_range _) (⟨2 * e, by omega⟩ : Fin (2 * (T.K + 1)))
      change T.len (T.elemOf _) / 2 / θe (T.elemOf _) ≤ _ at this
      rwa [Mesh1.elemOf_two_mul] at this
    have h2 : (⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) ≤
        r₁ * (T.disc f yl yr θe).ωθ := by
      have := hrθ.trans hr₀r₁
      unfold Discretization.rθ at this
      rwa [div_le_iff₀ hωθ] at this
    exact h1.trans h2
  have hμe : ∀ e, μ * θe e / (T.len e / 2) = μ / (T.len e / 2 / θe e) := fun e => by
    field_simp [(hθe e).ne', (T.len_pos e).ne']
  have hμe0 : ∀ e, 0 < μ * θe e / (T.len e / 2) := fun e =>
    div_pos (mul_pos hμ (hθe e)) (half_pos (T.len_pos e))
  have hμe_le : ∀ e, μ * θe e / (T.len e / 2) ≤ μp := fun e => by
    have hpos : 0 < T.len e / 2 / θe e := div_pos (half_pos (T.len_pos e)) (hθe e)
    rw [hμe, div_le_iff₀ hpos]
    calc μ ≤ μ₀ := hμμ₀
      _ ≤ μp * (T.disc f yl yr θe).ωθ := hμ₀p
      _ ≤ μp * (T.len e / 2 / θe e) := mul_le_mul_of_nonneg_left (hωθe e) hμp.le
  have hμe_ge : ∀ e, μlo ≤ μ * θe e / (T.len e / 2) := fun e => by
    have hpos : 0 < T.len e / 2 / θe e := div_pos (half_pos (T.len_pos e)) (hθe e)
    rw [hμe]
    refine hμlom.trans ?_
    rw [le_div_iff₀ hpos]
    have hq1 : (1 + Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k /
        (T.disc f yl yr θe).θ k) / (ξr - ξl)) * Q) ^ 2 ≤ (1 + Real.sqrt r₁ * Q) ^ 2 := by
      have h0 : 0 ≤ Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) /
          (ξr - ξl)) * Q := by positivity
      have : Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) /
          (ξr - ξl)) * Q ≤ Real.sqrt r₁ * Q := mul_le_mul_of_nonneg_right hsκ hQ0
      nlinarith
    calc μm * (T.len e / 2 / θe e) ≤ μm * (r₁ * (T.disc f yl yr θe).ωθ) :=
          mul_le_mul_of_nonneg_left (hsupe e) hμm0.le
      _ = c₀ * (T.disc f yl yr θe).ωθ / (4 * (1 + Real.sqrt r₁ * Q) ^ 2) := by
          rw [hμm]; field_simp
      _ ≤ c₀ * (T.disc f yl yr θe).ωθ / (4 * (1 + Real.sqrt ((⨆ k,
            (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) / (ξr - ξl)) * Q) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ μ := hμ1'
  -- the fluxes and the bound on the gradients
  obtain ⟨C, hC⟩ := central_flux T f yl yr θe hP hdom hμ hx
  have hζZ : ∀ e, |T.bslope yl yr e + T.slope e x.1| ≤ Z := by
    refine hZ (T.K + 1) T.len (fun e => T.bslope yl yr e + T.slope e x.1)
      (fun e => deriv (fun ζ => smoothedEnergy K0 F0 (μ * θe e / (T.len e / 2))
        (EuclideanSpace.single (0 : Fin 1) ζ)) (T.bslope yl yr e + T.slope e x.1)) (T.Pf f)
      (fun e ζ => smoothedEnergy K0 F0 (μ * θe e / (T.len e / 2))
        (EuclideanSpace.single (0 : Fin 1) ζ))
      T.len_pos (Nat.succ_pos _) ?_ (fun e => convexOn_smoothed1 hS hdom (hμe0 e))
      (fun e => hasDerivAt_smoothed1 hS hdom (hμe0 e) _) ⟨C, hC⟩ ?_
      (fun e z => hcL z _ (hμe0 e) (hμe_le e) (hdom z))
      (fun e => smoothed_upper hS hs0 (hμe0 e) (hμe_le e))
      (fun e => smoothed_upper hS hs2 (hμe0 e) (hμe_le e))
      (fun e => smoothed_upper hS hs3 (hμe0 e) (hμe_le e))
    · have hΩ : ξr - ξl ≠ 0 := (sub_pos.2 hξ).ne'
      simp only [mul_add, Finset.sum_add_distrib, T.sum_len_bslope, T.sum_len_slope, add_zero,
        hlen0, hζbar]
      field_simp
    · intro e
      have := T.abs_Pf_le (f := f) (Mf := max Mf₀ 0) (by rw [hl, hr]; exact hMfb) e
      rwa [hl, hr] at this
  have hEb : ∀ e, Gm ≤ hess (smoothedEnergy K0 F0 (μ * θe e / (T.len e / 2)))
        (EuclideanSpace.single 0 (T.bslope yl yr e + T.slope e x.1))
        (EuclideanSpace.single (0 : Fin 1) 1) ∧
      hess (smoothedEnergy K0 F0 (μ * θe e / (T.len e / 2)))
        (EuclideanSpace.single 0 (T.bslope yl yr e + T.slope e x.1))
        (EuclideanSpace.single (0 : Fin 1) 1) ≤ GM := fun e =>
    ⟨hminb _ _ ⟨hμe_ge e, hμe_le e⟩ (abs_le.1 ((hζZ e).trans (le_max_left _ _))),
      hmaxb _ _ ⟨hμe_ge e, hμe_le e⟩ (abs_le.1 ((hζZ e).trans (le_max_left _ _)))⟩
  have hfar := stab_far T hP hμ hx hGm0 hEb
  rw [hlen0] at hfar
  refine ConicProgram.StabBoundW.mono hfar ?_
  refine le_trans ?_ (le_max_right _ _)
  have : Real.sqrt ((⨆ k, (T.disc f yl yr θe).ω k / (T.disc f yl yr θe).θ k) / (ξr - ξl)) *
      (GM / Gm) ≤ Real.sqrt r₁ * (GM / Gm) := mul_le_mul_of_nonneg_right hsκ hGMGm
  have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  nlinarith

end IPM
