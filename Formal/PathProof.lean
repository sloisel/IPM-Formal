module

public import Formal.CentralBasics
public import Formal.Projections

/-!
# Lemmas for Proposition 2.3 (the central path)

Stationary points of `φ(·; μ)` are central and central points are unique (convexity); the dual
`λ(μ)` is strictly feasible with gap `ϑ̄ μ`; and the lower bounds behind the existence of central
points: barriers decrease at most logarithmically, interior dual points are coercive on the cone.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology

namespace IPM

/-! ### Barriers -/

section BarrierBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → ℝ} {ϑ : ℝ}

/-- The interior of a regular cone is convex. -/
lemma IsRegularCone.convex_interior (hK : IsRegularCone K) : Convex ℝ (interior K) :=
  hK.2.1.interior

/-- The segment between two interior points lies in the interior. -/
lemma segment_mem_interior (hK : IsRegularCone K) {x y : E} (hx : x ∈ interior K)
    (hy : y ∈ interior K) : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ interior K := by
  intro t ht
  have := hK.convex_interior hx hy (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1
    (by ring : (1 - t) + t = 1)
  convert this using 1
  module

/-- The tangent inequality between two interior points. -/
lemma barrier_tangent' (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {x y : E}
    (hx : x ∈ interior K) (hy : y ∈ interior K) :
    F x + inner ℝ (gradient F x) (y - x) ≤ F y := by
  have := barrier_tangent hF (segment_mem_interior hK hx hy)
  rwa [add_sub_cancel] at this

/-- The strict tangent inequality between two distinct interior points. -/
lemma barrier_tangent_strict (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {x y : E}
    (hx : x ∈ interior K) (hy : y ∈ interior K) (hxy : x ≠ y) :
    F x + inner ℝ (gradient F x) (y - x) < F y := by
  -- the midpoint `m`: `F(m) < (F(x) + F(y))/2` and `F(m) ≥ F(x) + ⟨∇F(x), y - x⟩/2`
  have hm : x + (1 / 2 : ℝ) • (y - x) ∈ interior K :=
    segment_mem_interior hK hx hy _ ⟨by norm_num, by norm_num⟩
  have h1 := barrier_tangent' hK hF hx hm
  have h2 := hF.2.1.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have e : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = x + (1 / 2 : ℝ) • (y - x) := by module
  rw [e] at h2
  have e2 : x + (1 / 2 : ℝ) • (y - x) - x = (1 / 2 : ℝ) • (y - x) := by abel
  rw [e2, real_inner_smul_right] at h1
  simp only [smul_eq_mul] at h2
  linarith

/-- `0` is not an interior point of the cone of a barrier with `ϑ ≠ 0`. -/
lemma barrier_ne_zero (hF : IsLHSCBarrier K F ϑ) (hϑ : ϑ ≠ 0) {u : E} (hu : u ∈ interior K) :
    u ≠ 0 := by
  rintro rfl
  have := hF.2.2.2.2 0 hu 2 two_pos
  rw [smul_zero] at this
  have hlog : Real.log 2 ≠ 0 := by positivity
  have : ϑ * Real.log 2 = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hϑ h
  · exact hlog h

/-- **Barriers decrease at most logarithmically:** `F(u) ≥ C - ϑ log ‖u‖` on `int K`. -/
lemma barrier_lower_log (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) (hϑ : ϑ ≠ 0) :
    ∃ C, ∀ u ∈ interior K, C - ϑ * Real.log ‖u‖ ≤ F u := by
  obtain ⟨e, he⟩ := hK.2.2.2.1
  refine ⟨F e - ‖gradient F e‖ + ϑ, fun u hu => ?_⟩
  have hu0 := barrier_ne_zero hF hϑ hu
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set v := ‖u‖⁻¹ • u with hv
  have hvK : v ∈ interior K := hK.smul_mem_interior hu (inv_pos.2 hn)
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have huv : u = ‖u‖ • v := by rw [hv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hFu : F u = F v - ϑ * Real.log ‖u‖ := by
    conv_lhs => rw [huv]
    exact hF.2.2.2.2 v hvK _ hn
  obtain ⟨-, h2, -, -⟩ := barrier_homogeneity hK hF he
  have ht := barrier_tangent' hK hF he hvK
  rw [inner_sub_right, h2] at ht
  have hcs : -‖gradient F e‖ ≤ inner ℝ (gradient F e) v := by
    have := abs_real_inner_le_norm (gradient F e) v
    rw [hv1, mul_one] at this
    linarith [neg_abs_le (inner ℝ (gradient F e) v)]
  rw [hFu]
  linarith

/-- **Monotonicity of the gradient:** `⟨∇F(u + v) - ∇F(u), v⟩ ≥ r²/(1 + r)` with `r = ‖v‖_u`, when
`u` and `u + v` are interior. -/
lemma barrier_grad_monotone (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u v : E}
    (hu : u ∈ interior K) (huv : u + v ∈ interior K) :
    localNorm F u v ^ 2 / (1 + localNorm F u v) ≤
      inner ℝ (gradient F (u + v) - gradient F u) v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [localNorm_zero_right]
  obtain ⟨r, hr⟩ : ∃ r, r = localNorm F u v := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 ≤ r := hr ▸ wNorm_nonneg _ _
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, u + t • v ∈ interior K := fun t ht => by
    have := segment_mem_interior hK hu huv t ht
    rwa [add_sub_cancel_left] at this
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + t * r := fun t ht => by nlinarith [ht.1]
  have hr2 : hess F u v = r ^ 2 := by rw [hr]; exact (localNorm_sq hF hu v).symm
  have hcomp := comparison (f := fun t => inner ℝ (gradient F u) v + (r - r / (1 + t * r)))
    (g := fun t => inner ℝ (gradient F (u + t • v)) v) (f' := fun t => r ^ 2 / (1 + t * r) ^ 2)
    (g' := fun t => hess F (u + t • v) v) (a := 0) (b := 1)
    (continuousOn_of_hasDerivAt fun t ht => (hasDerivAt_r_div_line' (hpos t ht)).const_add _)
    (continuousOn_of_hasDerivAt fun t ht =>
      hasDerivAt_line_grad isOpen_interior hF.contDiff v (hseg t ht))
    (fun t ht => (hasDerivAt_r_div_line' (hpos t (Set.Ico_subset_Icc_self ht))).const_add _)
    (fun t ht => hasDerivAt_line_grad isOpen_interior hF.contDiff v
      (hseg t (Set.Ico_subset_Icc_self ht)))
    (fun t ht => by
      have := barrier_line_lower hF hv hseg t (Set.Ico_subset_Icc_self ht)
      rwa [hr2, ← hr] at this)
    (by simp) 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, one_mul] at hcomp
  rw [inner_sub_left]
  have e : r - r / (1 + r) = r ^ 2 / (1 + r) := by
    have : (1 + r) ≠ 0 := by positivity
    field_simp
    ring
  linarith

end BarrierBounds

/-- **Interior dual points are coercive on the cone:** `⟨λ, v⟩ ≥ γ ‖v‖` on `K`. -/
lemma dual_interior_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {l : E} (hl : l ∈ interior (dualCone K)) :
    ∃ γ > 0, ∀ v ∈ K, γ * ‖v‖ ≤ inner ℝ l v := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hl)
  refine ⟨r / 2, half_pos hr, fun v hv => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hw : l - (r / 2 * ‖v‖⁻¹) • v ∈ dualCone K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc, inv_mul_cancel₀ hn.ne',
      mul_one]
    linarith)
  have := hw v hv
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
  have e : r / 2 * ‖v‖⁻¹ * ‖v‖ ^ 2 = r / 2 * ‖v‖ := by field_simp
  linarith

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : ConicProgram X}

/-- The strictly feasible set is convex. -/
lemma interior_convex (hP : P.Standing) {x y : X} (hx : P.Interior x) (hy : P.Interior y)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : P.Interior (x + t • (y - x)) := by
  intro k
  have e : P.u (x + t • (y - x)) k = P.u x k + t • (P.u y k - P.u x k) := by
    rw [u_add_smul, u_sub_u]
  rw [e]
  exact segment_mem_interior (hP.cone k) (hx k) (hy k) t ht

/-- The convexity inequality `θ_min φ(y) ≥ θ_min φ(x) + θ_min ∇φ(x)ᵀ(y - x)`. -/
lemma φ_tangent (hP : P.Standing) (μ : ℝ) {x y : X} (hx : P.Interior x) (hy : P.Interior y) :
    P.φ μ x * P.θmin + P.gradPhi μ x (y - x) ≤ P.φ μ y * P.θmin := by
  have hθ := hP.θmin_pos
  unfold φ gradPhi
  rw [div_mul_cancel₀ _ hθ.ne', div_mul_cancel₀ _ hθ.ne']
  have hk : ∀ k, P.θ k * P.F k (P.u x k) +
      P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k (y - x)) ≤
      P.θ k * P.F k (P.u y k) := fun k => by
    rw [← mul_add, ← u_sub_u]
    exact mul_le_mul_of_nonneg_left
      (barrier_tangent' (hP.cone k) (hP.barrier k) (hx k) (hy k)) (hP.θ_pos k).le
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  rw [Finset.sum_add_distrib] at hs
  have hc : P.c (y - x) / μ = P.c y / μ - P.c x / μ := by rw [map_sub, sub_div]
  linarith

/-- **Stationary points are central.** -/
lemma isCentral_of_stationary (hP : P.Standing) {μ : ℝ} {x : X} (hx : P.Interior x)
    (h : ∀ d, P.gradPhi μ x d = 0) : P.IsCentral μ x := by
  refine ⟨hx, fun y hy => ?_⟩
  have := φ_tangent hP μ hx hy
  rw [h, add_zero] at this
  exact le_of_mul_le_mul_right this hP.θmin_pos

/-- **Central points are unique.** -/
lemma isCentral_unique (hP : P.Standing) {μ : ℝ} {x y : X} (hx : P.IsCentral μ x)
    (hy : P.IsCentral μ y) : x = y := by
  by_contra hxy
  obtain ⟨k, hk⟩ := hP.Gv_injective (sub_ne_zero.2 (Ne.symm hxy))
  have hθ := hP.θmin_pos
  have hstat := hx.gradPhi_eq_zero hP (y - x)
  -- the tangent inequality, strict at the node `k`
  have hk' : P.u x k ≠ P.u y k := by
    intro h
    apply hk
    rw [← u_sub_u, h, sub_self]
  have hlt : ∀ j, P.θ j * P.F j (P.u x j) +
      P.θ j * inner ℝ (gradient (P.F j) (P.u x j)) (P.G j (y - x)) ≤
      P.θ j * P.F j (P.u y j) := fun j => by
    rw [← mul_add, ← u_sub_u]
    exact mul_le_mul_of_nonneg_left
      (barrier_tangent' (hP.cone j) (hP.barrier j) (hx.1 j) (hy.1 j)) (hP.θ_pos j).le
  have hstrict : P.θ k * P.F k (P.u x k) +
      P.θ k * inner ℝ (gradient (P.F k) (P.u x k)) (P.G k (y - x)) <
      P.θ k * P.F k (P.u y k) := by
    rw [← mul_add, ← u_sub_u]
    exact mul_lt_mul_of_pos_left
      (barrier_tangent_strict (hP.cone k) (hP.barrier k) (hx.1 k) (hy.1 k) hk') (hP.θ_pos k)
  have hs := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hlt j)
    ⟨k, Finset.mem_univ k, hstrict⟩
  rw [Finset.sum_add_distrib] at hs
  have hxy' := hx.2 y hy.1
  have hyx := hy.2 x hx.1
  unfold gradPhi at hstat
  unfold φ at hxy' hyx
  rw [div_le_div_iff_of_pos_right hθ] at hxy' hyx
  have hc : P.c (y - x) / μ = P.c y / μ - P.c x / μ := by rw [map_sub, sub_div]
  linarith

/-- The dual of a central point is strictly feasible, with gap `ϑ̄ μ`. -/
lemma IsCentral.strictlyFeasible (hP : P.Standing) {μ : ℝ} (hμ : 0 < μ) {x : X}
    (h : P.IsCentral μ x) :
    P.StrictlyFeasible x (P.centralDual μ x) ∧ P.gap x (P.centralDual μ x) = P.ϑbar * μ := by
  refine ⟨⟨h.1, fun k => ?_, h.dualEq hP hμ⟩, ?_⟩
  · have h1 := (barrier_dual_interior (hP.cone k) (hP.barrier k) (h.1 k)).1
    have := smul_mem_interior_dualCone h1 (mul_pos hμ (hP.θ_pos k))
    simpa [centralDual, smul_neg, neg_smul] using this
  · unfold gap ϑbar
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨-, h2, -, -⟩ := barrier_homogeneity (hP.cone k) (hP.barrier k) (h.1 k)
    simp only [centralDual, real_inner_smul_left, h2]
    ring

/-! ### Existence of central points -/

/-- The nodal lower bound `θ_k F_k(u) + ⟨λ̃_k, u⟩/μ ≥ B_k + γ_k ‖u‖ / (2μ)` on `int K_k`, for a
strictly feasible dual `λ̃`. -/
lemma node_lower (hP : P.Standing) {μ : ℝ} (hμ : 0 < μ) {lt : P.Y}
    (hlt : ∀ k, lt k ∈ interior (dualCone (P.K k))) :
    ∃ B γ : Fin P.n → ℝ, (∀ k, 0 < γ k) ∧ ∀ k, ∀ u ∈ interior (P.K k),
      B k + γ k * ‖u‖ / (2 * μ) ≤ P.θ k * P.F k u + inner ℝ (lt k) u / μ := by
  choose C hC using fun k => barrier_lower_log (hP.cone k) (hP.barrier k) (hP.ϑ_pos k).ne'
  choose γ hγ hγK using fun k => dual_interior_coercive (hlt k)
  refine ⟨fun k => P.θ k * C k + P.θ k * P.ϑ k *
      (1 + Real.log (γ k / (2 * μ * P.θ k * P.ϑ k))), γ, hγ, fun k u hu => ?_⟩
  have hθ := hP.θ_pos k
  have hϑ := hP.ϑ_pos k
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 (barrier_ne_zero (hP.barrier k) hϑ.ne' hu)
  set s := γ k / (2 * μ * P.θ k * P.ϑ k) with hs
  have hs0 : 0 < s := by rw [hs]; exact div_pos (hγ k) (by positivity)
  -- `log t ≤ s t - 1 - log s`
  have hlog : Real.log ‖u‖ ≤ s * ‖u‖ - 1 - Real.log s := by
    have := Real.log_le_sub_one_of_pos (mul_pos hs0 hu0)
    rw [Real.log_mul hs0.ne' hu0.ne'] at this
    linarith
  have h1 := hC k u hu
  have h2 := hγK k u (interior_subset hu)
  have e : P.θ k * P.ϑ k * s = γ k / (2 * μ) := by rw [hs]; field_simp
  have h3 : P.θ k * P.ϑ k * Real.log ‖u‖ ≤
      γ k * ‖u‖ / (2 * μ) - P.θ k * P.ϑ k * (1 + Real.log s) := by
    have := mul_le_mul_of_nonneg_left hlog (mul_pos hθ hϑ).le
    have e2 : P.θ k * P.ϑ k * (s * ‖u‖ - 1 - Real.log s) =
        γ k * ‖u‖ / (2 * μ) - P.θ k * P.ϑ k * (1 + Real.log s) := by
      linear_combination ‖u‖ * e
    linarith
  have h4 : γ k * ‖u‖ / μ ≤ inner ℝ (lt k) u / μ := div_le_div_of_nonneg_right h2 hμ.le
  have h5 : P.θ k * (C k - P.ϑ k * Real.log ‖u‖) ≤ P.θ k * P.F k u :=
    mul_le_mul_of_nonneg_left h1 hθ.le
  have e3 : γ k * ‖u‖ / μ = 2 * (γ k * ‖u‖ / (2 * μ)) := by field_simp
  nlinarith

/-- `θ_min φ(x; μ) = ∑_k (θ_k F_k(u_k) + ⟨λ̃_k, u_k⟩/μ) - ⟨a, λ̃⟩/μ` for `Gᵀλ̃ = c`. -/
lemma φ_decomp {μ : ℝ} (hθ : 0 < P.θmin) {lt : P.Y} (hl : P.DualEq lt) (x : X) :
    P.φ μ x * P.θmin = ∑ k, (P.θ k * P.F k (P.u x k) + inner ℝ (lt k) (P.u x k) / μ) -
      (∑ k, inner ℝ (lt k) (P.a k)) / μ := by
  unfold φ
  rw [div_mul_cancel₀ _ hθ.ne']
  have h2 : ∑ k, inner ℝ (lt k) (P.u x k) / μ =
      P.c x / μ + (∑ k, inner ℝ (lt k) (P.a k)) / μ := by
    rw [← hl x, ← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [u, inner_add_right]
  rw [Finset.sum_add_distrib, h2]
  ring

/-- `φ(·; μ)` is continuous at strictly feasible points. -/
lemma continuousAt_φ (hP : P.Standing) (μ : ℝ) {x : X} (hx : P.Interior x) :
    ContinuousAt (P.φ μ) x := by
  unfold φ
  have h1 : ContinuousAt (fun x => P.c x / μ) x := (P.c.continuous.div_const μ).continuousAt
  have h2 : ContinuousAt (fun x => ∑ k, P.θ k * P.F k (P.u x k)) x := by
    have : ∀ k ∈ (Finset.univ : Finset (Fin P.n)),
        ContinuousAt (fun x => P.θ k * P.F k (P.u x k)) x := by
      intro k _
      have hF : ContinuousAt (P.F k) (P.u x k) :=
        ((hP.barrier k).contDiff.continuousOn).continuousAt (isOpen_interior.mem_nhds (hx k))
      have hc : ContinuousAt (fun x => P.F k (P.u x k)) x :=
        ContinuousAt.comp (f := fun x : X => P.u x k) hF (continuous_u k).continuousAt
      exact continuousAt_const.mul hc
    exact tendsto_finsetSum _ this
  exact (h1.add h2).div_const _

/-- **The sublevel sets of `φ(·; μ)` are compact.** -/
theorem sublevel_isCompact [FiniteDimensional ℝ X] (hP : P.Standing) {μ : ℝ} (hμ : 0 < μ)
    (M : ℝ) : IsCompact {x | P.Interior x ∧ P.φ μ x ≤ M} := by
  have hθ := hP.θmin_pos
  obtain ⟨lt, hltint, hlt⟩ := hP.dual
  obtain ⟨B, γ, hγ, hnode⟩ := node_lower hP hμ hltint
  set A₀ := ∑ k, inner ℝ (lt k) (P.a k) with hA₀
  set T := {x | P.Interior x ∧ P.φ μ x ≤ M} with hT
  -- the nodal terms
  have hnn : ∀ x, P.Interior x → ∀ k,
      0 ≤ (P.θ k * P.F k (P.u x k) + inner ℝ (lt k) (P.u x k) / μ) - B k := fun x hx k => by
    have := hnode k _ (hx k)
    have : 0 ≤ γ k * ‖P.u x k‖ / (2 * μ) := by have := hγ k; positivity
    linarith
  have hsum : ∀ x ∈ T, ∀ k,
      (P.θ k * P.F k (P.u x k) + inner ℝ (lt k) (P.u x k) / μ) - B k ≤
        M * P.θmin + A₀ / μ - ∑ j, B j := by
    intro x hx k
    have h1 := Finset.single_le_sum (f := fun j =>
      (P.θ j * P.F j (P.u x j) + inner ℝ (lt j) (P.u x j) / μ) - B j)
      (fun j _ => hnn x hx.1 j) (Finset.mem_univ k)
    have h2 := φ_decomp hθ hlt (μ := μ) x
    rw [Finset.sum_sub_distrib] at h1
    have h3 : P.φ μ x * P.θmin ≤ M * P.θmin := mul_le_mul_of_nonneg_right hx.2 hθ.le
    linarith
  -- the cone points are bounded on `T`
  have hbound : ∀ x ∈ T, ∀ k, ‖P.u x k‖ ≤
      2 * μ * (M * P.θmin + A₀ / μ - ∑ j, B j) / γ k := by
    intro x hx k
    have h1 := hnode k _ (hx.1 k)
    have h2 := hsum x hx k
    rw [le_div_iff₀ (hγ k)]
    have : γ k * ‖P.u x k‖ / (2 * μ) ≤ M * P.θmin + A₀ / μ - ∑ j, B j := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  -- hence `T` is bounded
  have hinj : Function.Injective (ContinuousLinearMap.pi fun k => P.G k) := by
    intro x y hxy
    have := hP.injective (x - y) (by
      ext k : 1
      have : P.G k x = P.G k y := congrFun hxy k
      show P.G k (x - y) = 0
      rw [map_sub, this, sub_self])
    exact sub_eq_zero.1 this
  obtain ⟨Kc, hKc, hanti⟩ :=
    (LinearMap.injective_iff_antilipschitz (ContinuousLinearMap.pi fun k => P.G k).toLinearMap).1
      hinj
  set R := ∑ k, (|2 * μ * (M * P.θmin + A₀ / μ - ∑ j, B j) / γ k| + ‖P.a k‖) with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ => by positivity
  have hTb : Bornology.IsBounded T := by
    refine (Metric.isBounded_closedBall (x := (0 : X)) (r := Kc * R)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := ContinuousLinearMap.bound_of_antilipschitz
      (ContinuousLinearMap.pi fun k => P.G k) hanti x
    have h2 : ‖(ContinuousLinearMap.pi fun k => P.G k) x‖ ≤ R := by
      refine (pi_norm_le_iff_of_nonneg hR0).2 fun k => ?_
      simp only [ContinuousLinearMap.pi_apply]
      have e : P.G k x = P.u x k - P.a k := by simp [u]
      rw [e]
      calc ‖P.u x k - P.a k‖ ≤ ‖P.u x k‖ + ‖P.a k‖ := norm_sub_le _ _
        _ ≤ |2 * μ * (M * P.θmin + A₀ / μ - ∑ j, B j) / γ k| + ‖P.a k‖ :=
            add_le_add ((hbound x hx k).trans (le_abs_self _)) le_rfl
        _ ≤ R := Finset.single_le_sum (f := fun k =>
              |2 * μ * (M * P.θmin + A₀ / μ - ∑ j, B j) / γ k| + ‖P.a k‖)
            (fun j _ => by positivity) (Finset.mem_univ k)
    calc ‖x‖ ≤ Kc * ‖(ContinuousLinearMap.pi fun k => P.G k) x‖ := h1
      _ ≤ Kc * R := mul_le_mul_of_nonneg_left h2 Kc.coe_nonneg
  -- `T` is closed
  have hTc : IsClosed T := by
    refine isClosed_of_closure_subset fun xb hxb => ?_
    obtain ⟨xs, hxsT, hlim⟩ := mem_closure_iff_seq_limit.1 hxb
    have hint : P.Interior xb := by
      intro k
      by_contra hk
      have hlimk : Tendsto (fun m => P.u (xs m) k) atTop (𝓝 (P.u xb k)) :=
        ((continuous_u k).tendsto xb).comp hlim
      have hK : P.u xb k ∈ P.K k := (hP.cone k).1.mem_of_tendsto hlimk
        (Eventually.of_forall fun m => interior_subset ((hxsT m).1 k))
      have hfr : P.u xb k ∈ frontier (P.K k) := by
        rw [frontier, (hP.cone k).1.closure_eq]
        exact ⟨hK, hk⟩
      have hwithin : Tendsto (fun m => P.u (xs m) k) atTop (𝓝[interior (P.K k)] P.u xb k) :=
        tendsto_nhdsWithin_iff.2 ⟨hlimk, Eventually.of_forall fun m => (hxsT m).1 k⟩
      have htop := ((hP.barrier k).2.2.1 _ hfr).comp hwithin
      -- but `θ_k F_k(u_k)` is bounded above on `T`
      have hub : ∀ m, P.F k (P.u (xs m) k) ≤
          (M * P.θmin + A₀ / μ - ∑ j, B j + B k) / P.θ k := by
        intro m
        have h1 := hsum (xs m) (hxsT m) k
        have h2 : 0 ≤ inner ℝ (lt k) (P.u (xs m) k) / μ :=
          div_nonneg (interior_subset (hltint k) _ (interior_subset ((hxsT m).1 k))) hμ.le
        rw [le_div_iff₀ (hP.θ_pos k), mul_comm]
        linarith
      obtain ⟨m, hm⟩ := (htop.eventually_gt_atTop
        ((M * P.θmin + A₀ / μ - ∑ j, B j + B k) / P.θ k)).exists
      exact absurd (hub m) (not_le.2 hm)
    refine ⟨hint, le_of_tendsto (((continuousAt_φ hP μ hint).tendsto).comp hlim)
      (Eventually.of_forall fun m => (hxsT m).2)⟩
  exact Metric.isCompact_of_isClosed_isBounded hTc hTb

/-- **Existence of central points.** -/
theorem exists_central [FiniteDimensional ℝ X] (hP : P.Standing) {μ : ℝ} (hμ : 0 < μ) :
    ∃ x, P.IsCentral μ x := by
  obtain ⟨x₀, hx₀⟩ := hP.primal
  have hcomp := sublevel_isCompact hP hμ (P.φ μ x₀)
  obtain ⟨x, hxT, hmin⟩ := hcomp.exists_isMinOn ⟨x₀, hx₀, le_rfl⟩
    (fun y hy => (continuousAt_φ hP μ hy.1).continuousWithinAt)
  refine ⟨x, hxT.1, fun y hy => ?_⟩
  by_cases hyT : P.φ μ y ≤ P.φ μ x₀
  · exact hmin ⟨hy, hyT⟩
  · exact hxT.2.trans (le_of_not_ge hyT)

/-- **Existence of minimizers on a level:** `φ(·; μ)` attains its infimum over the strictly
feasible points of `x₀ + V`. -/
theorem exists_levelMin [FiniteDimensional ℝ X] (hP : P.Standing) {μ : ℝ} (hμ : 0 < μ) {x₀ : X}
    (hx₀ : P.Interior x₀) (V : Submodule ℝ X) : ∃ xh, P.IsLevelMin μ x₀ V xh := by
  have hcl : IsClosed {x : X | x - x₀ ∈ V} :=
    (Submodule.closed_of_finiteDimensional V).preimage (continuous_id.sub continuous_const)
  have hcomp := (sublevel_isCompact hP hμ (P.φ μ x₀)).inter_right hcl
  obtain ⟨x, hxT, hmin⟩ := hcomp.exists_isMinOn ⟨x₀, ⟨hx₀, le_rfl⟩, by simp⟩
    (fun y hy => (continuousAt_φ hP μ hy.1.1).continuousWithinAt)
  refine ⟨x, hxT.1.1, hxT.2, fun y hy hyV => ?_⟩
  by_cases hyT : P.φ μ y ≤ P.φ μ x₀
  · exact hmin ⟨⟨hy, hyT⟩, hyV⟩
  · exact hxT.1.2.trans (le_of_not_ge hyT)

/-! ### The central path is `C¹` -/

section Smooth

variable [FiniteDimensional ℝ X]

/-- `θ_min ∇φ(x; μ)` vanishes as soon as it vanishes on a basis. -/
lemma gradPhi_eq_zero_of_basis {ι : Type*} (b : Module.Basis ι ℝ X) {μ : ℝ} {x : X}
    (h : ∀ i, P.gradPhi μ x (b i) = 0) (d : X) : P.gradPhi μ x d = 0 := by
  have : P.negGradPhi μ x = 0 := b.ext fun i => by
    rw [negGradPhi_apply, h i, neg_zero, LinearMap.zero_apply]
  have h2 := congrArg (fun f : X →ₗ[ℝ] ℝ => f d) this
  simp only [negGradPhi_apply, LinearMap.zero_apply, neg_eq_zero] at h2
  exact h2

/-- The derivative of `⟨∇F_k(u_k(γ(s))), w⟩` along a differentiable path `γ`. -/
lemma hasDerivAt_grad_path (hP : P.Standing) {γ : ℝ → X} {γ' : X} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (k : Fin P.n) (hint : P.u (γ t) k ∈ interior (P.K k))
    (w : EuclideanSpace ℝ (Fin (P.N k))) :
    HasDerivAt (fun s => inner ℝ (gradient (P.F k) (P.u (γ s) k)) w)
      (inner ℝ (hessOp (P.F k) (P.u (γ t) k) (P.G k γ')) w) t := by
  have hg : HasFDerivAt (gradient (P.F k)) (hessOp (P.F k) (P.u (γ t) k)) (P.u (γ t) k) :=
    (differentiableAt_gradient isOpen_interior (hP.barrier k).contDiff hint).hasFDerivAt
  have hu : HasDerivAt (fun s => P.u (γ s) k) (P.G k γ') t :=
    ((P.G k).hasFDerivAt.comp_hasDerivAt t hγ).add_const (P.a k)
  have h2 := (hg.comp_hasDerivAt t hu).inner ℝ (hasDerivAt_const t w)
  convert h2 using 1
  · rfl
  · rw [inner_zero_right, zero_add]

/-- **The central path is `C¹`**, by the inverse function theorem applied to
`Φ(x, μ) = ((θ_min ∇φ(x; μ)ᵀ b_i)_i, μ)` in a basis `b` of `X`. -/
lemma central_contDiffAt (hP : P.Standing) (xc : ℝ → X)
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ContDiffAt ℝ 1 xc μ₀ := by
  set m := Module.finrank ℝ X
  set b := Module.finBasis ℝ X
  set Φ : X × ℝ → (Fin m → ℝ) × ℝ := fun p => (fun i => P.gradPhi p.2 p.1 (b i), p.2) with hΦ
  set p₀ : X × ℝ := (xc μ₀, μ₀) with hp₀
  have hx₀ := hxc μ₀ hμ₀
  -- `Φ` is `C¹` near `p₀`
  have hsmooth : ContDiffAt ℝ 1 Φ p₀ := by
    refine ContDiffAt.prodMk (contDiffAt_pi.2 fun i => ?_) contDiffAt_snd
    unfold gradPhi
    refine ContDiffAt.add ?_ (ContDiffAt.sum fun k _ => ?_)
    · exact contDiffAt_const.div contDiffAt_snd hμ₀.ne'
    · refine contDiffAt_const.mul (ContDiffAt.inner ℝ ?_ contDiffAt_const)
      have hg : ContDiffAt ℝ 1 (gradient (P.F k)) (P.u (xc μ₀) k) :=
        ((contDiffOn_gradient isOpen_interior (hP.barrier k).contDiff).contDiffAt
          (isOpen_interior.mem_nhds (hx₀.1 k))).of_le (by norm_num)
      have hu : ContDiffAt ℝ 1 (fun p : X × ℝ => P.u p.1 k) p₀ :=
        (((P.G k).contDiff.comp contDiff_fst).add contDiff_const).contDiffAt
      exact ContDiffAt.comp (g := gradient (P.F k)) (f := fun p : X × ℝ => P.u p.1 k) p₀ hg hu
  have hdiff : DifferentiableAt ℝ Φ p₀ := hsmooth.differentiableAt (by norm_num)
  set D := fderiv ℝ Φ p₀ with hD
  -- the derivative along a line
  have hline : ∀ v : X × ℝ, (D v).2 = v.2 ∧ ∀ i, (D v).1 i =
      -(P.c (b i)) * v.2 / μ₀ ^ 2 + ∑ k, P.θ k *
        inner ℝ (hessOp (P.F k) (P.u (xc μ₀) k) (P.G k v.1)) (P.G k (b i)) := by
    intro v
    have hl : HasDerivAt (fun t : ℝ => p₀ + t • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p₀
    have hdiff' : HasFDerivAt Φ D (p₀ + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => Φ (p₀ + t • v)) (D v) (0 : ℝ) :=
      hdiff'.comp_hasDerivAt (0 : ℝ) hl
    constructor
    · have h2 := (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) h1
      have h3 : HasDerivAt (fun t : ℝ => μ₀ + t * v.2) v.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add μ₀
      exact h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp [Φ, p₀]))
    · intro i
      have h2 := ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      have hγ : HasDerivAt (fun t : ℝ => xc μ₀ + t • v.1) v.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add (xc μ₀)
      have hμt : HasDerivAt (fun t : ℝ => P.c (b i) / (μ₀ + t * v.2))
          (-(P.c (b i)) * v.2 / μ₀ ^ 2) 0 := by
        have hden : HasDerivAt (fun t : ℝ => μ₀ + t * v.2) v.2 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add μ₀
        have := (hasDerivAt_const (0 : ℝ) (P.c (b i))).div hden (by simp [hμ₀.ne'])
        convert this using 1
        ring
      have hk : ∀ k ∈ (Finset.univ : Finset (Fin P.n)),
          HasDerivAt (fun t : ℝ => P.θ k *
            inner ℝ (gradient (P.F k) (P.u (xc μ₀ + t • v.1) k)) (P.G k (b i)))
            (P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ₀) k) (P.G k v.1)) (P.G k (b i))) 0 :=
        fun k _ => by
          have := hasDerivAt_grad_path hP hγ k (by simpa using hx₀.1 k) (P.G k (b i))
          simp only [zero_smul, add_zero] at this
          exact this.const_mul (P.θ k)
      have h3 := hμt.add (HasDerivAt.fun_sum hk)
      exact h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp [Φ, p₀, gradPhi]))
  -- the derivative is injective, hence bijective
  have hinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨h2, h1⟩ := hline v
    have hv2 : v.2 = 0 := by rw [← h2, show D v = 0 from hv]; rfl
    have hW := hP.posDef_u hx₀.1
    have hz : P.wBilin (P.H (P.u (xc μ₀))) v.1 = 0 := b.ext fun i => by
      have := h1 i
      rw [show D v = 0 from hv, hv2] at this
      simp only [Prod.fst_zero, Pi.zero_apply, mul_zero, zero_div, zero_add] at this
      show ∑ k, P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ₀) k) (P.G k v.1)) (P.G k (b i)) = 0
      linarith
    have hv1 : v.1 = 0 := by
      by_contra hne
      have := wBilin_pos hP.θ_pos hP.injective hW hne
      rw [hz, LinearMap.zero_apply] at this
      exact lt_irrefl _ this
    exact Prod.ext hv1 hv2
  have hsurj : Function.Surjective D := by
    have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp [Module.finrank_prod, m])).1 hinj
    exact this
  set E := (LinearEquiv.ofBijective D.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv with hE
  have hED : (E : (X × ℝ) →L[ℝ] (Fin m → ℝ) × ℝ) = D := by ext v <;> rfl
  have hΦE : HasFDerivAt Φ (E : (X × ℝ) →L[ℝ] (Fin m → ℝ) × ℝ) p₀ := by
    rw [hED]; exact hdiff.hasFDerivAt
  -- the local inverse
  have hstrict := hsmooth.hasStrictFDerivAt' hΦE one_ne_zero
  have hψ := hsmooth.to_localInverse hΦE one_ne_zero
  set ψ := hsmooth.localInverse hΦE one_ne_zero with hψdef
  have hΦp₀ : Φ p₀ = (0, μ₀) := by
    simp only [Φ, p₀, Prod.mk.injEq, and_true]
    funext i
    exact hx₀.gradPhi_eq_zero hP (b i)
  have hpath : Tendsto (fun μ : ℝ => ((0 : Fin m → ℝ), μ)) (𝓝 μ₀) (𝓝 (Φ p₀)) := by
    rw [hΦp₀]
    exact (continuous_const.prodMk continuous_id).tendsto μ₀
  have ev1 : ∀ᶠ μ in 𝓝 μ₀, Φ (ψ (0, μ)) = (0, μ) :=
    hpath.eventually hstrict.eventually_right_inverse
  have hU : IsOpen {p : X × ℝ | P.Interior p.1 ∧ 0 < p.2} :=
    ((isOpen_interior_set (P := P)).preimage continuous_fst).inter
      (isOpen_Ioi.preimage continuous_snd)
  have ev2 : ∀ᶠ μ in 𝓝 μ₀, ψ (0, μ) ∈ {p : X × ℝ | P.Interior p.1 ∧ 0 < p.2} := by
    have ht := hstrict.localInverse_tendsto.comp hpath
    have : p₀ ∈ {p : X × ℝ | P.Interior p.1 ∧ 0 < p.2} := ⟨hx₀.1, hμ₀⟩
    exact ht.eventually (hU.mem_nhds this)
  have heq : xc =ᶠ[𝓝 μ₀] fun μ => (ψ (0, μ)).1 := by
    filter_upwards [ev1, ev2] with μ h1 h2
    have h2' : (ψ (0, μ)).2 = μ := by
      have := congrArg Prod.snd h1
      simpa [Φ] using this
    have hstat : ∀ i, P.gradPhi μ (ψ (0, μ)).1 (b i) = 0 := fun i => by
      have := congrFun (congrArg Prod.fst h1) i
      simp only [Φ, Pi.zero_apply] at this
      rwa [h2'] at this
    have hμpos : 0 < μ := h2' ▸ h2.2
    have hc := isCentral_of_stationary hP h2.1 (gradPhi_eq_zero_of_basis b hstat)
    exact isCentral_unique hP (hxc μ hμpos) hc
  have hy : ContDiffAt ℝ 1 (fun μ => (ψ (0, μ)).1) μ₀ := by
    have h1 : ContDiffAt ℝ 1 ψ ((0 : Fin m → ℝ), μ₀) := hΦp₀ ▸ hψ
    exact (h1.comp μ₀ (contDiffAt_const.prodMk contDiffAt_id)).fst
  exact hy.congr_of_eventuallyEq heq

/-- **The derivative of the central path:** `G(μ ẋ(μ)) = Q_u u`. -/
lemma central_deriv_proj (hP : P.Standing) (xc : ℝ → X)
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) {μ : ℝ} (hμ : 0 < μ) :
    P.IsProj (P.u (xc μ)) (P.u (xc μ)) (μ • deriv xc μ) := by
  have hd := ((central_contDiffAt hP xc hxc hμ).differentiableAt (by norm_num)).hasDerivAt
  have hc := hxc μ hμ
  have hW := hP.posDef hc.1
  unfold IsProj
  rw [isProjW_iff' hP.θ_pos hW]
  intro d
  have hzero : (fun t => P.gradPhi t (xc t) d) =ᶠ[𝓝 μ] fun _ => (0 : ℝ) := by
    filter_upwards [lt_mem_nhds hμ] with t ht
    exact (hxc t ht).gradPhi_eq_zero hP d
  have h1 : HasDerivAt (fun t => P.gradPhi t (xc t) d) 0 μ :=
    (hasDerivAt_const μ (0 : ℝ)).congr_of_eventuallyEq hzero
  have h2 : HasDerivAt (fun t => P.gradPhi t (xc t) d)
      (-(P.c d) / μ ^ 2 + ∑ k, P.θ k *
        inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (P.G k (deriv xc μ))) (P.G k d)) μ := by
    unfold gradPhi
    refine HasDerivAt.add ?_ (HasDerivAt.fun_sum fun k _ => ?_)
    · have := (hasDerivAt_inv hμ.ne').const_mul (P.c d)
      convert this using 1
      · funext t; rw [div_eq_mul_inv]
      · field_simp
    · exact (hasDerivAt_grad_path hP hd k (hc.1 k) (P.G k d)).const_mul (P.θ k)
  have h12 := h1.unique h2
  rw [neg_div] at h12
  have hstat := hc.gradPhi_eq_zero hP d
  unfold gradPhi at hstat
  have hhom : ∀ k, P.H (P.u (xc μ)) k (P.u (xc μ) k) = -gradient (P.F k) (P.u (xc μ) k) :=
    fun k => (barrier_homogeneity (hP.cone k) (hP.barrier k) (hc.1 k)).1
  simp only [map_sub, map_smul, inner_sub_left, real_inner_smul_left, hhom, inner_neg_left,
    mul_sub, Finset.sum_sub_distrib]
  have e : ∑ k, P.θ k * (μ * inner ℝ (P.H (P.u (xc μ)) k (P.G k (deriv xc μ))) (P.G k d)) =
      μ * ∑ k, P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (P.G k (deriv xc μ)))
        (P.G k d) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [show P.H (P.u (xc μ)) k = hessOp (P.F k) (P.u (xc μ) k) from rfl]; ring
  rw [e]
  have e2 : ∑ k, P.θ k * -inner ℝ (gradient (P.F k) (P.u (xc μ) k)) (P.G k d) =
      -∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u (xc μ) k)) (P.G k d) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e2]
  have hs : ∑ k, P.θ k * inner ℝ (hessOp (P.F k) (P.u (xc μ) k) (P.G k (deriv xc μ)))
      (P.G k d) = P.c d / μ ^ 2 := by linarith
  rw [hs]
  have : ∑ k, P.θ k * inner ℝ (gradient (P.F k) (P.u (xc μ) k)) (P.G k d) = -(P.c d / μ) := by
    linarith
  rw [this]
  field_simp
  ring

end Smooth

end ConicProgram

end IPM
