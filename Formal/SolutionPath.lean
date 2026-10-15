module

public import Formal.PerNodeLemmas
public import Formal.Lib.SecondOrder
public import Formal.Defs.GeneralCones

/-!
# The solution and the path (Lemma 5.2)

Duality facts (the gap of solutions vanishes, complementarity), the multipliers at interior and
at regular boundary points, the sign of the curvature form on the tangent space, the uniqueness
of the solutions under Assumption 5.1, and the convergence of the central path.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology Set

namespace IPM

/-! ### Points of cones and of their duals -/

section Cones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma isClosed_dualCone (K : Set E) : IsClosed (dualCone K) := by
  have : dualCone K = ⋂ v ∈ K, {w : E | 0 ≤ inner ℝ w v} := by
    ext w; simp [dualCone]
  rw [this]
  exact isClosed_biInter fun v _ => isClosed_le continuous_const (continuous_id.inner continuous_const)

lemma convex_dualCone (K : Set E) : Convex ℝ (dualCone K) := by
  intro w hw w' hw' a b ha hb _ v hv
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha (hw v hv)) (mul_nonneg hb (hw' v hv))

/-- An element of the dual cone that vanishes at an interior point is zero. -/
lemma dual_eq_zero_of_interior {K : Set E} {l u : E} (hl : l ∈ dualCone K) (hu : u ∈ interior K)
    (hlu : inner ℝ l u = 0) : l = 0 := by
  by_contra hl0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u hu
  have hn : 0 < ‖l‖ := norm_pos_iff.2 hl0
  have hw : u - (ε / 2 / ‖l‖) • l ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, show u - (ε / 2 / ‖l‖) • l - u = -((ε / 2 / ‖l‖) • l)
      by abel, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
    linarith
  have := hl _ hw
  rw [inner_sub_right, real_inner_smul_right, hlu, real_inner_self_eq_norm_sq] at this
  have : 0 < ε / 2 / ‖l‖ * ‖l‖ ^ 2 := by positivity
  linarith

end Cones

/-! ### Regular boundary points -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E} {F : E → ℝ} {u₀ : E} {U : Set E} {ν : ℝ} {ρ Ft : E → ℝ}

lemma IsRegularChart.mem_interior (h : IsRegularChart K F u₀ U ν ρ Ft) : u₀ ∈ interior U :=
  mem_interior_iff_mem_nhds.2 h.1

lemma IsRegularChart.mem (h : IsRegularChart K F u₀ U ν ρ Ft) : u₀ ∈ U :=
  interior_subset h.mem_interior

lemma IsRegularChart.contDiffOn (h : IsRegularChart K F u₀ U ν ρ Ft) :
    ContDiffOn ℝ 2 ρ (interior U) :=
  h.2.2.2.1.mono interior_subset

lemma IsRegularChart.contDiffOn_Ft (h : IsRegularChart K F u₀ U ν ρ Ft) :
    ContDiffOn ℝ 2 Ft (interior U) :=
  h.2.2.2.2.1.mono interior_subset

lemma IsRegularChart.grad_ne (h : IsRegularChart K F u₀ U ν ρ Ft) {y : E} (hy : y ∈ U) :
    gradient ρ y ≠ 0 := by
  intro h0
  apply h.2.2.2.2.2.1 y hy
  ext v
  rw [← inner_gradient, h0, inner_zero_left]
  rfl

lemma IsRegularChart.nonneg (h : IsRegularChart K F u₀ U ν ρ Ft) {y : E} (hyK : y ∈ K)
    (hyU : y ∈ U) : 0 ≤ ρ y := by
  have : y ∈ K ∩ U := ⟨hyK, hyU⟩
  rw [h.2.2.2.2.2.2.1] at this
  exact this.2

lemma IsRegularChart.mem_of_nonneg (h : IsRegularChart K F u₀ U ν ρ Ft) {y : E} (hyU : y ∈ U)
    (hy : 0 ≤ ρ y) : y ∈ K := by
  have : y ∈ {z ∈ U | 0 ≤ ρ z} := ⟨hyU, hy⟩
  rw [← h.2.2.2.2.2.2.1] at this
  exact this.1

/-- A function vanishing at `0` with a positive derivative there is positive just to the
right of `0`. -/
lemma eventually_pos_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 0)
    (hpos : 0 < f') : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  have hs := hf.tendsto_slope_zero_right
  filter_upwards [hs.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with t ht htpos
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at ht
  have htpos' : 0 < t := htpos
  have := mul_pos htpos' ht
  rwa [← mul_assoc, mul_inv_cancel₀ htpos'.ne', one_mul] at this

lemma eventually_line_mem {u v : E} {S : Set E} (hS : S ∈ 𝓝 u) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), u + t • v ∈ S := by
  have hc : Tendsto (fun t : ℝ => u + t • v) (𝓝 0) (𝓝 u) := by
    have : Continuous fun t : ℝ => u + t • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using this.tendsto 0
  exact (hc.eventually hS).filter_mono nhdsWithin_le_nhds

/-- At an interior point of `K` in the chart, `ρ > 0`. -/
lemma IsRegularChart.pos (h : IsRegularChart K F u₀ U ν ρ Ft) {y : E} (hyU : y ∈ interior U)
    (hyK : y ∈ interior K) : 0 < ρ y := by
  have h0 := h.nonneg (interior_subset hyK) (interior_subset hyU)
  rcases h0.lt_or_eq with h1 | h1
  · exact h1
  exfalso
  set g := gradient ρ y
  have hg := h.grad_ne (interior_subset hyU)
  have hd : HasDerivAt (fun t : ℝ => -ρ (y + t • (-g))) (-inner ℝ g (-g)) 0 := by
    have := hasDerivAt_line_F₂ isOpen_interior h.contDiffOn (y := y) (v := -g) (t := 0)
      (by simpa using hyU)
    rw [zero_smul, add_zero] at this
    exact this.neg
  have hpos : 0 < -inner ℝ g (-g) := by
    rw [inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hg) 2
  have hev := eventually_pos_of_hasDerivAt hd (by simp [← h1]) hpos
  have hK := eventually_line_mem (v := -g) (isOpen_interior.mem_nhds hyK)
  have hU := eventually_line_mem (v := -g) (isOpen_interior.mem_nhds hyU)
  obtain ⟨t, ht1, ht2, ht3⟩ := (hev.and (hK.and hU)).exists
  have := h.nonneg (interior_subset ht2) (interior_subset ht3)
  linarith

/-- The gradient of the barrier in the chart: `∇F = -(ν/ρ) ∇ρ + ∇F̃` on `int U ∩ int K`. -/
lemma IsRegularChart.gradient_eq (h : IsRegularChart K F u₀ U ν ρ Ft) {y : E}
    (hyU : y ∈ interior U) (hyK : y ∈ interior K) :
    gradient F y = -(ν / ρ y) • gradient ρ y + gradient Ft y := by
  have hρ := h.pos hyU hyK
  have heq : F =ᶠ[𝓝 y] fun z => -ν * Real.log (ρ z) + Ft z := by
    filter_upwards [isOpen_interior.mem_nhds hyU, isOpen_interior.mem_nhds hyK] with z hzU hzK
    exact h.2.2.2.2.2.2.2 z ⟨interior_subset hzU, hzK⟩
  have hdρ : HasFDerivAt ρ (fderiv ℝ ρ y) y :=
    (differentiableAt₂ isOpen_interior h.contDiffOn hyU).hasFDerivAt
  have hdFt : HasFDerivAt Ft (fderiv ℝ Ft y) y :=
    (differentiableAt₂ isOpen_interior h.contDiffOn_Ft hyU).hasFDerivAt
  have hlog : HasFDerivAt (fun z => -ν * Real.log (ρ z) + Ft z)
      ((-ν) • ((ρ y)⁻¹ • fderiv ℝ ρ y) + fderiv ℝ Ft y) y :=
    ((hdρ.log hρ.ne').const_mul (-ν)).add hdFt
  have hF : HasFDerivAt F ((-ν) • ((ρ y)⁻¹ • fderiv ℝ ρ y) + fderiv ℝ Ft y) y :=
    hlog.congr_of_eventuallyEq heq
  rw [gradient, hF.fderiv, map_add, map_smul, map_smul, smul_smul]
  show ((-ν) * (ρ y)⁻¹) • gradient ρ y + gradient Ft y = -(ν / ρ y) • gradient ρ y + gradient Ft y
  rw [div_eq_mul_inv, neg_mul]

/-- **The multiplier at a regular boundary point.**  If `l ∈ K*` vanishes at the regular
boundary point `u₀`, then `l = τ ∇ρ(u₀)` with `τ ≥ 0`. -/
lemma IsRegularChart.dual_eq (h : IsRegularChart K F u₀ U ν ρ Ft) {l : E}
    (hl : l ∈ dualCone K) (hlu : inner ℝ l u₀ = 0) :
    ∃ τ' : ℝ, 0 ≤ τ' ∧ l = τ' • gradient ρ u₀ := by
  set g := gradient ρ u₀ with hgdef
  have hg := h.grad_ne h.mem
  have hgg : 0 < inner ℝ g g := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 hg) 2
  -- `l` is nonnegative on `{v : ⟨g, v⟩ > 0}`
  have h1 : ∀ v, 0 < inner ℝ g v → 0 ≤ inner ℝ l v := by
    intro v hv
    have hd : HasDerivAt (fun t : ℝ => ρ (u₀ + t • v)) (inner ℝ g v) 0 := by
      have := hasDerivAt_line_F₂ isOpen_interior h.contDiffOn (y := u₀) (v := v) (t := 0)
        (by simpa using h.mem_interior)
      rwa [zero_smul, add_zero] at this
    have hev := eventually_pos_of_hasDerivAt hd (by simpa using h.2.2.1) hv
    have hU := eventually_line_mem (v := v) h.1
    obtain ⟨t, ht1, ht2, ht3⟩ := (hev.and (hU.and self_mem_nhdsWithin)).exists
    have hmem := h.mem_of_nonneg ht2 ht1.le
    have := hl _ hmem
    rw [inner_add_right, real_inner_smul_right, hlu, zero_add] at this
    have ht : 0 < t := ht3
    exact nonneg_of_mul_nonneg_right (by linarith) ht
  -- and vanishes on `g^⊥`
  have h2 : ∀ v, inner ℝ g v = 0 → inner ℝ l v = 0 := by
    have key : ∀ v, inner ℝ g v = 0 → 0 ≤ inner ℝ l v := by
      intro v hv
      by_contra hneg
      push_neg at hneg
      rcases le_or_gt (inner ℝ l g) 0 with hb | hb
      · have := h1 (v + (1 : ℝ) • g) (by rw [inner_add_right, real_inner_smul_right, hv]; linarith)
        rw [inner_add_right, real_inner_smul_right] at this
        linarith
      · set ε := -inner ℝ l v / (2 * inner ℝ l g) with hε
        have hεpos : 0 < ε := div_pos (by linarith) (by linarith)
        have := h1 (v + ε • g) (by
          rw [inner_add_right, real_inner_smul_right, hv]; positivity)
        rw [inner_add_right, real_inner_smul_right, hε] at this
        field_simp at this
        linarith
    intro v hv
    have a := key v hv
    have b := key (-v) (by rw [inner_neg_right, hv, neg_zero])
    rw [inner_neg_right] at b
    linarith
  refine ⟨inner ℝ l g / inner ℝ g g, div_nonneg (h1 g hgg) hgg.le, ?_⟩
  refine ext_inner_right ℝ fun w => ?_
  have hw : inner ℝ g (w - (inner ℝ g w / inner ℝ g g) • g) = 0 := by
    rw [inner_sub_right, real_inner_smul_right]
    field_simp
    ring
  have := h2 _ hw
  rw [inner_sub_right, real_inner_smul_right] at this
  rw [real_inner_smul_left]
  have e : inner ℝ l w = inner ℝ g w / inner ℝ g g * inner ℝ l g := by linarith
  rw [e]
  ring

end Chart

/-! ### The feasible sets and duality -/

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : ConicProgram X}

lemma Interior.feasible {x : X} (hx : P.Interior x) : P.Feasible x :=
  fun k => interior_subset (hx k)

lemma isClosed_feasible (hP : P.Standing) : IsClosed {x : X | P.Feasible x} := by
  have : {x : X | P.Feasible x} = ⋂ k, (fun x => P.u x k) ⁻¹' P.K k := by
    ext x; simp [Feasible]
  rw [this]
  exact isClosed_iInter fun k => (hP.cone k).1.preimage (continuous_u k)

lemma u_combo (x y : X) {a b : ℝ} (hab : a + b = 1) (k : Fin P.n) :
    P.u (a • x + b • y) k = a • P.u x k + b • P.u y k := by
  have e : a • P.u x k + b • P.u y k = a • P.G k x + b • P.G k y + (a + b) • P.a k := by
    simp only [u, smul_add, add_smul]; abel
  rw [e, hab, one_smul]
  simp only [u, map_add, map_smul]

lemma convex_feasible (hP : P.Standing) : Convex ℝ {x : X | P.Feasible x} := by
  intro x hx y hy a b ha hb hab k
  rw [u_combo x y hab]
  exact (hP.cone k).2.1 (hx k) (hy k) ha hb hab

lemma isClosed_dualFeasible : IsClosed {l : P.Y | P.DualFeasible l} := by
  have : {l : P.Y | P.DualFeasible l} =
      (⋂ x, {l : P.Y | ∑ k, inner ℝ (l k) (P.G k x) = P.c x}) ∩
        ⋂ k, (fun l : P.Y => l k) ⁻¹' dualCone (P.K k) := by
    ext l; simp [DualFeasible, DualEq]
  rw [this]
  refine (isClosed_iInter fun x => isClosed_eq ?_ continuous_const).inter
    (isClosed_iInter fun k => (isClosed_dualCone _).preimage (continuous_apply k))
  exact continuous_finsetSum _ fun k _ => (continuous_apply k).inner continuous_const

lemma convex_dualFeasible : Convex ℝ {l : P.Y | P.DualFeasible l} := by
  intro l hl l' hl' a b ha hb hab
  refine ⟨fun x => ?_, fun k => convex_dualCone _ (hl.2 k) (hl'.2 k) ha hb hab⟩
  have e : ∑ k, inner ℝ ((a • l + b • l') k) (P.G k x) =
      a * ∑ k, inner ℝ (l k) (P.G k x) + b * ∑ k, inner ℝ (l' k) (P.G k x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left]
  rw [e, hl.1 x, hl'.1 x, ← add_mul, hab, one_mul]

/-- The dual objective `⟨a, λ⟩` as a continuous linear functional. -/
def dualValCLM : P.Y →L[ℝ] ℝ :=
  ∑ k, (innerSL ℝ (P.a k)).comp (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun k : Fin P.n => EuclideanSpace ℝ (Fin (P.N k))) k)

lemma dualValCLM_apply (l : P.Y) : P.dualValCLM l = P.dualVal l := by
  simp [dualValCLM, dualVal]

/-- The central pair is strictly feasible and `cᵀx(μ) + ⟨a, λ(μ)⟩ = ϑ̄ μ`. -/
lemma IsCentral.value [FiniteDimensional ℝ X] (hP : P.Standing) {μ : ℝ} (hμ : 0 < μ) {x : X}
    (h : P.IsCentral μ x) : P.DualFeasible (P.centralDual μ x) ∧
      P.c x + P.dualVal (P.centralDual μ x) = P.ϑbar * μ := by
  obtain ⟨⟨-, hl, hdual⟩, hgap⟩ := h.strictlyFeasible hP hμ
  exact ⟨⟨hdual, fun k => interior_subset (hl k)⟩, (gap_eq_of_dualEq hdual x).trans hgap⟩

/-- **The gap of solutions vanishes:** `cᵀx' + ⟨a, λ'⟩ = 0` for solutions `x'` of (P) and `λ'`
of (D) (strong duality, through the central path). -/
lemma solutions_gap [FiniteDimensional ℝ X] (hP : P.Standing) {x' : X} {l' : P.Y}
    (hx' : P.IsSolution x') (hl' : P.IsDualSolution l') : P.c x' + P.dualVal l' = 0 := by
  have hup : ∀ μ, 0 < μ → P.c x' + P.dualVal l' ≤ P.ϑbar * μ := by
    intro μ hμ
    obtain ⟨xμ, hxμ⟩ := exists_central hP hμ
    obtain ⟨hdf, hval⟩ := hxμ.value hP hμ
    have h1 := hx'.2 xμ hxμ.1.feasible
    have h2 := hl'.2 _ hdf
    linarith
  have hlow := weak_duality hl'.1.1 hl'.1.2 hx'.1
  have hϑ := hP.ϑbar_pos
  by_contra hne
  have hpos : 0 < P.c x' + P.dualVal l' := lt_of_le_of_ne hlow (Ne.symm hne)
  have := hup ((P.c x' + P.dualVal l') / (2 * P.ϑbar)) (by positivity)
  have e : P.ϑbar * ((P.c x' + P.dualVal l') / (2 * P.ϑbar)) = (P.c x' + P.dualVal l') / 2 := by
    field_simp
  rw [e] at this
  linarith

/-- **Complementarity:** a feasible pair with zero gap has `⟨λ_k, u_k⟩ = 0` at every node. -/
lemma complementarity [FiniteDimensional ℝ X] {x : X} {l : P.Y} (hx : P.Feasible x) (hl : P.DualFeasible l)
    (h0 : P.c x + P.dualVal l = 0) (k : Fin P.n) : inner ℝ (l k) (P.u x k) = 0 := by
  rw [gap_eq_of_dualEq hl.1] at h0
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hl.2 j _ (hx j)).1 h0 k (Finset.mem_univ k)

/-- Along the central path, `cᵀx(μ)` is nondecreasing in `μ`. -/
lemma central_c_mono [FiniteDimensional ℝ X] (hP : P.Standing) {μ₁ μ₂ : ℝ} (h1 : 0 < μ₁)
    (h12 : μ₁ ≤ μ₂) {x₁ x₂ : X} (hx₁ : P.IsCentral μ₁ x₁) (hx₂ : P.IsCentral μ₂ x₂) :
    P.c x₁ ≤ P.c x₂ := by
  rcases h12.lt_or_eq with hlt | heq
  · have hθ := hP.θmin_pos
    have a := hx₁.2 x₂ hx₂.1
    have b := hx₂.2 x₁ hx₁.1
    unfold φ at a b
    rw [div_le_div_iff_of_pos_right hθ] at a b
    by_contra hc
    push_neg at hc
    have hD : 0 < P.c x₁ - P.c x₂ := by linarith
    have h2 : 0 < μ₂ := lt_trans h1 hlt
    have e : (P.c x₁ - P.c x₂) / μ₂ < (P.c x₁ - P.c x₂) / μ₁ :=
      div_lt_div_of_pos_left hD h1 hlt
    have e1 : (P.c x₁ - P.c x₂) / μ₁ = P.c x₁ / μ₁ - P.c x₂ / μ₁ := sub_div _ _ _
    have e2 : (P.c x₁ - P.c x₂) / μ₂ = P.c x₁ / μ₂ - P.c x₂ / μ₂ := sub_div _ _ _
    linarith
  · subst heq
    rw [isCentral_unique hP hx₁ hx₂]

/-! ### Uniqueness of the solutions under Assumption 5.1 -/

section Nondeg

variable [FiniteDimensional ℝ X]

lemma IsNondeg.ls_inactive (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {k : Fin P.n}
    (hk : k ∉ D.act) : D.ls k = 0 := by
  obtain ⟨hxs, hls, hint, -⟩ := hD
  exact dual_eq_zero_of_interior (hls.1.2 k) (hint k hk)
    (complementarity hxs.1 hls.1 (solutions_gap hP hxs hls) k)

/-- Under Assumption 5.1, `λ*` is the unique solution of (D). -/
lemma IsNondeg.dual_unique (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {l : P.Y}
    (hl : P.IsDualSolution l) : l = D.ls := by
  have hin' : ∀ k, k ∉ D.act → D.ls k = 0 := fun k hk => hD.ls_inactive hP hk
  obtain ⟨hxs, hls, hint, hchart, hmult, hlin, -⟩ := hD
  have hc := complementarity hxs.1 hl.1 (solutions_gap hP hxs hl)
  have hin : ∀ k, k ∉ D.act → l k = 0 := fun k hk =>
    dual_eq_zero_of_interior (hl.1.2 k) (hint k hk) (hc k)
  have hact : ∀ k ∈ D.act, ∃ τ' : ℝ, l k = τ' • gradient (D.ρ k) (P.u D.xs k) := fun k hk => by
    obtain ⟨τ', -, h⟩ := (hchart k hk).dual_eq (hl.1.2 k) (hc k)
    exact ⟨τ', h⟩
  choose! τ' hτ' using hact
  have hsum : ∑ i : D.act, (τ' i - D.τ i) • (fderiv ℝ (D.ρ i) (P.u D.xs i)).comp (P.G i) = 0 := by
    ext x
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, ContinuousLinearMap.zero_apply]
    rw [Finset.sum_coe_sort D.act
      (fun k => (τ' k - D.τ k) * fderiv ℝ (D.ρ k) (P.u D.xs k) (P.G k x))]
    have e : ∀ k ∈ D.act, (τ' k - D.τ k) * fderiv ℝ (D.ρ k) (P.u D.xs k) (P.G k x) =
        inner ℝ (l k) (P.G k x) - inner ℝ (D.ls k) (P.G k x) := by
      intro k hk
      rw [hτ' k hk, (hmult k hk).1, real_inner_smul_left, real_inner_smul_left, inner_gradient]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
    have e3 : ∀ m : P.Y, (∀ k, k ∉ D.act → m k = 0) →
        ∑ k ∈ D.act, inner ℝ (m k) (P.G k x) = ∑ k, inner ℝ (m k) (P.G k x) := fun m hm =>
      Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by rw [hm k hk, inner_zero_left]
    rw [e3 l hin, e3 D.ls hin', hl.1.1 x, hls.1.1 x, sub_self]
  have hcoef := Fintype.linearIndependent_iff.1 hlin _ hsum
  funext k
  by_cases hk : k ∈ D.act
  · have h1 := hcoef ⟨k, hk⟩
    have h2 : τ' k = D.τ k := by simp only at h1; linarith
    rw [hτ' k hk, (hmult k hk).1, h2]
  · rw [hin k hk, hin' k hk]

/-- Under Assumption 5.1, `x*` is the unique solution of (P). -/
lemma IsNondeg.primal_unique (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {x : X}
    (hx : P.IsSolution x) : x = D.xs := by
  obtain ⟨hxs, hls, hint, hchart, hmult, hlin, hsec⟩ := hD
  obtain ⟨d, hd⟩ : ∃ d, d = x - D.xs := ⟨_, rfl⟩
  have h0x := complementarity hx.1 hls.1 (solutions_gap hP hx hls)
  have h0s := complementarity hxs.1 hls.1 (solutions_gap hP hxs hls)
  have hy : ∀ k, inner ℝ (D.ls k) (P.G k d) = 0 := fun k => by
    rw [hd, ← u_sub_u x D.xs k, inner_sub_right, h0x k, h0s k, sub_self]
  have hX0 : d ∈ D.X0 := fun k hk => by
    have := hy k
    rw [(hmult k hk).1, real_inner_smul_left, inner_gradient] at this
    exact (mul_eq_zero.1 this).resolve_left (hmult k hk).2.ne'
  have hB : ∀ k ∈ D.act, D.B k (P.G k d) = 0 := by
    intro k hk
    have hch := hchart k hk
    have hg0 : inner ℝ (gradient (D.ρ k) (P.u D.xs k)) (P.G k d) = 0 := by
      rw [inner_gradient]; exact hX0 k hk
    have hge : 0 ≤ hess (D.ρ k) (P.u D.xs k) (P.G k d) := by
      apply hess_nonneg_of_line isOpen_interior hch.contDiffOn hch.mem_interior hch.2.2.1 hg0
      filter_upwards [eventually_line_mem (v := P.G k d) hch.1,
        Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t htU ht
      have e : D.xs + t • d = (1 - t) • D.xs + t • x := by
        rw [hd, smul_sub, sub_smul, one_smul]; abel
      have hfeas : P.Feasible (D.xs + t • d) := by
        rw [e]
        exact convex_feasible hP hxs.1 hx.1 (by linarith [ht.2]) ht.1.le (by ring)
      have := hfeas k
      rw [u_add_smul] at this
      exact hch.nonneg this htU
    have hle : hess (D.ρ k) (P.u D.xs k) (P.G k d) ≤ 0 := by
      apply hess_nonpos_of_line isOpen_interior hch.contDiffOn hch.mem_interior hch.2.2.1 hg0
      filter_upwards [eventually_line_mem (v := P.G k d)
        (isOpen_interior.mem_nhds hch.mem_interior)] with t htU
      by_contra hpos
      push_neg at hpos
      have hzK : P.u D.xs k + t • P.G k d ∈ interior (P.K k) := by
        have hopen : IsOpen (interior (D.U k) ∩ D.ρ k ⁻¹' Ioi 0) :=
          hch.contDiffOn.continuousOn.isOpen_inter_preimage isOpen_interior isOpen_Ioi
        have hsub : interior (D.U k) ∩ D.ρ k ⁻¹' Ioi 0 ⊆ P.K k := fun w hw =>
          hch.mem_of_nonneg (interior_subset hw.1) (le_of_lt hw.2)
        exact interior_maximal hsub hopen ⟨htU, hpos⟩
      have hlz : inner ℝ (D.ls k) (P.u D.xs k + t • P.G k d) = 0 := by
        rw [inner_add_right, real_inner_smul_right, h0s k, hy k, mul_zero, add_zero]
      have := dual_eq_zero_of_interior (hls.1.2 k) hzK hlz
      rw [(hmult k hk).1] at this
      exact hch.grad_ne hch.mem ((smul_eq_zero.1 this).resolve_left (hmult k hk).2.ne')
    unfold Nondeg.B
    rw [le_antisymm hle hge, mul_zero]
  by_contra hne
  have hd0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.2 hne
  have := hsec d hX0 hd0
  rw [Finset.sum_eq_zero hB] at this
  exact lt_irrefl 0 this

end Nondeg

/-! ### Convergence of the central path -/

section Convergence

variable [FiniteDimensional ℝ X]

/-- If (P) has the unique solution `x*`, the central path converges to it. -/
theorem central_tendsto_primal (hP : P.Standing) {xs : X} (hxs : P.IsSolution xs)
    (huniq : ∀ x, P.IsSolution x → x = xs) (xc : ℝ → X)
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) : Tendsto xc (𝓝[>] 0) (𝓝 xs) := by
  have hSc : IsCompact {x | x ∈ {x : X | P.Feasible x} ∧ P.c x ≤ P.c (xc 1)} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_feasible hP).inter (isClosed_le P.c.continuous continuous_const)
    · exact isBounded_sublevel_of_unique (isClosed_feasible hP) (convex_feasible hP) P.c hxs.1
        (fun x hx hle => huniq x ⟨hx, fun x' hx' => hle.trans (hxs.2 x' hx')⟩) _
  refine hSc.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with μ hμ
    exact ⟨(hxc μ hμ.1).1.feasible, central_c_mono hP hμ.1 hμ.2.le (hxc μ hμ.1) (hxc 1 one_pos)⟩
  · intro y hyS hy
    apply huniq
    refine ⟨hyS.1, fun x' hx' => ?_⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨ε, hε⟩ : ∃ ε, ε = (P.c y - P.c x') / 2 := ⟨_, rfl⟩
    have hεpos : 0 < ε := by rw [hε]; linarith
    have hϑ := hP.ϑbar_pos
    have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), P.c (xc μ) < P.c y - ε := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / P.ϑbar by positivity)] with μ hμ
      obtain ⟨hdf, hval⟩ := (hxc μ hμ.1).value hP hμ.1
      have hw := weak_duality hdf.1 hdf.2 hx'
      have h1 : μ * P.ϑbar < ε := (lt_div_iff₀ hϑ).1 hμ.2
      linarith
    have hfr : ∃ᶠ μ in 𝓝[>] (0 : ℝ), xc μ ∈ {z | P.c y - ε < P.c z} :=
      (mapClusterPt_iff_frequently.1 hy) _
        ((isOpen_lt continuous_const P.c.continuous).mem_nhds (by show P.c y - ε < P.c y; linarith))
    obtain ⟨μ, h1, h2⟩ := (hfr.and_eventually hev).exists
    have h1' : P.c y - ε < P.c (xc μ) := h1
    linarith

/-- If (D) has the unique solution `λ*`, the duals of the central path converge to it. -/
theorem central_tendsto_dual (hP : P.Standing) {xs : X} (hxs : P.IsSolution xs) {ls : P.Y}
    (hls : P.IsDualSolution ls) (huniq : ∀ l, P.IsDualSolution l → l = ls) (xc : ℝ → X)
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) :
    Tendsto (fun μ => P.centralDual μ (xc μ)) (𝓝[>] 0) (𝓝 ls) := by
  have hdv : ∀ l, P.dualValCLM l = P.dualVal l := dualValCLM_apply
  have hSc : IsCompact {l | l ∈ {l : P.Y | P.DualFeasible l} ∧
      P.dualValCLM l ≤ P.ϑbar - P.c xs} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_dualFeasible.inter (isClosed_le P.dualValCLM.continuous continuous_const)
    · refine isBounded_sublevel_of_unique isClosed_dualFeasible convex_dualFeasible
        P.dualValCLM hls.1 (fun l hl hle => huniq l ⟨hl, fun l' hl' => ?_⟩) _
      have := hls.2 l' hl'
      rw [hdv, hdv] at hle
      linarith
  refine hSc.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with μ hμ
    obtain ⟨hdf, hval⟩ := (hxc μ hμ.1).value hP hμ.1
    refine ⟨hdf, ?_⟩
    rw [hdv]
    have h1 := hxs.2 _ (hxc μ hμ.1).1.feasible
    have h2 : P.ϑbar * μ ≤ P.ϑbar := by
      have := hP.ϑbar_pos
      nlinarith [hμ.2]
    linarith
  · intro y hyS hy
    apply huniq
    refine ⟨hyS.1, fun l' hl' => ?_⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨ε, hε⟩ : ∃ ε, ε = (P.dualVal y - P.dualVal l') / 2 := ⟨_, rfl⟩
    have hεpos : 0 < ε := by rw [hε]; linarith
    have hϑ := hP.ϑbar_pos
    have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), P.dualVal (P.centralDual μ (xc μ)) < P.dualVal y - ε := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / P.ϑbar by positivity)] with μ hμ
      obtain ⟨hdf, hval⟩ := (hxc μ hμ.1).value hP hμ.1
      have hw := weak_duality hl'.1 hl'.2 (hxc μ hμ.1).1.feasible
      have h1 : μ * P.ϑbar < ε := (lt_div_iff₀ hϑ).1 hμ.2
      linarith
    have hfr : ∃ᶠ μ in 𝓝[>] (0 : ℝ),
        P.centralDual μ (xc μ) ∈ {z | P.dualVal y - ε < P.dualValCLM z} :=
      (mapClusterPt_iff_frequently.1 hy) _
        ((isOpen_lt continuous_const P.dualValCLM.continuous).mem_nhds
          (by show P.dualVal y - ε < P.dualValCLM y; rw [hdv]; linarith))
    obtain ⟨μ, h1, h2⟩ := (hfr.and_eventually hev).exists
    have h1' : P.dualVal y - ε < P.dualValCLM (P.centralDual μ (xc μ)) := h1
    rw [hdv] at h1'
    linarith

/-- At an active node, `τ_k(μ) = μ θ_k ν_k / ρ_k(u_k(μ))` tends to `τ_k`. -/
theorem tau_tendsto (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) (xc : ℝ → X)
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) (hx : Tendsto xc (𝓝[>] 0) (𝓝 D.xs))
    (hl : Tendsto (fun μ => P.centralDual μ (xc μ)) (𝓝[>] 0) (𝓝 D.ls)) {k : Fin P.n}
    (hk : k ∈ D.act) :
    Tendsto (fun μ => μ * P.θ k * D.ν k / D.ρ k (P.u (xc μ) k)) (𝓝[>] 0) (𝓝 (D.τ k)) := by
  obtain ⟨-, -, -, hchart, hmult, -, -⟩ := hD
  have hch := hchart k hk
  have huk : Tendsto (fun μ => P.u (xc μ) k) (𝓝[>] 0) (𝓝 (P.u D.xs k)) :=
    ((continuous_u k).tendsto _).comp hx
  have hevU : ∀ᶠ μ in 𝓝[>] (0 : ℝ), P.u (xc μ) k ∈ interior (D.U k) :=
    huk.eventually (isOpen_interior.mem_nhds hch.mem_interior)
  have hevK : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ ∧ P.u (xc μ) k ∈ interior (P.K k) :=
    eventually_mem_nhdsWithin.mono fun μ hμ => ⟨hμ, (hxc μ hμ).1 k⟩
  have hg : Tendsto (fun μ => gradient (D.ρ k) (P.u (xc μ) k)) (𝓝[>] 0)
      (𝓝 (gradient (D.ρ k) (P.u D.xs k))) :=
    (((continuousOn_gradient₂ isOpen_interior hch.contDiffOn).continuousAt
      (isOpen_interior.mem_nhds hch.mem_interior)).tendsto).comp huk
  have hFt : Tendsto (fun μ => gradient (D.Ft k) (P.u (xc μ) k)) (𝓝[>] 0)
      (𝓝 (gradient (D.Ft k) (P.u D.xs k))) :=
    (((continuousOn_gradient₂ isOpen_interior hch.contDiffOn_Ft).continuousAt
      (isOpen_interior.mem_nhds hch.mem_interior)).tendsto).comp huk
  have hμ0 : Tendsto (fun μ : ℝ => μ * P.θ k) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun μ : ℝ => μ * P.θ k) (𝓝 0) (𝓝 (0 * P.θ k)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- `τ_k(μ) ∇ρ_k(u_k(μ)) = λ_k(μ) + μ θ_k ∇F̃_k(u_k(μ))`
  have hsum : Tendsto (fun μ => P.centralDual μ (xc μ) k + (μ * P.θ k) •
      gradient (D.Ft k) (P.u (xc μ) k)) (𝓝[>] 0) (𝓝 (D.ls k)) := by
    have h1 : Tendsto (fun μ => P.centralDual μ (xc μ) k) (𝓝[>] 0) (𝓝 (D.ls k)) :=
      ((continuous_apply k).tendsto _).comp hl
    have h2 := hμ0.smul hFt
    rw [zero_smul] at h2
    simpa using h1.add h2
  have hprod : Tendsto (fun μ => (μ * P.θ k * D.ν k / D.ρ k (P.u (xc μ) k)) •
      gradient (D.ρ k) (P.u (xc μ) k)) (𝓝[>] 0)
      (𝓝 (D.τ k • gradient (D.ρ k) (P.u D.xs k))) := by
    rw [← (hmult k hk).1]
    refine hsum.congr' ?_
    filter_upwards [hevU, hevK] with μ hU ⟨hμ, hK⟩
    have hgr := hch.gradient_eq hU hK
    simp only [centralDual]
    rw [hgr]
    have hρ := hch.pos hU hK
    rw [smul_add, smul_smul, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    congr 1
    ring
  have hgne : ∀ᶠ μ in 𝓝[>] (0 : ℝ), gradient (D.ρ k) (P.u (xc μ) k) ≠ 0 :=
    hevU.mono fun μ hU => hch.grad_ne (interior_subset hU)
  have hg0 : gradient (D.ρ k) (P.u D.xs k) ≠ 0 := hch.grad_ne hch.mem
  have hgg0 : inner ℝ (gradient (D.ρ k) (P.u D.xs k)) (gradient (D.ρ k) (P.u D.xs k)) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hg0)
  have hquot := (hprod.inner hg).div (hg.inner hg) hgg0
  rw [real_inner_smul_left, mul_div_assoc, div_self hgg0, mul_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [hgne] with μ hne
  rw [Pi.div_apply, real_inner_smul_left, mul_div_assoc, div_self, mul_one]
  rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hne)

end Convergence

end ConicProgram

end IPM
