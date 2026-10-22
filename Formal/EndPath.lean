module

public import Formal.Smoothing
public import Formal.LimitRegular
public import Formal.PerNodeLemmas
public import Formal.AvgHess

/-!
# The end of the path (Theorem `t:endpath`)

The stability results of Section `s:nbhd` for `Λ_∞(W)` transfer to the stability constant
`Λ_{∞,𝒬}(W)` of the projection onto the nodal gradient fields, by applying them to the conic
program whose map `G` is `z ↦ (∇z_h(ξ_k))_k`.  Near the solution, the weights of the central
path and the averaged Hessians compare with the limit weights `W*`, the optimality conditions
of the reduced problem and of the discrete problem give the motion of the nodal gradients, and a
continuity argument in `μ` closes the estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology Set Metric

namespace IPM

variable {d : ℕ}

/-! ### Averaged Hessians of `C²` functions -/

section AvgHessC2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {U : Set E}

lemma hessOp_symm_of_contDiffAt {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    inner ℝ (hessOp f x v) w = inner ℝ (hessOp f x w) v := by
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 (hf.eventually (by simp))
  exact hessOp_symm₂ hUo (fun y hy => (hU y hy).contDiffWithinAt) hxU v w

/-- **The averaged Hessian of a `C²` function** on a segment inside the open set where it is
`C²`: `∇f(u + h) - ∇f(u) = W̄ h`, `W̄` is symmetric, and `⟨W̄ v, v⟩` is the mean of the
`D²f(u + τh)[v, v]`, so that it lies between any bounds of these. -/
theorem avgHess_C2 (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {u h : E}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, u + τ • h ∈ U) :
    gradient f (u + h) - gradient f u = avgHess f u h h ∧
      (∀ v w, inner ℝ (avgHess f u h v) w = inner ℝ (avgHess f u h w) v) ∧
      ∀ v (a b : ℝ), (∀ τ ∈ Icc (0 : ℝ) 1, a ≤ hess f (u + τ • h) v ∧ hess f (u + τ • h) v ≤ b) →
        a ≤ inner ℝ (avgHess f u h v) v ∧ inner ℝ (avgHess f u h v) v ≤ b := by
  have hc : ContinuousOn (fun τ : ℝ => hessOp f (u + τ • h)) (Icc 0 1) :=
    (continuousOn_hessOp₂ hU hf).comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun _ hτ => hseg _ hτ
  have hi : IntervalIntegrable (fun τ : ℝ => hessOp f (u + τ • h)) MeasureTheory.volume 0 1 :=
    hc.intervalIntegrable_of_Icc zero_le_one
  have hcs : ∀ v w, ContinuousOn (fun τ : ℝ => inner ℝ (hessOp f (u + τ • h) v) w) (Icc 0 1) :=
    fun v w => ((ContinuousLinearMap.apply ℝ E v).continuous.comp_continuousOn hc).inner
      continuousOn_const
  have his : ∀ v w, IntervalIntegrable (fun τ : ℝ => inner ℝ (hessOp f (u + τ • h) v) w)
      MeasureTheory.volume 0 1 := fun v w => (hcs v w).intervalIntegrable_of_Icc zero_le_one
  have hinner : ∀ v w, inner ℝ (avgHess f u h v) w =
      ∫ τ in (0 : ℝ)..1, inner ℝ (hessOp f (u + τ • h) v) w := by
    intro v w
    have hcv : ContinuousOn (fun τ : ℝ => hessOp f (u + τ • h) v) (Icc 0 1) :=
      (ContinuousLinearMap.apply ℝ E v).continuous.comp_continuousOn hc
    have hiv : IntervalIntegrable (fun τ : ℝ => hessOp f (u + τ • h) v)
        MeasureTheory.volume 0 1 := hcv.intervalIntegrable_of_Icc zero_le_one
    have hcomm := (innerSL ℝ w).intervalIntegral_comp_comm hiv
    simp only [innerSL_apply_apply] at hcomm
    rw [avgHess, ContinuousLinearMap.intervalIntegral_apply hi v, real_inner_comm, ← hcomm]
    exact intervalIntegral.integral_congr fun τ _ => real_inner_comm _ _
  refine ⟨?_, fun v w => ?_, fun v a b hab => ?_⟩
  · refine ext_inner_right ℝ fun w => ?_
    rw [inner_sub_left, hinner]
    have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => inner ℝ (gradient f (u + s • h)) w)
        (inner ℝ (hessOp f (u + τ • h) h) w) τ := fun τ hτ => by
      rw [uIcc_of_le zero_le_one] at hτ
      exact hasDerivAt_line_grad₂ hU hf w (hseg τ hτ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (his h w)]
    simp
  · rw [hinner, hinner]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le zero_le_one] at hτ
    exact hessOp_symm₂ hU hf (hseg τ hτ) v w
  · rw [hinner]
    constructor
    · calc a = ∫ τ in (0 : ℝ)..1, a := by simp
        _ ≤ ∫ τ in (0 : ℝ)..1, inner ℝ (hessOp f (u + τ • h) v) v :=
          intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const (his v v)
            fun τ hτ => (hab τ hτ).1
    · calc ∫ τ in (0 : ℝ)..1, inner ℝ (hessOp f (u + τ • h) v) v
          ≤ ∫ τ in (0 : ℝ)..1, b :=
          intervalIntegral.integral_mono_on zero_le_one (his v v) intervalIntegrable_const
            fun τ hτ => (hab τ hτ).2
        _ = b := by simp

end AvgHessC2

namespace Discretization

variable {D : Discretization d}

/-- The conic program of the nodal gradients `z ↦ (∇z_h(ξ_k))_k`, with the averaging weights
of `D` (its cones and barriers play no role). -/
@[reducible] def gradProg (D : Discretization d) : ConicProgram (EuclideanSpace ℝ (Fin D.m)) :=
  ConicProgram.uniform (EuclideanSpace ℝ (Fin D.m)) D.n d Set.univ (fun _ => 0) 1 D.θ D.grad
    (fun _ => 0) 0

/-- The quadratic forms of a family of operators. -/
def quadOf (W : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Fin D.n → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun k v => inner ℝ (W k v) v

lemma gradStabBound_iff (W : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (L : ℝ) : D.GradStabBound (quadOf W) L ↔ D.gradProg.StabBoundW W L :=
  Iff.rfl

lemma gradStab_eq_stabW (W : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    D.gradStab (quadOf W) = D.gradProg.stabW W := rfl

/-- **Continuation of `Λ_{∞,𝒬}`** (Lemma `l:propagation` for the nodal gradient fields). -/
lemma gradStab_continuation (hθ : ∀ k, 0 < D.θ k)
    (hinj : ∀ z, (∀ k, D.grad k z = 0) → z = 0)
    {W W' : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hW : ∀ k, IsPosDef (W k)) (hW' : ∀ k, IsPosDef (W' k)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcmp : ∀ k v, (1 - ρ) ^ 2 * inner ℝ (W k v) v ≤ inner ℝ (W' k v) v ∧
      inner ℝ (W' k v) v ≤ inner ℝ (W k v) v / (1 - ρ) ^ 2)
    {L : ℝ} (hL : D.GradStabBound (quadOf W) L) (hρL : ρ * L ≤ 1 / 20) :
    D.GradStabBound (quadOf W') (3 / 2 * L) :=
  ConicProgram.continuation_stab D.gradProg hθ (fun z hz => hinj z (fun k => congrFun hz k))
    hW hW' hρ hρ1 hcmp hL hρL

/-- The least bound is a bound. -/
lemma gradStabBound_gradStab (hθ : ∀ k, 0 < D.θ k)
    {W : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hW : ∀ k, IsPosDef (W k)) : D.GradStabBound (quadOf W) (D.gradStab (quadOf W)) :=
  ConicProgram.stabBoundW_stabW (P := D.gradProg) hθ hW

lemma gradStab_nonneg (hθ : ∀ k, 0 < D.θ k)
    {W : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hW : ∀ k, IsPosDef (W k)) : 0 ≤ D.gradStab (quadOf W) :=
  ConicProgram.stabW_nonneg (P := D.gradProg) hθ hW

lemma gradStab_le {W : Fin D.n → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : D.GradStabBound W L) : D.gradStab W ≤ L :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hL0, hL⟩

/-- `GradStabBound` does not change when all the weights are multiplied by `c > 0`. -/
lemma gradStabBound_smul (W : Fin D.n → EuclideanSpace ℝ (Fin d) → ℝ) {c : ℝ} (hc : 0 < c)
    (L : ℝ) : D.GradStabBound (fun k v => c * W k v) L ↔ D.GradStabBound W L := by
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

/-- `Λ_{∞,𝒬}(W)` is `0` or at least `1`: an element of `𝒬` is its own projection. -/
lemma gradStab_eq_zero_or_one_le (hθ : ∀ k, 0 < D.θ k)
    {W : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hW : ∀ k, IsPosDef (W k)) :
    D.gradStab (quadOf W) = 0 ∨ 1 ≤ D.gradStab (quadOf W) := by
  by_cases hall : ∀ z k, D.grad k z = 0
  · left
    refine le_antisymm (gradStab_le le_rfl fun q z _ => ?_) (gradStab_nonneg hθ hW)
    simp only [hall z, quadOf, map_zero, inner_zero_right, Real.sqrt_zero]
    rw [zero_mul]
    exact Real.iSup_le (fun _ => le_rfl) le_rfl
  · right
    push Not at hall
    obtain ⟨z, k₀, hk₀⟩ := hall
    have hpos : 0 < ⨆ k, Real.sqrt (quadOf W k (D.grad k z)) := by
      have h1 : 0 < Real.sqrt (quadOf W k₀ (D.grad k₀ z)) := Real.sqrt_pos.2 ((hW k₀).2 _ hk₀)
      exact lt_of_lt_of_le h1 (le_ciSup (f := fun k => Real.sqrt (quadOf W k (D.grad k z)))
        (Finite.bddAbove_range _) k₀)
    have hproj : D.IsGradProj (quadOf W) (fun k => D.grad k z) z := by
      intro z'
      simp only [sub_self, quadOf, map_zero, inner_zero_right, mul_zero, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hθ k).le ((hW k).nonneg _)
    refine le_csInf ⟨_, gradStab_nonneg hθ hW, gradStabBound_gradStab hθ hW⟩ fun L hL => ?_
    have := hL.2 _ z hproj
    by_contra hlt
    have : L * (⨆ k, Real.sqrt (quadOf W k (D.grad k z))) <
        ⨆ k, Real.sqrt (quadOf W k (D.grad k z)) := by
      nlinarith [hL.1]
    linarith

end Discretization

/-! ### Helpers -/

variable {K0 : Set (EuclideanSpace ℝ (Fin (d + 2)))} {F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ}
  {ϑ0 : ℝ}

lemma EnergyHyp.contDiffAt_energy (h : EnergyHyp K0) {q : EuclideanSpace ℝ (Fin d)}
    (hq : IsRegularGradient K0 F0 q) : ContDiffAt ℝ 3 (energy K0) q := by
  obtain ⟨⟨U, ν, ρ, Ft, hc, hρ3, hF3, hs⟩, -⟩ := hq
  rw [stq_one_zero_zero] at hs
  obtain ⟨R, -, -, -, hev⟩ := h.energy_local hc hρ3 hs
  exact hev.self_of_nhds.1

lemma isOpen_setOf_contDiffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (n : ℕ) :
    IsOpen {x | ContDiffAt ℝ n f x} :=
  isOpen_iff_mem_nhds.2 fun x hx => by
    have hx' : ContDiffAt ℝ n f x := hx
    exact hx'.eventually (by simp)

/-- The comparison factors: `(1 - a)(1 - b) ≥ (1 - ρ)²` and `(1 + a)(1 + b) ≤ (1 - ρ)⁻²` for
`a, b ≥ 0`, `a + b ≤ ρ ≤ 1/20`. -/
lemma cmp_factors {a b ρ h x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ ρ) (hρ : ρ ≤ 1 / 20)
    (hh : 0 ≤ h) (h1 : (1 - a) * (1 - b) * h ≤ x) (h2 : x ≤ (1 + a) * (1 + b) * h) :
    (1 - ρ) ^ 2 * h ≤ x ∧ x ≤ h / (1 - ρ) ^ 2 := by
  have hρ0 : 0 ≤ ρ := le_trans (add_nonneg ha hb) hab
  have h1ρ : 0 < (1 - ρ) ^ 2 := by nlinarith
  constructor
  · have : (1 - ρ) ^ 2 ≤ (1 - a) * (1 - b) := by nlinarith
    nlinarith
  · rw [le_div_iff₀ h1ρ]
    have hup : (1 + a) * (1 + b) * (1 - ρ) ^ 2 ≤ 1 := by
      have e1 : (1 + a) * (1 + b) ≤ (1 + ρ / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have e2 : (1 + ρ / 2) ^ 2 * (1 - ρ) ^ 2 ≤ 1 := by
        have : (1 + ρ / 2) * (1 - ρ) ≤ 1 := by nlinarith
        have h0 : 0 ≤ (1 + ρ / 2) * (1 - ρ) := by nlinarith
        nlinarith
      nlinarith
    nlinarith

namespace Discretization

variable {D : Discretization d}

/-- **The discrete Euler–Lagrange equation** at a solution whose nodal gradients are regular:
`∑_k ω_k ∇ℰ(q*_k) · ∇z_h(ξ_k) + ∑_k ω_k f(ξ_k) z_h(ξ_k) = 0` for every `z_h ∈ V_h⁰`. -/
lemma euler_lagrange_solution (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k)
    {xs : D.Var} (hxs : (D.toConic K0 F0 ϑ0).IsSolution xs)
    (hreg : ∀ k, IsRegularGradient K0 F0 (D.nodalGrad xs k)) (z : EuclideanSpace ℝ (Fin D.m)) :
    D.load z + ∑ k, D.ω k * inner ℝ (gradient (energy K0) (D.nodalGrad xs k)) (D.grad k z) =
      0 := by
  have hS := D.slackHyp hP hω
  have hu : ∀ k, (D.toConic K0 F0 ϑ0).u xs k =
      stq (energy K0 (D.nodalGrad xs k)) 1 (D.nodalGrad xs k) := fun k => by
    rw [u_toConic, solution_slack hP hω hxs k]
  have hch : ∀ k, ∃ V : Set (EuclideanSpace ℝ (Fin (d + 2))), IsOpen V ∧ ∃ ν : ℝ,
      ∃ Ft : EuclideanSpace ℝ (Fin (d + 2)) → ℝ,
        IsRegularChart K0 F0 (stq (energy K0 (D.nodalGrad xs k)) 1 (D.nodalGrad xs k)) V ν
          (rhoE K0) Ft ∧ ContDiffOn ℝ 3 (rhoE K0) V := by
    intro k
    obtain ⟨⟨U, ν, ρ, Ft, hc, hρ3, hF3, hs⟩, -⟩ := hreg k
    rw [stq_one_zero_zero] at hs
    obtain ⟨V, hV, Ft', h1, h2, -⟩ := hS.energyHyp.chart_rhoE hc hρ3 hF3 hs
    exact ⟨V, hV, ν, Ft', h1, h2⟩
  choose V hVo ν Ft hchart hρ3 using hch
  have hdρ : ∀ k, DifferentiableAt ℝ (rhoE K0)
      (stq (energy K0 (D.nodalGrad xs k)) 1 (D.nodalGrad xs k)) := fun k =>
    ((hρ3 k).contDiffAt ((hVo k).mem_nhds (hchart k).mem)).differentiableAt (by norm_num)
  have hEd : ∀ k, DifferentiableAt ℝ (energy K0) (D.nodalGrad xs k) := fun k =>
    (hS.energyHyp.contDiffAt_energy (hreg k)).differentiableAt (by norm_num)
  obtain ⟨ls, hls⟩ := ConicProgram.exists_dualSolution hP hxs
  have hgap := ConicProgram.solutions_gap hP hxs hls
  have hlsk : ∀ k, ls k = D.ω k • gradient (rhoE K0) ((D.toConic K0 F0 ϑ0).u xs k) := by
    intro k
    have hc : IsRegularChart K0 F0 ((D.toConic K0 F0 ϑ0).u xs k) (V k) (ν k) (rhoE K0) (Ft k) := by
      rw [hu k]; exact hchart k
    obtain ⟨τ', -, hτeq⟩ := hc.dual_eq (hls.1.2 k)
      (ConicProgram.complementarity hxs.1 hls.1 hgap k)
    have hs1 : inner ℝ (ls k) eS = D.ω k := by
      have h := hls.1.1 ((0 : EuclideanSpace ℝ (Fin D.m)), Pi.single k 1)
      rw [c_single, sum_single (f := fun j v => inner ℝ (ls j) v)
        (fun j => inner_zero_right _)] at h
      exact h
    have hs2 : inner ℝ (gradient (rhoE K0) ((D.toConic K0 F0 ϑ0).u xs k)) eS = 1 := by
      rw [inner_gradient, hu k, fderiv_rhoE_eS (hdρ k)]
    rw [hτeq, real_inner_smul_left, hs2, mul_one] at hs1
    rw [hτeq, hs1]
  have h := hls.1.1 ((z, (0 : Fin D.n → ℝ)) : D.Var)
  rw [c_toConic] at h
  have hterm : ∀ k, inner ℝ (ls k) ((D.toConic K0 F0 ϑ0).G k ((z, (0 : Fin D.n → ℝ)) : D.Var)) =
      -(D.ω k * inner ℝ (gradient (energy K0) (D.nodalGrad xs k)) (D.grad k z)) := by
    intro k
    rw [hlsk k, real_inner_smul_left, inner_gradient, toConic_G, hu k]
    simp only [Pi.zero_apply]
    rw [fderiv_rhoE_stq (hdρ k) (hEd k)]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_neg_distrib] at h
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
  linarith

/-- **The Euler–Lagrange equation of the reduced problem** at a central point:
`∑_k ω_k ∇g(q_k(μ); μ_k) · ∇z_h(ξ_k) + ∑_k ω_k f(ξ_k) z_h(ξ_k) = 0`. -/
lemma euler_lagrange_central (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k)
    {μ : ℝ} (hμ : 0 < μ) {x : D.Var} (hx : (D.toConic K0 F0 ϑ0).IsCentral μ x)
    (z : EuclideanSpace ℝ (Fin D.m)) :
    D.load z + ∑ k, D.ω k * inner ℝ (gradient (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k))
      (D.nodalGrad x k)) (D.grad k z) = 0 := by
  have hS := D.slackHyp hP hω
  have key : ∀ k, (D.toConic K0 F0 ϑ0).θ k * inner ℝ (gradient ((D.toConic K0 F0 ϑ0).F k)
      ((D.toConic K0 F0 ϑ0).u x k)) ((D.toConic K0 F0 ϑ0).G k ((z, (0 : Fin D.n → ℝ)) : D.Var)) =
      D.ω k / μ * inner ℝ (gradient (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k))
        (D.nodalGrad x k)) (D.grad k z) := by
    intro k
    have hθ := hP.θ_pos k
    have hωk := hω k
    have hμk : 0 < μ * D.θ k / D.ω k := by positivity
    have hint : stq (x.2 k) 1 (D.nodalGrad x k) ∈ interior K0 := by
      rw [← u_toConic]; exact hx.1 k
    have henv := (hS.smoothed_local hμk hint (central_slack_stationary hP hω hμ hx k)).2.2
      (D.grad k z)
    rw [← inner_gradient] at henv
    rw [henv, u_toConic, toConic_G]
    simp only [Pi.zero_apply]
    rw [stq_zero, zero_smul, zero_add]
    show D.θ k * _ = _
    field_simp
  have h := hx.gradPhi_eq_zero hP ((z, (0 : Fin D.n → ℝ)) : D.Var)
  unfold ConicProgram.gradPhi at h
  rw [c_toConic, Finset.sum_congr rfl (fun k _ => key k)] at h
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
  have e : ∑ k, D.ω k / μ * inner ℝ (gradient (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k))
      (D.nodalGrad x k)) (D.grad k z) = (∑ k, D.ω k * inner ℝ (gradient
        (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k)) (D.grad k z)) / μ := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, ← add_div, div_eq_zero_iff] at h
  rcases h with h | h
  · exact h
  · exact absurd h hμ.ne'

lemma ωθ_le (k : Fin D.n) : D.ωθ ≤ D.ω k / D.θ k :=
  ciInf_le (Finite.bddBelow_range _) k

lemma ωθ_pos (hn : 0 < D.n) (hθ : ∀ k, 0 < D.θ k) (hω : ∀ k, 0 < D.ω k) : 0 < D.ωθ := by
  haveI : Nonempty (Fin D.n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := fun k => D.ω k / D.θ k)
  rw [ωθ, ← hk]
  exact div_pos (hω k) (hθ k)

set_option maxHeartbeats 1600000 in
/-- **The estimate at a fixed `μ`** (proof of Theorem `t:endpath`): if `η ≤ δ`, `μ ≤ μ̄ ω_θ` and
`Λ* ρ ≤ 1/20` with `ρ = L₂μ/ω_θ + L₃η`, then `|q_k(μ) - q*_k| ≤ 3Λ*L₁μ/(2λ₋ω_θ)` and
`Λ_∞(u(μ)) ≤ 1 + (3/2)Λ*`. -/
theorem core_estimate {R : Set (EuclideanSpace ℝ (Fin d))} {δ μbar L1 L2 lam L3 : ℝ}
    (hEC : EndConstants K0 F0 R δ μbar L1 L2 lam L3)
    (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k)
    {xs : D.Var} (hxs : (D.toConic K0 F0 ϑ0).IsSolution xs) (hxR : ∀ k, D.nodalGrad xs k ∈ R)
    {μ : ℝ} (hμ : 0 < μ) {x : D.Var} (hx : (D.toConic K0 F0 ϑ0).IsCentral μ x)
    {η : ℝ} (hη : ∀ k, ‖D.nodalGrad x k - D.nodalGrad xs k‖ ≤ η) (hηδ : η ≤ δ)
    (hμω : μ ≤ μbar * D.ωθ) (hΛ : 1 ≤ D.gradStab (D.wStar K0 xs))
    (hρ : D.gradStab (D.wStar K0 xs) * (max L2 0 * μ / D.ωθ + max L3 0 * η) ≤ 1 / 20) :
    (∀ k, ‖D.nodalGrad x k - D.nodalGrad xs k‖ ≤
        3 * D.gradStab (D.wStar K0 xs) * L1 * μ / (2 * lam * D.ωθ)) ∧
      (D.toConic K0 F0 ϑ0).StabBound ((D.toConic K0 F0 ϑ0).u x)
        (1 + 3 / 2 * D.gradStab (D.wStar K0 xs)) ∧
      D.GradStabBound (fun k v => D.ω k / D.θ k *
        hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v)
        (3 / 2 * D.gradStab (D.wStar K0 xs)) ∧
      ∀ k v, D.ω k / D.θ k * (19 / 20 * lam * ‖v‖ ^ 2) ≤
        D.ω k / D.θ k * hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v := by
  obtain ⟨⟨hδ, hμbar, hlam⟩, hregδ, -, hgrad, hcmp, heig, hlip⟩ := hEC
  have hS := D.slackHyp hP hω
  have hE := hS.energyHyp
  have hθ := hP.θ_pos
  haveI : Nonempty (Fin D.n) := ⟨⟨0, hP.pos⟩⟩
  obtain ⟨Λs, hΛs⟩ : ∃ Λs, Λs = D.gradStab (D.wStar K0 xs) := ⟨_, rfl⟩
  rw [← hΛs] at hΛ hρ ⊢
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = max L2 0 * μ / D.ωθ + max L3 0 * η := ⟨_, rfl⟩
  rw [← hρdef] at hρ
  have hη0 : 0 ≤ η := le_trans (norm_nonneg _) (hη ⟨0, hP.pos⟩)
  have hωθ : 0 < D.ωθ := ωθ_pos hP.pos hθ hω
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  have hρ1 : ρ ≤ 1 / 20 := by nlinarith
  have hRδ : R ⊆ cthickening δ R := self_subset_cthickening R
  -- the points
  have hqR : ∀ k, D.nodalGrad x k ∈ cthickening δ R := fun k =>
    mem_cthickening_of_dist_le _ _ _ _ (hxR k) (by rw [dist_eq_norm]; linarith [hη k])
  have hsegR : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      D.nodalGrad xs k + τ • (D.nodalGrad x k - D.nodalGrad xs k) ∈ cthickening δ R := by
    intro k τ hτ
    refine mem_cthickening_of_dist_le _ _ _ _ (hxR k) ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    nlinarith [hη k, norm_nonneg (D.nodalGrad x k - D.nodalGrad xs k), hτ.2]
  have hμk : ∀ k, 0 < μ * D.θ k / D.ω k ∧ μ * D.θ k / D.ω k ≤ μ / D.ωθ := by
    intro k
    refine ⟨div_pos (mul_pos hμ (hθ k)) (hω k), ?_⟩
    rw [mul_div_assoc, div_eq_mul_inv μ]
    refine mul_le_mul_of_nonneg_left ?_ hμ.le
    rw [← inv_div]
    exact inv_anti₀ hωθ (ωθ_le k)
  have hμk' : ∀ k, μ * D.θ k / D.ω k ≤ μbar := fun k =>
    (hμk k).2.trans ((div_le_iff₀ hωθ).2 (by linarith))
  -- `ℰ` is `C²` near `R_δ`
  have hEC3 : ∀ q ∈ cthickening δ R, ContDiffAt ℝ 3 (energy K0) q := fun q hq =>
    hE.contDiffAt_energy (hregδ q hq)
  have hUo := isOpen_setOf_contDiffAt (energy K0) 3
  have hEU : ContDiffOn ℝ 2 (energy K0) {q | ContDiffAt ℝ 3 (energy K0) q} := fun q hq =>
    ((show ContDiffAt ℝ 3 (energy K0) q from hq).of_le (by norm_num)).contDiffWithinAt
  -- `L₁ ≥ 0`
  have hL1 : 0 ≤ L1 := by
    have := hgrad _ (hqR ⟨0, hP.pos⟩) μbar hμbar le_rfl
    have h0 := norm_nonneg (gradient (smoothedEnergy K0 F0 μbar) (D.nodalGrad x ⟨0, hP.pos⟩) -
      gradient (energy K0) (D.nodalGrad x ⟨0, hP.pos⟩))
    nlinarith
  -- the weights
  obtain ⟨c, hc⟩ : ∃ c : Fin D.n → ℝ, c = fun k => D.ω k / D.θ k := ⟨_, rfl⟩
  have hcpos : ∀ k, 0 < c k := fun k => by rw [hc]; exact div_pos (hω k) (hθ k)
  have hcge : ∀ k, D.ωθ ≤ c k := fun k => by rw [hc]; exact ωθ_le k
  have hcθ : ∀ k, D.θ k * c k = D.ω k := fun k => by
    rw [hc]; field_simp [(hθ k).ne']
  obtain ⟨Ws, hWs⟩ : ∃ Ws : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      Ws = fun k => c k • hessOp (energy K0) (D.nodalGrad xs k) := ⟨_, rfl⟩
  obtain ⟨Wm, hWm⟩ : ∃ Wm : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      Wm = fun k => c k • hessOp (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) :=
    ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ Wb : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      Wb = fun k => c k • avgHess (energy K0) (D.nodalGrad xs k)
        (D.nodalGrad x k - D.nodalGrad xs k) := ⟨_, rfl⟩
  have hquad : ∀ (W : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) k v,
      quadOf W k v = inner ℝ (W k v) v := fun W k v => rfl
  have hWsq : ∀ k v, inner ℝ (Ws k v) v = c k * hess (energy K0) (D.nodalGrad xs k) v := by
    intro k v; rw [hWs]; simp [hess, real_inner_smul_left]
  have hWmq : ∀ k v, inner ℝ (Wm k v) v =
      c k * hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v := by
    intro k v; rw [hWm]; simp [hess, real_inner_smul_left]
  have hWbq : ∀ k v, inner ℝ (Wb k v) v = c k * inner ℝ (avgHess (energy K0)
      (D.nodalGrad xs k) (D.nodalGrad x k - D.nodalGrad xs k) v) v := by
    intro k v; rw [hWb]; simp [real_inner_smul_left]
  have hstar : quadOf Ws = D.wStar K0 xs := by
    funext k v; rw [hquad, hWsq, hc]; rfl
  -- the averaged Hessians
  have havg : ∀ k, _ := fun k => avgHess_C2 hUo hEU (u := D.nodalGrad xs k)
    (h := D.nodalGrad x k - D.nodalGrad xs k) fun τ hτ => hEC3 _ (hsegR k τ hτ)
  -- comparisons with `W*`
  have hcmpm : ∀ k v, (1 - ρ) ^ 2 * inner ℝ (Ws k v) v ≤ inner ℝ (Wm k v) v ∧
      inner ℝ (Wm k v) v ≤ inner ℝ (Ws k v) v / (1 - ρ) ^ 2 := by
    intro k v
    have hs0 : 0 ≤ hess (energy K0) (D.nodalGrad xs k) v :=
      le_trans (mul_nonneg hlam.le (sq_nonneg _)) (heig _ (hRδ (hxR k)) v)
    have hq0 : 0 ≤ hess (energy K0) (D.nodalGrad x k) v :=
      le_trans (mul_nonneg hlam.le (sq_nonneg _)) (heig _ (hqR k) v)
    obtain ⟨g1, g2⟩ := hcmp _ (hqR k) _ (hμk k).1 (hμk' k) v
    obtain ⟨l1, l2⟩ := hlip _ (hxR k) _ (le_trans (hη k) hηδ) v
    obtain ⟨a, ha⟩ : ∃ a, a = max L2 0 * (μ * D.θ k / D.ω k) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = max L3 0 * ‖D.nodalGrad x k - D.nodalGrad xs k‖ := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg (le_max_right _ _) (hμk k).1.le
    have hb0 : 0 ≤ b := by rw [hb]; exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
    have hab : a + b ≤ ρ := by
      rw [ha, hb, hρdef]
      have e1 : max L2 0 * (μ * D.θ k / D.ω k) ≤ max L2 0 * μ / D.ωθ :=
        (mul_le_mul_of_nonneg_left (hμk k).2 (le_max_right _ _)).trans_eq (by ring)
      have e2 : max L3 0 * ‖D.nodalGrad x k - D.nodalGrad xs k‖ ≤ max L3 0 * η :=
        mul_le_mul_of_nonneg_left (hη k) (le_max_right _ _)
      linarith
    have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    -- `(1 - a) h ≤ ∇²g ≤ (1 + a) h` and `(1 - b) h* ≤ h ≤ (1 + b) h*`
    have g1' : (1 - a) * hess (energy K0) (D.nodalGrad x k) v ≤
        hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hq0) g1
      rw [ha]; nlinarith [le_max_left L2 0, (hμk k).1]
    have g2' : hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v ≤
        (1 + a) * hess (energy K0) (D.nodalGrad x k) v := by
      refine le_trans g2 (mul_le_mul_of_nonneg_right ?_ hq0)
      rw [ha]; nlinarith [le_max_left L2 0, (hμk k).1]
    have l1' : (1 - b) * hess (energy K0) (D.nodalGrad xs k) v ≤
        hess (energy K0) (D.nodalGrad x k) v := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hs0) l1
      rw [hb]; nlinarith [le_max_left L3 0, norm_nonneg (D.nodalGrad x k - D.nodalGrad xs k)]
    have l2' : hess (energy K0) (D.nodalGrad x k) v ≤
        (1 + b) * hess (energy K0) (D.nodalGrad xs k) v := by
      refine le_trans l2 (mul_le_mul_of_nonneg_right ?_ hs0)
      rw [hb]; nlinarith [le_max_left L3 0, norm_nonneg (D.nodalGrad x k - D.nodalGrad xs k)]
    have hlo : (1 - a) * (1 - b) * hess (energy K0) (D.nodalGrad xs k) v ≤
        hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v := by
      rw [mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left l1' (by linarith)) g1'
    have hhi : hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v ≤
        (1 + a) * (1 + b) * hess (energy K0) (D.nodalGrad xs k) v := by
      rw [mul_assoc]; exact le_trans g2' (mul_le_mul_of_nonneg_left l2' (by linarith))
    obtain ⟨r1, r2⟩ := cmp_factors ha0 hb0 hab hρ1 hs0 hlo hhi
    rw [hWsq, hWmq]
    constructor
    · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left r1 (hcpos k).le
    · exact (mul_le_mul_of_nonneg_left r2 (hcpos k).le).trans_eq (by ring)
  -- the averaged Hessians compare with `W*` and are bounded below by `λ₋`
  have hcmpb : ∀ k v, ((1 - ρ) ^ 2 * inner ℝ (Ws k v) v ≤ inner ℝ (Wb k v) v ∧
      inner ℝ (Wb k v) v ≤ inner ℝ (Ws k v) v / (1 - ρ) ^ 2) ∧
      c k * (lam * ‖v‖ ^ 2) ≤ inner ℝ (Wb k v) v := by
    intro k v
    have hs0 : 0 ≤ hess (energy K0) (D.nodalGrad xs k) v :=
      le_trans (mul_nonneg hlam.le (sq_nonneg _)) (heig _ (hRδ (hxR k)) v)
    obtain ⟨β, hβ⟩ : ∃ β, β = max L3 0 * η := ⟨_, rfl⟩
    have hβ0 : 0 ≤ β := by rw [hβ]; exact mul_nonneg (le_max_right _ _) hη0
    have hβρ : 0 + β ≤ ρ := by
      rw [zero_add, hβ, hρdef]
      have : 0 ≤ max L2 0 * μ / D.ωθ := by positivity
      linarith
    have hpt : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - β) * hess (energy K0) (D.nodalGrad xs k) v ≤
        hess (energy K0) (D.nodalGrad xs k + τ • (D.nodalGrad x k - D.nodalGrad xs k)) v ∧
        hess (energy K0) (D.nodalGrad xs k + τ • (D.nodalGrad x k - D.nodalGrad xs k)) v ≤
          (1 + β) * hess (energy K0) (D.nodalGrad xs k) v := by
      intro τ hτ
      have ht : ‖D.nodalGrad xs k + τ • (D.nodalGrad x k - D.nodalGrad xs k) -
          D.nodalGrad xs k‖ ≤ η := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
        nlinarith [hη k, norm_nonneg (D.nodalGrad x k - D.nodalGrad xs k), hτ.2]
      have hn0 := norm_nonneg (D.nodalGrad xs k + τ • (D.nodalGrad x k - D.nodalGrad xs k) -
          D.nodalGrad xs k)
      obtain ⟨l1, l2⟩ := hlip _ (hxR k) _ (le_trans ht hηδ) v
      constructor
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hs0) l1
        rw [hβ]; nlinarith [le_max_left L3 0, le_max_right L3 0]
      · refine le_trans l2 (mul_le_mul_of_nonneg_right ?_ hs0)
        rw [hβ]; nlinarith [le_max_left L3 0, le_max_right L3 0]
    obtain ⟨a1, a2⟩ := (havg k).2.2 v _ _ hpt
    have ha1' : (1 - 0) * (1 - β) * hess (energy K0) (D.nodalGrad xs k) v ≤
        inner ℝ (avgHess (energy K0) (D.nodalGrad xs k) (D.nodalGrad x k - D.nodalGrad xs k) v) v :=
      by simpa using a1
    have ha2' : inner ℝ (avgHess (energy K0) (D.nodalGrad xs k)
        (D.nodalGrad x k - D.nodalGrad xs k) v) v ≤
        (1 + 0) * (1 + β) * hess (energy K0) (D.nodalGrad xs k) v := by simpa using a2
    obtain ⟨r1, r2⟩ := cmp_factors le_rfl hβ0 hβρ hρ1 hs0 ha1' ha2'
    obtain ⟨b1, -⟩ := (havg k).2.2 v (lam * ‖v‖ ^ 2) ((1 + β) *
      hess (energy K0) (D.nodalGrad xs k) v) (fun τ hτ => ⟨heig _ (hsegR k τ hτ) v, (hpt τ hτ).2⟩)
    rw [hWsq, hWbq]
    refine ⟨⟨?_, ?_⟩, mul_le_mul_of_nonneg_left b1 (hcpos k).le⟩
    · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left r1 (hcpos k).le
    · exact (mul_le_mul_of_nonneg_left r2 (hcpos k).le).trans_eq (by ring)
  -- positive definiteness
  have hWspos : ∀ k v, c k * (lam * ‖v‖ ^ 2) ≤ inner ℝ (Ws k v) v := fun k v => by
    rw [hWsq]; exact mul_le_mul_of_nonneg_left (heig _ (hRδ (hxR k)) v) (hcpos k).le
  have hposv : ∀ k (v : EuclideanSpace ℝ (Fin d)), v ≠ 0 → 0 < c k * (lam * ‖v‖ ^ 2) :=
    fun k v hv => mul_pos (hcpos k) (mul_pos hlam (pow_pos (norm_pos_iff.2 hv) 2))
  have h1ρ : 0 < (1 - ρ) ^ 2 := by nlinarith
  have hWsPD : ∀ k, IsPosDef (Ws k) := by
    intro k
    refine ⟨fun v w => ?_, fun v hv => lt_of_lt_of_le (hposv k v hv) (hWspos k v)⟩
    have hC2 : ContDiffAt ℝ 2 (energy K0) (D.nodalGrad xs k) :=
      (hEC3 _ (hRδ (hxR k))).of_le (by norm_num)
    rw [hWs]
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [hessOp_symm_of_contDiffAt hC2 v w, real_inner_comm]
  have hWmPD : ∀ k, IsPosDef (Wm k) := by
    intro k
    refine ⟨fun v w => ?_, fun v hv => lt_of_lt_of_le
      (mul_pos h1ρ (lt_of_lt_of_le (hposv k v hv) (hWspos k v))) (hcmpm k v).1⟩
    have hint : stq (x.2 k) 1 (D.nodalGrad x k) ∈ interior K0 := by
      rw [← u_toConic]; exact hx.1 k
    have hC2 := (hS.smoothed_local (hμk k).1 hint (central_slack_stationary hP hω hμ hx k)).1
    rw [hWm]
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [hessOp_symm_of_contDiffAt hC2 v w, real_inner_comm]
  have hWbPD : ∀ k, IsPosDef (Wb k) := by
    intro k
    refine ⟨fun v w => ?_, fun v hv => lt_of_lt_of_le (hposv k v hv) (hcmpb k v).2⟩
    rw [hWb]
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [(havg k).2.1 v w, real_inner_comm]
  -- the stability bounds
  have hinj : ∀ z, (∀ k, D.grad k z = 0) → z = 0 := by
    intro z hz
    have := hP.injective ((z, (0 : Fin D.n → ℝ)) : D.Var) (funext fun k => by
      show (D.toConic K0 F0 ϑ0).G k ((z, (0 : Fin D.n → ℝ)) : D.Var) = 0
      rw [toConic_G, hz k]
      simp [stq])
    exact congrArg Prod.fst this
  have hLs : D.GradStabBound (quadOf Ws) Λs := by
    rw [hΛs, ← hstar]; exact gradStabBound_gradStab hθ hWsPD
  have hρL : ρ * Λs ≤ 1 / 20 := by linarith
  have hBm := gradStab_continuation hθ hinj hWsPD hWmPD hρ0 (by linarith) hcmpm hLs hρL
  have hBb := gradStab_continuation hθ hinj hWsPD hWbPD hρ0 (by linarith)
    (fun k v => (hcmpb k v).1) hLs hρL
  -- `Λ_∞(u(μ)) ≤ 1 + (3/2) Λ*`
  have hstab : (D.toConic K0 F0 ϑ0).StabBound ((D.toConic K0 F0 ϑ0).u x) (1 + 3 / 2 * Λs) := by
    have hWmS : quadOf Wm = fun k v => μ * schur F0 ((D.toConic K0 F0 ϑ0).u x k) v := by
      funext k v
      rw [hquad, hWmq, hc]
      exact hess_smoothed_central hP hω hμ hx k v
    rw [hWmS] at hBm
    have h1 := (gradStabBound_smul (fun k v => schur F0 ((D.toConic K0 F0 ϑ0).u x k) v) hμ _).1 hBm
    exact (D.reduction hP (fun k => hx.1 k)).2 _ (by positivity) h1
  have hWmB : D.GradStabBound (fun k v => D.ω k / D.θ k *
      hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v) (3 / 2 * Λs) := by
    have e : quadOf Wm = fun k v => D.ω k / D.θ k *
        hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v := by
      funext k v; rw [hquad, hWmq, hc]
    rw [← e]; exact hBm
  have hWlow : ∀ k v, D.ω k / D.θ k * (19 / 20 * lam * ‖v‖ ^ 2) ≤
      D.ω k / D.θ k * hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v := by
    intro k v
    obtain ⟨g1, -⟩ := hcmp _ (hqR k) _ (hμk k).1 (hμk' k) v
    have hq := heig _ (hqR k) v
    have hpos : 0 ≤ lam * ‖v‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    have hL2 : L2 * (μ * D.θ k / D.ω k) ≤ 1 / 20 := by
      have e1 : max L2 0 * (μ * D.θ k / D.ω k) ≤ max L2 0 * μ / D.ωθ :=
        (mul_le_mul_of_nonneg_left (hμk k).2 (le_max_right _ _)).trans_eq (by ring)
      have e2 : 0 ≤ max L3 0 * η := mul_nonneg (le_max_right _ _) hη0
      have e3 : L2 * (μ * D.θ k / D.ω k) ≤ max L2 0 * (μ * D.θ k / D.ω k) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hμk k).1.le
      rw [hρdef] at hρ1
      linarith
    have h1 : 19 / 20 * lam * ‖v‖ ^ 2 ≤
        hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v := by
      nlinarith
    exact mul_le_mul_of_nonneg_left h1 (div_pos (hω k) (hθ k)).le
  refine ⟨fun k₀ => ?_, hstab, hWmB, hWlow⟩
  -- the motion of the nodal gradients
  obtain ⟨zt, hzt⟩ : ∃ zt, zt = x.1 - xs.1 := ⟨_, rfl⟩
  have hgz : ∀ k, D.grad k zt = D.nodalGrad x k - D.nodalGrad xs k := fun k => by
    rw [hzt, map_sub]; unfold nodalGrad; abel
  have hFTC : ∀ k, gradient (energy K0) (D.nodalGrad x k) -
      gradient (energy K0) (D.nodalGrad xs k) = avgHess (energy K0) (D.nodalGrad xs k)
        (D.nodalGrad x k - D.nodalGrad xs k) (D.nodalGrad x k - D.nodalGrad xs k) := fun k => by
    have := (havg k).1; rwa [add_sub_cancel] at this
  obtain ⟨e, he⟩ : ∃ e : Fin D.n → EuclideanSpace ℝ (Fin d), e = fun k =>
      gradient (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) -
        gradient (energy K0) (D.nodalGrad x k) := ⟨_, rfl⟩
  have hen : ∀ k, ‖e k‖ ≤ L1 * (μ * D.θ k / D.ω k) := fun k => by
    rw [he]; exact hgrad _ (hqR k) _ (hμk k).1 (hμk' k)
  have hEL : ∀ z', ∑ k, D.θ k * inner ℝ (Wb k (D.grad k zt) + c k • e k) (D.grad k z') = 0 := by
    intro z'
    have h1 := euler_lagrange_central hP hω hμ hx z'
    have h2 := euler_lagrange_solution hP hω hxs (fun k => hregδ _ (hRδ (hxR k))) z'
    have hterm : ∀ k, D.θ k * inner ℝ (Wb k (D.grad k zt) + c k • e k) (D.grad k z') =
        D.ω k * inner ℝ (gradient (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k))
          (D.grad k z') -
        D.ω k * inner ℝ (gradient (energy K0) (D.nodalGrad xs k)) (D.grad k z') := by
      intro k
      have e1 : Wb k (D.grad k zt) + c k • e k = c k • (gradient (smoothedEnergy K0 F0
          (μ * D.θ k / D.ω k)) (D.nodalGrad x k) - gradient (energy K0) (D.nodalGrad xs k)) := by
        simp only [hWb, ContinuousLinearMap.smul_apply, hgz, he]
        rw [← hFTC k, ← smul_add]
        congr 1
        abel
      rw [e1, real_inner_smul_left, inner_sub_left, ← mul_assoc, hcθ k]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib]
    linarith
  choose v hv using fun k => (hWbPD k).exists_inv (c k • e k)
  have hproj : D.IsGradProj (quadOf Wb) (fun k => -v k) zt := by
    have hiff := isGradProj_iff (D := D) hθ (fun k => wBil (Wb k))
      (fun k p q => by
        show inner ℝ (Wb k p) q = inner ℝ (Wb k q) p
        rw [(hWbPD k).1 p q, real_inner_comm])
      (fun k p => (hWbPD k).nonneg p) (fun k => -v k) zt
    refine hiff.2 fun z' => ?_
    have := hEL z'
    simp only [sub_neg_eq_add]
    show ∑ k, D.θ k * inner ℝ (Wb k (D.grad k zt + v k)) (D.grad k z') = 0
    simp only [map_add, hv]
    exact this
  have hbound := hBb _ zt hproj
  have hlam' : 0 < D.ωθ * lam := mul_pos hωθ hlam
  have hvb : ∀ k, Real.sqrt (quadOf Wb k (-v k)) ≤ L1 * μ / Real.sqrt (D.ωθ * lam) := by
    intro k
    have hq : quadOf Wb k (-v k) = inner ℝ (Wb k (v k)) (v k) := by
      show inner ℝ (Wb k (-v k)) (-v k) = _
      rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
    rw [hq]
    have hlow := (hcmpb k (v k)).2
    have hup : inner ℝ (Wb k (v k)) (v k) ≤ c k * ‖e k‖ * ‖v k‖ := by
      rw [hv k, real_inner_smul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hcpos k).le
    have hvn : lam * ‖v k‖ ≤ ‖e k‖ := by
      rcases eq_or_ne (v k) 0 with h0 | h0
      · rw [h0, norm_zero, mul_zero]; exact norm_nonneg _
      · have hpos := norm_pos_iff.2 h0
        have h1 : c k * (lam * ‖v k‖ ^ 2) ≤ c k * ‖e k‖ * ‖v k‖ := hlow.trans hup
        have h2 : (lam * ‖v k‖) * (c k * ‖v k‖) ≤ ‖e k‖ * (c k * ‖v k‖) := by nlinarith
        exact le_of_mul_le_mul_right h2 (mul_pos (hcpos k) hpos)
    have hcμ : c k * (μ * D.θ k / D.ω k) = μ := by
      rw [hc]; field_simp [(hθ k).ne', (hω k).ne']
    have hce : c k * ‖e k‖ ≤ L1 * μ :=
      calc c k * ‖e k‖ ≤ c k * (L1 * (μ * D.θ k / D.ω k)) :=
            mul_le_mul_of_nonneg_left (hen k) (hcpos k).le
        _ = L1 * μ := by rw [mul_left_comm, hcμ]
    have hce0 : 0 ≤ c k * ‖e k‖ := mul_nonneg (hcpos k).le (norm_nonneg _)
    have hkey : inner ℝ (Wb k (v k)) (v k) * (c k * lam) ≤ (L1 * μ) ^ 2 := by
      have h1 : inner ℝ (Wb k (v k)) (v k) * (c k * lam) ≤
          c k * ‖e k‖ * ‖v k‖ * (c k * lam) :=
        mul_le_mul_of_nonneg_right hup (mul_nonneg (hcpos k).le hlam.le)
      have h3 : (c k * ‖e k‖) * (c k * (lam * ‖v k‖)) ≤ (c k * ‖e k‖) * (c k * ‖e k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvn (hcpos k).le) hce0
      have h4 : (c k * ‖e k‖) * (c k * ‖e k‖) ≤ (L1 * μ) ^ 2 := by nlinarith
      nlinarith
    have hq2 : inner ℝ (Wb k (v k)) (v k) ≤ (L1 * μ) ^ 2 / (D.ωθ * lam) := by
      rw [le_div_iff₀ hlam']
      have hpos0 : 0 ≤ inner ℝ (Wb k (v k)) (v k) := (hWbPD k).nonneg _
      calc inner ℝ (Wb k (v k)) (v k) * (D.ωθ * lam)
          ≤ inner ℝ (Wb k (v k)) (v k) * (c k * lam) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcge k) hlam.le) hpos0
        _ ≤ (L1 * μ) ^ 2 := hkey
    calc Real.sqrt (inner ℝ (Wb k (v k)) (v k)) ≤ Real.sqrt ((L1 * μ) ^ 2 / (D.ωθ * lam)) :=
          Real.sqrt_le_sqrt hq2
      _ = L1 * μ / Real.sqrt (D.ωθ * lam) := by
          rw [Real.sqrt_div' _ hlam'.le, Real.sqrt_sq (mul_nonneg hL1 hμ.le)]
  have hsupv : (⨆ k, Real.sqrt (quadOf Wb k (-v k))) ≤ L1 * μ / Real.sqrt (D.ωθ * lam) :=
    ciSup_le hvb
  have hlhs : Real.sqrt (D.ωθ * lam) * ‖D.nodalGrad x k₀ - D.nodalGrad xs k₀‖ ≤
      ⨆ k, Real.sqrt (quadOf Wb k (D.grad k zt)) := by
    refine le_trans ?_ (le_ciSup (f := fun k => Real.sqrt (quadOf Wb k (D.grad k zt)))
      (Finite.bddAbove_range _) k₀)
    have h1 := (hcmpb k₀ (D.grad k₀ zt)).2
    rw [hgz] at h1 ⊢
    have h2 : D.ωθ * lam * ‖D.nodalGrad x k₀ - D.nodalGrad xs k₀‖ ^ 2 ≤
        quadOf Wb k₀ (D.nodalGrad x k₀ - D.nodalGrad xs k₀) := by
      refine le_trans ?_ h1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcge k₀) (mul_nonneg hlam.le (sq_nonneg _))
    calc Real.sqrt (D.ωθ * lam) * ‖D.nodalGrad x k₀ - D.nodalGrad xs k₀‖
        = Real.sqrt (D.ωθ * lam * ‖D.nodalGrad x k₀ - D.nodalGrad xs k₀‖ ^ 2) := by
          rw [Real.sqrt_mul hlam'.le, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ _ := Real.sqrt_le_sqrt h2
  have hs : 0 < Real.sqrt (D.ωθ * lam) := Real.sqrt_pos.2 hlam'
  have hs2 : Real.sqrt (D.ωθ * lam) * Real.sqrt (D.ωθ * lam) = D.ωθ * lam :=
    Real.mul_self_sqrt hlam'.le
  have hfin : Real.sqrt (D.ωθ * lam) * ‖D.nodalGrad x k₀ - D.nodalGrad xs k₀‖ ≤
      3 / 2 * Λs * (L1 * μ / Real.sqrt (D.ωθ * lam)) :=
    hlhs.trans (hbound.trans (mul_le_mul_of_nonneg_left hsupv (by positivity)))
  have hgoal : ‖D.nodalGrad x k₀ - D.nodalGrad xs k₀‖ ≤
      3 / 2 * Λs * (L1 * μ / Real.sqrt (D.ωθ * lam)) / Real.sqrt (D.ωθ * lam) := by
    rw [le_div_iff₀ hs, mul_comm]; exact hfin
  calc ‖D.nodalGrad x k₀ - D.nodalGrad xs k₀‖
      ≤ 3 / 2 * Λs * (L1 * μ / Real.sqrt (D.ωθ * lam)) / Real.sqrt (D.ωθ * lam) := hgoal
    _ = 3 / 2 * Λs * L1 * μ / (Real.sqrt (D.ωθ * lam) * Real.sqrt (D.ωθ * lam)) := by ring
    _ = 3 * Λs * L1 * μ / (2 * lam * D.ωθ) := by rw [hs2]; ring

end Discretization

/-- **The continuity argument**: a continuous `g` on `(0, μ₁]` that tends to `0` at `0⁺` and
satisfies `g ≤ 1 → g ≤ 1/2` stays below `1/2`. -/
lemma continuity_argument {g : ℝ → ℝ} {μ₁ : ℝ} (hcont : ContinuousOn g (Ioc 0 μ₁))
    (hlim : Tendsto g (𝓝[>] 0) (𝓝 0)) (hstep : ∀ μ ∈ Ioc 0 μ₁, g μ ≤ 1 → g μ ≤ 1 / 2) :
    ∀ μ ∈ Ioc 0 μ₁, g μ ≤ 1 / 2 := by
  intro μb hμb
  by_contra hgt
  replace hgt := not_le.1 hgt
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), g μ < 1 / 2 ∧ μ < μb :=
    (hlim.eventually (gt_mem_nhds (by norm_num))).and
      ((eventually_lt_nhds hμb.1).filter_mono nhdsWithin_le_nhds)
  obtain ⟨μa, ⟨hga, hμab⟩, hμa0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hμa0' : 0 < μa := hμa0
  have hsub : Icc μa μb ⊆ Ioc 0 μ₁ := fun μ hμ => ⟨lt_of_lt_of_le hμa0' hμ.1, hμ.2.trans hμb.2⟩
  obtain ⟨μc, hμc, hgc⟩ := intermediate_value_Icc hμab.le (hcont.mono hsub)
    (show min (g μb) 1 ∈ Icc (g μa) (g μb) from
      ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩)
  have h1 : g μc ≤ 1 := by rw [hgc]; exact min_le_right _ _
  have h2 := hstep μc (hsub hμc) h1
  rw [hgc] at h2
  have : 1 / 2 < min (g μb) 1 := lt_min hgt (by norm_num)
  linarith

/-- The constant `c₀` of Theorem `t:endpath`. -/
def endC0 (δ μbar L1 L2 lam L3 : ℝ) : ℝ :=
  if 0 < δ ∧ 0 < μbar ∧ 0 < lam then
    min (2 * μbar) (min (2 * lam * δ / (3 * (max L1 0 + 1)))
      (1 / (40 * (max L2 0 + 3 * max L3 0 * (max L1 0 + 1) / lam + 1))))
  else 1

lemma endC0_pos (δ μbar L1 L2 lam L3 : ℝ) : 0 < endC0 δ μbar L1 L2 lam L3 := by
  unfold endC0
  split_ifs with h
  · obtain ⟨hδ, hμ, hl⟩ := h
    refine lt_min (by positivity) (lt_min (by positivity) ?_)
    have : 0 ≤ max L2 0 + 3 * max L3 0 * (max L1 0 + 1) / lam := by positivity
    positivity
  · exact one_pos

/-- The properties of `c₀`: for `μ ≤ μ₁ = c₀ ω_θ / (Λ*(1 + Λ*))`, `μ ≤ μ̄ ω_θ`, the bound
`3Λ*L₁μ/(2λ₋ω_θ)` is at most `δ/2`, and `Λ*ρ ≤ 1/40`. -/
lemma endC0_props {δ μbar L1 L2 lam L3 : ℝ} (hδ : 0 < δ) (hμbar : 0 < μbar) (hlam : 0 < lam)
    {Λs ωθ μ : ℝ} (hΛ : 1 ≤ Λs) (hωθ : 0 < ωθ) (hμ : 0 < μ)
    (hμ₁ : μ ≤ endC0 δ μbar L1 L2 lam L3 * ωθ / (Λs * (1 + Λs))) :
    μ ≤ μbar * ωθ ∧ 3 * Λs * max L1 0 * μ / (2 * lam * ωθ) ≤ δ / 2 ∧
      Λs * (max L2 0 * μ / ωθ + max L3 0 * (3 * Λs * max L1 0 * μ / (2 * lam * ωθ))) ≤
        1 / 40 := by
  unfold endC0 at hμ₁
  rw [if_pos ⟨hδ, hμbar, hlam⟩] at hμ₁
  obtain ⟨c, hc⟩ : ∃ c, c = min (2 * μbar) (min (2 * lam * δ / (3 * (max L1 0 + 1)))
      (1 / (40 * (max L2 0 + 3 * max L3 0 * (max L1 0 + 1) / lam + 1)))) := ⟨_, rfl⟩
  rw [← hc] at hμ₁
  have hL1 := le_max_right L1 0
  have hL2 := le_max_right L2 0
  have hL3 := le_max_right L3 0
  obtain ⟨M, hM⟩ : ∃ M, M = max L2 0 + 3 * max L3 0 * (max L1 0 + 1) / lam + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; have : 0 ≤ 3 * max L3 0 * (max L1 0 + 1) / lam := by positivity
                         linarith
  have hc1 : c ≤ 2 * μbar := by rw [hc]; exact min_le_left _ _
  have hc2 : c ≤ 2 * lam * δ / (3 * (max L1 0 + 1)) := by
    rw [hc]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ 1 / (40 * M) := by
    rw [hc, hM]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : 0 < c := by
    rw [hc]
    refine lt_min (by positivity) (lt_min (by positivity) ?_)
    rw [← hM]; positivity
  -- `t = μ / ω_θ ≤ c / (Λ*(1 + Λ*))`
  obtain ⟨t, ht⟩ : ∃ t, t = μ / ωθ := ⟨_, rfl⟩
  have hA : 0 < Λs * (1 + Λs) := by positivity
  have htc : t * (Λs * (1 + Λs)) ≤ c := by
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ hωθ]
    rw [le_div_iff₀ hA] at hμ₁
    linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have hμt : μ = t * ωθ := by rw [ht]; field_simp
  have hA2 : 2 ≤ Λs * (1 + Λs) := by nlinarith
  have ht2 : t * 2 ≤ c := le_trans (mul_le_mul_of_nonneg_left hA2 ht0.le) htc
  refine ⟨?_, ?_, ?_⟩
  · -- `μ ≤ μ̄ ω_θ`
    rw [hμt]
    have : t ≤ μbar := by linarith
    exact mul_le_mul_of_nonneg_right this hωθ.le
  · -- `3Λ*L₁μ/(2λω_θ) ≤ δ/2`
    have e : 3 * Λs * max L1 0 * μ / (2 * lam * ωθ) = 3 * max L1 0 * (Λs * t) / (2 * lam) := by
      rw [hμt]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : Λs * t * 2 ≤ c := by
      have := mul_le_mul_of_nonneg_left (by nlinarith : 2 * Λs ≤ Λs * (1 + Λs)) ht0.le
      nlinarith
    have h2 : c * (3 * (max L1 0 + 1)) ≤ 2 * lam * δ := by
      rw [le_div_iff₀ (by positivity)] at hc2; linarith
    nlinarith
  · -- `Λ*ρ ≤ 1/40`
    have e : Λs * (max L2 0 * μ / ωθ + max L3 0 * (3 * Λs * max L1 0 * μ / (2 * lam * ωθ))) =
        Λs * t * max L2 0 + Λs * t * Λs * (3 * max L3 0 * max L1 0 / (2 * lam)) := by
      rw [hμt]; field_simp
    rw [e]
    have hΛt : Λs * t * (1 + Λs) ≤ c := by nlinarith
    have hq : 0 ≤ 3 * max L3 0 * max L1 0 / (2 * lam) := by positivity
    have hq' : 3 * max L3 0 * max L1 0 / (2 * lam) ≤ 3 * max L3 0 * (max L1 0 + 1) / lam := by
      rw [div_le_div_iff₀ (by positivity) hlam]
      nlinarith [mul_nonneg hL3 hL1]
    have hcM : c * M ≤ 1 / 40 := by
      rw [le_div_iff₀ (by positivity)] at hc3; linarith
    have hΛt0 : 0 ≤ Λs * t := by positivity
    have i1 : Λs * t * max L2 0 ≤ Λs * t * (1 + Λs) * max L2 0 := by
      have := mul_nonneg (mul_nonneg hΛt0 hL2) (by linarith : (0 : ℝ) ≤ Λs)
      nlinarith
    have j1 : Λs * t * Λs * (3 * max L3 0 * max L1 0 / (2 * lam)) ≤
        Λs * t * (1 + Λs) * (3 * max L3 0 * max L1 0 / (2 * lam)) := by
      have := mul_le_mul_of_nonneg_left (by linarith : Λs ≤ 1 + Λs) (mul_nonneg hΛt0 hq)
      nlinarith
    have j2 : Λs * t * (1 + Λs) * (3 * max L3 0 * max L1 0 / (2 * lam)) ≤
        Λs * t * (1 + Λs) * (3 * max L3 0 * (max L1 0 + 1) / lam) :=
      mul_le_mul_of_nonneg_left hq' (by positivity)
    calc Λs * t * max L2 0 + Λs * t * Λs * (3 * max L3 0 * max L1 0 / (2 * lam))
        ≤ Λs * t * (1 + Λs) * max L2 0 + Λs * t * (1 + Λs) *
            (3 * max L3 0 * (max L1 0 + 1) / lam) := by linarith
      _ = Λs * t * (1 + Λs) * (max L2 0 + 3 * max L3 0 * (max L1 0 + 1) / lam) := by ring
      _ ≤ c * M := by
          rw [hM]
          have : 0 ≤ max L2 0 + 3 * max L3 0 * (max L1 0 + 1) / lam := by positivity
          nlinarith
      _ ≤ 1 / 40 := hcM

namespace Discretization

variable {D : Discretization d}

/-- The limit weights `W*` are the quadratic forms of positive definite operators. -/
lemma wStar_quadOf {R : Set (EuclideanSpace ℝ (Fin d))} {δ μbar L1 L2 lam L3 : ℝ}
    (hEC : EndConstants K0 F0 R δ μbar L1 L2 lam L3)
    (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k)
    {xs : D.Var} (hxR : ∀ k, D.nodalGrad xs k ∈ R) :
    ∃ Ws : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ k, IsPosDef (Ws k)) ∧ quadOf Ws = D.wStar K0 xs := by
  obtain ⟨⟨hδ, hμbar, hlam⟩, hregδ, -, -, -, heig, -⟩ := hEC
  have hE := (D.slackHyp hP hω).energyHyp
  have hRδ : R ⊆ cthickening δ R := self_subset_cthickening R
  refine ⟨fun k => (D.ω k / D.θ k) • hessOp (energy K0) (D.nodalGrad xs k), fun k => ?_, ?_⟩
  · have hc : 0 < D.ω k / D.θ k := div_pos (hω k) (hP.θ_pos k)
    have hC2 : ContDiffAt ℝ 2 (energy K0) (D.nodalGrad xs k) :=
      (hE.contDiffAt_energy (hregδ _ (hRδ (hxR k)))).of_le (by norm_num)
    refine ⟨fun v w => ?_, fun v hv => ?_⟩
    · simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
      rw [hessOp_symm_of_contDiffAt hC2 v w, real_inner_comm]
    · simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left]
      have h1 := heig _ (hRδ (hxR k)) v
      have h2 : 0 < lam * ‖v‖ ^ 2 := mul_pos hlam (pow_pos (norm_pos_iff.2 hv) 2)
      exact mul_pos hc (lt_of_lt_of_le h2 h1)
  · funext k v
    simp [quadOf, wStar, hess, real_inner_smul_left]

/-- **Theorem `t:endpath`, with the regime of the core estimate**: for `μ ≤ μ₁` the hypotheses of
`core_estimate` hold, with `η` the largest motion of the nodal gradients. -/
theorem end_of_path_regime (δ μbar L1 L2 lam L3 : ℝ) :
    ∃ c₀ > 0, c₀ = endC0 δ μbar L1 L2 lam L3 ∧ ∀ (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
      (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (ϑ0 : ℝ) (R : Set (EuclideanSpace ℝ (Fin d))),
      IsCompact R → EndConstants K0 F0 R δ μbar L1 L2 lam L3 →
      ∀ D : Discretization d, (D.toConic K0 F0 ϑ0).Standing → (∀ k, 0 < D.ω k) →
      ∀ xs, (D.toConic K0 F0 ϑ0).IsSolution xs → (∀ k, D.nodalGrad xs k ∈ R) →
      ∀ xc : ℝ → D.Var, (∀ μ, 0 < μ → (D.toConic K0 F0 ϑ0).IsCentral μ (xc μ)) →
      let Λs := D.gradStab (D.wStar K0 xs)
      let μ₁ := c₀ * D.ωθ / (Λs * (1 + Λs))
      (∀ μ, 0 < μ → μ ≤ μ₁ →
        (⨆ k, ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖) ≤ 3 * Λs * L1 * μ / (2 * lam * D.ωθ) ∧
        (D.toConic K0 F0 ϑ0).StabBound ((D.toConic K0 F0 ϑ0).u (xc μ)) (1 + 3 / 2 * Λs) ∧
        1 ≤ Λs ∧ μ ≤ μbar * D.ωθ ∧ (⨆ k, ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖) ≤ δ ∧
        Λs * (max L2 0 * μ / D.ωθ +
          max L3 0 * (⨆ k, ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖)) ≤ 1 / 20) ∧
      ∀ μ₀, 0 < μ₀ → μ₀ ≤ μ₁ →
        max 1 Λs ≤ (⨆ μ : Set.Ioc 0 μ₀, (D.toConic K0 F0 ϑ0).stab ((D.toConic K0 F0 ϑ0).u (xc μ))) ∧
        (⨆ μ : Set.Ioc 0 μ₀, (D.toConic K0 F0 ϑ0).stab ((D.toConic K0 F0 ϑ0).u (xc μ))) ≤
          1 + 3 / 2 * Λs := by
  refine ⟨endC0 δ μbar L1 L2 lam L3, endC0_pos _ _ _ _ _ _, rfl, ?_⟩
  intro K0 F0 ϑ0 R hR hEC D hP hω xs hxs hxR xc hxc
  dsimp only
  obtain ⟨Λs, hΛs⟩ : ∃ Λs, Λs = D.gradStab (D.wStar K0 xs) := ⟨_, rfl⟩
  rw [← hΛs]
  have hEC' := hEC
  obtain ⟨⟨hδ, hμbar, hlam⟩, hregδ, -, -, -, -, -⟩ := hEC'
  have hθ := hP.θ_pos
  have hωθ := ωθ_pos hP.pos hθ hω
  haveI : Nonempty (Fin D.n) := ⟨⟨0, hP.pos⟩⟩
  have hRδ : R ⊆ cthickening δ R := self_subset_cthickening R
  obtain ⟨Ws, hWsPD, hWs⟩ := wStar_quadOf hEC hP hω hxR
  rcases gradStab_eq_zero_or_one_le hθ hWsPD with h0 | hΛ
  · -- `Λ* = 0`: the threshold is `0`
    rw [hWs, ← hΛs] at h0
    subst h0
    simp only [zero_mul, div_zero]
    exact ⟨fun μ hμ hμ1 => absurd hμ1 (not_le.2 hμ), fun μ₀ hμ₀ hμ₀1 => absurd hμ₀1 (not_le.2 hμ₀)⟩
  rw [hWs, ← hΛs] at hΛ
  -- the limit of Lemma `l:limitreg`
  have hreg : ∀ k, IsRegularGradient K0 F0 (D.nodalGrad xs k) := fun k => hregδ _ (hRδ (hxR k))
  obtain ⟨Dn, hDxs, -, -, -, hnd, hstarDn, hlimΛ, hb1, -⟩ :=
    limit_regular_main hP hω hxs hreg xc hxc
  rw [← hΛs] at hstarDn
  have hxlim : Tendsto xc (𝓝[>] 0) (𝓝 xs) := by
    have := (ConicProgram.solution_and_path _ hP Dn hnd xc hxc).2.2.1
    rwa [hDxs] at this
  -- the quantities of the continuity argument
  obtain ⟨η, hη⟩ : ∃ η : ℝ → ℝ, η = fun μ => ⨆ k, ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖ :=
    ⟨_, rfl⟩
  have hηle : ∀ μ k, ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖ ≤ η μ := fun μ k => by
    rw [hη]
    exact le_ciSup (f := fun k => ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖)
      (Finite.bddAbove_range _) k
  have hηsup : ∀ μ, η μ = Finset.univ.sup' Finset.univ_nonempty
      (fun k => ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖) := fun μ => by
    rw [hη, Finset.sup'_univ_eq_ciSup]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun μ => max (η μ / δ)
      (20 * Λs * (max L2 0 * μ / D.ωθ + max L3 0 * η μ)) := ⟨_, rfl⟩
  have hgcont : ∀ μ, 0 < μ → ContinuousAt g μ := by
    intro μ hμ
    have hxcc : ContinuousAt xc μ := (ConicProgram.central_contDiffAt hP xc hxc hμ).continuousAt
    have hηc : ContinuousAt η μ := by
      have : η = fun μ => Finset.univ.sup' Finset.univ_nonempty
          (fun k => ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖) := funext hηsup
      rw [this]
      refine ContinuousAt.finset_sup'_apply Finset.univ_nonempty fun k _ => ?_
      have h1 : ContinuousAt (fun μ => D.nodalGrad (xc μ) k) μ := by
        unfold nodalGrad
        exact continuousAt_const.add ((D.grad k).continuous.continuousAt.comp
          (continuous_fst.continuousAt.comp hxcc))
      exact (h1.sub continuousAt_const).norm
    rw [hg]
    exact (hηc.div_const δ).max (continuousAt_const.mul ((continuousAt_const.mul
      continuousAt_id).div_const _ |>.add (continuousAt_const.mul hηc)))
  have hglim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hηlim : Tendsto η (𝓝[>] 0) (𝓝 0) := by
      have : η = fun μ => Finset.univ.sup' Finset.univ_nonempty
          (fun k => ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖) := funext hηsup
      rw [this]
      have h0 : (0 : ℝ) = Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin D.n => (0 : ℝ)) := by
        simp
      rw [h0]
      refine Filter.Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty fun k _ => ?_
      have h1 : Tendsto (fun μ => D.nodalGrad (xc μ) k) (𝓝[>] 0) (𝓝 (D.nodalGrad xs k)) := by
        unfold nodalGrad
        exact tendsto_const_nhds.add ((D.grad k).continuous.tendsto _ |>.comp
          ((continuous_fst.tendsto xs).comp hxlim))
      have := (h1.sub (tendsto_const_nhds (x := D.nodalGrad xs k))).norm
      simpa using this
    have hμlim : Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h1 : Tendsto (fun μ => η μ / δ) (𝓝[>] 0) (𝓝 (0 / δ)) := hηlim.div_const δ
    have h2 : Tendsto (fun μ => 20 * Λs * (max L2 0 * μ / D.ωθ + max L3 0 * η μ)) (𝓝[>] 0)
        (𝓝 (20 * Λs * (max L2 0 * 0 / D.ωθ + max L3 0 * 0))) :=
      tendsto_const_nhds.mul (((tendsto_const_nhds.mul hμlim).div_const D.ωθ).add
        (tendsto_const_nhds.mul hηlim))
    rw [hg]
    simpa using h1.max h2
  -- the step
  have hstep : ∀ μ ∈ Ioc 0 (endC0 δ μbar L1 L2 lam L3 * D.ωθ / (Λs * (1 + Λs))),
      g μ ≤ 1 → g μ ≤ 1 / 2 ∧
        (∀ k, ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖ ≤ 3 * Λs * L1 * μ / (2 * lam * D.ωθ)) ∧
        (D.toConic K0 F0 ϑ0).StabBound ((D.toConic K0 F0 ϑ0).u (xc μ)) (1 + 3 / 2 * Λs) ∧
        μ ≤ μbar * D.ωθ ∧ η μ ≤ δ ∧
        Λs * (max L2 0 * μ / D.ωθ + max L3 0 * η μ) ≤ 1 / 20 := by
    intro μ hμ hg1
    obtain ⟨hμω, hηδ2, hρ40⟩ := endC0_props hδ hμbar hlam hΛ hωθ hμ.1 hμ.2
    rw [hg] at hg1
    have hg1a : η μ / δ ≤ 1 := le_trans (le_max_left _ _) hg1
    have hg1b : 20 * Λs * (max L2 0 * μ / D.ωθ + max L3 0 * η μ) ≤ 1 :=
      le_trans (le_max_right _ _) hg1
    have hηδ : η μ ≤ δ := by rwa [div_le_one hδ] at hg1a
    have hρ : Λs * (max L2 0 * μ / D.ωθ + max L3 0 * η μ) ≤ 1 / 20 := by linarith
    obtain ⟨hmot, hstab, -, -⟩ := core_estimate hEC hP hω hxs hxR hμ.1 (hxc μ hμ.1) (hηle μ) hηδ
      hμω (by rw [← hΛs]; exact hΛ) (by rw [← hΛs]; exact hρ)
    rw [← hΛs] at hmot hstab
    refine ⟨?_, hmot, hstab, hμω, hηδ, hρ⟩
    have hηb : η μ ≤ 3 * Λs * max L1 0 * μ / (2 * lam * D.ωθ) := by
      rw [hη]
      refine ciSup_le fun k => (hmot k).trans ?_
      have hL : 3 * Λs * L1 * μ ≤ 3 * Λs * max L1 0 * μ := by
        have h1 := le_max_left L1 0
        have h2 : 0 ≤ 3 * Λs * μ := by have := hμ.1; positivity
        nlinarith
      exact div_le_div_of_nonneg_right hL (by positivity)
    have hηb' : η μ / δ ≤ 1 / 2 := by
      rw [div_le_iff₀ hδ]; linarith
    have hρb : 20 * Λs * (max L2 0 * μ / D.ωθ + max L3 0 * η μ) ≤ 1 / 2 := by
      have : max L3 0 * η μ ≤ max L3 0 * (3 * Λs * max L1 0 * μ / (2 * lam * D.ωθ)) :=
        mul_le_mul_of_nonneg_left hηb (le_max_right _ _)
      have h40 : Λs * (max L2 0 * μ / D.ωθ + max L3 0 * η μ) ≤ 1 / 40 := by
        have := mul_le_mul_of_nonneg_left (add_le_add_left this (max L2 0 * μ / D.ωθ))
          (by linarith : (0 : ℝ) ≤ Λs)
        linarith
      linarith
    rw [hg]
    exact max_le hηb' hρb
  have hall : ∀ μ ∈ Ioc 0 (endC0 δ μbar L1 L2 lam L3 * D.ωθ / (Λs * (1 + Λs))), g μ ≤ 1 / 2 :=
    continuity_argument (fun μ hμ => (hgcont μ hμ.1).continuousWithinAt) hglim
      (fun μ hμ hg1 => (hstep μ hμ hg1).1)
  have hmain : ∀ μ, 0 < μ → μ ≤ endC0 δ μbar L1 L2 lam L3 * D.ωθ / (Λs * (1 + Λs)) →
      (∀ k, ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖ ≤ 3 * Λs * L1 * μ / (2 * lam * D.ωθ)) ∧
      (D.toConic K0 F0 ϑ0).StabBound ((D.toConic K0 F0 ϑ0).u (xc μ)) (1 + 3 / 2 * Λs) ∧
      μ ≤ μbar * D.ωθ ∧ η μ ≤ δ ∧
      Λs * (max L2 0 * μ / D.ωθ + max L3 0 * η μ) ≤ 1 / 20 :=
    fun μ hμ hμ1 => (hstep μ ⟨hμ, hμ1⟩ ((hall μ ⟨hμ, hμ1⟩).trans (by norm_num))).2
  refine ⟨fun μ hμ hμ1 => ?_, fun μ₀ hμ₀ hμ₀1 => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hmain μ hμ hμ1
    simp only [hη] at h4 h5
    exact ⟨ciSup_le h1, h2, hΛ, h3, h4, h5⟩
  -- the supremum of `Λ_∞` over `(0, μ₀]`
  have hbd : ∀ μ : Ioc (0 : ℝ) μ₀, (D.toConic K0 F0 ϑ0).stab ((D.toConic K0 F0 ϑ0).u (xc μ)) ≤
      1 + 3 / 2 * Λs := fun μ =>
    ConicProgram.stabW_le (by positivity) (hmain μ μ.2.1 (μ.2.2.trans hμ₀1)).2.1
  haveI : Nonempty (Ioc (0 : ℝ) μ₀) := ⟨⟨μ₀, hμ₀, le_rfl⟩⟩
  refine ⟨?_, ciSup_le hbd⟩
  rw [hstarDn] at hb1
  refine hb1.trans (le_of_tendsto hlimΛ ?_)
  filter_upwards [Ioo_mem_nhdsGT hμ₀] with μ hμ
  exact le_ciSup (f := fun μ : Ioc (0 : ℝ) μ₀ =>
    (D.toConic K0 F0 ϑ0).stab ((D.toConic K0 F0 ϑ0).u (xc μ))) ⟨1 + 3 / 2 * Λs,
      by rintro _ ⟨μ', rfl⟩; exact hbd μ'⟩ ⟨μ, hμ.1, hμ.2.le⟩

/-- **Theorem `t:endpath`: the end of the path.** -/
theorem end_of_path_main (δ μbar L1 L2 lam L3 : ℝ) :
    ∃ c₀ > 0, ∀ (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
      (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (ϑ0 : ℝ) (R : Set (EuclideanSpace ℝ (Fin d))),
      IsCompact R → EndConstants K0 F0 R δ μbar L1 L2 lam L3 →
      ∀ D : Discretization d, (D.toConic K0 F0 ϑ0).Standing → (∀ k, 0 < D.ω k) →
      ∀ xs, (D.toConic K0 F0 ϑ0).IsSolution xs → (∀ k, D.nodalGrad xs k ∈ R) →
      ∀ xc : ℝ → D.Var, (∀ μ, 0 < μ → (D.toConic K0 F0 ϑ0).IsCentral μ (xc μ)) →
      let Λs := D.gradStab (D.wStar K0 xs)
      let μ₁ := c₀ * D.ωθ / (Λs * (1 + Λs))
      (∀ μ, 0 < μ → μ ≤ μ₁ →
        (⨆ k, ‖D.nodalGrad (xc μ) k - D.nodalGrad xs k‖) ≤ 3 * Λs * L1 * μ / (2 * lam * D.ωθ) ∧
        (D.toConic K0 F0 ϑ0).StabBound ((D.toConic K0 F0 ϑ0).u (xc μ)) (1 + 3 / 2 * Λs)) ∧
      ∀ μ₀, 0 < μ₀ → μ₀ ≤ μ₁ →
        max 1 Λs ≤ (⨆ μ : Set.Ioc 0 μ₀, (D.toConic K0 F0 ϑ0).stab ((D.toConic K0 F0 ϑ0).u (xc μ))) ∧
        (⨆ μ : Set.Ioc 0 μ₀, (D.toConic K0 F0 ϑ0).stab ((D.toConic K0 F0 ϑ0).u (xc μ))) ≤
          1 + 3 / 2 * Λs := by
  obtain ⟨c₀, hc₀, -, h⟩ := end_of_path_regime (d := d) δ μbar L1 L2 lam L3
  refine ⟨c₀, hc₀, fun K0 F0 ϑ0 R hR hEC D hP hω xs hxs hxR xc hxc => ?_⟩
  obtain ⟨h1, h2⟩ := h K0 F0 ϑ0 R hR hEC D hP hω xs hxs hxR xc hxc
  exact ⟨fun μ hμ hμ1 => ⟨(h1 μ hμ hμ1).1, (h1 μ hμ hμ1).2.1⟩, h2⟩

end Discretization

end IPM
