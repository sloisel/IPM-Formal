module

public import Formal.SolutionPath

/-!
# Existence of a dual solution

Under the standing hypotheses, if (P) has a solution then so does (D): the duals `λ(μ)` of the
central path are bounded as `μ → 0`, since `⟨λ_k, u_k(x₀)⟩ ≥ γ_k ‖λ_k‖` at a strictly feasible
`x₀`, and a cluster point is dual feasible with the optimal value.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Filter Topology

namespace IPM

/-- **Interior points are coercive on the dual cone:** `⟨λ, u⟩ ≥ γ ‖λ‖` on `K*`. -/
lemma primal_interior_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {u : E} (hu : u ∈ interior K) :
    ∃ γ > 0, ∀ l ∈ dualCone K, γ * ‖l‖ ≤ inner ℝ l u := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hu)
  refine ⟨r / 2, half_pos hr, fun l hl => ?_⟩
  rcases eq_or_ne l 0 with rfl | hl0
  · simp
  have hn : 0 < ‖l‖ := norm_pos_iff.2 hl0
  have hw : u - (r / 2 * ‖l‖⁻¹) • l ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc, inv_mul_cancel₀ hn.ne',
      mul_one]
    linarith)
  have := hl _ hw
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at this
  have e : r / 2 * ‖l‖⁻¹ * ‖l‖ ^ 2 = r / 2 * ‖l‖ := by field_simp
  linarith

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {P : ConicProgram X}

/-- **If (P) has a solution, (D) has a solution.** -/
theorem exists_dualSolution (hP : P.Standing) {xs : X} (hxs : P.IsSolution xs) :
    ∃ l, P.IsDualSolution l := by
  obtain ⟨x₀, hx₀⟩ := hP.primal
  have hγ : ∀ k, ∃ γ > 0, ∀ l ∈ dualCone (P.K k), γ * ‖l‖ ≤ inner ℝ l (P.u x₀ k) :=
    fun k => primal_interior_coercive (hx₀ k)
  choose γ hγpos hγ using hγ
  have hcen : ∀ n : ℕ, ∃ x, P.IsCentral (1 / ((n : ℝ) + 1)) x :=
    fun n => exists_central hP (by positivity)
  choose xn hxn using hcen
  obtain ⟨ln, hln⟩ : ∃ ln : ℕ → P.Y, ln = fun n : ℕ => P.centralDual (1 / ((n : ℝ) + 1)) (xn n) :=
    ⟨_, rfl⟩
  have hdf : ∀ n, P.DualFeasible (ln n) ∧
      P.c (xn n) + P.dualVal (ln n) = P.ϑbar * (1 / ((n : ℝ) + 1)) := fun n => by
    rw [hln]; exact (hxn n).value hP (by positivity)
  have hϑ := hP.ϑbar_pos
  -- the duals are bounded
  obtain ⟨C, hC⟩ : ∃ C, C = P.c x₀ + P.ϑbar - P.c xs := ⟨_, rfl⟩
  have hbd : ∀ n k, ‖ln n k‖ ≤ |C| / γ k := by
    intro n k
    obtain ⟨⟨hdual, hcone⟩, hval⟩ := hdf n
    have hgap := gap_eq_of_dualEq hdual x₀
    have hterm : inner ℝ (ln n k) (P.u x₀ k) ≤ P.gap x₀ (ln n) := by
      unfold gap
      exact Finset.single_le_sum (f := fun j => inner ℝ (ln n j) (P.u x₀ j))
        (fun j _ => hcone j _ (interior_subset (hx₀ j))) (Finset.mem_univ k)
    have hcx : P.c xs ≤ P.c (xn n) := hxs.2 _ (hxn n).1.feasible
    have hμ : P.ϑbar * (1 / ((n : ℝ) + 1)) ≤ P.ϑbar := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      nlinarith
    have h1 := hγ k _ (hcone k)
    rw [le_div_iff₀ (hγpos k)]
    have : γ k * ‖ln n k‖ ≤ C := by linarith
    linarith [le_abs_self C, mul_comm (γ k) ‖ln n k‖]
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ k, |C| / γ k := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]; exact Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg C) (hγpos k).le
  have hball : ∀ n, ln n ∈ Metric.closedBall (0 : P.Y) M := by
    intro n
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM0]
    intro k
    refine (hbd n k).trans ?_
    rw [hM]
    exact Finset.single_le_sum (f := fun j => |C| / γ j)
      (fun j _ => div_nonneg (abs_nonneg C) (hγpos j).le) (Finset.mem_univ k)
  obtain ⟨l, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : P.Y) M).tendsto_subseq hball
  have hl : P.DualFeasible l :=
    isClosed_dualFeasible.mem_of_tendsto hlim (Eventually.of_forall fun n => (hdf (φ n)).1)
  refine ⟨l, hl, fun l' hl' => ?_⟩
  have h1 : -P.dualVal l' ≤ P.c xs := by
    have := weak_duality hl'.1 hl'.2 hxs.1; linarith
  have h2 : P.c xs ≤ -P.dualVal l := by
    have hlim' : Tendsto (fun n => -P.dualVal (ln (φ n))) atTop (𝓝 (-P.dualVal l)) := by
      have := ((P.dualValCLM.continuous.tendsto l).comp hlim).neg
      simpa [Function.comp_def, dualValCLM_apply] using this
    have hlow : ∀ n, P.c xs - P.ϑbar * (1 / ((φ n : ℝ) + 1)) ≤ -P.dualVal (ln (φ n)) := by
      intro n
      have := (hdf (φ n)).2
      have hcx : P.c xs ≤ P.c (xn (φ n)) := hxs.2 _ (hxn (φ n)).1.feasible
      linarith
    have hlim2 : Tendsto (fun n => P.c xs - P.ϑbar * (1 / ((φ n : ℝ) + 1))) atTop
        (𝓝 (P.c xs)) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      have := (h0.const_mul P.ϑbar).const_sub (P.c xs)
      simpa [Function.comp_def] using this
    exact le_of_tendsto_of_tendsto' hlim2 hlim' hlow
  linarith

end ConicProgram

end IPM
