module

public import Formal.Defs.Algorithms

/-!
# The classical bounds (Section 3)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Theorem 3.1: the classical bound.**  With `β = 1/25` and `α = 1/(25 √ϑ̂)`, Algorithm 1 run
with `A = {α}` from a pair in `N_2(β; μ₀)` never fails; its iterates satisfy `μ_j = (1 - α)^j μ₀`
and `(x_j, λ_j) ∈ N_2(β; μ_j)`, and `cᵀx_j - c_opt ≤ cᵀx_j + ⟨a, λ_j⟩ = ⟨λ_j, u_j⟩ ≤
(1 + β) ϑ̄ μ₀ (1 - α)^j`; in particular it stops after at most
`25 √ϑ̂ log((1 + β) ϑ̄ μ₀ / ε) + 1` iterations.  (For `ε ≥ (1 + β) ϑ̄ μ₀` the algorithm stops at
once; the hypothesis `ε ≤ (1 + β) ϑ̄ μ₀` keeps the logarithm nonnegative.) -/
theorem classical_bound (P : ConicProgram X) (hP : P.Standing) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hε : 0 < ε) (hεμ : ε ≤ (1 + 1 / 25) * P.ϑbar * μ₀) {s₀ : P.State} (hs₀μ : s₀.μ = μ₀)
    (hs₀ : P.InNbhd2 (1 / 25) μ₀ s₀.x s₀.l) :
    ∀ j s, P.Reach (1 / 25) ε {1 / (25 * Real.sqrt P.ϑhat)} s₀ j s →
      (ε < P.gap s.x s.l → ∃ s', P.Step (1 / 25) {1 / (25 * Real.sqrt P.ϑhat)} s s') ∧
      s.μ = (1 - 1 / (25 * Real.sqrt P.ϑhat)) ^ j * μ₀ ∧ P.InNbhd2 (1 / 25) s.μ s.x s.l ∧
      (∀ x', P.Feasible x' → P.c s.x - P.c x' ≤ P.c s.x + P.dualVal s.l) ∧
      P.c s.x + P.dualVal s.l = P.gap s.x s.l ∧
      P.gap s.x s.l ≤ (1 + 1 / 25) * P.ϑbar * μ₀ * (1 - 1 / (25 * Real.sqrt P.ϑhat)) ^ j ∧
      (j : ℝ) ≤ 25 * Real.sqrt P.ϑhat * Real.log ((1 + 1 / 25) * P.ϑbar * μ₀ / ε) + 1 := by
  sorry

/-- **Proposition 3.2: the starting pair.**  Let `x₀` be strictly feasible, `μ₀ > 0`, `d` the
Newton step for `φ(·; μ₀)` at `x₀`, `δ` its Newton decrement, which is
`θ_min^{1/2} ‖∇φ(x₀; μ₀)‖_{M(u₀)⁻¹}`, and `λ₀ = -μ₀ Θ (∇F(u₀) + H(u₀) G d)`, which is
`-μ₀ Θ ∇F(u₀) + μ₀ θ_min Θ H(u₀) G M(u₀)⁻¹ ∇φ(x₀; μ₀)`.  Then `Gᵀλ₀ = c` and
`Π_2(x₀, λ₀; μ₀) = δ`; if `δ < 1`, the pair is strictly feasible and lies in `N_2(δ; μ₀)`; and if
`δ < 1/2`, `‖u₀ - u(μ₀)‖_{u(μ₀),2} ≤ δ / (1 - 2δ)` (14). -/
theorem starting_pair (P : ConicProgram X) (hP : P.Standing) {x₀ d : X} {μ₀ : ℝ}
    (hx₀ : P.Interior x₀) (hμ₀ : 0 < μ₀) (hd : P.IsNewtonStep μ₀ x₀ d) :
    P.DualEq (P.newtonDual μ₀ x₀ d) ∧
      P.proxTwo x₀ (P.newtonDual μ₀ x₀ d) μ₀ = P.decrement μ₀ x₀ d ∧
      (P.decrement μ₀ x₀ d < 1 →
        P.StrictlyFeasible x₀ (P.newtonDual μ₀ x₀ d) ∧
          P.InNbhd2 (P.decrement μ₀ x₀ d) μ₀ x₀ (P.newtonDual μ₀ x₀ d)) ∧
      (P.decrement μ₀ x₀ d < 1 / 2 → ∀ xc, P.IsCentral μ₀ xc →
        P.norm2 (P.u xc) (P.u x₀ - P.u xc) ≤
          P.decrement μ₀ x₀ d / (1 - 2 * P.decrement μ₀ x₀ d)) := by
  sorry

/-- **Proposition 3.3: the output of the initial phase.**  Algorithm 2, run from a strictly
feasible `x₀` with radii `0 < β_c ≤ β ≤ 1/4`, any levels and any `μ₀ > 0` (given or computed),
stops after at most `8(1 + β)/β² (φ(x₀; μ₀) - φ(x(μ₀); μ₀)) + (J - 1)(2 + log₂ log(1/β_c))`
Newton steps in all, and its output `(x, λ)` is a strictly feasible pair with
`Π_2(x, λ; μ₀) ≤ β` and `‖u - u(μ₀)‖_{u(μ₀),2} ≤ β / (1 - 2β)`.  In particular, if
`β ≤ 1/(150 Λ̄²)` with `Λ̄ ≥ 1`, then `max_k π_k ≤ β` and
`max_k ‖u_k - u_k(μ₀)‖_{u_k(μ₀)} ≤ β / (1 - 2β) ≤ 1/(20 Λ̄)`. -/
theorem initial_phase_output (P : ConicProgram X) (hP : P.Standing) {V : ℕ → Submodule ℝ X}
    {J : ℕ} (hV : IsHierarchy V J) {βc β μ₀ : ℝ} (hβc : 0 < βc) (hβcβ : βc ≤ β) (hβ : β ≤ 1 / 4)
    (hμ₀ : 0 < μ₀) {x₀ xc : X} (hx₀ : P.Interior x₀) (hxc : P.IsCentral μ₀ xc) :
    (∀ m t, P.Alg2Reach V J βc β μ₀ x₀ m t →
      (m : ℝ) ≤ 8 * (1 + β) / β ^ 2 * (P.φ μ₀ x₀ - P.φ μ₀ xc) +
        ((J : ℝ) - 1) * (2 + Real.logb 2 (Real.log (1 / βc)))) ∧
      (∃ m s, P.Alg2Out V J βc β μ₀ x₀ m s) ∧
      ∀ m s, P.Alg2Out V J βc β μ₀ x₀ m s →
        P.StrictlyFeasible s.x s.l ∧ P.proxTwo s.x s.l μ₀ ≤ β ∧
        P.norm2 (P.u xc) (P.u s.x - P.u xc) ≤ β / (1 - 2 * β) ∧
        ∀ Λbar : ℝ, 1 ≤ Λbar → β ≤ 1 / (150 * Λbar ^ 2) →
          (∀ k, P.prox s.x s.l μ₀ k ≤ β) ∧
          P.maxNorm (P.u xc) (P.u s.x - P.u xc) ≤ β / (1 - 2 * β) ∧
          β / (1 - 2 * β) ≤ 1 / (20 * Λbar) := by
  sorry

end ConicProgram

end IPM
