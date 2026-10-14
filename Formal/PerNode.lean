module

public import Formal.Defs.Algorithms

/-!
# The per-node analysis (Sections 4.1 to 4.3)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-! ### The per-node neighborhood and the Newton step (Section 4.1) -/

/-- **Lemma 4.2: duality gap.**  If `(x, λ) ∈ N_∞(β; μ)`, then
`(1 - β) ϑ̄ μ ≤ ⟨λ, u⟩ ≤ (1 + β) ϑ̄ μ`, and `cᵀx - c_opt ≤ cᵀx + ⟨a, λ⟩ = ⟨λ, u⟩`. -/
theorem duality_gap (P : ConicProgram X) (hP : P.Standing) {β μ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hμ : 0 < μ) {x : X} {l : P.Y} (h : P.InNbhd β μ x l) :
    (1 - β) * P.ϑbar * μ ≤ P.gap x l ∧ P.gap x l ≤ (1 + β) * P.ϑbar * μ ∧
      (∀ x', P.Feasible x' → P.c x - P.c x' ≤ P.c x + P.dualVal l) ∧
      P.c x + P.dualVal l = P.gap x l := by
  sorry

/-- **Lemma 4.3: reducing the target.**  For a strictly feasible pair, `μ > 0` and `0 ≤ α < 1`,
`Π_∞(x, λ; (1 - α) μ) ≤ (Π_∞(x, λ; μ) + α √ϑ_max) / (1 - α)`; and, as recorded in its proof, the
classical `ℓ²` form `Π_2(x, λ; (1 - α) μ) ≤ (Π_2(x, λ; μ) + α √ϑ̂) / (1 - α)`. -/
theorem reducing_target (P : ConicProgram X) (hP : P.Standing) {x : X} {l : P.Y} {μ α : ℝ}
    (h : P.StrictlyFeasible x l) (hμ : 0 < μ) (hα : 0 ≤ α) (hα1 : α < 1) :
    P.proxInf x l ((1 - α) * μ) ≤ (P.proxInf x l μ + α * Real.sqrt P.ϑmax) / (1 - α) ∧
      P.proxTwo x l ((1 - α) * μ) ≤ (P.proxTwo x l μ + α * Real.sqrt P.ϑhat) / (1 - α) := by
  sorry

/-- **Lemma 4.4: one Newton step.**  Let `(x, λ)` be strictly feasible, `μ⁺ > 0`, `d` the Newton
step (10) towards `μ⁺` and `r_∞ = ‖G d‖_{u,∞}`.  If `r_∞ < 1/2`, the Newton pair
`(x + d, λ + Δλ)` is strictly feasible with `Π_∞ ≤ r_∞² / (1 - r_∞)²` at `μ⁺`.  As recorded in its
proof, the same holds for `r_2 = ‖G d‖_{u,2}` and `Π_2`, and `r_2 ≤ Π_2(x, λ; μ⁺)`. -/
theorem one_newton_step (P : ConicProgram X) (hP : P.Standing) {x d : X} {l : P.Y} {μp : ℝ}
    (h : P.StrictlyFeasible x l) (hμ : 0 < μp) (hd : P.IsNewtonStep μp x d) :
    (P.maxNorm (P.u x) (P.Gv d) < 1 / 2 →
      P.StrictlyFeasible (x + d) (P.newtonDual μp x d) ∧
        P.proxInf (x + d) (P.newtonDual μp x d) μp ≤
          P.maxNorm (P.u x) (P.Gv d) ^ 2 / (1 - P.maxNorm (P.u x) (P.Gv d)) ^ 2) ∧
      (P.norm2 (P.u x) (P.Gv d) < 1 / 2 →
        P.StrictlyFeasible (x + d) (P.newtonDual μp x d) ∧
          P.proxTwo (x + d) (P.newtonDual μp x d) μp ≤
            P.norm2 (P.u x) (P.Gv d) ^ 2 / (1 - P.norm2 (P.u x) (P.Gv d)) ^ 2) ∧
      P.norm2 (P.u x) (P.Gv d) ≤ P.proxTwo x l μp := by
  sorry

/-- **Lemma 4.6: elementary properties.**  At `y ∈ int K`: (a) `1 ≤ Λ_∞(y) ≤ θ_min^{-1/2}`;
(b) `σ_∞(y) ≤ √ϑ_max Λ_∞(y)`, while `‖Q_y y‖_{y,2} ≤ √ϑ̂`. -/
theorem stability_elementary [Nontrivial X] (P : ConicProgram X) (hP : P.Standing) {y : P.Y}
    (hy : ∀ k, y k ∈ interior (P.K k)) :
    (∀ L, P.StabBound y L → 1 ≤ L) ∧ P.StabBound y (1 / Real.sqrt P.θmin) ∧
      (∀ L, P.StabBound y L → P.SpeedBound y (Real.sqrt P.ϑmax * L)) ∧
      ∀ z, P.IsProj y y z → P.norm2 y (P.Gv z) ≤ Real.sqrt P.ϑhat := by
  sorry

/-- **Lemma 4.6 (c).**  On the central path, `σ_∞(u(μ)) = ‖μ u̇(μ)‖_{u(μ),∞}`. -/
theorem speed_on_path (P : ConicProgram X) (hP : P.Standing) (xc : ℝ → X)
    (hxc : ∀ μ, 0 < μ → P.IsCentral μ (xc μ)) {μ : ℝ} (hμ : 0 < μ) :
    P.speed (P.u (xc μ)) = P.maxNorm (P.u (xc μ)) (P.Gv (μ • deriv xc μ)) := by
  sorry

/-- **Corollary 4.7: the two sources of the Newton step.**  If `(x, λ) ∈ N_∞(β; μ)`,
`0 ≤ α < 1`, and `d` is the Newton step towards `(1 - α) μ`, then
`r_∞ ≤ (Λ_∞(u) β + α σ_∞(u)) / (1 - α)`; here `L` and `s` are any bounds for `Λ_∞(u)` and
`σ_∞(u)`. -/
theorem two_sources (P : ConicProgram X) (hP : P.Standing) {β μ α : ℝ} {x d : X} {l : P.Y}
    (h : P.InNbhd β μ x l) (hμ : 0 < μ) (hα : 0 ≤ α) (hα1 : α < 1)
    (hd : P.IsNewtonStep ((1 - α) * μ) x d) {L s : ℝ} (hL : P.StabBound (P.u x) L)
    (hs : P.SpeedBound (P.u x) s) :
    P.maxNorm (P.u x) (P.Gv d) ≤ (L * β + α * s) / (1 - α) := by
  sorry

/-! ### Continuation (Section 4.2) -/

/-- **Lemma 4.8: continuation of `Λ_∞`.**  Let `W` and `W̃` be block diagonal symmetric positive
definite weights with `(1 - ρ)² W_k ⪯ W̃_k ⪯ (1 - ρ)⁻² W_k` for all `k`, where `0 ≤ ρ < 1`.  If
`ρ Λ_∞(W) ≤ 1/20`, then `Λ_∞(W̃) ≤ (3/2) Λ_∞(W)`.  The lemma uses nothing of `G` but its
injectivity; `L` is any bound for `Λ_∞(W)` with `ρ L ≤ 1/20`. -/
theorem continuation_stab (P : ConicProgram X) (hθ : ∀ k, 0 < P.θ k)
    (hinj : ∀ x, P.Gv x = 0 → x = 0) {W W' : P.Weight} (hW : ∀ k, IsPosDef (W k))
    (hW' : ∀ k, IsPosDef (W' k)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcmp : ∀ k v, (1 - ρ) ^ 2 * inner ℝ (W k v) v ≤ inner ℝ (W' k v) v ∧
      inner ℝ (W' k v) v ≤ inner ℝ (W k v) v / (1 - ρ) ^ 2)
    {L : ℝ} (hL : P.StabBoundW W L) (hρL : ρ * L ≤ 1 / 20) :
    P.StabBoundW W' (3 / 2 * L) := by
  sorry

/-- **Lemma 4.8, the particular case.**  If `y, ỹ ∈ int K` and `‖ỹ - y‖_{y,∞} Λ_∞(y) ≤ 1/20`, then
`Λ_∞(ỹ) ≤ (3/2) Λ_∞(y)`. -/
theorem continuation_stab_point (P : ConicProgram X) (hP : P.Standing) {y y' : P.Y}
    (hy : ∀ k, y k ∈ interior (P.K k)) (hy' : ∀ k, y' k ∈ interior (P.K k)) {L : ℝ}
    (hL : P.StabBound y L) (h : P.maxNorm y (y' - y) * L ≤ 1 / 20) :
    P.StabBound y' (3 / 2 * L) := by
  sorry

/-- **Lemma 4.9: continuation of `σ_∞`.**  If `y, ỹ ∈ int K` and `ρ = ‖ỹ - y‖_{y,∞}` satisfies
`ρ Λ_∞(y) ≤ 1/20`, then `σ_∞(ỹ) ≤ (3/2) max(σ_∞(y), √ϑ_max)`. -/
theorem continuation_speed (P : ConicProgram X) (hP : P.Standing) {y y' : P.Y}
    (hy : ∀ k, y k ∈ interior (P.K k)) (hy' : ∀ k, y' k ∈ interior (P.K k)) {L s : ℝ}
    (hL : P.StabBound y L) (hs : P.SpeedBound y s) (h : P.maxNorm y (y' - y) * L ≤ 1 / 20) :
    P.SpeedBound y' (3 / 2 * max s (Real.sqrt P.ϑmax)) := by
  sorry

/-- **Lemma 4.10: distance from proximity.**  Let `μ > 0`, `u° = u(μ)` with
`Λ_∞(u°) ≤ Λ̄`, and `(x, λ)` strictly feasible with `Π_∞(x, λ; μ) ≤ β` and
`ρ = ‖u - u°‖_{u°,∞} ≤ 1/(20 Λ̄)`.  Then `ρ ≤ (7/4) Λ̄ β`. -/
theorem distance_from_proximity (P : ConicProgram X) (hP : P.Standing) {μ β Λbar : ℝ}
    (hμ : 0 < μ) (hΛ : 0 < Λbar) {xc x : X} {l : P.Y} (hxc : P.IsCentral μ xc)
    (hL : P.StabBound (P.u xc) Λbar) (h : P.StrictlyFeasible x l) (hπ : ∀ k, P.prox x l μ k ≤ β)
    (hρ : P.maxNorm (P.u xc) (P.u x - P.u xc) ≤ 1 / (20 * Λbar)) :
    P.maxNorm (P.u xc) (P.u x - P.u xc) ≤ 7 / 4 * Λbar * β := by
  sorry

/-! ### The per-node bound (Theorem 4.11) -/

/-- **Theorem 4.11 (a): the per-node bound.**  Suppose `Λ_∞(u(μ)) ≤ Λ̄` for `0 < μ ≤ μ₀` (21),
`Λ̄ ≥ 1`, and run Algorithm 1 with a radius `β ≤ 1/(150 Λ̄²)` and a finite set `A ⊆ (0, 1)` of
reductions containing `β/√ϑ_max`, from the output of Algorithm 2 run from `x₀` with the radius
`β`, any levels and any `β_c ≤ β`.  Then Algorithm 1 never fails, and every pair `(x_j, λ_j)` it
produces lies in `N_∞(β; μ_j)`, within `1/(20 Λ̄)` of the central point `u(μ_j)` in the local
maximum norm, and has `Λ_∞(u_j) ≤ (3/2) Λ̄`. -/
theorem per_node_bound_a (P : ConicProgram X) (hP : P.Standing) {x₀ : X} (hx₀ : P.Interior x₀)
    {μ₀ Λbar β βc ε : ℝ} (hμ₀ : 0 < μ₀) (hΛ : 1 ≤ Λbar)
    (hpath : ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, P.IsCentral μ x → P.StabBound (P.u x) Λbar)
    (hβ : 0 < β) (hβΛ : β ≤ 1 / (150 * Λbar ^ 2)) (hβc : 0 < βc) (hβcβ : βc ≤ β) (hε : 0 < ε)
    {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J) {m : ℕ} {s₀ : P.State}
    (hs₀ : P.Alg2Out V J βc β μ₀ x₀ m s₀) {A : Set ℝ} (hA : A.Finite) (hA01 : A ⊆ Set.Ioo 0 1)
    (hAmin : β / Real.sqrt P.ϑmax ∈ A) :
    ∀ j s, P.Reach β ε A s₀ j s →
      (ε < P.gap s.x s.l → ∃ s', P.Step β A s s') ∧ P.InNbhd β s.μ s.x s.l ∧
      (∀ xbar, P.IsCentral s.μ xbar →
        P.maxNorm (P.u xbar) (P.u s.x - P.u xbar) ≤ 1 / (20 * Λbar)) ∧
      P.StabBound (P.u s.x) (3 / 2 * Λbar) := by
  sorry

/-- **Theorem 4.11 (b): the per-node bound.**  Run Algorithm 1 with a radius `0 < β ≤ 1/4` and a
finite set `A ⊆ (0, 1)` of reductions whose smallest element is `β/√ϑ_max`, from the output of
Algorithm 2 with the radius `β`.  Then
`cᵀx_j - c_opt ≤ cᵀx_j + ⟨a, λ_j⟩ = ⟨λ_j, u_j⟩ ≤ (1 + β) ϑ̄ μ₀ (1 - β/√ϑ_max)^j` for every `j`, and
Algorithm 1 returns or fails after at most `√ϑ_max β⁻¹ L + 1` iterations, a failed search
included, where `L = log(5 ϑ̄ μ₀ / (4 ε))`: a state reached after `j` iterations from which
another iteration starts has `j + 1` below the bound.  (The hypothesis `4ε ≤ 5 ϑ̄ μ₀`, that is
`L ≥ 0`, excludes the case in which the algorithm returns at once.) -/
theorem per_node_bound_b (P : ConicProgram X) (hP : P.Standing) {x₀ : X} (hx₀ : P.Interior x₀)
    {μ₀ β βc ε : ℝ} (hμ₀ : 0 < μ₀) (hβ : 0 < β) (hβ4 : β ≤ 1 / 4) (hβc : 0 < βc) (hβcβ : βc ≤ β)
    (hε : 0 < ε) (hεμ : 4 * ε ≤ 5 * P.ϑbar * μ₀) {V : ℕ → Submodule ℝ X} {J : ℕ}
    (hV : IsHierarchy V J) {m : ℕ} {s₀ : P.State} (hs₀ : P.Alg2Out V J βc β μ₀ x₀ m s₀)
    {A : Set ℝ} (hA : A.Finite) (hA01 : A ⊆ Set.Ioo 0 1) (hAmin : β / Real.sqrt P.ϑmax ∈ A)
    (hAlb : ∀ α ∈ A, β / Real.sqrt P.ϑmax ≤ α) :
    ∀ j s, P.Reach β ε A s₀ j s →
      (∀ x', P.Feasible x' → P.c s.x - P.c x' ≤ P.c s.x + P.dualVal s.l) ∧
      P.c s.x + P.dualVal s.l = P.gap s.x s.l ∧
      P.gap s.x s.l ≤ (1 + β) * P.ϑbar * μ₀ * (1 - β / Real.sqrt P.ϑmax) ^ j ∧
      (j : ℝ) ≤ Real.sqrt P.ϑmax / β * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) + 1 ∧
      (ε < P.gap s.x s.l →
        (j : ℝ) + 1 ≤ Real.sqrt P.ϑmax / β * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) + 1) := by
  sorry

/-- **Theorem 4.11 (c): radius refinement.**  Under (21) with `Λ̄ ≥ 1`, Algorithm 3, run from `x₀`
with a starting radius `1/600 ≤ β ≤ 1/4` and any levels, `β_c` and `A`, calls Algorithm 1 at most
`Γ = max(1, ⌈log₄(600 Λ̄² β)⌉)` times, makes at most `800 √ϑ_max Λ̄² L + Γ` iterations of
Algorithm 1 in all (22), failed searches included, and at most `Γ` Newton steps in the
re-centerings of line 7, and returns a pair whose duality gap, an upper bound for the
suboptimality of `x`, is at most `ε`.  If `A` contains every power of `1/2`, the number of
iterations is also at most `1600 σ̄ Λ̄ L + Γ`, for every `σ̄ ≥ √ϑ_max` that bounds the speed
`σ_∞(u(μ))` for `0 < μ ≤ μ₀`. -/
theorem per_node_bound_c (P : ConicProgram X) (hP : P.Standing) {x₀ : X} (hx₀ : P.Interior x₀)
    {μ₀ Λbar β₀ βc ε : ℝ} (hμ₀ : 0 < μ₀) (hΛ : 1 ≤ Λbar)
    (hpath : ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, P.IsCentral μ x → P.StabBound (P.u x) Λbar)
    (hβ₀ : 1 / 600 ≤ β₀) (hβ₀4 : β₀ ≤ 1 / 4) (hβc : 0 < βc) (hε : 0 < ε)
    (hεμ : 4 * ε ≤ 5 * P.ϑbar * μ₀) {V : ℕ → Submodule ℝ X} {J : ℕ} (hV : IsHierarchy V J)
    {A : Set ℝ} (hA01 : A ⊆ Set.Ioo 0 1) (hAfin : ∀ η > 0, {α ∈ A | η < α}.Finite) :
    (∀ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t →
      c ≤ max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊ ∧
      (i : ℝ) ≤ 800 * Real.sqrt P.ϑmax * Λbar ^ 2 * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) +
        (max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊ : ℕ) ∧
      r ≤ max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊) ∧
    (∃ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t ∧ P.gap t.cur.x t.cur.l ≤ ε ∧
      P.StrictlyFeasible t.cur.x t.cur.l ∧
      ∀ x', P.Feasible x' → P.c t.cur.x - P.c x' ≤ P.gap t.cur.x t.cur.l) ∧
    ∀ σbar : ℝ, Real.sqrt P.ϑmax ≤ σbar →
      (∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, P.IsCentral μ x → P.SpeedBound (P.u x) σbar) →
      (∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) ∈ A) →
      ∀ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t →
        (i : ℝ) ≤ 1600 * σbar * Λbar * Real.log (5 * P.ϑbar * μ₀ / (4 * ε)) +
          (max 1 ⌈Real.logb 4 (600 * Λbar ^ 2 * β₀)⌉₊ : ℕ) := by
  sorry

end ConicProgram

end IPM
