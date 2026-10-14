module

public import Formal.Defs.Algorithms

/-!
# The multigrid initial phase (Section 4.4)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Lemma 4.13: one level.**  Let `0 < β_i ≤ 1/4` be the radius of the loop on the level `V`
of Algorithm 2, started at `x^{(i)}`, and let `κ ≤ 1` bound `κ_i(Gx + a)` at every iterate `x` of
the loop.  Then the loop takes at most `160 κ² Δ_i + 2 + log₂ log(1/(κ β_i))` Newton steps, where
`Δ_i = φ(x^{(i)}; μ₀) - φ(x̂_i; μ₀)` and `x̂_i` minimizes `φ(·; μ₀)` over `x^{(i)} + V`. -/
theorem one_level (P : ConicProgram X) (hP : P.Standing) {V : Submodule ℝ X} {μ₀ βi κ : ℝ}
    (hμ₀ : 0 < μ₀) (hβi : 0 < βi) (hβi4 : βi ≤ 1 / 4) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {xs : X}
    (hxs : P.Interior xs) (hS : ∀ m x, P.LevelRun V μ₀ βi xs m x → P.KappaBound V (P.u x) κ) :
    ∀ m x, P.LevelRun V μ₀ βi xs m x →
      (m : ℝ) ≤ 160 * κ ^ 2 * (P.φ μ₀ xs - P.affMin μ₀ xs V) + 2 +
        Real.logb 2 (Real.log (1 / (κ * βi))) := by
  sorry

/-- **Lemma 4.14: the starting points of the levels.**  Let `u° = u(μ₀)` and
`b̄(x) = θ_min⁻¹ ∑_k θ_k b_k(x)`, with `b_k` the Bregman distance of `F_k` from `u°_k`.
(a) `φ(x; μ₀) - φ(x(μ₀); μ₀) = b̄(x)` for every strictly feasible `x`.
(b) In a run of Algorithm 2 with `0 < β_c ≤ 1/4`, the point `x^{(i)}` at which the level `i ≥ 2`
starts satisfies `φ(x^{(i)}; μ₀) ≤ φ(x̂_{i-1}; μ₀) + β_c²`; hence `Δ_1 ≤ b̄(x₀)`, and
`Δ_i ≤ b̄(w) + β_c²` for every strictly feasible `w ∈ x₀ + V (i - 1)`.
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
        (∀ xh, P.IsLevelMin μ₀ x₀ (V (i - 1)) xh → P.φ μ₀ x ≤ P.φ μ₀ xh + βc ^ 2) ∧
        ∀ xh, P.IsLevelMin μ₀ x₀ (V i) xh → ∀ w, P.Interior w → w - x₀ ∈ V (i - 1) →
          P.φ μ₀ x - P.φ μ₀ xh ≤ P.bbar xc w + βc ^ 2) ∧
    ∀ (V : Submodule ℝ X) (x₀ xh : X), P.IsLevelMin μ₀ x₀ V xh →
      ∀ (x : X) (Δ : ℝ), P.Interior x → x - x₀ ∈ V → P.φ μ₀ x ≤ P.φ μ₀ xh + Δ →
        varpi (P.maxNorm (P.u xh) (P.Gv (x - xh))) ≤ P.kappa V (P.u xh) ^ 2 * Δ := by
  sorry

end ConicProgram

/-- **Theorem 4.15: the multigrid initial phase.**  Consider the conic programs with the same cone
`K₀ ⊆ ℝ^N` and barrier `F₀` at every node, with levels `V 1 ⊆ ⋯ ⊆ V J = X` of dimensions `m i`
that increase with `i`, depend only on `i` and satisfy `m (i + 1) ≤ ρ m i`, and suppose, with
constants independent of the problem:
(H1) the nodal values of `u° = u(μ₀)` and of every `û_i = Gx̂_i + a` lie in a compact set
`𝒦 ⊆ int K₀`, on which `c_𝒦 |w| ≤ ‖w‖_u ≤ C_𝒦 |w|`;
(H2) `|v_k| ≤ C_I m_i^{1/2} (∑_j θ_j |v_j|²)^{1/2}` for every node `k`, level `i` and `v ∈ G V i`;
(H3) every level `i` contains a `w ∈ x₀ + V i` with `|(Gw + a - u°)_k| ≤ C_A / m_i` at every node;
(H4) on the levels `i ≤ i₀`, where `C̄ ρ / m_{i₀} ≤ 1/100` and `C_𝒦 C_A / m_{i₀} ≤ 1/2` with
`C̄ = (C_𝒦² C_I C_A / c_𝒦)²`, the nodal values of every iterate of Algorithm 2 lie in a compact
set `𝒦' ⊆ int K₀`.
Let `0 < β_c ≤ β ≤ 1/4` and `β_c ≤ 1/10`.  Then the loop on each level `i > i₀` takes at most
`12 + log₂ log(θ_min^{-1/2} / β_c)` Newton steps, the loop on each level `i ≤ i₀` at most
`C + log₂ log(θ_min^{-1/2} / β_c)`, with `C` independent of the problem, and Algorithm 2 stops
after at most `i₀ C + J (12 + log₂ log(θ_min^{-1/2} / β_c))` Newton steps.  (The paper takes for
`i₀` the first such level; any such level will do.) -/
theorem multigrid_initial_phase {N₀ : ℕ} (K0 : Set (EuclideanSpace ℝ (Fin N₀)))
    (F0 : EuclideanSpace ℝ (Fin N₀) → ℝ) (ϑ0 : ℝ) (Kc Kc' : Set (EuclideanSpace ℝ (Fin N₀)))
    (hKc : IsCompact Kc) (hKc' : IsCompact Kc') (hKcK : Kc ⊆ interior K0)
    (hKc'K : Kc' ⊆ interior K0) {cK CK CI CA ρ : ℝ} (hcK : 0 < cK)
    (hnorm : ∀ y ∈ Kc, ∀ w, cK * ‖w‖ ≤ localNorm F0 y w ∧ localNorm F0 y w ≤ CK * ‖w‖)
    (mdim : ℕ → ℕ) (hm : StrictMono mdim) (hρ : ∀ i, (mdim (i + 1) : ℝ) ≤ ρ * mdim i) (i₀ : ℕ)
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
  sorry

end IPM
