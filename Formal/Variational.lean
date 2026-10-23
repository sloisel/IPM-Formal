module

public import Formal.Defs.GeneralCones
public import Formal.Defs.Variational
public import Formal.Reduction
public import Formal.Slack
public import Formal.LimitRegular
public import Formal.Smoothing
public import Formal.EndPath

/-!
# Discretized variational problems (Section `s:varprob`)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

section Variational

variable {d : ℕ}

/-- **Lemma `l:reduction`: reduction to gradient fields.** For the conic program of a
discretization, whose range of `G` is (e:slackrange), `Λ_{∞,𝒬}(y) ≤ Λ_∞(y) ≤ 1 + Λ_{∞,𝒬}(y)` at
every `y ∈ int K`, where `Λ_{∞,𝒬}(y)` is the stability constant of the projection onto the nodal
gradient fields for the Schur complements `S_k(y_k)`. (The bounds are nonnegative, as stability
constants are: for `d = 0` every `L` bounds `Λ_{∞,𝒬}`.) -/
theorem reduction_to_gradients (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (ϑ0 : ℝ) (D : Discretization d)
    (hP : (D.toConic K0 F0 ϑ0).Standing) {y : (D.toConic K0 F0 ϑ0).Y}
    (hy : ∀ k, y k ∈ interior K0) :
    (∀ L, (D.toConic K0 F0 ϑ0).StabBound y L → D.GradStabBound (fun k => schur F0 (y k)) L) ∧
      ∀ L, 0 ≤ L → D.GradStabBound (fun k => schur F0 (y k)) L →
        (D.toConic K0 F0 ϑ0).StabBound y (1 + L) :=
  D.reduction hP hy

/-- **Lemma `l:limitreg`: the limit.** If every `q*_k` is a regular gradient, Assumption `a:nondeg`
holds with all nodes active and `τ_k = ω_k` for `ρ_k = s - t ℰ(q/t)`, and `Λ* = Λ_{∞,𝒬}(W*)` with
`W*_k = (ω_k / θ_k) ∇²ℰ(q*_k)`. Hence `Λ_∞(u(μ)) → Λ₀` as `μ → 0`, with `max(1, Λ*) ≤ Λ₀ ≤ (1 +
Λ*²)^{1/2}`. -/
theorem limit_regular (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (ϑ0 : ℝ) (D : Discretization d)
    (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k) {xs : D.Var}
    (hxs : (D.toConic K0 F0 ϑ0).IsSolution xs)
    (hreg : ∀ k, IsRegularGradient K0 F0 (D.nodalGrad xs k)) (xc : ℝ → D.Var)
    (hxc : ∀ μ, 0 < μ → (D.toConic K0 F0 ϑ0).IsCentral μ (xc μ)) :
    ∃ Dn : (D.toConic K0 F0 ϑ0).Nondeg, Dn.xs = xs ∧ Dn.act = Finset.univ ∧
      (∀ k, Dn.τ k = D.ω k) ∧
      (∀ k (v : EuclideanSpace ℝ (Fin (d + 2))),
        Dn.ρ k v = v 0 - v 1 * energy K0 ((v 1)⁻¹ • qOf v)) ∧
      (D.toConic K0 F0 ϑ0).IsNondeg Dn ∧ Dn.lamStar = D.gradStab (D.wStar K0 xs) ∧
      Tendsto (fun μ => (D.toConic K0 F0 ϑ0).stab ((D.toConic K0 F0 ϑ0).u (xc μ))) (𝓝[>] 0)
        (𝓝 Dn.lamZero) ∧
      max 1 Dn.lamStar ≤ Dn.lamZero ∧ Dn.lamZero ≤ Real.sqrt (1 + Dn.lamStar ^ 2) :=
  Discretization.limit_regular_main hP hω hxs hreg xc hxc

/-- **Lemma `l:slack`: eliminating the slack.**  For `μ > 0`, `g(·; μ)` is strictly convex and twice
continuously differentiable on its domain; the central point minimizes
`∑_k ω_k (g(∇y_h(ξ_k); μ_k) + f(ξ_k) y_h(ξ_k))` over `y_h^∂ + V_h⁰`, with `μ_k = μ θ_k / ω_k`; and
`Λ_{∞,𝒬}(u(μ)) = Λ_{∞,𝒬}(W(μ))` with `W_k(μ) = (ω_k / θ_k) ∇²g(q_k(μ); μ_k)`. -/
theorem eliminating_slack (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (ϑ0 : ℝ) (D : Discretization d)
    (hP : (D.toConic K0 F0 ϑ0).Standing) (hω : ∀ k, 0 < D.ω k) {μ : ℝ} (hμ : 0 < μ) :
    StrictConvexOn ℝ {q | ∃ s, stq s 1 q ∈ interior K0} (smoothedEnergy K0 F0 μ) ∧
      ContDiffOn ℝ 2 (smoothedEnergy K0 F0 μ) {q | ∃ s, stq s 1 q ∈ interior K0} ∧
      ∀ x : D.Var, (D.toConic K0 F0 ϑ0).IsCentral μ x →
        (∀ z, (∀ k, ∃ s, stq s 1 (D.gradBd k + D.grad k z) ∈ interior K0) →
          D.reduced K0 F0 μ x.1 ≤ D.reduced K0 F0 μ z) ∧
        D.gradStab (fun k => schur F0 ((D.toConic K0 F0 ϑ0).u x k)) =
          D.gradStab (fun k v => D.ω k / D.θ k *
            hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v) := by
  have hS := D.slackHyp hP hω
  refine ⟨hS.strictConvexOn hμ, hS.contDiffOn hμ, fun x hx =>
    ⟨fun z hz => Discretization.reduced_min hP hω hμ hx z hz, ?_⟩⟩
  have e : (fun k v => D.ω k / D.θ k *
      hess (smoothedEnergy K0 F0 (μ * D.θ k / D.ω k)) (D.nodalGrad x k) v) =
      fun k v => μ * schur F0 ((D.toConic K0 F0 ϑ0).u x k) v :=
    funext fun k => funext fun v => Discretization.hess_smoothed_central hP hω hμ hx k v
  rw [e, Discretization.gradStab_smul _ hμ]

/-- **Lemma `l:smoothing`: smoothing near regular gradients.** For a compact set `R` of regular
gradients there are `δ > 0` and `μ̄ > 0` such that the closed `δ`-neighborhood `R_δ` of `R` consists
of regular gradients, and a function `χ` on `R_δ × [0, μ̄]`, continuous with its first and second
derivatives in `q`, such that `g(q; μ) = ℰ(q) - ν μ log μ + μ χ(q, μ)` for `q ∈ R_δ`, `0 < μ ≤ μ̄`,
with `ν` locally constant. In particular there are `L₁`, `L₂` with `|∇g(q; μ) - ∇ℰ(q)| ≤ L₁ μ` and
`(1 - L₂ μ) ∇²ℰ(q) ⪯ ∇²g(q; μ) ⪯ (1 + L₂ μ) ∇²ℰ(q)`. Beyond the paper, the Lean also proves that
`∇_q χ` is differentiable in `μ` with a jointly continuous derivative, and `|∂_μ ∇g(q; μ)| ≤ L₁`.
(The hypothesis `(-1, 0, 0) ∉ K₀`, which strict dual feasibility gives in Section `s:varproblems`,
makes `ℰ` finite.) -/
theorem smoothing (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (ϑ0 : ℝ) (hK0 : IsRegularCone K0)
    (hF0 : IsLHSCBarrier K0 F0 ϑ0) (hneg : stq (-1) 0 0 ∉ K0)
    (R : Set (EuclideanSpace ℝ (Fin d))) (hR : IsCompact R)
    (hreg : ∀ q ∈ R, IsRegularGradient K0 F0 q) :
    ∃ δ > 0, ∃ μbar > 0, (∀ q ∈ Metric.cthickening δ R, IsRegularGradient K0 F0 q) ∧
      (∃ (ν : EuclideanSpace ℝ (Fin d) → ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
        (∀ q ∈ Metric.cthickening δ R, ∀ᶠ q' in 𝓝 q, ν q' = ν q) ∧
        (∀ μ ∈ Set.Icc 0 μbar, ContDiffOn ℝ 2 (fun q => χ q μ) (Metric.cthickening δ R)) ∧
        (∀ q ∈ Metric.cthickening δ R,
          DifferentiableOn ℝ (fun μ => gradient (fun q' => χ q' μ) q) (Set.Icc 0 μbar)) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => χ p.1 p.2)
          (Metric.cthickening δ R ×ˢ Set.Icc 0 μbar) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => gradient (fun q => χ q p.2) p.1)
          (Metric.cthickening δ R ×ˢ Set.Icc 0 μbar) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => hessOp (fun q => χ q p.2) p.1)
          (Metric.cthickening δ R ×ˢ Set.Icc 0 μbar) ∧
        ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
            derivWithin (fun μ => gradient (fun q => χ q μ) p.1) (Set.Icc 0 μbar) p.2)
          (Metric.cthickening δ R ×ˢ Set.Icc 0 μbar) ∧
        ∀ q ∈ Metric.cthickening δ R, ∀ μ, 0 < μ → μ ≤ μbar →
          smoothedEnergy K0 F0 μ q = energy K0 q - ν q * μ * Real.log μ + μ * χ q μ) ∧
      ∃ L1 L2 : ℝ, ∀ q ∈ Metric.cthickening δ R, ∀ μ, 0 < μ → μ ≤ μbar →
        ‖deriv (fun μ' => gradient (smoothedEnergy K0 F0 μ') q) μ‖ ≤ L1 ∧
        ‖gradient (smoothedEnergy K0 F0 μ) q - gradient (energy K0) q‖ ≤ L1 * μ ∧
        ∀ v, (1 - L2 * μ) * hess (energy K0) q v ≤ hess (smoothedEnergy K0 F0 μ) q v ∧
          hess (smoothedEnergy K0 F0 μ) q v ≤ (1 + L2 * μ) * hess (energy K0) q v :=
  smoothing_main K0 F0 ϑ0 hK0 hF0 hneg R hR hreg

/-- **Theorem `t:endpath`: the end of the path.** Given the constants `δ`, `μ̄`, `L₁`, `L₂`, `λ₋`,
`L₃`, there is `c₀ > 0`, depending only on them, with the following property. Let every `q*_k` lie
in a compact set `R` of regular gradients with these constants (`EndConstants`), and let `Λ* =
Λ_{∞,𝒬}(W*)` (Lemma `l:limitreg`). Then at the points of the central path with `μ ≤ μ₁ = c₀ ω_θ /
(Λ*(1 + Λ*))`, `Λ_∞(u(μ)) ≤ 1 + (3/2) Λ*`. In particular, for every `μ₀ ≤ μ₁` the supremum of
`Λ_∞(u(μ))` over `0 < μ ≤ μ₀` lies between `Λ₀` and `1 + (3/2) Λ*`, and (e:hyp) holds with `Λ̄ = 1 +
(3/2) Λ*`; in terms of `Λ₀` alone, `μ₁ ≥ c₀ ω_θ / (2 Λ₀²)` and the supremum is at most `(5/2) Λ₀`.
The Lean also states the distance bound `max_k |q_k(μ) - q*_k| ≤ 3 Λ* L₁ μ / (2 λ₋ ω_θ)` for `μ ≤
μ₁`, a step of the paper's proof; it states the lower bound as `max(1, Λ*)`, which is at most `Λ₀`
(Lemma `l:limitreg`), and leaves the two consequences in `Λ₀` to the reader. -/
theorem end_of_path (δ μbar L1 L2 lam L3 : ℝ) :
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
          1 + 3 / 2 * Λs :=
  Discretization.end_of_path_main δ μbar L1 L2 lam L3

end Variational

end IPM
