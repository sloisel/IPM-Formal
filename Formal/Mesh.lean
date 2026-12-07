module

public import Formal.Defs.Algorithms
public import Formal.Defs.Mesh
public import Formal.MeshOneDim
public import Formal.Green
public import Formal.MeshHigher
public import Formal.MeshLine
public import Formal.MeshGrad
public import Formal.MeshLineC
public import Formal.SharpBounds

/-!
# Dependence on the mesh (Section `s:mesh`)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

/-! ### One dimension (Section `s:mesh1d`) -/

/-- **Proposition `p:1d`: one dimension.**  On a partition of an interval into `m` elements of
lengths `len e`, with every node in exactly one element `elem k`, between `1` and `n₀` nodes per
element, the averaging weight `θ e` at the nodes of the element `e` and positive weights `S k`
(the `S_k(u_k)` at any `u ∈ int K`; the proof uses only their positivity), the projection onto
the element-wise constant gradients `ζ` of the functions that vanish at both ends
(`∑_e |e| ζ_e = 0`), orthogonal for `∑_k θ_k S_k (·)²`, has its stability constant `Λ` in the
norm `max_k S_k^{1/2} |·|` between `RH_θ(b)/√n₀ - √n₀` and `√n₀ (1 + RH_θ(b))`, where
`A_e = ∑_{k ∈ e} S_k`, `b_e = |e| / A_e^{1/2}` and
`RH_θ(b) = max_e (b_e / θ_e) ∑_e b_e / ∑_e (b_e² / θ_e)`. -/
theorem one_dimension {m n n₀ : ℕ} (len : Fin m → ℝ) (elem : Fin n → Fin m) (θ : Fin m → ℝ)
    (S : Fin n → ℝ) (hlen : ∀ e, 0 < len e) (hθ : ∀ e, 0 < θ e) (hS : ∀ k, 0 < S k)
    (hcard : ∀ e, 1 ≤ (Finset.univ.filter fun k => elem k = e).card ∧
      (Finset.univ.filter fun k => elem k = e).card ≤ n₀) :
    let Ae : Fin m → ℝ := fun e => ∑ k ∈ Finset.univ.filter (fun k => elem k = e), S k
    let b : Fin m → ℝ := fun e => len e / Real.sqrt (Ae e)
    let RH : ℝ := (⨆ e, b e / θ e) * (∑ e, b e) / ∑ e, b e ^ 2 / θ e
    let IsProj : (Fin n → ℝ) → (Fin m → ℝ) → Prop := fun q ζ =>
      ∑ e, len e * ζ e = 0 ∧ ∀ ζ' : Fin m → ℝ, ∑ e, len e * ζ' e = 0 →
        ∑ k, θ (elem k) * S k * (ζ (elem k) - q k) ^ 2 ≤
          ∑ k, θ (elem k) * S k * (ζ' (elem k) - q k) ^ 2
    let Λ : ℝ := sInf {L | 0 ≤ L ∧ ∀ q ζ, IsProj q ζ →
      (⨆ k, Real.sqrt (S k) * |ζ (elem k)|) ≤ L * ⨆ k, Real.sqrt (S k) * |q k|}
    RH / Real.sqrt n₀ - Real.sqrt n₀ ≤ Λ ∧ Λ ≤ Real.sqrt n₀ * (1 + RH) :=
  one_dimension_main len elem θ S hlen hθ hS hcard

/-- **Lemma `l:grad1d`: discrete gradients.** If the problem `min ∫ (ℰ(y') + f y)` on `(ξ₋, ξ₊)`
with `y(ξ±) = y±` is regular, with the compact interval `R` of regular gradients, `ℰ` strictly
convex and superlinear and `f` continuous, there is `h₀ > 0` such that the constant gradient `ζ_e`
of the discrete solution lies in `R` on every element of every mesh with `max_e |e| ≤ h₀`. -/
theorem discrete_gradients_1d (K0 : Set (EuclideanSpace ℝ (Fin (1 + 2))))
    (F0 : EuclideanSpace ℝ (Fin (1 + 2)) → ℝ) (ϑ0 : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    {ξl ξr yl yr : ℝ} (hξ : ξl < ξr) {R : Set ℝ} (hR : IsCompact R) (hRc : Convex ℝ R)
    (hRreg : ∀ r ∈ R, IsRegularGradient K0 F0 (EuclideanSpace.single 0 r))
    (hconv : StrictConvexOn ℝ Set.univ (energy1 K0))
    (hsuper : Tendsto (fun r => energy1 K0 r / |r|) (cocompact ℝ) atTop)
    (hreg : IsRegular1 (energy1 K0) f ξl ξr yl yr R) :
    ∃ h₀ > 0, ∀ (T : Mesh1) (θe : Fin (T.K + 1) → ℝ), T.v 0 = ξl → T.v (Fin.last _) = ξr →
      (∀ e, T.len e ≤ h₀) → ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing →
      ∀ xs, ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsSolution xs →
        ∀ k, (T.disc f yl yr θe).nodalGrad xs k 0 ∈ R :=
  discrete_gradients_main K0 F0 ϑ0 f hf hξ hRreg hconv hsuper hreg

/-- **Theorem `t:mesh1d`: one dimension.** In the setting of Lemma `l:grad1d`, let `h₀ > 0` be such
that the discrete gradients lie in `R` when `max_e |e| ≤ h₀`, and `κ_θ = max_k (ω_k / θ_k) / |Ω|`.
(a) `Λ* ≤ √2 (1 + κ_θ^{1/2} max_R ℰ'' / min_R ℰ'')`, so that `Λ₀ ≤ 1 + Λ*` is bounded independently
of the mesh (the Lean states the bound on `Λ*`).
(b) The threshold of Theorem `t:endpath` satisfies
`μ₁ = c₀ ω_θ / (Λ*(1 + Λ*)) ≥ c₀ ω_θ / (4 (1 + κ_θ^{1/2} max_R ℰ'' / min_R ℰ'')²)`.
(c) If `r_θ ≤ r₀` and `μ₀ ≤ μ₊ ω_θ`, then (e:hyp) holds with a constant `Λ̄` that depends only on
`ℰ`, `F₀`, `f`, `Ω`, `y₋`, `y₊`, `r₀` and `μ₊`, and `ϑ̄ μ₀ ≤ ϑ₀ μ₊ |Ω|`, so that the bound of
Theorem `t:main` does not depend on the number of elements.
(b) assumes an interior vertex (`K ≥ 1`), as the paper does when it uses `Λ* ≥ 1`: with one
element `V_h⁰ = 0`, `Λ* = 0`. The paper's hypothesis of (c) that `ℰ` is finite on `ℝ` is built in:
`ℰ` is the real-valued `energy1 K0`, strictly convex on all of `ℝ` (`hconv`), and with one nonempty
slice, which a discretization with `Standing` provides, this makes every slice of `K₀` nonempty
(`slices_nonempty`). -/
theorem one_dimension_mesh (K0 : Set (EuclideanSpace ℝ (Fin (1 + 2))))
    (F0 : EuclideanSpace ℝ (Fin (1 + 2)) → ℝ) (ϑ0 : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    {ξl ξr yl yr : ℝ} (hξ : ξl < ξr) {R : Set ℝ} (hR : IsCompact R) (hRc : Convex ℝ R)
    (hRreg : ∀ r ∈ R, IsRegularGradient K0 F0 (EuclideanSpace.single 0 r))
    (hconv : StrictConvexOn ℝ Set.univ (energy1 K0))
    (hsuper : Tendsto (fun r => energy1 K0 r / |r|) (cocompact ℝ) atTop)
    (hreg : IsRegular1 (energy1 K0) f ξl ξr yl yr R) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hgrad : ∀ (T : Mesh1) (θe : Fin (T.K + 1) → ℝ), T.v 0 = ξl → T.v (Fin.last _) = ξr →
      (∀ e, T.len e ≤ h₀) → ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing →
      ∀ xs, ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsSolution xs →
        ∀ k, (T.disc f yl yr θe).nodalGrad xs k 0 ∈ R) :
    let E2 : ℝ → ℝ := fun r =>
      hess (energy K0) (EuclideanSpace.single 0 r) (EuclideanSpace.single 0 1)
    let Q : ℝ := sSup (E2 '' R) / sInf (E2 '' R)
    (∀ (T : Mesh1) (θe : Fin (T.K + 1) → ℝ), T.v 0 = ξl → T.v (Fin.last _) = ξr →
      (∀ e, T.len e ≤ h₀) → ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing →
      ∀ xs, ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsSolution xs →
        let D := T.disc f yl yr θe
        let κθ := (⨆ k, D.ω k / D.θ k) / (ξr - ξl)
        D.GradStabBound (D.wStar K0 xs) (Real.sqrt 2 * (1 + Real.sqrt κθ * Q)) ∧
        (1 ≤ T.K → ∀ c₀ > 0, c₀ * D.ωθ / (4 * (1 + Real.sqrt κθ * Q) ^ 2) ≤
          c₀ * D.ωθ / (D.gradStab (D.wStar K0 xs) * (1 + D.gradStab (D.wStar K0 xs))))) ∧
    ∀ r₀ μp : ℝ, 0 < μp → ∃ Λbar : ℝ, 1 ≤ Λbar ∧
      ∀ (T : Mesh1) (θe : Fin (T.K + 1) → ℝ), T.v 0 = ξl → T.v (Fin.last _) = ξr →
        (∀ e, T.len e ≤ h₀) → ((T.disc f yl yr θe).toConic K0 F0 ϑ0).Standing →
        (T.disc f yl yr θe).rθ ≤ r₀ → ∀ μ₀, 0 < μ₀ → μ₀ ≤ μp * (T.disc f yl yr θe).ωθ →
          (∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, ((T.disc f yl yr θe).toConic K0 F0 ϑ0).IsCentral μ x →
            ((T.disc f yl yr θe).toConic K0 F0 ϑ0).StabBound
              (((T.disc f yl yr θe).toConic K0 F0 ϑ0).u x) Λbar) ∧
          ((T.disc f yl yr θe).toConic K0 F0 ϑ0).ϑbar * μ₀ ≤ ϑ0 * μp * (ξr - ξl) :=
  ⟨one_dimension_mesh_ab K0 F0 ϑ0 f hR hRreg hgrad,
    one_dimension_mesh_c K0 F0 ϑ0 f hf hξ hR hRreg hconv hsuper hgrad⟩

/-! ### Higher dimensions (Section `s:mesh2d`) -/

/-- **Lemma `l:green`: stability from the Green's function.**  For symmetric positive definite
coefficients `D_k`, one per node, and the weights `W_k = (ω_k / θ_k) D_k`,
`Λ_{∞,𝒬}(W) ≤ r_θ^{1/2} max_k ‖D_k‖ max_{k₀, η} ‖∇𝒢‖_{1,h}`; here `Γ` bounds
`‖∇𝒢‖_{1,h} = ∑_k ω_k |∇𝒢(ξ_k)|` for all `k₀`, all unit `η` and every discrete Green's function
`𝒢` of `(k₀, η)` (`a_D(v, 𝒢) = η · ∇v(ξ_{k₀})` for all `v ∈ V_h⁰`), and the quadrature weights
`ω_k` are positive, as in the paper's setting. -/
theorem green_stability {d : ℕ} (D : Discretization d) (hω : ∀ k, 0 < D.ω k)
    (hθ : ∀ k, 0 < D.θ k)
    (Dk : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hD : ∀ k, IsPosDef (Dk k)) {Γ : ℝ}
    (hG : ∀ k₀ η, ‖η‖ = 1 → ∀ g, D.IsGreen Dk k₀ η g → D.gradL1 g ≤ Γ) :
    D.GradStabBound (fun k v => D.ω k / D.θ k * inner ℝ (Dk k v) v)
      (Real.sqrt D.rθ * (⨆ k, ‖Dk k‖) * Γ) :=
  Discretization.green_stability_main hω hθ Dk hD hG

/-- **Theorem `t:mesh2d`: higher dimensions.** Let `d ≥ 2`, let `V_h⁰ ≠ {0}` (`m ≥ 1`), let every
`q*_k` lie in a compact set `R` of regular gradients with the constants of Theorem `t:endpath`, let
`r_θ ≤ r`, and let (e:green) hold with `C_G` for `D*_k = ∇²ℰ(q*_k)`. Then the constants `Λ*` and
`Λ₀` and the threshold `μ₁` of Theorem `t:endpath` satisfy `Λ* ≤ r_θ^{1/2} C_G log n`,
`Λ₀ ≤ √2 r_θ^{1/2} C_G log n` and `μ₁ ≥ c₀ ω_θ / (2 r_θ C_G² log² n)` (the Lean states the first and
the third; the second follows from Lemma `l:limitreg` and `Λ* ≥ 1`). Algorithm `alg:refine`, started
with the radius `1/4` from a strictly feasible point with a prescribed value `μ₀ ≤ μ₁` and a
tolerance `ε ≤ 5 ϑ̄ μ₀ / 4`, returns a pair with a duality gap of at most `ε` after at most
`C log² n · L + Γ` iterations of Algorithm `alg:main`, where `L = log(5 ϑ̄ μ₀ / (4ε)) ≤
log(c₀ ϑ₀ |Ω| / ε)`, `Γ = max(1, ⌈log₄(150 Λ̄²)⌉)` with `Λ̄ = 1 + (3/2) Λ*` is the number of calls of
Algorithm `alg:main` in Theorem `t:main` (c), and `C` depends only on `r`, `C_G` and `ϑ₀` (it is
chosen before the constants of Theorem `t:endpath`, which enter only `c₀`, hence `μ₁`). Here
`|Ω| = ∑_k ω_k`. The discretization is any one with positive weights: the elements, their degree,
the quadrature rule and the geometry of the mesh (a convex polytope, a shape regular quasi-uniform
simplicial mesh) enter only through (e:green), which is a hypothesis. -/
theorem higher_dimensions {d : ℕ} (hd : 2 ≤ d) (r CG ϑ0 : ℝ) :
    ∃ C : ℝ, ∀ δ μbar L1 L2 lam L3 : ℝ, ∃ c₀ > 0, ∀ (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
      (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (R : Set (EuclideanSpace ℝ (Fin d))),
      IsCompact R → EndConstants K0 F0 R δ μbar L1 L2 lam L3 →
      ∀ D : Discretization d, (D.toConic K0 F0 ϑ0).Standing → 0 < D.m →
      (∀ k, 0 < D.ω k) → D.rθ ≤ r →
      ∀ xs, (D.toConic K0 F0 ϑ0).IsSolution xs → (∀ k, D.nodalGrad xs k ∈ R) →
      D.GreenBound (fun k => hessOp (energy K0) (D.nodalGrad xs k)) CG →
      let Λs := D.gradStab (D.wStar K0 xs)
      let μ₁ := c₀ * D.ωθ / (Λs * (1 + Λs))
      D.GradStabBound (D.wStar K0 xs) (Real.sqrt D.rθ * CG * Real.log D.n) ∧
      c₀ * D.ωθ / (2 * D.rθ * CG ^ 2 * Real.log D.n ^ 2) ≤ μ₁ ∧
      ∀ (x₀ : D.Var) (μ₀ βc ε : ℝ) (V : ℕ → Submodule ℝ D.Var) (J : ℕ) (A : Set ℝ),
        (D.toConic K0 F0 ϑ0).Interior x₀ → 0 < μ₀ → μ₀ ≤ μ₁ → IsHierarchy V J → 0 < βc →
        0 < ε → 4 * ε ≤ 5 * (D.toConic K0 F0 ϑ0).ϑbar * μ₀ → A ⊆ Set.Ioo 0 1 →
        (∀ η > 0, {α ∈ A | η < α}.Finite) →
        let L := Real.log (5 * (D.toConic K0 F0 ϑ0).ϑbar * μ₀ / (4 * ε))
        let Γ : ℕ := max 1 ⌈Real.logb 4 (150 * (1 + 3 / 2 * Λs) ^ 2)⌉₊
        (∀ c i r t, (D.toConic K0 F0 ϑ0).Alg3Reach V J βc (1 / 4) μ₀ ε A x₀ c i r t →
          (i : ℝ) ≤ C * Real.log D.n ^ 2 * L + Γ) ∧
        (∃ c i r t, (D.toConic K0 F0 ϑ0).Alg3Reach V J βc (1 / 4) μ₀ ε A x₀ c i r t ∧
          (D.toConic K0 F0 ϑ0).gap t.cur.x t.cur.l ≤ ε) ∧
        L ≤ Real.log (c₀ * ϑ0 * (∑ k, D.ω k) / ε) :=
  higher_dimensions_main hd r CG ϑ0

/-! ### The bound is attained (Section `s:sharp`) -/

/-- **Theorem `t:sharp`: the bound is attained.** The Laplacian `ℰ(q) = q²` on `Ω = (0, 1)` with `f
= 0`, `y₋ = 0` and `y₊ = 1`, with the cone `K₂` and the barrier `F₀(s, t, q) = -log(st - q²) - ½ log
s - ½ log t`, `ϑ₀ = 3`, discretized with the vertex rule and the uniform weights `θ_k = 1/n` on the
mesh whose first element has the length `0 < ℓ ≤ ½` and whose other `K = m - 1` elements have the
length `(1 - ℓ)/K`. Let `μ₀ > 0`, `Kℓ ≥ 8 + 5μ₀`, `δ = μ₀/(19 + 12 μ₀)` and `L = log(15 μ₀/(4ε))`.
(a) Assumption `a:standing` holds, (P) has a solution, `Λ* = 1 - ℓ + (Kℓ(1 - ℓ))^{1/2}`, and
`(8/15) Λ* ≤ Λ_∞(u(μ)) ≤ 1 + (15/8) Λ*` for every `μ > 0`.  For `ℓ = Φ²/K`, `Φ ≥ 0`,
`Φ/√2 ≤ Λ* ≤ 1 + Φ`, so that `Λ*`, and with it `Λ₀ ∈ [Λ*, 1 + Λ*]`, is of the order of `Φ`.
(b) Let `η = δ(Λ* - 1)/√μ₀ - 1 ≥ 0`. Algorithm `alg:main`, run from the output of Algorithm
`alg:start` at `μ₀` (along any stages that end at `μ₀`) with the radius `β = 1/(150 Λ̄²)` of Theorem
`t:main`, where `Λ̄ = 1 + (15/8) Λ*`, and a finite set `A ⊆ (0, 1)` with an element at most `β/√3`,
as in Theorem `t:main` (a), makes at least `(η/56) max(η, L - 3/2) = δ²Λ*²/(56 μ₀) + O(Λ*) = δ²(1 -
ℓ) Φ²/(56 μ₀) + O(Φ)` (the paper writes the first expansion in `Λ₀`, as `δ²Λ₀²/(56 μ₀) + O(Λ₀)`,
with `Λ*² = Λ₀² + O(1)`; the Lean states it in `Λ*`) iterations before it returns if `ε ≤ δ/4`, and
so does Algorithm `alg:refine`, started with any radius `0 < β₀ ≤ 1/4` and any set `A ⊆ (0, 1)`,
counting the iterations of all its calls of Algorithm `alg:main`, if `ε ≤ ℓδ²/4`. For fixed `μ₀` and
`ε`, the term `O(Λ*)` is for `Λ* → ∞` (the bound, as a function of `Λ*`, minus `δ²Λ*²/(56 μ₀)` is
`O(Λ*)` at infinity), and the last equality holds for `ℓ = Φ²/K`, as in (a), as `Φ → ∞`, uniformly
in `ℓ`. The upper bounds of the remark after the theorem, Theorem `t:main` applied with (a), are
`Sharp.alg1_upper` and `Sharp.alg3_upper`. -/
theorem bound_attained (T : Mesh1) (ℓ : ℝ) (hT : Sharp.IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2)
    (μ₀ : ℝ) (hμ₀ : 0 < μ₀) (hKℓ : 8 + 5 * μ₀ ≤ T.K * ℓ) :
    let D := T.disc (fun _ => 0) 0 1 (fun _ => 1 / (2 * ((T.K : ℝ) + 1)))
    let P := D.toConic Sharp.K2 Sharp.F2 3
    let Λs : ℝ := 1 - ℓ + Real.sqrt (T.K * ℓ * (1 - ℓ))
    let Λbar : ℝ := 1 + 15 / 8 * Λs
    let δ : ℝ := μ₀ / (19 + 12 * μ₀)
    (P.Standing ∧ (∃ xs, P.IsSolution xs) ∧
      (∀ xs, P.IsSolution xs → D.gradStab (D.wStar Sharp.K2 xs) = Λs) ∧
      (∀ μ, 0 < μ → ∀ x, P.IsCentral μ x →
        8 / 15 * Λs ≤ P.stab (P.u x) ∧ P.stab (P.u x) ≤ 1 + 15 / 8 * Λs) ∧
      ∀ Φ : ℝ, 0 ≤ Φ → T.K * ℓ = Φ ^ 2 → Φ / Real.sqrt 2 ≤ Λs ∧ Λs ≤ 1 + Φ) ∧
    ∀ ε, 0 < ε →
      let L := Real.log (15 * μ₀ / (4 * ε))
      let η := δ * (Λs - 1) / Real.sqrt μ₀ - 1
      let β := 1 / (150 * Λbar ^ 2)
      (0 ≤ η →
        (ε ≤ δ / 4 →
          ∀ (x₀ : D.Var) (V : ℕ → Submodule ℝ D.Var) (J : ℕ) (βc : ℝ) (m : ℕ) (s₀ : P.State)
            (A : Set ℝ), P.Interior x₀ → IsHierarchy V J → 0 < βc → βc ≤ β →
            P.Alg2AnyOut V J βc β μ₀ x₀ m s₀ → A.Finite → A ⊆ Set.Ioo 0 1 →
            (∃ α ∈ A, α ≤ β / Real.sqrt 3) →
          ∀ j s, P.Reach β ε A s₀ j s → P.gap s.x s.l ≤ ε → η / 56 * max η (L - 3 / 2) ≤ j) ∧
        (ε ≤ ℓ * δ ^ 2 / 4 →
          ∀ (β₀ : ℝ) (x₀ : D.Var) (V : ℕ → Submodule ℝ D.Var) (J : ℕ) (βc : ℝ) (A : Set ℝ),
          0 < β₀ → β₀ ≤ 1 / 4 → P.Interior x₀ → IsHierarchy V J → 0 < βc → A ⊆ Set.Ioo 0 1 →
          ∀ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t → P.gap t.cur.x t.cur.l ≤ ε →
            η / 56 * max η (L - 3 / 2) ≤ i)) ∧
      (fun Λ : ℝ => (δ * (Λ - 1) / Real.sqrt μ₀ - 1) / 56 *
          max (δ * (Λ - 1) / Real.sqrt μ₀ - 1) (L - 3 / 2) - δ ^ 2 / (56 * μ₀) * Λ ^ 2)
        =O[atTop] (fun Λ : ℝ => Λ) ∧
      ∃ C Φ₀ : ℝ, ∀ Φ ℓ' : ℝ, Φ₀ ≤ Φ → 0 < ℓ' → ℓ' ≤ 1 / 2 →
        let Λ' : ℝ := 1 - ℓ' + Φ * Real.sqrt (1 - ℓ')
        let η' : ℝ := δ * (Λ' - 1) / Real.sqrt μ₀ - 1
        |η' / 56 * max η' (L - 3 / 2) - δ ^ 2 * (1 - ℓ') / (56 * μ₀) * Φ ^ 2| ≤ C * Φ := by
  intro D P Λs Λbar δ
  have hKℓ8 : 8 ≤ T.K * ℓ := by linarith
  refine ⟨⟨Sharp.standing T, ⟨_, Sharp.isSolution_xsol hT⟩,
    fun xs _ => Sharp.lamStar_eq hT hℓ hKℓ8 xs,
    fun μ hμ x hx => Sharp.stab_bounds hT hℓ hKℓ8 hμ hx,
    fun Φ hΦ hKΦ => Sharp.lamS_phi hT.ℓ_pos hℓ hΦ hKΦ⟩,
    fun ε hε => ⟨fun hη => ⟨fun hεδ x₀ V J βc m s₀ A hx₀ hV hβc hβcβ hs₀ hA hA01 hAsmall j s hs
          hgap =>
        Sharp.alg1_lower_b hT hℓ hμ₀ hKℓ hε hεδ hη hx₀ rfl hβc hβcβ hV hs₀ hA hA01 hAsmall j s hs
          hgap,
      fun hεδ β₀ x₀ V J βc A hβ₀ hβ₀4 hx₀ hV hβc hA01 c i r t ht hgap =>
        Sharp.alg3_lower hT hℓ hμ₀ hKℓ hε hεδ hη hx₀ hβ₀ hβ₀4 hβc hV hA01 c i r t ht hgap⟩,
      Sharp.lower_expansion hμ₀ (by positivity),
      ⟨_, _, fun Φ ℓ' hΦ hℓ0 hℓ1 => Sharp.lower_expansion_phi hμ₀ (by positivity) hℓ0 hℓ1 hΦ⟩⟩⟩

end IPM
