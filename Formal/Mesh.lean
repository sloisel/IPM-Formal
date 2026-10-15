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
# Dependence on the mesh (Section 7)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

/-! ### One dimension (Section 7.1) -/

/-- **Proposition 7.1: one dimension.**  On a partition of an interval into `m` elements of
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

/-- **Lemma 7.2: discrete gradients.**  If the problem `min ∫ (ℰ(y') + f y)` on `(ξ₋, ξ₊)` with
`y(ξ±) = y±` is regular, with the compact interval `R` of regular gradients, `ℰ` strictly convex
and superlinear and `f` continuous, there is `h₀ > 0` such that the constant gradient `ζ_e` of the
discrete solution lies in `R` on every element of every mesh with `max_e |e| ≤ h₀`. -/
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

/-- **Theorem 7.3: one dimension.**  In the setting of Lemma 7.2, let `h₀ > 0` be such that the
discrete gradients lie in `R` when `max_e |e| ≤ h₀`, and `κ_θ = max_k (ω_k / θ_k) / |Ω|`.
(a) `Λ* ≤ √2 (1 + κ_θ^{1/2} max_R ℰ'' / min_R ℰ'')`.
(b) The threshold of Theorem 6.5 satisfies
`μ₁ = c₀ ω_θ / (Λ*(1 + Λ*)) ≥ c₀ ω_θ / (4 (1 + κ_θ^{1/2} max_R ℰ'' / min_R ℰ'')²)`.
(c) If `r_θ ≤ r₀` and `μ₀ ≤ μ₊ ω_θ`, then (23) holds with a constant `Λ̄` that depends only on
`ℰ`, `F₀`, `f`, `Ω`, `y₋`, `y₊`, `r₀` and `μ₊`, and `ϑ̄ μ₀ ≤ ϑ₀ μ₊ |Ω|`, so that the bound of
Theorem 4.11 does not depend on the number of elements.
(b) assumes an interior vertex (`K ≥ 1`), as the paper does when it uses `Λ* ≥ 1`: with one
element `V_h⁰ = 0`, `Λ* = 0`. -/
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

/-! ### Higher dimensions (Section 7.2) -/

/-- **Lemma 7.4: stability from the Green's function.**  For the weights
`W_k = (ω_k / θ_k) D_τ` at the nodes `k` of every element `τ`,
`Λ_{∞,𝒬}(W) ≤ r_θ^{1/2} max_τ ‖D_τ‖ max_{τ₀, η} ‖∇𝒢‖_{L¹(Ω)}`; here `Γ` bounds `‖∇𝒢‖_{L¹(Ω)}` for
all `τ₀` and all unit `η`. -/
theorem green_stability {d : ℕ} (ED : ElemDisc d) (hED : ED.IsVertexRule) (hθ : ∀ k, 0 < ED.θ k)
    (Dτ : Fin ED.nel → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hD : ∀ τ, IsPosDef (Dτ τ)) {Γ : ℝ}
    (hG : ∀ τ₀ η, ‖η‖ = 1 → ∀ g, ED.IsGreen Dτ τ₀ η g → ED.gradL1 g ≤ Γ) :
    ED.GradStabBound (fun k v => ED.ω k / ED.θ k * inner ℝ (Dτ (ED.elem k) v) v)
      (Real.sqrt ED.rθ * (⨆ τ, ‖Dτ τ‖) * Γ) :=
  ED.green_stability_main hED hθ Dτ hD hG

/-- **Theorem 7.5: higher dimensions.**  Let `d ≥ 2`, let every `q*_k` lie in a compact set `R`
of regular gradients with the constants of Theorem 6.5, let `r_θ ≤ r`, and let (30) hold with
`C_G` for `D*_τ = ∇²ℰ(∇y*_h|_τ)`.  Then the limit and the threshold of Theorem 6.5 satisfy
`Λ* ≤ r_θ^{1/2} C_G log n` and `μ₁ ≥ c₀ ω_θ / (2 r_θ C_G² log² n)`.  Algorithm 3, started with the
radius `1/4` from a strictly feasible point with a prescribed value `μ₀ ≤ μ₁` and a tolerance
`ε ≤ 5 ϑ̄ μ₀ / 4`, returns a pair with a duality gap of at most `ε` after at most
`C log² n · L + Γ` iterations of Algorithm 1, where
`L = log(5 ϑ̄ μ₀ / (4ε)) ≤ log(c₀ ϑ₀ |Ω| / ε)`, `Γ = max(1, ⌈log₄(150 Λ̄²)⌉)` with
`Λ̄ = 1 + (3/2) Λ*` is the number of calls of Algorithm 1 in Theorem 4.11 (c), and `C` depends
only on `r`, `C_G`, `ϑ₀` and the constants of Theorem 6.5.  Here `|Ω| = ∑_k ω_k`, the rule
integrating constants exactly.  The geometry of the mesh (a convex polytope, a shape regular
quasi-uniform simplicial mesh) enters only through (30), which is a hypothesis.  The space `V_h⁰`
is not trivial (`m ≥ 1`), as the paper assumes when it uses `Λ* ≥ 1`: without an interior
vertex, `𝒬 = 0` and `Λ* = 0`. -/
theorem higher_dimensions {d : ℕ} (hd : 2 ≤ d) (δ μbar L1 L2 lam L3 r CG ϑ0 : ℝ) :
    ∃ c₀ > 0, ∃ C : ℝ, ∀ (K0 : Set (EuclideanSpace ℝ (Fin (d + 2))))
      (F0 : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) (R : Set (EuclideanSpace ℝ (Fin d))),
      IsCompact R → EndConstants K0 F0 R δ μbar L1 L2 lam L3 →
      ∀ ED : ElemDisc d, ED.IsVertexRule → (ED.toConic K0 F0 ϑ0).Standing → 0 < ED.m →
      (∀ k, 0 < ED.ω k) → ED.rθ ≤ r →
      ∀ xs, (ED.toConic K0 F0 ϑ0).IsSolution xs → (∀ k, ED.nodalGrad xs k ∈ R) →
      ED.GreenBound (fun τ => hessOp (energy K0) (ED.elemGrad xs τ)) CG →
      let Λs := ED.gradStab (ED.wStar K0 xs)
      let μ₁ := c₀ * ED.ωθ / (Λs * (1 + Λs))
      ED.GradStabBound (ED.wStar K0 xs) (Real.sqrt ED.rθ * CG * Real.log ED.n) ∧
      c₀ * ED.ωθ / (2 * ED.rθ * CG ^ 2 * Real.log ED.n ^ 2) ≤ μ₁ ∧
      ∀ (x₀ : ED.Var) (μ₀ βc ε : ℝ) (V : ℕ → Submodule ℝ ED.Var) (J : ℕ) (A : Set ℝ),
        (ED.toConic K0 F0 ϑ0).Interior x₀ → 0 < μ₀ → μ₀ ≤ μ₁ → IsHierarchy V J → 0 < βc →
        0 < ε → 4 * ε ≤ 5 * (ED.toConic K0 F0 ϑ0).ϑbar * μ₀ → A ⊆ Set.Ioo 0 1 →
        (∀ η > 0, {α ∈ A | η < α}.Finite) →
        let L := Real.log (5 * (ED.toConic K0 F0 ϑ0).ϑbar * μ₀ / (4 * ε))
        let Γ : ℕ := max 1 ⌈Real.logb 4 (150 * (1 + 3 / 2 * Λs) ^ 2)⌉₊
        (∀ c i r t, (ED.toConic K0 F0 ϑ0).Alg3Reach V J βc (1 / 4) μ₀ ε A x₀ c i r t →
          (i : ℝ) ≤ C * Real.log ED.n ^ 2 * L + Γ) ∧
        (∃ c i r t, (ED.toConic K0 F0 ϑ0).Alg3Reach V J βc (1 / 4) μ₀ ε A x₀ c i r t ∧
          (ED.toConic K0 F0 ϑ0).gap t.cur.x t.cur.l ≤ ε) ∧
        L ≤ Real.log (c₀ * ϑ0 * (∑ k, ED.ω k) / ε) :=
  ElemDisc.higher_dimensions_main hd δ μbar L1 L2 lam L3 r CG ϑ0

/-! ### The bound is attained (Section 7.3) -/

/-- **Theorem 7.6: the bound is attained.**  The Laplacian `ℰ(q) = q²` on `Ω = (0, 1)` with `f = 0`,
`y₋ = 0` and `y₊ = 1`, with the cone `K₂` and the barrier
`F₀(s, t, q) = -log(st - q²) - ½ log s - ½ log t`, `ϑ₀ = 3`, discretized with the vertex rule and
the uniform weights `θ_k = 1/n` on the mesh whose first element has the length `0 < ℓ ≤ ½` and
whose other `k = K` elements have the length `(1 - ℓ)/k`.  Let `μ₀ > 0`, `kℓ ≥ 8 + 5μ₀`,
`δ = μ₀/(19 + 12 μ₀)` and `L = log(15 μ₀/(4ε))`.
(a) Assumption 2.2 holds, (P) has a solution, `Λ* = 1 - ℓ + (kℓ(1 - ℓ))^{1/2}`, and
`(8/15) Λ* ≤ Λ_∞(u(μ)) ≤ 1 + (15/8) Λ*` for every `μ > 0`.  For `ℓ = ½ k^{2γ-1}` with
`0 < γ ≤ ½`, `½ k^γ ≤ Λ* ≤ 1 + k^γ`.
(b) Let `Λ̄ = 1 + (15/8) Λ*` and `ε ≤ 15 μ₀/4`.  Algorithm 1, run from the output of Algorithm 2 at
`μ₀` with the radius `β = 1/(150 Λ̄²)` and a finite set `A ⊆ (0, 1)` whose smallest element is
`β/√3`, never fails and returns a pair with a duality gap of at most `ε` after at most
`2150 Λ*² L + 1` iterations; Algorithm 3, started with the radius `1/4`, returns such a pair after
at most `11 500 Λ*² L + Γ` iterations of Algorithm 1, where `Γ = max(1, ⌈log₄(150 Λ̄²)⌉)` is the
`Γ` of Theorem 4.11 (c).
(c) Let `ε ≤ ℓδ²/4` and `0 < β ≤ 1/4`.  If Algorithm 1, run from the output of Algorithm 2 at `μ₀`
with the radius `β` and a set `A ⊆ (0, 1)`, returns, then it has made at least
`(1/(4√β))(δ(Λ* - 1)/√μ₀ - 1)` and at least `((1 - 2√β)/(2√β))(L - 3/2)` iterations, at the radius
of (b) at least `5 Λ* (δ(Λ* - 1)/√μ₀ - 1)` and `10 Λ* (L - 3/2)`.  Algorithm 3, started with any
radius `0 < β ≤ 1/4`, makes at least `(1/56)(δ(Λ* - 1)/√μ₀ - 1)₊²` iterations of Algorithm 1
before it returns.  The lower bounds do not need `A` to be finite. -/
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
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 2 → ℓ = 1 / 2 * (T.K : ℝ) ^ (2 * γ - 1) →
        1 / 2 * (T.K : ℝ) ^ γ ≤ Λs ∧ Λs ≤ 1 + (T.K : ℝ) ^ γ) ∧
    (∀ ε, 0 < ε → 4 * ε ≤ 15 * μ₀ →
      let L := Real.log (15 * μ₀ / (4 * ε))
      let β := 1 / (150 * Λbar ^ 2)
      (∀ (x₀ : D.Var) (V : ℕ → Submodule ℝ D.Var) (J : ℕ) (βc : ℝ) (m : ℕ) (s₀ : P.State)
          (A : Set ℝ), P.Interior x₀ → IsHierarchy V J → 0 < βc → βc ≤ β →
          P.Alg2Out V J βc β μ₀ x₀ m s₀ → A.Finite → A ⊆ Set.Ioo 0 1 →
          β / Real.sqrt 3 ∈ A → (∀ α ∈ A, β / Real.sqrt 3 ≤ α) →
        (∀ j s, P.Reach β ε A s₀ j s →
          (ε < P.gap s.x s.l → ∃ s', P.Step β A s s') ∧ (j : ℝ) ≤ 2150 * Λs ^ 2 * L + 1) ∧
        ∃ j s, P.Reach β ε A s₀ j s ∧ P.gap s.x s.l ≤ ε) ∧
      ∀ (x₀ : D.Var) (V : ℕ → Submodule ℝ D.Var) (J : ℕ) (βc : ℝ) (A : Set ℝ),
        P.Interior x₀ → IsHierarchy V J → 0 < βc → A ⊆ Set.Ioo 0 1 →
        (∀ η > 0, {α ∈ A | η < α}.Finite) →
        let Γ : ℕ := max 1 ⌈Real.logb 4 (150 * Λbar ^ 2)⌉₊
        (∀ c i r t, P.Alg3Reach V J βc (1 / 4) μ₀ ε A x₀ c i r t →
          (i : ℝ) ≤ 11500 * Λs ^ 2 * L + Γ) ∧
        ∃ c i r t, P.Alg3Reach V J βc (1 / 4) μ₀ ε A x₀ c i r t ∧ P.gap t.cur.x t.cur.l ≤ ε) ∧
    ∀ ε, 0 < ε → ε ≤ ℓ * δ ^ 2 / 4 →
      let L := Real.log (15 * μ₀ / (4 * ε))
      let Z := δ * (Λs - 1) / Real.sqrt μ₀ - 1
      (∀ (β : ℝ) (x₀ : D.Var) (V : ℕ → Submodule ℝ D.Var) (J : ℕ) (βc : ℝ) (m : ℕ)
          (s₀ : P.State) (A : Set ℝ), 0 < β → β ≤ 1 / 4 → P.Interior x₀ → IsHierarchy V J →
          0 < βc → βc ≤ β → P.Alg2Out V J βc β μ₀ x₀ m s₀ → A ⊆ Set.Ioo 0 1 →
        ∀ j s, P.Reach β ε A s₀ j s → P.gap s.x s.l ≤ ε →
          1 / (4 * Real.sqrt β) * Z ≤ j ∧
          (1 - 2 * Real.sqrt β) / (2 * Real.sqrt β) * (L - 3 / 2) ≤ j ∧
          (β = 1 / (150 * Λbar ^ 2) → 5 * Λs * Z ≤ j ∧ 10 * Λs * (L - 3 / 2) ≤ j)) ∧
      ∀ (β₀ : ℝ) (x₀ : D.Var) (V : ℕ → Submodule ℝ D.Var) (J : ℕ) (βc : ℝ) (A : Set ℝ),
        0 < β₀ → β₀ ≤ 1 / 4 → P.Interior x₀ → IsHierarchy V J → 0 < βc → A ⊆ Set.Ioo 0 1 →
        ∀ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t → P.gap t.cur.x t.cur.l ≤ ε →
          1 / 56 * max Z 0 ^ 2 ≤ i := by
  intro D P Λs Λbar δ
  have hKℓ8 : 8 ≤ T.K * ℓ := by linarith
  refine ⟨⟨Sharp.standing T, ⟨_, Sharp.isSolution_xsol hT⟩,
    fun xs _ => Sharp.lamStar_eq hT hℓ hKℓ8 xs,
    fun μ hμ x hx => Sharp.stab_bounds hT hℓ hKℓ8 hμ hx, fun γ hγ0 hγ hℓγ => ?_⟩,
    fun ε hε hεμ => ⟨fun x₀ V J βc m s₀ A hx₀ hV hβc hβcβ hs₀ hA hA01 hAmin hAlb =>
      Sharp.alg1_upper hT hℓ hμ₀ hKℓ hε hεμ hx₀ rfl hβc hβcβ hV hs₀ hA hA01 hAmin hAlb,
      fun x₀ V J βc A hx₀ hV hβc hA01 hAfin =>
      Sharp.alg3_upper hT hℓ hμ₀ hKℓ hε hεμ hx₀ hβc hV hA01 hAfin⟩,
    fun ε hε hεδ => ⟨fun β x₀ V J βc m s₀ A _ hβ4 hx₀ hV hβc hβcβ hs₀ hA01 j s hs hgap =>
      ⟨(Sharp.alg1_lower hT hℓ hμ₀ hKℓ hε hεδ hx₀ hβc hβcβ hβ4 hV hs₀ hA01 j s hs hgap).1,
        (Sharp.alg1_lower hT hℓ hμ₀ hKℓ hε hεδ hx₀ hβc hβcβ hβ4 hV hs₀ hA01 j s hs hgap).2,
        fun hβ => Sharp.alg1_lower_b hT hℓ hμ₀ hKℓ hε hεδ hx₀ hβ hβc hβcβ hV hs₀ hA01 j s hs
          hgap⟩,
      fun β₀ x₀ V J βc A hβ₀ hβ₀4 hx₀ hV hβc hA01 c i r t ht hgap =>
      Sharp.alg3_lower hT hℓ hμ₀ hKℓ hεδ hx₀ hβ₀ hβ₀4 hβc hV hA01 c i r t ht hgap⟩⟩
  subst hℓγ
  exact Sharp.lamS_gamma hT.one_le hγ0 hγ

end IPM
