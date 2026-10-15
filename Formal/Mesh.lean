module

public import Formal.Defs.Algorithms
public import Formal.Defs.Mesh
public import Formal.MeshOneDim
public import Formal.Green
public import Formal.MeshHigher
public import Formal.MeshLine
public import Formal.MeshGrad
public import Formal.MeshLineC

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
(c) If `r_θ ≤ r₀` and `μ₀ ≤ μ₊ ω_θ`, then (21) holds with a constant `Λ̄` that depends only on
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
of regular gradients with the constants of Theorem 6.5, let `r_θ ≤ r`, and let (28) hold with
`C_G` for `D*_τ = ∇²ℰ(∇y*_h|_τ)`.  Then the limit and the threshold of Theorem 6.5 satisfy
`Λ* ≤ r_θ^{1/2} C_G log n` and `μ₁ ≥ c₀ ω_θ / (2 r_θ C_G² log² n)`.  Algorithm 3, started with the
radius `1/4` from a strictly feasible point with a prescribed value `μ₀ ≤ μ₁` and a tolerance
`ε ≤ 5 ϑ̄ μ₀ / 4`, returns a pair with a duality gap of at most `ε` after at most
`C log² n · L + Γ` iterations of Algorithm 1, where
`L = log(5 ϑ̄ μ₀ / (4ε)) ≤ log(c₀ ϑ₀ |Ω| / ε)`, `Γ = max(1, ⌈log₄(150 Λ̄²)⌉)` with
`Λ̄ = 1 + (3/2) Λ*` is the number of calls of Algorithm 1 in Theorem 4.11 (c), and `C` depends
only on `r`, `C_G`, `ϑ₀` and the constants of Theorem 6.5.  Here `|Ω| = ∑_k ω_k`, the rule
integrating constants exactly.  The geometry of the mesh (a convex polytope, a shape regular
quasi-uniform simplicial mesh) enters only through (28), which is a hypothesis.  The space `V_h⁰`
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

end IPM
