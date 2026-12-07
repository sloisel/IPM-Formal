module

public import Formal.Defs.Variational

/-!
# Meshes (Section `s:mesh`)

The one-dimensional discretization of Section `s:mesh1d`, continuous piecewise linear elements with
the vertex rule on a partition of an interval, the nodal bilinear form and discrete Green's function
of Section `s:mesh2d`, and the family of problems of Section `s:sharp`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

/-! ### One dimension (Section `s:mesh1d`) -/

/-- A partition of the interval `[v 0, v (K + 1)]` into the `K + 1` elements
`e = (v e, v (e + 1))`, by strictly increasing vertices. -/
structure Mesh1 where
  /-- The number of interior vertices. -/
  K : ℕ
  /-- The vertices. -/
  v : Fin (K + 2) → ℝ
  /-- The vertices increase. -/
  mono : StrictMono v

namespace Mesh1

variable (T : Mesh1)

/-- The length `|e|` of the element `e`. -/
def len (e : Fin (T.K + 1)) : ℝ := T.v e.succ - T.v e.castSucc

/-- The element of the node `k`: the vertex rule puts two nodes on every element. -/
def elemOf (k : Fin (2 * (T.K + 1))) : Fin (T.K + 1) := ⟨k / 2, by omega⟩

/-- The vertex at the node `k`: the left end of its element for even `k`, the right end for
odd `k`. -/
def vert (k : Fin (2 * (T.K + 1))) : Fin (T.K + 2) :=
  if (k : ℕ) % 2 = 0 then (T.elemOf k).castSucc else (T.elemOf k).succ

/-- The value at the vertex `i` of the function of `V_h⁰` with the interior vertex values `z`:
the functions of `V_h⁰` vanish at both ends. -/
def vval (i : Fin (T.K + 2)) : EuclideanSpace ℝ (Fin T.K) →L[ℝ] ℝ :=
  if h : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ T.K then EuclideanSpace.proj (⟨i - 1, by omega⟩ : Fin T.K)
  else 0

/-- The values of the boundary data `y_h^∂` at the vertices: `y₋` and `y₊` at the ends, `0`
inside. -/
def bval (yl yr : ℝ) (i : Fin (T.K + 2)) : ℝ :=
  if (i : ℕ) = 0 then yl else if (i : ℕ) = T.K + 1 then yr else 0

/-- The constant gradient on the element `e` of the function of `V_h⁰` with the interior vertex
values `z`. -/
def slope (e : Fin (T.K + 1)) : EuclideanSpace ℝ (Fin T.K) →L[ℝ] ℝ :=
  (T.len e)⁻¹ • (T.vval e.succ - T.vval e.castSucc)

/-- The constant gradient of the boundary data on the element `e`. -/
def bslope (yl yr : ℝ) (e : Fin (T.K + 1)) : ℝ :=
  (T.bval yl yr e.succ - T.bval yl yr e.castSucc) / T.len e

/-- The vertex-rule discretization on this mesh of `min ∫ (ℰ(y') + f y)` with `y = y₋` at the
left end and `y = y₊` at the right end (Section `s:mesh1d`): two nodes of weight `|e| / 2` on every
element, at its endpoints, and the averaging weight `θ e` at both nodes of the element `e`. -/
@[reducible] def disc (f : ℝ → ℝ) (yl yr : ℝ) (θe : Fin (T.K + 1) → ℝ) : Discretization 1 where
  m := T.K
  n := 2 * (T.K + 1)
  grad k := (T.slope (T.elemOf k)).smulRight (EuclideanSpace.single 0 1)
  gradBd k := EuclideanSpace.single 0 (T.bslope yl yr (T.elemOf k))
  load := ∑ k : Fin (2 * (T.K + 1)),
    (T.len (T.elemOf k) / 2 * f (T.v (T.vert k))) • T.vval (T.vert k)
  ω k := T.len (T.elemOf k) / 2
  θ k := θe (T.elemOf k)

end Mesh1

/-- The integrand `ℰ` of a one-dimensional problem, as a function on `ℝ`. -/
def energy1 (K0 : Set (EuclideanSpace ℝ (Fin (1 + 2)))) (r : ℝ) : ℝ :=
  energy K0 (EuclideanSpace.single 0 r)

/-- The one-dimensional problem `min ∫_{ξ₋}^{ξ₊} (ℰ(y') + f y)` with `y(ξ₋) = y₋`, `y(ξ₊) = y₊`
is *regular* (Section `s:mesh1d`), with the interval `R`: its minimizer `y*` over the continuously
differentiable functions with these boundary values is continuously differentiable, with `y*'`
in the interior of `R`. -/
def IsRegular1 (E1 f : ℝ → ℝ) (ξl ξr yl yr : ℝ) (R : Set ℝ) : Prop :=
  ∃ ys : ℝ → ℝ, ContDiffOn ℝ 1 ys (Set.Icc ξl ξr) ∧ ys ξl = yl ∧ ys ξr = yr ∧
    (∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Set.Icc ξl ξr) → y ξl = yl → y ξr = yr →
      ∫ t in ξl..ξr, (E1 (derivWithin ys (Set.Icc ξl ξr) t) + f t * ys t) ≤
        ∫ t in ξl..ξr, (E1 (derivWithin y (Set.Icc ξl ξr) t) + f t * y t)) ∧
    ∀ t ∈ Set.Icc ξl ξr, derivWithin ys (Set.Icc ξl ξr) t ∈ interior R

/-! ### Higher dimensions (Section `s:mesh2d`) -/

namespace Discretization

variable {d : ℕ} (D : Discretization d)

/-- The bilinear form `a_D(v, w) = ∑_k ω_k ∇v(ξ_k) · D_k ∇w(ξ_k)` for coefficients `D_k`, one per
node. -/
def aForm (Dk : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v w : EuclideanSpace ℝ (Fin D.m)) : ℝ :=
  ∑ k, D.ω k * inner ℝ (D.grad k v) (Dk k (D.grad k w))

/-- `g` is the discrete Green's function `𝒢` of the node `k₀` and the direction `η`:
`a_D(v, 𝒢) = η · ∇v(ξ_{k₀})` for all `v ∈ V_h⁰`. -/
def IsGreen (Dk : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (k₀ : Fin D.n) (η : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin D.m)) : Prop :=
  ∀ v, D.aForm Dk v g = inner ℝ η (D.grad k₀ v)

/-- `‖∇g‖_{1,h} = ∑_k ω_k |∇g(ξ_k)|`. -/
def gradL1 (g : EuclideanSpace ℝ (Fin D.m)) : ℝ := ∑ k, D.ω k * ‖D.grad k g‖

/-- The bound (e:green): `max_k ‖D_k‖ ‖∇𝒢‖_{1,h} ≤ C_G log n` for all `k₀` and `η`, `|η| = 1`. -/
def GreenBound (Dk : Fin D.n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (CG : ℝ) : Prop :=
  ∀ k₀ η, ‖η‖ = 1 → ∀ g, D.IsGreen Dk k₀ η g → (⨆ k, ‖Dk k‖) * D.gradL1 g ≤ CG * Real.log D.n

end Discretization

/-! ### The family of Section `s:sharp` -/

namespace Sharp

/-- The cone `K₂ = {(s, t, q) : s ≥ 0, t ≥ 0, st ≥ q²}` of Section `s:problem` at `p = 2`, in the
node space `ℝ × ℝ × ℝ¹`. -/
def K2 : Set (EuclideanSpace ℝ (Fin (1 + 2))) := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 2 ^ 2 ≤ v 0 * v 1}

/-- The barrier `F₀(s, t, q) = -log(st - q²) - ½ log s - ½ log t` of `K₂` (Section `s:problem`,
`p = 2`). -/
def F2 (v : EuclideanSpace ℝ (Fin (1 + 2))) : ℝ :=
  -Real.log (v 0 * v 1 - v 2 ^ 2) - Real.log (v 0) / 2 - Real.log (v 1) / 2

/-- The meshes of Section `s:sharp`: the interval `(0, 1)` cut into a first element of length `ℓ`
and `K ≥ 1` further elements of length `(1 - ℓ)/K`. -/
structure IsSharpMesh (T : Mesh1) (ℓ : ℝ) : Prop where
  one_le : 1 ≤ T.K
  left : T.v 0 = 0
  len_zero : T.len 0 = ℓ
  len_ne_zero : ∀ e : Fin (T.K + 1), e ≠ 0 → T.len e = (1 - ℓ) / T.K

end Sharp

end IPM
