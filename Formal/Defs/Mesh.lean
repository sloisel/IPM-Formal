module

public import Formal.Defs.Variational

/-!
# Meshes (Section `s:mesh`)

The integrand of a one-dimensional problem and the regularity of such a problem (Section
`s:mesh1d`).

The one-dimensional meshes and their vertex-rule discretization (Section `s:mesh1d`), the family of
problems of Section `s:sharp`, and the nodal bilinear form and discrete Green's function of Section
`s:mesh2d`, which the statements of the main theorems use, are in `Formal.Defs.Core`, which this
file imports.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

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

end IPM
