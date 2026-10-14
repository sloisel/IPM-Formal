module

public import Formal.Defs.Barriers

/-!
# Facts on barriers (Theorem 2.1)

The standard facts on logarithmically homogeneous self-concordant barriers that the paper uses,
from Nesterov and Nemirovskii and from Nesterov's lectures.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace IPM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {K : Set E} {F : E → ℝ} {ϑ : ℝ}

/-- **Theorem 2.1 (a): the Dikin ellipsoid.**  If `‖v‖_u = r < 1`, then `u + v ∈ int K` and
`(1 - r)² ∇²F(u) ⪯ ∇²F(u + v) ⪯ (1 - r)⁻² ∇²F(u)`; consequently the local norms and the dual
local norms at `u + v` are within the factors `1 - r` and `(1 - r)⁻¹` of those at `u`. -/
theorem barrier_dikin (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u v : E}
    (hu : u ∈ interior K) (hv : localNorm F u v < 1) :
    u + v ∈ interior K ∧
      (∀ z, (1 - localNorm F u v) ^ 2 * hess F u z ≤ hess F (u + v) z ∧
        hess F (u + v) z ≤ hess F u z / (1 - localNorm F u v) ^ 2) ∧
      (∀ z, (1 - localNorm F u v) * localNorm F u z ≤ localNorm F (u + v) z ∧
        localNorm F (u + v) z ≤ localNorm F u z / (1 - localNorm F u v)) ∧
      ∀ w, (1 - localNorm F u v) * dualLocalNorm F u w ≤ dualLocalNorm F (u + v) w ∧
        dualLocalNorm F (u + v) w ≤ dualLocalNorm F u w / (1 - localNorm F u v) := by
  sorry

/-- **Theorem 2.1 (b): logarithmic homogeneity.**  `∇²F(u) u = -∇F(u)` and `⟨∇F(u), u⟩ = -ϑ`;
consequently `‖∇F(u)‖*_u = ‖u‖_u = √ϑ`. -/
theorem barrier_homogeneity (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u : E}
    (hu : u ∈ interior K) :
    hessOp F u u = -gradient F u ∧ inner ℝ (gradient F u) u = -ϑ ∧
      dualLocalNorm F u (gradient F u) = Real.sqrt ϑ ∧ localNorm F u u = Real.sqrt ϑ := by
  sorry

/-- **Theorem 2.1 (c): the dual cone.**  `-∇F(u) ∈ int K*`, and every `w` with
`‖w + ∇F(u)‖*_u < 1` lies in `int K*`. -/
theorem barrier_dual_interior (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u : E}
    (hu : u ∈ interior K) :
    -gradient F u ∈ interior (dualCone K) ∧
      ∀ w, dualLocalNorm F u (w + gradient F u) < 1 → w ∈ interior (dualCone K) := by
  sorry

/-- **Theorem 2.1 (d): the gradient remainder.**  If `‖v‖_u = r < 1`, then
`‖∇F(u + v) - ∇F(u) - ∇²F(u) v‖*_u ≤ r² / (1 - r)`. -/
theorem barrier_gradient_remainder (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u v : E}
    (hu : u ∈ interior K) (hv : localNorm F u v < 1) :
    dualLocalNorm F u (gradient F (u + v) - gradient F u - hessOp F u v) ≤
      localNorm F u v ^ 2 / (1 - localNorm F u v) := by
  sorry

/-- **Theorem 2.1 (e): the values.**  If `‖v‖_u = r < 1`, then
`F(u + v) ≤ F(u) + ⟨∇F(u), v⟩ + ϖ_*(r)`; and if `u + v ∈ int K`, with `r = ‖v‖_u` of any size, then
`F(u + v) ≥ F(u) + ⟨∇F(u), v⟩ + ϖ(r)`. -/
theorem barrier_value_bounds (hK : IsRegularCone K) (hF : IsLHSCBarrier K F ϑ) {u v : E}
    (hu : u ∈ interior K) :
    (localNorm F u v < 1 →
      F (u + v) ≤ F u + inner ℝ (gradient F u) v + varpiStar (localNorm F u v)) ∧
      (u + v ∈ interior K →
        F u + inner ℝ (gradient F u) v + varpi (localNorm F u v) ≤ F (u + v)) := by
  sorry

/-- **Theorem 2.1 (e), the bound on `ϖ_*`:** `ϖ_*(r) ≤ r²/2 + r³/(3(1 - r))` for `0 ≤ r < 1`. -/
theorem varpiStar_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    varpiStar r ≤ r ^ 2 / 2 + r ^ 3 / (3 * (1 - r)) := by
  sorry

end IPM
