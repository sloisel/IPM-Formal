module

public import Formal.SolutionPath

/-!
# The limit constants `Λ*` and `Λ₀` (Section `s:apriorigen`)

The curvature form `B_k` as a symmetric bilinear form, its sign on the tangent space `T_k`, the
normal equations and Pythagoras for the projection `𝒫_B`, and the bounds
`max(1, Λ*) ≤ Λ₀ ≤ (1 + Λ*²)^{1/2}` of Theorem `t:layered`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology Set

namespace IPM

/-! ### Maxima over a finite set of nodes -/

section BiSup

variable {n : ℕ} {s : Finset (Fin n)} {f g : Fin n → ℝ}

lemma le_biSup_fin (hf : ∀ k, 0 ≤ f k) {k : Fin n} (hk : k ∈ s) : f k ≤ ⨆ j ∈ s, f j := by
  have h1 : f k ≤ ⨆ (_ : k ∈ s), f k := le_ciSup (f := fun _ : k ∈ s => f k)
    (Set.finite_range _).bddAbove hk
  have h2 : (⨆ (_ : k ∈ s), f k) ≤ ⨆ j, ⨆ (_ : j ∈ s), f j :=
    le_ciSup (f := fun j => ⨆ (_ : j ∈ s), f j) (Set.finite_range _).bddAbove k
  exact h1.trans h2

lemma biSup_fin_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ k ∈ s, f k ≤ c) : (⨆ j ∈ s, f j) ≤ c :=
  Real.iSup_le (fun j => Real.iSup_le (fun hj => h j hj) hc) hc

lemma biSup_fin_nonneg (hf : ∀ k, 0 ≤ f k) : 0 ≤ ⨆ j ∈ s, f j :=
  Real.iSup_nonneg fun j => Real.iSup_nonneg fun _ => hf j

lemma biSup_fin_mono (hg : ∀ k, 0 ≤ g k) (h : ∀ k ∈ s, f k ≤ g k) :
    (⨆ j ∈ s, f j) ≤ ⨆ j ∈ s, g j :=
  Real.iSup_le (fun j => Real.iSup_le (fun hj => (h j hj).trans (le_biSup_fin hg hj))
    (biSup_fin_nonneg hg)) (biSup_fin_nonneg hg)

lemma biSup_fin_mul {c : ℝ} (hc : 0 ≤ c) : (⨆ j ∈ s, c * f j) = c * ⨆ j ∈ s, f j := by
  rw [Real.mul_iSup_of_nonneg hc]
  congr 1
  funext j
  rw [Real.mul_iSup_of_nonneg hc]

lemma biSup_fin_const (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) : (⨆ j ∈ s, c) = c := by
  obtain ⟨k, hk⟩ := hs
  exact le_antisymm (biSup_fin_le hc fun _ _ => le_rfl) (le_biSup_fin (f := fun _ => c)
    (fun _ => hc) hk)

end BiSup

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : ConicProgram X}

/-! ### The curvature form -/

/-- The bilinear curvature form `B_k(v, w) = -τ_k ⟨∇²ρ_k(u*_k) v, w⟩`. -/
def Nondeg.Bb (D : P.Nondeg) (k : Fin P.n) (v w : EuclideanSpace ℝ (Fin (P.N k))) : ℝ :=
  -(D.τ k) * inner ℝ (hessOp (D.ρ k) (P.u D.xs k) v) w

lemma Nondeg.B_eq (D : P.Nondeg) (k : Fin P.n) (v : EuclideanSpace ℝ (Fin (P.N k))) :
    D.B k v = D.Bb k v v := rfl

lemma Nondeg.Bb_add_left (D : P.Nondeg) (k : Fin P.n) (v v' w : EuclideanSpace ℝ (Fin (P.N k))) :
    D.Bb k (v + v') w = D.Bb k v w + D.Bb k v' w := by
  simp only [Nondeg.Bb, map_add, inner_add_left]; ring

lemma Nondeg.Bb_add_right (D : P.Nondeg) (k : Fin P.n) (v w w' : EuclideanSpace ℝ (Fin (P.N k))) :
    D.Bb k v (w + w') = D.Bb k v w + D.Bb k v w' := by
  simp only [Nondeg.Bb, inner_add_right]; ring

lemma Nondeg.Bb_smul_left (D : P.Nondeg) (k : Fin P.n) (c : ℝ) (v w : EuclideanSpace ℝ (Fin (P.N k))) :
    D.Bb k (c • v) w = c * D.Bb k v w := by
  simp only [Nondeg.Bb, map_smul, real_inner_smul_left]; ring

lemma Nondeg.Bb_smul_right (D : P.Nondeg) (k : Fin P.n) (c : ℝ) (v w : EuclideanSpace ℝ (Fin (P.N k))) :
    D.Bb k v (c • w) = c * D.Bb k v w := by
  simp only [Nondeg.Bb, real_inner_smul_right]; ring

lemma Nondeg.Bb_sub_left (D : P.Nondeg) (k : Fin P.n) (v v' w : EuclideanSpace ℝ (Fin (P.N k))) :
    D.Bb k (v - v') w = D.Bb k v w - D.Bb k v' w := by
  simp only [Nondeg.Bb, map_sub, inner_sub_left]; ring

lemma Nondeg.Bb_sub_right (D : P.Nondeg) (k : Fin P.n) (v w w' : EuclideanSpace ℝ (Fin (P.N k))) :
    D.Bb k v (w - w') = D.Bb k v w - D.Bb k v w' := by
  simp only [Nondeg.Bb, inner_sub_right]; ring

lemma Nondeg.Bb_zero_left (D : P.Nondeg) (k : Fin P.n) (w : EuclideanSpace ℝ (Fin (P.N k))) :
    D.Bb k 0 w = 0 := by simp [Nondeg.Bb]

lemma Nondeg.Bb_zero_right (D : P.Nondeg) (k : Fin P.n) (v : EuclideanSpace ℝ (Fin (P.N k))) :
    D.Bb k v 0 = 0 := by simp [Nondeg.Bb]

lemma Nondeg.B_smul (D : P.Nondeg) (k : Fin P.n) (c : ℝ) (v : EuclideanSpace ℝ (Fin (P.N k))) :
    D.B k (c • v) = c ^ 2 * D.B k v := by
  rw [D.B_eq, D.B_eq, D.Bb_smul_left, D.Bb_smul_right]; ring

lemma Nondeg.B_sub (D : P.Nondeg) (k : Fin P.n) (hsym : ∀ v w, D.Bb k v w = D.Bb k w v)
    (v w : EuclideanSpace ℝ (Fin (P.N k))) :
    D.B k (v - w) = D.B k v - 2 * D.Bb k v w + D.B k w := by
  rw [D.B_eq, D.B_eq, D.B_eq, D.Bb_sub_left, D.Bb_sub_right, D.Bb_sub_right, hsym w v]; ring

lemma Nondeg.B_add (D : P.Nondeg) (k : Fin P.n) (hsym : ∀ v w, D.Bb k v w = D.Bb k w v)
    (v w : EuclideanSpace ℝ (Fin (P.N k))) :
    D.B k (v + w) = D.B k v + 2 * D.Bb k v w + D.B k w := by
  rw [D.B_eq, D.B_eq, D.B_eq, D.Bb_add_left, D.Bb_add_right, D.Bb_add_right, hsym w v]; ring

/-- The curvature form is symmetric at the active nodes. -/
lemma IsNondeg.Bb_symm {D : P.Nondeg} (hD : P.IsNondeg D) {k : Fin P.n} (hk : k ∈ D.act)
    (v w : EuclideanSpace ℝ (Fin (P.N k))) : D.Bb k v w = D.Bb k w v := by
  have hch := hD.2.2.2.1 k hk
  unfold Nondeg.Bb
  rw [hessOp_symm₂ isOpen_interior hch.contDiffOn hch.mem_interior]

lemma Nondeg.mem_X0_add {D : P.Nondeg} {x y : X} (hx : x ∈ D.X0) (hy : y ∈ D.X0) :
    x + y ∈ D.X0 := fun k hk => by rw [map_add, map_add, hx k hk, hy k hk, add_zero]

lemma Nondeg.mem_X0_smul {D : P.Nondeg} (c : ℝ) {x : X} (hx : x ∈ D.X0) : c • x ∈ D.X0 :=
  fun k hk => by rw [map_smul, map_smul, hx k hk, smul_zero]

lemma Nondeg.mem_X0_sub {D : P.Nondeg} {x y : X} (hx : x ∈ D.X0) (hy : y ∈ D.X0) :
    x - y ∈ D.X0 := fun k hk => by rw [map_sub, map_sub, hx k hk, hy k hk, sub_zero]

lemma Nondeg.zero_mem_X0 (D : P.Nondeg) : (0 : X) ∈ D.X0 := fun k hk => by simp

lemma Nondeg.Tangent_add {D : P.Nondeg} {w w' : P.Y} (hw : D.Tangent w) (hw' : D.Tangent w') :
    D.Tangent (w + w') := fun k hk => by rw [Pi.add_apply, map_add, hw k hk, hw' k hk, add_zero]

lemma Nondeg.Tangent_smul {D : P.Nondeg} (c : ℝ) {w : P.Y} (hw : D.Tangent w) :
    D.Tangent (c • w) := fun k hk => by rw [Pi.smul_apply, map_smul, hw k hk, smul_zero]

lemma Nondeg.Tangent_G {D : P.Nondeg} {x : X} (hx : x ∈ D.X0) : D.Tangent (P.Gv x) := hx

variable [FiniteDimensional ℝ X]

/-- **The curvature form is nonnegative on the tangent space** (the cone lies on one side of the
supporting hyperplane, so `ρ ≤ 0` on it near `u*_k`). -/
lemma IsNondeg.B_nonneg (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {k : Fin P.n}
    (hk : k ∈ D.act) {v : EuclideanSpace ℝ (Fin (P.N k))}
    (hv : fderiv ℝ (D.ρ k) (P.u D.xs k) v = 0) : 0 ≤ D.B k v := by
  obtain ⟨hxs, hls, hint, hchart, hmult, hlin, hsec⟩ := hD
  have hch := hchart k hk
  have h0s := complementarity hxs.1 hls.1 (solutions_gap hP hxs hls)
  have hg0 : inner ℝ (gradient (D.ρ k) (P.u D.xs k)) v = 0 := by rw [inner_gradient]; exact hv
  have hy : inner ℝ (D.ls k) v = 0 := by rw [(hmult k hk).1, real_inner_smul_left, hg0, mul_zero]
  have hle : hess (D.ρ k) (P.u D.xs k) v ≤ 0 := by
    apply hess_nonpos_of_line isOpen_interior hch.contDiffOn hch.mem_interior hch.2.2.1 hg0
    filter_upwards [eventually_line_mem (v := v)
      (isOpen_interior.mem_nhds hch.mem_interior)] with t htU
    by_contra hpos
    push_neg at hpos
    have hzK : P.u D.xs k + t • v ∈ interior (P.K k) := by
      have hopen : IsOpen (interior (D.U k) ∩ D.ρ k ⁻¹' Ioi 0) :=
        hch.contDiffOn.continuousOn.isOpen_inter_preimage isOpen_interior isOpen_Ioi
      have hsub : interior (D.U k) ∩ D.ρ k ⁻¹' Ioi 0 ⊆ P.K k := fun w hw =>
        hch.mem_of_nonneg (interior_subset hw.1) (le_of_lt hw.2)
      exact interior_maximal hsub hopen ⟨htU, hpos⟩
    have hlz : inner ℝ (D.ls k) (P.u D.xs k + t • v) = 0 := by
      rw [inner_add_right, real_inner_smul_right, h0s k, hy, mul_zero, add_zero]
    have := dual_eq_zero_of_interior (hls.1.2 k) hzK hlz
    rw [(hmult k hk).1] at this
    exact hch.grad_ne hch.mem ((smul_eq_zero.1 this).resolve_left (hmult k hk).2.ne')
  unfold Nondeg.B
  have := (hmult k hk).2
  nlinarith

/-- Cauchy–Schwarz for the curvature form on the tangent space. -/
lemma IsNondeg.Bb_sq_le (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {k : Fin P.n}
    (hk : k ∈ D.act) {v w : EuclideanSpace ℝ (Fin (P.N k))}
    (hv : fderiv ℝ (D.ρ k) (P.u D.xs k) v = 0) (hw : fderiv ℝ (D.ρ k) (P.u D.xs k) w = 0) :
    D.Bb k v w ^ 2 ≤ D.B k v * D.B k w := by
  have hsym := hD.Bb_symm hk
  have hq : ∀ t : ℝ, 0 ≤ D.B k v + 2 * t * D.Bb k v w + t ^ 2 * D.B k w := by
    intro t
    have h := hD.B_nonneg hP hk (v := v + t • w) (by rw [map_add, map_smul, hv, hw, smul_zero,
      add_zero])
    rw [D.B_add k hsym, D.B_smul, D.Bb_smul_right] at h
    linarith
  have hv0 := hD.B_nonneg hP hk hv
  have hw0 := hD.B_nonneg hP hk hw
  rcases hw0.lt_or_eq with hwpos | hwzero
  · have := hq (-(D.Bb k v w) / D.B k w)
    have e : D.B k v + 2 * (-D.Bb k v w / D.B k w) * D.Bb k v w +
        (-D.Bb k v w / D.B k w) ^ 2 * D.B k w = D.B k v - D.Bb k v w ^ 2 / D.B k w := by
      field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hwpos] at this
    linarith
  · -- `B(w) = 0` forces `B(v, w) = 0`
    rw [← hwzero, mul_zero]
    by_contra hne
    push_neg at hne
    have hb : D.Bb k v w ≠ 0 := fun h => by rw [h] at hne; simp at hne
    have := hq (-(D.B k v + 1) / (2 * D.Bb k v w))
    rw [← hwzero] at this
    have e : D.B k v + 2 * (-(D.B k v + 1) / (2 * D.Bb k v w)) * D.Bb k v w +
        (-(D.B k v + 1) / (2 * D.Bb k v w)) ^ 2 * 0 = -1 := by
      field_simp; ring
    rw [e] at this
    linarith

/-! ### The projection `𝒫_B` -/

/-- The normal equations of `𝒫_B`. -/
lemma IsNondeg.projB_normal (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {w : P.Y}
    {z : X} (hz : D.IsProjB w z) {x : X} (hx : x ∈ D.X0) :
    ∑ k ∈ D.act, D.Bb k (P.G k z - w k) (P.G k x) = 0 := by
  have hq : ∀ t : ℝ, 0 ≤ 2 * t * ∑ k ∈ D.act, D.Bb k (P.G k z - w k) (P.G k x) +
      t ^ 2 * ∑ k ∈ D.act, D.B k (P.G k x) := by
    intro t
    have h := hz.2 (z + t • x) (D.mem_X0_add hz.1 (D.mem_X0_smul t hx))
    have e : ∀ k ∈ D.act, D.B k (P.G k (z + t • x) - w k) = D.B k (P.G k z - w k) +
        2 * t * D.Bb k (P.G k z - w k) (P.G k x) + t ^ 2 * D.B k (P.G k x) := by
      intro k hk
      rw [map_add, map_smul, show P.G k z + t • P.G k x - w k = (P.G k z - w k) + t • P.G k x
        by abel, D.B_add k (hD.Bb_symm hk), D.Bb_smul_right, D.B_smul]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at h
    linarith
  set a := ∑ k ∈ D.act, D.Bb k (P.G k z - w k) (P.G k x)
  set b := ∑ k ∈ D.act, D.B k (P.G k x)
  by_contra ha
  rcases le_or_gt b 0 with hb | hb
  · have := hq (-a)
    nlinarith [sq_nonneg a, mul_self_pos.2 ha]
  · have := hq (-a / b)
    have e : 2 * (-a / b) * a + (-a / b) ^ 2 * b = -(a ^ 2 / b) := by field_simp; ring
    rw [e] at this
    have : 0 < a ^ 2 / b := div_pos (pow_pos_of_ne_zero ha) hb
    linarith
  where pow_pos_of_ne_zero {a : ℝ} (ha : a ≠ 0) : 0 < a ^ 2 := by positivity

/-- **Pythagoras for `𝒫_B`:** `∑ ‖G_k z‖² + ∑ ‖G_k z - w_k‖² = ∑ ‖w_k‖²` in the curvature forms. -/
lemma IsNondeg.projB_pythagoras (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {w : P.Y}
    {z : X} (hz : D.IsProjB w z) :
    ∑ k ∈ D.act, D.B k (P.G k z) + ∑ k ∈ D.act, D.B k (P.G k z - w k) =
      ∑ k ∈ D.act, D.B k (w k) := by
  have hn := hD.projB_normal hP hz hz.1
  have e : ∀ k ∈ D.act, D.B k (P.G k z - w k) =
      D.B k (w k) - D.B k (P.G k z) + 2 * D.Bb k (P.G k z - w k) (P.G k z) := by
    intro k hk
    have hsym := hD.Bb_symm hk
    rw [D.B_sub k hsym, D.Bb_sub_left, D.B_eq k (P.G k z)]
    rw [hsym (w k) (P.G k z)]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hn]
  ring

/-- `∑_k ‖G_k z‖²_{B_k} ≤ ∑_k ‖w_k‖²_{B_k}`. -/
lemma IsNondeg.projB_le (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {w : P.Y}
    {z : X} (hw : D.Tangent w) (hz : D.IsProjB w z) :
    ∑ k ∈ D.act, D.B k (P.G k z) ≤ ∑ k ∈ D.act, D.B k (w k) := by
  have h := hD.projB_pythagoras hP hz
  have h2 : 0 ≤ ∑ k ∈ D.act, D.B k (P.G k z - w k) := Finset.sum_nonneg fun k hk =>
    hD.B_nonneg hP hk (by rw [map_sub, hz.1 k hk, hw k hk, sub_zero])
  linarith

/-! ### The norm `max_{k ∈ 𝒜} θ_k^{-1/2} ‖w_k‖_{B_k}` -/

lemma Nondeg.bNorm_nonneg (D : P.Nondeg) (w : P.Y) : 0 ≤ D.bNorm w :=
  biSup_fin_nonneg fun _ => Real.sqrt_nonneg _

lemma Nondeg.sqrt_le_bNorm (D : P.Nondeg) (w : P.Y) {k : Fin P.n} (hk : k ∈ D.act) :
    Real.sqrt (D.B k (w k) / P.θ k) ≤ D.bNorm w :=
  le_biSup_fin (f := fun k => Real.sqrt (D.B k (w k) / P.θ k)) (fun _ => Real.sqrt_nonneg _) hk

lemma Nondeg.bNorm_smul (D : P.Nondeg) {c : ℝ} (hc : 0 ≤ c) (w : P.Y) :
    D.bNorm (c • w) = c * D.bNorm w := by
  unfold Nondeg.bNorm
  rw [← biSup_fin_mul hc]
  congr 1; funext k; congr 1; funext _
  rw [Pi.smul_apply, D.B_smul, mul_div_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma Nondeg.bNorm_Gv_smul (D : P.Nondeg) {c : ℝ} (hc : 0 ≤ c) (z : X) :
    D.bNorm (fun k => P.G k (c • z)) = c * D.bNorm (fun k => P.G k z) := by
  rw [← D.bNorm_smul hc]
  congr 1
  funext k
  simp

/-- `B_k(w_k) ≤ θ_k ‖w‖_B²` at an active node. -/
lemma IsNondeg.B_le_bNorm (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {w : P.Y}
    (hw : D.Tangent w) {k : Fin P.n} (hk : k ∈ D.act) :
    D.B k (w k) ≤ P.θ k * D.bNorm w ^ 2 := by
  have h0 := hD.B_nonneg hP hk (hw k hk)
  have hθ := hP.θ_pos k
  have h1 := D.sqrt_le_bNorm w hk
  have h2 : D.B k (w k) / P.θ k ≤ D.bNorm w ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg h0 hθ.le)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [div_le_iff₀ hθ] at h2
  linarith

/-- The projection is bounded: `B_k(G_k z) ≤ ‖w‖_B²` at every active node. -/
lemma IsNondeg.B_projB_le (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {w : P.Y}
    {z : X} (hw : D.Tangent w) (hz : D.IsProjB w z) {k : Fin P.n} (hk : k ∈ D.act) :
    D.B k (P.G k z) ≤ D.bNorm w ^ 2 := by
  have h1 := hD.projB_le hP hw hz
  have hnn : ∀ j ∈ D.act, 0 ≤ D.B j (P.G j z) := fun j hj => hD.B_nonneg hP hj (hz.1 j hj)
  have h2 : D.B k (P.G k z) ≤ ∑ j ∈ D.act, D.B j (P.G j z) :=
    Finset.single_le_sum hnn hk
  have h3 : ∑ j ∈ D.act, D.B j (w j) ≤ ∑ j ∈ D.act, P.θ j * D.bNorm w ^ 2 :=
    Finset.sum_le_sum fun j hj => hD.B_le_bNorm hP hw hj
  have h4 : ∑ j ∈ D.act, P.θ j * D.bNorm w ^ 2 ≤ D.bNorm w ^ 2 := by
    rw [← Finset.sum_mul]
    have : ∑ j ∈ D.act, P.θ j ≤ 1 := by
      rw [← hP.θ_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => (hP.θ_pos j).le
    nlinarith [sq_nonneg (D.bNorm w)]
  linarith

/-- The value `max_{k ∈ 𝒜} (1 - θ_k⁻¹ ‖w_k‖² + θ_k⁻¹ ‖G_k z‖²)^{1/2}` in the definition of `Λ₀`. -/
def Nondeg.rval (D : P.Nondeg) (w : P.Y) (z : X) : ℝ :=
  ⨆ k ∈ D.act, Real.sqrt (1 - D.B k (w k) / P.θ k + D.B k (P.G k z) / P.θ k)

/-- The set whose supremum is `Λ₀`. -/
def Nondeg.lamZeroSet (D : P.Nondeg) : Set ℝ :=
  {r | ∃ w z, D.Tangent w ∧ D.bNorm w ≤ 1 ∧ D.IsProjB w z ∧ r = D.rval w z}

lemma Nondeg.lamZero_eq (D : P.Nondeg) : D.lamZero = sSup D.lamZeroSet := rfl

lemma IsNondeg.lamZeroSet_bdd (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) :
    BddAbove D.lamZeroSet := by
  refine ⟨Real.sqrt (1 + 1 / P.θmin), ?_⟩
  rintro r ⟨w, z, hw, hw1, hz, rfl⟩
  refine biSup_fin_le (Real.sqrt_nonneg _) fun k hk => Real.sqrt_le_sqrt ?_
  have hθ := hP.θ_pos k
  have h1 : 0 ≤ D.B k (w k) / P.θ k := div_nonneg (hD.B_nonneg hP hk (hw k hk)) hθ.le
  have h2 : D.B k (P.G k z) ≤ 1 := (hD.B_projB_le hP hw hz hk).trans (by
    have := D.bNorm_nonneg w; nlinarith)
  have h3 : D.B k (P.G k z) / P.θ k ≤ 1 / P.θmin := by
    have h4 : 1 / P.θ k ≤ 1 / P.θmin := one_div_le_one_div_of_le hP.θmin_pos (hP.θmin_le k)
    calc D.B k (P.G k z) / P.θ k ≤ 1 / P.θ k := div_le_div_of_nonneg_right h2 hθ.le
      _ ≤ 1 / P.θmin := h4
  linarith

/-- `𝒫_B 0 = 0`. -/
lemma IsNondeg.isProjB_zero (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) :
    D.IsProjB 0 0 := by
  refine ⟨D.zero_mem_X0, fun x hx => ?_⟩
  simp only [map_zero, Pi.zero_apply, sub_zero]
  have : ∑ k ∈ D.act, D.B k (0 : EuclideanSpace ℝ (Fin (P.N k))) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [D.B_eq, D.Bb_zero_left]
  rw [this]
  exact Finset.sum_nonneg fun k hk => hD.B_nonneg hP hk (hx k hk)

lemma IsNondeg.one_mem_lamZeroSet (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D)
    (hA : D.act.Nonempty) : (1 : ℝ) ∈ D.lamZeroSet := by
  have hB0 : ∀ k, D.B k (0 : EuclideanSpace ℝ (Fin (P.N k))) = 0 := fun k => by
    rw [D.B_eq, D.Bb_zero_left]
  refine ⟨0, 0, fun k hk => by simp, ?_, hD.isProjB_zero hP, ?_⟩
  · unfold Nondeg.bNorm
    refine biSup_fin_le zero_le_one fun k hk => ?_
    simp [hB0]
  · unfold Nondeg.rval
    simp only [Pi.zero_apply, map_zero, hB0, zero_div, sub_zero, add_zero, Real.sqrt_one]
    exact (biSup_fin_const hA zero_le_one).symm

lemma IsNondeg.one_le_lamZero (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D)
    (hA : D.act.Nonempty) : 1 ≤ D.lamZero :=
  le_csSup (hD.lamZeroSet_bdd hP) (hD.one_mem_lamZeroSet hP hA)

/-- **`Λ₀` bounds the tangential projection:** `‖𝒫_B w‖_B ≤ Λ₀ ‖w‖_B`. -/
lemma IsNondeg.lamZero_valid (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {w : P.Y}
    {z : X} (hw : D.Tangent w) (hz : D.IsProjB w z) :
    D.bNorm (fun k => P.G k z) ≤ D.lamZero * D.bNorm w := by
  have hbdd := hD.lamZeroSet_bdd hP
  obtain ⟨s, hs⟩ : ∃ s, s = D.bNorm w := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ D.bNorm_nonneg w
  rcases hs0.lt_or_eq with hspos | hszero
  · -- normalize
    have hw' : D.Tangent (s⁻¹ • w) := D.Tangent_smul _ hw
    have hz' : D.IsProjB (s⁻¹ • w) (s⁻¹ • z) := by
      refine ⟨D.mem_X0_smul _ hz.1, fun x hx => ?_⟩
      have h := hz.2 (s • x) (D.mem_X0_smul s hx)
      have e1 : ∀ k, P.G k (s⁻¹ • z) - (s⁻¹ • w) k = s⁻¹ • (P.G k z - w k) := fun k => by
        rw [map_smul, Pi.smul_apply, smul_sub]
      have e2 : ∀ k, P.G k x - (s⁻¹ • w) k = s⁻¹ • (P.G k (s • x) - w k) := fun k => by
        rw [map_smul, Pi.smul_apply, smul_sub, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
      simp only [e1, e2, D.B_smul]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    have hn1 : D.bNorm (s⁻¹ • w) = 1 := by
      rw [D.bNorm_smul (inv_nonneg.2 hs0), ← hs, inv_mul_cancel₀ hspos.ne']
    have hmem : D.rval (s⁻¹ • w) (s⁻¹ • z) ∈ D.lamZeroSet :=
      ⟨_, _, hw', hn1.le, hz', rfl⟩
    have hle := le_csSup hbdd hmem
    have hGz : D.bNorm (fun k => P.G k (s⁻¹ • z)) ≤ D.rval (s⁻¹ • w) (s⁻¹ • z) := by
      unfold Nondeg.rval
      refine biSup_fin_mono (fun _ => Real.sqrt_nonneg _) fun k hk => Real.sqrt_le_sqrt ?_
      have := hD.B_le_bNorm hP hw' hk
      rw [hn1, one_pow, mul_one] at this
      have hθ := hP.θ_pos k
      have : D.B k ((s⁻¹ • w) k) / P.θ k ≤ 1 := by rw [div_le_one hθ]; exact this
      linarith
    rw [D.bNorm_Gv_smul (inv_nonneg.2 hs0)] at hGz
    have := hGz.trans hle
    rw [← hs]
    have h3 : D.bNorm (fun k => P.G k z) = s * (s⁻¹ * D.bNorm (fun k => P.G k z)) := by
      field_simp
    rw [h3, D.lamZero_eq]
    have := mul_le_mul_of_nonneg_left this hs0
    linarith
  · -- `‖w‖_B = 0` forces `‖𝒫_B w‖_B = 0`
    rw [← hs, ← hszero, mul_zero]
    unfold Nondeg.bNorm
    refine biSup_fin_le le_rfl fun k hk => ?_
    have := hD.B_projB_le hP hw hz hk
    rw [← hs, ← hszero] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact (Real.sqrt_eq_zero'.2 (div_nonpos_of_nonpos_of_nonneg this (hP.θ_pos k).le)).le

/-- The crude bound `θ_min^{-1/2}` for the tangential projection. -/
lemma IsNondeg.crude_valid (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {w : P.Y}
    {z : X} (hw : D.Tangent w) (hz : D.IsProjB w z) :
    D.bNorm (fun k => P.G k z) ≤ 1 / Real.sqrt P.θmin * D.bNorm w := by
  have hθ := hP.θmin_pos
  refine biSup_fin_le (f := fun k => Real.sqrt (D.B k (P.G k z) / P.θ k))
    (mul_nonneg (by positivity) (D.bNorm_nonneg w)) fun k hk => ?_
  have h1 := hD.B_projB_le hP hw hz hk
  have hθk := hP.θ_pos k
  have h2 : D.B k (P.G k z) / P.θ k ≤ D.bNorm w ^ 2 / P.θmin :=
    div_le_div₀ (sq_nonneg _) h1 hθ (hP.θmin_le k)
  have h3 : D.bNorm w ^ 2 / P.θmin = (1 / Real.sqrt P.θmin * D.bNorm w) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hθ.le]; ring
  rw [h3] at h2
  calc Real.sqrt (D.B k (P.G k z) / P.θ k)
      ≤ Real.sqrt ((1 / Real.sqrt P.θmin * D.bNorm w) ^ 2) := Real.sqrt_le_sqrt h2
    _ = 1 / Real.sqrt P.θmin * D.bNorm w :=
        Real.sqrt_sq (mul_nonneg (by positivity) (D.bNorm_nonneg w))

/-- **`Λ*` is itself a bound** for the tangential projection. -/
lemma IsNondeg.lamStar_valid (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D) {w : P.Y}
    {z : X} (hw : D.Tangent w) (hz : D.IsProjB w z) :
    D.bNorm (fun k => P.G k z) ≤ D.lamStar * D.bNorm w := by
  have hne : {L : ℝ | 0 ≤ L ∧ ∀ w z, D.Tangent w → D.IsProjB w z →
      D.bNorm (fun k => P.G k z) ≤ L * D.bNorm w}.Nonempty :=
    ⟨1 / Real.sqrt P.θmin, by positivity, fun w z hw hz => hD.crude_valid hP hw hz⟩
  have hb := D.bNorm_nonneg w
  rcases hb.lt_or_eq with hpos | hzero
  · have : D.bNorm (fun k => P.G k z) / D.bNorm w ≤ D.lamStar :=
      le_csInf hne fun L hL => by rw [div_le_iff₀ hpos]; exact hL.2 w z hw hz
    rwa [div_le_iff₀ hpos] at this
  · have := hD.crude_valid hP hw hz
    rw [← hzero, mul_zero] at this ⊢
    exact this

lemma Nondeg.lamStar_nonneg (D : P.Nondeg) : 0 ≤ D.lamStar :=
  Real.sInf_nonneg fun _ h => h.1

/-- **The bounds of Theorem `t:layered`:** `max(1, Λ*) ≤ Λ₀ ≤ (1 + Λ*²)^{1/2}`. -/
theorem IsNondeg.lamZero_bounds (hP : P.Standing) {D : P.Nondeg} (hD : P.IsNondeg D)
    (hA : D.act.Nonempty) :
    max 1 D.lamStar ≤ D.lamZero ∧ D.lamZero ≤ Real.sqrt (1 + D.lamStar ^ 2) := by
  have h1 := hD.one_le_lamZero hP hA
  refine ⟨max_le h1 ?_, ?_⟩
  · exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨by linarith, fun w z hw hz => hD.lamZero_valid hP hw hz⟩
  · refine csSup_le ⟨1, hD.one_mem_lamZeroSet hP hA⟩ ?_
    rintro r ⟨w, z, hw, hw1, hz, rfl⟩
    refine biSup_fin_le (Real.sqrt_nonneg _) fun k hk => Real.sqrt_le_sqrt ?_
    have hθ := hP.θ_pos k
    have h0 : 0 ≤ D.B k (w k) / P.θ k := div_nonneg (hD.B_nonneg hP hk (hw k hk)) hθ.le
    have hG := hD.lamStar_valid hP hw hz
    have hs := D.sqrt_le_bNorm (fun k => P.G k z) hk
    have hGk : 0 ≤ D.B k (P.G k z) / P.θ k := div_nonneg (hD.B_nonneg hP hk (hz.1 k hk)) hθ.le
    have hsq : D.B k (P.G k z) / P.θ k ≤ D.lamStar ^ 2 := by
      rw [← Real.sq_sqrt hGk]
      have hl := D.lamStar_nonneg
      have hb := D.bNorm_nonneg w
      have h2 : D.lamStar * D.bNorm w ≤ D.lamStar := by nlinarith
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hs.trans (hG.trans h2)) 2
    linarith

end ConicProgram

end IPM
