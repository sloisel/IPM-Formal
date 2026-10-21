module

public import Formal.Normalized

/-!
# Weighted projections and stability bounds

The algebra of the projections `Q_W`: linearity, idempotence, the contraction in the weighted
`ℓ²` norm, the comparison of the per-node maximum norm with the weighted `ℓ²` norm, and the
existence of a least stability bound.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology

namespace IPM

/-! ### Inverting a positive definite operator -/

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The bilinear form `(p, w) ↦ ⟨W p, w⟩`. -/
def wBil (W : E →L[ℝ] E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p w => inner ℝ (W p) w)
    (fun _ _ _ => by simp [inner_add_left]) (fun _ _ _ => by simp [real_inner_smul_left])
    (fun _ _ _ => by simp [inner_add_right]) (fun _ _ _ => by simp [real_inner_smul_right])

/-- A positive definite operator is onto: `W p = y` has a solution. -/
lemma IsPosDef.exists_inv {W : E →L[ℝ] E} (hW : IsPosDef W) (y : E) : ∃ p, W p = y := by
  obtain ⟨p, hp, -⟩ := exists_unique_rep (wBil W) (fun x hx => hW.2 x hx) (innerₛₗ ℝ y)
  refine ⟨p, ext_inner_right ℝ fun w => ?_⟩
  have := hp w
  simpa [wBil] using this

end Inverse

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : ConicProgram X}

/-! ### The per-node maximum norm and the weighted `ℓ²` norm -/

section Norms

lemma wNorm_le_wMax (W : P.Weight) (v : P.Y) (k : Fin P.n) : wNorm (W k) (v k) ≤ P.wMax W v :=
  le_ciSup (f := fun k => wNorm (W k) (v k)) (Set.finite_range _).bddAbove k

lemma wMax_nonneg (W : P.Weight) (v : P.Y) : 0 ≤ P.wMax W v :=
  Real.iSup_nonneg fun k => wNorm_nonneg _ _

lemma wMax_le' {W : P.Weight} {v : P.Y} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ k, wNorm (W k) (v k) ≤ b) : P.wMax W v ≤ b :=
  Real.iSup_le h hb

lemma wMax_le (hP : P.Standing) {W : P.Weight} {v : P.Y} {b : ℝ}
    (h : ∀ k, wNorm (W k) (v k) ≤ b) : P.wMax W v ≤ b :=
  wMax_le' ((wNorm_nonneg _ _).trans (h ⟨0, hP.pos⟩)) h

lemma wMax_add_le {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) (v w : P.Y) :
    P.wMax W (v + w) ≤ P.wMax W v + P.wMax W w :=
  wMax_le' (add_nonneg (wMax_nonneg W v) (wMax_nonneg W w)) fun k =>
    (wNorm_add_le (hW k) _ _).trans (add_le_add (wNorm_le_wMax W v k) (wNorm_le_wMax W w k))

lemma wMax_smul (W : P.Weight) (c : ℝ) (v : P.Y) :
    P.wMax W (c • v) = |c| * P.wMax W v := by
  apply le_antisymm
  · exact wMax_le' (mul_nonneg (abs_nonneg c) (wMax_nonneg W v)) fun k => by
      rw [Pi.smul_apply, wNorm_smul]
      exact mul_le_mul_of_nonneg_left (wNorm_le_wMax W v k) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [wMax_nonneg]
    have hc' : 0 < |c| := abs_pos.2 hc
    rw [← le_div_iff₀' hc']
    exact wMax_le' (div_nonneg (wMax_nonneg W _) hc'.le) fun k => by
      rw [le_div_iff₀' hc']
      have := wNorm_le_wMax W (c • v) k
      rwa [Pi.smul_apply, wNorm_smul] at this

lemma wMax_neg (W : P.Weight) (v : P.Y) : P.wMax W (-v) = P.wMax W v := by
  rw [← neg_one_smul ℝ v, wMax_smul]; simp

lemma wMax_sub_le {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) (v w : P.Y) :
    P.wMax W (v - w) ≤ P.wMax W v + P.wMax W w := by
  rw [sub_eq_add_neg]
  exact (wMax_add_le hW v (-w)).trans (by rw [wMax_neg])

lemma wMax_zero (W : P.Weight) : P.wMax W 0 = 0 :=
  le_antisymm (wMax_le' le_rfl fun k => by simp [wNorm_zero]) (wMax_nonneg W 0)

/-- The weighted `ℓ²` norm of `W` in the normalized units,
`(∑_k (θ_k / θ_min) ⟨W_k v_k, v_k⟩)^{1/2}`. -/
def wTwo (P : ConicProgram X) (W : P.Weight) (v : P.Y) : ℝ :=
  Real.sqrt (∑ k, P.θ k / P.θmin * wNorm (W k) (v k) ^ 2)

lemma norm2_eq_wTwo (y v : P.Y) : P.norm2n y v = P.wTwo (P.H y) v := rfl

lemma wTwo_sq (hP : P.Standing) (W : P.Weight) (v : P.Y) :
    P.wTwo W v ^ 2 = ∑ k, P.θ k / P.θmin * wNorm (W k) (v k) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (hP.θ_pos k).le hP.θmin_pos.le) (sq_nonneg _))

lemma wTwo_eq_wForm (hP : P.Standing) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) (v : P.Y) :
    P.wTwo W v ^ 2 = P.wForm W v / P.θmin := by
  rw [wTwo_sq hP, wForm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wNorm_sq (hW k)]; ring

/-- `‖v‖_{W,∞} ≤ ‖v‖_{W,2}`. -/
lemma wMax_le_wTwo (hP : P.Standing) (W : P.Weight) (v : P.Y) : P.wMax W v ≤ P.wTwo W v := by
  refine wMax_le hP fun k => ?_
  have hb : 0 ≤ P.wTwo W v := Real.sqrt_nonneg _
  apply le_of_sq_le_sq_of_nonneg hb
  rw [wTwo_sq hP]
  have hw : ∀ j, 0 ≤ P.θ j / P.θmin * wNorm (W j) (v j) ^ 2 := fun j =>
    mul_nonneg (div_nonneg (hP.θ_pos j).le hP.θmin_pos.le) (sq_nonneg _)
  have h1 : 1 ≤ P.θ k / P.θmin := by rw [one_le_div hP.θmin_pos]; exact hP.θmin_le k
  calc wNorm (W k) (v k) ^ 2 ≤ P.θ k / P.θmin * wNorm (W k) (v k) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) h1
    _ ≤ ∑ j, P.θ j / P.θmin * wNorm (W j) (v j) ^ 2 :=
        Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ k)

/-- `‖v‖_{W,2} ≤ θ_min^{-1/2} ‖v‖_{W,∞}`. -/
lemma wTwo_le_wMax (hP : P.Standing) (W : P.Weight) (v : P.Y) :
    P.wTwo W v ≤ 1 / Real.sqrt P.θmin * P.wMax W v := by
  have hM := wMax_nonneg W v
  have hb : 0 ≤ 1 / Real.sqrt P.θmin * P.wMax W v := mul_nonneg (by positivity) hM
  apply le_of_sq_le_sq_of_nonneg hb
  rw [wTwo_sq hP, mul_pow, div_pow, one_pow, Real.sq_sqrt hP.θmin_pos.le]
  calc ∑ k, P.θ k / P.θmin * wNorm (W k) (v k) ^ 2
      ≤ ∑ k, P.θ k / P.θmin * P.wMax W v ^ 2 := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wNorm_nonneg _ _) (wNorm_le_wMax W v k) 2)
          (div_nonneg (hP.θ_pos k).le hP.θmin_pos.le)
    _ = 1 / P.θmin * P.wMax W v ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_div, hP.θ_sum]

end Norms

/-! ### Projections -/

section Projections

variable [FiniteDimensional ℝ X]

lemma isProjW_iff' (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) (v : P.Y)
    (z : X) : P.IsProjW W v z ↔
      ∀ x, ∑ k, P.θ k * inner ℝ (W k (P.G k z - v k)) (P.G k x) = 0 := by
  rw [isProjW_iff hθ hW]
  refine forall_congr' fun x => ?_
  simp only [wBilin_apply, projRhs, LinearMap.coe_mk, AddHom.coe_mk, map_sub, inner_sub_left,
    mul_sub, Finset.sum_sub_distrib, sub_eq_zero]

/-- The projection of `Gx` is `x`. -/
lemma isProjW_self (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) (x : X) :
    P.IsProjW W (P.Gv x) x := by
  rw [isProjW_iff' hθ hW]
  intro x'
  simp [Gv]

/-- Projections are linear. -/
lemma isProjW_add (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) {v w : P.Y}
    {z z' : X} (hz : P.IsProjW W v z) (hz' : P.IsProjW W w z') :
    P.IsProjW W (v + w) (z + z') := by
  rw [isProjW_iff' hθ hW] at hz hz' ⊢
  intro x
  have := congrArg₂ (· + ·) (hz x) (hz' x)
  simp only [add_zero] at this
  rw [← this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show P.G k (z + z') - (v + w) k = (P.G k z - v k) + (P.G k z' - w k) by
    rw [map_add, Pi.add_apply]; abel, map_add, inner_add_left, mul_add]

lemma isProjW_smul (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) {v : P.Y}
    {z : X} (hz : P.IsProjW W v z) (c : ℝ) : P.IsProjW W (c • v) (c • z) := by
  rw [isProjW_iff' hθ hW] at hz ⊢
  intro x
  have := hz x
  calc ∑ k, P.θ k * inner ℝ (W k (P.G k (c • z) - (c • v) k)) (P.G k x)
      = c * ∑ k, P.θ k * inner ℝ (W k (P.G k z - v k)) (P.G k x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [map_smul, Pi.smul_apply, ← smul_sub, real_inner_smul_left]
        ring
    _ = 0 := by rw [this, mul_zero]

lemma isProjW_neg (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) {v : P.Y}
    {z : X} (hz : P.IsProjW W v z) : P.IsProjW W (-v) (-z) := by
  have := isProjW_smul hθ hW hz (-1)
  simpa using this

lemma isProjW_sub (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) {v w : P.Y}
    {z z' : X} (hz : P.IsProjW W v z) (hz' : P.IsProjW W w z') :
    P.IsProjW W (v - w) (z - z') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact isProjW_add hθ hW hz (isProjW_neg hθ hW hz')

/-- The projection contracts the weighted `ℓ²` norm. -/
lemma wForm_proj_le (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) {v : P.Y}
    {z : X} (hz : P.IsProjW W v z) : P.wForm W (P.Gv z) ≤ P.wForm W v := by
  -- `‖v‖² = ‖Gz‖² - 2 ⟨Gz - v, Gz⟩ + ‖Gz - v‖²`, and the middle term vanishes
  have hn := (isProjW_iff' hθ hW v z).1 hz z
  have key : ∀ k, P.θ k * inner ℝ (W k (v k)) (v k) =
      P.θ k * inner ℝ (W k (P.G k z)) (P.G k z)
      - 2 * (P.θ k * inner ℝ (W k (P.G k z - v k)) (P.G k z))
      + P.θ k * inner ℝ (W k (P.G k z - v k)) (P.G k z - v k) := by
    intro k
    have hs : inner ℝ (W k (P.G k z)) (v k) = inner ℝ (W k (v k)) (P.G k z) :=
      ((hW k).1 _ _).trans (real_inner_comm _ _)
    simp only [map_sub, inner_sub_left, inner_sub_right]
    linear_combination (P.θ k) * hs
  have hsum : P.wForm W v = P.wForm W (P.Gv z)
      - 2 * ∑ k, P.θ k * inner ℝ (W k (P.G k z - v k)) (P.G k z) + P.wForm W (P.Gv z - v) := by
    simp only [wForm, Gv, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => key k
  have hnn : 0 ≤ P.wForm W (P.Gv z - v) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hθ k).le ((hW k).nonneg _)
  rw [hn, mul_zero, sub_zero] at hsum
  linarith

lemma wTwo_proj_le (hP : P.Standing) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) {v : P.Y}
    {z : X} (hz : P.IsProjW W v z) : P.wTwo W (P.Gv z) ≤ P.wTwo W v := by
  have hb : 0 ≤ P.wTwo W v := Real.sqrt_nonneg _
  apply le_of_sq_le_sq_of_nonneg hb
  rw [wTwo_eq_wForm hP hW, wTwo_eq_wForm hP hW]
  exact div_le_div_of_nonneg_right (wForm_proj_le hP.θ_pos hW hz) hP.θmin_pos.le

end Projections

/-! ### Stability bounds -/

section Stability

variable [FiniteDimensional ℝ X]

lemma StabBoundW.mono {W : P.Weight} {L L' : ℝ} (hL : P.StabBoundW W L) (hLL : L ≤ L') :
    P.StabBoundW W L' := fun v z hz =>
  (hL v z hz).trans (mul_le_mul_of_nonneg_right hLL (wMax_nonneg W v))

/-- Every positive definite weight has the stability bound `θ_min^{-1/2}`. -/
lemma stabBoundW_inv_sqrt (hP : P.Standing) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) :
    P.StabBoundW W (1 / Real.sqrt P.θmin) := fun v z hz =>
  (wMax_le_wTwo hP W (P.Gv z)).trans ((wTwo_proj_le hP hW hz).trans (wTwo_le_wMax hP W v))

/-- A crude stability bound, `((∑_j θ_j) (∑_k θ_k⁻¹))^{1/2}`, valid for every positive definite
weight when `θ > 0`. -/
def crudeStab (P : ConicProgram X) : ℝ := Real.sqrt ((∑ j, P.θ j) * ∑ k, (P.θ k)⁻¹)

lemma stabBoundW_crude (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) :
    P.StabBoundW W P.crudeStab := by
  intro v z hz
  have hsθ : 0 ≤ ∑ j, P.θ j := Finset.sum_nonneg fun j _ => (hθ j).le
  have hsi : 0 ≤ ∑ k, (P.θ k)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.2 (hθ j)).le
  have hform := wForm_proj_le hθ hW hz
  have hvform : P.wForm W v ≤ (∑ j, P.θ j) * P.wMax W v ^ 2 := by
    rw [wForm, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by
      rw [← wNorm_sq (hW j)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (wNorm_nonneg _ _) (wNorm_le_wMax W v j) 2) (hθ j).le
  have hb : 0 ≤ P.crudeStab * P.wMax W v := mul_nonneg (Real.sqrt_nonneg _) (wMax_nonneg W v)
  refine wMax_le' hb fun k => ?_
  have hk : P.θ k * wNorm (W k) (P.Gv z k) ^ 2 ≤ P.wForm W (P.Gv z) := by
    rw [wNorm_sq (hW k)]
    exact Finset.single_le_sum (f := fun j => P.θ j * inner ℝ (W j (P.Gv z j)) (P.Gv z j))
      (fun j _ => mul_nonneg (hθ j).le ((hW j).nonneg _)) (Finset.mem_univ k)
  apply le_of_sq_le_sq_of_nonneg hb
  rw [mul_pow, crudeStab, Real.sq_sqrt (mul_nonneg hsθ hsi)]
  have h1 : wNorm (W k) (P.Gv z k) ^ 2 ≤ (P.θ k)⁻¹ * ((∑ j, P.θ j) * P.wMax W v ^ 2) := by
    rw [le_inv_mul_iff₀ (hθ k)]
    linarith
  have h2 : (P.θ k)⁻¹ ≤ ∑ k, (P.θ k)⁻¹ :=
    Finset.single_le_sum (f := fun j => (P.θ j)⁻¹) (fun j _ => (inv_pos.2 (hθ j)).le)
      (Finset.mem_univ k)
  calc wNorm (W k) (P.Gv z k) ^ 2 ≤ (P.θ k)⁻¹ * ((∑ j, P.θ j) * P.wMax W v ^ 2) := h1
    _ ≤ (∑ k, (P.θ k)⁻¹) * ((∑ j, P.θ j) * P.wMax W v ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg hsθ (sq_nonneg _))
    _ = (∑ j, P.θ j) * (∑ k, (P.θ k)⁻¹) * P.wMax W v ^ 2 := by ring

/-- The least stability bound is a stability bound. -/
lemma stabBoundW_stabW (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) :
    P.StabBoundW W (P.stabW W) := by
  set S := {L | 0 ≤ L ∧ P.StabBoundW W L}
  have hne : S.Nonempty := ⟨_, Real.sqrt_nonneg _, stabBoundW_crude hθ hW⟩
  intro v z hz
  -- `‖Gz‖ ≤ L ‖v‖` for every `L` in `S`, hence for their infimum
  by_contra hcon
  have hlt : P.stabW W * P.wMax W v < P.wMax W (P.Gv z) := lt_of_not_ge hcon
  have hv : 0 < P.wMax W v := by
    rcases (wMax_nonneg W v).lt_or_eq with h | h
    · exact h
    · exfalso
      have := (stabBoundW_crude hθ hW) v z hz
      rw [← h, mul_zero] at this
      rw [← h, mul_zero] at hlt
      linarith
  obtain ⟨L, hL, hLlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf S < P.wMax W (P.Gv z) / P.wMax W v by
      rw [lt_div_iff₀ hv]; exact hlt)
  have := hL.2 v z hz
  rw [lt_div_iff₀ hv] at hLlt
  linarith

lemma stabW_nonneg (hθ : ∀ k, 0 < P.θ k) {W : P.Weight} (hW : ∀ k, IsPosDef (W k)) :
    0 ≤ P.stabW W :=
  le_csInf ⟨_, Real.sqrt_nonneg _, stabBoundW_crude hθ hW⟩ fun _ hL => hL.1

lemma stabW_le {W : P.Weight} {L : ℝ} (hL0 : 0 ≤ L) (hL : P.StabBoundW W L) :
    P.stabW W ≤ L :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hL0, hL⟩

end Stability

/-! ### Interior points -/

section InteriorPoints

variable [FiniteDimensional ℝ X]

/-- `‖y_k‖_{y_k} = √ϑ_k` at an interior point. -/
lemma wNorm_H_self (hP : P.Standing) {y : P.Y} (hy : ∀ k, y k ∈ interior (P.K k))
    (k : Fin P.n) : wNorm (P.H y k) (y k) = Real.sqrt (P.ϑ k) :=
  (barrier_homogeneity (hP.cone k) (hP.barrier k) (hy k)).2.2.2

/-- `‖y‖_{y,∞} ≤ √ϑ_max`. -/
lemma wMax_H_self_le (hP : P.Standing) {y : P.Y} (hy : ∀ k, y k ∈ interior (P.K k)) :
    P.wMax (P.H y) y ≤ Real.sqrt P.ϑmax :=
  wMax_le hP fun k => by
    rw [wNorm_H_self hP hy]
    exact Real.sqrt_le_sqrt (hP.ϑ_le_ϑmax k)

/-- `0 < ‖y‖_{y,∞}`. -/
lemma wMax_H_self_pos (hP : P.Standing) {y : P.Y} (hy : ∀ k, y k ∈ interior (P.K k)) :
    0 < P.wMax (P.H y) y := by
  have k : Fin P.n := ⟨0, hP.pos⟩
  refine lt_of_lt_of_le ?_ (wNorm_le_wMax _ y k)
  rw [wNorm_H_self hP hy]
  exact Real.sqrt_pos.2 (hP.ϑ_pos k)

/-- `‖y‖²_{y,2} = ϑ̂` in the normalized norm. -/
lemma wTwo_H_self_sq (hP : P.Standing) {y : P.Y} (hy : ∀ k, y k ∈ interior (P.K k)) :
    P.wTwo (P.H y) y ^ 2 = P.ϑhat := by
  rw [wTwo_sq hP, ϑhat, ϑbar, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wNorm_H_self hP hy, Real.sq_sqrt (hP.ϑ_pos k).le]
  ring

/-- A stability bound at an interior point is nonnegative. -/
lemma stabBound_nonneg (hP : P.Standing) {y : P.Y} (hy : ∀ k, y k ∈ interior (P.K k)) {L : ℝ}
    (hL : P.StabBound y L) : 0 ≤ L := by
  obtain ⟨z, hz⟩ := exists_isProjW hP.θ_pos hP.injective (hP.posDef hy) y
  have h1 := hL y z hz
  have h2 := wMax_nonneg (P.H y) (P.Gv z)
  have h3 := wMax_H_self_pos hP hy
  by_contra hneg
  have hneg' : L < 0 := lt_of_not_ge hneg
  nlinarith [mul_neg_of_neg_of_pos hneg' h3]

/-- A speed bound at an interior point is nonnegative. -/
lemma speedBound_nonneg (hP : P.Standing) {y : P.Y} (hy : ∀ k, y k ∈ interior (P.K k)) {s : ℝ}
    (hs : P.SpeedBound y s) : 0 ≤ s := by
  obtain ⟨z, hz⟩ := exists_isProjW hP.θ_pos hP.injective (hP.posDef hy) y
  exact (wMax_nonneg _ _).trans (hs z hz)

end InteriorPoints

end ConicProgram

end IPM
