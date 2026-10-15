module

public import Formal.Defs.Barriers

/-!
# Positive definite weights and their norms

Facts about the norm `‖v‖_W = ⟨W v, v⟩^{1/2}` and the dual norm
`‖w‖*_W = sup {⟨w, v⟩ : ‖v‖_W ≤ 1}` of a symmetric positive definite operator `W` on a
finite-dimensional real inner product space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IPM

/-- From `x² ≤ y²` and `y ≥ 0`, `x ≤ y`. -/
lemma le_of_sq_le_sq_of_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  have h' := lt_of_not_ge hxy
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Basic

variable {W : E →L[ℝ] E}

lemma IsPosDef.symm (hW : IsPosDef W) (v w : E) : inner ℝ (W v) w = inner ℝ (W w) v := by
  rw [hW.1, real_inner_comm]

lemma IsPosDef.nonneg (hW : IsPosDef W) (v : E) : 0 ≤ inner ℝ (W v) v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (hW.2 v hv).le

lemma wNorm_nonneg (W : E →L[ℝ] E) (v : E) : 0 ≤ wNorm W v := Real.sqrt_nonneg _

lemma wNorm_sq (hW : IsPosDef W) (v : E) : wNorm W v ^ 2 = inner ℝ (W v) v :=
  Real.sq_sqrt (hW.nonneg v)

lemma wNorm_zero (W : E →L[ℝ] E) : wNorm W 0 = 0 := by simp [wNorm]

lemma wNorm_smul (W : E →L[ℝ] E) (c : ℝ) (v : E) : wNorm W (c • v) = |c| * wNorm W v := by
  unfold wNorm
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma wNorm_neg (W : E →L[ℝ] E) (v : E) : wNorm W (-v) = wNorm W v := by
  rw [← neg_one_smul ℝ v, wNorm_smul]; simp

lemma wNorm_pos (hW : IsPosDef W) {v : E} (hv : v ≠ 0) : 0 < wNorm W v :=
  Real.sqrt_pos.2 (hW.2 v hv)

lemma wNorm_eq_zero (hW : IsPosDef W) {v : E} : wNorm W v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    exact (wNorm_pos hW hv).ne' h
  · rintro rfl; exact wNorm_zero W

/-- Cauchy–Schwarz for a symmetric positive semidefinite form. -/
lemma abs_inner_le_wNorm (hW : IsPosDef W) (v w : E) :
    |inner ℝ (W v) w| ≤ wNorm W v * wNorm W w := by
  have key : inner ℝ (W v) w ^ 2 ≤ inner ℝ (W v) v * inner ℝ (W w) w := by
    -- the discriminant of `t ↦ ⟨W(v + t w), v + t w⟩ ≥ 0`
    have h : ∀ t : ℝ, 0 ≤ inner ℝ (W w) w * (t * t) + 2 * inner ℝ (W v) w * t
        + inner ℝ (W v) v := by
      intro t
      have := hW.nonneg (v + t • w)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right] at this
      rw [hW.symm w v] at this
      linarith
    have := discrim_le_zero h
    unfold discrim at this
    nlinarith
  have h2 : |inner ℝ (W v) w| ^ 2 ≤ (wNorm W v * wNorm W w) ^ 2 := by
    rw [sq_abs, mul_pow, wNorm_sq hW, wNorm_sq hW]; exact key
  exact le_of_sq_le_sq_of_nonneg (mul_nonneg (wNorm_nonneg W v) (wNorm_nonneg W w)) h2

lemma inner_le_wNorm (hW : IsPosDef W) (v w : E) :
    inner ℝ (W v) w ≤ wNorm W v * wNorm W w :=
  (le_abs_self _).trans (abs_inner_le_wNorm hW v w)

lemma wNorm_add_le (hW : IsPosDef W) (v w : E) : wNorm W (v + w) ≤ wNorm W v + wNorm W w := by
  have hs : wNorm W (v + w) ^ 2 ≤ (wNorm W v + wNorm W w) ^ 2 := by
    rw [wNorm_sq hW, add_sq, wNorm_sq hW, wNorm_sq hW]
    simp only [map_add, inner_add_left, inner_add_right]
    have := inner_le_wNorm hW v w
    rw [hW.symm w v]
    nlinarith
  exact le_of_sq_le_sq_of_nonneg (add_nonneg (wNorm_nonneg W v) (wNorm_nonneg W w)) hs

lemma wNorm_sub_le (hW : IsPosDef W) (v w : E) : wNorm W (v - w) ≤ wNorm W v + wNorm W w := by
  rw [sub_eq_add_neg]
  exact (wNorm_add_le hW v (-w)).trans (by rw [wNorm_neg])

end Basic

section FiniteDim

variable [FiniteDimensional ℝ E] {W : E →L[ℝ] E}

/-- A positive definite form is coercive in finite dimension. -/
lemma IsPosDef.coercive (hW : IsPosDef W) : ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (W v) v := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨1, one_pos, fun v => ?_⟩
    rw [Subsingleton.elim v 0]; simp
  have hS : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hcont : Continuous fun v : E => inner ℝ (W v) v := by fun_prop
  obtain ⟨v₀, hv₀, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  have hv₀0 : v₀ ≠ 0 := by
    intro h; rw [h] at hv₀; simp at hv₀
  refine ⟨inner ℝ (W v₀) v₀, hW.2 v₀ hv₀0, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have := hmin hu
  simp only [Set.mem_ofPred_eq, map_smul, real_inner_smul_left, real_inner_smul_right] at this
  have h2 : ‖v‖⁻¹ * (‖v‖⁻¹ * inner ℝ (W v) v) = inner ℝ (W v) v / ‖v‖ ^ 2 := by
    field_simp
  rw [h2, le_div_iff₀ (by positivity)] at this
  linarith

/-- The norm of `W` bounds the Euclidean norm. -/
lemma IsPosDef.norm_le_wNorm (hW : IsPosDef W) : ∃ c > 0, ∀ v : E, ‖v‖ ≤ c * wNorm W v := by
  obtain ⟨c, hc, h⟩ := hW.coercive
  refine ⟨1 / Real.sqrt c, by positivity, fun v => ?_⟩
  have hsq : ‖v‖ ^ 2 ≤ (1 / Real.sqrt c * wNorm W v) ^ 2 := by
    rw [mul_pow, wNorm_sq hW, div_pow, Real.sq_sqrt hc.le, one_pow]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
    linarith [h v]
  exact le_of_sq_le_sq_of_nonneg (mul_nonneg (by positivity) (wNorm_nonneg W v)) hsq

lemma wDualNorm_bddAbove (hW : IsPosDef W) (w : E) :
    BddAbove ((fun v => inner ℝ w v) '' {v | wNorm W v ≤ 1}) := by
  obtain ⟨c, hc, h⟩ := hW.norm_le_wNorm
  refine ⟨‖w‖ * c, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  calc inner ℝ w v ≤ ‖w‖ * ‖v‖ := real_inner_le_norm w v
    _ ≤ ‖w‖ * (c * wNorm W v) := by gcongr; exact h v
    _ ≤ ‖w‖ * (c * 1) := by gcongr; exact hv
    _ = ‖w‖ * c := by ring

lemma wDualNorm_nonneg (hW : IsPosDef W) (w : E) : 0 ≤ wDualNorm W w := by
  unfold wDualNorm
  refine le_csSup_of_le (wDualNorm_bddAbove hW w) ⟨0, by simp [wNorm_zero], rfl⟩ ?_
  simp

/-- `⟨w, v⟩ ≤ ‖w‖*_W ‖v‖_W`. -/
lemma inner_le_wDualNorm_mul (hW : IsPosDef W) (w v : E) :
    inner ℝ w v ≤ wDualNorm W w * wNorm W v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [wNorm_zero]
  have hn := wNorm_pos hW hv
  have hmem : (wNorm W v)⁻¹ • v ∈ {v | wNorm W v ≤ 1} := by
    simp only [Set.mem_ofPred_eq, wNorm_smul, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne',
      le_refl]
  have := le_csSup (wDualNorm_bddAbove hW w) ⟨_, hmem, rfl⟩
  simp only [real_inner_smul_right] at this
  unfold wDualNorm
  rw [inv_mul_le_iff₀ hn] at this
  linarith [mul_comm (wNorm W v) (sSup ((fun v => inner ℝ w v) '' {v | wNorm W v ≤ 1}))]

lemma abs_inner_le_wDualNorm_mul (hW : IsPosDef W) (w v : E) :
    |inner ℝ w v| ≤ wDualNorm W w * wNorm W v := by
  rw [abs_le]
  constructor
  · have := inner_le_wDualNorm_mul hW w (-v)
    rw [inner_neg_right, wNorm_neg] at this
    linarith
  · exact inner_le_wDualNorm_mul hW w v

omit [FiniteDimensional ℝ E] in
/-- If `⟨w, v⟩ ≤ c ‖v‖_W` for all `v`, then `‖w‖*_W ≤ c`. -/
lemma wDualNorm_le (_hW : IsPosDef W) {w : E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, inner ℝ w v ≤ c * wNorm W v) : wDualNorm W w ≤ c := by
  unfold wDualNorm
  refine csSup_le ⟨0, 0, by simp [wNorm_zero], by simp⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  calc inner ℝ w v ≤ c * wNorm W v := h v
    _ ≤ c * 1 := by gcongr; exact hv
    _ = c := mul_one c

lemma wDualNorm_neg (hW : IsPosDef W) (w : E) : wDualNorm W (-w) = wDualNorm W w := by
  apply le_antisymm
  · refine wDualNorm_le hW (wDualNorm_nonneg hW w) fun v => ?_
    rw [inner_neg_left]
    have := abs_inner_le_wDualNorm_mul hW w v
    rw [abs_le] at this
    linarith
  · refine wDualNorm_le hW (wDualNorm_nonneg hW (-w)) fun v => ?_
    have := abs_inner_le_wDualNorm_mul hW (-w) v
    rw [abs_le, inner_neg_left] at this
    linarith

/-- The dual norm of `W v` is the norm of `v`. -/
lemma wDualNorm_apply (hW : IsPosDef W) (v : E) : wDualNorm W (W v) = wNorm W v := by
  apply le_antisymm
  · refine wDualNorm_le hW (wNorm_nonneg W v) fun x => ?_
    exact inner_le_wNorm hW v x
  · rcases eq_or_ne v 0 with rfl | hv
    · rw [wNorm_zero]; exact wDualNorm_nonneg hW _
    have hn := wNorm_pos hW hv
    have := inner_le_wDualNorm_mul hW (W v) v
    rw [← wNorm_sq hW v, sq] at this
    exact le_of_mul_le_mul_right this hn

/-- If `a² ⟨W v, v⟩ ≤ ⟨W' v, v⟩` for all `v`, with `a > 0`, then `‖w‖*_{W'} ≤ ‖w‖*_W / a`. -/
lemma wDualNorm_le_of_le (hW : IsPosDef W) {W' : E →L[ℝ] E} (hW' : IsPosDef W') {a : ℝ}
    (ha : 0 < a) (h : ∀ v, a ^ 2 * inner ℝ (W v) v ≤ inner ℝ (W' v) v) (w : E) :
    wDualNorm W' w ≤ wDualNorm W w / a := by
  refine wDualNorm_le hW' (div_nonneg (wDualNorm_nonneg hW w) ha.le) fun v => ?_
  have hn : a * wNorm W v ≤ wNorm W' v := by
    have h1 : (a * wNorm W v) ^ 2 ≤ wNorm W' v ^ 2 := by
      rw [mul_pow, wNorm_sq hW, wNorm_sq hW']; exact h v
    exact le_of_sq_le_sq_of_nonneg (wNorm_nonneg W' v) h1
  calc inner ℝ w v ≤ wDualNorm W w * wNorm W v := inner_le_wDualNorm_mul hW w v
    _ = wDualNorm W w / a * (a * wNorm W v) := by field_simp
    _ ≤ wDualNorm W w / a * wNorm W' v := by
        gcongr
        exact div_nonneg (wDualNorm_nonneg hW w) ha.le

lemma wDualNorm_zero (hW : IsPosDef W) : wDualNorm W 0 = 0 :=
  le_antisymm (wDualNorm_le hW le_rfl fun v => by simp) (wDualNorm_nonneg hW 0)

/-- A symmetric `S` with `|⟨S x, x⟩| ≤ α ⟨H x, x⟩` has `|⟨S x, y⟩| ≤ α ‖x‖_H ‖y‖_H`. -/
lemma abs_inner_le_of_quad_le (hW : IsPosDef W) {S : E →L[ℝ] E}
    (hS : ∀ x y, inner ℝ (S x) y = inner ℝ (S y) x) {α : ℝ}
    (h : ∀ x, |inner ℝ (S x) x| ≤ α * inner ℝ (W x) x) (x y : E) :
    |inner ℝ (S x) y| ≤ α * wNorm W x * wNorm W y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [wNorm_zero]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [wNorm_zero]
  have ha := wNorm_pos hW hx
  have hb := wNorm_pos hW hy
  set a := wNorm W x
  set b := wNorm W y
  set c : ℝ := Real.sqrt (b / a) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (div_pos hb ha)
  have hc2 : c ^ 2 = b / a := Real.sq_sqrt (div_pos hb ha).le
  have hα : 0 ≤ α := by
    have h1 := h x
    have h2 := hW.2 x hx
    by_contra hneg
    have : α * inner ℝ (W x) x < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) h2
    linarith [abs_nonneg (inner ℝ (S x) x)]
  set x₁ := c • x + c⁻¹ • y
  set x₂ := c • x - c⁻¹ • y
  have hdiff : inner ℝ (S x₁) x₁ - inner ℝ (S x₂) x₂ = 4 * inner ℝ (S x) y := by
    simp only [x₁, x₂, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hS y x]
    field_simp
    ring
  have hsum : inner ℝ (W x₁) x₁ + inner ℝ (W x₂) x₂ =
      2 * c ^ 2 * inner ℝ (W x) x + 2 * c⁻¹ ^ 2 * inner ℝ (W y) y := by
    simp only [x₁, x₂, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hW.symm y x]
    field_simp
    ring
  have hq : 2 * c ^ 2 * inner ℝ (W x) x + 2 * c⁻¹ ^ 2 * inner ℝ (W y) y = 4 * (a * b) := by
    rw [← wNorm_sq hW x, ← wNorm_sq hW y, inv_pow, hc2]
    field_simp
    ring
  have h4 : 4 * |inner ℝ (S x) y| ≤ α * (4 * (a * b)) := by
    calc 4 * |inner ℝ (S x) y| = |inner ℝ (S x₁) x₁ - inner ℝ (S x₂) x₂| := by
          rw [hdiff, abs_mul]; norm_num
      _ ≤ |inner ℝ (S x₁) x₁| + |inner ℝ (S x₂) x₂| := abs_sub _ _
      _ ≤ α * inner ℝ (W x₁) x₁ + α * inner ℝ (W x₂) x₂ := add_le_add (h x₁) (h x₂)
      _ = α * (4 * (a * b)) := by rw [← mul_add, hsum, hq]
  nlinarith

lemma wDualNorm_add_le (hW : IsPosDef W) (w w' : E) :
    wDualNorm W (w + w') ≤ wDualNorm W w + wDualNorm W w' := by
  refine wDualNorm_le hW (add_nonneg (wDualNorm_nonneg hW w) (wDualNorm_nonneg hW w'))
    fun v => ?_
  rw [inner_add_left, add_mul]
  exact add_le_add (inner_le_wDualNorm_mul hW w v) (inner_le_wDualNorm_mul hW w' v)

lemma wDualNorm_smul (hW : IsPosDef W) (c : ℝ) (w : E) :
    wDualNorm W (c • w) = |c| * wDualNorm W w := by
  apply le_antisymm
  · refine wDualNorm_le hW (mul_nonneg (abs_nonneg c) (wDualNorm_nonneg hW w)) fun v => ?_
    rw [real_inner_smul_left]
    calc c * inner ℝ w v ≤ |c * inner ℝ w v| := le_abs_self _
      _ = |c| * |inner ℝ w v| := abs_mul _ _
      _ ≤ |c| * (wDualNorm W w * wNorm W v) := by
          gcongr; exact abs_inner_le_wDualNorm_mul hW w v
      _ = |c| * wDualNorm W w * wNorm W v := by ring
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [wDualNorm_zero hW]
    have := wDualNorm_le hW (c := wDualNorm W (c • w) / |c|)
      (div_nonneg (wDualNorm_nonneg hW _) (abs_nonneg c)) (w := w) fun v => by
        have h1 := abs_inner_le_wDualNorm_mul hW (c • w) v
        rw [real_inner_smul_left, abs_mul] at h1
        have hc' : 0 < |c| := abs_pos.2 hc
        rw [div_mul_eq_mul_div, le_div_iff₀ hc']
        calc inner ℝ w v * |c| ≤ |inner ℝ w v| * |c| := by gcongr; exact le_abs_self _
          _ = |c| * |inner ℝ w v| := mul_comm _ _
          _ ≤ wDualNorm W (c • w) * wNorm W v := h1
    rw [le_div_iff₀ (abs_pos.2 hc)] at this
    linarith [mul_comm (wDualNorm W w) |c|]

lemma wDualNorm_sub_le (hW : IsPosDef W) (w w' : E) :
    wDualNorm W (w - w') ≤ wDualNorm W w + wDualNorm W w' := by
  rw [sub_eq_add_neg]
  exact (wDualNorm_add_le hW w (-w')).trans (by rw [wDualNorm_neg hW])

end FiniteDim

/-- Minkowski's inequality for a weighted `ℓ²` sum. -/
lemma sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Real.sqrt (∑ i ∈ s, w i * (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, w i * a i ^ 2) + Real.sqrt (∑ i ∈ s, w i * b i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, w i * a i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hB : 0 ≤ ∑ i ∈ s, w i * b i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  -- Cauchy–Schwarz for the cross term
  have hcs : (∑ i ∈ s, w i * a i * b i) ^ 2 ≤ (∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * a i)
      (fun i => Real.sqrt (w i) * b i)
    convert this using 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i) =
        Real.sqrt (w i) ^ 2 * a i * b i by ring, Real.sq_sqrt (hw i)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw i)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw i)]
  have hcross : ∑ i ∈ s, w i * a i * b i ≤
      Real.sqrt (∑ i ∈ s, w i * a i ^ 2) * Real.sqrt (∑ i ∈ s, w i * b i ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hcs
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have e : ∑ i ∈ s, w i * (a i + b i) ^ 2 =
      ∑ i ∈ s, w i * a i ^ 2 + 2 * ∑ i ∈ s, w i * a i * b i + ∑ i ∈ s, w i * b i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  linarith

/-- Cauchy–Schwarz for a weighted sum. -/
lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, w i * a i * b i ≤
      Real.sqrt (∑ i ∈ s, w i * a i ^ 2) * Real.sqrt (∑ i ∈ s, w i * b i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, w i * a i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hcs : (∑ i ∈ s, w i * a i * b i) ^ 2 ≤ (∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * a i)
      (fun i => Real.sqrt (w i) * b i)
    convert this using 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i) =
        Real.sqrt (w i) ^ 2 * a i * b i by ring, Real.sq_sqrt (hw i)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw i)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw i)]
  rw [← Real.sqrt_mul hA]
  exact Real.le_sqrt_of_sq_le hcs

end IPM
