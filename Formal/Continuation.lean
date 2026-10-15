module

public import Formal.Projections

/-!
# Tools for the continuation lemmas (Lemmas 4.8 and 4.9)

Comparison of weights, the correction `B = I - W̃⁻¹ W`, the identity
`Q_{W̃} - Q_W = Q_{W̃} B (I - Q_W)` in the form of normal equations, and the numerical steps.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace IPM

/-! ### Scalar facts -/

/-- For `p ≤ s w`, `w ≤ s p`, `s ≥ 1`, `p ≥ 0`: `|p - w| ≤ (s - 1) p`. -/
lemma abs_sub_le_of_cmp {p w s : ℝ} (hp : 0 ≤ p) (hs : 1 ≤ s) (h1 : p ≤ s * w)
    (h2 : w ≤ s * p) : |p - w| ≤ (s - 1) * p := by
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith [mul_nonneg hp (sq_nonneg (s - 1))]

/-- The numerical step of Lemma 4.8. -/
lemma cont_numeric {ρ L Λ a : ℝ} (hρ : 0 ≤ ρ) (hL : 1 ≤ L) (hρL : ρ * L ≤ 1 / 20) (hΛ : 0 ≤ Λ)
    (ha : a * (1 - ρ) = 1) (h : Λ ≤ a ^ 2 * (L + Λ * (a ^ 2 - 1) * (1 + L))) :
    Λ ≤ 3 / 2 * L := by
  have hρ20 : ρ ≤ 1 / 20 := by nlinarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have ha0 : 0 < a := by nlinarith
  have ha1 : 1 ≤ a := by nlinarith
  have ha2 : a ≤ 20 / 19 := by nlinarith
  have e2 : a ^ 2 * (1 - ρ) ^ 2 = 1 := by rw [← mul_pow, ha, one_pow]
  have e : a ^ 2 - 1 = a ^ 2 * (2 * ρ - ρ ^ 2) := by linear_combination e2
  have hz : a ^ 2 - 1 ≤ 2 * ρ * a ^ 2 := by rw [e]; nlinarith [sq_nonneg (a * ρ)]
  have hc : (a ^ 2 - 1) * (1 + L) ≤ a ^ 2 / 5 := by
    calc (a ^ 2 - 1) * (1 + L) ≤ (2 * ρ * a ^ 2) * (2 * L) :=
          mul_le_mul hz (by linarith) (by linarith)
            (mul_nonneg (mul_nonneg two_pos.le hρ) (sq_nonneg a))
      _ = 4 * a ^ 2 * (ρ * L) := by ring
      _ ≤ 4 * a ^ 2 * (1 / 20) := mul_le_mul_of_nonneg_left hρL (by positivity)
      _ = a ^ 2 / 5 := by ring
  have h3 : Λ * (a ^ 2 - 1) * (1 + L) ≤ Λ * (a ^ 2 / 5) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc hΛ
  have h4 : Λ ≤ a ^ 2 * (L + Λ * (a ^ 2 / 5)) :=
    h.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a))
  have hs : a ^ 2 ≤ 400 / 361 := by nlinarith
  have hs1 : 1 ≤ a ^ 2 := by nlinarith
  have hq : a ^ 2 ≤ 3 / 2 * (1 - a ^ 2 * a ^ 2 / 5) := by
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ a ^ 2)]
  have hpos : 0 < 1 - a ^ 2 * a ^ 2 / 5 := by nlinarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have h5 : Λ * (1 - a ^ 2 * a ^ 2 / 5) ≤ 3 / 2 * L * (1 - a ^ 2 * a ^ 2 / 5) := by
    nlinarith [mul_le_mul_of_nonneg_left hq hL0]
  exact le_of_mul_le_mul_right h5 hpos

/-! ### Comparison of weights -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `⟨W' v, v⟩ ≤ c² ⟨W v, v⟩` gives `‖v‖_{W'} ≤ c ‖v‖_W`. -/
lemma wNorm_le_of_quad {W W' : E →L[ℝ] E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, inner ℝ (W' v) v ≤ c ^ 2 * inner ℝ (W v) v) (v : E) :
    wNorm W' v ≤ c * wNorm W v := by
  have e : Real.sqrt (c ^ 2 * inner ℝ (W v) v) = c * wNorm W v := by
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, wNorm]
  exact (Real.sqrt_le_sqrt (h v)).trans_eq e

/-- The correction `q = W'⁻¹ (W' - W) r` is bounded by `ζ` in the norm of `W'` when
`|⟨W' x, x⟩ - ⟨W x, x⟩| ≤ ζ ⟨W' x, x⟩`. -/
lemma wNorm_corr_le [FiniteDimensional ℝ E] {W W' : E →L[ℝ] E} (hW : IsPosDef W) (hW' : IsPosDef W') {ζ : ℝ}
    (hζ : 0 ≤ ζ) (h : ∀ x, |inner ℝ (W' x) x - inner ℝ (W x) x| ≤ ζ * inner ℝ (W' x) x)
    {r q : E} (hq : W' q = W' r - W r) : wNorm W' q ≤ ζ * wNorm W' r := by
  have hSx : ∀ x, (W' - W) x = W' x - W x := fun x => rfl
  have hS : ∀ x y, inner ℝ ((W' - W) x) y = inner ℝ ((W' - W) y) x := by
    intro x y
    rw [hSx, hSx, inner_sub_left, inner_sub_left, hW'.symm x y, hW.symm x y]
  have key := abs_inner_le_of_quad_le hW' hS
    (fun x => by rw [hSx, inner_sub_left]; exact h x) r q
  have e : inner ℝ (W' q) q = inner ℝ ((W' - W) r) q := by rw [hq, hSx]
  have hsq : wNorm W' q * wNorm W' q ≤ ζ * wNorm W' r * wNorm W' q := by
    rw [← sq, wNorm_sq hW', e]
    exact (le_abs_self _).trans key
  rcases (wNorm_nonneg W' q).lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right hsq hpos
  · rw [← hzero]; exact mul_nonneg hζ (wNorm_nonneg _ _)

end Operators

namespace ConicProgram

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : ConicProgram X}

lemma Gv_zero : P.Gv (0 : X) = 0 := by
  ext k : 1
  simp [Gv]

lemma Gv_add (x x' : X) : P.Gv (x + x') = P.Gv x + P.Gv x' := by
  ext k : 1
  simp [Gv]

lemma Gv_sub (x x' : X) : P.Gv (x - x') = P.Gv x - P.Gv x' := by
  ext k : 1
  simp [Gv]

/-- `‖v‖_{W',∞} ≤ c ‖v‖_{W,∞}` from the nodewise comparison. -/
lemma wMax_le_of_quad {W W' : P.Weight} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k v, inner ℝ (W' k v) v ≤ c ^ 2 * inner ℝ (W k v) v) (v : P.Y) :
    P.wMax W' v ≤ c * P.wMax W v :=
  wMax_le' (mul_nonneg hc (wMax_nonneg W v)) fun k =>
    (wNorm_le_of_quad hc (h k) (v k)).trans (mul_le_mul_of_nonneg_left (wNorm_le_wMax W v k) hc)

/-- The numerical step of Lemma 4.9. -/
lemma speed_numeric {ρ L a s t σ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 ≤ L) (hρL : ρ * L ≤ 1 / 20)
    (ha : a * (1 - ρ) = 1) (hs : 0 ≤ s) (hsσ : s ≤ σ) (ht : 0 ≤ t) (htσ : t ≤ σ) (hσ : 1 ≤ σ) :
    3 / 2 * L * (a * ρ) + a * s + 3 / 2 * L * ((a ^ 2 - 1) * (a * (t + s))) ≤ 3 / 2 * σ := by
  have hρ20 : ρ ≤ 1 / 20 := by nlinarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have ha0 : 0 < a := by nlinarith
  have ha2 : a ≤ 20 / 19 := by nlinarith
  have e2 : a ^ 2 * (1 - ρ) ^ 2 = 1 := by rw [← mul_pow, ha, one_pow]
  have e : a ^ 2 - 1 = a ^ 2 * (2 * ρ - ρ ^ 2) := by linear_combination e2
  have hz : a ^ 2 - 1 ≤ 2 * ρ * a ^ 2 := by rw [e]; nlinarith [sq_nonneg (a * ρ)]
  have hσ0 : 0 ≤ σ := by linarith
  have h1 : 3 / 2 * L * (a * ρ) ≤ 3 / 40 * a * σ := by
    calc 3 / 2 * L * (a * ρ) = 3 / 2 * a * (ρ * L) := by ring
      _ ≤ 3 / 2 * a * (1 / 20) := mul_le_mul_of_nonneg_left hρL (by positivity)
      _ = 3 / 40 * a * 1 := by ring
      _ ≤ 3 / 40 * a * σ := mul_le_mul_of_nonneg_left hσ (by positivity)
  have h2 : a * s ≤ a * σ := mul_le_mul_of_nonneg_left hsσ ha0.le
  have h3 : 3 / 2 * L * ((a ^ 2 - 1) * (a * (t + s))) ≤ 3 / 10 * a ^ 3 * σ := by
    have e1 : (a ^ 2 - 1) * (a * (t + s)) ≤ (2 * ρ * a ^ 2) * (a * (2 * σ)) :=
      mul_le_mul hz (mul_le_mul_of_nonneg_left (by linarith) ha0.le)
        (mul_nonneg ha0.le (add_nonneg ht hs)) (by positivity)
    calc 3 / 2 * L * ((a ^ 2 - 1) * (a * (t + s)))
        ≤ 3 / 2 * L * ((2 * ρ * a ^ 2) * (a * (2 * σ))) :=
          mul_le_mul_of_nonneg_left e1 (by linarith)
      _ = 6 * a ^ 3 * σ * (ρ * L) := by ring
      _ ≤ 6 * a ^ 3 * σ * (1 / 20) := mul_le_mul_of_nonneg_left hρL (by positivity)
      _ = 3 / 10 * a ^ 3 * σ := by ring
  have ha3 : a ^ 3 ≤ (20 / 19) ^ 3 := pow_le_pow_left₀ ha0.le ha2 3
  have hA : 3 / 40 * a + a + 3 / 10 * a ^ 3 ≤ 3 / 2 := by nlinarith
  calc 3 / 2 * L * (a * ρ) + a * s + 3 / 2 * L * ((a ^ 2 - 1) * (a * (t + s)))
      ≤ 3 / 40 * a * σ + a * σ + 3 / 10 * a ^ 3 * σ := by linarith
    _ = (3 / 40 * a + a + 3 / 10 * a ^ 3) * σ := by ring
    _ ≤ 3 / 2 * σ := mul_le_mul_of_nonneg_right hA hσ0

/-- The consequences of `(1 - ρ)² W ⪯ W' ⪯ (1 - ρ)⁻² W`. -/
lemma cmp_consequences {W W' : P.Weight} (hW' : ∀ k, IsPosDef (W' k)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hcmp : ∀ k v, (1 - ρ) ^ 2 * inner ℝ (W k v) v ≤ inner ℝ (W' k v) v ∧
      inner ℝ (W' k v) v ≤ inner ℝ (W k v) v / (1 - ρ) ^ 2) :
    (∀ v, P.wMax W' v ≤ (1 - ρ)⁻¹ * P.wMax W v) ∧ (∀ v, P.wMax W v ≤ (1 - ρ)⁻¹ * P.wMax W' v) ∧
      ∀ k x, |inner ℝ (W' k x) x - inner ℝ (W k x) x| ≤
        ((1 - ρ)⁻¹ ^ 2 - 1) * inner ℝ (W' k x) x := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have ha0 : 0 ≤ (1 - ρ)⁻¹ := (inv_pos.2 h1ρ).le
  have ha1 : 1 ≤ (1 - ρ)⁻¹ := by rw [one_le_inv₀ h1ρ]; linarith
  have hup : ∀ k v, inner ℝ (W' k v) v ≤ (1 - ρ)⁻¹ ^ 2 * inner ℝ (W k v) v := fun k v => by
    rw [inv_pow, ← div_eq_inv_mul]; exact (hcmp k v).2
  have hlo : ∀ k v, inner ℝ (W k v) v ≤ (1 - ρ)⁻¹ ^ 2 * inner ℝ (W' k v) v := fun k v => by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos h1ρ 2), mul_comm]
    exact (hcmp k v).1
  exact ⟨wMax_le_of_quad ha0 hup, wMax_le_of_quad ha0 hlo, fun k x =>
    abs_sub_le_of_cmp ((hW' k).nonneg x) (one_le_pow₀ ha1) (hup k x) (hlo k x)⟩

variable [FiniteDimensional ℝ X]

/-- The projections for two weights differ by the projection of the correction:
`Q_{W'} v - Q_W v = Q_{W'} b` with `W' b = (W' - W)(v - Q_W v)`, which is
`Q_{W'} - Q_W = Q_{W'} B (I - Q_W)` for `B = I - W'⁻¹ W`. -/
lemma isProjW_corr (hθ : ∀ k, 0 < P.θ k) {W W' : P.Weight} (hW : ∀ k, IsPosDef (W k))
    (hW' : ∀ k, IsPosDef (W' k)) {v b : P.Y} {z z' : X} (hz : P.IsProjW W v z)
    (hz' : P.IsProjW W' v z')
    (hb : ∀ k, W' k (b k) = W' k (v k - P.G k z) - W k (v k - P.G k z)) :
    P.IsProjW W' b (z' - z) := by
  rw [isProjW_iff' hθ hW'] at hz' ⊢
  rw [isProjW_iff' hθ hW] at hz
  intro x
  have e : ∀ k, W' k (P.G k (z' - z) - b k) =
      W' k (P.G k z' - v k) - W k (P.G k z - v k) := by
    intro k
    simp only [map_sub, hb k]
    abel
  simp only [e, inner_sub_left, mul_sub, Finset.sum_sub_distrib, hz x, hz' x, sub_zero]

end ConicProgram

end IPM
