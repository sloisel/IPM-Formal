module

public import Mathlib

/-!
# Polarization of symmetric trilinear forms

If a symmetric trilinear form `T` satisfies `|T(v, v, v)| ≤ 2 q(v)^{3/2}` for a positive definite
quadratic form `q`, then `|T(v, z, z)| ≤ 2 q(v)^{1/2} q(z)`. This is the case of Banach's theorem on
symmetric multilinear forms that self-concordance needs (see `formalization.tex`, Section
`s:algorithm`). The proof reduces to a plane and uses the three-point identity `three_point`, which
writes `A cos φ + B sin φ` as a convex combination of values of a binary cubic form on the unit
circle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Real

namespace IPM

/-! ### The three-point identity -/

/-- The weight `(4 cos² γ - 1)² / 9` of the three-point identity. -/
def tpWeight (γ : ℝ) : ℝ := (4 * cos γ ^ 2 - 1) ^ 2 / 9

/-- The binary cubic form `A c³ + 3B c² s + 3C c s² + D s³` at `(c, s) = (cos γ, sin γ)`. -/
def tpCubic (A B C D γ : ℝ) : ℝ :=
  A * cos γ ^ 3 + 3 * B * cos γ ^ 2 * sin γ + 3 * C * cos γ * sin γ ^ 2 + D * sin γ ^ 3

lemma tpWeight_nonneg (γ : ℝ) : 0 ≤ tpWeight γ := by
  unfold tpWeight; positivity

lemma cos_add_two_pi_div_three (x : ℝ) : cos (x + 2 * π / 3) = -cos x / 2 - √3 * sin x / 2 := by
  have h1 : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have h2 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [Real.cos_add, h1, h2]; ring

lemma sin_add_two_pi_div_three (x : ℝ) : sin (x + 2 * π / 3) = √3 * cos x / 2 - sin x / 2 := by
  have h1 : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have h2 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [Real.sin_add, h1, h2]; ring

lemma cos_add_four_pi_div_three (x : ℝ) : cos (x + 4 * π / 3) = -cos x / 2 + √3 * sin x / 2 := by
  have h1 : cos (4 * π / 3) = -1 / 2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have h2 : sin (4 * π / 3) = -(√3 / 2) := by
    rw [show 4 * π / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  rw [Real.cos_add, h1, h2]; ring

lemma sin_add_four_pi_div_three (x : ℝ) : sin (x + 4 * π / 3) = -(√3 * cos x / 2) - sin x / 2 := by
  have h1 : cos (4 * π / 3) = -1 / 2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have h2 : sin (4 * π / 3) = -(√3 / 2) := by
    rw [show 4 * π / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  rw [Real.sin_add, h1, h2]; ring

/-- The weights of the three-point identity sum to `1`. -/
theorem tpWeight_sum (β : ℝ) :
    tpWeight β + tpWeight (β + 2 * π / 3) + tpWeight (β + 4 * π / 3) = 1 := by
  simp only [tpWeight, cos_add_two_pi_div_three, cos_add_four_pi_div_three]
  have hcs : cos β ^ 2 + sin β ^ 2 = 1 := cos_sq_add_sin_sq β
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set c := cos β
  set s := sin β
  set r := √3
  linear_combination (2*c^2 + 2*s^2 + 2/3) * hcs + (4*c^2*s^2/3 + 2*r^2*s^4/9 + 2*s^4/3 - 4*s^2/9) * hr

/-- **The three-point identity.**  `A cos 3β + B sin 3β` is the combination, with the nonnegative
weights `tpWeight` summing to `1`, of the values of the cubic form `tpCubic A B C D` at
`β`, `β + 2π/3` and `β + 4π/3`. -/
theorem three_point (β A B C D : ℝ) :
    tpWeight β * tpCubic A B C D β + tpWeight (β + 2 * π / 3) * tpCubic A B C D (β + 2 * π / 3)
      + tpWeight (β + 4 * π / 3) * tpCubic A B C D (β + 4 * π / 3)
      = A * cos (3 * β) + B * sin (3 * β) := by
  have hcs : cos β ^ 2 + sin β ^ 2 = 1 := cos_sq_add_sin_sq β
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hA : tpWeight β * cos β ^ 3 + tpWeight (β + 2 * π / 3) * cos (β + 2 * π / 3) ^ 3
      + tpWeight (β + 4 * π / 3) * cos (β + 4 * π / 3) ^ 3 = cos (3 * β) := by
    simp only [tpWeight, cos_add_two_pi_div_three, cos_add_four_pi_div_three, Real.cos_three_mul]
    set c := cos β
    set s := sin β
    set r := √3
    linear_combination (7*c^5/4 - 7*c^3*s^2/2 + 11*c^3/12 - 21*c*s^4/4 - 11*c*s^2/4 - 3*c) * hcs
      + (-7*c^5*s^2/12 - 35*c^3*r^2*s^4/36 - 35*c^3*s^4/12 + 5*c^3*s^2/9 - 7*c*r^4*s^6/36
        - 7*c*r^2*s^6/12 + 5*c*r^2*s^4/18 - 7*c*s^6/4 + 5*c*s^4/6 - c*s^2/12) * hr
  have hB : tpWeight β * (cos β ^ 2 * sin β)
      + tpWeight (β + 2 * π / 3) * (cos (β + 2 * π / 3) ^ 2 * sin (β + 2 * π / 3))
      + tpWeight (β + 4 * π / 3) * (cos (β + 4 * π / 3) ^ 2 * sin (β + 4 * π / 3))
      = sin (3 * β) / 3 := by
    simp only [tpWeight, cos_add_two_pi_div_three, cos_add_four_pi_div_three,
      sin_add_two_pi_div_three, sin_add_four_pi_div_three, Real.sin_three_mul]
    set c := cos β
    set s := sin β
    set r := √3
    linear_combination (9*c^4*s/4 + 3*c^2*s^3/2 + 3*c^2*s/4 - 3*s^5/4 - s^3/4 + s) * hcs
      + (c^6*s/6 + 5*c^4*r^2*s^3/9 + 5*c^4*s^3/4 - 2*c^4*s/9 + c^2*r^4*s^5/6 + c^2*r^2*s^5/12
        - 2*c^2*r^2*s^3/9 + c^2*s^5/4 - c^2*s^3/3 + c^2*s/18 - r^4*s^7/36 - r^2*s^7/12
        + r^2*s^5/18 - s^7/4 + s^5/6 - s^3/36) * hr
  have hC : tpWeight β * (cos β * sin β ^ 2)
      + tpWeight (β + 2 * π / 3) * (cos (β + 2 * π / 3) * sin (β + 2 * π / 3) ^ 2)
      + tpWeight (β + 4 * π / 3) * (cos (β + 4 * π / 3) * sin (β + 4 * π / 3) ^ 2) = 0 := by
    simp only [tpWeight, cos_add_two_pi_div_three, cos_add_four_pi_div_three,
      sin_add_two_pi_div_three, sin_add_four_pi_div_three]
    set c := cos β
    set s := sin β
    set r := √3
    linear_combination (-c^5/12 + c^3*s^2/6 + c^3/12 + c*s^4/4 - c*s^2/4) * hcs
      + (-c^7/36 - 5*c^5*r^2*s^2/18 - 5*c^5*s^2/9 + c^5/18 - 5*c^3*r^4*s^4/36
        + 5*c^3*r^2*s^4/36 + c^3*r^2*s^2/6 + 5*c^3*s^4/36 + c^3*s^2/6 - c^3/36
        + c*r^4*s^6/18 + c*r^2*s^6/36 - c*r^2*s^4/9 + c*s^6/12 - c*s^4/6 + c*s^2/18) * hr
  have hD : tpWeight β * sin β ^ 3 + tpWeight (β + 2 * π / 3) * sin (β + 2 * π / 3) ^ 3
      + tpWeight (β + 4 * π / 3) * sin (β + 4 * π / 3) ^ 3 = 0 := by
    simp only [tpWeight, cos_add_two_pi_div_three, cos_add_four_pi_div_three,
      sin_add_two_pi_div_three, sin_add_four_pi_div_three]
    set c := cos β
    set s := sin β
    set r := √3
    linear_combination (3*c^4*s/4 + c^2*s^3/2 + c^2*s/4 - s^5/4 - s^3/12) * hcs
      + (c^6*r^2*s/9 + c^6*s/4 + c^4*r^4*s^3/9 - c^4*r^2*s^3/6 - c^4*r^2*s/9 - c^4*s^3/6
        - c^4*s/6 - c^2*r^4*s^5/12 + c^2*r^2*s^5/12 + c^2*r^2*s^3/6 + c^2*s^5/12
        + c^2*s^3/6 - c^2*s/12 - r^2*s^7/36 - s^7/12 + s^5/18) * hr
  simp only [tpCubic]
  linear_combination A * hA + 3 * B * hB + 3 * C * hC + D * hD

/-! ### Polarization -/

section Polarization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expansion of `⟨H(c e₁ + s e₂), c e₁ + s e₂⟩`. -/
lemma quad_expand (H : E →L[ℝ] E) (e₁ e₂ : E) (c s : ℝ) :
    inner ℝ (H (c • e₁ + s • e₂)) (c • e₁ + s • e₂) =
      c ^ 2 * inner ℝ (H e₁) e₁ + c * s * (inner ℝ (H e₁) e₂ + inner ℝ (H e₂) e₁)
        + s ^ 2 * inner ℝ (H e₂) e₂ := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- Expansion of `⟨D(c e₁ + s e₂)(c e₁ + s e₂), c e₁ + s e₂⟩`. -/
lemma cubic_expand (D : E →L[ℝ] E →L[ℝ] E) (e₁ e₂ : E) (c s : ℝ) :
    inner ℝ (D (c • e₁ + s • e₂) (c • e₁ + s • e₂)) (c • e₁ + s • e₂) =
      c ^ 3 * inner ℝ (D e₁ e₁) e₁
        + c ^ 2 * s * (inner ℝ (D e₁ e₁) e₂ + inner ℝ (D e₁ e₂) e₁ + inner ℝ (D e₂ e₁) e₁)
        + c * s ^ 2 * (inner ℝ (D e₁ e₂) e₂ + inner ℝ (D e₂ e₁) e₂ + inner ℝ (D e₂ e₂) e₁)
        + s ^ 3 * inner ℝ (D e₂ e₂) e₂ := by
  simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Polarization.**  Let `H` be symmetric positive definite, `q(v) = ⟨H v, v⟩`, and `D` a
bilinear map with `D v z = D z v` and `⟨D v z, w⟩ = ⟨D v w, z⟩`, so that `T(v, z, w) = ⟨D v z, w⟩`
is a symmetric trilinear form.  If `|T(v, v, v)| ≤ 2 q(v)^{3/2}` for all `v`, then
`|T(v, z, z)| ≤ 2 q(v)^{1/2} q(z)` for all `v` and `z`. -/
theorem polarization (H : E →L[ℝ] E) (hHs : ∀ v w, inner ℝ (H v) w = inner ℝ v (H w))
    (hHp : ∀ v, v ≠ 0 → 0 < inner ℝ (H v) v) (D : E →L[ℝ] E →L[ℝ] E)
    (hD1 : ∀ v z, D v z = D z v) (hD2 : ∀ v z w, inner ℝ (D v z) w = inner ℝ (D v w) z)
    (hb : ∀ v, |inner ℝ (D v v) v| ≤ 2 * inner ℝ (H v) v ^ (3 / 2 : ℝ)) (v z : E) :
    |inner ℝ (D v z) z| ≤ 2 * Real.sqrt (inner ℝ (H v) v) * inner ℝ (H z) z := by
  -- the trivial cases
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  -- the symmetries of the trilinear form
  have hT : ∀ x y w : E, inner ℝ (D x y) w = inner ℝ (D w x) y := by
    intro x y w
    rw [hD2, hD1, hD2]
  have hHs' : ∀ x y : E, inner ℝ (H x) y = inner ℝ (H y) x := by
    intro x y; rw [hHs, real_inner_comm]
  -- normalize `z` and `v`
  have hqz := hHp z hz
  have hqv := hHp v hv
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = inner ℝ (H z) z :=
    ⟨Real.sqrt (inner ℝ (H z) z), Real.sqrt_pos.2 hqz, Real.sq_sqrt hqz.le⟩
  obtain ⟨b, hb0, hb2, hbv⟩ : ∃ b : ℝ, 0 < b ∧ b ^ 2 = inner ℝ (H v) v ∧
      b = Real.sqrt (inner ℝ (H v) v) :=
    ⟨Real.sqrt (inner ℝ (H v) v), Real.sqrt_pos.2 hqv, Real.sq_sqrt hqv.le, rfl⟩
  obtain ⟨e₁, hz_eq, he₁n⟩ : ∃ e₁ : E, z = a • e₁ ∧ inner ℝ (H e₁) e₁ = 1 := by
    refine ⟨a⁻¹ • z, by rw [smul_smul, mul_inv_cancel₀ ha0.ne', one_smul], ?_⟩
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← ha2]
    field_simp
  obtain ⟨v', hv_eq, hv'n⟩ : ∃ v' : E, v = b • v' ∧ inner ℝ (H v') v' = 1 := by
    refine ⟨b⁻¹ • v, by rw [smul_smul, mul_inv_cancel₀ hb0.ne', one_smul], ?_⟩
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← hb2]
    field_simp
  -- it suffices to bound `T(v', e₁, e₁)` by `2`
  have hscale : inner ℝ (D v z) z = b * a ^ 2 * inner ℝ (D v' e₁) e₁ := by
    rw [hz_eq, hv_eq]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left,
      real_inner_smul_right]
    ring
  suffices key : |inner ℝ (D v' e₁) e₁| ≤ 2 by
    rw [hscale, abs_mul, abs_of_pos (by positivity), ← ha2, ← hbv]
    have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ b * a ^ 2)
    linarith
  -- the bound on the cubic form at a unit vector
  have hunit : ∀ h : E, inner ℝ (H h) h = 1 → |inner ℝ (D h h) h| ≤ 2 := by
    intro h hh
    have := hb h
    rwa [hh, Real.one_rpow, mul_one] at this
  -- decompose `v'` along `e₁`
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = inner ℝ (H v') e₁ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : E, w = v' - α • e₁ := ⟨_, rfl⟩
  have hwe₁ : inner ℝ (H w) e₁ = 0 := by
    rw [hw, map_sub, map_smul, inner_sub_left, real_inner_smul_left, he₁n, ← hα]; ring
  have hww : inner ℝ (H w) w = 1 - α ^ 2 := by
    rw [hw, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      hv'n, he₁n, hHs' e₁ v', ← hα]
    ring
  rcases eq_or_ne w 0 with hw0 | hw0
  · -- `v'` is a multiple of `e₁`
    have hα2 : α ^ 2 = 1 := by
      have : inner ℝ (H w) w = 0 := by rw [hw0, map_zero, inner_zero_left]
      linarith
    have hv'e : v' = α • e₁ := by rw [← sub_eq_zero, ← hw, hw0]
    rw [hv'e, map_smul, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left,
      abs_mul]
    have hα1 : |α| = 1 := by
      have h0 : 0 ≤ |α| := abs_nonneg α
      have h1 : |α| ^ 2 = 1 := by rw [sq_abs]; exact hα2
      nlinarith
    rw [hα1, one_mul]
    exact hunit e₁ he₁n
  -- the plane spanned by `e₁` and `e₂`
  have hwpos := hHp w hw0
  obtain ⟨σ, hσ0, hσ2, hσv⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = inner ℝ (H w) w ∧
      σ = Real.sqrt (inner ℝ (H w) w) :=
    ⟨Real.sqrt (inner ℝ (H w) w), Real.sqrt_pos.2 hwpos, Real.sq_sqrt hwpos.le, rfl⟩
  obtain ⟨e₂, hw_eq, he₂n⟩ : ∃ e₂ : E, w = σ • e₂ ∧ inner ℝ (H e₂) e₂ = 1 := by
    refine ⟨σ⁻¹ • w, by rw [smul_smul, mul_inv_cancel₀ hσ0.ne', one_smul], ?_⟩
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← hσ2]
    field_simp
  have he₁₂ : inner ℝ (H e₂) e₁ = 0 := by
    have : inner ℝ (H w) e₁ = σ * inner ℝ (H e₂) e₁ := by
      rw [hw_eq, map_smul, real_inner_smul_left]
    rw [hwe₁] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h hσ0.ne'
    · exact h
  have he₂₁ : inner ℝ (H e₁) e₂ = 0 := by rw [hHs' e₁ e₂, he₁₂]
  have hv'_eq : v' = α • e₁ + σ • e₂ := by rw [← hw_eq, hw]; abel
  -- the angle
  have hα_le : α ^ 2 ≤ 1 := by nlinarith [hwpos]
  have hα_ge : -1 ≤ α := by nlinarith [sq_nonneg (α + 1)]
  have hα_le' : α ≤ 1 := by nlinarith [sq_nonneg (α - 1)]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = Real.arccos α := ⟨_, rfl⟩
  have hcosφ : cos φ = α := by rw [hφ]; exact Real.cos_arccos hα_ge hα_le'
  have hsinφ : sin φ = σ := by
    rw [hφ, Real.sin_arccos, hσv, hww]
  -- the coefficients of the cubic form in the plane
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = inner ℝ (D e₁ e₁) e₁ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = inner ℝ (D e₂ e₁) e₁ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = inner ℝ (D e₁ e₂) e₂ := ⟨_, rfl⟩
  obtain ⟨Dc, hDc⟩ : ∃ Dc : ℝ, Dc = inner ℝ (D e₂ e₂) e₂ := ⟨_, rfl⟩
  have hB1 : inner ℝ (D e₁ e₁) e₂ = B := by rw [hB, hT]
  have hB2 : inner ℝ (D e₁ e₂) e₁ = B := by rw [hB, hD1]
  have hC1 : inner ℝ (D e₂ e₁) e₂ = C := by rw [hC, hD1]
  have hC2 : inner ℝ (D e₂ e₂) e₁ = C := by rw [hC, hT, hD1]
  have hval : inner ℝ (D v' e₁) e₁ = A * cos φ + B * sin φ := by
    rw [hcosφ, hsinφ, hv'_eq, hA, hB]
    simp only [map_add, map_smul, add_apply, FunLike.coe_smul,
      Pi.smul_apply, inner_add_left, real_inner_smul_left]
    ring
  -- the cubic form on the unit circle of the plane
  have hcirc : ∀ γ : ℝ, |tpCubic A B C Dc γ| ≤ 2 := by
    intro γ
    have hn : inner ℝ (H (cos γ • e₁ + sin γ • e₂)) (cos γ • e₁ + sin γ • e₂) = 1 := by
      rw [quad_expand, he₁n, he₂n, he₁₂, he₂₁]
      linear_combination cos_sq_add_sin_sq γ
    have hc : inner ℝ (D (cos γ • e₁ + sin γ • e₂) (cos γ • e₁ + sin γ • e₂))
        (cos γ • e₁ + sin γ • e₂) = tpCubic A B C Dc γ := by
      rw [cubic_expand, hB1, hB2, hC1, hC2, ← hA, ← hB, ← hC, ← hDc, tpCubic]
      ring
    rw [← hc]
    exact hunit _ hn
  -- the three-point identity
  have h3 := three_point (φ / 3) A B C Dc
  rw [show 3 * (φ / 3) = φ by ring, ← hval] at h3
  rw [← h3]
  have hs := tpWeight_sum (φ / 3)
  have w0 := tpWeight_nonneg (φ / 3)
  have w1 := tpWeight_nonneg (φ / 3 + 2 * π / 3)
  have w2 := tpWeight_nonneg (φ / 3 + 4 * π / 3)
  have c0 := hcirc (φ / 3)
  have c1 := hcirc (φ / 3 + 2 * π / 3)
  have c2 := hcirc (φ / 3 + 4 * π / 3)
  calc |tpWeight (φ / 3) * tpCubic A B C Dc (φ / 3)
        + tpWeight (φ / 3 + 2 * π / 3) * tpCubic A B C Dc (φ / 3 + 2 * π / 3)
        + tpWeight (φ / 3 + 4 * π / 3) * tpCubic A B C Dc (φ / 3 + 4 * π / 3)|
      ≤ |tpWeight (φ / 3) * tpCubic A B C Dc (φ / 3)|
        + |tpWeight (φ / 3 + 2 * π / 3) * tpCubic A B C Dc (φ / 3 + 2 * π / 3)|
        + |tpWeight (φ / 3 + 4 * π / 3) * tpCubic A B C Dc (φ / 3 + 4 * π / 3)| :=
        abs_add_three _ _ _
    _ ≤ tpWeight (φ / 3) * 2 + tpWeight (φ / 3 + 2 * π / 3) * 2
        + tpWeight (φ / 3 + 4 * π / 3) * 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg w1, abs_of_nonneg w2]
        gcongr
    _ = 2 := by linear_combination 2 * hs

end Polarization

end IPM
