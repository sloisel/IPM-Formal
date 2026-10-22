module

public import Mathlib

/-!
# The one-dimensional projection (Proposition `p:1d`)

On a partition into elements, with nodes `k` in the elements `elem k`, positive node weights
`S k` and element weights `θ e`, the projection of `q` onto the elementwise constant gradients
`ζ` with `∑_e |e| ζ_e = 0`, orthogonal for `∑_k θ_{e(k)} S_k (·)²`, is
`ζ_e = q̄_e - (|e| / (θ_e A_e)) (∑_j |e_j| q̄_j) / (∑_j b_j² / θ_j)` (a Lagrange multiplier).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace IPM

namespace OneDimProj

variable {m n : ℕ} (len : Fin m → ℝ) (elem : Fin n → Fin m) (θ : Fin m → ℝ) (S : Fin n → ℝ)

/-- The nodes of the element `e`. -/
def nodes (e : Fin m) : Finset (Fin n) := Finset.univ.filter fun k => elem k = e

/-- `A_e = ∑_{k ∈ e} S_k`. -/
def A (e : Fin m) : ℝ := ∑ k ∈ nodes elem e, S k

/-- `q̄_e = A_e⁻¹ ∑_{k ∈ e} S_k q_k`. -/
def qbar (q : Fin n → ℝ) (e : Fin m) : ℝ := (∑ k ∈ nodes elem e, S k * q k) / A elem S e

/-- `b_e = |e| / A_e^{1/2}`. -/
def b (e : Fin m) : ℝ := len e / Real.sqrt (A elem S e)

/-- `∑_e b_e² / θ_e`. -/
def Sb : ℝ := ∑ e, b len elem S e ^ 2 / θ e

/-- The multiplier `(∑_j |e_j| q̄_j) / ∑_j b_j² / θ_j`. -/
def cst (q : Fin n → ℝ) : ℝ := (∑ j, len j * qbar elem S q j) / Sb len elem θ S

/-- The projection (`e:1dproj`). -/
def zeta0 (q : Fin n → ℝ) (e : Fin m) : ℝ :=
  qbar elem S q e - len e / (θ e * A elem S e) * cst len elem θ S q

/-- The objective `∑_k θ_{e(k)} S_k (ζ_{e(k)} - q_k)²`. -/
def F (q : Fin n → ℝ) (ζ : Fin m → ℝ) : ℝ := ∑ k, θ (elem k) * S k * (ζ (elem k) - q k) ^ 2

/-- The projection, characterized variationally. -/
def IsProj (q : Fin n → ℝ) (ζ : Fin m → ℝ) : Prop :=
  ∑ e, len e * ζ e = 0 ∧ ∀ ζ' : Fin m → ℝ, ∑ e, len e * ζ' e = 0 →
    F elem θ S q ζ ≤ F elem θ S q ζ'

variable {len elem θ S}
variable (hlen : ∀ e, 0 < len e) (hθ : ∀ e, 0 < θ e) (hS : ∀ k, 0 < S k)
  (hne : ∀ e, (nodes elem e).Nonempty)

include hS hne in
lemma A_pos (e : Fin m) : 0 < A elem S e :=
  Finset.sum_pos (fun k _ => hS k) (hne e)

include hlen hS hne in
lemma b_pos (e : Fin m) : 0 < b len elem S e :=
  div_pos (hlen e) (Real.sqrt_pos.2 (A_pos hS hne e))

include hlen hS hne in
lemma b_sq (e : Fin m) : b len elem S e ^ 2 = len e ^ 2 / A elem S e := by
  rw [b, div_pow, Real.sq_sqrt (A_pos hS hne e).le]

include hlen hθ hS hne in
lemma Sb_pos (hm : 0 < m) : 0 < Sb len elem θ S :=
  Finset.sum_pos (fun e _ => div_pos (pow_pos (b_pos hlen hS hne e) 2) (hθ e))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩

include hlen hθ hS hne in
/-- The constraint holds at the projection. -/
lemma zeta0_constraint (q : Fin n → ℝ) : ∑ e, len e * zeta0 len elem θ S q e = 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hSb := Sb_pos hlen hθ hS hne hm
  simp only [zeta0, mul_sub, Finset.sum_sub_distrib]
  have he : ∀ e, len e * (len e / (θ e * A elem S e) * cst len elem θ S q) =
      b len elem S e ^ 2 / θ e * cst len elem θ S q := fun e => by
    rw [b_sq hlen hS hne]
    have := A_pos hS hne e
    have := hθ e
    field_simp
  rw [Finset.sum_congr rfl fun e _ => he e, ← Finset.sum_mul]
  unfold cst
  rw [show ∑ e, b len elem S e ^ 2 / θ e = Sb len elem θ S from rfl, mul_div_cancel₀ _ hSb.ne',
    sub_self]

include hlen hθ hS hne in
/-- For `ζ` satisfying the constraint, `F(ζ) = F(ζ⁰) + ∑_e θ_e A_e (ζ_e - ζ⁰_e)²`. -/
lemma F_expand (q : Fin n → ℝ) (ζ : Fin m → ℝ) (hζ : ∑ e, len e * ζ e = 0) :
    F elem θ S q ζ = F elem θ S q (zeta0 len elem θ S q) +
      ∑ e, θ e * A elem S e * (ζ e - zeta0 len elem θ S q e) ^ 2 := by
  set z0 := zeta0 len elem θ S q
  have key : F elem θ S q ζ - F elem θ S q z0 =
      ∑ e, θ e * A elem S e * (ζ e - z0 e) ^ 2 +
        2 * ∑ e, θ e * (ζ e - z0 e) * (A elem S e * z0 e - ∑ k ∈ nodes elem e, S k * q k) := by
    have hA : F elem θ S q ζ - F elem θ S q z0 = ∑ k, (θ (elem k) * S k *
        (ζ (elem k) - z0 (elem k)) ^ 2 + 2 * (θ (elem k) * (ζ (elem k) - z0 (elem k)) *
          (S k * z0 (elem k) - S k * q k))) := by
      unfold F
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hA, ← Finset.sum_fiberwise Finset.univ elem]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hsub : ∀ k ∈ Finset.univ.filter (fun k => elem k = e),
        θ (elem k) * S k * (ζ (elem k) - z0 (elem k)) ^ 2 + 2 * (θ (elem k) *
          (ζ (elem k) - z0 (elem k)) * (S k * z0 (elem k) - S k * q k)) =
        θ e * S k * (ζ e - z0 e) ^ 2 + 2 * (θ e * (ζ e - z0 e) * (S k * z0 e - S k * q k)) :=
      fun k hk => by rw [(Finset.mem_filter.1 hk).2]
    rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    unfold A nodes
    ring
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : F elem θ S q ζ = F elem θ S q z0 := by
      unfold F
      exact Finset.sum_congr rfl fun k _ => absurd (elem k).2 (Nat.not_lt_zero _)
    simp [this]
  have hcross : ∑ e, θ e * (ζ e - z0 e) * (A elem S e * z0 e - ∑ k ∈ nodes elem e, S k * q k) =
      -cst len elem θ S q * ∑ e, len e * (ζ e - z0 e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hA := A_pos hS hne e
    have hθe := hθ e
    simp only [z0, zeta0, qbar]
    field_simp
    ring
  have hz := zeta0_constraint hlen hθ hS hne q
  rw [hcross, show ∑ e, len e * (ζ e - z0 e) = ∑ e, len e * ζ e - ∑ e, len e * z0 e by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring,
    hζ, hz, sub_self, mul_zero, mul_zero, add_zero] at key
  linarith

include hlen hθ hS hne in
lemma isProj_zeta0 (q : Fin n → ℝ) : IsProj len elem θ S q (zeta0 len elem θ S q) := by
  refine ⟨zeta0_constraint hlen hθ hS hne q, fun ζ' hζ' => ?_⟩
  rw [F_expand hlen hθ hS hne q ζ' hζ']
  have : 0 ≤ ∑ e, θ e * A elem S e * (ζ' e - zeta0 len elem θ S q e) ^ 2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg (hθ e).le (A_pos hS hne e).le)
      (sq_nonneg _)
  linarith

include hlen hθ hS hne in
lemma isProj_unique {q : Fin n → ℝ} {ζ : Fin m → ℝ} (h : IsProj len elem θ S q ζ) :
    ζ = zeta0 len elem θ S q := by
  have h1 := h.2 _ (zeta0_constraint hlen hθ hS hne q)
  rw [F_expand hlen hθ hS hne q ζ h.1] at h1
  have h2 : ∑ e, θ e * A elem S e * (ζ e - zeta0 len elem θ S q e) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg (hθ e).le
      (A_pos hS hne e).le) (sq_nonneg _))
  funext e
  have := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => mul_nonneg (mul_nonneg (hθ e).le
    (A_pos hS hne e).le) (sq_nonneg _)).1 h2 e (Finset.mem_univ e)
  have hpos : 0 < θ e * A elem S e := mul_pos (hθ e) (A_pos hS hne e)
  have : (ζ e - zeta0 len elem θ S q e) ^ 2 = 0 := by
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hpos.ne'
    · exact h
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- `(∑_{k ∈ e} √S_k)² ≤ |e| A_e`. -/
lemma sum_sqrt_sq_le (hS : ∀ k, 0 < S k) (e : Fin m) :
    (∑ k ∈ nodes elem e, Real.sqrt (S k)) ^ 2 ≤ (nodes elem e).card * A elem S e := by
  have := Finset.sum_mul_sq_le_sq_mul_sq (nodes elem e) (fun _ => (1 : ℝ))
    (fun k => Real.sqrt (S k))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  unfold A
  rwa [Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hS k).le] at this

/-- `A_e ≤ (∑_{k ∈ e} √S_k)²`. -/
lemma A_le_sum_sqrt_sq (hS : ∀ k, 0 < S k) (e : Fin m) :
    A elem S e ≤ (∑ k ∈ nodes elem e, Real.sqrt (S k)) ^ 2 := by
  unfold A
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  calc S k = Real.sqrt (S k) * Real.sqrt (S k) := (Real.mul_self_sqrt (hS k).le).symm
    _ ≤ Real.sqrt (S k) * ∑ j ∈ nodes elem e, Real.sqrt (S j) :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (S j)) hk)
        (Real.sqrt_nonneg _)

include hlen hθ hS hne in
/-- **The upper bound** at a node: `√S_k |ζ⁰_{e(k)}| ≤ √n₀ (1 + RH) M` when `√S_j |q_j| ≤ M`. -/
lemma upper (hm : 0 < m) {n₀ : ℕ} (hcard : ∀ e, (nodes elem e).card ≤ n₀) {q : Fin n → ℝ}
    {M : ℝ} (hM : ∀ k, Real.sqrt (S k) * |q k| ≤ M) (k : Fin n) :
    Real.sqrt (S k) * |zeta0 len elem θ S q (elem k)| ≤
      Real.sqrt n₀ * (1 + (⨆ e, b len elem S e / θ e) * (∑ e, b len elem S e) /
        Sb len elem θ S) * M := by
  have hSb := Sb_pos hlen hθ hS hne hm
  have hM0 : 0 ≤ M := le_trans (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (hM k)
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  -- `|q̄_e| √A_e ≤ √n₀ M`
  have hqbar : ∀ e, Real.sqrt (A elem S e) * |qbar elem S q e| ≤ Real.sqrt n₀ * M := by
    intro e
    have hA := A_pos hS hne e
    have h1 : |∑ j ∈ nodes elem e, S j * q j| ≤ M * ∑ j ∈ nodes elem e, Real.sqrt (S j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have e1 : |S j * q j| = Real.sqrt (S j) * (Real.sqrt (S j) * |q j|) := by
        rw [abs_mul, abs_of_pos (hS j), ← mul_assoc, Real.mul_self_sqrt (hS j).le]
      rw [e1, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM j) (Real.sqrt_nonneg _)
    have h2 : ∑ j ∈ nodes elem e, Real.sqrt (S j) ≤ Real.sqrt n₀ * Real.sqrt (A elem S e) := by
      rw [← Real.sqrt_mul hn0]
      apply Real.le_sqrt_of_sq_le
      refine (sum_sqrt_sq_le hS e).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard e) hA.le
    unfold qbar
    rw [abs_div, abs_of_pos hA, mul_div_assoc', div_le_iff₀ hA]
    calc Real.sqrt (A elem S e) * |∑ j ∈ nodes elem e, S j * q j|
        ≤ Real.sqrt (A elem S e) * (M * (Real.sqrt n₀ * Real.sqrt (A elem S e))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hM0))
            (Real.sqrt_nonneg _)
      _ = Real.sqrt n₀ * M * (Real.sqrt (A elem S e) * Real.sqrt (A elem S e)) := by ring
      _ = Real.sqrt n₀ * M * A elem S e := by rw [Real.mul_self_sqrt hA.le]
  set e := elem k
  have hA := A_pos hS hne e
  have hsA : 0 < Real.sqrt (A elem S e) := Real.sqrt_pos.2 hA
  have hSk : Real.sqrt (S k) ≤ Real.sqrt (A elem S e) := Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ => (hS j).le) (Finset.mem_filter.2 ⟨Finset.mem_univ k, rfl⟩))
  -- the multiplier
  have hc : |cst len elem θ S q| ≤ Real.sqrt n₀ * M * (∑ e, b len elem S e) / Sb len elem θ S := by
    unfold cst
    rw [abs_div, abs_of_pos hSb, div_le_div_iff_of_pos_right hSb, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hAj := A_pos hS hne j
    have hsAj : 0 < Real.sqrt (A elem S j) := Real.sqrt_pos.2 hAj
    rw [abs_mul, abs_of_pos (hlen j), b]
    have := hqbar j
    rw [mul_div_assoc', le_div_iff₀ hsAj]
    nlinarith [hlen j]
  have hbθ : b len elem S e / θ e ≤ ⨆ e, b len elem S e / θ e :=
    le_ciSup (f := fun e => b len elem S e / θ e) (Set.finite_range _).bddAbove e
  have hlead : Real.sqrt (S k) * (len e / (θ e * A elem S e)) ≤ b len elem S e / θ e := by
    have : len e / (θ e * A elem S e) * Real.sqrt (A elem S e) = b len elem S e / θ e := by
      have hA' : A elem S e = Real.sqrt (A elem S e) * Real.sqrt (A elem S e) :=
        (Real.mul_self_sqrt hA.le).symm
      rw [b]
      nth_rewrite 1 [hA']
      have := hθ e
      field_simp
    rw [← this, mul_comm]
    exact mul_le_mul_of_nonneg_left hSk (div_nonneg (hlen e).le (mul_pos (hθ e) hA).le)
  unfold zeta0
  have hq := hqbar e
  calc Real.sqrt (S k) * |qbar elem S q e - len e / (θ e * A elem S e) * cst len elem θ S q|
      ≤ Real.sqrt (S k) * |qbar elem S q e| +
          Real.sqrt (S k) * (len e / (θ e * A elem S e)) * |cst len elem θ S q| := by
        rw [mul_assoc, ← mul_add]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (Real.sqrt_nonneg _)
        rw [abs_mul, abs_of_nonneg (div_nonneg (hlen e).le (mul_pos (hθ e) hA).le)]
    _ ≤ Real.sqrt n₀ * M + (⨆ e, b len elem S e / θ e) *
          (Real.sqrt n₀ * M * (∑ e, b len elem S e) / Sb len elem θ S) := by
        refine add_le_add ((mul_le_mul_of_nonneg_right hSk (abs_nonneg _)).trans hq) ?_
        exact mul_le_mul (hlead.trans hbθ) hc (abs_nonneg _)
          ((div_nonneg (b_pos hlen hS hne e).le (hθ e).le).trans hbθ)
    _ = _ := by ring

include hlen hθ hS hne in
/-- **The lower bound:** with `q_k = S_k^{-1/2}`, some node has
`√S_k |ζ⁰_{e(k)}| ≥ RH / √n₀ - √n₀`. -/
lemma lower (hm : 0 < m) {n₀ : ℕ} (hn₀ : 0 < n₀) (hcard : ∀ e, (nodes elem e).card ≤ n₀) :
    ∃ k, (⨆ e, b len elem S e / θ e) * (∑ e, b len elem S e) / Sb len elem θ S /
        Real.sqrt n₀ - Real.sqrt n₀ ≤
      Real.sqrt (S k) * |zeta0 len elem θ S (fun j => 1 / Real.sqrt (S j)) (elem k)| := by
  have hSb := Sb_pos hlen hθ hS hne hm
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨e₀, he₀⟩ := exists_eq_ciSup_of_finite (f := fun e => b len elem S e / θ e)
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (nodes elem e₀) S (hne e₀)
  have hek : elem k₀ = e₀ := (Finset.mem_filter.1 hk₀).2
  refine ⟨k₀, ?_⟩
  rw [hek]
  set q : Fin n → ℝ := fun j => 1 / Real.sqrt (S j) with hq
  have hn0 : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hsn : 0 < Real.sqrt n₀ := Real.sqrt_pos.2 hn0
  -- the means `q̄_e = A_e⁻¹ ∑ √S_k`
  have hqbar : ∀ e, qbar elem S q e = (∑ k ∈ nodes elem e, Real.sqrt (S k)) / A elem S e := by
    intro e
    unfold qbar
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hq, mul_one_div, Real.div_sqrt]
  have hqlow : ∀ e, 1 / Real.sqrt (A elem S e) ≤ qbar elem S q e := by
    intro e
    have hA := A_pos hS hne e
    have h1 : Real.sqrt (A elem S e) ≤ ∑ k ∈ nodes elem e, Real.sqrt (S k) := by
      have := Real.sqrt_le_sqrt (A_le_sum_sqrt_sq (elem := elem) hS e)
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _)] at this
    rw [hqbar, div_le_div_iff₀ (Real.sqrt_pos.2 hA) hA, one_mul]
    calc A elem S e = Real.sqrt (A elem S e) * Real.sqrt (A elem S e) :=
          (Real.mul_self_sqrt hA.le).symm
      _ ≤ (∑ k ∈ nodes elem e, Real.sqrt (S k)) * Real.sqrt (A elem S e) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hqup : ∀ e, Real.sqrt (A elem S e) * qbar elem S q e ≤ Real.sqrt n₀ := by
    intro e
    have hA := A_pos hS hne e
    have h2 : ∑ j ∈ nodes elem e, Real.sqrt (S j) ≤ Real.sqrt n₀ * Real.sqrt (A elem S e) := by
      rw [← Real.sqrt_mul hn0.le]
      apply Real.le_sqrt_of_sq_le
      refine (sum_sqrt_sq_le hS e).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard e) hA.le
    rw [hqbar, mul_div_assoc', div_le_iff₀ hA]
    calc Real.sqrt (A elem S e) * ∑ k ∈ nodes elem e, Real.sqrt (S k)
        ≤ Real.sqrt (A elem S e) * (Real.sqrt n₀ * Real.sqrt (A elem S e)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = Real.sqrt n₀ * (Real.sqrt (A elem S e) * Real.sqrt (A elem S e)) := by ring
      _ = Real.sqrt n₀ * A elem S e := by rw [Real.mul_self_sqrt hA.le]
  -- the multiplier
  have hc : (∑ e, b len elem S e) / Sb len elem θ S ≤ cst len elem θ S q := by
    unfold cst
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) hSb.le
    have := mul_le_mul_of_nonneg_left (hqlow j) (hlen j).le
    rw [b]
    rw [mul_one_div] at this
    exact this
  have hA := A_pos hS hne e₀
  have hsA : 0 < Real.sqrt (A elem S e₀) := Real.sqrt_pos.2 hA
  -- the largest weight of the element
  have hSk : Real.sqrt (A elem S e₀) / Real.sqrt n₀ ≤ Real.sqrt (S k₀) := by
    rw [div_le_iff₀ hsn, ← Real.sqrt_mul (hS k₀).le]
    apply Real.sqrt_le_sqrt
    have := Finset.sum_le_card_nsmul (nodes elem e₀) S (S k₀) hmax
    rw [nsmul_eq_mul] at this
    calc A elem S e₀ ≤ (nodes elem e₀).card * S k₀ := this
      _ ≤ n₀ * S k₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard e₀) (hS k₀).le
      _ = S k₀ * n₀ := mul_comm _ _
  have hSkA : Real.sqrt (S k₀) ≤ Real.sqrt (A elem S e₀) := Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ => (hS j).le) hk₀)
  have hL : 0 ≤ len e₀ / (θ e₀ * A elem S e₀) := div_nonneg (hlen e₀).le (mul_pos (hθ e₀) hA).le
  have hlead : Real.sqrt (A elem S e₀) / Real.sqrt n₀ * (len e₀ / (θ e₀ * A elem S e₀)) =
      b len elem S e₀ / θ e₀ / Real.sqrt n₀ := by
    have hA' : A elem S e₀ = Real.sqrt (A elem S e₀) * Real.sqrt (A elem S e₀) :=
      (Real.mul_self_sqrt hA.le).symm
    rw [b]
    nth_rewrite 2 [hA']
    have := hθ e₀
    field_simp
  have hbθ : b len elem S e₀ / θ e₀ = ⨆ e, b len elem S e / θ e := he₀
  have hcst0 : 0 ≤ (∑ e, b len elem S e) / Sb len elem θ S :=
    div_nonneg (Finset.sum_nonneg fun e _ => (b_pos hlen hS hne e).le) hSb.le
  have hb0 : 0 ≤ b len elem S e₀ / θ e₀ := div_nonneg (b_pos hlen hS hne e₀).le (hθ e₀).le
  calc (⨆ e, b len elem S e / θ e) * (∑ e, b len elem S e) / Sb len elem θ S /
        Real.sqrt n₀ - Real.sqrt n₀
      = (Real.sqrt (A elem S e₀) / Real.sqrt n₀ * (len e₀ / (θ e₀ * A elem S e₀))) *
          ((∑ e, b len elem S e) / Sb len elem θ S) - Real.sqrt n₀ := by
        rw [hlead, ← hbθ]; ring
    _ ≤ Real.sqrt (S k₀) * (len e₀ / (θ e₀ * A elem S e₀)) * cst len elem θ S q -
          Real.sqrt (S k₀) * qbar elem S q e₀ := by
        refine sub_le_sub (mul_le_mul (mul_le_mul_of_nonneg_right hSk hL) hc hcst0
          (mul_nonneg (Real.sqrt_nonneg _) hL)) ?_
        exact (mul_le_mul_of_nonneg_right hSkA (le_trans (by positivity) (hqlow e₀))).trans
          (hqup e₀)
    _ = Real.sqrt (S k₀) * -(zeta0 len elem θ S q e₀) := by
        unfold zeta0; ring
    _ ≤ Real.sqrt (S k₀) * |zeta0 len elem θ S q e₀| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.sqrt_nonneg _)

end OneDimProj

/-- **Proposition `p:1d`: one dimension.** -/
theorem one_dimension_main {m n n₀ : ℕ} (len : Fin m → ℝ) (elem : Fin n → Fin m)
    (θ : Fin m → ℝ) (S : Fin n → ℝ) (hlen : ∀ e, 0 < len e) (hθ : ∀ e, 0 < θ e)
    (hS : ∀ k, 0 < S k)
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
    RH / Real.sqrt n₀ - Real.sqrt n₀ ≤ Λ ∧ Λ ≤ Real.sqrt n₀ * (1 + RH) := by
  intro Ae b RH IsProj Λ
  have hΛ0 : 0 ≤ Λ := Real.sInf_nonneg fun _ h => h.1
  have hbdd : BddBelow {L | 0 ≤ L ∧ ∀ q ζ, IsProj q ζ →
      (⨆ k, Real.sqrt (S k) * |ζ (elem k)|) ≤ L * ⨆ k, Real.sqrt (S k) * |q k|} :=
    ⟨0, fun _ h => h.1⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- no elements, hence no nodes
    subst hm
    have hn : n = 0 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact h
      · exact absurd (elem ⟨0, h⟩).2 (Nat.not_lt_zero _)
    subst hn
    have hRH : RH = 0 := by simp [RH]
    rw [hRH]
    refine ⟨by simp only [zero_div, zero_sub, neg_le]; linarith [Real.sqrt_nonneg n₀], ?_⟩
    refine csInf_le hbdd ⟨by simp, fun q ζ _ => ?_⟩
    simp
  have hne : ∀ e, (OneDimProj.nodes elem e).Nonempty := fun e =>
    Finset.card_pos.1 (lt_of_lt_of_le one_pos (hcard e).1)
  have hcard' : ∀ e, (OneDimProj.nodes elem e).card ≤ n₀ := fun e => (hcard e).2
  have hn₀ : 0 < n₀ := lt_of_lt_of_le (hcard ⟨0, hm⟩).1 (hcard ⟨0, hm⟩).2
  have hRH : RH = (⨆ e, OneDimProj.b len elem S e / θ e) * (∑ e, OneDimProj.b len elem S e) /
      OneDimProj.Sb len elem θ S := rfl
  have hRH0 : 0 ≤ RH := by
    rw [hRH]
    have hSb := OneDimProj.Sb_pos hlen hθ hS hne hm
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    refine div_nonneg (mul_nonneg ?_ (Finset.sum_nonneg fun e _ =>
      (OneDimProj.b_pos hlen hS hne e).le)) hSb.le
    exact le_trans (div_nonneg (OneDimProj.b_pos hlen hS hne ⟨0, hm⟩).le (hθ _).le)
      (le_ciSup (f := fun e => OneDimProj.b len elem S e / θ e) (Set.finite_range _).bddAbove
        ⟨0, hm⟩)
  have hIsProj : ∀ q ζ, IsProj q ζ ↔ OneDimProj.IsProj len elem θ S q ζ := fun q ζ => Iff.rfl
  -- the bound `√n₀ (1 + RH)` is valid
  have hvalid : ∀ q ζ, IsProj q ζ → (⨆ k, Real.sqrt (S k) * |ζ (elem k)|) ≤
      Real.sqrt n₀ * (1 + RH) * ⨆ k, Real.sqrt (S k) * |q k| := by
    intro q ζ hqζ
    rw [OneDimProj.isProj_unique hlen hθ hS hne ((hIsProj q ζ).1 hqζ)]
    have hM : ∀ k, Real.sqrt (S k) * |q k| ≤ ⨆ k, Real.sqrt (S k) * |q k| := fun k =>
      le_ciSup (f := fun k => Real.sqrt (S k) * |q k|) (Set.finite_range _).bddAbove k
    have hM0 : 0 ≤ ⨆ k, Real.sqrt (S k) * |q k| :=
      Real.iSup_nonneg fun k => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    refine Real.iSup_le (fun k => ?_) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (by linarith)) hM0)
    rw [hRH]
    exact OneDimProj.upper hlen hθ hS hne hm hcard' hM k
  refine ⟨?_, csInf_le hbdd ⟨mul_nonneg (Real.sqrt_nonneg _) (by linarith), hvalid⟩⟩
  -- the lower bound
  refine le_csInf ⟨_, mul_nonneg (Real.sqrt_nonneg _) (by linarith), hvalid⟩ fun L hL => ?_
  obtain ⟨k, hk⟩ := OneDimProj.lower hlen hθ hS hne hm hn₀ hcard'
  set q : Fin n → ℝ := fun j => 1 / Real.sqrt (S j)
  have h1 := hL.2 q _ ((hIsProj _ _).2 (OneDimProj.isProj_zeta0 hlen hθ hS hne q))
  have h2 : (⨆ k, Real.sqrt (S k) * |q k|) ≤ 1 :=
    Real.iSup_le (fun k => by
      rw [abs_of_pos (one_div_pos.2 (Real.sqrt_pos.2 (hS k))), mul_one_div,
        div_self (Real.sqrt_pos.2 (hS k)).ne']) zero_le_one
  have h3 : Real.sqrt (S k) * |OneDimProj.zeta0 len elem θ S q (elem k)| ≤
      ⨆ k, Real.sqrt (S k) * |OneDimProj.zeta0 len elem θ S q (elem k)| :=
    le_ciSup (f := fun k => Real.sqrt (S k) * |OneDimProj.zeta0 len elem θ S q (elem k)|)
      (Set.finite_range _).bddAbove k
  rw [hRH]
  calc _ ≤ _ := hk
    _ ≤ _ := h3
    _ ≤ L * ⨆ k, Real.sqrt (S k) * |q k| := h1
    _ ≤ L * 1 := mul_le_mul_of_nonneg_left h2 hL.1
    _ = L := mul_one L

end IPM
