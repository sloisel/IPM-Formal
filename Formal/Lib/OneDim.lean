module

public import Mathlib

/-!
# One-dimensional comparison arguments

Comparison of functions through their derivatives on an interval, and the bounds satisfied by a
positive function `φ` with `|φ'| ≤ 2 φ^{3/2}`, the one-dimensional form of self-concordance:
`φ(0) / (1 + t φ(0)^{1/2})² ≤ φ(t) ≤ φ(0) / (1 - t φ(0)^{1/2})²`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace IPM

/-- **First-order comparison.**  If `f(a) ≤ g(a)` and `f' ≤ g'` on `[a, b)`, then `f ≤ g` on
`[a, b]`. -/
theorem comparison {f g f' g' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ x ∈ Ico a b, HasDerivAt f (f' x) x) (hg' : ∀ x ∈ Ico a b, HasDerivAt g (g' x) x)
    (hle : ∀ x ∈ Ico a b, f' x ≤ g' x) (ha : f a ≤ g a) : ∀ x ∈ Icc a b, f x ≤ g x :=
  image_le_of_deriv_right_le_deriv_boundary hf (fun x hx => (hf' x hx).hasDerivWithinAt) ha hg
    (fun x hx => (hg' x hx).hasDerivWithinAt) hle

lemma continuousOn_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ x ∈ s, HasDerivAt f (f' x) x) : ContinuousOn f s :=
  fun x hx => (h x hx).continuousAt.continuousWithinAt

/-- **Second-order comparison.**  If `f(a) ≤ g(a)`, `f'(a) ≤ g'(a)` and `f'' ≤ g''` on `[a, b)`,
then `f ≤ g` on `[a, b]`. -/
theorem comparison2 {f g f' g' f'' g'' : ℝ → ℝ} {a b : ℝ}
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hg' : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hf'' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hg'' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hle : ∀ x ∈ Ico a b, f'' x ≤ g'' x) (ha : f a ≤ g a) (ha' : f' a ≤ g' a) :
    ∀ x ∈ Icc a b, f x ≤ g x := by
  have h1 : ∀ x ∈ Icc a b, f' x ≤ g' x :=
    comparison (continuousOn_of_hasDerivAt hf'') (continuousOn_of_hasDerivAt hg'')
      (fun x hx => hf'' x (Ico_subset_Icc_self hx)) (fun x hx => hg'' x (Ico_subset_Icc_self hx))
      hle ha'
  exact comparison (continuousOn_of_hasDerivAt hf') (continuousOn_of_hasDerivAt hg')
    (fun x hx => hf' x (Ico_subset_Icc_self hx)) (fun x hx => hg' x (Ico_subset_Icc_self hx))
    (fun x hx => h1 x (Ico_subset_Icc_self hx)) ha

/-- The derivative of `(√φ)⁻¹`. -/
lemma hasDerivAt_inv_sqrt {φ : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt φ d t) (hpos : 0 < φ t) :
    HasDerivAt (fun s => (Real.sqrt (φ s))⁻¹) (-(d / (2 * Real.sqrt (φ t))) / φ t) t := by
  have h1 := h.sqrt hpos.ne'
  have h2 := h1.inv (Real.sqrt_pos.2 hpos).ne'
  rw [Real.sq_sqrt hpos.le] at h2
  exact h2

/-- The derivative of `(√φ)⁻¹` is at most `1` in absolute value when `|φ'| ≤ 2 φ^{3/2}`. -/
lemma abs_deriv_inv_sqrt_le {d p : ℝ} (hp : 0 < p) (hb : |d| ≤ 2 * p * Real.sqrt p) :
    |(-(d / (2 * Real.sqrt p)) / p)| ≤ 1 := by
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  rw [abs_div, abs_neg, abs_div, abs_of_pos hp, abs_of_pos (by positivity : 0 < 2 * Real.sqrt p),
    div_div, div_le_one (by positivity)]
  linarith [mul_comm (2 * Real.sqrt p) p]

/-- **Self-concordant upper bound.**  If `φ > 0` on `[0, T]` with `|φ'| ≤ 2 φ^{3/2}`, and
`r = φ(0)^{1/2}` satisfies `r T < 1`, then `φ(t) ≤ φ(0) / (1 - t r)²` on `[0, T]`. -/
theorem sc_upper {φ φ' : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t) (hpos : ∀ t ∈ Icc 0 T, 0 < φ t)
    (hb : ∀ t ∈ Icc 0 T, |φ' t| ≤ 2 * φ t * Real.sqrt (φ t))
    (hr : Real.sqrt (φ 0) * T < 1) :
    ∀ t ∈ Icc 0 T, φ t ≤ φ 0 / (1 - t * Real.sqrt (φ 0)) ^ 2 := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  set r := Real.sqrt (φ 0) with hr_def
  have hr0 : 0 < r := Real.sqrt_pos.2 (hpos 0 h0)
  -- `g = (√φ)⁻¹` satisfies `g' ≥ -1`, hence `g(t) ≥ 1/r - t`
  have hcomp := comparison (f := fun s => -(Real.sqrt (φ s))⁻¹) (g := fun s => -r⁻¹ + s)
    (f' := fun s => -(-(φ' s / (2 * Real.sqrt (φ s))) / φ s)) (g' := fun _ => 1)
    (a := 0) (b := T)
    (fun s hs => ((hasDerivAt_inv_sqrt (hd s hs) (hpos s hs)).neg).continuousAt.continuousWithinAt)
    (by fun_prop)
    (fun s hs => (hasDerivAt_inv_sqrt (hd s (Ico_subset_Icc_self hs))
      (hpos s (Ico_subset_Icc_self hs))).neg)
    (fun s _ => by simpa using (hasDerivAt_id s).const_add (-r⁻¹))
    (fun s hs => by
      have := abs_deriv_inv_sqrt_le (hpos s (Ico_subset_Icc_self hs)) (hb s (Ico_subset_Icc_self hs))
      exact (neg_le_abs _).trans this)
    (by simp [hr_def])
    t ht
  -- conclude
  have htr : t * r < 1 := by nlinarith [ht.2, ht.1]
  have hpt := hpos t ht
  have hst : 0 < Real.sqrt (φ t) := Real.sqrt_pos.2 hpt
  have hg : r⁻¹ - t ≤ (Real.sqrt (φ t))⁻¹ := by linarith
  have hpos' : 0 < r⁻¹ - t := by
    have : r⁻¹ - t = (1 - t * r) / r := by field_simp
    rw [this]; exact div_pos (by linarith) hr0
  have hsq : Real.sqrt (φ t) ≤ r / (1 - t * r) := by
    have h1 : Real.sqrt (φ t) ≤ (r⁻¹ - t)⁻¹ := by
      rw [le_inv_comm₀ hst hpos']; exact hg
    calc Real.sqrt (φ t) ≤ (r⁻¹ - t)⁻¹ := h1
      _ = r / (1 - t * r) := by field_simp
  have := pow_le_pow_left₀ hst.le hsq 2
  rw [Real.sq_sqrt hpt.le, div_pow] at this
  have hr2 : r ^ 2 = φ 0 := by rw [hr_def]; exact Real.sq_sqrt (hpos 0 h0).le
  rwa [hr2] at this

/-- **Self-concordant lower bound.**  If `φ > 0` on `[0, T]` with `|φ'| ≤ 2 φ^{3/2}`, then
`φ(0) / (1 + t φ(0)^{1/2})² ≤ φ(t)` on `[0, T]`. -/
theorem sc_lower {φ φ' : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t) (hpos : ∀ t ∈ Icc 0 T, 0 < φ t)
    (hb : ∀ t ∈ Icc 0 T, |φ' t| ≤ 2 * φ t * Real.sqrt (φ t)) :
    ∀ t ∈ Icc 0 T, φ 0 / (1 + t * Real.sqrt (φ 0)) ^ 2 ≤ φ t := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  set r := Real.sqrt (φ 0) with hr_def
  have hr0 : 0 < r := Real.sqrt_pos.2 (hpos 0 h0)
  -- `g = (√φ)⁻¹` satisfies `g' ≤ 1`, hence `g(t) ≤ 1/r + t`
  have hcomp := comparison (f := fun s => (Real.sqrt (φ s))⁻¹) (g := fun s => r⁻¹ + s)
    (f' := fun s => -(φ' s / (2 * Real.sqrt (φ s))) / φ s) (g' := fun _ => 1)
    (a := 0) (b := T)
    (fun s hs => (hasDerivAt_inv_sqrt (hd s hs) (hpos s hs)).continuousAt.continuousWithinAt)
    (by fun_prop)
    (fun s hs => hasDerivAt_inv_sqrt (hd s (Ico_subset_Icc_self hs))
      (hpos s (Ico_subset_Icc_self hs)))
    (fun s _ => by simpa using (hasDerivAt_id s).const_add r⁻¹)
    (fun s hs => by
      have := abs_deriv_inv_sqrt_le (hpos s (Ico_subset_Icc_self hs)) (hb s (Ico_subset_Icc_self hs))
      exact (le_abs_self _).trans this)
    (by simp [hr_def])
    t ht
  have hpt := hpos t ht
  have hst : 0 < Real.sqrt (φ t) := Real.sqrt_pos.2 hpt
  have hpos' : 0 < r⁻¹ + t := by have := inv_pos.2 hr0; linarith [ht.1]
  have hsq : r / (1 + t * r) ≤ Real.sqrt (φ t) := by
    have h1 : (r⁻¹ + t)⁻¹ ≤ Real.sqrt (φ t) := by
      rw [inv_le_comm₀ hpos' hst]; exact hcomp
    calc r / (1 + t * r) = (r⁻¹ + t)⁻¹ := by field_simp
      _ ≤ Real.sqrt (φ t) := h1
  have hden : 0 < 1 + t * r := by nlinarith [ht.1]
  have := pow_le_pow_left₀ (div_nonneg hr0.le hden.le) hsq 2
  rw [Real.sq_sqrt hpt.le, div_pow] at this
  have hr2 : r ^ 2 = φ 0 := by rw [hr_def]; exact Real.sq_sqrt (hpos 0 h0).le
  rwa [hr2] at this

/-- **Uniqueness for the self-concordant equation.**  If `φ ≥ 0` on `[0, T]`, `|φ'| ≤ 2 φ^{3/2}` and
`φ(0) = 0`, then `φ = 0` on `[0, T]`. -/
theorem sc_zero {φ φ' : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hb : ∀ t ∈ Icc 0 T, |φ' t| ≤ 2 * φ t * Real.sqrt (φ t)) (h0 : φ 0 = 0) :
    ∀ t ∈ Icc 0 T, φ t = 0 := by
  have hcont : ContinuousOn φ (Icc 0 T) := continuousOn_of_hasDerivAt hd
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := φ) (f' := φ') (δ := 0)
    (K := 2 * Real.sqrt (max M 0)) (ε := 0) (a := 0) (b := T) hcont
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (by simp [h0])
    (fun x hx => by
      have hx' := Ico_subset_Icc_self hx
      have h1 := hb x hx'
      have h2 : Real.sqrt (φ x) ≤ Real.sqrt (max M 0) := by
        apply Real.sqrt_le_sqrt
        have := hM x hx'
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn x hx')] at this
        exact this.trans (le_max_left _ _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnn x hx'), add_zero]
      nlinarith [hnn x hx', Real.sqrt_nonneg (φ x)])
  intro t ht
  have := hgr t ht
  rw [gronwallBound_ε0_δ0] at this
  exact norm_le_zero_iff.1 this

end IPM
