module

public import Mathlib

/-!
# Positive definite bilinear forms on finite-dimensional spaces

For a positive definite bilinear form `B` on a finite-dimensional real vector space, every linear
functional `f` has a unique representer `z` with `B z = f`, which is the unique minimizer of the
quadratic `x ↦ B x x / 2 - f x` when `B` is symmetric.  Newton steps and weighted projections are
instances.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IPM

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **Representation.**  For a positive definite bilinear form on a finite-dimensional space, every
linear functional has a unique representer. -/
theorem exists_unique_rep [FiniteDimensional ℝ X] (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (f : X →ₗ[ℝ] ℝ) : ∃! z, ∀ x, B z x = f x := by
  have hinj : Function.Injective B := by
    intro z₁ z₂ h
    by_contra hne
    have := hpos (z₁ - z₂) (sub_ne_zero.2 hne)
    rw [show B (z₁ - z₂) = B z₁ - B z₂ from map_sub B z₁ z₂, h, sub_self,
      LinearMap.zero_apply] at this
    exact lt_irrefl 0 this
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 hinj
  obtain ⟨z, hz⟩ := hsurj f
  refine ⟨z, fun x => by rw [hz], fun z' hz' => hinj ?_⟩
  ext x
  rw [hz' x, hz]

/-- The representer minimizes the quadratic `x ↦ B x x / 2 - f x`. -/
theorem rep_minimizes (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x)
    (hpsd : ∀ x, 0 ≤ B x x) (f : X →ₗ[ℝ] ℝ) {z : X} (hz : ∀ x, B z x = f x) (x : X) :
    B z z / 2 - f z ≤ B x x / 2 - f x := by
  have h := hpsd (x - z)
  simp only [map_sub, LinearMap.sub_apply] at h
  rw [hsymm z x] at h
  have h1 := hz x
  have h2 := hz z
  rw [hsymm z x] at h1
  linarith

/-- A minimizer of `x ↦ B x x / 2 - f x` is the representer. -/
theorem rep_of_minimizes (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x)
    (hpsd : ∀ x, 0 ≤ B x x) (f : X →ₗ[ℝ] ℝ) {z : X}
    (hz : ∀ x, B z z / 2 - f z ≤ B x x / 2 - f x) (x : X) : B z x = f x := by
  -- `q(z + t x) - q(z) = t (B z x - f x) + t² B x x / 2 ≥ 0` for all `t`
  set a := B z x - f x
  set b := B x x
  have hb : 0 ≤ b := hpsd x
  have key : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * b / 2 := by
    intro t
    have := hz (z + t • x)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [hsymm x z] at this
    simp only [a, b]
    nlinarith
  have := key (-a / (b + 1))
  have hb1 : 0 < b + 1 := by linarith
  have h2 : -a / (b + 1) * a + (-a / (b + 1)) ^ 2 * b / 2 = -a ^ 2 * (b + 2) / (2 * (b + 1) ^ 2) := by
    field_simp; ring
  rw [h2] at this
  have h3 : 0 ≤ -a ^ 2 * (b + 2) / (2 * (b + 1) ^ 2) := this
  have h4 : 0 < 2 * (b + 1) ^ 2 := by positivity
  rw [le_div_iff₀ h4, zero_mul] at h3
  have : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
  have ha : a = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 this
  simp only [a] at ha
  linarith

end IPM
