module

public import Mathlib

/-!
# Small facts for limit arguments

Uniform statements on compact sets from joint eventual statements (for a general filter), the
dual family of a linearly independent family of functionals, and the representation of the
functionals dominated by a positive semidefinite symmetric bilinear form.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology Set

namespace IPM

/-- A version of `IsCompact.eventually_forall_of_forall_eventually` for a general filter in the
first variable. -/
lemma IsCompact.eventually_forall_of_forall_eventually' {X Y : Type*} [TopologicalSpace Y]
    {l : Filter X} {K : Set Y} (hK : IsCompact K) {P : X → Y → Prop}
    (hP : ∀ y ∈ K, ∀ᶠ z : X × Y in l ×ˢ 𝓝 y, P z.1 z.2) : ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  simp only [← eventually_iSup, ← hK.prod_nhdsSet_eq_biSup l] at hP
  exact hP.curry.mono fun _ h => h.self_of_nhdsSet

/-- **Dual families.**  A linearly independent finite family of continuous functionals on a
finite-dimensional space has a dual family of vectors. -/
lemma exists_dual_family {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {φ : ι → V →L[ℝ] ℝ} (hφ : LinearIndependent ℝ φ) :
    ∃ x : ι → V, ∀ i j, φ i (x j) = if i = j then 1 else 0 := by
  let Φ : V →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (φ i : V →ₗ[ℝ] ℝ)
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.dualMap_injective_iff]
    refine (injective_iff_map_eq_zero _).2 fun l hl => ?_
    have hc : ∑ i, l (Pi.single i 1) • φ i = 0 := by
      ext v
      have := LinearMap.congr_fun hl v
      simp only [LinearMap.dualMap_apply, LinearMap.zero_apply] at this
      rw [LinearMap.pi_apply_eq_sum_univ l] at this
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
        Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
        funext j; simp [Pi.single_apply, eq_comm]
      simp only [Φ, LinearMap.pi_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, e]
      ring
    have h0 := Fintype.linearIndependent_iff.1 hφ _ hc
    refine LinearMap.ext fun a => ?_
    rw [LinearMap.pi_apply_eq_sum_univ l, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      funext j; simp [Pi.single_apply, eq_comm]
    rw [this, h0 i, smul_zero]
  choose x hx using fun j => hsurj (Pi.single j 1)
  refine ⟨x, fun i j => ?_⟩
  have := congrFun (hx j) i
  simp only [Φ, LinearMap.pi_apply, ContinuousLinearMap.coe_coe] at this
  rw [this, Pi.single_apply]

/-- **Representation by a positive semidefinite form.**  If `b` is a symmetric positive
semidefinite bilinear form on a finite-dimensional space and `λ(y)² ≤ β b(y, y)` with `β ≥ 0`,
then `λ = b(η, ·)` for some `η` with `b(η, η) ≤ β`. -/
lemma exists_rep_of_dominated {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x y, b x y = b y x) (hpos : ∀ x, 0 ≤ b x x)
    (l : V →ₗ[ℝ] ℝ) {β : ℝ} (hβ : 0 ≤ β) (hl : ∀ y, l y ^ 2 ≤ β * b y y) :
    ∃ η, (∀ y, b η y = l y) ∧ b η η ≤ β := by
  -- Cauchy–Schwarz for `b`
  have hcs : ∀ x y, b x y ^ 2 ≤ b x x * b y y := by
    intro x y
    have hq : ∀ t : ℝ, 0 ≤ b x x + 2 * t * b x y + t ^ 2 * b y y := by
      intro t
      have := hpos (x + t • y)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hsym y x] at this
      linarith
    rcases (hpos y).lt_or_eq with hy | hy
    · have := hq (-(b x y) / b y y)
      have e : b x x + 2 * (-b x y / b y y) * b x y + (-b x y / b y y) ^ 2 * b y y =
          b x x - b x y ^ 2 / b y y := by field_simp; ring
      rw [e, sub_nonneg, div_le_iff₀ hy] at this
      linarith
    · rw [← hy, mul_zero]
      by_contra hne
      push_neg at hne
      have hb : b x y ≠ 0 := fun h => by rw [h] at hne; simp at hne
      have := hq (-(b x x + 1) / (2 * b x y))
      rw [← hy] at this
      have e : b x x + 2 * (-(b x x + 1) / (2 * b x y)) * b x y +
          (-(b x x + 1) / (2 * b x y)) ^ 2 * 0 = -1 := by field_simp; ring
      rw [e] at this
      linarith
  -- the kernel and a complement on which `b` is definite
  let N : Submodule ℝ V := LinearMap.ker b
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl N
  have hNz : ∀ κ ∈ N, ∀ y, b κ y = 0 := fun κ hκ y => by
    have : b κ = 0 := hκ
    rw [this, LinearMap.zero_apply]
  have hlN : ∀ κ ∈ N, l κ = 0 := fun κ hκ => by
    have := hl κ
    rw [hNz κ hκ κ, mul_zero] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
  -- `w ↦ b(w, ·)|_W` is injective on `W`, hence surjective onto the dual of `W`
  let T : W →ₗ[ℝ] Module.Dual ℝ W := (b.domRestrict W).compl₂ W.subtype
  have hTinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun w hw => ?_
    have h1 : ∀ w' : W, b w w' = 0 := fun w' => LinearMap.congr_fun hw w'
    have h2 : ∀ y, b w y = 0 := by
      intro y
      obtain ⟨n', w', hn', hw', rfl⟩ : ∃ n' w', n' ∈ N ∧ w' ∈ W ∧ n' + w' = y := by
        have := Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top (x := y))
        obtain ⟨n', hn', w', hw', h⟩ := this
        exact ⟨n', w', hn', hw', h⟩
      rw [map_add, hsym, hNz n' hn' w, zero_add]
      exact h1 ⟨w', hw'⟩
    have hwN : (w : V) ∈ N := LinearMap.ext fun y => by rw [LinearMap.zero_apply]; exact h2 y
    have : (w : V) = 0 := (Submodule.disjoint_def.1 hW.disjoint) _ hwN w.2
    exact Subtype.ext this
  have hTsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 hTinj
  obtain ⟨w, hw⟩ := hTsurj (l.domRestrict W)
  have hrep : ∀ y, b w y = l y := by
    intro y
    obtain ⟨n', hn', w', hw', rfl⟩ : ∃ n', n' ∈ N ∧ ∃ w', w' ∈ W ∧ n' + w' = y :=
      Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top (x := y))
    rw [map_add, map_add, hsym, hNz n' hn' w, hlN n' hn', zero_add, zero_add]
    exact LinearMap.congr_fun hw ⟨w', hw'⟩
  refine ⟨w, hrep, ?_⟩
  have h1 := hl w
  rw [← hrep w] at h1
  rcases (hpos w).lt_or_eq with hp | hp
  · nlinarith
  · rw [← hp]; exact hβ

end IPM
