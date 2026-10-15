module

public import Formal.SharpPath
public import Formal.PerNode

/-!
# The counts of Theorem 7.6 (b) and (c)

On the family of Section 7.3: the upper bounds (b), from Theorem 4.11 and the stability bounds of
`Formal.SharpPath`, and the lower bounds (c).  The lower bounds rest on three facts about a pair
`(x, λ)` in `N_∞(β; μ)`: the proximity pins the slack gap `ρ = s - q²` at every node between
`0.69 μ_k` and `1.81 μ_k` (`e:sharpgap`); a step that is at most `r̄` in the local norm at every
node moves the gradient `ζ` of the first element by at most `2√β √(μ_k)` there and shrinks every
`ρ` by at most the factor `1 - 2√β` (`e:sharpnorm`); and the gradient of the first element starts
below `1 - δ + ½ √(μ₀/(mℓ))` and ends above `1 - δ/2`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology Set

namespace IPM

namespace Sharp

variable {T : Mesh1} {ℓ : ℝ}

/-! ### A step in the coordinates of the slice `t = 1` -/

lemma grd_add (x d : (sDisc T).Var) (e : Fin (T.K + 1)) :
    grd T (x + d) e = grd T x e + T.slope e d.1 := by
  unfold grd
  rw [Prod.fst_add, map_add]
  ring

lemma grd_sub (x x' : (sDisc T).Var) (e : Fin (T.K + 1)) :
    grd T x e - grd T x' e = T.slope e (x - x').1 := by
  unfold grd
  rw [Prod.fst_sub, map_sub]
  ring

lemma rhoN_add (x d : (sDisc T).Var) (k : Fin (2 * (T.K + 1))) :
    rhoN T (x + d) k = rhoN T x k +
      (d.2 k - 2 * grd T x (T.elemOf k) * T.slope (T.elemOf k) d.1) -
        T.slope (T.elemOf k) d.1 ^ 2 := by
  unfold rhoN
  rw [grd_add, Prod.snd_add, Pi.add_apply]
  ring

lemma rhoN_pos {x : (sDisc T).Var} (hx : (sProg T).Interior x) (k : Fin (2 * (T.K + 1))) :
    0 < rhoN T x k := by
  have := (interior_iff.1 hx) k
  unfold rhoN
  linarith

lemma rhoN_le {x : (sDisc T).Var} (k : Fin (2 * (T.K + 1))) : rhoN T x k ≤ x.2 k := by
  unfold rhoN
  nlinarith [sq_nonneg (grd T x (T.elemOf k))]

/-- The local norm of a step at a strictly feasible point (`e:sharpnorm`). -/
lemma hess_u_G {x : (sDisc T).Var} (hx : (sProg T).Interior x) (k : Fin (2 * (T.K + 1)))
    (d : (sDisc T).Var) :
    hess F2 ((sProg T).u x k) ((sProg T).G k d) =
      (d.2 k - 2 * grd T x (T.elemOf k) * T.slope (T.elemOf k) d.1) ^ 2 / rhoN T x k ^ 2 +
        2 * T.slope (T.elemOf k) d.1 ^ 2 / rhoN T x k + d.2 k ^ 2 / (2 * x.2 k ^ 2) := by
  rw [sProg_u, sProg_G, hess_F2_stq (by simpa using (interior_iff.1 hx) k)]
  simp [rhoN]

/-- A step that is at most `r` in the local norm at the node `k` changes `s - 2qζ` by at most
`rρ` and the gradient by at most `r (ρ/2)^{1/2}` (`e:sharpnorm`). -/
lemma step_bounds {x : (sDisc T).Var} (hx : (sProg T).Interior x) (k : Fin (2 * (T.K + 1)))
    (d : (sDisc T).Var) {r : ℝ}
    (hr : localNorm F2 ((sProg T).u x k) ((sProg T).G k d) ≤ r) :
    (d.2 k - 2 * grd T x (T.elemOf k) * T.slope (T.elemOf k) d.1) ^ 2 ≤
        r ^ 2 * rhoN T x k ^ 2 ∧
      T.slope (T.elemOf k) d.1 ^ 2 ≤ r ^ 2 * rhoN T x k / 2 := by
  have hρ := rhoN_pos hx k
  have hs : 0 < x.2 k := lt_of_lt_of_le hρ (rhoN_le k)
  obtain ⟨a, ha⟩ : ∃ a, a = (d.2 k - 2 * grd T x (T.elemOf k) * T.slope (T.elemOf k) d.1) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = T.slope (T.elemOf k) d.1 ^ 2 := ⟨_, rfl⟩
  have hH := hess_u_G hx k d
  rw [← ha, ← hb] at hH
  rw [← ha, ← hb]
  have ha0 : 0 ≤ a := ha ▸ sq_nonneg _
  have hb0 : 0 ≤ b := hb ▸ sq_nonneg _
  have hc0 : 0 ≤ d.2 k ^ 2 / (2 * x.2 k ^ 2) := by positivity
  have hHle : hess F2 ((sProg T).u x k) ((sProg T).G k d) ≤ r ^ 2 := by
    have hn : localNorm F2 ((sProg T).u x k) ((sProg T).G k d) =
        Real.sqrt (hess F2 ((sProg T).u x k) ((sProg T).G k d)) := rfl
    rw [hn] at hr
    have hpos : 0 ≤ hess F2 ((sProg T).u x k) ((sProg T).G k d) := by
      rw [hH]; positivity
    have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
    exact (Real.sqrt_le_left hr0).1 hr
  rw [hH] at hHle
  have h1 : a / rhoN T x k ^ 2 ≤ r ^ 2 := by
    have : 0 ≤ 2 * b / rhoN T x k := by positivity
    linarith
  have h2 : 2 * b / rhoN T x k ≤ r ^ 2 := by
    have : 0 ≤ a / rhoN T x k ^ 2 := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)] at h1 h2
  constructor <;> nlinarith

/-- `r̄ + r̄²/2 ≤ 2√β`. -/
lemma rbar_add_sq_le (β : ℝ) : rbar β + rbar β ^ 2 / 2 ≤ 2 * Real.sqrt β := by
  unfold rbar
  have hy : 0 ≤ 2 * Real.sqrt β := by positivity
  generalize 2 * Real.sqrt β = y at hy ⊢
  rw [div_pow, div_div, div_add_div _ _ (by positivity) (by positivity),
    div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hy (sq_nonneg y), sq_nonneg y, mul_nonneg hy hy]

lemma rbar_le_two_sqrt (β : ℝ) : rbar β ≤ 2 * Real.sqrt β := by
  have := rbar_add_sq_le β
  nlinarith [sq_nonneg (rbar β)]

/-! ### The dual and the proximity -/

/-- Every dual point has the `s`-component `ω_k` at the node `k`. -/
lemma dualEq_s {l : (sProg T).Y} (hl : (sProg T).DualEq l) (k : Fin (2 * (T.K + 1))) :
    inner ℝ (l k) (stq 1 0 (EuclideanSpace.single 0 0) : E3) = (sDisc T).ω k := by
  have h := hl ((0 : EuclideanSpace ℝ (Fin T.K)), (Pi.single k (1 : ℝ) : Fin (2 * (T.K + 1)) → ℝ))
  rw [sProg_c] at h
  have hG : ∀ j, (sProg T).G j ((0 : EuclideanSpace ℝ (Fin T.K)),
      (Pi.single k (1 : ℝ) : Fin (2 * (T.K + 1)) → ℝ)) =
      stq ((Pi.single k (1 : ℝ) : Fin (2 * (T.K + 1)) → ℝ) j) 0 (EuclideanSpace.single 0 0) :=
    fun j => by rw [sProg_G]; simp
  simp only [hG] at h
  have hinner : ∀ j, inner ℝ (l j) (stq ((Pi.single k (1 : ℝ) : Fin (2 * (T.K + 1)) → ℝ) j) 0
      (EuclideanSpace.single 0 0) : E3) =
      (Pi.single k (1 : ℝ) : Fin (2 * (T.K + 1)) → ℝ) j *
        inner ℝ (l j) (stq 1 0 (EuclideanSpace.single 0 0) : E3) := by
    intro j
    rw [inner_E3, inner_E3]
    simp only [stq_apply_zero, stq_apply_one, stq_apply_two]
    simp
    ring
  simp only [hinner] at h
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp),
    Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)] at h
  simpa using h

/-- The residual in the direction `(1, 0, 0)`: `ψ_{k,s} = 1/μ_k - 1/ρ - 1/(2s)`. -/
lemma inner_resid_s {x : (sDisc T).Var} {l : (sProg T).Y} (hx : (sProg T).Interior x)
    (hl : (sProg T).DualEq l) {μ : ℝ} (hμ : 0 < μ) (k : Fin (2 * (T.K + 1))) :
    inner ℝ ((sProg T).resid x l μ k) (stq 1 0 (EuclideanSpace.single 0 0) : E3) =
      1 / μE T μ (T.elemOf k) - 1 / rhoN T x k - 1 / (2 * x.2 k) := by
  unfold ConicProgram.resid
  rw [inner_add_left, real_inner_smul_left, dualEq_s hl k]
  have hg := inner_gradient_u hx k 1 0
  simp only [mul_zero, sub_zero] at hg
  change (((sProg T).θ k * μ)⁻¹ * (sDisc T).ω k +
    inner ℝ (gradient F2 ((sProg T).u x k)) (stq 1 0 (EuclideanSpace.single 0 0) : E3)) = _
  rw [hg, sProg_θ, sDisc_ω]
  unfold μE
  have hl0 := T.len_pos (T.elemOf k)
  field_simp
  ring

/-- The proximity at a node bounds the slack equation: `|ρ/μ_k - 1 - ρ/(2s)| ≤ (3/2)^{1/2} π_k`
(`e:sharpgap`). -/
lemma prox_sq {x : (sDisc T).Var} {l : (sProg T).Y} (hx : (sProg T).Interior x)
    (hl : (sProg T).DualEq l) {μ β : ℝ} (hμ : 0 < μ) (k : Fin (2 * (T.K + 1)))
    (hπ : (sProg T).prox x l μ k ≤ β) :
    (rhoN T x k / μE T μ (T.elemOf k) - 1 - rhoN T x k / (2 * x.2 k)) ^ 2 ≤ 3 / 2 * β ^ 2 := by
  have hP := standing T
  have hW : IsPosDef (hessOp F2 ((sProg T).u x k)) := hP.posDef_u hx k
  have hπ0 : 0 ≤ (sProg T).prox x l μ k := ConicProgram.prox_nonneg hP hx l μ k
  have hρ := rhoN_pos hx k
  have hs : 0 < x.2 k := lt_of_lt_of_le hρ (rhoN_le k)
  have hρs : rhoN T x k ≤ x.2 k := rhoN_le k
  have hμ' := μE_pos hμ (T.elemOf k) (T := T)
  have h1 := abs_inner_le_wDualNorm_mul hW ((sProg T).resid x l μ k)
    (stq 1 0 (EuclideanSpace.single 0 0) : E3)
  have hprox : wDualNorm (hessOp F2 ((sProg T).u x k)) ((sProg T).resid x l μ k) =
      (sProg T).prox x l μ k := rfl
  have hnorm : wNorm (hessOp F2 ((sProg T).u x k)) (stq 1 0 (EuclideanSpace.single 0 0) : E3) =
      Real.sqrt (1 / rhoN T x k ^ 2 + 1 / (2 * x.2 k ^ 2)) := by
    show Real.sqrt (hess F2 _ _) = _
    rw [sProg_u, hess_F2_stq (by simpa using (interior_iff.1 hx) k)]
    congr 1
    simp [rhoN]
  rw [hprox, hnorm, inner_resid_s hx hl hμ k] at h1
  obtain ⟨A, hA⟩ : ∃ A, A = 1 / μE T μ (T.elemOf k) - 1 / rhoN T x k - 1 / (2 * x.2 k) :=
    ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 1 / rhoN T x k ^ 2 + 1 / (2 * x.2 k ^ 2) := ⟨_, rfl⟩
  rw [← hA, ← hH] at h1
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  have h2 : A ^ 2 ≤ β ^ 2 * H := by
    have h3 : A ^ 2 ≤ ((sProg T).prox x l μ k * Real.sqrt H) ^ 2 := by
      rw [← sq_abs A]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, Real.sq_sqrt hH0] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hπ0 hπ 2) hH0)
  have e1 : rhoN T x k / μE T μ (T.elemOf k) - 1 - rhoN T x k / (2 * x.2 k) = rhoN T x k * A := by
    rw [hA]; field_simp
  have e2 : rhoN T x k ^ 2 * H = 1 + rhoN T x k ^ 2 / (2 * x.2 k ^ 2) := by
    rw [hH]; field_simp
  have h4 : rhoN T x k ^ 2 / (2 * x.2 k ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [e1, mul_pow]
  calc rhoN T x k ^ 2 * A ^ 2 ≤ rhoN T x k ^ 2 * (β ^ 2 * H) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = β ^ 2 * (rhoN T x k ^ 2 * H) := by ring
    _ ≤ β ^ 2 * (3 / 2) := by
        rw [e2]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 3 / 2 * β ^ 2 := by ring

/-- At a node of a pair in `N_∞(β; μ)`, `β ≤ 1/4`, the slack gap lies between `0.69 μ_k` and
`1.81 μ_k` (`e:sharpgap`). -/
lemma prox_rho {x : (sDisc T).Var} {l : (sProg T).Y} (hx : (sProg T).Interior x)
    (hl : (sProg T).DualEq l) {μ β : ℝ} (hμ : 0 < μ) (hβ4 : β ≤ 1 / 4) (k : Fin (2 * (T.K + 1)))
    (hπ : (sProg T).prox x l μ k ≤ β) :
    69 / 100 * μE T μ (T.elemOf k) ≤ rhoN T x k ∧ rhoN T x k ≤ 181 / 100 * μE T μ (T.elemOf k) := by
  have hβ0 : 0 ≤ β := (ConicProgram.prox_nonneg (standing T) hx l μ k).trans hπ
  have h := prox_sq hx hl hμ k hπ
  have hρ := rhoN_pos hx k
  have hs : 0 < x.2 k := lt_of_lt_of_le hρ (rhoN_le k)
  have hρs : rhoN T x k ≤ x.2 k := rhoN_le k
  have hμ' := μE_pos hμ (T.elemOf k) (T := T)
  obtain ⟨r, hr⟩ : ∃ r, r = rhoN T x k / μE T μ (T.elemOf k) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = rhoN T x k / (2 * x.2 k) := ⟨_, rfl⟩
  rw [← hr, ← ht] at h
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht, div_le_iff₀ (by positivity)]; linarith
  have hβ2 : 3 / 2 * β ^ 2 ≤ 3 / 32 := by nlinarith
  have hlo : 69 / 100 ≤ r := by nlinarith
  have hhi : r ≤ 181 / 100 := by nlinarith
  have hρr : rhoN T x k = r * μE T μ (T.elemOf k) := by rw [hr]; field_simp
  rw [hρr]
  constructor <;> nlinarith

/-! ### The start and the end of a run -/

/-- At the output of Algorithm 2 at `μ₀` with a radius `β ≤ 1/4`, the gradient of the first
element is within `½ μ_ℓ^{1/2}` of the central one, `μ_ℓ = μ₀/(mℓ)`. -/
lemma start_grd {x₀ : (sDisc T).Var} (hx₀ : (sProg T).Interior x₀) {μ₀ β βc : ℝ} (hμ₀ : 0 < μ₀)
    (hβc : 0 < βc) (hβcβ : βc ≤ β) (hβ4 : β ≤ 1 / 4) {V : ℕ → Submodule ℝ (sDisc T).Var}
    {J : ℕ} (hV : IsHierarchy V J) {m : ℕ} {s₀ : (sProg T).State}
    (hs₀ : (sProg T).Alg2Out V J βc β μ₀ x₀ m s₀) {xc : (sDisc T).Var}
    (hxc : (sProg T).IsCentral μ₀ xc) :
    (grd T s₀.x 0 - grd T xc 0) ^ 2 ≤ μE T μ₀ 0 / 4 := by
  have hP := standing T
  obtain ⟨-, -, h2, -⟩ :=
    (ConicProgram.initial_phase_output (sProg T) hP hV hβc hβcβ hβ4 hμ₀ hx₀ hxc).2.2 m s₀ hs₀
  have hβ0 : 0 < β := lt_of_lt_of_le hβc hβcβ
  have hhalf : β / (1 - 2 * β) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hloc := (ConicProgram.localNorm_le_norm2 hP ((sProg T).u xc)
    ((sProg T).u s₀.x - (sProg T).u xc) (node0 T 0)).trans (h2.trans hhalf)
  have heq : ((sProg T).u s₀.x - (sProg T).u xc) (node0 T 0) =
      (sProg T).G (node0 T 0) (s₀.x - xc) := by
    rw [Pi.sub_apply]
    exact ConicProgram.u_sub_u _ _ _
  rw [heq] at hloc
  obtain ⟨-, hb⟩ := step_bounds hxc.1 (node0 T 0) (s₀.x - xc) hloc
  rw [elemOf_node0, ← grd_sub] at hb
  have hsl := central_slackE hμ₀ hxc 0
  obtain ⟨-, -, hρle, -, -⟩ := slackEq_facts (μE_pos hμ₀ 0) hsl.1 hsl.2
  have : rhoN T xc (node0 T 0) = rhoE T xc 0 := rfl
  rw [this] at hb
  nlinarith

/-- A pair in `N_∞(β; μ)` whose duality gap is at most `ε` has `ℓ (ζ_ℓ - 1)² ≤ ε`. -/
lemma end_grd (hT : IsSharpMesh T ℓ) {x : (sDisc T).Var} {l : (sProg T).Y} {μ β ε : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hμ : 0 < μ) (hN : (sProg T).InNbhd β μ x l)
    (hgap : (sProg T).gap x l ≤ ε) :
    ℓ * (grd T x 0 - 1) ^ 2 ≤ ε := by
  obtain ⟨-, -, hsub, heq⟩ := ConicProgram.duality_gap (sProg T) (standing T) hβ hβ1 hμ hN
  have h1 := hsub (xsol T) (isSolution_xsol hT).1
  rw [c_xsol hT, heq] at h1
  have hfeas : (sProg T).Feasible x := fun k => interior_subset (hN.1.1 k)
  have h2 := objective_ge hT hfeas
  have h3 : T.len 0 * (grd T x 0 - 1) ^ 2 ≤ ∑ e, T.len e * (grd T x e - 1) ^ 2 :=
    Finset.single_le_sum (f := fun e => T.len e * (grd T x e - 1) ^ 2)
      (fun e _ => mul_nonneg (T.len_pos e).le (sq_nonneg _)) (Finset.mem_univ 0)
  rw [hT.len_zero] at h3
  linarith

/-! ### Along a run of Algorithm 1 -/

/-- Along a run of Algorithm 1 from an output of Algorithm 2 at `μ₀` with a radius `β ≤ 1/4`,
with reductions `A ⊆ (0, 1)` that are all at least `a`: `μ_j ≤ (1 - a)^j μ₀`; the gradient of the
first element moves by at most `2 β^{1/2} μ_ℓ^{1/2} ∑_{i<j} (1 - a)^{i/2}` in all, since a step
moves it by at most `r̄ (ρ/2)^{1/2} ≤ 2 (β μ_ℓ(μ_i))^{1/2}`; and every slack gap is at least
`(1 - 2√β)^j` times its starting value, since a step changes it by at most `(r̄ + r̄²/2) ρ`. -/
lemma run_inv {x₀ : (sDisc T).Var} (hx₀ : (sProg T).Interior x₀) {μ₀ β βc ε a : ℝ}
    (hμ₀ : 0 < μ₀) (hβc : 0 < βc) (hβcβ : βc ≤ β) (hβ4 : β ≤ 1 / 4)
    {V : ℕ → Submodule ℝ (sDisc T).Var} {J : ℕ} (hV : IsHierarchy V J) {m : ℕ}
    {s₀ : (sProg T).State} (hs₀ : (sProg T).Alg2Out V J βc β μ₀ x₀ m s₀) {A : Set ℝ}
    (hA01 : A ⊆ Ioo 0 1) (ha1 : a < 1) (hAa : ∀ α ∈ A, a ≤ α) :
    ∀ j s, (sProg T).Reach β ε A s₀ j s →
      0 < s.μ ∧ s.μ ≤ (1 - a) ^ j * μ₀ ∧ (sProg T).InNbhd β s.μ s.x s.l ∧
      |grd T s.x 0 - grd T s₀.x 0| ≤
        2 * Real.sqrt β * Real.sqrt (μE T μ₀ 0) *
          ∑ i ∈ Finset.range j, Real.sqrt (1 - a) ^ i ∧
      ∀ k, (1 - 2 * Real.sqrt β) ^ j * rhoN T s₀.x k ≤ rhoN T s.x k := by
  have hP := standing T
  have hβ : 0 < β := lt_of_lt_of_le hβc hβcβ
  have hreach := ConicProgram.reach_inNbhd hP hx₀ hμ₀ hβ4 hβc hβcβ hV hs₀ hA01 (ε := ε)
  obtain ⟨mi, d, -, -, -, -, hμs⟩ := id hs₀
  have hsqβ : Real.sqrt β ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hsqβ0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg _
  have hM := μE_pos hμ₀ 0 (T := T)
  have hrb0 : 0 ≤ rbar β := ConicProgram.rbar_nonneg β
  have hrb := rbar_le_two_sqrt β
  have hrb2 : rbar β ^ 2 ≤ 4 * β := by
    have := pow_le_pow_left₀ hrb0 hrb 2
    rw [mul_pow, Real.sq_sqrt hβ.le] at this
    linarith
  have hrbs := rbar_add_sq_le β
  intro j s hs
  induction hs with
  | start =>
    obtain ⟨h1, h2⟩ := hreach 0 s₀ ConicProgram.Reach.start
    exact ⟨h1, by rw [hμs, pow_zero, one_mul], h2, by simp, fun k => by simp⟩
  | @step j s s' hs hgap hstep ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨h1', h3'⟩ := hreach (j + 1) s' (ConicProgram.Reach.step hs hgap hstep)
    obtain ⟨α, hαA, d, ⟨-, hpass⟩, -, rfl⟩ := hstep
    have hloc := fun k => (hpass k).1
    obtain ⟨hα0, hα1⟩ := hA01 hαA
    have haα := hAa α hαA
    have hx := h3.1.1
    refine ⟨h1', ?_, h3', ?_, fun k => ?_⟩
    · show (1 - α) * s.μ ≤ (1 - a) ^ (j + 1) * μ₀
      rw [pow_succ]
      calc (1 - α) * s.μ ≤ (1 - a) * s.μ := mul_le_mul_of_nonneg_right (by linarith) h1.le
        _ ≤ (1 - a) * ((1 - a) ^ j * μ₀) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = _ := by ring
    · show |grd T (s.x + d) 0 - grd T s₀.x 0| ≤ _
      -- the step of the gradient of the first element
      obtain ⟨-, hb⟩ := step_bounds hx (node0 T 0) d (hloc (node0 T 0))
      rw [elemOf_node0] at hb
      obtain ⟨-, hρ⟩ := prox_rho hx h3.1.2.2 h1 hβ4 (node0 T 0) (h3.2 (node0 T 0))
      rw [elemOf_node0] at hρ
      have hμE : μE T s.μ 0 ≤ (1 - a) ^ j * μE T μ₀ 0 := by
        unfold μE
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right h2 (by have := T.len_pos 0; positivity)
      have hρ0 := rhoN_pos hx (node0 T 0)
      have hsl2 : T.slope 0 d.1 ^ 2 ≤
          (2 * Real.sqrt β * Real.sqrt (μE T μ₀ 0) * Real.sqrt (1 - a) ^ j) ^ 2 := by
        have e : (2 * Real.sqrt β * Real.sqrt (μE T μ₀ 0) * Real.sqrt (1 - a) ^ j) ^ 2 =
            4 * β * ((1 - a) ^ j * μE T μ₀ 0) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hβ.le, Real.sq_sqrt hM.le, ← pow_mul,
            mul_comm j 2, pow_mul, Real.sq_sqrt (by linarith)]
          ring
        rw [e]
        calc T.slope 0 d.1 ^ 2 ≤ rbar β ^ 2 * rhoN T s.x (node0 T 0) / 2 := hb
          _ ≤ 4 * β * (181 / 100 * μE T s.μ 0) / 2 := by gcongr
          _ ≤ 4 * β * μE T s.μ 0 := by
              have := μE_pos h1 0 (T := T)
              nlinarith
          _ ≤ 4 * β * ((1 - a) ^ j * μE T μ₀ 0) := by gcongr
      have hsl := abs_le_of_sq_le_sq hsl2 (by positivity)
      rw [grd_add, Finset.sum_range_succ, mul_add]
      calc |grd T s.x 0 + T.slope 0 d.1 - grd T s₀.x 0|
          = |(grd T s.x 0 - grd T s₀.x 0) + T.slope 0 d.1| := by ring_nf
        _ ≤ |grd T s.x 0 - grd T s₀.x 0| + |T.slope 0 d.1| := abs_add_le _ _
        _ ≤ _ := add_le_add h4 hsl
    · show (1 - 2 * Real.sqrt β) ^ (j + 1) * rhoN T s₀.x k ≤ rhoN T (s.x + d) k
      obtain ⟨ha, hb⟩ := step_bounds hx k d (hloc k)
      have hρ0 := rhoN_pos hx k
      have ha2 : (d.2 k - 2 * grd T s.x (T.elemOf k) * T.slope (T.elemOf k) d.1) ^ 2 ≤
          (rbar β * rhoN T s.x k) ^ 2 := by rw [mul_pow]; exact ha
      have ha' := (abs_le_of_sq_le_sq' ha2 (by positivity)).1
      rw [rhoN_add, pow_succ]
      have h5k := h5 k
      have hstep : (1 - 2 * Real.sqrt β) * rhoN T s.x k ≤ rhoN T s.x k +
          (d.2 k - 2 * grd T s.x (T.elemOf k) * T.slope (T.elemOf k) d.1) -
            T.slope (T.elemOf k) d.1 ^ 2 := by
        nlinarith
      calc (1 - 2 * Real.sqrt β) ^ j * (1 - 2 * Real.sqrt β) * rhoN T s₀.x k
          = (1 - 2 * Real.sqrt β) * ((1 - 2 * Real.sqrt β) ^ j * rhoN T s₀.x k) := by ring
        _ ≤ (1 - 2 * Real.sqrt β) * rhoN T s.x k :=
            mul_le_mul_of_nonneg_left h5k (by linarith)
        _ ≤ _ := hstep

/-! ### The lower bounds for Algorithm 1 -/

/-- From the output of Algorithm 2 at `μ₀` to a returned pair, the gradient of the first element
moves up by at least `δ/2 - ½ μ_ℓ^{1/2}`. -/
lemma forced_move (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hKℓ : 8 + 5 * μ₀ ≤ T.K * ℓ) (hεδ : ε ≤ ℓ * (μ₀ / (19 + 12 * μ₀)) ^ 2 / 4)
    {x₀ : (sDisc T).Var} (hx₀ : (sProg T).Interior x₀) {β βc : ℝ} (hβc : 0 < βc)
    (hβcβ : βc ≤ β) (hβ4 : β ≤ 1 / 4) {V : ℕ → Submodule ℝ (sDisc T).Var} {J : ℕ}
    (hV : IsHierarchy V J) {m : ℕ} {s₀ : (sProg T).State}
    (hs₀ : (sProg T).Alg2Out V J βc β μ₀ x₀ m s₀) {x : (sDisc T).Var} {l : (sProg T).Y} {μ : ℝ}
    (hμ : 0 < μ) (hN : (sProg T).InNbhd β μ x l) (hgap : (sProg T).gap x l ≤ ε) :
    μ₀ / (19 + 12 * μ₀) / 2 - Real.sqrt (μE T μ₀ 0) / 2 ≤ grd T x 0 - grd T s₀.x 0 := by
  have hP := standing T
  have hβ : 0 < β := lt_of_lt_of_le hβc hβcβ
  have hℓ0 := hT.ℓ_pos
  obtain ⟨xc, hxc⟩ := ((ConicProgram.central_path (sProg T) hP).1 μ₀ hμ₀).exists
  have hM := μE_pos hμ₀ 0 (T := T)
  -- the start
  have h1 := start_grd hx₀ hμ₀ hβc hβcβ hβ4 hV hs₀ hxc
  have h1' : grd T s₀.x 0 - grd T xc 0 ≤ Real.sqrt (μE T μ₀ 0) / 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [div_pow, Real.sq_sqrt hM.le]
    linarith
  -- the drift
  have h2 := drift hT hℓ hμ₀ hKℓ hxc
  -- the end
  have h3 := end_grd hT hβ (by linarith) hμ hN hgap
  have hδ0 : 0 ≤ μ₀ / (19 + 12 * μ₀) := by positivity
  have h3' : -(μ₀ / (19 + 12 * μ₀) / 2) ≤ grd T x 0 - 1 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).1
    have : ℓ * (grd T x 0 - 1) ^ 2 ≤ ℓ * (μ₀ / (19 + 12 * μ₀) / 2) ^ 2 := by
      calc ℓ * (grd T x 0 - 1) ^ 2 ≤ ε := h3
        _ ≤ _ := by rw [div_pow]; linarith
    exact le_of_mul_le_mul_left this hℓ0
  linarith

/-- `δ (Λ* - 1)/μ₀^{1/2} ≤ δ/μ_ℓ^{1/2}`, as `Λ* - 1 ≤ (kℓ)^{1/2} ≤ (mℓ)^{1/2}`. -/
lemma lamS_le (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ₀ δ : ℝ} (hμ₀ : 0 < μ₀) (hδ : 0 ≤ δ) :
    δ * (lamS T ℓ - 1) / Real.sqrt μ₀ ≤ δ / Real.sqrt (μE T μ₀ 0) := by
  have hℓ0 := hT.ℓ_pos
  have hK : (0 : ℝ) ≤ T.K := Nat.cast_nonneg _
  have hm : 0 < ((T.K : ℝ) + 1) * ℓ := by positivity
  have he : Real.sqrt (μE T μ₀ 0) = Real.sqrt μ₀ / Real.sqrt (((T.K : ℝ) + 1) * ℓ) := by
    unfold μE
    rw [hT.len_zero, Real.sqrt_div' _ hm.le]
  have hl : lamS T ℓ - 1 ≤ Real.sqrt (((T.K : ℝ) + 1) * ℓ) := by
    unfold lamS
    have : Real.sqrt (T.K * ℓ * (1 - ℓ)) ≤ Real.sqrt (((T.K : ℝ) + 1) * ℓ) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hs0 : 0 < Real.sqrt μ₀ := Real.sqrt_pos.2 hμ₀
  have hs1 : 0 < Real.sqrt (((T.K : ℝ) + 1) * ℓ) := Real.sqrt_pos.2 hm
  rw [he, div_div_eq_mul_div, div_le_div_iff_of_pos_right hs0]
  exact mul_le_mul_of_nonneg_left hl hδ

/-- The step of the slack argument: `(1 - y)^j ≤ (724/621) ε/μ₀` forces
`j ≥ ((1 - y)/y)(L - 3/2)`, `L = log(15 μ₀/(4ε))`. -/
lemma slack_count {y ε μ₀ : ℝ} (j : ℕ) (hy0 : 0 < y) (hy1 : y ≤ 1) (hε : 0 < ε)
    (hμ₀ : 0 < μ₀) (h : (1 - y) ^ j ≤ 724 / 621 * (ε / μ₀)) :
    (1 - y) / y * (Real.log (15 * μ₀ / (4 * ε)) - 3 / 2) ≤ j := by
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (15 * μ₀ / (4 * ε)) := ⟨_, rfl⟩
  rw [← hL]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases le_or_gt (L - 3 / 2) 0 with hL0 | hL0
  · have : 0 ≤ (1 - y) / y := div_nonneg (by linarith) hy0.le
    nlinarith
  rcases eq_or_lt_of_le hy1 with hy | hy
  · rw [hy]; simp
  -- `exp (3/2) > 4.4`
  have he1 := Real.exp_one_gt_d9
  have hhalf : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hh0 := Real.exp_pos (1 / 2)
  have hh : 1.6487 < Real.exp (1 / 2) := by nlinarith
  have h32 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hexp : 4.4 < Real.exp (3 / 2) := by rw [h32]; nlinarith
  -- `(1 - y)^j ≤ exp (3/2 - L)`
  have hpos : 0 < 15 * μ₀ / (4 * ε) := by positivity
  have hexpL : Real.exp (3 / 2 - L) = Real.exp (3 / 2) * (4 * ε / (15 * μ₀)) := by
    rw [Real.exp_sub, hL, Real.exp_log hpos]
    field_simp
  have hw0 : 0 < 1 - y := by linarith
  have h' : (1 - y) ^ j ≤ Real.exp (3 / 2 - L) := by
    rw [hexpL]
    refine h.trans ?_
    have : 0 < ε / μ₀ := by positivity
    have e : 4 * ε / (15 * μ₀) = 4 / 15 * (ε / μ₀) := by field_simp
    rw [e]
    nlinarith
  have hlog := Real.log_le_log (pow_pos hw0 j) h'
  rw [Real.log_pow, Real.log_exp] at hlog
  -- `-log (1 - y) ≤ y/(1 - y)`
  have hl1 := Real.log_le_sub_one_of_pos (inv_pos.2 hw0)
  rw [Real.log_inv] at hl1
  have hyw : (1 - y)⁻¹ - 1 = y / (1 - y) := by field_simp; ring
  rw [hyw] at hl1
  have h4 : L - 3 / 2 ≤ j * (y / (1 - y)) := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hy0]
  have h5 := mul_le_mul_of_nonneg_left h4 hw0.le
  have e2 : (1 - y) * (j * (y / (1 - y))) = j * y := by field_simp
  rw [e2] at h5
  linarith

/-- **Theorem 7.6 (c), Algorithm 1.**  A run of Algorithm 1 that returns has made at least
`(1/(4√β))(δ(Λ* - 1)/√μ₀ - 1)` and at least `((1 - 2√β)/(2√β))(L - 3/2)` iterations. -/
theorem alg1_lower (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hKℓ : 8 + 5 * μ₀ ≤ T.K * ℓ) (hε : 0 < ε) (hεδ : ε ≤ ℓ * (μ₀ / (19 + 12 * μ₀)) ^ 2 / 4)
    {x₀ : (sDisc T).Var} (hx₀ : (sProg T).Interior x₀) {β βc : ℝ} (hβc : 0 < βc)
    (hβcβ : βc ≤ β) (hβ4 : β ≤ 1 / 4) {V : ℕ → Submodule ℝ (sDisc T).Var} {J : ℕ}
    (hV : IsHierarchy V J) {m : ℕ} {s₀ : (sProg T).State}
    (hs₀ : (sProg T).Alg2Out V J βc β μ₀ x₀ m s₀) {A : Set ℝ} (hA01 : A ⊆ Ioo 0 1) :
    ∀ j s, (sProg T).Reach β ε A s₀ j s → (sProg T).gap s.x s.l ≤ ε →
      1 / (4 * Real.sqrt β) *
          (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1) ≤ j ∧
        (1 - 2 * Real.sqrt β) / (2 * Real.sqrt β) *
          (Real.log (15 * μ₀ / (4 * ε)) - 3 / 2) ≤ j := by
  intro j s hs hgap
  have hP := standing T
  have hβ : 0 < β := lt_of_lt_of_le hβc hβcβ
  have hℓ0 := hT.ℓ_pos
  have hinv := run_inv (ε := ε) (a := 0) hx₀ hμ₀ hβc hβcβ hβ4 hV hs₀ hA01 one_pos
    (fun α hα => (hA01 hα).1.le)
  obtain ⟨h1, -, hN, h4, h5⟩ := hinv j s hs
  obtain ⟨-, -, hN₀, -, -⟩ := hinv 0 s₀ ConicProgram.Reach.start
  obtain ⟨mi, d, -, -, -, -, hμs⟩ := id hs₀
  rw [hμs] at hN₀
  have hM := μE_pos hμ₀ 0 (T := T)
  have hσ : 0 < Real.sqrt (μE T μ₀ 0) := Real.sqrt_pos.2 hM
  have hb : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hδ0 : 0 ≤ μ₀ / (19 + 12 * μ₀) := by positivity
  constructor
  · -- the speed limit
    have hmove := forced_move hT hℓ hμ₀ hKℓ hεδ hx₀ hβc hβcβ hβ4 hV hs₀ h1 hN hgap
    simp only [sub_zero, Real.sqrt_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at h4
    have hup := (abs_le.1 h4).2
    have hl := lamS_le hT hℓ hμ₀ hδ0 (μ₀ := μ₀)
    calc 1 / (4 * Real.sqrt β) * (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1)
        ≤ 1 / (4 * Real.sqrt β) * (μ₀ / (19 + 12 * μ₀) / Real.sqrt (μE T μ₀ 0) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (μ₀ / (19 + 12 * μ₀) / 2 - Real.sqrt (μE T μ₀ 0) / 2) /
            (2 * Real.sqrt β * Real.sqrt (μE T μ₀ 0)) := by
          field_simp
          ring
      _ ≤ j := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
  · -- the slack
    have hk := h5 (node0 T 0)
    obtain ⟨hρ₀, -⟩ := prox_rho hN₀.1.1 hN₀.1.2.2 hμ₀ hβ4 (node0 T 0) (hN₀.2 (node0 T 0))
    obtain ⟨-, hρ⟩ := prox_rho hN.1.1 hN.1.2.2 h1 hβ4 (node0 T 0) (hN.2 (node0 T 0))
    rw [elemOf_node0] at hρ₀ hρ
    obtain ⟨hgl, -, -, -⟩ := ConicProgram.duality_gap (sProg T) hP hβ (by linarith) h1 hN
    rw [sProg_ϑbar] at hgl
    have hμε : s.μ ≤ 4 / 9 * ε := by nlinarith
    have hy : 2 * Real.sqrt β ≤ 1 := by
      have : Real.sqrt β ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
      linarith
    have hpow0 : 0 ≤ (1 - 2 * Real.sqrt β) ^ j := pow_nonneg (by linarith) j
    have hc : (1 - 2 * Real.sqrt β) ^ j ≤ 724 / 621 * (ε / μ₀) := by
      have hlen := T.len_pos 0
      have hm : 0 < ((T.K : ℝ) + 1) * T.len 0 := by positivity
      have e1 : μE T μ₀ 0 = μ₀ / (((T.K : ℝ) + 1) * T.len 0) := rfl
      have e2 : μE T s.μ 0 = s.μ / (((T.K : ℝ) + 1) * T.len 0) := rfl
      rw [e1] at hρ₀
      rw [e2] at hρ
      have h6 : (1 - 2 * Real.sqrt β) ^ j * (69 / 100 * (μ₀ / (((T.K : ℝ) + 1) * T.len 0))) ≤
          181 / 100 * (s.μ / (((T.K : ℝ) + 1) * T.len 0)) :=
        (mul_le_mul_of_nonneg_left hρ₀ hpow0).trans (hk.trans hρ)
      rw [div_eq_mul_inv μ₀, div_eq_mul_inv s.μ] at h6
      have hinv0 : 0 < (((T.K : ℝ) + 1) * T.len 0)⁻¹ := inv_pos.2 hm
      have h7 : (1 - 2 * Real.sqrt β) ^ j * (69 / 100 * μ₀) ≤ 181 / 100 * s.μ := by
        have := mul_le_mul_of_nonneg_right h6 hm.le
        have e : ∀ t : ℝ, t * (((T.K : ℝ) + 1) * T.len 0)⁻¹ * (((T.K : ℝ) + 1) * T.len 0) = t :=
          fun t => by field_simp
        nlinarith [e μ₀, e s.μ]
      rw [mul_div_assoc', le_div_iff₀ hμ₀]
      nlinarith
    exact slack_count j (by positivity) hy hε hμ₀ hc

/-! ### The lower bound for Algorithm 3 -/

/-- Every state of Algorithm 3 is reached by its current call of Algorithm 1 from an output of
Algorithm 2 at `μ₀` with the current radius `β ≤ β₀`, after at most as many iterations as
Algorithm 3 has made in all. -/
lemma alg3_last {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {P : ConicProgram X} (hP : P.Standing) {x₀ : X} (hx₀ : P.Interior x₀) {μ₀ β₀ βc ε : ℝ}
    (hμ₀ : 0 < μ₀) (hβ₀ : 0 < β₀) (hβ₀4 : β₀ ≤ 1 / 4) (hβc : 0 < βc) {V : ℕ → Submodule ℝ X}
    {J : ℕ} (hV : IsHierarchy V J) {A : Set ℝ} :
    ∀ c i r t, P.Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t →
      0 < t.β ∧ t.β ≤ β₀ ∧
      (∃ (x' : X) (V' : ℕ → Submodule ℝ X) (J' : ℕ) (βc' : ℝ) (m' : ℕ), P.Interior x' ∧
        IsHierarchy V' J' ∧ 0 < βc' ∧ βc' ≤ t.β ∧ P.Alg2Out V' J' βc' t.β μ₀ x' m' t.start) ∧
      ∃ j ≤ i, P.Reach t.β ε (P.truncA A t.β) t.start j t.cur := by
  obtain ⟨xc, hxc⟩ := ((ConicProgram.central_path P hP).1 μ₀ hμ₀).exists
  intro c i r t ht
  induction ht with
  | @start m s hs =>
    exact ⟨hβ₀, le_rfl, ⟨x₀, V, J, min βc β₀, m, hx₀, hV, lt_min hβc hβ₀, min_le_right _ _, hs⟩,
      0, Nat.zero_le _, ConicProgram.Reach.start⟩
  | @iter c i r t s' _ hgap hstep ih =>
    obtain ⟨h1, h2, h3, j, hji, hj⟩ := ih
    exact ⟨h1, h2, h3, j + 1, by omega, ConicProgram.Reach.step hj hgap hstep⟩
  | @refine c i r m t s _ _ hout ih =>
    obtain ⟨h1, h2, ⟨x', V', J', βc', m', hx', hV', hβc', hβc'β, hout'⟩, -⟩ := ih
    have hβ4 : t.β ≤ 1 / 4 := h2.trans hβ₀4
    obtain ⟨mi', d', -, -, -, -, hμstart⟩ := id hout'
    obtain ⟨hsf, -, -, -⟩ :=
      (ConicProgram.initial_phase_output P hP hV' hβc' hβc'β hβ4 hμ₀ hx' hxc).2.2 _ _ hout'
    rw [hμstart] at hout
    exact ⟨by positivity, by linarith, ⟨t.start.x, fun _ => ⊤, 1, t.β / 4, m, hsf.1,
      ConicProgram.isHierarchy_top, by positivity, le_rfl, hout⟩, 0, Nat.zero_le _,
      ConicProgram.Reach.start⟩

/-- The reductions `A_β` of Algorithm 3 on the family: in `(0, 1)`, and at least `β/√3`. -/
lemma truncA_sharp {A : Set ℝ} (hA01 : A ⊆ Ioo 0 1) {β : ℝ} (hβ : 0 < β) (hβ4 : β ≤ 1 / 4) :
    (sProg T).truncA A β ⊆ Ioo 0 1 ∧ ∀ α ∈ (sProg T).truncA A β, β / Real.sqrt 3 ≤ α := by
  have h3 : 1 ≤ Real.sqrt 3 := by rw [Real.one_le_sqrt]; norm_num
  have ha0 : 0 < β / Real.sqrt 3 := div_pos hβ (by linarith)
  have ha1 : β / Real.sqrt 3 < 1 := by rw [div_lt_one (by linarith)]; linarith
  unfold ConicProgram.truncA
  rw [sProg_ϑmax]
  refine ⟨?_, ?_⟩
  · rintro α (⟨hαA, -⟩ | hα)
    · exact hA01 hαA
    · rw [mem_singleton_iff.1 hα]; exact ⟨ha0, ha1⟩
  · rintro α (⟨-, hα⟩ | hα)
    · exact hα.le
    · rw [mem_singleton_iff.1 hα]

/-- `∑_{i<j} q^i ≤ min(j, 1/(1 - q))` for `q = (1 - a)^{1/2}`, and `1 - q ≥ a/2`. -/
lemma geom_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℕ) :
    ∑ i ∈ Finset.range j, Real.sqrt (1 - a) ^ i ≤ j ∧
      a * ∑ i ∈ Finset.range j, Real.sqrt (1 - a) ^ i ≤ 2 := by
  have hq0 : 0 ≤ Real.sqrt (1 - a) := Real.sqrt_nonneg _
  have hq1 : Real.sqrt (1 - a) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hqa : Real.sqrt (1 - a) ≤ 1 - a / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hS0 : 0 ≤ ∑ i ∈ Finset.range j, Real.sqrt (1 - a) ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg hq0 i
  refine ⟨?_, ?_⟩
  · calc ∑ i ∈ Finset.range j, Real.sqrt (1 - a) ^ i ≤ ∑ _i ∈ Finset.range j, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ hq0 hq1
      _ = j := by simp
  · have hg := geom_sum_mul_neg (Real.sqrt (1 - a)) j
    have hqj : 0 ≤ Real.sqrt (1 - a) ^ j := pow_nonneg hq0 j
    nlinarith

/-- **Theorem 7.6 (c), Algorithm 3.**  Started with any radius `β₀ ≤ 1/4`, Algorithm 3 makes at
least `(1/56)(δ(Λ* - 1)/√μ₀ - 1)₊²` iterations of Algorithm 1 before it returns. -/
theorem alg3_lower (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hKℓ : 8 + 5 * μ₀ ≤ T.K * ℓ) (hεδ : ε ≤ ℓ * (μ₀ / (19 + 12 * μ₀)) ^ 2 / 4)
    {x₀ : (sDisc T).Var} (hx₀ : (sProg T).Interior x₀) {β₀ βc : ℝ} (hβ₀ : 0 < β₀)
    (hβ₀4 : β₀ ≤ 1 / 4) (hβc : 0 < βc) {V : ℕ → Submodule ℝ (sDisc T).Var} {J : ℕ}
    (hV : IsHierarchy V J) {A : Set ℝ} (hA01 : A ⊆ Ioo 0 1) :
    ∀ c i r t, (sProg T).Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t →
      (sProg T).gap t.cur.x t.cur.l ≤ ε →
      1 / 56 * max (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1) 0 ^ 2 ≤ i := by
  intro c i r t ht hgap
  have hP := standing T
  obtain ⟨hβ, hβle, ⟨x', V', J', βc', m', hx', hV', hβc', hβc'β, hout'⟩, j, hji, hj⟩ :=
    alg3_last hP hx₀ hμ₀ hβ₀ hβ₀4 hβc hV c i r t ht
  have hβ4 : t.β ≤ 1 / 4 := hβle.trans hβ₀4
  obtain ⟨hA', hAa⟩ := truncA_sharp hA01 hβ hβ4 (T := T)
  have h3 : 1 ≤ Real.sqrt 3 := by rw [Real.one_le_sqrt]; norm_num
  have h3' : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ha0 : 0 ≤ t.β / Real.sqrt 3 := div_nonneg hβ.le (by linarith)
  have ha1 : t.β / Real.sqrt 3 < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hinv := run_inv (ε := ε) hx' hμ₀ hβc' hβc'β hβ4 hV' hout' hA' ha1 hAa
  obtain ⟨h1, -, hN, h4, -⟩ := hinv j t.cur hj
  have hmove := forced_move hT hℓ hμ₀ hKℓ hεδ hx' hβc' hβc'β hβ4 hV' hout' h1 hN hgap
  obtain ⟨hSj, hSa⟩ := geom_bounds ha0 ha1.le j
  have hup := (abs_le.1 h4).2
  have hM := μE_pos hμ₀ 0 (T := T)
  have hσ : 0 < Real.sqrt (μE T μ₀ 0) := Real.sqrt_pos.2 hM
  have hb : 0 < Real.sqrt t.β := Real.sqrt_pos.2 hβ
  have hbb : Real.sqrt t.β * Real.sqrt t.β = t.β := Real.mul_self_sqrt hβ.le
  have hδ0 : 0 ≤ μ₀ / (19 + 12 * μ₀) := by positivity
  have hl := lamS_le hT hℓ hμ₀ hδ0 (μ₀ := μ₀)
  have hji' : (j : ℝ) ≤ i := by exact_mod_cast hji
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = μ₀ / (19 + 12 * μ₀) := ⟨_, rfl⟩
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = Real.sqrt (μE T μ₀ 0) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range j, Real.sqrt (1 - t.β / Real.sqrt 3) ^ i :=
    ⟨_, rfl⟩
  rw [← hδ] at hmove hl hδ0 ⊢
  rw [← hσd] at hmove hl hup hσ
  rw [← hS] at hup hSj hSa
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = δ * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1 := ⟨_, rfl⟩
  rw [← hZ]
  have hZw : Z ≤ δ / σ - 1 := by rw [hZ]; linarith
  rcases le_or_gt δ σ with hT0 | hT0
  · -- the gradient need not move: nothing to prove
    have : δ / σ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hσ]; exact hT0
    rw [max_eq_right (by linarith)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Nat.cast_nonneg i
  · obtain ⟨w, hw⟩ : ∃ w, w = δ / σ - 1 := ⟨_, rfl⟩
    rw [← hw] at hZw
    have hw0 : 0 < w := by rw [hw, sub_pos, one_lt_div hσ]; exact hT0
    have hσw : σ * w = δ - σ := by rw [hw]; field_simp
    have hmax : 0 ≤ max Z 0 ∧ max Z 0 ≤ w := ⟨le_max_right _ _, max_le hZw hw0.le⟩
    -- the two bounds on the movement `(δ - σ)/2`
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg fun i _ => pow_nonneg (Real.sqrt_nonneg _) i
    have hA1 : (δ - σ) / 2 ≤ 2 * Real.sqrt t.β * σ * j := by
      have := mul_le_mul_of_nonneg_left hSj (by positivity : 0 ≤ 2 * Real.sqrt t.β * σ)
      linarith
    have hA2 : (δ - σ) / 2 * Real.sqrt t.β ≤ 4 * Real.sqrt 3 * σ := by
      have h5 : (δ - σ) / 2 * Real.sqrt t.β ≤ 2 * Real.sqrt t.β * σ * S * Real.sqrt t.β :=
        mul_le_mul_of_nonneg_right (by linarith) hb.le
      have h6 : t.β * S ≤ 2 * Real.sqrt 3 := by
        have e : t.β / Real.sqrt 3 * S * Real.sqrt 3 = t.β * S := by field_simp
        have := mul_le_mul_of_nonneg_right hSa (by linarith : 0 ≤ Real.sqrt 3)
        linarith
      have e2 : 2 * Real.sqrt t.β * σ * S * Real.sqrt t.β = 2 * σ * (t.β * S) := by
        have : 2 * Real.sqrt t.β * σ * S * Real.sqrt t.β =
            2 * σ * S * (Real.sqrt t.β * Real.sqrt t.β) := by ring
        rw [this, hbb]; ring
      rw [e2] at h5
      nlinarith
    -- multiply them: `((δ - σ)/2)² ≤ 8√3 σ² j`
    have hsq : ((δ - σ) / 2) ^ 2 ≤ 8 * Real.sqrt 3 * σ ^ 2 * j := by
      have hT0' : 0 ≤ (δ - σ) / 2 := by linarith
      have h7 : ((δ - σ) / 2) ^ 2 ≤ (δ - σ) / 2 * (2 * Real.sqrt t.β * σ * j) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hA1 hT0'
      have e3 : (δ - σ) / 2 * (2 * Real.sqrt t.β * σ * j) =
          2 * σ * j * ((δ - σ) / 2 * Real.sqrt t.β) := by ring
      rw [e3] at h7
      have h8 := mul_le_mul_of_nonneg_left hA2 (by positivity : 0 ≤ 2 * σ * j)
      exact h7.trans (h8.trans_eq (by ring))
    have hw2 : w ^ 2 ≤ 56 * j := by
      rw [← hσw] at hsq
      have e4 : (σ * w / 2) ^ 2 = σ ^ 2 * (w ^ 2 / 4) := by ring
      rw [e4] at hsq
      have h9 : w ^ 2 / 4 ≤ 8 * Real.sqrt 3 * j := by
        have e5 : 8 * Real.sqrt 3 * σ ^ 2 * j = σ ^ 2 * (8 * Real.sqrt 3 * j) := by ring
        rw [e5] at hsq
        exact le_of_mul_le_mul_left hsq (by positivity)
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h10 : 8 * Real.sqrt 3 * (j : ℝ) ≤ 14 * j := by
        have := mul_le_mul_of_nonneg_right h3' hj0
        linarith
      linarith
    have hm2 : max Z 0 ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hmax.1 hmax.2 2
    linarith

/-! ### The radius of (b) -/

/-- At the radius `β = 1/(150 Λ̄²)`, `Λ̄ = 1 + (15/8) Λ*`: `1/(4√β) ≥ 5 Λ*` and
`(1 - 2√β)/(2√β) ≥ 10 Λ*`. -/
lemma radius_b_facts {Λ : ℝ} (hΛ : 5 / 2 ≤ Λ) :
    5 * Λ ≤ 1 / (4 * Real.sqrt (1 / (150 * (1 + 15 / 8 * Λ) ^ 2))) ∧
      10 * Λ ≤ (1 - 2 * Real.sqrt (1 / (150 * (1 + 15 / 8 * Λ) ^ 2))) /
        (2 * Real.sqrt (1 / (150 * (1 + 15 / 8 * Λ) ^ 2))) := by
  have hΛb : 0 < 1 + 15 / 8 * Λ := by linarith
  have h150 : (12.2 : ℝ) ≤ Real.sqrt 150 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs : Real.sqrt (1 / (150 * (1 + 15 / 8 * Λ) ^ 2)) = 1 / (Real.sqrt 150 * (1 + 15 / 8 * Λ)) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hΛb.le]
  rw [hs]
  have hp : 0 < Real.sqrt 150 * (1 + 15 / 8 * Λ) := by positivity
  have hp' : 12.2 * (1 + 15 / 8 * Λ) ≤ Real.sqrt 150 * (1 + 15 / 8 * Λ) :=
    mul_le_mul_of_nonneg_right h150 hΛb.le
  constructor
  · rw [show 1 / (4 * (1 / (Real.sqrt 150 * (1 + 15 / 8 * Λ)))) =
      Real.sqrt 150 * (1 + 15 / 8 * Λ) / 4 by field_simp]
    linarith
  · rw [show (1 - 2 * (1 / (Real.sqrt 150 * (1 + 15 / 8 * Λ)))) /
        (2 * (1 / (Real.sqrt 150 * (1 + 15 / 8 * Λ)))) =
      Real.sqrt 150 * (1 + 15 / 8 * Λ) / 2 - 1 by field_simp]
    linarith

/-- **Theorem 7.6 (c) at the radius of (b).** -/
theorem alg1_lower_b (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hKℓ : 8 + 5 * μ₀ ≤ T.K * ℓ) (hε : 0 < ε) (hεδ : ε ≤ ℓ * (μ₀ / (19 + 12 * μ₀)) ^ 2 / 4)
    {x₀ : (sDisc T).Var} (hx₀ : (sProg T).Interior x₀) {β βc : ℝ}
    (hβ : β = 1 / (150 * (1 + 15 / 8 * lamS T ℓ) ^ 2)) (hβc : 0 < βc) (hβcβ : βc ≤ β)
    {V : ℕ → Submodule ℝ (sDisc T).Var} {J : ℕ} (hV : IsHierarchy V J) {m : ℕ}
    {s₀ : (sProg T).State} (hs₀ : (sProg T).Alg2Out V J βc β μ₀ x₀ m s₀) {A : Set ℝ}
    (hA01 : A ⊆ Ioo 0 1) :
    ∀ j s, (sProg T).Reach β ε A s₀ j s → (sProg T).gap s.x s.l ≤ ε →
      5 * lamS T ℓ * (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1) ≤ j ∧
        10 * lamS T ℓ * (Real.log (15 * μ₀ / (4 * ε)) - 3 / 2) ≤ j := by
  intro j s hs hgap
  have hΛ : 5 / 2 ≤ lamS T ℓ := (Φ_sqrt_len_facts hT hℓ (by linarith)).2.2
  have hβ4 : β ≤ 1 / 4 := by
    rw [hβ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨h1, h2⟩ := alg1_lower hT hℓ hμ₀ hKℓ hε hεδ hx₀ hβc hβcβ hβ4 hV hs₀ hA01 j s hs hgap
  obtain ⟨c1, c2⟩ := radius_b_facts hΛ
  rw [← hβ] at c1 c2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · rcases le_or_gt 0 (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1) with hZ | hZ
    · exact (mul_le_mul_of_nonneg_right c1 hZ).trans h1
    · have : 5 * lamS T ℓ * (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hZ.le
      linarith
  · rcases le_or_gt 0 (Real.log (15 * μ₀ / (4 * ε)) - 3 / 2) with hZ | hZ
    · exact (mul_le_mul_of_nonneg_right c2 hZ).trans h2
    · have : 10 * lamS T ℓ * (Real.log (15 * μ₀ / (4 * ε)) - 3 / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hZ.le
      linarith

/-! ### Theorem 7.6 (b) -/

/-- `150 √3 Λ̄² ≤ 2150 Λ*²` and `800 √3 Λ̄² ≤ 11 500 Λ*²` for `Λ̄ = 1 + (15/8) Λ*`, `Λ* ≥ 5/2`. -/
lemma count_consts {Λ : ℝ} (hΛ : 5 / 2 ≤ Λ) :
    Real.sqrt 3 * (150 * (1 + 15 / 8 * Λ) ^ 2) ≤ 2150 * Λ ^ 2 ∧
      800 * Real.sqrt 3 * (1 + 15 / 8 * Λ) ^ 2 ≤ 11500 * Λ ^ 2 := by
  have h3 : Real.sqrt 3 ≤ 1.7321 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hb : (1 + 15 / 8 * Λ) ^ 2 ≤ (23 / 8) ^ 2 * Λ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hc : Real.sqrt 3 * (1 + 15 / 8 * Λ) ^ 2 ≤ 1.7321 * ((23 / 8) ^ 2 * Λ ^ 2) :=
    mul_le_mul h3 hb (sq_nonneg _) (by norm_num)
  constructor <;> nlinarith [sq_nonneg Λ]

/-- The bound (23) on the family, with `Λ̄ = 1 + (15/8) Λ*`. -/
lemma hpath_sharp (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) (hKℓ : 8 ≤ T.K * ℓ) (μ₀ : ℝ) :
    ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, (sProg T).IsCentral μ x →
      (sProg T).StabBound ((sProg T).u x) (1 + 15 / 8 * lamS T ℓ) :=
  fun _ hμ _ _ hx => (stab_central hT hℓ hKℓ hμ hx).1

/-- **Theorem 7.6 (b), Algorithm 1.** -/
theorem alg1_upper (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hKℓ : 8 + 5 * μ₀ ≤ T.K * ℓ) (hε : 0 < ε) (hεμ : 4 * ε ≤ 15 * μ₀)
    {x₀ : (sDisc T).Var} (hx₀ : (sProg T).Interior x₀) {β βc : ℝ}
    (hβ : β = 1 / (150 * (1 + 15 / 8 * lamS T ℓ) ^ 2)) (hβc : 0 < βc) (hβcβ : βc ≤ β)
    {V : ℕ → Submodule ℝ (sDisc T).Var} {J : ℕ} (hV : IsHierarchy V J) {m : ℕ}
    {s₀ : (sProg T).State} (hs₀ : (sProg T).Alg2Out V J βc β μ₀ x₀ m s₀) {A : Set ℝ}
    (hA : A.Finite) (hA01 : A ⊆ Ioo 0 1) (hAmin : β / Real.sqrt 3 ∈ A)
    (hAlb : ∀ α ∈ A, β / Real.sqrt 3 ≤ α) :
    (∀ j s, (sProg T).Reach β ε A s₀ j s →
      (ε < (sProg T).gap s.x s.l → ∃ s', (sProg T).Step β A s s') ∧
        (j : ℝ) ≤ 2150 * lamS T ℓ ^ 2 * Real.log (15 * μ₀ / (4 * ε)) + 1) ∧
    ∃ j s, (sProg T).Reach β ε A s₀ j s ∧ (sProg T).gap s.x s.l ≤ ε := by
  have hP := standing T
  have hKℓ8 : 8 ≤ T.K * ℓ := by linarith
  have hΛ : 5 / 2 ≤ lamS T ℓ := (Φ_sqrt_len_facts hT hℓ hKℓ8).2.2
  have hΛb : 1 ≤ 1 + 15 / 8 * lamS T ℓ := by linarith
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ4 : β ≤ 1 / 4 := by
    rw [hβ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hAmin' : β / Real.sqrt (sProg T).ϑmax ∈ A := by rw [sProg_ϑmax]; exact hAmin
  have hAlb' : ∀ α ∈ A, β / Real.sqrt (sProg T).ϑmax ≤ α := by rw [sProg_ϑmax]; exact hAlb
  have hεμ' : 4 * ε ≤ 5 * (sProg T).ϑbar * μ₀ := by rw [sProg_ϑbar]; linarith
  have ha := ConicProgram.per_node_bound_a (sProg T) hP hx₀ hμ₀ hΛb (hpath_sharp hT hℓ hKℓ8 μ₀)
    hβ0 hβ.le hβc hβcβ hε hV hs₀ hA hA01 hAmin'
  have hb := ConicProgram.per_node_bound_b (sProg T) hP hx₀ hμ₀ hβ0 hβ4 hβc hβcβ hε hεμ' hV hs₀
    hA hA01 hAmin' hAlb'
  have hL0 : 0 ≤ Real.log (15 * μ₀ / (4 * ε)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hcount : ∀ j s, (sProg T).Reach β ε A s₀ j s →
      (j : ℝ) ≤ 2150 * lamS T ℓ ^ 2 * Real.log (15 * μ₀ / (4 * ε)) + 1 := by
    intro j s hs
    have h := (hb j s hs).2.2.2.1
    rw [sProg_ϑmax, sProg_ϑbar, show 5 * 3 * μ₀ = 15 * μ₀ by ring] at h
    have e : Real.sqrt 3 / β = Real.sqrt 3 * (150 * (1 + 15 / 8 * lamS T ℓ) ^ 2) := by
      rw [hβ]; field_simp
    rw [e] at h
    have hc := mul_le_mul_of_nonneg_right (count_consts hΛ).1 hL0
    linarith
  refine ⟨fun j s hs => ⟨(ha j s hs).1, hcount j s hs⟩, ?_⟩
  by_contra hno
  push Not at hno
  have hall : ∀ n : ℕ, ∃ s, (sProg T).Reach β ε A s₀ n s := by
    intro n
    induction n with
    | zero => exact ⟨s₀, ConicProgram.Reach.start⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      have hgap := hno n s hs
      obtain ⟨s', hs'⟩ := (ha n s hs).1 hgap
      exact ⟨s', ConicProgram.Reach.step hs hgap hs'⟩
  obtain ⟨s, hs⟩ := hall (⌈2150 * lamS T ℓ ^ 2 * Real.log (15 * μ₀ / (4 * ε)) + 1⌉₊ + 1)
  have h1 := hcount _ s hs
  have h2 := Nat.le_ceil (2150 * lamS T ℓ ^ 2 * Real.log (15 * μ₀ / (4 * ε)) + 1)
  push_cast at h1
  linarith

/-- **Theorem 7.6 (b), Algorithm 3.** -/
theorem alg3_upper (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hKℓ : 8 + 5 * μ₀ ≤ T.K * ℓ) (hε : 0 < ε) (hεμ : 4 * ε ≤ 15 * μ₀)
    {x₀ : (sDisc T).Var} (hx₀ : (sProg T).Interior x₀) {βc : ℝ} (hβc : 0 < βc)
    {V : ℕ → Submodule ℝ (sDisc T).Var} {J : ℕ} (hV : IsHierarchy V J) {A : Set ℝ}
    (hA01 : A ⊆ Ioo 0 1) (hAfin : ∀ η > 0, {α ∈ A | η < α}.Finite) :
    (∀ c i r t, (sProg T).Alg3Reach V J βc (1 / 4) μ₀ ε A x₀ c i r t →
      (i : ℝ) ≤ 11500 * lamS T ℓ ^ 2 * Real.log (15 * μ₀ / (4 * ε)) +
        (max 1 ⌈Real.logb 4 (150 * (1 + 15 / 8 * lamS T ℓ) ^ 2)⌉₊ : ℕ)) ∧
    ∃ c i r t, (sProg T).Alg3Reach V J βc (1 / 4) μ₀ ε A x₀ c i r t ∧
      (sProg T).gap t.cur.x t.cur.l ≤ ε := by
  have hP := standing T
  have hKℓ8 : 8 ≤ T.K * ℓ := by linarith
  have hΛ : 5 / 2 ≤ lamS T ℓ := (Φ_sqrt_len_facts hT hℓ hKℓ8).2.2
  have hΛb : 1 ≤ 1 + 15 / 8 * lamS T ℓ := by linarith
  have hεμ' : 4 * ε ≤ 5 * (sProg T).ϑbar * μ₀ := by rw [sProg_ϑbar]; linarith
  obtain ⟨hcnt, hex⟩ := ConicProgram.per_node_bound_c (sProg T) hP hx₀ hμ₀ hΛb
    (hpath_sharp hT hℓ hKℓ8 μ₀) (by norm_num) le_rfl hβc hε hεμ' hV hA01 hAfin
  have hL0 : 0 ≤ Real.log (15 * μ₀ / (4 * ε)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  refine ⟨fun c i r t ht => ?_, ?_⟩
  · have h := (hcnt c i r t ht).2.1
    rw [sProg_ϑmax, sProg_ϑbar, show 5 * 3 * μ₀ = 15 * μ₀ by ring,
      show 600 * (1 + 15 / 8 * lamS T ℓ) ^ 2 * (1 / 4) = 150 * (1 + 15 / 8 * lamS T ℓ) ^ 2 by
        ring] at h
    have hc := mul_le_mul_of_nonneg_right (count_consts hΛ).2 hL0
    linarith
  · obtain ⟨c, i, r, t, ht, hgap, -, -⟩ := hex
    exact ⟨c, i, r, t, ht, hgap⟩

/-! ### Theorem 7.6 (a): the growth -/

/-- For `ℓ = ½ k^{2γ-1}`, `0 < γ ≤ ½`, `Λ* = 1 - ℓ + (kℓ(1 - ℓ))^{1/2}` lies between `½ k^γ` and
`1 + k^γ`. -/
lemma lamS_gamma {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2) :
    1 / 2 * (k : ℝ) ^ γ ≤
        1 - 1 / 2 * (k : ℝ) ^ (2 * γ - 1) +
          Real.sqrt (k * (1 / 2 * (k : ℝ) ^ (2 * γ - 1)) * (1 - 1 / 2 * (k : ℝ) ^ (2 * γ - 1))) ∧
      1 - 1 / 2 * (k : ℝ) ^ (2 * γ - 1) +
          Real.sqrt (k * (1 / 2 * (k : ℝ) ^ (2 * γ - 1)) * (1 - 1 / 2 * (k : ℝ) ^ (2 * γ - 1))) ≤
        1 + (k : ℝ) ^ γ := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 1 / 2 * (k : ℝ) ^ (2 * γ - 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (k : ℝ) ^ γ := ⟨_, rfl⟩
  rw [← hℓ, ← hg]
  have hg0 : 0 < g := by rw [hg]; exact Real.rpow_pos_of_pos hK0 γ
  have hℓ0 : 0 < ℓ := by rw [hℓ]; have := Real.rpow_pos_of_pos hK0 (2 * γ - 1); positivity
  have hℓ1 : ℓ ≤ 1 / 2 := by
    rw [hℓ]
    have := Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith : 2 * γ - 1 ≤ 0)
    linarith
  have hKℓ : (k : ℝ) * ℓ = 1 / 2 * g ^ 2 := by
    rw [hℓ, hg, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
    have : (k : ℝ) * (k : ℝ) ^ (2 * γ - 1) = (k : ℝ) ^ (γ * ((2 : ℕ) : ℝ)) := by
      rw [show γ * ((2 : ℕ) : ℝ) = 1 + (2 * γ - 1) by push_cast; ring,
        Real.rpow_add hK0, Real.rpow_one]
    rw [← this]
    ring
  have hprod : (k : ℝ) * ℓ * (1 - ℓ) = 1 / 2 * g ^ 2 * (1 - ℓ) := by rw [hKℓ]
  rw [hprod]
  have hlo : 1 / 2 * g ≤ Real.sqrt (1 / 2 * g ^ 2 * (1 - ℓ)) := by
    rw [Real.le_sqrt (by positivity) (by nlinarith)]
    nlinarith
  have hhi : Real.sqrt (1 / 2 * g ^ 2 * (1 - ℓ)) ≤ g := by
    rw [Real.sqrt_le_left hg0.le]
    nlinarith
  constructor <;> linarith

/-! ### Theorem 7.6 (a): the stability constant on the path -/

/-- `(8/15) Λ* ≤ Λ_∞(u(μ)) ≤ 1 + (15/8) Λ*` at every central point. -/
lemma stab_bounds (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) (hKℓ : 8 ≤ T.K * ℓ) {μ : ℝ}
    (hμ : 0 < μ) {x : (sDisc T).Var} (hx : (sProg T).IsCentral μ x) :
    8 / 15 * lamS T ℓ ≤ (sProg T).stab ((sProg T).u x) ∧
      (sProg T).stab ((sProg T).u x) ≤ 1 + 15 / 8 * lamS T ℓ := by
  obtain ⟨hup, hlo⟩ := stab_central hT hℓ hKℓ hμ hx
  have hΛ : 5 / 2 ≤ lamS T ℓ := (Φ_sqrt_len_facts hT hℓ hKℓ).2.2
  unfold ConicProgram.stab ConicProgram.stabW
  have hne : ({L | 0 ≤ L ∧ (sProg T).StabBoundW ((sProg T).H ((sProg T).u x)) L} :
      Set ℝ).Nonempty := ⟨_, by linarith, hup⟩
  have hbdd : BddBelow ({L | 0 ≤ L ∧ (sProg T).StabBoundW ((sProg T).H ((sProg T).u x)) L} :
      Set ℝ) := ⟨0, fun L hL => hL.1⟩
  exact ⟨le_csInf hne fun L hL => hlo L hL.2, csInf_le hbdd ⟨by linarith, hup⟩⟩

end Sharp

end IPM
