module

public import Formal.SharpPath
public import Formal.PerNode

/-!
# The counts of Theorem 7.6 (b) and of the remark after it

On the family of Section 7.3: the upper bounds of the remark after Theorem 7.6, from Theorem 4.10
and the stability bounds of `Formal.SharpPath`, and the lower bounds of Theorem 7.6 (b).  The
lower bounds rest on three facts about a pair `(x, λ)` in `N_∞(β; μ)`: the proximity pins the
slack gap `ρ = s - q²` at every node between `0.69 μ_k` and `1.81 μ_k` (`e:sharpgap`); a step that
is at most `r̄` in the local norm at every node moves the gradient `ζ` of the first element by at
most `2√β √(μ_k)` there and shrinks every `ρ` by at most the factor `1 - r̄ - r̄²/2 ≥ e^{-(10/3)√β}`
(`e:sharpnorm`); and the gradient of the first element starts below `1 - δ + ½ √(μ₀/(mℓ))` and
ends above `1 - δ/2`.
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

/-- The factor of a step on the slack gap: `1 - r̄ - r̄²/2 ≥ e^{-(10/3)√β}` for `β ≤ 1/4`.  With
`y = 2√β ≤ 1`, `r̄ = y/(1 + y)` and the factor is `(2 + 2y - y²)/(2(1 + y)²)`, whose inverse is
`1 + x ≤ e^x` with `x = (2y + 3y²)/(2 + 2y - y²) ≤ 5y/3`. -/
lemma step_factor {β : ℝ} (hβ4 : β ≤ 1 / 4) :
    Real.exp (-(10 / 3 * Real.sqrt β)) ≤ 1 - rbar β - rbar β ^ 2 / 2 := by
  have hs0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg _
  have hs : Real.sqrt β ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * Real.sqrt β := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : y ≤ 1 := by rw [hy]; linarith
  have hq : 1 - rbar β - rbar β ^ 2 / 2 = (2 + 2 * y - y ^ 2) / (2 * (1 + y) ^ 2) := by
    unfold rbar
    rw [← hy]
    field_simp
    ring
  have hc : 10 / 3 * Real.sqrt β = 5 / 3 * y := by rw [hy]; ring
  rw [hc, hq]
  have hpos : 0 < 5 / 3 * y + 1 := by linarith
  have h1 : Real.exp (-(5 / 3 * y)) ≤ 1 / (5 / 3 * y + 1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos (Real.add_one_le_exp _)
  refine h1.trans ?_
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy1), mul_nonneg (mul_nonneg hy0 (sub_nonneg.2 hy1)) hy0]

/-- The factor of a step on the slack gap is positive for `β ≤ 1/4`. -/
lemma step_factor_pos {β : ℝ} (hβ4 : β ≤ 1 / 4) : 0 < 1 - rbar β - rbar β ^ 2 / 2 :=
  (Real.exp_pos _).trans_le (step_factor hβ4)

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
`(1 - r̄ - r̄²/2)^j` times its starting value, since a step changes it by at most
`(r̄ + r̄²/2) ρ`. -/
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
      ∀ k, (1 - rbar β - rbar β ^ 2 / 2) ^ j * rhoN T s₀.x k ≤ rhoN T s.x k := by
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
    · show (1 - rbar β - rbar β ^ 2 / 2) ^ (j + 1) * rhoN T s₀.x k ≤ rhoN T (s.x + d) k
      obtain ⟨ha, hb⟩ := step_bounds hx k d (hloc k)
      have hρ0 := rhoN_pos hx k
      have ha2 : (d.2 k - 2 * grd T s.x (T.elemOf k) * T.slope (T.elemOf k) d.1) ^ 2 ≤
          (rbar β * rhoN T s.x k) ^ 2 := by rw [mul_pow]; exact ha
      have ha' := (abs_le_of_sq_le_sq' ha2 (by positivity)).1
      rw [rhoN_add, pow_succ]
      have h5k := h5 k
      have hstep : (1 - rbar β - rbar β ^ 2 / 2) * rhoN T s.x k ≤ rhoN T s.x k +
          (d.2 k - 2 * grd T s.x (T.elemOf k) * T.slope (T.elemOf k) d.1) -
            T.slope (T.elemOf k) d.1 ^ 2 := by
        nlinarith
      calc (1 - rbar β - rbar β ^ 2 / 2) ^ j * (1 - rbar β - rbar β ^ 2 / 2) * rhoN T s₀.x k
          = (1 - rbar β - rbar β ^ 2 / 2) *
              ((1 - rbar β - rbar β ^ 2 / 2) ^ j * rhoN T s₀.x k) := by ring
        _ ≤ (1 - rbar β - rbar β ^ 2 / 2) * rhoN T s.x k :=
            mul_le_mul_of_nonneg_left h5k (step_factor_pos hβ4).le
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

/-- The step of the slack argument: `e^{-cj} ≤ (724/621) ε/μ₀` with `c > 0` forces
`j ≥ (L - 3/2)/c`, `L = log(15 μ₀/(4ε))`, since `(724/621)(15/4) < 4.4 < e^{3/2}`. -/
lemma slack_count {c ε μ₀ : ℝ} (j : ℕ) (hc : 0 < c) (hε : 0 < ε) (hμ₀ : 0 < μ₀)
    (h : Real.exp (-c) ^ j ≤ 724 / 621 * (ε / μ₀)) :
    (Real.log (15 * μ₀ / (4 * ε)) - 3 / 2) / c ≤ j := by
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (15 * μ₀ / (4 * ε)) := ⟨_, rfl⟩
  rw [← hL]
  -- `exp (3/2) > 4.4`
  have he1 := Real.exp_one_gt_d9
  have hhalf : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hh0 := Real.exp_pos (1 / 2)
  have hh : 1.6487 < Real.exp (1 / 2) := by nlinarith
  have h32 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hexp : 4.4 < Real.exp (3 / 2) := by rw [h32]; nlinarith
  -- `e^{-cj} ≤ exp (3/2 - L)`
  have hpos : 0 < 15 * μ₀ / (4 * ε) := by positivity
  have hexpL : Real.exp (3 / 2 - L) = Real.exp (3 / 2) * (4 * ε / (15 * μ₀)) := by
    rw [Real.exp_sub, hL, Real.exp_log hpos]
    field_simp
  have hj : Real.exp (-c) ^ j = Real.exp (-c * j) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h' : Real.exp (-c * j) ≤ Real.exp (3 / 2 - L) := by
    rw [← hj, hexpL]
    refine h.trans ?_
    have : 0 < ε / μ₀ := by positivity
    have e : 4 * ε / (15 * μ₀) = 4 / 15 * (ε / μ₀) := by field_simp
    rw [e]
    nlinarith
  have hlog := Real.exp_le_exp.1 h'
  rw [div_le_iff₀ hc]
  linarith [mul_comm c (j : ℝ)]

/-- **Theorem 7.6 (b), the count for every radius.**  A run of Algorithm 1 that returns has made at
least `(1/(4√β)) max(δ(Λ* - 1)/√μ₀ - 1, L - 3/2)` iterations: at least
`(1/(4√β))(δ(Λ* - 1)/√μ₀ - 1)` by the speed limit, and at least `(L - 3/2)/((10/3)√β)` by the
slack. -/
theorem alg1_lower (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hKℓ : 8 + 5 * μ₀ ≤ T.K * ℓ) (hε : 0 < ε) (hεδ : ε ≤ ℓ * (μ₀ / (19 + 12 * μ₀)) ^ 2 / 4)
    {x₀ : (sDisc T).Var} (hx₀ : (sProg T).Interior x₀) {β βc : ℝ} (hβc : 0 < βc)
    (hβcβ : βc ≤ β) (hβ4 : β ≤ 1 / 4) {V : ℕ → Submodule ℝ (sDisc T).Var} {J : ℕ}
    (hV : IsHierarchy V J) {m : ℕ} {s₀ : (sProg T).State}
    (hs₀ : (sProg T).Alg2Out V J βc β μ₀ x₀ m s₀) {A : Set ℝ} (hA01 : A ⊆ Ioo 0 1) :
    ∀ j s, (sProg T).Reach β ε A s₀ j s → (sProg T).gap s.x s.l ≤ ε →
      1 / (4 * Real.sqrt β) *
          max (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1)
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
  -- the speed limit
  have hspeed : 1 / (4 * Real.sqrt β) *
      (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1) ≤ j := by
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
  -- the slack
  have hslack : (Real.log (15 * μ₀ / (4 * ε)) - 3 / 2) / (10 / 3 * Real.sqrt β) ≤ j := by
    have hk := h5 (node0 T 0)
    obtain ⟨hρ₀, -⟩ := prox_rho hN₀.1.1 hN₀.1.2.2 hμ₀ hβ4 (node0 T 0) (hN₀.2 (node0 T 0))
    obtain ⟨-, hρ⟩ := prox_rho hN.1.1 hN.1.2.2 h1 hβ4 (node0 T 0) (hN.2 (node0 T 0))
    rw [elemOf_node0] at hρ₀ hρ
    obtain ⟨hgl, -, -, -⟩ := ConicProgram.duality_gap (sProg T) hP hβ (by linarith) h1 hN
    rw [sProg_ϑbar] at hgl
    have hμε : s.μ ≤ 4 / 9 * ε := by nlinarith
    have hpow0 : 0 ≤ (1 - rbar β - rbar β ^ 2 / 2) ^ j := pow_nonneg (step_factor_pos hβ4).le j
    have hc : (1 - rbar β - rbar β ^ 2 / 2) ^ j ≤ 724 / 621 * (ε / μ₀) := by
      have hlen := T.len_pos 0
      have hm : 0 < ((T.K : ℝ) + 1) * T.len 0 := by positivity
      have e1 : μE T μ₀ 0 = μ₀ / (((T.K : ℝ) + 1) * T.len 0) := rfl
      have e2 : μE T s.μ 0 = s.μ / (((T.K : ℝ) + 1) * T.len 0) := rfl
      rw [e1] at hρ₀
      rw [e2] at hρ
      have h6 : (1 - rbar β - rbar β ^ 2 / 2) ^ j *
            (69 / 100 * (μ₀ / (((T.K : ℝ) + 1) * T.len 0))) ≤
          181 / 100 * (s.μ / (((T.K : ℝ) + 1) * T.len 0)) :=
        (mul_le_mul_of_nonneg_left hρ₀ hpow0).trans (hk.trans hρ)
      rw [div_eq_mul_inv μ₀, div_eq_mul_inv s.μ] at h6
      have hinv0 : 0 < (((T.K : ℝ) + 1) * T.len 0)⁻¹ := inv_pos.2 hm
      have h7 : (1 - rbar β - rbar β ^ 2 / 2) ^ j * (69 / 100 * μ₀) ≤ 181 / 100 * s.μ := by
        have := mul_le_mul_of_nonneg_right h6 hm.le
        have e : ∀ t : ℝ, t * (((T.K : ℝ) + 1) * T.len 0)⁻¹ * (((T.K : ℝ) + 1) * T.len 0) = t :=
          fun t => by field_simp
        nlinarith [e μ₀, e s.μ]
      rw [mul_div_assoc', le_div_iff₀ hμ₀]
      nlinarith
    exact slack_count j (by positivity) hε hμ₀
      ((pow_le_pow_left₀ (Real.exp_pos _).le (step_factor hβ4) j).trans hc)
  -- together
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le hspeed ?_
  obtain ⟨L', hL'⟩ : ∃ L', L' = Real.log (15 * μ₀ / (4 * ε)) - 3 / 2 := ⟨_, rfl⟩
  rw [← hL'] at hslack ⊢
  rcases le_or_gt 0 L' with hL0 | hL0
  · refine le_trans ?_ hslack
    have e : 1 / (4 * Real.sqrt β) * L' = L' / (4 * Real.sqrt β) := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hL0 hb.le]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hL0.le).trans (Nat.cast_nonneg j)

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

/-- **Theorem 7.6 (b), Algorithm 3.**  For `Z = δ(Λ* - 1)/√μ₀ - 1 ≥ 0`, Algorithm 3 started with any
radius `β₀ ≤ 1/4` makes at least `(Z/56) max(Z, L - 3/2)` iterations of Algorithm 1 in all before it
returns.  Its last call, with the radius `β`, has made at least `(1/(4√β)) max(Z, L - 3/2)` of them
(`alg1_lower`), and it returns only if `√β (δ - σ)/2 ≤ 4√3 σ`, `σ = μ_ℓ(μ₀)^{1/2}`: the gradient of
the first element has to move by `(δ - σ)/2`, and a call whose reductions are at least `β/√3` moves
it by at most `4√3 σ/√β`.  This gives `1/(4√β) ≥ Z/56`. -/
theorem alg3_lower (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hKℓ : 8 + 5 * μ₀ ≤ T.K * ℓ) (hε : 0 < ε) (hεδ : ε ≤ ℓ * (μ₀ / (19 + 12 * μ₀)) ^ 2 / 4)
    (hZ : 0 ≤ μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1)
    {x₀ : (sDisc T).Var} (hx₀ : (sProg T).Interior x₀) {β₀ βc : ℝ} (hβ₀ : 0 < β₀)
    (hβ₀4 : β₀ ≤ 1 / 4) (hβc : 0 < βc) {V : ℕ → Submodule ℝ (sDisc T).Var} {J : ℕ}
    (hV : IsHierarchy V J) {A : Set ℝ} (hA01 : A ⊆ Ioo 0 1) :
    ∀ c i r t, (sProg T).Alg3Reach V J βc β₀ μ₀ ε A x₀ c i r t →
      (sProg T).gap t.cur.x t.cur.l ≤ ε →
      (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1) / 56 *
          max (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1)
            (Real.log (15 * μ₀ / (4 * ε)) - 3 / 2) ≤ i := by
  intro c i r t ht hgap
  have hP := standing T
  obtain ⟨hβ, hβle, ⟨x', V', J', βc', m', hx', hV', hβc', hβc'β, hout'⟩, j, hji, hj⟩ :=
    alg3_last hP hx₀ hμ₀ hβ₀ hβ₀4 hβc hV c i r t ht
  have hβ4 : t.β ≤ 1 / 4 := hβle.trans hβ₀4
  obtain ⟨hA', hAa⟩ := truncA_sharp hA01 hβ hβ4 (T := T)
  -- the count of the last call, for its radius
  have hcount := alg1_lower hT hℓ hμ₀ hKℓ hε hεδ hx' hβc' hβc'β hβ4 hV' hout' hA' j t.cur hj hgap
  have hji' : (j : ℝ) ≤ i := by exact_mod_cast hji
  -- the movement of the gradient of the first element over the last call
  have h3 : 1 ≤ Real.sqrt 3 := by rw [Real.one_le_sqrt]; norm_num
  have h3' : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ha0 : 0 ≤ t.β / Real.sqrt 3 := div_nonneg hβ.le (by linarith)
  have ha1 : t.β / Real.sqrt 3 < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hinv := run_inv (ε := ε) hx' hμ₀ hβc' hβc'β hβ4 hV' hout' hA' ha1 hAa
  obtain ⟨h1, -, hN, h4, -⟩ := hinv j t.cur hj
  have hmove := forced_move hT hℓ hμ₀ hKℓ hεδ hx' hβc' hβc'β hβ4 hV' hout' h1 hN hgap
  obtain ⟨-, hSa⟩ := geom_bounds ha0 ha1.le j
  have hup := (abs_le.1 h4).2
  have hM := μE_pos hμ₀ 0 (T := T)
  have hσ : 0 < Real.sqrt (μE T μ₀ 0) := Real.sqrt_pos.2 hM
  have hb : 0 < Real.sqrt t.β := Real.sqrt_pos.2 hβ
  have hbb : Real.sqrt t.β * Real.sqrt t.β = t.β := Real.mul_self_sqrt hβ.le
  have hδ0 : 0 ≤ μ₀ / (19 + 12 * μ₀) := by positivity
  have hl := lamS_le hT hℓ hμ₀ hδ0 (μ₀ := μ₀)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = μ₀ / (19 + 12 * μ₀) := ⟨_, rfl⟩
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = Real.sqrt (μE T μ₀ 0) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range j, Real.sqrt (1 - t.β / Real.sqrt 3) ^ i :=
    ⟨_, rfl⟩
  rw [← hδ] at hmove hl hδ0 hZ hcount ⊢
  rw [← hσd] at hmove hl hup hσ
  rw [← hS] at hup hSa
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = δ * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1 := ⟨_, rfl⟩
  rw [← hZd] at hZ hcount ⊢
  obtain ⟨M, hMd⟩ : ∃ M, M = max Z (Real.log (15 * μ₀ / (4 * ε)) - 3 / 2) := ⟨_, rfl⟩
  rw [← hMd] at hcount ⊢
  have hM0 : 0 ≤ M := by rw [hMd]; exact le_max_of_le_left hZ
  have hZw : Z ≤ δ / σ - 1 := by rw [hZd]; linarith only [hl]
  rcases le_or_gt δ σ with hT0 | hT0
  · -- then `Z = 0`, and there is nothing to prove
    have : δ / σ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hσ]; exact hT0
    have hZ0 : Z = 0 := le_antisymm (by linarith only [hZw, this]) hZ
    rw [hZ0, zero_div, zero_mul]
    exact Nat.cast_nonneg i
  · obtain ⟨w, hw⟩ : ∃ w, w = δ / σ - 1 := ⟨_, rfl⟩
    rw [← hw] at hZw
    have hσw : σ * w = δ - σ := by rw [hw]; field_simp
    -- the call returns only if `√β (δ - σ)/2 ≤ 4√3 σ`
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg fun i _ => pow_nonneg (Real.sqrt_nonneg _) i
    have hA2 : (δ - σ) / 2 * Real.sqrt t.β ≤ 4 * Real.sqrt 3 * σ := by
      have h5 : (δ - σ) / 2 * Real.sqrt t.β ≤ 2 * Real.sqrt t.β * σ * S * Real.sqrt t.β :=
        mul_le_mul_of_nonneg_right (by linarith only [hmove, hup]) hb.le
      have h6 : t.β * S ≤ 2 * Real.sqrt 3 := by
        have e : t.β / Real.sqrt 3 * S * Real.sqrt 3 = t.β * S := by field_simp
        have := mul_le_mul_of_nonneg_right hSa (Real.sqrt_nonneg 3)
        linarith only [e, this]
      have e2 : 2 * Real.sqrt t.β * σ * S * Real.sqrt t.β = 2 * σ * (t.β * S) := by
        have : 2 * Real.sqrt t.β * σ * S * Real.sqrt t.β =
            2 * σ * S * (Real.sqrt t.β * Real.sqrt t.β) := by ring
        rw [this, hbb]; ring
      rw [e2] at h5
      calc (δ - σ) / 2 * Real.sqrt t.β ≤ 2 * σ * (t.β * S) := h5
        _ ≤ 2 * σ * (2 * Real.sqrt 3) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = 4 * Real.sqrt 3 * σ := by ring
    -- hence `1/(4√β) ≥ Z/56`
    have hwb : w * Real.sqrt t.β ≤ 8 * Real.sqrt 3 := by
      rw [← hσw] at hA2
      have e1 : σ * w / 2 * Real.sqrt t.β = σ * (w * Real.sqrt t.β) / 2 := by ring
      have e2 : 4 * Real.sqrt 3 * σ = σ * (8 * Real.sqrt 3) / 2 := by ring
      rw [e1, e2] at hA2
      have : σ * (w * Real.sqrt t.β) ≤ σ * (8 * Real.sqrt 3) := by linarith only [hA2]
      exact le_of_mul_le_mul_left this hσ
    have hZ56 : Z / 56 ≤ 1 / (4 * Real.sqrt t.β) := by
      have h14 : 8 * Real.sqrt 3 ≤ 14 := by linarith only [h3']
      have hZb : Z * Real.sqrt t.β ≤ 14 :=
        (mul_le_mul_of_nonneg_right hZw hb.le).trans (hwb.trans h14)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have e : Z * (4 * Real.sqrt t.β) = 4 * (Z * Real.sqrt t.β) := by ring
      rw [e]
      linarith only [hZb]
    calc Z / 56 * M ≤ 1 / (4 * Real.sqrt t.β) * M := mul_le_mul_of_nonneg_right hZ56 hM0
      _ ≤ j := hcount
      _ ≤ i := hji'

/-! ### The radius `1/(150 Λ̄²)` of Theorem 4.10 -/

/-- At the radius `β = 1/(150 Λ̄²)`, `Λ̄ = 1 + (15/8) Λ*`: `1/(4√β) ≥ 5 Λ*`. -/
lemma radius_b_fact {Λ : ℝ} (hΛ : 5 / 2 ≤ Λ) :
    5 * Λ ≤ 1 / (4 * Real.sqrt (1 / (150 * (1 + 15 / 8 * Λ) ^ 2))) := by
  have hΛb : 0 < 1 + 15 / 8 * Λ := by linarith
  have h150 : (12.2 : ℝ) ≤ Real.sqrt 150 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs : Real.sqrt (1 / (150 * (1 + 15 / 8 * Λ) ^ 2)) = 1 / (Real.sqrt 150 * (1 + 15 / 8 * Λ)) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hΛb.le]
  rw [hs]
  have hp : 0 < Real.sqrt 150 * (1 + 15 / 8 * Λ) := by positivity
  have hp' : 12.2 * (1 + 15 / 8 * Λ) ≤ Real.sqrt 150 * (1 + 15 / 8 * Λ) :=
    mul_le_mul_of_nonneg_right h150 hΛb.le
  rw [show 1 / (4 * (1 / (Real.sqrt 150 * (1 + 15 / 8 * Λ)))) =
    Real.sqrt 150 * (1 + 15 / 8 * Λ) / 4 by field_simp]
  linarith

/-- `δ = μ₀/(19 + 12μ₀) ≤ √μ₀/30`, since `19 + 12 μ₀ ≥ 2 (228 μ₀)^{1/2} ≥ 30 √μ₀`. -/
lemma delta_le_sqrt {μ₀ : ℝ} (hμ₀ : 0 < μ₀) : μ₀ / (19 + 12 * μ₀) ≤ Real.sqrt μ₀ / 30 := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt μ₀ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hμ₀
  have hμ : μ₀ = s * s := by rw [hs, Real.mul_self_sqrt hμ₀.le]
  rw [← hs, div_le_div_iff₀ (by positivity) (by norm_num), hμ]
  nlinarith [mul_nonneg hs0.le (sq_nonneg (s - 5 / 4))]

/-- **Theorem 7.6 (b), Algorithm 1 at the radius `1/(150 Λ̄²)` of Theorem 4.10.**  For
`Z = δ(Λ* - 1)/√μ₀ - 1 ≥ 0`, a run of Algorithm 1 that returns has made at least
`(Z/56) max(Z, L - 3/2)` iterations, since `1/(4√β) ≥ 5 Λ*` there and `Z ≤ Λ*/30`, as
`δ ≤ √μ₀/30`. -/
theorem alg1_lower_b (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ₀ ε : ℝ} (hμ₀ : 0 < μ₀)
    (hKℓ : 8 + 5 * μ₀ ≤ T.K * ℓ) (hε : 0 < ε) (hεδ : ε ≤ ℓ * (μ₀ / (19 + 12 * μ₀)) ^ 2 / 4)
    (hZ : 0 ≤ μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1)
    {x₀ : (sDisc T).Var} (hx₀ : (sProg T).Interior x₀) {β βc : ℝ}
    (hβ : β = 1 / (150 * (1 + 15 / 8 * lamS T ℓ) ^ 2)) (hβc : 0 < βc) (hβcβ : βc ≤ β)
    {V : ℕ → Submodule ℝ (sDisc T).Var} {J : ℕ} (hV : IsHierarchy V J) {m : ℕ}
    {s₀ : (sProg T).State} (hs₀ : (sProg T).Alg2Out V J βc β μ₀ x₀ m s₀) {A : Set ℝ}
    (hA01 : A ⊆ Ioo 0 1) :
    ∀ j s, (sProg T).Reach β ε A s₀ j s → (sProg T).gap s.x s.l ≤ ε →
      (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1) / 56 *
          max (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1)
            (Real.log (15 * μ₀ / (4 * ε)) - 3 / 2) ≤ j := by
  intro j s hs hgap
  have hΛ : 5 / 2 ≤ lamS T ℓ := (Φ_sqrt_len_facts hT hℓ (by linarith)).2.2
  have hβ4 : β ≤ 1 / 4 := by
    rw [hβ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1 := alg1_lower hT hℓ hμ₀ hKℓ hε hεδ hx₀ hβc hβcβ hβ4 hV hs₀ hA01 j s hs hgap
  have c1 := radius_b_fact hΛ
  rw [← hβ] at c1
  -- `Z ≤ Λ*/30`
  have hs0 := Real.sqrt_pos.2 hμ₀
  have h2 : μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) ≤ Real.sqrt μ₀ / 30 * (lamS T ℓ - 1) :=
    mul_le_mul_of_nonneg_right (delta_le_sqrt hμ₀) (by linarith)
  have h3 : μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ ≤ (lamS T ℓ - 1) / 30 := by
    rw [div_le_iff₀ hs0]
    calc _ ≤ Real.sqrt μ₀ / 30 * (lamS T ℓ - 1) := h2
      _ = (lamS T ℓ - 1) / 30 * Real.sqrt μ₀ := by ring
  have hmax0 : 0 ≤ max (μ₀ / (19 + 12 * μ₀) * (lamS T ℓ - 1) / Real.sqrt μ₀ - 1)
      (Real.log (15 * μ₀ / (4 * ε)) - 3 / 2) := le_max_of_le_left hZ
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hmax0) h1
  linarith

/-- The leading term of the lower bound, explicitly: with `a = δ/√μ₀`, once
`Λ ≥ max(1, (L - 3/2 + a + 1)/a)` the maximum is `Z = aΛ - (a + 1)`, `Z = δ(Λ - 1)/√μ₀ - 1`, and
`|(Z/56) max(Z, L - 3/2) - δ²Λ²/(56 μ₀)| ≤ ((2a(a + 1) + (a + 1)²)/56) Λ`. -/
lemma lower_expansion_le {μ₀ δ L Λ : ℝ} (hμ₀ : 0 < μ₀) (hδ : 0 < δ)
    (hΛ : max 1 ((L - 3 / 2 + (δ / Real.sqrt μ₀ + 1)) / (δ / Real.sqrt μ₀)) ≤ Λ) :
    |(δ * (Λ - 1) / Real.sqrt μ₀ - 1) / 56 * max (δ * (Λ - 1) / Real.sqrt μ₀ - 1) (L - 3 / 2) -
        δ ^ 2 / (56 * μ₀) * Λ ^ 2| ≤
      (2 * (δ / Real.sqrt μ₀) * (δ / Real.sqrt μ₀ + 1) + (δ / Real.sqrt μ₀ + 1) ^ 2) / 56 * Λ := by
  have hs := Real.sqrt_pos.2 hμ₀
  obtain ⟨a, ha⟩ : ∃ a, a = δ / Real.sqrt μ₀ := ⟨_, rfl⟩
  rw [← ha] at hΛ ⊢
  have ha0 : 0 < a := by rw [ha]; exact div_pos hδ hs
  have ha2 : δ ^ 2 / (56 * μ₀) = a ^ 2 / 56 := by
    rw [ha, div_pow, Real.sq_sqrt hμ₀.le]; ring
  have hZ : δ * (Λ - 1) / Real.sqrt μ₀ - 1 = a * Λ - (a + 1) := by rw [ha]; ring
  have hΛ1 : 1 ≤ Λ := le_of_max_le_left hΛ
  have hΛ2 : (L - 3 / 2 + (a + 1)) / a ≤ Λ := le_of_max_le_right hΛ
  rw [div_le_iff₀ ha0] at hΛ2
  have hZL : L - 3 / 2 ≤ a * Λ - (a + 1) := by linarith
  rw [hZ, max_eq_left hZL, ha2]
  have e : (a * Λ - (a + 1)) / 56 * (a * Λ - (a + 1)) - a ^ 2 / 56 * Λ ^ 2 =
      ((a + 1) ^ 2 - 2 * a * (a + 1) * Λ) / 56 := by ring
  rw [e, abs_le]
  have hb0 : 0 < a + 1 := by linarith
  have h1 : (a + 1) ^ 2 ≤ (a + 1) ^ 2 * Λ := by nlinarith [sq_nonneg (a + 1)]
  have h2 : 0 ≤ 2 * a * (a + 1) * Λ := by positivity
  constructor <;> nlinarith [sq_nonneg (a + 1)]

/-- **Theorem 7.6 (b), the leading term in `Λ*`.**  For fixed `μ₀ > 0`, `δ > 0` and `L`, the lower
bound `(Z/56) max(Z, L - 3/2)`, `Z = δ(Λ - 1)/√μ₀ - 1`, is `δ²Λ²/(56 μ₀) + O(Λ)` as `Λ → ∞`. -/
lemma lower_expansion {μ₀ δ L : ℝ} (hμ₀ : 0 < μ₀) (hδ : 0 < δ) :
    (fun Λ : ℝ => (δ * (Λ - 1) / Real.sqrt μ₀ - 1) / 56 *
        max (δ * (Λ - 1) / Real.sqrt μ₀ - 1) (L - 3 / 2) - δ ^ 2 / (56 * μ₀) * Λ ^ 2)
      =O[atTop] (fun Λ : ℝ => Λ) := by
  refine Asymptotics.IsBigO.of_bound
    ((2 * (δ / Real.sqrt μ₀) * (δ / Real.sqrt μ₀ + 1) + (δ / Real.sqrt μ₀ + 1) ^ 2) / 56) ?_
  filter_upwards [eventually_ge_atTop
    (max 1 ((L - 3 / 2 + (δ / Real.sqrt μ₀ + 1)) / (δ / Real.sqrt μ₀)))] with Λ hΛ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos (le_of_max_le_left hΛ)
  calc _ = |_| := Real.norm_eq_abs _
    _ ≤ _ := lower_expansion_le hμ₀ hδ hΛ
    _ = _ := by rw [Real.norm_eq_abs, abs_of_pos hΛ0]

/-! ### The upper bounds of the remark after Theorem 7.6 -/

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

/-- The bound (24) on the family, with `Λ̄ = 1 + (15/8) Λ*`. -/
lemma hpath_sharp (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) (hKℓ : 8 ≤ T.K * ℓ) (μ₀ : ℝ) :
    ∀ μ, 0 < μ → μ ≤ μ₀ → ∀ x, (sProg T).IsCentral μ x →
      (sProg T).StabBound ((sProg T).u x) (1 + 15 / 8 * lamS T ℓ) :=
  fun _ hμ _ _ hx => (stab_central hT hℓ hKℓ hμ hx).1

/-- **The remark after Theorem 7.6, Algorithm 1:** at the radius `1/(150 Λ̄²)`, Algorithm 1 never
fails and returns after at most `2150 Λ*² L + 1` iterations (Theorem 4.10 (a), (b) with (a)). -/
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
    hβ0 hβ.le hβc hβcβ hε hV hs₀ hA hA01 ⟨_, hAmin', le_rfl⟩
  have hb := ConicProgram.per_node_bound_b_min (sProg T) hP hx₀ hμ₀ hβ0 hβ4 hβc hβcβ hε hεμ' hV hs₀
    hA hA01 hAlb'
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

/-- **The remark after Theorem 7.6, Algorithm 3:** started with the radius `1/4`, Algorithm 3
returns after at most `11 500 Λ*² L + Γ` iterations of Algorithm 1 (Theorem 4.10 (c) with (a)). -/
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

/-- The bound behind `lower_expansion_n`, at one `k ≥ 1`: for `0 ≤ ℓ ≤ 1/2` and `s ≥ 0` with
`s² = ½ (k^γ)² (1 - ℓ)`, so that `Λ = 1 - ℓ + s` is the `Λ*` of the family, once
`Λ ≥ max(1, (L - 3/2 + a + 1)/a)`, `a = δ/√μ₀`, the lower bound differs from
`δ²(1 - ℓ) n^{2γ}/(112·4^γ μ₀)`, `n = 2(k + 1)`, by at most `(2C₁ + (7/2) δ²/(56 μ₀)) n^γ`, `C₁` the
constant of `lower_expansion_le`: `Λ² - ½(1 - ℓ) k^{2γ} = (1 - ℓ)² + 2(1 - ℓ)s ∈ [0, 1 + 2k^γ]`,
`n^{2γ} = 4^γ (k + 1)^{2γ}` and `0 ≤ (k + 1)^{2γ} - k^{2γ} ≤ 1`. -/
lemma lower_expansion_n_le {μ₀ δ L γ k ℓ s : ℝ} (hμ₀ : 0 < μ₀) (hδ : 0 < δ) (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / 2) (hK : 1 ≤ k) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1 / 2) (hs0 : 0 ≤ s)
    (hss : s ^ 2 = 1 / 2 * (k ^ γ) ^ 2 * (1 - ℓ))
    (hM : max 1 ((L - 3 / 2 + (δ / Real.sqrt μ₀ + 1)) / (δ / Real.sqrt μ₀)) ≤ 1 - ℓ + s) :
    |(δ * (1 - ℓ + s - 1) / Real.sqrt μ₀ - 1) / 56 *
          max (δ * (1 - ℓ + s - 1) / Real.sqrt μ₀ - 1) (L - 3 / 2) -
        δ ^ 2 * (1 - ℓ) / (112 * (4 : ℝ) ^ γ * μ₀) * (2 * (k + 1)) ^ (2 * γ)| ≤
      (2 * ((2 * (δ / Real.sqrt μ₀) * (δ / Real.sqrt μ₀ + 1) + (δ / Real.sqrt μ₀ + 1) ^ 2) / 56) +
          7 / 2 * (δ ^ 2 / (56 * μ₀))) * (2 * (k + 1)) ^ γ := by
  have hK0 : 0 < k := by linarith
  -- the expansion in `Λ`
  have hA := lower_expansion_le (L := L) hμ₀ hδ hM
  obtain ⟨g, hg⟩ : ∃ g, g = k ^ γ := ⟨_, rfl⟩
  rw [← hg] at hss
  have hg0 : 0 < g := by rw [hg]; exact Real.rpow_pos_of_pos hK0 γ
  obtain ⟨c, hc⟩ : ∃ c, c = δ ^ 2 / (56 * μ₀) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = (2 * (δ / Real.sqrt μ₀) * (δ / Real.sqrt μ₀ + 1) +
      (δ / Real.sqrt μ₀ + 1) ^ 2) / 56 := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨N, hN⟩ : ∃ N, N = (2 * (k + 1)) ^ γ := ⟨_, rfl⟩
  rw [← hc, ← hC₁, ← hN]
  rw [← hc, ← hC₁] at hA
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 1 - ℓ + s := ⟨_, rfl⟩
  rw [← hΛ] at hA ⊢
  obtain ⟨F, hF⟩ : ∃ F, F = (δ * (Λ - 1) / Real.sqrt μ₀ - 1) / 56 *
      max (δ * (Λ - 1) / Real.sqrt μ₀ - 1) (L - 3 / 2) := ⟨_, rfl⟩
  rw [← hF] at hA ⊢
  have hA' := abs_le.1 hA
  -- `Λ² - ½(1 - ℓ) g² ∈ [0, 1 + 2g]`
  have hs2 : s ^ 2 ≤ g ^ 2 := by
    rw [hss]; linarith only [mul_nonneg (sq_nonneg g) hℓ0, sq_nonneg g]
  have hsg : s ≤ g := by nlinarith only [hs2, hs0, hg0]
  have hB0 : 0 ≤ Λ ^ 2 - 1 / 2 * (1 - ℓ) * g ^ 2 := by
    rw [hΛ]
    linarith only [hss, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ℓ) hs0, sq_nonneg (1 - ℓ)]
  have hB1 : Λ ^ 2 - 1 / 2 * (1 - ℓ) * g ^ 2 ≤ 1 + 2 * g := by
    have h1 : (1 - ℓ) * s ≤ 1 * s := mul_le_mul_of_nonneg_right (by linarith) hs0
    have h2 : (1 - ℓ) * (1 - ℓ) ≤ 1 * 1 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    rw [hΛ]
    linarith only [hss, h1, h2, hsg]
  -- `n^{2γ} = 4^γ (k + 1)^{2γ}` and `0 ≤ (k + 1)^{2γ} - g² ≤ 1`
  have h4 : 0 < (4 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
  have hn2 : (2 * (k + 1)) ^ (2 * γ) = (4 : ℝ) ^ γ * (k + 1) ^ (2 * γ) := by
    rw [Real.mul_rpow (by norm_num) (by linarith), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two]
    norm_num
  have hg2 : g ^ 2 = k ^ (2 * γ) := by
    rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
    congr 1
    push_cast
    ring
  have hk1 : k ^ (2 * γ) ≤ (k + 1) ^ (2 * γ) :=
    Real.rpow_le_rpow hK0.le (by linarith) (by linarith)
  have hk2 : (k + 1) ^ (2 * γ) ≤ k ^ (2 * γ) + 1 := by
    have := Real.rpow_add_le_add_rpow hK0.le zero_le_one (by linarith : (0 : ℝ) ≤ 2 * γ)
      (by linarith : 2 * γ ≤ 1)
    rwa [Real.one_rpow] at this
  have hD : δ ^ 2 * (1 - ℓ) / (112 * (4 : ℝ) ^ γ * μ₀) * (2 * (k + 1)) ^ (2 * γ) =
      c / 2 * (1 - ℓ) * (k + 1) ^ (2 * γ) := by
    rw [hn2, hc]
    field_simp
    ring
  rw [hD]
  -- `N ≥ 1`, `N ≥ g`
  have hN1 : 1 ≤ N := by rw [hN]; exact Real.one_le_rpow (by linarith) hγ0.le
  have hgN : g ≤ N := by rw [hg, hN]; exact Real.rpow_le_rpow hK0.le (by linarith) hγ0.le
  -- assemble
  have hcB0 : 0 ≤ c * (Λ ^ 2 - 1 / 2 * (1 - ℓ) * g ^ 2) := mul_nonneg hc0 hB0
  have hcB1 : c * (Λ ^ 2 - 1 / 2 * (1 - ℓ) * g ^ 2) ≤ c * (1 + 2 * g) :=
    mul_le_mul_of_nonneg_left hB1 hc0
  have hDd0 : 0 ≤ (k + 1) ^ (2 * γ) - g ^ 2 := by rw [hg2]; linarith
  have hDd1 : (k + 1) ^ (2 * γ) - g ^ 2 ≤ 1 := by rw [hg2]; linarith
  have hE0 : 0 ≤ c / 2 * (1 - ℓ) * ((k + 1) ^ (2 * γ) - g ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) hDd0
  have hE1 : c / 2 * (1 - ℓ) * ((k + 1) ^ (2 * γ) - g ^ 2) ≤ c / 2 * 1 * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hDd1 hDd0
      (by positivity)
  have hΛN : Λ ≤ 2 * N := by
    have : Λ ≤ 1 + g := by rw [hΛ]; linarith
    linarith
  have hC₁Λ : C₁ * Λ ≤ C₁ * (2 * N) := mul_le_mul_of_nonneg_left hΛN hC₁0
  have hc3 : c * (1 + 2 * g) ≤ c * (3 * N) := mul_le_mul_of_nonneg_left (by linarith) hc0
  have hcN : c / 2 ≤ c / 2 * N := le_mul_of_one_le_right (by positivity) hN1
  have hcN0 : 0 ≤ c * N := mul_nonneg hc0 (by linarith)
  have e : F - c / 2 * (1 - ℓ) * (k + 1) ^ (2 * γ) =
      (F - c * Λ ^ 2) + c * (Λ ^ 2 - 1 / 2 * (1 - ℓ) * g ^ 2) -
        c / 2 * (1 - ℓ) * ((k + 1) ^ (2 * γ) - g ^ 2) := by ring
  rw [e, abs_le]
  constructor <;> linarith only [hA'.1, hA'.2, hcB0, hcB1, hE0, hE1, hC₁Λ, hc3, hcN, hcN0]

/-- **Theorem 7.6 (b), the leading term in `n`.**  For fixed `μ₀ > 0`, `δ > 0`, `L` and
`0 < γ ≤ 1/2`, along the family `ℓ = ½ k^{2γ-1}`, with `n = 2(k + 1)` nodes, the lower bound
`(Z/56) max(Z, L - 3/2)`, `Z = δ(Λ* - 1)/√μ₀ - 1`, `Λ* = 1 - ℓ + (kℓ(1 - ℓ))^{1/2}`, is
`δ²(1 - ℓ) n^{2γ}/(112·4^γ μ₀) + O(n^γ)` as `k → ∞`. -/
lemma lower_expansion_n {μ₀ δ L γ : ℝ} (hμ₀ : 0 < μ₀) (hδ : 0 < δ) (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / 2) :
    (fun k : ℕ =>
      let ℓk : ℝ := 1 / 2 * (k : ℝ) ^ (2 * γ - 1)
      let Λk : ℝ := 1 - ℓk + Real.sqrt (k * ℓk * (1 - ℓk))
      let ηk : ℝ := δ * (Λk - 1) / Real.sqrt μ₀ - 1
      ηk / 56 * max ηk (L - 3 / 2) -
        δ ^ 2 * (1 - ℓk) / (112 * (4 : ℝ) ^ γ * μ₀) * (2 * ((k : ℝ) + 1)) ^ (2 * γ))
      =O[atTop] (fun k : ℕ => (2 * ((k : ℝ) + 1)) ^ γ) := by
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 ((L - 3 / 2 + (δ / Real.sqrt μ₀ + 1)) / (δ / Real.sqrt μ₀)) :=
    ⟨_, rfl⟩
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ 2 * M ≤ (k : ℝ) ^ γ :=
    (eventually_ge_atTop 1).and
      (((tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * M))
  refine Asymptotics.IsBigO.of_bound
    (2 * ((2 * (δ / Real.sqrt μ₀) * (δ / Real.sqrt μ₀ + 1) + (δ / Real.sqrt μ₀ + 1) ^ 2) / 56) +
      7 / 2 * (δ ^ 2 / (56 * μ₀))) ?_
  filter_upwards [hev] with k hk
  obtain ⟨hk1, hkM⟩ := hk
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hK0 : (0 : ℝ) < k := by linarith
  obtain ⟨hlo, -⟩ := lamS_gamma hk1 hγ0 hγ
  have hr0 := Real.rpow_pos_of_pos hK0 (2 * γ - 1)
  have hℓ0 : 0 ≤ 1 / 2 * (k : ℝ) ^ (2 * γ - 1) := by positivity
  have hℓ1 : 1 / 2 * (k : ℝ) ^ (2 * γ - 1) ≤ 1 / 2 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith : 2 * γ - 1 ≤ 0)
    linarith
  have hKℓ : (k : ℝ) * (1 / 2 * (k : ℝ) ^ (2 * γ - 1)) = 1 / 2 * ((k : ℝ) ^ γ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
    have : (k : ℝ) * (k : ℝ) ^ (2 * γ - 1) = (k : ℝ) ^ (γ * ((2 : ℕ) : ℝ)) := by
      rw [show γ * ((2 : ℕ) : ℝ) = 1 + (2 * γ - 1) by push_cast; ring,
        Real.rpow_add hK0, Real.rpow_one]
    rw [← this]
    ring
  have hss : Real.sqrt (k * (1 / 2 * (k : ℝ) ^ (2 * γ - 1)) *
        (1 - 1 / 2 * (k : ℝ) ^ (2 * γ - 1))) ^ 2 =
      1 / 2 * ((k : ℝ) ^ γ) ^ 2 * (1 - 1 / 2 * (k : ℝ) ^ (2 * γ - 1)) := by
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hK0.le hℓ0) (by linarith)), hKℓ]
  have hM' : max 1 ((L - 3 / 2 + (δ / Real.sqrt μ₀ + 1)) / (δ / Real.sqrt μ₀)) ≤
      1 - 1 / 2 * (k : ℝ) ^ (2 * γ - 1) + Real.sqrt (k * (1 / 2 * (k : ℝ) ^ (2 * γ - 1)) *
        (1 - 1 / 2 * (k : ℝ) ^ (2 * γ - 1))) := by
    rw [← hM]; linarith
  have hpos : 0 < (2 * ((k : ℝ) + 1)) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
  calc _ = |_| := Real.norm_eq_abs _
    _ ≤ _ := lower_expansion_n_le hμ₀ hδ hγ0 hγ hK hℓ0 hℓ1 (Real.sqrt_nonneg _) hss hM'
    _ = _ := by rw [Real.norm_eq_abs, abs_of_pos hpos]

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
