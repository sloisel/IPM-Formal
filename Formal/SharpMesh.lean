module

public import Formal.SharpCone
public import Formal.MeshLine
public import Formal.MeshGrad

/-!
# The family of Section `s:sharp`

The Laplacian `ℰ(q) = q²` on `Ω = (0, 1)` with `f = 0`, `y(0) = 0` and `y(1) = 1`, discretized with
the vertex rule and the uniform averaging weights on a mesh whose first element has the length `ℓ`
and whose other `K = m - 1` elements have the length `(1 - ℓ)/K`, with the cone `K₂` and the barrier
`F₂` of `Formal.SharpCone` at every node. This file sets up the conic program, proves Assumption
`a:standing`, identifies the solution `y = ξ`, and computes the stability constant `Λ_{∞,𝒬}(W)`
exactly for weights that are constant on the elements (`e:sharplambda`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology Set

namespace IPM

namespace Sharp

/-! ### The meshes -/

/-- The mesh of Section `s:sharp` with `k` small elements. -/
def sharpMesh (k : ℕ) (hk : 1 ≤ k) (ℓ : ℝ) (h0 : 0 < ℓ) (h1 : ℓ < 1) : Mesh1 where
  K := k
  v i := if (i : ℕ) = 0 then 0 else ℓ + (((i : ℕ) : ℝ) - 1) * ((1 - ℓ) / k)
  mono := by
    have hh : 0 < (1 - ℓ) / k := div_pos (by linarith) (by exact_mod_cast hk)
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    simp only
    split_ifs with hi hj hj
    · omega
    · have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) - 1 := by
        have : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero hj
        have : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    · omega
    · have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij'
      nlinarith

lemma isSharpMesh_sharpMesh (k : ℕ) (hk : 1 ≤ k) (ℓ : ℝ) (h0 : 0 < ℓ) (h1 : ℓ < 1) :
    IsSharpMesh (sharpMesh k hk ℓ h0 h1) ℓ := by
  have hv : ∀ i : Fin ((sharpMesh k hk ℓ h0 h1).K + 2), (sharpMesh k hk ℓ h0 h1).v i =
      if (i : ℕ) = 0 then 0 else ℓ + (((i : ℕ) : ℝ) - 1) * ((1 - ℓ) / k) := fun i => rfl
  refine ⟨hk, by rw [hv]; simp, ?_, fun e he => ?_⟩
  · show (sharpMesh k hk ℓ h0 h1).v (Fin.succ 0) - (sharpMesh k hk ℓ h0 h1).v (Fin.castSucc 0) = ℓ
    rw [hv, hv]
    simp
  · have he' : (e : ℕ) ≠ 0 := fun h => he (Fin.ext h)
    show (sharpMesh k hk ℓ h0 h1).v e.succ - (sharpMesh k hk ℓ h0 h1).v e.castSucc = _
    rw [hv, hv, ite_eq_right (by simp), ite_eq_right (by simpa using he'), Fin.val_succ,
      Fin.val_castSucc]
    show _ = (1 - ℓ) / (k : ℝ)
    push_cast
    ring

variable {T : Mesh1} {ℓ : ℝ}

lemma IsSharpMesh.sum_len (hT : IsSharpMesh T ℓ) : ∑ e, T.len e = 1 := by
  rw [Fin.sum_univ_succ, hT.len_zero]
  have : ∀ i : Fin T.K, T.len i.succ = (1 - ℓ) / T.K := fun i =>
    hT.len_ne_zero _ (Fin.succ_ne_zero i)
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK : (0 : ℝ) < T.K := by exact_mod_cast hT.one_le
  field_simp
  ring

lemma IsSharpMesh.right (hT : IsSharpMesh T ℓ) : T.v (Fin.last _) = 1 := by
  have h := T.sum_len
  rw [hT.sum_len, hT.left] at h
  linarith

lemma IsSharpMesh.ℓ_pos (hT : IsSharpMesh T ℓ) : 0 < ℓ := hT.len_zero ▸ T.len_pos 0

lemma IsSharpMesh.ℓ_lt_one (hT : IsSharpMesh T ℓ) : ℓ < 1 := by
  have h := T.len_pos 1
  rw [hT.len_ne_zero 1 (by
    intro h1
    have := congrArg Fin.val h1
    simp at this
    have := hT.one_le
    omega)] at h
  have hK : (0 : ℝ) < T.K := by exact_mod_cast hT.one_le
  have := (div_pos_iff_of_pos_right hK).1 h
  linarith

/-! ### The program -/

/-- The uniform averaging weight `1/n`, `n = 2(K + 1)`, at both nodes of every element. -/
def θu (T : Mesh1) : Fin (T.K + 1) → ℝ := fun _ => 1 / (2 * ((T.K : ℝ) + 1))

/-- The discretization of Section `s:sharp`. -/
@[reducible] def sDisc (T : Mesh1) : Discretization 1 := T.disc (fun _ => 0) 0 1 (θu T)

/-- The conic program of Section `s:sharp`. -/
@[reducible] def sProg (T : Mesh1) : ConicProgram (sDisc T).Var := (sDisc T).toConic K2 F2 3

/-- The gradient of the point `x` on the element `e`. -/
def grd (T : Mesh1) (x : (sDisc T).Var) (e : Fin (T.K + 1)) : ℝ := T.bslope 0 1 e + T.slope e x.1

lemma sProg_θ (k : Fin (sProg T).n) : (sProg T).θ k = 1 / (2 * ((T.K : ℝ) + 1)) := rfl

lemma sDisc_ω (k : Fin (sDisc T).n) : (sDisc T).ω k = T.len (T.elemOf k) / 2 := rfl

lemma sProg_u (x : (sDisc T).Var) (k : Fin (sProg T).n) :
    (sProg T).u x k = stq (x.2 k) 1 (EuclideanSpace.single 0 (grd T x (T.elemOf k))) := by
  rw [Discretization.u_toConic, Mesh1.disc_nodalGrad]
  rfl

lemma smul_single_one (r : ℝ) :
    r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = EuclideanSpace.single 0 r := by
  ext i
  fin_cases i
  simp

lemma sProg_G (x : (sDisc T).Var) (k : Fin (sProg T).n) :
    (sProg T).G k x = stq (x.2 k) 0 (EuclideanSpace.single 0 (T.slope (T.elemOf k) x.1)) := by
  rw [Discretization.toConic_G, Mesh1.disc_grad, smul_single_one]

lemma sDisc_load : (sDisc T).load = 0 := by
  ext w
  simp

lemma sProg_c (x : (sDisc T).Var) : (sProg T).c x = ∑ k, (sDisc T).ω k * x.2 k := by
  rw [Discretization.c_toConic, sDisc_load]
  simp

lemma sum_len_grd (x : (sDisc T).Var) : ∑ e, T.len e * grd T x e = 1 := by
  simp only [grd, mul_add, Finset.sum_add_distrib, Mesh1.sum_len_bslope, Mesh1.sum_len_slope]
  ring

/-- A sum over the nodes of a function of the element, weighted by `ω`. -/
lemma sum_ω_elem (g : Fin (T.K + 1) → ℝ) :
    ∑ k, (sDisc T).ω k * g (T.elemOf k) = ∑ e, T.len e * g e := by
  have := T.sum_elemOf (fun e => T.len e / 2 * g e)
  rw [this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

lemma sProg_ϑbar : (sProg T).ϑbar = 3 := by
  show ∑ k : Fin (2 * (T.K + 1)), 1 / (2 * ((T.K : ℝ) + 1)) * 3 = 3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

lemma sProg_ϑmax : (sProg T).ϑmax = 3 := by
  show (⨆ _ : Fin (2 * (T.K + 1)), (3 : ℝ)) = 3
  exact ciSup_const

lemma sProg_θmin : (sProg T).θmin = 1 / (2 * ((T.K : ℝ) + 1)) := by
  show (⨅ _ : Fin (2 * (T.K + 1)), 1 / (2 * ((T.K : ℝ) + 1))) = _
  exact ciInf_const

/-- The inner product of two points `(s, t, q)`. -/
lemma inner_E3 (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]

lemma inner_stq (a b a' b' : ℝ) (p p' : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ (stq a b p) (stq a' b' p') = a * a' + b * b' + p 0 * p' 0 := by
  rw [inner_E3]
  simp only [stq_apply_zero, stq_apply_one, stq_apply_two]

/-- The gradients determine the unknowns. -/
lemma eq_zero_of_slope {z : EuclideanSpace ℝ (Fin T.K)} (h : ∀ e, T.slope e z = 0) : z = 0 := by
  have hv : ∀ i (hi : i < T.K + 2), T.vval ⟨i, hi⟩ z = 0 := by
    intro i
    induction i with
    | zero => intro hi; rw [show (⟨0, hi⟩ : Fin (T.K + 2)) = 0 from rfl, T.vval_zero]; rfl
    | succ i ih =>
      intro hi
      have he := h ⟨i, by omega⟩
      rw [Mesh1.slope_apply, div_eq_zero_iff] at he
      rcases he with he | he
      · have h1 : (⟨i, by omega⟩ : Fin (T.K + 1)).succ = ⟨i + 1, hi⟩ := rfl
        have h2 : (⟨i, by omega⟩ : Fin (T.K + 1)).castSucc = ⟨i, by omega⟩ := rfl
        rw [h1, h2, ih (by omega)] at he
        linarith
      · exact absurd he (T.len_pos _).ne'
  ext j
  have := hv (j + 1) (by omega)
  unfold Mesh1.vval at this
  rw [dite_eq_left (by simp)] at this
  simpa using this

theorem standing (T : Mesh1) : (sProg T).Standing := by
  have hn : (0 : ℝ) < 2 * ((T.K : ℝ) + 1) := by positivity
  refine ⟨by show 0 < 2 * (T.K + 1); omega, fun _ => isRegularCone_K2, fun _ => isLHSCBarrier_K2,
    fun _ => by norm_num, fun k => by rw [sProg_θ]; positivity, ?_, ?_, ?_, ?_⟩
  · show ∑ k : Fin (2 * (T.K + 1)), 1 / (2 * ((T.K : ℝ) + 1)) = 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  · intro x hx
    have hk : ∀ k, (sProg T).G k x = 0 := fun k => congrFun hx k
    have hs : ∀ k, x.2 k = 0 := fun k => by
      have h0 : ((sProg T).G k x) 0 = 0 := by rw [hk k]; simp
      rwa [sProg_G, stq_apply_zero] at h0
    have hsl : ∀ e, T.slope e x.1 = 0 := fun e => by
      have h2 : ((sProg T).G (⟨2 * e, by omega⟩ : Fin (2 * (T.K + 1))) x) 2 = 0 := by
        rw [hk]; simp
      rw [sProg_G, stq_apply_two, Mesh1.elemOf_two_mul] at h2
      simpa using h2
    have h1 := eq_zero_of_slope hsl
    exact Prod.ext h1 (funext hs)
  · refine ⟨((0 : EuclideanSpace ℝ (Fin T.K)), fun k => grd T (0, 0) (T.elemOf k) ^ 2 + 1),
      fun k => ?_⟩
    rw [sProg_u]
    show _ ∈ interior K2
    rw [interior_K2, stq_mem_U2]
    simp [grd]
  · refine ⟨fun k => stq ((sDisc T).ω k) 1 0, fun k => ?_, fun x => ?_⟩
    · show _ ∈ interior (dualCone K2)
      have hω : 0 < (sDisc T).ω k := half_pos (T.len_pos _)
      apply mem_interior_dualCone_K2
      · rw [stq_apply_zero]; exact hω
      · rw [stq_apply_one]; exact one_pos
      · rw [stq_apply_two, stq_apply_zero, stq_apply_one]
        simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_one]
        have := T.len_pos (T.elemOf k)
        change (0 : ℝ) < 4 * (T.len (T.elemOf k) / 2)
        linarith
    · rw [sProg_c]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sProg_G, inner_stq]
      simp

/-! ### The solution -/

/-- The solution `y = ξ`, with the slack `1` at every node. -/
def xsol (T : Mesh1) : (sDisc T).Var :=
  (WithLp.toLp 2 (fun j : Fin T.K => T.v j.succ.castSucc), fun _ => 1)

lemma bval_add_vval (hT : IsSharpMesh T ℓ) (i : Fin (T.K + 2)) :
    T.bval 0 1 i + T.vval i (xsol T).1 = T.v i := by
  unfold Mesh1.bval Mesh1.vval
  by_cases h0 : (i : ℕ) = 0
  · have : i = 0 := Fin.ext h0
    subst this
    simp [hT.left]
  · by_cases hl : (i : ℕ) = T.K + 1
    · have : i = Fin.last _ := Fin.ext hl
      subst this
      simp [hT.right]
    · rw [ite_eq_right h0, ite_eq_right hl, dite_eq_left ⟨by omega, by omega⟩, zero_add]
      simp only [xsol, EuclideanSpace.proj, PiLp.proj_apply]
      congr 1
      ext
      simp
      omega

lemma grd_xsol (hT : IsSharpMesh T ℓ) (e : Fin (T.K + 1)) : grd T (xsol T) e = 1 := by
  unfold grd
  rw [Mesh1.bslope, Mesh1.slope_apply]
  have h : T.bval 0 1 e.succ - T.bval 0 1 e.castSucc + (T.vval e.succ (xsol T).1 -
      T.vval e.castSucc (xsol T).1) = T.len e := by
    have h1 := bval_add_vval hT e.succ
    have h2 := bval_add_vval hT e.castSucc
    rw [Mesh1.len]
    linarith
  have hl := T.len_pos e
  field_simp
  linarith

/-- At a feasible point, `cᵀx ≥ 1 + ∑_e |e| (ζ_e - 1)²`. -/
lemma objective_ge (hT : IsSharpMesh T ℓ) {x : (sDisc T).Var} (hx : (sProg T).Feasible x) :
    1 + ∑ e, T.len e * (grd T x e - 1) ^ 2 ≤ (sProg T).c x := by
  rw [sProg_c]
  have hs : ∀ k, grd T x (T.elemOf k) ^ 2 ≤ x.2 k := fun k => by
    have := hx k
    rw [sProg_u] at this
    have h := (stq_mem_K2).1 this
    simpa using h
  have h1 : ∑ k, (sDisc T).ω k * grd T x (T.elemOf k) ^ 2 ≤ ∑ k, (sDisc T).ω k * x.2 k :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hs k) (half_pos (T.len_pos _)).le
  rw [sum_ω_elem (fun e => grd T x e ^ 2)] at h1
  have e1 : ∑ e, T.len e * grd T x e ^ 2 = 1 + ∑ e, T.len e * (grd T x e - 1) ^ 2 := by
    have := sum_len_grd x
    have h2 := hT.sum_len
    have : ∑ e, T.len e * (grd T x e - 1) ^ 2 =
        ∑ e, T.len e * grd T x e ^ 2 - 2 * ∑ e, T.len e * grd T x e + ∑ e, T.len e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    linarith
  linarith

lemma c_xsol (hT : IsSharpMesh T ℓ) : (sProg T).c (xsol T) = 1 := by
  rw [sProg_c]
  have := sum_ω_elem (T := T) (fun _ => 1)
  simp only [mul_one] at this
  simp only [xsol, mul_one]
  rw [this, hT.sum_len]

theorem isSolution_xsol (hT : IsSharpMesh T ℓ) : (sProg T).IsSolution (xsol T) := by
  refine ⟨fun k => ?_, fun x' hx' => ?_⟩
  · rw [sProg_u, grd_xsol hT]
    show _ ∈ K2
    rw [stq_mem_K2]
    simp [xsol]
  · rw [c_xsol hT]
    have := objective_ge hT hx'
    have : 0 ≤ ∑ e, T.len e * (grd T x' e - 1) ^ 2 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (T.len_pos e).le (sq_nonneg _)
    linarith


/-! ### The stability constant for weights constant on the elements -/

/-- `Φ_e(b) = (∑_{j ≠ e} b_j² + b_e ∑_{j ≠ e} b_j) / ∑_j b_j²` (`e:sharplambda`). -/
def Φ {m : ℕ} (b : Fin m → ℝ) (e : Fin m) : ℝ :=
  ((∑ j, b j ^ 2) - b e ^ 2 + b e * ((∑ j, b j) - b e)) / ∑ j, b j ^ 2

section PhiFacts

variable {m : ℕ} {b c : Fin m → ℝ}

lemma sum_sq_sub_nonneg (e : Fin m) : 0 ≤ (∑ j, b j ^ 2) - b e ^ 2 := by
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ e)]
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

lemma sum_sub_nonneg (hb : ∀ j, 0 < b j) (e : Fin m) : 0 ≤ (∑ j, b j) - b e := by
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ e)]
  exact Finset.sum_nonneg fun j _ => (hb j).le

lemma sum_sq_pos (hb : ∀ j, 0 < b j) (e : Fin m) : 0 < ∑ j, b j ^ 2 :=
  Finset.sum_pos (fun j _ => pow_pos (hb j) 2) ⟨e, Finset.mem_univ e⟩

lemma Φ_nonneg (hb : ∀ j, 0 < b j) (e : Fin m) : 0 ≤ Φ b e := by
  unfold Φ
  have := sum_sq_sub_nonneg (b := b) e
  have := sum_sub_nonneg hb e
  have := hb e
  exact div_nonneg (by positivity) (sum_sq_pos hb e).le

/-- `Φ` is invariant under scaling. -/
lemma Φ_smul (hb : ∀ j, 0 < b j) {κ : ℝ} (hκ : 0 < κ) (e : Fin m) :
    Φ (fun j => κ * b j) e = Φ b e := by
  unfold Φ
  simp only [mul_pow, ← Finset.mul_sum]
  have := sum_sq_pos hb e
  field_simp

/-- Comparison of `Φ` for comparable families. -/
lemma Φ_le_of_bounds (hc : ∀ j, 0 < c j) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁)
    (hb : ∀ j, ν₁ * c j ≤ b j ∧ b j ≤ ν₂ * c j) (e : Fin m) :
    Φ b e ≤ (ν₂ / ν₁) ^ 2 * Φ c e ∧ (ν₁ / ν₂) ^ 2 * Φ c e ≤ Φ b e := by
  have hbpos : ∀ j, 0 < b j := fun j => lt_of_lt_of_le (mul_pos hν₁ (hc j)) (hb j).1
  have hν₂ : 0 < ν₂ := by
    have := hb e
    have := hc e
    nlinarith
  -- the pieces of the numerator and the denominator
  have hN1 : ν₁ ^ 2 * ((∑ j, c j ^ 2) - c e ^ 2) ≤ (∑ j, b j ^ 2) - b e ^ 2 ∧
      (∑ j, b j ^ 2) - b e ^ 2 ≤ ν₂ ^ 2 * ((∑ j, c j ^ 2) - c e ^ 2) := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ e), ← Finset.sum_erase_eq_sub (Finset.mem_univ e),
      Finset.mul_sum, Finset.mul_sum]
    constructor <;> refine Finset.sum_le_sum fun j _ => ?_
    · have h2 := pow_le_pow_left₀ (mul_pos hν₁ (hc j)).le (hb j).1 2
      rwa [mul_pow] at h2
    · have h2 := pow_le_pow_left₀ (hbpos j).le (hb j).2 2
      rwa [mul_pow] at h2
  have hS1 : ν₁ * ((∑ j, c j) - c e) ≤ (∑ j, b j) - b e ∧
      (∑ j, b j) - b e ≤ ν₂ * ((∑ j, c j) - c e) := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ e), ← Finset.sum_erase_eq_sub (Finset.mem_univ e),
      Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j _ => (hb j).1, Finset.sum_le_sum fun j _ => (hb j).2⟩
  have hD : ν₁ ^ 2 * ∑ j, c j ^ 2 ≤ ∑ j, b j ^ 2 ∧ ∑ j, b j ^ 2 ≤ ν₂ ^ 2 * ∑ j, c j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    constructor <;> refine Finset.sum_le_sum fun j _ => ?_
    · have h2 := pow_le_pow_left₀ (mul_pos hν₁ (hc j)).le (hb j).1 2
      rwa [mul_pow] at h2
    · have h2 := pow_le_pow_left₀ (hbpos j).le (hb j).2 2
      rwa [mul_pow] at h2
  have hcs := sum_sub_nonneg hc e
  have hbs := sum_sub_nonneg hbpos e
  have hc2 := sum_sq_sub_nonneg (b := c) e
  have hP1 : ν₁ ^ 2 * (c e * ((∑ j, c j) - c e)) ≤ b e * ((∑ j, b j) - b e) := by
    have := mul_le_mul (hb e).1 hS1.1 (mul_nonneg hν₁.le hcs) (hbpos e).le
    nlinarith
  have hP2 : b e * ((∑ j, b j) - b e) ≤ ν₂ ^ 2 * (c e * ((∑ j, c j) - c e)) := by
    have := mul_le_mul (hb e).2 hS1.2 hbs (mul_nonneg hν₂.le (hc e).le)
    nlinarith
  have hDc := sum_sq_pos hc e
  have hDb := sum_sq_pos hbpos e
  have hNc : 0 ≤ (∑ j, c j ^ 2) - c e ^ 2 + c e * ((∑ j, c j) - c e) := by
    have := hc e; positivity
  have hNb : (∑ j, b j ^ 2) - b e ^ 2 + b e * ((∑ j, b j) - b e) ≤
      ν₂ ^ 2 * ((∑ j, c j ^ 2) - c e ^ 2 + c e * ((∑ j, c j) - c e)) := by nlinarith [hN1.2, hP2]
  have hNb' : ν₁ ^ 2 * ((∑ j, c j ^ 2) - c e ^ 2 + c e * ((∑ j, c j) - c e)) ≤
      (∑ j, b j ^ 2) - b e ^ 2 + b e * ((∑ j, b j) - b e) := by nlinarith [hN1.1, hP1]
  have hNb0 : 0 ≤ (∑ j, b j ^ 2) - b e ^ 2 + b e * ((∑ j, b j) - b e) :=
    le_trans (by positivity) hNb'
  constructor
  · calc Φ b e = ((∑ j, b j ^ 2) - b e ^ 2 + b e * ((∑ j, b j) - b e)) / ∑ j, b j ^ 2 := rfl
      _ ≤ (ν₂ ^ 2 * ((∑ j, c j ^ 2) - c e ^ 2 + c e * ((∑ j, c j) - c e))) /
            (ν₁ ^ 2 * ∑ j, c j ^ 2) := div_le_div₀ (by positivity) hNb (by positivity) hD.1
      _ = (ν₂ / ν₁) ^ 2 * Φ c e := by unfold Φ; field_simp
  · calc (ν₁ / ν₂) ^ 2 * Φ c e = (ν₁ ^ 2 * ((∑ j, c j ^ 2) - c e ^ 2 + c e * ((∑ j, c j) - c e))) /
            (ν₂ ^ 2 * ∑ j, c j ^ 2) := by unfold Φ; field_simp
      _ ≤ ((∑ j, b j ^ 2) - b e ^ 2 + b e * ((∑ j, b j) - b e)) / ∑ j, b j ^ 2 :=
          div_le_div₀ hNb0 hNb' hDb hD.2
      _ = Φ b e := rfl

end PhiFacts

section Formula

variable (T : Mesh1) (a : Fin (T.K + 1) → ℝ)

/-- The weights `W_k(v) = a_{e(k)} v²`, constant on the elements. -/
def wElem : Fin (2 * (T.K + 1)) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun k v => a (T.elemOf k) * v 0 ^ 2

/-- The `b_e = |e| / a_e^{1/2}` of `e:sharplambda`. -/
def bElem (e : Fin (T.K + 1)) : ℝ := T.len e / Real.sqrt (a e)

variable {T a}

lemma bElem_pos (ha : ∀ e, 0 < a e) (e : Fin (T.K + 1)) : 0 < bElem T a e :=
  div_pos (T.len_pos e) (Real.sqrt_pos.2 (ha e))

/-- The nodes of an element. -/
lemma nodes_card (e : Fin (T.K + 1)) : (OneDimProj.nodes T.elemOf e).card = 2 := T.card_elemOf e

lemma nodes_nonempty (e : Fin (T.K + 1)) : (OneDimProj.nodes T.elemOf e).Nonempty :=
  Finset.card_pos.1 (by rw [nodes_card]; norm_num)

/-- `Λ_{∞,𝒬}` for weights constant on the elements and uniform averaging weights
(`e:sharplambda`): `L` is a bound if and only if `Φ_e(b) ≤ L` for every element `e`. -/
theorem gradStabBound_wElem_iff (f : ℝ → ℝ) (yl yr : ℝ) {θ0 : ℝ} (hθ : 0 < θ0)
    (ha : ∀ e, 0 < a e) (L : ℝ) :
    (T.disc f yl yr (fun _ => θ0)).GradStabBound (wElem T a) L ↔ ∀ e, Φ (bElem T a) e ≤ L := by
  -- the coordinates of Proposition `p:1d`
  set S : Fin (2 * (T.K + 1)) → ℝ := fun k => a (T.elemOf k) with hSdef
  set θe : Fin (T.K + 1) → ℝ := fun _ => θ0 with hθedef
  have hS : ∀ k, 0 < S k := fun k => ha _
  have hθe : ∀ e, 0 < θe e := fun _ => hθ
  have hne := nodes_nonempty (T := T)
  have hA : ∀ e, OneDimProj.A T.elemOf S e = 2 * a e := fun e => by
    unfold OneDimProj.A
    rw [Finset.sum_congr rfl fun k hk => show S k = a e by
      rw [hSdef]; exact congrArg a (Finset.mem_filter.1 hk).2, Finset.sum_const, nodes_card,
      nsmul_eq_mul]
    norm_num
  set D := T.disc f yl yr (fun _ => θ0) with hD
  have hgk : ∀ (k : Fin (2 * (T.K + 1))) (z' : EuclideanSpace ℝ (Fin T.K))
      (q : Fin D.n → EuclideanSpace ℝ (Fin 1)),
      (D.grad k z' - q k) 0 = T.slope (T.elemOf k) z' - q k 0 := fun k z' q => by
    rw [Mesh1.disc_grad]
    simp
  have hF : ∀ (q : Fin D.n → EuclideanSpace ℝ (Fin 1)) (z' : EuclideanSpace ℝ (Fin T.K)),
      ∑ k, D.θ k * wElem T a k (D.grad k z' - q k) =
        OneDimProj.F T.elemOf θe S (fun k => q k 0) (fun e => T.slope e z') := fun q z' => by
    unfold OneDimProj.F wElem
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hgk]
    change θ0 * (a (T.elemOf k) * _) = θ0 * a (T.elemOf k) * _
    ring
  have hiff : ∀ q z, D.IsGradProj (wElem T a) q z ↔
      OneDimProj.IsProj T.len T.elemOf θe S (fun k => q k 0) (fun e => T.slope e z) := by
    intro q z
    constructor
    · intro h
      refine ⟨T.sum_len_slope z, fun ζ' hζ' => ?_⟩
      obtain ⟨z', hz'⟩ := T.exists_slope ζ' hζ'
      have h1 := h z'
      rw [hF, hF] at h1
      have e' : (fun e => T.slope e z') = ζ' := funext hz'
      rwa [e'] at h1
    · intro h z'
      rw [hF, hF]
      exact h.2 _ (T.sum_len_slope z')
  -- the projection in closed form
  set β := bElem T a with hβ
  have hβpos : ∀ e, 0 < β e := bElem_pos ha
  have hsa : ∀ e, 0 < Real.sqrt (a e) := fun e => Real.sqrt_pos.2 (ha e)
  have hsq : ∀ e, Real.sqrt (a e) ^ 2 = a e := fun e => Real.sq_sqrt (ha e).le
  have key : ∀ (q' : Fin (2 * (T.K + 1)) → ℝ) (e : Fin (T.K + 1)),
      Real.sqrt (a e) * OneDimProj.zeta0 T.len T.elemOf θe S q' e =
        Real.sqrt (a e) * OneDimProj.qbar T.elemOf S q' e -
          β e * (∑ j, β j * (Real.sqrt (a j) * OneDimProj.qbar T.elemOf S q' j)) /
            ∑ j, β j ^ 2 := by
    intro q' e
    have h1 : ∑ j, T.len j * OneDimProj.qbar T.elemOf S q' j =
        ∑ j, β j * (Real.sqrt (a j) * OneDimProj.qbar T.elemOf S q' j) :=
      Finset.sum_congr rfl fun j _ => by
        rw [hβ, bElem]
        field_simp [(hsa j).ne']
    have h2 : OneDimProj.Sb T.len T.elemOf θe S = (∑ j, β j ^ 2) / (2 * θ0) := by
      unfold OneDimProj.Sb
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [OneDimProj.b_sq T.len_pos hS hne, hA, hβ, bElem, div_pow, hsq]
      have hθj : θe j = θ0 := rfl
      rw [hθj]
      have := ha j
      field_simp
    unfold OneDimProj.zeta0 OneDimProj.cst
    rw [h1, h2, hA]
    have hD0 : 0 < ∑ j, β j ^ 2 := sum_sq_pos hβpos e
    have hβe : β e = T.len e / Real.sqrt (a e) := rfl
    have hθe' : θe e = θ0 := rfl
    rw [hβe, hθe']
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (a e) := ⟨_, rfl⟩
    have hr0 : 0 < r := hr ▸ hsa e
    have har : a e = r ^ 2 := by rw [hr, hsq]
    rw [← hr, har]
    generalize (∑ j, β j * (Real.sqrt (a j) * OneDimProj.qbar T.elemOf S q' j)) = X
    generalize (∑ j, β j ^ 2) = Y at hD0 ⊢
    field_simp
  -- `|z_e - β_e ∑ β_j z_j / ∑ β_j²| ≤ M Φ_e` when `|z_j| ≤ M`
  have bound : ∀ (zz : Fin (T.K + 1) → ℝ) (M : ℝ), (∀ j, |zz j| ≤ M) → ∀ e,
      |zz e - β e * (∑ j, β j * zz j) / ∑ j, β j ^ 2| ≤ M * Φ β e := by
    intro zz M hM e
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM e)
    have hD0 : 0 < ∑ j, β j ^ 2 := sum_sq_pos hβpos e
    obtain ⟨R, hR⟩ : ∃ R, R = (∑ j, β j * zz j) - β e * zz e := ⟨_, rfl⟩
    have hRb : |R| ≤ M * ((∑ j, β j) - β e) := by
      rw [hR, ← Finset.sum_erase_eq_sub (Finset.mem_univ e),
        ← Finset.sum_erase_eq_sub (Finset.mem_univ e), Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_pos (hβpos j), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM j) (hβpos j).le
    have e1 : zz e - β e * (∑ j, β j * zz j) / ∑ j, β j ^ 2 =
        zz e * (((∑ j, β j ^ 2) - β e ^ 2) / ∑ j, β j ^ 2) - β e * R / ∑ j, β j ^ 2 := by
      rw [hR]; field_simp; ring
    rw [e1]
    have hs := sum_sq_sub_nonneg (b := β) e
    calc |zz e * (((∑ j, β j ^ 2) - β e ^ 2) / ∑ j, β j ^ 2) - β e * R / ∑ j, β j ^ 2|
        ≤ |zz e| * (((∑ j, β j ^ 2) - β e ^ 2) / ∑ j, β j ^ 2) + β e * |R| / ∑ j, β j ^ 2 := by
          refine (abs_sub _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
          · rw [abs_mul, abs_of_nonneg (div_nonneg hs hD0.le)]
          · rw [abs_div, abs_mul, abs_of_pos (hβpos e), abs_of_pos hD0]
      _ ≤ M * (((∑ j, β j ^ 2) - β e ^ 2) / ∑ j, β j ^ 2) +
            β e * (M * ((∑ j, β j) - β e)) / ∑ j, β j ^ 2 := by
          have t1 := mul_le_mul_of_nonneg_right (hM e) (div_nonneg hs hD0.le)
          have t2 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hRb (hβpos e).le) hD0.le
          linarith
      _ = M * Φ β e := by unfold Φ; field_simp
  -- the norms of the data and of the projection
  have hnorm : ∀ (k : Fin (2 * (T.K + 1))) (v : EuclideanSpace ℝ (Fin 1)),
      Real.sqrt (wElem T a k v) = Real.sqrt (a (T.elemOf k)) * |v 0| := fun k v => by
    unfold wElem
    rw [Real.sqrt_mul (ha _).le, Real.sqrt_sq_eq_abs]
  have hqbar : ∀ (q' : Fin (2 * (T.K + 1)) → ℝ) (j : Fin (T.K + 1)),
      OneDimProj.qbar T.elemOf S q' j = (∑ k ∈ OneDimProj.nodes T.elemOf j, q' k) / 2 := by
    intro q' j
    unfold OneDimProj.qbar
    rw [hA, Finset.sum_congr rfl fun k hk => show S k * q' k = a j * q' k by
      rw [hSdef]; simp only; rw [(Finset.mem_filter.1 hk).2], ← Finset.mul_sum]
    have := ha j
    field_simp
  constructor
  · -- necessity: the data `±a_e^{-1/2}`
    intro h e₀
    let σ : Fin (T.K + 1) → ℝ := fun j => if j = e₀ then 1 else -1
    let q : Fin D.n → EuclideanSpace ℝ (Fin 1) := fun k =>
      EuclideanSpace.single 0 (σ (T.elemOf k) / Real.sqrt (a (T.elemOf k)))
    have hq0 : ∀ k, q k 0 = σ (T.elemOf k) / Real.sqrt (a (T.elemOf k)) := fun k => by simp [q]
    have hσ : ∀ j, |σ j| = 1 := fun j => by by_cases hj : j = e₀ <;> simp [σ, hj]
    have hqn : ∀ k, Real.sqrt (wElem T a k (q k)) = 1 := fun k => by
      rw [hnorm, hq0, abs_div, hσ, abs_of_pos (hsa _)]
      field_simp [(hsa (T.elemOf k)).ne']
    have hM : (⨆ k, Real.sqrt (wElem T a k (q k))) = 1 := by
      simp only [hqn]
      exact ciSup_const
    obtain ⟨z, hz⟩ := T.exists_slope _ (OneDimProj.zeta0_constraint T.len_pos hθe hS hne
      (fun k => q k 0))
    have hproj : D.IsGradProj (wElem T a) q z := by
      rw [hiff]
      have e' : (fun e => T.slope e z) = OneDimProj.zeta0 T.len T.elemOf θe S (fun k => q k 0) :=
        funext hz
      rw [e']
      exact OneDimProj.isProj_zeta0 T.len_pos hθe hS hne _
    have hb := h q z hproj
    rw [hM, mul_one] at hb
    -- the value at a node of `e₀`
    have hz0 : Real.sqrt (a e₀) * OneDimProj.qbar T.elemOf S (fun k => q k 0) e₀ = 1 ∧
        ∀ j, Real.sqrt (a j) * OneDimProj.qbar T.elemOf S (fun k => q k 0) j = σ j := by
      have hall : ∀ j, Real.sqrt (a j) * OneDimProj.qbar T.elemOf S (fun k => q k 0) j = σ j := by
        intro j
        rw [hqbar, Finset.sum_congr rfl fun k hk => show q k 0 = σ j / Real.sqrt (a j) by
          rw [hq0, (Finset.mem_filter.1 hk).2], Finset.sum_const, nodes_card, nsmul_eq_mul]
        field_simp [(hsa j).ne']
        ring
      exact ⟨by rw [hall]; simp [σ], hall⟩
    have hval : Real.sqrt (a e₀) * T.slope e₀ z = Φ β e₀ := by
      rw [hz, key, hz0.1]
      simp only [hz0.2]
      have hsum : ∑ j, β j * σ j = 2 * β e₀ - ∑ j, β j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
        have : ∀ j ∈ Finset.univ.erase e₀, β j * σ j = -β j := fun j hj => by
          simp [σ, Finset.ne_of_mem_erase hj]
        rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
        simp [σ]
        ring
      rw [hsum]
      unfold Φ
      have := sum_sq_pos hβpos e₀
      field_simp
      ring
    have hk0 := le_ciSup (f := fun k => Real.sqrt (wElem T a k (D.grad k z)))
      (Finite.bddAbove_range _) (⟨2 * e₀, by omega⟩ : Fin (2 * (T.K + 1)))
    rw [hnorm, Mesh1.disc_grad, Mesh1.elemOf_two_mul] at hk0
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one] at hk0
    rw [abs_of_nonneg (by rw [← mul_nonneg_iff_of_pos_left (hsa e₀)]; rw [hval]; exact Φ_nonneg hβpos e₀)] at hk0
    linarith
  · -- sufficiency
    intro hL q z hqz
    obtain ⟨M, hMdef⟩ : ∃ M, M = ⨆ k, Real.sqrt (wElem T a k (q k)) := ⟨_, rfl⟩
    rw [← hMdef]
    have hMk : ∀ k, Real.sqrt (a (T.elemOf k)) * |q k 0| ≤ M := fun k => by
      rw [← hnorm, hMdef]
      exact le_ciSup (f := fun k => Real.sqrt (wElem T a k (q k))) (Finite.bddAbove_range _) k
    have hzz : ∀ j, |Real.sqrt (a j) * OneDimProj.qbar T.elemOf S (fun k => q k 0) j| ≤ M := by
      intro j
      rw [hqbar, abs_mul, abs_of_pos (hsa j), abs_div, abs_two]
      have hsum : |∑ k ∈ OneDimProj.nodes T.elemOf j, q k 0| ≤ 2 * (M / Real.sqrt (a j)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ k ∈ OneDimProj.nodes T.elemOf j, |q k 0| ≤ M / Real.sqrt (a j) := fun k hk => by
          have := hMk k
          rw [(Finset.mem_filter.1 hk).2] at this
          rw [le_div_iff₀ (hsa j)]
          linarith
        refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
        rw [Finset.sum_const, nodes_card, nsmul_eq_mul]
        norm_num
      have := hsa j
      calc Real.sqrt (a j) * (|∑ k ∈ OneDimProj.nodes T.elemOf j, q k 0| / 2)
          ≤ Real.sqrt (a j) * (2 * (M / Real.sqrt (a j)) / 2) := by gcongr
        _ = M := by field_simp
    have hM0 : 0 ≤ M := le_trans (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (hMk 0)
    refine ciSup_le fun k => ?_
    have hζ := OneDimProj.isProj_unique T.len_pos hθe hS hne ((hiff q z).1 hqz)
    have e1 : T.slope (T.elemOf k) z = OneDimProj.zeta0 T.len T.elemOf θe S (fun k => q k 0)
        (T.elemOf k) := congrFun hζ _
    have hgrad0 : (D.grad k z) 0 = T.slope (T.elemOf k) z := by
      rw [Mesh1.disc_grad]; simp
    calc Real.sqrt (wElem T a k (D.grad k z))
        = |Real.sqrt (a (T.elemOf k)) * OneDimProj.zeta0 T.len T.elemOf θe S (fun k => q k 0)
            (T.elemOf k)| := by
          rw [hnorm, hgrad0, e1, abs_mul, abs_of_pos (hsa _)]
      _ = |Real.sqrt (a (T.elemOf k)) * OneDimProj.qbar T.elemOf S (fun k => q k 0) (T.elemOf k) -
            β (T.elemOf k) * (∑ j, β j * (Real.sqrt (a j) *
              OneDimProj.qbar T.elemOf S (fun k => q k 0) j)) / ∑ j, β j ^ 2| := by rw [key]
      _ ≤ M * Φ β (T.elemOf k) := bound _ M hzz _
      _ ≤ L * M := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hL _) hM0

/-- The stability constant itself: `Λ_{∞,𝒬}(W) = max_e Φ_e(b)`. -/
theorem gradStab_wElem (f : ℝ → ℝ) (yl yr : ℝ) {θ0 : ℝ} (hθ : 0 < θ0)
    (ha : ∀ e, 0 < a e) :
    (T.disc f yl yr (fun _ => θ0)).gradStab (wElem T a) = ⨆ e, Φ (bElem T a) e := by
  unfold Discretization.gradStab
  apply IsLeast.csInf_eq
  refine ⟨⟨?_, (gradStabBound_wElem_iff f yl yr hθ ha _).2 fun e =>
    le_ciSup (f := fun e => Φ (bElem T a) e) (Finite.bddAbove_range _) e⟩, ?_⟩
  · exact le_trans (Φ_nonneg (bElem_pos ha) 0)
      (le_ciSup (f := fun e => Φ (bElem T a) e) (Finite.bddAbove_range _) 0)
  · rintro L ⟨-, hL⟩
    exact ciSup_le ((gradStabBound_wElem_iff f yl yr hθ ha L).1 hL)

end Formula


/-! ### The limit `Λ*` -/

/-- The weights `W*_k = (ω_k / θ_k) ℰ''` do not depend on the solution, since `ℰ'' = 2`. -/
lemma wStar_eq (xs : (sDisc T).Var) :
    (sDisc T).wStar K2 xs = wElem T (fun e => T.len e * (2 * ((T.K : ℝ) + 1))) := by
  funext k v
  unfold Discretization.wStar wElem
  rw [hess_energy_K2, sDisc_ω, show (sDisc T).θ k = 1 / (2 * ((T.K : ℝ) + 1)) from rfl]
  field_simp

lemma sDisc_eq : sDisc T = T.disc (fun _ => 0) 0 1 (fun _ => 1 / (2 * ((T.K : ℝ) + 1))) := rfl

/-- `Φ_e(√|·|)` on the mesh of Section `s:sharp`. -/
lemma Φ_sqrt_len (hT : IsSharpMesh T ℓ) (e : Fin (T.K + 1)) :
    Φ (fun j => Real.sqrt (T.len j)) e =
      1 - T.len e + Real.sqrt (T.len e) * ((∑ j, Real.sqrt (T.len j)) - Real.sqrt (T.len e)) := by
  unfold Φ
  simp only [Real.sq_sqrt (T.len_pos _).le, hT.sum_len, div_one]

lemma sum_sqrt_len (hT : IsSharpMesh T ℓ) :
    ∑ j, Real.sqrt (T.len j) = Real.sqrt ℓ + T.K * Real.sqrt ((1 - ℓ) / T.K) := by
  rw [Fin.sum_univ_succ, hT.len_zero]
  have : ∀ i : Fin T.K, Real.sqrt (T.len i.succ) = Real.sqrt ((1 - ℓ) / T.K) := fun i => by
    rw [hT.len_ne_zero _ (Fin.succ_ne_zero i)]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The value `Λ* = 1 - ℓ + √(Kℓ(1 - ℓ))`. -/
def lamS (T : Mesh1) (ℓ : ℝ) : ℝ := 1 - ℓ + Real.sqrt (T.K * ℓ * (1 - ℓ))

/-- `Φ_e(√|·|) ≤ Λ*`, with equality at the first element. -/
lemma Φ_sqrt_len_facts (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) (hKℓ : 8 ≤ T.K * ℓ) :
    (∀ e, Φ (fun j => Real.sqrt (T.len j)) e ≤ lamS T ℓ) ∧
      Φ (fun j => Real.sqrt (T.len j)) 0 = lamS T ℓ ∧ 5 / 2 ≤ lamS T ℓ := by
  have hK1 : (1 : ℝ) ≤ T.K := by exact_mod_cast hT.one_le
  have hℓ0 := hT.ℓ_pos
  have hK0 : (0 : ℝ) < T.K := by linarith
  -- the value at the first element
  have hΦ0 : Φ (fun j => Real.sqrt (T.len j)) 0 = lamS T ℓ := by
    rw [Φ_sqrt_len hT, sum_sqrt_len hT, hT.len_zero, lamS]
    have e : Real.sqrt ℓ * (T.K * Real.sqrt ((1 - ℓ) / T.K)) = Real.sqrt (T.K * ℓ * (1 - ℓ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt ℓ * (T.K * Real.sqrt ((1 - ℓ) / T.K)))]
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt hℓ0.le, Real.sq_sqrt (by
        exact div_nonneg (by linarith) hK0.le)]
      field_simp
    rw [show Real.sqrt ℓ + ↑T.K * Real.sqrt ((1 - ℓ) / ↑T.K) - Real.sqrt ℓ =
      ↑T.K * Real.sqrt ((1 - ℓ) / ↑T.K) by ring, e]
  -- the other elements give at most `2 + 1/2`, the first at least `5/2`
  have hbig : 5 / 2 ≤ lamS T ℓ := by
    have : 2 ≤ Real.sqrt (T.K * ℓ * (1 - ℓ)) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [lamS]
    linarith
  have hsmall : ∀ e : Fin (T.K + 1), e ≠ 0 → Φ (fun j => Real.sqrt (T.len j)) e ≤ 5 / 2 := by
    intro e he
    rw [Φ_sqrt_len hT, sum_sqrt_len hT, hT.len_ne_zero e he]
    obtain ⟨h, hh⟩ : ∃ h, h = (1 - ℓ) / T.K := ⟨_, rfl⟩
    rw [← hh]
    have hh0 : 0 < h := by rw [hh]; exact div_pos (by linarith) hK0
    have hhK : T.K * h = 1 - ℓ := by rw [hh]; field_simp
    have hsh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
    have hsq : Real.sqrt h * Real.sqrt ℓ ≤ 1 / 2 := by
      rw [← Real.sqrt_mul hh0.le]
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt
      have : h ≤ 1 - ℓ := by rw [← hhK]; nlinarith
      nlinarith
    have : Real.sqrt h * (Real.sqrt ℓ + T.K * Real.sqrt h - Real.sqrt h) =
        Real.sqrt h * Real.sqrt ℓ + (T.K - 1) * h := by linear_combination ((T.K : ℝ) - 1) * hsh
    rw [this]
    nlinarith
  refine ⟨fun e => ?_, hΦ0, hbig⟩
  by_cases he : e = 0
  · rw [he, hΦ0]
  · exact (hsmall e he).trans hbig

/-- **`Λ* = 1 - ℓ + √(Kℓ(1 - ℓ))`** (Theorem `t:sharp` (a)), for `Kℓ ≥ 8` and `ℓ ≤ 1/2`. -/
theorem lamStar_eq (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) (hKℓ : 8 ≤ T.K * ℓ)
    (xs : (sDisc T).Var) :
    (sDisc T).gradStab ((sDisc T).wStar K2 xs) = lamS T ℓ := by
  have hn : (0 : ℝ) < 2 * ((T.K : ℝ) + 1) := by positivity
  have hθ : (0 : ℝ) < 1 / (2 * ((T.K : ℝ) + 1)) := by positivity
  have ha : ∀ e, 0 < T.len e * (2 * ((T.K : ℝ) + 1)) := fun e => mul_pos (T.len_pos e) hn
  rw [wStar_eq]
  refine (gradStab_wElem (T := T) (fun _ => 0) 0 1 hθ ha).trans ?_
  -- `b_e = c √|e|`
  have hb : bElem T (fun e => T.len e * (2 * ((T.K : ℝ) + 1))) =
      fun j => (1 / Real.sqrt (2 * ((T.K : ℝ) + 1))) * Real.sqrt (T.len j) := by
    funext j
    unfold bElem
    rw [Real.sqrt_mul (T.len_pos j).le]
    have h1 := Real.sqrt_pos.2 (T.len_pos j)
    have h2 := Real.sqrt_pos.2 hn
    have h3 := Real.sq_sqrt (T.len_pos j).le
    field_simp
    rw [h3]
  have hsl : ∀ j, 0 < Real.sqrt (T.len j) := fun j => Real.sqrt_pos.2 (T.len_pos j)
  rw [hb]
  simp only [Φ_smul hsl (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 * ((T.K : ℝ) + 1)))]
  obtain ⟨hle, h0, -⟩ := Φ_sqrt_len_facts hT hℓ hKℓ
  apply le_antisymm
  · exact ciSup_le hle
  · rw [← h0]
    exact le_ciSup (f := fun e => Φ (fun j => Real.sqrt (T.len j)) e) (Finite.bddAbove_range _) 0

end Sharp

end IPM
