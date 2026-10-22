module

public import Formal.SharpMesh
public import Formal.CentralBasics
public import Formal.Variational

/-!
# The central path of the family of Section `s:sharp`

At a central point the slack of every node solves `1/μ_e = 1/ρ + 1/(2s)`, `ρ = s - ζ_e²`, with the
parameter `μ_e = μ θ_k / ω_k = μ / ((K + 1)|e|)` of the element `e` of the node, and the fluxes `ζ_e
/ (ρ_e |e|)` of the elements are all equal. From these: the weights of the stability constant along
the path are constant on the elements and within the factors `4/3` and `5/2` of `1/μ_e`, so that
`(8/15) Λ* ≤ Λ_∞(u(μ)) ≤ 1 + (15/8) Λ*`; and the gradient of the first element stays below `1` by `δ
= μ₀ / (19 + 12 μ₀)` at `μ₀` (the drift, Lemma `l:sharppath` (c)), while it is at least `1 - (9/4)
μ` at every `μ` (Lemma `l:sharppath` (b)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology Set

namespace IPM

namespace Sharp

variable {T : Mesh1} {ℓ : ℝ}

/-! ### The slack equation -/

/-- The scalar consequences of `1/μ' = 1/ρ + 1/(2(ρ + ζ²))`. -/
lemma slackEq_facts {μ' ρ ζ : ℝ} (hμ : 0 < μ') (hρ : 0 < ρ)
    (h : 1 / μ' = 1 / ρ + 1 / (2 * (ρ + ζ ^ 2))) :
    (ρ - μ') * (2 * ρ + 2 * ζ ^ 2) = μ' * ρ ∧ μ' < ρ ∧ ρ ≤ 3 / 2 * μ' ∧
      μ' / (2 * μ' + 2 * ζ ^ 2) ≤ ρ / μ' - 1 ∧ ρ / μ' - 1 ≤ μ' / (μ' + 2 * ζ ^ 2) := by
  have hs : 0 < ρ + ζ ^ 2 := by positivity
  have key : (ρ - μ') * (2 * ρ + 2 * ζ ^ 2) = μ' * ρ := by
    field_simp at h
    nlinarith [h]
  have hlt : μ' < ρ := by
    by_contra hle
    push Not at hle
    have : (ρ - μ') * (2 * ρ + 2 * ζ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    nlinarith [mul_pos hμ hρ]
  have hle : ρ ≤ 3 / 2 * μ' := by nlinarith [sq_nonneg ζ, mul_nonneg (sub_nonneg.2 hlt.le) (sq_nonneg ζ)]
  refine ⟨key, hlt, hle, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * μ' + 2 * ζ ^ 2)]
    rw [show (ρ / μ' - 1) * (2 * μ' + 2 * ζ ^ 2) = (ρ - μ') * (2 * μ' + 2 * ζ ^ 2) / μ' by
      field_simp]
    rw [le_div_iff₀ hμ]
    nlinarith [mul_nonneg (sub_nonneg.2 hlt.le) (sq_nonneg ζ), sq_nonneg ζ]
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < μ' + 2 * ζ ^ 2)]
    rw [show (ρ / μ' - 1) * (μ' + 2 * ζ ^ 2) = (ρ - μ') * (μ' + 2 * ζ ^ 2) / μ' by field_simp]
    rw [div_le_iff₀ hμ]
    nlinarith [sq_nonneg (ρ - μ')]

/-- The slack equation has at most one solution `ρ > 0`. -/
lemma slackEq_unique {μ' ρ₁ ρ₂ ζ : ℝ} (h₁0 : 0 < ρ₁) (h₂0 : 0 < ρ₂)
    (h₁ : 1 / μ' = 1 / ρ₁ + 1 / (2 * (ρ₁ + ζ ^ 2)))
    (h₂ : 1 / μ' = 1 / ρ₂ + 1 / (2 * (ρ₂ + ζ ^ 2))) : ρ₁ = ρ₂ := by
  have anti : ∀ a b : ℝ, 0 < a → a < b →
      1 / b + 1 / (2 * (b + ζ ^ 2)) < 1 / a + 1 / (2 * (a + ζ ^ 2)) := fun a b ha hab => by
    have hb : 0 < b := ha.trans hab
    have : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
    have : 1 / (2 * (b + ζ ^ 2)) ≤ 1 / (2 * (a + ζ ^ 2)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith
  rcases lt_trichotomy ρ₁ ρ₂ with h | h | h
  · have := anti _ _ h₁0 h; linarith
  · exact h
  · have := anti _ _ h₂0 h; linarith

/-- The Schur complement at a central slack is within `4/3` and `5/2` of `1/μ'`. -/
lemma schur_bounds {μ' ρ ζ : ℝ} (hμ : 0 < μ') (hρ : 0 < ρ)
    (h : 1 / μ' = 1 / ρ + 1 / (2 * (ρ + ζ ^ 2))) :
    4 / 3 ≤ μ' * (2 / ρ + 4 * ζ ^ 2 / (ρ ^ 2 + 2 * (ρ + ζ ^ 2) ^ 2)) ∧
      μ' * (2 / ρ + 4 * ζ ^ 2 / (ρ ^ 2 + 2 * (ρ + ζ ^ 2) ^ 2)) ≤ 5 / 2 := by
  obtain ⟨-, hlt, hle, -, -⟩ := slackEq_facts hμ hρ h
  have h1 : 4 / 3 ≤ μ' * (2 / ρ) := by
    rw [mul_div_assoc', le_div_iff₀ hρ]; linarith
  have h2 : μ' * (2 / ρ) ≤ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hρ]; linarith
  have h3 : 0 ≤ μ' * (4 * ζ ^ 2 / (ρ ^ 2 + 2 * (ρ + ζ ^ 2) ^ 2)) := by positivity
  have h4 : μ' * (4 * ζ ^ 2 / (ρ ^ 2 + 2 * (ρ + ζ ^ 2) ^ 2)) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (μ' - ζ ^ 2), sq_nonneg ζ, mul_pos hμ hρ, sq_nonneg ρ,
      mul_nonneg hμ.le (sq_nonneg ζ), mul_nonneg (sub_nonneg.2 hlt.le) (sq_nonneg ζ)]
  constructor <;> rw [mul_add] <;> linarith

/-! ### The first-order conditions at a central point -/

lemma θu_apply (e : Fin (T.K + 1)) : θu T e = 1 / (2 * ((T.K : ℝ) + 1)) := rfl

/-- The first node `2e` of the element `e`. -/
def node0 (T : Mesh1) (e : Fin (T.K + 1)) : Fin (2 * (T.K + 1)) := ⟨2 * e, by omega⟩

lemma elemOf_node0 (e : Fin (T.K + 1)) : T.elemOf (node0 T e) = e := T.elemOf_two_mul e

/-- The parameter `μ_e = μ / ((K + 1)|e|)`. -/
def μE (T : Mesh1) (μ : ℝ) (e : Fin (T.K + 1)) : ℝ := μ / ((T.K + 1) * T.len e)

/-- The slack gap `ρ_k = s_k - ζ_{e(k)}²` at the node `k`. -/
def rhoN (T : Mesh1) (x : (sDisc T).Var) (k : Fin (2 * (T.K + 1))) : ℝ :=
  x.2 k - grd T x (T.elemOf k) ^ 2

lemma μE_pos {μ : ℝ} (hμ : 0 < μ) (e : Fin (T.K + 1)) : 0 < μE T μ e :=
  div_pos hμ (mul_pos (by positivity) (T.len_pos e))

lemma interior_iff {x : (sDisc T).Var} :
    (sProg T).Interior x ↔ ∀ k, grd T x (T.elemOf k) ^ 2 < x.2 k := by
  constructor
  · intro h k
    have := h k
    rw [sProg_u] at this
    change _ ∈ interior K2 at this
    rw [interior_K2, stq_mem_U2] at this
    simpa using this
  · intro h k
    rw [sProg_u]
    change _ ∈ interior K2
    rw [interior_K2, stq_mem_U2]
    simpa using h k

lemma inner_gradient_u {x : (sDisc T).Var} (hx : (sProg T).Interior x) (k : Fin (2 * (T.K + 1)))
    (a σ : ℝ) :
    inner ℝ (gradient F2 ((sProg T).u x k)) (stq a 0 (EuclideanSpace.single 0 σ)) =
      -((a - 2 * grd T x (T.elemOf k) * σ) / rhoN T x k) - a / (2 * x.2 k) := by
  rw [sProg_u, inner_gradient_F2_stq (by simpa using (interior_iff.1 hx) k)]
  simp [rhoN]

/-- The slack equation at every node of a central point. -/
lemma central_slack {μ : ℝ} (hμ : 0 < μ) {x : (sDisc T).Var} (hx : (sProg T).IsCentral μ x)
    (k : Fin (2 * (T.K + 1))) :
    0 < rhoN T x k ∧ 1 / μE T μ (T.elemOf k) = 1 / rhoN T x k + 1 / (2 * x.2 k) := by
  have hint := hx.1
  have hρ : 0 < rhoN T x k := by have := (interior_iff.1 hint) k; unfold rhoN; linarith
  refine ⟨hρ, ?_⟩
  have h0 := hx.gradPhi_eq_zero (standing T) ((0 : EuclideanSpace ℝ (Fin T.K)),
    (Pi.single k (1 : ℝ) : Fin (2 * (T.K + 1)) → ℝ))
  unfold ConicProgram.gradPhi at h0
  rw [sProg_c] at h0
  have hc : ∑ j, (sDisc T).ω j * (Pi.single k (1 : ℝ) : Fin (2 * (T.K + 1)) → ℝ) j =
      (sDisc T).ω k := by simp [Pi.single_apply]
  have hG : ∀ j, (sProg T).G j ((0 : EuclideanSpace ℝ (Fin T.K)),
      (Pi.single k (1 : ℝ) : Fin (2 * (T.K + 1)) → ℝ)) =
      stq ((Pi.single k (1 : ℝ) : Fin (2 * (T.K + 1)) → ℝ) j) 0 (EuclideanSpace.single 0 0) :=
    fun j => by rw [sProg_G]; simp
  simp only [hG, inner_gradient_u hint] at h0
  rw [hc, Finset.sum_eq_single k (fun j _ hj => by simp [hj])
    (by simp)] at h0
  simp only [Pi.single_eq_same, mul_zero, sub_zero] at h0
  have hs : 0 < x.2 k := lt_of_le_of_lt (sq_nonneg _) ((interior_iff.1 hint) k)
  rw [θu_apply] at h0
  unfold μE
  have hl := T.len_pos (T.elemOf k)
  field_simp at h0 ⊢
  nlinarith [h0]

/-- The two nodes of an element carry the same slack at a central point. -/
lemma central_rho_elem {μ : ℝ} (hμ : 0 < μ) {x : (sDisc T).Var} (hx : (sProg T).IsCentral μ x)
    (k : Fin (2 * (T.K + 1))) :
    rhoN T x k = rhoN T x (node0 T (T.elemOf k)) := by
  have hk := central_slack hμ hx k
  have he := central_slack hμ hx (node0 T (T.elemOf k))
  rw [elemOf_node0] at he
  have e1 : x.2 k = rhoN T x k + grd T x (T.elemOf k) ^ 2 := by unfold rhoN; ring
  have e2 : x.2 (node0 T (T.elemOf k)) = rhoN T x (node0 T (T.elemOf k)) +
      grd T x (T.elemOf k) ^ 2 := by
    unfold rhoN; rw [elemOf_node0]; ring
  rw [e1] at hk
  rw [e2] at he
  exact slackEq_unique hk.1 he.1 hk.2 he.2

/-- The slack gap of the element `e`, read at its first node. -/
def rhoE (T : Mesh1) (x : (sDisc T).Var) (e : Fin (T.K + 1)) : ℝ := rhoN T x (node0 T e)

lemma central_slackE {μ : ℝ} (hμ : 0 < μ) {x : (sDisc T).Var} (hx : (sProg T).IsCentral μ x)
    (e : Fin (T.K + 1)) :
    0 < rhoE T x e ∧ 1 / μE T μ e = 1 / rhoE T x e + 1 / (2 * (rhoE T x e + grd T x e ^ 2)) := by
  have h := central_slack hμ hx (node0 T e)
  rw [elemOf_node0] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  unfold rhoE rhoN
  rw [elemOf_node0]
  ring_nf

/-- The fluxes `ζ_e / (ρ_e |e|)` of a central point are all equal. -/
lemma central_flux_eq {μ : ℝ} (hμ : 0 < μ) {x : (sDisc T).Var} (hx : (sProg T).IsCentral μ x)
    (e e' : Fin (T.K + 1)) :
    grd T x e / (rhoE T x e * T.len e) = grd T x e' / (rhoE T x e' * T.len e') := by
  have hint := hx.1
  -- the derivative along a field direction
  have hfield : ∀ z' : EuclideanSpace ℝ (Fin T.K),
      ∑ j, grd T x j / rhoE T x j * T.slope j z' = 0 := by
    intro z'
    have h0 := hx.gradPhi_eq_zero (standing T) (z', (0 : Fin (2 * (T.K + 1)) → ℝ))
    unfold ConicProgram.gradPhi at h0
    rw [sProg_c] at h0
    have hG : ∀ j, (sProg T).G j (z', (0 : Fin (2 * (T.K + 1)) → ℝ)) =
        stq 0 0 (EuclideanSpace.single 0 (T.slope (T.elemOf j) z')) := fun j => by
      rw [sProg_G]; simp
    simp only [hG, inner_gradient_u hint, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_div, zero_add] at h0
    have hnode : ∀ j : Fin (2 * (T.K + 1)), θu T (T.elemOf j) *
        (-((0 - 2 * grd T x (T.elemOf j) * T.slope (T.elemOf j) z') / rhoN T x j) - 0) =
        (fun e => 2 / (2 * ((T.K : ℝ) + 1)) * (grd T x e / rhoE T x e * T.slope e z'))
          (T.elemOf j) := fun j => by
      rw [central_rho_elem hμ hx j, θu_apply]
      simp only [rhoE]
      ring
    rw [Finset.sum_congr rfl fun j _ => hnode j] at h0
    beta_reduce at h0
    rw [← Finset.mul_sum] at h0
    have key : ∑ j : Fin (2 * (T.K + 1)), grd T x (T.elemOf j) / rhoE T x (T.elemOf j) *
        T.slope (T.elemOf j) z' = 2 * ∑ e, grd T x e / rhoE T x e * T.slope e z' :=
      T.sum_elemOf (fun e => grd T x e / rhoE T x e * T.slope e z')
    rw [key] at h0
    have hc : (0 : ℝ) < 2 / (2 * ((T.K : ℝ) + 1)) * 2 := by positivity
    rw [← mul_assoc] at h0
    exact (mul_eq_zero.1 h0).resolve_left hc.ne'
  -- test with `ζ' = 1_e / |e| - 1_{e'} / |e'|`
  by_cases hee : e = e'
  · rw [hee]
  let ζ' : Fin (T.K + 1) → ℝ := fun j => (if j = e then 1 / T.len e else 0) -
    (if j = e' then 1 / T.len e' else 0)
  have hζ' : ∑ j, T.len j * ζ' j = 0 := by
    simp only [ζ', mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_one_div_cancel (T.len_pos e).ne', mul_one_div_cancel (T.len_pos e').ne', sub_self]
  obtain ⟨z', hz'⟩ := T.exists_slope ζ' hζ'
  have h := hfield z'
  simp only [hz', ζ', mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  have hl := T.len_pos e
  have hl' := T.len_pos e'
  have hr := (central_slackE hμ hx e).1
  have hr' := (central_slackE hμ hx e').1
  field_simp at h ⊢
  linarith


/-! ### The stability constant along the path -/

/-- The Schur complement of the element `e` at a central point. -/
def schE (T : Mesh1) (x : (sDisc T).Var) (e : Fin (T.K + 1)) : ℝ :=
  2 / rhoE T x e + 4 * grd T x e ^ 2 / (rhoE T x e ^ 2 + 2 * (rhoE T x e + grd T x e ^ 2) ^ 2)

lemma schur_central {μ : ℝ} (hμ : 0 < μ) {x : (sDisc T).Var} (hx : (sProg T).IsCentral μ x) :
    (fun k v => schur F2 ((sProg T).u x k) v) = wElem T (schE T x) := by
  funext k v
  rw [sProg_u, schur_F2_stq (by simpa using (interior_iff.1 hx.1) k)]
  unfold wElem schE
  have hs : x.2 k = rhoE T x (T.elemOf k) + grd T x (T.elemOf k) ^ 2 := by
    rw [rhoE, ← central_rho_elem hμ hx k]; unfold rhoN; ring
  simp only [PiLp.single_apply, ite_true]
  rw [hs]
  ring_nf

lemma schE_bounds {μ : ℝ} (hμ : 0 < μ) {x : (sDisc T).Var} (hx : (sProg T).IsCentral μ x)
    (e : Fin (T.K + 1)) :
    4 / 3 ≤ μE T μ e * schE T x e ∧ μE T μ e * schE T x e ≤ 5 / 2 := by
  have h := central_slackE hμ hx e
  exact schur_bounds (μE_pos hμ e) h.1 h.2

/-- **Theorem `t:sharp` (a), along the path:** `(8/15) Λ* ≤ Λ_∞(u(μ)) ≤ 1 + (15/8) Λ*` at every
central point, in the bound form. -/
theorem stab_central (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) (hKℓ : 8 ≤ T.K * ℓ) {μ : ℝ}
    (hμ : 0 < μ) {x : (sDisc T).Var} (hx : (sProg T).IsCentral μ x) :
    (sProg T).StabBound ((sProg T).u x) (1 + 15 / 8 * lamS T ℓ) ∧
      ∀ L, (sProg T).StabBound ((sProg T).u x) L → 8 / 15 * lamS T ℓ ≤ L := by
  have hy : ∀ k, (sProg T).u x k ∈ interior K2 := hx.1
  have red := reduction_to_gradients K2 F2 3 (sDisc T) (standing T) hy
  rw [schur_central hμ hx] at red
  obtain ⟨hΦle, hΦ0, hΛ⟩ := Φ_sqrt_len_facts hT hℓ hKℓ
  have hθ : (0 : ℝ) < 1 / (2 * ((T.K : ℝ) + 1)) := by positivity
  have hw := schE_bounds hμ hx
  have hapos : ∀ e, 0 < schE T x e := fun e => by
    have h1 := (hw e).1
    have h2 := μE_pos hμ e
    by_contra hneg
    push Not at hneg
    nlinarith
  have hiff := gradStabBound_wElem_iff (T := T) (fun _ => 0) 0 1 hθ hapos
  -- `b_e` is within `√(2/5)` and `√(3/4)` of `c √|e|`, `c = (μ/(K + 1))^{1/2}`
  set c : Fin (T.K + 1) → ℝ := fun j => Real.sqrt (μ / ((T.K : ℝ) + 1)) * Real.sqrt (T.len j)
    with hc
  have hcpos : ∀ j, 0 < c j := fun j => mul_pos (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_pos.2 (T.len_pos j))
  have hb : ∀ j, Real.sqrt (2 / 5) * c j ≤ bElem T (schE T x) j ∧
      bElem T (schE T x) j ≤ Real.sqrt (3 / 4) * c j := by
    intro j
    have hl := T.len_pos j
    have hK : (0 : ℝ) < (T.K : ℝ) + 1 := by positivity
    have hbj : 0 < bElem T (schE T x) j := bElem_pos hapos j
    have hb2 : bElem T (schE T x) j ^ 2 = T.len j ^ 2 / schE T x j := by
      unfold bElem; rw [div_pow, Real.sq_sqrt (hapos j).le]
    have hc2 : c j ^ 2 = μ / ((T.K : ℝ) + 1) * T.len j := by
      rw [hc, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hl.le]
    have hμE : μE T μ j * ((T.K : ℝ) + 1) * T.len j = μ := by
      unfold μE; field_simp
    obtain ⟨w1, w2⟩ := hw j
    have e : μ / ((T.K : ℝ) + 1) * T.len j = μE T μ j * T.len j ^ 2 := by
      unfold μE; field_simp
    constructor
    · apply IPM.le_of_sq_le_sq_of_nonneg hbj.le
      rw [mul_pow, Real.sq_sqrt (by norm_num), hc2, hb2, le_div_iff₀ (hapos j), e]
      have := mul_le_mul_of_nonneg_left w2 (sq_nonneg (T.len j))
      nlinarith
    · apply IPM.le_of_sq_le_sq_of_nonneg (by positivity)
      rw [mul_pow, Real.sq_sqrt (by norm_num), hc2, hb2, div_le_iff₀ (hapos j), e]
      have := mul_le_mul_of_nonneg_left w1 (sq_nonneg (T.len j))
      nlinarith
  have hratio1 : (Real.sqrt (3 / 4) / Real.sqrt (2 / 5)) ^ 2 = 15 / 8 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hratio2 : (Real.sqrt (2 / 5) / Real.sqrt (3 / 4)) ^ 2 = 8 / 15 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hcmp := fun e => Φ_le_of_bounds hcpos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2 / 5)) hb e
  have hsl : ∀ j, 0 < Real.sqrt (T.len j) := fun j => Real.sqrt_pos.2 (T.len_pos j)
  have hΦc : ∀ e, Φ c e = Φ (fun j => Real.sqrt (T.len j)) e := fun e =>
    Φ_smul hsl (Real.sqrt_pos.2 (by positivity)) e
  constructor
  · refine red.2 _ (by positivity) ((hiff _).2 fun e => ?_)
    have := (hcmp e).1
    rw [hratio1, hΦc] at this
    nlinarith [hΦle e]
  · intro L hL
    have h1 := (hiff L).1 (red.1 L hL) 0
    have := (hcmp 0).2
    rw [hratio2, hΦc, hΦ0] at this
    linarith

/-! ### The drift at `μ₀` -/

/-- Uniqueness of the slack equation when the gradient is proportional to the slack gap. -/
lemma slackEq_unique' {μ' ρ₁ ρ₂ κ : ℝ} (hκ : 0 ≤ κ) (h₁0 : 0 < ρ₁) (h₂0 : 0 < ρ₂)
    (h₁ : 1 / μ' = 1 / ρ₁ + 1 / (2 * (ρ₁ + κ * ρ₁ ^ 2)))
    (h₂ : 1 / μ' = 1 / ρ₂ + 1 / (2 * (ρ₂ + κ * ρ₂ ^ 2))) : ρ₁ = ρ₂ := by
  have anti : ∀ a b : ℝ, 0 < a → a < b →
      1 / b + 1 / (2 * (b + κ * b ^ 2)) < 1 / a + 1 / (2 * (a + κ * a ^ 2)) := fun a b ha hab => by
    have hb : 0 < b := ha.trans hab
    have : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab.le 2
    have hk2 := mul_le_mul_of_nonneg_left hsq hκ
    have : 1 / (2 * (b + κ * b ^ 2)) ≤ 1 / (2 * (a + κ * a ^ 2)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith
  rcases lt_trichotomy ρ₁ ρ₂ with h | h | h
  · have := anti _ _ h₁0 h; linarith
  · exact h
  · have := anti _ _ h₂0 h; linarith

/-! Scalar steps of the drift. -/

lemma drift_ζ {ℓ r0 rh C : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 / 2) (hr0 : 1 < r0 ∧ r0 ≤ 3 / 2)
    (hrh : 1 < rh ∧ rh ≤ 3 / 2) (hD : C * (ℓ * r0 + (1 - ℓ) * rh) = 1) :
    2 / 3 ≤ C * r0 ∧ C * rh ≤ 6 / 5 ∧ 0 < C * rh := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = ℓ * r0 + (1 - ℓ) * rh := ⟨_, rfl⟩
  rw [← hDdef] at hD
  have hD1 : 1 ≤ D := by rw [hDdef]; nlinarith
  have hD2 : D ≤ 3 / 2 := by rw [hDdef]; nlinarith
  have hCD : C = 1 / D := by field_simp; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hCD, one_div_mul_eq_div, le_div_iff₀ (by linarith)]; nlinarith
  · rw [hCD, one_div_mul_eq_div, div_le_iff₀ (by linarith), hDdef]; nlinarith
  · rw [hCD]; exact mul_pos (by positivity) (by linarith)

lemma drift_rh {μ₀ μh rh ζh : ℝ} (hμ₀ : 0 < μ₀) (hμhb : 16 / 17 * μ₀ ≤ μh) (hζh : ζh ≤ 6 / 5)
    (hζh0 : 0 < ζh) (h : μh / (2 * μh + 2 * ζh ^ 2) ≤ rh - 1) :
    μ₀ / (2 * μ₀ + 153 / 50) ≤ rh - 1 := by
  have hμh0 : 0 < μh := lt_of_lt_of_le (by positivity) hμhb
  refine le_trans ?_ h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hz : ζh ^ 2 ≤ 36 / 25 := by nlinarith
  nlinarith

lemma drift_r0 {μ₀ μ0 r0 ζ0 : ℝ} (hμ₀ : 0 < μ₀) (hμ0 : 0 < μ0) (hμ0le : μ0 ≤ μ₀ / (8 + 5 * μ₀))
    (hζ0 : 2 / 3 ≤ ζ0) (h : r0 - 1 ≤ μ0 / (μ0 + 2 * ζ0 ^ 2)) :
    r0 - 1 ≤ 1 / 2 * (μ₀ / (2 * μ₀ + 153 / 50)) := by
  have h1 : μ0 / (μ0 + 2 * ζ0 ^ 2) ≤ 9 / 8 * μ0 := by
    rw [div_le_iff₀ (by positivity)]
    have hz : 4 / 9 ≤ ζ0 ^ 2 := by nlinarith
    nlinarith
  have h2 : 9 / 8 * (μ₀ / (8 + 5 * μ₀)) ≤ 1 / 2 * (μ₀ / (2 * μ₀ + 153 / 50)) := by
    rw [show 9 / 8 * (μ₀ / (8 + 5 * μ₀)) = 9 * μ₀ / (64 + 40 * μ₀) by field_simp; ring,
      show 1 / 2 * (μ₀ / (2 * μ₀ + 153 / 50)) = 25 * μ₀ / (100 * μ₀ + 153) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : 9 / 8 * μ0 ≤ 9 / 8 * (μ₀ / (8 + 5 * μ₀)) :=
    mul_le_mul_of_nonneg_left hμ0le (by norm_num)
  linarith

lemma drift_final {μ₀ ℓ r0 rh C : ℝ} (hμ₀ : 0 < μ₀) (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 / 2)
    (hr0 : 1 < r0 ∧ r0 ≤ 3 / 2) (hrh : 1 < rh ∧ rh ≤ 3 / 2)
    (hD : C * (ℓ * r0 + (1 - ℓ) * rh) = 1)
    (hrh1 : μ₀ / (2 * μ₀ + 153 / 50) ≤ rh - 1)
    (hr01 : r0 - 1 ≤ 1 / 2 * (μ₀ / (2 * μ₀ + 153 / 50))) :
    μ₀ / (19 + 12 * μ₀) ≤ 1 - C * r0 := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = ℓ * r0 + (1 - ℓ) * rh := ⟨_, rfl⟩
  rw [← hDdef] at hD
  have hD1 : 1 ≤ D := by rw [hDdef]; nlinarith
  have hD2 : D ≤ 3 / 2 := by rw [hDdef]; nlinarith
  have hCD : C = 1 / D := by field_simp; linarith
  have hD0 : D ≠ 0 := by positivity
  have hgap : 1 - C * r0 = (1 - ℓ) * (rh - r0) / D := by
    rw [hCD, eq_div_iff hD0, sub_mul, one_div_mul_eq_div, div_mul_cancel_of_imp (by intro h; exact absurd h hD0)]
    rw [hDdef]; ring
  rw [hgap, le_div_iff₀ (by linarith)]
  have hdiff : 1 / 2 * (μ₀ / (2 * μ₀ + 153 / 50)) ≤ rh - r0 := by linarith
  have hd0 : 0 ≤ rh - r0 := le_trans (by positivity) hdiff
  have key : μ₀ / (19 + 12 * μ₀) * (3 / 2) ≤ 1 / 2 * (1 / 2 * (μ₀ / (2 * μ₀ + 153 / 50))) := by
    rw [show μ₀ / (19 + 12 * μ₀) * (3 / 2) = 3 * μ₀ / (38 + 24 * μ₀) by field_simp; ring,
      show 1 / 2 * (1 / 2 * (μ₀ / (2 * μ₀ + 153 / 50))) = 25 * μ₀ / (200 * μ₀ + 306) by
        field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : μ₀ / (19 + 12 * μ₀) * D ≤ μ₀ / (19 + 12 * μ₀) * (3 / 2) :=
    mul_le_mul_of_nonneg_left hD2 (by positivity)
  have h4 : 1 / 2 * (rh - r0) ≤ (1 - ℓ) * (rh - r0) := mul_le_mul_of_nonneg_right (by linarith) hd0
  have h5 : 1 / 2 * (1 / 2 * (μ₀ / (2 * μ₀ + 153 / 50))) ≤ 1 / 2 * (rh - r0) :=
    mul_le_mul_of_nonneg_left hdiff (by norm_num)
  linarith

/-- **Lemma `l:sharppath` (a), (b):** at a central point the gradients are `ζ_e = C r_e`, with the
ratios `r_e = ρ_e/μ_e`: the small elements share the parameter `μ_h = μ k/((k + 1)(1 - ℓ))` and the
ratio `r_h`, both ratios lie in `(1, 3/2]` and satisfy the bounds of `slackEq_facts`, and the
boundary condition reads `C (ℓ r_0 + (1 - ℓ) r_h) = 1`. -/
lemma central_ratios (hT : IsSharpMesh T ℓ) {μ : ℝ} (hμ : 0 < μ) {x : (sDisc T).Var}
    (hx : (sProg T).IsCentral μ x) :
    ∃ C r0 rh μh : ℝ, μh = μ * T.K / (((T.K : ℝ) + 1) * (1 - ℓ)) ∧ grd T x 0 = C * r0 ∧
      (1 < r0 ∧ r0 ≤ 3 / 2) ∧ (1 < rh ∧ rh ≤ 3 / 2) ∧ C * (ℓ * r0 + (1 - ℓ) * rh) = 1 ∧
      r0 - 1 ≤ μE T μ 0 / (μE T μ 0 + 2 * (C * r0) ^ 2) ∧
      μh / (2 * μh + 2 * (C * rh) ^ 2) ≤ rh - 1 ∧ rh - 1 ≤ μh / (μh + 2 * (C * rh) ^ 2) := by
  have hℓ0 := hT.ℓ_pos
  have hℓ1 := hT.ℓ_lt_one
  have hK1 : (1 : ℝ) ≤ T.K := by exact_mod_cast hT.one_le
  have hK0 : (0 : ℝ) < T.K := by linarith
  have hsl := central_slackE hμ hx
  have hf := fun e => slackEq_facts (μE_pos hμ e) (hsl e).1 (hsl e).2
  -- the fluxes: `ζ_e = C r_e` with `r_e = ρ_e / μ'_e`
  have hμl : ∀ e, μE T μ e * T.len e = μ / ((T.K : ℝ) + 1) := fun e => by
    unfold μE; field_simp [(T.len_pos e).ne']
  obtain ⟨C, hC⟩ : ∃ C, ∀ e, grd T x e = C * (rhoE T x e / μE T μ e) := by
    refine ⟨grd T x 0 / (rhoE T x 0 * T.len 0) * (μ / ((T.K : ℝ) + 1)), fun e => ?_⟩
    have h := central_flux_eq hμ hx e 0
    have hρe := (hsl e).1
    have hμe := μE_pos hμ e (T := T)
    rw [← h, ← hμl e]
    field_simp [(T.len_pos e).ne']
  -- the parameter of the small elements
  obtain ⟨μh, hμh⟩ : ∃ μh, μh = μ * T.K / (((T.K : ℝ) + 1) * (1 - ℓ)) := ⟨_, rfl⟩
  have hsmallμ : ∀ e : Fin (T.K + 1), e ≠ 0 → μE T μ e = μh := by
    intro e he
    rw [hμh]; unfold μE
    rw [hT.len_ne_zero e he]
    have : (1 : ℝ) - ℓ ≠ 0 := by linarith
    field_simp
  have hμh0 : 0 < μh := by rw [hμh]; exact div_pos (by positivity) (by nlinarith)
  -- the small elements share one gap
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : Fin (T.K + 1), e₁ = ⟨1, by have := hT.one_le; omega⟩ := ⟨_, rfl⟩
  have he₁0 : e₁ ≠ 0 := by rw [he₁]; intro h; have := congrArg Fin.val h; simp at this
  have hq : ∀ e : Fin (T.K + 1), e ≠ 0 →
      grd T x e ^ 2 = C ^ 2 / μh ^ 2 * rhoE T x e ^ 2 := fun e he => by
    rw [hC e, hsmallμ e he]; ring
  have hsame : ∀ e : Fin (T.K + 1), e ≠ 0 → rhoE T x e = rhoE T x e₁ := by
    intro e he
    have h1 := (hsl e).2
    have h2 := (hsl e₁).2
    rw [hsmallμ e he, hq e he] at h1
    rw [hsmallμ e₁ he₁0, hq e₁ he₁0] at h2
    exact slackEq_unique' (by positivity) (hsl e).1 (hsl e₁).1 h1 h2
  -- the ratios
  obtain ⟨r0, hr0⟩ : ∃ r, r = rhoE T x 0 / μE T μ 0 := ⟨_, rfl⟩
  obtain ⟨rh, hrh⟩ : ∃ r, r = rhoE T x e₁ / μh := ⟨_, rfl⟩
  have hμ0pos := μE_pos hμ 0 (T := T)
  have hr0b : 1 < r0 ∧ r0 ≤ 3 / 2 := by
    obtain ⟨-, a, b, -, -⟩ := hf 0
    rw [hr0]
    exact ⟨(one_lt_div hμ0pos).2 a, (div_le_iff₀ hμ0pos).2 (by linarith)⟩
  have hrhb : 1 < rh ∧ rh ≤ 3 / 2 := by
    obtain ⟨-, a, b, -, -⟩ := hf e₁
    rw [hsmallμ e₁ he₁0] at a b
    rw [hrh]
    exact ⟨(one_lt_div hμh0).2 a, (div_le_iff₀ hμh0).2 (by linarith)⟩
  have hg0 : grd T x 0 = C * r0 := by rw [hC 0, hr0]
  have hgh : ∀ e : Fin (T.K + 1), e ≠ 0 → grd T x e = C * rh := fun e he => by
    rw [hC e, hsame e he, hsmallμ e he, hrh]
  -- the constraint `∑ |e| ζ_e = 1` reads `C (ℓ r0 + (1 - ℓ) rh) = 1`
  have hsum := sum_len_grd x
  rw [Fin.sum_univ_succ, hT.len_zero, hg0] at hsum
  have hterm : ∀ i : Fin T.K, T.len i.succ * grd T x i.succ = (1 - ℓ) / T.K * (C * rh) :=
    fun i => by rw [hT.len_ne_zero _ (Fin.succ_ne_zero i), hgh _ (Fin.succ_ne_zero i)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hD : C * (ℓ * r0 + (1 - ℓ) * rh) = 1 := by
    have : (T.K : ℝ) * ((1 - ℓ) / T.K * (C * rh)) = (1 - ℓ) * (C * rh) := by field_simp
    rw [this] at hsum
    linarith
  refine ⟨C, r0, rh, μh, hμh, hg0, hr0b, hrhb, hD, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, b⟩ := hf 0
    rwa [← hr0, hg0] at b
  · obtain ⟨-, -, -, a, -⟩ := hf e₁
    rwa [hsmallμ e₁ he₁0, hgh e₁ he₁0, ← hrh] at a
  · obtain ⟨-, -, -, -, b⟩ := hf e₁
    rwa [hsmallμ e₁ he₁0, hgh e₁ he₁0, ← hrh] at b

/-- **Lemma `l:sharppath` (c), the drift:** at `μ₀`, the gradient of the first element is below `1`
by `δ = μ₀ / (19 + 12 μ₀)` or more. -/
theorem drift (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hKℓ : 8 + 5 * μ₀ ≤ T.K * ℓ) {x : (sDisc T).Var} (hx : (sProg T).IsCentral μ₀ x) :
    μ₀ / (19 + 12 * μ₀) ≤ 1 - grd T x 0 := by
  have hℓ0 := hT.ℓ_pos
  have hℓ1 := hT.ℓ_lt_one
  have hK1 : (1 : ℝ) ≤ T.K := by exact_mod_cast hT.one_le
  have hK16 : (16 : ℝ) ≤ T.K := by nlinarith
  have hK0 : (0 : ℝ) < T.K := by linarith
  obtain ⟨C, r0, rh, μh, hμh, hg0, hr0b, hrhb, hD, hr0up, hrhlo, -⟩ := central_ratios hT hμ₀ hx
  obtain ⟨hζ0, hζh, hζh0⟩ := drift_ζ hℓ0 hℓ hr0b hrhb hD
  -- `μ_h ≥ (16/17) μ₀`
  have hμhb : 16 / 17 * μ₀ ≤ μh := by
    rw [hμh, le_div_iff₀ (by nlinarith)]
    nlinarith
  have hrh1 : μ₀ / (2 * μ₀ + 153 / 50) ≤ rh - 1 := drift_rh hμ₀ hμhb hζh hζh0 hrhlo
  have hr01 : r0 - 1 ≤ 1 / 2 * (μ₀ / (2 * μ₀ + 153 / 50)) := by
    have hμ0le : μE T μ₀ 0 ≤ μ₀ / (8 + 5 * μ₀) := by
      unfold μE
      rw [hT.len_zero, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact drift_r0 hμ₀ (μE_pos hμ₀ 0) hμ0le hζ0 hr0up
  rw [hg0]
  exact drift_final hμ₀ hℓ0 hℓ hr0b hrhb hD hrh1 hr01

/-- **Lemma `l:sharppath` (b), the end of the path:** at every central point the gradient of the
first element is at least `1 - (9/4) μ`. The boundary condition gives `1 - ζ_0 = C (1 - ℓ)(r_h -
r_0) ≤ r_h - 1`, with `0 < C ≤ 1`, and `r_h - 1 ≤ μ_h/(2 ζ_h²) ≤ (9/4) μ`, as `ζ_h = C r_h ≥ 2/3`
and `μ_h ≤ 2μ`. -/
theorem grd_central_ge (hT : IsSharpMesh T ℓ) (hℓ : ℓ ≤ 1 / 2) {μ : ℝ} (hμ : 0 < μ)
    {x : (sDisc T).Var} (hx : (sProg T).IsCentral μ x) : 1 - 9 / 4 * μ ≤ grd T x 0 := by
  have hℓ0 := hT.ℓ_pos
  have hK1 : (1 : ℝ) ≤ T.K := by exact_mod_cast hT.one_le
  have hK0 : (0 : ℝ) < T.K := by linarith
  obtain ⟨C, r0, rh, μh, hμh, hg0, hr0b, hrhb, hD, -, -, hrhup⟩ := central_ratios hT hμ hx
  obtain ⟨D, hDdef⟩ : ∃ D, D = ℓ * r0 + (1 - ℓ) * rh := ⟨_, rfl⟩
  have hCD : C * D = 1 := by rw [hDdef]; exact hD
  have hD1 : 1 ≤ D := by rw [hDdef]; nlinarith
  have hD2 : D ≤ 3 / 2 := by rw [hDdef]; nlinarith
  have hC0 : 0 < C := by nlinarith
  have hC1 : C ≤ 1 := by nlinarith
  have hC23 : 2 / 3 ≤ C := by nlinarith
  -- `ζ_h = C r_h ≥ 2/3`
  have hζh : 2 / 3 ≤ C * rh := by nlinarith [mul_le_mul_of_nonneg_left hrhb.1.le hC0.le]
  have hζ2 : 4 / 9 ≤ (C * rh) ^ 2 := by nlinarith
  -- `μ_h ≤ 2 μ`
  have hden : 0 < ((T.K : ℝ) + 1) * (1 - ℓ) := mul_pos (by positivity) (by linarith)
  have hμh0 : 0 < μh := by rw [hμh]; exact div_pos (by positivity) hden
  have hμh2 : μh ≤ 2 * μ := by
    rw [hμh, div_le_iff₀ hden]
    nlinarith [mul_nonneg hμ.le (sub_nonneg.2 hℓ),
      mul_nonneg (mul_nonneg hμ.le (sub_nonneg.2 hℓ)) hK0.le]
  -- `r_h - 1 ≤ (9/4) μ`
  have hrh : rh - 1 ≤ 9 / 4 * μ := by
    refine hrhup.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hζ2 hμ.le, mul_pos hμ hμh0]
  -- `1 - ζ_0 = C (1 - ℓ)(r_h - r_0) ≤ r_h - 1`
  have e : 1 - C * r0 = C * (1 - ℓ) * (rh - r0) := by linear_combination (-1 : ℝ) * hD
  have key : C * (1 - ℓ) * (rh - r0) ≤ rh - 1 := by
    rcases le_total r0 rh with h | h
    · have h1 : C * (1 - ℓ) ≤ 1 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h)
      linarith
    · have : C * (1 - ℓ) * (rh - r0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)
      linarith
  rw [hg0]
  linarith

end Sharp

end IPM
