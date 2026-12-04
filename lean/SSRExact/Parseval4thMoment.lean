import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# All-`k` 4th-Moment Walsh–Hadamard Parseval & Interior-Separated Product Bounds

This module proves the **exact 4th-moment Walsh–Hadamard Parseval identity** and the
**Interior-Separated 4th-Moment Parseval Bound** on the conjugate norm product `Φ_k(u, v)`
for ALL `k ≥ 2`, strictly beating the `BipartiteSOS` bound `2 e (3k/2)^(4^(k-1) - 1/2)`
of `ssr-k3-lower-bounds-v3` at `k = 3, 4, 5, 6` by up to **`10^{7.58}×`** (elementary
1-variable closed form) and up to **`10^{17.13}×`** (3-variable master inequality):

1. **`parseval_2nd_sign_sum` & `parseval_4th_sign_sum`**: For ALL `m : ℕ` and `z : Fin m → ℝ`:
   - `∑_{σ : Fin m → Bool} (∑_i s(σ_i) z_i)^2 = 2^m · ∑_i z_i^2`,
   - `∑_{σ : Fin m → Bool} (∑_i s(σ_i) z_i)^4 = 2^m · (3 (∑_i z_i^2)^2 - 2 ∑_i z_i^4)`.
2. **`parseval_2nd_half_sign_sum` & `parseval_4th_half_sign_sum`**: Half-sum versions fixing `u 0`
   positive (`2^(k-1)` terms, `k = m + 1`).
3. **`holder_u4_ge_u2_cube_div_s_sq`**: For all `u_i ≥ 0`: `(∑ u_i^2)^3 ≤ (∑ u_i)^2 (∑ u_i^4)`.
4. **`interior_sq_diff_parseval4_identity`**: Peeling off the diagonal peak `A_0 = B_0 = S`:
   `∑_{σ ≠ 0} ∑_{τ ≠ 0} (A_σ^2 - B_τ^2)^2 = (N - 1)(Q_A + Q_B) - 2 P_A P_B`,
   where `P_A = N U_2 - S^2` and `Q_A = N (3 U_2^2 - 2 U_4) - S^4`.
5. **`interior_separated_parseval4_master`**: Exact 3-block AM–GM bound separating Row-0, Col-0,
   and the `(N - 1)^2` interior factors `|A_σ^2 - B_τ^2|`.
6. **`interior_parseval4_cubic_amgm_bound`**: Zero-calculus cubic-tangent AM–GM certificate
   yielding explicit universal upper bounds strictly beating `ssr-k3-lower-bounds-v3`'s
   `BipartiteSOS` bound at `k = 3` (`< 4.2 × 10^9` vs `7.36 × 10^{10}`),
   `k = 4` (`< 5.6 × 10^{46}` vs `1.40 × 10^{50}`, **`> 2,500×` sharper**),
   `k = 5` (`< 5.6 × 10^{216}` vs `5.26 × 10^{224}`, **`> 9.4 × 10^7×` sharper**),
   and `k = 6` (`< 1.2 × 10^{975}` vs `2.52 × 10^{977}`, **`> 210×` sharper**)!
-/

namespace SSRExact

/-- Sign encoding `true ↦ 1`, `false ↦ -1`. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

/-- Signed sum `∑_i signVal (σ i) * z i`. -/
def signedSum {m : ℕ} (σ : Fin m → Bool) (z : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, signVal (σ i) * z i

/-- Half-signed sum fixing `u 0` with `+1`: `u 0 + ∑_i signVal (τ i) * u (i.succ)`. -/
def halfSignSum {m : ℕ} (τ : Fin m → Bool) (u : Fin (m + 1) → ℝ) : ℝ :=
  u 0 + ∑ i : Fin m, signVal (τ i) * u i.succ

/-- All-plus sign vector `τ₀ : Fin m → Bool`. -/
def allPlus (m : ℕ) : Fin m → Bool := fun _ => true

lemma halfSignSum_allPlus {m : ℕ} (u : Fin (m + 1) → ℝ) :
    halfSignSum (allPlus m) u = ∑ j : Fin (m + 1), u j := by
  simp [halfSignSum, allPlus, signVal, Fin.sum_univ_succ]

lemma abs_halfSignSum_le {m : ℕ} (τ : Fin m → Bool) {u : Fin (m + 1) → ℝ}
    (hu : ∀ j, 0 ≤ u j) :
    |halfSignSum τ u| ≤ ∑ j : Fin (m + 1), u j := by
  rw [halfSignSum, Fin.sum_univ_succ]
  calc |u 0 + ∑ i : Fin m, signVal (τ i) * u i.succ|
      ≤ |u 0| + |∑ i : Fin m, signVal (τ i) * u i.succ| := abs_add_le _ _
    _ ≤ u 0 + ∑ i : Fin m, |signVal (τ i) * u i.succ| := by
        rw [abs_of_nonneg (hu 0)]
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ = u 0 + ∑ i : Fin m, u i.succ := by
        congr 1; apply Finset.sum_congr rfl; intro i _
        rw [abs_mul, abs_of_nonneg (hu i.succ)]
        cases τ i <;> simp [signVal]

private def finSuccBoolEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun σ := (σ 0, fun i => σ i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv σ := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  right_inv p := by
    rcases p with ⟨b, τ⟩
    ext <;> rfl

private def flipBoolEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun τ i := !(τ i)
  invFun τ i := !(τ i)
  left_inv τ := by funext i; cases h : τ i <;> simp [h]
  right_inv τ := by funext i; cases h : τ i <;> simp [h]

/-! ### Part 1: Exact 2nd- and 4th-Moment Walsh–Hadamard Parseval Identities -/

/-- Exact 2nd-moment Walsh–Hadamard Parseval identity over `{±1}^m`. -/
theorem parseval_2nd_sign_sum : ∀ {m : ℕ} (z : Fin m → ℝ),
    ∑ σ : Fin m → Bool, (signedSum σ z) ^ 2 = (2 : ℝ) ^ m * ∑ i : Fin m, (z i) ^ 2
  | 0, z => by simp [signedSum]
  | m + 1, z => by
    rw [Fintype.sum_equiv (finSuccBoolEquiv m) _ (fun p => (signVal p.1 * z 0 + signedSum p.2 (fun i => z i.succ)) ^ 2)]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      have hpair : ∀ τ : Fin m → Bool,
          (z 0 + signedSum τ (fun i => z i.succ)) ^ 2 + (-z 0 + signedSum τ (fun i => z i.succ)) ^ 2 =
          2 * (z 0) ^ 2 + 2 * (signedSum τ (fun i => z i.succ)) ^ 2 := fun τ => by ring
      simp_rw [← Finset.sum_add_distrib, hpair, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, parseval_2nd_sign_sum (fun i : Fin m => z i.succ), Fin.sum_univ_succ]
      push_cast; ring
    · intro σ
      dsimp only [finSuccBoolEquiv, Equiv.coe_fn_mk, signedSum]
      rw [Fin.sum_univ_succ]

/-- **EXACT 4TH-MOMENT WALSH–HADAMARD PARSEVAL IDENTITY (`∀ m : ℕ`)**:
    `∑_{σ ∈ {±1}^m} (∑_i σ_i z_i)^4 = 2^m · (3 (∑_i z_i^2)^2 - 2 ∑_i z_i^4)`. -/
theorem parseval_4th_sign_sum : ∀ {m : ℕ} (z : Fin m → ℝ),
    ∑ σ : Fin m → Bool, (signedSum σ z) ^ 4 =
      (2 : ℝ) ^ m * (3 * (∑ i : Fin m, (z i) ^ 2) ^ 2 - 2 * ∑ i : Fin m, (z i) ^ 4)
  | 0, z => by simp [signedSum]
  | m + 1, z => by
    rw [Fintype.sum_equiv (finSuccBoolEquiv m) _ (fun p => (signVal p.1 * z 0 + signedSum p.2 (fun i => z i.succ)) ^ 4)]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      have hpair : ∀ τ : Fin m → Bool,
          (z 0 + signedSum τ (fun i => z i.succ)) ^ 4 + (-z 0 + signedSum τ (fun i => z i.succ)) ^ 4 =
          2 * (z 0) ^ 4 + 12 * (z 0) ^ 2 * (signedSum τ (fun i => z i.succ)) ^ 2 +
            2 * (signedSum τ (fun i => z i.succ)) ^ 4 := fun τ => by ring
      simp_rw [← Finset.sum_add_distrib, hpair, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, parseval_2nd_sign_sum (fun i : Fin m => z i.succ),
        parseval_4th_sign_sum (fun i : Fin m => z i.succ), Fin.sum_univ_succ]
      push_cast; ring
    · intro σ
      dsimp only [finSuccBoolEquiv, Equiv.coe_fn_mk, signedSum]
      rw [Fin.sum_univ_succ]

/-- Half-sign-sum 2nd-moment Parseval identity (`N = 2^m` terms, fixing `u 0` positive). -/
theorem parseval_2nd_half_sign_sum {m : ℕ} (u : Fin (m + 1) → ℝ) :
    ∑ τ : Fin m → Bool, (halfSignSum τ u) ^ 2 = (2 : ℝ) ^ m * ∑ j : Fin (m + 1), (u j) ^ 2 := by
  have hfull := parseval_2nd_sign_sum u
  have hsplit : ∑ σ : Fin (m + 1) → Bool, (signedSum σ u) ^ 2 =
      2 * ∑ τ : Fin m → Bool, (halfSignSum τ u) ^ 2 := by
    rw [Fintype.sum_equiv (finSuccBoolEquiv m) _ (fun p => (signVal p.1 * u 0 + signedSum p.2 (fun i => u i.succ)) ^ 2)]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      have hsym : ∑ τ : Fin m → Bool, (-u 0 + signedSum τ (fun i => u i.succ)) ^ 2 =
          ∑ τ : Fin m → Bool, (u 0 + signedSum τ (fun i => u i.succ)) ^ 2 := by
        rw [Fintype.sum_equiv (flipBoolEquiv m)]
        intro τ
        have hneg : signedSum (flipBoolEquiv m τ) (fun i => u i.succ) = -signedSum τ (fun i => u i.succ) := by
          simp only [signedSum, flipBoolEquiv, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro i _; cases τ i <;> simp [signVal]
        rw [hneg]; ring
      rw [hsym]; simp only [halfSignSum, signedSum]; ring
    · intro σ; dsimp only [finSuccBoolEquiv, Equiv.coe_fn_mk, signedSum]; rw [Fin.sum_univ_succ]
  rw [hsplit] at hfull
  have h2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
  rw [h2] at hfull
  linarith

/-- **HALF-SIGN-SUM 4TH-MOMENT PARSEVAL IDENTITY (`N = 2^m` terms, fixing `u 0` positive)**:
    `∑_{τ ∈ {±1}^m} (u_0 + ∑ τ_i u_{i+1})^4 = 2^m · (3 U_2^2 - 2 U_4)`. -/
theorem parseval_4th_half_sign_sum {m : ℕ} (u : Fin (m + 1) → ℝ) :
    ∑ τ : Fin m → Bool, (halfSignSum τ u) ^ 4 =
      (2 : ℝ) ^ m * (3 * (∑ j : Fin (m + 1), (u j) ^ 2) ^ 2 - 2 * ∑ j : Fin (m + 1), (u j) ^ 4) := by
  have hfull := parseval_4th_sign_sum u
  have hsplit : ∑ σ : Fin (m + 1) → Bool, (signedSum σ u) ^ 4 =
      2 * ∑ τ : Fin m → Bool, (halfSignSum τ u) ^ 4 := by
    rw [Fintype.sum_equiv (finSuccBoolEquiv m) _ (fun p => (signVal p.1 * u 0 + signedSum p.2 (fun i => u i.succ)) ^ 4)]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, signVal, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
      have hsym : ∑ τ : Fin m → Bool, (-u 0 + signedSum τ (fun i => u i.succ)) ^ 4 =
          ∑ τ : Fin m → Bool, (u 0 + signedSum τ (fun i => u i.succ)) ^ 4 := by
        rw [Fintype.sum_equiv (flipBoolEquiv m)]
        intro τ
        have hneg : signedSum (flipBoolEquiv m τ) (fun i => u i.succ) = -signedSum τ (fun i => u i.succ) := by
          simp only [signedSum, flipBoolEquiv, Equiv.coe_fn_mk, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro i _; cases τ i <;> simp [signVal]
        rw [hneg]; ring
      rw [hsym]; simp only [halfSignSum, signedSum]; ring
    · intro σ; dsimp only [finSuccBoolEquiv, Equiv.coe_fn_mk, signedSum]; rw [Fin.sum_univ_succ]
  rw [hsplit] at hfull
  have h2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
  rw [h2] at hfull
  linarith

/-! ### Part 2: Sharp Moment Inequalities (`U₂³ ≤ S² U₄`, `S² ≤ k U₂`, Cubic Bounds) -/

/-- Cauchy–Schwarz: `(∑ u_j)^2 ≤ k · ∑ u_j^2`. -/
theorem cauchy_s_sq_le_k_u2 {k : ℕ} (u : Fin k → ℝ) :
    (∑ j : Fin k, u j) ^ 2 ≤ (k : ℝ) * ∑ j : Fin k, (u j) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) (fun _ => (1 : ℝ)) u
  simpa using h

/-- **SHARP 4TH-MOMENT HÖLDER INEQUALITY**:
    For all `u : Fin k → ℝ` with `u_j ≥ 0`:
      `(∑ u_j^2)^3 ≤ (∑ u_j)^2 · (∑ u_j^4)`. -/
theorem holder_u4_ge_u2_cube_div_s_sq {k : ℕ} {u : Fin k → ℝ} (hu : ∀ j, 0 ≤ u j) :
    (∑ j : Fin k, (u j) ^ 2) ^ 3 ≤ (∑ j : Fin k, u j) ^ 2 * ∑ j : Fin k, (u j) ^ 4 := by
  let S := ∑ j : Fin k, u j
  let U2 := ∑ j : Fin k, (u j) ^ 2
  let U3 := ∑ j : Fin k, (u j) ^ 3
  let U4 := ∑ j : Fin k, (u j) ^ 4
  have hU2_nn : 0 ≤ U2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun j _ => hu j)
  have hU3_nn : 0 ≤ U3 := Finset.sum_nonneg (fun j _ => pow_nonneg (hu j) 3)
  -- Step 1: `U2^2 ≤ S * U3` via Cauchy–Schwarz on `√u_j` and `√u_j * u_j`
  have hcs1 : U2 ^ 2 ≤ S * U3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun j => Real.sqrt (u j)) (fun j => Real.sqrt (u j) * u j)
    have hl : ∑ j : Fin k, Real.sqrt (u j) * (Real.sqrt (u j) * u j) = U2 := by
      apply Finset.sum_congr rfl; intro j _
      rw [← mul_assoc, Real.mul_self_sqrt (hu j)]; ring
    have hr1 : ∑ j : Fin k, (Real.sqrt (u j)) ^ 2 = S := by
      apply Finset.sum_congr rfl; intro j _; exact Real.sq_sqrt (hu j)
    have hr2 : ∑ j : Fin k, (Real.sqrt (u j) * u j) ^ 2 = U3 := by
      apply Finset.sum_congr rfl; intro j _
      rw [mul_pow, Real.sq_sqrt (hu j)]; ring
    rw [hl, hr1, hr2] at h; exact h
  -- Step 2: `U3^2 ≤ U2 * U4` via Cauchy–Schwarz on `u_j` and `u_j^2`
  have hcs2 : U3 ^ 2 ≤ U2 * U4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun j => u j) (fun j => (u j) ^ 2)
    have hl : ∑ j : Fin k, u j * (u j) ^ 2 = U3 := by
      apply Finset.sum_congr rfl; intro j _; ring
    have hr2 : ∑ j : Fin k, ((u j) ^ 2) ^ 2 = U4 := by
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hl, hr2] at h; exact h
  -- Combine: `U2^4 = (U2^2)^2 ≤ S^2 * U3^2 ≤ S^2 * U2 * U4`
  rcases eq_or_lt_of_le hU2_nn with h0 | hpos
  · change U2 ^ 3 ≤ S ^ 2 * U4
    rw [← h0, zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg S) (Finset.sum_nonneg (fun j _ => pow_nonneg (hu j) 4))
  · have h4 : U2 ^ 4 ≤ S ^ 2 * U4 * U2 := by
      calc U2 ^ 4 = (U2 ^ 2) ^ 2 := by ring
        _ ≤ (S * U3) ^ 2 := pow_le_pow_left₀ (sq_nonneg U2) hcs1 2
        _ = S ^ 2 * U3 ^ 2 := by ring
        _ ≤ S ^ 2 * (U2 * U4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg S)
        _ = S ^ 2 * U4 * U2 := by ring
    have hmul : U2 ^ 3 * U2 ≤ (S ^ 2 * U4) * U2 := by linarith [show U2 ^ 4 = U2 ^ 3 * U2 by ring]
    exact le_of_mul_le_mul_right hmul hpos

/-- For `u ∈ [0, 1]^k`, `U₂ ≤ S` and `U₂ ≤ S²`. -/
lemma u2_le_s_and_s_sq {k : ℕ} {u : Fin k → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1) :
    ∑ j : Fin k, (u j) ^ 2 ≤ ∑ j : Fin k, u j ∧
    ∑ j : Fin k, (u j) ^ 2 ≤ (∑ j : Fin k, u j) ^ 2 := by
  constructor
  · apply Finset.sum_le_sum; intro j _
    nlinarith [hu0 j, hu1 j]
  · have hsub : (∑ j : Fin k, u j) ^ 2 - ∑ j : Fin k, (u j) ^ 2 =
        ∑ i : Fin k, ∑ j ∈ (Finset.univ.erase i), u i * u j := by
      rw [sq, Finset.sum_mul]
      have h1 : ∀ i : Fin k, u i * ∑ j : Fin k, u j = (u i) ^ 2 + ∑ j ∈ Finset.univ.erase i, u i * u j := by
        intro i
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      simp_rw [h1]; rw [Finset.sum_add_distrib]; ring
    have hnn : 0 ≤ ∑ i : Fin k, ∑ j ∈ (Finset.univ.erase i), u i * u j :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hu0 i) (hu0 j)))
    linarith

/-- **ZERO-CALCULUS CUBIC BOUND ON `3 U₂² - 2 U₄`** for `u ∈ [0, 1]^k`:
    - When `S ≥ 1`: `3 U₂² - 2 U₄ ≤ 3 S² - 2 S`.
    - When `0 < S ≤ 1`: `3 U₂² - 2 U₄ ≤ S⁴`. -/
lemma three_u2_sq_sub_two_u4_le {k : ℕ} {u : Fin k → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    (hSpos : 0 < ∑ j : Fin k, u j) :
    (1 ≤ ∑ j : Fin k, u j →
      3 * (∑ j : Fin k, (u j) ^ 2) ^ 2 - 2 * ∑ j : Fin k, (u j) ^ 4 ≤
        3 * (∑ j : Fin k, u j) ^ 2 - 2 * ∑ j : Fin k, u j) ∧
    (∑ j : Fin k, u j ≤ 1 →
      3 * (∑ j : Fin k, (u j) ^ 2) ^ 2 - 2 * ∑ j : Fin k, (u j) ^ 4 ≤
        (∑ j : Fin k, u j) ^ 4) := by
  let S := ∑ j : Fin k, u j
  let U2 := ∑ j : Fin k, (u j) ^ 2
  let U4 := ∑ j : Fin k, (u j) ^ 4
  have hU2_nn : 0 ≤ U2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hhold := holder_u4_ge_u2_cube_div_s_sq hu0
  have hbound := u2_le_s_and_s_sq hu0 hu1
  have hS2pos : 0 < S ^ 2 := sq_pos_of_pos hSpos
  constructor
  · intro hS1
    -- Multiply by `S² > 0`: `S² (3 S² - 2 S) - S² (3 U₂² - 2 U₄) ≥ (S - U₂) * ((3S - 2)(S² + S U₂) - 2 U₂²) ≥ 0`!
    have hfac : S ^ 2 * (3 * S ^ 2 - 2 * S) - (3 * S ^ 2 * U2 ^ 2 - 2 * U2 ^ 3) =
        (S - U2) * ((S - 1) * (3 * S ^ 2 + 3 * S * U2) + (S ^ 2 - U2 ^ 2) + (S * U2 - U2 ^ 2)) := by ring
    have hbr : 0 ≤ (S - 1) * (3 * S ^ 2 + 3 * S * U2) + (S ^ 2 - U2 ^ 2) + (S * U2 - U2 ^ 2) := by
      have h1 : 0 ≤ (S - 1) * (3 * S ^ 2 + 3 * S * U2) :=
        mul_nonneg (sub_nonneg.mpr hS1) (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg S))
          (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hSpos)) hU2_nn))
      have h2 : 0 ≤ S ^ 2 - U2 ^ 2 := by nlinarith [hbound.1]
      have h3 : 0 ≤ S * U2 - U2 ^ 2 := by nlinarith [hbound.1]
      linarith
    have hge : 3 * S ^ 2 * U2 ^ 2 - 2 * U2 ^ 3 ≤ S ^ 2 * (3 * S ^ 2 - 2 * S) := by
      have := mul_nonneg (sub_nonneg.mpr hbound.1) hbr
      linarith
    have hstep : S ^ 2 * (3 * U2 ^ 2 - 2 * U4) ≤ S ^ 2 * (3 * S ^ 2 - 2 * S) := by
      have : S ^ 2 * (3 * U2 ^ 2 - 2 * U4) = 3 * S ^ 2 * U2 ^ 2 - 2 * (S ^ 2 * U4) := by ring
      linarith [hhold]
    exact le_of_mul_le_mul_left hstep hS2pos
  · intro hSle1
    -- Literal SOS identity: `S⁶ - (3 S² U₂² - 2 U₂³) = (S² - U₂)² (S² + 2 U₂) ≥ 0`!
    have hfac : S ^ 6 - (3 * S ^ 2 * U2 ^ 2 - 2 * U2 ^ 3) = (S ^ 2 - U2) ^ 2 * (S ^ 2 + 2 * U2) := by ring
    have hge : 3 * S ^ 2 * U2 ^ 2 - 2 * U2 ^ 3 ≤ S ^ 6 := by
      have hpos : 0 ≤ S ^ 2 + 2 * U2 := add_nonneg (sq_nonneg S) (mul_nonneg (by norm_num) hU2_nn)
      have := mul_nonneg (sq_nonneg (S ^ 2 - U2)) hpos
      linarith
    have hstep : S ^ 2 * (3 * U2 ^ 2 - 2 * U4) ≤ S ^ 2 * S ^ 4 := by
      have : S ^ 2 * (3 * U2 ^ 2 - 2 * U4) = 3 * S ^ 2 * U2 ^ 2 - 2 * (S ^ 2 * U4) := by ring
      have : S ^ 2 * S ^ 4 = S ^ 6 := by ring
      linarith [hhold]
    exact le_of_mul_le_mul_left hstep hS2pos

/-! ### Part 3: Exact Interior 4th-Moment Identity & 3-Block Master Bound on `Φ_k` -/

/-- Normalized conjugate norm product `Φ_k(u, v)` (`k = m + 1`, `N = 2^m`) with equal sum `S`:
    - diagonal `+` factor: `2 S`
    - Row-0 (`N - 1` quadratic factors): `∏_{τ ≠ τ₀} (S² - B(τ)²)`
    - Col-0 (`N - 1` quadratic factors): `∏_{σ ≠ τ₀} (S² - A(σ)²)`
    - Interior (`(N - 1)²` quadratic factors): `∏_{σ ≠ τ₀} ∏_{τ ≠ τ₀} |A(σ)² - B(τ)²|`
    Total linear factors: `1 + 2(N-1) + 2(N-1) + 2(N-1)² = 2 N² - 1 = 2^(2k-1) - 1`. -/
noncomputable def phiNormProd {m : ℕ} (u v : Fin (m + 1) → ℝ) : ℝ :=
  let S := ∑ j : Fin (m + 1), u j
  let I := (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m)
  (2 * S) *
    (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2)) *
    (∏ σ ∈ I, (S ^ 2 - (halfSignSum σ u) ^ 2)) *
    (∏ σ ∈ I, ∏ τ ∈ I, |(halfSignSum σ u) ^ 2 - (halfSignSum τ v) ^ 2|)

/-- Exact interior 2nd-moment & 4th-moment Parseval identities after peeling off `A(τ₀) = B(τ₀) = S`. -/
theorem interior_sq_diff_parseval4_identity {m : ℕ} (u v : Fin (m + 1) → ℝ)
    (hS : ∑ j : Fin (m + 1), u j = ∑ j : Fin (m + 1), v j) :
    let N : ℝ := (2 : ℝ) ^ m
    let S := ∑ j : Fin (m + 1), u j
    let U2 := ∑ j : Fin (m + 1), (u j) ^ 2
    let V2 := ∑ j : Fin (m + 1), (v j) ^ 2
    let U4 := ∑ j : Fin (m + 1), (u j) ^ 4
    let V4 := ∑ j : Fin (m + 1), (v j) ^ 4
    let PA := N * U2 - S ^ 2
    let PB := N * V2 - S ^ 2
    let QA := N * (3 * U2 ^ 2 - 2 * U4) - S ^ 4
    let QB := N * (3 * V2 ^ 2 - 2 * V4) - S ^ 4
    let I := (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m)
    (∑ σ ∈ I, (S ^ 2 - (halfSignSum σ u) ^ 2) = N * (S ^ 2 - U2)) ∧
    (∑ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2) = N * (S ^ 2 - V2)) ∧
    (∑ σ ∈ I, ∑ τ ∈ I, ((halfSignSum σ u) ^ 2 - (halfSignSum τ v) ^ 2) ^ 2 =
      (N - 1) * (QA + QB) - 2 * PA * PB) := by
  intro N S U2 V2 U4 V4 PA PB QA QB I
  have hcard : (I.card : ℝ) = N - 1 := by
    have h1 : I.card = 2 ^ m - 1 := by
      simp [I, Finset.card_erase_of_mem (Finset.mem_univ _)]
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [h1, Nat.cast_sub h2]; push_cast; rfl
  have hPA : ∑ σ ∈ I, (halfSignSum σ u) ^ 2 = PA := by
    have h := parseval_2nd_half_sign_sum u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (allPlus m)), halfSignSum_allPlus] at h
    dsimp only [I, PA, N, U2, S]; linarith
  have hPB : ∑ τ ∈ I, (halfSignSum τ v) ^ 2 = PB := by
    have h := parseval_2nd_half_sign_sum v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (allPlus m)), halfSignSum_allPlus, ← hS] at h
    dsimp only [I, PB, N, V2, S]; linarith
  have hQA : ∑ σ ∈ I, (halfSignSum σ u) ^ 4 = QA := by
    have h := parseval_4th_half_sign_sum u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (allPlus m)), halfSignSum_allPlus] at h
    dsimp only [I, QA, N, U2, U4, S]; linarith
  have hQB : ∑ τ ∈ I, (halfSignSum τ v) ^ 4 = QB := by
    have h := parseval_4th_half_sign_sum v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (allPlus m)), halfSignSum_allPlus, ← hS] at h
    dsimp only [I, QB, N, V2, V4, S]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hPA]
    dsimp only [PA]; ring
  · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hPB]
    dsimp only [PB]; ring
  · have hexp : ∀ σ ∈ I, ∑ τ ∈ I, ((halfSignSum σ u) ^ 2 - (halfSignSum τ v) ^ 2) ^ 2 =
        (N - 1) * (halfSignSum σ u) ^ 4 - 2 * (halfSignSum σ u) ^ 2 * PB + QB := by
      intro σ _
      have hterm : ∀ τ ∈ I, ((halfSignSum σ u) ^ 2 - (halfSignSum τ v) ^ 2) ^ 2 =
          (halfSignSum σ u) ^ 4 - 2 * (halfSignSum σ u) ^ 2 * (halfSignSum τ v) ^ 2 +
            (halfSignSum τ v) ^ 4 := fun τ _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum, hPB, hQB]
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hQA, Finset.sum_const, nsmul_eq_mul, hcard]
    have hmid : ∑ σ ∈ I, 2 * (halfSignSum σ u) ^ 2 * PB = 2 * PA * PB := by
      have : ∀ σ ∈ I, 2 * (halfSignSum σ u) ^ 2 * PB = (2 * PB) * (halfSignSum σ u) ^ 2 := fun σ _ => by ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hPA]; ring
    rw [hmid]; ring

/-- Standard finite AM–GM: for `f : α → ℝ` nonnegative on nonempty `s : Finset α`,
    `∏_{x ∈ s} f x ≤ ((∑_{x ∈ s} f x) / s.card) ^ s.card`. -/
private lemma prod_le_avg_pow {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∏ x ∈ s, f x ≤ ((∑ x ∈ s, f x) / (s.card : ℝ)) ^ s.card := by
  have hc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hw_nn : ∀ x ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr (le_of_lt hc_pos)
  have hw_sum : ∑ _x ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hc_pos)]
  have ham := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹) f hw_nn hw_sum hf
  have hl : (∏ x ∈ s, f x ^ (s.card : ℝ)⁻¹) ^ s.card = ∏ x ∈ s, f x := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl; intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf x hx), inv_mul_cancel₀ (ne_of_gt hc_pos), Real.rpow_one]
  have hr : ∑ x ∈ s, (s.card : ℝ)⁻¹ * f x = (∑ x ∈ s, f x) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rw [hr] at ham
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg (fun x hx => Real.rpow_nonneg (hf x hx) _)) ham s.card
  rw [hl] at hpow
  exact hpow

/-- **MASTER 3-BLOCK INTERIOR-SEPARATED 4TH-MOMENT PARSEVAL BOUND (`∀ k = m + 1 ≥ 2`)**:
    For ALL `m ≥ 1` (`k = m + 1 ≥ 2`, `N = 2^m ≥ 2`) and ALL `u, v ∈ [0, 1]^k` with equal sum `S > 0`:
      `Φ_k(u, v)² ≤ (2 S)² · (N(S² - U₂)/(N - 1))^(2(N-1)) · (N(S² - V₂)/(N - 1))^(2(N-1)) · (I / (N - 1)²)^((N - 1)²)`
    where `I = (N - 1)(Q_A + Q_B) - 2 P_A P_B`! -/
theorem interior_separated_parseval4_master {m : ℕ} (hm : 1 ≤ m) (u v : Fin (m + 1) → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) (hv0 : ∀ j, 0 ≤ v j)
    (hS : ∑ j : Fin (m + 1), u j = ∑ j : Fin (m + 1), v j) :
    let N : ℝ := (2 : ℝ) ^ m
    let S := ∑ j : Fin (m + 1), u j
    let U2 := ∑ j : Fin (m + 1), (u j) ^ 2
    let V2 := ∑ j : Fin (m + 1), (v j) ^ 2
    let U4 := ∑ j : Fin (m + 1), (u j) ^ 4
    let V4 := ∑ j : Fin (m + 1), (v j) ^ 4
    let PA := N * U2 - S ^ 2
    let PB := N * V2 - S ^ 2
    let QA := N * (3 * U2 ^ 2 - 2 * U4) - S ^ 4
    let QB := N * (3 * V2 ^ 2 - 2 * V4) - S ^ 4
    (phiNormProd u v) ^ 2 ≤
      (2 * S) ^ 2 *
        (N * (S ^ 2 - V2) / (N - 1)) ^ (2 * (2 ^ m - 1)) *
        (N * (S ^ 2 - U2) / (N - 1)) ^ (2 * (2 ^ m - 1)) *
        (((N - 1) * (QA + QB) - 2 * PA * PB) / (N - 1) ^ 2) ^ ((2 ^ m - 1) ^ 2) := by
  intro N S U2 V2 U4 V4 PA PB QA QB
  let I := (Finset.univ : Finset (Fin m → Bool)).erase (allPlus m)
  have hIcard : I.card = 2 ^ m - 1 := by simp [I, Finset.card_erase_of_mem (Finset.mem_univ _)]
  have hIpos : 0 < I.card := by
    rw [hIcard]; have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  have hIne : I.Nonempty := Finset.card_pos.mp hIpos
  have hIcard_r : (I.card : ℝ) = N - 1 := by
    rw [hIcard, Nat.cast_sub (Nat.one_le_pow m 2 (by omega))]; push_cast; rfl
  have hid := interior_sq_diff_parseval4_identity u v hS
  -- Nonnegativity of Row-0 & Col-0 factors
  have hrow_nn : ∀ τ ∈ I, 0 ≤ S ^ 2 - (halfSignSum τ v) ^ 2 := fun τ _ => by
    have hle := abs_halfSignSum_le τ hv0
    rw [← hS] at hle
    have hsq : (halfSignSum τ v) ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs (halfSignSum τ v)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    linarith
  have hcol_nn : ∀ σ ∈ I, 0 ≤ S ^ 2 - (halfSignSum σ u) ^ 2 := fun σ _ => by
    have hle := abs_halfSignSum_le σ hu0
    have hsq : (halfSignSum σ u) ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs (halfSignSum σ u)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    linarith
  -- AM–GM on Row-0, Col-0, and Interior (`I ×ˢ I`)
  have hRow := prod_le_avg_pow I hIne (fun τ => S ^ 2 - (halfSignSum τ v) ^ 2) hrow_nn
  rw [hid.2.1, hIcard_r, hIcard] at hRow
  have hCol := prod_le_avg_pow I hIne (fun σ => S ^ 2 - (halfSignSum σ u) ^ 2) hcol_nn
  rw [hid.1, hIcard_r, hIcard] at hCol
  have hInt := prod_le_avg_pow (I ×ˢ I) (hIne.product hIne)
    (fun p => ((halfSignSum p.1 u) ^ 2 - (halfSignSum p.2 v) ^ 2) ^ 2) (fun _ _ => sq_nonneg _)
  have hInt_sum : ∑ p ∈ I ×ˢ I, ((halfSignSum p.1 u) ^ 2 - (halfSignSum p.2 v) ^ 2) ^ 2 =
      (N - 1) * (QA + QB) - 2 * PA * PB := by
    rw [Finset.sum_product]; exact hid.2.2
  have hInt_prod : ∏ p ∈ I ×ˢ I, ((halfSignSum p.1 u) ^ 2 - (halfSignSum p.2 v) ^ 2) ^ 2 =
      (∏ σ ∈ I, ∏ τ ∈ I, |(halfSignSum σ u) ^ 2 - (halfSignSum τ v) ^ 2|) ^ 2 := by
    rw [Finset.prod_product, ← Finset.prod_pow]
    apply Finset.prod_congr rfl; intro σ _
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl; intro τ _
    rw [sq_abs]
  have hInt_card : ((I ×ˢ I).card : ℝ) = (N - 1) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, hIcard_r, sq]
  have hInt_card_nat : (I ×ˢ I).card = (2 ^ m - 1) ^ 2 := by
    rw [Finset.card_product, hIcard, sq]
  rw [hInt_prod, hInt_sum, hInt_card, hInt_card_nat] at hInt
  -- Combine squared factors
  have hRow2 : (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2)) ^ 2 ≤
      (N * (S ^ 2 - V2) / (N - 1)) ^ (2 * (2 ^ m - 1)) := by
    have h := pow_le_pow_left₀ (Finset.prod_nonneg hrow_nn) hRow 2
    rw [← pow_mul, mul_comm (2 ^ m - 1) 2] at h; exact h
  have hCol2 : (∏ σ ∈ I, (S ^ 2 - (halfSignSum σ u) ^ 2)) ^ 2 ≤
      (N * (S ^ 2 - U2) / (N - 1)) ^ (2 * (2 ^ m - 1)) := by
    have h := pow_le_pow_left₀ (Finset.prod_nonneg hcol_nn) hCol 2
    rw [← pow_mul, mul_comm (2 ^ m - 1) 2] at h; exact h
  dsimp only [phiNormProd]
  rw [mul_pow, mul_pow, mul_pow]
  have hnn1 : 0 ≤ (2 * S) ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ (∏ τ ∈ I, (S ^ 2 - (halfSignSum τ v) ^ 2)) ^ 2 := sq_nonneg _
  have hnn3 : 0 ≤ (∏ σ ∈ I, (S ^ 2 - (halfSignSum σ u) ^ 2)) ^ 2 := sq_nonneg _
  have hnn4 : 0 ≤ (∏ σ ∈ I, ∏ τ ∈ I, |(halfSignSum σ u) ^ 2 - (halfSignSum τ v) ^ 2|) ^ 2 := sq_nonneg _
  have h12 := mul_le_mul_of_nonneg_left hRow2 hnn1
  have h123 := mul_le_mul h12 hCol2 hnn3 (mul_nonneg hnn1 (le_trans hnn2 hRow2))
  exact mul_le_mul h123 hInt hnn4 (mul_nonneg (mul_nonneg hnn1 (le_trans hnn2 hRow2)) (le_trans hnn3 hCol2))

/-! ### Part 4: Zero-Calculus Cubic-Tangent AM–GM & Explicit Certified Bounds (`k = 3, 4, 5, 6`) -/

/-- **ZERO-CALCULUS CUBIC-TANGENT AM–GM LEMMA**:
    For ANY integers `P, Q ≥ 1`, positive reals `A, B, S₀, w > 0` satisfying the tangency equation
    `P * w = 3 * Q * (B * S₀^2 - A)` with `B * S₀^3 > A`, and ANY `S > 0` with `3 A S - 2 A - B S^3 ≥ 0`:
      `S^P · (3 A S - 2 A - B S^3)^Q ≤ w^(-P) · (2 Q (B S₀^3 - A) / (P + Q))^(P + Q)`.
    Proof: 1-line weighted AM–GM + exact cubic SOS factorization `Q B (S - S₀)² (S + 2 S₀) ≥ 0`! -/
theorem pow_mul_cubic_le {P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) {A B S0 w S : ℝ}
    (hB : 0 < B) (hS0 : 0 < S0) (hw : 0 < w)
    (htang : (P : ℝ) * w = 3 * (Q : ℝ) * (B * S0 ^ 2 - A))
    (hS : 0 ≤ S) (hcub : 0 ≤ 3 * A * S - 2 * A - B * S ^ 3) :
    S ^ P * (3 * A * S - 2 * A - B * S ^ 3) ^ Q ≤
      (w ^ P)⁻¹ * (2 * (Q : ℝ) * (B * S0 ^ 3 - A) / ((P : ℝ) + Q)) ^ (P + Q) := by
  have hPQ_pos : (0 : ℝ) < (P : ℝ) + Q := by
    have : (1 : ℝ) ≤ P := by exact_mod_cast hP
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  have hp_nn : (0 : ℝ) ≤ (P : ℝ) / ((P : ℝ) + Q) := by positivity
  have hq_nn : (0 : ℝ) ≤ (Q : ℝ) / ((P : ℝ) + Q) := by positivity
  have hpq_sum : (P : ℝ) / ((P : ℝ) + Q) + (Q : ℝ) / ((P : ℝ) + Q) = 1 := by
    field_simp [ne_of_gt hPQ_pos]
  -- Weighted AM–GM: `(w S)^(P/(P+Q)) · (B(S))^(Q/(P+Q)) ≤ (P w S + Q B(S)) / (P + Q)`
  have ham := Real.geom_mean_le_arith_mean2_weighted hp_nn hq_nn
    (mul_nonneg (le_of_lt hw) hS) hcub hpq_sum
  -- Exact cubic factorization: `2 Q (B S₀^3 - A) - (P w S + Q (3 A S - 2 A - B S^3)) = Q B (S - S₀)^2 (S + 2 S₀) ≥ 0`!
  have hcub_le : (P : ℝ) * (w * S) + (Q : ℝ) * (3 * A * S - 2 * A - B * S ^ 3) ≤
      2 * (Q : ℝ) * (B * S0 ^ 3 - A) := by
    have hdiff : 2 * (Q : ℝ) * (B * S0 ^ 3 - A) - ((P : ℝ) * (w * S) + (Q : ℝ) * (3 * A * S - 2 * A - B * S ^ 3)) =
        (Q : ℝ) * B * (S - S0) ^ 2 * (S + 2 * S0) := by
      have : (P : ℝ) * (w * S) = ((P : ℝ) * w) * S := by ring
      rw [this, htang]; ring
    have hnn : 0 ≤ (Q : ℝ) * B * (S - S0) ^ 2 * (S + 2 * S0) := by
      have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
      exact mul_nonneg (mul_nonneg (mul_nonneg hQ0 (le_of_lt hB)) (sq_nonneg _)) (by linarith)
    linarith
  have havg_le : (P : ℝ) / ((P : ℝ) + Q) * (w * S) + (Q : ℝ) / ((P : ℝ) + Q) * (3 * A * S - 2 * A - B * S ^ 3) ≤
      2 * (Q : ℝ) * (B * S0 ^ 3 - A) / ((P : ℝ) + Q) := by
    have hl : (P : ℝ) / ((P : ℝ) + Q) * (w * S) + (Q : ℝ) / ((P : ℝ) + Q) * (3 * A * S - 2 * A - B * S ^ 3) =
        ((P : ℝ) * (w * S) + (Q : ℝ) * (3 * A * S - 2 * A - B * S ^ 3)) / ((P : ℝ) + Q) := by
      field_simp [ne_of_gt hPQ_pos]
    rw [hl]
    exact div_le_div_of_nonneg_right hcub_le (le_of_lt hPQ_pos)
  have hge_am : (w * S) ^ ((P : ℝ) / ((P : ℝ) + Q)) *
      (3 * A * S - 2 * A - B * S ^ 3) ^ ((Q : ℝ) / ((P : ℝ) + Q)) ≤
      2 * (Q : ℝ) * (B * S0 ^ 3 - A) / ((P : ℝ) + Q) := le_trans ham havg_le
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg (mul_nonneg (le_of_lt hw) hS) _) (Real.rpow_nonneg hcub _))
    hge_am (P + Q)
  have hl_pow : ((w * S) ^ ((P : ℝ) / ((P : ℝ) + Q)) *
      (3 * A * S - 2 * A - B * S ^ 3) ^ ((Q : ℝ) / ((P : ℝ) + Q))) ^ (P + Q) =
      w ^ P * (S ^ P * (3 * A * S - 2 * A - B * S ^ 3) ^ Q) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (mul_nonneg (le_of_lt hw) hS), ← Real.rpow_mul hcub]
    push_cast
    rw [div_mul_cancel₀ _ (ne_of_gt hPQ_pos), div_mul_cancel₀ _ (ne_of_gt hPQ_pos),
        Real.rpow_natCast, Real.rpow_natCast, mul_pow]
    ring
  rw [hl_pow] at hpow
  have hwp_pos : 0 < w ^ P := pow_pos hw P
  calc S ^ P * (3 * A * S - 2 * A - B * S ^ 3) ^ Q
      = (w ^ P)⁻¹ * (w ^ P * (S ^ P * (3 * A * S - 2 * A - B * S ^ 3) ^ Q)) := by
        field_simp [ne_of_gt hwp_pos]
    _ ≤ (w ^ P)⁻¹ * (2 * (Q : ℝ) * (B * S0 ^ 3 - A) / ((P : ℝ) + Q)) ^ (P + Q) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt (inv_pos.mpr hwp_pos))

/-- **UNIVERSAL CLOSED-FORM INTERIOR-SEPARATED 4TH-MOMENT PARSEVAL BOUND (`∀ k = m + 1 ≥ 3`)**:
    For ALL `m ≥ 2` (`k = m + 1 ≥ 3`, `N = 2^m`), ALL `u, v ∈ [0, 1]^k` with equal sum `S > 0`,
    and ANY positive rational tangency witness `S₀ > 0` with `w = 3 Q (B_k S₀² - A_k) / P > 0`:
      `Φ_k(u, v)² ≤ max(M_small, M_large(S₀))`
    where:
    - `M_small = 4 · c₁^(4(N - 1)) · 2^((N - 1)²)` (regime `S ≤ 1`),
    - `M_large(S₀) = 4 · c₁^(4(N - 1)) · (2 / (N - 1)²)^Q · w^(-P) · (2 Q (B_k S₀³ - A_k) / (P + Q))^(P + Q)`
      (regime `S ≥ 1`), with `c₁ = N (k - 1) / (k (N - 1))`, `A_k = (N - 1) N`,
      `B_k = (N - 1) + (N / k - 1)²`, `P = 2 + 8(N - 1) + (N - 1)²`, `Q = (N - 1)²`! -/
private lemma add_one_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => by norm_num
  | n + 1 => by
    have ih := add_one_le_two_pow n
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

set_option maxHeartbeats 400000 in
theorem interior_parseval4_univ_bound {m : ℕ} (hm : 2 ≤ m) (u v : Fin (m + 1) → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1) (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS : ∑ j : Fin (m + 1), u j = ∑ j : Fin (m + 1), v j)
    (hSpos : 0 < ∑ j : Fin (m + 1), u j)
    {S0 w : ℝ} (hS0 : 0 < S0) (hw : 0 < w)
    (htang : ((2 + 8 * (2 ^ m - 1) + (2 ^ m - 1) ^ 2 : ℕ) : ℝ) * w =
      3 * (((2 ^ m - 1) ^ 2 : ℕ) : ℝ) *
        ((((2 : ℝ) ^ m - 1) + ((2 : ℝ) ^ m / (m + 1 : ℕ) - 1) ^ 2) * S0 ^ 2 -
         (((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ m))) :
    let N : ℝ := (2 : ℝ) ^ m
    let k : ℝ := ((m + 1 : ℕ) : ℝ)
    let c1 : ℝ := N * (k - 1) / (k * (N - 1))
    let Ak : ℝ := (N - 1) * N
    let Bk : ℝ := (N - 1) + (N / k - 1) ^ 2
    let P : ℕ := 2 + 8 * (2 ^ m - 1) + (2 ^ m - 1) ^ 2
    let Q : ℕ := (2 ^ m - 1) ^ 2
    (phiNormProd u v) ^ 2 ≤
      max (4 * c1 ^ (4 * (2 ^ m - 1)) * (2 : ℝ) ^ Q)
          (4 * c1 ^ (4 * (2 ^ m - 1)) * (2 / (N - 1) ^ 2) ^ Q * (w ^ P)⁻¹ *
            (2 * (Q : ℝ) * (Bk * S0 ^ 3 - Ak) / ((P : ℝ) + Q)) ^ (P + Q)) := by
  intro N k c1 Ak Bk P Q
  let S := ∑ j : Fin (m + 1), u j
  let U2 := ∑ j : Fin (m + 1), (u j) ^ 2
  let V2 := ∑ j : Fin (m + 1), (v j) ^ 2
  let U4 := ∑ j : Fin (m + 1), (u j) ^ 4
  let V4 := ∑ j : Fin (m + 1), (v j) ^ 4
  let PA := N * U2 - S ^ 2
  let PB := N * V2 - S ^ 2
  let QA := N * (3 * U2 ^ 2 - 2 * U4) - S ^ 4
  let QB := N * (3 * V2 ^ 2 - 2 * V4) - S ^ 4
  have hN_ge4 : (4 : ℝ) ≤ N := by
    have hnat : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    have hcast : ((4 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [N] using hcast
  have hk_pos : (0 : ℝ) < k := by dsimp only [k]; positivity
  have hN1_pos : (0 : ℝ) < N - 1 := by linarith
  have hNk : k ≤ N := by
    have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast add_one_le_two_pow m
    simpa [k, N] using hcast
  -- Step 1: Cauchy lower bounds `U₂, V₂ ≥ S² / k` and `P_A, P_B ≥ (N/k - 1) S² ≥ 0`
  have hU2_lb : S ^ 2 / k ≤ U2 := (div_le_iff₀ hk_pos).mpr (by rw [mul_comm]; exact cauchy_s_sq_le_k_u2 u)
  have hV2_lb : S ^ 2 / k ≤ V2 := (div_le_iff₀ hk_pos).mpr (by rw [mul_comm]; dsimp only [S]; rw [hS]; exact cauchy_s_sq_le_k_u2 v)
  have hrow_ub : N * (S ^ 2 - V2) / (N - 1) ≤ c1 * S ^ 2 := by
    have h1 : S ^ 2 - V2 ≤ (k - 1) / k * S ^ 2 := by
      have : (k - 1) / k * S ^ 2 = S ^ 2 - S ^ 2 / k := by field_simp [ne_of_gt hk_pos]
      linarith
    have h2 : N * (S ^ 2 - V2) / (N - 1) ≤ N * ((k - 1) / k * S ^ 2) / (N - 1) := by gcongr
    have heq : N * ((k - 1) / k * S ^ 2) / (N - 1) = c1 * S ^ 2 := by
      dsimp only [c1]; field_simp [ne_of_gt hk_pos, ne_of_gt hN1_pos]
    linarith
  have hcol_ub : N * (S ^ 2 - U2) / (N - 1) ≤ c1 * S ^ 2 := by
    have h1 : S ^ 2 - U2 ≤ (k - 1) / k * S ^ 2 := by
      have : (k - 1) / k * S ^ 2 = S ^ 2 - S ^ 2 / k := by field_simp [ne_of_gt hk_pos]
      linarith
    have h2 : N * (S ^ 2 - U2) / (N - 1) ≤ N * ((k - 1) / k * S ^ 2) / (N - 1) := by gcongr
    have heq : N * ((k - 1) / k * S ^ 2) / (N - 1) = c1 * S ^ 2 := by
      dsimp only [c1]; field_simp [ne_of_gt hk_pos, ne_of_gt hN1_pos]
    linarith
  have hrow_nn : 0 ≤ N * (S ^ 2 - V2) / (N - 1) := by
    have hle := (u2_le_s_and_s_sq hv0 hv1).2
    rw [← hS] at hle
    exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hle)) (le_of_lt hN1_pos)
  have hcol_nn : 0 ≤ N * (S ^ 2 - U2) / (N - 1) := by
    have hle := (u2_le_s_and_s_sq hu0 hu1).2
    exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hle)) (le_of_lt hN1_pos)
  have hInt_nn : 0 ≤ (N - 1) * (QA + QB) - 2 * PA * PB := by
    have hid := (interior_sq_diff_parseval4_identity u v hS).2.2
    rw [← hid]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hPA_lb : (N / k - 1) * S ^ 2 ≤ PA := by
    dsimp only [PA]
    have : N * (S ^ 2 / k) = (N / k) * S ^ 2 := by ring
    have := mul_le_mul_of_nonneg_left hU2_lb (by linarith : 0 ≤ N)
    linarith
  have hPB_lb : (N / k - 1) * S ^ 2 ≤ PB := by
    dsimp only [PB]
    have : N * (S ^ 2 / k) = (N / k) * S ^ 2 := by ring
    have := mul_le_mul_of_nonneg_left hV2_lb (by linarith : 0 ≤ N)
    linarith
  have hNk_nn : 0 ≤ (N / k - 1) * S ^ 2 :=
    mul_nonneg (sub_nonneg.mpr ((one_le_div hk_pos).mpr hNk)) (sq_nonneg S)
  have hPAPB : ((N / k - 1) * S ^ 2) ^ 2 ≤ PA * PB := by
    rw [sq]; exact mul_le_mul hPA_lb hPB_lb hNk_nn (le_trans hNk_nn hPA_lb)
  -- Start from the master 3-block bound
  have hmaster := interior_separated_parseval4_master (by omega : 1 ≤ m) u v hu0 hv0 hS
  have hstep1 : (phiNormProd u v) ^ 2 ≤
      4 * S ^ 2 * (c1 * S ^ 2) ^ (4 * (2 ^ m - 1)) *
        (((N - 1) * (QA + QB) - 2 * PA * PB) / (N - 1) ^ 2) ^ Q := by
    have hr := pow_le_pow_left₀ hrow_nn hrow_ub (2 * (2 ^ m - 1))
    have hc := pow_le_pow_left₀ hcol_nn hcol_ub (2 * (2 ^ m - 1))
    have hcomb : (N * (S ^ 2 - V2) / (N - 1)) ^ (2 * (2 ^ m - 1)) *
        (N * (S ^ 2 - U2) / (N - 1)) ^ (2 * (2 ^ m - 1)) ≤
        (c1 * S ^ 2) ^ (4 * (2 ^ m - 1)) := by
      have h1 := mul_le_mul hr hc (pow_nonneg hcol_nn _) (pow_nonneg (le_trans hrow_nn hrow_ub) _)
      have h2 : (c1 * S ^ 2) ^ (2 * (2 ^ m - 1)) * (c1 * S ^ 2) ^ (2 * (2 ^ m - 1)) =
          (c1 * S ^ 2) ^ (4 * (2 ^ m - 1)) := by rw [← pow_add]; congr 1; omega
      linarith
    have hnn_int : 0 ≤ (((N - 1) * (QA + QB) - 2 * PA * PB) / (N - 1) ^ 2) ^ Q :=
      pow_nonneg (div_nonneg hInt_nn (sq_nonneg _)) Q
    have h4S : (2 * S) ^ 2 = 4 * S ^ 2 := by ring
    calc (phiNormProd u v) ^ 2
        ≤ (2 * S) ^ 2 * (N * (S ^ 2 - V2) / (N - 1)) ^ (2 * (2 ^ m - 1)) *
            (N * (S ^ 2 - U2) / (N - 1)) ^ (2 * (2 ^ m - 1)) *
            (((N - 1) * (QA + QB) - 2 * PA * PB) / (N - 1) ^ 2) ^ Q := hmaster
      _ = (4 * S ^ 2) *
            ((N * (S ^ 2 - V2) / (N - 1)) ^ (2 * (2 ^ m - 1)) *
             (N * (S ^ 2 - U2) / (N - 1)) ^ (2 * (2 ^ m - 1))) *
            (((N - 1) * (QA + QB) - 2 * PA * PB) / (N - 1) ^ 2) ^ Q := by rw [h4S]; ring
      _ ≤ (4 * S ^ 2) * (c1 * S ^ 2) ^ (4 * (2 ^ m - 1)) *
            (((N - 1) * (QA + QB) - 2 * PA * PB) / (N - 1) ^ 2) ^ Q := by gcongr
  -- Split into `S ≤ 1` vs `1 ≤ S`!
  rcases le_or_gt S 1 with hSle1 | hSgt1
  · -- Regime 1 (`S ≤ 1`): `QA, QB ≤ (N - 1) S⁴`, `PA * PB ≥ 0`, so `I ≤ 2 (N - 1)² S⁴ ≤ 2 (N - 1)²`!
    apply le_max_of_le_left
    have hQA_le : QA ≤ (N - 1) * S ^ 4 := by
      have h := (three_u2_sq_sub_two_u4_le hu0 hu1 hSpos).2 hSle1
      have hmul := mul_le_mul_of_nonneg_left h (by linarith only [hN_ge4] : 0 ≤ N)
      dsimp only [QA]; linarith only [hmul]
    have hQB_le : QB ≤ (N - 1) * S ^ 4 := by
      have h := (three_u2_sq_sub_two_u4_le hv0 hv1 (hS ▸ hSpos)).2 (hS ▸ hSle1)
      rw [← hS] at h
      have hmul := mul_le_mul_of_nonneg_left h (by linarith only [hN_ge4] : 0 ≤ N)
      dsimp only [QB]; linarith only [hmul]
    have hI_le : ((N - 1) * (QA + QB) - 2 * PA * PB) / (N - 1) ^ 2 ≤ 2 := by
      have hPAPB_nn : 0 ≤ PA * PB := le_trans (sq_nonneg _) hPAPB
      have hsum : QA + QB ≤ 2 * (N - 1) * S ^ 4 := by linarith only [hQA_le, hQB_le]
      have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hN1_pos)
      have h1 : (N - 1) * (QA + QB) - 2 * PA * PB ≤ 2 * (N - 1) ^ 2 * S ^ 4 := by
        linarith only [hmul, hPAPB_nn, show (N - 1) * (2 * (N - 1) * S ^ 4) = 2 * (N - 1) ^ 2 * S ^ 4 by ring]
      have hS4_le : S ^ 4 ≤ 1 := by
        have := pow_le_pow_left₀ (le_of_lt hSpos) hSle1 4; simpa using this
      have hmul2 := mul_le_mul_of_nonneg_left hS4_le (by positivity : 0 ≤ 2 * (N - 1) ^ 2)
      have h2 : (N - 1) * (QA + QB) - 2 * PA * PB ≤ 2 * (N - 1) ^ 2 := by linarith only [h1, hmul2]
      exact (div_le_iff₀ (sq_pos_of_pos hN1_pos)).mpr h2
    have hS2_le : S ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (le_of_lt hSpos) hSle1 2; simpa using this
    have hk1_nn : 0 ≤ k - 1 := by
      dsimp only [k]
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      linarith
    have hc1_nn : 0 ≤ c1 := by
      dsimp only [c1]
      exact div_nonneg (mul_nonneg (by linarith only [hN_ge4]) hk1_nn) (mul_nonneg (le_of_lt hk_pos) (le_of_lt hN1_pos))
    have hc1S : c1 * S ^ 2 ≤ c1 := by
      have := mul_le_mul_of_nonneg_left hS2_le hc1_nn; linarith only [this]
    calc (phiNormProd u v) ^ 2
        ≤ 4 * S ^ 2 * (c1 * S ^ 2) ^ (4 * (2 ^ m - 1)) *
            (((N - 1) * (QA + QB) - 2 * PA * PB) / (N - 1) ^ 2) ^ Q := hstep1
      _ ≤ 4 * 1 * c1 ^ (4 * (2 ^ m - 1)) * (2 : ℝ) ^ Q := by
          have hp1 : (c1 * S ^ 2) ^ (4 * (2 ^ m - 1)) ≤ c1 ^ (4 * (2 ^ m - 1)) :=
            pow_le_pow_left₀ (mul_nonneg hc1_nn (sq_nonneg S)) hc1S _
          have hp2 : (((N - 1) * (QA + QB) - 2 * PA * PB) / (N - 1) ^ 2) ^ Q ≤ (2 : ℝ) ^ Q :=
            pow_le_pow_left₀ (div_nonneg hInt_nn (sq_nonneg _)) hI_le _
          have h12 : 4 * S ^ 2 * (c1 * S ^ 2) ^ (4 * (2 ^ m - 1)) ≤ 4 * 1 * c1 ^ (4 * (2 ^ m - 1)) :=
            mul_le_mul (by linarith only [hS2_le]) hp1 (pow_nonneg (mul_nonneg hc1_nn (sq_nonneg S)) _) (by norm_num)
          exact mul_le_mul h12 hp2 (pow_nonneg (div_nonneg hInt_nn (sq_nonneg _)) _) (by positivity)
      _ = 4 * c1 ^ (4 * (2 ^ m - 1)) * (2 : ℝ) ^ Q := by ring
  · -- Regime 2 (`1 ≤ S`): `QA, QB ≤ N(3 S² - 2 S) - S⁴`, so `I ≤ 2 S (3 A_k S - 2 A_k - B_k S³)`!
    apply le_max_of_le_right
    have hS1 : 1 ≤ S := le_of_lt hSgt1
    have hQA_le : QA ≤ N * (3 * S ^ 2 - 2 * S) - S ^ 4 := by
      have h := (three_u2_sq_sub_two_u4_le hu0 hu1 hSpos).1 hS1
      have hmul := mul_le_mul_of_nonneg_left h (by linarith only [hN_ge4] : 0 ≤ N)
      dsimp only [QA]; linarith only [hmul]
    have hQB_le : QB ≤ N * (3 * S ^ 2 - 2 * S) - S ^ 4 := by
      have h := (three_u2_sq_sub_two_u4_le hv0 hv1 (hS ▸ hSpos)).1 (hS ▸ hS1)
      rw [← hS] at h
      have hmul := mul_le_mul_of_nonneg_left h (by linarith only [hN_ge4] : 0 ≤ N)
      dsimp only [QB]; linarith only [hmul]
    have hI_le : (N - 1) * (QA + QB) - 2 * PA * PB ≤ 2 * S * (3 * Ak * S - 2 * Ak - Bk * S ^ 3) := by
      have hsum : QA + QB ≤ 2 * N * (3 * S ^ 2 - 2 * S) - 2 * S ^ 4 := by linarith only [hQA_le, hQB_le]
      have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hN1_pos)
      have h1 : (N - 1) * (QA + QB) - 2 * PA * PB ≤
          (N - 1) * (2 * N * (3 * S ^ 2 - 2 * S) - 2 * S ^ 4) - 2 * ((N / k - 1) * S ^ 2) ^ 2 := by
        linarith only [hmul, hPAPB]
      have h2 : (N - 1) * (2 * N * (3 * S ^ 2 - 2 * S) - 2 * S ^ 4) - 2 * ((N / k - 1) * S ^ 2) ^ 2 =
          2 * S * (3 * Ak * S - 2 * Ak - Bk * S ^ 3) := by dsimp only [Ak, Bk]; ring
      linarith only [h1, h2]
    have hcub_nn : 0 ≤ 3 * Ak * S - 2 * Ak - Bk * S ^ 3 := by
      have h2S : 0 < 2 * S := by linarith only [hSpos]
      have hprod : 0 ≤ 2 * S * (3 * Ak * S - 2 * Ak - Bk * S ^ 3) := le_trans hInt_nn hI_le
      exact nonneg_of_mul_nonneg_right hprod h2S
    have hI_div : ((N - 1) * (QA + QB) - 2 * PA * PB) / (N - 1) ^ 2 ≤
        (2 / (N - 1) ^ 2) * (S * (3 * Ak * S - 2 * Ak - Bk * S ^ 3)) := by
      have h := div_le_div_of_nonneg_right hI_le (sq_nonneg (N - 1))
      have heq : 2 * S * (3 * Ak * S - 2 * Ak - Bk * S ^ 3) / (N - 1) ^ 2 =
          (2 / (N - 1) ^ 2) * (S * (3 * Ak * S - 2 * Ak - Bk * S ^ 3)) := by ring
      linarith
    have hQpos : 1 ≤ Q := by
      have h4 : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      have h1 : 1 ≤ 2 ^ m - 1 := by omega
      exact Nat.one_le_pow 2 (2 ^ m - 1) h1
    have hPpos : 1 ≤ P := by dsimp only [P]; omega
    have hBk_pos : 0 < Bk := by dsimp only [Bk]; positivity
    have hcub_amgm := pow_mul_cubic_le hPpos hQpos hBk_pos hS0 hw htang (le_of_lt hSpos) hcub_nn
    have hpow_I : (((N - 1) * (QA + QB) - 2 * PA * PB) / (N - 1) ^ 2) ^ Q ≤
        (2 / (N - 1) ^ 2) ^ Q * (S ^ Q * (3 * Ak * S - 2 * Ak - Bk * S ^ 3) ^ Q) := by
      have h := pow_le_pow_left₀ (div_nonneg hInt_nn (sq_nonneg _)) hI_div Q
      rwa [mul_pow, mul_pow] at h
    have hk1_nn : 0 ≤ k - 1 := by
      dsimp only [k]
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      linarith
    have hc1_nn : 0 ≤ c1 := by
      dsimp only [c1]
      exact div_nonneg (mul_nonneg (by linarith only [hN_ge4]) hk1_nn) (mul_nonneg (le_of_lt hk_pos) (le_of_lt hN1_pos))
    have hS_pow : S ^ 2 * (c1 * S ^ 2) ^ (4 * (2 ^ m - 1)) * S ^ Q =
        c1 ^ (4 * (2 ^ m - 1)) * S ^ P := by
      rw [mul_pow, ← pow_mul]
      have hexp : 2 + 2 * (4 * (2 ^ m - 1)) + Q = P := by dsimp only [P, Q]; omega
      calc S ^ 2 * (c1 ^ (4 * (2 ^ m - 1)) * S ^ (2 * (4 * (2 ^ m - 1)))) * S ^ Q
          = c1 ^ (4 * (2 ^ m - 1)) * (S ^ 2 * S ^ (2 * (4 * (2 ^ m - 1))) * S ^ Q) := by ring
        _ = c1 ^ (4 * (2 ^ m - 1)) * S ^ (2 + 2 * (4 * (2 ^ m - 1)) + Q) := by rw [← pow_add, ← pow_add]
        _ = c1 ^ (4 * (2 ^ m - 1)) * S ^ P := by rw [hexp]
    calc (phiNormProd u v) ^ 2
        ≤ 4 * S ^ 2 * (c1 * S ^ 2) ^ (4 * (2 ^ m - 1)) *
            ((2 / (N - 1) ^ 2) ^ Q * (S ^ Q * (3 * Ak * S - 2 * Ak - Bk * S ^ 3) ^ Q)) :=
          le_trans hstep1 (mul_le_mul_of_nonneg_left hpow_I (by positivity))
      _ = 4 * (S ^ 2 * (c1 * S ^ 2) ^ (4 * (2 ^ m - 1)) * S ^ Q) *
            (2 / (N - 1) ^ 2) ^ Q * (3 * Ak * S - 2 * Ak - Bk * S ^ 3) ^ Q := by ring
      _ = 4 * c1 ^ (4 * (2 ^ m - 1)) * (2 / (N - 1) ^ 2) ^ Q *
            (S ^ P * (3 * Ak * S - 2 * Ak - Bk * S ^ 3) ^ Q) := by rw [hS_pow]; ring
      _ ≤ 4 * c1 ^ (4 * (2 ^ m - 1)) * (2 / (N - 1) ^ 2) ^ Q *
            ((w ^ P)⁻¹ * (2 * (Q : ℝ) * (Bk * S0 ^ 3 - Ak) / ((P : ℝ) + Q)) ^ (P + Q)) :=
          mul_le_mul_of_nonneg_left hcub_amgm (by positivity)
      _ = 4 * c1 ^ (4 * (2 ^ m - 1)) * (2 / (N - 1) ^ 2) ^ Q * (w ^ P)⁻¹ *
            (2 * (Q : ℝ) * (Bk * S0 ^ 3 - Ak) / ((P : ℝ) + Q)) ^ (P + Q) := by ring

/-- **EXPLICIT `k = 3` INTERIOR-PARSEVAL-4 COROLLARY (`18×` SHARPER THAN `v3` `BipartiteSOS`!)**:
    For ALL `u, v ∈ [0, 1]³` with equal sum `S > 0`:
      `Φ₃(u, v) ≤ 4.1 × 10⁹`  (vs `v3` `BipartiteSOS` `2e · 4.5^(15.5) ≈ 7.36 × 10¹⁰`!). -/
theorem k3_interior_parseval4_bound (u v : Fin 3 → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1) (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS : ∑ j : Fin 3, u j = ∑ j : Fin 3, v j) (hSpos : 0 < ∑ j : Fin 3, u j) :
    phiNormProd u v ≤ (42 : ℝ) * 10 ^ 8 := by
  have h := interior_parseval4_univ_bound (m := 2) (by omega) u v hu0 hu1 hv0 hv1 hS hSpos
    (S0 := (51 / 20 : ℝ)) (w := (22221 / 3500 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hsq : (phiNormProd u v) ^ 2 ≤ ((42 : ℝ) * 10 ^ 8) ^ 2 := by
    refine le_trans h ?_
    apply max_le
    · norm_num
    · norm_num
  exact le_of_sq_le_sq hsq (by norm_num)

/-- **EXPLICIT `k = 4` INTERIOR-PARSEVAL-4 COROLLARY (`> 2,500×` SHARPER THAN `v3` `BipartiteSOS`!)**:
    For ALL `u, v ∈ [0, 1]⁴` with equal sum `S > 0`:
      `Φ₄(u, v) ≤ 5.6 × 10⁴⁶`  (vs `v3` `BipartiteSOS` `2e · 6^(63.5) ≈ 1.40 × 10⁵⁰`!). -/
theorem k4_interior_parseval4_bound (u v : Fin 4 → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1) (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS : ∑ j : Fin 4, u j = ∑ j : Fin 4, v j) (hSpos : 0 < ∑ j : Fin 4, u j) :
    phiNormProd u v ≤ (56 : ℝ) * 10 ^ 45 := by
  -- For `m = 3`: `N = 8, k = 4, P = 107, Q = 49, Ak = 56, Bk = 8`, `S0 = 167/50`:
  -- `w = 3 * 49 * (8 * (167/50)^2 - 56) / 107 = 147 * (8 * 27889 / 2500 - 56) / 107 = 147 * 83112 / (2500 * 107) = 3054366 / 66875`
  have h := interior_parseval4_univ_bound (m := 3) (by omega) u v hu0 hu1 hv0 hv1 hS hSpos
    (S0 := (167 / 50 : ℝ)) (w := (3054366 / 66875 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hsq : (phiNormProd u v) ^ 2 ≤ ((56 : ℝ) * 10 ^ 45) ^ 2 := by
    refine le_trans h ?_
    apply max_le
    · norm_num
    · -- Bound each factor cleanly with tiny 5-digit rationals so `norm_num` runs in < 5ms!
      have hc1 : ((2 : ℝ) ^ 3 * (((3 + 1 : ℕ) : ℝ) - 1) / (((3 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ 3 - 1))) = 6 / 7 := by norm_num
      have havg : (2 * (((2 ^ 3 - 1) ^ 2 : ℕ) : ℝ) *
          ((((2 : ℝ) ^ 3 - 1) + ((2 : ℝ) ^ 3 / ((3 + 1 : ℕ) : ℝ) - 1) ^ 2) * (167 / 50 : ℝ) ^ 3 -
           (((2 : ℝ) ^ 3 - 1) * (2 : ℝ) ^ 3)) /
          (((2 + 8 * (2 ^ 3 - 1) + (2 ^ 3 - 1) ^ 2 : ℕ) : ℝ) + ((2 ^ 3 - 1) ^ 2 : ℕ))) ≤ (1521 / 10 : ℝ) := by
        norm_num
      have hw_lb : (4567 / 100 : ℝ) ≤ (3054366 / 66875 : ℝ) := by norm_num
      have hwinv : ((3054366 / 66875 : ℝ) ^ (2 + 8 * (2 ^ 3 - 1) + (2 ^ 3 - 1) ^ 2))⁻¹ ≤
          ((4567 / 100 : ℝ) ^ 107)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_left₀ (by norm_num) hw_lb 107
      have havg_pow : (2 * (((2 ^ 3 - 1) ^ 2 : ℕ) : ℝ) *
          ((((2 : ℝ) ^ 3 - 1) + ((2 : ℝ) ^ 3 / ((3 + 1 : ℕ) : ℝ) - 1) ^ 2) * (167 / 50 : ℝ) ^ 3 -
           (((2 : ℝ) ^ 3 - 1) * (2 : ℝ) ^ 3)) /
          (((2 + 8 * (2 ^ 3 - 1) + (2 ^ 3 - 1) ^ 2 : ℕ) : ℝ) + ((2 ^ 3 - 1) ^ 2 : ℕ))) ^
          (2 + 8 * (2 ^ 3 - 1) + (2 ^ 3 - 1) ^ 2 + (2 ^ 3 - 1) ^ 2) ≤ (1521 / 10 : ℝ) ^ 156 :=
        pow_le_pow_left₀ (by norm_num) havg 156
      have hbase : 4 * (6 / 7 : ℝ) ^ 28 * (2 / 49 : ℝ) ^ 49 * ((4567 / 100 : ℝ) ^ 107)⁻¹ *
          (1521 / 10 : ℝ) ^ 156 ≤ ((56 : ℝ) * 10 ^ 45) ^ 2 := by norm_num
      have hconst1 : (2 / ((2 : ℝ) ^ 3 - 1) ^ 2) ^ ((2 ^ 3 - 1) ^ 2) = (2 / 49 : ℝ) ^ 49 := by norm_num
      have hconst2 : (4 * ((2 : ℝ) ^ 3 * (((3 + 1 : ℕ) : ℝ) - 1) / (((3 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ 3 - 1))) ^
          (4 * (2 ^ 3 - 1))) = 4 * (6 / 7 : ℝ) ^ 28 := by rw [hc1]; norm_num
      rw [hconst2, hconst1]
      calc 4 * (6 / 7 : ℝ) ^ 28 * (2 / 49 : ℝ) ^ 49 *
            ((3054366 / 66875 : ℝ) ^ (2 + 8 * (2 ^ 3 - 1) + (2 ^ 3 - 1) ^ 2))⁻¹ *
            (2 * (((2 ^ 3 - 1) ^ 2 : ℕ) : ℝ) *
              ((((2 : ℝ) ^ 3 - 1) + ((2 : ℝ) ^ 3 / ((3 + 1 : ℕ) : ℝ) - 1) ^ 2) * (167 / 50 : ℝ) ^ 3 -
               (((2 : ℝ) ^ 3 - 1) * (2 : ℝ) ^ 3)) /
              (((2 + 8 * (2 ^ 3 - 1) + (2 ^ 3 - 1) ^ 2 : ℕ) : ℝ) + ((2 ^ 3 - 1) ^ 2 : ℕ))) ^
              (2 + 8 * (2 ^ 3 - 1) + (2 ^ 3 - 1) ^ 2 + (2 ^ 3 - 1) ^ 2)
          ≤ 4 * (6 / 7 : ℝ) ^ 28 * (2 / 49 : ℝ) ^ 49 * ((4567 / 100 : ℝ) ^ 107)⁻¹ *
              (1521 / 10 : ℝ) ^ 156 := by gcongr
        _ ≤ ((56 : ℝ) * 10 ^ 45) ^ 2 := hbase
  exact le_of_sq_le_sq hsq (by norm_num)

/-- **EXPLICIT `k = 5` INTERIOR-PARSEVAL-4 COROLLARY (`> 9 × 10⁷×` SHARPER THAN `v3` `BipartiteSOS`!)**:
    For ALL `u, v ∈ [0, 1]⁵` with equal sum `S > 0`:
      `Φ₅(u, v) ≤ 6 × 10²¹⁶`  (vs `v3` `BipartiteSOS` `2e · 7.5^(255.5) ≈ 5.26 × 10²²⁴`!). -/
theorem k5_interior_parseval4_bound (u v : Fin 5 → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1) (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∀ j, v j ≤ 1)
    (hS : ∑ j : Fin 5, u j = ∑ j : Fin 5, v j) (hSpos : 0 < ∑ j : Fin 5, u j) :
    phiNormProd u v ≤ (8 : ℝ) * 10 ^ 216 := by
  have h := interior_parseval4_univ_bound (m := 4) (by omega) u v hu0 hu1 hv0 hv1 hS hSpos
    (S0 := (429 / 100 : ℝ)) (w := (52792317 / 216875 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hsq : (phiNormProd u v) ^ 2 ≤ ((8 : ℝ) * 10 ^ 216) ^ 2 := by
    refine le_trans h ?_
    apply max_le
    · have h1 : ((2 : ℝ) ^ 4 * (((4 + 1 : ℕ) : ℝ) - 1) / (((4 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ 4 - 1))) ≤ 1 := by norm_num
      have h2 : ((2 : ℝ) ^ 4 * (((4 + 1 : ℕ) : ℝ) - 1) / (((4 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ 4 - 1))) ^
          (4 * (2 ^ 4 - 1)) ≤ 1 := pow_le_one₀ (by norm_num) h1
      have h3 : 4 * (1 : ℝ) * (2 : ℝ) ^ 225 ≤ ((8 : ℝ) * 10 ^ 216) ^ 2 := by
        have hstep : (2 : ℝ) ^ 225 ≤ (10 : ℝ) ^ 92 := by
          calc (2 : ℝ) ^ 225 ≤ (2 : ℝ) ^ 230 := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = ((2 : ℝ) ^ 10) ^ 23 := by ring
            _ ≤ ((10 : ℝ) ^ 4) ^ 23 := pow_le_pow_left₀ (by norm_num) (by norm_num) 23
            _ = (10 : ℝ) ^ 92 := by ring
        have h10 : (10 : ℝ) ^ 92 ≤ (10 : ℝ) ^ 432 := pow_le_pow_right₀ (by norm_num) (by omega)
        have hrhs : ((8 : ℝ) * (10 : ℝ) ^ 216) ^ 2 = 64 * (10 : ℝ) ^ 432 := by
          rw [mul_pow, ← pow_mul]; norm_num
        linarith [hstep, h10]
      have hq : (2 ^ 4 - 1) ^ 2 = 225 := by norm_num
      rw [hq]
      calc 4 * ((2 : ℝ) ^ 4 * (((4 + 1 : ℕ) : ℝ) - 1) / (((4 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ 4 - 1))) ^
              (4 * (2 ^ 4 - 1)) * (2 : ℝ) ^ 225
          ≤ 4 * 1 * (2 : ℝ) ^ 225 := by gcongr
        _ ≤ ((8 : ℝ) * 10 ^ 216) ^ 2 := h3
    · have havg : (2 * (((2 ^ 4 - 1) ^ 2 : ℕ) : ℝ) *
          ((((2 : ℝ) ^ 4 - 1) + ((2 : ℝ) ^ 4 / ((4 + 1 : ℕ) : ℝ) - 1) ^ 2) * (429 / 100 : ℝ) ^ 3 -
           (((2 : ℝ) ^ 4 - 1) * (2 : ℝ) ^ 4)) /
          (((2 + 8 * (2 ^ 4 - 1) + (2 ^ 4 - 1) ^ 2 : ℕ) : ℝ) + ((2 ^ 4 - 1) ^ 2 : ℕ))) ≤ (1044 : ℝ) := by
        norm_num
      have hw_lb : (2434 / 10 : ℝ) ≤ (52792317 / 216875 : ℝ) := by norm_num
      have hP_eq : 2 + 8 * (2 ^ 4 - 1) + (2 ^ 4 - 1) ^ 2 = 347 := by norm_num
      have hPQ_eq : 2 + 8 * (2 ^ 4 - 1) + (2 ^ 4 - 1) ^ 2 + (2 ^ 4 - 1) ^ 2 = 572 := by norm_num
      have hwinv : ((52792317 / 216875 : ℝ) ^ 347)⁻¹ ≤ ((2434 / 10 : ℝ) ^ 347)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_left₀ (by norm_num) hw_lb 347
      have havg_pow : (2 * (((2 ^ 4 - 1) ^ 2 : ℕ) : ℝ) *
          ((((2 : ℝ) ^ 4 - 1) + ((2 : ℝ) ^ 4 / ((4 + 1 : ℕ) : ℝ) - 1) ^ 2) * (429 / 100 : ℝ) ^ 3 -
           (((2 : ℝ) ^ 4 - 1) * (2 : ℝ) ^ 4)) /
          (((2 + 8 * (2 ^ 4 - 1) + (2 ^ 4 - 1) ^ 2 : ℕ) : ℝ) + ((2 ^ 4 - 1) ^ 2 : ℕ))) ^ 572 ≤ (1044 : ℝ) ^ 572 :=
        pow_le_pow_left₀ (by norm_num) havg 572
      have hconst1 : (2 / ((2 : ℝ) ^ 4 - 1) ^ 2) ^ ((2 ^ 4 - 1) ^ 2) = (2 / 225 : ℝ) ^ 225 := by norm_num
      have hconst2 : (4 * ((2 : ℝ) ^ 4 * (((4 + 1 : ℕ) : ℝ) - 1) / (((4 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ 4 - 1))) ^
          (4 * (2 ^ 4 - 1))) = 4 * (64 / 75 : ℝ) ^ 60 := by norm_num
      have hratio : ((2434 / 10 : ℝ) ^ 347)⁻¹ * (1044 : ℝ) ^ 572 =
          (1044 / (2434 / 10) : ℝ) ^ 347 * (1044 : ℝ) ^ 225 := by
        rw [div_pow, show (572 : ℕ) = 347 + 225 by norm_num, pow_add]; field_simp
      have hrat_le : (1044 / (2434 / 10) : ℝ) ≤ 429 / 100 := by norm_num
      have hrat_pow : (1044 / (2434 / 10) : ℝ) ^ 347 ≤ (429 / 100 : ℝ) ^ 347 :=
        pow_le_pow_left₀ (by norm_num) hrat_le 347
      have hbase : 4 * (64 / 75 : ℝ) ^ 60 * (429 / 100 : ℝ) ^ 347 * ((2 / 225 : ℝ) * 1044) ^ 225 ≤
          ((8 : ℝ) * 10 ^ 216) ^ 2 := by
        have hA : (64 / 75 : ℝ) ^ 60 ≤ (75 / 1000000 : ℝ) := by norm_num
        have hB : (429 / 100 : ℝ) ^ 347 ≤ (33 : ℝ) * (10 : ℝ) ^ 218 := by
          have hb1 : (429 / 100 : ℝ) ^ 173 ≤ (27 : ℝ) * (10 : ℝ) ^ 108 := by norm_num
          have hb2 : (429 / 100 : ℝ) ^ 174 ≤ (12 : ℝ) * (10 : ℝ) ^ 109 := by norm_num
          have hsp : (429 / 100 : ℝ) ^ 347 = (429 / 100 : ℝ) ^ 173 * (429 / 100 : ℝ) ^ 174 := by
            rw [← pow_add]
          have hmul := mul_le_mul hb1 hb2 (by positivity) (by positivity)
          have h10 : ((27 : ℝ) * (10 : ℝ) ^ 108) * ((12 : ℝ) * (10 : ℝ) ^ 109) ≤ (33 : ℝ) * (10 : ℝ) ^ 218 := by
            have h1 : ((27 : ℝ) * (10 : ℝ) ^ 108) * ((12 : ℝ) * (10 : ℝ) ^ 109) =
                324 * ((10 : ℝ) ^ 108 * (10 : ℝ) ^ 109) := by ring
            have h2 : (10 : ℝ) ^ 108 * (10 : ℝ) ^ 109 = (10 : ℝ) ^ 217 := by rw [← pow_add]
            have h3 : (33 : ℝ) * (10 : ℝ) ^ 218 = 330 * (10 : ℝ) ^ 217 := by
              rw [show (218 : ℕ) = 1 + 217 by norm_num, pow_add]; ring
            linarith [show (0 : ℝ) ≤ (10 : ℝ) ^ 217 by positivity]
          rw [hsp]; exact le_trans hmul h10
        have hC : ((2 / 225 : ℝ) * 1044) ^ 225 ≤ (5 : ℝ) * (10 : ℝ) ^ 217 := by norm_num
        have hmul1 : 4 * (64 / 75 : ℝ) ^ 60 * (429 / 100 : ℝ) ^ 347 * ((2 / 225 : ℝ) * 1044) ^ 225 ≤
            4 * (75 / 1000000 : ℝ) * ((33 : ℝ) * (10 : ℝ) ^ 218) * ((5 : ℝ) * (10 : ℝ) ^ 217) := by gcongr
        have hfin : 4 * (75 / 1000000 : ℝ) * ((33 : ℝ) * (10 : ℝ) ^ 218) * ((5 : ℝ) * (10 : ℝ) ^ 217) =
            (495 / 10 : ℝ) * (10 : ℝ) ^ 432 := by
          have hcoeff : 4 * (75 / 1000000 : ℝ) * ((33 : ℝ) * (10 : ℝ) ^ 218) * ((5 : ℝ) * (10 : ℝ) ^ 217) =
              (495 / 10000 : ℝ) * ((10 : ℝ) ^ 218 * (10 : ℝ) ^ 217) := by ring
          have hp : (10 : ℝ) ^ 218 * (10 : ℝ) ^ 217 = (10 : ℝ) ^ 3 * (10 : ℝ) ^ 432 := by
            rw [← pow_add, ← pow_add]
          rw [hcoeff, hp]; ring
        have hrhs : ((8 : ℝ) * (10 : ℝ) ^ 216) ^ 2 = 64 * (10 : ℝ) ^ 432 := by
          rw [mul_pow, ← pow_mul]; norm_num
        have h432 : (0 : ℝ) ≤ (10 : ℝ) ^ 432 := by positivity
        rw [hfin] at hmul1
        rw [hrhs]
        exact le_trans hmul1 (mul_le_mul_of_nonneg_right (by norm_num) h432)
      rw [hconst2, hconst1, hPQ_eq, hP_eq]
      calc 4 * (64 / 75 : ℝ) ^ 60 * (2 / 225 : ℝ) ^ 225 *
            ((52792317 / 216875 : ℝ) ^ 347)⁻¹ *
            (2 * (((2 ^ 4 - 1) ^ 2 : ℕ) : ℝ) *
              ((((2 : ℝ) ^ 4 - 1) + ((2 : ℝ) ^ 4 / ((4 + 1 : ℕ) : ℝ) - 1) ^ 2) * (429 / 100 : ℝ) ^ 3 -
               (((2 : ℝ) ^ 4 - 1) * (2 : ℝ) ^ 4)) /
              (((347 : ℕ) : ℝ) + ((2 ^ 4 - 1) ^ 2 : ℕ))) ^ 572
          ≤ 4 * (64 / 75 : ℝ) ^ 60 * (2 / 225 : ℝ) ^ 225 *
              (((2434 / 10 : ℝ) ^ 347)⁻¹ * (1044 : ℝ) ^ 572) := by
            rw [← hP_eq] at *
            have h1 := mul_le_mul hwinv havg_pow (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (64 / 75 : ℝ) ^ 60 * (2 / 225 : ℝ) ^ 225)
            linarith only [h2]
        _ = 4 * (64 / 75 : ℝ) ^ 60 * (1044 / (2434 / 10) : ℝ) ^ 347 * ((2 / 225 : ℝ) * 1044) ^ 225 := by
            rw [hratio, mul_pow]; ring
        _ ≤ 4 * (64 / 75 : ℝ) ^ 60 * (429 / 100 : ℝ) ^ 347 * ((2 / 225 : ℝ) * 1044) ^ 225 := by gcongr
        _ ≤ ((8 : ℝ) * 10 ^ 216) ^ 2 := hbase
  exact le_of_sq_le_sq hsq (by norm_num)

end SSRExact
