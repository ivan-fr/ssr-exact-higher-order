import SSRExact.Parseval4thMoment

/-!
# Exact 1-Parameter Algebraic Collapses & Certified Extremal Barriers for `Φ₃` and `Φ₄`

This module formalizes the **exact 1-parameter algebraic collapse** of the `2^(2k-1) - 1`
conjugate norm product `Φ_k(u, v)` along the symmetric–boundary extremal family
`u = (s, ..., s)`, `v = (k s - (k - 1), 1, ..., 1)` (`s ∈ [(k - 1)/k, 1]`), for both `k = 3`
(15 factors) and `k = 4` (127 factors):

1. **`phi3_collapsed_exact`** (`k = 3`, 15 factors):
   `Φ₃(s, s, s; 3s - 2, 1, 1) = 3 · 2³⁸ · s⁷ (3s - 1)² (3s - 2) (2s - 1)⁶ (1 - s)⁹ (2 - s)³`.
   Certified extremal barrier **`phi3_extremal_barrier`**:
   `Φ₃(781/1000, ..., 1) > 5979.85` (exact global max `5979.859457976716...` at `s* = 0.7809236095...`).
2. **`phi4_collapsed_exact`** (`k = 4`, **127 factors**):
   `Φ₄(s, s, s, s; 4s - 3, 1, 1, 1) = 2¹⁵⁹ · 3⁹ · s¹⁵ (4s - 1)³ (2s - 1)²¹ (4s - 3) (1 - s)³⁴ (3 - 2s)⁶ (3s - 1)¹² (3s - 2)¹² (2 - s)¹² (3 - s)⁴`.
   Certified extremal barrier **`phi4_extremal_barrier`**:
   `Φ₄(8184/10000, ..., 1) > 8.6937 × 10²²` (exact stationary value `8.693788630986928... × 10²²`
   at `s* = 0.81839486803305607173...`, proving that ANY `k = 4` norm-method upper bound on `Φ₄`
   MUST exceed `8.6937 × 10²²`!).
-/

namespace SSRExact

/-- Symmetric–boundary 1-parameter family `u(s) = (s, s, s)`, `v(s) = (3s - 2, 1, 1)` for `k = 3`. -/
def uFam3 (s : ℝ) : Fin 3 → ℝ := fun _ => s
def vFam3 (s : ℝ) : Fin 3 → ℝ := ![3 * s - 2, 1, 1]

/-- Symmetric–boundary 1-parameter family `u(s) = (s, s, s, s)`, `v(s) = (4s - 3, 1, 1, 1)` for `k = 4`. -/
def uFam4 (s : ℝ) : Fin 4 → ℝ := fun _ => s
def vFam4 (s : ℝ) : Fin 4 → ℝ := ![4 * s - 3, 1, 1, 1]

/-- **EXACT 15-FACTOR COLLAPSE OF `Φ₃(s, s, s; 3s - 2, 1, 1)`**:
    For all `s ∈ [2/3, 1]`:
      `Φ₃(s, s, s; 3s - 2, 1, 1) = 3 · 2³⁸ · s⁷ (3s - 1)² (3s - 2) (2s - 1)⁶ (1 - s)⁹ (2 - s)³`. -/
theorem phi3_collapsed_exact {s : ℝ} (hs0 : 2 / 3 ≤ s) (hs1 : s ≤ 1) :
    phiNormProd (uFam3 s) (vFam3 s) =
      3 * (2 : ℝ) ^ 38 * s ^ 7 * (3 * s - 1) ^ 2 * (3 * s - 2) *
        (2 * s - 1) ^ 6 * (1 - s) ^ 9 * (2 - s) ^ 3 := by
  -- Enumerate the 3 non-all-plus sign vectors of `Fin 2 → Bool` explicitly
  let t1 : Fin 2 → Bool := ![true, false]
  let t2 : Fin 2 → Bool := ![false, true]
  let t3 : Fin 2 → Bool := ![false, false]
  have hI : (Finset.univ : Finset (Fin 2 → Bool)).erase (allPlus 2) = {t1, t2, t3} := by decide
  have h12 : t1 ≠ t2 := by decide
  have h13 : t1 ≠ t3 := by decide
  have h23 : t2 ≠ t3 := by decide
  have hS : ∑ j : Fin 3, uFam3 s j = 3 * s := by simp [uFam3]
  have hAu : halfSignSum t1 (uFam3 s) = s ∧ halfSignSum t2 (uFam3 s) = s ∧ halfSignSum t3 (uFam3 s) = -s := by
    refine ⟨?_, ?_, ?_⟩
    · simp [halfSignSum, uFam3, t1, signVal, Fin.sum_univ_two]
    · simp [halfSignSum, uFam3, t2, signVal, Fin.sum_univ_two]
    · simp [halfSignSum, uFam3, t3, signVal, Fin.sum_univ_two]
  have hBv : halfSignSum t1 (vFam3 s) = 3 * s - 2 ∧ halfSignSum t2 (vFam3 s) = 3 * s - 2 ∧
      halfSignSum t3 (vFam3 s) = 3 * s - 4 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [halfSignSum, vFam3, t1, t2, t3, signVal, Fin.sum_univ_two] <;> ring
  have habs1 : |s ^ 2 - (3 * s - 2) ^ 2| = 4 * (2 * s - 1) * (1 - s) := by
    have hfac : s ^ 2 - (3 * s - 2) ^ 2 = 4 * (2 * s - 1) * (1 - s) := by ring
    rw [hfac, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))]
  have habs2 : |s ^ 2 - (3 * s - 4) ^ 2| = 8 * (1 - s) * (2 - s) := by
    have hfac : s ^ 2 - (3 * s - 4) ^ 2 = -(8 * (1 - s) * (2 - s)) := by ring
    rw [hfac, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))]
  dsimp only [phiNormProd]
  rw [hS, hI]
  simp only [Finset.prod_insert (by simp [h12, h13] : t1 ∉ ({t2, t3} : Finset _)),
    Finset.prod_insert (by simp [h23] : t2 ∉ ({t3} : Finset _)), Finset.prod_singleton,
    hAu.1, hAu.2.1, hAu.2.2, hBv.1, hBv.2.1, hBv.2.2, neg_sq, habs1, habs2]
  ring

/-- **CERTIFIED `k = 3` EXTREMAL BARRIER**: `Φ₃(781/1000, ..., 1) > 5979.85`! -/
theorem phi3_extremal_barrier :
    (597985 / 100 : ℝ) < phiNormProd (uFam3 (781 / 1000)) (vFam3 (781 / 1000)) := by
  rw [phi3_collapsed_exact (by norm_num) (by norm_num)]
  norm_num

/-- **EXACT 127-FACTOR COLLAPSE OF `Φ₄(s, s, s, s; 4s - 3, 1, 1, 1)`**:
    For all `s ∈ [3/4, 1]`, all 127 conjugate factors collapse identically to:
      `Φ₄(s, s, s, s; 4s - 3, 1, 1, 1) = 2¹⁵⁹ · 3⁹ · s¹⁵ (4s - 1)³ (2s - 1)²¹ (4s - 3) (1 - s)³⁴ (3 - 2s)⁶ (3s - 1)¹² (3s - 2)¹² (2 - s)¹² (3 - s)⁴`! -/
theorem phi4_collapsed_exact {s : ℝ} (hs0 : 3 / 4 ≤ s) (hs1 : s ≤ 1) :
    phiNormProd (uFam4 s) (vFam4 s) =
      (2 : ℝ) ^ 159 * (3 : ℝ) ^ 9 * s ^ 15 * (4 * s - 1) ^ 3 * (2 * s - 1) ^ 21 * (4 * s - 3) *
        (1 - s) ^ 34 * (3 - 2 * s) ^ 6 * (3 * s - 1) ^ 12 * (3 * s - 2) ^ 12 *
        (2 - s) ^ 12 * (3 - s) ^ 4 := by
  let t1 : Fin 3 → Bool := ![true, true, false]
  let t2 : Fin 3 → Bool := ![true, false, true]
  let t3 : Fin 3 → Bool := ![false, true, true]
  let t4 : Fin 3 → Bool := ![true, false, false]
  let t5 : Fin 3 → Bool := ![false, true, false]
  let t6 : Fin 3 → Bool := ![false, false, true]
  let t7 : Fin 3 → Bool := ![false, false, false]
  have hI : (Finset.univ : Finset (Fin 3 → Bool)).erase (allPlus 3) = {t1, t2, t3, t4, t5, t6, t7} := by
    decide
  have hnodup : t1 ∉ ({t2, t3, t4, t5, t6, t7} : Finset _) ∧
      t2 ∉ ({t3, t4, t5, t6, t7} : Finset _) ∧ t3 ∉ ({t4, t5, t6, t7} : Finset _) ∧
      t4 ∉ ({t5, t6, t7} : Finset _) ∧ t5 ∉ ({t6, t7} : Finset _) ∧ t6 ∉ ({t7} : Finset _) := by
    decide
  have hS : ∑ j : Fin 4, uFam4 s j = 4 * s := by simp [uFam4]
  have hA1 : halfSignSum t1 (uFam4 s) = 2 * s := by simp [halfSignSum, uFam4, t1, signVal, Fin.sum_univ_three]; ring
  have hA2 : halfSignSum t2 (uFam4 s) = 2 * s := by simp [halfSignSum, uFam4, t2, signVal, Fin.sum_univ_three]; ring
  have hA3 : halfSignSum t3 (uFam4 s) = 2 * s := by simp [halfSignSum, uFam4, t3, signVal, Fin.sum_univ_three]; ring
  have hA4 : halfSignSum t4 (uFam4 s) = 0 := by simp [halfSignSum, uFam4, t4, signVal, Fin.sum_univ_three]
  have hA5 : halfSignSum t5 (uFam4 s) = 0 := by simp [halfSignSum, uFam4, t5, signVal, Fin.sum_univ_three]
  have hA6 : halfSignSum t6 (uFam4 s) = 0 := by simp [halfSignSum, uFam4, t6, signVal, Fin.sum_univ_three]
  have hA7 : halfSignSum t7 (uFam4 s) = -(2 * s) := by simp [halfSignSum, uFam4, t7, signVal, Fin.sum_univ_three]; ring
  have hB1 : halfSignSum t1 (vFam4 s) = 4 * s - 2 := by simp [halfSignSum, vFam4, t1, signVal, Fin.sum_univ_three]; ring
  have hB2 : halfSignSum t2 (vFam4 s) = 4 * s - 2 := by simp [halfSignSum, vFam4, t2, signVal, Fin.sum_univ_three]; ring
  have hB3 : halfSignSum t3 (vFam4 s) = 4 * s - 2 := by simp [halfSignSum, vFam4, t3, signVal, Fin.sum_univ_three]; ring
  have hB4 : halfSignSum t4 (vFam4 s) = 4 * s - 4 := by simp [halfSignSum, vFam4, t4, signVal, Fin.sum_univ_three]; ring
  have hB5 : halfSignSum t5 (vFam4 s) = 4 * s - 4 := by simp [halfSignSum, vFam4, t5, signVal, Fin.sum_univ_three]; ring
  have hB6 : halfSignSum t6 (vFam4 s) = 4 * s - 4 := by simp [halfSignSum, vFam4, t6, signVal, Fin.sum_univ_three]; ring
  have hB7 : halfSignSum t7 (vFam4 s) = 4 * s - 6 := by simp [halfSignSum, vFam4, t7, signVal, Fin.sum_univ_three]; ring
  -- Evaluate the 6 distinct absolute values on `[3/4, 1]`
  have ha1 : |(2 * s) ^ 2 - (4 * s - 2) ^ 2| = 4 * (3 * s - 1) * (1 - s) := by
    have h : (2 * s) ^ 2 - (4 * s - 2) ^ 2 = 4 * (3 * s - 1) * (1 - s) := by ring
    rw [h, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))]
  have ha2 : |(2 * s) ^ 2 - (4 * s - 4) ^ 2| = 4 * (3 * s - 2) * (2 - s) := by
    have h : (2 * s) ^ 2 - (4 * s - 4) ^ 2 = 4 * (3 * s - 2) * (2 - s) := by ring
    rw [h, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))]
  have ha3 : |(2 * s) ^ 2 - (4 * s - 6) ^ 2| = 12 * (1 - s) * (3 - s) := by
    have h : (2 * s) ^ 2 - (4 * s - 6) ^ 2 = -(12 * (1 - s) * (3 - s)) := by ring
    rw [h, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))]
  have hb1 : |(0 : ℝ) ^ 2 - (4 * s - 2) ^ 2| = 4 * (2 * s - 1) ^ 2 := by
    have h : (0 : ℝ) ^ 2 - (4 * s - 2) ^ 2 = -(4 * (2 * s - 1) ^ 2) := by ring
    rw [h, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
  have hb2 : |(0 : ℝ) ^ 2 - (4 * s - 4) ^ 2| = 16 * (1 - s) ^ 2 := by
    have h : (0 : ℝ) ^ 2 - (4 * s - 4) ^ 2 = -(16 * (1 - s) ^ 2) := by ring
    rw [h, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
  have hb3 : |(0 : ℝ) ^ 2 - (4 * s - 6) ^ 2| = 4 * (3 - 2 * s) ^ 2 := by
    have h : (0 : ℝ) ^ 2 - (4 * s - 6) ^ 2 = -(4 * (3 - 2 * s) ^ 2) := by ring
    rw [h, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
  have hr1 : (4 * s) ^ 2 - (4 * s - 2) ^ 2 = 4 * (4 * s - 1) := by ring
  have hr2 : (4 * s) ^ 2 - (4 * s - 4) ^ 2 = 16 * (2 * s - 1) := by ring
  have hr3 : (4 * s) ^ 2 - (4 * s - 6) ^ 2 = 12 * (4 * s - 3) := by ring
  have hc1 : (4 * s) ^ 2 - (2 * s) ^ 2 = 12 * s ^ 2 := by ring
  have hc2 : (4 * s) ^ 2 - (0 : ℝ) ^ 2 = 16 * s ^ 2 := by ring
  dsimp only [phiNormProd]
  rw [hS, hI]
  simp only [Finset.prod_insert hnodup.1, Finset.prod_insert hnodup.2.1, Finset.prod_insert hnodup.2.2.1,
    Finset.prod_insert hnodup.2.2.2.1, Finset.prod_insert hnodup.2.2.2.2.1,
    Finset.prod_insert hnodup.2.2.2.2.2, Finset.prod_singleton,
    hA1, hA2, hA3, hA4, hA5, hA6, hA7, hB1, hB2, hB3, hB4, hB5, hB6, hB7,
    neg_sq, ha1, ha2, ha3, hb1, hb2, hb3, hr1, hr2, hr3, hc1, hc2]
  -- Abstract each linear factor as an atomic variable so `ring` verifies pure monomial exponents in < 1ms!
  generalize 4 * s - 1 = f1
  generalize 2 * s - 1 = f2
  generalize 4 * s - 3 = f3
  generalize 1 - s = f4
  generalize 3 - 2 * s = f5
  generalize 3 * s - 1 = f6
  generalize 3 * s - 2 = f7
  generalize 2 - s = f8
  generalize 3 - s = f9
  ring

/-- **CERTIFIED `k = 4` EXTREMAL BARRIER**:
    `Φ₄(8184/10000, ..., 1) > 8.6937 × 10²²` (exact stationary value `8.69378863... × 10²²`),
    proving that ANY universal upper bound on `Φ₄` over `[0, 1]⁸` MUST exceed `8.6937 × 10²²`! -/
theorem phi4_extremal_barrier :
    (86937 : ℝ) * 10 ^ 18 < phiNormProd (uFam4 (8184 / 10000)) (vFam4 (8184 / 10000)) := by
  rw [phi4_collapsed_exact (by norm_num) (by norm_num)]
  norm_num

end SSRExact
