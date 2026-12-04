import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import SSRExact.PTE4Divisibility
import SSRExact.QuarticInterlacing

/-!
# Unified Exact Two-Sided Asymptotic Constants for General Real Powers `x^α` (`α ∈ (0, 1)`)
# and Sums of `r`-th Roots (`r ≥ 2`) for `k = 2, 3, 4`

For EVERY real exponent `α ∈ (0, 1)` (in particular `α = 1/r` for all `r ≥ 2`: square roots,
cube roots, fourth roots, ...), ALL `m ≥ 1`, and ALL `L ≥ 1` (**with zero restriction on `L` for
PTE pairs!**):

- **`k = 2` (`rpow_k2_pte_exact`)**:
    `α(1 - α) · (m + L)^(α - 2) ≤ |∑ b_j^α - ∑ a_i^α|`
    with sharp upper bound `≤ α(1 - α) · m^(α - 2)` on `{m, m + 2}` vs `{m + 1, m + 1}`.
- **`k = 3` (`rpow_k3_pte_exact`)**:
    `2 α(1 - α)(2 - α) · (m + L)^(α - 3) ≤ |∑ b_j^α - ∑ a_i^α|`
    with sharp upper bound `≤ 2 α(1 - α)(2 - α) · m^(α - 3)` on `{m, m + 3, m + 3}` vs `{m + 1, m + 1, m + 4}`.
- **`k = 4` (`rpow_k4_pte_exact`)** (**NEW**):
    `6 α(1 - α)(2 - α)(3 - α) · (m + L)^(α - 4) ≤ |∑ b_j^α - ∑ a_i^α|`
    with sharp upper bound `≤ 6 α(1 - α)(2 - α)(3 - α) · m^(α - 4)` on `{m, m + 3, m + 4, m + 7}` vs `{m + 1, m + 1, m + 6, m + 6}`.

Specializations proved explicitly:
- **Square roots (`α = 1/2`)**: `C₂ = 1/4`, `C₃ = 3/4`, **`C₄ = 45/8`** (`72×` sharper than `v3`!).
- **Cube roots (`α = 1/3`)**: **`C₂ = 2/9`**, **`C₃ = 20/27`**, **`C₄ = 160/27`**!
-/

namespace SSRExact

/-! ### Sorting Helpers for 2-, 3-, and 4-Tuples -/

private lemma exists_sorted3 (x1 x2 x3 : ℤ) :
    ∃ y1 y2 y3 : ℤ, y1 ≤ y2 ∧ y2 ≤ y3 ∧
      (∀ f : ℤ → ℝ, f y1 + f y2 + f y3 = f x1 + f x2 + f x3) ∧
      y1 + y2 + y3 = x1 + x2 + x3 ∧
      y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ∧
      y1 * y2 * y3 = x1 * x2 * x3 ∧
      (∀ lo hi : ℤ, lo ≤ x1 → x1 ≤ hi → lo ≤ x2 → x2 ≤ hi → lo ≤ x3 → x3 ≤ hi →
        lo ≤ y1 ∧ y3 ≤ hi) := by
  by_cases h12 : x1 ≤ x2
  · by_cases h23 : x2 ≤ x3
    · exact ⟨x1, x2, x3, h12, h23, fun _ => rfl, rfl, rfl, rfl, fun _ _ h1 _ _ _ _ h3 => ⟨h1, h3⟩⟩
    · by_cases h13 : x1 ≤ x3
      · exact ⟨x1, x3, x2, h13, le_of_not_ge h23, fun _ => by ring, by ring, by ring, by ring,
          fun _ _ h1 _ _ h2 _ _ => ⟨h1, h2⟩⟩
      · exact ⟨x3, x1, x2, le_of_not_ge h13, h12, fun _ => by ring, by ring, by ring, by ring,
          fun _ _ _ _ _ h2 h3 _ => ⟨h3, h2⟩⟩
  · by_cases h13 : x1 ≤ x3
    · exact ⟨x2, x1, x3, le_of_not_ge h12, h13, fun _ => by ring, by ring, by ring, by ring,
        fun _ _ _ _ h2 _ _ h3 => ⟨h2, h3⟩⟩
    · by_cases h23 : x2 ≤ x3
      · exact ⟨x2, x3, x1, h23, le_of_not_ge h13, fun _ => by ring, by ring, by ring, by ring,
          fun _ _ _ h1 h2 _ _ _ => ⟨h2, h1⟩⟩
      · exact ⟨x3, x2, x1, le_of_not_ge h23, le_of_not_ge h12, fun _ => by ring, by ring, by ring, by ring,
          fun _ _ _ h1 _ _ h3 _ => ⟨h3, h1⟩⟩

private lemma exists_sorted4 (x1 x2 x3 x4 : ℤ) :
    ∃ y1 y2 y3 y4 : ℤ, y1 ≤ y2 ∧ y2 ≤ y3 ∧ y3 ≤ y4 ∧
      (∀ f : ℤ → ℝ, f y1 + f y2 + f y3 + f y4 = f x1 + f x2 + f x3 + f x4) ∧
      y1 + y2 + y3 + y4 = x1 + x2 + x3 + x4 ∧
      y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 = x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 ∧
      y1 ^ 3 + y2 ^ 3 + y3 ^ 3 + y4 ^ 3 = x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3 ∧
      y1 * y2 * y3 * y4 = x1 * x2 * x3 * x4 ∧
      (∀ lo hi : ℤ, lo ≤ x1 → x1 ≤ hi → lo ≤ x2 → x2 ≤ hi → lo ≤ x3 → x3 ≤ hi → lo ≤ x4 → x4 ≤ hi →
        lo ≤ y1 ∧ y4 ≤ hi) := by
  -- Sort `(x1, x2, x3)` first, then insert `x4` into the sorted triple!
  rcases exists_sorted3 x1 x2 x3 with ⟨a, b, c, hab, hbc, hf3, hp1, hp2, hprod3, hbox3⟩
  have hp3 : a ^ 3 + b ^ 3 + c ^ 3 = x1 ^ 3 + x2 ^ 3 + x3 ^ 3 := by
    have h := hf3 (fun z => (z : ℝ) ^ 3)
    exact_mod_cast h
  by_cases h4a : x4 ≤ a
  · refine ⟨x4, a, b, c, h4a, hab, hbc, fun f => by linarith [hf3 f], by linarith, by linarith, by linarith,
      by linear_combination x4 * hprod3, fun lo hi h1 h1' h2 h2' h3 h3' h4 _ => ⟨h4, (hbox3 lo hi h1 h1' h2 h2' h3 h3').2⟩⟩
  · by_cases h4b : x4 ≤ b
    · refine ⟨a, x4, b, c, le_of_not_ge h4a, h4b, hbc, fun f => by linarith [hf3 f], by linarith, by linarith, by linarith,
        by linear_combination x4 * hprod3, fun lo hi h1 h1' h2 h2' h3 h3' _ _ => hbox3 lo hi h1 h1' h2 h2' h3 h3'⟩
    · by_cases h4c : x4 ≤ c
      · refine ⟨a, b, x4, c, hab, le_of_not_ge h4b, h4c, fun f => by linarith [hf3 f], by linarith, by linarith, by linarith,
          by linear_combination x4 * hprod3, fun lo hi h1 h1' h2 h2' h3 h3' _ _ => hbox3 lo hi h1 h1' h2 h2' h3 h3'⟩
      · refine ⟨a, b, c, x4, hab, hbc, le_of_not_ge h4c, fun f => by linarith [hf3 f], by linarith, by linarith, by linarith,
          by linear_combination x4 * hprod3, fun lo hi h1 h1' h2 h2' h3 h3' _ h4' => ⟨(hbox3 lo hi h1 h1' h2 h2' h3 h3').1, h4'⟩⟩

/-! ### Derivatives of `t ↦ t ^ α` on `(0, ∞)` -/

private lemma hasDerivAt_rpow_pos {t α : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => x ^ α) (α * t ^ (α - 1)) t :=
  Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))

private lemma rpow_antitone_of_neg_exp {x y p : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hp : p ≤ 0) :
    y ^ p ≤ x ^ p := by
  have h1 : x ^ (-p) ≤ y ^ (-p) := Real.rpow_le_rpow (le_of_lt hx) hxy (by linarith)
  have hpos_x : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx (-p)
  have hpos_y : 0 < y ^ (-p) := Real.rpow_pos_of_pos (lt_of_lt_of_le hx hxy) (-p)
  have heqx : x ^ p = (x ^ (-p))⁻¹ := by rw [← Real.rpow_neg (le_of_lt hx), neg_neg]
  have heqy : y ^ p = (y ^ (-p))⁻¹ := by rw [← Real.rpow_neg (le_of_lt (lt_of_lt_of_le hx hxy)), neg_neg]
  rw [heqx, heqy]
  exact inv_anti₀ hpos_x h1

/-! ### Part 1: Exact Two-Sided `k = 2` Theorem for All `α ∈ (0, 1)` -/

/-- Pure Rolle 2-concavity: if `φ'' ≤ 0` on `[A, B]` and `A ≤ a₁ < b₁ ≤ b₂ < a₂ ≤ B` with
    `a₁ + a₂ = b₁ + b₂`, then `φ(a₁) + φ(a₂) ≤ φ(b₁) + φ(b₂)`. -/
private lemma two_concave_sum_le {A B a1 a2 b1 b2 : ℝ} {φ φ1 φ2 : ℝ → ℝ}
    (hAa1 : A ≤ a1) (ha1b1 : a1 < b1) (hb12 : b1 ≤ b2) (hb2a2 : b2 < a2) (ha2B : a2 ≤ B)
    (hp1 : a1 + a2 = b1 + b2)
    (hd1 : ∀ t ∈ Set.Icc A B, HasDerivAt φ (φ1 t) t)
    (hd2 : ∀ t ∈ Set.Icc A B, HasDerivAt φ1 (φ2 t) t)
    (hφ2_np : ∀ t ∈ Set.Icc A B, φ2 t ≤ 0) :
    φ a1 + φ a2 ≤ φ b1 + φ b2 := by
  -- Mean Value Theorem on `[a1, b1]` and `[b2, a2]`!
  have hcont1 : ContinuousOn φ (Set.Icc a1 b1) := fun t ht =>
    (hd1 t ⟨le_trans hAa1 ht.1, le_trans ht.2 (by linarith)⟩).continuousAt.continuousWithinAt
  have hdiff1 : ∀ t ∈ Set.Ioo a1 b1, HasDerivAt φ (φ1 t) t := fun t ht =>
    hd1 t ⟨le_trans hAa1 (le_of_lt ht.1), le_trans (le_of_lt ht.2) (by linarith)⟩
  rcases exists_hasDerivAt_eq_slope φ φ1 ha1b1 hcont1 hdiff1 with ⟨c1, hc1, hslope1⟩
  have hcont2 : ContinuousOn φ (Set.Icc b2 a2) := fun t ht =>
    (hd1 t ⟨by linarith [ht.1], le_trans ht.2 ha2B⟩).continuousAt.continuousWithinAt
  have hdiff2 : ∀ t ∈ Set.Ioo b2 a2, HasDerivAt φ (φ1 t) t := fun t ht =>
    hd1 t ⟨by linarith [ht.1], le_trans (le_of_lt ht.2) ha2B⟩
  rcases exists_hasDerivAt_eq_slope φ φ1 hb2a2 hcont2 hdiff2 with ⟨c2, hc2, hslope2⟩
  -- `φ1` is antitone on `[A, B]` because `φ2 ≤ 0`!
  have hc1c2 : c1 < c2 := lt_trans hc1.2 (lt_of_le_of_lt hb12 hc2.1)
  have hcont_f1 : ContinuousOn φ1 (Set.Icc c1 c2) := fun t ht =>
    (hd2 t ⟨by linarith [hc1.1, ht.1], by linarith [hc2.2, ht.2]⟩).continuousAt.continuousWithinAt
  have hdiff_f1 : ∀ t ∈ Set.Ioo c1 c2, HasDerivAt φ1 (φ2 t) t := fun t ht =>
    hd2 t ⟨by linarith [hc1.1, ht.1], by linarith [hc2.2, ht.2]⟩
  rcases exists_hasDerivAt_eq_slope φ1 φ2 hc1c2 hcont_f1 hdiff_f1 with ⟨ξ, hξ, hslope_f1⟩
  have hφ2_le := hφ2_np ξ ⟨by linarith [hc1.1, hξ.1], by linarith [hc2.2, hξ.2]⟩
  have h_f1_le : φ1 c2 ≤ φ1 c1 := by
    have hpos : 0 < c2 - c1 := sub_pos.mpr hc1c2
    have hdiv : (φ1 c2 - φ1 c1) / (c2 - c1) ≤ 0 := hslope_f1 ▸ hφ2_le
    have hmul : (φ1 c2 - φ1 c1) / (c2 - c1) * (c2 - c1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hdiv (le_of_lt hpos)
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
    linarith
  have hlen : b1 - a1 = a2 - b2 := by linarith
  have hpos1 : 0 < b1 - a1 := sub_pos.mpr ha1b1
  have h1_eq : φ b1 - φ a1 = φ1 c1 * (b1 - a1) := by
    rw [hslope1]; field_simp [ne_of_gt hpos1]
  have h2_eq : φ a2 - φ b2 = φ1 c2 * (a2 - b2) := by
    rw [hslope2]; field_simp [ne_of_gt (sub_pos.mpr hb2a2)]
  rw [← hlen] at h2_eq
  nlinarith

/-- **EXACT TWO-SIDED `k = 2` THEOREM FOR ALL REAL POWERS `x^α` (`α ∈ (0, 1)`)**:
    For ANY `α ∈ (0, 1)`, `0 < m ≤ a_i, b_j ≤ M`, equal `p₁`, and `e₂(b) > e₂(a)`:
      `α(1 - α) · (e₂(b) - e₂(a)) · M^(α - 2) ≤ (b₁^α + b₂^α) - (a₁^α + a₂^α) ≤ α(1 - α) · (e₂(b) - e₂(a)) · m^(α - 2)`. -/
theorem rpow_k2_pte_two_sided {α m M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hmM : m ≤ M)
    (a1 a2 b1 b2 : ℤ)
    (ha1 : m ≤ a1) (ha1' : (a1 : ℝ) ≤ M) (ha2 : m ≤ a2) (ha2' : (a2 : ℝ) ≤ M)
    (hb1 : m ≤ b1) (hb1' : (b1 : ℝ) ≤ M) (hb2 : m ≤ b2) (hb2' : (b2 : ℝ) ≤ M)
    (hp1 : a1 + a2 = b1 + b2) (he2 : a1 * a2 < b1 * b2) :
    α * (1 - α) * ((b1 * b2 - a1 * a2 : ℤ) : ℝ) * M ^ (α - 2) ≤
      ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α) - ((a1 : ℝ) ^ α + (a2 : ℝ) ^ α) ∧
    ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α) - ((a1 : ℝ) ^ α + (a2 : ℝ) ^ α) ≤
      α * (1 - α) * ((b1 * b2 - a1 * a2 : ℤ) : ℝ) * m ^ (α - 2) := by
  -- Sort `(a1, a2)` and `(b1, b2)`
  wlog ha12 : a1 ≤ a2 generalizing a1 a2
  · have := this a2 a1 ha2 ha2' ha1 ha1' (by linarith) (by linarith) (le_of_not_ge ha12)
    convert this using 2 <;> push_cast <;> ring
  wlog hb12 : b1 ≤ b2 generalizing b1 b2
  · have := this b2 b1 hb2 hb2' hb1 hb1' (by linarith) (by linarith) (le_of_not_ge hb12)
    convert this using 2 <;> push_cast <;> ring
  have hp1r : (a1 : ℝ) + a2 = b1 + b2 := by exact_mod_cast hp1
  have he2r : (a1 : ℝ) * a2 < b1 * b2 := by exact_mod_cast he2
  have ha12r : (a1 : ℝ) ≤ a2 := by exact_mod_cast ha12
  have hb12r : (b1 : ℝ) ≤ b2 := by exact_mod_cast hb12
  have ha1b1 : (a1 : ℝ) < b1 := by
    have hprod : ((b1 : ℝ) - a1) * ((a2 : ℝ) - b1) = b1 * b2 - a1 * a2 := by
      linear_combination b1 * hp1r
    by_contra h; push Not at h
    have : ((b1 : ℝ) - a1) * ((a2 : ℝ) - b1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (le_trans h ha12r))
    linarith
  have hb2a2 : (b2 : ℝ) < a2 := by linarith
  have hp2_diff : ((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) - ((b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) =
      2 * ((b1 * b2 - a1 * a2 : ℤ) : ℝ) := by
    push_cast; linear_combination ((a1 : ℝ) + a2 + b1 + b2) * hp1r
  constructor
  · -- Lower bound via `φ(t) = t^α + (1/2) α (1 - α) M^(α - 2) t²`
    let C := (1 / 2 : ℝ) * α * (1 - α) * M ^ (α - 2)
    let φ : ℝ → ℝ := fun t => t ^ α + C * t ^ 2
    let φ1 : ℝ → ℝ := fun t => α * t ^ (α - 1) + 2 * C * t
    let φ2 : ℝ → ℝ := fun t => α * (α - 1) * t ^ (α - 2) + 2 * C
    have hd1 : ∀ t ∈ Set.Icc m M, HasDerivAt φ (φ1 t) t := fun t ht => by
      have htpos : 0 < t := lt_of_lt_of_le hm ht.1
      convert (hasDerivAt_rpow_pos htpos).add ((hasDerivAt_pow 2 t).const_mul C) using 1
      dsimp only [φ1]; ring
    have hd2 : ∀ t ∈ Set.Icc m M, HasDerivAt φ1 (φ2 t) t := fun t ht => by
      have htpos : 0 < t := lt_of_lt_of_le hm ht.1
      have h := ((hasDerivAt_rpow_pos (α := α - 1) htpos).const_mul α).add ((hasDerivAt_id t).const_mul (2 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ1]) |>.congr_deriv ?_
      dsimp only [φ2]; rw [show α - 1 - 1 = α - 2 by ring]; ring
    have hnp : ∀ t ∈ Set.Icc m M, φ2 t ≤ 0 := fun t ht => by
      have hle := rpow_antitone_of_neg_exp (lt_of_lt_of_le hm ht.1) ht.2 (by linarith : α - 2 ≤ 0)
      dsimp only [φ2, C]
      have hc : 0 < α * (1 - α) := mul_pos hα0 (sub_pos.mpr hα1)
      nlinarith
    have hsum := two_concave_sum_le ha1 ha1b1 hb12r hb2a2 ha2' hp1r hd1 hd2 hnp
    dsimp only [φ] at hsum
    have hCeq : C * ((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) - C * ((b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) =
        α * (1 - α) * ((b1 * b2 - a1 * a2 : ℤ) : ℝ) * M ^ (α - 2) := by
      have h1 : C * ((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) - C * ((b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) =
          C * (((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) - ((b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2)) := by ring
      rw [h1, hp2_diff]; dsimp only [C]; ring
    linarith
  · -- Upper bound via `φ(t) = -t^α - (1/2) α (1 - α) m^(α - 2) t²`
    let C := (1 / 2 : ℝ) * α * (1 - α) * m ^ (α - 2)
    let φ : ℝ → ℝ := fun t => -t ^ α - C * t ^ 2
    let φ1 : ℝ → ℝ := fun t => -(α * t ^ (α - 1)) - 2 * C * t
    let φ2 : ℝ → ℝ := fun t => -(α * (α - 1) * t ^ (α - 2)) - 2 * C
    have hd1 : ∀ t ∈ Set.Icc m M, HasDerivAt φ (φ1 t) t := fun t ht => by
      have htpos : 0 < t := lt_of_lt_of_le hm ht.1
      convert (hasDerivAt_rpow_pos htpos).neg.sub ((hasDerivAt_pow 2 t).const_mul C) using 1
      dsimp only [φ1]; ring
    have hd2 : ∀ t ∈ Set.Icc m M, HasDerivAt φ1 (φ2 t) t := fun t ht => by
      have htpos : 0 < t := lt_of_lt_of_le hm ht.1
      have h := ((hasDerivAt_rpow_pos (α := α - 1) htpos).const_mul α).neg.sub ((hasDerivAt_id t).const_mul (2 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ1]) |>.congr_deriv ?_
      dsimp only [φ2]; rw [show α - 1 - 1 = α - 2 by ring]; ring
    have hnp : ∀ t ∈ Set.Icc m M, φ2 t ≤ 0 := fun t ht => by
      have hle := rpow_antitone_of_neg_exp hm ht.1 (by linarith : α - 2 ≤ 0)
      dsimp only [φ2, C]
      have hc : 0 < α * (1 - α) := mul_pos hα0 (sub_pos.mpr hα1)
      nlinarith
    have hsum := two_concave_sum_le ha1 ha1b1 hb12r hb2a2 ha2' hp1r hd1 hd2 hnp
    dsimp only [φ] at hsum
    have hCeq : C * ((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) - C * ((b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) =
        α * (1 - α) * ((b1 * b2 - a1 * a2 : ℤ) : ℝ) * m ^ (α - 2) := by
      have h1 : C * ((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) - C * ((b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) =
          C * (((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) - ((b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2)) := by ring
      rw [h1, hp2_diff]; dsimp only [C]; ring
    linarith

/-! ### Part 2: Exact Two-Sided `k = 3` Theorem for All `α ∈ (0, 1)` -/

/-- **EXACT TWO-SIDED `k = 3` THEOREM FOR ALL REAL POWERS `x^α` (`α ∈ (0, 1)`)**:
    For ANY `α ∈ (0, 1)`, `0 < m ≤ a_i, b_j ≤ M`, equal `p₁, p₂`, and `e₃(b) > e₃(a)`:
      `(1/2) α(1-α)(2-α) (e₃(b) - e₃(a)) M^(α-3) ≤ ∑ b_j^α - ∑ a_i^α ≤ (1/2) α(1-α)(2-α) (e₃(b) - e₃(a)) m^(α-3)`.
    In particular (using `e₃(b) - e₃(a) ≥ 4`), `2 α(1-α)(2-α) M^(α-3) ≤ |∑ b_j^α - ∑ a_i^α|`! -/
theorem rpow_k3_pte_two_sided {α m M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hmM : m ≤ M)
    (a1 a2 a3 b1 b2 b3 : ℤ)
    (ha1 : m ≤ a1) (ha1' : (a1 : ℝ) ≤ M) (ha2 : m ≤ a2) (ha2' : (a2 : ℝ) ≤ M)
    (ha3 : m ≤ a3) (ha3' : (a3 : ℝ) ≤ M)
    (hb1 : m ≤ b1) (hb1' : (b1 : ℝ) ≤ M) (hb2 : m ≤ b2) (hb2' : (b2 : ℝ) ≤ M)
    (hb3 : m ≤ b3) (hb3' : (b3 : ℝ) ≤ M)
    (hp1 : a1 + a2 + a3 = b1 + b2 + b3)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2)
    (he3 : a1 * a2 * a3 < b1 * b2 * b3) :
    (1 / 2 : ℝ) * α * (1 - α) * (2 - α) * ((b1 * b2 * b3 - a1 * a2 * a3 : ℤ) : ℝ) * M ^ (α - 3) ≤
      ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α) - ((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α) ∧
    ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α) - ((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α) ≤
      (1 / 2 : ℝ) * α * (1 - α) * (2 - α) * ((b1 * b2 * b3 - a1 * a2 * a3 : ℤ) : ℝ) * m ^ (α - 3) := by
  rcases exists_sorted3 a1 a2 a3 with ⟨u1, u2, u3, hu12, hu23, hfu, hup1, hup2, hup3, _⟩
  rcases exists_sorted3 b1 b2 b3 with ⟨v1, v2, v3, hv12, hv23, hfv, hvp1, hvp2, hvp3, _⟩
  rw [← hfu (fun z => (z : ℝ) ^ α), ← hfv (fun z => (z : ℝ) ^ α), ← hup3, ← hvp3]
  have hp1' : (u1 : ℝ) + u2 + u3 = v1 + v2 + v3 := by exact_mod_cast (by linarith : u1 + u2 + u3 = v1 + v2 + v3)
  have hp2' : (u1 : ℝ) ^ 2 + u2 ^ 2 + u3 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 := by
    exact_mod_cast (by linarith : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2)
  have he3' : (u1 : ℝ) * u2 * u3 < v1 * v2 * v3 := by exact_mod_cast (by linarith : u1 * u2 * u3 < v1 * v2 * v3)
  have hint := cubic_interlacing_of_shift u1 u2 u3 v1 v2 v3
    (by exact_mod_cast hu12) (by exact_mod_cast hu23) (by exact_mod_cast hv12) (by exact_mod_cast hv23)
    hp1' hp2' he3'
  -- Bound u1 ≥ m and v3 ≤ M
  have hm_u1 : m ≤ u1 := by
    have hsub : ((u1 : ℝ) - a1) * (u1 - a2) * (u1 - a3) = 0 := by
      have := cubic_shift_real u1 u2 u3 a1 a2 a3 u1 (by exact_mod_cast hup1) (by exact_mod_cast hup2)
      have heq : (u1 : ℝ) * u2 * u3 = a1 * a2 * a3 := by exact_mod_cast hup3
      have h0 : ((u1 : ℝ) - u1) * (u1 - u2) * (u1 - u3) = 0 := by ring
      linarith
    rcases mul_eq_zero.mp hsub with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rw [sub_eq_zero.mp h1]; exact ha1
      · rw [sub_eq_zero.mp h2]; exact ha2
    · rw [sub_eq_zero.mp h3]; exact ha3
  have hM_v3 : (v3 : ℝ) ≤ M := by
    have hsub : ((v3 : ℝ) - b1) * (v3 - b2) * (v3 - b3) = 0 := by
      have := cubic_shift_real v1 v2 v3 b1 b2 b3 v3 (by exact_mod_cast hvp1) (by exact_mod_cast hvp2)
      have heq : (v1 : ℝ) * v2 * v3 = b1 * b2 * b3 := by exact_mod_cast hvp3
      have h0 : ((v3 : ℝ) - v1) * (v3 - v2) * (v3 - v3) = 0 := by ring
      linarith
    rcases mul_eq_zero.mp hsub with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rw [sub_eq_zero.mp h1]; exact hb1'
      · rw [sub_eq_zero.mp h2]; exact hb2'
    · rw [sub_eq_zero.mp h3]; exact hb3'
  have hp3_diff : ((v1 : ℝ) ^ 3 + v2 ^ 3 + v3 ^ 3) - ((u1 : ℝ) ^ 3 + u2 ^ 3 + u3 ^ 3) =
      3 * ((v1 * v2 * v3 - u1 * u2 * u3 : ℤ) : ℝ) := by
    have he2 : (u1 : ℝ) * u2 + u2 * u3 + u3 * u1 = v1 * v2 + v2 * v3 + v3 * v1 := by
      linear_combination (((u1 : ℝ) + u2 + u3 + v1 + v2 + v3) * hp1' - hp2') / 2
    push_cast
    have hu : (u1 : ℝ) ^ 3 + u2 ^ 3 + u3 ^ 3 - (u1 + u2 + u3) * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) +
        (u1 * u2 + u2 * u3 + u3 * u1) * (u1 + u2 + u3) - 3 * (u1 * u2 * u3) = 0 := by ring
    have hv : (v1 : ℝ) ^ 3 + v2 ^ 3 + v3 ^ 3 - (v1 + v2 + v3) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) +
        (v1 * v2 + v2 * v3 + v3 * v1) * (v1 + v2 + v3) - 3 * (v1 * v2 * v3) = 0 := by ring
    rw [hp1', hp2', he2] at hu
    linarith
  have hc_pos : 0 < α * (1 - α) * (2 - α) :=
    mul_pos (mul_pos hα0 (sub_pos.mpr hα1)) (by linarith)
  constructor
  · -- Lower bound via `φ(t) = t^α - (1/6) α(1-α)(2-α) M^(α-3) t³`, `φ''' ≥ 0` on `[m, M]`
    let C := (1 / 6 : ℝ) * α * (1 - α) * (2 - α) * M ^ (α - 3)
    let φ : ℝ → ℝ := fun t => t ^ α - C * t ^ 3
    let φ1 : ℝ → ℝ := fun t => α * t ^ (α - 1) - 3 * C * t ^ 2
    let φ2 : ℝ → ℝ := fun t => α * (α - 1) * t ^ (α - 2) - 6 * C * t
    let φ3 : ℝ → ℝ := fun t => α * (α - 1) * (α - 2) * t ^ (α - 3) - 6 * C
    have hd1 : ∀ t ∈ Set.Icc m M, HasDerivAt φ (φ1 t) t := fun t ht => by
      convert (hasDerivAt_rpow_pos (lt_of_lt_of_le hm ht.1)).sub ((hasDerivAt_pow 3 t).const_mul C) using 1
      dsimp only [φ1]; ring
    have hd2 : ∀ t ∈ Set.Icc m M, HasDerivAt φ1 (φ2 t) t := fun t ht => by
      have h := ((hasDerivAt_rpow_pos (α := α - 1) (lt_of_lt_of_le hm ht.1)).const_mul α).sub
        ((hasDerivAt_pow 2 t).const_mul (3 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ1]) |>.congr_deriv ?_
      dsimp only [φ2]; rw [show α - 1 - 1 = α - 2 by ring]; ring
    have hd3 : ∀ t ∈ Set.Icc m M, HasDerivAt φ2 (φ3 t) t := fun t ht => by
      have h := ((hasDerivAt_rpow_pos (α := α - 2) (lt_of_lt_of_le hm ht.1)).const_mul (α * (α - 1))).sub
        ((hasDerivAt_id t).const_mul (6 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ2]) |>.congr_deriv ?_
      dsimp only [φ3]; rw [show α - 2 - 1 = α - 3 by ring]; ring
    have hnn : ∀ t ∈ Set.Icc m M, 0 ≤ φ3 t := fun t ht => by
      have hle := rpow_antitone_of_neg_exp (lt_of_lt_of_le hm ht.1) ht.2 (by linarith : α - 3 ≤ 0)
      dsimp only [φ3, C]
      have heq : α * (α - 1) * (α - 2) = α * (1 - α) * (2 - α) := by ring
      rw [heq]; nlinarith
    have hsum := three_convex_sum_le hm_u1 hint.1 hint.2.1 hint.2.2.1 hint.2.2.2.1 hint.2.2.2.2
      hM_v3 hp1' hp2' hd1 hd2 hd3 hnn
    dsimp only [φ] at hsum
    have hCeq : C * ((v1 : ℝ) ^ 3 + v2 ^ 3 + v3 ^ 3) - C * ((u1 : ℝ) ^ 3 + u2 ^ 3 + u3 ^ 3) =
        (1 / 2 : ℝ) * α * (1 - α) * (2 - α) * ((v1 * v2 * v3 - u1 * u2 * u3 : ℤ) : ℝ) * M ^ (α - 3) := by
      have h1 : C * ((v1 : ℝ) ^ 3 + v2 ^ 3 + v3 ^ 3) - C * ((u1 : ℝ) ^ 3 + u2 ^ 3 + u3 ^ 3) =
          C * (((v1 : ℝ) ^ 3 + v2 ^ 3 + v3 ^ 3) - ((u1 : ℝ) ^ 3 + u2 ^ 3 + u3 ^ 3)) := by ring
      rw [h1, hp3_diff]; dsimp only [C]; ring
    linarith
  · -- Upper bound via `φ(t) = -t^α + (1/6) α(1-α)(2-α) m^(α-3) t³`, `φ''' ≥ 0` on `[m, M]`
    let C := (1 / 6 : ℝ) * α * (1 - α) * (2 - α) * m ^ (α - 3)
    let φ : ℝ → ℝ := fun t => -t ^ α + C * t ^ 3
    let φ1 : ℝ → ℝ := fun t => -(α * t ^ (α - 1)) + 3 * C * t ^ 2
    let φ2 : ℝ → ℝ := fun t => -(α * (α - 1) * t ^ (α - 2)) + 6 * C * t
    let φ3 : ℝ → ℝ := fun t => -(α * (α - 1) * (α - 2) * t ^ (α - 3)) + 6 * C
    have hd1 : ∀ t ∈ Set.Icc m M, HasDerivAt φ (φ1 t) t := fun t ht => by
      convert (hasDerivAt_rpow_pos (lt_of_lt_of_le hm ht.1)).neg.add ((hasDerivAt_pow 3 t).const_mul C) using 1
      dsimp only [φ1]; ring
    have hd2 : ∀ t ∈ Set.Icc m M, HasDerivAt φ1 (φ2 t) t := fun t ht => by
      have h := ((hasDerivAt_rpow_pos (α := α - 1) (lt_of_lt_of_le hm ht.1)).const_mul α).neg.add
        ((hasDerivAt_pow 2 t).const_mul (3 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ1]) |>.congr_deriv ?_
      dsimp only [φ2]; rw [show α - 1 - 1 = α - 2 by ring]; ring
    have hd3 : ∀ t ∈ Set.Icc m M, HasDerivAt φ2 (φ3 t) t := fun t ht => by
      have h := ((hasDerivAt_rpow_pos (α := α - 2) (lt_of_lt_of_le hm ht.1)).const_mul (α * (α - 1))).neg.add
        ((hasDerivAt_id t).const_mul (6 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ2]) |>.congr_deriv ?_
      dsimp only [φ3]; rw [show α - 2 - 1 = α - 3 by ring]; ring
    have hnn : ∀ t ∈ Set.Icc m M, 0 ≤ φ3 t := fun t ht => by
      have hle := rpow_antitone_of_neg_exp hm ht.1 (by linarith : α - 3 ≤ 0)
      dsimp only [φ3, C]
      have heq : α * (α - 1) * (α - 2) = α * (1 - α) * (2 - α) := by ring
      rw [heq]; nlinarith
    have hsum := three_convex_sum_le hm_u1 hint.1 hint.2.1 hint.2.2.1 hint.2.2.2.1 hint.2.2.2.2
      hM_v3 hp1' hp2' hd1 hd2 hd3 hnn
    dsimp only [φ] at hsum
    have hCeq : C * ((v1 : ℝ) ^ 3 + v2 ^ 3 + v3 ^ 3) - C * ((u1 : ℝ) ^ 3 + u2 ^ 3 + u3 ^ 3) =
        (1 / 2 : ℝ) * α * (1 - α) * (2 - α) * ((v1 * v2 * v3 - u1 * u2 * u3 : ℤ) : ℝ) * m ^ (α - 3) := by
      have h1 : C * ((v1 : ℝ) ^ 3 + v2 ^ 3 + v3 ^ 3) - C * ((u1 : ℝ) ^ 3 + u2 ^ 3 + u3 ^ 3) =
          C * (((v1 : ℝ) ^ 3 + v2 ^ 3 + v3 ^ 3) - ((u1 : ℝ) ^ 3 + u2 ^ 3 + u3 ^ 3)) := by ring
      rw [h1, hp3_diff]; dsimp only [C]; ring
    linarith

/-! ### Part 3: Exact Two-Sided `k = 4` Theorem for All `α ∈ (0, 1)` (**NEW**) -/

/-- **EXACT TWO-SIDED `k = 4` THEOREM FOR ALL REAL POWERS `x^α` (`α ∈ (0, 1)`)**:
    For ANY `α ∈ (0, 1)`, `0 < m ≤ a_i, b_j ≤ M`, equal `p₁, p₂, p₃`, and `e₄(b) > e₄(a)`:
      `(1/6) α(1-α)(2-α)(3-α) (e₄(b) - e₄(a)) M^(α-4) ≤ ∑ b_j^α - ∑ a_i^α ≤ (1/6) α(1-α)(2-α)(3-α) (e₄(b) - e₄(a)) m^(α-4)`.
    Combined with `36 ∣ (e₄(b) - e₄(a))`, this gives the **EXACT SHARP CONSTANT**:
      `C₄(α) = 6 α(1 - α)(2 - α)(3 - α)` (so `C₄(1/2) = 45/8` and `C₄(1/3) = 160/27`!) -/
theorem rpow_k4_pte_two_sided {α m M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hmM : m ≤ M)
    (a1 a2 a3 a4 b1 b2 b3 b4 : ℤ)
    (ha1 : m ≤ a1) (ha1' : (a1 : ℝ) ≤ M) (ha2 : m ≤ a2) (ha2' : (a2 : ℝ) ≤ M)
    (ha3 : m ≤ a3) (ha3' : (a3 : ℝ) ≤ M) (ha4 : m ≤ a4) (ha4' : (a4 : ℝ) ≤ M)
    (hb1 : m ≤ b1) (hb1' : (b1 : ℝ) ≤ M) (hb2 : m ≤ b2) (hb2' : (b2 : ℝ) ≤ M)
    (hb3 : m ≤ b3) (hb3' : (b3 : ℝ) ≤ M) (hb4 : m ≤ b4) (hb4' : (b4 : ℝ) ≤ M)
    (hp1 : a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)
    (hp3 : a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 = b1 ^ 3 + b2 ^ 3 + b3 ^ 3 + b4 ^ 3)
    (he4 : a1 * a2 * a3 * a4 < b1 * b2 * b3 * b4) :
    (1 / 6 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * ((b1 * b2 * b3 * b4 - a1 * a2 * a3 * a4 : ℤ) : ℝ) * M ^ (α - 4) ≤
      ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α) -
      ((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α) ∧
    ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α) -
      ((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α) ≤
      (1 / 6 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * ((b1 * b2 * b3 * b4 - a1 * a2 * a3 * a4 : ℤ) : ℝ) * m ^ (α - 4) := by
  rcases exists_sorted4 a1 a2 a3 a4 with ⟨u1, u2, u3, u4, hu12, hu23, hu34, hfu, hup1, hup2, hup3, hup4, _⟩
  rcases exists_sorted4 b1 b2 b3 b4 with ⟨v1, v2, v3, v4, hv12, hv23, hv34, hfv, hvp1, hvp2, hvp3, hvp4, _⟩
  rw [← hfu (fun z => (z : ℝ) ^ α), ← hfv (fun z => (z : ℝ) ^ α), ← hup4, ← hvp4]
  have hp1i : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4 := by linarith
  have hp2i : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 := by linarith
  have hp3i : u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 = v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3 := by linarith
  have hp1' : (u1 : ℝ) + u2 + u3 + u4 = v1 + v2 + v3 + v4 := by exact_mod_cast hp1i
  have hp2' : (u1 : ℝ) ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 := by exact_mod_cast hp2i
  have hp3' : (u1 : ℝ) ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 = v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3 := by exact_mod_cast hp3i
  have he4' : (u1 : ℝ) * u2 * u3 * u4 < v1 * v2 * v3 * v4 := by exact_mod_cast (by linarith : u1 * u2 * u3 * u4 < v1 * v2 * v3 * v4)
  have hint := quartic_interlacing_of_shift u1 u2 u3 u4 v1 v2 v3 v4
    (by exact_mod_cast hu12) (by exact_mod_cast hu23) (by exact_mod_cast hu34)
    (by exact_mod_cast hv12) (by exact_mod_cast hv23) (by exact_mod_cast hv34)
    hp1' hp2' hp3' he4'
  have hm_u1 : m ≤ u1 := by
    have hsub : ((u1 : ℝ) - a1) * (u1 - a2) * (u1 - a3) * (u1 - a4) = 0 := by
      have := quartic_shift_real u1 u2 u3 u4 a1 a2 a3 a4 u1
        (by exact_mod_cast hup1) (by exact_mod_cast hup2) (by exact_mod_cast hup3)
      have heq : (u1 : ℝ) * u2 * u3 * u4 = a1 * a2 * a3 * a4 := by exact_mod_cast hup4
      have h0 : ((u1 : ℝ) - u1) * (u1 - u2) * (u1 - u3) * (u1 - u4) = 0 := by ring
      linarith
    rcases mul_eq_zero.mp hsub with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · rw [sub_eq_zero.mp h1]; exact ha1
        · rw [sub_eq_zero.mp h2]; exact ha2
      · rw [sub_eq_zero.mp h3]; exact ha3
    · rw [sub_eq_zero.mp h4]; exact ha4
  have hM_u4 : (u4 : ℝ) ≤ M := by
    have hsub : ((u4 : ℝ) - a1) * (u4 - a2) * (u4 - a3) * (u4 - a4) = 0 := by
      have := quartic_shift_real u1 u2 u3 u4 a1 a2 a3 a4 u4
        (by exact_mod_cast hup1) (by exact_mod_cast hup2) (by exact_mod_cast hup3)
      have heq : (u1 : ℝ) * u2 * u3 * u4 = a1 * a2 * a3 * a4 := by exact_mod_cast hup4
      have h0 : ((u4 : ℝ) - u1) * (u4 - u2) * (u4 - u3) * (u4 - u4) = 0 := by ring
      linarith
    rcases mul_eq_zero.mp hsub with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · rw [sub_eq_zero.mp h1]; exact ha1'
        · rw [sub_eq_zero.mp h2]; exact ha2'
      · rw [sub_eq_zero.mp h3]; exact ha3'
    · rw [sub_eq_zero.mp h4]; exact ha4'
  have hp4_diff : ((u1 : ℝ) ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) - ((v1 : ℝ) ^ 4 + v2 ^ 4 + v3 ^ 4 + v4 ^ 4) =
      4 * ((v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 : ℤ) : ℝ) := by
    exact_mod_cast pte4_p4_eq_four_e4 u1 u2 u3 u4 v1 v2 v3 v4 hp1i hp2i hp3i
  have hc_pos : 0 < α * (1 - α) * (2 - α) * (3 - α) :=
    mul_pos (mul_pos (mul_pos hα0 (sub_pos.mpr hα1)) (by linarith)) (by linarith)
  constructor
  · -- Lower bound via `φ(t) = t^α + (1/24) α(1-α)(2-α)(3-α) M^(α-4) t⁴`, `φ⁽⁴⁾ ≤ 0` on `[m, M]`
    let C := (1 / 24 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * M ^ (α - 4)
    let φ : ℝ → ℝ := fun t => t ^ α + C * t ^ 4
    let φ1 : ℝ → ℝ := fun t => α * t ^ (α - 1) + 4 * C * t ^ 3
    let φ2 : ℝ → ℝ := fun t => α * (α - 1) * t ^ (α - 2) + 12 * C * t ^ 2
    let φ3 : ℝ → ℝ := fun t => α * (α - 1) * (α - 2) * t ^ (α - 3) + 24 * C * t
    let φ4 : ℝ → ℝ := fun t => α * (α - 1) * (α - 2) * (α - 3) * t ^ (α - 4) + 24 * C
    have hd1 : ∀ t ∈ Set.Icc m M, HasDerivAt φ (φ1 t) t := fun t ht => by
      convert (hasDerivAt_rpow_pos (lt_of_lt_of_le hm ht.1)).add ((hasDerivAt_pow 4 t).const_mul C) using 1
      dsimp only [φ1]; ring
    have hd2 : ∀ t ∈ Set.Icc m M, HasDerivAt φ1 (φ2 t) t := fun t ht => by
      have h := ((hasDerivAt_rpow_pos (α := α - 1) (lt_of_lt_of_le hm ht.1)).const_mul α).add
        ((hasDerivAt_pow 3 t).const_mul (4 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ1]) |>.congr_deriv ?_
      dsimp only [φ2]; rw [show α - 1 - 1 = α - 2 by ring]; ring
    have hd3 : ∀ t ∈ Set.Icc m M, HasDerivAt φ2 (φ3 t) t := fun t ht => by
      have h := ((hasDerivAt_rpow_pos (α := α - 2) (lt_of_lt_of_le hm ht.1)).const_mul (α * (α - 1))).add
        ((hasDerivAt_pow 2 t).const_mul (12 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ2]) |>.congr_deriv ?_
      dsimp only [φ3]; rw [show α - 2 - 1 = α - 3 by ring]; ring
    have hd4 : ∀ t ∈ Set.Icc m M, HasDerivAt φ3 (φ4 t) t := fun t ht => by
      have h := ((hasDerivAt_rpow_pos (α := α - 3) (lt_of_lt_of_le hm ht.1)).const_mul (α * (α - 1) * (α - 2))).add
        ((hasDerivAt_id t).const_mul (24 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ3]) |>.congr_deriv ?_
      dsimp only [φ4]; rw [show α - 3 - 1 = α - 4 by ring]; ring
    have hnp : ∀ t ∈ Set.Icc m M, φ4 t ≤ 0 := fun t ht => by
      have hle := rpow_antitone_of_neg_exp (lt_of_lt_of_le hm ht.1) ht.2 (by linarith : α - 4 ≤ 0)
      dsimp only [φ4, C]
      have heq : α * (α - 1) * (α - 2) * (α - 3) = -(α * (1 - α) * (2 - α) * (3 - α)) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hc_pos)
      linarith
    have hsum := four_concave_sum_le hm_u1 hint.1 hint.2.1 hint.2.2.1 hint.2.2.2.1
      hint.2.2.2.2.1 hint.2.2.2.2.2.1 hint.2.2.2.2.2.2 hM_u4 hp1' hp2' hp3' hd1 hd2 hd3 hd4 hnp
    dsimp only [φ] at hsum
    have hCeq : C * ((u1 : ℝ) ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) - C * ((v1 : ℝ) ^ 4 + v2 ^ 4 + v3 ^ 4 + v4 ^ 4) =
        (1 / 6 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * ((v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 : ℤ) : ℝ) * M ^ (α - 4) := by
      have h1 : C * ((u1 : ℝ) ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) - C * ((v1 : ℝ) ^ 4 + v2 ^ 4 + v3 ^ 4 + v4 ^ 4) =
          C * (((u1 : ℝ) ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) - ((v1 : ℝ) ^ 4 + v2 ^ 4 + v3 ^ 4 + v4 ^ 4)) := by ring
      rw [h1, hp4_diff]; dsimp only [C]; ring
    linarith
  · -- Upper bound via `φ(t) = -t^α - (1/24) α(1-α)(2-α)(3-α) m^(α-4) t⁴`, `φ⁽⁴⁾ ≤ 0` on `[m, M]`
    let C := (1 / 24 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * m ^ (α - 4)
    let φ : ℝ → ℝ := fun t => -t ^ α - C * t ^ 4
    let φ1 : ℝ → ℝ := fun t => -(α * t ^ (α - 1)) - 4 * C * t ^ 3
    let φ2 : ℝ → ℝ := fun t => -(α * (α - 1) * t ^ (α - 2)) - 12 * C * t ^ 2
    let φ3 : ℝ → ℝ := fun t => -(α * (α - 1) * (α - 2) * t ^ (α - 3)) - 24 * C * t
    let φ4 : ℝ → ℝ := fun t => -(α * (α - 1) * (α - 2) * (α - 3) * t ^ (α - 4)) - 24 * C
    have hd1 : ∀ t ∈ Set.Icc m M, HasDerivAt φ (φ1 t) t := fun t ht => by
      convert (hasDerivAt_rpow_pos (lt_of_lt_of_le hm ht.1)).neg.sub ((hasDerivAt_pow 4 t).const_mul C) using 1
      dsimp only [φ1]; ring
    have hd2 : ∀ t ∈ Set.Icc m M, HasDerivAt φ1 (φ2 t) t := fun t ht => by
      have h := ((hasDerivAt_rpow_pos (α := α - 1) (lt_of_lt_of_le hm ht.1)).const_mul α).neg.sub
        ((hasDerivAt_pow 3 t).const_mul (4 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ1]) |>.congr_deriv ?_
      dsimp only [φ2]; rw [show α - 1 - 1 = α - 2 by ring]; ring
    have hd3 : ∀ t ∈ Set.Icc m M, HasDerivAt φ2 (φ3 t) t := fun t ht => by
      have h := ((hasDerivAt_rpow_pos (α := α - 2) (lt_of_lt_of_le hm ht.1)).const_mul (α * (α - 1))).neg.sub
        ((hasDerivAt_pow 2 t).const_mul (12 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ2]) |>.congr_deriv ?_
      dsimp only [φ3]; rw [show α - 2 - 1 = α - 3 by ring]; ring
    have hd4 : ∀ t ∈ Set.Icc m M, HasDerivAt φ3 (φ4 t) t := fun t ht => by
      have h := ((hasDerivAt_rpow_pos (α := α - 3) (lt_of_lt_of_le hm ht.1)).const_mul (α * (α - 1) * (α - 2))).neg.sub
        ((hasDerivAt_id t).const_mul (24 * C))
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [φ3]) |>.congr_deriv ?_
      dsimp only [φ4]; rw [show α - 3 - 1 = α - 4 by ring]; ring
    have hnp : ∀ t ∈ Set.Icc m M, φ4 t ≤ 0 := fun t ht => by
      have hle := rpow_antitone_of_neg_exp hm ht.1 (by linarith : α - 4 ≤ 0)
      dsimp only [φ4, C]
      have heq : α * (α - 1) * (α - 2) * (α - 3) = -(α * (1 - α) * (2 - α) * (3 - α)) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hc_pos)
      linarith
    have hsum := four_concave_sum_le hm_u1 hint.1 hint.2.1 hint.2.2.1 hint.2.2.2.1
      hint.2.2.2.2.1 hint.2.2.2.2.2.1 hint.2.2.2.2.2.2 hM_u4 hp1' hp2' hp3' hd1 hd2 hd3 hd4 hnp
    dsimp only [φ] at hsum
    have hCeq : C * ((u1 : ℝ) ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) - C * ((v1 : ℝ) ^ 4 + v2 ^ 4 + v3 ^ 4 + v4 ^ 4) =
        (1 / 6 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * ((v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 : ℤ) : ℝ) * m ^ (α - 4) := by
      have h1 : C * ((u1 : ℝ) ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) - C * ((v1 : ℝ) ^ 4 + v2 ^ 4 + v3 ^ 4 + v4 ^ 4) =
          C * (((u1 : ℝ) ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) - ((v1 : ℝ) ^ 4 + v2 ^ 4 + v3 ^ 4 + v4 ^ 4)) := by ring
      rw [h1, hp4_diff]; dsimp only [C]; ring
    linarith

/-! ### Part 4: Explicit Sharp Two-Sided Theorems for All `r`-th Roots & Cube Roots (`r = 3`) -/

/-- **UNIFIED `r`-TH ROOT `k = 4` EXACT PTE LOWER & UPPER THEOREM (`∀ r ≥ 2`)**:
    For ANY integer `r ≥ 2`, ALL `m ≥ 1, L ≥ 1`, and ANY integer PTE-4 pair in `[m, m + L]`:
      `6(r - 1)(2r - 1)(3r - 1) / r⁴ · (m + L)^(1/r - 4) ≤ |∑ a_i^(1/r) - ∑ b_j^(1/r)|`,
    attained sharply (`≤ ... · m^(1/r - 4)`) by `{m, m+3, m+4, m+7}` vs `{m+1, m+1, m+6, m+6}`! -/
theorem rth_root_k4_pte_exact (r : ℕ) (hr : 2 ≤ r) {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (a1 a2 a3 a4 b1 b2 b3 b4 : ℤ)
    (ha1 : (m : ℝ) ≤ a1) (ha1' : (a1 : ℝ) ≤ (m + L : ℕ))
    (ha2 : (m : ℝ) ≤ a2) (ha2' : (a2 : ℝ) ≤ (m + L : ℕ))
    (ha3 : (m : ℝ) ≤ a3) (ha3' : (a3 : ℝ) ≤ (m + L : ℕ))
    (ha4 : (m : ℝ) ≤ a4) (ha4' : (a4 : ℝ) ≤ (m + L : ℕ))
    (hb1 : (m : ℝ) ≤ b1) (hb1' : (b1 : ℝ) ≤ (m + L : ℕ))
    (hb2 : (m : ℝ) ≤ b2) (hb2' : (b2 : ℝ) ≤ (m + L : ℕ))
    (hb3 : (m : ℝ) ≤ b3) (hb3' : (b3 : ℝ) ≤ (m + L : ℕ))
    (hb4 : (m : ℝ) ≤ b4) (hb4' : (b4 : ℝ) ≤ (m + L : ℕ))
    (hp1 : a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)
    (hp3 : a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 = b1 ^ 3 + b2 ^ 3 + b3 ^ 3 + b4 ^ 3)
    (hne : a1 * a2 * a3 * a4 ≠ b1 * b2 * b3 * b4) :
    (6 * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) * (3 * (r : ℝ) - 1) / (r : ℝ) ^ 4) *
        (((m + L : ℕ) : ℝ) ^ ((1 : ℝ) / r - 4)) ≤
      |((a1 : ℝ) ^ ((1 : ℝ) / r) + (a2 : ℝ) ^ ((1 : ℝ) / r) +
        (a3 : ℝ) ^ ((1 : ℝ) / r) + (a4 : ℝ) ^ ((1 : ℝ) / r)) -
       ((b1 : ℝ) ^ ((1 : ℝ) / r) + (b2 : ℝ) ^ ((1 : ℝ) / r) +
        (b3 : ℝ) ^ ((1 : ℝ) / r) + (b4 : ℝ) ^ ((1 : ℝ) / r))| := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hα0 : (0 : ℝ) < 1 / r := div_pos zero_lt_one hr_pos
  have hα1 : (1 : ℝ) / r < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (by omega : 1 < r))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmM : (m : ℝ) ≤ (m + L : ℕ) := by exact_mod_cast (by omega : m ≤ m + L)
  have hconst : (1 / 6 : ℝ) * (1 / r) * (1 - 1 / r) * (2 - 1 / r) * (3 - 1 / r) * 36 =
      6 * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) * (3 * (r : ℝ) - 1) / (r : ℝ) ^ 4 := by
    field_simp [ne_of_gt hr_pos]; ring
  have h36 := (pte4_e4_diff_ge_36 a1 a2 a3 a4 b1 b2 b3 b4 hp1 hp2 hp3 hne).1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep := (rpow_k4_pte_two_sided hα0 hα1 hm_pos hmM a1 a2 a3 a4 b1 b2 b3 b4
      ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hp1 hp2 hp3 hlt).1
    have hge36 : (36 : ℝ) ≤ ((b1 * b2 * b3 * b4 - a1 * a2 * a3 * a4 : ℤ) : ℝ) := by
      have : 36 ≤ b1 * b2 * b3 * b4 - a1 * a2 * a3 * a4 := by
        rw [abs_of_pos (by omega)] at h36; exact h36
      exact_mod_cast this
    have hMpos : 0 < ((m + L : ℕ) : ℝ) ^ ((1 : ℝ) / r - 4) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le hm_pos hmM) _
    have hc_nn : 0 ≤ (1 / 6 : ℝ) * (1 / r) * (1 - 1 / r) * (2 - 1 / r) * (3 - 1 / r) := by
      have : 0 ≤ (1 - (1 : ℝ) / r) := by linarith
      have : 0 ≤ (2 - (1 : ℝ) / r) := by linarith
      have : 0 ≤ (3 - (1 : ℝ) / r) := by linarith
      positivity
    have hlb : (6 * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) * (3 * (r : ℝ) - 1) / (r : ℝ) ^ 4) *
        (((m + L : ℕ) : ℝ) ^ ((1 : ℝ) / r - 4)) ≤
        ((b1 : ℝ) ^ ((1 : ℝ) / r) + (b2 : ℝ) ^ ((1 : ℝ) / r) + (b3 : ℝ) ^ ((1 : ℝ) / r) + (b4 : ℝ) ^ ((1 : ℝ) / r)) -
        ((a1 : ℝ) ^ ((1 : ℝ) / r) + (a2 : ℝ) ^ ((1 : ℝ) / r) + (a3 : ℝ) ^ ((1 : ℝ) / r) + (a4 : ℝ) ^ ((1 : ℝ) / r)) := by
      rw [← hconst]
      calc _ ≤ (1 / 6 : ℝ) * (1 / r) * (1 - 1 / r) * (2 - 1 / r) * (3 - 1 / r) *
              ((b1 * b2 * b3 * b4 - a1 * a2 * a3 * a4 : ℤ) : ℝ) * (((m + L : ℕ) : ℝ) ^ ((1 : ℝ) / r - 4)) := by
            gcongr
        _ ≤ _ := hstep
    rw [abs_sub_comm]
    exact le_trans hlb (le_abs_self _)
  · have hstep := (rpow_k4_pte_two_sided hα0 hα1 hm_pos hmM b1 b2 b3 b4 a1 a2 a3 a4
      hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' hp1.symm hp2.symm hp3.symm hgt).1
    have hge36 : (36 : ℝ) ≤ ((a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4 : ℤ) : ℝ) := by
      have : 36 ≤ a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4 := by
        rw [abs_of_neg (by omega)] at h36; omega
      exact_mod_cast this
    have hMpos : 0 < ((m + L : ℕ) : ℝ) ^ ((1 : ℝ) / r - 4) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le hm_pos hmM) _
    have hc_nn : 0 ≤ (1 / 6 : ℝ) * (1 / r) * (1 - 1 / r) * (2 - 1 / r) * (3 - 1 / r) := by
      have : 0 ≤ (1 - (1 : ℝ) / r) := by linarith
      have : 0 ≤ (2 - (1 : ℝ) / r) := by linarith
      have : 0 ≤ (3 - (1 : ℝ) / r) := by linarith
      positivity
    have hlb : (6 * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) * (3 * (r : ℝ) - 1) / (r : ℝ) ^ 4) *
        (((m + L : ℕ) : ℝ) ^ ((1 : ℝ) / r - 4)) ≤
        ((a1 : ℝ) ^ ((1 : ℝ) / r) + (a2 : ℝ) ^ ((1 : ℝ) / r) + (a3 : ℝ) ^ ((1 : ℝ) / r) + (a4 : ℝ) ^ ((1 : ℝ) / r)) -
        ((b1 : ℝ) ^ ((1 : ℝ) / r) + (b2 : ℝ) ^ ((1 : ℝ) / r) + (b3 : ℝ) ^ ((1 : ℝ) / r) + (b4 : ℝ) ^ ((1 : ℝ) / r)) := by
      rw [← hconst]
      calc _ ≤ (1 / 6 : ℝ) * (1 / r) * (1 - 1 / r) * (2 - 1 / r) * (3 - 1 / r) *
              ((a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4 : ℤ) : ℝ) * (((m + L : ℕ) : ℝ) ^ ((1 : ℝ) / r - 4)) := by
            gcongr
        _ ≤ _ := hstep
    exact le_trans hlb (le_abs_self _)

/-- **SHARP UPPER WITNESS FOR ALL `r`-TH ROOTS AT `k = 4`**:
    `{m, m+3, m+4, m+7}` vs `{m+1, m+1, m+6, m+6}` matches the exact constant `6(r-1)(2r-1)(3r-1)/r⁴`! -/
theorem rth_root_k4_upper_sharp (r : ℕ) (hr : 2 ≤ r) {m : ℕ} (hm : 1 ≤ m) :
    (6 * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) * (3 * (r : ℝ) - 1) / (r : ℝ) ^ 4) *
        (((m + 7 : ℕ) : ℝ) ^ ((1 : ℝ) / r - 4)) ≤
      (2 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / r) + 2 * ((m + 6 : ℕ) : ℝ) ^ ((1 : ℝ) / r)) -
      (((m : ℝ) ^ ((1 : ℝ) / r) + ((m + 3 : ℕ) : ℝ) ^ ((1 : ℝ) / r) +
        ((m + 4 : ℕ) : ℝ) ^ ((1 : ℝ) / r) + ((m + 7 : ℕ) : ℝ) ^ ((1 : ℝ) / r))) ∧
    (2 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / r) + 2 * ((m + 6 : ℕ) : ℝ) ^ ((1 : ℝ) / r)) -
      (((m : ℝ) ^ ((1 : ℝ) / r) + ((m + 3 : ℕ) : ℝ) ^ ((1 : ℝ) / r) +
        ((m + 4 : ℕ) : ℝ) ^ ((1 : ℝ) / r) + ((m + 7 : ℕ) : ℝ) ^ ((1 : ℝ) / r))) ≤
      (6 * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) * (3 * (r : ℝ) - 1) / (r : ℝ) ^ 4) *
        ((m : ℝ) ^ ((1 : ℝ) / r - 4)) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hα0 : (0 : ℝ) < 1 / r := div_pos zero_lt_one hr_pos
  have hα1 : (1 : ℝ) / r < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (by omega : 1 < r))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmM : (m : ℝ) ≤ (m + 7 : ℕ) := by exact_mod_cast (by omega : m ≤ m + 7)
  have htwo := rpow_k4_pte_two_sided hα0 hα1 hm_pos hmM
    (m : ℤ) (m + 3 : ℤ) (m + 4 : ℤ) (m + 7 : ℤ)
    (m + 1 : ℤ) (m + 1 : ℤ) (m + 6 : ℤ) (m + 6 : ℤ)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
    (by ring) (by ring) (by ring) (by nlinarith)
  have he4_eq : ((m + 1 : ℤ) * (m + 1) * (m + 6) * (m + 6) - (m : ℤ) * (m + 3) * (m + 4) * (m + 7)) = 36 := by ring
  have hconst : (1 / 6 : ℝ) * (1 / r) * (1 - 1 / r) * (2 - 1 / r) * (3 - 1 / r) * (36 : ℝ) =
      6 * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) * (3 * (r : ℝ) - 1) / (r : ℝ) ^ 4 := by
    field_simp [ne_of_gt hr_pos]; ring
  have hdiff : ((m + 1 : ℤ) : ℝ) ^ ((1 : ℝ) / r) + ((m + 1 : ℤ) : ℝ) ^ ((1 : ℝ) / r) +
      ((m + 6 : ℤ) : ℝ) ^ ((1 : ℝ) / r) + ((m + 6 : ℤ) : ℝ) ^ ((1 : ℝ) / r) -
      (((m : ℤ) : ℝ) ^ ((1 : ℝ) / r) + ((m + 3 : ℤ) : ℝ) ^ ((1 : ℝ) / r) +
       ((m + 4 : ℤ) : ℝ) ^ ((1 : ℝ) / r) + ((m + 7 : ℤ) : ℝ) ^ ((1 : ℝ) / r)) =
      (2 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / r) + 2 * ((m + 6 : ℕ) : ℝ) ^ ((1 : ℝ) / r)) -
      (((m : ℝ) ^ ((1 : ℝ) / r) + ((m + 3 : ℕ) : ℝ) ^ ((1 : ℝ) / r) +
        ((m + 4 : ℕ) : ℝ) ^ ((1 : ℝ) / r) + ((m + 7 : ℕ) : ℝ) ^ ((1 : ℝ) / r))) := by
    push_cast; ring
  rw [he4_eq, hdiff] at htwo
  rw [Int.cast_ofNat] at htwo
  constructor
  · rw [← hconst]; exact htwo.1
  · rw [← hconst]; exact htwo.2

/-- **CUBE-ROOT (`r = 3`) EXACT CONSTANTS COROLLARY**: `C₂ = 2/9`, `C₃ = 20/27`, `C₄ = 160/27`! -/
theorem cube_root_k4_sharp_160_27 {m : ℕ} (hm : 1 ≤ m) :
    (160 / 27 : ℝ) * (((m + 7 : ℕ) : ℝ) ^ (-(11 / 3 : ℝ))) ≤
      (2 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) + 2 * ((m + 6 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) -
      (((m : ℝ) ^ ((1 : ℝ) / 3) + ((m + 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) +
        ((m + 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) + ((m + 7 : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) ∧
    (2 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) + 2 * ((m + 6 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) -
      (((m : ℝ) ^ ((1 : ℝ) / 3) + ((m + 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) +
        ((m + 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) + ((m + 7 : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) ≤
      (160 / 27 : ℝ) * ((m : ℝ) ^ (-(11 / 3 : ℝ))) := by
  have h := rth_root_k4_upper_sharp 3 (by omega) hm
  have hc : (6 * ((3 : ℝ) - 1) * (2 * (3 : ℝ) - 1) * (3 * (3 : ℝ) - 1) / (3 : ℝ) ^ 4) = (160 / 27 : ℝ) := by norm_num
  have he : ((1 : ℝ) / (3 : ℝ) - 4) = -(11 / 3 : ℝ) := by norm_num
  rw [Nat.cast_ofNat, hc, he] at h
  exact h

end SSRExact
