import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import SSRExact.PTE4Divisibility
import SSRExact.QuarticInterlacing

/-!
# Unified Exact Asymptotic Constants and Full Narrow-Window Theorem for `x^α` (`α ∈ (0, 1)`)
# and Sums of `r`-th Roots (`r ≥ 2`) at `k = 2, 3, 4`

For every real exponent `α ∈ (0, 1)` (in particular `α = 1/r` for all `r ≥ 2`: square roots,
cube roots, fourth roots, etc.):

1. **Exact Two-Sided PTE Separation (`rpow_k2_pte_two_sided`, `rpow_k3_pte_two_sided`,
   `rpow_k4_pte_two_sided`)** — valid for all `m, L ≥ 1` (no restriction on `L` for PTE pairs),
   combining the classical Tarry–Escott divisibility constants (`C₂ = 1`, `C₃ = 4`, `C₄ = 36`,
   Kleiman 1975; Rees–Smyth 1990) with quartic interlacing and Rolle `k`-concavity:
   - `k = 2`: `C₂(α) = α(1 - α)`,
   - `k = 3`: `C₃(α) = 2 α(1 - α)(2 - α)`,
   - `k = 4`: `C₄(α) = 6 α(1 - α)(2 - α)(3 - α)`.
2. **Full Uniform `k = 4` Narrow-Window Theorem (ALL PTE and non-PTE configurations!)**:
   - `rpow_k4_narrow_window_exact`: for every `α ∈ (0, 1)`, `m ≥ 36`, `1 ≤ L`, `L^4 ≤ m`,
     and ANY integer tuples `a, b ∈ [m, m + L]^4` with `∑ a_i^α ≠ ∑ b_j^α`,
       `6 α(1 - α)(2 - α)(3 - α) · (m + L)^(α - 4) ≤ |∑ a_i^α - ∑ b_j^α|`.
   - `rpow_k4_narrow_window_L3_exact`: automatically holds for all `m ≥ 1`, `3 ≤ L`, `L^4 ≤ m`.
   - `rth_root_k4_narrow_window_exact` & `rth_root_k4_narrow_window_L3_exact`: specialization to
     all `r`-th roots (`r ≥ 2`), with exact sharp constant `C₄(1/r) = 6(r-1)(2r-1)(3r-1)/r^4`
     matched asymptotically by `{m, m+3, m+4, m+7}` vs `{m+1, m+1, m+6, m+6}` (`rth_root_k4_upper_sharp`).
   - Specializations: square roots (`C₄(1/2) = 45/8`), cube roots (`C₄(1/3) = 160/27`).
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

/-- Cube-root (`r = 3`) sharp `k = 4` two-sided witness with constant `C₄(1/3) = 160/27`. -/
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

/-! ### Full Uniform `k = 4` Narrow-Window Theorem for ALL Real Powers `x^α` (`α ∈ (0, 1)`) and ALL `r`-th Roots (`r ≥ 2`) -/

private lemma nonneg_of_deriv_nonneg_zero {f f' : ℝ → ℝ}
    (h0 : f 0 = 0)
    (hd : ∀ t ≥ 0, HasDerivAt f (f' t) t)
    (hp : ∀ t ≥ 0, 0 ≤ f' t) :
    ∀ t ≥ 0, 0 ≤ f t := by
  intro t ht
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x (interior_subset hx)).deriv]; exact hp x (interior_subset hx))
  have := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
  linarith

private lemma hasDerivAt_one_add_rpow (β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x : ℝ => (1 + x) ^ β) (β * (1 + t) ^ (β - 1)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have h2 := h1.rpow_const (p := β) (Or.inl (by linarith : 1 + t ≠ 0))
  simpa using h2

private lemma one_add_rpow_le_one {β t : ℝ} (hβ : β ≤ 0) (ht : 0 ≤ t) :
    (1 + t) ^ β ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hβ

private lemma rpow_one_add_le_lin {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ α ≤ 1 + α * t := by
  have h := nonneg_of_deriv_nonneg_zero
    (f := fun x : ℝ => 1 + α * x - (1 + x) ^ α)
    (f' := fun x : ℝ => α * (1 - (1 + x) ^ (α - 1)))
    (by simp)
    (fun x hx => by
      have hd1 : HasDerivAt (fun y : ℝ => 1 + α * y) α x := by
        simpa using ((hasDerivAt_id x).const_mul α).const_add (1 : ℝ)
      have hd2 := hasDerivAt_one_add_rpow α hx
      have := hd1.sub hd2
      convert this using 1; ring)
    (fun x hx => mul_nonneg (le_of_lt hα0)
      (sub_nonneg.mpr (one_add_rpow_le_one (by linarith) hx)))
    t ht
  linarith

private lemma rpow_one_add_ge_quad {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    1 + α * t - α * (1 - α) / 2 * t ^ 2 ≤ (1 + t) ^ α := by
  have h1 : ∀ x ≥ 0, 0 ≤ (1 + x) ^ (α - 1) - (1 - (1 - α) * x) :=
    nonneg_of_deriv_nonneg_zero
      (f := fun x : ℝ => (1 + x) ^ (α - 1) - (1 - (1 - α) * x))
      (f' := fun x : ℝ => (1 - α) * (1 - (1 + x) ^ (α - 2)))
      (by simp)
      (fun x hx => by
        have hd1 := hasDerivAt_one_add_rpow (α - 1) hx
        rw [show α - 1 - 1 = α - 2 by ring] at hd1
        have hd2 : HasDerivAt (fun y : ℝ => 1 - (1 - α) * y) (-(1 - α)) x := by
          simpa using ((hasDerivAt_id x).const_mul (1 - α)).const_sub (1 : ℝ)
        have := hd1.sub hd2
        convert this using 1; ring)
      (fun x hx => mul_nonneg (by linarith)
        (sub_nonneg.mpr (one_add_rpow_le_one (by linarith) hx)))
  have h2 := nonneg_of_deriv_nonneg_zero
    (f := fun x : ℝ => (1 + x) ^ α - (1 + α * x - α * (1 - α) / 2 * x ^ 2))
    (f' := fun x : ℝ => α * ((1 + x) ^ (α - 1) - (1 - (1 - α) * x)))
    (by simp)
    (fun x hx => by
      have hd1 := hasDerivAt_one_add_rpow α hx
      have hdp : HasDerivAt (fun y : ℝ => 1 + α * y - α * (1 - α) / 2 * y ^ 2)
          (α - α * (1 - α) * x) x := by
        have ha : HasDerivAt (fun y : ℝ => 1 + α * y) α x := by
          simpa using ((hasDerivAt_id x).const_mul α).const_add (1 : ℝ)
        have hb : HasDerivAt (fun y : ℝ => α * (1 - α) / 2 * y ^ 2)
            (α * (1 - α) / 2 * (2 * x)) x := by
          convert (hasDerivAt_pow 2 x).const_mul (α * (1 - α) / 2) using 1; ring
        have := ha.sub hb
        convert this using 1; ring
      have := hd1.sub hdp
      convert this using 1; ring)
    (fun x hx => mul_nonneg (le_of_lt hα0) (h1 x hx))
    t ht
  linarith

private lemma rpow_one_add_le_cubic {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ α ≤ 1 + α * t - α * (1 - α) / 2 * t ^ 2 +
      α * (1 - α) * (2 - α) / 6 * t ^ 3 := by
  have hf2 : ∀ x ≥ 0, 0 ≤ (1 + x) ^ (α - 2) - (1 - (2 - α) * x) :=
    nonneg_of_deriv_nonneg_zero
      (f := fun x : ℝ => (1 + x) ^ (α - 2) - (1 - (2 - α) * x))
      (f' := fun x : ℝ => (2 - α) * (1 - (1 + x) ^ (α - 3)))
      (by simp)
      (fun x hx => by
        have hd1 := hasDerivAt_one_add_rpow (α - 2) hx
        rw [show α - 2 - 1 = α - 3 by ring] at hd1
        have hd2 : HasDerivAt (fun y : ℝ => 1 - (2 - α) * y) (-(2 - α)) x := by
          simpa using ((hasDerivAt_id x).const_mul (2 - α)).const_sub (1 : ℝ)
        have := hd1.sub hd2
        convert this using 1; ring)
      (fun x hx => mul_nonneg (by linarith)
        (sub_nonneg.mpr (one_add_rpow_le_one (by linarith) hx)))
  have hf3 : ∀ x ≥ 0, 0 ≤ 1 - (1 - α) * x + (1 - α) * (2 - α) / 2 * x ^ 2 - (1 + x) ^ (α - 1) :=
    nonneg_of_deriv_nonneg_zero
      (f := fun x : ℝ => 1 - (1 - α) * x + (1 - α) * (2 - α) / 2 * x ^ 2 - (1 + x) ^ (α - 1))
      (f' := fun x : ℝ => (1 - α) * ((1 + x) ^ (α - 2) - (1 - (2 - α) * x)))
      (by simp)
      (fun x hx => by
        have ha : HasDerivAt (fun y : ℝ => 1 - (1 - α) * y) (-(1 - α)) x := by
          simpa using ((hasDerivAt_id x).const_mul (1 - α)).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun y : ℝ => (1 - α) * (2 - α) / 2 * y ^ 2)
            ((1 - α) * (2 - α) / 2 * (2 * x)) x := by
          convert (hasDerivAt_pow 2 x).const_mul ((1 - α) * (2 - α) / 2) using 1; ring
        have hc := hasDerivAt_one_add_rpow (α - 1) hx
        rw [show α - 1 - 1 = α - 2 by ring] at hc
        have := (ha.add hb).sub hc
        convert this using 1; ring)
      (fun x hx => mul_nonneg (by linarith) (hf2 x hx))
  have hf4 := nonneg_of_deriv_nonneg_zero
    (f := fun x : ℝ => 1 + α * x - α * (1 - α) / 2 * x ^ 2 +
        α * (1 - α) * (2 - α) / 6 * x ^ 3 - (1 + x) ^ α)
    (f' := fun x : ℝ => α * (1 - (1 - α) * x + (1 - α) * (2 - α) / 2 * x ^ 2 - (1 + x) ^ (α - 1)))
    (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun y : ℝ => 1 + α * y) α x := by
        simpa using ((hasDerivAt_id x).const_mul α).const_add (1 : ℝ)
      have hb : HasDerivAt (fun y : ℝ => α * (1 - α) / 2 * y ^ 2)
          (α * (1 - α) / 2 * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (α * (1 - α) / 2) using 1; ring
      have hc : HasDerivAt (fun y : ℝ => α * (1 - α) * (2 - α) / 6 * y ^ 3)
          (α * (1 - α) * (2 - α) / 6 * (3 * x ^ 2)) x := by
        convert (hasDerivAt_pow 3 x).const_mul (α * (1 - α) * (2 - α) / 6) using 1
      have hd := hasDerivAt_one_add_rpow α hx
      have := ((ha.sub hb).add hc).sub hd
      convert this using 1; ring)
    (fun x hx => mul_nonneg (le_of_lt hα0) (hf3 x hx))
    t ht
  linarith

private lemma rpow_one_add_ge_quart {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    1 + α * t - α * (1 - α) / 2 * t ^ 2 + α * (1 - α) * (2 - α) / 6 * t ^ 3 -
      α * (1 - α) * (2 - α) * (3 - α) / 24 * t ^ 4 ≤ (1 + t) ^ α := by
  have hg2 : ∀ x ≥ 0, 0 ≤ (1 + x) ^ (α - 3) - (1 - (3 - α) * x) :=
    nonneg_of_deriv_nonneg_zero
      (f := fun x : ℝ => (1 + x) ^ (α - 3) - (1 - (3 - α) * x))
      (f' := fun x : ℝ => (3 - α) * (1 - (1 + x) ^ (α - 4)))
      (by simp)
      (fun x hx => by
        have hd1 := hasDerivAt_one_add_rpow (α - 3) hx
        rw [show α - 3 - 1 = α - 4 by ring] at hd1
        have hd2 : HasDerivAt (fun y : ℝ => 1 - (3 - α) * y) (-(3 - α)) x := by
          simpa using ((hasDerivAt_id x).const_mul (3 - α)).const_sub (1 : ℝ)
        have := hd1.sub hd2
        convert this using 1; ring)
      (fun x hx => mul_nonneg (by linarith)
        (sub_nonneg.mpr (one_add_rpow_le_one (by linarith) hx)))
  have hg3 : ∀ x ≥ 0, 0 ≤ 1 - (2 - α) * x + (2 - α) * (3 - α) / 2 * x ^ 2 - (1 + x) ^ (α - 2) :=
    nonneg_of_deriv_nonneg_zero
      (f := fun x : ℝ => 1 - (2 - α) * x + (2 - α) * (3 - α) / 2 * x ^ 2 - (1 + x) ^ (α - 2))
      (f' := fun x : ℝ => (2 - α) * ((1 + x) ^ (α - 3) - (1 - (3 - α) * x)))
      (by simp)
      (fun x hx => by
        have ha : HasDerivAt (fun y : ℝ => 1 - (2 - α) * y) (-(2 - α)) x := by
          simpa using ((hasDerivAt_id x).const_mul (2 - α)).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun y : ℝ => (2 - α) * (3 - α) / 2 * y ^ 2)
            ((2 - α) * (3 - α) / 2 * (2 * x)) x := by
          convert (hasDerivAt_pow 2 x).const_mul ((2 - α) * (3 - α) / 2) using 1; ring
        have hc := hasDerivAt_one_add_rpow (α - 2) hx
        rw [show α - 2 - 1 = α - 3 by ring] at hc
        have := (ha.add hb).sub hc
        convert this using 1; ring)
      (fun x hx => mul_nonneg (by linarith) (hg2 x hx))
  have hg4 : ∀ x ≥ 0, 0 ≤ (1 + x) ^ (α - 1) -
      (1 - (1 - α) * x + (1 - α) * (2 - α) / 2 * x ^ 2 -
        (1 - α) * (2 - α) * (3 - α) / 6 * x ^ 3) :=
    nonneg_of_deriv_nonneg_zero
      (f := fun x : ℝ => (1 + x) ^ (α - 1) -
        (1 - (1 - α) * x + (1 - α) * (2 - α) / 2 * x ^ 2 -
          (1 - α) * (2 - α) * (3 - α) / 6 * x ^ 3))
      (f' := fun x : ℝ => (1 - α) * (1 - (2 - α) * x + (2 - α) * (3 - α) / 2 * x ^ 2 - (1 + x) ^ (α - 2)))
      (by simp)
      (fun x hx => by
        have hd0 := hasDerivAt_one_add_rpow (α - 1) hx
        rw [show α - 1 - 1 = α - 2 by ring] at hd0
        have ha : HasDerivAt (fun y : ℝ => 1 - (1 - α) * y) (-(1 - α)) x := by
          simpa using ((hasDerivAt_id x).const_mul (1 - α)).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun y : ℝ => (1 - α) * (2 - α) / 2 * y ^ 2)
            ((1 - α) * (2 - α) / 2 * (2 * x)) x := by
          convert (hasDerivAt_pow 2 x).const_mul ((1 - α) * (2 - α) / 2) using 1; ring
        have hc : HasDerivAt (fun y : ℝ => (1 - α) * (2 - α) * (3 - α) / 6 * y ^ 3)
            ((1 - α) * (2 - α) * (3 - α) / 6 * (3 * x ^ 2)) x := by
          convert (hasDerivAt_pow 3 x).const_mul ((1 - α) * (2 - α) * (3 - α) / 6) using 1
        have := hd0.sub ((ha.add hb).sub hc)
        convert this using 1; ring)
      (fun x hx => mul_nonneg (by linarith) (hg3 x hx))
  have hg5 := nonneg_of_deriv_nonneg_zero
    (f := fun x : ℝ => (1 + x) ^ α -
      (1 + α * x - α * (1 - α) / 2 * x ^ 2 + α * (1 - α) * (2 - α) / 6 * x ^ 3 -
        α * (1 - α) * (2 - α) * (3 - α) / 24 * x ^ 4))
    (f' := fun x : ℝ => α * ((1 + x) ^ (α - 1) -
      (1 - (1 - α) * x + (1 - α) * (2 - α) / 2 * x ^ 2 -
        (1 - α) * (2 - α) * (3 - α) / 6 * x ^ 3)))
    (by simp)
    (fun x hx => by
      have hd0 := hasDerivAt_one_add_rpow α hx
      have ha : HasDerivAt (fun y : ℝ => 1 + α * y) α x := by
        simpa using ((hasDerivAt_id x).const_mul α).const_add (1 : ℝ)
      have hb : HasDerivAt (fun y : ℝ => α * (1 - α) / 2 * y ^ 2)
          (α * (1 - α) / 2 * (2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_mul (α * (1 - α) / 2) using 1; ring
      have hc : HasDerivAt (fun y : ℝ => α * (1 - α) * (2 - α) / 6 * y ^ 3)
          (α * (1 - α) * (2 - α) / 6 * (3 * x ^ 2)) x := by
        convert (hasDerivAt_pow 3 x).const_mul (α * (1 - α) * (2 - α) / 6) using 1
      have hd : HasDerivAt (fun y : ℝ => α * (1 - α) * (2 - α) * (3 - α) / 24 * y ^ 4)
          (α * (1 - α) * (2 - α) * (3 - α) / 24 * (4 * x ^ 3)) x := by
        convert (hasDerivAt_pow 4 x).const_mul (α * (1 - α) * (2 - α) * (3 - α) / 24) using 1
      have := hd0.sub (((ha.sub hb).add hc).sub hd)
      convert this using 1; ring)
    (fun x hx => mul_nonneg (le_of_lt hα0) (hg4 x hx))
    t ht
  linarith

private lemma fun_sum_eq_of_equal_quartic_moments (f : ℝ → ℝ)
    (a1 a2 a3 a4 b1 b2 b3 b4 : ℤ)
    (hp1 : a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)
    (hp3 : a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 = b1 ^ 3 + b2 ^ 3 + b3 ^ 3 + b4 ^ 3)
    (he4 : a1 * a2 * a3 * a4 = b1 * b2 * b3 * b4) :
    f a1 + f a2 + f a3 + f a4 = f b1 + f b2 + f b3 + f b4 := by
  have hpoly : ∀ t : ℤ, (t - a1) * (t - a2) * (t - a3) * (t - a4) =
      (t - b1) * (t - b2) * (t - b3) * (t - b4) := fun t => by
    have := quartic_shift_identity a1 a2 a3 a4 b1 b2 b3 b4 t hp1 hp2 hp3
    linarith
  have hsorted_eq : ∀ (p1 p2 p3 p4 q1 q2 q3 q4 : ℤ),
      p1 ≤ p2 → p2 ≤ p3 → p3 ≤ p4 → q1 ≤ q2 → q2 ≤ q3 → q3 ≤ q4 →
      (∀ t : ℤ, (t - p1) * (t - p2) * (t - p3) * (t - p4) =
                (t - q1) * (t - q2) * (t - q3) * (t - q4)) →
      p1 = q1 ∧ p2 = q2 ∧ p3 = q3 ∧ p4 = q4 := by
    intro p1 p2 p3 p4 q1 q2 q3 q4 hp12 hp23 hp34 hq12 hq23 hq34 hpol
    have hroot : ∀ r s1 s2 s3 s4 : ℤ, (r - s1) * (r - s2) * (r - s3) * (r - s4) = 0 →
        r = s1 ∨ r = s2 ∨ r = s3 ∨ r = s4 := fun r s1 s2 s3 s4 h => by
      rcases mul_eq_zero.mp h with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
        · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
      · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h4)))
    have hq1_in := hroot q1 p1 p2 p3 p4 (by rw [hpol q1]; ring)
    have hp1_in := hroot p1 q1 q2 q3 q4 (by rw [← hpol p1]; ring)
    have h1 : p1 = q1 := by
      rcases hq1_in with h | h | h | h <;> rcases hp1_in with h' | h' | h' | h' <;> omega
    subst h1
    have hpol3 : ∀ t : ℤ, (t - p2) * (t - p3) * (t - p4) = (t - q2) * (t - q3) * (t - q4) := by
      intro t
      by_cases ht : t = p1
      · have hA := hpol (p1 + 1); have hB := hpol (p1 + 2); have hC := hpol (p1 + 3)
        have c1 : (p1 + 1 - p2) * (p1 + 1 - p3) * (p1 + 1 - p4) =
            (p1 + 1 - q2) * (p1 + 1 - q3) * (p1 + 1 - q4) := by
          have : (p1 + 1 - p1) = 1 := by ring
          linarith
        have c2 : (p1 + 2 - p2) * (p1 + 2 - p3) * (p1 + 2 - p4) =
            (p1 + 2 - q2) * (p1 + 2 - q3) * (p1 + 2 - q4) := by
          have : (p1 + 2 - p1) = 2 := by ring
          linarith
        have c3 : (p1 + 3 - p2) * (p1 + 3 - p3) * (p1 + 3 - p4) =
            (p1 + 3 - q2) * (p1 + 3 - q3) * (p1 + 3 - q4) := by
          have : (p1 + 3 - p1) = 3 := by ring
          linarith
        subst ht; linear_combination 3 * c1 - 3 * c2 + c3
      · have hne0 : t - p1 ≠ 0 := sub_ne_zero.mpr ht
        have hfac : (t - p1) * ((t - p2) * (t - p3) * (t - p4) - (t - q2) * (t - q3) * (t - q4)) = 0 := by
          linarith [hpol t]
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact absurd h0 hne0
        · linarith
    have hroot3 : ∀ r s2 s3 s4 : ℤ, (r - s2) * (r - s3) * (r - s4) = 0 →
        r = s2 ∨ r = s3 ∨ r = s4 := fun r s2 s3 s4 h => by
      rcases mul_eq_zero.mp h with h23 | h4
      · rcases mul_eq_zero.mp h23 with h2 | h3
        · exact Or.inl (sub_eq_zero.mp h2)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h4))
    have hq2_in := hroot3 q2 p2 p3 p4 (by rw [hpol3 q2]; ring)
    have hp2_in := hroot3 p2 q2 q3 q4 (by rw [← hpol3 p2]; ring)
    have h2 : p2 = q2 := by
      rcases hq2_in with h | h | h <;> rcases hp2_in with h' | h' | h' <;> omega
    subst h2
    have hpol2 : ∀ t : ℤ, (t - p3) * (t - p4) = (t - q3) * (t - q4) := by
      intro t
      by_cases ht : t = p2
      · have c1 : (p2 + 1 - p3) * (p2 + 1 - p4) = (p2 + 1 - q3) * (p2 + 1 - q4) := by
          have := hpol3 (p2 + 1); linarith
        have c2 : (p2 + 2 - p3) * (p2 + 2 - p4) = (p2 + 2 - q3) * (p2 + 2 - q4) := by
          have := hpol3 (p2 + 2); linarith
        subst ht; linear_combination 2 * c1 - c2
      · have hne0 : t - p2 ≠ 0 := sub_ne_zero.mpr ht
        have hfac : (t - p2) * ((t - p3) * (t - p4) - (t - q3) * (t - q4)) = 0 := by
          linarith [hpol3 t]
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact absurd h0 hne0
        · linarith
    have hq3_in := mul_eq_zero.mp (by rw [hpol2 q3]; ring : (q3 - p3) * (q3 - p4) = 0)
    have hp3_in := mul_eq_zero.mp (by rw [← hpol2 p3]; ring : (p3 - q3) * (p3 - q4) = 0)
    have h3 : p3 = q3 := by
      rcases hq3_in with h | h <;> rcases hp3_in with h' | h' <;>
        have := sub_eq_zero.mp h <;> have := sub_eq_zero.mp h' <;> omega
    subst h3
    have h4 : p4 = q4 := by
      have c1 := hpol2 (p3 + 1)
      have : p3 + 1 - p3 = 1 := by ring
      linarith
    exact ⟨rfl, rfl, rfl, h4⟩
  have hsort4 : ∀ (z1 z2 z3 z4 : ℤ), ∃ s1 s2 s3 s4 : ℤ,
      s1 ≤ s2 ∧ s2 ≤ s3 ∧ s3 ≤ s4 ∧
      (∀ g : ℤ → ℝ, g s1 + g s2 + g s3 + g s4 = g z1 + g z2 + g z3 + g z4) ∧
      (∀ t : ℤ, (t - s1) * (t - s2) * (t - s3) * (t - s4) = (t - z1) * (t - z2) * (t - z3) * (t - z4)) := by
    intro z1 z2 z3 z4
    have hsort3 : ∃ c1 c2 c3 : ℤ, c1 ≤ c2 ∧ c2 ≤ c3 ∧
        (∀ g : ℤ → ℝ, g c1 + g c2 + g c3 = g z1 + g z2 + g z3) ∧
        (∀ t : ℤ, (t - c1) * (t - c2) * (t - c3) = (t - z1) * (t - z2) * (t - z3)) := by
      by_cases h12 : z1 ≤ z2
      · by_cases h23 : z2 ≤ z3
        · exact ⟨z1, z2, z3, h12, h23, fun _ => rfl, fun _ => rfl⟩
        · by_cases h13 : z1 ≤ z3
          · exact ⟨z1, z3, z2, h13, le_of_not_ge h23, fun _ => by ring, fun _ => by ring⟩
          · exact ⟨z3, z1, z2, le_of_not_ge h13, h12, fun _ => by ring, fun _ => by ring⟩
      · by_cases h13 : z1 ≤ z3
        · exact ⟨z2, z1, z3, le_of_not_ge h12, h13, fun _ => by ring, fun _ => by ring⟩
        · by_cases h23 : z2 ≤ z3
          · exact ⟨z2, z3, z1, h23, le_of_not_ge h13, fun _ => by ring, fun _ => by ring⟩
          · exact ⟨z3, z2, z1, le_of_not_ge h23, le_of_not_ge h12, fun _ => by ring, fun _ => by ring⟩
    rcases hsort3 with ⟨c1, c2, c3, h12, h23, hf3, hp3'⟩
    by_cases h41 : z4 ≤ c1
    · exact ⟨z4, c1, c2, c3, h41, h12, h23, fun g => by linarith [hf3 g],
        fun t => by linear_combination (t - z4) * hp3' t⟩
    · by_cases h42 : z4 ≤ c2
      · exact ⟨c1, z4, c2, c3, le_of_not_ge h41, h42, h23, fun g => by linarith [hf3 g],
          fun t => by linear_combination (t - z4) * hp3' t⟩
      · by_cases h43 : z4 ≤ c3
        · exact ⟨c1, c2, z4, c3, h12, le_of_not_ge h42, h43, fun g => by linarith [hf3 g],
            fun t => by linear_combination (t - z4) * hp3' t⟩
        · exact ⟨c1, c2, c3, z4, h12, h23, le_of_not_ge h43, fun g => by linarith [hf3 g],
            fun t => by linear_combination (t - z4) * hp3' t⟩
  rcases hsort4 a1 a2 a3 a4 with ⟨p1, p2, p3, p4, hp12, hp23, hp34, hfa, hpa⟩
  rcases hsort4 b1 b2 b3 b4 with ⟨q1, q2, q3, q4, hq12, hq23, hq34, hfb, hpb⟩
  have hpol_int : ∀ t : ℤ, (t - p1) * (t - p2) * (t - p3) * (t - p4) =
      (t - q1) * (t - q2) * (t - q3) * (t - q4) := fun t => by rw [hpa t, hpb t, hpoly t]
  rcases hsorted_eq p1 p2 p3 p4 q1 q2 q3 q4 hp12 hp23 hp34 hq12 hq23 hq34 hpol_int with
    ⟨rfl, rfl, rfl, rfl⟩
  linarith [hfa (fun z => f (z : ℝ)), hfb (fun z => f (z : ℝ))]

private lemma rpow_scale_shift {α m u : ℝ} (hm : 0 < m) (hu : 0 ≤ u) :
    (m + u) ^ α = m ^ α * (1 + u / m) ^ α := by
  have hmne : m ≠ 0 := ne_of_gt hm
  have heq : m + u = m * (1 + u / m) := by field_simp [hmne]
  rw [heq, Real.mul_rpow (le_of_lt hm) (by positivity)]

private lemma rpow_mul_inv_pow {α m : ℝ} (hm : 0 < m) (k : ℕ) :
    m ^ α / m ^ k = m ^ (α - k) := by
  rw [← Real.rpow_natCast m k, ← Real.rpow_sub hm]

private lemma abs_diff_four_rem_le {a1 a2 a3 a4 b1 b2 b3 b4 p1 p2 p3 p4 q1 q2 q3 q4 B : ℝ}
    (ha1 : 0 ≤ p1 - a1 ∧ p1 - a1 ≤ B) (ha2 : 0 ≤ p2 - a2 ∧ p2 - a2 ≤ B)
    (ha3 : 0 ≤ p3 - a3 ∧ p3 - a3 ≤ B) (ha4 : 0 ≤ p4 - a4 ∧ p4 - a4 ≤ B)
    (hb1 : 0 ≤ q1 - b1 ∧ q1 - b1 ≤ B) (hb2 : 0 ≤ q2 - b2 ∧ q2 - b2 ≤ B)
    (hb3 : 0 ≤ q3 - b3 ∧ q3 - b3 ≤ B) (hb4 : 0 ≤ q4 - b4 ∧ q4 - b4 ≤ B) :
    |((p1 + p2 + p3 + p4) - (q1 + q2 + q3 + q4)) -
      ((a1 + a2 + a3 + a4) - (b1 + b2 + b3 + b4))| ≤ 4 * B := by
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 600000 in
/-- Full uniform `k = 4` narrow-window separation theorem for ALL real powers `x^α` (`α ∈ (0, 1)`),
    covering all PTE AND non-PTE configurations simultaneously:
    for all `m ≥ 36`, `1 ≤ L`, `L^4 ≤ m`, and integers `a_i, b_j ∈ [m, m + L]` with
    `∑ a_i^α ≠ ∑ b_j^α`,
      `6 α (1 - α) (2 - α) (3 - α) · (m + L)^(α - 4) ≤ |∑ a_i^α - ∑ b_j^α|`. -/
theorem rpow_k4_narrow_window_exact {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m L : ℕ} (hm : 36 ≤ m) (hL1 : 1 ≤ L) (hL4 : L ^ 4 ≤ m)
    (a1 a2 a3 a4 b1 b2 b3 b4 : ℤ)
    (ha1 : (m : ℤ) ≤ a1) (ha1' : a1 ≤ m + L)
    (ha2 : (m : ℤ) ≤ a2) (ha2' : a2 ≤ m + L)
    (ha3 : (m : ℤ) ≤ a3) (ha3' : a3 ≤ m + L)
    (ha4 : (m : ℤ) ≤ a4) (ha4' : a4 ≤ m + L)
    (hb1 : (m : ℤ) ≤ b1) (hb1' : b1 ≤ m + L)
    (hb2 : (m : ℤ) ≤ b2) (hb2' : b2 ≤ m + L)
    (hb3 : (m : ℤ) ≤ b3) (hb3' : b3 ≤ m + L)
    (hb4 : (m : ℤ) ≤ b4) (hb4' : b4 ≤ m + L)
    (hne : (a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α ≠
           (b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α) :
    6 * α * (1 - α) * (2 - α) * (3 - α) * (((m + L : ℕ) : ℝ) ^ (α - 4)) ≤
      |((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α) -
       ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α)| := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm36 : (36 : ℝ) ≤ m := by exact_mod_cast hm
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL4_r : (L : ℝ) ^ 4 ≤ m := by exact_mod_cast hL4
  have hmM : (m : ℝ) ≤ ((m + L : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + L)
  have hM_le_m : ((m + L : ℕ) : ℝ) ^ (α - 4) ≤ (m : ℝ) ^ (α - 4) :=
    Real.rpow_le_rpow_of_nonpos hm_pos hmM (by linarith)
  have hC4_nn : 0 ≤ 6 * α * (1 - α) * (2 - α) * (3 - α) := by
    have : 0 ≤ 1 - α := by linarith
    have : 0 ≤ 2 - α := by linarith
    have : 0 ≤ 3 - α := by linarith
    positivity
  -- Helper: it suffices to beat `C₄(α) · m^(α - 4)` in the non-PTE cases
  have hgoal_of_m : 6 * α * (1 - α) * (2 - α) * (3 - α) * (m : ℝ) ^ (α - 4) ≤
      |((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α) -
       ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α)| →
      6 * α * (1 - α) * (2 - α) * (3 - α) * (((m + L : ℕ) : ℝ) ^ (α - 4)) ≤
      |((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α) -
       ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α)| :=
    fun h => le_trans (mul_le_mul_of_nonneg_left hM_le_m hC4_nn) h
  set u1 : ℤ := a1 - m; set u2 : ℤ := a2 - m; set u3 : ℤ := a3 - m; set u4 : ℤ := a4 - m
  set v1 : ℤ := b1 - m; set v2 : ℤ := b2 - m; set v3 : ℤ := b3 - m; set v4 : ℤ := b4 - m
  have hu1_0 : 0 ≤ u1 := by omega
  have hu1_L : u1 ≤ L := by omega
  have hu2_0 : 0 ≤ u2 := by omega
  have hu2_L : u2 ≤ L := by omega
  have hu3_0 : 0 ≤ u3 := by omega
  have hu3_L : u3 ≤ L := by omega
  have hu4_0 : 0 ≤ u4 := by omega
  have hu4_L : u4 ≤ L := by omega
  have hv1_0 : 0 ≤ v1 := by omega
  have hv1_L : v1 ≤ L := by omega
  have hv2_0 : 0 ≤ v2 := by omega
  have hv2_L : v2 ≤ L := by omega
  have hv3_0 : 0 ≤ v3 := by omega
  have hv3_L : v3 ≤ L := by omega
  have hv4_0 : 0 ≤ v4 := by omega
  have hv4_L : v4 ≤ L := by omega
  have hshift : ∀ a u : ℤ, u = a - m → 0 ≤ u →
      (a : ℝ) ^ α = (m : ℝ) ^ α * (1 + (u : ℝ) / m) ^ α := by
    intro a u hu hu0
    have ha_eq : (a : ℝ) = (m : ℝ) + (u : ℝ) := by
      have : a = (m : ℤ) + u := by omega
      exact_mod_cast this
    rw [ha_eq]
    exact rpow_scale_shift hm_pos (by exact_mod_cast hu0)
  have hta1 := hshift a1 u1 rfl hu1_0; have hta2 := hshift a2 u2 rfl hu2_0
  have hta3 := hshift a3 u3 rfl hu3_0; have hta4 := hshift a4 u4 rfl hu4_0
  have htb1 := hshift b1 v1 rfl hv1_0; have htb2 := hshift b2 v2 rfl hv2_0
  have htb3 := hshift b3 v3 rfl hv3_0; have htb4 := hshift b4 v4 rfl hv4_0
  have hma_pos : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm_pos α
  by_cases hp1 : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4
  · by_cases hp2 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2
    · by_cases hp3 : u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 = v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3
      · -- Case 1: PTE-4 (`Δp₁ = Δp₂ = Δp₃ = 0`), invoke exact PTE-4 theorem with `36 | Δe₄`
        have hap1 : a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4 := by omega
        have hap2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 := by
          have : (u1 + m) ^ 2 + (u2 + m) ^ 2 + (u3 + m) ^ 2 + (u4 + m) ^ 2 =
              (v1 + m) ^ 2 + (v2 + m) ^ 2 + (v3 + m) ^ 2 + (v4 + m) ^ 2 := by
            linear_combination hp2 + 2 * (m : ℤ) * hp1
          have h1 : a1 = u1 + m := by omega
          have h2 : a2 = u2 + m := by omega
          have h3 : a3 = u3 + m := by omega
          have h4 : a4 = u4 + m := by omega
          have g1 : b1 = v1 + m := by omega
          have g2 : b2 = v2 + m := by omega
          have g3 : b3 = v3 + m := by omega
          have g4 : b4 = v4 + m := by omega
          rw [h1, h2, h3, h4, g1, g2, g3, g4]; exact this
        have hap3 : a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 = b1 ^ 3 + b2 ^ 3 + b3 ^ 3 + b4 ^ 3 := by
          have : (u1 + m) ^ 3 + (u2 + m) ^ 3 + (u3 + m) ^ 3 + (u4 + m) ^ 3 =
              (v1 + m) ^ 3 + (v2 + m) ^ 3 + (v3 + m) ^ 3 + (v4 + m) ^ 3 := by
            linear_combination hp3 + 3 * (m : ℤ) * hp2 + 3 * (m : ℤ) ^ 2 * hp1
          have h1 : a1 = u1 + m := by omega
          have h2 : a2 = u2 + m := by omega
          have h3 : a3 = u3 + m := by omega
          have h4 : a4 = u4 + m := by omega
          have g1 : b1 = v1 + m := by omega
          have g2 : b2 = v2 + m := by omega
          have g3 : b3 = v3 + m := by omega
          have g4 : b4 = v4 + m := by omega
          rw [h1, h2, h3, h4, g1, g2, g3, g4]; exact this
        have he4_ne : a1 * a2 * a3 * a4 ≠ b1 * b2 * b3 * b4 := by
          intro heq
          exact hne (fun_sum_eq_of_equal_quartic_moments (fun x : ℝ => x ^ α)
            a1 a2 a3 a4 b1 b2 b3 b4 hap1 hap2 hap3 heq)
        have h36 := (pte4_e4_diff_ge_36 a1 a2 a3 a4 b1 b2 b3 b4 hap1 hap2 hap3 he4_ne).1
        have hconst : (1 / 6 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) * 36 =
            6 * α * (1 - α) * (2 - α) * (3 - α) := by ring
        have hc_nn : 0 ≤ (1 / 6 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) := by
          have : 0 ≤ 1 - α := by linarith
          have : 0 ≤ 2 - α := by linarith
          have : 0 ≤ 3 - α := by linarith
          positivity
        have hMpos : 0 < ((m + L : ℕ) : ℝ) ^ (α - 4) :=
          Real.rpow_pos_of_pos (lt_of_lt_of_le hm_pos hmM) _
        have ha1r : (m : ℝ) ≤ a1 := by exact_mod_cast ha1
        have ha1r' : (a1 : ℝ) ≤ (m + L : ℕ) := by exact_mod_cast ha1'
        have ha2r : (m : ℝ) ≤ a2 := by exact_mod_cast ha2
        have ha2r' : (a2 : ℝ) ≤ (m + L : ℕ) := by exact_mod_cast ha2'
        have ha3r : (m : ℝ) ≤ a3 := by exact_mod_cast ha3
        have ha3r' : (a3 : ℝ) ≤ (m + L : ℕ) := by exact_mod_cast ha3'
        have ha4r : (m : ℝ) ≤ a4 := by exact_mod_cast ha4
        have ha4r' : (a4 : ℝ) ≤ (m + L : ℕ) := by exact_mod_cast ha4'
        have hb1r : (m : ℝ) ≤ b1 := by exact_mod_cast hb1
        have hb1r' : (b1 : ℝ) ≤ (m + L : ℕ) := by exact_mod_cast hb1'
        have hb2r : (m : ℝ) ≤ b2 := by exact_mod_cast hb2
        have hb2r' : (b2 : ℝ) ≤ (m + L : ℕ) := by exact_mod_cast hb2'
        have hb3r : (m : ℝ) ≤ b3 := by exact_mod_cast hb3
        have hb3r' : (b3 : ℝ) ≤ (m + L : ℕ) := by exact_mod_cast hb3'
        have hb4r : (m : ℝ) ≤ b4 := by exact_mod_cast hb4
        have hb4r' : (b4 : ℝ) ≤ (m + L : ℕ) := by exact_mod_cast hb4'
        rcases lt_or_gt_of_ne he4_ne with hlt | hgt
        · have hstep := (rpow_k4_pte_two_sided hα0 hα1 hm_pos hmM a1 a2 a3 a4 b1 b2 b3 b4
            ha1r ha1r' ha2r ha2r' ha3r ha3r' ha4r ha4r' hb1r hb1r' hb2r hb2r' hb3r hb3r' hb4r hb4r'
            hap1 hap2 hap3 hlt).1
          have hge36 : (36 : ℝ) ≤ ((b1 * b2 * b3 * b4 - a1 * a2 * a3 * a4 : ℤ) : ℝ) := by
            have : 36 ≤ b1 * b2 * b3 * b4 - a1 * a2 * a3 * a4 := by
              rw [abs_of_pos (by omega)] at h36; exact h36
            exact_mod_cast this
          have hlb : 6 * α * (1 - α) * (2 - α) * (3 - α) * (((m + L : ℕ) : ℝ) ^ (α - 4)) ≤
              ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α) -
              ((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α) := by
            rw [← hconst]
            calc _ ≤ (1 / 6 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) *
                    ((b1 * b2 * b3 * b4 - a1 * a2 * a3 * a4 : ℤ) : ℝ) *
                    (((m + L : ℕ) : ℝ) ^ (α - 4)) := by gcongr
              _ ≤ _ := hstep
          rw [abs_sub_comm]; exact le_trans hlb (le_abs_self _)
        · have hstep := (rpow_k4_pte_two_sided hα0 hα1 hm_pos hmM b1 b2 b3 b4 a1 a2 a3 a4
            hb1r hb1r' hb2r hb2r' hb3r hb3r' hb4r hb4r' ha1r ha1r' ha2r ha2r' ha3r ha3r' ha4r ha4r'
            hap1.symm hap2.symm hap3.symm hgt).1
          have hge36 : (36 : ℝ) ≤ ((a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4 : ℤ) : ℝ) := by
            have : 36 ≤ a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4 := by
              rw [abs_of_neg (by omega)] at h36; omega
            exact_mod_cast this
          have hlb : 6 * α * (1 - α) * (2 - α) * (3 - α) * (((m + L : ℕ) : ℝ) ^ (α - 4)) ≤
              ((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α) -
              ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α) := by
            rw [← hconst]
            calc _ ≤ (1 / 6 : ℝ) * α * (1 - α) * (2 - α) * (3 - α) *
                    ((a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4 : ℤ) : ℝ) *
                    (((m + L : ℕ) : ℝ) ^ (α - 4)) := by gcongr
              _ ≤ _ := hstep
          exact le_trans hlb (le_abs_self _)
      · -- Case 2: `Δp₁ = Δp₂ = 0`, `Δp₃ ≠ 0` (`6 | Δp₃`, so `|Δp₃| ≥ 6`)
        apply hgoal_of_m
        have hdvd6 := pte4_p3_diff_dvd_six u1 u2 u3 u4 v1 v2 v3 v4 hp1
        rcases hdvd6 with ⟨q, hq⟩
        have hqne : q ≠ 0 := by intro h0; apply hp3; omega
        have hp3_ge6 : (6 : ℝ) ≤ |((u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 -
            (v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) : ℤ) : ℝ)| := by
          have hq1 : 1 ≤ |q| := Int.one_le_abs hqne
          have h6 : (6 : ℤ) ≤ |u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 - (v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3)| := by
            have heq : u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 - (v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) = -(6 * q) := by
              linarith
            rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 6)]
            linarith
          exact_mod_cast h6
        set c3 := α * (1 - α) * (2 - α) / 6
        set c4 := α * (1 - α) * (2 - α) * (3 - α) / 24
        have hc3_nn : 0 ≤ c3 := by
          have : 0 ≤ 1 - α := by linarith
          have : 0 ≤ 2 - α := by linarith
          dsimp [c3]; positivity
        have hc4_nn : 0 ≤ c4 := by
          have : 0 ≤ 1 - α := by linarith
          have : 0 ≤ 2 - α := by linarith
          have : 0 ≤ 3 - α := by linarith
          dsimp [c4]; positivity
        have hrem : ∀ u : ℤ, 0 ≤ u → u ≤ L →
            0 ≤ (1 + α * ((u : ℝ) / m) - α * (1 - α) / 2 * ((u : ℝ) / m) ^ 2 +
              c3 * ((u : ℝ) / m) ^ 3) - (1 + (u : ℝ) / m) ^ α ∧
            (1 + α * ((u : ℝ) / m) - α * (1 - α) / 2 * ((u : ℝ) / m) ^ 2 +
              c3 * ((u : ℝ) / m) ^ 3) - (1 + (u : ℝ) / m) ^ α ≤ c4 * ((L : ℝ) / m) ^ 4 := by
          intro u hu0 huL
          have ht0 : 0 ≤ (u : ℝ) / m := div_nonneg (by exact_mod_cast hu0) (le_of_lt hm_pos)
          have htL : (u : ℝ) / m ≤ (L : ℝ) / m :=
            div_le_div_of_nonneg_right (by exact_mod_cast huL) (le_of_lt hm_pos)
          have hup := rpow_one_add_le_cubic hα0 hα1 ht0
          have hlo := rpow_one_add_ge_quart hα0 hα1 ht0
          have hpow4 : ((u : ℝ) / m) ^ 4 ≤ ((L : ℝ) / m) ^ 4 := pow_le_pow_left₀ ht0 htL 4
          refine ⟨by dsimp [c3]; linarith, ?_⟩
          have := mul_le_mul_of_nonneg_left hpow4 hc4_nn
          dsimp [c3, c4] at *; linarith
        have hr_a1 := hrem u1 hu1_0 hu1_L; have hr_a2 := hrem u2 hu2_0 hu2_L
        have hr_a3 := hrem u3 hu3_0 hu3_L; have hr_a4 := hrem u4 hu4_0 hu4_L
        have hr_b1 := hrem v1 hv1_0 hv1_L; have hr_b2 := hrem v2 hv2_0 hv2_L
        have hr_b3 := hrem v3 hv3_0 hv3_L; have hr_b4 := hrem v4 hv4_0 hv4_L
        set Δf := ((1 + (u1 : ℝ) / m) ^ α + (1 + (u2 : ℝ) / m) ^ α +
                   (1 + (u3 : ℝ) / m) ^ α + (1 + (u4 : ℝ) / m) ^ α) -
                  ((1 + (v1 : ℝ) / m) ^ α + (1 + (v2 : ℝ) / m) ^ α +
                   (1 + (v3 : ℝ) / m) ^ α + (1 + (v4 : ℝ) / m) ^ α)
        set D3 : ℝ := ((u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 -
            (v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) : ℤ) : ℝ)
        have hp1r : (u1 : ℝ) + u2 + u3 + u4 = v1 + v2 + v3 + v4 := by exact_mod_cast hp1
        have hp2r : (u1 : ℝ) ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 := by
          exact_mod_cast hp2
        have hmain_eq : ((1 + α * ((u1 : ℝ) / m) - α * (1 - α) / 2 * ((u1 : ℝ) / m) ^ 2 + c3 * ((u1 : ℝ) / m) ^ 3) +
            (1 + α * ((u2 : ℝ) / m) - α * (1 - α) / 2 * ((u2 : ℝ) / m) ^ 2 + c3 * ((u2 : ℝ) / m) ^ 3) +
            (1 + α * ((u3 : ℝ) / m) - α * (1 - α) / 2 * ((u3 : ℝ) / m) ^ 2 + c3 * ((u3 : ℝ) / m) ^ 3) +
            (1 + α * ((u4 : ℝ) / m) - α * (1 - α) / 2 * ((u4 : ℝ) / m) ^ 2 + c3 * ((u4 : ℝ) / m) ^ 3)) -
           ((1 + α * ((v1 : ℝ) / m) - α * (1 - α) / 2 * ((v1 : ℝ) / m) ^ 2 + c3 * ((v1 : ℝ) / m) ^ 3) +
            (1 + α * ((v2 : ℝ) / m) - α * (1 - α) / 2 * ((v2 : ℝ) / m) ^ 2 + c3 * ((v2 : ℝ) / m) ^ 3) +
            (1 + α * ((v3 : ℝ) / m) - α * (1 - α) / 2 * ((v3 : ℝ) / m) ^ 2 + c3 * ((v3 : ℝ) / m) ^ 3) +
            (1 + α * ((v4 : ℝ) / m) - α * (1 - α) / 2 * ((v4 : ℝ) / m) ^ 2 + c3 * ((v4 : ℝ) / m) ^ 3)) =
            c3 * D3 / (m : ℝ) ^ 3 := by
          dsimp only [D3]; push_cast
          linear_combination (α / (m : ℝ)) * hp1r - (α * (1 - α) / (2 * (m : ℝ) ^ 2)) * hp2r
        have herr : |c3 * D3 / (m : ℝ) ^ 3 - Δf| ≤ 4 * c4 * ((L : ℝ) / m) ^ 4 := by
          rw [← hmain_eq]
          have h := abs_diff_four_rem_le hr_a1 hr_a2 hr_a3 hr_a4 hr_b1 hr_b2 hr_b3 hr_b4
          simpa [Δf, mul_assoc] using h
        have hmain_lb : 6 * c3 / (m : ℝ) ^ 3 ≤ |c3 * D3 / (m : ℝ) ^ 3| := by
          rw [abs_div, abs_mul, abs_of_nonneg hc3_nn, abs_of_pos (pow_pos hm_pos 3)]
          have hnum : 6 * c3 ≤ c3 * |D3| := by
            have := mul_le_mul_of_nonneg_left hp3_ge6 hc3_nn; linarith
          exact div_le_div_of_nonneg_right hnum (by positivity)
        have herr_ub : 4 * c4 * ((L : ℝ) / m) ^ 4 ≤ 3 * c3 / (m : ℝ) ^ 3 := by
          rw [div_pow]
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
          have h1 : 4 * c4 * ((L : ℝ) ^ 4 / (m : ℝ) ^ 4) ≤ 4 * c4 * ((m : ℝ) / (m : ℝ) ^ 4) := by
            gcongr
          have h2 : 4 * c4 * ((m : ℝ) / (m : ℝ) ^ 4) = ((3 - α) * c3) / (m : ℝ) ^ 3 := by
            dsimp [c3, c4]; field_simp [hmne]; ring
          have h3 : ((3 - α) * c3) / (m : ℝ) ^ 3 ≤ 3 * c3 / (m : ℝ) ^ 3 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith only [hα0]) hc3_nn
          linarith only [h1, h2, h3]
        have hΔf_lb : 3 * c3 / (m : ℝ) ^ 3 ≤ |Δf| := by
          have htri := abs_sub_abs_le_abs_sub (c3 * D3 / (m : ℝ) ^ 3) Δf
          have halg : 6 * c3 / (m : ℝ) ^ 3 - 3 * c3 / (m : ℝ) ^ 3 = 3 * c3 / (m : ℝ) ^ 3 := by ring
          linarith only [htri, hmain_lb, herr, herr_ub, halg]
        have hscale : |((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α) -
            ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α)| = (m : ℝ) ^ α * |Δf| := by
          rw [hta1, hta2, hta3, hta4, htb1, htb2, htb3, htb4]
          have : ((m : ℝ) ^ α * (1 + (u1 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (u2 : ℝ) / m) ^ α +
                  (m : ℝ) ^ α * (1 + (u3 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (u4 : ℝ) / m) ^ α) -
                 ((m : ℝ) ^ α * (1 + (v1 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (v2 : ℝ) / m) ^ α +
                  (m : ℝ) ^ α * (1 + (v3 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (v4 : ℝ) / m) ^ α) =
                 (m : ℝ) ^ α * Δf := by dsimp [Δf]; ring
          rw [this, abs_mul, abs_of_pos hma_pos]
        rw [hscale]
        have hmul := mul_le_mul_of_nonneg_left hΔf_lb (le_of_lt hma_pos)
        have hpow_eq : (m : ℝ) ^ α * (3 * c3 / (m : ℝ) ^ 3) =
            (3 * c3 * m) * (m : ℝ) ^ (α - 4) := by
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
          have hsub := rpow_mul_inv_pow (α := α) hm_pos 4
          push_cast at hsub; rw [← hsub]; field_simp [hmne]
        have hcoeff : 6 * α * (1 - α) * (2 - α) * (3 - α) ≤ 3 * c3 * m := by
          have hc_pos : 0 ≤ α * (1 - α) * (2 - α) := by
            have h1 : 0 ≤ 1 - α := by linarith only [hα1]
            have h2 : 0 ≤ 2 - α := by linarith only [hα1]
            positivity
          have h36 : 6 * (3 - α) ≤ (m : ℝ) / 2 := by linarith only [hα0, hm36]
          have hm1 := mul_le_mul_of_nonneg_left h36 hc_pos
          dsimp [c3]; linarith only [hm1]
        have hfin : 6 * α * (1 - α) * (2 - α) * (3 - α) * (m : ℝ) ^ (α - 4) ≤
            (3 * c3 * m) * (m : ℝ) ^ (α - 4) :=
          mul_le_mul_of_nonneg_right hcoeff (le_of_lt (Real.rpow_pos_of_pos hm_pos _))
        linarith only [hmul, hpow_eq, hfin]
    · -- Case 3: `Δp₁ = 0`, `Δp₂ ≠ 0` (`|Δp₂| ≥ 2` and `L ≥ 2`)
      apply hgoal_of_m
      have hL2 : 2 ≤ L := by
        by_contra hlt
        have hL_eq1 : L = 1 := by omega
        have hsq : ∀ x : ℤ, 0 ≤ x → x ≤ 1 → x ^ 2 = x := fun x h0 h1 => by
          have : x = 0 ∨ x = 1 := by omega
          rcases this with rfl | rfl <;> norm_num
        apply hp2
        rw [hsq u1 hu1_0 (by omega), hsq u2 hu2_0 (by omega), hsq u3 hu3_0 (by omega),
            hsq u4 hu4_0 (by omega), hsq v1 hv1_0 (by omega), hsq v2 hv2_0 (by omega),
            hsq v3 hv3_0 (by omega), hsq v4 hv4_0 (by omega)]
        exact hp1
      have hp2_even : 2 ∣ (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2)) := by
        have hpar : ∀ x : ℤ, 2 ∣ (x ^ 2 - x) := fun x => ⟨x * (x - 1) / 2, by
          have h2 : 2 ∣ x * (x - 1) := Int.even_mul_pred_self x |>.two_dvd
          have := Int.mul_ediv_cancel' h2; linarith⟩
        have hsum_par : 2 ∣ ((u1 ^ 2 - u1) + (u2 ^ 2 - u2) + (u3 ^ 2 - u3) + (u4 ^ 2 - u4) -
            ((v1 ^ 2 - v1) + (v2 ^ 2 - v2) + (v3 ^ 2 - v3) + (v4 ^ 2 - v4))) :=
          dvd_sub (dvd_add (dvd_add (dvd_add (hpar u1) (hpar u2)) (hpar u3)) (hpar u4))
                  (dvd_add (dvd_add (dvd_add (hpar v1) (hpar v2)) (hpar v3)) (hpar v4))
        have heq : (u1 ^ 2 - u1) + (u2 ^ 2 - u2) + (u3 ^ 2 - u3) + (u4 ^ 2 - u4) -
            ((v1 ^ 2 - v1) + (v2 ^ 2 - v2) + (v3 ^ 2 - v3) + (v4 ^ 2 - v4)) =
            u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) := by
          linear_combination -hp1
        rwa [heq] at hsum_par
      rcases hp2_even with ⟨q, hq⟩
      have hqne : q ≠ 0 := by intro h0; apply hp2; omega
      have hp2_ge2 : (2 : ℝ) ≤ |((u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 -
          (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) : ℤ) : ℝ)| := by
        have hq1 : 1 ≤ |q| := Int.one_le_abs hqne
        have : (2 : ℤ) ≤ |u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2)| := by
          rw [hq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
          linarith
        exact_mod_cast this
      set c2 := α * (1 - α) / 2
      set c3 := α * (1 - α) * (2 - α) / 6
      have hc2_nn : 0 ≤ c2 := by
        have h1 : 0 ≤ 1 - α := by linarith
        dsimp [c2]; positivity
      have hc3_nn : 0 ≤ c3 := by
        have h1 : 0 ≤ 1 - α := by linarith
        have h2 : 0 ≤ 2 - α := by linarith
        dsimp [c3]; positivity
      have hrem : ∀ u : ℤ, 0 ≤ u → u ≤ L →
          0 ≤ (1 + (u : ℝ) / m) ^ α - (1 + α * ((u : ℝ) / m) - c2 * ((u : ℝ) / m) ^ 2) ∧
          (1 + (u : ℝ) / m) ^ α - (1 + α * ((u : ℝ) / m) - c2 * ((u : ℝ) / m) ^ 2) ≤
            c3 * ((L : ℝ) / m) ^ 3 := by
        intro u hu0 huL
        have ht0 : 0 ≤ (u : ℝ) / m := div_nonneg (by exact_mod_cast hu0) (le_of_lt hm_pos)
        have htL : (u : ℝ) / m ≤ (L : ℝ) / m :=
          div_le_div_of_nonneg_right (by exact_mod_cast huL) (le_of_lt hm_pos)
        have hlo := rpow_one_add_ge_quad hα0 hα1 ht0
        have hup := rpow_one_add_le_cubic hα0 hα1 ht0
        have hpow3 : ((u : ℝ) / m) ^ 3 ≤ ((L : ℝ) / m) ^ 3 := pow_le_pow_left₀ ht0 htL 3
        refine ⟨by dsimp [c2]; linarith, ?_⟩
        have := mul_le_mul_of_nonneg_left hpow3 hc3_nn
        dsimp [c2, c3] at *; linarith
      have hr_a1 := hrem u1 hu1_0 hu1_L; have hr_a2 := hrem u2 hu2_0 hu2_L
      have hr_a3 := hrem u3 hu3_0 hu3_L; have hr_a4 := hrem u4 hu4_0 hu4_L
      have hr_b1 := hrem v1 hv1_0 hv1_L; have hr_b2 := hrem v2 hv2_0 hv2_L
      have hr_b3 := hrem v3 hv3_0 hv3_L; have hr_b4 := hrem v4 hv4_0 hv4_L
      set Δf := ((1 + (u1 : ℝ) / m) ^ α + (1 + (u2 : ℝ) / m) ^ α +
                 (1 + (u3 : ℝ) / m) ^ α + (1 + (u4 : ℝ) / m) ^ α) -
                ((1 + (v1 : ℝ) / m) ^ α + (1 + (v2 : ℝ) / m) ^ α +
                 (1 + (v3 : ℝ) / m) ^ α + (1 + (v4 : ℝ) / m) ^ α)
      set D2 : ℝ := ((u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 -
          (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) : ℤ) : ℝ)
      have hp1r : (u1 : ℝ) + u2 + u3 + u4 = v1 + v2 + v3 + v4 := by exact_mod_cast hp1
      have hmain_eq : ((1 + α * ((u1 : ℝ) / m) - c2 * ((u1 : ℝ) / m) ^ 2) +
          (1 + α * ((u2 : ℝ) / m) - c2 * ((u2 : ℝ) / m) ^ 2) +
          (1 + α * ((u3 : ℝ) / m) - c2 * ((u3 : ℝ) / m) ^ 2) +
          (1 + α * ((u4 : ℝ) / m) - c2 * ((u4 : ℝ) / m) ^ 2)) -
         ((1 + α * ((v1 : ℝ) / m) - c2 * ((v1 : ℝ) / m) ^ 2) +
          (1 + α * ((v2 : ℝ) / m) - c2 * ((v2 : ℝ) / m) ^ 2) +
          (1 + α * ((v3 : ℝ) / m) - c2 * ((v3 : ℝ) / m) ^ 2) +
          (1 + α * ((v4 : ℝ) / m) - c2 * ((v4 : ℝ) / m) ^ 2)) =
          -(c2 * D2 / (m : ℝ) ^ 2) := by
        dsimp only [D2]; push_cast
        linear_combination (α / (m : ℝ)) * hp1r
      have herr : |Δf - (-(c2 * D2 / (m : ℝ) ^ 2))| ≤ 4 * c3 * ((L : ℝ) / m) ^ 3 := by
        rw [← hmain_eq]
        have h := abs_diff_four_rem_le hr_a1 hr_a2 hr_a3 hr_a4 hr_b1 hr_b2 hr_b3 hr_b4
        simpa [Δf, mul_assoc] using h
      have hmain_lb : 2 * c2 / (m : ℝ) ^ 2 ≤ |-(c2 * D2 / (m : ℝ) ^ 2)| := by
        rw [abs_neg, abs_div, abs_mul, abs_of_nonneg hc2_nn, abs_of_pos (pow_pos hm_pos 2)]
        have hnum : 2 * c2 ≤ c2 * |D2| := by
          have := mul_le_mul_of_nonneg_left hp2_ge2 hc2_nn; linarith
        exact div_le_div_of_nonneg_right hnum (by positivity)
      have h2L3 : 2 * (L : ℝ) ^ 3 ≤ m := by
        have h2L : (2 : ℝ) ≤ L := by exact_mod_cast hL2
        have hstep : 2 * (L : ℝ) ^ 3 ≤ (L : ℝ) * (L : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right h2L (by positivity)
        linarith [show (L : ℝ) * (L : ℝ) ^ 3 = (L : ℝ) ^ 4 by ring]
      have herr_ub : 4 * c3 * ((L : ℝ) / m) ^ 3 ≤ (4 / 3 : ℝ) * c2 / (m : ℝ) ^ 2 := by
        rw [div_pow]
        have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have h1 : 4 * c3 * ((L : ℝ) ^ 3 / (m : ℝ) ^ 3) ≤ 4 * c3 * (((m : ℝ) / 2) / (m : ℝ) ^ 3) := by
          gcongr; linarith
        have h2 : 4 * c3 * (((m : ℝ) / 2) / (m : ℝ) ^ 3) = ((2 * (2 - α) / 3) * c2) / (m : ℝ) ^ 2 := by
          dsimp [c2, c3]; field_simp [hmne]; ring
        have h3 : ((2 * (2 - α) / 3) * c2) / (m : ℝ) ^ 2 ≤ (4 / 3 : ℝ) * c2 / (m : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hα0]) hc2_nn
        linarith only [h1, h2, h3]
      have hΔf_lb : (2 / 3 : ℝ) * c2 / (m : ℝ) ^ 2 ≤ |Δf| := by
        have htri := abs_sub_abs_le_abs_sub (-(c2 * D2 / (m : ℝ) ^ 2)) Δf
        rw [abs_sub_comm (-(c2 * D2 / (m : ℝ) ^ 2)) Δf] at htri
        have halg : 2 * c2 / (m : ℝ) ^ 2 - (4 / 3 : ℝ) * c2 / (m : ℝ) ^ 2 =
            (2 / 3 : ℝ) * c2 / (m : ℝ) ^ 2 := by ring
        linarith only [htri, hmain_lb, herr, herr_ub, halg]
      have hscale : |((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α) -
          ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α)| = (m : ℝ) ^ α * |Δf| := by
        rw [hta1, hta2, hta3, hta4, htb1, htb2, htb3, htb4]
        have : ((m : ℝ) ^ α * (1 + (u1 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (u2 : ℝ) / m) ^ α +
                (m : ℝ) ^ α * (1 + (u3 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (u4 : ℝ) / m) ^ α) -
               ((m : ℝ) ^ α * (1 + (v1 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (v2 : ℝ) / m) ^ α +
                (m : ℝ) ^ α * (1 + (v3 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (v4 : ℝ) / m) ^ α) =
               (m : ℝ) ^ α * Δf := by dsimp [Δf]; ring
        rw [this, abs_mul, abs_of_pos hma_pos]
      rw [hscale]
      have hmul := mul_le_mul_of_nonneg_left hΔf_lb (le_of_lt hma_pos)
      have hpow_eq : (m : ℝ) ^ α * ((2 / 3 : ℝ) * c2 / (m : ℝ) ^ 2) =
          ((2 / 3 : ℝ) * c2 * (m : ℝ) ^ 2) * (m : ℝ) ^ (α - 4) := by
        have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have hsub := rpow_mul_inv_pow (α := α) hm_pos 4
        push_cast at hsub; rw [← hsub]; field_simp [hmne]
      have hcoeff : 6 * α * (1 - α) * (2 - α) * (3 - α) ≤ (2 / 3 : ℝ) * c2 * (m : ℝ) ^ 2 := by
        have hc_pos : 0 ≤ α * (1 - α) := by
          have h1 : 0 ≤ 1 - α := by linarith only [hα1]
          positivity
        have h1 : 6 * (2 - α) * (3 - α) ≤ 36 := by
          have ha : (2 - α) * (3 - α) ≤ 2 * 3 :=
            mul_le_mul (by linarith only [hα0]) (by linarith only [hα0]) (by linarith only [hα1]) (by norm_num)
          linarith only [ha]
        have h2 : (36 : ℝ) ≤ (m : ℝ) ^ 2 / 3 := by
          have hsq : (36 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hm36 2
          linarith only [hsq]
        have hm1 := mul_le_mul_of_nonneg_left (le_trans h1 h2) hc_pos
        dsimp [c2]; linarith only [hm1]
      have hfin : 6 * α * (1 - α) * (2 - α) * (3 - α) * (m : ℝ) ^ (α - 4) ≤
          ((2 / 3 : ℝ) * c2 * (m : ℝ) ^ 2) * (m : ℝ) ^ (α - 4) :=
        mul_le_mul_of_nonneg_right hcoeff (le_of_lt (Real.rpow_pos_of_pos hm_pos _))
      linarith only [hmul, hpow_eq, hfin]
  · -- Case 4: `Δp₁ ≠ 0` (`|Δp₁| ≥ 1`)
    apply hgoal_of_m
    have hp1_ge1 : (1 : ℝ) ≤ |((u1 + u2 + u3 + u4 - (v1 + v2 + v3 + v4) : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |u1 + u2 + u3 + u4 - (v1 + v2 + v3 + v4)| :=
        Int.one_le_abs (sub_ne_zero.mpr hp1)
      exact_mod_cast this
    set Δf := ((1 + (u1 : ℝ) / m) ^ α + (1 + (u2 : ℝ) / m) ^ α +
               (1 + (u3 : ℝ) / m) ^ α + (1 + (u4 : ℝ) / m) ^ α) -
              ((1 + (v1 : ℝ) / m) ^ α + (1 + (v2 : ℝ) / m) ^ α +
               (1 + (v3 : ℝ) / m) ^ α + (1 + (v4 : ℝ) / m) ^ α)
    have hscale : |((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α) -
        ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α)| = (m : ℝ) ^ α * |Δf| := by
      rw [hta1, hta2, hta3, hta4, htb1, htb2, htb3, htb4]
      have : ((m : ℝ) ^ α * (1 + (u1 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (u2 : ℝ) / m) ^ α +
              (m : ℝ) ^ α * (1 + (u3 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (u4 : ℝ) / m) ^ α) -
             ((m : ℝ) ^ α * (1 + (v1 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (v2 : ℝ) / m) ^ α +
              (m : ℝ) ^ α * (1 + (v3 : ℝ) / m) ^ α + (m : ℝ) ^ α * (1 + (v4 : ℝ) / m) ^ α) =
             (m : ℝ) ^ α * Δf := by dsimp [Δf]; ring
      rw [this, abs_mul, abs_of_pos hma_pos]
    have hΔf_lb : (1 / 2 : ℝ) * α / m ≤ |Δf| := by
      by_cases hL_eq1 : L = 1
      · -- Subcase 4a: `L = 1`, each `u_i, v_j ∈ {0, 1}`
        have hlin01 : ∀ x : ℤ, 0 ≤ x → x ≤ 1 →
            (1 + (x : ℝ) / m) ^ α = 1 + (x : ℝ) * ((1 + 1 / (m : ℝ)) ^ α - 1) := by
          intro x hx0 hx1
          have : x = 0 ∨ x = 1 := by omega
          rcases this with rfl | rfl <;> simp
        have hΔf_eq : Δf = ((u1 + u2 + u3 + u4 - (v1 + v2 + v3 + v4) : ℤ) : ℝ) *
            ((1 + 1 / (m : ℝ)) ^ α - 1) := by
          dsimp only [Δf]
          rw [hlin01 u1 hu1_0 (by omega), hlin01 u2 hu2_0 (by omega),
              hlin01 u3 hu3_0 (by omega), hlin01 u4 hu4_0 (by omega),
              hlin01 v1 hv1_0 (by omega), hlin01 v2 hv2_0 (by omega),
              hlin01 v3 hv3_0 (by omega), hlin01 v4 hv4_0 (by omega)]
          push_cast; ring
        have hstep_lb : (1 / 2 : ℝ) * α / m ≤ (1 + 1 / (m : ℝ)) ^ α - 1 := by
          have hq := rpow_one_add_ge_quad hα0 hα1 (div_nonneg zero_le_one (le_of_lt hm_pos))
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
          have hsub : α * (1 - α) / 2 * (1 / (m : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) * α / m := by
            have h1 : (1 - α) / m ≤ 1 := by
              rw [div_le_one hm_pos]; linarith
            have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 2 : ℝ) * α / m)
            have heq : (1 / 2 : ℝ) * α / m * ((1 - α) / m) = α * (1 - α) / 2 * (1 / (m : ℝ)) ^ 2 := by
              field_simp [hmne]
            linarith only [this, heq]
          have halg : α * (1 / (m : ℝ)) - (1 / 2 : ℝ) * α / m = (1 / 2 : ℝ) * α / m := by ring
          linarith only [hq, hsub, halg]
        rw [hΔf_eq, abs_mul, abs_of_nonneg (le_trans (by positivity) hstep_lb)]
        have := mul_le_mul hp1_ge1 hstep_lb (by positivity) (by positivity)
        linarith
      · -- Subcase 4b: `L ≥ 2`, so `4 L² ≤ L⁴ ≤ m`
        have hL2 : 2 ≤ L := by omega
        set c2 := α * (1 - α) / 2
        have hc2_nn : 0 ≤ c2 := by
          have h1 : 0 ≤ 1 - α := by linarith only [hα1]
          dsimp [c2]; positivity
        have hrem : ∀ u : ℤ, 0 ≤ u → u ≤ L →
            0 ≤ (1 + α * ((u : ℝ) / m)) - (1 + (u : ℝ) / m) ^ α ∧
            (1 + α * ((u : ℝ) / m)) - (1 + (u : ℝ) / m) ^ α ≤ c2 * ((L : ℝ) / m) ^ 2 := by
          intro u hu0 huL
          have ht0 : 0 ≤ (u : ℝ) / m := div_nonneg (by exact_mod_cast hu0) (le_of_lt hm_pos)
          have htL : (u : ℝ) / m ≤ (L : ℝ) / m :=
            div_le_div_of_nonneg_right (by exact_mod_cast huL) (le_of_lt hm_pos)
          have hup := rpow_one_add_le_lin hα0 hα1 ht0
          have hlo := rpow_one_add_ge_quad hα0 hα1 ht0
          have hpow2 : ((u : ℝ) / m) ^ 2 ≤ ((L : ℝ) / m) ^ 2 := pow_le_pow_left₀ ht0 htL 2
          refine ⟨by linarith, ?_⟩
          have := mul_le_mul_of_nonneg_left hpow2 hc2_nn
          dsimp [c2] at *; linarith
        have hr_a1 := hrem u1 hu1_0 hu1_L; have hr_a2 := hrem u2 hu2_0 hu2_L
        have hr_a3 := hrem u3 hu3_0 hu3_L; have hr_a4 := hrem u4 hu4_0 hu4_L
        have hr_b1 := hrem v1 hv1_0 hv1_L; have hr_b2 := hrem v2 hv2_0 hv2_L
        have hr_b3 := hrem v3 hv3_0 hv3_L; have hr_b4 := hrem v4 hv4_0 hv4_L
        set D1 : ℝ := ((u1 + u2 + u3 + u4 - (v1 + v2 + v3 + v4) : ℤ) : ℝ)
        have hmain_eq : ((1 + α * ((u1 : ℝ) / m)) + (1 + α * ((u2 : ℝ) / m)) +
            (1 + α * ((u3 : ℝ) / m)) + (1 + α * ((u4 : ℝ) / m))) -
           ((1 + α * ((v1 : ℝ) / m)) + (1 + α * ((v2 : ℝ) / m)) +
            (1 + α * ((v3 : ℝ) / m)) + (1 + α * ((v4 : ℝ) / m))) = α * D1 / m := by
          dsimp only [D1]; push_cast
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
          field_simp [hmne]; ring
        have herr : |α * D1 / m - Δf| ≤ 4 * c2 * ((L : ℝ) / m) ^ 2 := by
          rw [← hmain_eq]
          have h := abs_diff_four_rem_le hr_a1 hr_a2 hr_a3 hr_a4 hr_b1 hr_b2 hr_b3 hr_b4
          simpa [Δf, mul_assoc] using h
        have hmain_lb : α / m ≤ |α * D1 / m| := by
          rw [abs_div, abs_mul, abs_of_pos hα0, abs_of_pos hm_pos]
          have := mul_le_mul_of_nonneg_left hp1_ge1 (le_of_lt hα0)
          gcongr; linarith
        have h4L2 : 4 * (L : ℝ) ^ 2 ≤ m := by
          have h2L : (2 : ℝ) ≤ L := by exact_mod_cast hL2
          have h4L : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num) h2L 2; norm_num at this; exact this
          have hstep := mul_le_mul_of_nonneg_right h4L (sq_nonneg (L : ℝ))
          linarith only [hstep, hL4_r, show (L : ℝ) ^ 2 * (L : ℝ) ^ 2 = (L : ℝ) ^ 4 by ring]
        have herr_ub : 4 * c2 * ((L : ℝ) / m) ^ 2 ≤ (1 / 2 : ℝ) * α / m := by
          rw [div_pow]
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
          have h1 : 4 * c2 * ((L : ℝ) ^ 2 / (m : ℝ) ^ 2) ≤ 4 * c2 * (((m : ℝ) / 4) / (m : ℝ) ^ 2) := by
            gcongr; linarith only [h4L2]
          have h2 : 4 * c2 * (((m : ℝ) / 4) / (m : ℝ) ^ 2) = (α * (1 - α) / 2) / m := by
            dsimp [c2]; field_simp [hmne]
          have h3 : (α * (1 - α) / 2) / m ≤ (1 / 2 : ℝ) * α / m := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
            have := mul_le_mul_of_nonneg_left (by linarith only [hα0] : 1 - α ≤ 1) (le_of_lt hα0)
            linarith only [this]
          linarith only [h1, h2, h3]
        have htri := abs_sub_abs_le_abs_sub (α * D1 / m) Δf
        have halg : α / (m : ℝ) - (1 / 2 : ℝ) * α / (m : ℝ) = (1 / 2 : ℝ) * α / (m : ℝ) := by ring
        linarith only [htri, hmain_lb, herr, herr_ub, halg]
    rw [hscale]
    have hmul := mul_le_mul_of_nonneg_left hΔf_lb (le_of_lt hma_pos)
    have hpow_eq : (m : ℝ) ^ α * ((1 / 2 : ℝ) * α / m) =
        ((1 / 2 : ℝ) * α * (m : ℝ) ^ 3) * (m : ℝ) ^ (α - 4) := by
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hsub := rpow_mul_inv_pow (α := α) hm_pos 4
      push_cast at hsub; rw [← hsub]; field_simp [hmne]
    have hcoeff : 6 * α * (1 - α) * (2 - α) * (3 - α) ≤ (1 / 2 : ℝ) * α * (m : ℝ) ^ 3 := by
      have h1 : 6 * (1 - α) * (2 - α) * (3 - α) ≤ 36 := by
        have ha : (1 - α) * (2 - α) ≤ 1 * 2 :=
          mul_le_mul (by linarith only [hα0]) (by linarith only [hα0]) (by linarith only [hα1]) (by norm_num)
        have hb : (1 - α) * (2 - α) * (3 - α) ≤ 2 * 3 :=
          mul_le_mul (by linarith only [ha]) (by linarith only [hα0]) (by linarith only [hα1]) (by norm_num)
        linarith only [hb]
      have h2 : (36 : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 3 := by
        have hc : (36 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hm36 3
        linarith only [hc]
      have hm1 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt hα0)
      linarith only [hm1]
    have hfin : 6 * α * (1 - α) * (2 - α) * (3 - α) * (m : ℝ) ^ (α - 4) ≤
        ((1 / 2 : ℝ) * α * (m : ℝ) ^ 3) * (m : ℝ) ^ (α - 4) :=
      mul_le_mul_of_nonneg_right hcoeff (le_of_lt (Real.rpow_pos_of_pos hm_pos _))
    linarith only [hmul, hpow_eq, hfin]

/-- Automatic `L ≥ 3` corollary of `rpow_k4_narrow_window_exact`: no lower bound on `m` needed
    since `3^4 = 81 ≥ 36`. -/
theorem rpow_k4_narrow_window_L3_exact {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m L : ℕ} (hL3 : 3 ≤ L) (hL4 : L ^ 4 ≤ m)
    (a1 a2 a3 a4 b1 b2 b3 b4 : ℤ)
    (ha1 : (m : ℤ) ≤ a1) (ha1' : a1 ≤ m + L)
    (ha2 : (m : ℤ) ≤ a2) (ha2' : a2 ≤ m + L)
    (ha3 : (m : ℤ) ≤ a3) (ha3' : a3 ≤ m + L)
    (ha4 : (m : ℤ) ≤ a4) (ha4' : a4 ≤ m + L)
    (hb1 : (m : ℤ) ≤ b1) (hb1' : b1 ≤ m + L)
    (hb2 : (m : ℤ) ≤ b2) (hb2' : b2 ≤ m + L)
    (hb3 : (m : ℤ) ≤ b3) (hb3' : b3 ≤ m + L)
    (hb4 : (m : ℤ) ≤ b4) (hb4' : b4 ≤ m + L)
    (hne : (a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α ≠
           (b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α) :
    6 * α * (1 - α) * (2 - α) * (3 - α) * (((m + L : ℕ) : ℝ) ^ (α - 4)) ≤
      |((a1 : ℝ) ^ α + (a2 : ℝ) ^ α + (a3 : ℝ) ^ α + (a4 : ℝ) ^ α) -
       ((b1 : ℝ) ^ α + (b2 : ℝ) ^ α + (b3 : ℝ) ^ α + (b4 : ℝ) ^ α)| := by
  have hm36 : 36 ≤ m := by
    have : 3 ^ 4 ≤ L ^ 4 := Nat.pow_le_pow_left hL3 4
    omega
  exact rpow_k4_narrow_window_exact hα0 hα1 hm36 (by omega) hL4 a1 a2 a3 a4 b1 b2 b3 b4
    ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hne

/-- Full uniform `k = 4` narrow-window separation theorem for ALL `r`-th roots (`r ≥ 2`),
    covering all PTE AND non-PTE configurations simultaneously:
    for all `r ≥ 2`, `m ≥ 36`, `1 ≤ L`, `L^4 ≤ m`, and integers `a_i, b_j ∈ [m, m + L]` with
    `∑ a_i^(1/r) ≠ ∑ b_j^(1/r)`,
      `(6(r-1)(2r-1)(3r-1)/r^4) · (m + L)^(1/r - 4) ≤ |∑ a_i^(1/r) - ∑ b_j^(1/r)|`. -/
theorem rth_root_k4_narrow_window_exact (r : ℕ) (hr : 2 ≤ r)
    {m L : ℕ} (hm : 36 ≤ m) (hL1 : 1 ≤ L) (hL4 : L ^ 4 ≤ m)
    (a1 a2 a3 a4 b1 b2 b3 b4 : ℤ)
    (ha1 : (m : ℤ) ≤ a1) (ha1' : a1 ≤ m + L)
    (ha2 : (m : ℤ) ≤ a2) (ha2' : a2 ≤ m + L)
    (ha3 : (m : ℤ) ≤ a3) (ha3' : a3 ≤ m + L)
    (ha4 : (m : ℤ) ≤ a4) (ha4' : a4 ≤ m + L)
    (hb1 : (m : ℤ) ≤ b1) (hb1' : b1 ≤ m + L)
    (hb2 : (m : ℤ) ≤ b2) (hb2' : b2 ≤ m + L)
    (hb3 : (m : ℤ) ≤ b3) (hb3' : b3 ≤ m + L)
    (hb4 : (m : ℤ) ≤ b4) (hb4' : b4 ≤ m + L)
    (hne : (a1 : ℝ) ^ ((1 : ℝ) / r) + (a2 : ℝ) ^ ((1 : ℝ) / r) +
           (a3 : ℝ) ^ ((1 : ℝ) / r) + (a4 : ℝ) ^ ((1 : ℝ) / r) ≠
           (b1 : ℝ) ^ ((1 : ℝ) / r) + (b2 : ℝ) ^ ((1 : ℝ) / r) +
           (b3 : ℝ) ^ ((1 : ℝ) / r) + (b4 : ℝ) ^ ((1 : ℝ) / r)) :
    (6 * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) * (3 * (r : ℝ) - 1) / (r : ℝ) ^ 4) *
        (((m + L : ℕ) : ℝ) ^ ((1 : ℝ) / r - 4)) ≤
      |((a1 : ℝ) ^ ((1 : ℝ) / r) + (a2 : ℝ) ^ ((1 : ℝ) / r) +
        (a3 : ℝ) ^ ((1 : ℝ) / r) + (a4 : ℝ) ^ ((1 : ℝ) / r)) -
       ((b1 : ℝ) ^ ((1 : ℝ) / r) + (b2 : ℝ) ^ ((1 : ℝ) / r) +
        (b3 : ℝ) ^ ((1 : ℝ) / r) + (b4 : ℝ) ^ ((1 : ℝ) / r))| := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hα0 : (0 : ℝ) < 1 / r := div_pos zero_lt_one hr_pos
  have hα1 : (1 : ℝ) / r < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast (by omega : 1 < r))
  have h := rpow_k4_narrow_window_exact hα0 hα1 hm hL1 hL4 a1 a2 a3 a4 b1 b2 b3 b4
    ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hne
  have hconst : 6 * ((1 : ℝ) / r) * (1 - (1 : ℝ) / r) * (2 - (1 : ℝ) / r) * (3 - (1 : ℝ) / r) =
      6 * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) * (3 * (r : ℝ) - 1) / (r : ℝ) ^ 4 := by
    field_simp [ne_of_gt hr_pos]
  rw [← hconst]
  exact h

/-- Automatic `L ≥ 3` corollary of `rth_root_k4_narrow_window_exact` for all `r ≥ 2`. -/
theorem rth_root_k4_narrow_window_L3_exact (r : ℕ) (hr : 2 ≤ r)
    {m L : ℕ} (hL3 : 3 ≤ L) (hL4 : L ^ 4 ≤ m)
    (a1 a2 a3 a4 b1 b2 b3 b4 : ℤ)
    (ha1 : (m : ℤ) ≤ a1) (ha1' : a1 ≤ m + L)
    (ha2 : (m : ℤ) ≤ a2) (ha2' : a2 ≤ m + L)
    (ha3 : (m : ℤ) ≤ a3) (ha3' : a3 ≤ m + L)
    (ha4 : (m : ℤ) ≤ a4) (ha4' : a4 ≤ m + L)
    (hb1 : (m : ℤ) ≤ b1) (hb1' : b1 ≤ m + L)
    (hb2 : (m : ℤ) ≤ b2) (hb2' : b2 ≤ m + L)
    (hb3 : (m : ℤ) ≤ b3) (hb3' : b3 ≤ m + L)
    (hb4 : (m : ℤ) ≤ b4) (hb4' : b4 ≤ m + L)
    (hne : (a1 : ℝ) ^ ((1 : ℝ) / r) + (a2 : ℝ) ^ ((1 : ℝ) / r) +
           (a3 : ℝ) ^ ((1 : ℝ) / r) + (a4 : ℝ) ^ ((1 : ℝ) / r) ≠
           (b1 : ℝ) ^ ((1 : ℝ) / r) + (b2 : ℝ) ^ ((1 : ℝ) / r) +
           (b3 : ℝ) ^ ((1 : ℝ) / r) + (b4 : ℝ) ^ ((1 : ℝ) / r)) :
    (6 * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) * (3 * (r : ℝ) - 1) / (r : ℝ) ^ 4) *
        (((m + L : ℕ) : ℝ) ^ ((1 : ℝ) / r - 4)) ≤
      |((a1 : ℝ) ^ ((1 : ℝ) / r) + (a2 : ℝ) ^ ((1 : ℝ) / r) +
        (a3 : ℝ) ^ ((1 : ℝ) / r) + (a4 : ℝ) ^ ((1 : ℝ) / r)) -
       ((b1 : ℝ) ^ ((1 : ℝ) / r) + (b2 : ℝ) ^ ((1 : ℝ) / r) +
        (b3 : ℝ) ^ ((1 : ℝ) / r) + (b4 : ℝ) ^ ((1 : ℝ) / r))| := by
  have hm36 : 36 ≤ m := by
    have : 3 ^ 4 ≤ L ^ 4 := Nat.pow_le_pow_left hL3 4
    omega
  exact rth_root_k4_narrow_window_exact r hr hm36 (by omega) hL4 a1 a2 a3 a4 b1 b2 b3 b4
    ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hne

end SSRExact
