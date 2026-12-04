import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Cubic & Quartic Shift Interlacing and Pure Rolle-Theorem `3`- and `4`-Convexity

This module proves, with zero integration and zero external dependencies:

1. **`cubic_interlacing_of_shift`**: For sorted `a₁ ≤ a₂ ≤ a₃`, `b₁ ≤ b₂ ≤ b₃` in `ℝ` with equal
   `p₁, p₂` and `e₃(b) > e₃(a)`:
     `a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃`.
2. **`three_convex_sum_le`**: For any `C³` function `φ` with `φ''' ≥ 0` on `[A, B]` and cubic
   interlacing, `φ(a₁) + φ(a₂) + φ(a₃) ≤ φ(b₁) + φ(b₂) + φ(b₃)`.
3. **`quartic_interlacing_of_shift`** (**NEW**): For sorted `a₁ ≤ a₂ ≤ a₃ ≤ a₄`,
   `b₁ ≤ b₂ ≤ b₃ ≤ b₄` in `ℝ` with equal `p₁, p₂, p₃` and `e₄(b) > e₄(a)`:
     `a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃ ≤ b₄ < a₄`.
4. **`four_concave_sum_le`** (**NEW**): For any `C⁴` function `φ` with `φ⁽⁴⁾ ≤ 0` on `[A, B]` and
   quartic interlacing, via exact cubic Lagrange/Hermite interpolation and the Cauchy–Rolle trick
   `h(t) = ψ(t) - (ψ(x)/Q(x)) Q(t)`:
     `φ(a₁) + φ(a₂) + φ(a₃) + φ(a₄) ≤ φ(b₁) + φ(b₂) + φ(b₃) + φ(b₄)`.
-/

namespace SSRExact

/-! ### Part 1: Strict Root Interlacing for Shifted Monic Cubics & Quartics -/

/-- Exact cubic shift identity over `ℝ`. -/
lemma cubic_shift_real (a1 a2 a3 b1 b2 b3 x : ℝ)
    (hp1 : a1 + a2 + a3 = b1 + b2 + b3)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2) :
    (x - b1) * (x - b2) * (x - b3) - (x - a1) * (x - a2) * (x - a3) =
      a1 * a2 * a3 - b1 * b2 * b3 := by
  have he2 : a1 * a2 + a2 * a3 + a3 * a1 = b1 * b2 + b2 * b3 + b3 * b1 := by
    linear_combination ((a1 + a2 + a3 + b1 + b2 + b3) * hp1 - hp2) / 2
  linear_combination x ^ 2 * hp1 - x * he2

/-- **Cubic Shift Interlacing**: equal `p₁, p₂` and `e₃(b) > e₃(a)` imply
    `a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃`. -/
theorem cubic_interlacing_of_shift (a1 a2 a3 b1 b2 b3 : ℝ)
    (ha12 : a1 ≤ a2) (ha23 : a2 ≤ a3) (hb12 : b1 ≤ b2) (hb23 : b2 ≤ b3)
    (hp1 : a1 + a2 + a3 = b1 + b2 + b3)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2)
    (he3 : a1 * a2 * a3 < b1 * b2 * b3) :
    a1 < b1 ∧ b1 ≤ b2 ∧ b2 < a2 ∧ a2 ≤ a3 ∧ a3 < b3 := by
  have hQ_neg : ∀ x, (x - a1) * (x - a2) * (x - a3) = 0 → (x - b1) * (x - b2) * (x - b3) < 0 := by
    intro x hx; have := cubic_shift_real a1 a2 a3 b1 b2 b3 x hp1 hp2; linarith
  have hP_pos : ∀ x, (x - b1) * (x - b2) * (x - b3) = 0 → 0 < (x - a1) * (x - a2) * (x - a3) := by
    intro x hx; have := cubic_shift_real a1 a2 a3 b1 b2 b3 x hp1 hp2; linarith
  have ha1_q := hQ_neg a1 (by ring)
  have ha2_q := hQ_neg a2 (by ring)
  have ha3_q := hQ_neg a3 (by ring)
  have hb1_p := hP_pos b1 (by ring)
  have hb2_p := hP_pos b2 (by ring)
  have hb3_p := hP_pos b3 (by ring)
  -- Sign of `(x - a1)(x - a2)(x - a3) > 0` forces `x ∈ (a1, a2) ∪ (a3, ∞)`
  have hmem_p : ∀ x, 0 < (x - a1) * (x - a2) * (x - a3) → (a1 < x ∧ x < a2) ∨ a3 < x := by
    intro x hx
    by_contra h; push Not at h
    rcases le_or_gt x a1 with h1 | h1
    · have p12 : 0 ≤ (x - a1) * (x - a2) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr (le_trans h1 ha12))
      have p123 : (x - a1) * (x - a2) * (x - a3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos p12 (sub_nonpos.mpr (le_trans h1 (le_trans ha12 ha23)))
      linarith
    · have h2 : a2 ≤ x := h.1 h1
      have h3 : x ≤ a3 := h.2
      have p12 : 0 ≤ (x - a1) * (x - a2) :=
        mul_nonneg (sub_nonneg.mpr (le_of_lt h1)) (sub_nonneg.mpr h2)
      have p123 : (x - a1) * (x - a2) * (x - a3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos p12 (sub_nonpos.mpr h3)
      linarith
  -- Sign of `(x - b1)(x - b2)(x - b3) < 0` forces `x < b1 ∨ (b2 < x ∧ x < b3)`
  have hmem_q : ∀ x, (x - b1) * (x - b2) * (x - b3) < 0 → x < b1 ∨ (b2 < x ∧ x < b3) := by
    intro x hx
    by_contra h; push Not at h
    rcases le_or_gt b3 x with h3 | h3
    · have p12 : 0 ≤ (x - b1) * (x - b2) :=
        mul_nonneg (sub_nonneg.mpr (le_trans hb12 (le_trans hb23 h3))) (sub_nonneg.mpr (le_trans hb23 h3))
      have p123 : 0 ≤ (x - b1) * (x - b2) * (x - b3) :=
        mul_nonneg p12 (sub_nonneg.mpr h3)
      linarith
    · have h1 : b1 ≤ x := h.1
      have h2 : x ≤ b2 := by by_contra hc; push Not at hc; have := h.2 hc; linarith
      have p12 : (x - b1) * (x - b2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)
      have p123 : 0 ≤ (x - b1) * (x - b2) * (x - b3) :=
        mul_nonneg_of_nonpos_of_nonpos p12 (sub_nonpos.mpr (le_of_lt h3))
      linarith
  have ha3_lt_b3 : a3 < b3 := by rcases hmem_q a3 ha3_q with h | ⟨_, h⟩ <;> linarith
  have ha1_lt_b1 : a1 < b1 := by rcases hmem_p b1 hb1_p with ⟨h, _⟩ | h <;> linarith
  have hb2_lt_a2 : b2 < a2 := by
    rcases hmem_p b2 hb2_p with ⟨_, h⟩ | h
    · exact h
    · -- If `a3 < b2`, then `b2, b3 > a3`, so `b1 + b2 + b3 > a1 + a2 + a3` unless `b1 < a2`,
      -- wait: `a2 < b3` and `a2 < b2`, so by `hmem_q a2`, `a2 < b1`, contradicting `a1 < b1`?
      -- Actually if `a3 < b2`, then `b2 > a3 >= a2 >= a1`, so `a1, a2, a3 < b2`, hence `hmem_q` forces `a1, a2, a3 < b1`,
      -- giving `a1 + a2 + a3 < 3 b1 <= b1 + b2 + b3`, contradicting `hp1`!
      have h1 : a1 < b1 := ha1_lt_b1
      have h2 : a2 < b1 := by rcases hmem_q a2 ha2_q with hq | ⟨hq, _⟩ <;> linarith
      have h3 : a3 < b1 := by rcases hmem_q a3 ha3_q with hq | ⟨hq, _⟩ <;> linarith
      linarith
  exact ⟨ha1_lt_b1, hb12, hb2_lt_a2, ha23, ha3_lt_b3⟩

/-- Exact quartic shift identity over `ℝ`. -/
lemma quartic_shift_real (a1 a2 a3 a4 b1 b2 b3 b4 x : ℝ)
    (hp1 : a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)
    (hp3 : a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 = b1 ^ 3 + b2 ^ 3 + b3 ^ 3 + b4 ^ 3) :
    (x - b1) * (x - b2) * (x - b3) * (x - b4) - (x - a1) * (x - a2) * (x - a3) * (x - a4) =
      b1 * b2 * b3 * b4 - a1 * a2 * a3 * a4 := by
  have he2 : a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4 =
      b1 * b2 + b1 * b3 + b1 * b4 + b2 * b3 + b2 * b4 + b3 * b4 := by
    linear_combination ((a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4) * hp1 - hp2) / 2
  have he3 : a1 * a2 * a3 + a1 * a2 * a4 + a1 * a3 * a4 + a2 * a3 * a4 =
      b1 * b2 * b3 + b1 * b2 * b4 + b1 * b3 * b4 + b2 * b3 * b4 := by
    linear_combination
      (((a1 + a2 + a3 + a4) ^ 2 + (a1 + a2 + a3 + a4) * (b1 + b2 + b3 + b4) +
        (b1 + b2 + b3 + b4) ^ 2) * hp1
       - 3 * (a1 + a2 + a3 + a4) * hp2
       - 3 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) * hp1
       + 2 * hp3) / 6
  linear_combination x ^ 3 * hp1 - x ^ 2 * he2 + x * he3

/-- **QUARTIC INTERLACING THEOREM (`k = 4`)**:
    For sorted `a₁ ≤ a₂ ≤ a₃ ≤ a₄` and `b₁ ≤ b₂ ≤ b₃ ≤ b₄` in `ℝ` with equal `p₁, p₂, p₃`
    and `e₄(b) > e₄(a)`, their roots strictly interlace:
      `a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃ ≤ b₄ < a₄`! -/
theorem quartic_interlacing_of_shift (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ)
    (ha12 : a1 ≤ a2) (ha23 : a2 ≤ a3) (ha34 : a3 ≤ a4)
    (hb12 : b1 ≤ b2) (hb23 : b2 ≤ b3) (hb34 : b3 ≤ b4)
    (hp1 : a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)
    (hp3 : a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 = b1 ^ 3 + b2 ^ 3 + b3 ^ 3 + b4 ^ 3)
    (he4 : a1 * a2 * a3 * a4 < b1 * b2 * b3 * b4) :
    a1 < b1 ∧ b1 ≤ b2 ∧ b2 < a2 ∧ a2 ≤ a3 ∧ a3 < b3 ∧ b3 ≤ b4 ∧ b4 < a4 := by
  have hQ_pos : ∀ x, (x - a1) * (x - a2) * (x - a3) * (x - a4) = 0 →
      0 < (x - b1) * (x - b2) * (x - b3) * (x - b4) := by
    intro x hx; have := quartic_shift_real a1 a2 a3 a4 b1 b2 b3 b4 x hp1 hp2 hp3; linarith
  have hP_neg : ∀ x, (x - b1) * (x - b2) * (x - b3) * (x - b4) = 0 →
      (x - a1) * (x - a2) * (x - a3) * (x - a4) < 0 := by
    intro x hx; have := quartic_shift_real a1 a2 a3 a4 b1 b2 b3 b4 x hp1 hp2 hp3; linarith
  -- `P(x) < 0` forces `x ∈ (a1, a2) ∪ (a3, a4)`!
  have hmem_p : ∀ x, (x - a1) * (x - a2) * (x - a3) * (x - a4) < 0 →
      (a1 < x ∧ x < a2) ∨ (a3 < x ∧ x < a4) := by
    intro x hx
    by_contra h; push Not at h
    have hmul : (x - a1) * (x - a2) * (x - a3) * (x - a4) =
        ((x - a1) * (x - a2)) * ((x - a3) * (x - a4)) := by ring
    rcases le_or_gt x a1 with h1 | h1
    · have p1 : 0 ≤ (x - a1) * (x - a2) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr (le_trans h1 ha12))
      have p2 : 0 ≤ (x - a3) * (x - a4) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_trans h1 (le_trans ha12 ha23)))
          (sub_nonpos.mpr (le_trans h1 (le_trans ha12 (le_trans ha23 ha34))))
      linarith [mul_nonneg p1 p2]
    · have h2 : a2 ≤ x := h.1 h1
      rcases le_or_gt x a3 with h3 | h3
      · have p1 : 0 ≤ (x - a1) * (x - a2) :=
          mul_nonneg (sub_nonneg.mpr (le_of_lt h1)) (sub_nonneg.mpr h2)
        have p2 : 0 ≤ (x - a3) * (x - a4) :=
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h3) (sub_nonpos.mpr (le_trans h3 ha34))
        linarith [mul_nonneg p1 p2]
      · have h4 : a4 ≤ x := h.2 h3
        have p1 : 0 ≤ (x - a1) * (x - a2) :=
          mul_nonneg (sub_nonneg.mpr (le_of_lt h1)) (sub_nonneg.mpr h2)
        have p2 : 0 ≤ (x - a3) * (x - a4) :=
          mul_nonneg (sub_nonneg.mpr (le_of_lt h3)) (sub_nonneg.mpr h4)
        linarith [mul_nonneg p1 p2]
  -- `Q(x) > 0` forces `x < b1 ∨ (b2 < x ∧ x < b3) ∨ b4 < x`!
  have hmem_q : ∀ x, 0 < (x - b1) * (x - b2) * (x - b3) * (x - b4) →
      x < b1 ∨ (b2 < x ∧ x < b3) ∨ b4 < x := by
    intro x hx
    by_contra h; push Not at h
    have hmul : (x - b1) * (x - b2) * (x - b3) * (x - b4) =
        ((x - b1) * (x - b2)) * ((x - b3) * (x - b4)) := by ring
    rcases le_or_gt x b2 with h2 | h2
    · have h1 : b1 ≤ x := h.1
      have p1 : (x - b1) * (x - b2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)
      have p2 : 0 ≤ (x - b3) * (x - b4) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_trans h2 hb23))
          (sub_nonpos.mpr (le_trans h2 (le_trans hb23 hb34)))
      linarith [mul_nonpos_of_nonpos_of_nonneg p1 p2]
    · have h3 : b3 ≤ x := h.2.1 h2
      have h4 : x ≤ b4 := h.2.2
      have p1 : 0 ≤ (x - b1) * (x - b2) :=
        mul_nonneg (sub_nonneg.mpr (le_trans hb12 (le_of_lt h2))) (sub_nonneg.mpr (le_of_lt h2))
      have p2 : (x - b3) * (x - b4) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h3) (sub_nonpos.mpr h4)
      linarith [mul_nonpos_of_nonneg_of_nonpos p1 p2]
  have hb1 := hmem_p b1 (hP_neg b1 (by ring))
  have hb2 := hmem_p b2 (hP_neg b2 (by ring))
  have hb3 := hmem_p b3 (hP_neg b3 (by ring))
  have hb4 := hmem_p b4 (hP_neg b4 (by ring))
  have ha2 := hmem_q a2 (hQ_pos a2 (by ring))
  have ha3 := hmem_q a3 (hQ_pos a3 (by ring))
  have ha1_lt_b1 : a1 < b1 := by rcases hb1 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hb4_lt_a4 : b4 < a4 := by rcases hb4 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  -- Notice: if `b2 ≥ a2`, then `b2, b3, b4 ∈ (a3, a4)` (since `b2` can't be in `[a2, a3]`).
  -- Then `a2, a3 < b2`, so `hmem_q` forces `a2, a3 < b1` (Wait: `a2 ≤ a3 < b2` => `a2, a3` cannot be `> b2`,
  -- so both `a2, a3 < b1`, hence `b1 > a3` too!). Then ALL four `b_j > a3`, wait:
  -- even better, let's check `b2 < a2` and `a3 < b3` directly using `hp1` and `hp2` (variance)!
  have hb2_lt_a2 : b2 < a2 := by
    rcases hb2 with ⟨_, h⟩ | ⟨h3, _⟩
    · exact h
    · -- All of `b2, b3, b4 > a3`. If `b1 > a3`, then `b1,b2,b3,b4 ∈ (a3, a4)`!
      -- Otherwise `b1 ∈ (a1, a2)`, so `a2, a3 ∈ (b1, b2)`, contradicting `hmem_q a2` (`a2 < b1 ∨ b2 < a2 ∨ b4 < a2`)!
      rcases hb1 with ⟨_, hb1_a2⟩ | ⟨hb1_a3, _⟩
      · rcases ha2 with h | ⟨h, _⟩ | h <;> linarith
      · -- All 4 `b_j` lie strictly in `(a3, a4)`, so `b1,b2,b3,b4 > a3`.
        -- Wait: then `∑ (a_i - a3)²` vs `∑ (b_j - a3)²`, OR `P(x)` has derivative/sum obstruction!
        -- Even simpler: by `hmem_q` on `a3`: `a3 < b1` (true), and on `a4`: `b4 < a4` (true).
        -- Wait: ALL four `b_j ∈ (a3, a4)` implies `b1 + b2 + b3 + b4` can still equal `a1 + a2 + a3 + a4`?
        -- CHECK `p₂ - 2 a3 p₁ + 4 a3²`: NO, check `(a4 - a3) * (b_j - a3)` vs `(a_i - a3)`:
        -- Let `y_j = b_j - a3 ∈ (0, D)` where `D = a4 - a3 > 0`, and `x_i = a_i - a3` with `x1 ≤ x2 ≤ 0 = x3 < x4 = D`!
        -- Then `∑ y_j = ∑ x_i ≤ D`, so `y_j ∈ (0, D)` and `∑ y_j ≤ D`, which implies:
        --   `∑ y_j² < (∑ y_j)² ≤ D²` (since `y_j > 0`!) while `∑ x_i² = x1² + x2² + D² ≥ D²`!!
        -- ONE-LINE CONTRADICTION!!
        have h1 : a1 - a3 ≤ 0 := by linarith
        have h2 : a2 - a3 ≤ 0 := by linarith
        have hy1 : 0 < b1 - a3 := by linarith
        have hy2 : 0 < b2 - a3 := by linarith
        have hy3 : 0 < b3 - a3 := by linarith
        have hy4 : 0 < b4 - a3 := by linarith
        have hysum : (b1 - a3) + (b2 - a3) + (b3 - a3) + (b4 - a3) ≤ a4 - a3 := by linarith
        have hy_sq_lt : (b1 - a3) ^ 2 + (b2 - a3) ^ 2 + (b3 - a3) ^ 2 + (b4 - a3) ^ 2 <
            ((b1 - a3) + (b2 - a3) + (b3 - a3) + (b4 - a3)) ^ 2 := by
          have p12 := mul_pos hy1 hy2; have p13 := mul_pos hy1 hy3; have p14 := mul_pos hy1 hy4
          have p23 := mul_pos hy2 hy3; have p24 := mul_pos hy2 hy4; have p34 := mul_pos hy3 hy4
          linarith [show ((b1 - a3) + (b2 - a3) + (b3 - a3) + (b4 - a3)) ^ 2 -
            ((b1 - a3) ^ 2 + (b2 - a3) ^ 2 + (b3 - a3) ^ 2 + (b4 - a3) ^ 2) =
            2 * ((b1 - a3) * (b2 - a3) + (b1 - a3) * (b3 - a3) + (b1 - a3) * (b4 - a3) +
                 (b2 - a3) * (b3 - a3) + (b2 - a3) * (b4 - a3) + (b3 - a3) * (b4 - a3)) by ring]
        have hsum_sq_le : ((b1 - a3) + (b2 - a3) + (b3 - a3) + (b4 - a3)) ^ 2 ≤ (a4 - a3) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hysum 2
        have hx_sq_ge : (a4 - a3) ^ 2 ≤
            (a1 - a3) ^ 2 + (a2 - a3) ^ 2 + (a3 - a3) ^ 2 + (a4 - a3) ^ 2 := by
          have s1 : 0 ≤ (a1 - a3) ^ 2 := sq_nonneg _
          have s2 : 0 ≤ (a2 - a3) ^ 2 := sq_nonneg _
          have s3 : 0 ≤ (a3 - a3) ^ 2 := sq_nonneg _
          linarith
        have hshift2 : (a1 - a3) ^ 2 + (a2 - a3) ^ 2 + (a3 - a3) ^ 2 + (a4 - a3) ^ 2 =
            (b1 - a3) ^ 2 + (b2 - a3) ^ 2 + (b3 - a3) ^ 2 + (b4 - a3) ^ 2 := by
          linear_combination hp2 - 2 * a3 * hp1
        linarith
  have ha3_lt_b3 : a3 < b3 := by
    rcases hb3 with ⟨_, hb3_a2⟩ | ⟨h3, _⟩
    · -- Mirror image: `b1, b2, b3 < a2`. If `b4 > a3`, then `a2, a3 ∈ (b3, b4)` contradicting `hmem_q a3`!
      rcases hb4 with ⟨_, hb4_a2⟩ | ⟨hb4_a3, _⟩
      · -- All 4 `b_j ∈ (a1, a2)`: exact mirror of above using `a2 - b_j > 0`!
        have hy1 : 0 < a2 - b1 := by linarith
        have hy2 : 0 < a2 - b2 := by linarith
        have hy3 : 0 < a2 - b3 := by linarith
        have hy4 : 0 < a2 - b4 := by linarith
        have hysum : (a2 - b1) + (a2 - b2) + (a2 - b3) + (a2 - b4) ≤ a2 - a1 := by linarith
        have hy_sq_lt : (a2 - b1) ^ 2 + (a2 - b2) ^ 2 + (a2 - b3) ^ 2 + (a2 - b4) ^ 2 <
            ((a2 - b1) + (a2 - b2) + (a2 - b3) + (a2 - b4)) ^ 2 := by
          have p12 := mul_pos hy1 hy2; have p13 := mul_pos hy1 hy3; have p14 := mul_pos hy1 hy4
          have p23 := mul_pos hy2 hy3; have p24 := mul_pos hy2 hy4; have p34 := mul_pos hy3 hy4
          linarith [show ((a2 - b1) + (a2 - b2) + (a2 - b3) + (a2 - b4)) ^ 2 -
            ((a2 - b1) ^ 2 + (a2 - b2) ^ 2 + (a2 - b3) ^ 2 + (a2 - b4) ^ 2) =
            2 * ((a2 - b1) * (a2 - b2) + (a2 - b1) * (a2 - b3) + (a2 - b1) * (a2 - b4) +
                 (a2 - b2) * (a2 - b3) + (a2 - b2) * (a2 - b4) + (a2 - b3) * (a2 - b4)) by ring]
        have hsum_sq_le : ((a2 - b1) + (a2 - b2) + (a2 - b3) + (a2 - b4)) ^ 2 ≤ (a2 - a1) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hysum 2
        have hx_sq_ge : (a2 - a1) ^ 2 ≤
            (a2 - a1) ^ 2 + (a2 - a2) ^ 2 + (a2 - a3) ^ 2 + (a2 - a4) ^ 2 := by
          have s2 : 0 ≤ (a2 - a2) ^ 2 := sq_nonneg _
          have s3 : 0 ≤ (a2 - a3) ^ 2 := sq_nonneg _
          have s4 : 0 ≤ (a2 - a4) ^ 2 := sq_nonneg _
          linarith
        have hshift2 : (a2 - a1) ^ 2 + (a2 - a2) ^ 2 + (a2 - a3) ^ 2 + (a2 - a4) ^ 2 =
            (a2 - b1) ^ 2 + (a2 - b2) ^ 2 + (a2 - b3) ^ 2 + (a2 - b4) ^ 2 := by
          linear_combination hp2 - 2 * a2 * hp1
        linarith
      · rcases ha3 with h | ⟨_, h⟩ | h <;> linarith
    · exact h3
  exact ⟨ha1_lt_b1, hb12, hb2_lt_a2, ha23, ha3_lt_b3, hb34, hb4_lt_a4⟩

/-! ### Part 2: Pure Rolle-Theorem `3`-Convexity (`k = 3`) & `4`-Concavity (`k = 4`) -/

/-- Helper: Rolle's theorem on `[x, y]` for a function with derivative `g` on `Icc A B`. -/
private lemma rolle_on_sub {A B x y : ℝ} {f g : ℝ → ℝ}
    (hAx : A ≤ x) (hxy : x < y) (hyB : y ≤ B)
    (hfg : ∀ t ∈ Set.Icc A B, HasDerivAt f (g t) t)
    (hfx : f x = 0) (hfy : f y = 0) :
    ∃ c ∈ Set.Ioo x y, g c = 0 := by
  have hcont : ContinuousOn f (Set.Icc x y) := fun t ht =>
    (hfg t ⟨le_trans hAx ht.1, le_trans ht.2 hyB⟩).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt f (g t) t := fun t ht =>
    hfg t ⟨le_trans hAx (le_of_lt ht.1), le_trans (le_of_lt ht.2) hyB⟩
  exact exists_hasDerivAt_eq_zero hxy hcont (hfx.trans hfy.symm) hdiff

/-- Cauchy–Rolle 3-root lemma: if `h` vanishes at `b1 ≤ b2 < b3` (with `h'(b1) = 0` when `b1 = b2`)
    and ALSO vanishes at `x ∈ [A, B]` with `x < b1 ∨ (b2 < x ∧ x < b3)`, then `∃ ξ ∈ (A, B), h'''(ξ) = 0`. -/
private lemma exists_deriv3_zero {A B b1 b2 b3 x : ℝ} {h h1 h2 h3 : ℝ → ℝ}
    (hAb1 : A ≤ b1) (hb12 : b1 ≤ b2) (hb23 : b2 < b3) (hb3B : b3 ≤ B)
    (hxA : A ≤ x) (hxB : x ≤ B)
    (hx_loc : x < b1 ∨ (b2 < x ∧ x < b3))
    (hd1 : ∀ t ∈ Set.Icc A B, HasDerivAt h (h1 t) t)
    (hd2 : ∀ t ∈ Set.Icc A B, HasDerivAt h1 (h2 t) t)
    (hd3 : ∀ t ∈ Set.Icc A B, HasDerivAt h2 (h3 t) t)
    (hb1_0 : h b1 = 0) (hb2_0 : h b2 = 0) (hb3_0 : h b3 = 0)
    (hmult12 : b1 = b2 → h1 b1 = 0) (hx_0 : h x = 0) :
    ∃ ξ ∈ Set.Icc A B, h3 ξ = 0 := by
  -- Step 1: produce 3 strictly ordered roots `r1 < r2 < r3` of `h1` in `[A, B]`!
  have hr12 : ∃ r ∈ Set.Icc b1 b2, (b1 < b2 → b1 < r ∧ r < b2) ∧ h1 r = 0 := by
    rcases eq_or_lt_of_le hb12 with rfl | hlt
    · exact ⟨b1, ⟨le_rfl, le_rfl⟩, fun h => absurd h (lt_irrefl _), hmult12 rfl⟩
    · rcases rolle_on_sub hAb1 hlt (le_trans (le_of_lt hb23) hb3B) hd1 hb1_0 hb2_0 with ⟨r, hr, hr0⟩
      exact ⟨r, ⟨le_of_lt hr.1, le_of_lt hr.2⟩, fun _ => hr, hr0⟩
  rcases hr12 with ⟨r_mid, hr_mid_I, hr_mid_strict, hr_mid_0⟩
  have h3roots : ∃ r1 r2 r3, A ≤ r1 ∧ r1 < r2 ∧ r2 < r3 ∧ r3 ≤ B ∧ h1 r1 = 0 ∧ h1 r2 = 0 ∧ h1 r3 = 0 := by
    rcases hx_loc with hxl | ⟨hxb2, hxb3⟩
    · rcases rolle_on_sub hxA hxl (le_trans (le_trans hb12 (le_of_lt hb23)) hb3B) hd1 hx_0 hb1_0 with ⟨r1, hr1, hr10⟩
      rcases rolle_on_sub (le_trans hAb1 hb12) hb23 hb3B hd1 hb2_0 hb3_0 with ⟨r3, hr3, hr30⟩
      exact ⟨r1, r_mid, r3, le_trans hxA (le_of_lt hr1.1), lt_of_lt_of_le hr1.2 hr_mid_I.1,
        lt_of_le_of_lt hr_mid_I.2 hr3.1, le_trans (le_of_lt hr3.2) hb3B, hr10, hr_mid_0, hr30⟩
    · rcases rolle_on_sub (le_trans hAb1 hb12) hxb2 hxB hd1 hb2_0 hx_0 with ⟨r2, hr2, hr20⟩
      rcases rolle_on_sub hxA hxb3 hb3B hd1 hx_0 hb3_0 with ⟨r3, hr3, hr30⟩
      exact ⟨r_mid, r2, r3, le_trans hAb1 hr_mid_I.1, lt_of_le_of_lt hr_mid_I.2 hr2.1,
        lt_trans hr2.2 hr3.1, le_trans (le_of_lt hr3.2) hb3B, hr_mid_0, hr20, hr30⟩
  rcases h3roots with ⟨r1, r2, r3, hr1A, hr12, hr23, hr3B, hz1, hz2, hz3⟩
  rcases rolle_on_sub hr1A hr12 (le_trans (le_of_lt hr23) hr3B) hd2 hz1 hz2 with ⟨s1, hs1, hs10⟩
  rcases rolle_on_sub (le_trans hr1A (le_of_lt hr12)) hr23 hr3B hd2 hz2 hz3 with ⟨s2, hs2, hs20⟩
  rcases rolle_on_sub (le_trans hr1A (le_of_lt hs1.1)) (lt_trans hs1.2 hs2.1)
      (le_trans (le_of_lt hs2.2) hr3B) hd3 hs10 hs20 with ⟨ξ, hξ, hξ0⟩
  exact ⟨ξ, ⟨le_trans (le_trans hr1A (le_of_lt hs1.1)) (le_of_lt hξ.1),
             le_trans (le_of_lt hξ.2) (le_trans (le_of_lt hs2.2) hr3B)⟩, hξ0⟩

/-- **3-Convexity Sum Inequality**: For any `C³` function `φ` with `φ''' ≥ 0` on `[A, B]` and
    cubic interlacing `A ≤ a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃ ≤ B` with equal `p₁, p₂`,
      `φ(a₁) + φ(a₂) + φ(a₃) ≤ φ(b₁) + φ(b₂) + φ(b₃)`. -/
theorem three_convex_sum_le {A B a1 a2 a3 b1 b2 b3 : ℝ} {φ φ1 φ2 φ3 : ℝ → ℝ}
    (hAa1 : A ≤ a1) (ha1b1 : a1 < b1) (hb12 : b1 ≤ b2) (hb2a2 : b2 < a2)
    (ha23 : a2 ≤ a3) (ha3b3 : a3 < b3) (hb3B : b3 ≤ B)
    (hp1 : a1 + a2 + a3 = b1 + b2 + b3)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2)
    (hd1 : ∀ t ∈ Set.Icc A B, HasDerivAt φ (φ1 t) t)
    (hd2 : ∀ t ∈ Set.Icc A B, HasDerivAt φ1 (φ2 t) t)
    (hd3 : ∀ t ∈ Set.Icc A B, HasDerivAt φ2 (φ3 t) t)
    (hφ3_nn : ∀ t ∈ Set.Icc A B, 0 ≤ φ3 t) :
    φ a1 + φ a2 + φ a3 ≤ φ b1 + φ b2 + φ b3 := by
  -- Construct quadratic interpolant `q(t) = c0 + c1 t + c2 t²` matching `φ` at `(b1, b2, b3)`
  -- (with `q'(b1) = φ1(b1)` when `b1 = b2`).
  have hb23 : b2 < b3 := lt_trans hb2a2 (lt_of_le_of_lt ha23 ha3b3)
  have hinterp : ∃ c0 c1 c2 : ℝ,
      let q := fun t => c0 + c1 * t + c2 * t ^ 2
      let q1 := fun t => c1 + 2 * c2 * t
      q b1 = φ b1 ∧ q b2 = φ b2 ∧ q b3 = φ b3 ∧ (b1 = b2 → q1 b1 = φ1 b1) := by
    rcases eq_or_lt_of_le hb12 with rfl | h12
    · have hd : b3 - b1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb23)
      let c2 := (φ b3 - φ b1 - φ1 b1 * (b3 - b1)) / (b3 - b1) ^ 2
      let c1 := φ1 b1 - 2 * c2 * b1
      let c0 := φ b1 - c1 * b1 - c2 * b1 ^ 2
      refine ⟨c0, c1, c2, ?_, ?_, ?_, ?_⟩
      · dsimp only [c0, c1, c2]; ring
      · dsimp only [c0, c1, c2]; ring
      · dsimp only [c0, c1, c2]; field_simp [hd]; ring
      · intro _; dsimp only [c1]; ring
    · have d12 : b1 - b2 ≠ 0 := sub_ne_zero.mpr (ne_of_lt h12)
      have d13 : b1 - b3 ≠ 0 := sub_ne_zero.mpr (ne_of_lt (lt_trans h12 hb23))
      have d23 : b2 - b3 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hb23)
      have d21 : b2 - b1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h12)
      have d31 : b3 - b1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans h12 hb23))
      have d32 : b3 - b2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb23)
      -- Lagrange quadratic coefficients
      let L1 := φ b1 / ((b1 - b2) * (b1 - b3))
      let L2 := φ b2 / ((b2 - b1) * (b2 - b3))
      let L3 := φ b3 / ((b3 - b1) * (b3 - b2))
      let c2 := L1 + L2 + L3
      let c1 := -(L1 * (b2 + b3) + L2 * (b1 + b3) + L3 * (b1 + b2))
      let c0 := L1 * b2 * b3 + L2 * b1 * b3 + L3 * b1 * b2
      refine ⟨c0, c1, c2, ?_, ?_, ?_, fun h => absurd h (ne_of_lt h12)⟩
      · dsimp only [c0, c1, c2, L1, L2, L3]; field_simp [d12, d13, d23, d21, d31, d32]; ring
      · dsimp only [c0, c1, c2, L1, L2, L3]; field_simp [d12, d13, d23, d21, d31, d32]; ring
      · dsimp only [c0, c1, c2, L1, L2, L3]; field_simp [d12, d13, d23, d21, d31, d32]; ring
  rcases hinterp with ⟨c0, c1, c2, hq1, hq2, hq3, hq_m⟩
  dsimp only at hq1 hq2 hq3 hq_m
  let q : ℝ → ℝ := fun t => c0 + c1 * t + c2 * t ^ 2
  let q1 : ℝ → ℝ := fun t => c1 + 2 * c2 * t
  let q2 : ℝ → ℝ := fun _ => 2 * c2
  let ψ : ℝ → ℝ := fun t => φ t - q t
  let ψ1 : ℝ → ℝ := fun t => φ1 t - q1 t
  let ψ2 : ℝ → ℝ := fun t => φ2 t - q2 t
  have hψ_le : ∀ x ∈ Set.Icc A B, (x < b1 ∨ (b2 < x ∧ x < b3)) → ψ x ≤ 0 := by
    intro x hx hloc
    by_contra hpos; push Not at hpos
    let Q : ℝ → ℝ := fun t => (t - b1) * (t - b2) * (t - b3)
    let Q1 : ℝ → ℝ := fun t => (t - b2) * (t - b3) + (t - b1) * (t - b3) + (t - b1) * (t - b2)
    let Q2 : ℝ → ℝ := fun t => 2 * (t - b1) + 2 * (t - b2) + 2 * (t - b3)
    have hQx_neg : Q x < 0 := by
      dsimp only [Q]
      rcases hloc with h | ⟨h1, h2⟩
      · have p12 : 0 < (x - b1) * (x - b2) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (lt_of_lt_of_le h hb12))
        exact mul_neg_of_pos_of_neg p12 (sub_neg.mpr (lt_trans (lt_of_lt_of_le h hb12) hb23))
      · have p12 : 0 < (x - b1) * (x - b2) :=
          mul_pos (sub_pos.mpr (lt_of_le_of_lt hb12 h1)) (sub_pos.mpr h1)
        exact mul_neg_of_pos_of_neg p12 (sub_neg.mpr h2)
    let K : ℝ := ψ x / Q x
    have hK_neg : K < 0 := div_neg_of_pos_of_neg hpos hQx_neg
    let h : ℝ → ℝ := fun t => ψ t - K * Q t
    let h1 : ℝ → ℝ := fun t => ψ1 t - K * Q1 t
    let h2 : ℝ → ℝ := fun t => ψ2 t - K * Q2 t
    let h3 : ℝ → ℝ := fun t => φ3 t - 6 * K
    have hd_q : ∀ t, HasDerivAt q (q1 t) t := fun t => by
      have h1 := ((hasDerivAt_const t c0).add ((hasDerivAt_id t).const_mul c1)).add
        ((hasDerivAt_pow 2 t).const_mul c2)
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [q]) |>.congr_deriv ?_
      simp [q1]; ring
    have hd_q1 : ∀ t, HasDerivAt q1 (q2 t) t := fun t => by
      have h1 := (hasDerivAt_const t c1).add ((hasDerivAt_id t).const_mul (2 * c2))
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [q1]) |>.congr_deriv ?_
      simp [q2]
    have hd_q2 : ∀ t, HasDerivAt q2 0 t := fun t => hasDerivAt_const t (2 * c2)
    have hd_Q : ∀ t, HasDerivAt Q (Q1 t) t := fun t => by
      have h1 := (((hasDerivAt_id t).sub_const b1).mul ((hasDerivAt_id t).sub_const b2)).mul
        ((hasDerivAt_id t).sub_const b3)
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q]) |>.congr_deriv ?_
      simp [Q1]; ring
    have hd_Q1 : ∀ t, HasDerivAt Q1 (Q2 t) t := fun t => by
      have h1 := (((hasDerivAt_id t).sub_const b2).mul ((hasDerivAt_id t).sub_const b3)).add
        (((hasDerivAt_id t).sub_const b1).mul ((hasDerivAt_id t).sub_const b3)) |>.add
        (((hasDerivAt_id t).sub_const b1).mul ((hasDerivAt_id t).sub_const b2))
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q1]) |>.congr_deriv ?_
      simp [Q2]; ring
    have hd_Q2 : ∀ t, HasDerivAt Q2 6 t := fun t => by
      have h1 := (((hasDerivAt_id t).sub_const b1).const_mul 2).add
        (((hasDerivAt_id t).sub_const b2).const_mul 2) |>.add
        (((hasDerivAt_id t).sub_const b3).const_mul 2)
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q2]) |>.congr_deriv ?_
      norm_num
    have hh1 : ∀ t ∈ Set.Icc A B, HasDerivAt h (h1 t) t := fun t ht =>
      ((hd1 t ht).sub (hd_q t)).sub ((hd_Q t).const_mul K)
    have hh2 : ∀ t ∈ Set.Icc A B, HasDerivAt h1 (h2 t) t := fun t ht =>
      ((hd2 t ht).sub (hd_q1 t)).sub ((hd_Q1 t).const_mul K)
    have hh3 : ∀ t ∈ Set.Icc A B, HasDerivAt h2 (h3 t) t := fun t ht => by
      have := ((hd3 t ht).sub (hd_q2 t)).sub ((hd_Q2 t).const_mul K)
      convert this using 1; dsimp only [h3]; ring
    have hxi := exists_deriv3_zero (le_trans hAa1 (le_of_lt ha1b1)) hb12 hb23 hb3B hx.1 hx.2 hloc
      hh1 hh2 hh3
      (by dsimp only [h, ψ, Q, q]; rw [hq1]; ring)
      (by dsimp only [h, ψ, Q, q]; rw [hq2]; ring)
      (by dsimp only [h, ψ, Q, q]; rw [hq3]; ring)
      (fun heq => by dsimp only [h1, ψ1, Q1, q1]; rw [hq_m heq, heq]; ring)
      (by dsimp only [h, K]; field_simp [ne_of_lt hQx_neg]; ring)
    rcases hxi with ⟨ξ, hξ, hξ0⟩
    have hnn := hφ3_nn ξ hξ
    dsimp only [h3] at hξ0
    linarith
  have h1 := hψ_le a1 ⟨hAa1, le_trans (le_of_lt ha1b1) (le_trans hb12 (le_trans (le_of_lt hb23) hb3B))⟩ (Or.inl ha1b1)
  have h2 := hψ_le a2 ⟨le_trans hAa1 (le_of_lt (lt_trans ha1b1 (lt_of_le_of_lt hb12 hb2a2))),
    le_trans ha23 (le_trans (le_of_lt ha3b3) hb3B)⟩ (Or.inr ⟨hb2a2, lt_of_le_of_lt ha23 ha3b3⟩)
  have h3 := hψ_le a3 ⟨le_trans hAa1 (le_of_lt (lt_trans ha1b1 (lt_of_le_of_lt hb12 (lt_of_lt_of_le hb2a2 ha23)))),
    le_trans (le_of_lt ha3b3) hb3B⟩ (Or.inr ⟨lt_of_lt_of_le hb2a2 ha23, ha3b3⟩)
  have hq_eq : q a1 + q a2 + q a3 = q b1 + q b2 + q b3 := by
    dsimp only [q]; linear_combination c1 * hp1 + c2 * hp2
  dsimp only [ψ] at h1 h2 h3
  linarith

/-- Cauchy–Rolle 4-root lemma: if `h` vanishes at `b1 ≤ b2 < b3 ≤ b4` (with `h'(b1) = 0` when
    `b1 = b2` and `h'(b3) = 0` when `b3 = b4`) and ALSO vanishes at `x ∈ [A, B]` with
    `x < b1 ∨ (b2 < x ∧ x < b3) ∨ b4 < x`, then `∃ ξ ∈ [A, B], h⁽⁴⁾(ξ) = 0`. -/
private lemma exists_deriv4_zero {A B b1 b2 b3 b4 x : ℝ} {h h1 h2 h3 h4 : ℝ → ℝ}
    (hAb1 : A ≤ b1) (hb12 : b1 ≤ b2) (hb23 : b2 < b3) (hb34 : b3 ≤ b4) (hb4B : b4 ≤ B)
    (hxA : A ≤ x) (hxB : x ≤ B)
    (hx_loc : x < b1 ∨ (b2 < x ∧ x < b3) ∨ b4 < x)
    (hd1 : ∀ t ∈ Set.Icc A B, HasDerivAt h (h1 t) t)
    (hd2 : ∀ t ∈ Set.Icc A B, HasDerivAt h1 (h2 t) t)
    (hd3 : ∀ t ∈ Set.Icc A B, HasDerivAt h2 (h3 t) t)
    (hd4 : ∀ t ∈ Set.Icc A B, HasDerivAt h3 (h4 t) t)
    (hb1_0 : h b1 = 0) (hb2_0 : h b2 = 0) (hb3_0 : h b3 = 0) (hb4_0 : h b4 = 0)
    (hm12 : b1 = b2 → h1 b1 = 0) (hm34 : b3 = b4 → h1 b3 = 0) (hx_0 : h x = 0) :
    ∃ ξ ∈ Set.Icc A B, h4 ξ = 0 := by
  have hr12 : ∃ r ∈ Set.Icc b1 b2, h1 r = 0 := by
    rcases eq_or_lt_of_le hb12 with rfl | hlt
    · exact ⟨b1, ⟨le_rfl, le_rfl⟩, hm12 rfl⟩
    · rcases rolle_on_sub hAb1 hlt (le_trans (le_of_lt hb23) (le_trans hb34 hb4B)) hd1 hb1_0 hb2_0 with ⟨r, hr, hr0⟩
      exact ⟨r, ⟨le_of_lt hr.1, le_of_lt hr.2⟩, hr0⟩
  have hr34 : ∃ r ∈ Set.Icc b3 b4, h1 r = 0 := by
    rcases eq_or_lt_of_le hb34 with rfl | hlt
    · exact ⟨b3, ⟨le_rfl, le_rfl⟩, hm34 rfl⟩
    · rcases rolle_on_sub (le_trans hAb1 (le_trans hb12 (le_of_lt hb23))) hlt hb4B hd1 hb3_0 hb4_0 with ⟨r, hr, hr0⟩
      exact ⟨r, ⟨le_of_lt hr.1, le_of_lt hr.2⟩, hr0⟩
  rcases hr12 with ⟨ra, hra_I, hra_0⟩
  rcases hr34 with ⟨rc, hrc_I, hrc_0⟩
  -- Produce 4 strictly ordered roots `r1 < r2 < r3 < r4` of `h1` in `[A, B]`!
  have h4roots : ∃ r1 r2 r3 r4, A ≤ r1 ∧ r1 < r2 ∧ r2 < r3 ∧ r3 < r4 ∧ r4 ≤ B ∧
      h1 r1 = 0 ∧ h1 r2 = 0 ∧ h1 r3 = 0 ∧ h1 r4 = 0 := by
    rcases hx_loc with hxl | ⟨hxb2, hxb3⟩ | hxr
    · rcases rolle_on_sub hxA hxl (le_trans hb12 (le_trans (le_of_lt hb23) (le_trans hb34 hb4B))) hd1 hx_0 hb1_0 with ⟨r1, hr1, hr10⟩
      rcases rolle_on_sub (le_trans hAb1 hb12) hb23 (le_trans hb34 hb4B) hd1 hb2_0 hb3_0 with ⟨r3, hr3, hr30⟩
      exact ⟨r1, ra, r3, rc, le_trans hxA (le_of_lt hr1.1), lt_of_lt_of_le hr1.2 hra_I.1,
        lt_of_le_of_lt hra_I.2 hr3.1, lt_of_lt_of_le hr3.2 hrc_I.1, le_trans hrc_I.2 hb4B,
        hr10, hra_0, hr30, hrc_0⟩
    · rcases rolle_on_sub (le_trans hAb1 hb12) hxb2 hxB hd1 hb2_0 hx_0 with ⟨r2, hr2, hr20⟩
      rcases rolle_on_sub hxA hxb3 (le_trans hb34 hb4B) hd1 hx_0 hb3_0 with ⟨r3, hr3, hr30⟩
      exact ⟨ra, r2, r3, rc, le_trans hAb1 hra_I.1, lt_of_le_of_lt hra_I.2 hr2.1,
        lt_trans hr2.2 hr3.1, lt_of_lt_of_le hr3.2 hrc_I.1, le_trans hrc_I.2 hb4B,
        hra_0, hr20, hr30, hrc_0⟩
    · rcases rolle_on_sub (le_trans hAb1 hb12) hb23 (le_trans hb34 hb4B) hd1 hb2_0 hb3_0 with ⟨r2, hr2, hr20⟩
      rcases rolle_on_sub (le_trans hAb1 (le_trans hb12 (le_trans (le_of_lt hb23) hb34))) hxr hxB hd1 hb4_0 hx_0 with ⟨r4, hr4, hr40⟩
      exact ⟨ra, r2, rc, r4, le_trans hAb1 hra_I.1, lt_of_le_of_lt hra_I.2 hr2.1,
        lt_of_lt_of_le hr2.2 hrc_I.1, lt_of_le_of_lt hrc_I.2 hr4.1, le_trans (le_of_lt hr4.2) hxB,
        hra_0, hr20, hrc_0, hr40⟩
  rcases h4roots with ⟨r1, r2, r3, r4, hr1A, hr12, hr23, hr34, hr4B, hz1, hz2, hz3, hz4⟩
  -- 3 Rolle steps: `h1 -> h2 -> h3 -> h4`
  rcases rolle_on_sub hr1A hr12 (le_trans (le_of_lt (lt_trans hr23 hr34)) hr4B) hd2 hz1 hz2 with ⟨s1, hs1, hs10⟩
  rcases rolle_on_sub (le_trans hr1A (le_of_lt hr12)) hr23 (le_trans (le_of_lt hr34) hr4B) hd2 hz2 hz3 with ⟨s2, hs2, hs20⟩
  rcases rolle_on_sub (le_trans hr1A (le_of_lt (lt_trans hr12 hr23))) hr34 hr4B hd2 hz3 hz4 with ⟨s3, hs3, hs30⟩
  have hs1A : A ≤ s1 := le_trans hr1A (le_of_lt hs1.1)
  have hs12 : s1 < s2 := lt_trans hs1.2 hs2.1
  have hs23 : s2 < s3 := lt_trans hs2.2 hs3.1
  have hs3B : s3 ≤ B := le_trans (le_of_lt hs3.2) hr4B
  rcases rolle_on_sub hs1A hs12 (le_trans (le_of_lt hs23) hs3B) hd3 hs10 hs20 with ⟨t1, ht1, ht10⟩
  rcases rolle_on_sub (le_trans hs1A (le_of_lt hs12)) hs23 hs3B hd3 hs20 hs30 with ⟨t2, ht2, ht20⟩
  rcases rolle_on_sub (le_trans hs1A (le_of_lt ht1.1)) (lt_trans ht1.2 ht2.1)
      (le_trans (le_of_lt ht2.2) hs3B) hd4 ht10 ht20 with ⟨ξ, hξ, hξ0⟩
  exact ⟨ξ, ⟨le_trans (le_trans hs1A (le_of_lt ht1.1)) (le_of_lt hξ.1),
             le_trans (le_of_lt hξ.2) (le_trans (le_of_lt ht2.2) hs3B)⟩, hξ0⟩

/-- Helper: existence of the unique cubic Lagrange/Hermite interpolant at `(b1 ≤ b2 < b3 ≤ b4)`. -/
private lemma exists_cubic_hermite {b1 b2 b3 b4 : ℝ} (φ φ1 : ℝ → ℝ)
    (hb12 : b1 ≤ b2) (hb23 : b2 < b3) (hb34 : b3 ≤ b4) :
    ∃ c0 c1 c2 c3 : ℝ,
      let q := fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3
      let q1 := fun t => c1 + 2 * c2 * t + 3 * c3 * t ^ 2
      q b1 = φ b1 ∧ q b2 = φ b2 ∧ q b3 = φ b3 ∧ q b4 = φ b4 ∧
      (b1 = b2 → q1 b1 = φ1 b1) ∧ (b3 = b4 → q1 b3 = φ1 b3) := by
  -- Construct using Newton/Hermite divided differences cleanly across the 4 multiplicity patterns!
  -- Every cubic `q(t) = a0 + a1 (t - b1) + a2 (t - b1)(t - b2) + a3 (t - b1)(t - b2)(t - b3)`
  -- expands to `c0 + c1 t + c2 t² + c3 t³`!
  have h_from_newton : ∀ a0 a1 a2 a3 : ℝ,
      let p := fun t => a0 + a1 * (t - b1) + a2 * (t - b1) * (t - b2) + a3 * (t - b1) * (t - b2) * (t - b3)
      let p1 := fun t => a1 + a2 * ((t - b2) + (t - b1)) +
        a3 * ((t - b2) * (t - b3) + (t - b1) * (t - b3) + (t - b1) * (t - b2))
      (p b1 = φ b1 ∧ p b2 = φ b2 ∧ p b3 = φ b3 ∧ p b4 = φ b4 ∧
        (b1 = b2 → p1 b1 = φ1 b1) ∧ (b3 = b4 → p1 b3 = φ1 b3)) →
      ∃ c0 c1 c2 c3 : ℝ,
        let q := fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3
        let q1 := fun t => c1 + 2 * c2 * t + 3 * c3 * t ^ 2
        q b1 = φ b1 ∧ q b2 = φ b2 ∧ q b3 = φ b3 ∧ q b4 = φ b4 ∧
        (b1 = b2 → q1 b1 = φ1 b1) ∧ (b3 = b4 → q1 b3 = φ1 b3) := by
    intro a0 a1 a2 a3 p p1 hp
    refine ⟨a0 - a1 * b1 + a2 * b1 * b2 - a3 * b1 * b2 * b3,
            a1 - a2 * (b1 + b2) + a3 * (b1 * b2 + b1 * b3 + b2 * b3),
            a2 - a3 * (b1 + b2 + b3), a3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hp.1]; dsimp only [p]; ring
    · rw [← hp.2.1]; dsimp only [p]; ring
    · rw [← hp.2.2.1]; dsimp only [p]; ring
    · rw [← hp.2.2.2.1]; dsimp only [p]; ring
    · intro h; rw [← hp.2.2.2.2.1 h]; dsimp only [p1]; ring
    · intro h; rw [← hp.2.2.2.2.2 h]; dsimp only [p1]; ring
  let a0 : ℝ := φ b1
  let a1 : ℝ := if b1 = b2 then φ1 b1 else (φ b2 - φ b1) / (b2 - b1)
  have hb31 : b3 - b1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hb12 hb23))
  have hb32 : b3 - b2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb23)
  let a2 : ℝ := (φ b3 - a0 - a1 * (b3 - b1)) / ((b3 - b1) * (b3 - b2))
  let a3 : ℝ := if b3 = b4 then
      (φ1 b3 - a1 - a2 * ((b3 - b2) + (b3 - b1))) / ((b3 - b1) * (b3 - b2))
    else
      (φ b4 - a0 - a1 * (b4 - b1) - a2 * (b4 - b1) * (b4 - b2)) / ((b4 - b1) * (b4 - b2) * (b4 - b3))
  apply h_from_newton a0 a1 a2 a3
  refine ⟨by dsimp only [a0]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hb12 with rfl | h12
    · dsimp only [a0]; ring
    · have d21 : b2 - b1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h12)
      dsimp only [a0, a1]; simp only [ne_of_lt h12, ↓reduceIte]; field_simp [d21]; ring
  · dsimp only [a2]; field_simp [hb31, hb32]; ring
  · rcases eq_or_lt_of_le hb34 with rfl | h34
    · dsimp only [a2]; field_simp [hb31, hb32]; ring
    · have d41 : b4 - b1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans (lt_of_le_of_lt hb12 hb23) h34))
      have d42 : b4 - b2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans hb23 h34))
      have d43 : b4 - b3 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h34)
      dsimp only [a3]; simp only [ne_of_lt h34, ↓reduceIte]; field_simp [d41, d42, d43]; ring
  · intro heq; subst heq; dsimp only [a1]; simp only [↓reduceIte]; ring
  · intro heq; subst heq; dsimp only [a3]; simp only [↓reduceIte]; field_simp [hb31, hb32]; ring

/-- **4-CONCAVITY SUM INEQUALITY (`k = 4`)**:
    For ANY `C⁴` function `φ` with `φ⁽⁴⁾ ≤ 0` on `[A, B]` and quartic interlacing
    `A ≤ a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃ ≤ b₄ < a₄ ≤ B` with equal `p₁, p₂, p₃`:
      `φ(a₁) + φ(a₂) + φ(a₃) + φ(a₄) ≤ φ(b₁) + φ(b₂) + φ(b₃) + φ(b₄)`! -/
theorem four_concave_sum_le {A B a1 a2 a3 a4 b1 b2 b3 b4 : ℝ} {φ φ1 φ2 φ3 φ4 : ℝ → ℝ}
    (hAa1 : A ≤ a1) (ha1b1 : a1 < b1) (hb12 : b1 ≤ b2) (hb2a2 : b2 < a2)
    (ha23 : a2 ≤ a3) (ha3b3 : a3 < b3) (hb34 : b3 ≤ b4) (hb4a4 : b4 < a4) (ha4B : a4 ≤ B)
    (hp1 : a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)
    (hp3 : a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 = b1 ^ 3 + b2 ^ 3 + b3 ^ 3 + b4 ^ 3)
    (hd1 : ∀ t ∈ Set.Icc A B, HasDerivAt φ (φ1 t) t)
    (hd2 : ∀ t ∈ Set.Icc A B, HasDerivAt φ1 (φ2 t) t)
    (hd3 : ∀ t ∈ Set.Icc A B, HasDerivAt φ2 (φ3 t) t)
    (hd4 : ∀ t ∈ Set.Icc A B, HasDerivAt φ3 (φ4 t) t)
    (hφ4_np : ∀ t ∈ Set.Icc A B, φ4 t ≤ 0) :
    φ a1 + φ a2 + φ a3 + φ a4 ≤ φ b1 + φ b2 + φ b3 + φ b4 := by
  have hb23 : b2 < b3 := lt_trans hb2a2 (lt_of_le_of_lt ha23 ha3b3)
  rcases exists_cubic_hermite φ φ1 hb12 hb23 hb34 with ⟨c0, c1, c2, c3, hq1, hq2, hq3, hq4, hqm12, hqm34⟩
  dsimp only at hq1 hq2 hq3 hq4 hqm12 hqm34
  let q : ℝ → ℝ := fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3
  let q1 : ℝ → ℝ := fun t => c1 + 2 * c2 * t + 3 * c3 * t ^ 2
  let q2 : ℝ → ℝ := fun t => 2 * c2 + 6 * c3 * t
  let q3 : ℝ → ℝ := fun _ => 6 * c3
  let ψ : ℝ → ℝ := fun t => φ t - q t
  let ψ1 : ℝ → ℝ := fun t => φ1 t - q1 t
  let ψ2 : ℝ → ℝ := fun t => φ2 t - q2 t
  let ψ3 : ℝ → ℝ := fun t => φ3 t - q3 t
  have hψ_le : ∀ x ∈ Set.Icc A B, (x < b1 ∨ (b2 < x ∧ x < b3) ∨ b4 < x) → ψ x ≤ 0 := by
    intro x hx hloc
    by_contra hpos; push Not at hpos
    let Q : ℝ → ℝ := fun t => (t - b1) * (t - b2) * (t - b3) * (t - b4)
    let Q1 : ℝ → ℝ := fun t =>
      (t - b2) * (t - b3) * (t - b4) + (t - b1) * (t - b3) * (t - b4) +
      (t - b1) * (t - b2) * (t - b4) + (t - b1) * (t - b2) * (t - b3)
    let Q2 : ℝ → ℝ := fun t =>
      2 * ((t - b1) * (t - b2) + (t - b1) * (t - b3) + (t - b1) * (t - b4) +
           (t - b2) * (t - b3) + (t - b2) * (t - b4) + (t - b3) * (t - b4))
    let Q3 : ℝ → ℝ := fun t => 6 * ((t - b1) + (t - b2) + (t - b3) + (t - b4))
    have hQx_pos : 0 < Q x := by
      dsimp only [Q]
      have hmul : (x - b1) * (x - b2) * (x - b3) * (x - b4) =
          ((x - b1) * (x - b2)) * ((x - b3) * (x - b4)) := by ring
      rw [hmul]
      rcases hloc with h | ⟨h1, h2⟩ | h
      · have p1 : 0 < (x - b1) * (x - b2) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (lt_of_lt_of_le h hb12))
        have p2 : 0 < (x - b3) * (x - b4) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr (lt_trans (lt_of_lt_of_le h hb12) hb23))
            (sub_neg.mpr (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le h hb12) hb23) hb34))
        exact mul_pos p1 p2
      · have p1 : 0 < (x - b1) * (x - b2) :=
          mul_pos (sub_pos.mpr (lt_of_le_of_lt hb12 h1)) (sub_pos.mpr h1)
        have p2 : 0 < (x - b3) * (x - b4) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr h2) (sub_neg.mpr (lt_of_lt_of_le h2 hb34))
        exact mul_pos p1 p2
      · have p1 : 0 < (x - b1) * (x - b2) :=
          mul_pos (sub_pos.mpr (lt_trans (lt_of_le_of_lt hb12 hb23) (lt_of_le_of_lt hb34 h)))
            (sub_pos.mpr (lt_trans hb23 (lt_of_le_of_lt hb34 h)))
        have p2 : 0 < (x - b3) * (x - b4) :=
          mul_pos (sub_pos.mpr (lt_of_le_of_lt hb34 h)) (sub_pos.mpr h)
        exact mul_pos p1 p2
    let K : ℝ := ψ x / Q x
    have hK_pos : 0 < K := div_pos hpos hQx_pos
    let h : ℝ → ℝ := fun t => ψ t - K * Q t
    let h1 : ℝ → ℝ := fun t => ψ1 t - K * Q1 t
    let h2 : ℝ → ℝ := fun t => ψ2 t - K * Q2 t
    let h3 : ℝ → ℝ := fun t => ψ3 t - K * Q3 t
    let h4 : ℝ → ℝ := fun t => φ4 t - 24 * K
    have hd_q : ∀ t, HasDerivAt q (q1 t) t := fun t => by
      have d := (((hasDerivAt_const t c0).add ((hasDerivAt_id t).const_mul c1)).add
        ((hasDerivAt_pow 2 t).const_mul c2)).add ((hasDerivAt_pow 3 t).const_mul c3)
      refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [q]) |>.congr_deriv ?_
      simp [q1]; ring
    have hd_q1 : ∀ t, HasDerivAt q1 (q2 t) t := fun t => by
      have d := ((hasDerivAt_const t c1).add ((hasDerivAt_id t).const_mul (2 * c2))).add
        ((hasDerivAt_pow 2 t).const_mul (3 * c3))
      refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [q1]) |>.congr_deriv ?_
      simp [q2]; ring
    have hd_q2 : ∀ t, HasDerivAt q2 (q3 t) t := fun t => by
      have d := (hasDerivAt_const t (2 * c2)).add ((hasDerivAt_id t).const_mul (6 * c3))
      refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [q2]) |>.congr_deriv ?_
      simp [q3]
    have hd_q3 : ∀ t, HasDerivAt q3 0 t := fun t => hasDerivAt_const t (6 * c3)
    have hd_Q : ∀ t, HasDerivAt Q (Q1 t) t := fun t => by
      have d := ((((hasDerivAt_id t).sub_const b1).mul ((hasDerivAt_id t).sub_const b2)).mul
        ((hasDerivAt_id t).sub_const b3)).mul ((hasDerivAt_id t).sub_const b4)
      refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q]) |>.congr_deriv ?_
      simp [Q1]; ring
    have hd_Q1 : ∀ t, HasDerivAt Q1 (Q2 t) t := fun t => by
      have t1 := (((hasDerivAt_id t).sub_const b2).mul ((hasDerivAt_id t).sub_const b3)).mul ((hasDerivAt_id t).sub_const b4)
      have t2 := (((hasDerivAt_id t).sub_const b1).mul ((hasDerivAt_id t).sub_const b3)).mul ((hasDerivAt_id t).sub_const b4)
      have t3 := (((hasDerivAt_id t).sub_const b1).mul ((hasDerivAt_id t).sub_const b2)).mul ((hasDerivAt_id t).sub_const b4)
      have t4 := (((hasDerivAt_id t).sub_const b1).mul ((hasDerivAt_id t).sub_const b2)).mul ((hasDerivAt_id t).sub_const b3)
      refine (((t1.add t2).add t3).add t4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q1]) |>.congr_deriv ?_
      simp [Q2]; ring
    have hd_Q2 : ∀ t, HasDerivAt Q2 (Q3 t) t := fun t => by
      have p12 := ((hasDerivAt_id t).sub_const b1).mul ((hasDerivAt_id t).sub_const b2)
      have p13 := ((hasDerivAt_id t).sub_const b1).mul ((hasDerivAt_id t).sub_const b3)
      have p14 := ((hasDerivAt_id t).sub_const b1).mul ((hasDerivAt_id t).sub_const b4)
      have p23 := ((hasDerivAt_id t).sub_const b2).mul ((hasDerivAt_id t).sub_const b3)
      have p24 := ((hasDerivAt_id t).sub_const b2).mul ((hasDerivAt_id t).sub_const b4)
      have p34 := ((hasDerivAt_id t).sub_const b3).mul ((hasDerivAt_id t).sub_const b4)
      refine ((((((p12.add p13).add p14).add p23).add p24).add p34).const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [Q2]) |>.congr_deriv ?_
      simp [Q3]; ring
    have hd_Q3 : ∀ t, HasDerivAt Q3 24 t := fun t => by
      have d := ((((hasDerivAt_id t).sub_const b1).add ((hasDerivAt_id t).sub_const b2)).add
        ((hasDerivAt_id t).sub_const b3)).add ((hasDerivAt_id t).sub_const b4) |>.const_mul 6
      refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Q3]) |>.congr_deriv ?_
      norm_num
    have hh1 : ∀ t ∈ Set.Icc A B, HasDerivAt h (h1 t) t := fun t ht =>
      ((hd1 t ht).sub (hd_q t)).sub ((hd_Q t).const_mul K)
    have hh2 : ∀ t ∈ Set.Icc A B, HasDerivAt h1 (h2 t) t := fun t ht =>
      ((hd2 t ht).sub (hd_q1 t)).sub ((hd_Q1 t).const_mul K)
    have hh3 : ∀ t ∈ Set.Icc A B, HasDerivAt h2 (h3 t) t := fun t ht =>
      ((hd3 t ht).sub (hd_q2 t)).sub ((hd_Q2 t).const_mul K)
    have hh4 : ∀ t ∈ Set.Icc A B, HasDerivAt h3 (h4 t) t := fun t ht => by
      have := ((hd4 t ht).sub (hd_q3 t)).sub ((hd_Q3 t).const_mul K)
      convert this using 1; dsimp only [h4]; ring
    have hxi := exists_deriv4_zero (le_trans hAa1 (le_of_lt ha1b1)) hb12 hb23 hb34
      (le_trans (le_of_lt hb4a4) ha4B) hx.1 hx.2 hloc hh1 hh2 hh3 hh4
      (by dsimp only [h, ψ, Q, q]; rw [hq1]; ring)
      (by dsimp only [h, ψ, Q, q]; rw [hq2]; ring)
      (by dsimp only [h, ψ, Q, q]; rw [hq3]; ring)
      (by dsimp only [h, ψ, Q, q]; rw [hq4]; ring)
      (fun heq => by dsimp only [h1, ψ1, Q1, q1]; rw [hqm12 heq, heq]; ring)
      (fun heq => by dsimp only [h1, ψ1, Q1, q1]; rw [hqm34 heq, heq]; ring)
      (by dsimp only [h, K]; field_simp [ne_of_gt hQx_pos]; ring)
    rcases hxi with ⟨ξ, hξ, hξ0⟩
    have hnp := hφ4_np ξ hξ
    dsimp only [h4] at hξ0
    linarith
  have h1 := hψ_le a1 ⟨hAa1, by linarith⟩ (Or.inl ha1b1)
  have h2 := hψ_le a2 ⟨by linarith, by linarith⟩ (Or.inr (Or.inl ⟨hb2a2, lt_of_le_of_lt ha23 ha3b3⟩))
  have h3 := hψ_le a3 ⟨by linarith, by linarith⟩ (Or.inr (Or.inl ⟨lt_of_lt_of_le hb2a2 ha23, ha3b3⟩))
  have h4 := hψ_le a4 ⟨by linarith, ha4B⟩ (Or.inr (Or.inr hb4a4))
  have hq_eq : q a1 + q a2 + q a3 + q a4 = q b1 + q b2 + q b3 + q b4 := by
    dsimp only [q]; linear_combination c1 * hp1 + c2 * hp2 + c3 * hp3
  dsimp only [ψ] at h1 h2 h3 h4
  linarith

end SSRExact
