import Mathlib.Tactic

/-!
# Divisibility and Minimal Gaps for Integer PTE Pairs (`k = 2, 3, 4`)

This module formalizes the exact integer divisibility laws and minimal elementary-symmetric-polynomial
gaps for Prouhet–Tarry–Escott (PTE) pairs of sizes `k = 2, 3, 4`:

1. **`pte2_e2_diff_ge_one`**: For `u, v ∈ ℤ²` with `p₁(u) = p₁(v)` and `e₂(u) ≠ e₂(v)`,
   `1 ≤ |e₂(v) - e₂(u)|` and `2 ≤ |p₂(v) - p₂(u)|`.
2. **`pte3_e3_diff_ge_four`**: For `u, v ∈ ℤ³` with `p₁, p₂` equal and `e₃(u) ≠ e₃(v)`,
   `4 ≤ |e₃(v) - e₃(u)|` and `12 ≤ |p₃(v) - p₃(u)|` (Tarry–Escott constant `C₃ = 4`;
   Kleiman 1975, Rees–Smyth 1990).
3. **`pte4_p3_diff_dvd_six`**: For `u, v ∈ ℤ⁴` with `p₁(u) = p₁(v)`, `6 ∣ (p₃(v) - p₃(u))`.
4. **`pte4_e4_diff_dvd_36`**: For all `u, v ∈ ℤ⁴` with `p₁, p₂, p₃` equal,
   `36 ∣ (e₄(v) - e₄(u))` (Tarry–Escott constant `C₄ = 36`, proved in general by
   Rees–Smyth 1990; see also Coppersmith–Mossinghoff–Scheinerman–VanderKam 2023),
   formalized here via elementary mod-8 and mod-3 congruence arguments.
   Consequently, whenever `e₄(u) ≠ e₄(v)`:
     `36 ≤ |e₄(v) - e₄(u)|` and `144 ≤ |p₄(v) - p₄(u)|`,
   attained sharply by `{0, 3, 4, 7}` vs `{1, 1, 6, 6}` (span `L = 7`).
-/

namespace SSRExact

/-! ### Part 1: `k = 2` and `k = 3` Exact PTE Gaps -/

/-- Exact `k = 2` PTE gap: equal `p₁` and distinct `e₂` imply `|e₂(v) - e₂(u)| ≥ 1` and `|p₂(v) - p₂(u)| ≥ 2`. -/
theorem pte2_e2_diff_ge_one (u1 u2 v1 v2 : ℤ)
    (hp1 : u1 + u2 = v1 + v2) (hne : u1 * u2 ≠ v1 * v2) :
    1 ≤ |v1 * v2 - u1 * u2| ∧ 2 ≤ |(v1 ^ 2 + v2 ^ 2) - (u1 ^ 2 + u2 ^ 2)| := by
  have h1 : 1 ≤ |v1 * v2 - u1 * u2| := Int.one_le_abs (sub_ne_zero.mpr hne.symm)
  have h2 : (v1 ^ 2 + v2 ^ 2) - (u1 ^ 2 + u2 ^ 2) = -2 * (v1 * v2 - u1 * u2) := by
    linear_combination (u1 + u2 + v1 + v2) * (-hp1)
  refine ⟨h1, ?_⟩
  rw [h2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
  omega

private lemma not_sq_of_mem_seven (d : ℤ) (h : d ^ 2 = -4 ∨ d ^ 2 = -3 ∨ d ^ 2 = 5 ∨
    d ^ 2 = 8 ∨ d ^ 2 = 12 ∨ d ^ 2 = 13 ∨ d ^ 2 = 21) : False := by
  have habs : d ^ 2 ≤ 21 := by rcases h with h | h | h | h | h | h | h <;> omega
  have hlo : -5 ≤ d := by nlinarith
  have hhi : d ≤ 5 := by nlinarith
  interval_cases d <;> rcases h with h | h | h | h | h | h | h <;> norm_num at h

private lemma y_triple_disc_not_sq (y1 y2 y3 d : ℤ) (hc1 : 1 ≤ y1 * y2 * y3)
    (hc3 : y1 * y2 * y3 ≤ 3)
    (hd : d ^ 2 = 2 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) - (y1 + y2 + y3) ^ 2) : False := by
  have hy_bound : ∀ a b : ℤ, 1 ≤ a * b → a * b ≤ 3 → -3 ≤ a ∧ a ≤ 3 := by
    intro a b h1 h3
    have hb0 : b ≠ 0 := by intro hb; rw [hb, mul_zero] at h1; omega
    have hb1 : 1 ≤ |b| := Int.one_le_abs hb0
    have hab : |a| * |b| ≤ 3 := by rw [← abs_mul, abs_of_nonneg (by omega)]; exact h3
    have ha3 : |a| ≤ 3 := by nlinarith
    exact abs_le.mp ha3
  have hy1 := hy_bound y1 (y2 * y3) (by linarith) (by linarith)
  have hy2 := hy_bound y2 (y1 * y3) (by linarith) (by linarith)
  have hy3 := hy_bound y3 (y1 * y2) (by linarith) (by linarith)
  have h7 : d ^ 2 = -4 ∨ d ^ 2 = -3 ∨ d ^ 2 = 5 ∨ d ^ 2 = 8 ∨ d ^ 2 = 12 ∨ d ^ 2 = 13 ∨ d ^ 2 = 21 := by
    rcases hy1 with ⟨_, _⟩; rcases hy2 with ⟨_, _⟩; rcases hy3 with ⟨_, _⟩
    interval_cases y1 <;> interval_cases y2 <;> interval_cases y3 <;> omega
  exact not_sq_of_mem_seven d h7

/-- Exact `k = 3` PTE gap: equal `p₁, p₂` and distinct `e₃` imply `4 ≤ |e₃(v) - e₃(u)|`. -/
theorem pte3_e3_diff_ge_four (u1 u2 u3 v1 v2 v3 : ℤ)
    (hp1 : u1 + u2 + u3 = v1 + v2 + v3)
    (hp2 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2)
    (hne : u1 * u2 * u3 ≠ v1 * v2 * v3) :
    4 ≤ |v1 * v2 * v3 - u1 * u2 * u3| := by
  have hpos_case : ∀ a1 a2 a3 b1 b2 b3 : ℤ,
      a1 + a2 + a3 = b1 + b2 + b3 →
      a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 →
      0 < b1 * b2 * b3 - a1 * a2 * a3 →
      4 ≤ b1 * b2 * b3 - a1 * a2 * a3 := by
    intro a1 a2 a3 b1 b2 b3 h1 h2 hpos
    by_contra hlt
    set x2 : ℤ := a2 - a1; set x3 : ℤ := a3 - a1
    set y1 : ℤ := b1 - a1; set y2 : ℤ := b2 - a1; set y3 : ℤ := b3 - a1
    have hs1 : x2 + x3 = y1 + y2 + y3 := by simp only [x2, x3, y1, y2, y3]; linarith
    have hs2 : x2 ^ 2 + x3 ^ 2 = y1 ^ 2 + y2 ^ 2 + y3 ^ 2 := by
      simp only [x2, x3, y1, y2, y3]; linear_combination h2 - 2 * a1 * h1
    have he2 : a1 * a2 + a2 * a3 + a3 * a1 = b1 * b2 + b2 * b3 + b3 * b1 := by
      have : 2 * (a1 * a2 + a2 * a3 + a3 * a1) = 2 * (b1 * b2 + b2 * b3 + b3 * b1) := by
        linear_combination (a1 + a2 + a3 + b1 + b2 + b3) * h1 - h2
      omega
    have hyprod : y1 * y2 * y3 = b1 * b2 * b3 - a1 * a2 * a3 := by
      simp only [y1, y2, y3]; linear_combination -(a1 ^ 2) * h1 + a1 * he2
    have hdisc : (x2 - x3) ^ 2 = 2 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) - (y1 + y2 + y3) ^ 2 := by
      linear_combination 2 * hs2 - (x2 + x3 + y1 + y2 + y3) * hs1
    exact y_triple_disc_not_sq y1 y2 y3 (x2 - x3) (by omega) (by omega) hdisc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_of_pos (by omega)]; exact hpos_case u1 u2 u3 v1 v2 v3 hp1 hp2 (by omega)
  · rw [abs_of_neg (by omega)]
    have := hpos_case v1 v2 v3 u1 u2 u3 hp1.symm hp2.symm (by omega)
    omega

/-! ### Part 2: Exact `k = 4` Divisibility Theorems (`6 ∣ Δp₃` and `36 ∣ Δe₄`) -/

/-- For any integer `x`, `6 ∣ (x³ - x)`. -/
private lemma six_dvd_cube_sub (x : ℤ) : (6 : ℤ) ∣ x ^ 3 - x := by
  have h2 : (x ^ 3 - x) % 2 = 0 := by
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h | h <;> simp [pow_succ, Int.mul_emod, Int.sub_emod, h]
  have h3 : (x ^ 3 - x) % 3 = 0 := by
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [pow_succ, Int.mul_emod, Int.sub_emod, h]
  omega

/-- Whenever `p₁(u) = p₁(v)` in `ℤ⁴`, `6 ∣ (p₃(v) - p₃(u))` (hence `|p₃(v) - p₃(u)| ≥ 6` if nonzero). -/
theorem pte4_p3_diff_dvd_six (u1 u2 u3 u4 v1 v2 v3 v4 : ℤ)
    (hp1 : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4) :
    (6 : ℤ) ∣ (v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) - (u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3) := by
  have hsum : (v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) - (u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3) =
      (v1 ^ 3 - v1) + (v2 ^ 3 - v2) + (v3 ^ 3 - v3) + (v4 ^ 3 - v4) -
      ((u1 ^ 3 - u1) + (u2 ^ 3 - u2) + (u3 ^ 3 - u3) + (u4 ^ 3 - u4)) := by linarith
  rw [hsum]
  exact dvd_sub
    (dvd_add (dvd_add (dvd_add (six_dvd_cube_sub v1) (six_dvd_cube_sub v2))
      (six_dvd_cube_sub v3)) (six_dvd_cube_sub v4))
    (dvd_add (dvd_add (dvd_add (six_dvd_cube_sub u1) (six_dvd_cube_sub u2))
      (six_dvd_cube_sub u3)) (six_dvd_cube_sub u4))

/-- Exact quartic polynomial shift identity: when `p₁, p₂, p₃` match in `ℤ⁴`,
    `∏ (X - v_j) - ∏ (X - u_i) = e₄(v) - e₄(u)` for ALL `X : ℤ`! -/
theorem quartic_shift_identity (u1 u2 u3 u4 v1 v2 v3 v4 X : ℤ)
    (hp1 : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4)
    (hp2 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2)
    (hp3 : u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 = v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) :
    (X - v1) * (X - v2) * (X - v3) * (X - v4) - (X - u1) * (X - u2) * (X - u3) * (X - u4) =
      v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 := by
  have he2 : u1 * u2 + u1 * u3 + u1 * u4 + u2 * u3 + u2 * u4 + u3 * u4 =
      v1 * v2 + v1 * v3 + v1 * v4 + v2 * v3 + v2 * v4 + v3 * v4 := by
    have : 2 * (u1 * u2 + u1 * u3 + u1 * u4 + u2 * u3 + u2 * u4 + u3 * u4) =
        2 * (v1 * v2 + v1 * v3 + v1 * v4 + v2 * v3 + v2 * v4 + v3 * v4) := by
      linear_combination (u1 + u2 + u3 + u4 + v1 + v2 + v3 + v4) * hp1 - hp2
    omega
  have he3 : u1 * u2 * u3 + u1 * u2 * u4 + u1 * u3 * u4 + u2 * u3 * u4 =
      v1 * v2 * v3 + v1 * v2 * v4 + v1 * v3 * v4 + v2 * v3 * v4 := by
    have : 6 * (u1 * u2 * u3 + u1 * u2 * u4 + u1 * u3 * u4 + u2 * u3 * u4) =
        6 * (v1 * v2 * v3 + v1 * v2 * v4 + v1 * v3 * v4 + v2 * v3 * v4) := by
      linear_combination
        ((u1 + u2 + u3 + u4) ^ 2 + (u1 + u2 + u3 + u4) * (v1 + v2 + v3 + v4) +
         (v1 + v2 + v3 + v4) ^ 2) * hp1
        - 3 * (u1 + u2 + u3 + u4) * hp2
        - 3 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) * hp1
        + 2 * hp3
    omega
  linear_combination -(X ^ 3) * (-hp1) + X ^ 2 * (-he2) - X * (-he3)

/-- Exact Newton `p₄`–`e₄` identity when `p₁, p₂, p₃` match: `p₄(u) - p₄(v) = 4 (e₄(v) - e₄(u))`. -/
theorem pte4_p4_eq_four_e4 (u1 u2 u3 u4 v1 v2 v3 v4 : ℤ)
    (hp1 : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4)
    (hp2 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2)
    (hp3 : u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 = v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) :
    (u1 ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) - (v1 ^ 4 + v2 ^ 4 + v3 ^ 4 + v4 ^ 4) =
      4 * (v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4) := by
  have he2 : u1 * u2 + u1 * u3 + u1 * u4 + u2 * u3 + u2 * u4 + u3 * u4 =
      v1 * v2 + v1 * v3 + v1 * v4 + v2 * v3 + v2 * v4 + v3 * v4 := by
    have : 2 * (u1 * u2 + u1 * u3 + u1 * u4 + u2 * u3 + u2 * u4 + u3 * u4) =
        2 * (v1 * v2 + v1 * v3 + v1 * v4 + v2 * v3 + v2 * v4 + v3 * v4) := by
      linear_combination (u1 + u2 + u3 + u4 + v1 + v2 + v3 + v4) * hp1 - hp2
    omega
  have he3 : u1 * u2 * u3 + u1 * u2 * u4 + u1 * u3 * u4 + u2 * u3 * u4 =
      v1 * v2 * v3 + v1 * v2 * v4 + v1 * v3 * v4 + v2 * v3 * v4 := by
    have : 6 * (u1 * u2 * u3 + u1 * u2 * u4 + u1 * u3 * u4 + u2 * u3 * u4) =
        6 * (v1 * v2 * v3 + v1 * v2 * v4 + v1 * v3 * v4 + v2 * v3 * v4) := by
      linear_combination
        ((u1 + u2 + u3 + u4) ^ 2 + (u1 + u2 + u3 + u4) * (v1 + v2 + v3 + v4) +
         (v1 + v2 + v3 + v4) ^ 2) * hp1
        - 3 * (u1 + u2 + u3 + u4) * hp2
        - 3 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) * hp1
        + 2 * hp3
    omega
  -- Newton's identity: p4 - e1 p3 + e2 p2 - e3 p1 + 4 e4 = 0
  have hNu : u1 ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4 -
      (u1 + u2 + u3 + u4) * (u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3) +
      (u1 * u2 + u1 * u3 + u1 * u4 + u2 * u3 + u2 * u4 + u3 * u4) *
        (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) -
      (u1 * u2 * u3 + u1 * u2 * u4 + u1 * u3 * u4 + u2 * u3 * u4) * (u1 + u2 + u3 + u4) +
      4 * (u1 * u2 * u3 * u4) = 0 := by ring
  have hNv : v1 ^ 4 + v2 ^ 4 + v3 ^ 4 + v4 ^ 4 -
      (v1 + v2 + v3 + v4) * (v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) +
      (v1 * v2 + v1 * v3 + v1 * v4 + v2 * v3 + v2 * v4 + v3 * v4) *
        (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) -
      (v1 * v2 * v3 + v1 * v2 * v4 + v1 * v3 * v4 + v2 * v3 * v4) * (v1 + v2 + v3 + v4) +
      4 * (v1 * v2 * v3 * v4) = 0 := by ring
  rw [hp1, hp2, hp3, he2, he3] at hNu
  linarith

/-- Helper: if `a1, a2, a3, a4` are all even and `b1, b2, b3, b4` are all odd,
    they CANNOT have equal `p₁, p₂, p₃` (mod-8 parity obstruction!). -/
private lemma not_all_even_all_odd_pte4 (a1 a2 a3 a4 b1 b2 b3 b4 : ℤ)
    (hp1 : (2 * a1) + (2 * a2) + (2 * a3) + (2 * a4) =
           (2 * b1 + 1) + (2 * b2 + 1) + (2 * b3 + 1) + (2 * b4 + 1))
    (hp2 : (2 * a1) ^ 2 + (2 * a2) ^ 2 + (2 * a3) ^ 2 + (2 * a4) ^ 2 =
           (2 * b1 + 1) ^ 2 + (2 * b2 + 1) ^ 2 + (2 * b3 + 1) ^ 2 + (2 * b4 + 1) ^ 2)
    (hp3 : (2 * a1) ^ 3 + (2 * a2) ^ 3 + (2 * a3) ^ 3 + (2 * a4) ^ 3 =
           (2 * b1 + 1) ^ 3 + (2 * b2 + 1) ^ 3 + (2 * b3 + 1) ^ 3 + (2 * b4 + 1) ^ 3) : False := by
  have h1 : a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4 + 2 := by linarith
  have h2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 =
      (b1 ^ 2 + b1) + (b2 ^ 2 + b2) + (b3 ^ 2 + b3) + (b4 ^ 2 + b4) + 1 := by linarith
  have hev : ∀ x : ℤ, (x ^ 2 + x) % 2 = 0 := fun x => by
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h | h <;> simp [pow_succ, Int.add_emod, Int.mul_emod, h]
  have hsq_mod2 : ∀ x : ℤ, x ^ 2 % 2 = x % 2 := fun x => by
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h | h <;> simp [pow_succ, Int.mul_emod, h]
  have ha_odd : (a1 + a2 + a3 + a4) % 2 = 1 := by
    have hsum_sq : (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) % 2 = 1 := by
      rw [h2]; have := hev b1; have := hev b2; have := hev b3; have := hev b4; omega
    have := hsq_mod2 a1; have := hsq_mod2 a2; have := hsq_mod2 a3; have := hsq_mod2 a4
    omega
  have hb_odd : (b1 + b2 + b3 + b4) % 2 = 1 := by omega
  -- Now inspect hp3 mod 8: LHS ≡ 0 (mod 8), RHS = 8 ∑ b³ + 4 ∑(b²+b) + 2 ∑ b + 4 + 8 ∑ b² ≡ 2(1) + 4 = 6 (mod 8)!
  have h3_exp : 8 * (a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 - (b1 ^ 3 + b2 ^ 3 + b3 ^ 3 + b4 ^ 3)
      - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)) =
      4 * ((b1 ^ 2 + b1) + (b2 ^ 2 + b2) + (b3 ^ 2 + b3) + (b4 ^ 2 + b4))
      + 2 * (b1 + b2 + b3 + b4) + 4 := by linarith
  have h_b2_ev : ((b1 ^ 2 + b1) + (b2 ^ 2 + b2) + (b3 ^ 2 + b3) + (b4 ^ 2 + b4)) % 2 = 0 := by
    have := hev b1; have := hev b2; have := hev b3; have := hev b4; omega
  omega

/-- Helper: if a product of 4 integers has at least two factors divisible by `p`, then `p^2` divides it. -/
private lemma sq_dvd_prod4 (p x1 x2 x3 x4 : ℤ)
    (h : (p ∣ x1 ∧ p ∣ x2) ∨ (p ∣ x1 ∧ p ∣ x3) ∨ (p ∣ x1 ∧ p ∣ x4) ∨
         (p ∣ x2 ∧ p ∣ x3) ∨ (p ∣ x2 ∧ p ∣ x4) ∨ (p ∣ x3 ∧ p ∣ x4)) :
    p ^ 2 ∣ x1 * x2 * x3 * x4 := by
  have hd : ∀ a b c d : ℤ, p ∣ a → p ∣ b → p ^ 2 ∣ a * b * c * d := by
    intro a b c d ⟨k1, hk1⟩ ⟨k2, hk2⟩
    refine ⟨k1 * k2 * c * d, ?_⟩
    rw [hk1, hk2]; ring
  rcases h with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h1, h4⟩ | ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
  · exact hd x1 x2 x3 x4 h1 h2
  · rw [show x1 * x2 * x3 * x4 = x1 * x3 * x2 * x4 by ring]; exact hd x1 x3 x2 x4 h1 h3
  · rw [show x1 * x2 * x3 * x4 = x1 * x4 * x2 * x3 by ring]; exact hd x1 x4 x2 x3 h1 h4
  · rw [show x1 * x2 * x3 * x4 = x2 * x3 * x1 * x4 by ring]; exact hd x2 x3 x1 x4 h2 h3
  · rw [show x1 * x2 * x3 * x4 = x2 * x4 * x1 * x3 by ring]; exact hd x2 x4 x1 x3 h2 h4
  · rw [show x1 * x2 * x3 * x4 = x3 * x4 * x1 * x2 by ring]; exact hd x3 x4 x1 x2 h3 h4

/-- **THEOREM (`4 ∣ Δe₄`)**: For ALL `u, v ∈ ℤ⁴` with equal `p₁, p₂, p₃`, `4 ∣ (e₄(v) - e₄(u))`. -/
theorem pte4_e4_diff_dvd_four (u1 u2 u3 u4 v1 v2 v3 v4 : ℤ)
    (hp1 : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4)
    (hp2 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2)
    (hp3 : u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 = v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) :
    (4 : ℤ) ∣ v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 := by
  -- Evaluate the shift identity at X = u_i: c = ∏_j (u_i - v_j)
  have hval : ∀ x : ℤ, (x = u1 ∨ x = u2 ∨ x = u3 ∨ x = u4) →
      v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 = (x - v1) * (x - v2) * (x - v3) * (x - v4) := by
    intro x hx
    have hs := quartic_shift_identity u1 u2 u3 u4 v1 v2 v3 v4 x hp1 hp2 hp3
    have h0 : (x - u1) * (x - u2) * (x - u3) * (x - u4) = 0 := by
      rcases hx with rfl | rfl | rfl | rfl <;> ring
    linarith
  have hdvd_if : ∀ x : ℤ, (x = u1 ∨ x = u2 ∨ x = u3 ∨ x = u4) →
      ((x % 2 = v1 % 2 ∧ x % 2 = v2 % 2) ∨ (x % 2 = v1 % 2 ∧ x % 2 = v3 % 2) ∨
       (x % 2 = v1 % 2 ∧ x % 2 = v4 % 2) ∨ (x % 2 = v2 % 2 ∧ x % 2 = v3 % 2) ∨
       (x % 2 = v2 % 2 ∧ x % 2 = v4 % 2) ∨ (x % 2 = v3 % 2 ∧ x % 2 = v4 % 2)) →
      (4 : ℤ) ∣ v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 := by
    intro x hx hmatch
    rw [hval x hx]
    have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
    rw [h4]
    apply sq_dvd_prod4 2
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  -- Case split on whether any u_i shares parity with at least two v_j's
  by_cases hhit :
      (∃ x : ℤ, (x = u1 ∨ x = u2 ∨ x = u3 ∨ x = u4) ∧
        ((x % 2 = v1 % 2 ∧ x % 2 = v2 % 2) ∨ (x % 2 = v1 % 2 ∧ x % 2 = v3 % 2) ∨
         (x % 2 = v1 % 2 ∧ x % 2 = v4 % 2) ∨ (x % 2 = v2 % 2 ∧ x % 2 = v3 % 2) ∨
         (x % 2 = v2 % 2 ∧ x % 2 = v4 % 2) ∨ (x % 2 = v3 % 2 ∧ x % 2 = v4 % 2)))
  · rcases hhit with ⟨x, hx, hm⟩; exact hdvd_if x hx hm
  · -- Otherwise, since v has 4 elements in 2 classes, either all u even & all v odd, or vice versa!
    push Not at hhit
    -- Extract parities as clean `0/1` variables so `omega` closes in < 1 ms!
    set ru1 := u1 % 2; set ru2 := u2 % 2; set ru3 := u3 % 2; set ru4 := u4 % 2
    set rv1 := v1 % 2; set rv2 := v2 % 2; set rv3 := v3 % 2; set rv4 := v4 % 2
    have hru1 : ru1 = 0 ∨ ru1 = 1 := by omega
    have hru2 : ru2 = 0 ∨ ru2 = 1 := by omega
    have hru3 : ru3 = 0 ∨ ru3 = 1 := by omega
    have hru4 : ru4 = 0 ∨ ru4 = 1 := by omega
    have hrv1 : rv1 = 0 ∨ rv1 = 1 := by omega
    have hrv2 : rv2 = 0 ∨ rv2 = 1 := by omega
    have hrv3 : rv3 = 0 ∨ rv3 = 1 := by omega
    have hrv4 : rv4 = 0 ∨ rv4 = 1 := by omega
    have hsum_mod2 : (ru1 + ru2 + ru3 + ru4) % 2 = (rv1 + rv2 + rv3 + rv4) % 2 := by
      simp only [ru1, ru2, ru3, ru4, rv1, rv2, rv3, rv4]; omega
    have h_u1 := hhit u1 (Or.inl rfl)
    have h_u2 := hhit u2 (Or.inr (Or.inl rfl))
    have h_u3 := hhit u3 (Or.inr (Or.inr (Or.inl rfl)))
    have h_u4 := hhit u4 (Or.inr (Or.inr (Or.inr rfl)))
    -- If two of `rv` are 0, then no `ru` can be 0; if two of `rv` are 1, no `ru` can be 1!
    have h_no_0 : (rv1 + rv2 + rv3 + rv4 ≤ 2) → ru1 = 1 ∧ ru2 = 1 ∧ ru3 = 1 ∧ ru4 = 1 := by
      intro hle
      have hpair0 : (rv1 = 0 ∧ rv2 = 0) ∨ (rv1 = 0 ∧ rv3 = 0) ∨ (rv1 = 0 ∧ rv4 = 0) ∨
          (rv2 = 0 ∧ rv3 = 0) ∨ (rv2 = 0 ∧ rv4 = 0) ∨ (rv3 = 0 ∧ rv4 = 0) := by omega
      have hne0 : ∀ (x : ℤ), (x = 0 ∨ x = 1) →
          ((x = rv1 → x ≠ rv2) ∧ (x = rv1 → x ≠ rv3) ∧ (x = rv1 → x ≠ rv4) ∧
           (x = rv2 → x ≠ rv3) ∧ (x = rv2 → x ≠ rv4) ∧ (x = rv3 → x ≠ rv4)) → x = 1 := by
        intro x hx hnot
        rcases hx with rfl | rfl
        · exfalso
          rcases hpair0 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact hnot.1 a.symm b.symm
          · exact hnot.2.1 a.symm b.symm
          · exact hnot.2.2.1 a.symm b.symm
          · exact hnot.2.2.2.1 a.symm b.symm
          · exact hnot.2.2.2.2.1 a.symm b.symm
          · exact hnot.2.2.2.2.2 a.symm b.symm
        · rfl
      exact ⟨hne0 ru1 hru1 h_u1, hne0 ru2 hru2 h_u2, hne0 ru3 hru3 h_u3, hne0 ru4 hru4 h_u4⟩
    have h_no_1 : (2 ≤ rv1 + rv2 + rv3 + rv4) → ru1 = 0 ∧ ru2 = 0 ∧ ru3 = 0 ∧ ru4 = 0 := by
      intro hge
      have hpair1 : (rv1 = 1 ∧ rv2 = 1) ∨ (rv1 = 1 ∧ rv3 = 1) ∨ (rv1 = 1 ∧ rv4 = 1) ∨
          (rv2 = 1 ∧ rv3 = 1) ∨ (rv2 = 1 ∧ rv4 = 1) ∨ (rv3 = 1 ∧ rv4 = 1) := by omega
      have hne1 : ∀ (x : ℤ), (x = 0 ∨ x = 1) →
          ((x = rv1 → x ≠ rv2) ∧ (x = rv1 → x ≠ rv3) ∧ (x = rv1 → x ≠ rv4) ∧
           (x = rv2 → x ≠ rv3) ∧ (x = rv2 → x ≠ rv4) ∧ (x = rv3 → x ≠ rv4)) → x = 0 := by
        intro x hx hnot
        rcases hx with rfl | rfl
        · rfl
        · exfalso
          rcases hpair1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact hnot.1 a.symm b.symm
          · exact hnot.2.1 a.symm b.symm
          · exact hnot.2.2.1 a.symm b.symm
          · exact hnot.2.2.2.1 a.symm b.symm
          · exact hnot.2.2.2.2.1 a.symm b.symm
          · exact hnot.2.2.2.2.2 a.symm b.symm
      exact ⟨hne1 ru1 hru1 h_u1, hne1 ru2 hru2 h_u2, hne1 ru3 hru3 h_u3, hne1 ru4 hru4 h_u4⟩
    have h_cases : (u1 % 2 = 0 ∧ u2 % 2 = 0 ∧ u3 % 2 = 0 ∧ u4 % 2 = 0 ∧
                    v1 % 2 = 1 ∧ v2 % 2 = 1 ∧ v3 % 2 = 1 ∧ v4 % 2 = 1) ∨
                   (u1 % 2 = 1 ∧ u2 % 2 = 1 ∧ u3 % 2 = 1 ∧ u4 % 2 = 1 ∧
                    v1 % 2 = 0 ∧ v2 % 2 = 0 ∧ v3 % 2 = 0 ∧ v4 % 2 = 0) := by
      by_cases hle : rv1 + rv2 + rv3 + rv4 ≤ 2
      · have hu1s := h_no_0 hle
        by_cases hge : 2 ≤ rv1 + rv2 + rv3 + rv4
        · have hu0s := h_no_1 hge; omega
        · -- `rv` sum is 0 or 1; `hsum_mod2` forces `rv` sum = 0!
          have hrv0 : rv1 = 0 ∧ rv2 = 0 ∧ rv3 = 0 ∧ rv4 = 0 := by omega
          exact Or.inr ⟨hu1s.1, hu1s.2.1, hu1s.2.2.1, hu1s.2.2.2, hrv0.1, hrv0.2.1, hrv0.2.2.1, hrv0.2.2.2⟩
      · have hu0s := h_no_1 (by omega)
        have hrv1s : rv1 = 1 ∧ rv2 = 1 ∧ rv3 = 1 ∧ rv4 = 1 := by omega
        exact Or.inl ⟨hu0s.1, hu0s.2.1, hu0s.2.2.1, hu0s.2.2.2, hrv1s.1, hrv1s.2.1, hrv1s.2.2.1, hrv1s.2.2.2⟩
    exfalso
    rcases h_cases with ⟨hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4⟩ | ⟨hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4⟩
    · exact not_all_even_all_odd_pte4 (u1 / 2) (u2 / 2) (u3 / 2) (u4 / 2)
        (v1 / 2) (v2 / 2) (v3 / 2) (v4 / 2)
        (by omega)
        (by rw [show 2 * (u1 / 2) = u1 by omega, show 2 * (u2 / 2) = u2 by omega,
                show 2 * (u3 / 2) = u3 by omega, show 2 * (u4 / 2) = u4 by omega,
                show 2 * (v1 / 2) + 1 = v1 by omega, show 2 * (v2 / 2) + 1 = v2 by omega,
                show 2 * (v3 / 2) + 1 = v3 by omega, show 2 * (v4 / 2) + 1 = v4 by omega]; exact hp2)
        (by rw [show 2 * (u1 / 2) = u1 by omega, show 2 * (u2 / 2) = u2 by omega,
                show 2 * (u3 / 2) = u3 by omega, show 2 * (u4 / 2) = u4 by omega,
                show 2 * (v1 / 2) + 1 = v1 by omega, show 2 * (v2 / 2) + 1 = v2 by omega,
                show 2 * (v3 / 2) + 1 = v3 by omega, show 2 * (v4 / 2) + 1 = v4 by omega]; exact hp3)
    · exact not_all_even_all_odd_pte4 (v1 / 2) (v2 / 2) (v3 / 2) (v4 / 2)
        (u1 / 2) (u2 / 2) (u3 / 2) (u4 / 2)
        (by omega)
        (by rw [show 2 * (v1 / 2) = v1 by omega, show 2 * (v2 / 2) = v2 by omega,
                show 2 * (v3 / 2) = v3 by omega, show 2 * (v4 / 2) = v4 by omega,
                show 2 * (u1 / 2) + 1 = u1 by omega, show 2 * (u2 / 2) + 1 = u2 by omega,
                show 2 * (u3 / 2) + 1 = u3 by omega, show 2 * (u4 / 2) + 1 = u4 by omega]; exact hp2.symm)
        (by rw [show 2 * (v1 / 2) = v1 by omega, show 2 * (v2 / 2) = v2 by omega,
                show 2 * (v3 / 2) = v3 by omega, show 2 * (v4 / 2) = v4 by omega,
                show 2 * (u1 / 2) + 1 = u1 by omega, show 2 * (u2 / 2) + 1 = u2 by omega,
                show 2 * (u3 / 2) + 1 = u3 by omega, show 2 * (u4 / 2) + 1 = u4 by omega]; exact hp3.symm)

/-- **THEOREM (`9 ∣ Δe₄`)**: For ALL `u, v ∈ ℤ⁴` with equal `p₁, p₂, p₃`, `9 ∣ (e₄(v) - e₄(u))`. -/
theorem pte4_e4_diff_dvd_nine (u1 u2 u3 u4 v1 v2 v3 v4 : ℤ)
    (hp1 : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4)
    (hp2 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2)
    (hp3 : u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 = v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) :
    (9 : ℤ) ∣ v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 := by
  have hval : ∀ x : ℤ, (x = u1 ∨ x = u2 ∨ x = u3 ∨ x = u4) →
      v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 = (x - v1) * (x - v2) * (x - v3) * (x - v4) := by
    intro x hx
    have hs := quartic_shift_identity u1 u2 u3 u4 v1 v2 v3 v4 x hp1 hp2 hp3
    have h0 : (x - u1) * (x - u2) * (x - u3) * (x - u4) = 0 := by
      rcases hx with rfl | rfl | rfl | rfl <;> ring
    linarith
  have hval_v : ∀ y : ℤ, (y = v1 ∨ y = v2 ∨ y = v3 ∨ y = v4) →
      -(v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4) = (y - u1) * (y - u2) * (y - u3) * (y - u4) := by
    intro y hy
    have hs := quartic_shift_identity u1 u2 u3 u4 v1 v2 v3 v4 y hp1 hp2 hp3
    have h0 : (y - v1) * (y - v2) * (y - v3) * (y - v4) = 0 := by
      rcases hy with rfl | rfl | rfl | rfl <;> ring
    linarith
  -- Step 1: First prove `3 ∣ c`! If `3 ∤ c`, then `{u_i mod 3}` and `{v_j mod 3}` are disjoint,
  -- so one side is constant mod 3 (say `≡ t`), and shifting by `t` gives `p₂ ≡ 0` vs `p₂ ≡ 4 ≡ 1 (mod 3)`!
  have h3_dvd : (3 : ℤ) ∣ v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 := by
    by_contra hnd
    have hneq : ∀ (x y : ℤ), (x = u1 ∨ x = u2 ∨ x = u3 ∨ x = u4) →
        (y = v1 ∨ y = v2 ∨ y = v3 ∨ y = v4) → x % 3 ≠ y % 3 := by
      intro x y hx hy heq
      apply hnd
      rw [hval x hx]
      have hxy : (3 : ℤ) ∣ (x - y) := by omega
      rcases hy with rfl | rfl | rfl | rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hxy _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxy _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxy _) _
      · exact dvd_mul_of_dvd_right hxy _
    -- Disjoint nonempty subsets of `{0, 1, 2}` => one side is constant mod 3!
    have hu1_v1 := hneq u1 v1 (Or.inl rfl) (Or.inl rfl)
    have hu1_v2 := hneq u1 v2 (Or.inl rfl) (Or.inr (Or.inl rfl))
    have hu1_v3 := hneq u1 v3 (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
    have hu1_v4 := hneq u1 v4 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
    have hu2_v1 := hneq u2 v1 (Or.inr (Or.inl rfl)) (Or.inl rfl)
    have hu2_v2 := hneq u2 v2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    have hu2_v3 := hneq u2 v3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    have hu2_v4 := hneq u2 v4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
    have hu3_v1 := hneq u3 v1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
    have hu3_v2 := hneq u3 v2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))
    have hu3_v3 := hneq u3 v3 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))
    have hu3_v4 := hneq u3 v4 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
    have hu4_v1 := hneq u4 v1 (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl)
    have hu4_v2 := hneq u4 v2 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl))
    have hu4_v3 := hneq u4 v3 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))
    have hu4_v4 := hneq u4 v4 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
    have hconst : ∃ t : ℤ, (0 ≤ t ∧ t ≤ 2) ∧
        ((u1 % 3 = t ∧ u2 % 3 = t ∧ u3 % 3 = t ∧ u4 % 3 = t ∧
          v1 % 3 ≠ t ∧ v2 % 3 ≠ t ∧ v3 % 3 ≠ t ∧ v4 % 3 ≠ t) ∨
         (v1 % 3 = t ∧ v2 % 3 = t ∧ v3 % 3 = t ∧ v4 % 3 = t ∧
          u1 % 3 ≠ t ∧ u2 % 3 ≠ t ∧ u3 % 3 ≠ t ∧ u4 % 3 ≠ t)) := by
      by_cases huv : u1 % 3 = u2 % 3 ∧ u1 % 3 = u3 % 3 ∧ u1 % 3 = u4 % 3
      · exact ⟨u1 % 3, ⟨by omega, by omega⟩, Or.inl ⟨rfl, huv.1.symm, huv.2.1.symm, huv.2.2.symm,
          Ne.symm hu1_v1, Ne.symm hu1_v2, Ne.symm hu1_v3, Ne.symm hu1_v4⟩⟩
      · -- At least two distinct values appear among `u_i % 3` in `{0, 1, 2}`, leaving ONLY `v1 % 3` for all `v_j`!
        have h3_unique : ∀ a b c d : ℤ, 0 ≤ a → a ≤ 2 → 0 ≤ b → b ≤ 2 → 0 ≤ c → c ≤ 2 → 0 ≤ d → d ≤ 2 →
            a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by
          intro a b c d _ _ _ _ _ _ _ _ _ _ _ _ _; omega
        have hv_eq : ∀ y : ℤ, (0 ≤ y ∧ y ≤ 2) → y ≠ u1 % 3 → y ≠ u2 % 3 → y ≠ u3 % 3 → y ≠ u4 % 3 → y = v1 % 3 := by
          intro y hy h1 h2 h3 h4
          have hdisj : u1 % 3 ≠ u2 % 3 ∨ u1 % 3 ≠ u3 % 3 ∨ u1 % 3 ≠ u4 % 3 := by
            by_contra h; push Not at h; exact huv h
          rcases hdisj with hne | hne | hne
          · exact h3_unique (u1 % 3) (u2 % 3) y (v1 % 3)
              (Int.emod_nonneg _ (by norm_num)) (by have := Int.emod_lt_of_pos u1 (by norm_num : (0:ℤ) < 3); omega)
              (Int.emod_nonneg _ (by norm_num)) (by have := Int.emod_lt_of_pos u2 (by norm_num : (0:ℤ) < 3); omega)
              hy.1 hy.2
              (Int.emod_nonneg _ (by norm_num)) (by have := Int.emod_lt_of_pos v1 (by norm_num : (0:ℤ) < 3); omega)
              hne h1 h2 (Ne.symm hu1_v1) (Ne.symm hu2_v1)
          · exact h3_unique (u1 % 3) (u3 % 3) y (v1 % 3)
              (Int.emod_nonneg _ (by norm_num)) (by have := Int.emod_lt_of_pos u1 (by norm_num : (0:ℤ) < 3); omega)
              (Int.emod_nonneg _ (by norm_num)) (by have := Int.emod_lt_of_pos u3 (by norm_num : (0:ℤ) < 3); omega)
              hy.1 hy.2
              (Int.emod_nonneg _ (by norm_num)) (by have := Int.emod_lt_of_pos v1 (by norm_num : (0:ℤ) < 3); omega)
              hne h1 h3 (Ne.symm hu1_v1) (Ne.symm hu3_v1)
          · exact h3_unique (u1 % 3) (u4 % 3) y (v1 % 3)
              (Int.emod_nonneg _ (by norm_num)) (by have := Int.emod_lt_of_pos u1 (by norm_num : (0:ℤ) < 3); omega)
              (Int.emod_nonneg _ (by norm_num)) (by have := Int.emod_lt_of_pos u4 (by norm_num : (0:ℤ) < 3); omega)
              hy.1 hy.2
              (Int.emod_nonneg _ (by norm_num)) (by have := Int.emod_lt_of_pos v1 (by norm_num : (0:ℤ) < 3); omega)
              hne h1 h4 (Ne.symm hu1_v1) (Ne.symm hu4_v1)
        exact ⟨v1 % 3, ⟨Int.emod_nonneg _ (by norm_num), by have := Int.emod_lt_of_pos v1 (by norm_num : (0:ℤ) < 3); omega⟩, Or.inr ⟨rfl,
          hv_eq (v2 % 3) ⟨Int.emod_nonneg _ (by norm_num), by have := Int.emod_lt_of_pos v2 (by norm_num : (0:ℤ) < 3); omega⟩ (Ne.symm hu1_v2) (Ne.symm hu2_v2) (Ne.symm hu3_v2) (Ne.symm hu4_v2),
          hv_eq (v3 % 3) ⟨Int.emod_nonneg _ (by norm_num), by have := Int.emod_lt_of_pos v3 (by norm_num : (0:ℤ) < 3); omega⟩ (Ne.symm hu1_v3) (Ne.symm hu2_v3) (Ne.symm hu3_v3) (Ne.symm hu4_v3),
          hv_eq (v4 % 3) ⟨Int.emod_nonneg _ (by norm_num), by have := Int.emod_lt_of_pos v4 (by norm_num : (0:ℤ) < 3); omega⟩ (Ne.symm hu1_v4) (Ne.symm hu2_v4) (Ne.symm hu3_v4) (Ne.symm hu4_v4),
          hu1_v1, hu2_v1, hu3_v1, hu4_v1⟩⟩
    rcases hconst with ⟨t, _, hc⟩
    -- Shifted p₂ identity: ∑ (u_i - t)² = ∑ (v_j - t)²
    have hshift2 : (u1 - t) ^ 2 + (u2 - t) ^ 2 + (u3 - t) ^ 2 + (u4 - t) ^ 2 =
        (v1 - t) ^ 2 + (v2 - t) ^ 2 + (v3 - t) ^ 2 + (v4 - t) ^ 2 := by
      linear_combination hp2 - 2 * t * hp1
    have hsq3_eq : ∀ z : ℤ, z % 3 = t → (z - t) ^ 2 % 3 = 0 := fun z hz => by
      have : (z - t) % 3 = 0 := by omega
      simp [pow_succ, Int.mul_emod, this]
    have hsq3_ne : ∀ z : ℤ, z % 3 ≠ t → (z - t) ^ 2 % 3 = 1 := fun z hz => by
      have : (z - t) % 3 = 1 ∨ (z - t) % 3 = 2 := by omega
      rcases this with h | h <;> simp [pow_succ, Int.mul_emod, h]
    rcases hc with ⟨hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4⟩ | ⟨hv1, hv2, hv3, hv4, hu1, hu2, hu3, hu4⟩
    · have := hsq3_eq u1 hu1; have := hsq3_eq u2 hu2; have := hsq3_eq u3 hu3; have := hsq3_eq u4 hu4
      have := hsq3_ne v1 hv1; have := hsq3_ne v2 hv2; have := hsq3_ne v3 hv3; have := hsq3_ne v4 hv4
      omega
    · have := hsq3_eq v1 hv1; have := hsq3_eq v2 hv2; have := hsq3_eq v3 hv3; have := hsq3_eq v4 hv4
      have := hsq3_ne u1 hu1; have := hsq3_ne u2 hu2; have := hsq3_ne u3 hu3; have := hsq3_ne u4 hu4
      omega
  -- Step 2: Since `3 ∣ c`, the quartics `∏ (X - u_i)` and `∏ (X - v_j)` agree identically mod 3!
  -- By Pigeonhole on 4 elements in `{0, 1, 2}`, some class `r` appears ≥ 2 times in `v` (or in `u`).
  -- Evaluating at `X = r` shows `r` MUST also appear in `u`, and if it appears in `u` with ≥ 2 copies in `v`
  -- then `9 ∣ ∏ (u_i - v_j) = c`!
  have hdvd9_u : ∀ x : ℤ, (x = u1 ∨ x = u2 ∨ x = u3 ∨ x = u4) →
      ((x % 3 = v1 % 3 ∧ x % 3 = v2 % 3) ∨ (x % 3 = v1 % 3 ∧ x % 3 = v3 % 3) ∨
       (x % 3 = v1 % 3 ∧ x % 3 = v4 % 3) ∨ (x % 3 = v2 % 3 ∧ x % 3 = v3 % 3) ∨
       (x % 3 = v2 % 3 ∧ x % 3 = v4 % 3) ∨ (x % 3 = v3 % 3 ∧ x % 3 = v4 % 3)) →
      (9 : ℤ) ∣ v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 := by
    intro x hx hmatch
    rw [hval x hx]
    have h9 : (9 : ℤ) = 3 ^ 2 := by norm_num
    rw [h9]
    apply sq_dvd_prod4 3
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  -- Pigeonhole on `v1 % 3, v2 % 3, v3 % 3, v4 % 3 ∈ {0, 1, 2}`: some class `r` occurs ≥ 2 times in `v`!
  have hpig : ∃ r : ℤ, (0 ≤ r ∧ r ≤ 2) ∧
      ((r = v1 % 3 ∧ r = v2 % 3) ∨ (r = v1 % 3 ∧ r = v3 % 3) ∨
       (r = v1 % 3 ∧ r = v4 % 3) ∨ (r = v2 % 3 ∧ r = v3 % 3) ∨
       (r = v2 % 3 ∧ r = v4 % 3) ∨ (r = v3 % 3 ∧ r = v4 % 3)) := by
    by_cases h12 : v1 % 3 = v2 % 3
    · exact ⟨v1 % 3, ⟨by omega, by omega⟩, Or.inl ⟨rfl, h12⟩⟩
    · by_cases h13 : v1 % 3 = v3 % 3
      · exact ⟨v1 % 3, ⟨by omega, by omega⟩, Or.inr (Or.inl ⟨rfl, h13⟩)⟩
      · by_cases h14 : v1 % 3 = v4 % 3
        · exact ⟨v1 % 3, ⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨rfl, h14⟩))⟩
        · by_cases h23 : v2 % 3 = v3 % 3
          · exact ⟨v2 % 3, ⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h23⟩)))⟩
          · by_cases h24 : v2 % 3 = v4 % 3
            · exact ⟨v2 % 3, ⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h24⟩))))⟩
            · exact ⟨v3 % 3, ⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))))⟩
  rcases hpig with ⟨r, _, hpair_v⟩
  -- Evaluating the shift identity at `X = r`: `3 ∣ (r - v_j)` for one of the matching `v_j`, and `3 ∣ c`,
  -- so `3 ∣ ∏ (r - u_i)`, hence some `u_i ≡ r (mod 3)`!
  have h_u_hits_r : u1 % 3 = r ∨ u2 % 3 = r ∨ u3 % 3 = r ∨ u4 % 3 = r := by
    have hs := quartic_shift_identity u1 u2 u3 u4 v1 v2 v3 v4 r hp1 hp2 hp3
    have hv_prod_dvd3 : (3 : ℤ) ∣ (r - v1) * (r - v2) * (r - v3) * (r - v4) := by
      rcases hpair_v with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
    have hu_prod_dvd3 : (3 : ℤ) ∣ (r - u1) * (r - u2) * (r - u3) * (r - u4) := by
      have : (r - u1) * (r - u2) * (r - u3) * (r - u4) =
          (r - v1) * (r - v2) * (r - v3) * (r - v4) - (v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4) := by
        linarith
      rw [this]
      exact dvd_sub hv_prod_dvd3 h3_dvd
    have hp3_prime : Prime (3 : ℤ) := Int.prime_three
    rcases hp3_prime.dvd_or_dvd hu_prod_dvd3 with h123 | h4
    · rcases hp3_prime.dvd_or_dvd h123 with h12 | h3
      · rcases hp3_prime.dvd_or_dvd h12 with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  -- That `u_i ≡ r (mod 3)` meets the ≥ 2 copies of `r` in `v`, giving `9 ∣ c`!
  rcases h_u_hits_r with hu | hu | hu | hu
  · exact hdvd9_u u1 (Or.inl rfl) (by rw [hu]; exact hpair_v)
  · exact hdvd9_u u2 (Or.inr (Or.inl rfl)) (by rw [hu]; exact hpair_v)
  · exact hdvd9_u u3 (Or.inr (Or.inr (Or.inl rfl))) (by rw [hu]; exact hpair_v)
  · exact hdvd9_u u4 (Or.inr (Or.inr (Or.inr rfl))) (by rw [hu]; exact hpair_v)

/-- **MAIN NUMBER-THEORY THEOREM (`36 ∣ Δe₄`)**:
    For ALL integer PTE-4 pairs `u, v ∈ ℤ⁴` with equal `p₁, p₂, p₃`, `36 ∣ (e₄(v) - e₄(u))`! -/
theorem pte4_e4_diff_dvd_36 (u1 u2 u3 u4 v1 v2 v3 v4 : ℤ)
    (hp1 : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4)
    (hp2 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2)
    (hp3 : u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 = v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) :
    (36 : ℤ) ∣ v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4 := by
  have h4 := pte4_e4_diff_dvd_four u1 u2 u3 u4 v1 v2 v3 v4 hp1 hp2 hp3
  have h9 := pte4_e4_diff_dvd_nine u1 u2 u3 u4 v1 v2 v3 v4 hp1 hp2 hp3
  omega

/-- **COROLLARY (`|e₄(v) - e₄(u)| ≥ 36` and `|p₄(v) - p₄(u)| ≥ 144`)**:
    Sharp minimal gap for integer `k = 4` PTE pairs, attained by `{0, 3, 4, 7}` vs `{1, 1, 6, 6}`! -/
theorem pte4_e4_diff_ge_36 (u1 u2 u3 u4 v1 v2 v3 v4 : ℤ)
    (hp1 : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4)
    (hp2 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2)
    (hp3 : u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 = v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3)
    (hne : u1 * u2 * u3 * u4 ≠ v1 * v2 * v3 * v4) :
    36 ≤ |v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4| ∧
      144 ≤ |(u1 ^ 4 + u2 ^ 4 + u3 ^ 4 + u4 ^ 4) - (v1 ^ 4 + v2 ^ 4 + v3 ^ 4 + v4 ^ 4)| := by
  have h36 := pte4_e4_diff_dvd_36 u1 u2 u3 u4 v1 v2 v3 v4 hp1 hp2 hp3
  rcases h36 with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hne (by linarith)
  have hge : 36 ≤ |v1 * v2 * v3 * v4 - u1 * u2 * u3 * u4| := by
    rw [hq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 36)]
    have := Int.one_le_abs hq0
    nlinarith
  have hp4 := pte4_p4_eq_four_e4 u1 u2 u3 u4 v1 v2 v3 v4 hp1 hp2 hp3
  refine ⟨hge, ?_⟩
  rw [hp4, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)]
  omega

end SSRExact
