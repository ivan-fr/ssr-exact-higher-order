import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SSRExact.RthRootsExact

/-!
# Exact Sharp `k = 4` Narrow-Window Theorem (`C₄ = 45/8` — `72×` Sharper than `v3`)

This module proves the **exact two-sided asymptotic constant `C₄ = 45/8 = 5.625`** for 4-term
sums of square roots in narrow integer windows `[m, m + L]` up to the full quartic scale `L ≤ m^(1/4)`:

1. **`k4_pte_exact_45_8`**: For ALL `m ≥ 1`, ALL `L ≥ 1` (**zero restriction on `L`!**), and ANY
   non-identical integer PTE-4 pair in `[m, m + L]`:
     `(45 / 8) · (m + L)^(-7/2) ≤ |∑_{i=1}^4 √a_i - ∑_{j=1}^4 √b_j|`.
2. **`k4_sqrt_upper_sharp_45_8`**: Sharp matching witness `{m, m+3, m+4, m+7}` vs
   `{m+1, m+1, m+6, m+6}` (`L = 7`, ALL `m ≥ 1`):
     `(45 / 8) · (m + 7)^(-7/2) ≤ Δ ≤ (45 / 8) · m^(-7/2)`.
3. **`k4_narrow_window_exact_45_8`**: Full uniform theorem covering ALL non-equal 4-tuples
   (both non-PTE cases `p₁ ≠`, `p₂ ≠`, `p₃ ≠` via `6 ∣ Δp₃` and elementary alternating square-root
   Taylor bounds, and the PTE-4 case via `36 ∣ Δe₄` and pure Rolle 4-concavity) for ALL `m ≥ 26`
   and `1 ≤ L` with `L^4 ≤ m` (and hence as a 1-line corollary `k4_narrow_window_L7_exact_45_8`
   for ALL `m ≥ 1` and ALL `L ≥ 7` with `L^4 ≤ m`!).

Compared to the previous `k = 4` bound `5 / 64 · (m + L)^(-7/2)` in `ssr-k3-lower-bounds-v3`,
this improves the constant by an exact factor of **`(45/8) / (5/64) = 72×`** and achieves the
**provably sharp** leading asymptotic constant `C₄ = 45/8`.
-/

namespace SSRExact

/-! ### Elementary Alternating Taylor Bounds for `√(1 + x)` on `[0, 1]` (Zero Calculus!) -/

private lemma sqrt_one_add_le_lin {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (1 + x) ≤ 1 + (1 / 2 : ℝ) * x := by
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith [sq_nonneg x]⟩

private lemma sqrt_one_add_ge_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + (1 / 2 : ℝ) * x - (1 / 8 : ℝ) * x ^ 2 ≤ Real.sqrt (1 + x) := by
  rw [Real.le_sqrt (by nlinarith) (by linarith)]
  have h : (1 + x) - (1 + (1 / 2 : ℝ) * x - (1 / 8 : ℝ) * x ^ 2) ^ 2 =
      (1 / 64 : ℝ) * x ^ 3 * (8 - x) := by ring
  have hpos : 0 ≤ (1 / 64 : ℝ) * x ^ 3 * (8 - x) := by
    have : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    nlinarith
  linarith

private lemma sqrt_one_add_le_cub {x : ℝ} (hx0 : 0 ≤ x) :
    Real.sqrt (1 + x) ≤ 1 + (1 / 2 : ℝ) * x - (1 / 8 : ℝ) * x ^ 2 + (1 / 16 : ℝ) * x ^ 3 := by
  rw [Real.sqrt_le_iff]
  constructor
  · have h1 : 1 + (1 / 2 : ℝ) * x - (1 / 8 : ℝ) * x ^ 2 + (1 / 16 : ℝ) * x ^ 3 =
        1 + (1 / 4 : ℝ) * x + (1 / 16 : ℝ) * x * (x - 1) ^ 2 + (3 / 16 : ℝ) * x := by ring
    nlinarith [mul_nonneg hx0 (sq_nonneg (x - 1))]
  · have h : (1 + (1 / 2 : ℝ) * x - (1 / 8 : ℝ) * x ^ 2 + (1 / 16 : ℝ) * x ^ 3) ^ 2 - (1 + x) =
        (1 / 256 : ℝ) * x ^ 4 * ((x - 2) ^ 2 + 16) := by ring
    have hpos : 0 ≤ (1 / 256 : ℝ) * x ^ 4 * ((x - 2) ^ 2 + 16) := by
      have h4 : 0 ≤ x ^ 4 := pow_nonneg hx0 4
      have hs : 0 ≤ (x - 2) ^ 2 + 16 := by nlinarith [sq_nonneg (x - 2)]
      nlinarith
    linarith

private lemma sqrt_one_add_ge_quart {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + (1 / 2 : ℝ) * x - (1 / 8 : ℝ) * x ^ 2 + (1 / 16 : ℝ) * x ^ 3 - (5 / 128 : ℝ) * x ^ 4 ≤
      Real.sqrt (1 + x) := by
  have h1 : 0 ≤ 1 + (1 / 2 : ℝ) * x - (1 / 8 : ℝ) * x ^ 2 + (1 / 16 : ℝ) * x ^ 3 - (5 / 128 : ℝ) * x ^ 4 := by
    have hx2 : x ^ 2 ≤ x := by nlinarith
    have hx4 : x ^ 4 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    nlinarith
  rw [Real.le_sqrt h1 (by linarith)]
  have h : (1 + x) - (1 + (1 / 2 : ℝ) * x - (1 / 8 : ℝ) * x ^ 2 + (1 / 16 : ℝ) * x ^ 3 - (5 / 128 : ℝ) * x ^ 4) ^ 2 =
      x ^ 5 * ((7 / 128 : ℝ) - (7 / 512 : ℝ) * x + (5 / 1024 : ℝ) * x ^ 2 - (25 / 16384 : ℝ) * x ^ 3) := by ring
  have h5 : 0 ≤ x ^ 5 := pow_nonneg hx0 5
  have hbr : 0 ≤ (7 / 128 : ℝ) - (7 / 512 : ℝ) * x + (5 / 1024 : ℝ) * x ^ 2 - (25 / 16384 : ℝ) * x ^ 3 := by
    have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg x]
  have hpos : 0 ≤ x ^ 5 * ((7 / 128 : ℝ) - (7 / 512 : ℝ) * x + (5 / 1024 : ℝ) * x ^ 2 - (25 / 16384 : ℝ) * x ^ 3) :=
    mul_nonneg h5 hbr
  linarith

/-! ### Helper Connecting `x ^ (1/2)` and `Real.sqrt x` -/

private lemma rpow_half_eq_sqrt {x : ℝ} : x ^ ((1 : ℝ) / 2) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]

private lemma rpow_neg_seven_halves_le {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    M ^ (-(7 / 2 : ℝ)) ≤ m ^ (-(7 / 2 : ℝ)) := by
  have h1 : m ^ (7 / 2 : ℝ) ≤ M ^ (7 / 2 : ℝ) := Real.rpow_le_rpow (le_of_lt hm) hmM (by norm_num)
  have hpos : 0 < m ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hm _
  rw [Real.rpow_neg (le_of_lt hm), Real.rpow_neg (le_of_lt (lt_of_lt_of_le hm hmM))]
  exact inv_anti₀ hpos h1

private lemma rpow_neg_seven_halves_eq {m : ℝ} (hm : 0 < m) :
    m ^ (-(7 / 2 : ℝ)) = Real.sqrt m * (m ^ 4)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast m 4, ← Real.rpow_neg (le_of_lt hm),
    ← Real.rpow_add hm]
  congr 1; norm_num

/-! ### Part 1: Exact Two-Sided PTE-4 Square-Root Theorems (`C₄ = 45/8`, ALL `m, L ≥ 1`) -/

/-- **EXACT `k = 4` PTE SQUARE-ROOT LOWER BOUND (`C₄ = 45/8`)**:
    For ALL `m ≥ 1`, ALL `L ≥ 1` (**zero restriction on `L`!**), and ANY integer PTE-4 pair in `[m, m + L]`:
      `(45 / 8) · (m + L)^(-7/2) ≤ |∑_{i=1}^4 √a_i - ∑_{j=1}^4 √b_j|`. -/
theorem k4_pte_exact_45_8 {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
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
    (45 / 8 : ℝ) * (((m + L : ℕ) : ℝ) ^ (-(7 / 2 : ℝ))) ≤
      |(Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4) -
       (Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4)| := by
  have h := rth_root_k4_pte_exact 2 (by omega) hm hL a1 a2 a3 a4 b1 b2 b3 b4
    ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hp1 hp2 hp3 hne
  have hc : (6 * ((2 : ℝ) - 1) * (2 * (2 : ℝ) - 1) * (3 * (2 : ℝ) - 1) / (2 : ℝ) ^ 4) = (45 / 8 : ℝ) := by norm_num
  have he : ((1 : ℝ) / (2 : ℝ) - 4) = -(7 / 2 : ℝ) := by norm_num
  rw [Nat.cast_ofNat, hc, he,
    rpow_half_eq_sqrt, rpow_half_eq_sqrt, rpow_half_eq_sqrt, rpow_half_eq_sqrt,
    rpow_half_eq_sqrt, rpow_half_eq_sqrt, rpow_half_eq_sqrt, rpow_half_eq_sqrt] at h
  exact h

/-- **SHARP MATCHING UPPER WITNESS (`C₄ = 45/8`, `L = 7`, ALL `m ≥ 1`)**:
    `{m, m+3, m+4, m+7}` vs `{m+1, m+1, m+6, m+6}` satisfies
      `(45/8) · (m + 7)^(-7/2) ≤ Δ ≤ (45/8) · m^(-7/2)`,
    proving that `C₄ = 45/8 = 5.625` is **EXACT**! -/
theorem k4_sqrt_upper_sharp_45_8 {m : ℕ} (hm : 1 ≤ m) :
    (45 / 8 : ℝ) * (((m + 7 : ℕ) : ℝ) ^ (-(7 / 2 : ℝ))) ≤
      (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) + 2 * Real.sqrt ((m + 6 : ℕ) : ℝ)) -
      (Real.sqrt (m : ℝ) + Real.sqrt ((m + 3 : ℕ) : ℝ) +
       Real.sqrt ((m + 4 : ℕ) : ℝ) + Real.sqrt ((m + 7 : ℕ) : ℝ)) ∧
    (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) + 2 * Real.sqrt ((m + 6 : ℕ) : ℝ)) -
      (Real.sqrt (m : ℝ) + Real.sqrt ((m + 3 : ℕ) : ℝ) +
       Real.sqrt ((m + 4 : ℕ) : ℝ) + Real.sqrt ((m + 7 : ℕ) : ℝ)) ≤
      (45 / 8 : ℝ) * ((m : ℝ) ^ (-(7 / 2 : ℝ))) := by
  have h := rth_root_k4_upper_sharp 2 (by omega) hm
  have hc : (6 * ((2 : ℝ) - 1) * (2 * (2 : ℝ) - 1) * (3 * (2 : ℝ) - 1) / (2 : ℝ) ^ 4) = (45 / 8 : ℝ) := by norm_num
  have he : ((1 : ℝ) / (2 : ℝ) - 4) = -(7 / 2 : ℝ) := by norm_num
  rw [Nat.cast_ofNat, hc, he,
    rpow_half_eq_sqrt, rpow_half_eq_sqrt, rpow_half_eq_sqrt,
    rpow_half_eq_sqrt, rpow_half_eq_sqrt, rpow_half_eq_sqrt] at h
  exact h

/-! ### Part 2: Parity / Small-`L` Helpers for Non-PTE Cases -/

private lemma p2_diff_even_of_p1_eq (u1 u2 u3 u4 v1 v2 v3 v4 : ℤ)
    (hp1 : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4) :
    (2 : ℤ) ∣ (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) := by
  have hsq : ∀ z : ℤ, (2 : ℤ) ∣ z ^ 2 - z := fun z => by
    have : z ^ 2 - z = z * (z - 1) := by ring
    rw [this]
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  have hsum : (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) =
      (u1 ^ 2 - u1) + (u2 ^ 2 - u2) + (u3 ^ 2 - u3) + (u4 ^ 2 - u4) -
      ((v1 ^ 2 - v1) + (v2 ^ 2 - v2) + (v3 ^ 2 - v3) + (v4 ^ 2 - v4)) := by
    linear_combination hp1
  rw [hsum]
  exact dvd_sub
    (dvd_add (dvd_add (dvd_add (hsq u1) (hsq u2)) (hsq u3)) (hsq u4))
    (dvd_add (dvd_add (dvd_add (hsq v1) (hsq v2)) (hsq v3)) (hsq v4))

private lemma p2_eq_of_L1 {u1 u2 u3 u4 v1 v2 v3 v4 : ℤ}
    (hu1 : 0 ≤ u1 ∧ u1 ≤ 1) (hu2 : 0 ≤ u2 ∧ u2 ≤ 1) (hu3 : 0 ≤ u3 ∧ u3 ≤ 1) (hu4 : 0 ≤ u4 ∧ u4 ≤ 1)
    (hv1 : 0 ≤ v1 ∧ v1 ≤ 1) (hv2 : 0 ≤ v2 ∧ v2 ≤ 1) (hv3 : 0 ≤ v3 ∧ v3 ≤ 1) (hv4 : 0 ≤ v4 ∧ v4 ≤ 1)
    (hp1 : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4) :
    u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 := by
  have hsq : ∀ z : ℤ, 0 ≤ z ∧ z ≤ 1 → z ^ 2 = z := fun z ⟨h0, h1⟩ => by
    have : z = 0 ∨ z = 1 := by omega
    rcases this with rfl | rfl <;> ring
  rw [hsq u1 hu1, hsq u2 hu2, hsq u3 hu3, hsq u4 hu4,
      hsq v1 hv1, hsq v2 hv2, hsq v3 hv3, hsq v4 hv4]
  exact hp1

private lemma sqrt_sum_eq_of_equal_quartic_moments (a1 a2 a3 a4 b1 b2 b3 b4 : ℤ)
    (hp1 : a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)
    (hp3 : a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 = b1 ^ 3 + b2 ^ 3 + b3 ^ 3 + b4 ^ 3)
    (he4 : a1 * a2 * a3 * a4 = b1 * b2 * b3 * b4) :
    Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4 =
      Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4 := by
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
    have h1 : p1 = q1 := by rcases hq1_in with h | h | h | h <;> rcases hp1_in with h' | h' | h' | h' <;> omega
    subst h1
    have hpol3 : ∀ t : ℤ, (t - p2) * (t - p3) * (t - p4) = (t - q2) * (t - q3) * (t - q4) := by
      intro t
      by_cases ht : t = p1
      · have hA := hpol (p1 + 1); have hB := hpol (p1 + 2); have hC := hpol (p1 + 3)
        have c1 : (p1 + 1 - p2) * (p1 + 1 - p3) * (p1 + 1 - p4) = (p1 + 1 - q2) * (p1 + 1 - q3) * (p1 + 1 - q4) := by
          have : (p1 + 1 - p1) = 1 := by ring
          linarith
        have c2 : (p1 + 2 - p2) * (p1 + 2 - p3) * (p1 + 2 - p4) = (p1 + 2 - q2) * (p1 + 2 - q3) * (p1 + 2 - q4) := by
          have : (p1 + 2 - p1) = 2 := by ring
          linarith
        have c3 : (p1 + 3 - p2) * (p1 + 3 - p3) * (p1 + 3 - p4) = (p1 + 3 - q2) * (p1 + 3 - q3) * (p1 + 3 - q4) := by
          have : (p1 + 3 - p1) = 3 := by ring
          linarith
        subst ht; linear_combination 3 * c1 - 3 * c2 + c3
      · have hne0 : t - p1 ≠ 0 := sub_ne_zero.mpr ht
        have hfac : (t - p1) * ((t - p2) * (t - p3) * (t - p4) - (t - q2) * (t - q3) * (t - q4)) = 0 := by linarith [hpol t]
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact absurd h0 hne0
        · linarith
    have hroot3 : ∀ r s2 s3 s4 : ℤ, (r - s2) * (r - s3) * (r - s4) = 0 → r = s2 ∨ r = s3 ∨ r = s4 := by
      intro r s2 s3 s4 h
      rcases mul_eq_zero.mp h with h23 | h4
      · rcases mul_eq_zero.mp h23 with h2 | h3
        · exact Or.inl (sub_eq_zero.mp h2)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h4))
    have hq2_in := hroot3 q2 p2 p3 p4 (by rw [hpol3 q2]; ring)
    have hp2_in := hroot3 p2 q2 q3 q4 (by rw [← hpol3 p2]; ring)
    have h2 : p2 = q2 := by rcases hq2_in with h | h | h <;> rcases hp2_in with h' | h' | h' <;> omega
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
        have hfac : (t - p2) * ((t - p3) * (t - p4) - (t - q3) * (t - q4)) = 0 := by linarith [hpol3 t]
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
      (∀ f : ℤ → ℝ, f s1 + f s2 + f s3 + f s4 = f z1 + f z2 + f z3 + f z4) ∧
      (∀ t : ℤ, (t - s1) * (t - s2) * (t - s3) * (t - s4) = (t - z1) * (t - z2) * (t - z3) * (t - z4)) := by
    intro z1 z2 z3 z4
    have hsort3 : ∃ c1 c2 c3 : ℤ, c1 ≤ c2 ∧ c2 ≤ c3 ∧
        (∀ f : ℤ → ℝ, f c1 + f c2 + f c3 = f z1 + f z2 + f z3) ∧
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
    rcases hsort3 with ⟨c1, c2, c3, h12, h23, hf3, hp3⟩
    by_cases h41 : z4 ≤ c1
    · exact ⟨z4, c1, c2, c3, h41, h12, h23, fun f => by linarith [hf3 f],
        fun t => by linear_combination (t - z4) * hp3 t⟩
    · by_cases h42 : z4 ≤ c2
      · exact ⟨c1, z4, c2, c3, le_of_not_ge h41, h42, h23, fun f => by linarith [hf3 f],
          fun t => by linear_combination (t - z4) * hp3 t⟩
      · by_cases h43 : z4 ≤ c3
        · exact ⟨c1, c2, z4, c3, h12, le_of_not_ge h42, h43, fun f => by linarith [hf3 f],
            fun t => by linear_combination (t - z4) * hp3 t⟩
        · exact ⟨c1, c2, c3, z4, h12, h23, le_of_not_ge h43, fun f => by linarith [hf3 f],
            fun t => by linear_combination (t - z4) * hp3 t⟩
  rcases hsort4 a1 a2 a3 a4 with ⟨p1, p2, p3, p4, hp12, hp23, hp34, hfa, hpa⟩
  rcases hsort4 b1 b2 b3 b4 with ⟨q1, q2, q3, q4, hq12, hq23, hq34, hfb, hpb⟩
  have hpol_int : ∀ t : ℤ, (t - p1) * (t - p2) * (t - p3) * (t - p4) =
      (t - q1) * (t - q2) * (t - q3) * (t - q4) := fun t => by rw [hpa t, hpb t, hpoly t]
  rcases hsorted_eq p1 p2 p3 p4 q1 q2 q3 q4 hp12 hp23 hp34 hq12 hq23 hq34 hpol_int with ⟨rfl, rfl, rfl, rfl⟩
  linarith [hfa (fun z => Real.sqrt (z : ℝ)), hfb (fun z => Real.sqrt (z : ℝ))]

/-! ### Part 3: Full Uniform `k = 4` Narrow-Window Theorem (`C₄ = 45/8`, `L ≤ m^(1/4)`) -/

set_option maxHeartbeats 400000 in
/-- **MAIN UNIFORM `k = 4` NARROW-WINDOW THEOREM (`C₄ = 45/8`)**:
    For ALL `m ≥ 26`, ALL `L ≥ 1` with `L^4 ≤ m`, and ALL integer 4-tuples
    `a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄ ∈ [m, m + L]` whose square-root sums differ:
      `(45 / 8) · (m + L)^(-7/2) ≤ |∑_{i=1}^4 √a_i - ∑_{j=1}^4 √b_j|`.

    Unifies all four algebraic regimes:
    - Case A (`p₁ ≠`): `|Δp₁| ≥ 1`, leading `(1/2) m^(-1/2)` beats `L^2 m^(-3/2)` remainder.
    - Case B (`p₁ =, p₂ ≠`): `2 ∣ Δp₂` & `L ≥ 2`, leading `(1/4) m^(-3/2)` beats `L^3 m^(-5/2)` remainder.
    - Case C (`p₁ =, p₂ =, p₃ ≠`): `6 ∣ Δp₃`, leading `(3/8) m^(-5/2)` beats `(5/32) L^4 m^(-7/2)` remainder,
      leaving `(7/32) m^(-5/2) ≥ (45/8) m^(-7/2)` for all `m ≥ 26`!
    - Case D (PTE-4): `36 ∣ Δe₄` + quartic interlacing + pure Rolle 4-concavity gives exact `(45/8)(m+L)^(-7/2)`! -/
theorem k4_narrow_window_exact_45_8 {m L : ℕ} (hm : 26 ≤ m) (hL : 1 ≤ L) (hwin : L ^ 4 ≤ m)
    (a1 a2 a3 a4 b1 b2 b3 b4 : ℤ)
    (ha1 : (m : ℤ) ≤ a1) (ha1' : a1 ≤ (m + L : ℕ))
    (ha2 : (m : ℤ) ≤ a2) (ha2' : a2 ≤ (m + L : ℕ))
    (ha3 : (m : ℤ) ≤ a3) (ha3' : a3 ≤ (m + L : ℕ))
    (ha4 : (m : ℤ) ≤ a4) (ha4' : a4 ≤ (m + L : ℕ))
    (hb1 : (m : ℤ) ≤ b1) (hb1' : b1 ≤ (m + L : ℕ))
    (hb2 : (m : ℤ) ≤ b2) (hb2' : b2 ≤ (m + L : ℕ))
    (hb3 : (m : ℤ) ≤ b3) (hb3' : b3 ≤ (m + L : ℕ))
    (hb4 : (m : ℤ) ≤ b4) (hb4' : b4 ≤ (m + L : ℕ))
    (hsum_ne : Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4 ≠
               Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4) :
    (45 / 8 : ℝ) * (((m + L : ℕ) : ℝ) ^ (-(7 / 2 : ℝ))) ≤
      |(Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4) -
       (Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4)| := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge26 : (26 : ℝ) ≤ m := by exact_mod_cast hm
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hwin_r : (L : ℝ) ^ 4 ≤ m := by exact_mod_cast hwin
  have hL_le_m : (L : ℝ) ≤ m := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have : (L : ℝ) ≤ (L : ℝ) ^ 4 := by nlinarith [sq_nonneg ((L : ℝ) - 1)]
    linarith
  -- Shifted coordinates `u_i = a_i - m ∈ [0, L]` and `v_j = b_j - m ∈ [0, L]`
  let u1 : ℤ := a1 - m; let u2 : ℤ := a2 - m; let u3 : ℤ := a3 - m; let u4 : ℤ := a4 - m
  let v1 : ℤ := b1 - m; let v2 : ℤ := b2 - m; let v3 : ℤ := b3 - m; let v4 : ℤ := b4 - m
  have hu1 : 0 ≤ u1 ∧ u1 ≤ L := by dsimp [u1]; omega
  have hu2 : 0 ≤ u2 ∧ u2 ≤ L := by dsimp [u2]; omega
  have hu3 : 0 ≤ u3 ∧ u3 ≤ L := by dsimp [u3]; omega
  have hu4 : 0 ≤ u4 ∧ u4 ≤ L := by dsimp [u4]; omega
  have hv1 : 0 ≤ v1 ∧ v1 ≤ L := by dsimp [v1]; omega
  have hv2 : 0 ≤ v2 ∧ v2 ≤ L := by dsimp [v2]; omega
  have hv3 : 0 ≤ v3 ∧ v3 ≤ L := by dsimp [v3]; omega
  have hv4 : 0 ≤ v4 ∧ v4 ≤ L := by dsimp [v4]; omega
  -- Normalized ratios `x_i = u_i / m ∈ [0, L / m] ⊆ [0, 1]`
  let x1 : ℝ := (u1 : ℝ) / m; let x2 : ℝ := (u2 : ℝ) / m; let x3 : ℝ := (u3 : ℝ) / m; let x4 : ℝ := (u4 : ℝ) / m
  let y1 : ℝ := (v1 : ℝ) / m; let y2 : ℝ := (v2 : ℝ) / m; let y3 : ℝ := (v3 : ℝ) / m; let y4 : ℝ := (v4 : ℝ) / m
  have hratio : ∀ (z : ℤ), 0 ≤ z ∧ z ≤ L →
      0 ≤ (z : ℝ) / m ∧ (z : ℝ) / m ≤ (L : ℝ) / m ∧ (z : ℝ) / m ≤ 1 := by
    intro z ⟨h0, h1⟩
    have hz0 : (0 : ℝ) ≤ z := by exact_mod_cast h0
    have hzL : (z : ℝ) ≤ L := by exact_mod_cast h1
    refine ⟨div_nonneg hz0 (le_of_lt hm_pos),
      div_le_div_of_nonneg_right hzL (le_of_lt hm_pos),
      (div_le_one hm_pos).mpr (le_trans hzL hL_le_m)⟩
  have hx1 := hratio u1 hu1; have hx2 := hratio u2 hu2; have hx3 := hratio u3 hu3; have hx4 := hratio u4 hu4
  have hy1 := hratio v1 hv1; have hy2 := hratio v2 hv2; have hy3 := hratio v3 hv3; have hy4 := hratio v4 hv4
  have hsqrt_eq : ∀ (a : ℤ), (m : ℤ) ≤ a →
      Real.sqrt (a : ℝ) = Real.sqrt m * Real.sqrt (1 + ((a - (m : ℤ) : ℤ) : ℝ) / m) := by
    intro a ha
    have h1 : (a : ℝ) = (m : ℝ) * (1 + ((a - (m : ℤ) : ℤ) : ℝ) / m) := by
      push_cast; field_simp [ne_of_gt hm_pos]; ring
    rw [h1, Real.sqrt_mul (le_of_lt hm_pos)]
  have hDelta : (Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4) -
      (Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4) =
      Real.sqrt m *
        ((Real.sqrt (1 + x1) + Real.sqrt (1 + x2) + Real.sqrt (1 + x3) + Real.sqrt (1 + x4)) -
         (Real.sqrt (1 + y1) + Real.sqrt (1 + y2) + Real.sqrt (1 + y3) + Real.sqrt (1 + y4))) := by
    rw [hsqrt_eq a1 ha1, hsqrt_eq a2 ha2, hsqrt_eq a3 ha3, hsqrt_eq a4 ha4,
        hsqrt_eq b1 hb1, hsqrt_eq b2 hb2, hsqrt_eq b3 hb3, hsqrt_eq b4 hb4]
    dsimp only [x1, x2, x3, x4, y1, y2, y3, y4, u1, u2, u3, u4, v1, v2, v3, v4]; ring
  have htarget_le : (45 / 8 : ℝ) * (((m + L : ℕ) : ℝ) ^ (-(7 / 2 : ℝ))) ≤
      (45 / 8 : ℝ) * (Real.sqrt m * ((m : ℝ) ^ 4)⁻¹) := by
    rw [← rpow_neg_seven_halves_eq hm_pos]
    have hm_le : (m : ℝ) ≤ ((m + L : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + L)
    exact mul_le_mul_of_nonneg_left (rpow_neg_seven_halves_le hm_pos hm_le) (by norm_num)
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  -- Case split on `p₁, p₂, p₃` of shifted tuples `(u, v)`
  by_cases hp1 : u1 + u2 + u3 + u4 = v1 + v2 + v3 + v4
  · by_cases hp2 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2
    · by_cases hp3 : u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3 = v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3
      · -- **CASE D: PTE-4 (`p₁, p₂, p₃` all equal!)**
        have hap1 : a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4 := by dsimp [u1, u2, u3, u4, v1, v2, v3, v4] at hp1; linarith
        have hap2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 := by
          dsimp [u1, u2, u3, u4, v1, v2, v3, v4] at hp1 hp2
          linear_combination hp2 + 2 * (m : ℤ) * hp1
        have hap3 : a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 = b1 ^ 3 + b2 ^ 3 + b3 ^ 3 + b4 ^ 3 := by
          dsimp [u1, u2, u3, u4, v1, v2, v3, v4] at hp1 hp2 hp3
          linear_combination hp3 + 3 * (m : ℤ) * hp2 + 3 * (m : ℤ) ^ 2 * hp1
        have hne4 : a1 * a2 * a3 * a4 ≠ b1 * b2 * b3 * b4 := fun heq =>
          hsum_ne (sqrt_sum_eq_of_equal_quartic_moments a1 a2 a3 a4 b1 b2 b3 b4 hap1 hap2 hap3 heq)
        exact k4_pte_exact_45_8 (by omega) hL a1 a2 a3 a4 b1 b2 b3 b4
          (by exact_mod_cast ha1) (by exact_mod_cast ha1') (by exact_mod_cast ha2) (by exact_mod_cast ha2')
          (by exact_mod_cast ha3) (by exact_mod_cast ha3') (by exact_mod_cast ha4) (by exact_mod_cast ha4')
          (by exact_mod_cast hb1) (by exact_mod_cast hb1') (by exact_mod_cast hb2) (by exact_mod_cast hb2')
          (by exact_mod_cast hb3) (by exact_mod_cast hb3') (by exact_mod_cast hb4) (by exact_mod_cast hb4')
          hap1 hap2 hap3 hne4
      · -- **CASE C: `p₁ =, p₂ =, p₃ ≠` (`6 ∣ Δp₃`, so `|Δp₃| ≥ 6`!)**
        have hdvd6 := pte4_p3_diff_dvd_six v1 v2 v3 v4 u1 u2 u3 u4 hp1.symm
        have hge6 : (6 : ℝ) ≤ |(((u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3) - (v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) : ℤ) : ℝ)| := by
          rcases hdvd6 with ⟨q, hq⟩
          have hqne : q ≠ 0 := by intro h0; subst h0; omega
          have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
          have h6 : (6 : ℤ) ≤ |(u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3) - (v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3)| := by
            rw [hq, abs_mul]; norm_num; omega
          exact_mod_cast h6
        have hsum_x1 : x1 + x2 + x3 + x4 = y1 + y2 + y3 + y4 := by
          dsimp only [x1, x2, x3, x4, y1, y2, y3, y4]
          have : (u1 : ℝ) + u2 + u3 + u4 = v1 + v2 + v3 + v4 := by exact_mod_cast hp1
          field_simp [ne_of_gt hm_pos]; linarith
        have hsum_x2 : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 = y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 := by
          dsimp only [x1, x2, x3, x4, y1, y2, y3, y4]
          have : (u1 : ℝ) ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 := by exact_mod_cast hp2
          field_simp [ne_of_gt hm_pos]; linarith
        have hS3 : |(x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3) - (y1 ^ 3 + y2 ^ 3 + y3 ^ 3 + y4 ^ 3)| ≥
            6 * ((m : ℝ) ^ 3)⁻¹ := by
          have heq : (x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3) - (y1 ^ 3 + y2 ^ 3 + y3 ^ 3 + y4 ^ 3) =
              (((u1 ^ 3 + u2 ^ 3 + u3 ^ 3 + u4 ^ 3) - (v1 ^ 3 + v2 ^ 3 + v3 ^ 3 + v4 ^ 3) : ℤ) : ℝ) * ((m : ℝ) ^ 3)⁻¹ := by
            dsimp only [x1, x2, x3, x4, y1, y2, y3, y4]; push_cast; field_simp [ne_of_gt hm_pos]
          rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hm_pos 3))]
          exact mul_le_mul_of_nonneg_right hge6 (le_of_lt (inv_pos.mpr (pow_pos hm_pos 3)))
        -- For each `t ∈ [0, L/m]`, `√(1+t) = (1 + t/2 - t²/8 + t³/16) - r(t)` with `0 ≤ r(t) ≤ (5/128) (L/m)⁴`
        have herr : ∀ t : ℝ, 0 ≤ t → t ≤ (L : ℝ) / m → t ≤ 1 →
            0 ≤ (1 + (1 / 2 : ℝ) * t - (1 / 8 : ℝ) * t ^ 2 + (1 / 16 : ℝ) * t ^ 3) - Real.sqrt (1 + t) ∧
            (1 + (1 / 2 : ℝ) * t - (1 / 8 : ℝ) * t ^ 2 + (1 / 16 : ℝ) * t ^ 3) - Real.sqrt (1 + t) ≤
              (5 / 128 : ℝ) * ((L : ℝ) / m) ^ 4 := by
          intro t h0 hLm h1
          have hup := sqrt_one_add_le_cub h0
          have hlo := sqrt_one_add_ge_quart h0 h1
          have hpow : t ^ 4 ≤ ((L : ℝ) / m) ^ 4 := pow_le_pow_left₀ h0 hLm 4
          exact ⟨by linarith, by linarith⟩
        have ex1 := herr x1 hx1.1 hx1.2.1 hx1.2.2; have ex2 := herr x2 hx2.1 hx2.2.1 hx2.2.2
        have ex3 := herr x3 hx3.1 hx3.2.1 hx3.2.2; have ex4 := herr x4 hx4.1 hx4.2.1 hx4.2.2
        have ey1 := herr y1 hy1.1 hy1.2.1 hy1.2.2; have ey2 := herr y2 hy2.1 hy2.2.1 hy2.2.2
        have ey3 := herr y3 hy3.1 hy3.2.1 hy3.2.2; have ey4 := herr y4 hy4.1 hy4.2.1 hy4.2.2
        -- Sum of 4 errors in `[0, (5/32)(L/m)⁴]`, so difference has abs ≤ `(5/32)(L/m)⁴`!
        let P3 := (1 / 16 : ℝ) * ((x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3) - (y1 ^ 3 + y2 ^ 3 + y3 ^ 3 + y4 ^ 3))
        let D := (Real.sqrt (1 + x1) + Real.sqrt (1 + x2) + Real.sqrt (1 + x3) + Real.sqrt (1 + x4)) -
                 (Real.sqrt (1 + y1) + Real.sqrt (1 + y2) + Real.sqrt (1 + y3) + Real.sqrt (1 + y4))
        have hDP : |D - P3| ≤ (5 / 32 : ℝ) * ((L : ℝ) / m) ^ 4 := by
          rw [abs_le]
          constructor <;> dsimp only [D, P3] <;>
            linarith only [hsum_x1, hsum_x2, ex1.1, ex1.2, ex2.1, ex2.2, ex3.1, ex3.2, ex4.1, ex4.2,
              ey1.1, ey1.2, ey2.1, ey2.2, ey3.1, ey3.2, ey4.1, ey4.2]
        have hLm4 : ((L : ℝ) / m) ^ 4 ≤ ((m : ℝ) ^ 3)⁻¹ := by
          rw [div_pow, div_le_iff₀ (pow_pos hm_pos 4)]
          have heq : ((m : ℝ) ^ 3)⁻¹ * (m : ℝ) ^ 4 = m := by field_simp [ne_of_gt hm_pos]
          linarith only [hwin_r, heq]
        have hP3_lb : (3 / 8 : ℝ) * ((m : ℝ) ^ 3)⁻¹ ≤ |P3| := by
          dsimp only [P3]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; linarith only [hS3]
        have hD_lb : (7 / 32 : ℝ) * ((m : ℝ) ^ 3)⁻¹ ≤ |D| := by
          have htri : |P3| - |D - P3| ≤ |D| := by
            have h0 := abs_sub_abs_le_abs_sub P3 D
            rw [abs_sub_comm P3 D] at h0; linarith only [h0]
          linarith only [htri, hP3_lb, hDP, hLm4]
        have hfin : (45 / 8 : ℝ) * (Real.sqrt m * ((m : ℝ) ^ 4)⁻¹) ≤ Real.sqrt m * |D| := by
          have h1 : (45 / 8 : ℝ) * ((m : ℝ) ^ 4)⁻¹ ≤ (7 / 32 : ℝ) * ((m : ℝ) ^ 3)⁻¹ := by
            have hm4_pos : (0 : ℝ) < (m : ℝ) ^ 4 := pow_pos hm_pos 4
            have heq : (7 / 32 : ℝ) * ((m : ℝ) ^ 3)⁻¹ - (45 / 8 : ℝ) * ((m : ℝ) ^ 4)⁻¹ =
                ((7 * (m : ℝ) - 180) / 32) * ((m : ℝ) ^ 4)⁻¹ := by field_simp [ne_of_gt hm_pos]; ring
            have hnn : 0 ≤ ((7 * (m : ℝ) - 180) / 32) * ((m : ℝ) ^ 4)⁻¹ :=
              mul_nonneg (by linarith only [hm_ge26]) (le_of_lt (inv_pos.mpr hm4_pos))
            linarith only [heq, hnn]
          have h2 : (45 / 8 : ℝ) * ((m : ℝ) ^ 4)⁻¹ ≤ |D| := le_trans h1 hD_lb
          have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hsm_pos)
          linarith only [h3]
        rw [hDelta, abs_mul, abs_of_pos hsm_pos]
        exact le_trans htarget_le hfin
    · -- **CASE B: `p₁ =, p₂ ≠` (`2 ∣ Δp₂`, so `|Δp₂| ≥ 2` and `L ≥ 2`!)**
      have hL2 : 2 ≤ L := by
        by_contra hlt
        have hL1 : L = 1 := by omega
        subst hL1
        exact hp2 (p2_eq_of_L1 hu1 hu2 hu3 hu4 hv1 hv2 hv3 hv4 hp1)
      have hdvd2 := p2_diff_even_of_p1_eq u1 u2 u3 u4 v1 v2 v3 v4 hp1
      have hge2 : (2 : ℝ) ≤ |(((u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) : ℤ) : ℝ)| := by
        rcases hdvd2 with ⟨q, hq⟩
        have hqne : q ≠ 0 := by intro h0; subst h0; omega
        have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
        have h2 : (2 : ℤ) ≤ |(u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2)| := by
          rw [hq, abs_mul]; norm_num; omega
        exact_mod_cast h2
      have hsum_x1 : x1 + x2 + x3 + x4 = y1 + y2 + y3 + y4 := by
        dsimp only [x1, x2, x3, x4, y1, y2, y3, y4]
        have : (u1 : ℝ) + u2 + u3 + u4 = v1 + v2 + v3 + v4 := by exact_mod_cast hp1
        field_simp [ne_of_gt hm_pos]; linarith
      have hS2 : |(x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) - (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2)| ≥
          2 * ((m : ℝ) ^ 2)⁻¹ := by
        have heq : (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) - (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) =
            (((u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) - (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) : ℤ) : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
          dsimp only [x1, x2, x3, x4, y1, y2, y3, y4]; push_cast; field_simp [ne_of_gt hm_pos]
        rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hm_pos 2))]
        exact mul_le_mul_of_nonneg_right hge2 (le_of_lt (inv_pos.mpr (pow_pos hm_pos 2)))
      have herr : ∀ t : ℝ, 0 ≤ t → t ≤ (L : ℝ) / m → t ≤ 1 →
          0 ≤ Real.sqrt (1 + t) - (1 + (1 / 2 : ℝ) * t - (1 / 8 : ℝ) * t ^ 2) ∧
          Real.sqrt (1 + t) - (1 + (1 / 2 : ℝ) * t - (1 / 8 : ℝ) * t ^ 2) ≤
            (1 / 16 : ℝ) * ((L : ℝ) / m) ^ 3 := by
        intro t h0 hLm h1
        have hlo := sqrt_one_add_ge_quad h0 h1
        have hup := sqrt_one_add_le_cub h0
        have hpow : t ^ 3 ≤ ((L : ℝ) / m) ^ 3 := pow_le_pow_left₀ h0 hLm 3
        exact ⟨by linarith, by linarith⟩
      have ex1 := herr x1 hx1.1 hx1.2.1 hx1.2.2; have ex2 := herr x2 hx2.1 hx2.2.1 hx2.2.2
      have ex3 := herr x3 hx3.1 hx3.2.1 hx3.2.2; have ex4 := herr x4 hx4.1 hx4.2.1 hx4.2.2
      have ey1 := herr y1 hy1.1 hy1.2.1 hy1.2.2; have ey2 := herr y2 hy2.1 hy2.2.1 hy2.2.2
      have ey3 := herr y3 hy3.1 hy3.2.1 hy3.2.2; have ey4 := herr y4 hy4.1 hy4.2.1 hy4.2.2
      let P2 := -(1 / 8 : ℝ) * ((x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) - (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2))
      let D := (Real.sqrt (1 + x1) + Real.sqrt (1 + x2) + Real.sqrt (1 + x3) + Real.sqrt (1 + x4)) -
               (Real.sqrt (1 + y1) + Real.sqrt (1 + y2) + Real.sqrt (1 + y3) + Real.sqrt (1 + y4))
      have hDP : |D - P2| ≤ (1 / 4 : ℝ) * ((L : ℝ) / m) ^ 3 := by
        rw [abs_le]
        constructor <;> dsimp only [D, P2] <;>
          linarith only [hsum_x1, ex1.1, ex1.2, ex2.1, ex2.2, ex3.1, ex3.2, ex4.1, ex4.2,
            ey1.1, ey1.2, ey2.1, ey2.2, ey3.1, ey3.2, ey4.1, ey4.2]
      -- Since `L ≥ 2` and `L^4 ≤ m`, `L^3 ≤ m / 2`, so `(L/m)^3 ≤ (1/2) m^(-2)`!
      have hLm3 : ((L : ℝ) / m) ^ 3 ≤ (1 / 2 : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
        have hL2r : (2 : ℝ) ≤ L := by exact_mod_cast hL2
        have hL3 : (L : ℝ) ^ 3 * 2 ≤ m := by
          have h3 : 0 ≤ (L : ℝ) ^ 3 := pow_nonneg (le_of_lt hL_pos) 3
          have hmul : (L : ℝ) ^ 3 * 2 ≤ (L : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_left hL2r h3
          have hpow : (L : ℝ) ^ 3 * L = (L : ℝ) ^ 4 := by ring
          linarith only [hmul, hpow, hwin_r]
        rw [div_pow, div_le_iff₀ (pow_pos hm_pos 3)]
        have heq : (1 / 2 : ℝ) * ((m : ℝ) ^ 2)⁻¹ * (m : ℝ) ^ 3 = m / 2 := by field_simp [ne_of_gt hm_pos]
        linarith only [hL3, heq]
      have hP2_lb : (1 / 4 : ℝ) * ((m : ℝ) ^ 2)⁻¹ ≤ |P2| := by
        dsimp only [P2]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [hS2]
      have hD_lb : (1 / 8 : ℝ) * ((m : ℝ) ^ 2)⁻¹ ≤ |D| := by
        have htri : |P2| - |D - P2| ≤ |D| := by
          have h0 := abs_sub_abs_le_abs_sub P2 D
          rw [abs_sub_comm P2 D] at h0; linarith only [h0]
        linarith only [htri, hP2_lb, hDP, hLm3]
      have hfin : (45 / 8 : ℝ) * (Real.sqrt m * ((m : ℝ) ^ 4)⁻¹) ≤ Real.sqrt m * |D| := by
        have h1 : (45 / 8 : ℝ) * ((m : ℝ) ^ 4)⁻¹ ≤ (1 / 8 : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
          have hm4_pos : (0 : ℝ) < (m : ℝ) ^ 4 := pow_pos hm_pos 4
          have heq : (1 / 8 : ℝ) * ((m : ℝ) ^ 2)⁻¹ - (45 / 8 : ℝ) * ((m : ℝ) ^ 4)⁻¹ =
              (((m : ℝ) ^ 2 - 45) / 8) * ((m : ℝ) ^ 4)⁻¹ := by field_simp [ne_of_gt hm_pos]
          have hnn : 0 ≤ (((m : ℝ) ^ 2 - 45) / 8) * ((m : ℝ) ^ 4)⁻¹ := by
            have hm2 : (26 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hm_ge26 2
            exact mul_nonneg (by linarith only [hm2]) (le_of_lt (inv_pos.mpr hm4_pos))
          linarith only [heq, hnn]
        have h2 : (45 / 8 : ℝ) * ((m : ℝ) ^ 4)⁻¹ ≤ |D| := le_trans h1 hD_lb
        have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hsm_pos)
        linarith only [h3]
      rw [hDelta, abs_mul, abs_of_pos hsm_pos]
      exact le_trans htarget_le hfin
  · -- **CASE A: `p₁ ≠` (`|Δp₁| ≥ 1`!)**
    have hge1 : (1 : ℝ) ≤ |(((u1 + u2 + u3 + u4) - (v1 + v2 + v3 + v4) : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |(u1 + u2 + u3 + u4) - (v1 + v2 + v3 + v4)| := Int.one_le_abs (sub_ne_zero.mpr hp1)
      exact_mod_cast this
    have hS1 : |(x1 + x2 + x3 + x4) - (y1 + y2 + y3 + y4)| ≥ (m : ℝ)⁻¹ := by
      have heq : (x1 + x2 + x3 + x4) - (y1 + y2 + y3 + y4) =
          (((u1 + u2 + u3 + u4) - (v1 + v2 + v3 + v4) : ℤ) : ℝ) * (m : ℝ)⁻¹ := by
        dsimp only [x1, x2, x3, x4, y1, y2, y3, y4]; push_cast; field_simp [ne_of_gt hm_pos]
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
      have := mul_le_mul_of_nonneg_right hge1 (le_of_lt (inv_pos.mpr hm_pos))
      linarith
    have herr : ∀ t : ℝ, 0 ≤ t → t ≤ (L : ℝ) / m → t ≤ 1 →
        0 ≤ (1 + (1 / 2 : ℝ) * t) - Real.sqrt (1 + t) ∧
        (1 + (1 / 2 : ℝ) * t) - Real.sqrt (1 + t) ≤ (1 / 8 : ℝ) * ((L : ℝ) / m) ^ 2 := by
      intro t h0 hLm h1
      have hup := sqrt_one_add_le_lin h0
      have hlo := sqrt_one_add_ge_quad h0 h1
      have hpow : t ^ 2 ≤ ((L : ℝ) / m) ^ 2 := pow_le_pow_left₀ h0 hLm 2
      exact ⟨by linarith, by linarith⟩
    have ex1 := herr x1 hx1.1 hx1.2.1 hx1.2.2; have ex2 := herr x2 hx2.1 hx2.2.1 hx2.2.2
    have ex3 := herr x3 hx3.1 hx3.2.1 hx3.2.2; have ex4 := herr x4 hx4.1 hx4.2.1 hx4.2.2
    have ey1 := herr y1 hy1.1 hy1.2.1 hy1.2.2; have ey2 := herr y2 hy2.1 hy2.2.1 hy2.2.2
    have ey3 := herr y3 hy3.1 hy3.2.1 hy3.2.2; have ey4 := herr y4 hy4.1 hy4.2.1 hy4.2.2
    let P1 := (1 / 2 : ℝ) * ((x1 + x2 + x3 + x4) - (y1 + y2 + y3 + y4))
    let D := (Real.sqrt (1 + x1) + Real.sqrt (1 + x2) + Real.sqrt (1 + x3) + Real.sqrt (1 + x4)) -
             (Real.sqrt (1 + y1) + Real.sqrt (1 + y2) + Real.sqrt (1 + y3) + Real.sqrt (1 + y4))
    have hDP : |D - P1| ≤ (1 / 2 : ℝ) * ((L : ℝ) / m) ^ 2 := by
      rw [abs_le]
      constructor <;> dsimp only [D, P1] <;>
        linarith only [ex1.1, ex1.2, ex2.1, ex2.2, ex3.1, ex3.2, ex4.1, ex4.2,
          ey1.1, ey1.2, ey2.1, ey2.2, ey3.1, ey3.2, ey4.1, ey4.2]
    -- Since `L^4 ≤ m` and `m ≥ 26`, `L^2 ≤ m / 4`, so `(L/m)^2 ≤ (1/4) m⁻¹`!
    have hLm2 : ((L : ℝ) / m) ^ 2 ≤ (1 / 4 : ℝ) * (m : ℝ)⁻¹ := by
      have hL2m : (L : ℝ) ^ 2 * 4 ≤ m := by
        have hsq : ((L : ℝ) ^ 2 * 4) ^ 2 ≤ (m : ℝ) ^ 2 := by
          have h1 : ((L : ℝ) ^ 2 * 4) ^ 2 = 16 * (L : ℝ) ^ 4 := by ring
          have h2 : 16 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
            have hm16 := mul_le_mul_of_nonneg_right (by linarith only [hm_ge26] : (16 : ℝ) ≤ m) (le_of_lt hm_pos)
            have hmsq : (m : ℝ) * m = (m : ℝ) ^ 2 := by ring
            linarith only [hm16, hmsq]
          linarith only [h1, h2, hwin_r]
        exact le_of_sq_le_sq hsq (le_of_lt hm_pos)
      rw [div_pow, div_le_iff₀ (pow_pos hm_pos 2)]
      have heq : (1 / 4 : ℝ) * (m : ℝ)⁻¹ * (m : ℝ) ^ 2 = m / 4 := by field_simp [ne_of_gt hm_pos]
      linarith only [hL2m, heq]
    have hP1_lb : (1 / 2 : ℝ) * (m : ℝ)⁻¹ ≤ |P1| := by
      dsimp only [P1]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hS1]
    have hD_lb : (3 / 8 : ℝ) * (m : ℝ)⁻¹ ≤ |D| := by
      have htri : |P1| - |D - P1| ≤ |D| := by
        have h0 := abs_sub_abs_le_abs_sub P1 D
        rw [abs_sub_comm P1 D] at h0; linarith only [h0]
      linarith only [htri, hP1_lb, hDP, hLm2]
    have hfin : (45 / 8 : ℝ) * (Real.sqrt m * ((m : ℝ) ^ 4)⁻¹) ≤ Real.sqrt m * |D| := by
      have h1 : (45 / 8 : ℝ) * ((m : ℝ) ^ 4)⁻¹ ≤ (3 / 8 : ℝ) * (m : ℝ)⁻¹ := by
        have hm4_pos : (0 : ℝ) < (m : ℝ) ^ 4 := pow_pos hm_pos 4
        have heq : (3 / 8 : ℝ) * (m : ℝ)⁻¹ - (45 / 8 : ℝ) * ((m : ℝ) ^ 4)⁻¹ =
            ((3 * (m : ℝ) ^ 3 - 45) / 8) * ((m : ℝ) ^ 4)⁻¹ := by field_simp [ne_of_gt hm_pos]
        have hnn : 0 ≤ ((3 * (m : ℝ) ^ 3 - 45) / 8) * ((m : ℝ) ^ 4)⁻¹ := by
          have hm3 : (26 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hm_ge26 3
          exact mul_nonneg (by linarith only [hm3]) (le_of_lt (inv_pos.mpr hm4_pos))
        linarith only [heq, hnn]
      have h2 : (45 / 8 : ℝ) * ((m : ℝ) ^ 4)⁻¹ ≤ |D| := le_trans h1 hD_lb
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hsm_pos)
      linarith only [h3]
    rw [hDelta, abs_mul, abs_of_pos hsm_pos]
    exact le_trans htarget_le hfin

/-- **SHARP WINDOW COROLLARY (`7 ≤ L ≤ m^(1/4)`, NO LOWER BOUND ON `m` NEEDED!)**:
    For ALL `m ≥ 1` and ALL `L ≥ 7` with `L^4 ≤ m`, `m ≥ 2401 ≥ 26` holds automatically,
    so the exact constant `C₄ = 45/8` holds uniformly for ALL non-equal 4-tuples AND is
    attained inside `[m, m + L]` by `{m, m+3, m+4, m+7}` vs `{m+1, m+1, m+6, m+6}`! -/
theorem k4_narrow_window_L7_exact_45_8 {m L : ℕ} (hL7 : 7 ≤ L) (hwin : L ^ 4 ≤ m)
    (a1 a2 a3 a4 b1 b2 b3 b4 : ℤ)
    (ha1 : (m : ℤ) ≤ a1) (ha1' : a1 ≤ (m + L : ℕ))
    (ha2 : (m : ℤ) ≤ a2) (ha2' : a2 ≤ (m + L : ℕ))
    (ha3 : (m : ℤ) ≤ a3) (ha3' : a3 ≤ (m + L : ℕ))
    (ha4 : (m : ℤ) ≤ a4) (ha4' : a4 ≤ (m + L : ℕ))
    (hb1 : (m : ℤ) ≤ b1) (hb1' : b1 ≤ (m + L : ℕ))
    (hb2 : (m : ℤ) ≤ b2) (hb2' : b2 ≤ (m + L : ℕ))
    (hb3 : (m : ℤ) ≤ b3) (hb3' : b3 ≤ (m + L : ℕ))
    (hb4 : (m : ℤ) ≤ b4) (hb4' : b4 ≤ (m + L : ℕ))
    (hsum_ne : Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4 ≠
               Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4) :
    (45 / 8 : ℝ) * (((m + L : ℕ) : ℝ) ^ (-(7 / 2 : ℝ))) ≤
      |(Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4) -
       (Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4)| := by
  have hm26 : 26 ≤ m := by
    have : 7 ^ 4 ≤ L ^ 4 := Nat.pow_le_pow_left hL7 4
    omega
  exact k4_narrow_window_exact_45_8 hm26 (by omega) hwin
    a1 a2 a3 a4 b1 b2 b3 b4 ha1 ha1' ha2 ha2' ha3 ha3' ha4 ha4' hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hsum_ne

end SSRExact
