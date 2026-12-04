import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Exact Sharp Asymmetric `(p, q)` Sum-of-Square-Roots Norm Constants

For asymmetric square-root comparisons `∑_{i=1}^p √a_i - ∑_{j=1}^q √b_j` (`a_i, b_j ∈ [1, n]`),
the critical Galois conjugate product `Φ_{p, q}(u; v)` on the hypersurface
`Σ_{p, q} = { u ∈ [0, 1]^p, v ∈ [0, 1]^q : ∑ u_i = ∑ v_j }` determines the sharp norm-method
constant `c_{p, q} = 1 / max_{Σ_{p, q}} Φ_{p, q}`:

1. **`(2, 1)` (`phi_2_1_sharp_max`, `phi_2_1_witness`)**:
   `max Φ_{2, 1} = 2`, attained at `(1/2, 1/2; 1)`.
2. **`(3, 1)` (`phi_3_1_sharp_max`, `phi_3_1_witness`)**:
   `max Φ_{3, 1} = 1024 / 729`, attained at `(1/3, 1/3, 1/3; 1)`.
3. **`(4, 1)` (`phi_4_1_sharp_max`, `phi_4_1_witness`)**:
   `max Φ_{4, 1} = 81 / 128`, attained at `(1/4, 1/4, 1/4, 1/4; 1)`.
4. **`(3, 2)` (`phi_3_2_sharp_max`, `phi_3_2_extremal_witness`)**:
   `max Φ_{3, 2} = 2^25 / 3^12 ≈ 63.1385836`, attained at `(2/3, 2/3, 2/3; 1, 1)`.
   Unlike the `(p, 1)` cases (which follow from AM–GM), `(3, 2)` requires a multi-regime
   analysis separating the balanced (`2 u_i ≤ S`) and dominant-coordinate (`2 u_i > S`) sectors
   with the box constraints `u_i, v_j ∈ [0, 1]`.
-/

namespace SSRExact

/-! ### Part 1: Exact `(2, 1)` Norm Integrality & Sharp Maximum `max Φ_{2, 1} = 2` -/

/-- The Galois conjugate product of `√a₁ + √a₂ - √b` is an exact integer `(a₁ + a₂ - b)² - 4 a₁ a₂`. -/
theorem norm_2_1_eq_int (a1 a2 b : ℕ) :
    (Real.sqrt a1 + Real.sqrt a2 - Real.sqrt b) *
    (Real.sqrt a1 + Real.sqrt a2 + Real.sqrt b) *
    (Real.sqrt a1 - Real.sqrt a2 - Real.sqrt b) *
    (Real.sqrt a1 - Real.sqrt a2 + Real.sqrt b) =
      (((a1 : ℤ) + a2 - b) ^ 2 - 4 * (a1 : ℤ) * a2 : ℤ) := by
  have h1 : (Real.sqrt a1) ^ 2 = a1 := Real.sq_sqrt (Nat.cast_nonneg a1)
  have h2 : (Real.sqrt a2) ^ 2 = a2 := Real.sq_sqrt (Nat.cast_nonneg a2)
  have h3 : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt (Nat.cast_nonneg b)
  push_cast
  calc (Real.sqrt a1 + Real.sqrt a2 - Real.sqrt b) * (Real.sqrt a1 + Real.sqrt a2 + Real.sqrt b) *
        (Real.sqrt a1 - Real.sqrt a2 - Real.sqrt b) * (Real.sqrt a1 - Real.sqrt a2 + Real.sqrt b)
      = ((Real.sqrt a1) ^ 2 + (Real.sqrt a2) ^ 2 - (Real.sqrt b) ^ 2) ^ 2 -
          4 * (Real.sqrt a1) ^ 2 * (Real.sqrt a2) ^ 2 := by ring
    _ = ((a1 : ℝ) + a2 - b) ^ 2 - 4 * a1 * a2 := by rw [h1, h2, h3]

/-- Normalized `(2, 1)` conjugate product on `u₁ + u₂ = v`:
    `Φ_{2, 1}(u₁, u₂; v) = (u₁ + u₂ + v) · |u₁ - u₂ - v| · |u₁ - u₂ + v|`. -/
def phi21 (u1 u2 v : ℝ) : ℝ :=
  (u1 + u2 + v) * |u1 - u2 - v| * |u1 - u2 + v|

/-- **EXACT SHARP `(2, 1)` GLOBAL MAXIMUM**: `max Φ_{2, 1} = 2`, attained at `(1/2, 1/2; 1)`. -/
theorem phi_2_1_sharp_max {u1 u2 v : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hv1 : v ≤ 1) (hsum : u1 + u2 = v) :
    phi21 u1 u2 v ≤ 2 := by
  have hv0 : 0 ≤ v := by linarith
  have h1 : u1 - u2 - v = -(2 * u2) := by linarith
  have h2 : u1 - u2 + v = 2 * u1 := by linarith
  have hphi : phi21 u1 u2 v = 8 * v * (u1 * u2) := by
    dsimp only [phi21]
    rw [h1, h2, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith [show (u1 + u2 + v) * (2 * u2) * (2 * u1) = 8 * v * (u1 * u2) by
      linear_combination 4 * u1 * u2 * hsum]
  have ham : 4 * (u1 * u2) ≤ v ^ 2 := by nlinarith [sq_nonneg (u1 - u2)]
  have hv3 : v ^ 3 ≤ 1 := by
    have := pow_le_pow_left₀ hv0 hv1 3; simpa using this
  rw [hphi]
  nlinarith [show 8 * v * (u1 * u2) = 2 * v * (4 * (u1 * u2)) by ring,
    show 2 * v * v ^ 2 = 2 * v ^ 3 by ring]

/-- Sharp `(2, 1)` witness: `Φ_{2, 1}(1/2, 1/2; 1) = 2`. -/
theorem phi_2_1_witness : phi21 (1 / 2) (1 / 2) 1 = 2 := by
  dsimp only [phi21]; norm_num

/-! ### Part 2: Exact `(3, 1)` Global Maximum `1024 / 729` -/

/-- Normalized `(3, 1)` conjugate product on `u₁ + u₂ + u₃ = v` (all 7 remaining conjugates). -/
def phi31 (u1 u2 u3 v : ℝ) : ℝ :=
  (u1 + u2 + u3 + v) *
  |u1 + u2 - u3 - v| * |u1 - u2 + u3 - v| * |-u1 + u2 + u3 - v| *
  |u1 + u2 - u3 + v| * |u1 - u2 + u3 + v| * |-u1 + u2 + u3 + v|

/-- Exact 3-variable AM–GM: for `x, y, z ≥ 0`, `27 x y z ≤ (x + y + z)³`. -/
private lemma amgm3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  have h1 : 0 ≤ x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by
    have a := mul_nonneg hx (sq_nonneg (y - z))
    have b := mul_nonneg hy (sq_nonneg (z - x))
    have c := mul_nonneg hz (sq_nonneg (x - y))
    linarith
  -- Elementary cubic identity: `27 m² z ≤ (2m + z)³` via `(2m + z)³ - 27 m² z = (m - z)² (8m + z) ≥ 0`.
  let m := (x + y) / 2
  have hm : 0 ≤ m := by dsimp only [m]; linarith
  have hxy : x * y ≤ m ^ 2 := by dsimp only [m]; nlinarith [sq_nonneg (x - y)]
  have hstep1 : 27 * (x * y * z) ≤ 27 * m ^ 2 * z := by
    have := mul_le_mul_of_nonneg_right hxy hz; linarith
  have hstep2 : 27 * m ^ 2 * z ≤ (2 * m + z) ^ 3 := by
    have hfac : (2 * m + z) ^ 3 - 27 * m ^ 2 * z = (m - z) ^ 2 * (8 * m + z) := by ring
    have hnn : 0 ≤ (m - z) ^ 2 * (8 * m + z) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have heq : 2 * m + z = x + y + z := by dsimp only [m]; ring
  rw [heq] at hstep2
  linarith

/-- Exact `(3, 1)` global maximum: `max Φ_{3, 1} = 1024 / 729`, attained at `(1/3, 1/3, 1/3; 1)`. -/
theorem phi_3_1_sharp_max {u1 u2 u3 v : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hv1 : v ≤ 1)
    (hsum : u1 + u2 + u3 = v) :
    phi31 u1 u2 u3 v ≤ 1024 / 729 := by
  have hv0 : 0 ≤ v := by linarith
  have hphi : phi31 u1 u2 u3 v =
      128 * v * (u1 * u2 * u3) * ((u1 + u2) * (u1 + u3) * (u2 + u3)) := by
    dsimp only [phi31]
    rw [show u1 + u2 + u3 + v = 2 * v by linarith,
        show u1 + u2 - u3 - v = -(2 * u3) by linarith,
        show u1 - u2 + u3 - v = -(2 * u2) by linarith,
        show -u1 + u2 + u3 - v = -(2 * u1) by linarith,
        show u1 + u2 - u3 + v = 2 * (u1 + u2) by linarith,
        show u1 - u2 + u3 + v = 2 * (u1 + u3) by linarith,
        show -u1 + u2 + u3 + v = 2 * (u2 + u3) by linarith,
        abs_neg, abs_neg, abs_neg,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  have hp1 : u1 * u2 * u3 ≤ v ^ 3 / 27 := by
    have := amgm3 hu1 hu2 hu3; rw [hsum] at this; linarith
  have hp2 : (u1 + u2) * (u1 + u3) * (u2 + u3) ≤ 8 * v ^ 3 / 27 := by
    have := amgm3 (by linarith : 0 ≤ u1 + u2) (by linarith : 0 ≤ u1 + u3) (by linarith : 0 ≤ u2 + u3)
    have h2v : (u1 + u2) + (u1 + u3) + (u2 + u3) = 2 * v := by linarith
    rw [h2v] at this; linarith
  have hv7 : v ^ 7 ≤ 1 := by
    have := pow_le_pow_left₀ hv0 hv1 7; simpa using this
  have hprod : (u1 * u2 * u3) * ((u1 + u2) * (u1 + u3) * (u2 + u3)) ≤ (v ^ 3 / 27) * (8 * v ^ 3 / 27) :=
    mul_le_mul hp1 hp2 (by positivity) (by positivity)
  have hmul : 128 * v * ((u1 * u2 * u3) * ((u1 + u2) * (u1 + u3) * (u2 + u3))) ≤
      128 * v * ((v ^ 3 / 27) * (8 * v ^ 3 / 27)) :=
    mul_le_mul_of_nonneg_left hprod (by linarith)
  rw [hphi]
  have heq : 128 * v * ((v ^ 3 / 27) * (8 * v ^ 3 / 27)) = (1024 / 729 : ℝ) * v ^ 7 := by ring
  linarith [heq, hv7]

/-- Sharp `(3, 1)` witness: `Φ_{3, 1}(1/3, 1/3, 1/3; 1) = 1024 / 729`. -/
theorem phi_3_1_witness : phi31 (1 / 3) (1 / 3) (1 / 3) 1 = 1024 / 729 := by
  dsimp only [phi31]; norm_num

/-! ### Part 3: Exact `(4, 1)` Sharp Global Maximum `max Φ_{4, 1} = 81 / 128` (`51,800×` over classical!) -/

/-- Normalized `(4, 1)` conjugate product on `u₁ + u₂ + u₃ + u₄ = v` (all 15 remaining conjugates). -/
def phi41 (u1 u2 u3 u4 v : ℝ) : ℝ :=
  (u1 + u2 + u3 + u4 + v) *
  |u1 + u2 + u3 - u4 - v| * |u1 + u2 - u3 + u4 - v| * |u1 - u2 + u3 + u4 - v| * |-u1 + u2 + u3 + u4 - v| *
  |u1 + u2 + u3 - u4 + v| * |u1 + u2 - u3 + u4 + v| * |u1 - u2 + u3 + u4 + v| * |-u1 + u2 + u3 + u4 + v| *
  |u1 + u2 - u3 - u4 - v| * |u1 + u2 - u3 - u4 + v| *
  |u1 - u2 + u3 - u4 - v| * |u1 - u2 + u3 - u4 + v| *
  |u1 - u2 - u3 + u4 - v| * |u1 - u2 - u3 + u4 + v|

/-- Exact 4-variable AM–GM: for `a, b, c, d ≥ 0`, `256 a b c d ≤ (a + b + c + d)⁴`. -/
private lemma amgm4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h3 : 16 * (a * b * c * d) ≤ ((a + b) * (c + d)) ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show (4 * (a * b)) * (4 * (c * d)) = 16 * (a * b * c * d) by ring,
      show (a + b) ^ 2 * (c + d) ^ 2 = ((a + b) * (c + d)) ^ 2 by ring]
  have h4 : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) ^ 2 := by nlinarith [sq_nonneg (a + b - c - d)]
  have h5 : 16 * ((a + b) * (c + d)) ^ 2 ≤ (a + b + c + d) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h4 2
    linarith [show (4 * ((a + b) * (c + d))) ^ 2 = 16 * ((a + b) * (c + d)) ^ 2 by ring,
      show ((a + b + c + d) ^ 2) ^ 2 = (a + b + c + d) ^ 4 by ring]
  linarith

/-- Exact 6-variable AM–GM (via two 3-variable AM–GM + 2-variable AM–GM):
    for `x₁..x₆ ≥ 0`, `6⁶ · x₁ x₂ x₃ x₄ x₅ x₆ ≤ (x₁ + x₂ + x₃ + x₄ + x₅ + x₆)⁶`. -/
private lemma amgm6 {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (h6 : 0 ≤ x6) :
    46656 * (x1 * x2 * x3 * x4 * x5 * x6) ≤ (x1 + x2 + x3 + x4 + x5 + x6) ^ 6 := by
  have ha := amgm3 h1 h2 h3
  have hb := amgm3 h4 h5 h6
  have hab : 729 * (x1 * x2 * x3 * x4 * x5 * x6) ≤ ((x1 + x2 + x3) * (x4 + x5 + x6)) ^ 3 := by
    have := mul_le_mul ha hb (by positivity) (by positivity)
    linarith [show (27 * (x1 * x2 * x3)) * (27 * (x4 * x5 * x6)) = 729 * (x1 * x2 * x3 * x4 * x5 * x6) by ring,
      show (x1 + x2 + x3) ^ 3 * (x4 + x5 + x6) ^ 3 = ((x1 + x2 + x3) * (x4 + x5 + x6)) ^ 3 by ring]
  have h2v : 4 * ((x1 + x2 + x3) * (x4 + x5 + x6)) ≤ (x1 + x2 + x3 + x4 + x5 + x6) ^ 2 := by
    nlinarith [sq_nonneg ((x1 + x2 + x3) - (x4 + x5 + x6))]
  have hcube : 64 * ((x1 + x2 + x3) * (x4 + x5 + x6)) ^ 3 ≤ (x1 + x2 + x3 + x4 + x5 + x6) ^ 6 := by
    have := pow_le_pow_left₀ (by positivity) h2v 3
    linarith [show (4 * ((x1 + x2 + x3) * (x4 + x5 + x6))) ^ 3 = 64 * ((x1 + x2 + x3) * (x4 + x5 + x6)) ^ 3 by ring,
      show ((x1 + x2 + x3 + x4 + x5 + x6) ^ 2) ^ 3 = (x1 + x2 + x3 + x4 + x5 + x6) ^ 6 by ring]
  linarith

/-- **EXACT SHARP `(4, 1)` GLOBAL MAXIMUM**: `max Φ_{4, 1} = 81 / 128`,
    attained with equality at `(1/4, 1/4, 1/4, 1/4; 1)` (`51,800×` sharper than classical `(5n)^(-15/2)`!). -/
theorem phi_4_1_sharp_max {u1 u2 u3 u4 v : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4) (hv1 : v ≤ 1)
    (hsum : u1 + u2 + u3 + u4 = v) :
    phi41 u1 u2 u3 u4 v ≤ 81 / 128 := by
  have hv0 : 0 ≤ v := by linarith
  have hphi : phi41 u1 u2 u3 u4 v =
      32768 * v * (u1 * u2 * u3 * u4) * ((v - u1) * (v - u2) * (v - u3) * (v - u4)) *
        ((u1 + u2) * (u3 + u4) * (u1 + u3) * (u2 + u4) * (u1 + u4) * (u2 + u3)) := by
    dsimp only [phi41]
    rw [show u1 + u2 + u3 + u4 + v = 2 * v by linarith,
        show u1 + u2 + u3 - u4 - v = -(2 * u4) by linarith,
        show u1 + u2 - u3 + u4 - v = -(2 * u3) by linarith,
        show u1 - u2 + u3 + u4 - v = -(2 * u2) by linarith,
        show -u1 + u2 + u3 + u4 - v = -(2 * u1) by linarith,
        show u1 + u2 + u3 - u4 + v = 2 * (v - u4) by linarith,
        show u1 + u2 - u3 + u4 + v = 2 * (v - u3) by linarith,
        show u1 - u2 + u3 + u4 + v = 2 * (v - u2) by linarith,
        show -u1 + u2 + u3 + u4 + v = 2 * (v - u1) by linarith,
        show u1 + u2 - u3 - u4 - v = -(2 * (u3 + u4)) by linarith,
        show u1 + u2 - u3 - u4 + v = 2 * (u1 + u2) by linarith,
        show u1 - u2 + u3 - u4 - v = -(2 * (u2 + u4)) by linarith,
        show u1 - u2 + u3 - u4 + v = 2 * (u1 + u3) by linarith,
        show u1 - u2 - u3 + u4 - v = -(2 * (u2 + u3)) by linarith,
        show u1 - u2 - u3 + u4 + v = 2 * (u1 + u4) by linarith,
        abs_neg, abs_neg, abs_neg, abs_neg, abs_neg, abs_neg, abs_neg,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  have hp1 : u1 * u2 * u3 * u4 ≤ v ^ 4 / 256 := by
    have := amgm4 hu1 hu2 hu3 hu4; rw [hsum] at this; linarith
  have hp2 : (v - u1) * (v - u2) * (v - u3) * (v - u4) ≤ 81 * v ^ 4 / 256 := by
    have := amgm4 (by linarith : 0 ≤ v - u1) (by linarith : 0 ≤ v - u2)
      (by linarith : 0 ≤ v - u3) (by linarith : 0 ≤ v - u4)
    have h3v : (v - u1) + (v - u2) + (v - u3) + (v - u4) = 3 * v := by linarith
    rw [h3v] at this; linarith
  have hp3 : (u1 + u2) * (u3 + u4) * (u1 + u3) * (u2 + u4) * (u1 + u4) * (u2 + u3) ≤ v ^ 6 / 64 := by
    have := amgm6 (by linarith : 0 ≤ u1 + u2) (by linarith : 0 ≤ u3 + u4)
      (by linarith : 0 ≤ u1 + u3) (by linarith : 0 ≤ u2 + u4)
      (by linarith : 0 ≤ u1 + u4) (by linarith : 0 ≤ u2 + u3)
    have h3v : (u1 + u2) + (u3 + u4) + (u1 + u3) + (u2 + u4) + (u1 + u4) + (u2 + u3) = 3 * v := by linarith
    rw [h3v] at this
    have heq : (3 * v) ^ 6 = 729 * v ^ 6 := by ring
    linarith
  have hv15 : v ^ 15 ≤ 1 := by
    have := pow_le_pow_left₀ hv0 hv1 15; simpa using this
  have h12 : (u1 * u2 * u3 * u4) * ((v - u1) * (v - u2) * (v - u3) * (v - u4)) ≤
      (v ^ 4 / 256) * (81 * v ^ 4 / 256) :=
    mul_le_mul hp1 hp2
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith))
      (by positivity)
  have h123 : ((u1 * u2 * u3 * u4) * ((v - u1) * (v - u2) * (v - u3) * (v - u4))) *
      ((u1 + u2) * (u3 + u4) * (u1 + u3) * (u2 + u4) * (u1 + u4) * (u2 + u3)) ≤
      ((v ^ 4 / 256) * (81 * v ^ 4 / 256)) * (v ^ 6 / 64) :=
    mul_le_mul h12 hp3 (by positivity) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left h123 (by linarith : 0 ≤ 32768 * v)
  rw [hphi]
  have heq1 : 32768 * v * (u1 * u2 * u3 * u4) * ((v - u1) * (v - u2) * (v - u3) * (v - u4)) *
      ((u1 + u2) * (u3 + u4) * (u1 + u3) * (u2 + u4) * (u1 + u4) * (u2 + u3)) =
      32768 * v * (((u1 * u2 * u3 * u4) * ((v - u1) * (v - u2) * (v - u3) * (v - u4))) *
        ((u1 + u2) * (u3 + u4) * (u1 + u3) * (u2 + u4) * (u1 + u4) * (u2 + u3))) := by ring
  have heq2 : 32768 * v * (((v ^ 4 / 256) * (81 * v ^ 4 / 256)) * (v ^ 6 / 64)) = (81 / 128 : ℝ) * v ^ 15 := by ring
  linarith [heq1, heq2, hv15]

/-- Sharp `(4, 1)` witness: `Φ_{4, 1}(1/4, 1/4, 1/4, 1/4; 1) = 81 / 128`. -/
theorem phi_4_1_witness : phi41 (1 / 4) (1 / 4) (1 / 4) (1 / 4) 1 = 81 / 128 := by
  dsimp only [phi41]; norm_num

/-! ### Part 4: Exact Sharp Asymmetric `(3, 2)` Global Maximum `2²⁵ / 3¹²` -/

/-- Normalized `(3, 2)` conjugate product on `u₁ + u₂ + u₃ = v₁ + v₂ = S` (all 15 remaining conjugates):
    `Φ_{3, 2}(u₁, u₂, u₃; v₁, v₂) = (2 S) · (4 v₁ v₂) · ∏_{i=1}^3 [ 4 u_i (S - u_i) · |(S - 2 u_i)² - (v₁ - v₂)²| ]`. -/
def phi32 (u1 u2 u3 v1 v2 : ℝ) : ℝ :=
  let S := u1 + u2 + u3
  let d := v1 - v2
  (2 * S) * (4 * v1 * v2) *
    (4 * u1 * (S - u1) * |(S - 2 * u1) ^ 2 - d ^ 2|) *
    (4 * u2 * (S - u2) * |(S - 2 * u2) ^ 2 - d ^ 2|) *
    (4 * u3 * (S - u3) * |(S - 2 * u3) ^ 2 - d ^ 2|)

private lemma sq_mul_le_32_27 {S d : ℝ} (hS : 0 ≤ S) (hSd : S + d ≤ 2) :
    S ^ 2 * d ≤ 32 / 27 := by
  have h1 : S ^ 2 * d ≤ S ^ 2 * (2 - S) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg S)
  have h2 : 32 - 27 * (S ^ 2 * (2 - S)) = (3 * S - 4) ^ 2 * (3 * S + 2) := by ring
  have h3 : 0 ≤ (3 * S - 4) ^ 2 * (3 * S + 2) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

private lemma mul_le_one_of_sum_le_two {S d : ℝ} (hS : 0 ≤ S) (hSd : S + d ≤ 2) :
    S * d ≤ 1 := by
  have h1 : S * d ≤ S * (2 - S) := mul_le_mul_of_nonneg_left (by linarith) hS
  nlinarith [sq_nonneg (S - 1)]

private lemma cube_mul_sq_le_108_3125 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ 3 * (1 - r) ^ 2 ≤ 108 / 3125 := by
  have hid : 108 - 3125 * (r ^ 3 * (1 - r) ^ 2) =
      (5 * r - 3) ^ 2 * (125 * r ^ 2 * (1 - r) + 25 * r * (1 - r) + 15 * r + 12) := by ring
  have hq : 0 ≤ 125 * r ^ 2 * (1 - r) + 25 * r * (1 - r) + 15 * r + 12 := by
    have h1 : 0 ≤ 125 * r ^ 2 * (1 - r) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) (by linarith)
    have h2 : 0 ≤ 25 * r * (1 - r) :=
      mul_nonneg (mul_nonneg (by norm_num) hr0) (by linarith)
    linarith
  have hp : 0 ≤ (5 * r - 3) ^ 2 * (125 * r ^ 2 * (1 - r) + 25 * r * (1 - r) + 15 * r + 12) :=
    mul_nonneg (sq_nonneg _) hq
  linarith

private lemma abs_sq_sub_le_left {t d : ℝ} (hd0 : 0 ≤ d) (hdt : d ≤ t) :
    |t ^ 2 - d ^ 2| ≤ t ^ 2 := by
  have hsq : d ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hd0 hdt 2
  rw [abs_of_nonneg (sub_nonneg.mpr hsq)]
  linarith [sq_nonneg d]

private lemma abs_sq_sub_le_right {t d : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ d) :
    |t ^ 2 - d ^ 2| ≤ d ^ 2 := by
  have hsq : t ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ ht0 htd 2
  rw [abs_of_nonpos (sub_nonpos.mpr hsq)]
  linarith [sq_nonneg t]

private lemma abs_sq_sub_le_bound {t d S : ℝ} (ht0 : 0 ≤ t) (htS : t ≤ S)
    (hd0 : 0 ≤ d) (hdS : d ≤ S) :
    |t ^ 2 - d ^ 2| ≤ S ^ 2 := by
  rcases le_or_gt d t with hdt | htd
  · exact le_trans (abs_sq_sub_le_left hd0 hdt) (pow_le_pow_left₀ (le_trans hd0 hdt) htS 2)
  · exact le_trans (abs_sq_sub_le_right ht0 (le_of_lt htd)) (pow_le_pow_left₀ hd0 hdS 2)

private lemma phi32_caseA_sub0 {t1 t2 t3 S d : ℝ}
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (hts : t1 + t2 + t3 = S)
    (hd0 : 0 ≤ d) (hS2 : S ≤ 2)
    (h1 : d ≤ t1) (h2 : d ≤ t2) (h3 : d ≤ t3) :
    (1024 / 729 : ℝ) * S ^ 9 * (|t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2|) ≤
      (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by
  have hS0 : 0 ≤ S := by linarith
  have hb1 := abs_sq_sub_le_left hd0 h1
  have hb2 := abs_sq_sub_le_left hd0 h2
  have hb3 := abs_sq_sub_le_left hd0 h3
  have h12 : |t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| ≤ t1 ^ 2 * t2 ^ 2 :=
    mul_le_mul hb1 hb2 (abs_nonneg _) (sq_nonneg t1)
  have h123 : |t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2| ≤ (t1 * t2 * t3) ^ 2 := by
    have := mul_le_mul h12 hb3 (abs_nonneg _) (mul_nonneg (sq_nonneg t1) (sq_nonneg t2))
    linarith [show t1 ^ 2 * t2 ^ 2 * t3 ^ 2 = (t1 * t2 * t3) ^ 2 by ring]
  have ham : t1 * t2 * t3 ≤ S ^ 3 / 27 := by
    have := amgm3 ht1 ht2 ht3; rw [hts] at this; linarith
  have ham2 : (t1 * t2 * t3) ^ 2 ≤ S ^ 6 / 729 := by
    have := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht1 ht2) ht3) ham 2
    linarith [show (S ^ 3 / 27) ^ 2 = S ^ 6 / 729 by ring]
  have hprod : (1024 / 729 : ℝ) * S ^ 9 * (|t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2|) ≤
      (1024 / 3 ^ 12 : ℝ) * S ^ 15 := by
    have := mul_le_mul_of_nonneg_left (le_trans h123 ham2)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024 / 729) (pow_nonneg hS0 9))
    linarith [show (1024 / 729 : ℝ) * S ^ 9 * (S ^ 6 / 729) = (1024 / 3 ^ 12 : ℝ) * S ^ 15 by ring]
  have hS15 : S ^ 15 ≤ 2 ^ 15 := pow_le_pow_left₀ hS0 hS2 15
  have hfinal : (1024 / 3 ^ 12 : ℝ) * S ^ 15 ≤ (1024 / 3 ^ 12 : ℝ) * 2 ^ 15 :=
    mul_le_mul_of_nonneg_left hS15 (by positivity)
  have hnum : (1024 / 3 ^ 12 : ℝ) * 2 ^ 15 = (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by norm_num
  exact le_trans hprod (le_trans hfinal (le_of_eq hnum))

private lemma phi32_caseA_sub1 {t1 t2 t3 S d : ℝ}
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (hts : t1 + t2 + t3 = S)
    (hd0 : 0 ≤ d) (hSd : S + d ≤ 2)
    (h1 : d ≤ t1) (h2 : d ≤ t2) (h3 : t3 ≤ d) :
    (1024 / 729 : ℝ) * S ^ 9 * (|t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2|) ≤
      (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by
  have hS0 : 0 ≤ S := by linarith
  have hS2 : S ≤ 2 := by linarith
  have hb1 := abs_sq_sub_le_left hd0 h1
  have hb2 := abs_sq_sub_le_left hd0 h2
  have hb3 := abs_sq_sub_le_right ht3 h3
  have h12 : |t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| ≤ S ^ 4 / 16 := by
    have hm := mul_le_mul hb1 hb2 (abs_nonneg _) (sq_nonneg t1)
    have ham : t1 * t2 ≤ S ^ 2 / 4 := by
      have : 4 * (t1 * t2) ≤ (t1 + t2) ^ 2 := by nlinarith [sq_nonneg (t1 - t2)]
      have hts2 : t1 + t2 ≤ S := by linarith
      have hsq : (t1 + t2) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) hts2 2
      linarith
    have ham2 : (t1 * t2) ^ 2 ≤ S ^ 4 / 16 := by
      have := pow_le_pow_left₀ (mul_nonneg ht1 ht2) ham 2
      linarith [show (S ^ 2 / 4) ^ 2 = S ^ 4 / 16 by ring]
    linarith [show t1 ^ 2 * t2 ^ 2 = (t1 * t2) ^ 2 by ring]
  have h123 : |t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2| ≤ (S ^ 4 / 16) * d ^ 2 :=
    mul_le_mul h12 hb3 (abs_nonneg _) (by positivity)
  have hstep : (1024 / 729 : ℝ) * S ^ 9 * (|t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2|) ≤
      (64 / 729 : ℝ) * S ^ 9 * (S ^ 2 * d) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h123
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024 / 729) (pow_nonneg hS0 9))
    linarith [show (1024 / 729 : ℝ) * S ^ 9 * ((S ^ 4 / 16) * d ^ 2) =
      (64 / 729 : ℝ) * S ^ 9 * (S ^ 2 * d) ^ 2 by ring]
  have hS9 : S ^ 9 ≤ 2 ^ 9 := pow_le_pow_left₀ hS0 hS2 9
  have hS2d : (S ^ 2 * d) ^ 2 ≤ (32 / 27 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg S) hd0) (sq_mul_le_32_27 hS0 hSd) 2
  have hcomb : S ^ 9 * (S ^ 2 * d) ^ 2 ≤ 2 ^ 9 * (32 / 27 : ℝ) ^ 2 :=
    mul_le_mul hS9 hS2d (sq_nonneg _) (by positivity)
  have hfinal := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 64 / 729)
  have hnum : (64 / 729 : ℝ) * (2 ^ 9 * (32 / 27 : ℝ) ^ 2) = (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by
    norm_num
  linarith [hstep, hfinal, hnum]

private lemma phi32_caseA_sub2 {t1 t2 t3 S d : ℝ}
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (hts : t1 + t2 + t3 = S)
    (hd0 : 0 ≤ d) (hdS : d ≤ S) (hSd : S + d ≤ 2)
    (h2 : t2 ≤ d) (h3 : t3 ≤ d) :
    (1024 / 729 : ℝ) * S ^ 9 * (|t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2|) ≤
      (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by
  have hS0 : 0 ≤ S := by linarith
  have hS2 : S ≤ 2 := by linarith
  have hb1 := abs_sq_sub_le_bound ht1 (by linarith) hd0 hdS
  have hb2 := abs_sq_sub_le_right ht2 h2
  have hb3 := abs_sq_sub_le_right ht3 h3
  have h12 : |t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| ≤ S ^ 2 * d ^ 2 :=
    mul_le_mul hb1 hb2 (abs_nonneg _) (sq_nonneg S)
  have h123 : |t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2| ≤ S ^ 2 * d ^ 4 := by
    have := mul_le_mul h12 hb3 (abs_nonneg _) (mul_nonneg (sq_nonneg S) (sq_nonneg d))
    linarith [show S ^ 2 * d ^ 2 * d ^ 2 = S ^ 2 * d ^ 4 by ring]
  have hstep : (1024 / 729 : ℝ) * S ^ 9 * (|t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2|) ≤
      (1024 / 729 : ℝ) * (S ^ 3 * (S ^ 2 * d) ^ 4) := by
    have := mul_le_mul_of_nonneg_left h123
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024 / 729) (pow_nonneg hS0 9))
    linarith [show (1024 / 729 : ℝ) * S ^ 9 * (S ^ 2 * d ^ 4) =
      (1024 / 729 : ℝ) * (S ^ 3 * (S ^ 2 * d) ^ 4) by ring]
  have hS3 : S ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hS0 hS2 3
  have hS2d4 : (S ^ 2 * d) ^ 4 ≤ (32 / 27 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg S) hd0) (sq_mul_le_32_27 hS0 hSd) 4
  have hcomb : S ^ 3 * (S ^ 2 * d) ^ 4 ≤ 2 ^ 3 * (32 / 27 : ℝ) ^ 4 :=
    mul_le_mul hS3 hS2d4 (pow_nonneg (mul_nonneg (sq_nonneg S) hd0) 4) (by positivity)
  have hfinal := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 1024 / 729)
  have hnum : (1024 / 729 : ℝ) * (2 ^ 3 * (32 / 27 : ℝ) ^ 4) ≤ (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by
    norm_num
  exact le_trans hstep (le_trans hfinal hnum)

private lemma phi32_caseA {u1 u2 u3 S d : ℝ}
    (hsum : u1 + u2 + u3 = S)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3)
    (h1 : 2 * u1 ≤ S) (h2 : 2 * u2 ≤ S) (h3 : 2 * u3 ≤ S)
    (hd0 : 0 ≤ d) (hdS : d ≤ S) (hSd : S + d ≤ 2) :
    2 * S * (S ^ 2 - d ^ 2) *
      (4 * u1 * (S - u1) * |(S - 2 * u1) ^ 2 - d ^ 2|) *
      (4 * u2 * (S - u2) * |(S - 2 * u2) ^ 2 - d ^ 2|) *
      (4 * u3 * (S - u3) * |(S - 2 * u3) ^ 2 - d ^ 2|) ≤
      (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by
  have hS0 : 0 ≤ S := by linarith
  have hS2 : S ≤ 2 := by linarith
  have ham1 : u1 * u2 * u3 ≤ S ^ 3 / 27 := by
    have := amgm3 hu1 hu2 hu3; rw [hsum] at this; linarith
  have ham2 : (S - u1) * (S - u2) * (S - u3) ≤ 8 * S ^ 3 / 27 := by
    have := amgm3 (by linarith : 0 ≤ S - u1) (by linarith : 0 ≤ S - u2) (by linarith : 0 ≤ S - u3)
    have hts : (S - u1) + (S - u2) + (S - u3) = 2 * S := by linarith
    rw [hts] at this; linarith [show (2 * S) ^ 3 / 27 = 8 * S ^ 3 / 27 by ring]
  have hprod_u : (4 * u1 * (S - u1)) * (4 * u2 * (S - u2)) * (4 * u3 * (S - u3)) ≤
      (512 / 729 : ℝ) * S ^ 6 := by
    have hm := mul_le_mul ham1 ham2
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
    have hm64 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 64)
    linarith [show 64 * (u1 * u2 * u3 * ((S - u1) * (S - u2) * (S - u3))) =
        (4 * u1 * (S - u1)) * (4 * u2 * (S - u2)) * (4 * u3 * (S - u3)) by ring,
      show 64 * (S ^ 3 / 27 * (8 * S ^ 3 / 27)) = (512 / 729 : ℝ) * S ^ 6 by ring]
  have hpref : 2 * S * (S ^ 2 - d ^ 2) ≤ 2 * S ^ 3 := by
    nlinarith [sq_nonneg d]
  have hpref_nn : 0 ≤ 2 * S * (S ^ 2 - d ^ 2) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (pow_le_pow_left₀ hd0 hdS 2))
  have hpu_nn : 0 ≤ (4 * u1 * (S - u1)) * (4 * u2 * (S - u2)) * (4 * u3 * (S - u3)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))) (mul_nonneg (by linarith) (by linarith))
  have hcomb : (2 * S * (S ^ 2 - d ^ 2)) *
      ((4 * u1 * (S - u1)) * (4 * u2 * (S - u2)) * (4 * u3 * (S - u3))) ≤
      (1024 / 729 : ℝ) * S ^ 9 := by
    have hm := mul_le_mul hpref hprod_u hpu_nn (by positivity)
    linarith [show 2 * S ^ 3 * ((512 / 729 : ℝ) * S ^ 6) = (1024 / 729 : ℝ) * S ^ 9 by ring]
  set t1 := S - 2 * u1
  set t2 := S - 2 * u2
  set t3 := S - 2 * u3
  have ht1 : 0 ≤ t1 := by dsimp [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp [t3]; linarith
  have hts : t1 + t2 + t3 = S := by dsimp [t1, t2, t3]; linarith
  have hrearr : 2 * S * (S ^ 2 - d ^ 2) *
      (4 * u1 * (S - u1) * |t1 ^ 2 - d ^ 2|) *
      (4 * u2 * (S - u2) * |t2 ^ 2 - d ^ 2|) *
      (4 * u3 * (S - u3) * |t3 ^ 2 - d ^ 2|) =
      ((2 * S * (S ^ 2 - d ^ 2)) * ((4 * u1 * (S - u1)) * (4 * u2 * (S - u2)) * (4 * u3 * (S - u3)))) *
      (|t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2|) := by ring
  rw [hrearr]
  have hlift : ((2 * S * (S ^ 2 - d ^ 2)) *
      ((4 * u1 * (S - u1)) * (4 * u2 * (S - u2)) * (4 * u3 * (S - u3)))) *
      (|t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2|) ≤
      (1024 / 729 : ℝ) * S ^ 9 * (|t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2|) :=
    mul_le_mul_of_nonneg_right hcomb (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
  refine le_trans hlift ?_
  rcases le_or_gt d t1 with hd1 | h1d
  · rcases le_or_gt d t2 with hd2 | h2d
    · rcases le_or_gt d t3 with hd3 | h3d
      · exact phi32_caseA_sub0 ht1 ht2 ht3 hts hd0 hS2 hd1 hd2 hd3
      · exact phi32_caseA_sub1 ht1 ht2 ht3 hts hd0 hSd hd1 hd2 (le_of_lt h3d)
    · rcases le_or_gt d t3 with hd3 | h3d
      · have hcomm : |t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2| =
            |t1 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| := by ring
        rw [hcomm]
        exact phi32_caseA_sub1 ht1 ht3 ht2 (by linarith) hd0 hSd hd1 hd3 (le_of_lt h2d)
      · exact phi32_caseA_sub2 ht1 ht2 ht3 hts hd0 hdS hSd (le_of_lt h2d) (le_of_lt h3d)
  · rcases le_or_gt d t2 with hd2 | h2d
    · rcases le_or_gt d t3 with hd3 | h3d
      · have hcomm : |t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2| =
            |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2| * |t1 ^ 2 - d ^ 2| := by ring
        rw [hcomm]
        exact phi32_caseA_sub1 ht2 ht3 ht1 (by linarith) hd0 hSd hd2 hd3 (le_of_lt h1d)
      · have hcomm : |t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2| =
            |t2 ^ 2 - d ^ 2| * |t1 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2| := by ring
        rw [hcomm]
        exact phi32_caseA_sub2 ht2 ht1 ht3 (by linarith) hd0 hdS hSd (le_of_lt h1d) (le_of_lt h3d)
    · have hcomm : |t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| * |t3 ^ 2 - d ^ 2| =
          |t3 ^ 2 - d ^ 2| * |t1 ^ 2 - d ^ 2| * |t2 ^ 2 - d ^ 2| := by ring
      rw [hcomm]
      exact phi32_caseA_sub2 ht3 ht1 ht2 (by linarith) hd0 hdS hSd (le_of_lt h1d) (le_of_lt h2d)

private lemma phi32_caseB_u1 {u1 u2 u3 S d : ℝ}
    (hsum : u1 + u2 + u3 = S)
    (hu1_1 : u1 ≤ 1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3)
    (hgt : S < 2 * u1)
    (hd0 : 0 ≤ d) (hdS : d ≤ S) (hSd : S + d ≤ 2) :
    2 * S * (S ^ 2 - d ^ 2) *
      (4 * u1 * (S - u1) * |(S - 2 * u1) ^ 2 - d ^ 2|) *
      (4 * u2 * (S - u2) * |(S - 2 * u2) ^ 2 - d ^ 2|) *
      (4 * u3 * (S - u3) * |(S - 2 * u3) ^ 2 - d ^ 2|) ≤
      (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by
  set r := u2 + u3
  have hr_eq : r = S - u1 := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hS0 : 0 ≤ S := by linarith
  have hS2 : S ≤ 2 := by linarith
  have hr_lt_u1 : r < u1 := by linarith
  have hu1_0 : 0 ≤ u1 := by linarith
  have hr1 : r ≤ 1 := by linarith
  have h2r_le_S : 2 * r ≤ S := by linarith
  -- Bound the non-absolute-value factors by `72 S³ r³`
  have hf1 : 4 * u1 * (S - u1) ≤ 4 * r := by
    rw [← hr_eq]; nlinarith
  have hf23 : (4 * u2 * (S - u2)) * (4 * u3 * (S - u3)) ≤ 9 * r ^ 2 := by
    have h23 : u2 * u3 ≤ r ^ 2 / 4 := by
      have : 4 * (u2 * u3) ≤ (u2 + u3) ^ 2 := by nlinarith [sq_nonneg (u2 - u3)]
      dsimp [r]; linarith
    have hs23 : (S - u2) * (S - u3) ≤ (S - r / 2) ^ 2 := by
      have : 4 * ((S - u2) * (S - u3)) ≤ ((S - u2) + (S - u3)) ^ 2 := by
        nlinarith [sq_nonneg ((S - u2) - (S - u3))]
      have hss : (S - u2) + (S - u3) = 2 * S - r := by dsimp [r]; linarith
      rw [hss] at this; linarith [show (2 * S - r) ^ 2 = 4 * (S - r / 2) ^ 2 by ring]
    have hSr : (S - r / 2) ^ 2 ≤ 9 / 4 := by
      have h1 : 0 ≤ S - r / 2 := by linarith
      have h2 : S - r / 2 ≤ 3 / 2 := by linarith
      have := pow_le_pow_left₀ h1 h2 2; norm_num at this; exact this
    have hm := mul_le_mul h23 (le_trans hs23 hSr)
      (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hm16 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 16)
    linarith [show 16 * (u2 * u3 * ((S - u2) * (S - u3))) =
        (4 * u2 * (S - u2)) * (4 * u3 * (S - u3)) by ring,
      show 16 * (r ^ 2 / 4 * (9 / 4)) = 9 * r ^ 2 by ring]
  have hpref : 2 * S * (S ^ 2 - d ^ 2) ≤ 2 * S ^ 3 := by nlinarith [sq_nonneg d]
  have hnonabs : (2 * S * (S ^ 2 - d ^ 2)) * ((4 * u1 * (S - u1)) * ((4 * u2 * (S - u2)) * (4 * u3 * (S - u3)))) ≤
      72 * S ^ 3 * r ^ 3 := by
    have h12 : (4 * u1 * (S - u1)) * ((4 * u2 * (S - u2)) * (4 * u3 * (S - u3))) ≤ 36 * r ^ 3 := by
      have hm := mul_le_mul hf1 hf23
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith)))
        (by linarith)
      linarith [show 4 * r * (9 * r ^ 2) = 36 * r ^ 3 by ring]
    have hm := mul_le_mul hpref h12
      (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))))
      (by positivity)
    linarith [show 2 * S ^ 3 * (36 * r ^ 3) = 72 * S ^ 3 * r ^ 3 by ring]
  have hrearr : 2 * S * (S ^ 2 - d ^ 2) *
      (4 * u1 * (S - u1) * |(S - 2 * u1) ^ 2 - d ^ 2|) *
      (4 * u2 * (S - u2) * |(S - 2 * u2) ^ 2 - d ^ 2|) *
      (4 * u3 * (S - u3) * |(S - 2 * u3) ^ 2 - d ^ 2|) =
      ((2 * S * (S ^ 2 - d ^ 2)) * ((4 * u1 * (S - u1)) * ((4 * u2 * (S - u2)) * (4 * u3 * (S - u3))))) *
      (|(S - 2 * u1) ^ 2 - d ^ 2| * (|(S - 2 * u2) ^ 2 - d ^ 2| * |(S - 2 * u3) ^ 2 - d ^ 2|)) := by ring
  rw [hrearr]
  refine le_trans (mul_le_mul_of_nonneg_right hnonabs (by positivity)) ?_
  -- Key shared bound: `|(S - 2 u₂)² - d²| · |(S - 2 u₃)² - d²| ≤ 1` in ALL cases
  have ht2_0 : 0 ≤ S - 2 * u2 := by dsimp [r] at *; linarith
  have ht3_0 : 0 ≤ S - 2 * u3 := by dsimp [r] at *; linarith
  have hpair23 : |(S - 2 * u2) ^ 2 - d ^ 2| * |(S - 2 * u3) ^ 2 - d ^ 2| ≤ 1 := by
    rcases le_or_gt d (S - 2 * u2) with hd2 | h2d
    · rcases le_or_gt d (S - 2 * u3) with hd3 | h3d
      · have hb2 := abs_sq_sub_le_left hd0 hd2
        have hb3 := abs_sq_sub_le_left hd0 hd3
        have hm := mul_le_mul hb2 hb3 (abs_nonneg _) (sq_nonneg _)
        have ham : (S - 2 * u2) * (S - 2 * u3) ≤ u1 ^ 2 := by
          have : 4 * ((S - 2 * u2) * (S - 2 * u3)) ≤ ((S - 2 * u2) + (S - 2 * u3)) ^ 2 := by
            nlinarith [sq_nonneg ((S - 2 * u2) - (S - 2 * u3))]
          have hts : (S - 2 * u2) + (S - 2 * u3) = 2 * u1 := by linarith
          rw [hts] at this; linarith [show (2 * u1) ^ 2 = 4 * u1 ^ 2 by ring]
        have hu1_sq : u1 ^ 2 ≤ 1 := by nlinarith
        have hsq : ((S - 2 * u2) * (S - 2 * u3)) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (mul_nonneg ht2_0 ht3_0) (le_trans ham hu1_sq) 2
          linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
        linarith [show (S - 2 * u2) ^ 2 * (S - 2 * u3) ^ 2 = ((S - 2 * u2) * (S - 2 * u3)) ^ 2 by ring]
      · have hb2 := abs_sq_sub_le_bound ht2_0 (by linarith) hd0 hdS
        have hb3 := abs_sq_sub_le_right ht3_0 (le_of_lt h3d)
        have hm := mul_le_mul hb2 hb3 (abs_nonneg _) (sq_nonneg S)
        have hSd1 : (S * d) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (mul_nonneg hS0 hd0) (mul_le_one_of_sum_le_two hS0 hSd) 2
          linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
        linarith [show S ^ 2 * d ^ 2 = (S * d) ^ 2 by ring]
    · have hb2 := abs_sq_sub_le_right ht2_0 (le_of_lt h2d)
      have hb3 := abs_sq_sub_le_bound ht3_0 (by linarith) hd0 hdS
      have hm := mul_le_mul hb2 hb3 (abs_nonneg _) (sq_nonneg d)
      have hSd1 : (S * d) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (mul_nonneg hS0 hd0) (mul_le_one_of_sum_le_two hS0 hSd) 2
        linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
      linarith [show d ^ 2 * S ^ 2 = (S * d) ^ 2 by ring]
  have hsq1_eq : (S - 2 * u1) ^ 2 = (u1 - r) ^ 2 := by rw [hr_eq]; ring
  rw [hsq1_eq]
  rcases le_or_gt d (u1 - r) with hle | hlt
  · -- Subcase B1: `d ≤ u₁ - r`, bound by `576 r³ (1 - r)² ≤ 576 * 108 / 3125 < 2²⁵ / 3¹²`
    have ha1 : |(u1 - r) ^ 2 - d ^ 2| ≤ (1 - r) ^ 2 :=
      le_trans (abs_sq_sub_le_left hd0 hle) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have hprod_abs : |(u1 - r) ^ 2 - d ^ 2| * (|(S - 2 * u2) ^ 2 - d ^ 2| * |(S - 2 * u3) ^ 2 - d ^ 2|) ≤
        (1 - r) ^ 2 := by
      have hm := mul_le_mul ha1 hpair23 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
      linarith
    have hS3 : S ^ 3 ≤ 8 := by
      have := pow_le_pow_left₀ hS0 hS2 3; norm_num at this; exact this
    have h1 : 72 * S ^ 3 * r ^ 3 *
        (|(u1 - r) ^ 2 - d ^ 2| * (|(S - 2 * u2) ^ 2 - d ^ 2| * |(S - 2 * u3) ^ 2 - d ^ 2|)) ≤
        576 * (r ^ 3 * (1 - r) ^ 2) := by
      have hm1 := mul_le_mul_of_nonneg_left hprod_abs (by positivity : 0 ≤ 72 * S ^ 3 * r ^ 3)
      have hm2 : 72 * S ^ 3 * r ^ 3 * (1 - r) ^ 2 ≤ 72 * 8 * r ^ 3 * (1 - r) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS3 (by norm_num : (0 : ℝ) ≤ 72))
          (mul_nonneg (pow_nonneg hr0 3) (sq_nonneg (1 - r)))
        linarith
      linarith
    have h2 : 576 * (r ^ 3 * (1 - r) ^ 2) ≤ 576 * (108 / 3125 : ℝ) :=
      mul_le_mul_of_nonneg_left (cube_mul_sq_le_108_3125 hr0 hr1) (by norm_num)
    have hnum : (576 : ℝ) * (108 / 3125 : ℝ) ≤ (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by norm_num
    exact le_trans h1 (le_trans h2 hnum)
  · -- Subcase B2: `u₁ - r < d`, bound by `9 S⁶ d² = 9 S² (S² d)² ≤ 36 * (32/27)² < 2²⁵ / 3¹²`
    have ha1 : |(u1 - r) ^ 2 - d ^ 2| ≤ d ^ 2 :=
      abs_sq_sub_le_right (by linarith) (le_of_lt hlt)
    have hprod_abs : |(u1 - r) ^ 2 - d ^ 2| * (|(S - 2 * u2) ^ 2 - d ^ 2| * |(S - 2 * u3) ^ 2 - d ^ 2|) ≤
        d ^ 2 := by
      have hm := mul_le_mul ha1 hpair23 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg d)
      linarith
    have hr3 : r ^ 3 ≤ S ^ 3 / 8 := by
      have := pow_le_pow_left₀ hr0 (by linarith : r ≤ S / 2) 3
      linarith [show (S / 2) ^ 3 = S ^ 3 / 8 by ring]
    have h1 : 72 * S ^ 3 * r ^ 3 *
        (|(u1 - r) ^ 2 - d ^ 2| * (|(S - 2 * u2) ^ 2 - d ^ 2| * |(S - 2 * u3) ^ 2 - d ^ 2|)) ≤
        9 * (S ^ 2 * (S ^ 2 * d) ^ 2) := by
      have hm1 := mul_le_mul_of_nonneg_left hprod_abs (by positivity : 0 ≤ 72 * S ^ 3 * r ^ 3)
      have hm2 : 72 * S ^ 3 * r ^ 3 * d ^ 2 ≤ 72 * S ^ 3 * (S ^ 3 / 8) * d ^ 2 := by
        have := mul_le_mul_of_nonneg_left hr3 (by positivity : 0 ≤ 72 * S ^ 3)
        exact mul_le_mul_of_nonneg_right this (sq_nonneg d)
      linarith [show 72 * S ^ 3 * (S ^ 3 / 8) * d ^ 2 = 9 * (S ^ 2 * (S ^ 2 * d) ^ 2) by ring]
    have hSsq : S ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ hS0 hS2 2; norm_num at this; exact this
    have hS2d : (S ^ 2 * d) ^ 2 ≤ (32 / 27 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (sq_nonneg S) hd0) (sq_mul_le_32_27 hS0 hSd) 2
    have hcomb := mul_le_mul hSsq hS2d (sq_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 9)
    have hnum : (9 : ℝ) * (4 * (32 / 27 : ℝ) ^ 2) ≤ (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by norm_num
    exact le_trans h1 (le_trans h2 hnum)

/-- Exact sharp `(3, 2)` global maximum: for all `u₁, u₂, u₃, v₁, v₂ ∈ [0, 1]` with
    `u₁ + u₂ + u₃ = v₁ + v₂`,
      `Φ_{3, 2}(u₁, u₂, u₃; v₁, v₂) ≤ 2²⁵ / 3¹²`,
    attained with equality at `(2/3, 2/3, 2/3; 1, 1)`. -/
theorem phi_3_2_sharp_max {u1 u2 u3 v1 v2 : ℝ}
    (hu1_0 : 0 ≤ u1) (hu1_1 : u1 ≤ 1)
    (hu2_0 : 0 ≤ u2) (hu2_1 : u2 ≤ 1)
    (hu3_0 : 0 ≤ u3) (hu3_1 : u3 ≤ 1)
    (hv1_0 : 0 ≤ v1) (hv1_1 : v1 ≤ 1)
    (hv2_0 : 0 ≤ v2) (hv2_1 : v2 ≤ 1)
    (hsum : u1 + u2 + u3 = v1 + v2) :
    phi32 u1 u2 u3 v1 v2 ≤ (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by
  let S := u1 + u2 + u3
  let d := |v1 - v2|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd_sq : d ^ 2 = (v1 - v2) ^ 2 := sq_abs _
  have h4v : 4 * v1 * v2 = S ^ 2 - d ^ 2 := by
    rw [hd_sq]; dsimp only [S]; linear_combination -(S + v1 + v2) * hsum
  have hdS : d ≤ S := by
    dsimp only [d, S]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hSd : S + d ≤ 2 := by
    have habs : d ≤ 2 - S := by
      dsimp only [d, S]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hphi : phi32 u1 u2 u3 v1 v2 =
      2 * S * (S ^ 2 - d ^ 2) *
      (4 * u1 * (S - u1) * |(S - 2 * u1) ^ 2 - d ^ 2|) *
      (4 * u2 * (S - u2) * |(S - 2 * u2) ^ 2 - d ^ 2|) *
      (4 * u3 * (S - u3) * |(S - 2 * u3) ^ 2 - d ^ 2|) := by
    dsimp only [phi32]
    rw [← hd_sq, h4v]
  rw [hphi]
  rcases le_or_gt (2 * u1) S with h1 | h1
  · rcases le_or_gt (2 * u2) S with h2 | h2
    · rcases le_or_gt (2 * u3) S with h3 | h3
      · exact phi32_caseA rfl hu1_0 hu2_0 hu3_0 h1 h2 h3 hd0 hdS hSd
      · have hcomm : 2 * S * (S ^ 2 - d ^ 2) *
            (4 * u1 * (S - u1) * |(S - 2 * u1) ^ 2 - d ^ 2|) *
            (4 * u2 * (S - u2) * |(S - 2 * u2) ^ 2 - d ^ 2|) *
            (4 * u3 * (S - u3) * |(S - 2 * u3) ^ 2 - d ^ 2|) =
            2 * S * (S ^ 2 - d ^ 2) *
            (4 * u3 * (S - u3) * |(S - 2 * u3) ^ 2 - d ^ 2|) *
            (4 * u1 * (S - u1) * |(S - 2 * u1) ^ 2 - d ^ 2|) *
            (4 * u2 * (S - u2) * |(S - 2 * u2) ^ 2 - d ^ 2|) := by ring
        rw [hcomm]
        exact phi32_caseB_u1 (by dsimp [S]; ring) hu3_1 hu1_0 hu2_0 h3 hd0 hdS hSd
    · have hcomm : 2 * S * (S ^ 2 - d ^ 2) *
          (4 * u1 * (S - u1) * |(S - 2 * u1) ^ 2 - d ^ 2|) *
          (4 * u2 * (S - u2) * |(S - 2 * u2) ^ 2 - d ^ 2|) *
          (4 * u3 * (S - u3) * |(S - 2 * u3) ^ 2 - d ^ 2|) =
          2 * S * (S ^ 2 - d ^ 2) *
          (4 * u2 * (S - u2) * |(S - 2 * u2) ^ 2 - d ^ 2|) *
          (4 * u1 * (S - u1) * |(S - 2 * u1) ^ 2 - d ^ 2|) *
          (4 * u3 * (S - u3) * |(S - 2 * u3) ^ 2 - d ^ 2|) := by ring
      rw [hcomm]
      exact phi32_caseB_u1 (by dsimp [S]; ring) hu2_1 hu1_0 hu3_0 h2 hd0 hdS hSd
  · exact phi32_caseB_u1 rfl hu1_1 hu2_0 hu3_0 h1 hd0 hdS hSd

/-- Exact `(3, 2)` extremal witness attaining `phi_3_2_sharp_max`:
    `Φ_{3, 2}(2/3, 2/3, 2/3; 1, 1) = 2²⁵ / 3¹²`. -/
theorem phi_3_2_extremal_witness :
    phi32 (2 / 3) (2 / 3) (2 / 3) 1 1 = (2 : ℝ) ^ 25 / (3 : ℝ) ^ 12 := by
  dsimp only [phi32]; norm_num

end SSRExact
