# Higher-Order Narrow-Window Separation and Galois Norm Bounds for Sums of Radicals (`SSRExact`)

[![CI](https://github.com/ivan-fr/ssr-exact-higher-order/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/ssr-exact-higher-order/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](lean/)
[![Axioms: Standard Only](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](lean/check_axioms.lean)
[![Sorry: 0](https://img.shields.io/badge/sorry-0-brightgreen.svg)](lean/)

A self-contained **Lean 4.36.0 + Mathlib** formalization (**48 kernel-audited theorems across 7 modules**, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`), zero-dependency Python verifier, and AMS manuscript studying four families of separation and norm-product bounds for sums of radicals.

---

## Scope, Attribution, and Main Results

We distinguish clearly between classical number-theoretic ingredients formalized here for the first time in Lean 4 and our new separation / optimization theorems:

- **Classical Tarry–Escott divisibility (formalized in Lean 4):** The integer divisibility laws $4 \mid \Delta e_3$ and $36 \mid \Delta e_4$ ($144 \mid \Delta p_4$) for ideal Prouhet–Tarry–Escott (PTE) pairs are classical results on the Tarry–Escott constant $C_n$ (Kleiman 1975; Rees–Smyth 1990, proving $p^{k+1} \mid C_n$ for $p < n/k$; see also Coppersmith–Mossinghoff–Scheinerman–VanderKam 2023, `arXiv:2304.11254`). We give an elementary, self-contained Lean 4 formalization of $36 \mid \Delta e_4$, $6 \mid \Delta p_3$, strict quartic interlacing, and Rolle $4$-concavity.
- **Our main contributions:**
  1. **Full uniform $k=4$ narrow-window theorem for ALL real powers $x^\alpha$ ($\alpha \in (0,1)$) and ALL $r$-th roots ($r \ge 2$):** Covering **both PTE and all three non-PTE regimes** ($\Delta p_1 \neq 0$, $\Delta p_2 \neq 0$, $\Delta p_3 \neq 0$) simultaneously, we prove the exact optimal leading constant
     $$C_4(\alpha) = 6\alpha(1-\alpha)(2-\alpha)(3-\alpha), \qquad C_4(1/r) = \frac{6(r-1)(2r-1)(3r-1)}{r^4}$$
     uniformly for all $m \ge 36, 1 \le L, L^4 \le m$ (and automatically for all $m \ge 1, 3 \le L, L^4 \le m$), matched asymptotically by $\{m, m+3, m+4, m+7\}$ vs $\{m+1, m+1, m+6, m+6\}$. For square roots ($r=2$), we also prove the sharpened threshold $m \ge 26$ with sharp constant $C_4 = 45/8$ (a $72\times$ improvement over our earlier non-sharp bound $5/64$ in `ssr-k3-lower-bounds-v3`).
  2. **All-$k$ 4th-moment Walsh–Hadamard Parseval norm-method bounds:** Combining the exact 4th-moment Parseval identity $\sum_{\sigma \in \{\pm 1\}^m}(\sum \sigma_i z_i)^4 = 2^m(3 U_2^2 - 2 U_4)$, Hölder's moment inequality $U_2^3 \le S^2 U_4$, and a 3-block interior-separated AM–GM decomposition improves the constant of `BipartiteSOS` from `ssr-k3-lower-bounds-v3` by $17.2\times$ at $k=3$, $2\,510\times$ at $k=4$, and $2.57 \times 10^7\times$ at $k=5$ (leaving the Galois norm-method exponent $2^{2k-1}-1$ unchanged). We also formalize exact 15-factor and 127-factor algebraic collapses of $\Phi_3$ and $\Phi_4$, certifying the extremal lower barriers $\max \Phi_3 > 5979.85$ and $\max \Phi_4 > 8.6937 \times 10^{22}$.
  3. **Exact sharp global maximum for asymmetric $(3,2)$ norm products:** On the critical hypersurface $\Sigma_{3,2} = \{u \in [0,1]^3, v \in [0,1]^2 : \sum u_i = \sum v_j\}$, we prove the exact global maximum
     $$\max_{\Sigma_{3,2}} \Phi_{3,2}(u; v) = \frac{2^{25}}{3^{12}} \approx 63.1385836,$$
     attained at $(\frac{2}{3}, \frac{2}{3}, \frac{2}{3}; 1, 1)$, alongside the elementary AM–GM global maxima $\max \Phi_{2,1} = 2$, $\max \Phi_{3,1} = 1024/729$, and $\max \Phi_{4,1} = 81/128$.

---

## Summary Table (All Theorems Kernel-Verified in Lean 4.36.0)

| Component | Theorem(s) | Statement / Bound | Status / Reference |
| :--- | :--- | :--- | :--- |
| **PTE-4 Divisibility** | `pte4_e4_diff_dvd_36`, `pte4_p3_diff_dvd_six` | $36 \mid \Delta e_4$, $144 \mid \Delta p_4$, $6 \mid \Delta p_3$ | Classical (Rees–Smyth 1990); Lean 4 formalization |
| **Uniform $k=4$ Window ($\sqrt{\cdot}$)** | `k4_narrow_window_exact_45_8`, `k4_sqrt_upper_sharp_45_8` | Sharp $C_4 = 45/8$ for all $m \ge 26, L^4 \le m$ (all PTE & non-PTE) | $72\times$ over our `v3` ($5/64$) |
| **Uniform $k=4$ Window ($x^\alpha, \sqrt[r]{\cdot}$)** | `rpow_k4_narrow_window_exact`, `rth_root_k4_narrow_window_exact` | Sharp $C_4(1/r) = \frac{6(r-1)(2r-1)(3r-1)}{r^4}$ for all $r \ge 2$, $m \ge 36$ (or $L \ge 3$), $L^4 \le m$ | Full window (PTE + non-PTE) |
| **Cube Roots ($k=4$)** | `cube_root_k4_sharp_160_27` | Sharp $C_4(1/3) = 160/27$ (witness & full window) | Specialization of $C_4(1/r)$ |
| **4th-Moment Parseval ($k=3$)** | `k3_interior_parseval4_bound` | $\Phi_3 \le 4.2 \times 10^9$ | $17.2\times$ over `v3` `BipartiteSOS` ($7.25 \times 10^{10}$) |
| **4th-Moment Parseval ($k=4$)** | `k4_interior_parseval4_bound` | $\Phi_4 \le 5.6 \times 10^{46}$ | $2\,510\times$ over `v3` `BipartiteSOS` ($1.41 \times 10^{50}$) |
| **4th-Moment Parseval ($k=5$)** | `k5_interior_parseval4_bound` | $\Phi_5 \le 8.0 \times 10^{216}$ | $2.57 \times 10^7\times$ over `v3` `BipartiteSOS` ($2.06 \times 10^{224}$) |
| **Extremal Collapses** | `phi3_collapsed_exact`, `phi4_collapsed_exact`, `phi4_extremal_barrier` | Exact 15- and 127-factor collapses; $\max \Phi_3 > 5979.85$, $\max \Phi_4 > 8.6937 \times 10^{22}$ | Certified norm-method barriers |
| **Asymmetric $(3,2)$** | `phi_3_2_sharp_max`, `phi_3_2_extremal_witness` | Exact sharp $\max_{\Sigma_{3,2}} \Phi_{3,2} = 2^{25}/3^{12} \approx 63.1386$ | Multi-regime box proof (exact) |
| **Asymmetric $(p,1)$** | `phi_2_1_sharp_max`, `phi_3_1_sharp_max`, `phi_4_1_sharp_max` | Exact $\max \Phi_{2,1}=2$, $\max \Phi_{3,1}=1024/729$, $\max \Phi_{4,1}=81/128$ | Elementary AM–GM companions |

---

## Repository Structure

```text
ssr-exact-higher-order/
├── lean/
│   ├── lean-toolchain               # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                # SSRExact library definition
│   ├── lake-manifest.json           # Pinned Mathlib revision
│   ├── SSRExact.lean                # Root import file
│   ├── check_axioms.lean            # Automated #print axioms audit (48 theorems)
│   └── SSRExact/
│       ├── PTE4Divisibility.lean    # Lean 4 formalization of 36 | Δe₄ (Rees–Smyth 1990), 6 | Δp₃
│       ├── QuarticInterlacing.lean  # Strict cubic/quartic interlacing, Rolle 3-convexity & 4-concavity
│       ├── RthRootsExact.lean       # Unified PTE bounds + full uniform k=4 window for all x^α and r-th roots
│       ├── K4NarrowExact.lean       # Sharpened m ≥ 26 uniform k=4 window theorem for square roots (C₄ = 45/8)
│       ├── Parseval4thMoment.lean   # All-k 4th-moment Parseval, Hölder U₂³ ≤ S² U₄, cubic AM–GM bounds
│       ├── AsymmetricExact.lean     # Exact sharp (3,2) global max 2²⁵/3¹² & elementary (p,1) maxima
│       └── Phi4Extremizer.lean      # Exact 15-factor Φ₃ & 127-factor Φ₄ collapses + barriers
├── verifier/
│   └── verify_all.py                # Zero-dependency 80-digit, rational, and brute-force verifier
├── paper/
│   ├── SSR_Exact_Higher_Order.tex   # AMS LaTeX manuscript
│   └── SSR_Exact_Higher_Order.pdf   # Compiled PDF
└── .github/workflows/ci.yml         # Automated Lean 4 + Python CI
```

---

## Verification

### 1. Independent Python Verifier (stdlib only)
```bash
python3 verifier/verify_all.py
```

### 2. Full Lean 4.36.0 Kernel Check and Axiom Audit
```bash
cd lean
lake exe cache get
lake build SSRExact
lake env lean check_axioms.lean
```

Every theorem depends strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and **0 custom axioms**.

---

## License

MIT License — see [LICENSE](LICENSE).
