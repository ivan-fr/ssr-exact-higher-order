# Exact Higher-Order Separation Constants for Sums of Radicals (`SSRExact`)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](lean/)
[![Axioms: Standard Only](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](lean/check_axioms.lean)
[![Sorry: 0](https://img.shields.io/badge/sorry-0-brightgreen.svg)](lean/)
[![Verifier: Passing](https://img.shields.io/badge/Verifier-80--digit%20stdlib-brightgreen.svg)](verifier/verify_all.py)

A brand-new, self-contained **Lean 4.36.0 + Mathlib** formalization and accompanying AMS research paper establishing **four new families of exact higher-order separation theorems for sums of radicals**, substantially advancing prior results in `ssr-k3-lower-bounds-v3` (Zenodo `10.5281/zenodo.24778790` / `hexagon:2611.01275v2`), Qian–Wang (2006), Cheng (2006), and Cheng–Li (2011).

---

## Key Breakthroughs (All Kernel-Verified in Lean 4.36.0)

| Pillar | Result | Prior Best | New Exact / Certified Result | Improvement |
| :--- | :--- | :--- | :--- | :--- |
| **1. Exact $k=4$ Window** | Narrow-window constant $C_4$ ($L \le m^{1/4}$) | $5/64 = 0.078125$ (`v3`) | **$45/8 = 5.625$ (exact, sharp)** | **$72\times$** |
| **1. PTE-4 Divisibility** | Integer quartic PTE jump $\Delta e_4, \Delta p_4$ | — | **$36 \mid \Delta e_4$, $144 \mid \Delta p_4$ (sharp)** | New |
| **2. All $r$-th Roots** | Unified $k=4$ exact constant $C_4(1/r)$ | Square roots only | **$6(r-1)(2r-1)(3r-1)/r^4$ ($\forall r \ge 2$)** | New |
| **2. Cube Roots** | Sharp $k=2,3,4$ cube-root constants | — | **$C_2 = 2/9,\; C_3 = 20/27,\; C_4 = 160/27$** | New |
| **3. 4th-Moment Parseval** | All-$k$ norm product $\Phi_3$ | $7.25 \times 10^{10}$ (`BipartiteSOS`) | **$\le 4.2 \times 10^9$** | **$17.2\times$** |
| **3. 4th-Moment Parseval** | All-$k$ norm product $\Phi_4$ | $1.41 \times 10^{50}$ (`BipartiteSOS`) | **$\le 5.6 \times 10^{46}$** | **$2{,}510\times$** |
| **3. 4th-Moment Parseval** | All-$k$ norm product $\Phi_5$ | $2.06 \times 10^{224}$ (`BipartiteSOS`) | **$\le 8.0 \times 10^{216}$** | **$2.57 \times 10^7\times$** |
| **3. Extremal Collapse** | Exact 127-factor collapse of $\Phi_4$ | — | **$\max \Phi_4 > 8.6937 \times 10^{22}$** | New |
| **4. Asymmetric $(3,1)$** | Exact global max $\max \Phi_{3,1}$ | $2^7 = 128$ (triangle) | **$1024/729$ (exact, sharp)** | **$91.1\times$** |
| **4. Asymmetric $(4,1)$** | Exact global max $\max \Phi_{4,1}$ | $2^{15} = 32{,}768$ (triangle) | **$81/128$ (exact, sharp)** | **$51{,}780\times$** |
| **4. Asymmetric $(3,2)$** | Universal bound & sharp witness $\Phi_{3,2}$ | $4^{15} = 1.07 \times 10^9$ (triangle) | **$\le 1024$ (witness $2^{25}/3^{12} \approx 63.14$)** | **$> 1.04 \times 10^6\times$** |

---

## Repository Structure

```text
ssr-exact-higher-order/
├── lean/
│   ├── lean-toolchain               # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                # SSRExact library definition
│   ├── SSRExact.lean                # Root import file
│   ├── check_axioms.lean            # Automated #print axioms audit (44 theorems)
│   └── SSRExact/
│       ├── PTE4Divisibility.lean    # 36 | Δe₄, 144 | Δp₄, 6 | Δp₃, sharp witness
│       ├── QuarticInterlacing.lean  # Strict cubic/quartic interlacing, Rolle 3-convexity & 4-concavity
│       ├── RthRootsExact.lean       # Unified exact C_k(α) for all α ∈ (0,1) & r-th roots (k=2,3,4)
│       ├── K4NarrowExact.lean       # Full uniform k=4 window theorem C₄ = 45/8 (L ≤ m^{1/4})
│       ├── Parseval4thMoment.lean   # All-k 4th-moment Parseval, Hölder U₂³ ≤ S² U₄, cubic AM–GM bounds
│       ├── AsymmetricExact.lean     # Exact sharp (2,1), (3,1), (4,1) maxima & (3,2) bound/witness
│       └── Phi4Extremizer.lean      # Exact 15-factor Φ₃ & 127-factor Φ₄ collapses + barriers
├── verifier/
│   └── verify_all.py                # Independent zero-dependency 80-digit & exact rational verifier
├── paper/
│   ├── SSR_Exact_Higher_Order.tex   # Publication-grade AMS LaTeX manuscript
│   └── SSR_Exact_Higher_Order.pdf   # Compiled PDF
└── .github/workflows/ci.yml         # Automated Lean 4 + Python CI
```

---

## Quick Verification

### 1. Independent Python Verifier (stdlib only, < 0.2s)
```bash
python3 verifier/verify_all.py
```

### 2. Full Lean 4.36.0 Kernel Check & Axiom Audit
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
