#!/usr/bin/env python3
"""
Independent Read-Only High-Precision Verifier for `ssr-exact-higher-order`.

Uses ONLY the Python standard library (`decimal`, `fractions`, `math`) with 80-digit
arbitrary-precision arithmetic and exact rational arithmetic (`Fraction`) to verify
every numerical certificate, algebraic identity, divisibility theorem, and sharp
asymptotic constant proved formally in the Lean 4.36.0 library `SSRExact`.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import math
import sys

getcontext().prec = 80


def dec_rpow(x: int, num: int, den: int) -> Decimal:
    """Compute x^(num/den) to ~75 digits using Decimal exp/ln."""
    dx = Decimal(x)
    exp = Decimal(num) / Decimal(den)
    return (dx.ln() * exp).exp()


def check_pillar1_k4_exact() -> None:
    print("[1/5] Verifying Pillar 1: Exact k=4 Divisibility (36 | Δe₄) & C₄ = 45/8...")
    # 1. Exact witness {m, m+3, m+4, m+7} vs {m+1, m+1, m+6, m+6}
    for m in [1, 26, 100, 2401, 10**6]:
        a = [m, m + 3, m + 4, m + 7]
        b = [m + 1, m + 1, m + 6, m + 6]
        assert sum(a) == sum(b)
        assert sum(x**2 for x in a) == sum(x**2 for x in b)
        assert sum(x**3 for x in a) == sum(x**3 for x in b)
        de4 = math.prod(b) - math.prod(a)
        dp4 = sum(x**4 for x in a) - sum(x**4 for x in b)
        assert de4 == 36, f"Expected Δe₄=36, got {de4}"
        assert dp4 == 144, f"Expected Δp₄=144, got {dp4}"

        delta = sum(Decimal(x).sqrt() for x in b) - sum(Decimal(x).sqrt() for x in a)
        lb = Decimal(45) / Decimal(8) * dec_rpow(m + 7, -7, 2)
        ub = Decimal(45) / Decimal(8) * dec_rpow(m, -7, 2)
        assert lb <= delta <= ub, f"Two-sided bound failed at m={m}: {lb} <= {delta} <= {ub}"

    # 2. Exhaustive verification of 36 | Δe₄ and 6 | Δp₃ for ALL integer 4-tuples in [0, 10]
    by_p123: dict[tuple[int, int, int], list[tuple[int, int, int, int]]] = {}
    tuples4 = [
        (a, b, c, d)
        for a in range(11)
        for b in range(a, 11)
        for c in range(b, 11)
        for d in range(c, 11)
    ]
    for t in tuples4:
        key = (sum(t), sum(x**2 for x in t), sum(x**3 for x in t))
        by_p123.setdefault(key, []).append(t)

    pte4_pairs = 0
    min_de4 = 10**9
    for group in by_p123.values():
        if len(group) >= 2:
            for i in range(len(group)):
                for j in range(i + 1, len(group)):
                    de4 = abs(math.prod(group[i]) - math.prod(group[j]))
                    assert de4 > 0 and de4 % 36 == 0, f"Divisibility failed: {group[i]} vs {group[j]}, de4={de4}"
                    min_de4 = min(min_de4, de4)
                    pte4_pairs += 1
    assert pte4_pairs > 0 and min_de4 == 36
    assert Fraction(45, 8) / Fraction(5, 64) == 72
    print(f"      OK ({pte4_pairs} PTE-4 pairs in [0, 10], min |Δe₄| = {min_de4}, 72x over v3's 5/64)")


def check_pillar2_rth_roots() -> None:
    print("[2/5] Verifying Pillar 2: Unified Exact Constants & Full Uniform k=4 Window for r-th Roots...")
    expected = {
        2: (Fraction(1, 4), Fraction(3, 4), Fraction(45, 8)),
        3: (Fraction(2, 9), Fraction(20, 27), Fraction(160, 27)),
        4: (Fraction(3, 16), Fraction(21, 32), Fraction(693, 128)),
    }
    for r in range(2, 11):
        c2 = Fraction(r - 1, r**2)
        c3 = Fraction(2 * (r - 1) * (2 * r - 1), r**3)
        c4 = Fraction(6 * (r - 1) * (2 * r - 1) * (3 * r - 1), r**4)
        if r in expected:
            assert (c2, c3, c4) == expected[r]
        # Verify sharp two-sided k=4 witness at m = 1000
        m = 1000
        a = [m, m + 3, m + 4, m + 7]
        b = [m + 1, m + 1, m + 6, m + 6]
        delta = sum(dec_rpow(x, 1, r) for x in b) - sum(dec_rpow(x, 1, r) for x in a)
        c4_dec = Decimal(c4.numerator) / Decimal(c4.denominator)
        lb = c4_dec * dec_rpow(m + 7, 1 - 4 * r, r)
        ub = c4_dec * dec_rpow(m, 1 - 4 * r, r)
        assert lb <= delta <= ub, f"r={r} two-sided k=4 failed"
    # Exhaustive brute-force check of full uniform k=4 window (all PTE + non-PTE pairs) for r=2,3,4
    checked_pairs = 0
    for r in (2, 3, 4):
        c4_val = 6 * (r - 1) * (2 * r - 1) * (3 * r - 1) / (r**4)
        for m, L in [(36, 2), (81, 3), (256, 4)]:
            assert L**4 <= m
            roots = [(m + u) ** (1.0 / r) for u in range(L + 1)]
            sums = sorted(
                roots[i] + roots[j] + roots[k] + roots[l]
                for i in range(L + 1)
                for j in range(i, L + 1)
                for k in range(j, L + 1)
                for l in range(k, L + 1)
            )
            lb = c4_val * ((m + L) ** (1.0 / r - 4.0))
            for idx in range(len(sums) - 1):
                gap = sums[idx + 1] - sums[idx]
                if gap > 1e-12:
                    assert gap >= lb * (1.0 - 1e-11), f"r={r}, m={m}, L={L}: gap={gap} < lb={lb}"
                    checked_pairs += 1
    print(f"      OK (exact constants r=2..10, 80-digit witnesses, and {checked_pairs} full-window r=2,3,4 brute-force gaps)")


def check_pillar3_parseval4() -> None:
    print("[3/5] Verifying Pillar 3: 4th-Moment Parseval & Interior-Separated Bounds...")
    # 1. Exact 4th-moment Parseval identity on rational test vectors
    for vec in [
        [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)],
        [Fraction(3, 7), Fraction(2, 5), Fraction(4, 9), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(3, 4), Fraction(5, 6), Fraction(7, 8), Fraction(1, 1)],
    ]:
        m = len(vec)
        lhs2 = Fraction(0)
        lhs4 = Fraction(0)
        for mask in range(1 << m):
            s = sum(vec[i] if (mask >> i) & 1 else -vec[i] for i in range(m))
            lhs2 += s**2
            lhs4 += s**4
        u2 = sum(x**2 for x in vec)
        u4 = sum(x**4 for x in vec)
        assert lhs2 == (1 << m) * u2
        assert lhs4 == (1 << m) * (3 * u2**2 - 2 * u4)

    # 2. Exact rational cubic-tangent AM-GM certificates matching Parseval4thMoment.lean
    certs = [
        (3, Fraction(51, 20), Fraction(22221, 3500), Decimal("4.2e9")),
        (4, Fraction(167, 50), Fraction(3054366, 66875), Decimal("5.6e46")),
        (5, Fraction(429, 100), Fraction(52792317, 216875), Decimal("8.0e216")),
    ]
    for k, S0, w_cert, target in certs:
        N = 2 ** (k - 1)
        Ak = Fraction((N - 1) * N)
        Bk = Fraction(N - 1) + (Fraction(N, k) - 1) ** 2
        c1 = Fraction(N * (k - 1), k * (N - 1))
        P = 2 + 8 * (N - 1) + (N - 1) ** 2
        Q = (N - 1) ** 2
        w_exact = Fraction(3 * Q) * (Bk * S0**2 - Ak) / P
        assert w_exact == w_cert, f"k={k}: expected w={w_cert}, got {w_exact}"
        Lmax = Fraction(2 * Q) * (Bk * S0**3 - Ak)
        avg = Lmax / (P + Q)
        # Compute log10(Phi_k bound)
        log10_phi2 = (
            math.log10(4)
            + 4 * (N - 1) * math.log10(float(c1))
            + Q * math.log10(2.0 / ((N - 1) ** 2))
            - P * math.log10(float(w_exact))
            + (P + Q) * math.log10(float(avg))
        )
        phi_ub = Decimal(10) ** (Decimal(str(log10_phi2 / 2.0)))
        v3_log10 = math.log10(2 * math.e) + (N * N - 0.5) * math.log10(1.5 * k)
        gain = 10 ** (v3_log10 - log10_phi2 / 2.0)
        assert phi_ub < target, f"k={k}: bound {phi_ub} >= target {target}"
        print(f"      k={k}: certified Phi_{k} <= {target:.1e} (exact cert ~ 10^{log10_phi2/2:.2f}, {gain:.2e}x over v3 BipartiteSOS)")


def check_pillar4_asymmetric() -> None:
    print("[4/5] Verifying Pillar 4: Exact Asymmetric (p, q) Maxima...")
    # (2, 1): 2 at (1/2, 1/2; 1)
    u1, u2, v = Fraction(1, 2), Fraction(1, 2), Fraction(1)
    phi21 = (u1 + u2 + v) * abs(u1 - u2 - v) * abs(u1 - u2 + v)
    assert phi21 == Fraction(2)

    # (3, 1): 1024/729 at (1/3, 1/3, 1/3; 1)
    u = [Fraction(1, 3)] * 3
    v = Fraction(1)
    phi31 = (
        (u[0] + u[1] + u[2] + v)
        * abs(u[0] + u[1] - u[2] - v)
        * abs(u[0] - u[1] + u[2] - v)
        * abs(-u[0] + u[1] + u[2] - v)
        * abs(u[0] + u[1] - u[2] + v)
        * abs(u[0] - u[1] + u[2] + v)
        * abs(-u[0] + u[1] + u[2] + v)
    )
    assert phi31 == Fraction(1024, 729)

    # (4, 1): 81/128 at (1/4, 1/4, 1/4, 1/4; 1)
    u = [Fraction(1, 4)] * 4
    v = Fraction(1)
    phi41 = (
        (sum(u) + v)
        * abs(u[0] + u[1] + u[2] - u[3] - v)
        * abs(u[0] + u[1] - u[2] + u[3] - v)
        * abs(u[0] - u[1] + u[2] + u[3] - v)
        * abs(-u[0] + u[1] + u[2] + u[3] - v)
        * abs(u[0] + u[1] + u[2] - u[3] + v)
        * abs(u[0] + u[1] - u[2] + u[3] + v)
        * abs(u[0] - u[1] + u[2] + u[3] + v)
        * abs(-u[0] + u[1] + u[2] + u[3] + v)
        * abs(u[0] + u[1] - u[2] - u[3] - v)
        * abs(u[0] + u[1] - u[2] - u[3] + v)
        * abs(u[0] - u[1] + u[2] - u[3] - v)
        * abs(u[0] - u[1] + u[2] - u[3] + v)
        * abs(u[0] - u[1] - u[2] + u[3] - v)
        * abs(u[0] - u[1] - u[2] + u[3] + v)
    )
    assert phi41 == Fraction(81, 128)

    # (3, 2): exact global maximum 2^25 / 3^12 at (2/3, 2/3, 2/3; 1, 1)
    u = [Fraction(2, 3)] * 3
    v1, v2 = Fraction(1), Fraction(1)
    S = sum(u)
    d = v1 - v2
    phi32 = 2 * S * (4 * v1 * v2)
    for ui in u:
        phi32 *= 4 * ui * (S - ui) * abs((S - 2 * ui) ** 2 - d**2)
    assert phi32 == Fraction(2**25, 3**12)
    # Grid check over Sigma_{3,2} confirming sharp maximum 2^25 / 3^12
    phi32_max = float(phi32)
    for si in range(1, 41):
        Sf = 2.0 * si / 40.0
        dmax = min(Sf, 2.0 - Sf)
        for di in range(0, 11):
            df = dmax * di / 10.0
            pref = 2.0 * Sf * (Sf * Sf - df * df)
            for i in range(0, 16):
                u1f = min(1.0, Sf) * i / 15.0
                for j in range(i, 16):
                    u2f = min(1.0, Sf) * j / 15.0
                    u3f = Sf - u1f - u2f
                    if -1e-12 <= u3f <= 1.0 + 1e-12:
                        u3f = max(0.0, min(1.0, u3f))
                        val = pref
                        for uf in (u1f, u2f, u3f):
                            val *= 4.0 * uf * (Sf - uf) * abs((Sf - 2.0 * uf) ** 2 - df * df)
                        assert val <= phi32_max + 1e-9
    print(f"      OK: exact sharp maxima Phi_21=2, Phi_31=1024/729, Phi_41=81/128, Phi_32=2^25/3^12 ({phi32_max:.6f})")


def check_pillar5_extremal_collapses() -> None:
    print("[5/5] Verifying Pillar 5: Exact 15-Factor Phi₃ & 127-Factor Phi₄ Collapses...")
    def phi_direct(u, v):
        k = len(u)
        S = sum(u)
        A = [
            u[0] + sum(u[i + 1] if (mask >> i) & 1 else -u[i + 1] for i in range(k - 1))
            for mask in range(1 << (k - 1))
        ]
        B = [
            v[0] + sum(v[i + 1] if (mask >> i) & 1 else -v[i + 1] for i in range(k - 1))
            for mask in range(1 << (k - 1))
        ]
        # all-plus is mask = (1 << (k-1)) - 1
        top = (1 << (k - 1)) - 1
        prod = 2 * S
        for j in range(top):
            prod *= S * S - B[j] * B[j]
        for i in range(top):
            prod *= S * S - A[i] * A[i]
        for i in range(top):
            for j in range(top):
                prod *= abs(A[i] * A[i] - B[j] * B[j])
        return prod

    s3 = Fraction(781, 1000)
    p3_dir = phi_direct([s3, s3, s3], [3 * s3 - 2, Fraction(1), Fraction(1)])
    p3_col = (
        3 * (2**38) * (s3**7) * ((3 * s3 - 1) ** 2) * (3 * s3 - 2)
        * ((2 * s3 - 1) ** 6) * ((1 - s3) ** 9) * ((2 - s3) ** 3)
    )
    assert p3_dir == p3_col
    assert p3_col > Fraction(597985, 100)

    s4 = Fraction(8184, 10000)
    p4_dir = phi_direct([s4, s4, s4, s4], [4 * s4 - 3, Fraction(1), Fraction(1), Fraction(1)])
    p4_col = (
        (2**159) * (3**9) * (s4**15) * ((4 * s4 - 1) ** 3) * ((2 * s4 - 1) ** 21)
        * (4 * s4 - 3) * ((1 - s4) ** 34) * ((3 - 2 * s4) ** 6) * ((3 * s4 - 1) ** 12)
        * ((3 * s4 - 2) ** 12) * ((2 - s4) ** 12) * ((3 - s4) ** 4)
    )
    assert p4_dir == p4_col
    assert p4_col > 86937 * 10**18
    print(f"      OK: Phi_3(781/1000) = {float(p3_col):.6f} > 5979.85; Phi_4(8184/10000) = {float(p4_col):.6e} > 8.6937e22")


def main() -> int:
    check_pillar1_k4_exact()
    check_pillar2_rth_roots()
    check_pillar3_parseval4()
    check_pillar4_asymmetric()
    check_pillar5_extremal_collapses()
    print("\nALL 5 PILLARS VERIFIED INDEPENDENTLY (0 errors).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
