#!/usr/bin/env python3
"""Independent exact verifier for Permutahedra132213 (arXiv:2609.06096v2, Conj. 26).

Verifies from scratch using pure Python stdlib exact arithmetic (int / Fraction)
plus 60-digit Decimal analytic cross-checks (never used to bypass exact gates):
  1. Theorem 3 (H_1 = H_2 = 1), Table 1 (H_3..H_6), K_1..K_6 (eq. 13 == eq. 15), F_1..F_6, alpha_{1..3},
     a_{7,1} = -1/15, alpha_{7,1} = -336, and NonVacuity / ULC / unimodality checks.
  2. Direct permutation counts |Av_d(132, 213)| = 2^{d-1} (d = 1..6) and direct
     lattice-point counts |m P_d cap Z^d| = |2m R_d cap Z^d| = sum 2^q C_{d,q} m^q
     on ({1,2,3,4} x {0,1,2}) union {(3,3)} plus Ehrhart numerator identity.
  3. Pointwise convolution dominance for P_n (eq. 27) on 1 <= n, s <= 14.
  4. Exact finite certificate range 4 <= d <= 229 via pure-int ODE for alpha_{d,j}
     = d! a_{d,j}: a_{d,j} > 0 (j != 1) and 4 a_{d,1} + a_{d,2} > 0, plus exact
     j = 1 sign classification on d = 2..229.
  5. Exact j = 3 sign transition up to d = 1216 via rigorous pure-int outward-rounded
     dyadic interval arithmetic at scale 2^128 (a_{d,3} > 0 for 4 <= d <= 1214,
     a_{1215,3} < 0, a_{1216,3} < 0), cross-checked against the exact full ODE on 4..229.
  6. Direct parsing and independent pure-int re-verification of all 8 Z2Cert records
     in PermutahedraZoneTwo.lean (all 21 checkZ2Cert gates, grid contiguity on
     [3/2, 31/2], dyPowSqCe == dyPowFast, exact rational ratios < 0.8604 < 1), plus
     60-digit Decimal cross-check of endpoint analytic bounds (peak upper bounds use
     classical Fourier inversion on [-pi, pi] with cutoff u_split = pi / 4).

Standalone pure Python 3.10+ standard-library script (zero external runtime dependencies).
Pass --fast to skip the ~77s full d <= 229 ODE and j = 3 (d <= 1216) loops.
"""

from __future__ import annotations

import decimal
import itertools
import json
import math
import operator
import re
import sys
import time
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ZONE2_PATH = ROOT / "Permutahedra132213" / "PermutahedraZoneTwo.lean"
ENGINE_PATH = ROOT / "Permutahedra132213" / "PermutahedraZoneTwoEngine.lean"

ONE_D = 1 << 30
EXPECTED_GRID = [
    Fraction(3, 2), Fraction(31, 20), Fraction(2, 1), Fraction(24, 5),
    Fraction(8, 1), Fraction(11, 1), Fraction(269, 20), Fraction(76, 5),
    Fraction(31, 2),
]

Z2_CONSTS = {
    "cgHi": 439662500, "alphaLo": 314490000, "cp1Hi": 214182000, "cup1Hi": 1111725000,
    "sq2Hi": 1518500250, "sq3Hi": 1859775394, "sq8Hi": 3037000500, "sq32Hi": 6074001000,
    "log64Hi": 4465569000, "log256Hi": 5954092000,
    "r25_61": 2899110823, "r15_61": 1948582688, "r25_115": 1731153030,
    "r25_172": 1462554372, "r25_210": 1378999497,
    "isq20": 240095971, "isq57": 142220579, "isq60": 138619474, "isq61": 137478554,
    "isq115": 100126942, "isq172": 81872047, "isq210": 74095226, "isq229": 70954857,
    "z4Sum": 752862354,
}


def totient(n: int) -> int:
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def poly_mul_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def poly_add_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
            for i in range(n)]


def poly_mul_int(a: list[int], b: list[int], limit: int | None = None) -> list[int]:
    """Exact convolution of arbitrary-precision integer lists."""
    if not a or not b:
        return []
    na, nb = len(a), len(b)
    out_len = na + nb - 1 if limit is None else min(limit, na + nb - 1)
    out = [0] * out_len
    for i in range(min(na, out_len)):
        x = a[i]
        if x:
            jmax = min(nb, out_len - i)
            for j in range(jmax):
                out[i + j] += x * b[j]
    return out


def k_poly_q(d: int) -> list[Fraction]:
    out = [Fraction(0)] * d
    inv_d2 = Fraction(1, d * d)
    for h in range(1, d + 1):
        if d % h != 0:
            continue
        m = d // h
        term = [Fraction(totient(h), math.factorial(m - 1)) * inv_d2]
        for j in range(m - 1):
            term = poly_mul_q(term, [Fraction(m - 1 - j), Fraction(m)])
        out = poly_add_q(out, term)
    return out


def connected_perm_sum_q(d: int) -> list[Fraction]:
    out = [Fraction(0)] * d
    for perm in itertools.permutations(range(d)):
        seen = [False] * d
        lens: list[int] = []
        for i in range(d):
            if not seen[i]:
                c, cur = 0, i
                while not seen[cur]:
                    seen[cur] = True
                    cur = perm[cur]
                    c += 1
                lens.append(c)
        g = math.gcd(*lens)
        r = len(lens)
        w = Fraction(g) * (Fraction(d) ** (r - 2))
        out[r - 1] += w
    inv_fac = Fraction(1, math.factorial(d))
    return [c * inv_fac for c in out]


def check_table1_and_nonvacuity() -> tuple[dict, list[list[Fraction]], list[list[Fraction]]]:
    ks = [None] + [k_poly_q(d) for d in range(1, 8)]
    for d in range(1, 7):
        assert ks[d] == connected_perm_sum_q(d), f"Lemma 12 mismatch at d={d}"
    fs: list[list[Fraction]] = [[Fraction(1)]]
    for d in range(1, 8):
        acc = [Fraction(0)] * d
        for n in range(1, d + 1):
            prod = poly_mul_q([Fraction(n) * c for c in ks[n]], fs[d - n])
            acc = poly_add_q(acc, prod)
        fs.append([c / d for c in acc])
    a_rows: list[list[Fraction]] = [[]]
    for d in range(1, 8):
        row = []
        for j in range(d):
            val = sum(
                ((-1) ** (j - q)) * math.comb(d - 1 - q, j - q) * (1 << q) * fs[d][q]
                for q in range(j + 1)
            )
            row.append(val)
        a_rows.append(row)
    expected_h = {
        1: [1],
        2: [1],
        3: [1, 2, 1],
        4: [1, 12, 18, 1],
        5: [1, 54, 236, 106, 3],
        6: [1, 241, 2529, 3438, 696, 7],
    }
    for d in range(1, 7):
        ref = [[0] * d for _ in range(d)]
        for perm in itertools.permutations(range(d)):
            des = sum(1 for k in range(d - 1) if perm[k] > perm[k + 1])
            ref[perm[0]][des] += 1
        h = [Fraction(0)] * d
        for j in range(d):
            for k in range(d):
                h[k] += a_rows[d][j] * ref[j][k]
        while len(h) > 1 and h[-1] == 0:
            h.pop()
        assert h == [Fraction(x) for x in expected_h[d]], f"H_{d} mismatch: {h}"
        assert a_rows[d][0] == 1 and h[0] == 1
        if d >= 4:
            n_deg = d - 1
            assert all(x > 0 for x in h)
            for k in range(1, n_deg):
                lhs = (h[k - 1] / math.comb(n_deg, k - 1)) * (h[k + 1] / math.comb(n_deg, k + 1))
                rhs = (h[k] / math.comb(n_deg, k)) ** 2
                assert lhs < rhs, f"Strict ULC failed at d={d}, k={k}"
                assert h[k - 1] * h[k + 1] < h[k] ** 2
    assert math.factorial(1) * a_rows[1][0] == 1
    assert [math.factorial(2) * x for x in a_rows[2]] == [2, 0]
    assert [math.factorial(3) * x for x in a_rows[3]] == [6, 0, 6]
    assert a_rows[7][1] == Fraction(-1, 15)
    assert math.factorial(7) * a_rows[7][1] == -336
    return {
        "lemma12_checked_d": "1..6",
        "thm3_H1_H2_and_table1_H3_to_H6": "PASS",
        "a_7_1": str(a_rows[7][1]),
        "alpha_7_1": int(math.factorial(7) * a_rows[7][1]),
    }, fs, a_rows


def avoids_132_213(perm: tuple[int, ...]) -> bool:
    n = len(perm)
    for i in range(n):
        pi = perm[i]
        for j in range(i + 1, n):
            pj = perm[j]
            for k in range(j + 1, n):
                pk = perm[k]
                if (pi < pk < pj) or (pj < pi < pk):
                    return False
    return True


def count_chain_lattice(d: int, m: int) -> int:
    total_sum = m * d * (d - 1)
    upper = 2 * m * (d - 1)
    count = 0

    def rec(idx: int, prev: int, psum: int) -> None:
        nonlocal count
        if idx == d - 1:
            last = total_sum - psum
            if prev <= last <= upper:
                assert m <= m * (d + idx) - last <= m * d
                count += 1
            return
        k = idx + 1
        rem = d - k
        lo = max(prev, m * k * (k - 1) - psum)
        hi = min(upper, (total_sum - psum) // (rem + 1))
        for v in range(lo, hi + 1):
            assert m <= m * (d + idx) - v <= m * d
            rec(idx + 1, v, psum + v)

    rec(0, 0, 0)
    return count


def check_small_geometry(fs: list[list[Fraction]]) -> dict:
    av_counts = {}
    for d in range(1, 7):
        cnt = sum(1 for p in itertools.permutations(range(d)) if avoids_132_213(p))
        assert cnt == (1 << (d - 1)), f"|Av_{d}(132,213)| = {cnt}"
        av_counts[d] = cnt
    expected_h = {1: [1], 2: [1, 0], 3: [1, 2, 1], 4: [1, 12, 18, 1]}
    pairs = [(d, m) for d in (1, 2, 3, 4) for m in (0, 1, 2)] + [(3, 3)]
    lat_counts = {}
    for d, m in pairs:
        cnt = count_chain_lattice(d, m)
        ehr = sum((1 << q) * fs[d][q] * (m ** q) for q in range(d))
        assert ehr == cnt, f"Ehrhart mismatch at ({d},{m}): {cnt} vs {ehr}"
        h_sum = sum(expected_h[d][k] * math.comb(m - k + d - 1, d - 1)
                    for k in range(min(d, m + 1)))
        assert h_sum == cnt, f"h* numerator mismatch at ({d},{m})"
        lat_counts[f"({d},{m})"] = cnt
    return {"av_counts_1_to_6": av_counts, "lattice_counts_verified": len(pairs), "counts": lat_counts}


def check_pkernel_conv_dominance(max_n: int = 14) -> dict:
    pks: dict[int, list[Fraction]] = {}
    cc: dict[int, Fraction] = {}
    for n in range(1, 2 * max_n + 1):
        poly = [Fraction(1, n * n * math.factorial(n - 1))]
        for q in range(1, n):
            poly = poly_mul_q(poly, [Fraction(2 * n - q), Fraction(q)])
        pks[n] = poly
        cc[n] = Fraction(math.comb(2 * n, n), 2 * n * n)
        assert poly[0] == cc[n]
    checks = 0
    for n in range(1, max_n + 1):
        for s in range(n, max_n + 1):
            conv = poly_mul_q(pks[n], pks[s])
            ratio = cc[n] * cc[s] / cc[n + s]
            target = pks[n + s]
            for m, val in enumerate(conv):
                assert val <= ratio * target[m], f"Conv dom failed at ({n},{s},{m})"
                checks += 1
    return {"range": f"1..{max_n}", "coeff_inequalities_passed": checks}


def check_finite_range_d4_to_229(a_rows_ref: list[list[Fraction]]) -> tuple[dict, list[list[int]]]:
    dmax = 229
    fac = [1] * (dmax + 1)
    for i in range(1, dmax + 1):
        fac[i] = fac[i - 1] * i
    phi = [totient(i) if i >= 1 else 0 for i in range(dmax + 1)]
    jtilde: list[list[int]] = [[]]
    for n in range(1, dmax + 1):
        acc = [0] * n
        for h in range(1, n + 1):
            if n % h != 0:
                continue
            m = n // h
            scale = phi[h] * (fac[n - 1] // fac[m - 1])
            poly = [scale]
            for q in range(1, m):
                a0, a1 = m - q, m + q
                nxt = [0] * (len(poly) + 1)
                for idx, v in enumerate(poly):
                    nxt[idx] += v * a0
                    nxt[idx + 1] += v * a1
                poly = nxt
            for _ in range(n - m):
                nxt = [0] * (len(poly) + 1)
                for idx, v in enumerate(poly):
                    nxt[idx] += v
                    nxt[idx + 1] -= v
                poly = nxt
            for idx, v in enumerate(poly):
                acc[idx] += v
        for v in acc:
            assert v % n == 0, f"Non-integral Jtilde at n={n}"
        jtilde.append([v // n for v in acc])

    mul = operator.mul
    alpha: list[list[int]] = [[]]
    arev: list[list[int]] = [[]]
    for d in range(1, dmax + 1):
        row = list(jtilde[d])
        c_row = [0] + [math.comb(d - 1, n - 1) for n in range(1, d)]
        for k in range(d - 1):
            vk = 0
            for n in range(1, d):
                s = d - n
                i0 = k - s + 1 if k >= s else 0
                i1 = n if n <= k + 1 else k + 1
                if i0 < i1:
                    r0 = s - 1 - k + i0
                    vk += c_row[n] * sum(map(mul, jtilde[n][i0:i1], arev[s][r0:r0 + (i1 - i0)]))
            row[k] += vk
            row[k + 1] -= vk
        alpha.append(row)
        arev.append(row[::-1])

    for d in range(1, 8):
        for j in range(d):
            assert Fraction(alpha[d][j], fac[d]) == a_rows_ref[d][j]
    assert alpha[2][1] == 0 and alpha[3][1] == 0 and alpha[5][1] == 0
    assert alpha[4][1] > 0 and alpha[6][1] > 0
    for d in range(7, dmax + 1):
        assert alpha[d][1] < 0, f"Expected a_{{{d},1}} < 0"
    for d in range(4, dmax + 1):
        assert alpha[d][0] == fac[d]
        for j in range(d):
            if j != 1:
                assert alpha[d][j] > 0, f"Failed a_{{{d},{j}}} > 0"
        assert 4 * alpha[d][1] + alpha[d][2] > 0, f"Failed 4a_{{d,1}}+a_{{d,2}} > 0 at d={d}"
    return {
        "range": "4..229",
        "all_j_ne_1_pos": True,
        "all_4a1_plus_a2_pos": True,
        "j1_neg_7_to_229": True,
    }, alpha


def check_j3_threshold_d1216(alpha_ref: list[list[int]]) -> dict:
    """Certify a_{d,3} > 0 (4 <= d <= 1214) and a_{d,3} < 0 (d = 1215, 1216)
    using rigorous pure-int outward-rounded interval arithmetic at scale 2^128."""
    nmax = 1216
    S = 1 << 128
    mul_lo = lambda a, b: (a * b) // S
    mul_hi = lambda a, b: (a * b + S - 1) // S
    div_lo = lambda a, b: a // b
    div_hi = lambda a, b: (a + b - 1) // b

    s1_lo, s1_hi = [0] * (nmax + 1), [0] * (nmax + 1)
    s2_lo, s2_hi = [0] * (nmax + 1), [0] * (nmax + 1)
    s3_lo, s3_hi = [0] * (nmax + 1), [0] * (nmax + 1)
    for m in range(2, nmax + 1):
        q = m - 1
        s1_lo[m], s1_hi[m] = s1_lo[m - 1] + div_lo(S, q), s1_hi[m - 1] + div_hi(S, q)
        s2_lo[m], s2_hi[m] = s2_lo[m - 1] + div_lo(S, q * q), s2_hi[m - 1] + div_hi(S, q * q)
        s3_lo[m], s3_hi[m] = s3_lo[m - 1] + div_lo(S, q**3), s3_hi[m - 1] + div_hi(S, q**3)

    phi = list(range(nmax + 1))
    for i in range(2, nmax + 1):
        if phi[i] == i:
            for j in range(i, nmax + 1, i):
                phi[j] -= phi[j] // i

    k1_lo, k1_hi = [0] * (nmax + 1), [0] * (nmax + 1)
    k2_lo, k2_hi = [0] * (nmax + 1), [0] * (nmax + 1)
    k3_lo, k3_hi = [0] * (nmax + 1), [0] * (nmax + 1)
    for h in range(1, nmax + 1):
        ph = phi[h]
        h2 = h * h
        for m in range(2, nmax // h + 1):
            n = h * m
            k1_lo[n] += div_lo(ph * s1_lo[m], h * n)
            k1_hi[n] += div_hi(ph * s1_hi[m], h * n)
            t2_lo = mul_lo(s1_lo[m], s1_lo[m]) - s2_hi[m]
            t2_hi = mul_hi(s1_hi[m], s1_hi[m]) - s2_lo[m]
            assert t2_lo >= 0 or m == 2
            t2_lo = max(0, t2_lo)
            k2_lo[n] += div_lo(ph * t2_lo, 2 * h2)
            k2_hi[n] += div_hi(ph * t2_hi, 2 * h2)
            p3_lo = mul_lo(mul_lo(s1_lo[m], s1_lo[m]), s1_lo[m]) + 2 * s3_lo[m] - 3 * mul_hi(s1_hi[m], s2_hi[m])
            p3_hi = mul_hi(mul_hi(s1_hi[m], s1_hi[m]), s1_hi[m]) + 2 * s3_hi[m] - 3 * mul_lo(s1_lo[m], s2_lo[m])
            p3_lo = max(0, p3_lo)
            k3_lo[n] += div_lo(ph * m * p3_lo, 6 * h2)
            k3_hi[n] += div_hi(ph * m * p3_hi, 6 * h2)

    k1sq_raw_lo = poly_mul_int(k1_lo, k1_lo, limit=nmax + 1)
    k1sq_raw_hi = poly_mul_int(k1_hi, k1_hi, limit=nmax + 1)
    k1sq_lo = [v // S for v in k1sq_raw_lo]
    k1sq_hi = [(v + S - 1) // S for v in k1sq_raw_hi]
    k1cu_lo = [v // (6 * S) for v in poly_mul_int(k1sq_lo, k1_lo, limit=nmax + 1)]
    k1cu_hi = [(v + 6 * S - 1) // (6 * S) for v in poly_mul_int(k1sq_hi, k1_hi, limit=nmax + 1)]
    k1k2_lo = [v // S for v in poly_mul_int(k1_lo, k2_lo, limit=nmax + 1)]
    k1k2_hi = [(v + S - 1) // S for v in poly_mul_int(k1_hi, k2_hi, limit=nmax + 1)]

    c1_lo = c1_hi = c2_lo = c2_hi = c3_lo = c3_hi = 0
    fac_d = 1
    approx = {}
    for d in range(1, nmax + 1):
        fac_d *= d
        c1_lo += k1_lo[d]; c1_hi += k1_hi[d]
        c2_lo += k2_lo[d] + div_lo(k1sq_lo[d], 2)
        c2_hi += k2_hi[d] + div_hi(k1sq_hi[d], 2)
        c3_lo += k3_lo[d] + k1k2_lo[d] + k1cu_lo[d]
        c3_hi += k3_hi[d] + k1k2_hi[d] + k1cu_hi[d]
        if d < 4:
            continue
        b0 = math.comb(d - 1, 3) * S
        b1 = 2 * math.comb(d - 2, 2)
        b2 = 4 * math.comb(d - 3, 1)
        a3_lo = -b0 + b1 * c1_lo - b2 * c2_hi + 8 * c3_lo
        a3_hi = -b0 + b1 * c1_hi - b2 * c2_lo + 8 * c3_hi
        assert a3_lo <= a3_hi
        if 4 <= d <= 229:
            exact_scaled = alpha_ref[d][3] * S
            assert a3_lo * fac_d <= exact_scaled <= a3_hi * fac_d, f"a_{{{d},3}} enclosure mismatch"
        if 4 <= d <= 1214:
            assert a3_lo > 0, f"Failed strict a_{{{d},3}} > 0"
        elif d in (1215, 1216):
            assert a3_hi < 0, f"Failed strict a_{{{d},3}} < 0"
        if d in (1214, 1215, 1216):
            approx[d] = round(a3_lo / S, 6)
    return {
        "scale_bits": 128,
        "cross_checked_against_exact_ode": "4..229",
        "pos_4_to_1214": True,
        "a_1214_3_approx": approx[1214],
        "a_1215_3_approx": approx[1215],
        "a_1216_3_approx": approx[1216],
    }


def dy_div_ce(a: int, b: int) -> int:
    return (a + b - 1) // b


def dy_mul_ce(a: int, b: int) -> int:
    return (a * b + ONE_D - 1) // ONE_D


def dy_pow_sq_ce(a: int, e: int) -> int:
    if e == 0:
        return ONE_D
    if e % 2 == 0:
        h = dy_pow_sq_ce(a, e // 2)
        return dy_mul_ce(h, h)
    return dy_mul_ce(dy_pow_sq_ce(a, e - 1), a)


def dy_pow_fast(a: int, fuel: int, e: int) -> int:
    if fuel == 0 or e == 0:
        return ONE_D
    if e % 2 == 0:
        h = dy_pow_fast(a, fuel - 1, e // 2)
        return dy_mul_ce(h, h)
    h = dy_pow_fast(a, fuel - 1, e // 2)
    return dy_mul_ce(dy_mul_ce(h, h), a)


def parse_z2_certs(text: str) -> list[dict]:
    certs = []
    for idx in range(1, 9):
        pat = rf"private def z2Cert{idx}\s*:\s*Z2Cert\s*:=\s*\{{(.*?)\n\s*\]\s*\}}"
        m = re.search(pat, text, re.S)
        assert m is not None, f"Could not parse z2Cert{idx}"
        body = m.group(1) + "\n]"
        rec: dict = {"idx": idx}
        for name, val in re.findall(r"(\w+)\s*:=\s*(\d+)(?!\s*,?\s*\d)", body):
            if name not in rec:
                rec[name] = int(val)
        for name, lbody in re.findall(r"(\w+)\s*:=\s*\[([^\]]*)\]", body, re.S):
            rec[name] = [int(x) for x in re.findall(r"\d+", lbody)]
        certs.append(rec)
    return certs


def get_d(tab: list[int], idx: int, default: int = 0) -> int:
    return tab[idx] if 0 <= idx < len(tab) else default


def check_single_z2_cert(c: dict, sq_tab: list[int], phi_tab: list[int]) -> tuple[list[bool], Fraction]:
    K = Z2_CONSTS
    isq = lambda n: dy_div_ce(ONE_D * ONE_D, get_d(sq_tab, n, 1))
    sum_to = lambda fn, n: sum(fn(k) for k in range(1, n + 1))

    def jm3(n: int, sq_ce: int, log_hi: int) -> int:
        p2 = dy_pow_sq_ce(c["r2"], n)
        p3 = dy_pow_sq_ce(c["r3"], n)
        assert p2 == dy_pow_fast(c["r2"], 10, n) and p3 == dy_pow_fast(c["r3"], 10, n)
        t1 = dy_mul_ce(dy_mul_ce(K["sq2Hi"], c["cPhi"]) * sq_ce, p2)
        t2 = dy_mul_ce(dy_mul_ce(2 * K["sq3Hi"], c["cPhi"]) * sq_ce, p3)
        n1 = n // 3
        n2 = (n - n1) // 2
        n3 = n - n1 - n2
        f1 = n * dy_pow_sq_ce(c["r4"], n1)
        f2 = n * dy_pow_sq_ce(c["r4"], n2)
        f3 = n * dy_pow_sq_ce(c["r4"], n3)
        t3 = dy_mul_ce(dy_mul_ce(c["invLa"], log_hi), dy_mul_ce(f1, dy_mul_ce(f2, f3)))
        return t1 + t2 + t3

    def mk_kb(hrem: int, kjs: int, kj_rest: int, sm: int, r25s: int, isqs: int,
              cups: int, jm_sm: int, jm_h: int) -> int:
        hsm = ONE_D + sum_to(lambda t: dy_div_ce(get_d(c["hHiTab"], t) * sm * sm, (sm - t) ** 2), 20)
        main_p = dy_mul_ce(dy_mul_ce(cups, c["cPhi"]), hsm + 4 * hrem)
        jes_p = dy_mul_ce(jm_sm, hsm) + 4 * dy_mul_ce(jm_h, hrem)
        tl_p = dy_mul_ce(dy_mul_ce(dy_mul_ce(r25s, kjs) + dy_mul_ce(K["sq32Hi"], kj_rest), c["ch"]), isqs)
        return main_p + jes_p + tl_p

    def rbd_term(n: int) -> int:
        rem = 4 * ((n - 1) // 4 + 1) - n
        xbr = dy_pow_sq_ce(c["xbQ4"], rem)
        p1 = dy_div_ce(dy_mul_ce(dy_mul_ce(xbr, get_d(c["qmPowTab"], n)),
                                 dy_mul_ce(K["cp1Hi"], isq(n))), n)
        p2 = dy_div_ce(n * (c["xbP"] + c["xbQ"]) * get_d(c["jeTab"], n), c["xbQ"])
        return p1 + p2

    jm61 = jm3(61, 8, K["log64Hi"])
    jm58 = max(58**3 * get_d(c["jeTab"], 58), 59**3 * get_d(c["jeTab"], 59),
               60**3 * get_d(c["jeTab"], 60), jm61)
    jm86, jm95 = jm3(86, 10, K["log256Hi"]), jm3(95, 10, K["log256Hi"])
    jm105, jm116 = jm3(105, 11, K["log256Hi"]), jm3(116, 11, K["log256Hi"])
    jm152, jm190 = jm3(152, 13, K["log256Hi"]), jm3(190, 14, K["log256Hi"])
    jm210, jm230 = jm3(210, 15, K["log256Hi"]), jm3(230, 16, K["log256Hi"])
    mt_j_tail = c["cPhi"] + dy_mul_ce(jm61, K["isq61"])
    mt_tail = dy_div_ce((c["xbP"] + c["xbQ"]) * mt_j_tail, c["xbQ"])
    kvs = sum_to(lambda k: k * get_d(c["vTab"], k), 20)
    kv_rest = sum_to(lambda k: k * get_d(c["vTab"], k) if k >= 21 else 0, 60) + 2 * dy_mul_ce(c["mt"], K["isq60"])
    eps = dy_div_ce(dy_mul_ce(K["r25_61"], kvs) + dy_mul_ce(K["sq32Hi"], kv_rest), 61)
    hs_sm_lo = sum_to(lambda t: get_d(c["hLoTab"], t), 20)
    hrem = c["expAHi"] - ONE_D - hs_sm_lo
    cind_num = dy_mul_ce(c["mt"], ONE_D + dy_mul_ce(K["r15_61"], hs_sm_lo) + dy_mul_ce(K["sq8Hi"], hrem))
    cind = dy_div_ce(cind_num * ONE_D, ONE_D - eps)
    cb = dy_div_ce(c["ch"] * c["xaQ"], c["xaP"] + c["xaQ"])
    kjs = sum_to(lambda k: k * get_d(c["jnTab"], k), 20)
    kj_rest = sum_to(lambda k: k * get_d(c["jnTab"], k) if k >= 21 else 0, 60) + 2 * dy_mul_ce(c["mtJ"], K["isq60"])
    inv_la = c["invLa"]
    c123 = inv_la + dy_mul_ce(inv_la, inv_la) + 4 * dy_mul_ce(dy_mul_ce(inv_la, inv_la), inv_la)
    num_r123 = dy_div_ce(dy_mul_ce(c123, c["kbT"]) * 230**3, 230 * 227**3)
    sbd = (
        sum_to(lambda n: dy_div_ce(dy_mul_ce(rbd_term(n), c["kbT"]) * 230**3, (230 - n)**3) if n >= 4 else 0, 20)
        + sum_to(lambda n: dy_div_ce(64 * dy_mul_ce(rbd_term(n), c["kb3"]), 27) if n >= 21 else 0, 57)
        + sum_to(lambda n: 8 * dy_mul_ce(rbd_term(n), c["kbH"]) if n >= 58 else 0, 60)
    )
    q4_hi = dy_div_ce(62 * 62 * c["r4"], 61 * 61)
    snj1 = dy_div_ce(dy_mul_ce(dy_mul_ce(K["sq2Hi"], c["cPhi"]), dy_mul_ce(K["isq61"], dy_pow_sq_ce(c["r2"], 61))) * ONE_D,
                     61 * (ONE_D - c["r2"]))
    snj2 = dy_div_ce(dy_mul_ce(dy_mul_ce(2 * K["sq3Hi"], c["cPhi"]), dy_mul_ce(K["isq61"], dy_pow_sq_ce(c["r3"], 61))) * ONE_D,
                     61 * (ONE_D - c["r3"]))
    snj3 = dy_div_ce(dy_mul_ce(dy_mul_ce(61 * inv_la, K["log64Hi"]), dy_pow_sq_ce(c["r4"], 61)) * ONE_D,
                     ONE_D - q4_hi)
    tail_p = dy_div_ce(c["xbP"] * dy_mul_ce(K["cp1Hi"], dy_mul_ce(K["isq61"], dy_pow_sq_ce(c["qm"], 61))) * ONE_D,
                       c["xbQ"] * 61 * (ONE_D - c["qm"]))
    tail_j = dy_div_ce((c["xbP"] + c["xbQ"]) * (snj1 + snj2 + snj3), c["xbQ"])
    num_rbd = dy_div_ce(sbd + 8 * dy_mul_ce(c["kbH"], tail_p + tail_j), 230)
    sbq = (sum_to(lambda s: dy_mul_ce(get_d(c["hHiTab"], s), dy_pow_sq_ce(c["qm"], 230 - s)), 20)
           + dy_mul_ce(hrem, dy_pow_sq_ce(c["qm"], 116)))
    ret_p = dy_div_ce(4 * c["xbP"] * c["xaQ"] * dy_mul_ce(dy_mul_ce(K["cup1Hi"], K["cp1Hi"]), sbq),
                      c["xbQ"] * (c["xaP"] + c["xaQ"]))
    hsm230 = sum_to(lambda s: dy_div_ce(get_d(c["hHiTab"], s) * 230 * 230, (230 - s)**2), 20)
    num_ret = ret_p + dy_mul_ce(jm210, hsm230) + 4 * dy_mul_ce(jm116, hrem)
    ra1_sm = sum_to(lambda s: dy_div_ce((s - 1) * get_d(c["q1PowTab"], s) * 230 * 230, (230 - s)**2) if s >= 7 else 0, 60)
    q1_61 = dy_div_ce(61 * c["q1"], 60)
    ra1_md = dy_div_ce(4 * 60 * dy_pow_sq_ce(c["q1"], 61) * ONE_D, ONE_D - q1_61)
    q1_116 = dy_div_ce(116 * c["q1"], 115)
    ra1_bg = dy_div_ce(16 * 115 * dy_pow_sq_ce(c["q1"], 116) * ONE_D, ONE_D - q1_116)
    num_ra1 = dy_div_ce(c["xaQ"] * dy_mul_ce(c["cPhi"],
        dy_mul_ce(c["cup170"], ra1_sm) + dy_mul_ce(c["cup115"], ra1_md) + dy_mul_ce(c["cup58"], ra1_bg)), c["xaP"])
    num_rmid = dy_div_ce(8 * c["xbP"] * dy_mul_ce(dy_mul_ce(c["cup115"], c["cPhi"]), dy_mul_ce(cb, K["isq229"])),
                         3 * 229 * c["xbQ"])
    shi1 = dy_div_ce(3 * c["xbP"] * dy_mul_ce(dy_mul_ce(dy_mul_ce(inv_la, inv_la), inv_la), c["kbT"]) * 230**3,
                     c["xbQ"] * 227**3)
    shi2 = dy_div_ce(c["xbP"] * dy_mul_ce(c["cPhi"],
        dy_mul_ce(K["z4Sum"], c["kbT"]) + dy_div_ce(128 * dy_mul_ce(K["isq20"], c["kb3"]), 27)
        + 16 * dy_mul_ce(K["isq57"], c["kbH"])), c["xbQ"])
    num_shi = dy_div_ce(shi1 + shi2, 230)
    tot_num = num_r123 + num_rbd + num_ret + num_ra1 + num_rmid + num_shi + jm230

    gates = [
        0 < c["xaP"] and 0 < c["xaQ"] and 0 < c["xbQ"] and c["xaQ"] < c["xaP"] and c["xaP"] * c["xbQ"] <= c["xbP"] * c["xaQ"],
        0 < c["laLo"] and 0 < c["lbLo"] and dy_div_ce(ONE_D * ONE_D, c["laLo"]) <= inv_la,
        dy_div_ce((c["xbP"] + c["xbQ"]) * ONE_D * ONE_D, c["xbQ"] * c["lbLo"]) <= c["rhoHi"],
        c["rhoHi"] <= ONE_D and c["r2"] < ONE_D and c["r3"] < ONE_D and q4_hi < ONE_D,
        c["rhoHi"] * ONE_D <= c["r2"]**2 and c["rhoHi"]**2 * ONE_D <= c["r3"]**3 and c["rhoHi"]**3 * ONE_D <= c["r4"]**4,
        62 * c["r2"]**2 <= 61 * ONE_D**2 and 62 * c["r3"]**2 <= 61 * ONE_D**2 and 62**4 * c["r4"] <= 61**4 * ONE_D,
        (c["cPhi"]**2 <= 32 * inv_la**2 and c["qm"] < ONE_D
         and dy_div_ce(c["xbP"] * ONE_D * ONE_D, c["xbQ"] * c["lbLo"]) <= c["q1"]
         and q1_61 < ONE_D and q1_116 < ONE_D and c["xbP"] * ONE_D**4 <= c["xbQ4"]**4 * c["xbQ"]),
        (ONE_D <= get_d(c["rhoPowTab"], 0) and ONE_D <= get_d(c["qmPowTab"], 0)
         and ONE_D <= get_d(c["q1PowTab"], 0) and ONE_D <= get_d(c["hHiTab"], 0)
         and get_d(c["hLoTab"], 0) <= ONE_D),
        all(dy_mul_ce(get_d(c["rhoPowTab"], k - 1), c["rhoHi"]) <= get_d(c["rhoPowTab"], k)
            and dy_mul_ce(get_d(c["qmPowTab"], k - 1), c["qm"]) <= get_d(c["qmPowTab"], k)
            and dy_mul_ce(get_d(c["q1PowTab"], k - 1), c["q1"]) <= get_d(c["q1PowTab"], k)
            for k in range(1, 61)),
        all(sum_to(lambda h, n=n: (
                dy_div_ce(phi_tab[h] * dy_mul_ce(
                    inv_la if n // h == 1 else dy_div_ce(dy_mul_ce(c["cPhi"], isq(n // h)), (n // h)**2),
                    get_d(c["rhoPowTab"], n - n // h)), h * h)
                if h >= 2 and n % h == 0 else 0), n) <= get_d(c["jeTab"], n)
            for n in range(4, 61)),
        (inv_la <= get_d(c["jnTab"], 1)
         and dy_div_ce((c["xbP"] + c["xbQ"]) * dy_mul_ce(inv_la, inv_la), 2 * c["xbQ"]) <= get_d(c["jnTab"], 2)
         and dy_div_ce((4 * c["xbQ"]**2 + c["xbP"] * c["xbQ"] + c["xbP"]**2)
                       * dy_mul_ce(dy_mul_ce(inv_la, inv_la), inv_la), 3 * c["xbQ"]**2) <= get_d(c["jnTab"], 3)),
        all(dy_div_ce(dy_mul_ce(c["cPhi"], isq(n)), n * n) + get_d(c["jeTab"], n) <= get_d(c["jnTab"], n)
            for n in range(4, 61)),
        c["rhoHi"] <= get_d(c["vTab"], 1) and dy_div_ce(dy_mul_ce(c["rhoHi"], c["rhoHi"]), 2) <= get_d(c["vTab"], 2),
        all(dy_div_ce((c["xbP"] + c["xbQ"]) * get_d(c["jnTab"], n), c["xbQ"]) <= get_d(c["vTab"], n)
            for n in range(3, 61)),
        all(dy_div_ce(sum_to(lambda k, t=t: k * get_d(c["vTab"], k) * get_d(c["hHiTab"], t - k), t), t * ONE_D)
            <= get_d(c["hHiTab"], t) for t in range(1, 61)),
        all(get_d(c["hLoTab"], t)
            <= sum_to(lambda k, t=t: k * get_d(c["vTab"], k) * get_d(c["hLoTab"], t - k), t) // (t * ONE_D)
            for t in range(1, 21)),
        mt_j_tail <= c["mtJ"] and mt_tail <= c["mt"],
        all(dy_mul_ce(get_d(c["jnTab"], k) * k * k, sq_tab[k] + 1) <= c["mtJ"]
            and dy_mul_ce(get_d(c["vTab"], k) * k * k, sq_tab[k] + 1) <= c["mt"]
            and dy_mul_ce(get_d(c["hHiTab"], k) * k * k, sq_tab[k] + 1) <= c["ch"]
            for k in range(30, 61)),
        (sum_to(lambda k: get_d(c["vTab"], k), 60) + dy_div_ce(2 * dy_mul_ce(c["mt"], K["isq60"]), 180) <= c["aHi"]
         and eps < ONE_D and ONE_D + hs_sm_lo <= c["expAHi"] and cind <= c["ch"]),
        (mk_kb(hrem, kjs, kj_rest, 115, K["r25_115"], K["isq115"], c["cup58"], jm95, jm58) <= c["kbH"]
         and mk_kb(hrem, kjs, kj_rest, 172, K["r25_172"], K["isq172"], c["cup86"], jm152, jm86) <= c["kb3"]
         and mk_kb(hrem, kjs, kj_rest, 210, K["r25_210"], K["isq210"], c["cup105"], jm190, jm105) <= c["kbT"]
         and 64 * c["kb3"] <= 27 * 8 * c["kbH"]),
        tot_num * ONE_D < c["cLo"] * c["cPlo"],
    ]
    return gates, Fraction(tot_num * ONE_D, c["cLo"] * c["cPlo"])


def decimal_pi() -> Decimal:
    # Machin's formula pi = 16 atan(1/5) - 4 atan(1/239) at current Decimal precision
    def atan_inv(m: int) -> Decimal:
        x = Decimal(1) / Decimal(m)
        x2 = x * x
        term, total, k = x, x, 1
        while term != 0:
            term = -term * x2
            k += 2
            step = term / Decimal(k)
            if step == 0:
                break
            total += step
        return total
    return 16 * atan_inv(5) - 4 * atan_inv(239)


def check_zone2_certs() -> dict:
    sq_tab = [0] + [math.isqrt(n * ONE_D * ONE_D) for n in range(1, 61)]
    phi_tab = [0] + [totient(n) for n in range(1, 61)]
    z4_calc = sum(dy_div_ce(dy_div_ce(ONE_D * ONE_D, sq_tab[n]) * 230**3, n * (230 - n)**3)
                  for n in range(4, 21))
    assert z4_calc == Z2_CONSTS["z4Sum"], f"z2Z4Sum mismatch: {z4_calc}"
    engine_txt = ENGINE_PATH.read_text(encoding="utf-8")
    for name, val in [
        ("z2CgHi", Z2_CONSTS["cgHi"]), ("z2AlphaLo", Z2_CONSTS["alphaLo"]),
        ("z2Cp1Hi", Z2_CONSTS["cp1Hi"]), ("z2Cup1Hi", Z2_CONSTS["cup1Hi"]),
        ("z2Z4Sum", Z2_CONSTS["z4Sum"]),
    ]:
        assert f"def {name} : ℕ := {val}" in engine_txt, f"Missing/changed {name} in Engine"

    z2_txt = ZONE2_PATH.read_text(encoding="utf-8")
    certs = parse_z2_certs(z2_txt)
    assert len(certs) == 8
    grid = [Fraction(certs[0]["xaP"], certs[0]["xaQ"])]
    for c in certs:
        assert Fraction(c["xaP"], c["xaQ"]) == grid[-1]
        grid.append(Fraction(c["xbP"], c["xbQ"]))
    assert grid == EXPECTED_GRID, f"Grid mismatch: {grid}"

    summary = []
    worst = Fraction(0)
    with decimal.localcontext() as ctx:
        ctx.prec = 60
        pi = decimal_pi()
        e1 = Decimal(1).exp()
        od = Decimal(ONE_D)
        tol = Decimal("1e-40")
        lam_inf = lambda x: (((x + 1) * (x + 1).ln() - 2 * Decimal(2).ln()) / (x - 1)).exp()
        var_inf = lambda x: (x / (x - 1) ** 3) * (2 * (x + 1) * ((x + 1) / 2).ln() - (x - 1) * (3 * x + 1) / (x + 1))
        cg_exact = Decimal(1) / ((Decimal(1) - (pi / 8) ** 2 / 6) * (2 * pi).sqrt())
        alpha_exact = (Decimal(2) - Decimal(2).sqrt()) / 2
        assert cg_exact + tol < Decimal(Z2_CONSTS["cgHi"]) / od
        assert Decimal(Z2_CONSTS["alphaLo"]) / od + tol < alpha_exact

        for c in certs:
            gates, ratio = check_single_z2_cert(c, sq_tab, phi_tab)
            assert len(gates) == 21 and all(gates), f"z2Cert{c['idx']} failed gates: {gates}"
            xa = Decimal(c["xaP"]) / Decimal(c["xaQ"])
            xb = Decimal(c["xbP"]) / Decimal(c["xbQ"])
            assert Decimal(c["laLo"]) / od + tol < lam_inf(xa)
            assert Decimal(c["lbLo"]) / od + tol < lam_inf(xb)
            assert Decimal(1) / (4 * pi * (1 + xa)).sqrt() + tol < Decimal(c["cPhi"]) / od
            c_em = (Decimal(1) + (xb - 1) ** 2 / (2 * (xb + 1)) + (xb - 1) ** 2 / Decimal(920)) / Decimal(2760)
            assert Decimal(c["cPlo"]) / od + tol < (Decimal(1) - c_em) / (4 * pi * (1 + xb)).sqrt()
            assert xa * (2 * e1) ** 4 + tol < ((Decimal(c["qm"]) / od) * (Decimal(c["laLo"]) / od)) ** 4
            assert (Decimal(c["aHi"]) / od).exp() + tol < Decimal(c["expAHi"]) / od
            pts = [xa, xb] + ([Decimal(3), Decimal(25) / 8] if xa < 3 < xb else [])
            v_lo = min(var_inf(p) for p in pts)
            v_hi = max(var_inf(p) for p in pts)
            if xa < 3 < xb:
                v_hi = max(v_hi, max(var_inf(Decimal(3) + Decimal(i) / 800) for i in range(101)))
            assert 12 * (Decimal(c["cLo"]) / od) ** 2 * (v_hi + Decimal(7) / Decimal(12 * 230)) + tol < Decimal(1)
            for nmin, fld in [(58, "cup58"), (86, "cup86"), (105, "cup105"), (115, "cup115"), (170, "cup170")]:
                vmin = v_lo - Decimal(1) / Decimal(4 * nmin)
                s2 = nmin * vmin
                cup_req = (cg_exact + Decimal("0.75") * s2.sqrt() * (-alpha_exact * s2).exp()) / vmin.sqrt()
                assert cup_req + tol < Decimal(c[fld]) / od, f"z2Cert{c['idx']} {fld} failed"
            if ratio > worst:
                worst = ratio
            summary.append({
                "cert": f"z2Cert{c['idx']}",
                "interval": f"[{Fraction(c['xaP'], c['xaQ'])}, {Fraction(c['xbP'], c['xbQ'])}]",
                "gates_passed": "21/21",
                "ratio_float": round(float(ratio), 6),
                "ratio_lt_1": ratio < 1,
            })
    assert worst < Fraction(8604, 10000), f"Worst ratio >= 0.8604: {float(worst)}"
    return {
        "certs_verified": 8,
        "worst_ratio_exact": f"{worst.numerator}/{worst.denominator}",
        "worst_ratio_float": round(float(worst), 6),
        "worst_ratio_lt_0_8604": True,
        "intervals": summary,
    }


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    fast_only = "--fast" in args
    t0 = time.perf_counter()
    res_t1, fs, a_rows = check_table1_and_nonvacuity()
    res_geo = check_small_geometry(fs)
    res_cd = check_pkernel_conv_dominance(14)
    res_z2 = check_zone2_certs()
    out: dict = {
        "ok": True,
        "mode": "fast" if fast_only else "full",
        "max_abs_error": "0",
        "source": "arXiv:2609.06096v2 (flat rendered-PDF numbering, Conj. 26)",
        "table1_and_nonvacuity": res_t1,
        "small_geometry": res_geo,
        "pkernel_conv_dominance": res_cd,
        "zone2_certificates": res_z2,
    }
    if not fast_only:
        res_fin, alpha = check_finite_range_d4_to_229(a_rows)
        res_j3 = check_j3_threshold_d1216(alpha)
        out["finite_range_d4_to_229"] = res_fin
        out["j3_threshold_d1215"] = res_j3
    out["wall_time_sec"] = round(time.perf_counter() - t0, 3)
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
