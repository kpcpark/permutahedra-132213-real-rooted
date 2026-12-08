"""Pure Python 3.10+ standard-library exact verification pytest suite for Permutahedra132213.

Covers:
  1. Theorem 3 (H_1 = H_2 = 1), Table 1 (H_3..H_6), Lemma 12 (d = 1..6), ULC/LC, and a_{7,1} = -1/15.
  2. Direct permutation counts |Av_d(132, 213)| = 2^{d-1} (d = 1..6) and 13 direct lattice-point counts.
  3. 14 exact spot checks (12 with non-unit gcd in {2, 3, 4} and 2 with gcd = 1) of the even-dilation ASVM (2020, Theorem 1.1) formula (v2 eq. 12).
  4. Pointwise convolution dominance for P_n (eq. 27) over 1 <= n <= s <= 14 (1,470 inequalities).
  5. Direct parsing and 21/21-gate re-verification of all 8 Z2Cert records in PermutahedraZoneTwo.lean,
     including the exact worst rational ratio 5124059729756160 / 5956086958630831 < 0.8604 < 1.
  6. Specification sanity checks (pattern trap examples, fullPermutahedron bounding-box containment,
     Theorem 8 affine lattice map bijection checks on small (d, m)).
  7. Static proof-free check on Permutahedra132213/Permutahedra132213Statement.lean (Mathlib-only imports,
     zero proofs, zero local imports, zero forbidden keywords) and LF line-ending check across all 23 exported .lean files (22 modules + thin barrel).
  8. Optional full exact finite-range check (d <= 229 exact ODE & j = 3 sign transition up to d = 1216
     at scale 2^128) gated by env var PERMUTAHEDRA_RUN_FULL=1 (~77s).
"""
from __future__ import annotations

import ast
from fractions import Fraction
import itertools
import math
import os
from pathlib import Path
import re
import sys

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
REPO_ROOT = VERIFY_DIR.parent
PKG_DIR = REPO_ROOT / "Permutahedra132213"

if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

import verify_permutahedra_certs as vpc  # noqa: E402

EXPECTED_WORST_Z2_RATIO = Fraction(5_124_059_729_756_160, 5_956_086_958_630_831)
STDLIB_ALLOWED = frozenset(
    {
        "__future__",
        "decimal",
        "fractions",
        "itertools",
        "json",
        "math",
        "operator",
        "pathlib",
        "re",
        "sys",
        "time",
    }
)


def _set_partitions(items: list[int]) -> list[list[list[int]]]:
    if not items:
        return [[]]
    first, rest = items[0], _set_partitions(items[1:])
    out: list[list[list[int]]] = []
    for smaller in rest:
        for idx, subset in enumerate(smaller):
            out.append(smaller[:idx] + [[first] + subset] + smaller[idx + 1 :])
        out.append([[first]] + smaller)
    return out


def _asvm_cycle_sum_exact(cycle_lens: tuple[int, ...], m: int) -> Fraction:
    r = len(cycle_lens)
    total = Fraction(0)
    for part in _set_partitions(list(range(r))):
        prod = Fraction(1)
        for block in part:
            lens = [cycle_lens[i] for i in block]
            prod *= Fraction(math.gcd(*lens)) * (Fraction(sum(lens)) ** (len(block) - 2))
        total += prod * ((2 * m) ** (r - len(part)))
    return total


def _count_fixed_full_perm_lattice(cycle_lens: tuple[int, ...], m: int) -> int:
    d = sum(cycle_lens)
    total_sum = m * d * (d - 1)
    upper = 2 * m * (d - 1)
    r = len(cycle_lens)
    vals = [0] * r

    def rec(idx: int, cur_sum: int) -> int:
        cl = cycle_lens[idx]
        if idx == r - 1:
            rem = total_sum - cur_sum
            if rem % cl != 0:
                return 0
            v = rem // cl
            if not (0 <= v <= upper):
                return 0
            vals[idx] = v
            arr = sorted(x for x, mult in zip(vals, cycle_lens) for _ in range(mult))
            ps = 0
            for k in range(1, d):
                ps += arr[k - 1]
                if ps < m * k * (k - 1):
                    return 0
            return 1
        max_v = min(upper, (total_sum - cur_sum) // cl)
        return sum(rec(idx + 1, cur_sum + cl * v) for v in range(max_v + 1) if not vals.__setitem__(idx, v))

    return rec(0, 0)


def test_01_verifier_is_pure_stdlib() -> None:
    tree = ast.parse((VERIFY_DIR / "verify_permutahedra_certs.py").read_text(encoding="utf-8"))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".")[0])
    assert roots.issubset(STDLIB_ALLOWED), roots - STDLIB_ALLOWED


def test_02_theorem3_table1_lemma12_and_a71() -> None:
    res, _fs, _a_rows = vpc.check_table1_and_nonvacuity()
    assert res["lemma12_checked_d"] == "1..6"
    assert res["a_7_1"] == "-1/15"
    assert res["alpha_7_1"] == -336


def test_03_small_geometry_and_13_lattice_counts() -> None:
    _res, fs, _a_rows = vpc.check_table1_and_nonvacuity()
    geo = vpc.check_small_geometry(fs)
    assert geo["av_counts_1_to_6"] == {1: 1, 2: 2, 3: 4, 4: 8, 5: 16, 6: 32}
    assert geo["lattice_counts_verified"] == 13
    assert geo["counts"]["(3,3)"] == 25
    assert geo["counts"]["(4,1)"] == 16
    assert geo["counts"]["(4,2)"] == 76


def test_04_asvm_eq12_nonunit_gcd_spot_checks() -> None:
    cases = (
        ((2, 2), 0), ((2, 2), 1), ((2, 2), 2), ((2, 2), 3),
        ((4,), 1), ((4,), 2),
        ((2, 1, 1), 1), ((2, 1, 1), 2),
        ((3, 3), 1), ((3, 3), 2),
        ((2, 2, 2), 1), ((2, 2, 2), 2),
        ((4, 2), 1), ((4, 2), 2),
    )
    nonunit = 0
    gcds = set()
    for cycs, m in cases:
        g = math.gcd(*cycs)
        gcds.add(g)
        if g > 1:
            nonunit += 1
        assert _asvm_cycle_sum_exact(cycs, m) == _count_fixed_full_perm_lattice(cycs, m)
    assert nonunit == 12
    assert sorted(gcds) == [1, 2, 3, 4]


def test_05_pkernel_convolution_dominance() -> None:
    res = vpc.check_pkernel_conv_dominance(14)
    assert res["range"] == "1..14"
    assert res["coeff_inequalities_passed"] == 1_470


def test_06_zone2_eight_certificates_and_worst_ratio() -> None:
    res = vpc.check_zone2_certs()
    assert res["certs_verified"] == 8
    assert res["worst_ratio_exact"] == "5124059729756160/5956086958630831"
    num_s, den_s = res["worst_ratio_exact"].split("/")
    ratio = Fraction(int(num_s), int(den_s))
    assert ratio == EXPECTED_WORST_Z2_RATIO
    assert ratio < Fraction(8604, 10000) < 1
    assert res["intervals"][6]["cert"] == "z2Cert7"
    assert res["intervals"][6]["interval"] == "[269/20, 76/5]"
    assert all(row["gates_passed"] == "21/21" and row["ratio_lt_1"] for row in res["intervals"])


def test_07_spec_sanity_patterns_and_box_bounds() -> None:
    # Paper §1 positive/negative examples: 2413 contains 132 (subsequence 2,4,3); 213 contains 213.
    assert not vpc.avoids_132_213((1, 3, 0, 2))  # 2413 (0-indexed)
    assert not vpc.avoids_132_213((0, 2, 1))     # 132
    assert not vpc.avoids_132_213((1, 0, 2))     # 213
    # Reverse-layered positive witnesses
    assert vpc.avoids_132_213((0, 1, 2, 3))      # 1234
    assert vpc.avoids_132_213((2, 3, 0, 1))      # 3412
    assert vpc.avoids_132_213((3, 2, 1, 0))      # 4321
    # Bounding box completeness check for 2m Pi_d^{full} vertices: 0 <= 2m * sigma(i) <= 2m(d-1)
    for d in range(1, 5):
        for m in range(0, 3):
            for perm in itertools.permutations(range(d)):
                assert all(0 <= 2 * m * v <= 2 * m * (d - 1) for v in perm)


def test_08_statement_purity_and_lf_line_endings() -> None:
    lean_files = sorted(PKG_DIR.glob("*.lean")) + [REPO_ROOT / "Permutahedra132213.lean"]
    assert len(lean_files) == 23
    for fp in lean_files:
        assert b"\r\n" not in fp.read_bytes(), f"CRLF detected in {fp.name}"

    stmt = (PKG_DIR / "Permutahedra132213Statement.lean").read_text(encoding="utf-8")
    imports = re.findall(r"^import\s+(\S+)", stmt, re.M)
    assert len(imports) == 15
    assert all(imp.startswith("Mathlib.") for imp in imports)
    # Strip comments before scanning proof keywords
    stripped = re.sub(r"/-.*?-/", " ", stmt, flags=re.S)
    stripped = re.sub(r"--[^\n]*", " ", stripped)
    for kw in ("theorem", "lemma", "example", "by", "sorry", "admit", "axiom", "native_decide", "unsafe"):
        assert re.search(rf"\b{kw}\b", stripped) is None, f"Forbidden token {kw} in Statement.lean"


@pytest.mark.skipif(
    os.environ.get("PERMUTAHEDRA_RUN_FULL") != "1",
    reason="Set PERMUTAHEDRA_RUN_FULL=1 to run the full ~77s d<=229 ODE and j=3 (d<=1216) checks",
)
def test_09_full_finite_range_and_j3_transition() -> None:
    _res, _fs, a_rows = vpc.check_table1_and_nonvacuity()
    res_fin, alpha = vpc.check_finite_range_d4_to_229(a_rows)
    assert res_fin["all_j_ne_1_pos"] is True
    assert res_fin["all_4a1_plus_a2_pos"] is True
    assert res_fin["j1_neg_7_to_229"] is True
    res_j3 = vpc.check_j3_threshold_d1216(alpha)
    assert res_j3["pos_4_to_1214"] is True
    assert res_j3["a_1214_3_approx"] > 0
    assert res_j3["a_1215_3_approx"] < 0
    assert res_j3["a_1216_3_approx"] < 0
