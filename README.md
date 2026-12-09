# Unconditional Real-Rootedness, Simplicity, Strict Interlacing, and Disproof of the Single-Repair Route for Ehrhart h*-Polynomials of (132, 213)-Avoiding Permutahedra

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Permutahedra132213Statement.lean (539 lines)](https://img.shields.io/badge/Human%20Audit-Permutahedra132213Statement.lean%20(539%20lines)-blueviolet)](Permutahedra132213/Permutahedra132213Statement.lean)
[![Verify CI](https://github.com/kpcpark/permutahedra-132213-real-rooted/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/permutahedra-132213-real-rooted/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24960700.svg)](https://doi.org/10.5281/zenodo.24960700)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`30,669` acyclic lines across `22` strictly acyclic modules plus `28`-line thin barrel `Permutahedra132213.lean` = `30,697` total lines in independent namespace `Permutahedra132213`, `935` source theorems, `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` non-module-system warnings, dual-tier fail-closed `Lean.collectAxioms` guard checking `8` zero-axiom `Z2Cert` data records `[]`, `8` core pure-`Nat` certifiers & `rfl` witnesses strictly inside `[propext]` [zero `Classical.choice`, zero `Quot.sound`], `checkZ2Cert` & `56` principal theorems covering all `21` proof modules across Tiers 1–2 strictly inside `[propext, Classical.choice, Quot.sound]`, zero compiler-override or `unsafe` declarations, machine-checked `scripts/specification_checks.lean`, and required sequential `lake env leanchecker` `.olean` replay) paired with a **proof-free human-auditable specification [`Permutahedra132213/Permutahedra132213Statement.lean`](Permutahedra132213/Permutahedra132213Statement.lean) (`539` lines, Mathlib-only imports; mapped 1:1 to `arXiv:2609.06096v2` in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **pure Python 3.10+ standard-library** exact verification suite (`verify/verify_permutahedra_certs.py` & `verify/test_verify.py`, `max_abs_error = 0`), and a self-contained full-proof manuscript (`paper/Main.tex`).

> **Unconditional Real-Rootedness, Simplicity, Strict Interlacing, and Disproof of the Single-Repair Route for Ehrhart h*-Polynomials of (132, 213)-Avoiding Permutahedra**
> Yoon-Jong Lee (2026)
> Building on Pedro M. M. de Castro, *On the real-rootedness of Ehrhart h\*-polynomials of (132,213)-avoiding permutahedra*, [`arXiv:2609.06096v2`](https://arxiv.org/abs/2609.06096) (`DOI: 10.48550/arXiv.2609.06096`; flat rendered-PDF `v2` numbering `1..26`). Explicitly credits de Castro's Burnside series (`eq. (15)`), refined Eulerian expansion (`eq. (21)`), and Corollary 16 adjacent-difference repair cone ($`c_* = 2 - \sqrt{3}`$, `eq. (25)`), together with Theorem 1.1 of Federico Ardila, Mariel Supina, and Andrés R. Vindas-Meléndez (*Proc. Amer. Math. Soc.* 148, 2020, even-dilation branch `2m`, passed explicitly in Lean as `ASVMTheorem11Hypothesis`) and classical Question 3.13 of Robert Davis and Bruce Sagan (*Eur. J. Combin.* 74, 2018).

- **Repository:** [`kpcpark/permutahedra-132213-real-rooted`](https://github.com/kpcpark/permutahedra-132213-real-rooted)
- **Zenodo Archive (Concept DOI — all versions):** [`10.5281/zenodo.24960700`](https://doi.org/10.5281/zenodo.24960700)
- **Zenodo Version DOI (`v1.0.1`, latest — prose-only erratum):** [`10.5281/zenodo.24989964`](https://doi.org/10.5281/zenodo.24989964) *(supersedes `v1.0.0`: [`10.5281/zenodo.24960701`](https://doi.org/10.5281/zenodo.24960701); all `.lean` and `verify/*.py` files are byte-identical to `v1.0.0`)*

---

## What a Human Must Check

To audit specification fidelity without reading `30,130` lines of downstream proofs, inspect the single proof-free specification file **[`Permutahedra132213/Permutahedra132213Statement.lean`](Permutahedra132213/Permutahedra132213Statement.lean)** (`539` lines) alongside the line-by-line map, three-column boundary sheet, and specification sanity checks in **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)**:

1. **Zero proof code & Mathlib-only imports:** `Permutahedra132213/Permutahedra132213Statement.lean` imports only `15` standard Mathlib modules (`L1–L15`; zero local proof imports, zero `theorem`/`lemma`/`example`/`by`/`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`; `72` kernel declarations, `0` theorems).
2. **Primary-source fidelity (`arXiv:2609.06096v2` flat rendered-PDF numbering `1..26`):** All citations follow the single flat counter of `v2` (`1..26`, NOT `v1`'s section-scoped numbering). Note that Table 1 lists $`H_3, \dots, H_6`$, while $`H_1 = H_2 = 1`$ comes from Theorem 3 (and Table 1's caption).
3. **Explicit external hypothesis boundary (`ASVMTheorem11Hypothesis`):** Inside Lean 4, all analytic theorems about `HPoly d` (`MainTheorem1..3`, `NonVacuity`) are 100% free of external hypotheses (standard axioms only). Only the all-`d` geometric Ehrhart identification $`\lvert m P_d \cap \mathbb{Z}^d \rvert = [t^m](H_d(t)/(1-t)^d)`$ accepts `ASVMTheorem11Hypothesis` (the even-dilation branch of Ardila–Supina–Vindas-Meléndez 2020, Theorem 1.1) explicitly as a parameter — combining with that published theorem gives a mathematically unconditional proof of Conjecture 26. Direct unconditional lattice counts (independent of `ASVMTheorem11Hypothesis`) are proved in Lean on $`\{1,2,3,4\}\times\{0,1,2\} \cup \{(3,3)\}`$, and bounding-box completeness for `fullPermutahedronLatticePts` is proved in `scripts/specification_checks.lean`.
4. **Dual-tier fail-closed kernel, computability & compiler-override guard (`scripts/check_axioms.lean`):**
   - **Compile-time locks:** definitional equality between `permutahedra_master_proved` (`Master.lean`) and all `5` headline `Prop`s in `Permutahedra132213Statement.lean`.
   - **Tier 0 (`[]` zero axioms):** `z2Cert1..z2Cert8`.
   - **Tier 1 (`[propext]` only — zero `Classical.choice`, zero `Quot.sound`):** `runSWAR`, `cert_swar_d15`, `cert_swar_d229`, `checkA1A3Cert`, `checkA1A3Cert_true`, `checkPhiCert`, `checkPhiCert_true`, and `dyPowFast` (with `!Lean.isNoncomputable` on every `def` and `!info.isUnsafe`).
   - **Tier 2 (`[propext, Classical.choice, Quot.sound]`):** `checkZ2Cert` and `z2Cert1_ok..z2Cert8_ok` (well-founded recursion in `dyPowSqCe`), all `6` master theorems, and principal theorems covering the remaining `19` proof modules (`FiniteCertCore`/`Run` directly in Tier 1; all `21` proof modules covered across Tiers 1–2).
   - **Tier 3 (compiler-override & `unsafe` ban):** blocks `unsafe`, `implemented_by`, `csimp`, and `@[extern]` across all `23` exported `.lean` files (enforced in both `scripts/check_axioms.lean` and `.github/workflows/verify.yml`), followed by `scripts/specification_checks.lean` and required sequential `lake env leanchecker -v` `.olean` replay (`timeout-minutes: 90`).

---

## 1. Main Theorems Resolved & Honest Framing

| Target (`arXiv:2609.06096v2`, flat numbering) | Prior Status | Verified Result | Master Lean Theorem |
| :--- | :---: | :--- | :--- |
| **Conjecture 26** ($`H_d(t)`$ real negative zeros, $`d \ge 3`$) | Open on $`1001 \le d < 2^{62}`$ | **Resolved for all $`d \ge 3`$** (real & complex roots; re-verified $`d \le 1000`$ without CSV) | `mainTheorem1_proved` |
| **Simplicity & strict interlacing** ($`d \ge 4`$) | Not proved in `v2` | Unique repeated root $`H_3=(t+1)^2`$; simple & $`H_d \prec_{\mathrm{strict}} A_{d,d}`$ for all $`d \ge 4`$ | `mainTheorem1_proved` |
| **Davis–Sagan (2018) Q3.13** ($`\Pi = \{132,213\}`$) | Open on $`1001 \le d < 2^{62}`$ | Strict ULC & LC ($`d \ge 4`$), **unimodal for all $`d \ge 1`$** | `mainTheorem1_proved` |
| **§10 single-repair route** ($`a_{d,j} \ge 0`$ for $`j \ge 2`$) | Proposed route | **Disproved at exact $`d = 1{,}215`$** ($`a_{1215,3} < 0`$, all odd $`a_{d,2k+1}`$ eventually $`< 0`$, no finite $`R`$ suffices) | `mainTheorem2_proved` |
| **Proposition 20** (lower tail $`1 \le r \le \lfloor d/4\rfloor`$) | $`d \ge 2^{12} = 4{,}096`$ | **Cauchy-free $`d \ge 60`$** (both $`c = 1/4`$ and $`c_* = 2 - \sqrt{3}`$) | `mainTheorem3_proved` |
| **Proposition 24** (upper coords $`\lfloor d/4\rfloor < j \le d-2`$) | $`d \ge 2^{62}`$ | $`d \ge 230`$ (Zone 1 $`d \ge 165`$ + Zone 2 8-interval `Z2Cert`, classical Fourier inversion on $`[-\pi,\pi]`$) | `mainTheorem3_proved` |
| **Finite range** ($`4 \le d \le 229`$) | External CSV (`d ≤ 1000`) | **Pure-`propext` SWAR `rfl`** (`26,335` coords on `1..229`; `26,329` on `4..229`) | `cert_swar_d229` |

### Key Technical Highlights & Explicit Scope Notes
- **Zone 2 peak upper bound uses classical Fourier inversion on $`[-\pi, \pi]`$:** `split_cf_peak_upper` (`PermutahedraZoneTwoBounds.lean`, cutoff $`u_{\mathrm{split}} = \pi/4`$, Mathlib `integral_gaussian_Ioi`) proves $`\Pr(S = k) \le \frac{1}{c_s \sqrt{2\pi V}} + \frac{3}{4}\exp(-\frac{2-\sqrt{2}}{2}V)`$ with $`c_s = 1 - (\pi/8)^2/6`$. Only the lower-tail argument ($`d \ge 60`$) is Cauchy-free (real-variable Chernoff + fixed-point induction).
- **8 adaptive `Z2Cert` intervals on `[3/2, 31/2]`:** All `21/21` gates pass by `rfl` on `[3/2, 31/20, 2, 24/5, 8, 11, 269/20, 76/5, 31/2]`. Worst exact certified ratio across all eight intervals is **`5124059729756160 / 5956086958630831`** ($`\approx 0.860306 < 0.8604 < 1`$) at `z2Cert7` (`[269/20, 76/5]`).
- **`j = 3` range distinction:** The Lean 4 kernel certifies $`1 \le d \le 1{,}819`$ at scale $`2^{64}`$ (`checkA1A3Cert`, joining the analytic tail $`d \ge 1{,}820`$ in `PermutahedraSingleRepairTails.lean`), while `verify/verify_permutahedra_certs.py` independently cross-checks $`d \le 1{,}216`$ at scale $`2^{128}`$.
- **Out-of-scope results (not formalized, not claimed):** Proposition 9 ($`P_d \cong_{\mathbb{Z}} \mathrm{Newt}(\mathrm{disc}_d)`$ / GKZ 1990) and Proposition 11 / Theorem 2 (strong tournament score sequences / Rehberg's conjecture).
- **Preserved open boundaries:** (1) internal Mathlib proof of ASVM (2020, Theorem 1.1) removing `ASVMTheorem11Hypothesis`; (2) independent formalization of Proposition 9 and Proposition 11 / Theorem 2; (3) exact first sign-change dimensions $`d_{2k+1}`$ for odd $`j \ge 5`$ (beyond $`d_1 = 7, d_3 = 1{,}215`$); (4) Davis–Sagan Question 3.13 for $`\Pi \ne \{132, 213\}`$.

---

## 2. Repository Layout

| Path | Scope |
| :--- | :--- |
| [`Permutahedra132213/Permutahedra132213Statement.lean`](Permutahedra132213/Permutahedra132213Statement.lean) | **Proof-free** (`539` lines, `15` Mathlib-only imports, `0` proofs, `72` kernel decls) |
| `Permutahedra132213/PermutahedraFiniteCert{Core,Run,Sound,Main,CDQ}.lean`, `PermutahedraFiniteCert.lean` | Tilted ODE, pure-`propext` SWAR verifier `runSWAR`, cached `rfl` leaf `cert_swar_d229`, and soundness (`4 ≤ d ≤ 229`) |
| `Permutahedra132213/Permutahedra{GeometryBridge,ASVMBridge,RepairCone}.lean` | Lemma 5, Theorem 8, Lemma 12, Rado/Burnside, `ASVMTheorem11Hypothesis` wrapper, Lemma 13–15, Cor. 16, strict interlacing, ULC |
| `Permutahedra132213/Permutahedra{BookBase,LowerTailAndBook,ZoneOne}.lean` | `PKernel_conv_dominance`, `rigorous_ch_bound`, Cauchy-free lower tail (`d ≥ 60`), Uniform Zone 1 (`d ≥ 165`), `a_{d,d-1} > 0` |
| `Permutahedra132213/PermutahedraSingleRepair{Base,Tails,Disproof}.lean` | General `a_{d,j}` asymptotic, odd negativity, `d ≥ 305` & `d ≥ 1820` tails, `1..1819` `rfl` cert, **Main Theorem 2** |
| `Permutahedra132213/PermutahedraZoneTwo{Base,Bounds,Engine,Sound,}.lean` | Limiting profiles, Darroch `x ≤ 31/2`, discrete bathtub, split-CF Fourier upper bound on $`[-\pi,\pi]`$, `8` `Z2Cert` `rfl` certs (`d ≥ 230`) |
| [`Permutahedra132213/Master.lean`](Permutahedra132213/Master.lean) | Master assembly proving `PermutahedraMasterStatement` (`mainTheorem1..4_proved`, `nonVacuity_proved`, `permutahedra_master_proved`) |
| [`Permutahedra132213.lean`](Permutahedra132213.lean) | Thin barrel re-exporting all `22` strictly acyclic submodules |
| [`scripts/check_axioms.lean`](scripts/check_axioms.lean) | Dual-tier fail-closed `Lean.collectAxioms`, computability & compiler-override guard |
| [`scripts/specification_checks.lean`](scripts/specification_checks.lean) | Machine-checked bounding-box completeness (`fullPermutahedronLatticePts`), trap examples, dual defs & Table 1 volumes |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | 1:1 `Statement.lean` map, 3-column boundary sheet, specification sanity & implicit conventions guide |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | CI (`timeout-minutes: 90`): strict 1-process serial `lake build`, source guard, `check_axioms`, `specification_checks`, sequential `leanchecker`, full Python verification |
| `verify/` | Pure Python 3.10+ stdlib exact verifier (`verify_permutahedra_certs.py`, `test_verify.py`, `requirements.txt`, `max_abs_error = 0`) |
| [`paper/Main.tex`](paper/Main.tex) | Self-contained full-proof manuscript matching the Lean 4 modules one-to-one |

*(Total standalone Lean 4.36.0 library: `30,669` acyclic lines across `22` strictly acyclic modules plus `28`-line thin barrel = `30,697` total lines, `935` source theorems in namespace `Permutahedra132213`, `0` non-module-system warnings; the `8` files directly importing `Mathlib.*` emit only Lean 4.36.0's standard `module`-system import advisory.)*

---

## 3. Quick Reproduction

### Lean 4.36.0 Kernel, Dual-Tier Axiom Audit & `.olean` Replay
Requires [elan / Lean 4.36.0](https://github.com/leanprover/elan) matching `lean-toolchain` and pinned Mathlib4 (`lake-manifest.json`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). Build strictly serially (1 process at a time) so the pure-GMP `rfl` leaf `PermutahedraFiniteCertRun` runs comfortably within 16 GB RAM:
```bash
lake exe cache get
for mod in \
  Permutahedra132213.Permutahedra132213Statement \
  Permutahedra132213.PermutahedraFiniteCertCore \
  Permutahedra132213.PermutahedraFiniteCertRun \
  Permutahedra132213.PermutahedraFiniteCert \
  Permutahedra132213.PermutahedraFiniteCertSound \
  Permutahedra132213.PermutahedraFiniteCertMain \
  Permutahedra132213.PermutahedraFiniteCertCDQ \
  Permutahedra132213.PermutahedraGeometryBridge \
  Permutahedra132213.PermutahedraASVMBridge \
  Permutahedra132213.PermutahedraRepairCone \
  Permutahedra132213.PermutahedraBookBase \
  Permutahedra132213.PermutahedraLowerTailAndBook \
  Permutahedra132213.PermutahedraZoneOne \
  Permutahedra132213.PermutahedraSingleRepairBase \
  Permutahedra132213.PermutahedraSingleRepairTails \
  Permutahedra132213.PermutahedraSingleRepairDisproof \
  Permutahedra132213.PermutahedraZoneTwoBase \
  Permutahedra132213.PermutahedraZoneTwoBounds \
  Permutahedra132213.PermutahedraZoneTwoEngine \
  Permutahedra132213.PermutahedraZoneTwoSound \
  Permutahedra132213.PermutahedraZoneTwo \
  Permutahedra132213.Master; do
  lake build "$mod"
done
lake build
lake env lean scripts/check_axioms.lean
lake env lean scripts/specification_checks.lean
for mod in \
  Permutahedra132213.Permutahedra132213Statement \
  Permutahedra132213.PermutahedraFiniteCertCore \
  Permutahedra132213.PermutahedraFiniteCertRun \
  Permutahedra132213.PermutahedraFiniteCert \
  Permutahedra132213.PermutahedraFiniteCertSound \
  Permutahedra132213.PermutahedraFiniteCertMain \
  Permutahedra132213.PermutahedraFiniteCertCDQ \
  Permutahedra132213.PermutahedraGeometryBridge \
  Permutahedra132213.PermutahedraASVMBridge \
  Permutahedra132213.PermutahedraRepairCone \
  Permutahedra132213.PermutahedraBookBase \
  Permutahedra132213.PermutahedraLowerTailAndBook \
  Permutahedra132213.PermutahedraZoneOne \
  Permutahedra132213.PermutahedraSingleRepairBase \
  Permutahedra132213.PermutahedraSingleRepairTails \
  Permutahedra132213.PermutahedraSingleRepairDisproof \
  Permutahedra132213.PermutahedraZoneTwoBase \
  Permutahedra132213.PermutahedraZoneTwoBounds \
  Permutahedra132213.PermutahedraZoneTwoEngine \
  Permutahedra132213.PermutahedraZoneTwoSound \
  Permutahedra132213.PermutahedraZoneTwo \
  Permutahedra132213.Master; do
  lake env leanchecker -v "$mod"
done
```

### Exact Python Verification Suite (Pure Standard Library)
Requires **Python 3.10+ standard library only** (zero external runtime dependencies; see `verify/requirements.txt`; `pytest` is used solely as the test runner). Uses exact arbitrary-precision integer and `fractions.Fraction` arithmetic (`max_abs_error = 0`), plus `60`-digit `decimal.Decimal` cross-checks on `Z2Cert` analytic endpoints:
```bash
# Fast mode (~1.5 s: Thm. 3 / Table 1, Lem. 12, 13 lattice counts, 14 ASVM gcd checks, 1,470 conv-dom, 8 Z2Certs)
python verify/verify_permutahedra_certs.py --fast
pytest verify/test_verify.py -v

# Full mode (~77 s: adds exact integer ODE on d <= 229 and 2^128 dyadic j = 3 check through d = 1216)
python verify/verify_permutahedra_certs.py
PERMUTAHEDRA_RUN_FULL=1 pytest verify/test_verify.py -v
```

### Manuscript (`paper/Main.tex`)
```bash
cd paper && pdflatex Main.tex && pdflatex Main.tex
```

---

## AI-Assistance and Methodology Disclosure

Proof exploration, exact integer/rational verification coding in Python, Lean 4.36.0 + Mathlib4 formalization, and manuscript drafting were predominantly AI-assisted using **Google Antigravity** under the author's direction. The human author directed problem selection, soundness constraints (proof-free `Statement.lean` isolation, strictly `propext`-only computable `rfl` certifiers, dual-tier axiom and compiler-override checks), line-by-line auditing of the formal statements against the rendered PDF of `arXiv:2609.06096v2`, prior-art attribution (notably de Castro 2026 and Ardila–Supina–Vindas-Meléndez 2020), and open-boundary preservation. While the Lean 4.36.0 kernel checks every derivation step, verifying that the formal definitions match the intended mathematical statements remains open to human review.

## License

Released under the [MIT License](LICENSE).

## Contact

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
