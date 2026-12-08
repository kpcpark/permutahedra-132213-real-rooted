# Human Reviewer Audit Guide (`REVIEW_GUIDE.md`)

This guide explains **what a human mathematician or referee needs to check** to verify that our standalone Lean 4.36.0 + Mathlib4 formalization faithfully resolves Conjecture 26 and disproves the Section 10 single-repair route of:

> Pedro M. M. de Castro,
> *"On the real-rootedness of Ehrhart h\*-polynomials of (132,213)-avoiding permutahedra"*,
> `arXiv:2609.06096v2` (`[math.CO, math.MG]`, v1 submitted 5 September 2026; v2 posted 29 October 2026, manuscript dated 28 October 2026, 37 pp.),
> DOI `10.48550/arXiv.2609.06096`.

With explicit attribution of:
- de Castro's Burnside connected cycle-index series (`eq. (15)`), refined Eulerian expansion (`eq. (21)`), and Corollary 16 adjacent-difference repair cone ($`c_* = 2 - \sqrt{3}`$, `eq. (25)`);
- the even-dilation branch (`2m`) of **Theorem 1.1 of Federico Ardila, Mariel Supina, and Andrés R. Vindas-Meléndez** (*Proc. Amer. Math. Soc.* 148, 2020, 5091–5107, DOI `10.1090/proc/15113`), passed explicitly as `ASVMTheorem11Hypothesis` on the all-`d` geometric Ehrhart wrapper;
- classical **Question 3.13** of Robert Davis and Bruce Sagan (*Eur. J. Combin.* 74, 2018, 48–84, DOI `10.1016/j.ejc.2018.07.006`) for $`\Pi = \{132, 213\}`$;
- **classical Fourier inversion on $`[-\pi, \pi]`$** (`u_split = π / 4`, Mathlib `integral_gaussian_Ioi`) for the Zone 2 Poisson–binomial peak upper bound (`split_cf_peak_upper` in `PermutahedraZoneTwoBounds.lean`). Only the lower-tail argument ($`d \ge 60`$) is Cauchy-free (real-variable Chernoff + fixed-point induction).

> **Flat Rendered-PDF `v2` Numbering Lock (`1..26`):** `arXiv:2609.06096v1` used section-scoped theorem numbers (`Conjecture 10.1`, threshold $`2^{72}`$). **`arXiv:2609.06096v2` uses a single flat theorem counter `1..26`** (Theorems 1–4, Lemmas 5–6, Theorems 7–8, Proposition 9 [out of scope], Corollary 10, Proposition 11 [out of scope], Lemmas 12–15, Corollary 16, Lemmas 17–19, Proposition 20 [$`d \ge 2^{12} = 4{,}096`$], Lemmas 21–23, Proposition 24 [$`d \ge 2^{62}`$], Theorem 25, **Conjecture 26**), equations `(1)–(27)`, and **Table 1** ($`H_3, \dots, H_6`$; note $`H_1 = H_2 = 1`$ comes from **Theorem 3** and Table 1's caption). Every citation in this repository follows the rendered `v2` PDF numbering.

---

## 1. Two-Step Verification Architecture

1. **Deterministic Machine Verification (Lean 4.36.0 + Dual-Tier Fail-Closed Guard + `.olean` Replay):**
   All `22` strictly acyclic Lean 4.36.0 modules (`30,669` lines, `935` source theorems) under `Permutahedra132213/` (re-exported by the `28`-line thin barrel `Permutahedra132213.lean` = `30,697` total lines) compile strictly serially against pinned Mathlib4 (`v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, and `0` non-module-system warnings (the `8` modules directly importing `Mathlib.*` emit only Lean 4.36.0's standard `consider adding module` import advisory):
   - **Dual-tier fail-closed audit (`scripts/check_axioms.lean`):**
     - *Compile-time specification locks (`StatementLocks`):* proves definitional equality between `Permutahedra132213.permutahedra_master_proved` (`Master.lean`) and all five headline `Prop`s in `Permutahedra132213/Permutahedra132213Statement.lean`, plus explicit `∀` unfolding of Conjecture 26 and the `d = 1215` threshold.
     - *Tier 0 (zero-axiom certificate records):* confirms `z2Cert1..z2Cert8` have axiom list `[]`, `!Lean.isNoncomputable`, and `!info.isUnsafe`.
     - *Tier 1 (strictly `propext`-only core certifiers & pure `rfl` witnesses):* confirms `runSWAR`, `cert_swar_d15`, `cert_swar_d229`, `checkA1A3Cert`, `checkA1A3Cert_true`, `checkPhiCert`, `checkPhiCert_true`, and `dyPowFast` lie strictly inside `[propext]` (**zero `Classical.choice`, zero `Quot.sound`**), with `!info.isUnsafe` (and `!Lean.isNoncomputable` for every `def`).
     - *Tier 2 (standard three axioms):* confirms `checkZ2Cert` and `z2Cert1_ok..z2Cert8_ok` (which invoke well-founded recursion inside `dyPowSqCe`), all `6` master theorems, and principal theorems spanning the remaining `19` proof modules (completing direct coverage of all `21` proof modules across Tiers 1–2) lie strictly inside `{propext, Classical.choice, Quot.sound}` with `!info.isUnsafe`.
     - *Tier 3 (compiler-override & `unsafe` source guard):* strips comments, strings, raw strings, and character literals across all `23` exported `.lean` files (`Permutahedra132213.lean` + `22` submodules) and fails closed on any `unsafe`, `implemented_by`, `csimp`, or attribute `implemented_by`/`extern`/`csimp` (independently mirrored in `.github/workflows/verify.yml`).
   - **Machine-checked specification sanity script (`scripts/specification_checks.lean`):** checks bounding-box completeness for `fullPermutahedronLatticePts`, positive examples, negative trap counterexamples, dual-definition edge cases, and Table 1 normalized volumes directly inside the Lean 4 kernel.
   - **Independent `.olean` kernel replay (`.github/workflows/verify.yml`, `timeout-minutes: 90`):** runs strictly serial 1-process `lake build` (accommodating the pure-GMP `rfl` leaf `PermutahedraFiniteCertRun.lean`), executes `check_axioms.lean` and `specification_checks.lean`, runs sequential `lake env leanchecker -v` over all `22` declaration modules (the `28`-line thin barrel `Permutahedra132213.lean` contains zero declarations), and executes the pure-stdlib Python exact verifier (`verify/`).

2. **Human-Auditable Specification (`Permutahedra132213/Permutahedra132213Statement.lean`, `539` lines, proof-free):**
   You do **not** need to read the `30,130` lines of downstream proofs to verify mathematical fidelity. Every definition, external hypothesis, and all five headline propositions are isolated in:
   - [`Permutahedra132213/Permutahedra132213Statement.lean`](Permutahedra132213/Permutahedra132213Statement.lean) (`539` lines, `30,906` bytes)
   - Imports **only** `15` standard Mathlib modules (`L1–L15`) — zero local proof imports.
   - Contains **zero** `theorem`, `lemma`, `example`, `by`, `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` tokens (`0` kernel theorems, `72` kernel declarations).

---

## 2. Primary Source ↔ `Permutahedra132213Statement.lean` Line-by-Line Map

| Rendered `v2` PDF Item (`arXiv:2609.06096v2`) | `Statement.lean` Lines | Lean Identifier(s) & Fidelity Notes |
| :--- | :---: | :--- |
| **Mathlib-only imports** | `L1–L15` | `GCDMonoid`, `Polynomial.{AlgebraMap,Splits}`, `Convex.Hull`, `Log/Sqrt`, `Complex`, `Finset.Card`, `Choose/Factorial/Totient/Divisors`, `Perm.{Cycle,Fin}` |
| **§1 Descents & pattern avoidance** | `L106–L129` | `des`, `ContainsPat`, `AvoidsPat`, `pat132` (`swap 1 2` = `[0,2,1]`), `pat213` (`swap 0 1` = `[1,0,2]`), `av132213` |
| **§1 Permutahedron $`P_d`$ & dilate $`m P_d \cap \mathbb{Z}^d`$** | `L132–L148` | `permVec` (`+1` shift to `{1,…,d}`), `permutahedron132213`, `dilatedPermutahedron`, `permLatticePts` (`[m, md]^d`) |
| **§3 eqs. `(5)–(7)` chain model $`2m R_d`$** | `L152–L163` | `chainPolytopeDilate` (`Monotone`, sum $`md(d-1)`$, prefixes $`\ge mk(k-1)`$), `chainLatticePts` (`[0, 2m(d-1)]^d`) |
| **Theorem 8 lattice map $`\Psi_d, \Psi_{d,m}`$** | `L167–L173` | `latticeEquivMap` ($`d + i - x_i`$), `latticeEquivMapDilate` ($`m(d + i) - x_i`$, 0-indexed `i = i.val` matching 1-indexed $`d + i - 1 - x_i`$) |
| **§5 Full permutahedron $`\Pi_d^{\mathrm{full}}`$ & fixed pts** | `L176–L192` | `fullPermutahedron` (`{0,…,d-1}` translate), `dilatedFullPermutahedron`, `fullPermutahedronLatticePts`, `fixedFullPermLatticePts` |
| **§5 eq. `(12)` & ASVM (2020) Thm. 1.1** | `L197–L235` | `permCycleOf`, `permCycles`, `setPartitions`, `asvmBlockWeight`, `asvmCycleSum`, **`ASVMTheorem11Hypothesis`** (explicit external hypothesis) |
| **Lemma 12, eqs. `(13), (15)` connected series** | `L239–L262` | `connectedPermSum` (`eq. (13)`), `binomPoly`, `KPoly` (`eq. (15)`), `KTrunc` |
| **eqs. `(14), (18), (26)` coordinates** | `L266–L282` | `FPoly` ($`\mathcal{F}_d`$), `C_coeff` ($`C_{d,q}`$), `a_coeff` ($`a_{d,j}`$, 0-indexed $`0 \le j \le d - 1`$), `alpha_coeff` ($`d!\,a_{d,j}`$) |
| **eqs. `(8), (21)` refined Eulerian & $`H_d(t)`$** | `L288–L297` | `refinedEulerian` ($`A_{d,i}`$, 1-based $`1 \le i \le d`$), `HPoly` ($`\sum_{j=0}^{d-1} a_{d,j} A_{d,j+1}`$) |
| **Lemma 15 & Cor. 16, eqs. `(23)–(25)` repair cone** | `L300–L330` | `cStar` ($`2 - \sqrt{3}`$), `adjDiff` ($`E_{d,c}^{(r)}`$), `weightedTail` ($`S_{d,r}(c)`$, stops at $`d - 2`$), `finiteRepairFamily`, `repairFamily`, `InNonnegCone`, `IsCompatibleFamily` |
| **§8 eq. `(27)` reversed kernel $`\mathfrak{P}_n, c_n`$** | `L334–L343` | `PKernel` ($`(n^2(n-1)!)^{-1}\prod_{q=1}^{n-1}(2n-q+qz)`$), `cCentral` ($`\binom{2n}{n}/(2n^2)`$) |
| **Root, interlacing, ULC & Ehrhart predicates** | `L349–L399` | `HasAllRealNegativeZeros`, `HasSimpleNegativeRoots`, `StrictInterlacesEqualDeg`, `IsStrictlyULC`, `IsStrictlyLogConcave`, `IsUnimodal`, `EhrhartNumeratorMatches` |
| **Headline Prop 1 (Conj. 26 + Q3.13)** | `L411–L420` | `MainTheorem1Statement` (real & complex roots $`d \ge 3`$, $`H_3 = (t+1)^2`$, simple & interlacing $`d \ge 4`$, strict tails, ULC/LC, unimodal $`d \ge 1`$) |
| **Headline Prop 2 (§10 single-repair disproof)** | `L432–L445` | `MainTheorem2Statement` ($`j=1`$ exact signs, $`j=3`$ $`1214 \to 1215`$, cone exclusion at $`d=1215`$, $`(\log d)^{\max(j,3)}`$ asymptotic, finite $`R`$ failure) |
| **Headline Prop 3 (Prop. 20 & 24 collapse)** | `L453–L463` | `MainTheorem3Statement` (`PKernel` dominance, lower tail $`d \ge 60`$, upper zone $`d \ge 230`$, $`a_{d,d-1}>0`$, SWAR finite range $`4 \le d \le 229`$) |
| **Headline Prop 4 (Bridge & ASVM wrapper)** | `L477–L507` | `MainTheorem4Statement` (Lem. 15 compat. & sharpness, Cor. 16, Lem. 5, Thm. 8, Lem. 12, conditional ASVM wrapper [via Lem. 13], 13 unconditional lattice counts) |
| **Headline Prop 5 (Thm. 3, Table 1, non-vacuity)** | `L515–L529` | `NonVacuityStatement` ($`\alpha_{1..3}`$, Thm. 3 $`H_1=H_2=1`$, Table 1 $`H_3..H_6`$, $`a_{7,1}=-1/15`$, $`\alpha_{7,1}=-336`$) |
| **Master bundled target** | `L532–L537` | `PermutahedraMasterStatement` — proved verbatim by `permutahedra_master_proved` in `Master.lean` |

---

## 3. Master Three-Column Boundary & Notation Sheet (Locked Before `paper/Main.tex`)

Every symbol, constant, threshold, and side condition in `paper/Main.tex` matches the exact Lean 4 term below.

| Mathematical Symbol / Statement (`Main.tex`) | Lean Identifier (`Module`) | Exact Formula / Bound / Side-Conditions |
| :--- | :--- | :--- |
| Descent count $`\operatorname{des}(\pi)`$ | `des` (`Statement`) | $`\lvert\{k \in \{0,\dots,d-2\} : \pi(k+1) < \pi(k)\}\rvert`$ (`0` for $`d = 0`$) |
| Avoidance class $`\operatorname{Av}_d(132, 213)`$ | `av132213`, `av132213_card` (`Statement`, `GeometryBridge`) | $`\lvert\operatorname{Av}_d(132,213)\rvert = 2^{d-1}`$ for all $`d \ge 1`$; `pat132 = swap 1 2`, `pat213 = swap 0 1` |
| Dilated lattice equivalence $`\Psi_{d,m}`$ | `latticeEquivMapDilate`, `theorem8_lattice_equiv` (`Statement`, `GeometryBridge`) | $`\Psi_{d,m}(x)_i = m(d + i) - x_i`$ (0-indexed `i.val`); bijection $`m P_d \to 2m R_d`$, full box completeness for `permLatticePts`/`chainLatticePts`, $`\forall d \ge 1, m \ge 0`$ |
| Rado block-average inclusion | `fullPermutahedron_monotone_iff` (`ASVMBridge`) | For monotone $`a : \operatorname{Fin} d \to \mathbb{R}`$, $`a \in 2m\Pi_d^{\mathrm{full}} \iff a \in 2m R_d`$ |
| Burnside orbit average | `burnside_chain_eq_sum_fixed` (`ASVMBridge`) | $`d! \cdot \lvert 2m R_d \cap \mathbb{Z}^d \rvert = \sum_{\sigma \in S_d} \lvert (2m \Pi_d^{\mathrm{full}})^\sigma \cap \mathbb{Z}^d \rvert`$ |
| ASVM (2020) Thm. 1.1 external hypothesis | `ASVMTheorem11Hypothesis` (`Statement`) | $`\forall d \ge 1, m \ge 0, \sigma \in S_d:\; \lvert(2m\Pi_d^{\mathrm{full}})^\sigma \cap \mathbb{Z}^d\rvert = \sum_\pi (\prod_{B \in \pi} \gcd_B \cdot s_B^{\lvert B \rvert - 2})(2m)^{r(\sigma)-\lvert\pi\rvert}`$ |
| Connected cycle-index closed form (Lem. 12) | `KPoly`, `lemma12_connected_cycle_index` (`Statement`, `GeometryBridge`) | $`d!^{-1}\mathrm{connectedPermSum}(d) = K_d(y) = d^{-2}\sum_{h \mid d}\varphi(h)\binom{(1+y)d/h - 1}{d/h - 1}`$ ($`d \ge 1`$) |
| Exponential series & ODE | `FPoly`, `FPoly_ode` (`Statement`, `FiniteCert`) | $`\mathcal{F}_0 = 1`$; $`d \mathcal{F}_d = \sum_{n=1}^d n K_n \mathcal{F}_{d-n}`$ ($`d \ge 1`$); $`C_{d,q} = [y^q]\mathcal{F}_d`$ |
| Refined Eulerian coordinates $`a_{d,j}, \alpha_{d,j}`$ | `a_coeff`, `alpha_coeff` (`Statement`) | $`a_{d,j} = \sum_{q=0}^j (-1)^{j-q}\binom{d-1-q}{j-q}2^q C_{d,q}`$ ($`0 \le j \le d-1`$); $`\alpha_{d,j} = d!\,a_{d,j}`$; $`a_{d,0} = 1`$ |
| Refined Worpitzky identity (Lem. 13) | `refined_worpitzky` (`RepairCone`) | $`\forall d \ge 1, 1 \le i \le d, m \ge 0:\; \sum_{k < \min(d,m+1)} [t^k]A_{d,i}\binom{m-k+d-1}{d-1} = m^{i-1}(m+1)^{d-i}`$ |
| Optimal repair constant & tails | `cStar`, `weightedTail`, `corollary16_cone_decomp` (`Statement`, `RepairCone`) | $`c_* = 2 - \sqrt{3}`$; $`S_{d,r}(c) = \sum_{j=r}^{d-2} c^{j-r} a_{d,j}`$ ($`1 \le r \le d - 2`$); exact telescoping eq. `(25)` for $`d \ge 4, c \in \mathbb{R}`$ |
| Repair compatibility & sharpness (Lem. 15) | `lemma15_repair_compatible`, `lemma15_cStar_sharp` (`RepairCone`) | $`\Gamma_{d,c}`$ compatible for $`d \ge 4, 0 \le c \le c_*`$; incompatible at $`d = 4`$ for every $`c > c_*`$ |
| Simplicity, strict interlacing & ULC | `tail_pos_implies_simple_interlacing`, `simple_neg_implies_strictly_ULC` (`RepairCone`) | For $`d \ge 4, 0 \le c \le c_*`$, $`a_{d,d-1}>0, S_{d,1}(c)>0, S_{d,r}(c)\ge 0`$ ($`2\le r \le d-2`$) $`\implies \deg H_d = d-1`$, simple neg. roots, $`H_d \prec_{\mathrm{strict}} A_{d,d}`$ (rightmost root $`0`$ in $`A_{d,d}`$), strict ULC & LC |
| Finite-cone exclusion criterion | `not_in_finiteRepairFamily_of_neg` (`RepairCone`) | $`1 \le d, R \le j < d, a_{d,j} < 0 \implies \forall c \in \mathbb{R},\; H_d \notin \operatorname{cone}(\mathrm{finiteRepairFamily}\;d\;R\;c)`$ |
| General coordinate asymptotic | `C_coeff_asymp_bound`, `a_coeff_asymptotic` (`SingleRepairBase`) | $`\forall j \ge 1,\; \lvert a_{d,j} - \frac{(-1)^j}{j!}d^j\rvert \le C d^{j-1}(\log d)^{\max(j,3)}`$ ($`d \ge D`$; $`\max(j,3)`$ handles $`q=1`$) |
| Elementary `j = 1, 3` analytic tails | `a_coeff_one_neg_ge_305`, `a_coeff_three_neg_ge_1820` (`SingleRepairTails`) | $`a_{d,1} < 0`$ for $`d \ge 305`$; $`a_{d,3} < 0`$ for $`d \ge 1{,}820`$ (6-prime log enclosures `2,3,5,7,11,13` + MVT antiderivatives) |
| Finite `j = 1, 3` `rfl` cert ($`1..1{,}819`$) | `checkA1A3Cert`, `mainTheorem2_proved` (`SingleRepairDisproof`) | Scale $`2^{64}`$ in Lean (`1..1819`) + analytic tail $`d \ge 1820`$ (vs. Python `verify_permutahedra_certs.py` checking $`d \le 1216`$ at $`2^{128}`$): $`a_{d,3}>0`$ ($`4..1214`$), $`a_{1215,3}<0`$, $`a_{d,3}<0`$ ($`d\ge 1215`$) |
| $`c`$-independent finite-$`R`$ witness | `finite_repair_family_insufficient` (`SingleRepairBase`) | Given $`R`$, takes $`j = 2R + 1`$ and $`d = \max(D, 2R + 3)`$ independent of $`c`$ |
| Reversed polynomials & ODE | `RPoly`, `JPoly`, `RPoly_ode` (`BookBase`) | $`d\mathcal{R}_d = d J_d + (z-1)\sum_{k=1}^{d-1} k J_k \mathcal{R}_{d-k}`$; $`J_4 = (27 + 29z + 5z^2 + 3z^3)/12`$ |
| Convolution dominance (`Book Lemma`) | `PKernel_conv_dominance` (`BookBase`) | $`\forall n,s \ge 1, m \ge 0:\; [z^m](\mathfrak{P}_n\mathfrak{P}_s) \le \frac{c_n c_s}{c_{n+s}}[z^m]\mathfrak{P}_{n+s}`$ (sorted-ratio dominance, not Schur majorization) |
| Cauchy-free lower tail (`Prop. 20`) | `abs_a_coeff_tail_chernoff`, `rigorous_ch_bound`, `lower_tail_pos_d_ge_60` (`LowerTailAndBook`) | $`\forall d \ge 60, 1 \le r \le \lfloor d/4\rfloor:\; S_{d,r}(1/4) > 0 \land S_{d,r}(c_*) > 0`$ (via `780000 · (792/1000)^60 ≤ (95/100)^4` and top-term `< 5%`) |
| Uniform Zone 1 & top coordinate | `Zone1Rat`, `zone1_pos_d_ge_165`, `a_coeff_top_pos` (`ZoneOne`) | $`d \ge 165, p_{d,m-1} \le \frac{3}{2} p_{d,m} \implies a_{d,d-1-m} > 0`$; $`\forall d \ge 3,\; a_{d,d-1} > 0`$ |
| Limiting profile & variance sandwich | `lamInf`, `muInf`, `varInf`, `var_pkProb_sandwich` (`ZoneTwoBase`) | $`n v_\infty(x) - \frac{1}{4} \le \mathrm{Var}(X_{n,x}) \le n v_\infty(x) + \frac{1}{2}`$ ($`n \ge 1, x > 1`$); non-monotone `varInf` peak near $`x \approx 3`$ handled across `[2, 3]`, `(3, 25/8)`, `[25/8, 24/5]` |
| Split-CF Fourier peak upper bound | `split_cf_peak_upper` (`ZoneTwoBounds`) | Classical Fourier inversion on $`[-\pi, \pi]`$, cutoff $`u_{\mathrm{split}} = \pi/4`$: $`\Pr(S=k) \le \frac{1}{c_s\sqrt{2\pi V}} + \frac{3}{4}\exp(-\frac{2-\sqrt{2}}{2}V)`$, $`c_s = 1 - (\pi/8)^2/6`$ |
| Discrete bathtub peak lower bound | `pk_peak_lower_of_vmax` (`ZoneTwoBounds`) | $`12 c_{\mathrm{lo}}^2(v_{\max} + \frac{1}{12d}) \le 1 \implies \frac{c_{\mathrm{lo}}}{\sqrt{d}}\mathfrak{P}_d(x) \le p_{d,m} x^m`$ |
| Darroch upper ratio bound | `darroch_x_le_31_2` (`ZoneTwoBounds`) | $`\forall d \ge 230, 1 \le m \le d - 2 - \lfloor d/4\rfloor:\; p_{d,m-1} \le \frac{31}{2} p_{d,m}`$ (uses $`\mu_\infty(31/2) \ge 3/4`$) |
| Zone 2 adaptive 8-interval certs | `checkZ2Cert`, `zone2_interval_sound`, `zone2_upper_pos_d_ge_230` (`ZoneTwo{Engine,Sound,}`) | Scale `2^30`, `n_ex = 60`, `k_1 = 20`, 21/21 gates × 8 intervals covering `[3/2, 31/2]`; worst ratio **`5124059729756160 / 5956086958630831`** ($`\approx 0.860306 < 0.8604 < 1`$) at `z2Cert7` `[269/20, 76/5]` |
| SWAR finite cert ($`4 \le d \le 229`$) | `runSWAR`, `cert_swar_d229`, `finite_cert_d4_to_229` (`FiniteCert{Core,Run,CDQ}`) | Scale `2^36`, `BT = 416`-bit slots, `RBITS = 40`; `26,335` coordinates evaluated on `1 ≤ d ≤ 229` (`26,329` on `4 ≤ d ≤ 229`); $`a_{d,j}>0`$ ($`j\ne 1`$) & $`4a_{d,1}+a_{d,2}>0`$ |

---

## 4. Specification Sanity Checks & Implicit Conventions (1-Page Audit View)

All Lean checks below are compiled and verified by `lake env lean scripts/specification_checks.lean` (and executed in CI).

### 4.1 Positive Examples & Negative Trap Counterexamples

| Check Category | Mathematical Statement | Lean Witness (`scripts/specification_checks.lean`) | Guards Against |
| :--- | :--- | :--- | :--- |
| **Positive example** | $`123 \in \operatorname{Av}_3(132, 213)`$ | `id3_in_av132213` | Over-restrictive `AvoidsPat` making `av132213` empty |
| **Negative trap (`v2` §1)** | $`2413`$ contains $`132`$ (subsequence $`2,4,3`$) | `perm2413_not_avoids_132` | Reversed order comparison or wrong `pat132` permutation |
| **Negative traps** | $`132 \notin \operatorname{Av}_3(132,213)`$, $`213 \notin \operatorname{Av}_3(132,213)`$ | `pat132_not_in_av132213`, `pat213_not_in_av132213` | Swapped/identity pattern definitions |
| **Negative trap (Lem. 15)** | $`\Gamma_{4, 1/3}`$ is **not** compatible ($`1/3 > 2 - \sqrt{3}`$) | `repair_incompatible_at_one_third` | Vacuously true `IsCompatibleFamily` or wrong `cStar` |
| **Negative trap (§10)** | $`H_{1215} \notin \operatorname{cone}(\mathrm{finiteRepairFamily}\;1215\;2\;c_*)`$ | `single_repair_d1215_excluded` | Off-by-one between `R = 2` (single-repair) and `R = 3` |
| **Negative trap (`d = 3`)** | $`H_3(t) = (t+1)^2`$ fails `HasSimpleNegativeRoots` | `HPoly_three_not_simple` | Non-strict monotonicity allowing repeated roots |

### 4.2 Dual-Definition, Bounding-Box & Foundational Reproductions

- **Bounding-box completeness for `fullPermutahedronLatticePts`:** `MainTheorem4Statement` proves bounding-box completeness directly for `permLatticePts` and `chainLatticePts`; `scripts/specification_checks.lean` additionally proves `fullPermutahedronLatticePts_mem_iff`:
  $`\forall d, m \in \mathbb{N},\; \forall a : \operatorname{Fin} d \to \mathbb{Z},\quad a \in \texttt{fullPermutahedronLatticePts}\;d\;m \iff (i \mapsto (a_i : \mathbb{R})) \in 2m\Pi_d^{\mathrm{full}}`$,
  confirming that `[0, 2m(d-1)]^d` loses zero integer points (including `d = 0, 1` and `m = 0`).
- **Dual-definition & boundary checks:** `latticeEquivMap_eq_dilate_one` ($`\Psi_d = \Psi_{d,1}`$); `weightedTail_at_zero` ($`S_{d,r}(0) = a_{d,r}`$ via `0^0 = 1`); `asvmBlockWeight_singleton` ($`w(\{c\}) = \lvert c\rvert \cdot \lvert c\rvert^{-1} = 1`$ in $`\mathbb{Q}`$); `PKernel_eval_zero_eq_cCentral` ($`\mathfrak{P}_n(0) = c_n`$).
- **Primary-source reproductions:** `table1_volumes_and_m0` checks $`H_3(1)=4, H_4(1)=32, H_5(1)=400, H_6(1)=6912`$ (Table 1 / Cor. 10 $`2^{d-1}d^{d-3}`$) and $`\lvert\operatorname{Av}_3\rvert=4, \lvert\operatorname{Av}_4\rvert=8`$ (Lemma 5); `verify/test_verify.py::test_04` additionally cross-checks `ASVMTheorem11Hypothesis` (`v2` eq. `(12)`) directly against lattice-point enumeration across `14` cases (`12` with non-unit $`\gcd \in \{2, 3, 4\}`$).

### 4.3 Mutation Audit Table (What Happens If a Hypothesis Is Weakened or Mutated?)

| Definition / Theorem | Hypothetical Mutation | Outcome & Verification |
| :--- | :--- | :--- |
| `MainTheorem1Statement` | Change `4 ≤ d` to `3 ≤ d` in `HasSimpleNegativeRoots` | **Refuted:** `HPoly_three_not_simple` ($`H_3 = (t+1)^2`$) |
| `MainTheorem4Statement` | Change `c ≤ cStar` to `c ≤ 1/3` in `lemma15_repair_compatible` | **Refuted:** `repair_incompatible_at_one_third` |
| `MainTheorem2Statement` | Change `d ≤ 1214` to `d ≤ 1215` in `a_coeff d 3 > 0` | **Refuted:** `a_coeff 1215 3 < 0` |
| `weightedTail` | Extend upper sum limit `d - 2` to `d - 1` | **Breaks `corollary16_cone_decomp`:** `a_{d,d-1}` belongs to the standalone $`A_{d,d}`$ term in `eq. (25)` |
| `setPartitions` | Drop `B.Nonempty` requirement | **Breaks `asvmBlockWeight`:** empty block produces `0^(-2) = 0` in Lean's total `ℚ` power |
| `asvmCycleSum` | Omit `1`-cycles (fixed points) from `permCycles` | **Breaks `m = 0` & `lemma12_connected_cycle_index`:** fixed points are valid length-1 cycles in `v2` eq. `(12)` |

### 4.4 Implicit Conventions & Edge-Case Notes

1. **0-indexing vs. 1-indexing:** Permutations act on `Fin d` (`0..d-1`). `permVec` and `refinedEulerian` (`1 ≤ i ≤ d`) shift values by `+ 1` to match `{1, …, d}` in `arXiv:2609.06096v2`. Meanwhile `a_coeff d j` is `0`-indexed (`0 ≤ j ≤ d - 1`), so `HPoly d = ∑_{j=0}^{d-1} a_{d,j} A_{d,j+1}`, matching `v2` eq. `(21)`. In `latticeEquivMapDilate`, `m(d + i.val) - x i` equals the paper's 1-indexed `m(d + i - 1) - x_i`.
2. **`fullPermutahedron` translation invariance:** `fullPermutahedron d` uses vertices `{0, …, d - 1}` (shifted by `-(1,…,1)` from `{1, …, d}`). Translation by a constant vector commutes with coordinate permutations and preserves `ℤ^d`, so `fixedFullPermLatticePts` counts are identical (`v2` §5).
3. **`ℕ` truncated subtraction & `0^0 = 1`:** Every `ℕ` subtraction in `Statement.lean` is guard-safe on its domain: `d / h - 1` has `h ∈ Nat.divisors d ⇒ d / h ≥ 1`; `d - 1 - q` and `j - q` hold under `q ≤ j < d`; `m - k + d - 1` satisfies `k < min d (m + 1) ⇒ k ≤ m` and `d ≥ 1`. In `asvmCycleSum` at `m = 0`, Lean's `0^0 = 1` retains only the finest partition `π.card = cycs.card`, yielding `1 = |{0}|`.
4. **Finite-sum empty ranges & `d = 1, 2, 3`:** `Finset.Icc r (d - 2)` is empty for `d ≤ 3` when `r ≥ 2`, matching vacuous sums. `HasAllRealNegativeZeros` explicitly requires `P ≠ 0` so the zero polynomial cannot satisfy it vacuously; `IsCompatibleFamily` follows `v2` §6 in counting the zero polynomial as real-rooted.
5. **Conditional-in-kernel vs. unconditional-in-math separation:** Inside Lean, all analytic claims about `HPoly d` (`MainTheorem1..3`, `NonVacuity`) are 100% free of external hypotheses (standard axioms only). Only the all-`d` geometric Ehrhart link `|m P_d ∩ ℤ^d| = [t^m](H_d(t)/(1-t)^d)` takes `ASVMTheorem11Hypothesis` explicitly; combined with the published Theorem 1.1 of Ardila–Supina–Vindas-Meléndez (*Proc. AMS* 148, 2020), the resolution of Conjecture 26 is mathematically unconditional. Direct unconditional lattice counts (independent of `ASVMTheorem11Hypothesis`) are proved for `{1,2,3,4} × {0,1,2} ∪ {(3,3)}`.

---

## 5. Scoped `set_option` Budgets & Preserved Open Boundaries

- **All scoped heartbeat / recursion-depth `set_option` budgets across the `22` modules (exactly `4` files; zero in `Master.lean` or `Statement.lean`):**
  1. `PermutahedraFiniteCertRun.lean:16-17`: `maxRecDepth 200000`, `maxHeartbeats 0` (sole pure-GMP `rfl` leaf `cert_swar_d229`; ~`211s` serial build).
  2. `PermutahedraSingleRepairDisproof.lean:322`: `maxHeartbeats 4000000 in` (pure-`Nat` `SHIFT = 64` `rfl` cert on `1..1819`), plus `:569, :1037` `linter.constructorNameAsVariable false`.
  3. `PermutahedraSingleRepairTails.lean:608` (`maxHeartbeats 600000 in`) and `:1095` (`maxHeartbeats 400000 in`).
  4. `PermutahedraZoneOne.lean:1265`: `maxRecDepth 8000`.
- **Constant-folding display threshold (`3` finite-cert soundness files, non-resource option):** `PermutahedraFiniteCertSound.lean:15`, `PermutahedraFiniteCertMain.lean:14`, and `PermutahedraFiniteCertCDQ.lean:17` set `set_option exponentiation.threshold 512` (as recommended by Lean 4.36.0 for exponents `340..416` exceeding the default `256` literal-folding threshold).
- **Out-of-scope results in `arXiv:2609.06096v2` (not formalized, not claimed):**
  - **Proposition 9** (`P_d ≅_ℤ Newt(disc_d)` / Gelfand–Kapranov–Zelevinsky 1990).
  - **Proposition 11 & Theorem 2** (strong tournament score sequences / Rehberg's conjecture).
- **Preserved open boundaries:**
  1. Formalizing Ardila–Supina–Vindas-Meléndez (2020, Theorem 1.1) from first principles inside Mathlib to remove `ASVMTheorem11Hypothesis`.
  2. Formalizing Propositions 9 and 11 / Theorem 2 independently.
  3. Determining exact first sign-change dimensions $`d_{2k+1}`$ for odd $`j = 2k + 1 \ge 5`$ (beyond $`d_1 = 7`$ and $`d_3 = 1{,}215`$; floating-point checks suggest $`a_{d,5} > 0`$ for $`d \le 60{,}000`$).
  4. Davis–Sagan (2018) Question 3.13 for pattern sets $`\Pi \neq \{132, 213\}`$.
