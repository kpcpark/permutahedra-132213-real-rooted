import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.NumberTheory.Divisors

/-!
# Real-Rootedness of Ehrhart `h*`-Polynomials of `(132, 213)`-Avoiding Permutahedra
## Module 0: Proof-Free Formal Specification (`Permutahedra132213Statement.lean`)

This single proof-free specification module isolates every mathematical definition, external
hypothesis, and headline proposition resolving Conjecture 26 of:

- Pedro M. M. de Castro,
  *"On the real-rootedness of Ehrhart `h*`-polynomials of `(132, 213)`-avoiding permutahedra"*,
  `arXiv:2609.06096v2` (`[math.CO, math.MG]`, revised 29 Oct 2026;
  DOI `10.48550/arXiv.2609.06096`).

All theorem, lemma, proposition, corollary, conjecture, table, and equation numbers follow the
**single flat counter (`1..26`) of the rendered `v2` PDF** (not `v1` section-scoped numbers).
This file uses **Mathlib-only imports** and contains **zero** local imports and **zero** proofs
(`theorem` / `lemma` / `example` / `by` count = `0`).

### Headline Results Specified Here (Proved Verbatim in `Master.lean`)

1. **`MainTheorem1Statement` (Unconditional Resolution of Conjecture 26 + Simplicity + Unimodality):**
   - For every `d ≥ 3`, all real and complex zeros of `H_d(t)` are real and strictly negative,
     closing the entire open gap `1001 ≤ d < 2^{62}` and re-verifying `3 ≤ d ≤ 1000` without
     external CSV data.
   - `H_3(t) = (t + 1)^2` is the unique `d ≥ 3` with a repeated zero; for every `d ≥ 4`, `H_d(t)`
     has degree `d - 1` and `d - 1` **simple** strictly negative real zeros that **strictly
     interlace** `A_{d,d}(t) = t A_{d,1}(t)` (rightmost zero at `0` belonging to `A_{d,d}`).
   - Both `S_{d,r}(1/4) > 0` (rational parameter `c = 1/4 < c_*`) and `S_{d,r}(c_*) > 0`
     (`c_* = 2 - √3`) hold for all `d ≥ 4` and `1 ≤ r ≤ d - 2`.
   - For every `d ≥ 4`, `H_d(t)` is strictly ultra-log-concave of order `d - 1` and strictly
     log-concave; for every `d ≥ 1`, `H_d(t)` is unimodal (settling Question 3.13 of Davis and
     Sagan, *Eur. J. Combin.* 74, 2018, for `Π = {132, 213}`).

2. **`MainTheorem2Statement` (Disproof of the Section 10 Single-Repair Route):**
   - Exact `j = 1` sign classification: `a_{d,1} = 0` for `d ∈ {2, 3, 5}`, `a_{d,1} > 0` for
     `d ∈ {4, 6}`, and `a_{d,1} < 0` for all `d ≥ 7`.
   - Exact `j = 3` sign transition: `a_{d,3} > 0` for all `4 ≤ d ≤ 1214`, **`a_{1215,3} < 0`**,
     and `a_{d,3} < 0` for all `d ≥ 1215`, directly refuting the Section 10 proposal
     (`a_{d,j} ≥ 0` for `2 ≤ j ≤ d - 1`).
   - General asymptotic `a_{d,j} = ((-1)^j / j!) d^j + O_j(d^{j-1} (log d)^{max(j, 3)})` for
     every `j ≥ 1`, implying every odd coordinate `a_{d, 2k+1}` is strictly negative for all
     sufficiently large `d`, and no finite subset `{E_{d,c}^{(r)} : 2 ≤ r ≤ R}` of adjacent
     differences suffices to cover `H_d(t)` for all `d`.

3. **`MainTheorem3Statement` (Elementary Threshold Collapse `2^{62} → 230` & `2^{12} → 60`):**
   - Pointwise convolution-dominance lemma for `𝔓_n(z)` (`eq. (27)`):
     `[z^m](𝔓_n 𝔓_s) ≤ (c_n c_s / c_{n+s}) [z^m] 𝔓_{n+s}` for all `n, s ≥ 1, m ≥ 0`.
   - Cauchy-free lower-tail positivity (`S_{d,r}(1/4) > 0` and `S_{d,r}(c_*) > 0`) for all
     `d ≥ 60` and `1 ≤ r ≤ ⌊d/4⌋` (upgrading Proposition 20 from `d ≥ 2^{12} = 4096`).
   - Upper reversed-coordinate positivity `a_{d,j} > 0` for all `d ≥ 230` and `⌊d/4⌋ < j ≤ d - 2`
     (upgrading Proposition 24 from `d ≥ 2^{62}`), plus `a_{d, d-1} > 0` for all `d ≥ 3`.
   - Self-contained exact finite certificate on `4 ≤ d ≤ 229`: `a_{d,j} > 0` (`j ≠ 1`) and
     `4 a_{d,1} + a_{d,2} > 0`.

4. **`MainTheorem4Statement` (Repair Cone, Sharpness, Geometry Bridge & External Hypothesis):**
   - Compatibility of `Γ_{d,c}` for `d ≥ 4, 0 ≤ c ≤ c_*` and uniform sharpness of `c_* = 2 - √3`
     at `d = 4` (Lemma 15, `eq. (23)`), and cone decomposition (Corollary 16, `eq. (25)`).
   - `|Av_d(132, 213)| = 2^{d-1}` (Lemma 5), full lattice equivalence `Ψ_d : P_d ≅_ℤ 2 R_d` and
     dilate lattice-point bijection `|m P_d ∩ ℤ^d| = |2m R_d ∩ ℤ^d|` (Theorem 8), and connected
     cycle-index identity `eq. (13) = eq. (15)` (Lemma 12).
   - **Explicit External Hypothesis Scope:** Only Theorem 1.1 of Ardila, Supina, and
     Vindas-Meléndez (*Proc. AMS* 148, 2020, even-dilation branch at `2m` on the full
     permutahedron `Π_d^{full}`) is passed as an explicit hypothesis `ASVMTheorem11Hypothesis`
     in the geometric Ehrhart wrapper deriving `L_{P_d}(m) = ∑ 2^q C_{d,q} m^q` (`eq. (16)`) and
     identifying `HPoly d` as the unique Ehrhart `h*`-polynomial of `P_d` (via the refined
     Worpitzky identity, Lemma 13, `eq. (20)`). The discriminant
     Newton-polytope equivalence (Proposition 9 / Gelfand–Kapranov–Zelevinsky) is not claimed
     without a separate hypothesis. Direct unconditional lattice-point counts (independent of
     `ASVMTheorem11Hypothesis`) are also verified for small `(d, m)`.

### Implicit Conventions & Prior-Art Credits

- Permutations act on `Fin d` (0-indexed); permutation values in `P_d` and first-entry indexing
  `1 ≤ i ≤ d` of `A_{d,i}(t)` shift via `+ 1` to match `{1, …, d}` in `arXiv:2609.06096v2`.
- `a_{d,j}` is 0-indexed (`0 ≤ j ≤ d - 1`); `H_d(t) = ∑_{j=0}^{d-1} a_{d,j} A_{d,j+1}(t)`.
- Weighted tail `S_{d,r}(c)` stops at `d - 2` (`1 ≤ r ≤ d - 2`), matching `eq. (24)`.
- Key classical references credited in prose: Davis & Sagan (2018), Tamayo Jiménez (2017),
  Black–Rehberg–Sanyal (2025), Rehberg (2025), Ardila–Supina–Vindas-Meléndez (2020),
  Brenti–Welker (2008), Nevo–Petersen–Tenner (2011), Beck–Jochemko–McCullough (2019),
  Chudnovsky–Seymour (2007), Savage–Visontai (2015), Darroch (1964), Hoeffding (1956),
  Pitman (1997), and Robbins (1955).
-/

namespace Permutahedra132213

open Finset Polynomial

/-! ### 1. Permutations, Descents, `(132, 213)`-Avoidance & Polytopes (`v2` §1–3) -/

/-- Descent count `des(π) = |{ k ∈ {0, …, d-2} : π(k) > π(k+1) }|` of `π ∈ S_d` (`v2` §1). -/
def des : ∀ {d : ℕ}, Equiv.Perm (Fin d) → ℕ
  | 0, _ => 0
  | _ + 1, π =>
    (Finset.univ.filter fun k : Fin _ => (π k.succ).val < (π k.castSucc).val).card

/-- `π ∈ S_d` contains pattern `σ ∈ S_m` iff a strictly increasing `f : Fin m → Fin d`
    preserves strict relative value order (`v2` §1). -/
def ContainsPat {m d : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin d)) : Prop :=
  ∃ f : Fin m → Fin d, StrictMono f ∧ ∀ i j : Fin m, (σ i < σ j ↔ π (f i) < π (f j))

/-- `π ∈ S_d` avoids pattern `σ ∈ S_m`. -/
def AvoidsPat {m d : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin d)) : Prop :=
  ¬ ContainsPat σ π

/-- Length-3 pattern `132` (`[0, 2, 1]` on `Fin 3`). -/
def pat132 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Length-3 pattern `213` (`[1, 0, 2]` on `Fin 3`). -/
def pat213 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The avoidance class `Av_d(132, 213) ⊆ S_d` (`v2` §1, Lemma 5). -/
noncomputable def av132213 (d : ℕ) : Finset (Equiv.Perm (Fin d)) :=
  open Classical in
  Finset.univ.filter fun π => AvoidsPat pat132 π ∧ AvoidsPat pat213 π

/-- One-based coordinate embedding `π ↦ (π_1, …, π_d) ∈ {1, …, d}^d ⊂ ℝ^d` (`v2` §1). -/
def permVec {d : ℕ} (π : Equiv.Perm (Fin d)) : Fin d → ℝ :=
  fun i => ((π i).val + 1 : ℝ)

/-- The `(132, 213)`-avoiding permutahedron `P_d = conv{ (π_1, …, π_d) : π ∈ Av_d(132, 213) }`
    (`v2` §1; Davis & Sagan 2018). -/
noncomputable def permutahedron132213 (d : ℕ) : Set (Fin d → ℝ) :=
  convexHull ℝ (permVec '' (av132213 d : Set (Equiv.Perm (Fin d))))

/-- Integral dilate `m P_d = { m x : x ∈ P_d } ⊂ ℝ^d` for `m ∈ ℕ`. -/
noncomputable def dilatedPermutahedron (d m : ℕ) : Set (Fin d → ℝ) :=
  ((m : ℝ) • ·) '' permutahedron132213 d

/-- Finite set of lattice points `m P_d ∩ ℤ^d` inside the bounding box `[m, m d]^d`. -/
noncomputable def permLatticePts (d m : ℕ) : Finset (Fin d → ℤ) :=
  open Classical in
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (m : ℤ) ((m * d : ℕ) : ℤ)).filter
    fun a => (fun i => (a i : ℝ)) ∈ dilatedPermutahedron d m

/-- Twice the translated chain-poset permutahedron dilate `2m R_d` defined by `v2` eqs. `(5)–(7)`:
    `a_1 ≤ … ≤ a_d`, `∑ a_i = m d (d - 1)`, and `∑_{i=1}^k a_i ≥ m k (k - 1)` for `1 ≤ k < d`. -/
def chainPolytopeDilate (d m : ℕ) : Set (Fin d → ℝ) :=
  {a | Monotone a ∧
       (∑ i : Fin d, a i) = ((m * d * (d - 1) : ℕ) : ℝ) ∧
       ∀ k : ℕ, 1 ≤ k → k < d →
         ((m * k * (k - 1) : ℕ) : ℝ) ≤
           ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), a i}

/-- Finite set of lattice points `2m R_d ∩ ℤ^d` inside `[0, 2m(d - 1)]^d`. -/
noncomputable def chainLatticePts (d m : ℕ) : Finset (Fin d → ℤ) :=
  open Classical in
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (0 : ℤ) ((2 * m * (d - 1) : ℕ) : ℤ)).filter
    fun a => (fun i => (a i : ℝ)) ∈ chainPolytopeDilate d m

/-- Explicit affine lattice equivalence `Ψ_d(x)_i = d + i - 1 - x_i` (0-indexed: `d + i.val - x_i`)
    mapping `P_d` onto `2 R_d` (`v2` Theorem 8). -/
def latticeEquivMap (d : ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ((d + i.val : ℕ) : ℝ) - x i

/-- Dilated affine lattice equivalence `Ψ_{d,m}(x)_i = m (d + i.val) - x_i` mapping `m P_d`
    onto `2m R_d` (`v2` Theorem 8). -/
def latticeEquivMapDilate (d m : ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => (m : ℝ) * ((d + i.val : ℕ) : ℝ) - x i

/-- The full permutahedron `Π_d^{full} = conv{ (σ(0), …, σ(d-1)) : σ ∈ S_d } ⊂ ℝ^d` (`v2` §5). -/
def fullPermutahedron (d : ℕ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin d) => fun i : Fin d => ((σ i).val : ℝ))

/-- Even integral dilate `2m Π_d^{full} ⊂ ℝ^d`. -/
def dilatedFullPermutahedron (d m : ℕ) : Set (Fin d → ℝ) :=
  ((2 * m : ℝ) • ·) '' fullPermutahedron d

/-- Finite set of lattice points `2m Π_d^{full} ∩ ℤ^d` inside `[0, 2m(d - 1)]^d`. -/
noncomputable def fullPermutahedronLatticePts (d m : ℕ) : Finset (Fin d → ℤ) :=
  open Classical in
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (0 : ℤ) ((2 * m * (d - 1) : ℕ) : ℤ)).filter
    fun a => (fun i => (a i : ℝ)) ∈ dilatedFullPermutahedron d m

/-- Coordinate-permutation fixed points `(2m Π_d^{full})^σ ∩ ℤ^d` (`v2` §5). -/
noncomputable def fixedFullPermLatticePts (d m : ℕ) (σ : Equiv.Perm (Fin d)) :
    Finset (Fin d → ℤ) :=
  (fullPermutahedronLatticePts d m).filter fun a => ∀ i : Fin d, a (σ i) = a i

/-! ### 2. Cycle Partitions, External ASVM Hypothesis & Connected Series (`v2` §5, eqs. `(12)–(16)`) -/

/-- The full orbit (cycle support, including 1-cycles) of `i : Fin d` under `σ ∈ S_d`. -/
noncomputable def permCycleOf {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) : Finset (Fin d) :=
  open Classical in
  Finset.univ.filter fun j => σ.SameCycle i j

/-- Set of all cycles (including fixed points as 1-cycles) of `σ ∈ S_d`. -/
noncomputable def permCycles {d : ℕ} (σ : Equiv.Perm (Fin d)) : Finset (Finset (Fin d)) :=
  open Classical in
  Finset.univ.image (permCycleOf σ)

/-- All set partitions of a finite set `S` into pairwise disjoint nonempty blocks whose union
    is `S`. -/
noncomputable def setPartitions {α : Type*} (S : Finset α) : Finset (Finset (Finset α)) :=
  open Classical in
  S.powerset.powerset.filter fun π =>
    (∀ B ∈ π, B.Nonempty) ∧
    (∀ B₁ ∈ π, ∀ B₂ ∈ π, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    π.biUnion id = S

/-- Single-block weight `gcd(|c| : c ∈ B) · (∑_{c ∈ B} |c|)^{|B| - 2}` in `v2` eq. `(12)`
    (equals `1` automatically for singleton blocks since `|c| · |c|^{-1} = 1`). -/
def asvmBlockWeight {d : ℕ} (B : Finset (Finset (Fin d))) : ℚ :=
  ((B.gcd Finset.card : ℕ) : ℚ) * ((∑ c ∈ B, c.card : ℕ) : ℚ) ^ ((B.card : ℤ) - 2)

/-- Right-hand side of Ardila–Supina–Vindas-Meléndez (2020, Theorem 1.1, even-dilation branch
    at `2m`) for a permutation `σ ∈ S_d` (`v2` §5, eq. `(12)`). -/
noncomputable def asvmCycleSum (d m : ℕ) (σ : Equiv.Perm (Fin d)) : ℚ :=
  let cycs := permCycles σ
  ∑ π ∈ setPartitions cycs,
    (∏ B ∈ π, asvmBlockWeight B) * ((2 * m : ℕ) : ℚ) ^ (cycs.card - π.card)

/-- **Explicit External Theorem Hypothesis (Ardila, Supina, and Vindas-Meléndez 2020,
    *Proc. AMS* 148, Theorem 1.1, even-dilation branch at `2m`):**
    for every `d ≥ 1`, `m ≥ 0`, and `σ ∈ S_d`, the number of `σ`-fixed integer points in
    `2m Π_d^{full}` equals the cycle-partition sum `asvmCycleSum d m σ` (`v2` §5).
    Because `Π_d^{full}` is a translate of the `{1, …, d}`-permutahedron by `-1`, translation
    commutes with coordinate permutations and preserves `ℤ^d`. -/
def ASVMTheorem11Hypothesis : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (m : ℕ) (σ : Equiv.Perm (Fin d)),
    ((fixedFullPermLatticePts d m σ).card : ℚ) = asvmCycleSum d m σ

/-- Unnormalized connected cycle sum `d! [u^d] K(u, y)` from `v2` eq. `(13)`:
    `∑_{σ ∈ S_d} gcd(cycles σ) · d^{r(σ) - 2} · y^{r(σ) - 1}`. -/
noncomputable def connectedPermSum (d : ℕ) : Polynomial ℚ :=
  ∑ σ : Equiv.Perm (Fin d),
    let cycs := permCycles σ
    Polynomial.C (((cycs.gcd Finset.card : ℕ) : ℚ) * (d : ℚ) ^ ((cycs.card : ℤ) - 2)) *
      Polynomial.X ^ (cycs.card - 1)

/-- Polynomial binomial coefficient `binom(p, k) = (1 / k!) ∏_{j=0}^{k-1} (p - j) ∈ ℚ[y]`. -/
noncomputable def binomPoly (p : Polynomial ℚ) (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial k : ℚ)⁻¹) *
    ∏ j ∈ Finset.range k, (p - Polynomial.C (j : ℚ))

/-- Closed-form connected polynomial `[u^d] K(u, y) ∈ ℚ[y]` (`v2` Lemma 12, eq. `(15)`):
    `0` for `d = 0`, and `(1 / d^2) ∑_{h ∣ d} φ(h) binom((1 + y) d/h - 1, d/h - 1)` for `d ≥ 1`. -/
noncomputable def KPoly (d : ℕ) : Polynomial ℚ :=
  if d = 0 then 0
  else
    Polynomial.C (((d * d : ℕ) : ℚ)⁻¹) *
      ∑ h ∈ Nat.divisors d,
        Polynomial.C (Nat.totient h : ℚ) *
          binomPoly ((1 + Polynomial.X) * Polynomial.C ((d / h : ℕ) : ℚ) - 1) (d / h - 1)

/-- Truncated series `∑_{n=1}^d K_n(y) u^n ∈ (ℚ[y])[u]`. -/
noncomputable def KTrunc (d : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ n ∈ Finset.Icc 1 d, Polynomial.C (KPoly n) * Polynomial.X ^ n

/-- Coefficient polynomial `ℱ_d(y) = [u^d] exp K(u, y) ∈ ℚ[y]` (`v2` eq. `(14)`, `ℱ_0 = 1`),
    defined directly as the degree-`d` coefficient of `∑_{k=0}^d (1/k!) (KTrunc d)^k`. -/
noncomputable def FPoly (d : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C ((Nat.factorial k : ℚ)⁻¹) * ((KTrunc d) ^ k).coeff d

/-- Ordinary coefficient `C_{d,q} = [u^d y^q] exp K(u, y) ∈ ℚ` (`v2` eq. `(14)`). -/
noncomputable def C_coeff (d q : ℕ) : ℚ :=
  (FPoly d).coeff q

/-- Refined Eulerian coordinate `a_{d,j} ∈ ℚ` (`0 ≤ j ≤ d - 1`, `v2` eq. `(18)`):
    `a_{d,j} = ∑_{q=0}^j (-1)^{j-q} binom(d - 1 - q, j - q) 2^q C_{d,q}`. -/
noncomputable def a_coeff (d j : ℕ) : ℚ :=
  ∑ q ∈ Finset.range (j + 1),
    (-1 : ℚ) ^ (j - q) * (Nat.choose (d - 1 - q) (j - q) : ℚ) * (2 : ℚ) ^ q * C_coeff d q

/-- Scaled refined Eulerian coordinate `α_{d,j} = d! · a_{d,j}` (`v2` §7, eq. `(26)`). -/
noncomputable def alpha_coeff (d j : ℕ) : ℚ :=
  (Nat.factorial d : ℚ) * a_coeff d j

/-! ### 3. Refined Eulerian Basis, `H_d(t)`, Repair Cone & Tails (`v2` §5–6, eqs. `(8)`, `(21)–(25)`) -/

/-- Refined Eulerian polynomial `A_{d,i}(t) = ∑_{π ∈ S_d, π_1 = i} t^{des(π)}` for 1-based
    first entry `1 ≤ i ≤ d` (`v2` eq. `(8)`; Nevo–Petersen–Tenner 2011). -/
noncomputable def refinedEulerian (d i : ℕ) : Polynomial ℝ :=
  ∑ π ∈ (Finset.univ.filter fun π : Equiv.Perm (Fin d) =>
      if h : 0 < d then (π ⟨0, h⟩).val + 1 = i else False),
    Polynomial.X ^ des π

/-- Ehrhart `h*`-polynomial `H_d(t) = ∑_{j=0}^{d-1} a_{d,j} A_{d,j+1}(t)` (`v2` eq. `(21)`).
    Identified unconditionally with the Ehrhart series of `P_d` on small `d` and for all `d ≥ 1`
    under `ASVMTheorem11Hypothesis` in `MainTheorem4Statement`. -/
noncomputable def HPoly (d : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range d, Polynomial.C (a_coeff d j : ℝ) * refinedEulerian d (j + 1)

/-- Uniformly optimal compatibility constant `c_* = 2 - √3` (`v2` Lemma 15). -/
noncomputable def cStar : ℝ :=
  2 - Real.sqrt 3

/-- Adjacent basis difference `E_{d,c}^{(r)}(t) = A_{d,r+1}(t) - c A_{d,r}(t)` (`v2` §6). -/
noncomputable def adjDiff (d r : ℕ) (c : ℝ) : Polynomial ℝ :=
  refinedEulerian d (r + 1) - Polynomial.C c * refinedEulerian d r

/-- Weighted coordinate tail `S_{d,r}(c) = ∑_{j=r}^{d-2} c^{j-r} a_{d,j}` (`1 ≤ r ≤ d - 2`,
    `v2` eq. `(24)`). -/
noncomputable def weightedTail (d r : ℕ) (c : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc r (d - 2), c ^ (j - r) * (a_coeff d j : ℝ)

/-- Truncated repair family `{A_{d,1}, …, A_{d,d}} ∪ {E_{d,c}^{(r)} : 2 ≤ r ≤ min(R, d - 2)}`. -/
def finiteRepairFamily (d R : ℕ) (c : ℝ) : Set (Polynomial ℝ) :=
  {f | (∃ i, 1 ≤ i ∧ i ≤ d ∧ f = refinedEulerian d i) ∨
       (∃ r, 2 ≤ r ∧ r ≤ min R (d - 2) ∧ f = adjDiff d r c)}

/-- Full repair family `Γ_{d,c}` (`v2` Lemma 15, eq. `(23)`). -/
def repairFamily (d : ℕ) (c : ℝ) : Set (Polynomial ℝ) :=
  finiteRepairFamily d (d - 2) c

/-- Membership in the finite nonnegative real cone generated by `Γ ⊆ ℝ[t]`. -/
def InNonnegCone (Γ : Set (Polynomial ℝ)) (P : Polynomial ℝ) : Prop :=
  ∃ (s : Finset (Polynomial ℝ)) (w : Polynomial ℝ → ℝ),
    (↑s : Set (Polynomial ℝ)) ⊆ Γ ∧ (∀ f ∈ s, 0 ≤ w f) ∧
    P = ∑ f ∈ s, Polynomial.C (w f) * f

/-- Compatibility of `Γ ⊆ ℝ[t]`: every finite nonnegative linear combination is real-rooted,
    counting the zero polynomial as real-rooted (`v2` §6). -/
def IsCompatibleFamily (Γ : Set (Polynomial ℝ)) : Prop :=
  ∀ (P : Polynomial ℝ), InNonnegCone Γ P → P = 0 ∨ P.Splits

/-- Primitive reversed polynomial kernel `𝔓_n(z) = (n^2 (n-1)!)^{-1} ∏_{q=1}^{n-1} (2n - q + qz)`
    (`v2` eq. `(27)`). -/
noncomputable def PKernel (n : ℕ) : Polynomial ℚ :=
  if n = 0 then 0
  else
    Polynomial.C (((n * n * Nat.factorial (n - 1) : ℕ) : ℚ)⁻¹) *
      ∏ q ∈ Finset.Ico 1 n,
        (Polynomial.C ((2 * n - q : ℕ) : ℚ) + Polynomial.C (q : ℚ) * Polynomial.X)

/-- Constant term `c_n = 𝔓_n(0) = binom(2n, n) / (2 n^2)` (`v2` §8). -/
def cCentral (n : ℕ) : ℚ :=
  (Nat.choose (2 * n) n : ℚ) / ((2 * n * n : ℕ) : ℚ)

/-! ### 4. Root, Interlacing, Log-Concavity & Unimodality Predicates -/

/-- All zeros of `P ∈ ℝ[t]` are real and strictly negative (`P ≠ 0`, splits over `ℝ`,
    every real root `< 0`). -/
def HasAllRealNegativeZeros (P : Polynomial ℝ) : Prop :=
  P ≠ 0 ∧ P.Splits ∧ ∀ r : ℝ, P.eval r = 0 → r < 0

/-- Stronger simple strictly negative real-rootedness: positive leading coefficient and
    `P.natDegree` strictly increasing negative real zeros. -/
def HasSimpleNegativeRoots (P : Polynomial ℝ) : Prop :=
  0 < P.leadingCoeff ∧
  ∃ r : Fin P.natDegree → ℝ,
    StrictMono r ∧ ∀ i : Fin P.natDegree, r i < 0 ∧ P.eval (r i) = 0

/-- Strict equal-degree interlacing `f ≺_strict g` (rightmost zero belongs to `g`, matching the
    orientation of `v2` §6): `rf 0 < rg 0 < rf 1 < rg 1 < … < rf (N-1) < rg (N-1)`. -/
def StrictInterlacesEqualDeg (f g : Polynomial ℝ) : Prop :=
  0 < f.leadingCoeff ∧ 0 < g.leadingCoeff ∧
  ∃ (rf : Fin f.natDegree → ℝ) (rg : Fin g.natDegree → ℝ),
    StrictMono rf ∧ StrictMono rg ∧
    (∀ i : Fin f.natDegree, f.eval (rf i) = 0) ∧
    (∀ j : Fin g.natDegree, g.eval (rg j) = 0) ∧
    ∃ h : g.natDegree = f.natDegree,
      (∀ i : Fin f.natDegree, rf i < rg (i.cast h.symm)) ∧
      (∀ (i j : Fin f.natDegree), i.val + 1 = j.val → rg (i.cast h.symm) < rf j)

/-- Strict ultra-log-concavity of order `N`: positive coefficients on `0..N` and strict
    Newton inequalities `(h_k / binom(N, k))^2 > (h_{k-1} / binom(N, k-1))(h_{k+1} / binom(N, k+1))`
    for `1 ≤ k ≤ N - 1`. -/
def IsStrictlyULC (P : Polynomial ℝ) (N : ℕ) : Prop :=
  (∀ k ≤ N, 0 < P.coeff k) ∧
  ∀ k, 1 ≤ k → k + 1 ≤ N →
    (P.coeff (k - 1) / (Nat.choose N (k - 1) : ℝ)) *
      (P.coeff (k + 1) / (Nat.choose N (k + 1) : ℝ)) <
    (P.coeff k / (Nat.choose N k : ℝ)) ^ 2

/-- Strict log-concavity on `0..N`: positive coefficients and `h_k^2 > h_{k-1} h_{k+1}`
    for `1 ≤ k ≤ N - 1`. -/
def IsStrictlyLogConcave (P : Polynomial ℝ) (N : ℕ) : Prop :=
  (∀ k ≤ N, 0 < P.coeff k) ∧
  ∀ k, 1 ≤ k → k + 1 ≤ N →
    P.coeff (k - 1) * P.coeff (k + 1) < (P.coeff k) ^ 2

/-- Unimodality of coefficients `P.coeff 0, …, P.coeff N`. -/
def IsUnimodal (P : Polynomial ℝ) (N : ℕ) : Prop :=
  ∃ peak ≤ N,
    (∀ i j, i ≤ j → j ≤ peak → P.coeff i ≤ P.coeff j) ∧
    (∀ i j, peak ≤ i → i ≤ j → j ≤ N → P.coeff j ≤ P.coeff i)

/-- Exact generating-series coefficient relation `[t^m](Q(t) / (1 - t)^d) = c_m`. -/
def EhrhartNumeratorMatches (d : ℕ) (Q : Polynomial ℝ) (counts : ℕ → ℕ) : Prop :=
  Q.natDegree < d ∧
  ∀ m : ℕ, (counts m : ℝ) =
    ∑ k ∈ Finset.range (min d (m + 1)),
      Q.coeff k * (Nat.choose (m - k + d - 1) (d - 1) : ℝ)

/-! ### 5. Headline Proposition Specifications (Definitions Only — Proved in `Master.lean`) -/

/-- **Main Theorem 1 (Full Resolution of `v2` Conjecture 26 + Simplicity + Interlacing +
    Davis–Sagan 2018 Q3.13):**
    - All real and complex zeros of `H_d(t)` are real and strictly negative for every `d ≥ 3`.
    - `H_3(t) = (t + 1)^2`; for every `d ≥ 4`, `H_d(t)` has exact degree `d - 1`, simple
      strictly negative roots, and strictly interlaces `A_{d,d}(t)`.
    - Strict tail positivity `S_{d,r}(1/4) > 0` and `S_{d,r}(c_*) > 0` for all `d ≥ 4`,
      `1 ≤ r ≤ d - 2`.
    - Strict ULC and strict log-concavity for all `d ≥ 4`; unimodality for all `d ≥ 1`. -/
def MainTheorem1Statement : Prop :=
  (∀ d : ℕ, 3 ≤ d → HasAllRealNegativeZeros (HPoly d)) ∧
  (∀ d : ℕ, 3 ≤ d → ∀ w : ℂ, Polynomial.aeval w (HPoly d) = 0 → w.im = 0 ∧ w.re < 0) ∧
  HPoly 3 = (Polynomial.X + 1) ^ 2 ∧
  (∀ d : ℕ, 4 ≤ d → (HPoly d).natDegree = d - 1 ∧ HasSimpleNegativeRoots (HPoly d)) ∧
  (∀ d : ℕ, 4 ≤ d → StrictInterlacesEqualDeg (HPoly d) (refinedEulerian d d)) ∧
  (∀ d : ℕ, 4 ≤ d → ∀ r : ℕ, 1 ≤ r → r ≤ d - 2 →
    0 < weightedTail d r (1 / 4) ∧ 0 < weightedTail d r cStar) ∧
  (∀ d : ℕ, 4 ≤ d → IsStrictlyULC (HPoly d) (d - 1) ∧ IsStrictlyLogConcave (HPoly d) (d - 1)) ∧
  (∀ d : ℕ, 1 ≤ d → IsUnimodal (HPoly d) (d - 1))

/-- **Main Theorem 2 (Disproof of `v2` §10 Single-Repair Route & Infinite Odd-Index Negativity):**
    - Complete `j = 1` classification (`0` at `d = 2, 3, 5`; `> 0` at `d = 4, 6`; `< 0` for `d ≥ 7`).
    - Exact `j = 3` threshold: `a_{d,3} > 0` for `4 ≤ d ≤ 1214`, `a_{1215,3} < 0`, and
      `a_{d,3} < 0` for all `d ≥ 1215` (refuting `v2` §10 single-repair route).
    - Concrete cone exclusion at `d = 1215`: for every `c ≥ 0`, `H_{1215}(t)` does not lie in
      the cone generated by `{A_{1215, i}} ∪ {E_{1215, c}^{(2)}}` (nor with `r = 3`).
    - General asymptotic for every `j ≥ 1`:
      `|a_{d,j} - ((-1)^j / j!) d^j| ≤ C d^{j-1} (log d)^{max(j, 3)}` for `d ≥ D`.
    - Every odd coordinate `a_{d, 2k+1}` is eventually negative, so no finite subset
      `{E_{d,c}^{(r)} : 2 ≤ r ≤ R}` suffices for all `d`. -/
def MainTheorem2Statement : Prop :=
  (a_coeff 2 1 = 0 ∧ a_coeff 3 1 = 0 ∧ a_coeff 5 1 = 0 ∧
   0 < a_coeff 4 1 ∧ 0 < a_coeff 6 1 ∧ ∀ d : ℕ, 7 ≤ d → a_coeff d 1 < 0) ∧
  (∀ d : ℕ, 4 ≤ d → d ≤ 1214 → 0 < a_coeff d 3) ∧
  a_coeff 1215 3 < 0 ∧
  (∀ d : ℕ, 1215 ≤ d → a_coeff d 3 < 0) ∧
  (∀ c : ℝ, 0 ≤ c → ¬ InNonnegCone (finiteRepairFamily 1215 3 c) (HPoly 1215)) ∧
  (∀ j : ℕ, 1 ≤ j → ∃ (C : ℝ) (D : ℕ), 0 < C ∧ 2 ≤ D ∧
    ∀ d : ℕ, D ≤ d →
      |(a_coeff d j : ℝ) - (-1 : ℝ) ^ j / (Nat.factorial j : ℝ) * (d : ℝ) ^ j| ≤
        C * (d : ℝ) ^ (j - 1) * (Real.log (d : ℝ)) ^ (max j 3)) ∧
  (∀ k : ℕ, ∃ D : ℕ, ∀ d : ℕ, D ≤ d → a_coeff d (2 * k + 1) < 0) ∧
  (∀ (R : ℕ) (c : ℝ), 0 ≤ c →
    ∃ d : ℕ, R + 3 ≤ d ∧ ¬ InNonnegCone (finiteRepairFamily d R c) (HPoly d))

/-- **Main Theorem 3 (Three Elementary Structural Thresholds Collapsing `2^{62} → 230`):**
    - Pointwise convolution-dominance lemma for `𝔓_n` (`eq. (27)`).
    - Cauchy-free lower-tail positivity for all `d ≥ 60`, `1 ≤ r ≤ ⌊d/4⌋` (`c = 1/4` and `c_*`).
    - Upper coordinate positivity `a_{d,j} > 0` for all `d ≥ 230`, `⌊d/4⌋ < j ≤ d - 2`, plus
      `a_{d, d-1} > 0` for all `d ≥ 3`.
    - Exact finite range `4 ≤ d ≤ 229`: `a_{d,j} > 0` (`j ≠ 1`) and `4 a_{d,1} + a_{d,2} > 0`. -/
def MainTheorem3Statement : Prop :=
  (∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ m : ℕ,
    (PKernel n * PKernel s).coeff m ≤
      (cCentral n * cCentral s / cCentral (n + s)) * (PKernel (n + s)).coeff m) ∧
  (∀ d : ℕ, 60 ≤ d → ∀ r : ℕ, 1 ≤ r → r ≤ d / 4 →
    0 < weightedTail d r (1 / 4) ∧ 0 < weightedTail d r cStar) ∧
  (∀ d : ℕ, 230 ≤ d → ∀ j : ℕ, d / 4 < j → j ≤ d - 2 → 0 < a_coeff d j) ∧
  (∀ d : ℕ, 3 ≤ d → 0 < a_coeff d (d - 1)) ∧
  (∀ d : ℕ, 4 ≤ d → d ≤ 229 →
    (∀ j : ℕ, j < d → j ≠ 1 → 0 < a_coeff d j) ∧
    0 < 4 * a_coeff d 1 + a_coeff d 2)

/-- **Main Theorem 4 (Repair Cone, Sharpness, Geometry Bridge & Conditional ASVM Wrapper):**
    - Lemma 15 compatibility (`0 ≤ c ≤ c_*`) and uniform sharpness (`c > c_*` fails at `d = 4`).
    - Corollary 16 exact cone decomposition (`eq. (25)`) for all `d ≥ 4` and `c : ℝ`.
    - Lemma 5 (`|Av_d(132, 213)| = 2^{d-1}`) and Theorem 8 lattice equivalence
      (`Ψ_{d,m} : m P_d ≅_ℤ 2m R_d`, exact lattice-point count equality, and full bounding-box
      completeness of `permLatticePts` and `chainLatticePts`).
    - Lemma 12 connected cycle-index closed form (`eq. (13) = eq. (15)`).
    - Conditional Ehrhart wrapper under `ASVMTheorem11Hypothesis`: `L_{P_d}(m) = ∑ 2^q C_{d,q} m^q`
      (`eq. (16)`), `HPoly d` matches `|m P_d ∩ ℤ^d|`, and is the **unique** polynomial of degree
      `< d` doing so.
    - Direct unconditional lattice-point counts (without `ASVMTheorem11Hypothesis`) on
      `(d, m) ∈ {1, 2, 3, 4} × {0, 1, 2} ∪ {(3, 3)}`. -/
def MainTheorem4Statement : Prop :=
  (∀ d : ℕ, 4 ≤ d → ∀ c : ℝ, 0 ≤ c → c ≤ cStar → IsCompatibleFamily (repairFamily d c)) ∧
  (∀ c : ℝ, cStar < c → ¬ IsCompatibleFamily (repairFamily 4 c)) ∧
  (∀ d : ℕ, 4 ≤ d → ∀ c : ℝ,
    HPoly d =
      Polynomial.C (a_coeff d 0 : ℝ) * refinedEulerian d 1 +
      Polynomial.C (weightedTail d 1 c) * refinedEulerian d 2 +
      (∑ r ∈ Finset.Icc 2 (d - 2), Polynomial.C (weightedTail d r c) * adjDiff d r c) +
      Polynomial.C (a_coeff d (d - 1) : ℝ) * refinedEulerian d d) ∧
  (∀ d : ℕ, 1 ≤ d → (av132213 d).card = 2 ^ (d - 1)) ∧
  (∀ d : ℕ, 1 ≤ d → ∀ m : ℕ,
    Set.BijOn (latticeEquivMapDilate d m) (dilatedPermutahedron d m) (chainPolytopeDilate d m) ∧
    (∀ a : Fin d → ℤ,
      a ∈ permLatticePts d m ↔ (fun i => (a i : ℝ)) ∈ dilatedPermutahedron d m) ∧
    (∀ a : Fin d → ℤ,
      a ∈ chainLatticePts d m ↔ (fun i => (a i : ℝ)) ∈ chainPolytopeDilate d m) ∧
    (permLatticePts d m).card = (chainLatticePts d m).card) ∧
  (∀ d : ℕ, 1 ≤ d →
    Polynomial.C ((Nat.factorial d : ℚ)⁻¹) * connectedPermSum d = KPoly d) ∧
  (ASVMTheorem11Hypothesis →
    ∀ d : ℕ, 1 ≤ d →
      (∀ m : ℕ, ((permLatticePts d m).card : ℚ) =
        ∑ q ∈ Finset.range d, (2 : ℚ) ^ q * C_coeff d q * (m : ℚ) ^ q) ∧
      EhrhartNumeratorMatches d (HPoly d) (fun m => (permLatticePts d m).card) ∧
      (∀ Q : Polynomial ℝ,
        EhrhartNumeratorMatches d Q (fun m => (permLatticePts d m).card) → Q = HPoly d)) ∧
  (∀ d ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ m ∈ ({0, 1, 2} : Finset ℕ),
    ((permLatticePts d m).card : ℚ) =
      ∑ q ∈ Finset.range d, (2 : ℚ) ^ q * C_coeff d q * (m : ℚ) ^ q) ∧
  (((permLatticePts 3 3).card : ℚ) =
    ∑ q ∈ Finset.range 3, (2 : ℚ) ^ q * C_coeff 3 q * (3 : ℚ) ^ q)

/-- **Non-Vacuity, Theorem 3 & Exact Table 1 Checks (`v2` Thm. 3, Table 1, §5, §7):**
    - `HasSimpleNegativeRoots` implies `HasAllRealNegativeZeros`.
    - `a_{d,0} = 1` and `H_d(0) = 1` for all `d ≥ 1`.
    - Initial scaled rows `d = 1, 2, 3`, Theorem 3 base cases `H_1 = H_2 = 1`, Table 1
      polynomials `H_3..H_6`, and `a_{7,1} = -1/15`
      (`α_{7,1} = -336`). -/
def NonVacuityStatement : Prop :=
  (∀ P : Polynomial ℝ, HasSimpleNegativeRoots P → HasAllRealNegativeZeros P) ∧
  (∀ d : ℕ, 1 ≤ d → a_coeff d 0 = 1 ∧ (HPoly d).eval 0 = 1) ∧
  (alpha_coeff 1 0 = 1 ∧ alpha_coeff 2 0 = 2 ∧ alpha_coeff 2 1 = 0 ∧
   alpha_coeff 3 0 = 6 ∧ alpha_coeff 3 1 = 0 ∧ alpha_coeff 3 2 = 6) ∧
  HPoly 1 = 1 ∧
  HPoly 2 = 1 ∧
  HPoly 3 = 1 + 2 * Polynomial.X + Polynomial.X ^ 2 ∧
  HPoly 4 = 1 + 12 * Polynomial.X + 18 * Polynomial.X ^ 2 + Polynomial.X ^ 3 ∧
  HPoly 5 = 1 + 54 * Polynomial.X + 236 * Polynomial.X ^ 2 +
            106 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 ∧
  HPoly 6 = 1 + 241 * Polynomial.X + 2529 * Polynomial.X ^ 2 +
            3438 * Polynomial.X ^ 3 + 696 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 5 ∧
  a_coeff 7 1 = -(1 / 15 : ℚ) ∧
  alpha_coeff 7 1 = -336

/-- Bundled master specification proved verbatim in `Master.lean`. -/
def PermutahedraMasterStatement : Prop :=
  MainTheorem1Statement ∧
  MainTheorem2Statement ∧
  MainTheorem3Statement ∧
  MainTheorem4Statement ∧
  NonVacuityStatement

end Permutahedra132213
