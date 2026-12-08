import Permutahedra132213.Permutahedra132213Statement
import Permutahedra132213.PermutahedraRepairCone
import Permutahedra132213.PermutahedraGeometryBridge
import Permutahedra132213.PermutahedraASVMBridge
import Permutahedra132213.PermutahedraSingleRepairDisproof
import Permutahedra132213.PermutahedraBookBase
import Permutahedra132213.PermutahedraLowerTailAndBook
import Permutahedra132213.PermutahedraZoneOne
import Permutahedra132213.PermutahedraFiniteCertCDQ
import Permutahedra132213.PermutahedraZoneTwo

/-!
# Real-Rootedness of Ehrhart `h*`-Polynomials of `Av_d(132, 213)`-Permutahedra (`Master.lean`)

Master verification barrel assembling the 22-module standalone formalization (21
dependency modules including `PermutahedraFiniteCertRun.lean` as a cached transitive leaf, plus
`Master.lean`) proving **every** top-level specification declared in the proof-free module
`Permutahedra132213Statement.lean` verbatim:

- Pedro M. M. de Castro, *"On the real-rootedness of Ehrhart `h*`-polynomials of
  `(132, 213)`-avoiding permutahedra"*, `arXiv:2609.06096v2` (flat rendered-PDF `v2` numbering:
  Conjecture 26, Lemma 5, Theorem 8, Lemma 12, Lemma 13, Lemma 14, Lemma 15, Corollary 16,
  Proposition 20, Proposition 24, §10, Table 1; external hypothesis: Ardila–Supina–Vindas-Meléndez
  2020, Theorem 1.1).
- Also resolves Davis–Sagan (2018) Question 3.13 (unimodality of `H_d(t)` for all `d ≥ 1`).

### Specifications Assembled (`PermutahedraMasterStatement`)

- `MainTheorem1Statement`: Full resolution of `v2` Conjecture 26 (real/complex negative zeros
  for `d ≥ 3`, `H_3(t) = (t + 1)^2`, exact degree `d - 1`, simple negative roots, strict
  interlacing `H_d ≺_strict A_{d,d}`, strict tail positivity at `c = 1/4` and `c_* = 2 - √3`,
  strict ULC & strict log-concavity for `d ≥ 4`, unimodality for `d ≥ 1`).
- `MainTheorem2Statement`: Disproof of the `v2` §10 single-repair route (`j = 1` classification,
  exact `j = 3` threshold `d = 1214 → 1215`, cone exclusion at `d = 1215`, general odd-index
  asymptotic and eventual negativity, failure of every finite repair truncation `R`).
- `MainTheorem3Statement`: Three structural thresholds (`𝔓_n` convolution dominance, lower-tail
  positivity for `d ≥ 60`, upper-zone positivity for `d ≥ 230` via 8 `rfl`-checked `Z2Cert`
  intervals using classical Fourier inversion on `[-π, π]` wired to `zone1_pos_d_ge_165`,
  top-coordinate positivity for `d ≥ 3`, and exact SWAR `rfl` finite range `4 ≤ d ≤ 229`).
- `MainTheorem4Statement`: Repair-cone compatibility (`0 ≤ c ≤ c_*`), uniform sharpness at
  `d = 4`, Corollary 16 cone decomposition, Lemma 5 (`2^{d-1}`), Theorem 8 lattice equivalence,
  Lemma 12 connected cycle-index closed form, conditional Ehrhart wrapper under
  `ASVMTheorem11Hypothesis`, and direct unconditional lattice-point counts on
  `{1, 2, 3, 4} × {0, 1, 2} ∪ {(3, 3)}`.
- `NonVacuityStatement`: `HasSimpleNegativeRoots → HasAllRealNegativeZeros`, `a_{d,0} = 1` &
  `H_d(0) = 1`, scaled rows `d = 1, 2, 3`, Theorem 3 base cases `H_1 = H_2 = 1`, Table 1
  polynomials `H_3..H_6`, `a_{7,1} = -1/15`,
  and `α_{7,1} = -336`.

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `set_option maxHeartbeats` in this
barrel (transitive scoped heartbeat/recursion budgets appear only in `PermutahedraFiniteCertRun`,
`PermutahedraSingleRepairDisproof`, `PermutahedraSingleRepairTails`, and `PermutahedraZoneOne`).
-/

namespace Permutahedra132213

open Polynomial Finset
open Permutahedra132213.FiniteCert
open Permutahedra132213.GeometryBridge
open Permutahedra132213.ASVMBridge
open Permutahedra132213.RepairCone
open Permutahedra132213.SingleRepairDisproof
open Permutahedra132213.LowerTailAndBook
open Permutahedra132213.ZoneTwo

/-! ### 1. Exact Small `KPoly`, `FPoly`, `a_coeff`, `refinedEulerian`, Thm. 3 `H_1, H_2`, and Table 1 `H_3..H_6` -/

private lemma quarter_le_cStar : (1 / 4 : ℝ) ≤ cStar := by
  unfold cStar
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

private lemma KPoly_1_to_6 :
    KPoly 1 = 1 ∧
    KPoly 2 = Polynomial.C (1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ) * X ∧
    KPoly 3 = Polynomial.C (1 / 3 : ℚ) + Polynomial.C (1 / 2 : ℚ) * X + Polynomial.C (1 / 2 : ℚ) * X ^ 2 ∧
    KPoly 4 = Polynomial.C (1 / 4 : ℚ) + Polynomial.C (7 / 12 : ℚ) * X +
      Polynomial.C (1 : ℚ) * X ^ 2 + Polynomial.C (2 / 3 : ℚ) * X ^ 3 ∧
    KPoly 5 = Polynomial.C (1 / 5 : ℚ) + Polynomial.C (5 / 12 : ℚ) * X +
      Polynomial.C (35 / 24 : ℚ) * X ^ 2 + Polynomial.C (25 / 12 : ℚ) * X ^ 3 +
      Polynomial.C (25 / 24 : ℚ) * X ^ 4 ∧
    KPoly 6 = Polynomial.C (1 / 6 : ℚ) + Polynomial.C (37 / 60 : ℚ) * X +
      Polynomial.C (2 : ℚ) * X ^ 2 + Polynomial.C (17 / 4 : ℚ) * X ^ 3 +
      Polynomial.C (9 / 2 : ℚ) * X ^ 4 + Polynomial.C (9 / 5 : ℚ) * X ^ 5 := by
  have hd1 : Nat.divisors 1 = {1} := by decide
  have hd2 : Nat.divisors 2 = {1, 2} := by decide
  have hd3 : Nat.divisors 3 = {1, 3} := by decide
  have hd4 : Nat.divisors 4 = {1, 2, 4} := by decide
  have hd5 : Nat.divisors 5 = {1, 5} := by decide
  have hd6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  have hp1 : Nat.totient 1 = 1 := by decide
  have hp2 : Nat.totient 2 = 1 := by decide
  have hp3 : Nat.totient 3 = 2 := by decide
  have hp4 : Nat.totient 4 = 2 := by decide
  have hp5 : Nat.totient 5 = 4 := by decide
  have hp6 : Nat.totient 6 = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply poly_eq_of_eval_ne 0; intro x _; unfold KPoly binomPoly
    simp [hd1, hp1]
  · apply poly_eq_of_eval_ne 0; intro x _; unfold KPoly binomPoly
    simp [hd2, hp1, hp2]; ring
  · apply poly_eq_of_eval_ne 0; intro x _; unfold KPoly binomPoly
    simp [hd3, hp1, hp3, Finset.prod_range_succ]; ring
  · apply poly_eq_of_eval_ne 0; intro x _; unfold KPoly binomPoly
    simp [hd4, hp1, hp2, hp4, Finset.prod_range_succ, Nat.factorial]; ring
  · apply poly_eq_of_eval_ne 0; intro x _; unfold KPoly binomPoly
    simp [hd5, hp1, hp5, Finset.prod_range_succ, Nat.factorial]; ring
  · apply poly_eq_of_eval_ne 0; intro x _; unfold KPoly binomPoly
    simp [hd6, hp1, hp2, hp3, hp6, Finset.prod_range_succ, Nat.factorial]; ring

private lemma FPoly_5_6 :
    FPoly 5 = 1 + Polynomial.C (2 : ℚ) * X + Polynomial.C (10 / 3 : ℚ) * X ^ 2 +
      Polynomial.C (3 : ℚ) * X ^ 3 + Polynomial.C (25 / 24 : ℚ) * X ^ 4 ∧
    FPoly 6 = 1 + Polynomial.C (157 / 60 : ℚ) * X + Polynomial.C (23 / 4 : ℚ) * X ^ 2 +
      Polynomial.C (385 / 48 : ℚ) * X ^ 3 + Polynomial.C (6 : ℚ) * X ^ 4 +
      Polynomial.C (9 / 5 : ℚ) * X ^ 5 := by
  obtain ⟨hk1, hk2, hk3, hk4, hk5, hk6⟩ := KPoly_1_to_6
  obtain ⟨hf1, hf2, hf3, hf4⟩ := FPoly_small
  have hf5 : FPoly 5 = 1 + Polynomial.C (2 : ℚ) * X + Polynomial.C (10 / 3 : ℚ) * X ^ 2 +
      Polynomial.C (3 : ℚ) * X ^ 3 + Polynomial.C (25 / 24 : ℚ) * X ^ 4 := by
    apply poly_eq_of_eval_ne 0; intro x _
    have h := congrArg (Polynomial.eval x) (FPoly_ode (d := 5) (by decide))
    rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide] at h
    simp [hk1, hk2, hk3, hk4, hk5, hf1, hf2, hf3, hf4, FPoly_zero] at h ⊢; linarith
  have hf6 : FPoly 6 = 1 + Polynomial.C (157 / 60 : ℚ) * X + Polynomial.C (23 / 4 : ℚ) * X ^ 2 +
      Polynomial.C (385 / 48 : ℚ) * X ^ 3 + Polynomial.C (6 : ℚ) * X ^ 4 +
      Polynomial.C (9 / 5 : ℚ) * X ^ 5 := by
    apply poly_eq_of_eval_ne 0; intro x _
    have h := congrArg (Polynomial.eval x) (FPoly_ode (d := 6) (by decide))
    rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide] at h
    simp [hk1, hk2, hk3, hk4, hk5, hk6, hf1, hf2, hf3, hf4, hf5, FPoly_zero] at h ⊢; linarith
  exact ⟨hf5, hf6⟩

private lemma a_coeff_table_1_to_6 :
    (a_coeff 1 0 = 1) ∧
    (a_coeff 2 0 = 1 ∧ a_coeff 2 1 = 0) ∧
    (a_coeff 3 0 = 1 ∧ a_coeff 3 1 = 0 ∧ a_coeff 3 2 = 1) ∧
    (a_coeff 4 0 = 1 ∧ a_coeff 4 1 = 1 / 6 ∧ a_coeff 4 2 = 19 / 6 ∧ a_coeff 4 3 = 1) ∧
    (a_coeff 5 0 = 1 ∧ a_coeff 5 1 = 0 ∧ a_coeff 5 2 = 22 / 3 ∧ a_coeff 5 3 = 16 / 3 ∧ a_coeff 5 4 = 3) ∧
    (a_coeff 6 0 = 1 ∧ a_coeff 6 1 = 7 / 30 ∧ a_coeff 6 2 = 181 / 15 ∧
     a_coeff 6 3 = 497 / 30 ∧ a_coeff 6 4 = 311 / 15 ∧ a_coeff 6 5 = 7) := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := FPoly_small
  obtain ⟨hf5, hf6⟩ := FPoly_5_6
  refine ⟨a_coeff_zero 1, ⟨a_coeff_zero 2, ?_⟩, ⟨a_coeff_zero 3, ?_, ?_⟩,
    ⟨a_coeff_zero 4, ?_, ?_, ?_⟩, ⟨a_coeff_zero 5, ?_, ?_, ?_, ?_⟩,
    ⟨a_coeff_zero 6, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    unfold a_coeff C_coeff
    simp only [hf2, hf3, hf4, hf5, hf6, Finset.sum_range_succ, Finset.sum_range_zero,
      Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Nat.choose]
    norm_num

private lemma refinedEulerian_small_5 :
    refinedEulerian 5 1 = 1 + 11 * X + 11 * X ^ 2 + X ^ 3 ∧
    refinedEulerian 5 2 = 8 * X + 14 * X ^ 2 + 2 * X ^ 3 ∧
    refinedEulerian 5 3 = 4 * X + 16 * X ^ 2 + 4 * X ^ 3 ∧
    refinedEulerian 5 4 = 2 * X + 14 * X ^ 2 + 8 * X ^ 3 ∧
    refinedEulerian 5 5 = X + 11 * X ^ 2 + 11 * X ^ 3 + X ^ 4 := by
  obtain ⟨_, _, _, _, _, h41, h42, h43, h44⟩ := refinedEulerian_small_234
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [opL_refinedEulerian (d := 4) (by decide) (by decide) (by decide), h41]
    unfold opL opR; simp [map_ofNat]; ring
  · rw [opR_refinedEulerian (d := 4) (by decide) (by decide) (by decide), h41]
    unfold opR; simp [map_ofNat]; ring
  · rw [opR_refinedEulerian (d := 4) (by decide) (by decide) (by decide), h42]
    unfold opR; simp [map_ofNat]; ring
  · rw [opR_refinedEulerian (d := 4) (by decide) (by decide) (by decide), h43]
    unfold opR; simp [map_ofNat]; ring
  · rw [opR_refinedEulerian (d := 4) (by decide) (by decide) (by decide), h44]
    unfold opR; simp [map_ofNat]; ring

private lemma refinedEulerian_small_6 :
    refinedEulerian 6 1 = 1 + 26 * X + 66 * X ^ 2 + 26 * X ^ 3 + X ^ 4 ∧
    refinedEulerian 6 2 = 16 * X + 66 * X ^ 2 + 36 * X ^ 3 + 2 * X ^ 4 ∧
    refinedEulerian 6 3 = 8 * X + 60 * X ^ 2 + 48 * X ^ 3 + 4 * X ^ 4 ∧
    refinedEulerian 6 4 = 4 * X + 48 * X ^ 2 + 60 * X ^ 3 + 8 * X ^ 4 ∧
    refinedEulerian 6 5 = 2 * X + 36 * X ^ 2 + 66 * X ^ 3 + 16 * X ^ 4 ∧
    refinedEulerian 6 6 = X + 26 * X ^ 2 + 66 * X ^ 3 + 26 * X ^ 4 + X ^ 5 := by
  obtain ⟨h51, h52, h53, h54, h55⟩ := refinedEulerian_small_5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [opL_refinedEulerian (d := 5) (by decide) (by decide) (by decide), h51]
    unfold opL opR; simp [map_ofNat]; ring
  · rw [opR_refinedEulerian (d := 5) (by decide) (by decide) (by decide), h51]
    unfold opR; simp [map_ofNat]; ring
  · rw [opR_refinedEulerian (d := 5) (by decide) (by decide) (by decide), h52]
    unfold opR; simp [map_ofNat]; ring
  · rw [opR_refinedEulerian (d := 5) (by decide) (by decide) (by decide), h53]
    unfold opR; simp [map_ofNat]; ring
  · rw [opR_refinedEulerian (d := 5) (by decide) (by decide) (by decide), h54]
    unfold opR; simp [map_ofNat]; ring
  · rw [opR_refinedEulerian (d := 5) (by decide) (by decide) (by decide), h55]
    unfold opR; simp [map_ofNat]; ring

private lemma HPoly_table1 :
    HPoly 1 = 1 ∧
    HPoly 2 = 1 ∧
    HPoly 3 = 1 + 2 * X + X ^ 2 ∧
    HPoly 4 = 1 + 12 * X + 18 * X ^ 2 + X ^ 3 ∧
    HPoly 5 = 1 + 54 * X + 236 * X ^ 2 + 106 * X ^ 3 + 3 * X ^ 4 ∧
    HPoly 6 = 1 + 241 * X + 2529 * X ^ 2 + 3438 * X ^ 3 + 696 * X ^ 4 + 7 * X ^ 5 := by
  obtain ⟨ha10, ⟨ha20, ha21⟩, ⟨ha30, ha31, ha32⟩, ⟨ha40, ha41, ha42, ha43⟩,
    ⟨ha50, ha51, ha52, ha53, ha54⟩, ⟨ha60, ha61, ha62, ha63, ha64, ha65⟩⟩ := a_coeff_table_1_to_6
  have h11 := refinedEulerian_one_one
  obtain ⟨h21, h22, h31, h32, h33, h41, h42, h43, h44⟩ := refinedEulerian_small_234
  obtain ⟨h51, h52, h53, h54, h55⟩ := refinedEulerian_small_5
  obtain ⟨h61, h62, h63, h64, h65, h66⟩ := refinedEulerian_small_6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold HPoly; simp [ha10, h11]
  · unfold HPoly; simp [Finset.sum_range_succ, ha20, ha21, h21, h22]
  · unfold HPoly; simp [Finset.sum_range_succ, ha30, ha31, ha32, h31, h32, h33]; ring
  · apply Polynomial.funext; intro x
    unfold HPoly; simp [Finset.sum_range_succ, ha40, ha41, ha42, ha43, h41, h42, h43, h44]; ring
  · apply Polynomial.funext; intro x
    unfold HPoly; simp [Finset.sum_range_succ, ha50, ha51, ha52, ha53, ha54, h51, h52, h53, h54, h55]; ring
  · apply Polynomial.funext; intro x
    unfold HPoly; simp [Finset.sum_range_succ, ha60, ha61, ha62, ha63, ha64, ha65, h61, h62, h63, h64, h65, h66]; ring

/-! ### 2. Full Tail Positivity (`d ≥ 4`, `1 ≤ r ≤ d - 2`, `c ∈ {1/4, c_*}`) -/

private lemma weightedTail_pos_of_all_pos {d r : ℕ} {c : ℝ} (hc : 0 < c)
    (hr : r ≤ d - 2) (hpos : ∀ j ∈ Finset.Icc r (d - 2), (0 : ℚ) < a_coeff d j) :
    0 < weightedTail d r c :=
  Finset.sum_pos (fun j hj => mul_pos (pow_pos hc _) (by exact_mod_cast hpos j hj))
    ⟨r, Finset.mem_Icc.2 ⟨le_rfl, hr⟩⟩

private lemma weightedTail_pos_all {d r : ℕ} (hd : 4 ≤ d) (hr1 : 1 ≤ r) (hr : r ≤ d - 2) :
    0 < weightedTail d r (1 / 4) ∧ 0 < weightedTail d r cStar := by
  have hcs_ge : (1 / 4 : ℝ) ≤ cStar := quarter_le_cStar
  by_cases hd229 : d ≤ 229
  · obtain ⟨hpos, h41⟩ := finite_cert_d4_to_229 d hd hd229
    have hfor : ∀ c : ℝ, (1 / 4 : ℝ) ≤ c → 0 < weightedTail d r c := fun c hc => by
      have hc0 : 0 < c := by linarith
      rcases eq_or_lt_of_le hr1 with rfl | hr2
      · unfold weightedTail
        have hsp : Finset.Icc 1 (d - 2) = {1, 2} ∪ Finset.Icc 3 (d - 2) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
        have hdj : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 (d - 2)) :=
          Finset.disjoint_left.2 fun j h1 h2 => by
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
        rw [hsp, Finset.sum_union hdj,
            Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
        have ha2 : (0 : ℝ) < (a_coeff d 2 : ℝ) := by exact_mod_cast hpos 2 (by omega) (by omega)
        have h41r : (0 : ℝ) < 4 * (a_coeff d 1 : ℝ) + (a_coeff d 2 : ℝ) := by exact_mod_cast h41
        have h12 : 0 < c ^ (1 - 1) * (a_coeff d 1 : ℝ) + c ^ (2 - 1) * (a_coeff d 2 : ℝ) := by
          simp only [Nat.sub_self, pow_zero, one_mul, show 2 - 1 = 1 by decide, pow_one]
          nlinarith
        have htail : 0 ≤ ∑ j ∈ Finset.Icc 3 (d - 2), c ^ (j - 1) * (a_coeff d j : ℝ) :=
          Finset.sum_nonneg fun j hj => by
            rw [Finset.mem_Icc] at hj
            exact mul_nonneg (pow_nonneg hc0.le _) (by exact_mod_cast (hpos j (by omega) (by omega)).le)
        linarith
      · exact weightedTail_pos_of_all_pos hc0 hr fun j hj => by
          rw [Finset.mem_Icc] at hj; exact hpos j (by omega) (by omega)
    exact ⟨hfor (1 / 4) le_rfl, hfor cStar hcs_ge⟩
  · by_cases hlow : r ≤ d / 4
    · exact lower_tail_pos_d_ge_60 d (by omega) r hr1 hlow
    · have hpos : ∀ j ∈ Finset.Icc r (d - 2), (0 : ℚ) < a_coeff d j := fun j hj => by
        rw [Finset.mem_Icc] at hj
        exact zone2_upper_pos_d_ge_230 d (by omega) j (by omega) hj.2
      exact ⟨weightedTail_pos_of_all_pos (by norm_num) hr hpos,
             weightedTail_pos_of_all_pos (by linarith) hr hpos⟩

/-! ### 3. Headline Master Theorems (`MainTheorem1..4`, `NonVacuity`, `Master`) -/

/-- **Main Theorem 3 (Verbatim `MainTheorem3Statement`):**
    Convolution dominance, lower-tail positivity (`d ≥ 60`), upper-zone positivity (`d ≥ 230`,
    8 `rfl`-checked `Z2Cert` intervals via classical Fourier inversion on `[-π, π]`),
    top-coordinate positivity (`d ≥ 3`), and exact finite range `4 ≤ d ≤ 229`. -/
theorem mainTheorem3_proved : MainTheorem3Statement :=
  ⟨PKernel_conv_dominance,
   lower_tail_pos_d_ge_60,
   zone2_upper_pos_d_ge_230,
   a_coeff_top_pos,
   finite_cert_d4_to_229⟩

/-- **Main Theorem 4 (Verbatim `MainTheorem4Statement`):**
    Repair-cone compatibility (`0 ≤ c ≤ c_*`), uniform sharpness (`d = 4`), Corollary 16
    cone decomposition, Lemma 5, Theorem 8, Lemma 12, conditional ASVM Ehrhart wrapper,
    and direct unconditional lattice counts on `{1,2,3,4} × {0,1,2} ∪ {(3,3)}`. -/
theorem mainTheorem4_proved : MainTheorem4Statement :=
  ⟨lemma15_repair_compatible,
   lemma15_cStar_sharp,
   corollary16_cone_decomp,
   av132213_card,
   theorem8_lattice_equiv,
   lemma12_connected_cycle_index,
   asvm_ehrhart_wrapper,
   small_lattice_counts.1,
   small_lattice_counts.2⟩

/-- **Non-Vacuity, Theorem 3 & Exact Table 1 Theorem (Verbatim `NonVacuityStatement`).** -/
theorem nonVacuity_proved : NonVacuityStatement := by
  obtain ⟨ha10, ⟨ha20, ha21⟩, ⟨ha30, ha31, ha32⟩, _, _, _⟩ := a_coeff_table_1_to_6
  obtain ⟨hH1, hH2, hH3, hH4, hH5, hH6⟩ := HPoly_table1
  refine ⟨hasSimpleNegativeRoots_implies_allRealNeg,
    fun d hd => ⟨a_coeff_zero d, HPoly_eval_zero hd⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hH1, hH2, hH3, hH4, hH5, hH6, ?_, ?_⟩
  · unfold alpha_coeff; rw [ha10]; norm_num [Nat.factorial]
  · unfold alpha_coeff; rw [ha20]; norm_num [Nat.factorial]
  · unfold alpha_coeff; rw [ha21]; norm_num [Nat.factorial]
  · unfold alpha_coeff; rw [ha30]; norm_num [Nat.factorial]
  · unfold alpha_coeff; rw [ha31]; norm_num [Nat.factorial]
  · unfold alpha_coeff; rw [ha32]; norm_num [Nat.factorial]
  · rw [a_coeff_7_1_eq]; norm_num
  · unfold alpha_coeff; rw [a_coeff_7_1_eq]; norm_num [Nat.factorial]

/-- **Main Theorem 1 (Verbatim `MainTheorem1Statement` — Full Resolution of `v2` Conj. 26):**
    All real and complex zeros of `H_d(t)` are real and strictly negative (`d ≥ 3`),
    simple and strictly interlacing `A_{d,d}(t)` for `d ≥ 4`, with strict tail positivity,
    strict ULC, strict log-concavity (`d ≥ 4`), and unimodality (`d ≥ 1`). -/
theorem mainTheorem1_proved : MainTheorem1Statement := by
  obtain ⟨hH1, hH2, hH3_exp, _, _, _⟩ := HPoly_table1
  have hH3 : HPoly 3 = (X + 1) ^ 2 := by rw [hH3_exp]; ring
  have hcore : ∀ d : ℕ, 4 ≤ d →
      (HPoly d).natDegree = d - 1 ∧
      HasSimpleNegativeRoots (HPoly d) ∧
      StrictInterlacesEqualDeg (HPoly d) (refinedEulerian d d) ∧
      HasAllRealNegativeZeros (HPoly d) := fun d hd =>
    tail_pos_implies_simple_interlacing hd (c := 1 / 4) (by norm_num) quarter_le_cStar
      (a_coeff_top_pos d (by omega))
      (weightedTail_pos_all hd le_rfl (by omega)).1
      (fun r hr => by rw [Finset.mem_Icc] at hr; exact (weightedTail_pos_all hd (by omega) hr.2).1.le)
  have hH3_real : HasAllRealNegativeZeros (HPoly 3) := by
    rw [hH3]
    refine ⟨?_, ?_, ?_⟩
    · intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
    · rw [sq]; exact (Polynomial.Splits.X_add_C (1 : ℝ)).mul (Polynomial.Splits.X_add_C (1 : ℝ))
    · intro r hr; simp only [eval_pow, eval_add, eval_X, eval_one, sq_eq_zero_iff] at hr; linarith
  have hH3_cplx : ∀ w : ℂ, Polynomial.aeval w (HPoly 3) = 0 → w.im = 0 ∧ w.re < 0 := by
    rw [hH3]; intro w hw
    simp only [map_pow, map_add, aeval_X, map_one, sq_eq_zero_iff] at hw
    have hw1 : w = -1 := eq_neg_of_add_eq_zero_left hw
    rw [hw1]; simp
  refine ⟨?_, ?_, hH3,
    fun d hd => ⟨(hcore d hd).1, (hcore d hd).2.1⟩,
    fun d hd => (hcore d hd).2.2.1,
    fun d hd r hr1 hr => weightedTail_pos_all hd hr1 hr,
    ?_, ?_⟩
  · intro d hd
    rcases eq_or_lt_of_le hd with rfl | hd4
    · exact hH3_real
    · exact (hcore d hd4).2.2.2
  · intro d hd w hw
    rcases eq_or_lt_of_le hd with rfl | hd4
    · exact hH3_cplx w hw
    · exact simpleNegativeRoots_complex_roots (HPoly d) (hcore d hd4).2.1 w hw
  · intro d hd
    have hulc := simple_neg_implies_strictly_ULC (d - 1) (HPoly d) (hcore d hd).1 (hcore d hd).2.1
    exact ⟨hulc, strictly_ULC_implies_logConcave hulc⟩
  · intro d hd
    by_cases hd4 : 4 ≤ d
    · exact strictly_logConcave_implies_unimodal
        (strictly_ULC_implies_logConcave
          (simple_neg_implies_strictly_ULC (d - 1) (HPoly d) (hcore d hd4).1 (hcore d hd4).2.1))
    · have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl
      · refine ⟨0, by decide,
          fun i j _ h => by rw [show i = j by omega],
          fun i j _ _ h => by rw [show i = j by omega]⟩
      · rw [hH2]
        refine ⟨0, by decide,
          fun i j _ h => by rw [show i = j by omega],
          fun i j _ hij hj => ?_⟩
        have hi1 : i ≤ 1 := by omega
        interval_cases i <;> interval_cases j <;> simp [Polynomial.coeff_one]
      · rw [hH3_exp]
        refine ⟨1, by decide, fun i j hij hj => ?_, fun i j hi hij hj => ?_⟩
        · have hi1 : i ≤ 1 := by omega
          interval_cases i <;> interval_cases j <;>
            simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        · have hi2 : i ≤ 2 := by omega
          interval_cases i <;> interval_cases j <;>
            simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]

/-- **Main Theorem 2 (Re-exported verbatim in `Permutahedra132213`):**
    Disproof of the `v2` §10 single-repair route (`d = 1215` threshold and infinite odd-index
    negativity), proved in `PermutahedraSingleRepairDisproof.lean`. -/
theorem mainTheorem2_proved : MainTheorem2Statement :=
  SingleRepairDisproof.mainTheorem2_proved

/-- **Master Bundled Theorem (Verbatim `PermutahedraMasterStatement`):**
    Conjoins `MainTheorem1Statement`, `MainTheorem2Statement`, `MainTheorem3Statement`,
    `MainTheorem4Statement`, and `NonVacuityStatement` in a single kernel-verified theorem. -/
theorem permutahedra_master_proved : PermutahedraMasterStatement :=
  ⟨mainTheorem1_proved,
   SingleRepairDisproof.mainTheorem2_proved,
   mainTheorem3_proved,
   mainTheorem4_proved,
   nonVacuity_proved⟩

end Permutahedra132213
