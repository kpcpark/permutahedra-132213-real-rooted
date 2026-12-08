import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic
import Permutahedra132213.Permutahedra132213Statement
import Permutahedra132213.PermutahedraFiniteCert
import Permutahedra132213.PermutahedraRepairCone

/-!
# Disproof of the Section 10 Single-Repair Route & Infinite Odd-Index Sign Changes

Provides the algebraic and asymptotic foundation of `MainTheorem2Statement` for
`arXiv:2609.06096v2` (de Castro, flat `v2` numbering):
1. Exact harmonic / elementary-symmetric expansion of `KPoly n` and difference ODE for
   `EPoly d = FPoly d - FPoly (d - 1)`, yielding exact convolution formulas for
   `C_{d,1}, C_{d,2}, C_{d,3}` and nonnegativity/monotonicity of `C_{d,q}` for all `d, q`.
2. General asymptotic (`∀ j ≥ 1`):
   `a_{d,j} = ((-1)^j / j!) d^j + O_j(d^{j-1} (log d)^{max(j, 3)})`,
   implying every odd coordinate `a_{d, 2k+1}` is eventually negative, and no finite subset
   `{E_{d,c}^{(r)} : 2 ≤ r ≤ R}` suffices for all `d`.
*(Downstream: elementary analytic tails `d ≥ 305` and `d ≥ 1820` live in
`PermutahedraSingleRepairTails.lean`; the `SHIFT = 64` finite `rfl` certificate on
`1 ≤ d ≤ 1819` and `mainTheorem2_proved` live in `PermutahedraSingleRepairDisproof.lean`.)*
-/

namespace Permutahedra132213.SingleRepairDisproof

open Finset Polynomial Permutahedra132213.FiniteCert
  Permutahedra132213.RepairCone

/-! ### 1. Harmonic Numbers, Elementary Symmetric Polynomials & Difference ODE -/

private lemma coeff_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ a ∈ s, f a).coeff n = ∑ a ∈ s, (f a).coeff n := map_sum (lcoeff R n) f s

/-- Shifted generalized harmonic sum `H_{m-1}^{(p)} = ∑_{r=1}^{m-1} r^{-p} ∈ ℚ`. -/
def harm (p m : ℕ) : ℚ :=
  ∑ r ∈ Ico 1 m, ((r : ℚ) ^ p)⁻¹

lemma harm_zero (p : ℕ) : harm p 0 = 0 := by simp [harm]
lemma harm_one (p : ℕ) : harm p 1 = 0 := by simp [harm]

lemma harm_succ (p : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    harm p (m + 1) = harm p m + ((m : ℚ) ^ p)⁻¹ := by
  unfold harm; rw [Finset.sum_Ico_succ_top hm]

lemma harm_nonneg (p m : ℕ) : 0 ≤ harm p m :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma harm_mono (p : ℕ) {a b : ℕ} (hab : a ≤ b) : harm p a ≤ harm p b := by
  unfold harm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hab)
    fun _ _ _ => by positivity

/-- Generating polynomial `∏_{r=1}^{m-1} (1 + r⁻¹ X) ∈ ℚ[X]` for elementary symmetric sums. -/
noncomputable def elemPoly (m : ℕ) : Polynomial ℚ :=
  ∏ r ∈ Ico 1 m, (1 + C ((r : ℚ)⁻¹) * X)

/-- Elementary symmetric sum `e_q(1, 1/2, …, 1/(m-1)) ∈ ℚ`. -/
noncomputable def elemSym (q m : ℕ) : ℚ :=
  (elemPoly m).coeff q

lemma elemPoly_zero : elemPoly 0 = 1 := by simp [elemPoly]
lemma elemPoly_one : elemPoly 1 = 1 := by simp [elemPoly]

lemma elemPoly_succ {m : ℕ} (hm : 1 ≤ m) :
    elemPoly (m + 1) = elemPoly m * (1 + C ((m : ℚ)⁻¹) * X) := by
  unfold elemPoly; rw [Finset.prod_Ico_succ_top hm]

lemma elemSym_zero (m : ℕ) : elemSym 0 m = 1 := by
  induction m with
  | zero => simp [elemSym, elemPoly_zero]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [elemSym, elemPoly_one]
    · unfold elemSym; rw [elemPoly_succ (Nat.pos_of_ne_zero hm), mul_coeff_zero]
      simp [elemSym] at ih; simp [ih]

lemma elemSym_succ_step (q : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    elemSym (q + 1) (m + 1) = elemSym (q + 1) m + (m : ℚ)⁻¹ * elemSym q m := by
  unfold elemSym
  rw [elemPoly_succ hm, mul_add, mul_one, coeff_add, mul_left_comm, coeff_C_mul, coeff_mul_X]

lemma elemSym_zero_of_le {q m : ℕ} (hq : 1 ≤ q) (hm : m ≤ q) : elemSym q m = 0 := by
  induction m generalizing q with
  | zero => unfold elemSym; rw [elemPoly_zero, coeff_one]; simp [show q ≠ 0 by omega]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · unfold elemSym; rw [elemPoly_one, coeff_one]; simp [show q ≠ 0 by omega]
    · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
      rw [elemSym_succ_step q' (Nat.pos_of_ne_zero hm0)]
      have h1 : elemSym (q' + 1) m = 0 := ih (by omega) (by omega)
      have h2 : elemSym q' m = 0 := by
        rcases eq_or_ne q' 0 with rfl | hq0
        · omega
        · exact ih (Nat.pos_of_ne_zero hq0) (by omega)
      rw [h1, h2]; ring

lemma elemSym_nonneg (q m : ℕ) : 0 ≤ elemSym q m := by
  induction m generalizing q with
  | zero =>
    rcases eq_or_ne q 0 with rfl | hq
    · rw [elemSym_zero]; norm_num
    · rw [elemSym_zero_of_le (Nat.pos_of_ne_zero hq) (Nat.zero_le _)]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · rcases eq_or_ne q 0 with rfl | hq
      · rw [elemSym_zero]; norm_num
      · rw [elemSym_zero_of_le (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hq)]
    · cases q with
      | zero => rw [elemSym_zero]; norm_num
      | succ q' =>
        rw [elemSym_succ_step q' (Nat.pos_of_ne_zero hm)]
        exact add_nonneg (ih (q' + 1)) (mul_nonneg (by positivity) (ih q'))

lemma elemSym_one (m : ℕ) : elemSym 1 m = harm 1 m := by
  induction m with
  | zero => simp [elemSym_zero_of_le, harm_zero]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [elemSym_zero_of_le, harm_one]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      rw [elemSym_succ_step 0 hm1, elemSym_zero, ih, harm_succ 1 hm1]; ring

lemma elemSym_two (m : ℕ) : elemSym 2 m = ((harm 1 m) ^ 2 - harm 2 m) / 2 := by
  induction m with
  | zero => simp [elemSym_zero_of_le, harm_zero]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [elemSym_zero_of_le, harm_one]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      rw [elemSym_succ_step 1 hm1, elemSym_one, ih, harm_succ 1 hm1, harm_succ 2 hm1]
      simp only [pow_one]; ring

lemma elemSym_three (m : ℕ) :
    elemSym 3 m = ((harm 1 m) ^ 3 - 3 * harm 1 m * harm 2 m + 2 * harm 3 m) / 6 := by
  induction m with
  | zero => simp [elemSym_zero_of_le, harm_zero]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [elemSym_zero_of_le, harm_one]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      rw [elemSym_succ_step 2 hm1, elemSym_two, ih, harm_succ 1 hm1, harm_succ 2 hm1,
        harm_succ 3 hm1]
      simp only [pow_one]; ring

lemma factorial_mul_elemSym_le (q m : ℕ) :
    (q.factorial : ℚ) * elemSym q m ≤ (harm 1 m) ^ q := by
  induction m generalizing q with
  | zero =>
    cases q with
    | zero => simp [elemSym_zero]
    | succ q => rw [elemSym_zero_of_le (by omega) (by omega), mul_zero]
                exact pow_nonneg (harm_nonneg 1 0) _
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · cases q with
      | zero => simp [elemSym_zero]
      | succ q => rw [elemSym_zero_of_le (by omega) (by omega), mul_zero]
                  exact pow_nonneg (harm_nonneg 1 1) _
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      cases q with
      | zero => simp [elemSym_zero]
      | succ q' =>
        rw [elemSym_succ_step q' hm1, harm_succ 1 hm1, pow_one]
        set h : ℚ := harm 1 m
        set u : ℚ := (m : ℚ)⁻¹
        have hh : 0 ≤ h := harm_nonneg 1 m
        have hu : 0 ≤ u := by positivity
        have hstep1 : ((q' + 1).factorial : ℚ) * (elemSym (q' + 1) m + u * elemSym q' m) ≤
            h ^ (q' + 1) + ((q' + 1 : ℕ) : ℚ) * u * h ^ q' := by
          have ha := ih (q' + 1)
          have hb := ih q'
          rw [mul_add, Nat.factorial_succ, Nat.cast_mul]
          have hc : ((q' + 1 : ℕ) : ℚ) * (q'.factorial : ℚ) * (u * elemSym q' m) =
              ((q' + 1 : ℕ) : ℚ) * u * ((q'.factorial : ℚ) * elemSym q' m) := by ring
          rw [hc, show ((q' + 1 : ℕ) : ℚ) * (q'.factorial : ℚ) = ((q' + 1).factorial : ℚ) by
            rw [Nat.factorial_succ, Nat.cast_mul]]
          exact add_le_add ha (mul_le_mul_of_nonneg_left hb (by positivity))
        have hbin : h ^ (q' + 1) + ((q' + 1 : ℕ) : ℚ) * u * h ^ q' ≤ (h + u) ^ (q' + 1) := by
          rw [add_pow]
          have hsub : ({q', q' + 1} : Finset ℕ) ⊆ range (q' + 2) := by
            intro x hx; simp only [mem_insert, mem_singleton, mem_range] at hx ⊢; omega
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => h ^ i * u ^ (q' + 1 - i) * ((q' + 1).choose i : ℚ)) hsub fun i _ _ =>
            mul_nonneg (mul_nonneg (pow_nonneg hh _) (pow_nonneg hu _)) (Nat.cast_nonneg _)
          rw [Finset.sum_pair (by omega : q' ≠ q' + 1)] at hle
          have hc1 : (q' + 1).choose q' = q' + 1 := by
            rw [← Nat.choose_symm (by omega : q' ≤ q' + 1), show q' + 1 - q' = 1 by omega,
              Nat.choose_one_right]
          simp only [hc1, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
            show q' + 1 - q' = 1 by omega, pow_one, Nat.cast_one] at hle
          linarith
        exact le_trans hstep1 hbin

lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (P : Polynomial R) (c : R) (q : ℕ) :
    (P.comp (C c * X)).coeff q = c ^ q * P.coeff q := by
  induction P using Polynomial.induction_on' with
  | add p r ihp ihr => simp only [add_comp, coeff_add, ihp, ihr, mul_add]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
      coeff_monomial]
    by_cases h : n = q
    · subst h; simp [mul_comm]
    · simp [Ne.symm h]

lemma binomPoly_eq_elemPoly_comp {m : ℕ} (hm : 1 ≤ m) :
    binomPoly ((1 + X) * C (m : ℚ) - 1) (m - 1) = (elemPoly m).comp (C (m : ℚ) * X) := by
  unfold binomPoly elemPoly
  have hcomp : (∏ r ∈ Ico 1 m, (1 + C ((r : ℚ)⁻¹) * X)).comp (C (m : ℚ) * X) =
      ∏ r ∈ Ico 1 m, (1 + C ((r : ℚ)⁻¹) * (C (m : ℚ) * X)) := by
    rw [Polynomial.prod_comp]; apply prod_congr rfl; intro r _
    simp [add_comp, mul_comp, C_comp, X_comp]
  rw [hcomp]
  have hfac : ((m - 1).factorial : ℚ) = ∏ r ∈ Ico 1 m, (r : ℚ) := by
    have : ∀ k : ℕ, (k.factorial : ℚ) = ∏ r ∈ Ico 1 (k + 1), (r : ℚ) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), ← ih, Nat.factorial_succ,
          Nat.cast_mul, mul_comm]
    simpa [show m - 1 + 1 = m by omega] using this (m - 1)
  have hprod_eq : ∏ j ∈ range (m - 1), ((1 + X) * C (m : ℚ) - 1 - C (j : ℚ)) =
      ∏ r ∈ Ico 1 m, (C (r : ℚ) + C (m : ℚ) * X) := by
    refine prod_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
    · intro j₁ hj₁ j₂ hj₂ he; rw [mem_range] at hj₁ hj₂; omega
    · intro r hr; rw [mem_Ico] at hr; exact ⟨m - 1 - r, mem_range.2 (by omega), by omega⟩
    · intro j hj; rw [mem_range] at hj
      have hcast : ((m - 1 - j : ℕ) : ℚ) = (m : ℚ) - 1 - (j : ℚ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hm]; push_cast; ring
      rw [hcast, map_sub, map_sub, map_one]; ring
  rw [hprod_eq]
  have hmul : C (((m - 1).factorial : ℚ)⁻¹) * ∏ r ∈ Ico 1 m, (C (r : ℚ) + C (m : ℚ) * X) =
      ∏ r ∈ Ico 1 m, (C ((r : ℚ)⁻¹) * (C (r : ℚ) + C (m : ℚ) * X)) := by
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, ← hfac]
  rw [hmul]; apply prod_congr rfl; intro r hr
  rw [mem_Ico] at hr
  have hrne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [mul_add, ← map_mul, inv_mul_cancel₀ hrne, map_one]

/-- Coefficient `k_q(n) = [y^q] K_n(y) ∈ ℚ`. -/
noncomputable def kCoeff (q n : ℕ) : ℚ := (KPoly n).coeff q

lemma kCoeff_zero_n (q : ℕ) : kCoeff q 0 = 0 := by simp [kCoeff, KPoly]

lemma kCoeff_eq_sum {q n : ℕ} (hn : 1 ≤ n) :
    kCoeff q n = ((n * n : ℕ) : ℚ)⁻¹ *
      ∑ h ∈ n.divisors, (h.totient : ℚ) * ((n / h : ℕ) : ℚ) ^ q * elemSym q (n / h) := by
  unfold kCoeff KPoly
  rw [ite_eq_right (by omega), coeff_C_mul]; congr 1
  rw [coeff_sum_poly]
  apply sum_congr rfl; intro h hh
  have hdvd : h ∣ n := (Nat.mem_divisors.1 hh).1
  have hpos : 1 ≤ n / h := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd)
    (Nat.pos_of_dvd_of_pos hdvd (by omega))
  rw [coeff_C_mul, binomPoly_eq_elemPoly_comp hpos, coeff_comp_C_mul_X]
  unfold elemSym; ring

lemma kCoeff_zero_q {n : ℕ} (hn : 1 ≤ n) : kCoeff 0 n = (n : ℚ)⁻¹ := by
  rw [kCoeff_eq_sum hn]
  have hsum : ∑ h ∈ n.divisors, (h.totient : ℚ) * ((n / h : ℕ) : ℚ) ^ 0 * elemSym 0 (n / h) =
      (n : ℚ) := by
    simp only [pow_zero, mul_one, elemSym_zero]; exact_mod_cast Nat.sum_totient n
  rw [hsum, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.2 (show n ≠ 0 by omega)]

lemma kCoeff_nonneg (q n : ℕ) : 0 ≤ kCoeff q n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [kCoeff_zero_n]
  · rw [kCoeff_eq_sum (Nat.pos_of_ne_zero hn)]
    exact mul_nonneg (by positivity) (sum_nonneg fun h _ =>
      mul_nonneg (mul_nonneg (by positivity) (by positivity)) (elemSym_nonneg q (n / h)))

lemma kCoeff_eq_h_sum {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    kCoeff q n = ∑ h ∈ n.divisors.filter (fun h => 2 ≤ n / h),
      (h.totient : ℚ) / ((h : ℚ) ^ 2) *
        (((n / h : ℕ) : ℚ) ^ q / ((n / h : ℕ) : ℚ) ^ 2) * elemSym q (n / h) := by
  rw [kCoeff_eq_sum hn, Finset.mul_sum]; symm
  rw [← Finset.sum_subset (filter_subset (fun h => 2 ≤ n / h) n.divisors)]
  · apply sum_congr rfl; intro h hh
    have hdvd : h ∣ n := (Nat.mem_divisors.1 (mem_filter.1 hh).1).1
    have hhne : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_dvd_of_pos hdvd (by omega)).ne'
    have hqne : ((n / h : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (mem_filter.1 hh).2; omega)
    have hnmul : (n : ℚ) = (h : ℚ) * ((n / h : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    rw [Nat.cast_mul, hnmul]; field_simp [hhne, hqne]
  · intro h hh hnot
    have hlt : n / h < 2 := by
      by_contra hge; push Not at hge; exact hnot (mem_filter.2 ⟨hh, hge⟩)
    rw [elemSym_zero_of_le hq (by omega), mul_zero, mul_zero]

/-- Constant-stripped connected polynomial `K̃_n(y) = K_n(y) - 1/n` (`K̃_0 = 0`). -/
noncomputable def Ktilde (n : ℕ) : Polynomial ℚ :=
  if n = 0 then 0 else KPoly n - C ((n : ℚ)⁻¹)

lemma Ktilde_coeff_zero (n : ℕ) : (Ktilde n).coeff 0 = 0 := by
  unfold Ktilde; split_ifs with h
  · simp
  · rw [coeff_sub, coeff_C_zero, show (KPoly n).coeff 0 = kCoeff 0 n from rfl,
      kCoeff_zero_q (Nat.pos_of_ne_zero h), sub_self]

lemma Ktilde_coeff_pos {q n : ℕ} (hq : 1 ≤ q) : (Ktilde n).coeff q = kCoeff q n := by
  unfold Ktilde kCoeff; split_ifs with h
  · subst h; simp [KPoly]
  · rw [coeff_sub, coeff_C, ite_eq_right (by omega), sub_zero]

/-- Truncated stripped series `∑_{n=1}^d K̃_n(y) u^n`. -/
noncomputable def KTildeTrunc (d : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ n ∈ Icc 1 d, C (Ktilde n) * X ^ n

/-- Truncated stripped exponential `∑_{k=0}^d (1/k!) (KTildeTrunc d)^k`. -/
noncomputable def ETildeTrunc (d : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ k ∈ range (d + 1), C (C ((k.factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ k

/-- Difference polynomial `E_d(y) = [u^d] exp(∑ K̃_n(y) u^n) = ℱ_d(y) - ℱ_{d-1}(y)`. -/
noncomputable def EPoly (d : ℕ) : Polynomial ℚ :=
  (ETildeTrunc d).coeff d

/-- Coefficient `e_{d,q} = [y^q] E_d(y) = C_{d,q} - C_{d-1,q}`. -/
noncomputable def eCoeff (d q : ℕ) : ℚ := (EPoly d).coeff q

lemma KTildeTrunc_coeff (d n : ℕ) :
    (KTildeTrunc d).coeff n = if 1 ≤ n ∧ n ≤ d then Ktilde n else 0 := by
  unfold KTildeTrunc
  rw [coeff_sum_poly]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : 1 ≤ n ∧ n ≤ d
  · rw [sum_eq_single n]
    · simp [hn]
    · intro b _ hbn; simp [Ne.symm hbn]
    · intro hnot; exact absurd (mem_Icc.2 hn) hnot
  · rw [sum_eq_zero]
    · simp [hn]
    · intro b hb; simp only [mem_Icc] at hb; simp [show n ≠ b by rintro rfl; exact hn hb]

lemma ETildeTrunc_coeff_eq {d m : ℕ} (hm : m ≤ d) :
    (ETildeTrunc d).coeff m = EPoly m := by
  unfold EPoly; unfold ETildeTrunc
  rw [coeff_sum_poly, coeff_sum_poly]
  have hk0 : (KTildeTrunc d).coeff 0 = 0 := by rw [KTildeTrunc_coeff]; simp
  rw [← sum_subset (range_mono (by omega : m + 1 ≤ d + 1))]
  · apply sum_congr rfl; intro k _; rw [coeff_C_mul, coeff_C_mul]; congr 1
    exact pow_coeff_congr (N := m) (fun r hr => by
      rw [KTildeTrunc_coeff, KTildeTrunc_coeff]
      by_cases h1 : 1 ≤ r <;> simp [h1, hr, le_trans hr hm]) k m (le_refl m)
  · intro k hk hnot; simp only [mem_range] at hk hnot
    rw [coeff_C_mul, pow_coeff_eq_zero_of_coeff_zero hk0 k m (by omega), mul_zero]

lemma EPoly_zero : EPoly 0 = 1 := by simp [EPoly, ETildeTrunc]

lemma EPoly_ode {d : ℕ} (hd : 1 ≤ d) :
    C (d : ℚ) * EPoly d = ∑ k ∈ Icc 1 d, C (k : ℚ) * Ktilde k * EPoly (d - k) := by
  have hderiv : derivative (ETildeTrunc d) =
      derivative (KTildeTrunc d) *
        (ETildeTrunc d - C (C ((d.factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ d) := by
    rw [show ETildeTrunc d - C (C ((d.factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ d =
        ∑ k ∈ range d, C (C ((k.factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ k by
      unfold ETildeTrunc; rw [sum_range_succ]; ring]
    unfold ETildeTrunc
    rw [map_sum, sum_range_succ']
    simp only [pow_zero, mul_one, derivative_C, add_zero, mul_sum]
    apply sum_congr rfl; intro k _
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, Nat.add_sub_cancel]
    have hfac : ((k + 1 : ℕ) : ℚ) * ((k + 1).factorial : ℚ)⁻¹ = (k.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      field_simp [Nat.cast_ne_zero.2 (show k + 1 ≠ 0 by omega)]
    rw [show (C ((k + 1 : ℕ) : Polynomial ℚ)) = C (C ((k + 1 : ℕ) : ℚ)) by simp]
    calc C (C (((k + 1).factorial : ℚ)⁻¹)) *
          (C (C ((k + 1 : ℕ) : ℚ)) * (KTildeTrunc d) ^ k * derivative (KTildeTrunc d))
        = derivative (KTildeTrunc d) *
          (C (C (((k + 1 : ℕ) : ℚ) * ((k + 1).factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ k) := by
            simp only [map_mul]; ring
      _ = derivative (KTildeTrunc d) * (C (C ((k.factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ k) := by
            rw [hfac]
  have hcoeff := congrArg (fun P => P.coeff (d - 1)) hderiv
  rw [coeff_derivative, show d - 1 + 1 = d by omega, ETildeTrunc_coeff_eq (le_refl d)] at hcoeff
  have hzero_tail : (derivative (KTildeTrunc d) *
      (C (C ((d.factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ d)).coeff (d - 1) = 0 := by
    rw [coeff_mul]; apply sum_eq_zero; intro x hx; rw [mem_antidiagonal] at hx
    rw [coeff_C_mul, pow_coeff_eq_zero_of_coeff_zero
      (by rw [KTildeTrunc_coeff]; simp) d x.2 (by omega), mul_zero, mul_zero]
  rw [mul_sub, coeff_sub, hzero_tail, sub_zero, coeff_mul] at hcoeff
  rw [show (((d - 1 : ℕ) : Polynomial ℚ) + 1) = C (d : ℚ) by
    rw [show (d : ℚ) = ((d - 1 : ℕ) : ℚ) + 1 by exact_mod_cast (Nat.sub_add_cancel hd).symm]
    simp] at hcoeff
  rw [mul_comm] at hcoeff; rw [hcoeff]
  refine sum_bij (fun x _ => x.1 + 1) ?_ ?_ ?_ ?_
  · intro x hx; rw [mem_antidiagonal] at hx; rw [mem_Icc]; omega
  · intro x₁ hx₁ x₂ hx₂ he; rw [mem_antidiagonal] at hx₁ hx₂; ext <;> omega
  · intro k hk; rw [mem_Icc] at hk
    exact ⟨(k - 1, d - k), mem_antidiagonal.2 (by omega), by omega⟩
  · intro x hx; rw [mem_antidiagonal] at hx
    rw [coeff_derivative, KTildeTrunc_coeff, ite_eq_left (by omega : 1 ≤ x.1 + 1 ∧ x.1 + 1 ≤ d),
      ETildeTrunc_coeff_eq (by omega : x.2 ≤ d), show d - (x.1 + 1) = x.2 by omega,
      show ((x.1 : Polynomial ℚ) + 1) = C ((x.1 + 1 : ℕ) : ℚ) by push_cast; simp]; ring

lemma FPoly_sub_eq_EPoly : ∀ d : ℕ, 1 ≤ d → FPoly d - FPoly (d - 1) = EPoly d := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    apply mul_left_cancel₀ (C_ne_zero.2 (Nat.cast_ne_zero.2 (show d ≠ 0 by omega)))
    rw [mul_sub, EPoly_ode hd, FPoly_ode hd]
    rcases eq_or_ne d 1 with rfl | hd2
    · simp only [Nat.sub_self, FPoly_zero, EPoly_zero, Icc_self, sum_singleton, Nat.cast_one,
        map_one, one_mul, mul_one, Ktilde, ite_eq_right (by decide : (1 : ℕ) ≠ 0), inv_one]
    · have hsplit : C (d : ℚ) * FPoly (d - 1) =
          C ((d - 1 : ℕ) : ℚ) * FPoly (d - 1) + FPoly (d - 1) := by
        rw [show (d : ℚ) = ((d - 1 : ℕ) : ℚ) + 1 by exact_mod_cast (Nat.sub_add_cancel hd).symm]
        simp [add_mul]
      rw [hsplit, FPoly_ode (by omega : 1 ≤ d - 1)]
      have hK : ∀ (k : ℕ), 1 ≤ k → C (k : ℚ) * KPoly k = 1 + C (k : ℚ) * Ktilde k := fun k hk => by
        unfold Ktilde; rw [ite_eq_right (by omega), mul_sub, ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega)), map_one]; ring
      have hS1 : ∑ k ∈ Icc 1 d, C (k : ℚ) * KPoly k * FPoly (d - k) =
          (∑ k ∈ Icc 1 d, FPoly (d - k)) +
          ∑ k ∈ Icc 1 d, C (k : ℚ) * Ktilde k * FPoly (d - k) := by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro k hk
        rw [hK k (mem_Icc.1 hk).1]; ring
      have hS2 : ∑ k ∈ Icc 1 (d - 1), C (k : ℚ) * KPoly k * FPoly (d - 1 - k) =
          (∑ k ∈ Icc 1 (d - 1), FPoly (d - 1 - k)) +
          ∑ k ∈ Icc 1 (d - 1), C (k : ℚ) * Ktilde k * FPoly (d - 1 - k) := by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro k hk
        rw [hK k (mem_Icc.1 hk).1]; ring
      have hFcancel : (∑ k ∈ Icc 1 d, FPoly (d - k)) =
          (∑ k ∈ Icc 1 (d - 1), FPoly (d - 1 - k)) + FPoly (d - 1) := by
        rw [show Icc 1 d = insert 1 (Icc 2 d) by ext k; simp; omega, sum_insert (by simp), add_comm]
        congr 1; refine sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ he; rw [mem_Icc] at hk₁ hk₂; omega
        · intro k hk; rw [mem_Icc] at hk; exact ⟨k + 1, mem_Icc.2 (by omega), by omega⟩
        · intro k hk; rw [mem_Icc] at hk; congr 1; omega
      have hTop : ∑ k ∈ Icc 1 d, C (k : ℚ) * Ktilde k * FPoly (d - k) =
          (∑ k ∈ Icc 1 (d - 1), C (k : ℚ) * Ktilde k * FPoly (d - k)) +
          C (d : ℚ) * Ktilde d * EPoly 0 := by
        rw [show d = (d - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ d - 1 + 1)]
        simp [FPoly_zero, EPoly_zero]
      have hRTop : ∑ k ∈ Icc 1 d, C (k : ℚ) * Ktilde k * EPoly (d - k) =
          (∑ k ∈ Icc 1 (d - 1), C (k : ℚ) * Ktilde k * EPoly (d - k)) +
          C (d : ℚ) * Ktilde d * EPoly 0 := by
        rw [show d = (d - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ d - 1 + 1)]
        simp
      rw [hS1, hS2, hFcancel, hTop, hRTop]
      have hdiff :
          (∑ k ∈ Icc 1 (d - 1), C (k : ℚ) * Ktilde k * FPoly (d - k)) -
          (∑ k ∈ Icc 1 (d - 1), C (k : ℚ) * Ktilde k * FPoly (d - 1 - k)) =
          ∑ k ∈ Icc 1 (d - 1), C (k : ℚ) * Ktilde k * EPoly (d - k) := by
        rw [← sum_sub_distrib]; apply sum_congr rfl; intro k hk
        have hk' := mem_Icc.1 hk
        rw [← mul_sub, show d - 1 - k = d - k - 1 by omega, ih (d - k) (by omega) (by omega)]
      linear_combination hdiff

lemma C_coeff_eq_sum_eCoeff (d q : ℕ) :
    C_coeff d q = ∑ n ∈ range (d + 1), eCoeff n q := by
  induction d with
  | zero => simp [C_coeff, eCoeff, FPoly_zero, EPoly_zero]
  | succ d ih =>
    rw [sum_range_succ, ← ih]; unfold C_coeff eCoeff
    have h := congrArg (fun P => P.coeff q) (FPoly_sub_eq_EPoly (d + 1) (by omega))
    simp only [Nat.add_sub_cancel, coeff_sub] at h; linarith

private noncomputable def mapDeriv (P : Polynomial (Polynomial ℚ)) : Polynomial (Polynomial ℚ) :=
  ∑ i ∈ P.support, monomial i (derivative (P.coeff i))

private lemma mapDeriv_coeff (P : Polynomial (Polynomial ℚ)) (n : ℕ) :
    (mapDeriv P).coeff n = derivative (P.coeff n) := by
  unfold mapDeriv
  rw [coeff_sum_poly]
  by_cases hn : n ∈ P.support
  · rw [sum_eq_single n]
    · simp
    · intro b _ hbn; simp [coeff_monomial, hbn]
    · intro h; exact absurd hn h
  · rw [sum_eq_zero]
    · simp only [mem_support_iff, not_not] at hn; simp [hn]
    · intro b hb; simp [coeff_monomial, show b ≠ n by rintro rfl; exact hn hb]

private lemma mapDeriv_add (P Q : Polynomial (Polynomial ℚ)) :
    mapDeriv (P + Q) = mapDeriv P + mapDeriv Q := by ext n; simp [mapDeriv_coeff]

private lemma mapDeriv_C_C (c : ℚ) (P : Polynomial (Polynomial ℚ)) :
    mapDeriv (C (C c) * P) = C (C c) * mapDeriv P := by ext n; simp [mapDeriv_coeff]

private lemma mapDeriv_mul (P Q : Polynomial (Polynomial ℚ)) :
    mapDeriv (P * Q) = mapDeriv P * Q + P * mapDeriv Q := by
  ext n; simp only [mapDeriv_coeff, coeff_add, coeff_mul, map_sum, derivative_mul, sum_add_distrib]

private lemma mapDeriv_pow (P : Polynomial (Polynomial ℚ)) : ∀ k : ℕ,
    mapDeriv (P ^ (k + 1)) = C (C ((k + 1 : ℕ) : ℚ)) * P ^ k * mapDeriv P
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, mapDeriv_mul, mapDeriv_pow P k]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

lemma derivative_EPoly (d : ℕ) :
    derivative (EPoly d) = ∑ n ∈ Icc 1 d, derivative (Ktilde n) * EPoly (d - n) := by
  have hmd : mapDeriv (ETildeTrunc d) =
      mapDeriv (KTildeTrunc d) *
        (ETildeTrunc d - C (C ((d.factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ d) := by
    rw [show ETildeTrunc d - C (C ((d.factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ d =
        ∑ k ∈ range d, C (C ((k.factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ k by
      unfold ETildeTrunc; rw [sum_range_succ]; ring]
    unfold ETildeTrunc
    have hsum : ∀ s (f : ℕ → Polynomial (Polynomial ℚ)),
        mapDeriv (∑ k ∈ s, f k) = ∑ k ∈ s, mapDeriv (f k) := fun s f => by
      classical induction s using Finset.induction_on with
      | empty => ext n; simp [mapDeriv_coeff]
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, mapDeriv_add, ih]
    rw [hsum, sum_range_succ']
    have h0 : mapDeriv (C (C (((0 : ℕ).factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ 0) = 0 := by
      ext n; simp [mapDeriv_coeff, coeff_one]; split_ifs <;> simp
    rw [h0, add_zero, mul_sum]; apply sum_congr rfl; intro k _
    rw [mapDeriv_C_C, mapDeriv_pow]
    have hfac : ((k + 1 : ℕ) : ℚ) * ((k + 1).factorial : ℚ)⁻¹ = (k.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      field_simp [Nat.cast_ne_zero.2 (show k + 1 ≠ 0 by omega)]
    calc C (C (((k + 1).factorial : ℚ)⁻¹)) *
          (C (C ((k + 1 : ℕ) : ℚ)) * (KTildeTrunc d) ^ k * mapDeriv (KTildeTrunc d))
        = mapDeriv (KTildeTrunc d) *
          (C (C (((k + 1 : ℕ) : ℚ) * ((k + 1).factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ k) := by
            simp only [map_mul]; ring
      _ = mapDeriv (KTildeTrunc d) * (C (C ((k.factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ k) := by
            rw [hfac]
  have hc := congrArg (fun P => P.coeff d) hmd
  rw [mapDeriv_coeff, ETildeTrunc_coeff_eq (le_refl d)] at hc
  have htail : (mapDeriv (KTildeTrunc d) *
      (C (C ((d.factorial : ℚ)⁻¹)) * (KTildeTrunc d) ^ d)).coeff d = 0 := by
    rw [coeff_mul]; apply sum_eq_zero; intro x hx; rw [mem_antidiagonal] at hx
    rcases eq_or_ne x.1 0 with h0 | hpos
    · rw [h0, mapDeriv_coeff, KTildeTrunc_coeff]; simp
    · rw [coeff_C_mul, pow_coeff_eq_zero_of_coeff_zero
        (by rw [KTildeTrunc_coeff]; simp) d x.2 (by omega), mul_zero, mul_zero]
  rw [mul_sub, coeff_sub, htail, sub_zero, coeff_mul] at hc; rw [hc]
  rw [← sum_subset (filter_subset (fun x : ℕ × ℕ => 1 ≤ x.1) (antidiagonal d))]
  · refine sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx; rw [mem_filter, mem_antidiagonal] at hx; rw [mem_Icc]; omega
    · intro x₁ hx₁ x₂ hx₂ he; rw [mem_filter, mem_antidiagonal] at hx₁ hx₂; ext <;> omega
    · intro n hn; rw [mem_Icc] at hn
      exact ⟨(n, d - n), mem_filter.2 ⟨mem_antidiagonal.2 (by omega), hn.1⟩, rfl⟩
    · intro x hx; rw [mem_filter, mem_antidiagonal] at hx
      rw [mapDeriv_coeff, KTildeTrunc_coeff, ite_eq_left (by omega : 1 ≤ x.1 ∧ x.1 ≤ d),
        ETildeTrunc_coeff_eq (by omega : x.2 ≤ d), show d - x.1 = x.2 by omega]
  · intro x hx hnot; rw [mem_filter] at hnot
    have hx0 : x.1 = 0 := by
      by_contra hne; exact hnot ⟨hx, Nat.pos_of_ne_zero hne⟩
    rw [hx0, mapDeriv_coeff, KTildeTrunc_coeff]; simp

lemma eCoeff_ode (d : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (q : ℚ) * eCoeff d q =
      ∑ n ∈ Icc 1 d, ∑ i ∈ Icc 1 q, (i : ℚ) * kCoeff i n * eCoeff (d - n) (q - i) := by
  have hc := congrArg (fun P => P.coeff (q - 1)) (derivative_EPoly d)
  rw [coeff_derivative, show q - 1 + 1 = q by omega,
    show ((q - 1 : ℕ) : ℚ) + 1 = (q : ℚ) by exact_mod_cast Nat.sub_add_cancel hq,
    mul_comm] at hc
  change (q : ℚ) * eCoeff d q = _ at hc
  rw [hc, coeff_sum_poly]
  apply sum_congr rfl; intro n _; rw [coeff_mul]
  refine sum_bij (fun x _ => x.1 + 1) ?_ ?_ ?_ ?_
  · intro x hx; rw [mem_antidiagonal] at hx; rw [mem_Icc]; omega
  · intro x₁ hx₁ x₂ hx₂ he; rw [mem_antidiagonal] at hx₁ hx₂; ext <;> omega
  · intro i hi; rw [mem_Icc] at hi
    exact ⟨(i - 1, q - i), mem_antidiagonal.2 (by omega), by omega⟩
  · intro x hx; rw [mem_antidiagonal] at hx
    rw [coeff_derivative, Ktilde_coeff_pos (by omega : 1 ≤ x.1 + 1),
      show q - (x.1 + 1) = x.2 by omega]
    change _ * ((x.1 : ℚ) + 1) * eCoeff (d - n) x.2 = _; push_cast; ring

lemma eCoeff_zero_q (d : ℕ) : eCoeff d 0 = if d = 0 then 1 else 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [eCoeff, EPoly_zero]
  · rw [ite_eq_right hd]
    have hc := congrArg (fun P => P.coeff 0) (EPoly_ode (Nat.pos_of_ne_zero hd))
    rw [coeff_C_mul] at hc
    have h0 : (∑ k ∈ Icc 1 d, C (k : ℚ) * Ktilde k * EPoly (d - k)).coeff 0 = 0 := by
      rw [coeff_sum_poly]
      apply sum_eq_zero; intro k _
      rw [mul_coeff_zero, coeff_C_mul, Ktilde_coeff_zero, mul_zero, zero_mul]
    rw [h0] at hc
    exact (mul_eq_zero.1 hc).resolve_left (Nat.cast_ne_zero.2 hd)

lemma eCoeff_nonneg (d q : ℕ) : 0 ≤ eCoeff d q := by
  induction q using Nat.strong_induction_on generalizing d with
  | ind q ih =>
    rcases eq_or_ne q 0 with rfl | hq
    · rw [eCoeff_zero_q]; split_ifs <;> norm_num
    · have hqp : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
      have hr : 0 ≤ (q : ℚ) * eCoeff d q := by
        rw [eCoeff_ode d (Nat.pos_of_ne_zero hq)]
        exact sum_nonneg fun n _ => sum_nonneg fun i hi =>
          mul_nonneg (mul_nonneg (by positivity) (kCoeff_nonneg i n))
            (ih (q - i) (by have := (mem_Icc.1 hi).1; omega) (d - n))
      exact nonneg_of_mul_nonneg_right hr hqp

lemma C_coeff_mono_d {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (q : ℕ) : C_coeff d₁ q ≤ C_coeff d₂ q := by
  rw [C_coeff_eq_sum_eCoeff, C_coeff_eq_sum_eCoeff]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun n _ _ => eCoeff_nonneg n q

lemma C_coeff_zero_q (d : ℕ) : C_coeff d 0 = 1 := by
  rw [C_coeff_eq_sum_eCoeff, sum_eq_single 0]
  · simp [eCoeff_zero_q]
  · intro b _ hb; simp [eCoeff_zero_q, hb]
  · intro h; simp at h

lemma C_coeff_ode_sum (d : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (q : ℚ) * C_coeff d q =
      ∑ i ∈ Icc 1 q, (i : ℚ) * ∑ n ∈ Icc 1 d, kCoeff i n * C_coeff (d - n) (q - i) := by
  rw [C_coeff_eq_sum_eCoeff, mul_sum]
  simp_rw [eCoeff_ode _ hq]
  have hswap : ∀ m, ∑ n ∈ Icc 1 m, ∑ i ∈ Icc 1 q, (i : ℚ) * kCoeff i n * eCoeff (m - n) (q - i) =
      ∑ i ∈ Icc 1 q, (i : ℚ) * ∑ n ∈ Icc 1 m, kCoeff i n * eCoeff (m - n) (q - i) := fun m => by
    rw [sum_comm]; apply sum_congr rfl; intro i _; rw [mul_sum]
    apply sum_congr rfl; intro n _; ring
  simp_rw [hswap]; rw [sum_comm]; apply sum_congr rfl; intro i _
  rw [← mul_sum]; congr 1
  simp_rw [C_coeff_eq_sum_eCoeff, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_sigma, mem_range, mem_Icc] at hp ⊢; omega
  · intro p₁ hp₁ p₂ hp₂ he
    simp only [mem_sigma, mem_range, mem_Icc] at hp₁ hp₂
    have hf : p₁.2 = p₂.2 := congrArg Sigma.fst he
    have hs : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by simpa using congrArg Sigma.snd he
    exact Sigma.ext (by omega) (heq_of_eq hf)
  · intro p hp; simp only [mem_sigma, mem_range, mem_Icc] at hp
    refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range, mem_Icc]; omega
    · exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · intro _ _; rfl

/-- Prefix sum `P_q(d) = ∑_{n=1}^d k_q(n) ∈ ℚ`. -/
noncomputable def Psum (q d : ℕ) : ℚ := ∑ n ∈ Icc 1 d, kCoeff q n

lemma Psum_nonneg (q d : ℕ) : 0 ≤ Psum q d := sum_nonneg fun n _ => kCoeff_nonneg q n

lemma C_coeff_one_eq (d : ℕ) : C_coeff d 1 = Psum 1 d := by
  have h := C_coeff_ode_sum d (q := 1) (by omega)
  simp only [Nat.cast_one, one_mul, Icc_self, sum_singleton, Nat.sub_self, C_coeff_zero_q,
    mul_one] at h; exact h

/-- Double prefix convolution `S₂(d) = ∑_{n=1}^d k₁(n) C_{d-n,1}`. -/
noncomputable def S2sum (d : ℕ) : ℚ :=
  ∑ n ∈ Icc 1 d, kCoeff 1 n * C_coeff (d - n) 1

lemma S2sum_nonneg (d : ℕ) : 0 ≤ S2sum d :=
  sum_nonneg fun n _ => mul_nonneg (kCoeff_nonneg 1 n) (by rw [C_coeff_one_eq]; exact Psum_nonneg 1 _)

lemma C_coeff_two_eq (d : ℕ) :
    C_coeff d 2 = Psum 2 d + (1 / 2 : ℚ) * S2sum d := by
  have h := C_coeff_ode_sum d (q := 2) (by omega)
  rw [show (Icc 1 2 : Finset ℕ) = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, show 2 - 1 = 1 by decide,
    Nat.sub_self, C_coeff_zero_q, mul_one] at h
  change (2 : ℚ) * C_coeff d 2 = S2sum d + 2 * Psum 2 d at h; linarith

lemma C_coeff_three_eq (d : ℕ) :
    C_coeff d 3 = Psum 3 d + (∑ n ∈ Icc 1 d, kCoeff 2 n * C_coeff (d - n) 1) +
      (1 / 6 : ℚ) * ∑ n ∈ Icc 1 d, kCoeff 1 n * S2sum (d - n) := by
  have h := C_coeff_ode_sum d (q := 3) (by omega)
  rw [show (Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide, sum_insert (by decide),
    sum_pair (by decide : (2 : ℕ) ≠ 3)] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, show 3 - 1 = 2 by decide,
    show 3 - 2 = 1 by decide, Nat.sub_self, C_coeff_zero_q, mul_one] at h
  have hswap : ∑ n ∈ Icc 1 d, kCoeff 1 n * Psum 2 (d - n) =
      ∑ n ∈ Icc 1 d, kCoeff 2 n * C_coeff (d - n) 1 := by
    simp_rw [Psum, C_coeff_one_eq, Psum, mul_sum, sum_sigma']
    refine sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_sigma, mem_Icc] at hp ⊢; omega
    · intro p₁ _ p₂ _ he
      exact Sigma.ext (by simpa using congrArg Sigma.snd he)
        (heq_of_eq (congrArg Sigma.fst he))
    · intro p hp; simp only [mem_sigma, mem_Icc] at hp
      exact ⟨⟨p.2, p.1⟩, by simp only [mem_sigma, mem_Icc]; omega, rfl⟩
    · intro _ _; dsimp; ring

  have h1 : ∑ n ∈ Icc 1 d, kCoeff 1 n * C_coeff (d - n) 2 =
      (∑ n ∈ Icc 1 d, kCoeff 2 n * C_coeff (d - n) 1) +
      (1 / 2 : ℚ) * ∑ n ∈ Icc 1 d, kCoeff 1 n * S2sum (d - n) := by
    rw [← hswap, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro n _; rw [C_coeff_two_eq]; ring
  rw [h1] at h
  unfold Psum; linarith

lemma Psum_eq_double {q d : ℕ} (hq : 1 ≤ q) :
    Psum q d = ∑ h ∈ Icc 1 (d / 2), (h.totient : ℚ) / (h : ℚ) ^ 2 *
      ∑ m ∈ Icc 2 (d / h), ((m : ℚ) ^ q / (m : ℚ) ^ 2) * elemSym q m := by
  unfold Psum; simp_rw [mul_sum]
  rw [sum_congr rfl (fun n hn => kCoeff_eq_h_sum hq (mem_Icc.1 hn).1), sum_sigma', sum_sigma']
  refine sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors] at hp ⊢
    have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hp.2.1.1
    have hp2pos : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hp.2.1.1 (by omega)
    exact ⟨⟨hp2pos, (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)⟩,
      hp.2.2, (Nat.le_div_iff_mul_le hp2pos).2 (by nlinarith)⟩
  · intro p₁ hp₁ p₂ hp₂ he
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst he
    have hq' : p₁.1 / p₁.2 = p₂.1 / p₂.2 := by simpa using congrArg Sigma.snd he
    have hm1 := Nat.mul_div_cancel' hp₁.2.1.1
    have hm2 := Nat.mul_div_cancel' hp₂.2.1.1
    exact Sigma.ext (by nlinarith) (heq_of_eq h2)
  · intro p hp
    simp only [mem_sigma, mem_Icc] at hp
    have hle : p.1 * p.2 ≤ d := by
      have := (Nat.le_div_iff_mul_le hp.1.1).1 hp.2.2; nlinarith
    refine ⟨⟨p.1 * p.2, p.1⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors]
      refine ⟨⟨by nlinarith, hle⟩, ⟨dvd_mul_right _ _, by nlinarith⟩, ?_⟩
      rw [Nat.mul_div_cancel_left _ hp.1.1]; exact hp.2.1
    · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left _ hp.1.1))
  · intro _ _; dsimp; ring

/-! ### 2. Elementary Telescoping, Harmonic Bounds & General Asymptotic -/

lemma sum_inv_sq_tail_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ r ∈ Icc (M + 1) N, ((r : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ := by
  have htel : ∀ n, M ≤ n →
      ∑ r ∈ Icc (M + 1) n, (((r - 1 : ℕ) : ℝ)⁻¹ - (r : ℝ)⁻¹) =
        (M : ℝ)⁻¹ - (n : ℝ)⁻¹ := fun n => by
    induction n with
    | zero => intro h; omega
    | succ m ihm =>
      intro hm
      by_cases hm0 : M + 1 ≤ m + 1
      · rw [Finset.sum_Icc_succ_top hm0, ihm (by omega), Nat.add_sub_cancel]; ring
      · have : M = m + 1 := by omega
        subst this; simp
  by_cases hMN : M ≤ N
  · calc ∑ r ∈ Icc (M + 1) N, ((r : ℝ) ^ 2)⁻¹
        ≤ ∑ r ∈ Icc (M + 1) N, (((r - 1 : ℕ) : ℝ)⁻¹ - (r : ℝ)⁻¹) := by
          apply sum_le_sum; intro r hr
          have hr' := (mem_Icc.1 hr).1
          have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
          have hrm : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
          rw [inv_sub_inv hrm.ne' hrp.ne', inv_eq_one_div,
            div_le_div_iff₀ (by positivity) (by positivity), hcast]; nlinarith
      _ = (M : ℝ)⁻¹ - (N : ℝ)⁻¹ := htel N hMN
      _ ≤ (M : ℝ)⁻¹ := by linarith [show (0 : ℝ) ≤ (N : ℝ)⁻¹ by positivity]
  · simp [show Icc (M + 1) N = ∅ by ext x; simp; omega]

lemma sum_inv_cube_tail_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ r ∈ Icc (M + 1) N, ((r : ℝ) ^ 3)⁻¹ ≤ (2 * (M : ℝ) ^ 2)⁻¹ := by
  have htel : ∀ n, M ≤ n →
      ∑ r ∈ Icc (M + 1) n, ((2 * ((r - 1 : ℕ) : ℝ) ^ 2)⁻¹ - (2 * (r : ℝ) ^ 2)⁻¹) =
        (2 * (M : ℝ) ^ 2)⁻¹ - (2 * (n : ℝ) ^ 2)⁻¹ := fun n => by
    induction n with
    | zero => intro h; omega
    | succ m ihm =>
      intro hm
      by_cases hm0 : M + 1 ≤ m + 1
      · rw [Finset.sum_Icc_succ_top hm0, ihm (by omega), Nat.add_sub_cancel]; ring
      · have : M = m + 1 := by omega
        subst this; simp
  by_cases hMN : M ≤ N
  · calc ∑ r ∈ Icc (M + 1) N, ((r : ℝ) ^ 3)⁻¹
        ≤ ∑ r ∈ Icc (M + 1) N, ((2 * ((r - 1 : ℕ) : ℝ) ^ 2)⁻¹ - (2 * (r : ℝ) ^ 2)⁻¹) := by
          apply sum_le_sum; intro r hr
          have hr' := (mem_Icc.1 hr).1
          have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
          have hrm : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
          have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
          rw [inv_sub_inv (by positivity) (by positivity), inv_eq_one_div,
            div_le_div_iff₀ (by positivity) (by positivity), hcast]; nlinarith
      _ = (2 * (M : ℝ) ^ 2)⁻¹ - (2 * (N : ℝ) ^ 2)⁻¹ := htel N hMN
      _ ≤ (2 * (M : ℝ) ^ 2)⁻¹ := by linarith [show (0 : ℝ) ≤ (2 * (N : ℝ) ^ 2)⁻¹ by positivity]
  · simp [show Icc (M + 1) N = ∅ by ext x; simp; omega]

lemma sum_inv_sq_le_two (N : ℕ) : ∑ r ∈ Icc 1 N, ((r : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · norm_num
  · rw [show Icc 1 N = insert 1 (Icc 2 N) by ext x; simp; omega, sum_insert (by simp)]
    have := sum_inv_sq_tail_le 1 N (by omega); norm_num at this ⊢; linarith

lemma harm_one_sub_le_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (harm 1 (b + 1) : ℝ) - (harm 1 (a + 1) : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
      have hap : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hkp hk1p)
        rw [Real.log_div hkp.ne' hk1p.ne'] at hlog
        rw [Real.log_div hk1p.ne' hkp.ne']
        have : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp [hk1p.ne']; ring
        linarith
      have hrec : (harm 1 (k + 2) : ℝ) = (harm 1 (k + 1) : ℝ) + (((k + 1 : ℕ) : ℝ))⁻¹ := by
        rw [harm_succ 1 (by omega)]; push_cast; ring
      have hlogadd : Real.log (((k + 1 : ℕ) : ℝ) / (a : ℝ)) =
          Real.log ((k : ℝ) / (a : ℝ)) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [← Real.log_mul (div_pos hkp hap).ne' (div_pos hk1p hkp).ne']
        congr 1; field_simp [hkp.ne', hap.ne']
      linarith [ih (by omega)]

lemma harm_one_sub_ge_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
      (harm 1 (b + 1) : ℝ) - (harm 1 (a + 1) : ℝ) := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
      have hk2p : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 2 by omega)
      have ha1p : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + 1 by omega)
      have hstep : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (((k + 1 : ℕ) : ℝ))⁻¹ := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk2p hk1p)
        have : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = (((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp [hk1p.ne']; ring
        linarith
      have hrec : (harm 1 (k + 2) : ℝ) = (harm 1 (k + 1) : ℝ) + (((k + 1 : ℕ) : ℝ))⁻¹ := by
        rw [harm_succ 1 (by omega)]; push_cast; ring
      have hlogadd : Real.log (((k + 2 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) =
          Real.log (((k + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) +
          Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_mul (div_pos hk1p ha1p).ne' (div_pos hk2p hk1p).ne']
        congr 1; field_simp [hk1p.ne', ha1p.ne']
      linarith [ih (by omega)]

lemma harm_one_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (harm 1 (n + 1) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  have h := harm_one_sub_le_log_div (a := 1) (b := n) (by omega) hn
  have h2 : (harm 1 2 : ℝ) = 1 := by unfold harm; norm_num
  simp only [h2, Nat.cast_one, div_one] at h; linarith

lemma harm_one_sub_log_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (harm 1 a : ℝ) - Real.log (a : ℝ) ≤ (harm 1 b : ℝ) - Real.log (b : ℝ) := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_refl _
    · have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
      have hrec : (harm 1 (k + 1) : ℝ) = (harm 1 k : ℝ) + (k : ℝ)⁻¹ := by
        rw [harm_succ 1 (by omega)]; push_cast; ring
      have hstep : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (k : ℝ)⁻¹ := by
        have := Real.log_le_sub_one_of_pos (div_pos hk1p hkp)
        have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (k : ℝ)⁻¹ := by
          push_cast; field_simp [hkp.ne']; ring
        linarith
      rw [Real.log_div hk1p.ne' hkp.ne'] at hstep; linarith [ih (by omega)]

lemma sum_harm_div_eq (M : ℕ) :
    2 * ∑ m ∈ Icc 2 M, harm 1 m / (m : ℚ) = (harm 1 (M + 1)) ^ 2 - harm 2 (M + 1) := by
  induction M with
  | zero => simp [harm_one]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [harm]
    · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), mul_add, ih,
        harm_succ 1 (by omega : 1 ≤ k + 1), harm_succ 2 (by omega : 1 ≤ k + 1)]
      simp only [pow_one, div_eq_mul_inv]; ring

lemma Psum_one_le_half_harm_cube (d : ℕ) :
    Psum 1 d ≤ (1 / 2 : ℚ) * (harm 1 (d / 2 + 1)) * (harm 1 (d + 1)) ^ 2 := by
  rw [Psum_eq_double (by omega : 1 ≤ 1)]
  calc ∑ h ∈ Icc 1 (d / 2), (h.totient : ℚ) / (h : ℚ) ^ 2 *
        ∑ m ∈ Icc 2 (d / h), ((m : ℚ) ^ 1 / (m : ℚ) ^ 2) * elemSym 1 m
      ≤ ∑ h ∈ Icc 1 (d / 2), (h : ℚ)⁻¹ * ((1 / 2 : ℚ) * (harm 1 (d + 1)) ^ 2) := by
        apply sum_le_sum; intro h hh
        have hh1 := (mem_Icc.1 hh).1
        have hhp : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.2 hh1
        have hphi : (h.totient : ℚ) / (h : ℚ) ^ 2 ≤ (h : ℚ)⁻¹ := by
          have ht : (h.totient : ℚ) ≤ (h : ℚ) := by exact_mod_cast Nat.totient_le h
          rw [div_le_iff₀ (by positivity)]; field_simp [hhp.ne']; linarith
        have hin : ∑ m ∈ Icc 2 (d / h), ((m : ℚ) ^ 1 / (m : ℚ) ^ 2) * elemSym 1 m ≤
            (1 / 2 : ℚ) * (harm 1 (d + 1)) ^ 2 := by
          rw [show ∑ m ∈ Icc 2 (d / h), ((m : ℚ) ^ 1 / (m : ℚ) ^ 2) * elemSym 1 m =
              ∑ m ∈ Icc 2 (d / h), harm 1 m / (m : ℚ) from sum_congr rfl fun m hm => by
            rw [elemSym_one]; field_simp [Nat.cast_ne_zero.2 (show m ≠ 0 by have := (mem_Icc.1 hm).1; omega)]]
          have h2 := sum_harm_div_eq (d / h)
          have hsq : (harm 1 (d / h + 1)) ^ 2 ≤ (harm 1 (d + 1)) ^ 2 :=
            pow_le_pow_left₀ (harm_nonneg 1 _)
              (harm_mono 1 (Nat.add_le_add_right (Nat.div_le_self d h) 1)) 2
          linarith [harm_nonneg 2 (d / h + 1)]
        exact mul_le_mul hphi hin
          (sum_nonneg fun m _ => mul_nonneg (by positivity) (elemSym_nonneg 1 m)) (by positivity)
    _ = (1 / 2 : ℚ) * harm 1 (d / 2 + 1) * (harm 1 (d + 1)) ^ 2 := by
        rw [← sum_mul]; unfold harm
        rw [show Ico 1 (d / 2 + 1) = Icc 1 (d / 2) by rfl]; simp only [pow_one]; ring

lemma Psum_ge_two_le {q d : ℕ} (hq : 2 ≤ q) :
    (Psum q d : ℝ) ≤ 2 * (d : ℝ) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q := by
  rw [Psum_eq_double (by omega : 1 ≤ q)]; push_cast
  have h1 : ∀ h ∈ Icc 1 (d / 2),
      (h.totient : ℝ) / (h : ℝ) ^ 2 *
        ∑ m ∈ Icc 2 (d / h), ((m : ℝ) ^ q / (m : ℝ) ^ 2) * (elemSym q m : ℝ) ≤
      ((h : ℝ) ^ 2)⁻¹ * ((d : ℝ) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q) := by
    intro h hh
    have hh1 := (mem_Icc.1 hh).1
    have hhp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hphi : (h.totient : ℝ) / (h : ℝ) ^ 2 ≤ (h : ℝ)⁻¹ := by
      have ht : (h.totient : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.totient_le h
      rw [div_le_iff₀ (by positivity)]; field_simp [hhp.ne']; linarith
    have hin : ∑ m ∈ Icc 2 (d / h), ((m : ℝ) ^ q / (m : ℝ) ^ 2) * (elemSym q m : ℝ) ≤
        ((d : ℝ) / (h : ℝ)) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q := by
      calc ∑ m ∈ Icc 2 (d / h), ((m : ℝ) ^ q / (m : ℝ) ^ 2) * (elemSym q m : ℝ)
          ≤ ∑ _m ∈ Icc 2 (d / h), ((d / h : ℕ) : ℝ) ^ (q - 2) * (harm 1 (d + 1) : ℝ) ^ q := by
            apply sum_le_sum; intro m hm
            have hm' := mem_Icc.1 hm
            have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
            rw [show (m : ℝ) ^ q / (m : ℝ) ^ 2 = (m : ℝ) ^ (q - 2) by
              have hq' : (m : ℝ) ^ q = (m : ℝ) ^ (q - 2) * (m : ℝ) ^ 2 := by
                rw [← pow_add, show q - 2 + 2 = q by omega]
              rw [hq', mul_div_cancel_right₀ _ (by positivity)]]
            have he1 : (elemSym q m : ℝ) ≤ (harm 1 m : ℝ) ^ q := by
              have hfr : ((q.factorial : ℕ) : ℝ) * (elemSym q m : ℝ) ≤ (harm 1 m : ℝ) ^ q := by
                exact_mod_cast factorial_mul_elemSym_le q m
              have h1f : (1 : ℝ) ≤ ((q.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos q
              have henn : (0 : ℝ) ≤ (elemSym q m : ℝ) := by exact_mod_cast elemSym_nonneg q m
              nlinarith
            have hhm : (harm 1 m : ℝ) ≤ (harm 1 (d + 1) : ℝ) := by
              have hle : m ≤ d + 1 := le_trans hm'.2 (le_trans (Nat.div_le_self d h) (Nat.le_succ d))
              exact_mod_cast harm_mono 1 hle
            have he2 : (harm 1 m : ℝ) ^ q ≤ (harm 1 (d + 1) : ℝ) ^ q :=
              pow_le_pow_left₀ (by exact_mod_cast harm_nonneg 1 m) hhm q
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm'.2) _)
              (le_trans he1 he2) (by exact_mod_cast elemSym_nonneg q m) (by positivity)
        _ = ((Icc 2 (d / h)).card : ℝ) * (((d / h : ℕ) : ℝ) ^ (q - 2) * (harm 1 (d + 1) : ℝ) ^ q) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((d / h : ℕ) : ℝ) * (((d / h : ℕ) : ℝ) ^ (q - 2) * (harm 1 (d + 1) : ℝ) ^ q) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show (Icc 2 (d / h)).card ≤ d / h by
                rw [Nat.card_Icc]; generalize d / h = t; omega))
              (mul_nonneg (by positivity) (pow_nonneg (by exact_mod_cast harm_nonneg 1 _) _))
        _ = ((d / h : ℕ) : ℝ) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q := by
            rw [show q - 1 = (q - 2) + 1 by omega, pow_succ]; ring
        _ ≤ ((d : ℝ) / (h : ℝ)) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) Nat.cast_div_le _)
              (pow_nonneg (by exact_mod_cast harm_nonneg 1 _) _)
    have hrnn : 0 ≤ (d : ℝ) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q :=
      mul_nonneg (by positivity) (pow_nonneg (by exact_mod_cast harm_nonneg 1 _) _)
    calc (h.totient : ℝ) / (h : ℝ) ^ 2 * _
        ≤ (h : ℝ)⁻¹ * (((d : ℝ) / (h : ℝ)) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q) :=
          mul_le_mul hphi hin (sum_nonneg fun m _ =>
            mul_nonneg (by positivity) (by exact_mod_cast elemSym_nonneg q m)) (by positivity)
      _ = ((h : ℝ) ^ q)⁻¹ * ((d : ℝ) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q) := by
          have hhq : (h : ℝ) ^ q = (h : ℝ) * (h : ℝ) ^ (q - 1) := by
            rw [← pow_succ', show q - 1 + 1 = q by omega]
          rw [div_pow, hhq]; field_simp [hhp.ne']
      _ ≤ ((h : ℝ) ^ 2)⁻¹ * ((d : ℝ) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q) :=
          mul_le_mul_of_nonneg_right
            (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hh1) hq)) hrnn
  have hrnn : 0 ≤ (d : ℝ) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q :=
    mul_nonneg (by positivity) (pow_nonneg (by exact_mod_cast harm_nonneg 1 _) _)
  calc ∑ h ∈ Icc 1 (d / 2), _
      ≤ ∑ h ∈ Icc 1 (d / 2), ((h : ℝ) ^ 2)⁻¹ * ((d : ℝ) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q) :=
        sum_le_sum h1
    _ = (∑ h ∈ Icc 1 (d / 2), ((h : ℝ) ^ 2)⁻¹) * ((d : ℝ) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q) := by
        rw [← sum_mul]
    _ ≤ 2 * ((d : ℝ) ^ (q - 1) * (harm 1 (d + 1) : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_right (sum_inv_sq_le_two (d / 2)) hrnn
    _ = _ := by ring

lemma log_pow_div_self_le (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ k ≤ M * x := by
  refine ⟨((k + 1 : ℕ) : ℝ) ^ k, by positivity, fun x hx => ?_⟩
  have hxp : 0 < x := by linarith
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hbase : Real.log x ≤ ((k + 1 : ℕ) : ℝ) * x ^ (((k + 1 : ℕ) : ℝ)⁻¹) := by
    have hr := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxp (((k + 1 : ℕ) : ℝ)⁻¹))
    rw [Real.log_rpow hxp] at hr
    have hmul := mul_le_mul_of_nonneg_left hr hk1.le
    rw [← mul_assoc, mul_inv_cancel₀ hk1.ne', one_mul] at hmul; linarith
  calc (Real.log x) ^ k
      ≤ (((k + 1 : ℕ) : ℝ) * x ^ (((k + 1 : ℕ) : ℝ)⁻¹)) ^ k :=
        pow_le_pow_left₀ (Real.log_nonneg hx) hbase k
    _ = ((k + 1 : ℕ) : ℝ) ^ k * x ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxp.le, inv_mul_eq_div]
    _ ≤ ((k + 1 : ℕ) : ℝ) ^ k * x ^ (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
          (by rw [div_le_one hk1]; push_cast; linarith)) (by positivity)
    _ = ((k + 1 : ℕ) : ℝ) ^ k * x := by rw [Real.rpow_one]

lemma log_three_gt_one : (1 : ℝ) < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).2 (lt_trans Real.exp_one_lt_d9 (by norm_num))

lemma C_coeff_asymp_bound :
    ∀ q : ℕ, 1 ≤ q → ∃ B : ℝ, 0 < B ∧ ∀ d : ℕ, 3 ≤ d →
      (C_coeff d q : ℝ) ≤ B * (d : ℝ) ^ (q - 1) * (Real.log (d : ℝ)) ^ (max q 3) := by
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq
    have hH_le : ∀ d : ℕ, 3 ≤ d → (harm 1 (d + 1) : ℝ) ≤ 2 * Real.log (d : ℝ) := fun d hd => by
      have h1 := harm_one_le_one_add_log (show 1 ≤ d by omega)
      have hl : (1 : ℝ) ≤ Real.log (d : ℝ) :=
        le_trans log_three_gt_one.le (Real.log_le_log (by norm_num) (by exact_mod_cast hd))
      linarith
    rcases eq_or_ne q 1 with rfl | hq1
    · refine ⟨4, by norm_num, fun d hd => ?_⟩
      have hp : (C_coeff d 1 : ℝ) ≤ (1 / 2 : ℝ) * (harm 1 (d / 2 + 1) : ℝ) * (harm 1 (d + 1) : ℝ) ^ 2 := by
        rw [C_coeff_one_eq]
        have hq' := Rat.cast_le (K := ℝ).2 (Psum_one_le_half_harm_cube d)
        push_cast at hq'; exact hq'
      have hm : (harm 1 (d / 2 + 1) : ℝ) ≤ (harm 1 (d + 1) : ℝ) := by
        exact_mod_cast harm_mono 1 (Nat.add_le_add_right (Nat.div_le_self d 2) 1)
      have h3 : (harm 1 (d + 1) : ℝ) ^ 3 ≤ (2 * Real.log (d : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by exact_mod_cast harm_nonneg 1 _) (hH_le d hd) 3
      simp only [Nat.sub_self, pow_zero, mul_one, show max 1 3 = 3 by decide]
      nlinarith [show (0 : ℝ) ≤ (harm 1 (d + 1) : ℝ) ^ 2 by positivity]
    · have hq2 : 2 ≤ q := by omega
      obtain ⟨M6, hM6pos, hM6⟩ := log_pow_div_self_le 6
      obtain ⟨M3, hM3pos, hM3⟩ := log_pow_div_self_le 3
      choose Bfn hBpos hBbound using fun (r : ℕ) (hr : r < q) (hr1 : 1 ≤ r) => ih r hr hr1
      let termB : ℕ → ℝ := fun i =>
        if h : i = 1 then
          (if q = 2 then 16 * M6
           else if h3 : 3 ≤ q then 4 * Bfn (q - 1) (by omega) (by omega) * M3 else 0)
        else if hi : i = q - 1 then 2 * 2 ^ i * 4 * M3
        else if hr : 1 ≤ q - i ∧ q - i < q then 2 * 2 ^ i * Bfn (q - i) hr.2 hr.1 else 0
      let Btot : ℝ := 2 * 2 ^ q + ∑ i ∈ Icc 1 (q - 1), termB i
      refine ⟨Btot + 1, ?_, fun d hd => ?_⟩
      · have hsnn : 0 ≤ ∑ i ∈ Icc 1 (q - 1), termB i := sum_nonneg fun i _ => by
          dsimp only [termB]; split_ifs with h1 h2 h3 hi hr
          · positivity
          · have := hBpos (q - 1) (by omega) (by omega); positivity
          · norm_num
          · positivity
          · have := hBpos (q - i) hr.2 hr.1; positivity
          · norm_num
        dsimp only [Btot]; linarith [show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ q by positivity]
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        have hdp : (0 : ℝ) < (d : ℝ) := by linarith
        have hL1 : (1 : ℝ) ≤ Real.log (d : ℝ) :=
          le_trans log_three_gt_one.le (Real.log_le_log (by norm_num) (by exact_mod_cast hd))
        have hCnn_all : ∀ s r, 0 ≤ (C_coeff s r : ℝ) := fun s r => by
          rw [C_coeff_eq_sum_eCoeff]; push_cast
          exact sum_nonneg fun n _ => by exact_mod_cast eCoeff_nonneg n r
        have hode : (q : ℝ) * (C_coeff d q : ℝ) =
            ∑ i ∈ Icc 1 q, (i : ℝ) * ∑ n ∈ Icc 1 d, (kCoeff i n : ℝ) * (C_coeff (d - n) (q - i) : ℝ) := by
          exact_mod_cast C_coeff_ode_sum d (by omega)
        have hC_le : (C_coeff d q : ℝ) ≤ ∑ i ∈ Icc 1 q, (Psum i d : ℝ) * (C_coeff d (q - i) : ℝ) := by
          apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < q by omega) : (0 : ℝ) < q)
          rw [hode, mul_sum]; apply sum_le_sum; intro i hi
          have hsum_le : ∑ n ∈ Icc 1 d, (kCoeff i n : ℝ) * (C_coeff (d - n) (q - i) : ℝ) ≤
              (Psum i d : ℝ) * (C_coeff d (q - i) : ℝ) := by
            unfold Psum; push_cast; rw [sum_mul]; apply sum_le_sum; intro n _
            exact mul_le_mul_of_nonneg_left
              (by exact_mod_cast C_coeff_mono_d (Nat.sub_le d n) (q - i))
              (by exact_mod_cast kCoeff_nonneg i n)
          exact le_trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
            (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.1 hi).2)
              (mul_nonneg (by exact_mod_cast Psum_nonneg i d) (hCnn_all d (q - i))))
        have hsplit : ∑ i ∈ Icc 1 q, (Psum i d : ℝ) * (C_coeff d (q - i) : ℝ) =
            (∑ i ∈ Icc 1 (q - 1), (Psum i d : ℝ) * (C_coeff d (q - i) : ℝ)) + (Psum q d : ℝ) := by
          rw [show q = (q - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ q - 1 + 1)]
          simp [C_coeff_zero_q]
        have hP1 : (Psum 1 d : ℝ) ≤ 4 * (Real.log (d : ℝ)) ^ 3 := by
          have hp : (Psum 1 d : ℝ) ≤ (1 / 2 : ℝ) * (harm 1 (d / 2 + 1) : ℝ) * (harm 1 (d + 1) : ℝ) ^ 2 := by
            have hq' := Rat.cast_le (K := ℝ).2 (Psum_one_le_half_harm_cube d)
            push_cast at hq'; exact hq'
          have hm : (harm 1 (d / 2 + 1) : ℝ) ≤ (harm 1 (d + 1) : ℝ) := by
            exact_mod_cast harm_mono 1 (Nat.add_le_add_right (Nat.div_le_self d 2) 1)
          have h3 : (harm 1 (d + 1) : ℝ) ^ 3 ≤ (2 * Real.log (d : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by exact_mod_cast harm_nonneg 1 _) (hH_le d hd) 3
          nlinarith [show (0 : ℝ) ≤ (harm 1 (d + 1) : ℝ) ^ 2 by positivity]
        have hPq : ∀ i, 2 ≤ i → (Psum i d : ℝ) ≤ 2 * 2 ^ i * (d : ℝ) ^ (i - 1) * (Real.log (d : ℝ)) ^ i :=
          fun i hi2 => by
            have hpow : (harm 1 (d + 1) : ℝ) ^ i ≤ (2 : ℝ) ^ i * (Real.log (d : ℝ)) ^ i := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by exact_mod_cast harm_nonneg 1 _) (hH_le d hd) i
            calc (Psum i d : ℝ) ≤ 2 * (d : ℝ) ^ (i - 1) * (harm 1 (d + 1) : ℝ) ^ i := Psum_ge_two_le hi2
              _ ≤ 2 * (d : ℝ) ^ (i - 1) * (2 ^ i * (Real.log (d : ℝ)) ^ i) :=
                  mul_le_mul_of_nonneg_left hpow (by positivity)
              _ = _ := by ring
        have htop : (Psum q d : ℝ) ≤ 2 * 2 ^ q * (d : ℝ) ^ (q - 1) * (Real.log (d : ℝ)) ^ max q 3 :=
          le_trans (hPq q hq2)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_left q 3)) (by positivity))
        have hmid : ∑ i ∈ Icc 1 (q - 1), (Psum i d : ℝ) * (C_coeff d (q - i) : ℝ) ≤
            (∑ i ∈ Icc 1 (q - 1), termB i) * ((d : ℝ) ^ (q - 1) * (Real.log (d : ℝ)) ^ max q 3) := by
          rw [sum_mul]; apply sum_le_sum; intro i hi
          have hi' := mem_Icc.1 hi
          dsimp only [termB]; split_ifs with h1 h2 h3 hi2 hr
          · subst h1; subst h2
            simp only [show 2 - 1 = 1 by decide, pow_one, show max 2 3 = 3 by decide, C_coeff_one_eq]
            have h6 := hM6 (d : ℝ) hd1
            have hL3 : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ 3 := one_le_pow₀ hL1
            have hsq : (Psum 1 d : ℝ) * (Psum 1 d : ℝ) ≤ 16 * (Real.log (d : ℝ)) ^ 6 := by
              nlinarith [show (0 : ℝ) ≤ (Psum 1 d : ℝ) by exact_mod_cast Psum_nonneg 1 d]
            nlinarith [mul_pos hM6pos hdp]
          · subst h1
            have hB := hBbound (q - 1) (by omega) (by omega) d hd
            have hBp := hBpos (q - 1) (by omega) (by omega)
            have hpowD : (d : ℝ) ^ (q - 1 - 1) * (d : ℝ) = (d : ℝ) ^ (q - 1) := by
              rw [← pow_succ, show q - 1 - 1 + 1 = q - 1 by omega]
            calc (Psum 1 d : ℝ) * (C_coeff d (q - 1) : ℝ)
                ≤ (4 * (Real.log (d : ℝ)) ^ 3) *
                  (Bfn (q - 1) (by omega) (by omega) * (d : ℝ) ^ (q - 1 - 1) *
                    (Real.log (d : ℝ)) ^ max (q - 1) 3) :=
                  mul_le_mul hP1 hB (hCnn_all d _) (by positivity)
              _ = 4 * Bfn (q - 1) (by omega) (by omega) *
                  ((Real.log (d : ℝ)) ^ 3 * (d : ℝ) ^ (q - 1 - 1) *
                    (Real.log (d : ℝ)) ^ max (q - 1) 3) := by ring
              _ ≤ 4 * Bfn (q - 1) (by omega) (by omega) *
                  ((M3 * (d : ℝ)) * (d : ℝ) ^ (q - 1 - 1) * (Real.log (d : ℝ)) ^ max q 3) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul
                    (mul_le_mul_of_nonneg_right (hM3 (d : ℝ) hd1) (by positivity))
                    (pow_le_pow_right₀ hL1 (by omega)) (by positivity) (by positivity)) (by positivity)
              _ = _ := by
                  rw [show M3 * (d : ℝ) * (d : ℝ) ^ (q - 1 - 1) * (Real.log (d : ℝ)) ^ max q 3 =
                    M3 * ((d : ℝ) ^ (q - 1 - 1) * (d : ℝ)) * (Real.log (d : ℝ)) ^ max q 3 by ring, hpowD]
                  ring
          · omega
          · rw [show q - i = 1 by omega, C_coeff_one_eq]
            have hpowD : (d : ℝ) ^ (i - 1) * (d : ℝ) = (d : ℝ) ^ (q - 1) := by
              rw [← pow_succ, show i - 1 + 1 = q - 1 by omega]
            calc (Psum i d : ℝ) * (Psum 1 d : ℝ)
                ≤ (2 * 2 ^ i * (d : ℝ) ^ (i - 1) * (Real.log (d : ℝ)) ^ i) *
                  (4 * (Real.log (d : ℝ)) ^ 3) :=
                  mul_le_mul (hPq i (by omega)) hP1 (by exact_mod_cast Psum_nonneg 1 d) (by positivity)
              _ = 2 * 2 ^ i * 4 * ((Real.log (d : ℝ)) ^ 3 * (d : ℝ) ^ (i - 1) * (Real.log (d : ℝ)) ^ i) := by ring
              _ ≤ 2 * 2 ^ i * 4 * ((M3 * (d : ℝ)) * (d : ℝ) ^ (i - 1) * (Real.log (d : ℝ)) ^ max q 3) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul
                    (mul_le_mul_of_nonneg_right (hM3 (d : ℝ) hd1) (by positivity))
                    (pow_le_pow_right₀ hL1 (by omega)) (by positivity) (by positivity)) (by positivity)
              _ = _ := by
                  rw [show M3 * (d : ℝ) * (d : ℝ) ^ (i - 1) * (Real.log (d : ℝ)) ^ max q 3 =
                    M3 * ((d : ℝ) ^ (i - 1) * (d : ℝ)) * (Real.log (d : ℝ)) ^ max q 3 by ring, hpowD]
                  ring
          · have hB := hBbound (q - i) hr.2 hr.1 d hd
            have hBp := hBpos (q - i) hr.2 hr.1
            have hpowL : (Real.log (d : ℝ)) ^ i * (Real.log (d : ℝ)) ^ max (q - i) 3 ≤
                (Real.log (d : ℝ)) ^ max q 3 * (d : ℝ) := by
              by_cases hqm : 3 ≤ q - i
              · rw [show max (q - i) 3 = q - i by omega, ← pow_add, show i + (q - i) = q by omega]
                exact le_trans (pow_le_pow_right₀ hL1 (le_max_left q 3))
                  (le_mul_of_one_le_right (by positivity) hd1)
              · rw [show q - i = 2 by omega, show max 2 3 = 3 by decide, ← pow_add,
                  show i + 3 = q + 1 by omega, pow_succ]
                exact mul_le_mul (pow_le_pow_right₀ hL1 (le_max_left q 3))
                  (le_trans (Real.log_le_sub_one_of_pos hdp) (by linarith)) (by linarith) (by positivity)
            have hpowD' : (d : ℝ) ^ (i - 1) * (d : ℝ) ^ (q - i - 1) * (d : ℝ) = (d : ℝ) ^ (q - 1) := by
              rw [← pow_add, ← pow_succ, show i - 1 + (q - i - 1) + 1 = q - 1 by omega]
            calc (Psum i d : ℝ) * (C_coeff d (q - i) : ℝ)
                ≤ (2 * 2 ^ i * (d : ℝ) ^ (i - 1) * (Real.log (d : ℝ)) ^ i) *
                  (Bfn (q - i) hr.2 hr.1 * (d : ℝ) ^ (q - i - 1) *
                    (Real.log (d : ℝ)) ^ max (q - i) 3) :=
                  mul_le_mul (hPq i (by omega)) hB (hCnn_all d _) (by positivity)
              _ = 2 * 2 ^ i * Bfn (q - i) hr.2 hr.1 *
                  ((d : ℝ) ^ (i - 1) * (d : ℝ) ^ (q - i - 1) *
                    ((Real.log (d : ℝ)) ^ i * (Real.log (d : ℝ)) ^ max (q - i) 3)) := by ring
              _ ≤ 2 * 2 ^ i * Bfn (q - i) hr.2 hr.1 *
                  ((d : ℝ) ^ (i - 1) * (d : ℝ) ^ (q - i - 1) *
                    ((Real.log (d : ℝ)) ^ max q 3 * (d : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowL (by positivity)) (by positivity)
              _ = _ := by
                  rw [show (d : ℝ) ^ (i - 1) * (d : ℝ) ^ (q - i - 1) *
                    ((Real.log (d : ℝ)) ^ max q 3 * (d : ℝ)) =
                    ((d : ℝ) ^ (i - 1) * (d : ℝ) ^ (q - i - 1) * (d : ℝ)) *
                    (Real.log (d : ℝ)) ^ max q 3 by ring, hpowD']
          · omega
        have hpos_rhs : 0 ≤ (d : ℝ) ^ (q - 1) * (Real.log (d : ℝ)) ^ max q 3 := by positivity
        dsimp only [Btot]; linarith [hC_le, hsplit, htop, hmid]

private lemma choose_pred_diff_le (j d : ℕ) (hd : j + 1 ≤ d) :
    |(Nat.choose (d - 1) j : ℝ) - (d : ℝ) ^ j / (j.factorial : ℝ)| ≤
      (j : ℝ) ^ 2 * (d : ℝ) ^ (j - 1) := by
  have hdesc : ∀ k : ℕ, k ≤ d - 1 →
      ((d - 1).descFactorial k : ℝ) ≤ (d : ℝ) ^ k ∧
      (d : ℝ) ^ k - ((d - 1).descFactorial k : ℝ) ≤ (k : ℝ) ^ 2 * (d : ℝ) ^ (k - 1) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; obtain ⟨h1, h2⟩ := ih (by omega)
      rw [Nat.descFactorial_succ, Nat.cast_mul,
        show ((d - 1 - k : ℕ) : ℝ) = (d : ℝ) - ((k + 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
      have hd_ge : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show k + 1 ≤ d by omega)
      have hdn : (0 : ℝ) ≤ ((d - 1).descFactorial k : ℝ) := by positivity
      constructor
      · rw [pow_succ]; nlinarith
      · rw [pow_succ, show k + 1 - 1 = k by omega]
        cases k with
        | zero => simp
        | succ m =>
          have hpow : (d : ℝ) ^ m * (d : ℝ) = (d : ℝ) ^ (m + 1) := by rw [pow_succ]
          push_cast at h2 ⊢; nlinarith
  obtain ⟨h1, h2⟩ := hdesc j (by omega)
  have hch : (Nat.choose (d - 1) j : ℝ) = ((d - 1).descFactorial j : ℝ) / (j.factorial : ℝ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))]
    exact_mod_cast (mul_comm (j.factorial) ((d - 1).choose j) ▸
      (Nat.descFactorial_eq_factorial_mul_choose (d - 1) j).symm)
  rw [hch, ← sub_div, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
    ← neg_div, neg_sub]
  exact le_trans (div_le_self (by linarith) (by exact_mod_cast Nat.factorial_pos j)) h2

/-- **Clause 6 of `MainTheorem2Statement`:**
    `a_{d,j} = ((-1)^j / j!) d^j + O_j(d^{j-1} (log d)^{max(j, 3)})` for every `j ≥ 1`. -/
theorem a_coeff_asymptotic :
    ∀ j : ℕ, 1 ≤ j → ∃ (C : ℝ) (D : ℕ), 0 < C ∧ 2 ≤ D ∧
      ∀ d : ℕ, D ≤ d →
        |(a_coeff d j : ℝ) - (-1 : ℝ) ^ j / (Nat.factorial j : ℝ) * (d : ℝ) ^ j| ≤
          C * (d : ℝ) ^ (j - 1) * (Real.log (d : ℝ)) ^ (max j 3) := by
  intro j hj
  choose Bfn hBpos hBbound using fun (q : ℕ) (hq : 1 ≤ q) => C_coeff_asymp_bound q hq
  let C : ℝ := (j : ℝ) ^ 2 + ∑ q ∈ Icc 1 j, (2 : ℝ) ^ q *
    (if hq : 1 ≤ q then Bfn q hq else 0)
  refine ⟨C, max 3 (j + 1), ?_, le_trans (by decide) (le_max_left _ _), fun d hd => ?_⟩
  · have hsnn : 0 ≤ ∑ q ∈ Icc 1 j, (2 : ℝ) ^ q * (if hq : 1 ≤ q then Bfn q hq else 0) :=
      sum_nonneg fun q _ => mul_nonneg (by positivity)
        (by split_ifs with hq; exact (hBpos q hq).le; norm_num)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ j ^ 2 by nlinarith)
    dsimp only [C]; linarith
  · have hd3 : 3 ≤ d := le_trans (le_max_left _ _) hd
    have hdj : j + 1 ≤ d := le_trans (le_max_right _ _) hd
    have hL1 : (1 : ℝ) ≤ Real.log (d : ℝ) :=
      le_trans log_three_gt_one.le (Real.log_le_log (by norm_num) (by exact_mod_cast hd3))
    have ha_split : (a_coeff d j : ℝ) =
        (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) +
        ∑ q ∈ Icc 1 j, (-1 : ℝ) ^ (j - q) * (Nat.choose (d - 1 - q) (j - q) : ℝ) *
          (2 : ℝ) ^ q * (C_coeff d q : ℝ) := by
      unfold a_coeff; push_cast
      rw [show range (j + 1) = insert 0 (Icc 1 j) by ext x; simp; omega, sum_insert (by simp)]
      simp [C_coeff_zero_q]
    rw [ha_split, show (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) + _ -
        (-1 : ℝ) ^ j / (j.factorial : ℝ) * (d : ℝ) ^ j =
        (-1 : ℝ) ^ j * ((Nat.choose (d - 1) j : ℝ) - (d : ℝ) ^ j / (j.factorial : ℝ)) +
        ∑ q ∈ Icc 1 j, (-1 : ℝ) ^ (j - q) * (Nat.choose (d - 1 - q) (j - q) : ℝ) *
          (2 : ℝ) ^ q * (C_coeff d q : ℝ) by ring]
    have hlead : |(-1 : ℝ) ^ j * ((Nat.choose (d - 1) j : ℝ) - (d : ℝ) ^ j / (j.factorial : ℝ))| ≤
        (j : ℝ) ^ 2 * (d : ℝ) ^ (j - 1) * (Real.log (d : ℝ)) ^ max j 3 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact le_trans (choose_pred_diff_le j d hdj)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1))
    have htail : |∑ q ∈ Icc 1 j, (-1 : ℝ) ^ (j - q) * (Nat.choose (d - 1 - q) (j - q) : ℝ) *
        (2 : ℝ) ^ q * (C_coeff d q : ℝ)| ≤
        (∑ q ∈ Icc 1 j, (2 : ℝ) ^ q * (if hq : 1 ≤ q then Bfn q hq else 0)) *
          ((d : ℝ) ^ (j - 1) * (Real.log (d : ℝ)) ^ max j 3) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [sum_mul]; apply sum_le_sum; intro q hq
      have hq' := mem_Icc.1 hq
      rw [dite_eq_left hq'.1]
      have hCnn : 0 ≤ (C_coeff d q : ℝ) := by
        rw [C_coeff_eq_sum_eCoeff]; push_cast
        exact sum_nonneg fun n _ => by exact_mod_cast eCoeff_nonneg n _
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.choose (d - 1 - q) (j - q) : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ q), abs_of_nonneg hCnn]
      have hch_le : (Nat.choose (d - 1 - q) (j - q) : ℝ) ≤ (d : ℝ) ^ (j - q) := by
        have h1 : (d - 1 - q).choose (j - q) ≤ (d - 1 - q).descFactorial (j - q) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
        exact_mod_cast le_trans (le_trans h1 (Nat.descFactorial_le_pow _ _))
          (Nat.pow_le_pow_left (by omega) _)
      have hpowD : (d : ℝ) ^ (j - q) * (d : ℝ) ^ (q - 1) = (d : ℝ) ^ (j - 1) := by
        rw [← pow_add, show j - q + (q - 1) = j - 1 by omega]
      have hBp := (hBpos q hq'.1).le
      calc (Nat.choose (d - 1 - q) (j - q) : ℝ) * (2 : ℝ) ^ q * (C_coeff d q : ℝ)
          ≤ (d : ℝ) ^ (j - q) * (2 : ℝ) ^ q *
            (Bfn q hq'.1 * (d : ℝ) ^ (q - 1) * (Real.log (d : ℝ)) ^ max q 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hch_le (by positivity))
              (hBbound q hq'.1 d hd3) hCnn (by positivity)
        _ = (2 : ℝ) ^ q * Bfn q hq'.1 *
            (((d : ℝ) ^ (j - q) * (d : ℝ) ^ (q - 1)) * (Real.log (d : ℝ)) ^ max q 3) := by ring
        _ ≤ (2 : ℝ) ^ q * Bfn q hq'.1 *
            ((d : ℝ) ^ (j - 1) * (Real.log (d : ℝ)) ^ max j 3) := by
            rw [hpowD]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by positivity))
              (by positivity)
    exact le_trans (abs_add_le _ _) (by dsimp only [C]; linarith [hlead, htail])

/-- **Clause 7 of `MainTheorem2Statement`:** Every odd coordinate `a_{d, 2k+1}` is
    eventually strictly negative. -/
theorem a_coeff_odd_eventually_neg :
    ∀ k : ℕ, ∃ D : ℕ, ∀ d : ℕ, D ≤ d → a_coeff d (2 * k + 1) < 0 := by
  intro k
  set j := 2 * k + 1
  obtain ⟨C, D₀, hCpos, _, hasym⟩ := a_coeff_asymptotic j (by omega)
  set p := max j 3
  obtain ⟨M, hMpos, hM⟩ := log_pow_div_self_le (2 * p)
  set K : ℝ := C * (j.factorial : ℝ) * Real.sqrt M
  obtain ⟨N, hN⟩ := exists_nat_gt (K ^ 2)
  refine ⟨max D₀ (max N 2), fun d hd => ?_⟩
  have hd0 : D₀ ≤ d := le_trans (le_max_left _ _) hd
  have hdN : N ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hdp : (0 : ℝ) < (d : ℝ) := by linarith
  have hbd := hasym d hd0
  rw [show (-1 : ℝ) ^ j = -1 by
    change (-1 : ℝ) ^ (2 * k + 1) = -1; rw [pow_succ, pow_mul]; norm_num] at hbd
  have hub : (a_coeff d j : ℝ) ≤
      -(1 / (j.factorial : ℝ)) * (d : ℝ) ^ j +
      C * (d : ℝ) ^ (j - 1) * (Real.log (d : ℝ)) ^ p := by
    have h1 := (abs_le.1 hbd).2; rw [neg_div] at h1; linarith
  have hLp : (Real.log (d : ℝ)) ^ p ≤ Real.sqrt M * Real.sqrt (d : ℝ) := by
    have hsq : ((Real.log (d : ℝ)) ^ p) ^ 2 ≤ (Real.sqrt M * Real.sqrt (d : ℝ)) ^ 2 := by
      rw [← pow_mul, mul_comm p 2, mul_pow, Real.sq_sqrt hMpos.le, Real.sq_sqrt hdp.le]
      exact hM (d : ℝ) hd1
    nlinarith [pow_nonneg (Real.log_nonneg hd1) p,
      mul_nonneg (Real.sqrt_nonneg M) (Real.sqrt_nonneg (d : ℝ))]
  have hKd : K < Real.sqrt (d : ℝ) := by
    have h1 : K ^ 2 < (d : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hdN)
    nlinarith [Real.sq_sqrt hdp.le, Real.sqrt_nonneg (d : ℝ), show 0 ≤ K by positivity]
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hstrict : C * (Real.log (d : ℝ)) ^ p < (1 / (j.factorial : ℝ)) * (d : ℝ) := by
    have h2 : K * Real.sqrt (d : ℝ) < Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
      mul_lt_mul_of_pos_right hKd (Real.sqrt_pos.2 hdp)
    rw [Real.mul_self_sqrt hdp.le] at h2
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hfac_pos]
    have h3 : C * (j.factorial : ℝ) * (Real.log (d : ℝ)) ^ p ≤
        C * (j.factorial : ℝ) * (Real.sqrt M * Real.sqrt (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hLp (mul_pos hCpos hfac_pos).le
    dsimp only [K] at h2; linarith
  have hnegR : (a_coeff d j : ℝ) < 0 := by
    have hm := mul_lt_mul_of_pos_left hstrict (pow_pos hdp (j - 1))
    rw [show (d : ℝ) ^ j = (d : ℝ) ^ (j - 1) * (d : ℝ) by
      rw [← pow_succ, show j - 1 + 1 = j by omega]] at hub
    linarith
  exact_mod_cast hnegR

/-- **Clause 8 of `MainTheorem2Statement`:** No finite subset `{E_{d,c}^{(r)} : 2 ≤ r ≤ R}`
    of adjacent differences generates `H_d(t)` for all `d`. -/
theorem finite_repair_family_insufficient :
    ∀ (R : ℕ) (c : ℝ), 0 ≤ c →
      ∃ d : ℕ, R + 3 ≤ d ∧ ¬ InNonnegCone (finiteRepairFamily d R c) (HPoly d) := by
  intro R c _
  obtain ⟨D, hD⟩ := a_coeff_odd_eventually_neg R
  exact ⟨max D (2 * R + 3), by omega,
    not_in_finiteRepairFamily_of_neg (j := 2 * R + 1) (by omega) (by omega) (by omega)
      (hD _ (le_max_left _ _))⟩

end Permutahedra132213.SingleRepairDisproof
