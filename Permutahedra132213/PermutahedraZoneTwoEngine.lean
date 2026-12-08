import Permutahedra132213.PermutahedraZoneTwoBounds
import Permutahedra132213.PermutahedraFiniteCertCDQ

/-!
# Upper-Zone (`d ≥ 230`, `3/2 < x ≤ 31/2`) Dyadic Certificate Engine

Provides the pure-`Nat` dyadic verifier `checkZ2Cert` (scale `ONE_D = 2 ^ 30`, truncation
`n_ex = 60`, small-index split `k₁ = 20`, split characteristic-function cutoff `u_split = π / 4`)
together with its supporting dyadic constants and helper bounds (unconditional interval
soundness `zone2_interval_sound` follows in `PermutahedraZoneTwoSound.lean`).

All `arXiv:2609.06096v2` theorem/conjecture citations follow the flat rendered-PDF numbering.
-/

namespace Permutahedra132213.ZoneTwo

open Finset Polynomial
open Permutahedra132213.LowerTailAndBook
open Permutahedra132213.SingleRepairDisproof
open Permutahedra132213.FiniteCert

/-! ### 1. Universal Dyadic Constants (`ONE_D = 2 ^ 30`) and Precomputed Tables (`n ≤ 60`) -/

def z2CgHi : ℕ := 439662500
def z2AlphaLo : ℕ := 314490000
def z2Cp1Hi : ℕ := 214182000
def z2Cup1Hi : ℕ := 1111725000
def z2Sq2Hi : ℕ := 1518500250
def z2Sq3Hi : ℕ := 1859775394
def z2Sq8Hi : ℕ := 3037000500
def z2Sq32Hi : ℕ := 6074001000
def z2Log64Hi : ℕ := 4465569000
def z2Log256Hi : ℕ := 5954092000
def z2R25_61 : ℕ := 2899110823
def z2R15_61 : ℕ := 1948582688
def z2R25_115 : ℕ := 1731153030
def z2R25_172 : ℕ := 1462554372
def z2R25_210 : ℕ := 1378999497
def z2Isq20 : ℕ := 240095971
def z2Isq57 : ℕ := 142220579
def z2Isq60 : ℕ := 138619474
def z2Isq61 : ℕ := 137478554
def z2Isq115 : ℕ := 100126942
def z2Isq172 : ℕ := 81872047
def z2Isq210 : ℕ := 74095226
def z2Isq229 : ℕ := 70954857
def z2Z4Sum : ℕ := 752862354

def sqTab60 : List ℕ := [
  0, 1073741824, 1518500249, 1859775393, 2147483648, 2400959708, 2630119584, 2840853838, 3037000499, 3221225472,
  3395469782, 3561198751, 3719550786, 3871431203, 4017574027, 4158584202, 4294967296, 4427150954, 4555500749, 4680332102,
  4801919417, 4920503185, 5036295573, 5149484887, 5260239168, 5368709120, 5475030513, 5579326180, 5681707677, 5782276682,
  5881126179, 5978341462, 6074000999, 6168177174, 6260936923, 6352342297, 6442450944, 6531316534, 6618989135, 6705515541,
  6790939565, 6875302297, 6958642338, 7040996001, 7122397503, 7202879126, 7282471367, 7361203075, 7439101573, 7516192768,
  7592501249, 7668050386, 7742862406, 7816958471, 7890358752, 7963082490, 8035148054, 8106572997, 8177374105, 8247567445,
  8317168404
]

def phiTab60 : List ℕ := [
  0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8,
  8, 16, 6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12, 28, 8, 30,
  16, 20, 16, 24, 12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46,
  16, 42, 20, 32, 24, 52, 18, 40, 24, 36, 28, 58, 16
]

def isqNat (n : ℕ) : ℕ := dyDivCe (ONE_D * ONE_D) (sqTab60.getD n 1)

private lemma sqTab60_ok :
    allRange1 (fun n =>
      let s := sqTab60.getD n 0
      decide (0 < s ∧ s * s ≤ n * (ONE_D * ONE_D) ∧ n * (ONE_D * ONE_D) ≤ (s + 1) * (s + 1))) 60 = true := by
  rfl

private lemma phiTab60_ok :
    allRange1 (fun n => decide (n.totient = phiTab60.getD n 0)) 60 = true := by
  decide

private lemma sqTab60_pos {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 60) : 0 < sqTab60.getD n 0 :=
  (of_decide_eq_true (allRange1_eq_true sqTab60_ok n hn1 hn2)).1

private lemma sqTab60_lo {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 60) :
    sqTab60.getD n 0 * sqTab60.getD n 0 ≤ n * (ONE_D * ONE_D) :=
  (of_decide_eq_true (allRange1_eq_true sqTab60_ok n hn1 hn2)).2.1

private lemma sqTab60_hi {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 60) :
    n * (ONE_D * ONE_D) ≤ (sqTab60.getD n 0 + 1) * (sqTab60.getD n 0 + 1) :=
  (of_decide_eq_true (allRange1_eq_true sqTab60_ok n hn1 hn2)).2.2

lemma isqNat_sound {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 60) :
    (Real.sqrt (n : ℝ))⁻¹ ≤ (isqNat n : ℝ) / (ONE_D : ℝ) := by
  have heq : sqTab60.getD n 1 = sqTab60.getD n 0 := by
    have hlen : n < sqTab60.length := by simp [sqTab60]; omega
    simp [List.getD, hlen]
  unfold isqNat; rw [heq]
  exact inv_sqrt_le_of_sq_le (sqTab60_pos hn1 hn2) (sqTab60_lo hn1 hn2)

lemma sqrt_le_sqTab60_succ {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 60) :
    Real.sqrt (n : ℝ) ≤ ((sqTab60.getD n 0 + 1 : ℕ) : ℝ) / (ONE_D : ℝ) :=
  sqrt_le_of_lt_sq (sqTab60_hi hn1 hn2)

lemma phiTab60_eq {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 60) :
    n.totient = phiTab60.getD n 0 :=
  of_decide_eq_true (allRange1_eq_true phiTab60_ok n hn1 hn2)

private lemma z2_isq_of_sq {n c : ℕ} (hn : 0 < n) (hc : (ONE_D : ℕ) ^ 2 ≤ c ^ 2 * n) :
    (Real.sqrt (n : ℝ))⁻¹ ≤ (c : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  rw [inv_eq_one_div, div_le_div_iff₀ hs0 hO, one_mul]
  have hsq : (ONE_D : ℝ) ^ 2 ≤ ((c : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn0.le]; exact_mod_cast hc
  nlinarith [mul_nonneg (Nat.cast_nonneg c) hs0.le]

private lemma z2_rpow25_of_sq {p q c : ℕ} (hq : 0 < q)
    (h : p ^ 5 * ONE_D ^ 2 ≤ c ^ 2 * q ^ 5) :
    ((p : ℝ) / (q : ℝ)) ^ 2 * Real.sqrt ((p : ℝ) / (q : ℝ)) ≤ (c : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpq : 0 ≤ (p : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg p) hq0.le
  have hsq : (((p : ℝ) / (q : ℝ)) ^ 2 * Real.sqrt ((p : ℝ) / (q : ℝ))) ^ 2 ≤
      ((c : ℝ) / (ONE_D : ℝ)) ^ 2 := by
    rw [mul_pow, ← pow_mul, Real.sq_sqrt hpq, ← pow_succ, div_pow, div_pow,
        div_le_div_iff₀ (pow_pos hq0 5) (pow_pos hO 2)]
    exact_mod_cast h
  nlinarith [div_nonneg (Nat.cast_nonneg c) hO.le,
    mul_nonneg (pow_nonneg hpq 2) (Real.sqrt_nonneg ((p : ℝ) / (q : ℝ)))]

private lemma z2_rpow15_of_sq {p q c : ℕ} (hq : 0 < q)
    (h : p ^ 3 * ONE_D ^ 2 ≤ c ^ 2 * q ^ 3) :
    ((p : ℝ) / (q : ℝ)) * Real.sqrt ((p : ℝ) / (q : ℝ)) ≤ (c : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpq : 0 ≤ (p : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg p) hq0.le
  have hsq : (((p : ℝ) / (q : ℝ)) * Real.sqrt ((p : ℝ) / (q : ℝ))) ^ 2 ≤
      ((c : ℝ) / (ONE_D : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpq, ← pow_succ, div_pow, div_pow,
        div_le_div_iff₀ (pow_pos hq0 3) (pow_pos hO 2)]
    exact_mod_cast h
  nlinarith [div_nonneg (Nat.cast_nonneg c) hO.le,
    mul_nonneg hpq (Real.sqrt_nonneg ((p : ℝ) / (q : ℝ)))]

private lemma z2_cg_sound :
    1 / ((1 - (Real.pi / 8) ^ 2 / 6) * Real.sqrt (2 * Real.pi)) ≤ (z2CgHi : ℝ) / (ONE_D : ℝ) := by
  have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6
  have hcs_lo : (1 - ((3141593 / 1000000 : ℝ) / 8) ^ 2 / 6) ≤ 1 - (Real.pi / 8) ^ 2 / 6 := by
    nlinarith
  have hcs_pos : (0 : ℝ) < 1 - ((3141593 / 1000000 : ℝ) / 8) ^ 2 / 6 := by norm_num
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_div_iff₀ (mul_pos (lt_of_lt_of_le hcs_pos hcs_lo) hsq_pos) one_d_pos, one_mul]
  have hsq : (ONE_D : ℝ) ^ 2 ≤ ((z2CgHi : ℝ) * ((1 - (Real.pi / 8) ^ 2 / 6) * Real.sqrt (2 * Real.pi))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    have hc2 : (1 - ((3141593 / 1000000 : ℝ) / 8) ^ 2 / 6) ^ 2 ≤ (1 - (Real.pi / 8) ^ 2 / 6) ^ 2 := by
      nlinarith
    have hnum : (ONE_D : ℝ) ^ 2 ≤
        (z2CgHi : ℝ) ^ 2 * ((1 - ((3141593 / 1000000 : ℝ) / 8) ^ 2 / 6) ^ 2 * (2 * (3141592 / 1000000))) := by
      unfold ONE_D SH_D z2CgHi; norm_num
    have hstep : (1 - ((3141593 / 1000000 : ℝ) / 8) ^ 2 / 6) ^ 2 * (2 * (3141592 / 1000000)) ≤
        (1 - (Real.pi / 8) ^ 2 / 6) ^ 2 * (2 * Real.pi) := by nlinarith
    nlinarith [sq_nonneg (z2CgHi : ℝ)]
  nlinarith [mul_nonneg (Nat.cast_nonneg z2CgHi) (mul_nonneg (lt_of_lt_of_le hcs_pos hcs_lo).le hsq_pos.le)]

private lemma z2_alpha_sound :
    (z2AlphaLo : ℝ) / (ONE_D : ℝ) ≤ (2 - Real.sqrt 2) / 2 := by
  have h : Real.sqrt 2 ≤ 2 - 2 * ((z2AlphaLo : ℝ) / (ONE_D : ℝ)) := by
    have hnn : (0 : ℝ) ≤ 2 - 2 * ((z2AlphaLo : ℝ) / (ONE_D : ℝ)) := by
      unfold ONE_D SH_D z2AlphaLo; norm_num
    have hsq : (2 : ℝ) ≤ (2 - 2 * ((z2AlphaLo : ℝ) / (ONE_D : ℝ))) ^ 2 := by
      unfold ONE_D SH_D z2AlphaLo; norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

lemma z2_cp1_sound :
    1 / Real.sqrt (8 * Real.pi) ≤ (z2Cp1Hi : ℝ) / (ONE_D : ℝ) := by
  have hpi_lo := Real.pi_gt_d6
  have hsq_pos : 0 < Real.sqrt (8 * Real.pi) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_div_iff₀ hsq_pos one_d_pos, one_mul]
  have hsq : (ONE_D : ℝ) ^ 2 ≤ ((z2Cp1Hi : ℝ) * Real.sqrt (8 * Real.pi)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hnum : (ONE_D : ℝ) ^ 2 ≤ (z2Cp1Hi : ℝ) ^ 2 * (8 * (3141592 / 1000000)) := by
      unfold ONE_D SH_D z2Cp1Hi; norm_num
    nlinarith [sq_nonneg (z2Cp1Hi : ℝ)]
  nlinarith [mul_nonneg (Nat.cast_nonneg z2Cp1Hi) hsq_pos.le]

/-- Reusable rational verifier discharging `pk_peak_upper_of_vmin` from explicit small witnesses. -/
lemma z2_cup_bound_of_witness {vmin : ℝ} {nmin cup aNum bNum sqNum : ℕ}
    (hvm : 0 < vmin) (hn : 1 ≤ nmin) (hb_pos : 0 < bNum)
    (hαs : (1 : ℝ) ≤ 2 * ((314490000 : ℝ) / (ONE_D : ℝ)) * ((nmin : ℝ) * vmin))
    (ha_le : (aNum : ℝ) / 10000 ≤ ((314490000 : ℝ) / (ONE_D : ℝ)) * ((nmin : ℝ) * vmin))
    (htay : (bNum : ℝ) / 100000 ≤
      1 + ((aNum : ℝ) / 80000) + ((aNum : ℝ) / 80000) ^ 2 / 2 + ((aNum : ℝ) / 80000) ^ 3 / 6 +
      ((aNum : ℝ) / 80000) ^ 4 / 24 + ((aNum : ℝ) / 80000) ^ 5 / 120 + ((aNum : ℝ) / 80000) ^ 6 / 720)
    (hsq_s2 : (nmin : ℝ) * vmin ≤ ((sqNum : ℝ) / 10000) ^ 2)
    (hcup_sq : ((439662500 : ℝ) / (ONE_D : ℝ) +
        (3 / 4 : ℝ) * ((sqNum : ℝ) / 10000) * (100000 / (bNum : ℝ)) ^ 8) ^ 2 ≤
        ((cup : ℝ) / (ONE_D : ℝ)) ^ 2 * vmin)
    {n : ℕ} (hnn : nmin ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (hvar : (n : ℝ) * vmin ≤ ∑ i : Fin (n - 1), pkProb n x i * (1 - pkProb n x i))
    (k : ℕ) :
    ((PKernel n).coeff k : ℝ) * x ^ k ≤
      (((cup : ℝ) / (ONE_D : ℝ)) / Real.sqrt (n : ℝ)) * (PKernel n).eval₂ (Rat.castHom ℝ) x := by
  have hn0 : (0 : ℝ) < nmin := by exact_mod_cast (show 0 < nmin by omega)
  have hs2_pos : 0 < (nmin : ℝ) * vmin := mul_pos hn0 hvm
  have hexp_ge : ((bNum : ℝ) / 100000) ^ 8 ≤
      Real.exp (((z2AlphaLo : ℝ) / (ONE_D : ℝ)) * ((nmin : ℝ) * vmin)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 ha_le)
    refine exp_ge_via_div8 (by positivity) ?_
    have hd : ((aNum : ℝ) / 10000) / 8 = (aNum : ℝ) / 80000 := by ring
    rw [hd]; exact pow_le_pow_left₀ (by positivity) htay 8
  have hbR : (0 : ℝ) < bNum := by exact_mod_cast hb_pos
  have hexp_le : Real.exp (-((z2AlphaLo : ℝ) / (ONE_D : ℝ)) * ((nmin : ℝ) * vmin)) ≤
      (100000 / (bNum : ℝ)) ^ 8 := by
    rw [show -((z2AlphaLo : ℝ) / (ONE_D : ℝ)) * ((nmin : ℝ) * vmin) =
        -(((z2AlphaLo : ℝ) / (ONE_D : ℝ)) * ((nmin : ℝ) * vmin)) by ring]
    have hinv := exp_neg_le_of_ge (pow_pos (div_pos hbR (by norm_num)) 8) hexp_ge
    rwa [← inv_pow, inv_div] at hinv
  have hsq_le : Real.sqrt ((nmin : ℝ) * vmin) ≤ (sqNum : ℝ) / 10000 :=
    (Real.sqrt_le_iff).2 ⟨by positivity, hsq_s2⟩
  refine pk_peak_upper_of_vmin (by omega) hx hvm z2_cg_sound z2_alpha_sound hs2_pos hαs hvar
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hnn) hvm.le) ?_ k
  have hnum_le : (z2CgHi : ℝ) / (ONE_D : ℝ) +
      (3 / 4 : ℝ) * Real.sqrt ((nmin : ℝ) * vmin) *
        Real.exp (-((z2AlphaLo : ℝ) / (ONE_D : ℝ)) * ((nmin : ℝ) * vmin)) ≤
      (z2CgHi : ℝ) / (ONE_D : ℝ) +
      (3 / 4 : ℝ) * ((sqNum : ℝ) / 10000) * (100000 / (bNum : ℝ)) ^ 8 := by
    have hprod : Real.sqrt ((nmin : ℝ) * vmin) *
        Real.exp (-((z2AlphaLo : ℝ) / (ONE_D : ℝ)) * ((nmin : ℝ) * vmin)) ≤
        ((sqNum : ℝ) / 10000) * (100000 / (bNum : ℝ)) ^ 8 :=
      mul_le_mul hsq_le hexp_le (Real.exp_pos _).le (by positivity)
    linarith
  rw [div_le_iff₀ (Real.sqrt_pos.2 hvm)]
  have hU_nn : 0 ≤ (z2CgHi : ℝ) / (ONE_D : ℝ) +
      (3 / 4 : ℝ) * ((sqNum : ℝ) / 10000) * (100000 / (bNum : ℝ)) ^ 8 := by positivity
  have hR_nn : 0 ≤ ((cup : ℝ) / (ONE_D : ℝ)) * Real.sqrt vmin := by positivity
  have hU_le : (z2CgHi : ℝ) / (ONE_D : ℝ) +
      (3 / 4 : ℝ) * ((sqNum : ℝ) / 10000) * (100000 / (bNum : ℝ)) ^ 8 ≤
      ((cup : ℝ) / (ONE_D : ℝ)) * Real.sqrt vmin := by
    have hsq : ((z2CgHi : ℝ) / (ONE_D : ℝ) +
        (3 / 4 : ℝ) * ((sqNum : ℝ) / 10000) * (100000 / (bNum : ℝ)) ^ 8) ^ 2 ≤
        (((cup : ℝ) / (ONE_D : ℝ)) * Real.sqrt vmin) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hvm.le]; exact hcup_sq
    nlinarith
  exact le_trans hnum_le hU_le

lemma z2_cup1_peak {n : ℕ} (hn : 116 ≤ n) (k : ℕ) :
    ((PKernel n).coeff k : ℝ) ≤
      (((z2Cup1Hi : ℝ) / (ONE_D : ℝ)) / Real.sqrt (n : ℝ)) *
        (PKernel n).eval₂ (Rat.castHom ℝ) 1 := by
  have h := z2_cup_bound_of_witness (vmin := (115 * 465 : ℝ) / (24 * 116 * 116))
    (nmin := 116) (cup := z2Cup1Hi) (aNum := 56258) (bNum := 202023) (sqNum := 43827)
    (by norm_num) (by omega) (by omega)
    (by unfold ONE_D SH_D; norm_num)
    (by unfold ONE_D SH_D; norm_num)
    (by norm_num)
    (by norm_num)
    (by unfold ONE_D SH_D z2Cup1Hi; norm_num)
    hn zero_le_one
    (by
      rw [var_pkProb_one (by omega)]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hn116 : (116 : ℝ) ≤ n := by exact_mod_cast hn
      rw [show (n : ℝ) * ((115 * 465 : ℝ) / (24 * 116 * 116)) =
          (n : ℝ) * (115 * 465) / (24 * 116 * 116) by ring,
          div_le_div_iff₀ (by norm_num) (by positivity)]
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      nlinarith)
    k
  simpa only [one_pow, mul_one] using h

lemma z2_sq2_sound : Real.sqrt 2 ≤ (z2Sq2Hi : ℝ) / (ONE_D : ℝ) :=
  sqrt_le_of_lt_sq (by unfold ONE_D SH_D z2Sq2Hi; norm_num)

lemma z2_sq3_sound : Real.sqrt 3 ≤ (z2Sq3Hi : ℝ) / (ONE_D : ℝ) :=
  sqrt_le_of_lt_sq (by unfold ONE_D SH_D z2Sq3Hi; norm_num)

lemma z2_sq8_sound : 2 * Real.sqrt 2 ≤ (z2Sq8Hi : ℝ) / (ONE_D : ℝ) := by
  have h := z2_sq2_sound; unfold z2Sq2Hi z2Sq8Hi at *
  have heq : (3037000500 : ℝ) / (ONE_D : ℝ) = 2 * ((1518500250 : ℝ) / (ONE_D : ℝ)) := by ring
  push_cast at *; linarith

lemma z2_sq32_sound : 4 * Real.sqrt 2 ≤ (z2Sq32Hi : ℝ) / (ONE_D : ℝ) := by
  have h := z2_sq2_sound; unfold z2Sq2Hi z2Sq32Hi at *
  have heq : (6074001000 : ℝ) / (ONE_D : ℝ) = 4 * ((1518500250 : ℝ) / (ONE_D : ℝ)) := by ring
  push_cast at *; linarith

lemma z2_log64_sound : Real.log 64 ≤ (z2Log64Hi : ℝ) / (ONE_D : ℝ) := by
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
  have hl2 := prime_log_bounds_7.1.2
  unfold ONE_D SH_D z2Log64Hi; push_cast; linarith

lemma z2_log256_sound : Real.log 256 ≤ (z2Log256Hi : ℝ) / (ONE_D : ℝ) := by
  rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  have hl2 := prime_log_bounds_7.1.2
  unfold ONE_D SH_D z2Log256Hi; push_cast; linarith

private lemma z2_z4_sum_ok :
    sumUpTo (fun n => if 4 ≤ n then dyDivCe (isqNat n * 230 ^ 3) (n * (230 - n) ^ 3) else 0) 20 =
      z2Z4Sum := by
  rfl

lemma z2_z4_sum_sound :
    ∑ n ∈ Icc (4 : ℕ) 20, ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ * ((230 : ℝ) / ((230 - n : ℕ) : ℝ)) ^ 3 ≤
      (z2Z4Sum : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  have heq := z2_z4_sum_ok; rw [sumUpTo_eq] at heq
  rw [← heq, Nat.cast_sum, sum_div]
  have hsub : ∑ n ∈ Icc (4 : ℕ) 20, ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ * ((230 : ℝ) / ((230 - n : ℕ) : ℝ)) ^ 3 =
      ∑ n ∈ Icc (1 : ℕ) 20, if 4 ≤ n then
        ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ * ((230 : ℝ) / ((230 - n : ℕ) : ℝ)) ^ 3 else 0 := by
    rw [← sum_filter]; exact sum_congr (by ext k; simp only [mem_filter, mem_Icc]; omega) fun _ _ => rfl
  rw [hsub]; refine sum_le_sum fun n hn => ?_; rw [mem_Icc] at hn
  split_ifs with hn4
  · have hisq := isqNat_sound (by omega : 1 ≤ n) (by omega : n ≤ 60)
    have hdiv := dyDivCe_sound (a := isqNat n * 230 ^ 3) (b := n * (230 - n) ^ 3)
      (Nat.mul_pos (by omega) (pow_pos (by omega) 3))
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hdnR : (0 : ℝ) < ((230 - n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 230 - n by omega)
    calc ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ * ((230 : ℝ) / ((230 - n : ℕ) : ℝ)) ^ 3
        = (Real.sqrt (n : ℝ))⁻¹ * ((230 : ℝ) ^ 3 / ((n : ℝ) * ((230 - n : ℕ) : ℝ) ^ 3)) := by
            rw [div_pow, mul_inv]; ring
      _ ≤ ((isqNat n : ℝ) / (ONE_D : ℝ)) *
            ((230 : ℝ) ^ 3 / ((n : ℝ) * ((230 - n : ℕ) : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hisq (by positivity)
      _ = (((isqNat n * 230 ^ 3 : ℕ) : ℝ) / ((n * (230 - n) ^ 3 : ℕ) : ℝ)) / (ONE_D : ℝ) := by
          push_cast; field_simp [hO.ne', hnR.ne', hdnR.ne']; norm_num
      _ ≤ (dyDivCe (isqNat n * 230 ^ 3) (n * (230 - n) ^ 3) : ℝ) / (ONE_D : ℝ) :=
          div_le_div_of_nonneg_right hdiv hO.le
  · simp

/-! ### 2. Pure-`Nat` Interval Certificate Structure and Boolean Checker -/

/-- Pure-`Nat` witness bundle certifying positivity of `a_{d, d - 1 - m}` for all `d ≥ 230`
    and `1 ≤ m ≤ d - 2 - d / 4` whose tilting ratio `x = 𝔓_d[m - 1] / 𝔓_d[m]` lies in
    `[xaP / xaQ, xbP / xbQ]`. -/
structure Z2Cert where
  xaP : ℕ
  xaQ : ℕ
  xbP : ℕ
  xbQ : ℕ
  laLo : ℕ
  lbLo : ℕ
  invLa : ℕ
  rhoHi : ℕ
  r2 : ℕ
  r3 : ℕ
  r4 : ℕ
  cPhi : ℕ
  cPlo : ℕ
  cLo : ℕ
  cup58 : ℕ
  cup86 : ℕ
  cup105 : ℕ
  cup115 : ℕ
  cup170 : ℕ
  qm : ℕ
  q1 : ℕ
  xbQ4 : ℕ
  aHi : ℕ
  expAHi : ℕ
  mt : ℕ
  mtJ : ℕ
  ch : ℕ
  kbH : ℕ
  kb3 : ℕ
  kbT : ℕ
  rhoPowTab : List ℕ
  jeTab : List ℕ
  jnTab : List ℕ
  vTab : List ℕ
  hHiTab : List ℕ
  hLoTab : List ℕ
  qmPowTab : List ℕ
  q1PowTab : List ℕ

/-- Upper dyadic bound on `n ^ 3 · je(n)` for `n ≥ 61`, splitting `r4 ^ n` into three balanced
    factors so ceiling rounding in `dyPowSqCe` never amplifies `n ^ 3`. -/
def jm3AsyNat (cPhi invLa r2 r3 r4 n sqCe logHi : ℕ) : ℕ :=
  let t1 := dyMulCe (dyMulCe z2Sq2Hi cPhi * sqCe) (dyPowSqCe r2 n)
  let t2 := dyMulCe (dyMulCe (2 * z2Sq3Hi) cPhi * sqCe) (dyPowSqCe r3 n)
  let n1 := n / 3
  let n2 := (n - n1) / 2
  let n3 := n - n1 - n2
  let f1 := n * dyPowSqCe r4 n1
  let f2 := n * dyPowSqCe r4 n2
  let f3 := n * dyPowSqCe r4 n3
  let t3 := dyMulCe (dyMulCe invLa logHi) (dyMulCe f1 (dyMulCe f2 f3))
  t1 + t2 + t3

def mkKbNat (c : Z2Cert) (hrem kjs kjRest sm r25s isqs cups jmSm jmH : ℕ) : ℕ :=
  let hsm := ONE_D + sumUpTo (fun t => dyDivCe (c.hHiTab.getD t 0 * sm * sm) ((sm - t) * (sm - t))) 20
  let mainP := dyMulCe (dyMulCe cups c.cPhi) (hsm + 4 * hrem)
  let jesP := dyMulCe jmSm hsm + 4 * dyMulCe jmH hrem
  let tlP := dyMulCe (dyMulCe (dyMulCe r25s kjs + dyMulCe z2Sq32Hi kjRest) c.ch) isqs
  mainP + jesP + tlP

def rbdTermNat (c : Z2Cert) (n : ℕ) : ℕ :=
  let rem := 4 * ((n - 1) / 4 + 1) - n
  let xbr := dyPowSqCe c.xbQ4 rem
  let p1 := dyDivCe (dyMulCe (dyMulCe xbr (c.qmPowTab.getD n 0)) (dyMulCe z2Cp1Hi (isqNat n))) n
  let p2 := dyDivCe (n * (c.xbP + c.xbQ) * c.jeTab.getD n 0) c.xbQ
  p1 + p2

/-- Pure kernel-reducible (`rfl`) checker for a single Zone 2 adaptive grid interval. -/
def checkZ2Cert (c : Z2Cert) : Bool :=
  let jm61 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 61 8 z2Log64Hi
  let jm58 := max (max (58 ^ 3 * c.jeTab.getD 58 0) (59 ^ 3 * c.jeTab.getD 59 0))
                  (max (60 ^ 3 * c.jeTab.getD 60 0) jm61)
  let jm86 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 86 10 z2Log256Hi
  let jm95 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 95 10 z2Log256Hi
  let jm105 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 105 11 z2Log256Hi
  let jm116 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 116 11 z2Log256Hi
  let jm152 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 152 13 z2Log256Hi
  let jm190 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 190 14 z2Log256Hi
  let jm210 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 210 15 z2Log256Hi
  let jm230 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 230 16 z2Log256Hi
  let mtJTail := c.cPhi + dyMulCe jm61 z2Isq61
  let mtTail := dyDivCe ((c.xbP + c.xbQ) * mtJTail) c.xbQ
  let kvs := sumUpTo (fun k => k * c.vTab.getD k 0) 20
  let kvRest := sumUpTo (fun k => if 21 ≤ k then k * c.vTab.getD k 0 else 0) 60 +
                2 * dyMulCe c.mt z2Isq60
  let eps := dyDivCe (dyMulCe z2R25_61 kvs + dyMulCe z2Sq32Hi kvRest) 61
  let hsSmLo := sumUpTo (fun t => c.hLoTab.getD t 0) 20
  let hrem := c.expAHi - ONE_D - hsSmLo
  let cindNum := dyMulCe c.mt (ONE_D + dyMulCe z2R15_61 hsSmLo + dyMulCe z2Sq8Hi hrem)
  let cind := dyDivCe (cindNum * ONE_D) (ONE_D - eps)
  let cb := dyDivCe (c.ch * c.xaQ) (c.xaP + c.xaQ)
  let kjs := sumUpTo (fun k => k * c.jnTab.getD k 0) 20
  let kjRest := sumUpTo (fun k => if 21 ≤ k then k * c.jnTab.getD k 0 else 0) 60 +
                2 * dyMulCe c.mtJ z2Isq60
  let c123 := c.invLa + dyMulCe c.invLa c.invLa + 4 * dyMulCe (dyMulCe c.invLa c.invLa) c.invLa
  let numR123 := dyDivCe (dyMulCe c123 c.kbT * 230 ^ 3) (230 * 227 ^ 3)
  let sbd :=
    sumUpTo (fun n => if 4 ≤ n then dyDivCe (dyMulCe (rbdTermNat c n) c.kbT * 230 ^ 3) ((230 - n) ^ 3) else 0) 20 +
    sumUpTo (fun n => if 21 ≤ n then dyDivCe (64 * dyMulCe (rbdTermNat c n) c.kb3) 27 else 0) 57 +
    sumUpTo (fun n => if 58 ≤ n then 8 * dyMulCe (rbdTermNat c n) c.kbH else 0) 60
  let q4Hi := dyDivCe (62 * 62 * c.r4) (61 * 61)
  let snj1 := dyDivCe (dyMulCe (dyMulCe z2Sq2Hi c.cPhi) (dyMulCe z2Isq61 (dyPowSqCe c.r2 61)) * ONE_D)
                      (61 * (ONE_D - c.r2))
  let snj2 := dyDivCe (dyMulCe (dyMulCe (2 * z2Sq3Hi) c.cPhi) (dyMulCe z2Isq61 (dyPowSqCe c.r3 61)) * ONE_D)
                      (61 * (ONE_D - c.r3))
  let snj3 := dyDivCe (dyMulCe (dyMulCe (61 * c.invLa) z2Log64Hi) (dyPowSqCe c.r4 61) * ONE_D)
                      (ONE_D - q4Hi)
  let tailP := dyDivCe (c.xbP * dyMulCe z2Cp1Hi (dyMulCe z2Isq61 (dyPowSqCe c.qm 61)) * ONE_D)
                       (c.xbQ * 61 * (ONE_D - c.qm))
  let tailJ := dyDivCe ((c.xbP + c.xbQ) * (snj1 + snj2 + snj3)) c.xbQ
  let numRbd := dyDivCe (sbd + 8 * dyMulCe c.kbH (tailP + tailJ)) 230
  let sbq := sumUpTo (fun s => dyMulCe (c.hHiTab.getD s 0) (dyPowSqCe c.qm (230 - s))) 20 +
             dyMulCe hrem (dyPowSqCe c.qm 116)
  let retP := dyDivCe (4 * c.xbP * c.xaQ * dyMulCe (dyMulCe z2Cup1Hi z2Cp1Hi) sbq)
                      (c.xbQ * (c.xaP + c.xaQ))
  let hsm230 := sumUpTo (fun s => dyDivCe (c.hHiTab.getD s 0 * 230 * 230) ((230 - s) * (230 - s))) 20
  let retJ := dyMulCe jm210 hsm230 + 4 * dyMulCe jm116 hrem
  let numRet := retP + retJ
  let ra1Sm := sumUpTo (fun s => if 7 ≤ s then
      dyDivCe ((s - 1) * c.q1PowTab.getD s 0 * 230 * 230) ((230 - s) * (230 - s)) else 0) 60
  let q1_61 := dyDivCe (61 * c.q1) 60
  let ra1Md := dyDivCe (4 * 60 * dyPowSqCe c.q1 61 * ONE_D) (ONE_D - q1_61)
  let q1_116 := dyDivCe (116 * c.q1) 115
  let ra1Bg := dyDivCe (16 * 115 * dyPowSqCe c.q1 116 * ONE_D) (ONE_D - q1_116)
  let numRa1 := dyDivCe (c.xaQ * dyMulCe c.cPhi
      (dyMulCe c.cup170 ra1Sm + dyMulCe c.cup115 ra1Md + dyMulCe c.cup58 ra1Bg)) c.xaP
  let numRmid := dyDivCe (8 * c.xbP * dyMulCe (dyMulCe c.cup115 c.cPhi) (dyMulCe cb z2Isq229))
                         (3 * 229 * c.xbQ)
  let shi1 := dyDivCe (3 * c.xbP * dyMulCe (dyMulCe (dyMulCe c.invLa c.invLa) c.invLa) c.kbT * 230 ^ 3)
                      (c.xbQ * 227 ^ 3)
  let shi2 := dyDivCe (c.xbP * dyMulCe c.cPhi
      (dyMulCe z2Z4Sum c.kbT + dyDivCe (128 * dyMulCe z2Isq20 c.kb3) 27 +
       16 * dyMulCe z2Isq57 c.kbH)) c.xbQ
  let numShi := dyDivCe (shi1 + shi2) 230
  let totNum := numR123 + numRbd + numRet + numRa1 + numRmid + numShi + jm230
  decide (0 < c.xaP ∧ 0 < c.xaQ ∧ 0 < c.xbQ ∧ c.xaQ < c.xaP ∧ c.xaP * c.xbQ ≤ c.xbP * c.xaQ) &&
  decide (0 < c.laLo ∧ 0 < c.lbLo ∧ dyDivCe (ONE_D * ONE_D) c.laLo ≤ c.invLa) &&
  decide (dyDivCe ((c.xbP + c.xbQ) * ONE_D * ONE_D) (c.xbQ * c.lbLo) ≤ c.rhoHi) &&
  decide (c.rhoHi ≤ ONE_D ∧ c.r2 < ONE_D ∧ c.r3 < ONE_D ∧ q4Hi < ONE_D) &&
  decide (c.rhoHi * ONE_D ≤ c.r2 * c.r2 ∧ c.rhoHi ^ 2 * ONE_D ≤ c.r3 ^ 3 ∧
          c.rhoHi ^ 3 * ONE_D ≤ c.r4 ^ 4) &&
  decide (62 * c.r2 * c.r2 ≤ 61 * ONE_D * ONE_D ∧ 62 * c.r3 * c.r3 ≤ 61 * ONE_D * ONE_D ∧
          62 ^ 4 * c.r4 ≤ 61 ^ 4 * ONE_D) &&
  decide (c.cPhi * c.cPhi ≤ 32 * c.invLa * c.invLa ∧ c.qm < ONE_D ∧
          dyDivCe (c.xbP * ONE_D * ONE_D) (c.xbQ * c.lbLo) ≤ c.q1 ∧
          q1_61 < ONE_D ∧ q1_116 < ONE_D ∧
          c.xbP * ONE_D ^ 4 ≤ c.xbQ4 ^ 4 * c.xbQ) &&
  decide (ONE_D ≤ c.rhoPowTab.getD 0 0 ∧ ONE_D ≤ c.qmPowTab.getD 0 0 ∧
          ONE_D ≤ c.q1PowTab.getD 0 0 ∧ ONE_D ≤ c.hHiTab.getD 0 0 ∧
          c.hLoTab.getD 0 0 ≤ ONE_D) &&
  allRange1 (fun k =>
    decide (dyMulCe (c.rhoPowTab.getD (k - 1) 0) c.rhoHi ≤ c.rhoPowTab.getD k 0 ∧
            dyMulCe (c.qmPowTab.getD (k - 1) 0) c.qm ≤ c.qmPowTab.getD k 0 ∧
            dyMulCe (c.q1PowTab.getD (k - 1) 0) c.q1 ≤ c.q1PowTab.getD k 0)) 60 &&
  allRange1 (fun n =>
    if n < 4 then true else
    let s := sumUpTo (fun h =>
      if 2 ≤ h ∧ n % h = 0 then
        let m := n / h
        let pm := if m = 1 then c.invLa else dyDivCe (dyMulCe c.cPhi (isqNat m)) (m * m)
        dyDivCe (phiTab60.getD h 0 * dyMulCe pm (c.rhoPowTab.getD (n - m) 0)) (h * h)
      else 0) n
    decide (s ≤ c.jeTab.getD n 0)) 60 &&
  decide (c.invLa ≤ c.jnTab.getD 1 0 ∧
          dyDivCe ((c.xbP + c.xbQ) * dyMulCe c.invLa c.invLa) (2 * c.xbQ) ≤ c.jnTab.getD 2 0 ∧
          dyDivCe ((4 * c.xbQ * c.xbQ + c.xbP * c.xbQ + c.xbP * c.xbP) *
            dyMulCe (dyMulCe c.invLa c.invLa) c.invLa) (3 * c.xbQ * c.xbQ) ≤ c.jnTab.getD 3 0) &&
  allRange1 (fun n =>
    if n < 4 then true else
    decide (dyDivCe (dyMulCe c.cPhi (isqNat n)) (n * n) + c.jeTab.getD n 0 ≤ c.jnTab.getD n 0)) 60 &&
  decide (c.rhoHi ≤ c.vTab.getD 1 0 ∧
          dyDivCe (dyMulCe c.rhoHi c.rhoHi) 2 ≤ c.vTab.getD 2 0) &&
  allRange1 (fun n =>
    if n < 3 then true else
    decide (dyDivCe ((c.xbP + c.xbQ) * c.jnTab.getD n 0) c.xbQ ≤ c.vTab.getD n 0)) 60 &&
  allRange1 (fun t =>
    decide (dyDivCe (sumUpTo (fun k => k * c.vTab.getD k 0 * c.hHiTab.getD (t - k) 0) t) (t * ONE_D) ≤
            c.hHiTab.getD t 0)) 60 &&
  allRange1 (fun t =>
    decide (c.hLoTab.getD t 0 ≤
            sumUpTo (fun k => k * c.vTab.getD k 0 * c.hLoTab.getD (t - k) 0) t / (t * ONE_D))) 20 &&
  decide (mtJTail ≤ c.mtJ ∧ mtTail ≤ c.mt) &&
  allRange1 (fun k =>
    if k < 30 then true else
    decide (dyMulCe (c.jnTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.mtJ ∧
            dyMulCe (c.vTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.mt ∧
            dyMulCe (c.hHiTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.ch)) 60 &&
  decide (sumUpTo (fun k => c.vTab.getD k 0) 60 + dyDivCe (2 * dyMulCe c.mt z2Isq60) (3 * 60) ≤ c.aHi ∧
          eps < ONE_D ∧ ONE_D + hsSmLo ≤ c.expAHi ∧ cind ≤ c.ch) &&
  decide (mkKbNat c hrem kjs kjRest 115 z2R25_115 z2Isq115 c.cup58 jm95 jm58 ≤ c.kbH ∧
          mkKbNat c hrem kjs kjRest 172 z2R25_172 z2Isq172 c.cup86 jm152 jm86 ≤ c.kb3 ∧
          mkKbNat c hrem kjs kjRest 210 z2R25_210 z2Isq210 c.cup105 jm190 jm105 ≤ c.kbT ∧
          64 * c.kb3 ≤ 27 * 8 * c.kbH) &&
  decide (totNum * ONE_D < c.cLo * c.cPlo)

/-! ### 3. Core Dyadic and Analytic Soundness Helpers -/

lemma dyDivCe_div_oneD {a b : ℕ} (hb : 0 < b) :
    ((a : ℝ) / (b : ℝ)) / (ONE_D : ℝ) ≤ (dyDivCe a b : ℝ) / (ONE_D : ℝ) :=
  div_le_div_of_nonneg_right (dyDivCe_sound hb) one_d_pos.le

lemma dyPowTab_sound {r : ℝ} {a : ℕ} {tab : List ℕ} {N : ℕ}
    (hr : 0 ≤ r) (hra : r ≤ (a : ℝ) / (ONE_D : ℝ))
    (h0 : ONE_D ≤ tab.getD 0 0)
    (hstep : ∀ k, 1 ≤ k → k ≤ N → dyMulCe (tab.getD (k - 1) 0) a ≤ tab.getD k 0) :
    ∀ k ≤ N, r ^ k ≤ (tab.getD k 0 : ℝ) / (ONE_D : ℝ) := by
  intro k; induction k with
  | zero => intro _; rw [pow_zero, le_div_iff₀ one_d_pos, one_mul]; exact_mod_cast h0
  | succ k ih =>
    intro hk
    rw [pow_succ]
    refine le_trans (dyMulCe_sound hr (ih (by omega)) hra) ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hstep (k + 1) (by omega) hk) one_d_pos.le

lemma sum_Icc_le_sumUpTo_div {a b : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ} (ha : 1 ≤ a)
    (hfg : ∀ k, a ≤ k → k ≤ b → f k ≤ (g k : ℝ) / (ONE_D : ℝ)) :
    ∑ k ∈ Icc a b, f k ≤
      (sumUpTo (fun k => if a ≤ k then g k else 0) b : ℝ) / (ONE_D : ℝ) := by
  rw [sumUpTo_eq, Nat.cast_sum, sum_div]
  have hsub : ∑ k ∈ Icc a b, f k = ∑ k ∈ Icc 1 b, if a ≤ k then f k else 0 := by
    rw [← sum_filter]; congr 1; ext k; simp only [mem_filter, mem_Icc]; omega
  rw [hsub]; refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
  split_ifs with hka
  · exact hfg k hka hk.2
  · simp

lemma sum_Icc1_le_sumUpTo_div {b : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ}
    (hfg : ∀ k, 1 ≤ k → k ≤ b → f k ≤ (g k : ℝ) / (ONE_D : ℝ)) :
    ∑ k ∈ Icc 1 b, f k ≤ (sumUpTo g b : ℝ) / (ONE_D : ℝ) := by
  rw [sumUpTo_eq, Nat.cast_sum, sum_div]
  exact sum_le_sum fun k hk => by rw [mem_Icc] at hk; exact hfg k hk.1 hk.2

lemma RPoly_small_nonneg {s : ℕ} (hs1 : 1 ≤ s) (hs6 : s ≤ 6) (k : ℕ) :
    (0 : ℝ) ≤ ((RPoly s).coeff k : ℝ) := by
  suffices h : (0 : ℚ) ≤ (RPoly s).coeff k by exact_mod_cast h
  rw [RPoly_coeff]; split_ifs with hk
  · have hsm := a_coeff_small_j1
    by_cases hs4 : 4 ≤ s
    · have hfc := (finite_cert_d4_to_229 s hs4 (by omega)).1 (s - 1 - k) (by omega)
      by_cases hj1 : s - 1 - k = 1
      · rw [hj1]; interval_cases s <;> linarith [hsm.2.2.1, hsm.2.2.2.1, hsm.2.2.2.2]
      · exact (hfc hj1).le
    · have ha0 : ∀ d, 1 ≤ d → a_coeff d 0 = 1 := fun d _ => a_coeff_zero d
      interval_cases s
      · interval_cases k; simp [ha0 1 (by omega)]
      · interval_cases k
        · simp [hsm.1]
        · simp [ha0 2 (by omega)]
      · interval_cases k
        · exact (a_coeff_top_pos 3 (by omega)).le
        · simp [hsm.2.1]
        · simp [ha0 3 (by omega)]
  · exact le_refl 0

lemma log_succ_div_log_le {n : ℕ} (hn : 3 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have he := Real.exp_one_lt_d9
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hdiff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ ((n : ℝ))⁻¹ := by
    rw [← Real.log_div (by positivity) hn0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < ((n + 1 : ℕ) : ℝ) / (n : ℝ) by positivity)
    push_cast at this ⊢; field_simp [hn0.ne'] at this ⊢; linarith
  rw [div_le_div_iff₀ (by linarith) hn0]
  have hinv : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
    calc _ ≤ (n : ℝ) * ((n : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hdiff hn0.le
      _ = 1 := mul_inv_cancel₀ hn0.ne'
  rw [Nat.cast_add, Nat.cast_one] at hinv; push_cast; nlinarith

lemma rat_mono_sub {d d0 t : ℕ} (hd : d0 ≤ d) (ht : t < d0) :
    (d : ℝ) / ((d - t : ℕ) : ℝ) ≤ (d0 : ℝ) / ((d0 - t : ℕ) : ℝ) := by
  rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < d - t by omega))
                      (by exact_mod_cast (show 0 < d0 - t by omega))]
  have hnat : d * (d0 - t) ≤ d0 * (d - t) := by
    zify [show t ≤ d by omega, show t ≤ d0 by omega]; nlinarith
  exact_mod_cast hnat

lemma jm3AsyR_anti {cPhi invLa r2 r3 r4 : ℝ}
    (hc : 0 ≤ cPhi) (hi : 0 ≤ invLa) (hr2 : 0 ≤ r2) (hr3 : 0 ≤ r3) (hr4 : 0 ≤ r4)
    (hm2 : 62 * r2 ^ 2 ≤ 61) (hm3 : 62 * r3 ^ 2 ≤ 61) (hm4 : 62 ^ 4 * r4 ≤ 61 ^ 4)
    {n1 n2 : ℕ} (hn1 : 61 ≤ n1) (hle : n1 ≤ n2) :
    Real.sqrt 2 * cPhi * Real.sqrt n2 * r2 ^ n2 +
      2 * Real.sqrt 3 * cPhi * Real.sqrt n2 * r3 ^ n2 +
      invLa * (n2 : ℝ) ^ 3 * Real.log n2 * r4 ^ n2 ≤
    Real.sqrt 2 * cPhi * Real.sqrt n1 * r2 ^ n1 +
      2 * Real.sqrt 3 * cPhi * Real.sqrt n1 * r3 ^ n1 +
      invLa * (n1 : ℝ) ^ 3 * Real.log n1 * r4 ^ n1 := by
  have hstep : ∀ k, 61 ≤ k →
      Real.sqrt 2 * cPhi * Real.sqrt (k + 1 : ℕ) * r2 ^ (k + 1) +
        2 * Real.sqrt 3 * cPhi * Real.sqrt (k + 1 : ℕ) * r3 ^ (k + 1) +
        invLa * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (k + 1 : ℕ) * r4 ^ (k + 1) ≤
      Real.sqrt 2 * cPhi * Real.sqrt k * r2 ^ k +
        2 * Real.sqrt 3 * cPhi * Real.sqrt k * r3 ^ k +
        invLa * (k : ℝ) ^ 3 * Real.log k * r4 ^ k := fun k hk => by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk61 : (61 : ℝ) ≤ k := by exact_mod_cast hk
    have hrat : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 62 / 61 := by
      rw [div_le_div_iff₀ hk0 (by norm_num)]; push_cast; linarith
    have hs2 : Real.sqrt (k + 1 : ℕ) * r2 ≤ Real.sqrt k := by
      have hsq : (Real.sqrt (k + 1 : ℕ) * r2) ^ 2 ≤ (Real.sqrt k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk0.le]
        have : ((k + 1 : ℕ) : ℝ) * r2 ^ 2 ≤ (62 / 61 * (k : ℝ)) * r2 ^ 2 :=
          mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hk0] at hrat; linarith) (sq_nonneg r2)
        nlinarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ)) hr2, Real.sqrt_nonneg (k : ℝ)]
    have hs3 : Real.sqrt (k + 1 : ℕ) * r3 ≤ Real.sqrt k := by
      have hsq : (Real.sqrt (k + 1 : ℕ) * r3) ^ 2 ≤ (Real.sqrt k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk0.le]
        have : ((k + 1 : ℕ) : ℝ) * r3 ^ 2 ≤ (62 / 61 * (k : ℝ)) * r3 ^ 2 :=
          mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hk0] at hrat; linarith) (sq_nonneg r3)
        nlinarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ)) hr3, Real.sqrt_nonneg (k : ℝ)]
    have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
    have hlog := log_succ_div_log_le (n := k) (by omega)
    have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hs4 : ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (k + 1 : ℕ) * r4 ≤ (k : ℝ) ^ 3 * Real.log k := by
      have hl_le : Real.log (k + 1 : ℕ) ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) * Real.log k := by
        rwa [div_le_iff₀ hlk_pos] at hlog
      have hr4p : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 4 * r4 ≤ 1 := by
        have hp4 : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 4 ≤ (62 / 61 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hrat 4
        have : (62 / 61 : ℝ) ^ 4 * r4 ≤ 1 := by norm_num at hm4 ⊢; linarith
        exact le_trans (mul_le_mul_of_nonneg_right hp4 hr4) this
      calc ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (k + 1 : ℕ) * r4
          ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * (((k + 1 : ℕ) : ℝ) / (k : ℝ) * Real.log k) * r4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl_le (by positivity)) hr4
        _ = ((k : ℝ) ^ 3 * Real.log k) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 4 * r4) := by
            field_simp [hk0.ne']
        _ ≤ (k : ℝ) ^ 3 * Real.log k * 1 :=
            mul_le_mul_of_nonneg_left hr4p (by positivity)
        _ = (k : ℝ) ^ 3 * Real.log k := mul_one _
    have ht1 : Real.sqrt 2 * cPhi * Real.sqrt (k + 1 : ℕ) * r2 ^ (k + 1) ≤
        Real.sqrt 2 * cPhi * Real.sqrt k * r2 ^ k := by
      rw [pow_succ]; nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hc) (pow_nonneg hr2 k)]
    have ht2 : 2 * Real.sqrt 3 * cPhi * Real.sqrt (k + 1 : ℕ) * r3 ^ (k + 1) ≤
        2 * Real.sqrt 3 * cPhi * Real.sqrt k * r3 ^ k := by
      rw [pow_succ]; nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg 3)) hc) (pow_nonneg hr3 k)]
    have ht3 : invLa * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (k + 1 : ℕ) * r4 ^ (k + 1) ≤
        invLa * (k : ℝ) ^ 3 * Real.log k * r4 ^ k := by
      rw [pow_succ r4 k]; nlinarith [mul_nonneg hi (pow_nonneg hr4 k)]
    linarith
  induction n2 with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · exact le_trans (hstep m (by omega)) (ih (by omega))

lemma jm3AsyR_le_nat {cPhi invLa r2 r3 r4 n sqCe logHi : ℕ}
    (hn : 1 ≤ n) (hsq : n ≤ sqCe ^ 2) (hlog : Real.log (n : ℝ) ≤ (logHi : ℝ) / (ONE_D : ℝ)) :
    Real.sqrt 2 * ((cPhi : ℝ) / (ONE_D : ℝ)) * Real.sqrt n * ((r2 : ℝ) / (ONE_D : ℝ)) ^ n +
      2 * Real.sqrt 3 * ((cPhi : ℝ) / (ONE_D : ℝ)) * Real.sqrt n * ((r3 : ℝ) / (ONE_D : ℝ)) ^ n +
      ((invLa : ℝ) / (ONE_D : ℝ)) * (n : ℝ) ^ 3 * Real.log n * ((r4 : ℝ) / (ONE_D : ℝ)) ^ n ≤
      (jm3AsyNat cPhi invLa r2 r3 r4 n sqCe logHi : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  have hsqR : Real.sqrt (n : ℝ) ≤ (sqCe : ℝ) :=
    Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by exact_mod_cast hsq⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  unfold jm3AsyNat; dsimp only; push_cast [Nat.cast_add]; rw [add_div, add_div]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have h1 : Real.sqrt 2 * ((cPhi : ℝ) / (ONE_D : ℝ)) * Real.sqrt n ≤
        ((dyMulCe z2Sq2Hi cPhi * sqCe : ℕ) : ℝ) / (ONE_D : ℝ) := by
      rw [Nat.cast_mul, mul_div_right_comm]
      exact mul_le_mul (dyMulCe_sound (by positivity) z2_sq2_sound le_rfl) hsqR
        (Real.sqrt_nonneg _) (by positivity)
    exact dyMulCe_sound (by positivity) h1 (dyPowSqCe_sound (by positivity) le_rfl n)
  · have h2 : 2 * Real.sqrt 3 * ((cPhi : ℝ) / (ONE_D : ℝ)) * Real.sqrt n ≤
        ((dyMulCe (2 * z2Sq3Hi) cPhi * sqCe : ℕ) : ℝ) / (ONE_D : ℝ) := by
      rw [Nat.cast_mul, mul_div_right_comm]
      have h2s : 2 * Real.sqrt 3 ≤ ((2 * z2Sq3Hi : ℕ) : ℝ) / (ONE_D : ℝ) := by
        rw [Nat.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left z2_sq3_sound (by norm_num)
      exact mul_le_mul (dyMulCe_sound (by positivity) h2s le_rfl) hsqR
        (Real.sqrt_nonneg _) (by positivity)
    exact dyMulCe_sound (by positivity) h2 (dyPowSqCe_sound (by positivity) le_rfl n)
  · set n1 := n / 3
    set n2 := (n - n1) / 2
    set n3 := n - n1 - n2
    have hnsum : n1 + (n2 + n3) = n := by dsimp only [n1, n2, n3]; omega
    have hsplit : (n : ℝ) ^ 3 * ((r4 : ℝ) / (ONE_D : ℝ)) ^ n =
        ((n : ℝ) * ((r4 : ℝ) / (ONE_D : ℝ)) ^ n1) *
        (((n : ℝ) * ((r4 : ℝ) / (ONE_D : ℝ)) ^ n2) *
         ((n : ℝ) * ((r4 : ℝ) / (ONE_D : ℝ)) ^ n3)) := by
      rw [show ((r4 : ℝ) / (ONE_D : ℝ)) ^ n = ((r4 : ℝ) / (ONE_D : ℝ)) ^ (n1 + (n2 + n3)) by rw [hnsum],
          pow_add, pow_add]
      ring
    rw [show ((invLa : ℝ) / (ONE_D : ℝ)) * (n : ℝ) ^ 3 * Real.log n * ((r4 : ℝ) / (ONE_D : ℝ)) ^ n =
        (((invLa : ℝ) / (ONE_D : ℝ)) * Real.log n) * ((n : ℝ) ^ 3 * ((r4 : ℝ) / (ONE_D : ℝ)) ^ n) by ring,
        hsplit]
    have hf : ∀ m : ℕ, (n : ℝ) * ((r4 : ℝ) / (ONE_D : ℝ)) ^ m ≤
        ((n * dyPowSqCe r4 m : ℕ) : ℝ) / (ONE_D : ℝ) := fun m => by
      rw [Nat.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (dyPowSqCe_sound (by positivity) le_rfl m) (Nat.cast_nonneg _)
    exact dyMulCe_sound (by positivity)
      (dyMulCe_sound hlog_nn le_rfl hlog)
      (dyMulCe_sound (by positivity) (hf n1) (dyMulCe_sound (by positivity) (hf n2) (hf n3)))

lemma jErr_norm_le_asy_decomp {n : ℕ} (hn : 61 ≤ n) {x cPhi invLa r2 r3 r4 : ℝ}
    (hx : 1 < x) (hc : 1 / Real.sqrt (4 * Real.pi * (1 + x)) ≤ cPhi)
    (hi : (lamInf x)⁻¹ ≤ invLa) (hcp_inv : cPhi / (4 * Real.sqrt 2) ≤ invLa)
    (hrho1 : (1 + x) / lamInf x ≤ 1)
    (hr2 : 0 ≤ r2) (hr2_sq : (1 + x) / lamInf x ≤ r2 ^ 2)
    (hr3 : 0 ≤ r3) (hr3_cb : ((1 + x) / lamInf x) ^ 2 ≤ r3 ^ 3)
    (hr4 : 0 ≤ r4) (hr4_q : ((1 + x) / lamInf x) ^ 3 ≤ r4 ^ 4) :
    polyNorm (JErr n) x / lamInf x ^ n ≤
      Real.sqrt 2 * cPhi * r2 ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) +
      2 * Real.sqrt 3 * cPhi * r3 ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) +
      invLa * Real.log n * r4 ^ n := by
  have hlam := lamInf_pos x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrho_nn : 0 ≤ (1 + x) / lamInf x := by positivity
  have hc_nn : 0 ≤ cPhi := le_trans (by positivity) hc
  have hbase := div_le_div_of_nonneg_right
    (polyNorm_JErr_le (show 1 ≤ n by omega) (by linarith : (0 : ℝ) ≤ x)) (pow_pos hlam n).le
  rw [sum_div] at hbase
  have hterm_eq : ∀ h ∈ n.divisors.erase 1,
      ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) * (1 + x) ^ (n - n / h) *
        (PKernel (n / h)).eval₂ (Rat.castHom ℝ) x / lamInf x ^ n =
      ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) * ((1 + x) / lamInf x) ^ (n - n / h) *
        ((PKernel (n / h)).eval₂ (Rat.castHom ℝ) x / lamInf x ^ (n / h)) := fun h hh => by
    have hdvd : h ∣ n := Nat.dvd_of_mem_divisors (mem_of_mem_erase hh)
    have hle : n / h ≤ n := Nat.div_le_self n h
    rw [div_pow, show lamInf x ^ n = lamInf x ^ (n - n / h) * lamInf x ^ (n / h) by
      rw [← pow_add, Nat.sub_add_cancel hle]]
    field_simp [(pow_pos hlam _).ne']
  rw [sum_congr rfl hterm_eq] at hbase
  have hpk_le : ∀ m : ℕ, 1 ≤ m →
      (PKernel m).eval₂ (Rat.castHom ℝ) x / lamInf x ^ m ≤
        cPhi / ((m : ℝ) ^ 2 * Real.sqrt m) := fun m hm => by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h1 := div_le_div_of_nonneg_right (PKernel_eval_le_lam hm hx) (pow_pos hlam m).le
    rw [div_div, mul_comm _ (lamInf x ^ m), ← div_div, div_self (pow_pos hlam m).ne',
        Real.sqrt_mul (by have := Real.pi_pos; positivity : 0 ≤ 4 * Real.pi * (1 + x))] at h1
    calc _ ≤ 1 / ((m : ℝ) ^ 2 * (Real.sqrt (4 * Real.pi * (1 + x)) * Real.sqrt m)) := h1
      _ = (1 / Real.sqrt (4 * Real.pi * (1 + x))) / ((m : ℝ) ^ 2 * Real.sqrt m) := by ring
      _ ≤ cPhi / ((m : ℝ) ^ 2 * Real.sqrt m) := div_le_div_of_nonneg_right hc (by positivity)
  set F : ℕ → ℝ := fun h =>
    ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) * ((1 + x) / lamInf x) ^ (n - n / h) *
      ((PKernel (n / h)).eval₂ (Rat.castHom ℝ) x / lamInf x ^ (n / h))
  have hF_nn : ∀ h, 0 ≤ F h := fun h => by
    dsimp only [F]; refine mul_nonneg (mul_nonneg (by positivity) (by positivity)) ?_
    rcases Nat.eq_zero_or_pos (n / h) with hz | hp
    · rw [hz]; unfold PKernel; simp
    · exact div_nonneg (PKernel_eval₂_pos hp (by linarith)).le (by positivity)
  have hpart : ∑ h ∈ n.divisors.erase 1, F h ≤
      (if 2 ∈ n.divisors then F 2 else 0) + (if 3 ∈ n.divisors then F 3 else 0) +
        ∑ h ∈ n.divisors.filter (fun h => 4 ≤ h), F h := by
    have hsub : n.divisors.erase 1 ⊆
        (n.divisors.filter (fun h => h = 2 ∨ h = 3)) ∪ n.divisors.filter (fun h => 4 ≤ h) := by
      intro h hh; rw [mem_union, mem_filter, mem_filter]
      have hd := mem_of_mem_erase hh
      have hne1 : h ≠ 1 := ne_of_mem_erase hh
      have hpos : 0 < h := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
      rcases (show h = 2 ∨ h = 3 ∨ 4 ≤ h by omega) with rfl | rfl | h4
      · exact Or.inl ⟨hd, Or.inl rfl⟩
      · exact Or.inl ⟨hd, Or.inr rfl⟩
      · exact Or.inr ⟨hd, h4⟩
    calc ∑ h ∈ n.divisors.erase 1, F h
        ≤ ∑ h ∈ (n.divisors.filter (fun h => h = 2 ∨ h = 3)) ∪ n.divisors.filter (fun h => 4 ≤ h), F h :=
          sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => hF_nn h
      _ = ∑ h ∈ n.divisors.filter (fun h => h = 2 ∨ h = 3), F h +
            ∑ h ∈ n.divisors.filter (fun h => 4 ≤ h), F h :=
          sum_union (Finset.disjoint_left.2 fun h h1 h2 => by
            rw [mem_filter] at h1 h2; omega)
      _ ≤ (if 2 ∈ n.divisors then F 2 else 0) + (if 3 ∈ n.divisors then F 3 else 0) +
            ∑ h ∈ n.divisors.filter (fun h => 4 ≤ h), F h := by
          gcongr
          refine le_of_eq ?_
          calc ∑ h ∈ n.divisors.filter (fun h => h = 2 ∨ h = 3), F h
              = ∑ h ∈ ({2, 3} : Finset ℕ), if h ∈ n.divisors then F h else 0 := by
                rw [← sum_filter]; congr 1; ext h; simp only [mem_filter, mem_insert, mem_singleton]; tauto
            _ = (if 2 ∈ n.divisors then F 2 else 0) + (if 3 ∈ n.divisors then F 3 else 0) := by
                rw [sum_insert (by decide), sum_singleton]
  have hF2 : (if 2 ∈ n.divisors then F 2 else 0) ≤
      Real.sqrt 2 * cPhi * r2 ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) := by
    split_ifs with h2
    · dsimp only [F]
      have hd2 : 2 ∣ n := Nat.dvd_of_mem_divisors h2
      have hm_eq : 2 * (n / 2) = n := Nat.mul_div_cancel' hd2
      have hsub_eq : n - n / 2 = n / 2 := by omega
      have htot2 : (2 : ℕ).totient = 1 := by decide
      rw [htot2, hsub_eq]
      have hrp : ((1 + x) / lamInf x) ^ (n / 2) ≤ r2 ^ n := by
        calc _ ≤ (r2 ^ 2) ^ (n / 2) := pow_le_pow_left₀ hrho_nn hr2_sq _
          _ = r2 ^ n := by rw [← pow_mul, hm_eq]
      have hm_r : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
        have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = n := by exact_mod_cast hm_eq
        linarith
      have hpk := hpk_le (n / 2) (by omega)
      rw [hm_r, Real.sqrt_div hn0.le] at hpk
      have hpk' : (PKernel (n / 2)).eval₂ (Rat.castHom ℝ) x / lamInf x ^ (n / 2) ≤
          4 * Real.sqrt 2 * cPhi / ((n : ℝ) ^ 2 * Real.sqrt n) := by
        refine le_trans hpk (le_of_eq ?_)
        field_simp [hn0.ne', (Real.sqrt_pos.2 hn0).ne', (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)).ne']
        ring
      calc ((1 : ℝ) / ((2 * 2 : ℕ) : ℝ)) * ((1 + x) / lamInf x) ^ (n / 2) *
              ((PKernel (n / 2)).eval₂ (Rat.castHom ℝ) x / lamInf x ^ (n / 2))
          ≤ (1 / 4 : ℝ) * r2 ^ n * (4 * Real.sqrt 2 * cPhi / ((n : ℝ) ^ 2 * Real.sqrt n)) := by
            push_cast; norm_num
            exact mul_le_mul (mul_le_mul_of_nonneg_left hrp (by norm_num)) hpk'
              (div_nonneg (PKernel_eval₂_pos (by omega) (by linarith)).le (by positivity)) (by positivity)
        _ = Real.sqrt 2 * cPhi * r2 ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) := by ring
    · positivity
  have hF3 : (if 3 ∈ n.divisors then F 3 else 0) ≤
      2 * Real.sqrt 3 * cPhi * r3 ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) := by
    split_ifs with h3
    · dsimp only [F]
      have hd3 : 3 ∣ n := Nat.dvd_of_mem_divisors h3
      have hm_eq : 3 * (n / 3) = n := Nat.mul_div_cancel' hd3
      have hsub_eq : n - n / 3 = 2 * (n / 3) := by omega
      have htot3 : (3 : ℕ).totient = 2 := by decide
      rw [htot3, hsub_eq]
      have hrp : ((1 + x) / lamInf x) ^ (2 * (n / 3)) ≤ r3 ^ n := by
        rw [pow_mul]
        calc _ ≤ (r3 ^ 3) ^ (n / 3) := pow_le_pow_left₀ (pow_nonneg hrho_nn 2) hr3_cb _
          _ = r3 ^ n := by rw [← pow_mul, hm_eq]
      have hm_r : ((n / 3 : ℕ) : ℝ) = (n : ℝ) / 3 := by
        have : (3 : ℝ) * ((n / 3 : ℕ) : ℝ) = n := by exact_mod_cast hm_eq
        linarith
      have hpk := hpk_le (n / 3) (by omega)
      rw [hm_r, Real.sqrt_div hn0.le] at hpk
      have hpk' : (PKernel (n / 3)).eval₂ (Rat.castHom ℝ) x / lamInf x ^ (n / 3) ≤
          9 * Real.sqrt 3 * cPhi / ((n : ℝ) ^ 2 * Real.sqrt n) := by
        refine le_trans hpk (le_of_eq ?_)
        field_simp [hn0.ne', (Real.sqrt_pos.2 hn0).ne', (Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)).ne']
        ring
      calc ((2 : ℝ) / ((3 * 3 : ℕ) : ℝ)) * ((1 + x) / lamInf x) ^ (2 * (n / 3)) *
              ((PKernel (n / 3)).eval₂ (Rat.castHom ℝ) x / lamInf x ^ (n / 3))
          ≤ (2 / 9 : ℝ) * r3 ^ n * (9 * Real.sqrt 3 * cPhi / ((n : ℝ) ^ 2 * Real.sqrt n)) := by
            push_cast; norm_num
            exact mul_le_mul (mul_le_mul_of_nonneg_left hrp (by norm_num)) hpk'
              (div_nonneg (PKernel_eval₂_pos (by omega) (by linarith)).le (by positivity)) (by positivity)
        _ = 2 * Real.sqrt 3 * cPhi * r3 ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) := by ring
    · positivity
  have hF4 : ∑ h ∈ n.divisors.filter (fun h => 4 ≤ h), F h ≤ invLa * Real.log n * r4 ^ n := by
    have hle_each : ∀ h ∈ n.divisors.filter (fun h => 4 ≤ h),
        F h ≤ ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) * (invLa * r4 ^ n) := fun h hh => by
      dsimp only [F]; rw [mem_filter] at hh
      have hdvd : h ∣ n := Nat.dvd_of_mem_divisors hh.1
      have hm1 : 1 ≤ n / h := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have h4sub : 3 * n ≤ 4 * (n - n / h) := by
        have hmul : h * (n / h) = n := Nat.mul_div_cancel' hdvd
        have : 4 * (n / h) ≤ n := le_trans (Nat.mul_le_mul_right _ hh.2) hmul.le
        omega
      have hrp : ((1 + x) / lamInf x) ^ (n - n / h) ≤ r4 ^ n := by
        have hq : (((1 + x) / lamInf x) ^ (n - n / h)) ^ 4 ≤ (r4 ^ n) ^ 4 := by
          calc (((1 + x) / lamInf x) ^ (n - n / h)) ^ 4
              = ((1 + x) / lamInf x) ^ ((n - n / h) * 4) := (pow_mul _ _ _).symm
            _ ≤ ((1 + x) / lamInf x) ^ (3 * n) :=
                pow_le_pow_of_le_one hrho_nn hrho1 (by omega)
            _ = (((1 + x) / lamInf x) ^ 3) ^ n := pow_mul _ _ _
            _ ≤ (r4 ^ 4) ^ n := pow_le_pow_left₀ (pow_nonneg hrho_nn 3) hr4_q n
            _ = r4 ^ (4 * n) := (pow_mul _ _ _).symm
            _ = (r4 ^ n) ^ 4 := by rw [mul_comm 4 n, pow_mul]
        exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (pow_nonneg hr4 n) hq
      have hpm : (PKernel (n / h)).eval₂ (Rat.castHom ℝ) x / lamInf x ^ (n / h) ≤ invLa := by
        rcases eq_or_lt_of_le hm1 with he1 | hm2
        · rw [← he1]; unfold PKernel; simp [pow_one, one_div]; exact hi
        · refine le_trans (hpk_le (n / h) hm1) (le_trans ?_ hcp_inv)
          refine div_le_div_of_nonneg_left hc_nn (by positivity) ?_
          have hmR : (2 : ℝ) ≤ ((n / h : ℕ) : ℝ) := by exact_mod_cast hm2
          have hsq2 : Real.sqrt 2 ≤ Real.sqrt ((n / h : ℕ) : ℝ) := Real.sqrt_le_sqrt hmR
          have hm2sq : (4 : ℝ) ≤ ((n / h : ℕ) : ℝ) ^ 2 := by nlinarith
          nlinarith [Real.sqrt_nonneg 2]
      calc ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) * ((1 + x) / lamInf x) ^ (n - n / h) *
              ((PKernel (n / h)).eval₂ (Rat.castHom ℝ) x / lamInf x ^ (n / h))
          ≤ ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) * r4 ^ n * invLa :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrp (by positivity)) hpm
              (div_nonneg (PKernel_eval₂_pos hm1 (by linarith)).le (by positivity)) (by positivity)
        _ = ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) * (invLa * r4 ^ n) := by ring
    calc ∑ h ∈ n.divisors.filter (fun h => 4 ≤ h), F h
        ≤ ∑ h ∈ n.divisors.filter (fun h => 4 ≤ h),
            ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) * (invLa * r4 ^ n) := sum_le_sum hle_each
      _ = (∑ h ∈ n.divisors.filter (fun h => 4 ≤ h), ((h.totient : ℝ) / ((h * h : ℕ) : ℝ))) *
            (invLa * r4 ^ n) := (sum_mul _ _ _).symm
      _ ≤ Real.log n * (invLa * r4 ^ n) :=
          mul_le_mul_of_nonneg_right (sum_divisors_ge4_totient_le_log (by omega))
            (mul_nonneg (le_trans (by positivity) hi) (pow_nonneg hr4 n))
      _ = invLa * Real.log n * r4 ^ n := by ring
  linarith [hbase, hpart, hF2, hF3, hF4]

/-! ### 4. ODE Split, Uniform Coefficient Bounds & `zone2_interval_sound` -/

lemma mul_X_sub_one_coeff_split {n s m : ℕ} (hn : 1 ≤ n) :
    -(∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
        ((PKernel n).coeff r : ℝ) * max ((RPoly s).coeff (m - r) : ℝ) 0) -
      (∑ r ∈ Icc 1 m,
        ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0) ≤
      (((X - 1) * PKernel n * RPoly s).coeff m : ℝ) := by
  set r0 := (n - 1) / 4 + 1
  change -(∑ r ∈ range (min (m + 1) (r0 + 1)),
      ((PKernel n).coeff r : ℝ) * max ((RPoly s).coeff (m - r) : ℝ) 0) -
    (∑ r ∈ Icc 1 m,
      ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0) ≤
    (((X - 1) * PKernel n * RPoly s).coeff m : ℝ)
  rw [coeff_mul]
  have hanti : ∑ ij ∈ antidiagonal m, ((X - 1) * PKernel n).coeff ij.1 * (RPoly s).coeff ij.2 =
      ∑ r ∈ range (m + 1), ((X - 1) * PKernel n).coeff r * (RPoly s).coeff (m - r) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((X - 1) * PKernel n).coeff i * (RPoly s).coeff j) m
  rw [hanti, Rat.cast_sum]
  have hxs : ∀ r : ℕ, (((X - 1) * PKernel n).coeff r : ℝ) =
      (if r = 0 then 0 else ((PKernel n).coeff (r - 1) : ℝ)) - ((PKernel n).coeff r : ℝ) := fun r => by
    rw [sub_mul, one_mul, coeff_sub, Rat.cast_sub]
    rcases r with _ | r'
    · simp
    · simp [Polynomial.coeff_X_mul]
  have hsum_pos : ∑ r ∈ range (min (m + 1) (r0 + 1)),
        ((PKernel n).coeff r : ℝ) * max ((RPoly s).coeff (m - r) : ℝ) 0 =
      ∑ r ∈ range (m + 1), if r ≤ r0 then
        ((PKernel n).coeff r : ℝ) * max ((RPoly s).coeff (m - r) : ℝ) 0 else 0 := by
    rw [← sum_filter]; refine sum_congr (by ext r; simp only [mem_range, mem_filter]; omega) fun _ _ => rfl
  have hsum_neg : ∑ r ∈ Icc 1 m,
        ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0 =
      ∑ r ∈ range (m + 1), if r = 0 then 0 else
        ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0 := by
    rw [show (∑ r ∈ range (m + 1), if r = 0 then 0 else
          ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0) =
        ∑ r ∈ (range (m + 1)).filter (fun r => r ≠ 0),
          ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0 by
      rw [sum_filter]; refine sum_congr rfl fun r _ => by split_ifs <;> simp_all]
    exact sum_congr (by ext r; simp only [mem_Icc, mem_filter, mem_range]; omega) fun _ _ => rfl
  rw [hsum_pos, hsum_neg, ← sum_neg_distrib, sub_eq_add_neg, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [Rat.cast_mul, hxs r]
  set b : ℝ := ((RPoly s).coeff (m - r) : ℝ)
  set bp : ℝ := max b 0
  set bn : ℝ := max (-b) 0
  have hbp : 0 ≤ bp := le_max_right _ _
  have hbn : 0 ≤ bn := le_max_right _ _
  have hb_eq : b = bp - bn := by
    dsimp only [bp, bn]
    rcases le_total b 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hpr : (0 : ℝ) ≤ ((PKernel n).coeff r : ℝ) := by exact_mod_cast PKernel_coeff_nonneg n r
  have hpr1 : (0 : ℝ) ≤ ((PKernel n).coeff (r - 1) : ℝ) := by exact_mod_cast PKernel_coeff_nonneg n (r - 1)
  rw [hb_eq]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp only [Nat.zero_le, ↓reduceIte]; nlinarith
  · simp only [show r ≠ 0 by omega, ↓reduceIte]
    by_cases hle : r ≤ r0
    · simp only [hle, ↓reduceIte]; nlinarith
    · simp only [hle, ↓reduceIte]
      have hanti : ((PKernel n).coeff r : ℝ) ≤ ((PKernel n).coeff (r - 1) : ℝ) := by
        exact_mod_cast PKernel_coeff_anti_darroch hn (by dsimp only [r0] at hle; omega)
      nlinarith

lemma RPoly_ode_coeff_eq {d m : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * ((RPoly d).coeff m : ℝ) =
      (d : ℝ) * ((PKernel d).coeff m : ℝ) + (d : ℝ) * ((JErr d).coeff m : ℝ) +
      ∑ n ∈ Ico 1 d, (n : ℝ) * (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) := by
  have h := congrArg (fun P => (P.coeff m : ℝ)) (RPoly_ode hd)
  rw [JPoly_eq_PKernel_add_JErr hd, mul_add, mul_sum] at h
  simp only [coeff_add, coeff_C_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] at h
  rw [h]; congr 1
  have hcs : ((∑ n ∈ Ico 1 d, (X - 1) * (C (n : ℚ) * JPoly n * RPoly (d - n))).coeff m : ℝ) =
      ∑ n ∈ Ico 1 d, (((X - 1) * (C (n : ℚ) * JPoly n * RPoly (d - n))).coeff m : ℝ) := by
    have hq : (∑ n ∈ Ico 1 d, (X - 1) * (C (n : ℚ) * JPoly n * RPoly (d - n))).coeff m =
        ∑ n ∈ Ico 1 d, ((X - 1) * (C (n : ℚ) * JPoly n * RPoly (d - n))).coeff m := by
      exact map_sum (Polynomial.lcoeff ℚ m) _ _
    rw [hq, Rat.cast_sum]
  rw [hcs]; refine sum_congr rfl fun n _ => ?_
  have heq : (X - 1) * (C (n : ℚ) * JPoly n * RPoly (d - n)) =
      C (n : ℚ) * ((X - 1) * JPoly n * RPoly (d - n)) := by ring
  rw [heq, coeff_C_mul, Rat.cast_mul, Rat.cast_natCast]

lemma small_J_123_coeffs (P : Polynomial ℚ) {m : ℕ} (hm : 1 ≤ m) :
    ((X - 1) * JPoly 1 * P).coeff m = P.coeff (m - 1) - P.coeff m ∧
    (2 : ℚ) * ((X - 1) * JPoly 2 * P).coeff m =
      (if 2 ≤ m then P.coeff (m - 2) else 0) - P.coeff m ∧
    (3 : ℚ) * ((X - 1) * JPoly 3 * P).coeff m =
      (if 3 ≤ m then P.coeff (m - 3) else 0) + 3 * P.coeff (m - 1) - 4 * P.coeff m := by
  have h1 : (X - 1) * JPoly 1 * P = X * P - P := by rw [JPoly_one]; ring
  have h2 : C (2 : ℚ) * ((X - 1) * JPoly 2 * P) = X ^ 2 * P - P := by
    rw [JPoly_two]; rw [show C (2 : ℚ) * ((X - 1) * (C (1 / 2 : ℚ) * (1 + X)) * P) =
      (C (2 : ℚ) * C (1 / 2 : ℚ)) * ((X - 1) * (1 + X) * P) by ring, ← map_mul]
    norm_num; ring
  have h3 : C (3 : ℚ) * ((X - 1) * JPoly 3 * P) = X ^ 3 * P + C 3 * (X * P) - C 4 * P := by
    rw [JPoly_three]; rw [show C (3 : ℚ) * ((X - 1) * (C (1 / 3 : ℚ) * (4 + X + X ^ 2)) * P) =
      (C (3 : ℚ) * C (1 / 3 : ℚ)) * ((X - 1) * (4 + X + X ^ 2) * P) by ring, ← map_mul]
    norm_num; simp only [map_ofNat]; ring
  have hxm1 : (X * P).coeff m = P.coeff (m - 1) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [Polynomial.coeff_X_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, coeff_sub, hxm1]
  · have := congrArg (fun Q => Q.coeff m) h2
    simp only [coeff_C_mul, coeff_sub, coeff_X_pow_mul'] at this; exact this
  · have := congrArg (fun Q => Q.coeff m) h3
    simp only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_pow_mul', hxm1] at this; exact this

lemma kb_bound_generic {c : Z2Cert} {x : ℝ} {vR : ℕ → ℝ}
    {hrem kjs kjRest sm r25s isqs cups jmSm jmH kb : ℕ}
    (hx : 1 < x) (hsm : 115 ≤ sm)
    (hv_nn : ∀ k, 1 ≤ k → 0 ≤ vR k)
    (hr_maj : ∀ s, 1 ≤ s → (1 + x) * polyNorm (RPoly s) x / lamInf x ^ s ≤ expRec vR s)
    (hh_hi : ∀ t ≤ 20, expRec vR t ≤ (c.hHiTab.getD t 0 : ℝ) / (ONE_D : ℝ))
    (hh_rem : ∀ M, ∑ t ∈ Icc 21 M, expRec vR t ≤ (hrem : ℝ) / (ONE_D : ℝ))
    (hch : ∀ t, 30 ≤ t → expRec vR t * ((t : ℝ) ^ 2 * Real.sqrt t) ≤ (c.ch : ℝ) / (ONE_D : ℝ))
    (hpk_lam : ∀ n, 1 ≤ n → (PKernel n).eval₂ (Rat.castHom ℝ) x / lamInf x ^ n ≤
      ((c.cPhi : ℝ) / (ONE_D : ℝ)) / ((n : ℝ) ^ 2 * Real.sqrt n))
    (hcup : ∀ n, sm - sm / 2 ≤ n → ∀ r,
      ((PKernel n).coeff r : ℝ) * x ^ r ≤
        (((cups : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hjm_sm : ∀ n, sm - 20 ≤ n → (n : ℝ) ^ 3 * (polyNorm (JErr n) x / lamInf x ^ n) ≤ (jmSm : ℝ) / (ONE_D : ℝ))
    (hjm_h : ∀ n, sm - sm / 2 ≤ n → (n : ℝ) ^ 3 * (polyNorm (JErr n) x / lamInf x ^ n) ≤ (jmH : ℝ) / (ONE_D : ℝ))
    (hkjs : ∑ n ∈ Icc (1 : ℕ) 20, (n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n) ≤ (kjs : ℝ) / (ONE_D : ℝ))
    (hkjRest : ∀ M : ℕ, ∑ n ∈ Icc (21 : ℕ) M, (n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n) ≤ (kjRest : ℝ) / (ONE_D : ℝ))
    (hr25 : ((sm : ℝ) / ((sm - 20 : ℕ) : ℝ)) ^ 2 * Real.sqrt ((sm : ℝ) / ((sm - 20 : ℕ) : ℝ)) ≤
      (r25s : ℝ) / (ONE_D : ℝ))
    (hisq : (Real.sqrt (sm : ℝ))⁻¹ ≤ (isqs : ℝ) / (ONE_D : ℝ))
    (hkb_ok : mkKbNat c hrem kjs kjRest sm r25s isqs cups jmSm jmH ≤ kb) :
    ∀ s, sm ≤ s → ∀ k,
      (s : ℝ) ^ 3 * (|((RPoly s).coeff k : ℝ)| * x ^ k / lamInf x ^ s) ≤ (kb : ℝ) / (ONE_D : ℝ) := by
  intro s hs k
  have hO := one_d_pos
  have hlam := lamInf_pos x
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hode := RPoly_ode_coeff_eq (d := s) (m := k) (by omega)
  have hpk_peak : ∀ n, sm - sm / 2 ≤ n → ∀ r,
      (n : ℝ) ^ 3 * (|((PKernel n).coeff r : ℝ)| * x ^ r / lamInf x ^ n) ≤
        ((dyMulCe cups c.cPhi : ℕ) : ℝ) / (ONE_D : ℝ) := fun n hn r => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [abs_of_nonneg (by exact_mod_cast PKernel_coeff_nonneg n r)]
    have h1 := hcup n hn r
    have h2 := hpk_lam n (by omega)
    have h3 : ((PKernel n).coeff r : ℝ) * x ^ r / lamInf x ^ n ≤
        (((cups : ℝ) / (ONE_D : ℝ)) * ((c.cPhi : ℝ) / (ONE_D : ℝ))) / (n : ℝ) ^ 3 := by
      calc ((PKernel n).coeff r : ℝ) * x ^ r / lamInf x ^ n
          ≤ (((cups : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) *
              ((PKernel n).eval₂ (Rat.castHom ℝ) x / lamInf x ^ n) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 (pow_pos hlam n).le
        _ ≤ (((cups : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) *
              (((c.cPhi : ℝ) / (ONE_D : ℝ)) / ((n : ℝ) ^ 2 * Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (((cups : ℝ) / (ONE_D : ℝ)) * ((c.cPhi : ℝ) / (ONE_D : ℝ))) / (n : ℝ) ^ 3 := by
            have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
            field_simp [hn0.ne', (Real.sqrt_pos.2 hn0).ne']
            ring_nf; rw [hsq]
    calc (n : ℝ) ^ 3 * (((PKernel n).coeff r : ℝ) * x ^ r / lamInf x ^ n)
        ≤ ((cups : ℝ) / (ONE_D : ℝ)) * ((c.cPhi : ℝ) / (ONE_D : ℝ)) := by
          have := mul_le_mul_of_nonneg_left h3 (pow_pos hn0 3).le
          rwa [mul_div_cancel₀ _ (pow_pos hn0 3).ne'] at this
      _ ≤ (dyMulCe cups c.cPhi : ℝ) / (ONE_D : ℝ) := dyMulCe_sound (by positivity) le_rfl le_rfl
  -- Split ODE coefficient into s*PKernel, s*JErr, large n (small t ≤ s/2), small n (large t > s/2)
  have htri : |((RPoly s).coeff k : ℝ)| * x ^ k / lamInf x ^ s ≤
      |((PKernel s).coeff k : ℝ)| * x ^ k / lamInf x ^ s +
      |((JErr s).coeff k : ℝ)| * x ^ k / lamInf x ^ s +
      ∑ n ∈ Ico 1 s, ((n : ℝ) / (s : ℝ)) *
        (|(((X - 1) * JPoly n * RPoly (s - n)).coeff k : ℝ)| * x ^ k / lamInf x ^ s) := by
    have ha : (s : ℝ) * |((RPoly s).coeff k : ℝ)| ≤
        (s : ℝ) * |((PKernel s).coeff k : ℝ)| + (s : ℝ) * |((JErr s).coeff k : ℝ)| +
        ∑ n ∈ Ico 1 s, (n : ℝ) * |(((X - 1) * JPoly n * RPoly (s - n)).coeff k : ℝ)| := by
      have h1 := abs_add_le ((s : ℝ) * ((PKernel s).coeff k : ℝ) + (s : ℝ) * ((JErr s).coeff k : ℝ))
        (∑ n ∈ Ico 1 s, (n : ℝ) * (((X - 1) * JPoly n * RPoly (s - n)).coeff k : ℝ))
      have h2 := abs_add_le ((s : ℝ) * ((PKernel s).coeff k : ℝ)) ((s : ℝ) * ((JErr s).coeff k : ℝ))
      have h3 := abs_sum_le_sum_abs
        (fun n : ℕ => (n : ℝ) * (((X - 1) * JPoly n * RPoly (s - n)).coeff k : ℝ)) (Ico 1 s)
      rw [← hode, abs_mul, abs_of_pos hs0] at h1
      simp only [abs_mul, abs_of_pos hs0] at h2
      have h3' : |∑ n ∈ Ico 1 s, (n : ℝ) * (((X - 1) * JPoly n * RPoly (s - n)).coeff k : ℝ)| ≤
          ∑ n ∈ Ico 1 s, (n : ℝ) * |(((X - 1) * JPoly n * RPoly (s - n)).coeff k : ℝ)| := by
        refine le_trans h3 (le_of_eq (sum_congr rfl fun n _ => ?_))
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      linarith
    have hm := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (pow_nonneg (by linarith : (0 : ℝ) ≤ x) k))
      (mul_pos hs0 (pow_pos hlam s)).le
    have hlhs : (s : ℝ) * |((RPoly s).coeff k : ℝ)| * x ^ k / ((s : ℝ) * lamInf x ^ s) =
        |((RPoly s).coeff k : ℝ)| * x ^ k / lamInf x ^ s := by
      field_simp [hs0.ne', (pow_pos hlam s).ne']
    rw [hlhs, add_mul, add_mul, add_div, add_div, sum_mul, sum_div] at hm
    refine le_trans hm (le_of_eq ?_)
    congr 1
    · congr 1 <;> field_simp [hs0.ne', (pow_pos hlam s).ne']
    · refine sum_congr rfl fun n _ => ?_; field_simp [hs0.ne', (pow_pos hlam s).ne']
  have hdisj : Ico 1 s = Icc 1 ((s - 1) / 2) ∪ Icc ((s - 1) / 2 + 1) (s - 1) := by
    ext n; simp only [mem_Ico, mem_union, mem_Icc]; omega
  rw [hdisj, sum_union (Finset.disjoint_left.2 fun n h1 h2 => by rw [mem_Icc] at h1 h2; omega)] at htri
  -- Part A: small t = s - n ∈ [1, s/2] (i.e. n ∈ [(s-1)/2 + 1, s-1])
  have hsm_bd0 : 1 + ∑ t ∈ Icc 1 20, expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2 ≤
      ((ONE_D + sumUpTo (fun t => dyDivCe (c.hHiTab.getD t 0 * sm * sm) ((sm - t) * (sm - t))) 20 : ℕ) : ℝ) /
        (ONE_D : ℝ) := by
    rw [Nat.cast_add, add_div, div_self hO.ne']
    gcongr
    refine sum_Icc1_le_sumUpTo_div fun t ht1 ht20 => ?_
    have hrt := rat_mono_sub (d := s) (d0 := sm) (t := t) hs (by omega)
    have hht := hh_hi t ht20
    have hsmt : (0 : ℝ) < ((sm - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < sm - t by omega)
    calc expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2
        ≤ ((c.hHiTab.getD t 0 : ℝ) / (ONE_D : ℝ)) * ((sm : ℝ) / ((sm - t : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul hht (pow_le_pow_left₀ (by positivity) hrt 2) (by positivity) (by positivity)
      _ = (((c.hHiTab.getD t 0 * sm * sm : ℕ) : ℝ) / (((sm - t) * (sm - t) : ℕ) : ℝ)) / (ONE_D : ℝ) := by
          push_cast; field_simp [hO.ne', hsmt.ne']
      _ ≤ (dyDivCe (c.hHiTab.getD t 0 * sm * sm) ((sm - t) * (sm - t)) : ℝ) / (ONE_D : ℝ) :=
          dyDivCe_div_oneD (Nat.mul_pos (by omega) (by omega))
  unfold mkKbNat at hkb_ok; dsimp only at hkb_ok
  generalize hsm_gen : ONE_D + sumUpTo (fun t => dyDivCe (c.hHiTab.getD t 0 * sm * sm) ((sm - t) * (sm - t))) 20 = hsmNat at hsm_bd0 hkb_ok
  have hsm_bd := hsm_bd0; clear hsm_gen hsm_bd0
  have hpartA :
      (s : ℝ) ^ 3 * (|((PKernel s).coeff k : ℝ)| * x ^ k / lamInf x ^ s) +
      (s : ℝ) ^ 3 * (|((JErr s).coeff k : ℝ)| * x ^ k / lamInf x ^ s) +
      (s : ℝ) ^ 3 * ∑ n ∈ Icc ((s - 1) / 2 + 1) (s - 1), ((n : ℝ) / (s : ℝ)) *
        (|(((X - 1) * JPoly n * RPoly (s - n)).coeff k : ℝ)| * x ^ k / lamInf x ^ s) ≤
      (dyMulCe (dyMulCe cups c.cPhi) (hsmNat + 4 * hrem) : ℝ) / (ONE_D : ℝ) +
      ((dyMulCe jmSm hsmNat : ℝ) / (ONE_D : ℝ) + 4 * ((dyMulCe jmH hrem : ℝ) / (ONE_D : ℝ))) := by
    have hbij : ∑ n ∈ Icc ((s - 1) / 2 + 1) (s - 1), ((n : ℝ) / (s : ℝ)) *
          (|(((X - 1) * JPoly n * RPoly (s - n)).coeff k : ℝ)| * x ^ k / lamInf x ^ s) =
        ∑ t ∈ Icc 1 (s / 2), (((s - t : ℕ) : ℝ) / (s : ℝ)) *
          (|(((X - 1) * JPoly (s - t) * RPoly t).coeff k : ℝ)| * x ^ k / lamInf x ^ s) :=
      sum_bij (fun n _ => s - n) (fun n hn => mem_Icc.2 (by rw [mem_Icc] at hn; omega))
        (fun n1 h1 n2 h2 h => by rw [mem_Icc] at h1 h2; omega)
        (fun t ht => ⟨s - t, mem_Icc.2 (by rw [mem_Icc] at ht; omega), by rw [mem_Icc] at ht; omega⟩)
        (fun n hn => by rw [mem_Icc] at hn; rw [Nat.sub_sub_self (by omega)])
    rw [hbij, mul_sum]
    have hterm : ∀ t ∈ Icc 1 (s / 2),
        (s : ℝ) ^ 3 * ((((s - t : ℕ) : ℝ) / (s : ℝ)) *
          (|(((X - 1) * JPoly (s - t) * RPoly t).coeff k : ℝ)| * x ^ k / lamInf x ^ s)) ≤
        ((dyMulCe cups c.cPhi : ℝ) / (ONE_D : ℝ)) * (expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2) +
        (((s - t : ℕ) : ℝ) ^ 3 * (polyNorm (JErr (s - t)) x / lamInf x ^ (s - t))) *
          (expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2) := fun t ht => by
      rw [mem_Icc] at ht
      set n := s - t
      have hn_ge : sm - sm / 2 ≤ n := by dsimp only [n]; omega
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlam_s : lamInf x ^ s = lamInf x ^ n * lamInf x ^ t := by
        rw [← pow_add, show n + t = s by dsimp only [n]; omega]
      have hsplit_j : (X - 1) * JPoly n * RPoly t =
          PKernel n * ((X - 1) * RPoly t) + ((X - 1) * RPoly t) * JErr n := by
        rw [JPoly_eq_PKernel_add_JErr (by omega : 1 ≤ n)]; ring
      have hpn_xr : polyNorm ((X - 1) * RPoly t) x / lamInf x ^ t ≤ expRec vR t := by
        calc polyNorm ((X - 1) * RPoly t) x / lamInf x ^ t
            ≤ (polyNorm (X - 1) x * polyNorm (RPoly t) x) / lamInf x ^ t :=
              div_le_div_of_nonneg_right (polyNorm_mul_le _ _ (by linarith)) (pow_pos hlam t).le
          _ = (1 + x) * polyNorm (RPoly t) x / lamInf x ^ t := by
              rw [polyNorm_X_sub_one (by linarith)]
          _ ≤ expRec vR t := hr_maj t ht.1
      have h1 : |((PKernel n * ((X - 1) * RPoly t)).coeff k : ℝ)| * x ^ k / lamInf x ^ s ≤
          (((dyMulCe cups c.cPhi : ℝ) / (ONE_D : ℝ)) / (n : ℝ) ^ 3) * expRec vR t := by
        have hM : ∀ r, |((PKernel n).coeff r : ℝ)| * x ^ r ≤
            (((dyMulCe cups c.cPhi : ℝ) / (ONE_D : ℝ)) / (n : ℝ) ^ 3) * lamInf x ^ n := fun r => by
          have hp := hpk_peak n hn_ge r
          rw [mul_div_assoc', div_le_iff₀ (pow_pos hlam n)] at hp
          rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hn0 3), mul_comm]
          exact hp
        have hab := abs_mul_coeff_mul_pow_le_peak (PKernel n) ((X - 1) * RPoly t) (by linarith only [hx]) hM k
        rw [hlam_s]
        calc _ ≤ ((((dyMulCe cups c.cPhi : ℝ) / (ONE_D : ℝ)) / (n : ℝ) ^ 3) * lamInf x ^ n *
                  polyNorm ((X - 1) * RPoly t) x) / (lamInf x ^ n * lamInf x ^ t) :=
                div_le_div_of_nonneg_right hab (by positivity)
          _ = (((dyMulCe cups c.cPhi : ℝ) / (ONE_D : ℝ)) / (n : ℝ) ^ 3) *
                (polyNorm ((X - 1) * RPoly t) x / lamInf x ^ t) := by
                field_simp [(pow_pos hlam n).ne', (pow_pos hlam t).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hpn_xr (by positivity)
      have h2 : |((((X - 1) * RPoly t) * JErr n).coeff k : ℝ)| * x ^ k / lamInf x ^ s ≤
          (polyNorm (JErr n) x / lamInf x ^ n) * expRec vR t := by
        have hab := le_trans (abs_coeff_mul_pow_le_polyNorm (((X - 1) * RPoly t) * JErr n) (x := x) (by linarith only [hx]) k)
          (polyNorm_mul_le ((X - 1) * RPoly t) (JErr n) (x := x) (by linarith only [hx]))
        rw [hlam_s]
        calc _ ≤ (polyNorm ((X - 1) * RPoly t) x * polyNorm (JErr n) x) / (lamInf x ^ n * lamInf x ^ t) :=
                div_le_div_of_nonneg_right hab (by positivity)
          _ = (polyNorm (JErr n) x / lamInf x ^ n) * (polyNorm ((X - 1) * RPoly t) x / lamInf x ^ t) := by
                ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpn_xr (div_nonneg (polyNorm_nonneg _ (by linarith only [hx])) (by positivity))
      have hsum_abs : |(((X - 1) * JPoly n * RPoly t).coeff k : ℝ)| * x ^ k / lamInf x ^ s ≤
          (((dyMulCe cups c.cPhi : ℝ) / (ONE_D : ℝ)) / (n : ℝ) ^ 3 +
           polyNorm (JErr n) x / lamInf x ^ n) * expRec vR t := by
        rw [hsplit_j, coeff_add, Rat.cast_add]
        have ht0 := abs_add_le ((PKernel n * ((X - 1) * RPoly t)).coeff k : ℝ)
          ((((X - 1) * RPoly t) * JErr n).coeff k : ℝ)
        have hmul := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right ht0 (pow_nonneg (by linarith only [hx] : (0 : ℝ) ≤ x) k)) (pow_pos hlam s).le
        rw [add_mul, add_div] at hmul
        rw [add_mul]; exact le_trans hmul (add_le_add h1 h2)
      have halg : ∀ A B C : ℝ,
          (s : ℝ) ^ 3 * (((n : ℝ) / (s : ℝ)) * ((A / (n : ℝ) ^ 3 + B) * C)) =
          A * (C * ((s : ℝ) / (n : ℝ)) ^ 2) + ((n : ℝ) ^ 3 * B) * (C * ((s : ℝ) / (n : ℝ)) ^ 2) := fun A B C => by
        field_simp [hs0.ne', hn0.ne']
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_abs (by positivity)) (by positivity)) ?_
      exact le_of_eq (halg _ _ _)
    have hs_pk := hpk_peak s (by omega) k
    have hs_je : (s : ℝ) ^ 3 * (|((JErr s).coeff k : ℝ)| * x ^ k / lamInf x ^ s) ≤
        (jmSm : ℝ) / (ONE_D : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (abs_coeff_mul_pow_le_polyNorm _ (by linarith) k) (pow_pos hlam s).le)
        (by positivity)) (hjm_sm s (by omega))
    have hsp_t : Icc 1 (s / 2) = Icc 1 20 ∪ Icc 21 (s / 2) := by
      ext t; simp only [mem_Icc, mem_union]; omega
    have hdisj_t : Disjoint (Icc 1 20) (Icc 21 (s / 2)) :=
      Finset.disjoint_left.2 fun t h1 h2 => by rw [mem_Icc] at h1 h2; omega
    have hrem4 : ∑ t ∈ Icc 21 (s / 2), expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2 ≤
        4 * ((hrem : ℝ) / (ONE_D : ℝ)) := by
      calc _ ≤ ∑ t ∈ Icc 21 (s / 2), expRec vR t * 4 := sum_le_sum fun t ht => by
              rw [mem_Icc] at ht
              have h2 : (s : ℝ) / ((s - t : ℕ) : ℝ) ≤ 2 := by
                rw [div_le_iff₀ (by exact_mod_cast (show 0 < s - t by omega))]
                exact_mod_cast (show s ≤ 2 * (s - t) by omega)
              exact mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ (s : ℝ) / ((s - t : ℕ) : ℝ) by positivity])
                (expRec_nonneg hv_nn t)
        _ = 4 * ∑ t ∈ Icc 21 (s / 2), expRec vR t := by rw [← sum_mul, mul_comm]
        _ ≤ 4 * ((hrem : ℝ) / (ONE_D : ℝ)) := mul_le_mul_of_nonneg_left (hh_rem (s / 2)) (by norm_num)
    have hsum_all := sum_le_sum hterm
    rw [sum_add_distrib, hsp_t, sum_union hdisj_t, sum_union hdisj_t, sum_union hdisj_t] at hsum_all
    have hmain_le : (s : ℝ) ^ 3 * (|((PKernel s).coeff k : ℝ)| * x ^ k / lamInf x ^ s) +
        (∑ t ∈ Icc 1 20, ((dyMulCe cups c.cPhi : ℝ) / (ONE_D : ℝ)) * (expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2) +
         ∑ t ∈ Icc 21 (s / 2), ((dyMulCe cups c.cPhi : ℝ) / (ONE_D : ℝ)) * (expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2)) ≤
        (dyMulCe (dyMulCe cups c.cPhi) (hsmNat + 4 * hrem) : ℝ) / (ONE_D : ℝ) := by
      rw [← mul_sum, ← mul_sum]
      calc _ ≤ ((dyMulCe cups c.cPhi : ℝ) / (ONE_D : ℝ)) *
              ((1 + ∑ t ∈ Icc 1 20, expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2) +
               ∑ t ∈ Icc 21 (s / 2), expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2) := by linarith [hs_pk]
        _ ≤ ((dyMulCe cups c.cPhi : ℝ) / (ONE_D : ℝ)) * (((hsmNat + 4 * hrem : ℕ) : ℝ) / (ONE_D : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            push_cast; rw [add_div, mul_div_assoc]; linarith [hsm_bd, hrem4]
        _ ≤ _ := dyMulCe_sound (by positivity) le_rfl le_rfl
    have hje_sm_le : (s : ℝ) ^ 3 * (|((JErr s).coeff k : ℝ)| * x ^ k / lamInf x ^ s) +
        ∑ t ∈ Icc 1 20, (((s - t : ℕ) : ℝ) ^ 3 * (polyNorm (JErr (s - t)) x / lamInf x ^ (s - t))) *
          (expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2) ≤
        (dyMulCe jmSm hsmNat : ℝ) / (ONE_D : ℝ) := by
      have h1 : ∑ t ∈ Icc 1 20, (((s - t : ℕ) : ℝ) ^ 3 * (polyNorm (JErr (s - t)) x / lamInf x ^ (s - t))) *
            (expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2) ≤
          ((jmSm : ℝ) / (ONE_D : ℝ)) * ∑ t ∈ Icc 1 20, expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2 := by
        rw [mul_sum]; refine sum_le_sum fun t ht => ?_; rw [mem_Icc] at ht
        exact mul_le_mul_of_nonneg_right (hjm_sm (s - t) (by omega))
          (mul_nonneg (expRec_nonneg hv_nn t) (by positivity))
      calc _ ≤ ((jmSm : ℝ) / (ONE_D : ℝ)) * (1 + ∑ t ∈ Icc 1 20, expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2) := by
              linarith [hs_je, h1]
        _ ≤ ((jmSm : ℝ) / (ONE_D : ℝ)) * ((hsmNat : ℝ) / (ONE_D : ℝ)) :=
            mul_le_mul_of_nonneg_left hsm_bd (by positivity)
        _ ≤ _ := dyMulCe_sound (by positivity) le_rfl le_rfl
    have hje_hi_le : ∑ t ∈ Icc 21 (s / 2),
          (((s - t : ℕ) : ℝ) ^ 3 * (polyNorm (JErr (s - t)) x / lamInf x ^ (s - t))) *
            (expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2) ≤
        4 * ((dyMulCe jmH hrem : ℝ) / (ONE_D : ℝ)) := by
      have h1 : ∑ t ∈ Icc 21 (s / 2),
            (((s - t : ℕ) : ℝ) ^ 3 * (polyNorm (JErr (s - t)) x / lamInf x ^ (s - t))) *
              (expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2) ≤
          ((jmH : ℝ) / (ONE_D : ℝ)) * ∑ t ∈ Icc 21 (s / 2), expRec vR t * ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2 := by
        rw [mul_sum]; refine sum_le_sum fun t ht => ?_; rw [mem_Icc] at ht
        exact mul_le_mul_of_nonneg_right (hjm_h (s - t) (by omega))
          (mul_nonneg (expRec_nonneg hv_nn t) (by positivity))
      calc _ ≤ ((jmH : ℝ) / (ONE_D : ℝ)) * (4 * ((hrem : ℝ) / (ONE_D : ℝ))) :=
              le_trans h1 (mul_le_mul_of_nonneg_left hrem4 (by positivity))
        _ = 4 * (((jmH : ℝ) / (ONE_D : ℝ)) * ((hrem : ℝ) / (ONE_D : ℝ))) := by ring
        _ ≤ 4 * ((dyMulCe jmH hrem : ℝ) / (ONE_D : ℝ)) :=
            mul_le_mul_of_nonneg_left (dyMulCe_sound (by positivity) le_rfl le_rfl) (by norm_num)
    rw [hsp_t, sum_union hdisj_t]
    linarith only [hsum_all, hmain_le, hje_sm_le, hje_hi_le]
  -- Part B: small n ∈ [1, (s-1)/2] (large t = s - n ≥ 58 ≥ 30)
  have hpartB :
      (s : ℝ) ^ 3 * ∑ n ∈ Icc 1 ((s - 1) / 2), ((n : ℝ) / (s : ℝ)) *
        (|(((X - 1) * JPoly n * RPoly (s - n)).coeff k : ℝ)| * x ^ k / lamInf x ^ s) ≤
      (dyMulCe (dyMulCe (dyMulCe r25s kjs + dyMulCe z2Sq32Hi kjRest) c.ch) isqs : ℝ) / (ONE_D : ℝ) := by
    rw [mul_sum]
    have hsp_n : Icc 1 ((s - 1) / 2) = Icc 1 20 ∪ Icc 21 ((s - 1) / 2) := by
      ext n; simp only [mem_Icc, mem_union]; omega
    have htermB : ∀ n ∈ Icc 1 ((s - 1) / 2),
        (s : ℝ) ^ 3 * (((n : ℝ) / (s : ℝ)) *
          (|(((X - 1) * JPoly n * RPoly (s - n)).coeff k : ℝ)| * x ^ k / lamInf x ^ s)) ≤
        (((s : ℝ) / ((s - n : ℕ) : ℝ)) ^ 2 * Real.sqrt ((s : ℝ) / ((s - n : ℕ) : ℝ))) *
          ((n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n)) *
          (((c.ch : ℝ) / (ONE_D : ℝ)) * (Real.sqrt s)⁻¹) := fun n hn => by
      rw [mem_Icc] at hn
      set t := s - n
      have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
      have hlam_s : lamInf x ^ s = lamInf x ^ n * lamInf x ^ t := by
        rw [← pow_add, show n + t = s by dsimp only [t]; omega]
      have hx0 : 0 ≤ x := by linarith only [hx]
      have hab : |(((X - 1) * JPoly n * RPoly t).coeff k : ℝ)| * x ^ k ≤
          polyNorm (JPoly n) x * ((1 + x) * polyNorm (RPoly t) x) := by
        calc _ ≤ polyNorm ((X - 1) * JPoly n * RPoly t) x :=
                abs_coeff_mul_pow_le_polyNorm _ hx0 k
          _ ≤ polyNorm ((X - 1) * JPoly n) x * polyNorm (RPoly t) x :=
                polyNorm_mul_le _ _ hx0
          _ ≤ (polyNorm (X - 1) x * polyNorm (JPoly n) x) * polyNorm (RPoly t) x :=
                mul_le_mul_of_nonneg_right (polyNorm_mul_le _ _ hx0) (polyNorm_nonneg _ hx0)
          _ = polyNorm (JPoly n) x * ((1 + x) * polyNorm (RPoly t) x) := by
                rw [polyNorm_X_sub_one hx0]; ring
      have hexp_t : expRec vR t ≤ ((c.ch : ℝ) / (ONE_D : ℝ)) / ((t : ℝ) ^ 2 * Real.sqrt t) :=
        (le_div_iff₀ (by positivity)).2 (hch t (by dsimp only [t]; omega))
      have hbd : |(((X - 1) * JPoly n * RPoly t).coeff k : ℝ)| * x ^ k / lamInf x ^ s ≤
          (polyNorm (JPoly n) x / lamInf x ^ n) * (((c.ch : ℝ) / (ONE_D : ℝ)) / ((t : ℝ) ^ 2 * Real.sqrt t)) := by
        rw [hlam_s]
        calc _ ≤ (polyNorm (JPoly n) x * ((1 + x) * polyNorm (RPoly t) x)) / (lamInf x ^ n * lamInf x ^ t) :=
                div_le_div_of_nonneg_right hab (by positivity)
          _ = (polyNorm (JPoly n) x / lamInf x ^ n) * ((1 + x) * polyNorm (RPoly t) x / lamInf x ^ t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (hr_maj t (by dsimp only [t]; omega)) hexp_t)
                (div_nonneg (polyNorm_nonneg _ hx0) (by positivity))
      have halgB : ∀ A B : ℝ,
          (s : ℝ) ^ 3 * (((n : ℝ) / (s : ℝ)) * (A * (B / ((t : ℝ) ^ 2 * Real.sqrt t)))) =
          (((s : ℝ) / (t : ℝ)) ^ 2 * Real.sqrt ((s : ℝ) / (t : ℝ))) * ((n : ℝ) * A) *
            (B * (Real.sqrt s)⁻¹) := fun A B => by
        rw [Real.sqrt_div hs0.le]
        field_simp [hs0.ne', ht0.ne', (Real.sqrt_pos.2 hs0).ne', (Real.sqrt_pos.2 ht0).ne']
      exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (by positivity)) (by positivity))
        (le_of_eq (halgB _ _))
    calc _ ≤ ∑ n ∈ Icc 1 ((s - 1) / 2),
              (((s : ℝ) / ((s - n : ℕ) : ℝ)) ^ 2 * Real.sqrt ((s : ℝ) / ((s - n : ℕ) : ℝ))) *
                ((n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n)) *
                (((c.ch : ℝ) / (ONE_D : ℝ)) * (Real.sqrt s)⁻¹) := sum_le_sum htermB
      _ = (∑ n ∈ Icc 1 ((s - 1) / 2),
              (((s : ℝ) / ((s - n : ℕ) : ℝ)) ^ 2 * Real.sqrt ((s : ℝ) / ((s - n : ℕ) : ℝ))) *
                ((n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n))) *
            (((c.ch : ℝ) / (ONE_D : ℝ)) * (Real.sqrt s)⁻¹) := (sum_mul _ _ _).symm
      _ ≤ (((dyMulCe r25s kjs + dyMulCe z2Sq32Hi kjRest : ℕ) : ℝ) / (ONE_D : ℝ)) *
            (((c.ch : ℝ) / (ONE_D : ℝ)) * ((isqs : ℝ) / (ONE_D : ℝ))) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left (le_trans (inv_anti₀ (Real.sqrt_pos.2
            (by exact_mod_cast (show 0 < sm by omega))) (Real.sqrt_le_sqrt (by exact_mod_cast hs))) hisq)
            (by positivity)) (by positivity) (by positivity)
          rw [hsp_n, sum_union (Finset.disjoint_left.2 fun n h1 h2 => by rw [mem_Icc] at h1 h2; omega),
              Nat.cast_add, add_div]
          refine add_le_add ?_ ?_
          · calc _ ≤ ((r25s : ℝ) / (ONE_D : ℝ)) *
                    ∑ n ∈ Icc (1 : ℕ) 20, (n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n) := by
                    rw [mul_sum]; refine sum_le_sum fun n hn => ?_; rw [mem_Icc] at hn
                    have hr : (s : ℝ) / ((s - n : ℕ) : ℝ) ≤ (sm : ℝ) / ((sm - 20 : ℕ) : ℝ) :=
                      le_trans (rat_mono_sub hs (by omega))
                        (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                          (by exact_mod_cast (show 0 < sm - 20 by omega))
                          (by exact_mod_cast (show sm - 20 ≤ sm - n by omega)))
                    have h25 : ((s : ℝ) / ((s - n : ℕ) : ℝ)) ^ 2 * Real.sqrt ((s : ℝ) / ((s - n : ℕ) : ℝ)) ≤
                        (r25s : ℝ) / (ONE_D : ℝ) :=
                      le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hr 2)
                        (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _) (by positivity)) hr25
                    exact mul_le_mul_of_nonneg_right h25
                      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (polyNorm_nonneg _ (by linarith)) (by positivity)))
              _ ≤ ((r25s : ℝ) / (ONE_D : ℝ)) * ((kjs : ℝ) / (ONE_D : ℝ)) :=
                  mul_le_mul_of_nonneg_left hkjs (by positivity)
              _ ≤ _ := dyMulCe_sound (by positivity) le_rfl le_rfl
          · calc _ ≤ ((z2Sq32Hi : ℝ) / (ONE_D : ℝ)) *
                    ∑ n ∈ Icc 21 ((s - 1) / 2), (n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n) := by
                    rw [mul_sum]; refine sum_le_sum fun n hn => ?_; rw [mem_Icc] at hn
                    have hr : (s : ℝ) / ((s - n : ℕ) : ℝ) ≤ 2 := by
                      rw [div_le_iff₀ (by exact_mod_cast (show 0 < s - n by omega))]
                      exact_mod_cast (show s ≤ 2 * (s - n) by omega)
                    have h25 : ((s : ℝ) / ((s - n : ℕ) : ℝ)) ^ 2 * Real.sqrt ((s : ℝ) / ((s - n : ℕ) : ℝ)) ≤
                        (z2Sq32Hi : ℝ) / (ONE_D : ℝ) :=
                      le_trans (mul_le_mul (by nlinarith [show 0 ≤ (s : ℝ) / ((s - n : ℕ) : ℝ) by positivity] :
                          ((s : ℝ) / ((s - n : ℕ) : ℝ)) ^ 2 ≤ 4)
                        (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _) (by norm_num)) z2_sq32_sound
                    exact mul_le_mul_of_nonneg_right h25
                      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (polyNorm_nonneg _ (by linarith)) (by positivity)))
              _ ≤ ((z2Sq32Hi : ℝ) / (ONE_D : ℝ)) * ((kjRest : ℝ) / (ONE_D : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hkjRest _) (by positivity)
              _ ≤ _ := dyMulCe_sound (by positivity) le_rfl le_rfl
      _ = ((((dyMulCe r25s kjs + dyMulCe z2Sq32Hi kjRest : ℕ) : ℝ) / (ONE_D : ℝ)) *
            ((c.ch : ℝ) / (ONE_D : ℝ))) * ((isqs : ℝ) / (ONE_D : ℝ)) := by ring
      _ ≤ _ := dyMulCe_sound (by positivity) (dyMulCe_sound (by positivity) le_rfl le_rfl) le_rfl
  have hmul_s3 := mul_le_mul_of_nonneg_left htri (pow_pos hs0 3).le
  rw [mul_add, mul_add, mul_add] at hmul_s3
  have hkb_r : ((dyMulCe (dyMulCe cups c.cPhi) (hsmNat + 4 * hrem) +
      (dyMulCe jmSm hsmNat + 4 * dyMulCe jmH hrem) +
      dyMulCe (dyMulCe (dyMulCe r25s kjs + dyMulCe z2Sq32Hi kjRest) c.ch) isqs : ℕ) : ℝ) / (ONE_D : ℝ) ≤
      (kb : ℝ) / (ONE_D : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hkb_ok) hO.le
  push_cast [Nat.cast_add, Nat.cast_mul] at hkb_r
  simp only [add_div, mul_div_assoc] at hkb_r
  linarith [hmul_s3, hpartA, hpartB, hkb_r]

/-! ### 5. Endpoint Analytic Helpers & Main Soundness Theorem `zone2_interval_sound` -/

lemma z2_lam_lo_of_witness {x : ℝ} {laLo argNum tayBase : ℕ}
    (harg : (argNum : ℝ) / 1000000 ≤ ((x + 1) * Real.log (x + 1) - 2 * Real.log 2) / (x - 1))
    (htay : (tayBase : ℝ) / 100000000 ≤
      1 + ((argNum : ℝ) / 8000000) + ((argNum : ℝ) / 8000000) ^ 2 / 2 +
      ((argNum : ℝ) / 8000000) ^ 3 / 6 + ((argNum : ℝ) / 8000000) ^ 4 / 24 +
      ((argNum : ℝ) / 8000000) ^ 5 / 120 + ((argNum : ℝ) / 8000000) ^ 6 / 720)
    (hpow : (laLo : ℝ) / (ONE_D : ℝ) ≤ ((tayBase : ℝ) / 100000000) ^ 8) :
    (laLo : ℝ) / (ONE_D : ℝ) ≤ lamInf x := by
  rw [← Real.exp_log (lamInf_pos x), log_lamInf x]
  refine le_trans hpow (le_trans (exp_ge_via_div8 (by positivity) ?_) (Real.exp_le_exp.2 harg))
  rw [show ((argNum : ℝ) / 1000000) / 8 = (argNum : ℝ) / 8000000 by ring]
  exact pow_le_pow_left₀ (by positivity) htay 8

lemma z2_expA_of_witness {aHi expAHi uNum : ℕ}
    (ha4 : aHi ≤ 4 * ONE_D)
    (htay : 1 + ((aHi : ℝ) / (8 * (ONE_D : ℝ))) + ((aHi : ℝ) / (8 * (ONE_D : ℝ))) ^ 2 / 2 +
      ((aHi : ℝ) / (8 * (ONE_D : ℝ))) ^ 3 / 6 + ((aHi : ℝ) / (8 * (ONE_D : ℝ))) ^ 4 / 24 +
      ((aHi : ℝ) / (8 * (ONE_D : ℝ))) ^ 5 / 120 + ((aHi : ℝ) / (8 * (ONE_D : ℝ))) ^ 6 / 720 +
      ((aHi : ℝ) / (8 * (ONE_D : ℝ))) ^ 7 / 2520 ≤ (uNum : ℝ) / 100000000)
    (hpow : ((uNum : ℝ) / 100000000) ^ 8 ≤ (expAHi : ℝ) / (ONE_D : ℝ)) :
    Real.exp ((aHi : ℝ) / (ONE_D : ℝ)) ≤ (expAHi : ℝ) / (ONE_D : ℝ) := by
  refine exp_le_via_div8 (by positivity) ?_ ?_
  · rw [div_le_iff₀ one_d_pos]; exact_mod_cast ha4
  · rw [show ((aHi : ℝ) / (ONE_D : ℝ)) / 8 = (aHi : ℝ) / (8 * (ONE_D : ℝ)) by ring]
    exact le_trans (pow_le_pow_left₀ (by positivity) htay 8) hpow

lemma z2_cPhi_of_sq {xa : ℝ} {cPhi : ℕ} (hxa : 0 < 1 + xa)
    (hsq : (1 : ℝ) ≤ ((cPhi : ℝ) / (ONE_D : ℝ)) ^ 2 * (4 * (3141592 / 1000000) * (1 + xa))) :
    1 / Real.sqrt (4 * Real.pi * (1 + xa)) ≤ (cPhi : ℝ) / (ONE_D : ℝ) := by
  have hpi := Real.pi_gt_d6
  have hs0 : 0 < Real.sqrt (4 * Real.pi * (1 + xa)) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hs0]
  have h2 : (1 : ℝ) ≤ (((cPhi : ℝ) / (ONE_D : ℝ)) * Real.sqrt (4 * Real.pi * (1 + xa))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : 4 * (3141592 / 1000000 : ℝ) * (1 + xa) ≤ 4 * Real.pi * (1 + xa) := by nlinarith
    nlinarith [sq_nonneg ((cPhi : ℝ) / (ONE_D : ℝ))]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (cPhi : ℝ) / (ONE_D : ℝ)) hs0.le]

lemma z2_cPlo_of_sq {xb : ℝ} {cPlo : ℕ} (hxb : 0 < 1 + xb)
    (hnn : (0 : ℝ) ≤ 1 - (1 + (xb - 1) ^ 2 / (2 * (xb + 1)) + (xb - 1) ^ 2 / (4 * 230)) / (12 * 230))
    (hsq : ((cPlo : ℝ) / (ONE_D : ℝ)) ^ 2 * (4 * (3141593 / 1000000) * (1 + xb)) ≤
      (1 - (1 + (xb - 1) ^ 2 / (2 * (xb + 1)) + (xb - 1) ^ 2 / (4 * 230)) / (12 * 230)) ^ 2) :
    (cPlo : ℝ) / (ONE_D : ℝ) ≤
      (1 - (1 + (xb - 1) ^ 2 / (2 * (xb + 1)) + (xb - 1) ^ 2 / (4 * 230)) / (12 * 230)) /
        Real.sqrt (4 * Real.pi * (1 + xb)) := by
  have hpi := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt (4 * Real.pi * (1 + xb)) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  rw [le_div_iff₀ hs0]
  have h2 : (((cPlo : ℝ) / (ONE_D : ℝ)) * Real.sqrt (4 * Real.pi * (1 + xb))) ^ 2 ≤
      (1 - (1 + (xb - 1) ^ 2 / (2 * (xb + 1)) + (xb - 1) ^ 2 / (4 * 230)) / (12 * 230)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by have := Real.pi_pos; positivity)]
    have : 4 * Real.pi * (1 + xb) ≤ 4 * (3141593 / 1000000 : ℝ) * (1 + xb) := by nlinarith
    nlinarith [sq_nonneg ((cPlo : ℝ) / (ONE_D : ℝ))]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (cPlo : ℝ) / (ONE_D : ℝ)) hs0.le]

lemma z2_qm_of_pow4 {xa : ℝ} {qm laLo : ℕ} (hxa : 0 ≤ xa)
    (h4 : xa * (2 * (2718281829 / 1000000000 : ℝ)) ^ 4 ≤
      (((qm : ℝ) / (ONE_D : ℝ)) * ((laLo : ℝ) / (ONE_D : ℝ))) ^ 4) :
    xa * (2 * Real.exp 1) ^ 4 ≤ (((qm : ℝ) / (ONE_D : ℝ)) * ((laLo : ℝ) / (ONE_D : ℝ))) ^ 4 :=
  le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) 4) hxa) h4

lemma z2_interval_cup_of_witness {viLo nmin cup aNum bNum sqNum : ℕ}
    (hn : 1 ≤ nmin) (hb_pos : 0 < bNum)
    (hvm : (0 : ℝ) < (viLo : ℝ) / (ONE_D : ℝ) - 1 / (4 * (nmin : ℝ)))
    (hαs : (1 : ℝ) ≤ 2 * ((314490000 : ℝ) / (ONE_D : ℝ)) *
      ((nmin : ℝ) * ((viLo : ℝ) / (ONE_D : ℝ) - 1 / (4 * (nmin : ℝ)))))
    (ha_le : (aNum : ℝ) / 10000 ≤ ((314490000 : ℝ) / (ONE_D : ℝ)) *
      ((nmin : ℝ) * ((viLo : ℝ) / (ONE_D : ℝ) - 1 / (4 * (nmin : ℝ)))))
    (htay : (bNum : ℝ) / 100000 ≤
      1 + ((aNum : ℝ) / 80000) + ((aNum : ℝ) / 80000) ^ 2 / 2 + ((aNum : ℝ) / 80000) ^ 3 / 6 +
      ((aNum : ℝ) / 80000) ^ 4 / 24 + ((aNum : ℝ) / 80000) ^ 5 / 120 + ((aNum : ℝ) / 80000) ^ 6 / 720)
    (hsq_s2 : (nmin : ℝ) * ((viLo : ℝ) / (ONE_D : ℝ) - 1 / (4 * (nmin : ℝ))) ≤ ((sqNum : ℝ) / 10000) ^ 2)
    (hcup_sq : ((439662500 : ℝ) / (ONE_D : ℝ) +
        (3 / 4 : ℝ) * ((sqNum : ℝ) / 10000) * (100000 / (bNum : ℝ)) ^ 8) ^ 2 ≤
        ((cup : ℝ) / (ONE_D : ℝ)) ^ 2 * ((viLo : ℝ) / (ONE_D : ℝ) - 1 / (4 * (nmin : ℝ))))
    {x : ℝ} (hx : 1 < x) (hvi : (viLo : ℝ) / (ONE_D : ℝ) ≤ varInf x)
    {n : ℕ} (hnn : nmin ≤ n) (k : ℕ) :
    ((PKernel n).coeff k : ℝ) * x ^ k ≤
      (((cup : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x := by
  refine z2_cup_bound_of_witness hvm hn hb_pos hαs ha_le htay hsq_s2 hcup_sq hnn (by linarith) ?_ k
  have hsand := (var_pkProb_sandwich (by omega : 1 ≤ n) hx).1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnm0 : (0 : ℝ) < nmin := by exact_mod_cast (show 0 < nmin by omega)
  have hle : (nmin : ℝ) ≤ n := by exact_mod_cast hnn
  have h1 : (n : ℝ) * ((viLo : ℝ) / (ONE_D : ℝ) - 1 / (4 * (nmin : ℝ))) ≤
      (n : ℝ) * varInf x - 1 / 4 := by
    have hinv : 1 / (4 * (n : ℝ)) ≤ 1 / (4 * (nmin : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hmul : (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 / 4 := by field_simp [hn0.ne']
    nlinarith [mul_le_mul_of_nonneg_left hinv hn0.le, mul_le_mul_of_nonneg_left hvi hn0.le]
  linarith

lemma z2_r25_61_sound : ((61 : ℝ) / 41) ^ 2 * Real.sqrt ((61 : ℝ) / 41) ≤ (z2R25_61 : ℝ) / (ONE_D : ℝ) :=
  z2_rpow25_of_sq (p := 61) (q := 41) (by decide) (by unfold ONE_D SH_D z2R25_61; norm_num)
lemma z2_r15_61_sound : ((61 : ℝ) / 41) * Real.sqrt ((61 : ℝ) / 41) ≤ (z2R15_61 : ℝ) / (ONE_D : ℝ) :=
  z2_rpow15_of_sq (p := 61) (q := 41) (by decide) (by unfold ONE_D SH_D z2R15_61; norm_num)
lemma z2_r25_115_sound : ((115 : ℝ) / 95) ^ 2 * Real.sqrt ((115 : ℝ) / 95) ≤ (z2R25_115 : ℝ) / (ONE_D : ℝ) :=
  z2_rpow25_of_sq (p := 115) (q := 95) (by decide) (by unfold ONE_D SH_D z2R25_115; norm_num)
lemma z2_r25_172_sound : ((172 : ℝ) / 152) ^ 2 * Real.sqrt ((172 : ℝ) / 152) ≤ (z2R25_172 : ℝ) / (ONE_D : ℝ) :=
  z2_rpow25_of_sq (p := 172) (q := 152) (by decide) (by unfold ONE_D SH_D z2R25_172; norm_num)
lemma z2_r25_210_sound : ((210 : ℝ) / 190) ^ 2 * Real.sqrt ((210 : ℝ) / 190) ≤ (z2R25_210 : ℝ) / (ONE_D : ℝ) :=
  z2_rpow25_of_sq (p := 210) (q := 190) (by decide) (by unfold ONE_D SH_D z2R25_210; norm_num)
lemma z2_isq20_sound : (Real.sqrt 20)⁻¹ ≤ (z2Isq20 : ℝ) / (ONE_D : ℝ) :=
  z2_isq_of_sq (n := 20) (by decide) (by unfold ONE_D SH_D z2Isq20; norm_num)
lemma z2_isq57_sound : (Real.sqrt 57)⁻¹ ≤ (z2Isq57 : ℝ) / (ONE_D : ℝ) :=
  z2_isq_of_sq (n := 57) (by decide) (by unfold ONE_D SH_D z2Isq57; norm_num)
lemma z2_isq60_sound : (Real.sqrt 60)⁻¹ ≤ (z2Isq60 : ℝ) / (ONE_D : ℝ) :=
  z2_isq_of_sq (n := 60) (by decide) (by unfold ONE_D SH_D z2Isq60; norm_num)
lemma z2_isq61_sound : (Real.sqrt 61)⁻¹ ≤ (z2Isq61 : ℝ) / (ONE_D : ℝ) :=
  z2_isq_of_sq (n := 61) (by decide) (by unfold ONE_D SH_D z2Isq61; norm_num)
lemma z2_isq115_sound : (Real.sqrt 115)⁻¹ ≤ (z2Isq115 : ℝ) / (ONE_D : ℝ) :=
  z2_isq_of_sq (n := 115) (by decide) (by unfold ONE_D SH_D z2Isq115; norm_num)
lemma z2_isq172_sound : (Real.sqrt 172)⁻¹ ≤ (z2Isq172 : ℝ) / (ONE_D : ℝ) :=
  z2_isq_of_sq (n := 172) (by decide) (by unfold ONE_D SH_D z2Isq172; norm_num)
lemma z2_isq210_sound : (Real.sqrt 210)⁻¹ ≤ (z2Isq210 : ℝ) / (ONE_D : ℝ) :=
  z2_isq_of_sq (n := 210) (by decide) (by unfold ONE_D SH_D z2Isq210; norm_num)
lemma z2_isq229_sound : (Real.sqrt 229)⁻¹ ≤ (z2Isq229 : ℝ) / (ONE_D : ℝ) :=
  z2_isq_of_sq (n := 229) (by decide) (by unfold ONE_D SH_D z2Isq229; norm_num)

end Permutahedra132213.ZoneTwo
