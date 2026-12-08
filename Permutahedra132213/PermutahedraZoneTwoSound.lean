import Permutahedra132213.PermutahedraZoneTwoEngine

/-!
# Upper-Zone (`d ≥ 230`, `3/2 < x ≤ 31/2`) Interval Certificate Soundness

Factors the preparation bounds (`z2_prep_base`, `z2_prep_exp`, `z2_prep_ch_kb`, `z2_prepare`) and
the 7-piece ODE error decomposition (`zone2_interval_sound`) establishing that
`checkZ2Cert c = true` plus analytic endpoint witnesses imply `0 < (ℛ_d)[m]` for every `d ≥ 230`,
`1 ≤ m ≤ d - 2 - d / 4` whose tilting ratio `x = 𝔓_d[m - 1] / 𝔓_d[m]` lies in
`[xaP / xaQ, xbP / xbQ]`.

Peak upper bounds (`cup*`) come from the split characteristic-function inequality using classical
Fourier inversion on `[-π, π]` (`split_cf_peak_upper` in `PermutahedraZoneTwoBounds.lean`).
All `arXiv:2609.06096v2` theorem/conjecture citations follow the flat rendered-PDF numbering.
-/

namespace Permutahedra132213.ZoneTwo

open Finset Polynomial
open Permutahedra132213.LowerTailAndBook
open Permutahedra132213.SingleRepairDisproof
open Permutahedra132213.FiniteCert

/-! ### 1. Intermediate & Final Preparation Structures -/

private noncomputable def z2VR (c : Z2Cert) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k ≤ 60 then (c.vTab.getD k 0 : ℝ) / (ONE_D : ℝ)
  else ((c.mt : ℝ) / (ONE_D : ℝ)) / ((k : ℝ) ^ 2 * Real.sqrt k)

private structure Z2BasePrep (c : Z2Cert) (x : ℝ) : Prop where
  hxaP : 0 < c.xaP
  hxaQ : 0 < c.xaQ
  hxbQ : 0 < c.xbQ
  hr2_lt : c.r2 < ONE_D
  hr3_lt : c.r3 < ONE_D
  hq4_lt : dyDivCe (62 * 62 * c.r4) (61 * 61) < ONE_D
  hqm_lt : c.qm < ONE_D
  hq1_61_lt : dyDivCe (61 * c.q1) 60 < ONE_D
  hq1_116_lt : dyDivCe (116 * c.q1) 115 < ONE_D
  hxa_gt1 : 1 < (c.xaP : ℝ) / (c.xaQ : ℝ)
  hx_gt1 : 1 < x
  hxb_gt1 : 1 < (c.xbP : ℝ) / (c.xbQ : ℝ)
  hinvLa : (lamInf x)⁻¹ ≤ (c.invLa : ℝ) / (ONE_D : ℝ)
  hrho_le : (1 + x) / lamInf x ≤ (c.rhoHi : ℝ) / (ONE_D : ℝ)
  hq1_le : x / lamInf x ≤ (c.q1 : ℝ) / (ONE_D : ℝ)
  hpk_lam : ∀ n, 1 ≤ n → (PKernel n).eval₂ (Rat.castHom ℝ) x / lamInf x ^ n ≤
    ((c.cPhi : ℝ) / (ONE_D : ℝ)) / ((n : ℝ) ^ 2 * Real.sqrt n)
  hx_tilt_qm : ∀ n, 1 ≤ n →
    x ^ ((n - 1) / 4 + 1) * (2 * Real.exp 1) ^ n / lamInf x ^ n ≤
      ((c.xbQ4 : ℝ) / (ONE_D : ℝ)) ^ (4 * ((n - 1) / 4 + 1) - n) * ((c.qm : ℝ) / (ONE_D : ℝ)) ^ n
  hx_tilt_qm_xb : ∀ n, 1 ≤ n →
    x ^ ((n - 1) / 4 + 1) * (2 * Real.exp 1) ^ n / lamInf x ^ n ≤
      ((c.xbP : ℝ) / (c.xbQ : ℝ)) * ((c.qm : ℝ) / (ONE_D : ℝ)) ^ n
  hrhoPow : ∀ k ≤ 60, ((1 + x) / lamInf x) ^ k ≤ (c.rhoPowTab.getD k 0 : ℝ) / (ONE_D : ℝ)
  hqmPow : ∀ k ≤ 60, ((c.qm : ℝ) / (ONE_D : ℝ)) ^ k ≤ (c.qmPowTab.getD k 0 : ℝ) / (ONE_D : ℝ)
  hq1Pow : ∀ k ≤ 60, (x / lamInf x) ^ k ≤ (c.q1PowTab.getD k 0 : ℝ) / (ONE_D : ℝ)
  hjeTab : ∀ n, 4 ≤ n → n ≤ 60 →
    polyNorm (JErr n) x / lamInf x ^ n ≤ (c.jeTab.getD n 0 : ℝ) / (ONE_D : ℝ)
  hje_asy_dec : ∀ n, 61 ≤ n → polyNorm (JErr n) x / lamInf x ^ n ≤
    Real.sqrt 2 * ((c.cPhi : ℝ) / (ONE_D : ℝ)) * ((c.r2 : ℝ) / (ONE_D : ℝ)) ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) +
    2 * Real.sqrt 3 * ((c.cPhi : ℝ) / (ONE_D : ℝ)) * ((c.r3 : ℝ) / (ONE_D : ℝ)) ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) +
    ((c.invLa : ℝ) / (ONE_D : ℝ)) * Real.log n * ((c.r4 : ℝ) / (ONE_D : ℝ)) ^ n
  hjm_ge : ∀ (n0 sqCe logHi : ℕ), 61 ≤ n0 → n0 ≤ sqCe ^ 2 →
    Real.log (n0 : ℝ) ≤ (logHi : ℝ) / (ONE_D : ℝ) →
    ∀ n, n0 ≤ n → (n : ℝ) ^ 3 * (polyNorm (JErr n) x / lamInf x ^ n) ≤
      (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 n0 sqCe logHi : ℝ) / (ONE_D : ℝ)

private structure Z2ExpPrep (c : Z2Cert) (x : ℝ) : Prop where
  hv_def_le : ∀ k, 1 ≤ k → k ≤ 60 → z2VR c k = (c.vTab.getD k 0 : ℝ) / (ONE_D : ℝ)
  hv_def_gt : ∀ k, 61 ≤ k → z2VR c k = ((c.mt : ℝ) / (ONE_D : ℝ)) / ((k : ℝ) ^ 2 * Real.sqrt k)
  hv_nn : ∀ k, 1 ≤ k → 0 ≤ z2VR c k
  hjnTab : ∀ n, 1 ≤ n → n ≤ 60 →
    polyNorm (JPoly n) x / lamInf x ^ n ≤ (c.jnTab.getD n 0 : ℝ) / (ONE_D : ℝ)
  hjn_tail_raw : ∀ n, 61 ≤ n →
    polyNorm (JPoly n) x / lamInf x ^ n * ((n : ℝ) ^ 2 * Real.sqrt n) ≤
      ((c.cPhi + dyMulCe (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 61 8 z2Log64Hi) z2Isq61 : ℕ) : ℝ) /
        (ONE_D : ℝ)
  hr_maj : ∀ s : ℕ, 1 ≤ s → (1 + x) * polyNorm (RPoly s) x / lamInf x ^ s ≤ expRec (z2VR c) s
  hh_hi : ∀ t ≤ 60, expRec (z2VR c) t ≤ (c.hHiTab.getD t 0 : ℝ) / (ONE_D : ℝ)
  hh_lo : ∀ t ≤ 20, (c.hLoTab.getD t 0 : ℝ) / (ONE_D : ℝ) ≤ expRec (z2VR c) t
  hmt_bd : ∀ k, 30 ≤ k → z2VR c k * ((k : ℝ) ^ 2 * Real.sqrt k) ≤ (c.mt : ℝ) / (ONE_D : ℝ)

/-- Named pure-`Nat` total-error components matching the `let` bindings of `checkZ2Cert`. -/
private def z2Hrem (c : Z2Cert) : ℕ :=
  c.expAHi - ONE_D - sumUpTo (fun t => c.hLoTab.getD t 0) 20

private def z2NumR123 (c : Z2Cert) : ℕ :=
  let c123 := c.invLa + dyMulCe c.invLa c.invLa + 4 * dyMulCe (dyMulCe c.invLa c.invLa) c.invLa
  dyDivCe (dyMulCe c123 c.kbT * 230 ^ 3) (230 * 227 ^ 3)

private def z2NumRbd (c : Z2Cert) : ℕ :=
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
  dyDivCe (sbd + 8 * dyMulCe c.kbH (tailP + tailJ)) 230

private def z2NumRet (c : Z2Cert) : ℕ :=
  let hrem := z2Hrem c
  let jm116 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 116 11 z2Log256Hi
  let jm210 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 210 15 z2Log256Hi
  let sbq := sumUpTo (fun s => dyMulCe (c.hHiTab.getD s 0) (dyPowSqCe c.qm (230 - s))) 20 +
             dyMulCe hrem (dyPowSqCe c.qm 116)
  let retP := dyDivCe (4 * c.xbP * c.xaQ * dyMulCe (dyMulCe z2Cup1Hi z2Cp1Hi) sbq)
                      (c.xbQ * (c.xaP + c.xaQ))
  let hsm230 := sumUpTo (fun s => dyDivCe (c.hHiTab.getD s 0 * 230 * 230) ((230 - s) * (230 - s))) 20
  let retJ := dyMulCe jm210 hsm230 + 4 * dyMulCe jm116 hrem
  retP + retJ

private def z2NumRa1 (c : Z2Cert) : ℕ :=
  let ra1Sm := sumUpTo (fun s => if 7 ≤ s then
      dyDivCe ((s - 1) * c.q1PowTab.getD s 0 * 230 * 230) ((230 - s) * (230 - s)) else 0) 60
  let q1_61 := dyDivCe (61 * c.q1) 60
  let ra1Md := dyDivCe (4 * 60 * dyPowSqCe c.q1 61 * ONE_D) (ONE_D - q1_61)
  let q1_116 := dyDivCe (116 * c.q1) 115
  let ra1Bg := dyDivCe (16 * 115 * dyPowSqCe c.q1 116 * ONE_D) (ONE_D - q1_116)
  dyDivCe (c.xaQ * dyMulCe c.cPhi
      (dyMulCe c.cup170 ra1Sm + dyMulCe c.cup115 ra1Md + dyMulCe c.cup58 ra1Bg)) c.xaP

private def z2NumRmid (c : Z2Cert) : ℕ :=
  let cb := dyDivCe (c.ch * c.xaQ) (c.xaP + c.xaQ)
  dyDivCe (8 * c.xbP * dyMulCe (dyMulCe c.cup115 c.cPhi) (dyMulCe cb z2Isq229)) (3 * 229 * c.xbQ)

private def z2NumShi (c : Z2Cert) : ℕ :=
  let shi1 := dyDivCe (3 * c.xbP * dyMulCe (dyMulCe (dyMulCe c.invLa c.invLa) c.invLa) c.kbT * 230 ^ 3)
                      (c.xbQ * 227 ^ 3)
  let shi2 := dyDivCe (c.xbP * dyMulCe c.cPhi
      (dyMulCe z2Z4Sum c.kbT + dyDivCe (128 * dyMulCe z2Isq20 c.kb3) 27 +
       16 * dyMulCe z2Isq57 c.kbH)) c.xbQ
  dyDivCe (shi1 + shi2) 230

/-- Bundled numeric & analytic facts extracted from `checkZ2Cert c = true` at a point `x ∈ [xa, xb]`. -/
private structure Z2Prepared (c : Z2Cert) (x : ℝ) : Prop where
  base : Z2BasePrep c x
  hv_nn : ∀ k, 1 ≤ k → 0 ≤ z2VR c k
  hjm116 : ∀ n : ℕ, 116 ≤ n → (n : ℝ) ^ 3 * (polyNorm (JErr n) x / lamInf x ^ n) ≤
    (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 116 11 z2Log256Hi : ℝ) / (ONE_D : ℝ)
  hjm210 : ∀ n : ℕ, 210 ≤ n → (n : ℝ) ^ 3 * (polyNorm (JErr n) x / lamInf x ^ n) ≤
    (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 210 15 z2Log256Hi : ℝ) / (ONE_D : ℝ)
  hjm230 : ∀ n : ℕ, 230 ≤ n → (n : ℝ) ^ 3 * (polyNorm (JErr n) x / lamInf x ^ n) ≤
    (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 230 16 z2Log256Hi : ℝ) / (ONE_D : ℝ)
  hr_maj : ∀ s : ℕ, 1 ≤ s → (1 + x) * polyNorm (RPoly s) x / lamInf x ^ s ≤ expRec (z2VR c) s
  hh_hi : ∀ t ≤ 60, expRec (z2VR c) t ≤ (c.hHiTab.getD t 0 : ℝ) / (ONE_D : ℝ)
  hh_rem : ∀ M : ℕ, ∑ t ∈ Icc (21 : ℕ) M, expRec (z2VR c) t ≤ (z2Hrem c : ℝ) / (ONE_D : ℝ)
  hch_bd : ∀ s : ℕ, 30 ≤ s → expRec (z2VR c) s * ((s : ℝ) ^ 2 * Real.sqrt s) ≤ (c.ch : ℝ) / (ONE_D : ℝ)
  hkbH : ∀ s : ℕ, 115 ≤ s → ∀ k : ℕ,
    (s : ℝ) ^ 3 * (|((RPoly s).coeff k : ℝ)| * x ^ k / lamInf x ^ s) ≤ (c.kbH : ℝ) / (ONE_D : ℝ)
  hkb3 : ∀ s : ℕ, 172 ≤ s → ∀ k : ℕ,
    (s : ℝ) ^ 3 * (|((RPoly s).coeff k : ℝ)| * x ^ k / lamInf x ^ s) ≤ (c.kb3 : ℝ) / (ONE_D : ℝ)
  hkbT : ∀ s : ℕ, 210 ≤ s → ∀ k : ℕ,
    (s : ℝ) ^ 3 * (|((RPoly s).coeff k : ℝ)| * x ^ k / lamInf x ^ s) ≤ (c.kbT : ℝ) / (ONE_D : ℝ)
  htot_lt :
    (z2NumR123 c + z2NumRbd c + z2NumRet c + z2NumRa1 c + z2NumRmid c + z2NumShi c +
      jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 230 16 z2Log256Hi) * ONE_D < c.cLo * c.cPlo

/-! ### 2. Preparation Step 1 (`z2_prep_base`) -/

private lemma polyNorm_C_nat_mul (q : ℕ) (P : Polynomial ℚ) (x : ℝ) :
    polyNorm (C (q : ℚ) * P) x = (q : ℝ) * polyNorm P x := by
  have hN : (C (q : ℚ) * P).natDegree + 1 ≤
      max ((C (q : ℚ) * P).natDegree + 1) (P.natDegree + 1) := le_max_left _ _
  have hM : P.natDegree + 1 ≤
      max ((C (q : ℚ) * P).natDegree + 1) (P.natDegree + 1) := le_max_right _ _
  rw [polyNorm_eq_sum_range (p := C (q : ℚ) * P) hN, polyNorm_eq_sum_range (p := P) hM, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, Rat.cast_mul, Rat.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg q), mul_assoc]

private lemma z2_jeTab_sound {c : Z2Cert} {x : ℝ} (hx0 : 0 ≤ x)
    (hinvLa : (lamInf x)⁻¹ ≤ (c.invLa : ℝ) / (ONE_D : ℝ))
    (hpk_lam : ∀ n, 1 ≤ n → (PKernel n).eval₂ (Rat.castHom ℝ) x / lamInf x ^ n ≤
      ((c.cPhi : ℝ) / (ONE_D : ℝ)) / ((n : ℝ) ^ 2 * Real.sqrt n))
    (hrhoPow : ∀ k ≤ 60, ((1 + x) / lamInf x) ^ k ≤ (c.rhoPowTab.getD k 0 : ℝ) / (ONE_D : ℝ))
    (hG10b : allRange1 (fun n =>
      if n < 4 then true else
      let s := sumUpTo (fun h =>
        if 2 ≤ h ∧ n % h = 0 then
          let m := n / h
          let pm := if m = 1 then c.invLa else dyDivCe (dyMulCe c.cPhi (isqNat m)) (m * m)
          dyDivCe (phiTab60.getD h 0 * dyMulCe pm (c.rhoPowTab.getD (n - m) 0)) (h * h)
        else 0) n
      decide (s ≤ c.jeTab.getD n 0)) 60 = true) :
    ∀ n, 4 ≤ n → n ≤ 60 →
      polyNorm (JErr n) x / lamInf x ^ n ≤ (c.jeTab.getD n 0 : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos; have hlam := lamInf_pos x
  intro n hn4 hn60
  have hchk := allRange1_eq_true hG10b n (by omega) hn60
  simp only [show ¬ n < 4 by omega, ↓reduceIte] at hchk
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.2 (of_decide_eq_true hchk)) hO.le)
  rw [sumUpTo_eq, Nat.cast_sum, sum_div]
  have hbase := div_le_div_of_nonneg_right (polyNorm_JErr_le (show 1 ≤ n by omega) hx0) (pow_pos hlam n).le
  rw [sum_div] at hbase; refine le_trans hbase ?_
  have heq_f : n.divisors.erase 1 = (Icc 1 n).filter (fun h => 2 ≤ h ∧ n % h = 0) := by
    ext h; simp only [mem_erase, Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨hne1, hmod, _⟩
      have hpos : 0 < h := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hmod; omega
      exact ⟨⟨hpos, Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)⟩, by omega, hmod⟩
    · rintro ⟨_, h2, hmod⟩; exact ⟨by omega, hmod, by omega⟩
  rw [heq_f, sum_filter]; refine sum_le_sum fun h hh => ?_; rw [mem_Icc] at hh
  by_cases hdv : 2 ≤ h ∧ n % h = 0
  · simp only [hdv.1, hdv.2, and_self, ↓reduceIte]
    have hnd : n / h ≤ n := Nat.div_le_self n h
    have htot := phiTab60_eq hh.1 (by omega)
    have hm_pos : 1 ≤ n / h := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdv.2)) (by omega)
    set m0 := n / h
    set pmNat := if m0 = 1 then c.invLa else dyDivCe (dyMulCe c.cPhi (isqNat m0)) (m0 * m0)
    have hpm_bd : (PKernel m0).eval₂ (Rat.castHom ℝ) x / lamInf x ^ m0 ≤ (pmNat : ℝ) / ONE_D := by
      dsimp only [pmNat]; split_ifs with hm1_eq
      · rw [hm1_eq]; unfold PKernel; simp [pow_one, one_div]; exact hinvLa
      · calc _ ≤ ((c.cPhi : ℝ) / ONE_D) / ((m0 : ℝ) ^ 2 * Real.sqrt m0) := hpk_lam m0 hm_pos
          _ = (((c.cPhi : ℝ) / ONE_D) * (Real.sqrt m0)⁻¹) / ((m0 * m0 : ℕ) : ℝ) := by
              push_cast; rw [inv_eq_one_div]; ring
          _ ≤ ((dyMulCe c.cPhi (isqNat m0) : ℝ) / ONE_D) / ((m0 * m0 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (dyMulCe_sound (by positivity) le_rfl (isqNat_sound hm_pos (by omega))) (by positivity)
          _ = (dyMulCe c.cPhi (isqNat m0) : ℝ) / ((m0 * m0 : ℕ) : ℝ) / ONE_D := by ring
          _ ≤ _ := dyDivCe_div_oneD (Nat.mul_pos (by omega) (by omega))
    have hterm_rw : ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) * (1 + x) ^ (n - m0) *
          (PKernel m0).eval₂ (Rat.castHom ℝ) x / lamInf x ^ n =
        ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) *
          (((PKernel m0).eval₂ (Rat.castHom ℝ) x / lamInf x ^ m0) * ((1 + x) / lamInf x) ^ (n - m0)) := by
      rw [div_pow, show lamInf x ^ n = lamInf x ^ (n - m0) * lamInf x ^ m0 by rw [← pow_add, Nat.sub_add_cancel hnd]]
      field_simp [(pow_pos hlam _).ne']
    rw [hterm_rw, htot]
    calc _ ≤ ((phiTab60.getD h 0 : ℝ) / ((h * h : ℕ) : ℝ)) *
            ((dyMulCe pmNat (c.rhoPowTab.getD (n - m0) 0) : ℝ) / ONE_D) :=
          mul_le_mul_of_nonneg_left (dyMulCe_sound (by positivity) hpm_bd (hrhoPow (n - m0) (by omega))) (by positivity)
      _ = ((phiTab60.getD h 0 * dyMulCe pmNat (c.rhoPowTab.getD (n - m0) 0) : ℕ) : ℝ) / ((h * h : ℕ) : ℝ) / ONE_D := by
          push_cast; ring
      _ ≤ _ := dyDivCe_div_oneD (Nat.mul_pos (by omega) (by omega))
  · rw [ite_eq_right fun h' => absurd h' hdv, ite_eq_right fun h' => absurd h' hdv, Nat.cast_zero, zero_div]

private lemma z2_tilt_pow4_bounds {c : Z2Cert} {x : ℝ} (hx_gt1 : 1 < x)
    (hle_xb : x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ)) (hxbQ : 0 < c.xbQ)
    (hxbQ4_n : c.xbP * ONE_D ^ 4 ≤ c.xbQ4 ^ 4 * c.xbQ)
    (hqm_pow4 : x * (2 * Real.exp 1) ^ 4 / lamInf x ^ 4 ≤ ((c.qm : ℝ) / (ONE_D : ℝ)) ^ 4) :
    (∀ n, 1 ≤ n → x ^ ((n - 1) / 4 + 1) * (2 * Real.exp 1) ^ n / lamInf x ^ n ≤
      ((c.xbQ4 : ℝ) / (ONE_D : ℝ)) ^ (4 * ((n - 1) / 4 + 1) - n) * ((c.qm : ℝ) / (ONE_D : ℝ)) ^ n) ∧
    (∀ n, 1 ≤ n → x ^ ((n - 1) / 4 + 1) * (2 * Real.exp 1) ^ n / lamInf x ^ n ≤
      ((c.xbP : ℝ) / (c.xbQ : ℝ)) * ((c.qm : ℝ) / (ONE_D : ℝ)) ^ n) := by
  have hO := one_d_pos; have hx0 : 0 ≤ x := by linarith only [hx_gt1]
  have hxbQ_r : (0 : ℝ) < c.xbQ := by exact_mod_cast hxbQ
  have hxb_q4 : x ≤ ((c.xbQ4 : ℝ) / ONE_D) ^ 4 := le_trans hle_xb (by
    rw [div_pow, div_le_div_iff₀ hxbQ_r (pow_pos hO 4)]; exact_mod_cast hxbQ4_n)
  have hpow_eq : ∀ n, 1 ≤ n →
      (x ^ ((n - 1) / 4 + 1) * (2 * Real.exp 1) ^ n / lamInf x ^ n) ^ 4 =
        x ^ (4 * ((n - 1) / 4 + 1) - n) * (x * (2 * Real.exp 1) ^ 4 / lamInf x ^ 4) ^ n := fun n hn => by
    set r0 := (n - 1) / 4 + 1
    set rem := 4 * r0 - n
    have h4r : 4 * r0 = rem + n := by dsimp only [r0, rem]; omega
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r0 4, h4r, pow_add,
        mul_comm n 4, pow_mul (2 * Real.exp 1) 4 n, pow_mul (lamInf x) 4 n, div_pow, mul_pow]; ring
  constructor
  · intro n hn
    refine le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (by positivity) ?_
    rw [hpow_eq n hn,
        show (((c.xbQ4 : ℝ) / ONE_D) ^ (4 * ((n - 1) / 4 + 1) - n) * ((c.qm : ℝ) / ONE_D) ^ n) ^ 4 =
          (((c.xbQ4 : ℝ) / ONE_D) ^ 4) ^ (4 * ((n - 1) / 4 + 1) - n) * (((c.qm : ℝ) / ONE_D) ^ 4) ^ n by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 4, mul_comm n 4, pow_mul, pow_mul]]
    exact mul_le_mul (pow_le_pow_left₀ hx0 hxb_q4 _) (pow_le_pow_left₀ (by positivity) hqm_pow4 n)
      (by positivity) (by positivity)
  · intro n hn
    refine le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (by positivity) ?_
    rw [hpow_eq n hn,
        show (((c.xbP : ℝ) / (c.xbQ : ℝ)) * ((c.qm : ℝ) / ONE_D) ^ n) ^ 4 =
          ((c.xbP : ℝ) / (c.xbQ : ℝ)) ^ 4 * (((c.qm : ℝ) / ONE_D) ^ 4) ^ n by
          rw [mul_pow, ← pow_mul, mul_comm n 4, pow_mul]]
    exact mul_le_mul (le_trans (pow_le_pow_right₀ hx_gt1.le (by omega : 4 * ((n - 1) / 4 + 1) - n ≤ 4))
      (pow_le_pow_left₀ hx0 hle_xb 4)) (pow_le_pow_left₀ (by positivity) hqm_pow4 n)
      (by positivity) (by positivity)

private lemma z2_prep_base {c : Z2Cert} {x : ℝ}
    (hla : (c.laLo : ℝ) / (ONE_D : ℝ) ≤ lamInf ((c.xaP : ℝ) / (c.xaQ : ℝ)))
    (hlb : (c.lbLo : ℝ) / (ONE_D : ℝ) ≤ lamInf ((c.xbP : ℝ) / (c.xbQ : ℝ)))
    (hcPhi : 1 / Real.sqrt (4 * Real.pi * (1 + (c.xaP : ℝ) / (c.xaQ : ℝ))) ≤ (c.cPhi : ℝ) / (ONE_D : ℝ))
    (hqm : ((c.xaP : ℝ) / (c.xaQ : ℝ)) * (2 * Real.exp 1) ^ 4 ≤
      (((c.qm : ℝ) / (ONE_D : ℝ)) * ((c.laLo : ℝ) / (ONE_D : ℝ))) ^ 4)
    (hxa_le : (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ x) (hle_xb : x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ))
    (hG1 : 0 < c.xaP ∧ 0 < c.xaQ ∧ 0 < c.xbQ ∧ c.xaQ < c.xaP ∧ c.xaP * c.xbQ ≤ c.xbP * c.xaQ)
    (hG2 : 0 < c.laLo ∧ 0 < c.lbLo ∧ dyDivCe (ONE_D * ONE_D) c.laLo ≤ c.invLa)
    (hG3 : dyDivCe ((c.xbP + c.xbQ) * ONE_D * ONE_D) (c.xbQ * c.lbLo) ≤ c.rhoHi)
    (hG4 : c.rhoHi ≤ ONE_D ∧ c.r2 < ONE_D ∧ c.r3 < ONE_D ∧ dyDivCe (62 * 62 * c.r4) (61 * 61) < ONE_D)
    (hG5 : c.rhoHi * ONE_D ≤ c.r2 * c.r2 ∧ c.rhoHi ^ 2 * ONE_D ≤ c.r3 ^ 3 ∧ c.rhoHi ^ 3 * ONE_D ≤ c.r4 ^ 4)
    (hG6 : 62 * c.r2 * c.r2 ≤ 61 * ONE_D * ONE_D ∧ 62 * c.r3 * c.r3 ≤ 61 * ONE_D * ONE_D ∧
           62 ^ 4 * c.r4 ≤ 61 ^ 4 * ONE_D)
    (hG7 : c.cPhi * c.cPhi ≤ 32 * c.invLa * c.invLa ∧ c.qm < ONE_D ∧
           dyDivCe (c.xbP * ONE_D * ONE_D) (c.xbQ * c.lbLo) ≤ c.q1 ∧
           dyDivCe (61 * c.q1) 60 < ONE_D ∧ dyDivCe (116 * c.q1) 115 < ONE_D ∧
           c.xbP * ONE_D ^ 4 ≤ c.xbQ4 ^ 4 * c.xbQ)
    (hrp0 : ONE_D ≤ c.rhoPowTab.getD 0 0) (hqp0 : ONE_D ≤ c.qmPowTab.getD 0 0)
    (hq1p0 : ONE_D ≤ c.q1PowTab.getD 0 0)
    (hG9b : allRange1 (fun k =>
      decide (dyMulCe (c.rhoPowTab.getD (k - 1) 0) c.rhoHi ≤ c.rhoPowTab.getD k 0 ∧
              dyMulCe (c.qmPowTab.getD (k - 1) 0) c.qm ≤ c.qmPowTab.getD k 0 ∧
              dyMulCe (c.q1PowTab.getD (k - 1) 0) c.q1 ≤ c.q1PowTab.getD k 0)) 60 = true)
    (hG10b : allRange1 (fun n =>
      if n < 4 then true else
      let s := sumUpTo (fun h =>
        if 2 ≤ h ∧ n % h = 0 then
          let m := n / h
          let pm := if m = 1 then c.invLa else dyDivCe (dyMulCe c.cPhi (isqNat m)) (m * m)
          dyDivCe (phiTab60.getD h 0 * dyMulCe pm (c.rhoPowTab.getD (n - m) 0)) (h * h)
        else 0) n
      decide (s ≤ c.jeTab.getD n 0)) 60 = true) :
    Z2BasePrep c x := by
  have hO := one_d_pos; have hlam := lamInf_pos x
  rcases hG1 with ⟨hxaP, hxaQ, hxbQ, hxa_gt1_n, _⟩
  rcases hG2 with ⟨hlaLo_pos, hlbLo_pos, hinvLa_ok⟩
  rcases hG4 with ⟨hrho1_n, hr2_lt, hr3_lt, hq4_lt⟩
  rcases hG5 with ⟨hr2_sq_n, hr3_cb_n, hr4_q_n⟩
  rcases hG6 with ⟨hm2_n, hm3_n, hm4_n⟩
  rcases hG7 with ⟨hcphi_inv_n, hqm_lt, hq1_ok, hq1_61_lt, hq1_116_lt, hxbQ4_n⟩
  set xa : ℝ := (c.xaP : ℝ) / (c.xaQ : ℝ)
  set xb : ℝ := (c.xbP : ℝ) / (c.xbQ : ℝ)
  have hxaQ_r : (0 : ℝ) < c.xaQ := by exact_mod_cast hxaQ
  have hxbQ_r : (0 : ℝ) < c.xbQ := by exact_mod_cast hxbQ
  have hla0 : (0 : ℝ) < (c.laLo : ℝ) / ONE_D := div_pos (by exact_mod_cast hlaLo_pos) hO
  have hlb0 : (0 : ℝ) < (c.lbLo : ℝ) / ONE_D := div_pos (by exact_mod_cast hlbLo_pos) hO
  have hxa_gt1 : 1 < xa := by dsimp only [xa]; rw [one_lt_div hxaQ_r]; exact_mod_cast hxa_gt1_n
  have hx_gt1 : 1 < x := lt_of_lt_of_le hxa_gt1 hxa_le
  have hxb_gt1 : 1 < xb := lt_of_lt_of_le hx_gt1 hle_xb
  have hinvLa : (lamInf x)⁻¹ ≤ (c.invLa : ℝ) / ONE_D := calc
    (lamInf x)⁻¹ ≤ ((c.laLo : ℝ) / ONE_D)⁻¹ := inv_anti₀ hla0 (le_trans hla (lamInf_mono hxa_gt1 hxa_le))
    _ = ((ONE_D * ONE_D : ℕ) : ℝ) / (c.laLo : ℝ) / ONE_D := by
        push_cast; field_simp [hO.ne', (show (c.laLo : ℝ) ≠ 0 by exact_mod_cast hlaLo_pos.ne')]
    _ ≤ _ := le_trans (dyDivCe_div_oneD hlaLo_pos) (div_le_div_of_nonneg_right (by exact_mod_cast hinvLa_ok) hO.le)
  have hrho_le : (1 + x) / lamInf x ≤ (c.rhoHi : ℝ) / ONE_D := calc
    (1 + x) / lamInf x ≤ (1 + xb) / lamInf xb := rho_mono hx_gt1 hle_xb
    _ ≤ (1 + xb) / ((c.lbLo : ℝ) / ONE_D) := div_le_div_of_nonneg_left (by linarith only [hxb_gt1]) hlb0 hlb
    _ = (((c.xbP + c.xbQ) * ONE_D * ONE_D : ℕ) : ℝ) / ((c.xbQ * c.lbLo : ℕ) : ℝ) / ONE_D := by
        dsimp only [xb]; push_cast
        field_simp [hO.ne', hxbQ_r.ne', (show (c.lbLo : ℝ) ≠ 0 by exact_mod_cast hlbLo_pos.ne')]; ring
    _ ≤ _ := le_trans (dyDivCe_div_oneD (Nat.mul_pos hxbQ hlbLo_pos))
        (div_le_div_of_nonneg_right (by exact_mod_cast hG3) hO.le)
  have hq1_le : x / lamInf x ≤ (c.q1 : ℝ) / ONE_D := calc
    x / lamInf x ≤ xb / lamInf xb := x_div_lamInf_mono hx_gt1 hle_xb
    _ ≤ xb / ((c.lbLo : ℝ) / ONE_D) := div_le_div_of_nonneg_left (by linarith only [hxb_gt1]) hlb0 hlb
    _ = ((c.xbP * ONE_D * ONE_D : ℕ) : ℝ) / ((c.xbQ * c.lbLo : ℕ) : ℝ) / ONE_D := by
        dsimp only [xb]; push_cast
        field_simp [hO.ne', hxbQ_r.ne', (show (c.lbLo : ℝ) ≠ 0 by exact_mod_cast hlbLo_pos.ne')]
    _ ≤ _ := le_trans (dyDivCe_div_oneD (Nat.mul_pos hxbQ hlbLo_pos))
        (div_le_div_of_nonneg_right (by exact_mod_cast hq1_ok) hO.le)
  have hcPhi_x : 1 / Real.sqrt (4 * Real.pi * (1 + x)) ≤ (c.cPhi : ℝ) / ONE_D :=
    le_trans (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by have := Real.pi_pos; positivity))
      (Real.sqrt_le_sqrt (by have := Real.pi_pos; nlinarith only [hxa_le, this]))) hcPhi
  have hpk_lam : ∀ n, 1 ≤ n → (PKernel n).eval₂ (Rat.castHom ℝ) x / lamInf x ^ n ≤
      ((c.cPhi : ℝ) / ONE_D) / ((n : ℝ) ^ 2 * Real.sqrt n) := fun n hn => by
    have h1 := div_le_div_of_nonneg_right (PKernel_eval_le_lam hn hx_gt1) (pow_pos hlam n).le
    rw [div_div, mul_comm _ (lamInf x ^ n), ← div_div, div_self (pow_pos hlam n).ne',
        Real.sqrt_mul (by have := Real.pi_pos; positivity : 0 ≤ 4 * Real.pi * (1 + x))] at h1
    exact le_trans (by convert h1 using 1; ring) (div_le_div_of_nonneg_right hcPhi_x (by positivity))
  have hqm_pow4 : x * (2 * Real.exp 1) ^ 4 / lamInf x ^ 4 ≤ ((c.qm : ℝ) / ONE_D) ^ 4 := calc
    x * (2 * Real.exp 1) ^ 4 / lamInf x ^ 4 = (x / lamInf x ^ 4) * (2 * Real.exp 1) ^ 4 := by ring
    _ ≤ (xa / lamInf xa ^ 4) * (2 * Real.exp 1) ^ 4 :=
        mul_le_mul_of_nonneg_right (x_div_lamInf_pow4_anti hxa_gt1 hxa_le) (by positivity)
    _ ≤ (xa / ((c.laLo : ℝ) / ONE_D) ^ 4) * (2 * Real.exp 1) ^ 4 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by linarith only [hxa_gt1])
          (pow_pos hla0 4) (pow_le_pow_left₀ hla0.le hla 4)) (by positivity)
    _ = (xa * (2 * Real.exp 1) ^ 4) / ((c.laLo : ℝ) / ONE_D) ^ 4 := by ring
    _ ≤ (((c.qm : ℝ) / ONE_D) * ((c.laLo : ℝ) / ONE_D)) ^ 4 / ((c.laLo : ℝ) / ONE_D) ^ 4 :=
        div_le_div_of_nonneg_right hqm (by positivity)
    _ = _ := by rw [mul_pow, mul_div_cancel_right₀ _ (pow_pos hla0 4).ne']
  obtain ⟨hx_tilt_qm, hx_tilt_qm_xb⟩ := z2_tilt_pow4_bounds hx_gt1 hle_xb hxbQ hxbQ4_n hqm_pow4
  have hrhoPow := dyPowTab_sound (r := (1 + x) / lamInf x) (a := c.rhoHi) (tab := c.rhoPowTab) (N := 60)
    (by positivity) hrho_le hrp0 fun k h1 h2 => (of_decide_eq_true (allRange1_eq_true hG9b k h1 h2)).1
  have hqmPow := dyPowTab_sound (r := (c.qm : ℝ) / ONE_D) (a := c.qm) (tab := c.qmPowTab) (N := 60)
    (by positivity) le_rfl hqp0 fun k h1 h2 => (of_decide_eq_true (allRange1_eq_true hG9b k h1 h2)).2.1
  have hq1Pow := dyPowTab_sound (r := x / lamInf x) (a := c.q1) (tab := c.q1PowTab) (N := 60)
    (by positivity) hq1_le hq1p0 fun k h1 h2 => (of_decide_eq_true (allRange1_eq_true hG9b k h1 h2)).2.2
  have hjeTab := z2_jeTab_sound (by linarith only [hx_gt1]) hinvLa hpk_lam hrhoPow hG10b
  have hr2_sq : (1 + x) / lamInf x ≤ ((c.r2 : ℝ) / ONE_D) ^ 2 := le_trans hrho_le (by
    rw [div_pow, div_le_div_iff₀ hO (pow_pos hO 2)]
    have : (c.rhoHi : ℝ) * ONE_D ≤ (c.r2 : ℝ) * c.r2 := by exact_mod_cast hr2_sq_n
    nlinarith only [this, hO])
  have hr3_cb : ((1 + x) / lamInf x) ^ 2 ≤ ((c.r3 : ℝ) / ONE_D) ^ 3 :=
    le_trans (pow_le_pow_left₀ (by positivity) hrho_le 2) (by
      rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hO 2) (pow_pos hO 3)]
      have : (c.rhoHi : ℝ) ^ 2 * ONE_D ≤ (c.r3 : ℝ) ^ 3 := by exact_mod_cast hr3_cb_n
      nlinarith only [this, pow_pos hO 2])
  have hr4_q : ((1 + x) / lamInf x) ^ 3 ≤ ((c.r4 : ℝ) / ONE_D) ^ 4 :=
    le_trans (pow_le_pow_left₀ (by positivity) hrho_le 3) (by
      rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hO 3) (pow_pos hO 4)]
      have : (c.rhoHi : ℝ) ^ 3 * ONE_D ≤ (c.r4 : ℝ) ^ 4 := by exact_mod_cast hr4_q_n
      nlinarith only [this, pow_pos hO 3])
  have hcp_inv : ((c.cPhi : ℝ) / ONE_D) / (4 * Real.sqrt 2) ≤ (c.invLa : ℝ) / ONE_D := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : ((c.cPhi : ℝ) / ONE_D) ^ 2 ≤ (((c.invLa : ℝ) / ONE_D) * (4 * Real.sqrt 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_pow, div_pow,
          show (4 : ℝ) ^ 2 * 2 = 32 by norm_num, mul_comm _ (32 : ℝ), ← mul_div_assoc]
      have : (c.cPhi : ℝ) * c.cPhi ≤ 32 * c.invLa * c.invLa := by exact_mod_cast hcphi_inv_n
      exact div_le_div_of_nonneg_right (by nlinarith only [this]) (pow_pos hO 2).le
    nlinarith only [hsq, show (0 : ℝ) ≤ (c.cPhi : ℝ) / ONE_D by positivity,
      show (0 : ℝ) ≤ ((c.invLa : ℝ) / ONE_D) * (4 * Real.sqrt 2) by positivity]
  have hje_asy_dec : ∀ n, 61 ≤ n → polyNorm (JErr n) x / lamInf x ^ n ≤
      Real.sqrt 2 * ((c.cPhi : ℝ) / ONE_D) * ((c.r2 : ℝ) / ONE_D) ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) +
      2 * Real.sqrt 3 * ((c.cPhi : ℝ) / ONE_D) * ((c.r3 : ℝ) / ONE_D) ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) +
      ((c.invLa : ℝ) / ONE_D) * Real.log n * ((c.r4 : ℝ) / ONE_D) ^ n := fun n hn =>
    jErr_norm_le_asy_decomp hn hx_gt1 hcPhi_x hinvLa hcp_inv
      (le_trans hrho_le ((div_le_one hO).2 (by exact_mod_cast hrho1_n)))
      (by positivity) hr2_sq (by positivity) hr3_cb (by positivity) hr4_q
  have hm2_r : 62 * ((c.r2 : ℝ) / ONE_D) ^ 2 ≤ 61 := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hO 2)]
    have h2 : 62 * (c.r2 : ℝ) * c.r2 ≤ 61 * ONE_D * ONE_D := by exact_mod_cast hm2_n
    nlinarith only [h2]
  have hm3_r : 62 * ((c.r3 : ℝ) / ONE_D) ^ 2 ≤ 61 := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hO 2)]
    have h3 : 62 * (c.r3 : ℝ) * c.r3 ≤ 61 * ONE_D * ONE_D := by exact_mod_cast hm3_n
    nlinarith only [h3]
  have hm4_r : 62 ^ 4 * ((c.r4 : ℝ) / ONE_D) ≤ 61 ^ 4 := by
    rw [mul_div_assoc', div_le_iff₀ hO]; exact_mod_cast hm4_n
  have hjm_ge : ∀ (n0 sqCe logHi : ℕ), 61 ≤ n0 → n0 ≤ sqCe ^ 2 →
      Real.log (n0 : ℝ) ≤ (logHi : ℝ) / ONE_D →
      ∀ n, n0 ≤ n → (n : ℝ) ^ 3 * (polyNorm (JErr n) x / lamInf x ^ n) ≤
        (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 n0 sqCe logHi : ℝ) / ONE_D := fun n0 sqCe logHi hn0 hsq hlog n hnn => by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsqn := Real.sq_sqrt hnR.le
    have hd1 := mul_le_mul_of_nonneg_left (hje_asy_dec n (by omega)) (pow_pos hnR 3).le
    have heq : (n : ℝ) ^ 3 * (Real.sqrt 2 * ((c.cPhi : ℝ) / ONE_D) * ((c.r2 : ℝ) / ONE_D) ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) +
        2 * Real.sqrt 3 * ((c.cPhi : ℝ) / ONE_D) * ((c.r3 : ℝ) / ONE_D) ^ n / ((n : ℝ) ^ 2 * Real.sqrt n) +
        ((c.invLa : ℝ) / ONE_D) * Real.log n * ((c.r4 : ℝ) / ONE_D) ^ n) =
      Real.sqrt 2 * ((c.cPhi : ℝ) / ONE_D) * Real.sqrt n * ((c.r2 : ℝ) / ONE_D) ^ n +
        2 * Real.sqrt 3 * ((c.cPhi : ℝ) / ONE_D) * Real.sqrt n * ((c.r3 : ℝ) / ONE_D) ^ n +
        ((c.invLa : ℝ) / ONE_D) * (n : ℝ) ^ 3 * Real.log n * ((c.r4 : ℝ) / ONE_D) ^ n := by
      field_simp [hnR.ne', (Real.sqrt_pos.2 hnR).ne']; ring_nf; rw [hsqn]; ring
    rw [heq] at hd1
    exact le_trans hd1 (le_trans (jm3AsyR_anti (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) hm2_r hm3_r hm4_r hn0 hnn) (jm3AsyR_le_nat (by omega) hsq hlog))
  exact ⟨hxaP, hxaQ, hxbQ, hr2_lt, hr3_lt, hq4_lt, hqm_lt, hq1_61_lt, hq1_116_lt,
    hxa_gt1, hx_gt1, hxb_gt1, hinvLa, hrho_le, hq1_le, hpk_lam, hx_tilt_qm, hx_tilt_qm_xb,
    hrhoPow, hqmPow, hq1Pow, hjeTab, hje_asy_dec, hjm_ge⟩

/-! ### 3. Prep Stages 2 & 3 (`z2_prep_exp`, `z2_prep_ch`, `z2_prep_ch_kb`, `z2_prepare`) -/

private lemma polyNorm_JPoly2_le {x : ℝ} (hx0 : 0 ≤ x) :
    polyNorm (JPoly 2) x ≤ (1 / 2 : ℝ) * (1 + x) := by
  rw [JPoly_two]
  refine le_trans (polyNorm_C_mul (1 / 2 : ℚ) (1 + X) hx0) ?_
  rw [polyNorm_eq_eval_of_nonneg (fun k => by simp only [coeff_add, coeff_one, coeff_X]; split_ifs <;> norm_num) x]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), le_rfl]

private lemma z2_jnTab_sound {c : Z2Cert} {x : ℝ} (bp : Z2BasePrep c x)
    (hle_xb : x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ))
    (hG11 : c.invLa ≤ c.jnTab.getD 1 0 ∧
      dyDivCe ((c.xbP + c.xbQ) * dyMulCe c.invLa c.invLa) (2 * c.xbQ) ≤ c.jnTab.getD 2 0 ∧
      dyDivCe ((4 * c.xbQ * c.xbQ + c.xbP * c.xbQ + c.xbP * c.xbP) *
        dyMulCe (dyMulCe c.invLa c.invLa) c.invLa) (3 * c.xbQ * c.xbQ) ≤ c.jnTab.getD 3 0)
    (hG12b : allRange1 (fun n => if n < 4 then true else
      decide (dyDivCe (dyMulCe c.cPhi (isqNat n)) (n * n) + c.jeTab.getD n 0 ≤ c.jnTab.getD n 0)) 60 = true) :
    ∀ n, 1 ≤ n → n ≤ 60 →
      polyNorm (JPoly n) x / lamInf x ^ n ≤ (c.jnTab.getD n 0 : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos; have hlam := lamInf_pos x
  have hx0 : 0 ≤ x := by linarith only [bp.hx_gt1]
  have hxbQ_r : (0 : ℝ) < c.xbQ := by exact_mod_cast bp.hxbQ
  set xb : ℝ := (c.xbP : ℝ) / (c.xbQ : ℝ)
  intro n hn1 hn60; by_cases hn4 : 4 ≤ n
  · have hchk := allRange1_eq_true hG12b n hn1 hn60
    simp only [show ¬ n < 4 by omega, ↓reduceIte] at hchk
    rw [JPoly_eq_PKernel_add_JErr hn1]
    have hadd := div_le_div_of_nonneg_right (polyNorm_add_le (PKernel n) (JErr n) hx0) (pow_pos hlam n).le
    rw [add_div, polyNorm_eq_eval_of_nonneg (PKernel_coeff_nonneg n) x] at hadd
    have hpk_n : (PKernel n).eval₂ (Rat.castHom ℝ) x / lamInf x ^ n ≤
        (dyDivCe (dyMulCe c.cPhi (isqNat n)) (n * n) : ℝ) / ONE_D := calc
      _ ≤ (((c.cPhi : ℝ) / ONE_D) * (Real.sqrt n)⁻¹) / ((n * n : ℕ) : ℝ) := by
            convert bp.hpk_lam n hn1 using 1; push_cast; rw [inv_eq_one_div]; ring
      _ ≤ (dyMulCe c.cPhi (isqNat n) : ℝ) / ((n * n : ℕ) : ℝ) / ONE_D := by
            rw [div_right_comm]; exact div_le_div_of_nonneg_right
              (dyMulCe_sound (by positivity) le_rfl (isqNat_sound hn1 hn60)) (by positivity)
      _ ≤ _ := dyDivCe_div_oneD (Nat.mul_pos (by omega) (by omega))
    refine le_trans hadd (le_trans (add_le_add hpk_n (bp.hjeTab n hn4 hn60)) ?_)
    rw [← add_div, ← Nat.cast_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hchk) hO.le
  · interval_cases n
    · rw [JPoly_one, polyNorm_one, pow_one, one_div]
      exact le_trans bp.hinvLa (div_le_div_of_nonneg_right (by exact_mod_cast hG11.1) hO.le)
    · calc polyNorm (JPoly 2) x / lamInf x ^ 2 ≤ ((1 / 2 : ℝ) * (1 + x)) / lamInf x ^ 2 :=
            div_le_div_of_nonneg_right (polyNorm_JPoly2_le hx0) (pow_pos hlam 2).le
        _ = ((1 + x) / 2) * ((lamInf x)⁻¹ * (lamInf x)⁻¹) := by ring
        _ ≤ ((1 + xb) / 2) * ((dyMulCe c.invLa c.invLa : ℝ) / ONE_D) :=
            mul_le_mul (by linarith only [hle_xb]) (dyMulCe_sound (by positivity) bp.hinvLa bp.hinvLa)
              (by positivity) (by linarith only [bp.hxb_gt1])
        _ = (((c.xbP + c.xbQ) * dyMulCe c.invLa c.invLa : ℕ) : ℝ) / ((2 * c.xbQ : ℕ) : ℝ) / ONE_D := by
            dsimp only [xb]; push_cast; field_simp [hO.ne', hxbQ_r.ne']; ring
        _ ≤ _ := le_trans (dyDivCe_div_oneD (Nat.mul_pos (by omega) bp.hxbQ))
            (div_le_div_of_nonneg_right (by exact_mod_cast hG11.2.1) hO.le)
    · have hp3 : polyNorm (JPoly 3) x ≤ (1 / 3 : ℝ) * (4 + x + x ^ 2) := by
        rw [JPoly_three]
        refine le_trans (polyNorm_C_mul (1 / 3 : ℚ) (4 + X + X ^ 2) hx0) ?_
        rw [polyNorm_eq_eval_of_nonneg (fun k => by
          have hc4 : ((4 : Polynomial ℚ)).coeff k = if k = 0 then 4 else 0 := by
            rw [show (4 : Polynomial ℚ) = C (4 : ℚ) from (map_ofNat C 4).symm, coeff_C]
          simp only [coeff_add, hc4, coeff_X, coeff_X_pow]; split_ifs <;> norm_num) x]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_pow, Polynomial.eval₂_ofNat,
          Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), le_rfl]
      have h3 := dyMulCe_sound (by positivity) (dyMulCe_sound (by positivity) bp.hinvLa bp.hinvLa) bp.hinvLa
      calc polyNorm (JPoly 3) x / lamInf x ^ 3 ≤ ((1 / 3 : ℝ) * (4 + x + x ^ 2)) / lamInf x ^ 3 :=
            div_le_div_of_nonneg_right hp3 (pow_pos hlam 3).le
        _ = ((4 + x + x ^ 2) / 3) * (((lamInf x)⁻¹ * (lamInf x)⁻¹) * (lamInf x)⁻¹) := by ring
        _ ≤ ((4 + xb + xb ^ 2) / 3) * ((dyMulCe (dyMulCe c.invLa c.invLa) c.invLa : ℝ) / ONE_D) :=
            mul_le_mul (by nlinarith only [hx0, hle_xb]) h3 (by positivity) (by positivity)
        _ = (((4 * c.xbQ * c.xbQ + c.xbP * c.xbQ + c.xbP * c.xbP) *
              dyMulCe (dyMulCe c.invLa c.invLa) c.invLa : ℕ) : ℝ) / ((3 * c.xbQ * c.xbQ : ℕ) : ℝ) / ONE_D := by
            dsimp only [xb]; push_cast; field_simp [hO.ne', hxbQ_r.ne']
        _ ≤ _ := le_trans (dyDivCe_div_oneD (Nat.mul_pos (Nat.mul_pos (by omega) bp.hxbQ) bp.hxbQ))
            (div_le_div_of_nonneg_right (by exact_mod_cast hG11.2.2) hO.le)

private lemma z2_prep_exp {c : Z2Cert} {x : ℝ} (bp : Z2BasePrep c x)
    (hle_xb : x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ))
    (hhh0 : ONE_D ≤ c.hHiTab.getD 0 0) (hhl0 : c.hLoTab.getD 0 0 ≤ ONE_D)
    (hG11 : c.invLa ≤ c.jnTab.getD 1 0 ∧
      dyDivCe ((c.xbP + c.xbQ) * dyMulCe c.invLa c.invLa) (2 * c.xbQ) ≤ c.jnTab.getD 2 0 ∧
      dyDivCe ((4 * c.xbQ * c.xbQ + c.xbP * c.xbQ + c.xbP * c.xbP) *
        dyMulCe (dyMulCe c.invLa c.invLa) c.invLa) (3 * c.xbQ * c.xbQ) ≤ c.jnTab.getD 3 0)
    (hG12b : allRange1 (fun n => if n < 4 then true else
      decide (dyDivCe (dyMulCe c.cPhi (isqNat n)) (n * n) + c.jeTab.getD n 0 ≤ c.jnTab.getD n 0)) 60 = true)
    (hG13 : c.rhoHi ≤ c.vTab.getD 1 0 ∧ dyDivCe (dyMulCe c.rhoHi c.rhoHi) 2 ≤ c.vTab.getD 2 0)
    (hG14b : allRange1 (fun n => if n < 3 then true else
      decide (dyDivCe ((c.xbP + c.xbQ) * c.jnTab.getD n 0) c.xbQ ≤ c.vTab.getD n 0)) 60 = true)
    (hG15b : allRange1 (fun t =>
      decide (dyDivCe (sumUpTo (fun k => k * c.vTab.getD k 0 * c.hHiTab.getD (t - k) 0) t) (t * ONE_D) ≤
        c.hHiTab.getD t 0)) 60 = true)
    (hG16b : allRange1 (fun t =>
      decide (c.hLoTab.getD t 0 ≤
        sumUpTo (fun k => k * c.vTab.getD k 0 * c.hLoTab.getD (t - k) 0) t / (t * ONE_D))) 20 = true)
    (hmt_t : dyDivCe ((c.xbP + c.xbQ) *
      (c.cPhi + dyMulCe (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 61 8 z2Log64Hi) z2Isq61)) c.xbQ ≤ c.mt)
    (hG18b : allRange1 (fun k => if k < 30 then true else
      decide (dyMulCe (c.jnTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.mtJ ∧
              dyMulCe (c.vTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.mt ∧
              dyMulCe (c.hHiTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.ch)) 60 = true) :
    Z2ExpPrep c x := by
  have hO := one_d_pos; have hlam := lamInf_pos x
  have hx0 : 0 ≤ x := by linarith only [bp.hx_gt1]
  have hxbQ_r : (0 : ℝ) < c.xbQ := by exact_mod_cast bp.hxbQ
  set xb : ℝ := (c.xbP : ℝ) / (c.xbQ : ℝ)
  have hjm61 := bp.hjm_ge 61 8 z2Log64Hi (by omega) (by norm_num)
    (le_trans (Real.log_le_log (by norm_num) (by norm_num)) z2_log64_sound)
  have hjnTab := z2_jnTab_sound bp hle_xb hG11 hG12b
  have hjn_tail_raw : ∀ n, 61 ≤ n → polyNorm (JPoly n) x / lamInf x ^ n * ((n : ℝ) ^ 2 * Real.sqrt n) ≤
      ((c.cPhi + dyMulCe (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 61 8 z2Log64Hi) z2Isq61 : ℕ) : ℝ) / ONE_D := fun n hn => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [JPoly_eq_PKernel_add_JErr (by omega), Nat.cast_add, add_div]
    have hadd := div_le_div_of_nonneg_right (polyNorm_add_le (PKernel n) (JErr n) hx0) (pow_pos hlam n).le
    rw [add_div, polyNorm_eq_eval_of_nonneg (PKernel_coeff_nonneg n) x] at hadd
    have h1 : (PKernel n).eval₂ (Rat.castHom ℝ) x / lamInf x ^ n * ((n : ℝ) ^ 2 * Real.sqrt n) ≤ (c.cPhi : ℝ) / ONE_D := by
      have := mul_le_mul_of_nonneg_right (bp.hpk_lam n (by omega)) (by positivity : 0 ≤ (n : ℝ) ^ 2 * Real.sqrt n)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h2 : polyNorm (JErr n) x / lamInf x ^ n * ((n : ℝ) ^ 2 * Real.sqrt n) ≤
        (dyMulCe (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 61 8 z2Log64Hi) z2Isq61 : ℝ) / ONE_D := by
      rw [show polyNorm (JErr n) x / lamInf x ^ n * ((n : ℝ) ^ 2 * Real.sqrt n) =
          ((n : ℝ) ^ 3 * (polyNorm (JErr n) x / lamInf x ^ n)) * (Real.sqrt n)⁻¹ by
            field_simp [hn0.ne', (Real.sqrt_pos.2 hn0).ne']; ring_nf; rw [Real.sq_sqrt hn0.le]]
      exact dyMulCe_sound (by positivity) (hjm61 n hn)
        (le_trans (inv_anti₀ (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_le_sqrt (by exact_mod_cast hn))) z2_isq61_sound)
    exact le_trans (mul_le_mul_of_nonneg_right hadd (by positivity)) (by rw [add_mul]; exact add_le_add h1 h2)
  have hv_nn : ∀ k, 1 ≤ k → 0 ≤ z2VR c k := fun k hk => by
    unfold z2VR; simp only [show k ≠ 0 by omega, ↓reduceIte]; split_ifs <;> positivity
  have hv_maj_J : ∀ k, 1 ≤ k → (1 + x) * (polyNorm (JPoly k) x / lamInf x ^ k) ≤ z2VR c k := fun k hk => by
    unfold z2VR; simp only [show k ≠ 0 by omega, ↓reduceIte]; split_ifs with hk60
    · by_cases hk3 : 3 ≤ k
      · have hchk := allRange1_eq_true hG14b k hk hk60
        simp only [show ¬ k < 3 by omega, ↓reduceIte] at hchk
        calc _ ≤ (1 + xb) * ((c.jnTab.getD k 0 : ℝ) / ONE_D) :=
              mul_le_mul (by linarith only [hle_xb]) (hjnTab k hk hk60)
                (div_nonneg (polyNorm_nonneg _ hx0) (by positivity)) (by linarith only [bp.hxb_gt1])
          _ = ((c.xbP + c.xbQ) * c.jnTab.getD k 0 : ℕ) / (c.xbQ : ℝ) / ONE_D := by
              dsimp only [xb]; push_cast; field_simp [hO.ne', hxbQ_r.ne']; ring
          _ ≤ _ := le_trans (dyDivCe_div_oneD bp.hxbQ) (div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hchk) hO.le)
      · interval_cases k
        · rw [JPoly_one, polyNorm_one, pow_one, mul_one_div]
          exact le_trans bp.hrho_le (div_le_div_of_nonneg_right (by exact_mod_cast hG13.1) hO.le)
        · calc (1 + x) * (polyNorm (JPoly 2) x / lamInf x ^ 2)
              ≤ (1 + x) * ((1 / 2 : ℝ) * (1 + x) / lamInf x ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (polyNorm_JPoly2_le hx0) (pow_pos hlam 2).le) (by linarith only [hx0])
            _ = (((1 + x) / lamInf x) * ((1 + x) / lamInf x)) / 2 := by ring
            _ ≤ (dyMulCe c.rhoHi c.rhoHi : ℝ) / 2 / ONE_D := by
                rw [div_right_comm]; exact div_le_div_of_nonneg_right (dyMulCe_sound (by positivity) bp.hrho_le bp.hrho_le) (by norm_num)
            _ ≤ _ := le_trans (dyDivCe_div_oneD (b := 2) (by decide)) (div_le_div_of_nonneg_right (by exact_mod_cast hG13.2) hO.le)
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      rw [le_div_iff₀ (by positivity), mul_assoc]
      calc _ ≤ (1 + xb) * (((c.cPhi + dyMulCe (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 61 8 z2Log64Hi) z2Isq61 : ℕ) : ℝ) / ONE_D) :=
            mul_le_mul (by linarith only [hle_xb]) (hjn_tail_raw k (by omega))
              (mul_nonneg (div_nonneg (polyNorm_nonneg _ hx0) (by positivity)) (by positivity)) (by linarith only [bp.hxb_gt1])
        _ = (((c.xbP + c.xbQ) * (c.cPhi + dyMulCe (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 61 8 z2Log64Hi) z2Isq61) : ℕ) : ℝ) /
              (c.xbQ : ℝ) / ONE_D := by dsimp only [xb]; push_cast; field_simp [hO.ne', hxbQ_r.ne']; ring
        _ ≤ _ := le_trans (dyDivCe_div_oneD bp.hxbQ) (div_le_div_of_nonneg_right (by exact_mod_cast hmt_t) hO.le)
  have hr_maj : ∀ s, 1 ≤ s → (1 + x) * polyNorm (RPoly s) x / lamInf x ^ s ≤ expRec (z2VR c) s := by
    intro s; induction s using Nat.strongRecOn with
    | ind s ih =>
      intro hs1; have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      have hpn_s : (s : ℝ) * polyNorm (RPoly s) x ≤ (s : ℝ) * polyNorm (JPoly s) x +
          (1 + x) * ∑ k ∈ Ico 1 s, (k : ℝ) * polyNorm (JPoly k) x * polyNorm (RPoly (s - k)) x := by
        have hp1 := congrArg (fun P => polyNorm P x) (RPoly_ode hs1)
        rw [polyNorm_C_nat_mul s (RPoly s) x] at hp1; rw [hp1]
        refine le_trans (polyNorm_add_le _ _ hx0) (add_le_add (le_of_eq (polyNorm_C_nat_mul s (JPoly s) x)) ?_)
        refine le_trans (polyNorm_mul_le _ _ hx0) ?_
        rw [polyNorm_X_sub_one hx0]
        refine mul_le_mul_of_nonneg_left (le_trans (polyNorm_sum_le _ _ hx0) (sum_le_sum fun k _ => ?_)) (by linarith only [hx0])
        exact le_trans (polyNorm_mul_le _ _ hx0) (mul_le_mul_of_nonneg_right
          (le_of_eq (polyNorm_C_nat_mul k (JPoly k) x)) (polyNorm_nonneg _ hx0))
      have hexp := expRec_succ (z2VR c) (s - 1); rw [show s - 1 + 1 = s by omega] at hexp
      rw [← mul_le_mul_iff_right₀ hs0, hexp,
          show Icc 1 s = insert s (Ico 1 s) by ext k; simp only [mem_Icc, mem_insert, mem_Ico]; omega,
          sum_insert (by simp), Nat.sub_self, expRec_zero, mul_one]
      have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpn_s (by linarith only [hx0] : 0 ≤ 1 + x)) (pow_pos hlam s).le
      have hring1 : ∀ A B C D : ℝ, A * (B * C) / D = B * (A * C / D) := fun _ _ _ _ => by ring
      rw [mul_add, add_div, hring1] at hmul
      refine le_trans hmul (add_le_add ?_ ?_)
      · rw [hring1, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hv_maj_J s hs1) hs0.le
      · rw [mul_sum, mul_sum, sum_div]; refine sum_le_sum fun k hk => ?_; rw [mem_Ico] at hk
        have hring2 : ∀ A K J R L1 L2 : ℝ, A * (A * (K * J * R)) / (L1 * L2) =
            K * (A * (J / L1)) * (A * R / L2) := fun _ _ _ _ _ _ => by ring
        rw [show lamInf x ^ s = lamInf x ^ k * lamInf x ^ (s - k) by rw [← pow_add, show k + (s - k) = s by omega], hring2]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hv_maj_J k hk.1) (Nat.cast_nonneg _))
          (ih (s - k) (by omega) (by omega))
          (div_nonneg (mul_nonneg (by linarith only [hx0]) (polyNorm_nonneg _ hx0)) (by positivity))
          (mul_nonneg (Nat.cast_nonneg _) (hv_nn k hk.1))
  exact
    ⟨fun k h1 h2 => by unfold z2VR; simp only [show k ≠ 0 by omega, h2, ↓reduceIte],
     fun k hk => by unfold z2VR; simp only [show k ≠ 0 by omega, show ¬ k ≤ 60 by omega, ↓reduceIte],
     hv_nn, hjnTab, hjn_tail_raw, hr_maj,
     expRecHiWitness_sound (vR := z2VR c) (vTab := c.vTab) (hTab := c.hHiTab) (N := 60) hv_nn
       (fun k h1 h2 => by unfold z2VR; simp only [show k ≠ 0 by omega, h2, ↓reduceIte, le_rfl])
       hhh0 (fun t h1 h2 => of_decide_eq_true (allRange1_eq_true hG15b t h1 h2)),
     expRecLoWitness_sound (vR := z2VR c) (vTab := c.vTab) (hTab := c.hLoTab) (N := 20)
       (fun k h1 h2 => by unfold z2VR; simp only [show k ≠ 0 by omega, show k ≤ 60 by omega, ↓reduceIte, le_rfl])
       hhl0 (fun t h1 h2 => of_decide_eq_true (allRange1_eq_true hG16b t h1 h2)),
     fun k hk => by
       unfold z2VR; simp only [show k ≠ 0 by omega, ↓reduceIte]; split_ifs with hk60
       · have hchk := allRange1_eq_true hG18b k (by omega) hk60
         simp only [show ¬ k < 30 by omega, ↓reduceIte] at hchk
         calc _ = ((c.vTab.getD k 0 * k * k : ℕ) : ℝ) / ONE_D * Real.sqrt k := by push_cast; ring
           _ ≤ _ := le_trans (dyMulCe_sound (Real.sqrt_nonneg _) le_rfl (sqrt_le_sqTab60_succ (by omega) hk60))
               (div_le_div_of_nonneg_right (by exact_mod_cast (of_decide_eq_true hchk).2.1) hO.le)
       · have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
         rw [div_mul_cancel₀ _ (mul_pos (pow_pos hk0 2) (Real.sqrt_pos.2 hk0)).ne']⟩

private lemma z2_prep_sumA {c : Z2Cert} {x : ℝ} (ep : Z2ExpPrep c x)
    (haHi_ok : sumUpTo (fun k => c.vTab.getD k 0) 60 + dyDivCe (2 * dyMulCe c.mt z2Isq60) (3 * 60) ≤ c.aHi)
    (M : ℕ) : ∑ k ∈ Icc 1 M, z2VR c k ≤ (c.aHi : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  have hsub : ∑ k ∈ Icc 1 M, z2VR c k ≤ ∑ k ∈ Icc 1 60, z2VR c k + ∑ k ∈ Icc 61 M, z2VR c k :=
    le_trans (sum_le_sum_of_subset_of_nonneg (fun k hk => by simp only [mem_Icc, mem_union] at hk ⊢; omega)
      fun k hk _ => ep.hv_nn k (by simp only [mem_Icc, mem_union] at hk; omega))
      (le_of_eq (sum_union (Finset.disjoint_left.2 fun k h1 h2 => by rw [mem_Icc] at h1 h2; omega)))
  have h1 : ∑ k ∈ Icc 1 60, z2VR c k = (sumUpTo (fun k => c.vTab.getD k 0) 60 : ℝ) / ONE_D := by
    rw [sumUpTo_eq, Nat.cast_sum, sum_div]
    exact sum_congr rfl fun k hk => ep.hv_def_le k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2
  have hmul : ((c.mt : ℝ) / ONE_D) * (Real.sqrt 60)⁻¹ ≤ (dyMulCe c.mt z2Isq60 : ℝ) / ONE_D :=
    dyMulCe_sound (inv_nonneg.2 (Real.sqrt_nonneg _)) le_rfl z2_isq60_sound
  have h2 : ∑ k ∈ Icc 61 M, z2VR c k ≤ (dyDivCe (2 * dyMulCe c.mt z2Isq60) (3 * 60) : ℝ) / ONE_D := by
    calc ∑ k ∈ Icc 61 M, z2VR c k
        = ((c.mt : ℝ) / ONE_D) * ∑ k ∈ Icc 61 M, ((k : ℝ) ^ 2 * Real.sqrt k)⁻¹ := by
            rw [mul_sum]; exact sum_congr rfl fun k hk => by
              rw [ep.hv_def_gt k (mem_Icc.1 hk).1, div_eq_mul_inv]
      _ ≤ ((c.mt : ℝ) / ONE_D) * ((2 / 3 : ℝ) / (60 * Real.sqrt 60)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_mul_sqrt_tail_le (N := 60) (by omega))
            (div_nonneg (Nat.cast_nonneg _) hO.le)
      _ = (2 * (((c.mt : ℝ) / ONE_D) * (Real.sqrt 60)⁻¹)) / (180 : ℝ) := by rw [inv_eq_one_div]; ring
      _ ≤ (2 * ((dyMulCe c.mt z2Isq60 : ℝ) / ONE_D)) / (180 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) (by norm_num)
      _ = ((2 * dyMulCe c.mt z2Isq60 : ℕ) : ℝ) / ((3 * 60 : ℕ) : ℝ) / ONE_D := by
          rw [Nat.cast_mul, Nat.cast_ofNat, show ((3 * 60 : ℕ) : ℝ) = 180 by norm_num]; ring
      _ ≤ _ := dyDivCe_div_oneD (b := 3 * 60) (by omega)
  refine le_trans hsub (le_trans (add_le_add (le_of_eq h1) h2) ?_)
  rw [← add_div, ← Nat.cast_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast haHi_ok) hO.le

private lemma z2_prep_ch_ind {c : Z2Cert} {x : ℝ} (ep : Z2ExpPrep c x)
    (hexpA : Real.exp ((c.aHi : ℝ) / (ONE_D : ℝ)) ≤ (c.expAHi : ℝ) / (ONE_D : ℝ))
    (hsumA : ∀ M, ∑ k ∈ Icc 1 M, z2VR c k ≤ (c.aHi : ℝ) / (ONE_D : ℝ))
    (hG18b : allRange1 (fun k => if k < 30 then true else
      decide (dyMulCe (c.jnTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.mtJ ∧
              dyMulCe (c.vTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.mt ∧
              dyMulCe (c.hHiTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.ch)) 60 = true)
    (kvsN kvRN hsN : ℕ)
    (hkvs : ∑ k ∈ Icc (1 : ℕ) 20, (k : ℝ) * z2VR c k ≤ (kvsN : ℝ) / (ONE_D : ℝ))
    (hkvR : ∀ M : ℕ, ∑ k ∈ Icc (21 : ℕ) M, (k : ℝ) * z2VR c k ≤ (kvRN : ℝ) / (ONE_D : ℝ))
    (hsm_lo : (hsN : ℝ) / (ONE_D : ℝ) ≤ ∑ t ∈ Icc 1 20, expRec (z2VR c) t)
    (hhrem_eq : z2Hrem c = c.expAHi - ONE_D - hsN)
    (heps_lt : dyDivCe (dyMulCe z2R25_61 kvsN + dyMulCe z2Sq32Hi kvRN) 61 < ONE_D)
    (hhs_le_exp : ONE_D + hsN ≤ c.expAHi)
    (hcind_ok : dyDivCe (dyMulCe c.mt (ONE_D + dyMulCe z2R15_61 hsN + dyMulCe z2Sq8Hi (z2Hrem c)) * ONE_D)
      (ONE_D - dyDivCe (dyMulCe z2R25_61 kvsN + dyMulCe z2Sq32Hi kvRN) 61) ≤ c.ch) :
    ∀ s : ℕ, 30 ≤ s → expRec (z2VR c) s * ((s : ℝ) ^ 2 * Real.sqrt s) ≤ (c.ch : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  set epsN := dyDivCe (dyMulCe z2R25_61 kvsN + dyMulCe z2Sq32Hi kvRN) 61
  refine rigorous_ch_bound (n_ex := 60) (k1 := 20) (mt := (c.mt : ℝ) / ONE_D)
    (A := (c.aHi : ℝ) / ONE_D) (expA := (c.expAHi : ℝ) / ONE_D)
    (kvs := (kvsN : ℝ) / ONE_D) (kv_rest := (kvRN : ℝ) / ONE_D) (hs_sm_lo := (hsN : ℝ) / ONE_D)
    (r25 := (z2R25_61 : ℝ) / ONE_D) (r15 := (z2R15_61 : ℝ) / ONE_D)
    (sq32 := (z2Sq32Hi : ℝ) / ONE_D) (sq8 := (z2Sq8Hi : ℝ) / ONE_D)
    (eps := (epsN : ℝ) / ONE_D) (C_h := (c.ch : ℝ) / ONE_D)
    (by omega) (by omega) (by omega) ep.hv_nn
    (div_nonneg (Nat.cast_nonneg _) hO.le) (div_nonneg (Nat.cast_nonneg _) hO.le)
    (div_nonneg (Nat.cast_nonneg _) hO.le)
    ep.hmt_bd hsumA hexpA hkvs hkvR hsm_lo
    (by simpa only [show ((60 + 1 : ℕ) : ℝ) = 61 by norm_num,
          show ((60 + 1 - 20 : ℕ) : ℝ) = 41 by norm_num] using z2_r25_61_sound)
    (by simpa only [show ((60 + 1 : ℕ) : ℝ) = 61 by norm_num,
          show ((60 + 1 - 20 : ℕ) : ℝ) = 41 by norm_num] using z2_r15_61_sound)
    z2_sq32_sound z2_sq8_sound
    (div_le_div_of_nonneg_right (by unfold z2R15_61 z2Sq8Hi; norm_num) hO.le)
    (by
      rw [show ((60 + 1 : ℕ) : ℝ) = 61 by norm_num]
      have hm1 : ((z2R25_61 : ℝ) / ONE_D) * ((kvsN : ℝ) / ONE_D) ≤ (dyMulCe z2R25_61 kvsN : ℝ) / ONE_D :=
        dyMulCe_sound (div_nonneg (Nat.cast_nonneg _) hO.le) le_rfl le_rfl
      have hm2 : ((z2Sq32Hi : ℝ) / ONE_D) * ((kvRN : ℝ) / ONE_D) ≤ (dyMulCe z2Sq32Hi kvRN : ℝ) / ONE_D :=
        dyMulCe_sound (div_nonneg (Nat.cast_nonneg _) hO.le) le_rfl le_rfl
      calc (((z2R25_61 : ℝ) / ONE_D) * ((kvsN : ℝ) / ONE_D) +
              ((z2Sq32Hi : ℝ) / ONE_D) * ((kvRN : ℝ) / ONE_D)) / 61
          ≤ (((dyMulCe z2R25_61 kvsN + dyMulCe z2Sq32Hi kvRN : ℕ) : ℝ) / ((61 : ℕ) : ℝ)) / ONE_D := by
            rw [Nat.cast_add, Nat.cast_ofNat, div_right_comm]
            exact div_le_div_of_nonneg_right (by rw [add_div]; exact add_le_add hm1 hm2) (by norm_num : (0 : ℝ) ≤ 61)
        _ ≤ _ := dyDivCe_div_oneD (b := 61) (by omega))
    (by
      have h1m : (0 : ℝ) < ((ONE_D - epsN : ℕ) : ℝ) := by exact_mod_cast (show 0 < ONE_D - epsN by omega)
      have hhr : (z2Hrem c : ℝ) / ONE_D = (c.expAHi : ℝ) / ONE_D - 1 - (hsN : ℝ) / ONE_D := by
        rw [hhrem_eq, Nat.cast_sub (by omega), Nat.cast_sub (by omega), sub_div, sub_div, div_self hO.ne']
      rw [show 1 + ((z2Sq8Hi : ℝ) / ONE_D) * ((c.expAHi : ℝ) / ONE_D - 1) -
            ((z2Sq8Hi : ℝ) / ONE_D - (z2R15_61 : ℝ) / ONE_D) * ((hsN : ℝ) / ONE_D) =
          1 + ((z2R15_61 : ℝ) / ONE_D) * ((hsN : ℝ) / ONE_D) + ((z2Sq8Hi : ℝ) / ONE_D) * ((z2Hrem c : ℝ) / ONE_D) by
            rw [hhr]; ring,
          show 1 - (epsN : ℝ) / ONE_D = ((ONE_D - epsN : ℕ) : ℝ) / ONE_D by
            rw [Nat.cast_sub heps_lt.le, sub_div, div_self hO.ne'],
          ← div_le_iff₀ (div_pos h1m hO)]
      have hnum : ((c.mt : ℝ) / ONE_D) * (1 + ((z2R15_61 : ℝ) / ONE_D) * ((hsN : ℝ) / ONE_D) +
            ((z2Sq8Hi : ℝ) / ONE_D) * ((z2Hrem c : ℝ) / ONE_D)) ≤
          (dyMulCe c.mt (ONE_D + dyMulCe z2R15_61 hsN + dyMulCe z2Sq8Hi (z2Hrem c)) : ℝ) / ONE_D :=
        dyMulCe_sound (by positivity) le_rfl (by
          rw [Nat.cast_add, Nat.cast_add, add_div, add_div, div_self hO.ne']
          exact add_le_add (add_le_add le_rfl (dyMulCe_sound (div_nonneg (Nat.cast_nonneg _) hO.le) le_rfl le_rfl))
            (dyMulCe_sound (div_nonneg (Nat.cast_nonneg _) hO.le) le_rfl le_rfl))
      calc _ ≤ ((dyMulCe c.mt (ONE_D + dyMulCe z2R15_61 hsN + dyMulCe z2Sq8Hi (z2Hrem c)) * ONE_D : ℕ) : ℝ) /
              ((ONE_D - epsN : ℕ) : ℝ) / ONE_D := by
            have hdv := div_le_div_of_nonneg_right hnum (div_pos h1m hO).le
            rw [Nat.cast_mul]; convert hdv using 1; field_simp [hO.ne', h1m.ne']
        _ ≤ _ := le_trans (dyDivCe_div_oneD (by omega)) (div_le_div_of_nonneg_right (by exact_mod_cast hcind_ok) hO.le))
    (fun s hs30 hs60 => by
      have hchk := allRange1_eq_true hG18b s (by omega) hs60
      simp only [show ¬ s < 30 by omega, ↓reduceIte] at hchk
      calc _ ≤ ((c.hHiTab.getD s 0 * s * s : ℕ) : ℝ) / ONE_D * Real.sqrt s := by
            push_cast; rw [show (c.hHiTab.getD s 0 : ℝ) * s * s / ONE_D * Real.sqrt s =
              ((c.hHiTab.getD s 0 : ℝ) / ONE_D) * ((s : ℝ) ^ 2 * Real.sqrt s) by ring]
            exact mul_le_mul_of_nonneg_right (ep.hh_hi s hs60) (by positivity)
        _ ≤ _ := le_trans (dyMulCe_sound (Real.sqrt_nonneg _) le_rfl (sqrt_le_sqTab60_succ (by omega) hs60))
            (div_le_div_of_nonneg_right (by exact_mod_cast (of_decide_eq_true hchk).2.2) hO.le))

private lemma z2_prep_ch {c : Z2Cert} {x : ℝ} (ep : Z2ExpPrep c x)
    (hexpA : Real.exp ((c.aHi : ℝ) / (ONE_D : ℝ)) ≤ (c.expAHi : ℝ) / (ONE_D : ℝ))
    (hG18b : allRange1 (fun k => if k < 30 then true else
      decide (dyMulCe (c.jnTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.mtJ ∧
              dyMulCe (c.vTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.mt ∧
              dyMulCe (c.hHiTab.getD k 0 * k * k) (sqTab60.getD k 0 + 1) ≤ c.ch)) 60 = true)
    (hG19 :
      let kvs := sumUpTo (fun k => k * c.vTab.getD k 0) 20
      let kvRest := sumUpTo (fun k => if 21 ≤ k then k * c.vTab.getD k 0 else 0) 60 + 2 * dyMulCe c.mt z2Isq60
      let eps := dyDivCe (dyMulCe z2R25_61 kvs + dyMulCe z2Sq32Hi kvRest) 61
      let hsSmLo := sumUpTo (fun t => c.hLoTab.getD t 0) 20
      let cindNum := dyMulCe c.mt (ONE_D + dyMulCe z2R15_61 hsSmLo + dyMulCe z2Sq8Hi (z2Hrem c))
      sumUpTo (fun k => c.vTab.getD k 0) 60 + dyDivCe (2 * dyMulCe c.mt z2Isq60) (3 * 60) ≤ c.aHi ∧
      eps < ONE_D ∧ ONE_D + hsSmLo ≤ c.expAHi ∧ dyDivCe (cindNum * ONE_D) (ONE_D - eps) ≤ c.ch) :
    (∀ M : ℕ, ∑ t ∈ Icc (21 : ℕ) M, expRec (z2VR c) t ≤ (z2Hrem c : ℝ) / (ONE_D : ℝ)) ∧
    (∀ s : ℕ, 30 ≤ s → expRec (z2VR c) s * ((s : ℝ) ^ 2 * Real.sqrt s) ≤ (c.ch : ℝ) / (ONE_D : ℝ)) := by
  have hO := one_d_pos
  rcases hG19 with ⟨haHi_ok, heps_lt, hhs_le_exp, hcind_ok⟩
  have hsumA : ∀ M, ∑ k ∈ Icc 1 M, z2VR c k ≤ (c.aHi : ℝ) / ONE_D := z2_prep_sumA ep haHi_ok
  have hsm_lo : (sumUpTo (fun t => c.hLoTab.getD t 0) 20 : ℝ) / ONE_D ≤ ∑ t ∈ Icc 1 20, expRec (z2VR c) t := by
    rw [sumUpTo_eq, Nat.cast_sum, sum_div]; exact sum_le_sum fun t ht => ep.hh_lo t (mem_Icc.1 ht).2
  constructor
  · intro M
    have htot_e := le_trans (expRec_sum_le_exp ep.hv_nn (div_nonneg (Nat.cast_nonneg _) hO.le) hsumA (max M 20)) hexpA
    have hsp : range (max M 20 + 1) = insert 0 (Icc 1 20 ∪ Icc 21 (max M 20)) := by
      ext t; simp only [mem_range, mem_insert, mem_union, mem_Icc]; omega
    rw [hsp, sum_insert (by simp), expRec_zero,
        sum_union (Finset.disjoint_left.2 fun t h1 h2 => by rw [mem_Icc] at h1 h2; omega)] at htot_e
    have hsub : ∑ t ∈ Icc 21 M, expRec (z2VR c) t ≤ ∑ t ∈ Icc 21 (max M 20), expRec (z2VR c) t :=
      sum_le_sum_of_subset_of_nonneg (fun t ht => by rw [mem_Icc] at ht ⊢; omega) fun t _ _ => expRec_nonneg ep.hv_nn t
    unfold z2Hrem
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), sub_div, sub_div, div_self hO.ne']
    linarith only [htot_e, hsub, hsm_lo]
  · refine z2_prep_ch_ind ep hexpA hsumA hG18b
      (sumUpTo (fun k => k * c.vTab.getD k 0) 20)
      (sumUpTo (fun k => if 21 ≤ k then k * c.vTab.getD k 0 else 0) 60 + 2 * dyMulCe c.mt z2Isq60)
      (sumUpTo (fun t => c.hLoTab.getD t 0) 20)
      (sum_Icc1_le_sumUpTo_div fun k h1 h2 => by
        rw [ep.hv_def_le k h1 (by omega), Nat.cast_mul, mul_div_assoc])
      (fun M => by
        have hsp : ∑ k ∈ Icc (21 : ℕ) M, (k : ℝ) * z2VR c k ≤
            ∑ k ∈ Icc (21 : ℕ) 60, (k : ℝ) * z2VR c k + ∑ k ∈ Icc (61 : ℕ) M, (k : ℝ) * z2VR c k :=
          le_trans (sum_le_sum_of_subset_of_nonneg (fun k hk => by simp only [mem_Icc, mem_union] at hk ⊢; omega)
            fun k hk _ => mul_nonneg (Nat.cast_nonneg _) (ep.hv_nn k (by simp only [mem_Icc, mem_union] at hk; omega)))
            (le_of_eq (sum_union (Finset.disjoint_left.2 fun k h1 h2 => by rw [mem_Icc] at h1 h2; omega)))
        have h1 := sum_Icc_le_sumUpTo_div (a := 21) (b := 60) (f := fun k => (k : ℝ) * z2VR c k)
          (g := fun k => k * c.vTab.getD k 0) (by omega) fun k _ h2 => by
            rw [ep.hv_def_le k (by omega) h2, Nat.cast_mul, mul_div_assoc]
        have hmul : ((c.mt : ℝ) / ONE_D) * (Real.sqrt 60)⁻¹ ≤ (dyMulCe c.mt z2Isq60 : ℝ) / ONE_D :=
          dyMulCe_sound (inv_nonneg.2 (Real.sqrt_nonneg _)) le_rfl z2_isq60_sound
        have h2 : ∑ k ∈ Icc 61 M, (k : ℝ) * z2VR c k ≤ ((2 * dyMulCe c.mt z2Isq60 : ℕ) : ℝ) / ONE_D := by
          calc ∑ k ∈ Icc 61 M, (k : ℝ) * z2VR c k
              = ((c.mt : ℝ) / ONE_D) * ∑ k ∈ Icc 61 M, ((k : ℝ) * Real.sqrt k)⁻¹ := by
                  rw [mul_sum]; refine sum_congr rfl fun k hk => ?_; rw [mem_Icc] at hk
                  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
                  rw [ep.hv_def_gt k hk.1]; field_simp [hk0.ne', (Real.sqrt_pos.2 hk0).ne']
            _ ≤ ((c.mt : ℝ) / ONE_D) * (2 / Real.sqrt 60) :=
                mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_tail_le (N := 60) (by omega))
                  (div_nonneg (Nat.cast_nonneg _) hO.le)
            _ = 2 * (((c.mt : ℝ) / ONE_D) * (Real.sqrt 60)⁻¹) := by rw [div_eq_mul_inv]; ring
            _ ≤ _ := by
                rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
                exact mul_le_mul_of_nonneg_left hmul (by norm_num)
        rw [Nat.cast_add, add_div]; exact le_trans hsp (add_le_add h1 h2))
      hsm_lo rfl heps_lt hhs_le_exp hcind_ok

private lemma z2_prep_ch_kb {c : Z2Cert} {x : ℝ} (bp : Z2BasePrep c x) (ep : Z2ExpPrep c x)
    (hh_rem : ∀ M : ℕ, ∑ t ∈ Icc (21 : ℕ) M, expRec (z2VR c) t ≤ (z2Hrem c : ℝ) / (ONE_D : ℝ))
    (hch_bd : ∀ s : ℕ, 30 ≤ s → expRec (z2VR c) s * ((s : ℝ) ^ 2 * Real.sqrt s) ≤ (c.ch : ℝ) / (ONE_D : ℝ))
    (hcup58 : ∀ n, 58 ≤ n → ∀ k, ((PKernel n).coeff k : ℝ) * x ^ k ≤
      (((c.cup58 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hcup86 : ∀ n, 86 ≤ n → ∀ k, ((PKernel n).coeff k : ℝ) * x ^ k ≤
      (((c.cup86 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hcup105 : ∀ n, 105 ≤ n → ∀ k, ((PKernel n).coeff k : ℝ) * x ^ k ≤
      (((c.cup105 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hmtJ_t : c.cPhi + dyMulCe (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 61 8 z2Log64Hi) z2Isq61 ≤ c.mtJ)
    (hG20 :
      let kjs := sumUpTo (fun k => k * c.jnTab.getD k 0) 20
      let kjRest := sumUpTo (fun k => if 21 ≤ k then k * c.jnTab.getD k 0 else 0) 60 + 2 * dyMulCe c.mtJ z2Isq60
      let jm61 := jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 61 8 z2Log64Hi
      let jm58 := max (max (58 ^ 3 * c.jeTab.getD 58 0) (59 ^ 3 * c.jeTab.getD 59 0))
                      (max (60 ^ 3 * c.jeTab.getD 60 0) jm61)
      mkKbNat c (z2Hrem c) kjs kjRest 115 z2R25_115 z2Isq115 c.cup58
        (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 95 10 z2Log256Hi) jm58 ≤ c.kbH ∧
      mkKbNat c (z2Hrem c) kjs kjRest 172 z2R25_172 z2Isq172 c.cup86
        (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 152 13 z2Log256Hi)
        (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 86 10 z2Log256Hi) ≤ c.kb3 ∧
      mkKbNat c (z2Hrem c) kjs kjRest 210 z2R25_210 z2Isq210 c.cup105
        (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 190 14 z2Log256Hi)
        (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 105 11 z2Log256Hi) ≤ c.kbT ∧
      64 * c.kb3 ≤ 27 * 8 * c.kbH)
    (htot_lt :
      (z2NumR123 c + z2NumRbd c + z2NumRet c + z2NumRa1 c + z2NumRmid c + z2NumShi c +
        jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 230 16 z2Log256Hi) * ONE_D < c.cLo * c.cPlo) :
    Z2Prepared c x := by
  have hO := one_d_pos; have hlam := lamInf_pos x; have hx0 : 0 ≤ x := by linarith only [bp.hx_gt1]
  rcases hG20 with ⟨hkbH_ok, hkb3_ok, hkbT_ok, _⟩
  have hkjs_bd : ∑ n ∈ Icc (1 : ℕ) 20, (n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n) ≤
      (sumUpTo (fun k => k * c.jnTab.getD k 0) 20 : ℝ) / ONE_D :=
    sum_Icc1_le_sumUpTo_div fun k h1 h2 => by
      rw [Nat.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (ep.hjnTab k h1 (by omega)) (Nat.cast_nonneg _)
  have hkjRest_bd : ∀ M : ℕ, ∑ n ∈ Icc (21 : ℕ) M, (n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n) ≤
      ((sumUpTo (fun k => if 21 ≤ k then k * c.jnTab.getD k 0 else 0) 60 + 2 * dyMulCe c.mtJ z2Isq60 : ℕ) : ℝ) / ONE_D := fun M => by
    have hsp : ∑ n ∈ Icc (21 : ℕ) M, (n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n) ≤
        ∑ n ∈ Icc (21 : ℕ) 60, (n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n) +
        ∑ n ∈ Icc (61 : ℕ) M, (n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n) :=
      le_trans (sum_le_sum_of_subset_of_nonneg (fun k hk => by simp only [mem_Icc, mem_union] at hk ⊢; omega)
        fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (polyNorm_nonneg _ hx0) (by positivity)))
        (le_of_eq (sum_union (Finset.disjoint_left.2 fun k h1 h2 => by rw [mem_Icc] at h1 h2; omega)))
    have h1 := sum_Icc_le_sumUpTo_div (a := 21) (b := 60)
      (f := fun k => (k : ℝ) * (polyNorm (JPoly k) x / lamInf x ^ k))
      (g := fun k => k * c.jnTab.getD k 0) (by omega) fun k _ h2 => by
        rw [Nat.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (ep.hjnTab k (by omega) h2) (Nat.cast_nonneg _)
    have h2 : ∑ n ∈ Icc (61 : ℕ) M, (n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n) ≤ ((2 * dyMulCe c.mtJ z2Isq60 : ℕ) : ℝ) / ONE_D := by
      calc ∑ n ∈ Icc (61 : ℕ) M, (n : ℝ) * (polyNorm (JPoly n) x / lamInf x ^ n)
          ≤ ((c.mtJ : ℝ) / ONE_D) * ∑ n ∈ Icc (61 : ℕ) M, ((n : ℝ) * Real.sqrt n)⁻¹ := by
              rw [mul_sum]; refine sum_le_sum fun n hn => ?_; rw [mem_Icc] at hn
              have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
              have ht : polyNorm (JPoly n) x / lamInf x ^ n * ((n : ℝ) ^ 2 * Real.sqrt n) ≤ (c.mtJ : ℝ) / ONE_D :=
                le_trans (ep.hjn_tail_raw n hn.1) (div_le_div_of_nonneg_right (Nat.cast_le.2 hmtJ_t) hO.le)
              calc _ ≤ (n : ℝ) * (((c.mtJ : ℝ) / ONE_D) / ((n : ℝ) ^ 2 * Real.sqrt n)) :=
                    mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).2 ht) (Nat.cast_nonneg _)
                _ = _ := by field_simp [hn0.ne', (Real.sqrt_pos.2 hn0).ne']
        _ ≤ ((c.mtJ : ℝ) / ONE_D) * (2 / Real.sqrt 60) :=
            mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_tail_le (N := 60) (by omega)) (by positivity)
        _ = 2 * (((c.mtJ : ℝ) / ONE_D) * (Real.sqrt 60)⁻¹) := by rw [div_eq_mul_inv]; ring
        _ ≤ _ := by
            rw [Nat.cast_mul, mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (dyMulCe_sound (by positivity) le_rfl z2_isq60_sound) (by norm_num)
    rw [Nat.cast_add, add_div]; exact le_trans hsp (add_le_add h1 h2)
  have hl256 : ∀ k : ℕ, 1 ≤ k → k ≤ 256 → Real.log (k : ℝ) ≤ (z2Log256Hi : ℝ) / ONE_D := fun k h1 h2 =>
    le_trans (Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)) z2_log256_sound
  have hjm61 := bp.hjm_ge 61 8 z2Log64Hi (by omega) (by norm_num)
    (le_trans (Real.log_le_log (by norm_num) (by norm_num)) z2_log64_sound)
  have hjm58 : ∀ n : ℕ, 58 ≤ n → (n : ℝ) ^ 3 * (polyNorm (JErr n) x / lamInf x ^ n) ≤
      ((max (max (58 ^ 3 * c.jeTab.getD 58 0) (59 ^ 3 * c.jeTab.getD 59 0))
           (max (60 ^ 3 * c.jeTab.getD 60 0) (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 61 8 z2Log64Hi)) : ℕ) : ℝ) / ONE_D := fun n hn => by
    by_cases h60 : n ≤ 60
    · have ht := mul_le_mul_of_nonneg_left (bp.hjeTab n (by omega) h60) (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
      rw [show (n : ℝ) ^ 3 * ((c.jeTab.getD n 0 : ℝ) / ONE_D) = ((n ^ 3 * c.jeTab.getD n 0 : ℕ) : ℝ) / ONE_D by push_cast; ring] at ht
      refine le_trans ht (div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hO.le)
      interval_cases n
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
      · exact le_max_of_le_right (le_max_left _ _)
    · exact le_trans (hjm61 n (by omega))
        (div_le_div_of_nonneg_right (Nat.cast_le.2 (le_max_of_le_right (le_max_right _ _))) hO.le)
  exact
    ⟨bp, ep.hv_nn,
     bp.hjm_ge 116 11 z2Log256Hi (by omega) (by norm_num) (hl256 116 (by omega) (by omega)),
     bp.hjm_ge 210 15 z2Log256Hi (by omega) (by norm_num) (hl256 210 (by omega) (by omega)),
     bp.hjm_ge 230 16 z2Log256Hi (by omega) (by norm_num) (hl256 230 (by omega) (by omega)),
     ep.hr_maj, ep.hh_hi, hh_rem, hch_bd,
     kb_bound_generic bp.hx_gt1 (sm := 115) (by omega) ep.hv_nn ep.hr_maj
       (fun t ht => ep.hh_hi t (by omega)) hh_rem hch_bd bp.hpk_lam (fun n hn => hcup58 n (by omega))
       (bp.hjm_ge 95 10 z2Log256Hi (by omega) (by norm_num) (hl256 95 (by omega) (by omega)))
       (fun n hn => hjm58 n (by omega)) hkjs_bd hkjRest_bd
       (by simpa only [Nat.cast_ofNat, show ((115 - 20 : ℕ) : ℝ) = 95 by norm_num] using z2_r25_115_sound)
       z2_isq115_sound hkbH_ok,
     kb_bound_generic bp.hx_gt1 (sm := 172) (by omega) ep.hv_nn ep.hr_maj
       (fun t ht => ep.hh_hi t (by omega)) hh_rem hch_bd bp.hpk_lam (fun n hn => hcup86 n (by omega))
       (bp.hjm_ge 152 13 z2Log256Hi (by omega) (by norm_num) (hl256 152 (by omega) (by omega)))
       (bp.hjm_ge 86 10 z2Log256Hi (by omega) (by norm_num) (hl256 86 (by omega) (by omega)))
       hkjs_bd hkjRest_bd
       (by simpa only [Nat.cast_ofNat, show ((172 - 20 : ℕ) : ℝ) = 152 by norm_num] using z2_r25_172_sound)
       z2_isq172_sound hkb3_ok,
     kb_bound_generic bp.hx_gt1 (sm := 210) (by omega) ep.hv_nn ep.hr_maj
       (fun t ht => ep.hh_hi t (by omega)) hh_rem hch_bd bp.hpk_lam (fun n hn => hcup105 n (by omega))
       (bp.hjm_ge 190 14 z2Log256Hi (by omega) (by norm_num) (hl256 190 (by omega) (by omega)))
       (bp.hjm_ge 105 11 z2Log256Hi (by omega) (by norm_num) (hl256 105 (by omega) (by omega)))
       hkjs_bd hkjRest_bd
       (by simpa only [Nat.cast_ofNat, show ((210 - 20 : ℕ) : ℝ) = 190 by norm_num] using z2_r25_210_sound)
       z2_isq210_sound hkbT_ok,
     htot_lt⟩

private lemma z2_prepare {c : Z2Cert} {x : ℝ} (hcert : checkZ2Cert c = true)
    (hla : (c.laLo : ℝ) / (ONE_D : ℝ) ≤ lamInf ((c.xaP : ℝ) / (c.xaQ : ℝ)))
    (hlb : (c.lbLo : ℝ) / (ONE_D : ℝ) ≤ lamInf ((c.xbP : ℝ) / (c.xbQ : ℝ)))
    (hcPhi : 1 / Real.sqrt (4 * Real.pi * (1 + (c.xaP : ℝ) / (c.xaQ : ℝ))) ≤ (c.cPhi : ℝ) / (ONE_D : ℝ))
    (hqm : ((c.xaP : ℝ) / (c.xaQ : ℝ)) * (2 * Real.exp 1) ^ 4 ≤
      (((c.qm : ℝ) / (ONE_D : ℝ)) * ((c.laLo : ℝ) / (ONE_D : ℝ))) ^ 4)
    (hexpA : Real.exp ((c.aHi : ℝ) / (ONE_D : ℝ)) ≤ (c.expAHi : ℝ) / (ONE_D : ℝ))
    (hcup58 : ∀ n, 58 ≤ n → ∀ k, ((PKernel n).coeff k : ℝ) * x ^ k ≤
      (((c.cup58 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hcup86 : ∀ n, 86 ≤ n → ∀ k, ((PKernel n).coeff k : ℝ) * x ^ k ≤
      (((c.cup86 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hcup105 : ∀ n, 105 ≤ n → ∀ k, ((PKernel n).coeff k : ℝ) * x ^ k ≤
      (((c.cup105 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hxa_le : (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ x) (hle_xb : x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ)) :
    Z2Prepared c x := by
  unfold checkZ2Cert at hcert; dsimp only at hcert
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG21b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG20b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG19b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG18b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG17b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG16b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG15b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG14b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG13b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG12b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG11b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG10b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG9b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG8b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG7b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG6b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG5b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG4b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hcert, hG3b⟩
  rcases Bool.and_eq_true_iff.1 hcert with ⟨hG1b, hG2b⟩
  have ⟨hrp0, hqp0, hq1p0, hhh0, hhl0⟩ := of_decide_eq_true hG8b
  have ⟨hmtJ_t, hmt_t⟩ := of_decide_eq_true hG17b
  have bp := z2_prep_base hla hlb hcPhi hqm hxa_le hle_xb
    (of_decide_eq_true hG1b) (of_decide_eq_true hG2b) (of_decide_eq_true hG3b)
    (of_decide_eq_true hG4b) (of_decide_eq_true hG5b) (of_decide_eq_true hG6b)
    (of_decide_eq_true hG7b) hrp0 hqp0 hq1p0 hG9b hG10b
  have ep := z2_prep_exp bp hle_xb hhh0 hhl0
    (of_decide_eq_true hG11b) hG12b (of_decide_eq_true hG13b) hG14b hG15b hG16b hmt_t hG18b
  obtain ⟨hh_rem, hch_bd⟩ := z2_prep_ch ep hexpA hG18b (of_decide_eq_true hG19b)
  exact z2_prep_ch_kb bp ep hh_rem hch_bd hcup58 hcup86 hcup105 hmtJ_t
    (of_decide_eq_true hG20b) (of_decide_eq_true hG21b)

/-! ### 4. Small Algebraic Helpers & Main Peak Lower Bound -/

private lemma sum_PKernel_le_eval (n K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ r ∈ range K, ((PKernel n).coeff r : ℝ) * x ^ r ≤ (PKernel n).eval₂ (Rat.castHom ℝ) x := by
  have heq : ∑ r ∈ range K, ((PKernel n).coeff r : ℝ) * x ^ r =
      ∑ r ∈ range K, |((PKernel n).coeff r : ℝ)| * x ^ r :=
    sum_congr rfl fun r _ => by
      rw [abs_of_nonneg (show (0 : ℝ) ≤ ((PKernel n).coeff r : ℝ) by exact_mod_cast PKernel_coeff_nonneg n r)]
  rw [heq, ← polyNorm_eq_eval_of_nonneg (PKernel_coeff_nonneg n) x,
      polyNorm_eq_sum_range (N := max ((PKernel n).natDegree + 1) K) (by omega)]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right _ _))
    fun _ _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hx _)

private lemma sum_abs_rev_le_polyNorm (P : Polynomial ℚ) (m K : ℕ) {x : ℝ} (hx : 0 ≤ x) (hK : K ≤ m + 1) :
    ∑ r ∈ range K, |(P.coeff (m - r) : ℝ)| * x ^ (m - r) ≤ polyNorm P x := by
  rw [polyNorm_eq_sum_range (N := max (P.natDegree + 1) (m + 1)) (by omega)]
  have hbij : ∑ r ∈ range K, |(P.coeff (m - r) : ℝ)| * x ^ (m - r) =
      ∑ k ∈ (range K).image (fun r => m - r), |(P.coeff k : ℝ)| * x ^ k :=
    (sum_image (f := fun k => |(P.coeff k : ℝ)| * x ^ k)
      fun a ha b hb hab => by simp only [mem_coe, mem_range] at ha hb; omega).symm
  rw [hbij]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hx _)
  rcases mem_image.1 hk with ⟨r, hr, rfl⟩; rw [mem_range] at hr ⊢; omega

private lemma sum_geom_isq_le {r : ℝ} {N M : ℕ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hN : 1 ≤ N) :
    ∑ n ∈ Icc N M, r ^ n / ((n : ℝ) * Real.sqrt n) ≤
      (r ^ N / ((N : ℝ) * Real.sqrt N)) / (1 - r) :=
  sum_le_of_ratio hr0 hr1 (fun _ _ => by positivity) fun k hk => by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [pow_succ', mul_div_assoc]
    refine mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg hr0 k) (mul_pos hk0 (Real.sqrt_pos.2 hk0)) ?_) hr0
    exact mul_le_mul (by exact_mod_cast Nat.le_succ k) (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k))
      (Real.sqrt_nonneg _) (by positivity)

private lemma sum_lin_geom_le {r q : ℝ} {N M : ℕ} (hr0 : 0 ≤ r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hN : 2 ≤ N) (hstep : (N : ℝ) / ((N - 1 : ℕ) : ℝ) * r ≤ q) :
    ∑ s ∈ Icc N M, ((s - 1 : ℕ) : ℝ) * r ^ s ≤ (((N - 1 : ℕ) : ℝ) * r ^ N) / (1 - q) :=
  sum_le_of_ratio hq0 hq1 (fun _ _ => by positivity) fun k hk => by
    have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
    have hrat : (k : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ (N : ℝ) / ((N - 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hk1 hN1]
      have hnat : k * (N - 1) ≤ N * (k - 1) := by zify [show 1 ≤ k by omega, show 1 ≤ N by omega]; nlinarith
      exact_mod_cast hnat
    have heq : (((k + 1 - 1 : ℕ) : ℝ) * r ^ (k + 1)) =
        ((k : ℝ) / ((k - 1 : ℕ) : ℝ) * r) * (((k - 1 : ℕ) : ℝ) * r ^ k) := by
      rw [Nat.add_sub_cancel, pow_succ]; field_simp [hk1.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right hrat hr0) hstep) (by positivity)

private lemma rpoly_nonneg_of_ih {d s k : ℕ} (hs : 227 ≤ s) (hsd : s < d) (hks : k ≤ s - 2 - s / 4)
    (hIH : ∀ t, 230 ≤ t → t < d → ∀ j, 1 ≤ j → j ≤ t - 2 - t / 4 → (0 : ℚ) < (RPoly t).coeff j) :
    (0 : ℝ) ≤ ((RPoly s).coeff k : ℝ) := by
  suffices h : (0 : ℚ) ≤ (RPoly s).coeff k by exact_mod_cast h
  rw [RPoly_coeff]; simp only [show k < s by omega, ↓reduceIte]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [Nat.sub_zero]; exact (a_coeff_top_pos s (by omega)).le
  · by_cases hs230 : 230 ≤ s
    · have h := hIH s hs230 hsd k hk1 hks
      rw [RPoly_coeff] at h; simp only [show k < s by omega, ↓reduceIte] at h; exact h.le
    · exact ((finite_cert_d4_to_229 s (by omega) (by omega)).1 (s - 1 - k) (by omega) (by omega)).le

private lemma z2_main_lower {c : Z2Cert} {viHi d m : ℕ}
    (hd : 230 ≤ d) (hm1 : 1 ≤ m) (hmd : m ≤ d - 2 - d / 4)
    (hx_gt1 : 1 < ((PKernel d).coeff (m - 1) : ℝ) / ((PKernel d).coeff m : ℝ))
    (hle_xb : ((PKernel d).coeff (m - 1) : ℝ) / ((PKernel d).coeff m : ℝ) ≤ (c.xbP : ℝ) / (c.xbQ : ℝ))
    (hcPlo : (c.cPlo : ℝ) / (ONE_D : ℝ) ≤
      (1 - (1 + ((c.xbP : ℝ) / (c.xbQ : ℝ) - 1) ^ 2 / (2 * ((c.xbP : ℝ) / (c.xbQ : ℝ) + 1)) +
        ((c.xbP : ℝ) / (c.xbQ : ℝ) - 1) ^ 2 / (4 * 230)) / (12 * 230)) /
        Real.sqrt (4 * Real.pi * (1 + (c.xbP : ℝ) / (c.xbQ : ℝ))))
    (hviHi_x : varInf (((PKernel d).coeff (m - 1) : ℝ) / ((PKernel d).coeff m : ℝ)) ≤ (viHi : ℝ) / (ONE_D : ℝ))
    (hcLo : 12 * c.cLo ^ 2 * (12 * 230 * viHi + 7 * ONE_D) ≤ 12 * 230 * ONE_D ^ 3) :
    let x : ℝ := ((PKernel d).coeff (m - 1) : ℝ) / ((PKernel d).coeff m : ℝ)
    ((c.cLo : ℝ) / (ONE_D : ℝ)) * ((c.cPlo : ℝ) / (ONE_D : ℝ)) ≤
      (d : ℝ) ^ 3 * (((PKernel d).coeff m : ℝ) * x ^ m / lamInf x ^ d) := by
  intro x
  have hO := one_d_pos; have hlam := lamInf_pos x
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd230 : (230 : ℝ) ≤ d := by exact_mod_cast hd
  set xb : ℝ := (c.xbP : ℝ) / (c.xbQ : ℝ)
  have hxb_gt1 : 1 < xb := lt_of_lt_of_le hx_gt1 hle_xb
  have hpk_lo := pk_peak_lower_of_vmax (d := d) (m := m) (by omega) hm1 (by omega)
    (vmax := (viHi : ℝ) / ONE_D + 1 / (2 * (d : ℝ))) (cLo := (c.cLo : ℝ) / ONE_D)
    (by
      have hs := (var_pkProb_sandwich (by omega : 1 ≤ d) hx_gt1).2
      have hmul : (d : ℝ) * ((viHi : ℝ) / ONE_D + 1 / (2 * (d : ℝ))) = (d : ℝ) * ((viHi : ℝ) / ONE_D) + 1 / 2 := by
        field_simp [hd0.ne']
      linarith [mul_le_mul_of_nonneg_left hviHi_x hd0.le])
    (by
      have hsub : (viHi : ℝ) / ONE_D + 1 / (2 * (d : ℝ)) + 1 / (12 * (d : ℝ)) ≤
          (viHi : ℝ) / ONE_D + 7 / (12 * 230) := by
        have h1 : 1 / (2 * (d : ℝ)) + 1 / (12 * (d : ℝ)) = 7 / (12 * (d : ℝ)) := by field_simp [hd0.ne']; ring
        rw [add_assoc, h1]; gcongr
      have hnum : 12 * ((c.cLo : ℝ) / ONE_D) ^ 2 * ((viHi : ℝ) / ONE_D + 7 / (12 * 230)) ≤ 1 := by
        have hcr : (12 * (c.cLo : ℝ) ^ 2 * (12 * 230 * (viHi : ℝ) + 7 * (ONE_D : ℝ))) ≤
            12 * 230 * (ONE_D : ℝ) ^ 3 := by exact_mod_cast hcLo
        rw [div_pow, show (viHi : ℝ) / ONE_D + 7 / (12 * 230) =
              (12 * 230 * (viHi : ℝ) + 7 * ONE_D) / (12 * 230 * ONE_D) by field_simp [hO.ne']]
        rw [show 12 * ((c.cLo : ℝ) ^ 2 / (ONE_D : ℝ) ^ 2) *
              ((12 * 230 * (viHi : ℝ) + 7 * ONE_D) / (12 * 230 * ONE_D)) =
              (12 * (c.cLo : ℝ) ^ 2 * (12 * 230 * (viHi : ℝ) + 7 * ONE_D)) / (12 * 230 * (ONE_D : ℝ) ^ 3) by
              field_simp [hO.ne']]
        exact (div_le_one (by positivity)).2 hcr
      exact le_trans (mul_le_mul_of_nonneg_left hsub (by positivity)) hnum)
  dsimp only at hpk_lo
  set cemX : ℝ := (1 + (x - 1) ^ 2 / (2 * (x + 1)) + (x - 1) ^ 2 / (4 * (d : ℝ))) / (12 * (d : ℝ))
  set cemB : ℝ := (1 + (xb - 1) ^ 2 / (2 * (xb + 1)) + (xb - 1) ^ 2 / (4 * 230)) / (12 * 230)
  have hcem_le : cemX ≤ cemB := by
    refine div_le_div₀ (by positivity) ?_ (by norm_num) (by linarith)
    have ht1 : (x - 1) ^ 2 / (2 * (x + 1)) ≤ (xb - 1) ^ 2 / (2 * (xb + 1)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hfac : (xb - 1) ^ 2 * (2 * (x + 1)) - (x - 1) ^ 2 * (2 * (xb + 1)) =
          2 * (xb - x) * (x * xb + x + xb - 3) := by ring
      have hpos_f : 0 < x * xb + x + xb - 3 := by nlinarith only [hx_gt1, hle_xb]
      nlinarith only [hfac, hle_xb, hpos_f]
    have ht2 : (x - 1) ^ 2 / (4 * (d : ℝ)) ≤ (xb - 1) ^ 2 / (4 * 230) :=
      div_le_div₀ (by positivity) (by nlinarith only [hx_gt1, hle_xb]) (by norm_num) (by linarith)
    linarith
  have h1m_nn : 0 ≤ 1 - cemB := by
    have hs : 0 < Real.sqrt (4 * Real.pi * (1 + xb)) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
    have h0 : 0 ≤ (1 - cemB) / Real.sqrt (4 * Real.pi * (1 + xb)) := le_trans (by positivity) hcPlo
    exact (div_nonneg_iff.1 h0).elim (fun h => h.1) (fun h => absurd hs (not_lt.2 h.2))
  have hexp_ge : 1 - cemB ≤ Real.exp (-cemX) :=
    le_trans (by linarith [Real.add_one_le_exp (-cemB)]) (Real.exp_le_exp.2 (by linarith))
  have heval_lo : ((c.cPlo : ℝ) / ONE_D) * (lamInf x ^ d / ((d : ℝ) ^ 2 * Real.sqrt d)) ≤
      (PKernel d).eval₂ (Rat.castHom ℝ) x := by
    have hge := PKernel_eval_ge_lam (n := d) (by omega) hx_gt1
    rw [Real.sqrt_mul (by have := Real.pi_pos; positivity : 0 ≤ 4 * Real.pi * (1 + x))] at hge
    have hsq_le : Real.sqrt (4 * Real.pi * (1 + x)) ≤ Real.sqrt (4 * Real.pi * (1 + xb)) :=
      Real.sqrt_le_sqrt (by have := Real.pi_pos; nlinarith only [hle_xb, this])
    have hfrac : (c.cPlo : ℝ) / ONE_D ≤ Real.exp (-cemX) / Real.sqrt (4 * Real.pi * (1 + x)) :=
      le_trans hcPlo (div_le_div₀ (Real.exp_pos _).le hexp_ge
        (Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)) hsq_le)
    refine le_trans (mul_le_mul_of_nonneg_right hfrac (by positivity)) ?_
    convert hge using 1; ring
  have hcomb := le_trans (mul_le_mul_of_nonneg_left heval_lo (by positivity)) hpk_lo
  have hdiv := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcomb (pow_pos hlam d).le) (pow_pos hd0 3).le
  refine le_trans (le_of_eq ?_) hdiv
  have hsqd := Real.sq_sqrt hd0.le
  field_simp [hd0.ne', (Real.sqrt_pos.2 hd0).ne', (pow_pos hlam d).ne']; ring_nf; rw [hsqd]

/-! ### 5. Four Modular ODE Error-Piece Lemmas (`<150L` Each) -/

private lemma z2_err_small123_and_shi {c : Z2Cert} {x : ℝ} {d m : ℕ}
    (p : Z2Prepared c x) (hle_xb : x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ))
    (hd : 230 ≤ d) (hm1 : 1 ≤ m) (hmd : m ≤ d - 2 - d / 4)
    (hIH : ∀ s, 230 ≤ s → s < d → ∀ k, 1 ≤ k → k ≤ s - 2 - s / 4 → (0 : ℚ) < (RPoly s).coeff k) :
    -(∑ n ∈ ({1, 2, 3} : Finset ℕ), (d : ℝ) ^ 2 * (n : ℝ) *
        (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * x ^ m / lamInf x ^ d) +
      ∑ n ∈ Icc 4 (d / 2), (d : ℝ) ^ 2 * (n : ℝ) *
        (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) *
          max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d ≤
      (z2NumR123 c : ℝ) / (ONE_D : ℝ) + (z2NumShi c : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos; have hlam := lamInf_pos x
  have hx0 : 0 ≤ x := by linarith only [p.base.hx_gt1]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hxbQ_r : (0 : ℝ) < c.xbQ := by exact_mod_cast p.base.hxbQ
  set xb : ℝ := (c.xbP : ℝ) / (c.xbQ : ℝ)
  have hkb_d3 : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ k : ℕ,
      (d : ℝ) ^ 3 * (|((RPoly (d - i)).coeff k : ℝ)| * x ^ k / lamInf x ^ (d - i)) ≤
        ((c.kbT : ℝ) / ONE_D) * ((230 : ℝ) / 227) ^ 3 := fun i hi1 hi3 k => by
    have hsi : (0 : ℝ) < ((d - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - i by omega)
    have hd3 : (0 : ℝ) < ((d - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 3 by omega)
    have hle3 : ((d - 3 : ℕ) : ℝ) ≤ ((d - i : ℕ) : ℝ) := by exact_mod_cast (show d - 3 ≤ d - i by omega)
    have hrat : (d : ℝ) / ((d - i : ℕ) : ℝ) ≤ 230 / 227 :=
      le_trans (div_le_div_of_nonneg_left hd0.le hd3 hle3)
        (by simpa only [Nat.cast_ofNat, show ((230 - 3 : ℕ) : ℝ) = 227 by norm_num] using
          rat_mono_sub (d := d) (d0 := 230) (t := 3) hd (by omega))
    calc (d : ℝ) ^ 3 * (|((RPoly (d - i)).coeff k : ℝ)| * x ^ k / lamInf x ^ (d - i))
        = (((d - i : ℕ) : ℝ) ^ 3 * (|((RPoly (d - i)).coeff k : ℝ)| * x ^ k / lamInf x ^ (d - i))) *
            ((d : ℝ) / ((d - i : ℕ) : ℝ)) ^ 3 := by field_simp [hsi.ne']
      _ ≤ ((c.kbT : ℝ) / ONE_D) * ((230 : ℝ) / 227) ^ 3 :=
          mul_le_mul (p.hkbT (d - i) (by omega) k) (pow_le_pow_left₀ (by positivity) hrat 3)
            (by positivity) (by positivity)
  have hsm1 := (small_J_123_coeffs (RPoly (d - 1)) hm1).1
  have hsm2 := (small_J_123_coeffs (RPoly (d - 2)) hm1).2.1
  have hsm3 := (small_J_123_coeffs (RPoly (d - 3)) hm1).2.2
  have hc1 : -(((X - 1) * JPoly 1 * RPoly (d - 1)).coeff m : ℝ) ≤ |((RPoly (d - 1)).coeff m : ℝ)| := by
    have hq := congrArg (Rat.cast (K := ℝ)) hsm1; rw [Rat.cast_sub] at hq
    have hnn := rpoly_nonneg_of_ih (d := d) (s := d - 1) (k := m - 1) (by omega) (by omega) (by omega) hIH
    linarith [le_abs_self ((RPoly (d - 1)).coeff m : ℝ)]
  have hc2 : -(2 * (((X - 1) * JPoly 2 * RPoly (d - 2)).coeff m : ℝ)) ≤ |((RPoly (d - 2)).coeff m : ℝ)| := by
    have hq := congrArg (Rat.cast (K := ℝ)) hsm2
    simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sub] at hq
    have hnn : (0 : ℝ) ≤ ((if 2 ≤ m then (RPoly (d - 2)).coeff (m - 2) else 0 : ℚ) : ℝ) := by
      split_ifs with h2
      · exact rpoly_nonneg_of_ih (d := d) (s := d - 2) (k := m - 2) (by omega) (by omega) (by omega) hIH
      · simp
    linarith [le_abs_self ((RPoly (d - 2)).coeff m : ℝ)]
  have hc3 : -(3 * (((X - 1) * JPoly 3 * RPoly (d - 3)).coeff m : ℝ)) ≤
      4 * |((RPoly (d - 3)).coeff m : ℝ)| + 3 * |((RPoly (d - 3)).coeff (m - 1) : ℝ)| := by
    have hq := congrArg (Rat.cast (K := ℝ)) hsm3
    simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_add] at hq
    have hnn : (0 : ℝ) ≤ ((if 3 ≤ m then (RPoly (d - 3)).coeff (m - 3) else 0 : ℚ) : ℝ) := by
      split_ifs with h3
      · exact rpoly_nonneg_of_ih (d := d) (s := d - 3) (k := m - 3) (by omega) (by omega) (by omega) hIH
      · simp
    linarith [le_abs_self ((RPoly (d - 3)).coeff m : ℝ), neg_le_abs ((RPoly (d - 3)).coeff (m - 1) : ℝ)]
  have hi2 := dyMulCe_sound (by positivity) p.base.hinvLa p.base.hinvLa
  have hi3 := dyMulCe_sound (by positivity) hi2 p.base.hinvLa
  set shi1 := dyDivCe (3 * c.xbP * dyMulCe (dyMulCe (dyMulCe c.invLa c.invLa) c.invLa) c.kbT * 230 ^ 3)
                      (c.xbQ * 227 ^ 3)
  set shi2 := dyDivCe (c.xbP * dyMulCe c.cPhi
      (dyMulCe z2Z4Sum c.kbT + dyDivCe (128 * dyMulCe z2Isq20 c.kb3) 27 +
       16 * dyMulCe z2Isq57 c.kbH)) c.xbQ
  have h123_sum :
      -(∑ n ∈ ({1, 2, 3} : Finset ℕ), (d : ℝ) ^ 2 * (n : ℝ) *
          (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * x ^ m / lamInf x ^ d) ≤
        (z2NumR123 c : ℝ) / ONE_D + ((shi1 : ℝ) / ONE_D) / 230 := by
    have hsum_rw : -(∑ n ∈ ({1, 2, 3} : Finset ℕ), (d : ℝ) ^ 2 * (n : ℝ) *
          (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * x ^ m / lamInf x ^ d) =
        ((d : ℝ) ^ 2 * x ^ m / lamInf x ^ d) *
          (-(((X - 1) * JPoly 1 * RPoly (d - 1)).coeff m : ℝ) +
           -(2 * (((X - 1) * JPoly 2 * RPoly (d - 2)).coeff m : ℝ)) +
           -(3 * (((X - 1) * JPoly 3 * RPoly (d - 3)).coeff m : ℝ))) := by
      simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), sum_singleton, Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [hsum_rw]
    have hstep := mul_le_mul_of_nonneg_left
      (show -(((X - 1) * JPoly 1 * RPoly (d - 1)).coeff m : ℝ) +
            -(2 * (((X - 1) * JPoly 2 * RPoly (d - 2)).coeff m : ℝ)) +
            -(3 * (((X - 1) * JPoly 3 * RPoly (d - 3)).coeff m : ℝ)) ≤
            |((RPoly (d - 1)).coeff m : ℝ)| + |((RPoly (d - 2)).coeff m : ℝ)| +
            (4 * |((RPoly (d - 3)).coeff m : ℝ)| + 3 * |((RPoly (d - 3)).coeff (m - 1) : ℝ)|) by
        linarith [hc1, hc2, hc3])
      (by positivity : 0 ≤ (d : ℝ) ^ 2 * x ^ m / lamInf x ^ d)
    have hpow_l : ∀ i ≤ 3, lamInf x ^ d = lamInf x ^ i * lamInf x ^ (d - i) := fun i hi => by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hscale : ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
        (d : ℝ) ^ 2 * x ^ m / lamInf x ^ d * |((RPoly (d - i)).coeff m : ℝ)| ≤
          ((lamInf x)⁻¹ ^ i * ((c.kbT : ℝ) / ONE_D) * ((230 : ℝ) / 227) ^ 3) / 230 := fun i hi1 hi3 => by
      rw [show (d : ℝ) ^ 2 * x ^ m / lamInf x ^ d * |((RPoly (d - i)).coeff m : ℝ)| =
            ((lamInf x)⁻¹ ^ i * ((d : ℝ) ^ 3 * (|((RPoly (d - i)).coeff m : ℝ)| * x ^ m / lamInf x ^ (d - i)))) / (d : ℝ) by
            rw [hpow_l i hi3, inv_pow]; field_simp [hd0.ne', (pow_pos hlam _).ne']]
      exact div_le_div₀ (by positivity)
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hkb_d3 i hi1 hi3 m) (by positivity))
        (by norm_num) (by exact_mod_cast hd)
    have hxm1 : (d : ℝ) ^ 2 * x ^ m / lamInf x ^ d * (3 * |((RPoly (d - 3)).coeff (m - 1) : ℝ)|) ≤
        ((shi1 : ℝ) / ONE_D) / 230 := by
      rw [show (d : ℝ) ^ 2 * x ^ m / lamInf x ^ d * (3 * |((RPoly (d - 3)).coeff (m - 1) : ℝ)|) =
            (3 * x * ((lamInf x)⁻¹ * (lamInf x)⁻¹ * (lamInf x)⁻¹) *
              ((d : ℝ) ^ 3 * (|((RPoly (d - 3)).coeff (m - 1) : ℝ)| * x ^ (m - 1) / lamInf x ^ (d - 3)))) / (d : ℝ) by
            rw [hpow_l 3 le_rfl, show x ^ m = x * x ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm1]]
            field_simp [hd0.ne', hlam.ne', (pow_pos hlam _).ne']]
      refine div_le_div₀ (by positivity) ?_ (by norm_num) (by exact_mod_cast hd)
      calc _ ≤ 3 * xb * ((dyMulCe (dyMulCe (dyMulCe c.invLa c.invLa) c.invLa) c.kbT : ℝ) / ONE_D) * ((230 : ℝ) / 227) ^ 3 := by
              rw [mul_assoc (3 * x)]
              have hp : ((dyMulCe (dyMulCe c.invLa c.invLa) c.invLa : ℝ) / ONE_D) * ((c.kbT : ℝ) / ONE_D) ≤
                  (dyMulCe (dyMulCe (dyMulCe c.invLa c.invLa) c.invLa) c.kbT : ℝ) / ONE_D :=
                dyMulCe_sound (by positivity) le_rfl le_rfl
              have hm := mul_le_mul (by linarith only [hle_xb] : 3 * x ≤ 3 * xb)
                (mul_le_mul hi3 (hkb_d3 3 (by omega) le_rfl (m - 1)) (by positivity) (by positivity))
                (by positivity) (by positivity)
              calc _ ≤ 3 * xb * (((dyMulCe (dyMulCe c.invLa c.invLa) c.invLa : ℝ) / ONE_D) *
                      (((c.kbT : ℝ) / ONE_D) * ((230 : ℝ) / 227) ^ 3)) := hm
                _ = 3 * xb * ((((dyMulCe (dyMulCe c.invLa c.invLa) c.invLa : ℝ) / ONE_D) *
                      ((c.kbT : ℝ) / ONE_D))) * ((230 : ℝ) / 227) ^ 3 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
        _ = ((3 * c.xbP * dyMulCe (dyMulCe (dyMulCe c.invLa c.invLa) c.invLa) c.kbT * 230 ^ 3 : ℕ) : ℝ) /
              ((c.xbQ * 227 ^ 3 : ℕ) : ℝ) / ONE_D := by
              dsimp only [xb]; push_cast; field_simp [hO.ne', hxbQ_r.ne']; ring
        _ ≤ _ := dyDivCe_div_oneD (Nat.mul_pos p.base.hxbQ (by decide))
    set c123 := c.invLa + dyMulCe c.invLa c.invLa + 4 * dyMulCe (dyMulCe c.invLa c.invLa) c.invLa
    have hc123 : (lamInf x)⁻¹ + (lamInf x)⁻¹ ^ 2 + 4 * (lamInf x)⁻¹ ^ 3 ≤ (c123 : ℝ) / ONE_D := by
      dsimp only [c123]; push_cast [Nat.cast_add, Nat.cast_mul]; rw [add_div, add_div, mul_div_assoc]
      have hsq : (lamInf x)⁻¹ ^ 2 = (lamInf x)⁻¹ * (lamInf x)⁻¹ := sq _
      have hcb : (lamInf x)⁻¹ ^ 3 = (lamInf x)⁻¹ * (lamInf x)⁻¹ * (lamInf x)⁻¹ := by ring
      linarith [p.base.hinvLa, hi2, hi3]
    have hmain123 : ((lamInf x)⁻¹ ^ 1 * ((c.kbT : ℝ) / ONE_D) * ((230 : ℝ) / 227) ^ 3) / 230 +
        ((lamInf x)⁻¹ ^ 2 * ((c.kbT : ℝ) / ONE_D) * ((230 : ℝ) / 227) ^ 3) / 230 +
        4 * (((lamInf x)⁻¹ ^ 3 * ((c.kbT : ℝ) / ONE_D) * ((230 : ℝ) / 227) ^ 3) / 230) ≤
        (z2NumR123 c : ℝ) / ONE_D := by
      calc _ = (((lamInf x)⁻¹ + (lamInf x)⁻¹ ^ 2 + 4 * (lamInf x)⁻¹ ^ 3) * ((c.kbT : ℝ) / ONE_D)) *
                ((230 : ℝ) ^ 3 / (230 * 227 ^ 3)) := by ring
        _ ≤ ((dyMulCe c123 c.kbT : ℝ) / ONE_D) * ((230 : ℝ) ^ 3 / (230 * 227 ^ 3)) :=
            mul_le_mul_of_nonneg_right (dyMulCe_sound (by positivity) hc123 le_rfl) (by positivity)
        _ = ((dyMulCe c123 c.kbT * 230 ^ 3 : ℕ) : ℝ) / ((230 * 227 ^ 3 : ℕ) : ℝ) / ONE_D := by
            push_cast; ring
        _ ≤ _ := dyDivCe_div_oneD (b := 230 * 227 ^ 3) (by decide)
    have h1 := hscale 1 (by omega) (by omega)
    have h2 := hscale 2 (by omega) (by omega)
    have h3 := hscale 3 (by omega) (by omega)
    have hexp_mul : (d : ℝ) ^ 2 * x ^ m / lamInf x ^ d *
          (|((RPoly (d - 1)).coeff m : ℝ)| + |((RPoly (d - 2)).coeff m : ℝ)| +
           (4 * |((RPoly (d - 3)).coeff m : ℝ)| + 3 * |((RPoly (d - 3)).coeff (m - 1) : ℝ)|)) =
        (d : ℝ) ^ 2 * x ^ m / lamInf x ^ d * |((RPoly (d - 1)).coeff m : ℝ)| +
        (d : ℝ) ^ 2 * x ^ m / lamInf x ^ d * |((RPoly (d - 2)).coeff m : ℝ)| +
        4 * ((d : ℝ) ^ 2 * x ^ m / lamInf x ^ d * |((RPoly (d - 3)).coeff m : ℝ)|) +
        (d : ℝ) ^ 2 * x ^ m / lamInf x ^ d * (3 * |((RPoly (d - 3)).coeff (m - 1) : ℝ)|) := by ring
    rw [hexp_mul] at hstep
    linarith [hstep, h1, h2, h3, hmain123, hxm1]
  have hshi2_term : ∀ n ∈ Icc 4 (d / 2), ∀ kb : ℕ,
      (∀ k, ((d - n : ℕ) : ℝ) ^ 3 * (|((RPoly (d - n)).coeff k : ℝ)| * x ^ k / lamInf x ^ (d - n)) ≤ (kb : ℝ) / ONE_D) →
      (d : ℝ) ^ 2 * (n : ℝ) *
        (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) *
          max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d ≤
      (xb * ((c.cPhi : ℝ) / ONE_D) * ((((n : ℝ) * Real.sqrt n)⁻¹ * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3) *
        ((kb : ℝ) / ONE_D))) / 230 := fun n hn kb hkb => by
    rw [mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs0 : (0 : ℝ) < ((d - n : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - n by omega)
    have hlam_s : lamInf x ^ d = lamInf x ^ n * lamInf x ^ (d - n) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hr_bd : (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) *
          max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d ≤
        x * ((PKernel n).eval₂ (Rat.castHom ℝ) x / lamInf x ^ n) * (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3) := by
      rw [sum_mul, sum_div]
      calc _ ≤ ∑ r ∈ Icc 1 m, (((PKernel n).coeff (r - 1) : ℝ) * x ^ (r - 1)) *
                (x / lamInf x ^ n * (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3)) := sum_le_sum fun r hr => by
              rw [mem_Icc] at hr
              have hmax : max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0 ≤ |((RPoly (d - n)).coeff (m - r) : ℝ)| :=
                max_le (neg_le_abs _) (abs_nonneg _)
              have hkbk : |((RPoly (d - n)).coeff (m - r) : ℝ)| * x ^ (m - r) / lamInf x ^ (d - n) ≤
                  ((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3 :=
                (le_div_iff₀' (pow_pos hs0 3)).2 (hkb (m - r))
              rw [show ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0 * x ^ m / lamInf x ^ d =
                    (((PKernel n).coeff (r - 1) : ℝ) * x ^ (r - 1)) * (x / lamInf x ^ n *
                      (max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0 * x ^ (m - r) / lamInf x ^ (d - n))) by
                    rw [hlam_s, show x ^ m = x * x ^ (r - 1) * x ^ (m - r) by
                      rw [← pow_succ', Nat.sub_add_cancel hr.1, ← pow_add, Nat.add_sub_cancel' hr.2]]
                    field_simp [(pow_pos hlam _).ne']]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmax (by positivity)) (by positivity)) hkbk)
                (by positivity)) (mul_nonneg (by exact_mod_cast PKernel_coeff_nonneg n (r - 1)) (by positivity))
        _ = (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) * x ^ (r - 1)) *
              (x / lamInf x ^ n * (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3)) := (sum_mul _ _ _).symm
        _ ≤ (PKernel n).eval₂ (Rat.castHom ℝ) x *
              (x / lamInf x ^ n * (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsh : ∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) * x ^ (r - 1) =
                  ∑ j ∈ range m, ((PKernel n).coeff j : ℝ) * x ^ j :=
                sum_bij (fun r _ => r - 1) (fun r hr => mem_range.2 (by rw [mem_Icc] at hr; omega))
                  (fun _ h1 _ h2 he => by rw [mem_Icc] at h1 h2; omega)
                  (fun j hj => ⟨j + 1, mem_Icc.2 (by rw [mem_range] at hj; omega), by omega⟩)
                  (fun _ _ => rfl)
              rw [hsh]; exact sum_PKernel_le_eval n m hx0
        _ = _ := by ring
    have hpk := p.base.hpk_lam n (by omega)
    calc (d : ℝ) ^ 2 * (n : ℝ) *
            (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0) *
            x ^ m / lamInf x ^ d
        = ((d : ℝ) ^ 2 * (n : ℝ)) * ((∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) *
            max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d) := by ring
      _ ≤ ((d : ℝ) ^ 2 * (n : ℝ)) * (x * (((c.cPhi : ℝ) / ONE_D) / ((n : ℝ) ^ 2 * Real.sqrt n)) *
            (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (le_trans hr_bd (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpk hx0) (by positivity))) (by positivity)
      _ = (x * ((c.cPhi : ℝ) / ONE_D) * ((((n : ℝ) * Real.sqrt n)⁻¹ * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3) *
            ((kb : ℝ) / ONE_D))) / (d : ℝ) := by
          field_simp [hd0.ne', hn0.ne', hs0.ne', (Real.sqrt_pos.2 hn0).ne']
      _ ≤ _ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle_xb (by positivity)) (by positivity)) (by norm_num) (by exact_mod_cast hd)
  have hpart_s : Icc 4 (d / 2) = (Icc 4 20 ∪ Icc 21 57) ∪ Icc 58 (d / 2) := by
    ext n; simp only [mem_Icc, mem_union]; omega
  have hshi2_sum : ∑ n ∈ Icc 4 (d / 2), (d : ℝ) ^ 2 * (n : ℝ) *
        (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0) *
        x ^ m / lamInf x ^ d ≤ ((shi2 : ℝ) / ONE_D) / 230 := by
    rw [hpart_s, sum_union (Finset.disjoint_left.2 fun n h1 h2 => by simp only [mem_union, mem_Icc] at h1 h2; omega),
        sum_union (Finset.disjoint_left.2 fun n h1 h2 => by rw [mem_Icc] at h1 h2; omega)]
    have hA : ∑ n ∈ Icc (4 : ℕ) 20, ((n : ℝ) * Real.sqrt n)⁻¹ * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3 * ((c.kbT : ℝ) / ONE_D) ≤
        (dyMulCe z2Z4Sum c.kbT : ℝ) / ONE_D := by
      rw [← sum_mul]
      exact dyMulCe_sound (by positivity) (le_trans (sum_le_sum fun n hn => by
        rw [mem_Icc] at hn; exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (rat_mono_sub hd (by omega)) 3) (by positivity)) z2_z4_sum_sound) le_rfl
    have hB : ∑ n ∈ Icc (21 : ℕ) 57, ((n : ℝ) * Real.sqrt n)⁻¹ * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3 * ((c.kb3 : ℝ) / ONE_D) ≤
        (dyDivCe (128 * dyMulCe z2Isq20 c.kb3) 27 : ℝ) / ONE_D := by
      calc _ ≤ (64 / 27 : ℝ) * ((∑ n ∈ Icc (21 : ℕ) 57, ((n : ℝ) * Real.sqrt n)⁻¹) * ((c.kb3 : ℝ) / ONE_D)) := by
              rw [sum_mul, mul_sum]; refine sum_le_sum fun n hn => ?_; rw [mem_Icc] at hn
              have hr : (d : ℝ) / ((d - n : ℕ) : ℝ) ≤ 4 / 3 := by
                rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < d - n by omega)) (by norm_num)]
                exact_mod_cast (show d * 3 ≤ 4 * (d - n) by omega)
              have h3 : ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3 ≤ 64 / 27 := by
                have := pow_le_pow_left₀ (by positivity) hr 3; norm_num at this; exact this
              rw [show (64 / 27 : ℝ) * (((n : ℝ) * Real.sqrt n)⁻¹ * ((c.kb3 : ℝ) / ONE_D)) =
                ((n : ℝ) * Real.sqrt n)⁻¹ * (64 / 27) * ((c.kb3 : ℝ) / ONE_D) by ring]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
        _ ≤ (128 / 27 : ℝ) * ((dyMulCe z2Isq20 c.kb3 : ℝ) / ONE_D) := by
              have hs : ∑ n ∈ Icc (21 : ℕ) 57, ((n : ℝ) * Real.sqrt n)⁻¹ ≤ 2 * ((z2Isq20 : ℝ) / ONE_D) :=
                le_trans (sum_inv_mul_sqrt_tail_le (N := 20) (M := 57) (by omega))
                  (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left z2_isq20_sound (by norm_num : (0 : ℝ) ≤ 2))
              have hm : ((z2Isq20 : ℝ) / ONE_D) * ((c.kb3 : ℝ) / ONE_D) ≤ (dyMulCe z2Isq20 c.kb3 : ℝ) / ONE_D :=
                dyMulCe_sound (by positivity) le_rfl le_rfl
              calc (64 / 27 : ℝ) * ((∑ n ∈ Icc (21 : ℕ) 57, ((n : ℝ) * Real.sqrt n)⁻¹) * ((c.kb3 : ℝ) / ONE_D))
                  ≤ (64 / 27 : ℝ) * ((2 * ((z2Isq20 : ℝ) / ONE_D)) * ((c.kb3 : ℝ) / ONE_D)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) (by norm_num)
                _ = (128 / 27 : ℝ) * (((z2Isq20 : ℝ) / ONE_D) * ((c.kb3 : ℝ) / ONE_D)) := by ring
                _ ≤ (128 / 27 : ℝ) * ((dyMulCe z2Isq20 c.kb3 : ℝ) / ONE_D) :=
                    mul_le_mul_of_nonneg_left hm (by norm_num)
        _ = ((128 * dyMulCe z2Isq20 c.kb3 : ℕ) : ℝ) / ((27 : ℕ) : ℝ) / ONE_D := by push_cast; ring
        _ ≤ _ := dyDivCe_div_oneD (b := 27) (by decide)
    have hC : ∑ n ∈ Icc (58 : ℕ) (d / 2), ((n : ℝ) * Real.sqrt n)⁻¹ * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3 * ((c.kbH : ℝ) / ONE_D) ≤
        ((16 * dyMulCe z2Isq57 c.kbH : ℕ) : ℝ) / ONE_D := by
      calc _ ≤ 8 * ((∑ n ∈ Icc (58 : ℕ) (d / 2), ((n : ℝ) * Real.sqrt n)⁻¹) * ((c.kbH : ℝ) / ONE_D)) := by
              rw [sum_mul, mul_sum]; refine sum_le_sum fun n hn => ?_; rw [mem_Icc] at hn
              have hr : (d : ℝ) / ((d - n : ℕ) : ℝ) ≤ 2 := by
                rw [div_le_iff₀ (by exact_mod_cast (show 0 < d - n by omega))]
                exact_mod_cast (show d ≤ 2 * (d - n) by omega)
              have h3 : ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3 ≤ 8 := by
                have := pow_le_pow_left₀ (by positivity) hr 3; norm_num at this; exact this
              rw [show (8 : ℝ) * (((n : ℝ) * Real.sqrt n)⁻¹ * ((c.kbH : ℝ) / ONE_D)) =
                ((n : ℝ) * Real.sqrt n)⁻¹ * 8 * ((c.kbH : ℝ) / ONE_D) by ring]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
        _ ≤ 16 * ((dyMulCe z2Isq57 c.kbH : ℝ) / ONE_D) := by
              have hs : ∑ n ∈ Icc (58 : ℕ) (d / 2), ((n : ℝ) * Real.sqrt n)⁻¹ ≤ 2 * ((z2Isq57 : ℝ) / ONE_D) :=
                le_trans (sum_inv_mul_sqrt_tail_le (N := 57) (M := d / 2) (by omega))
                  (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left z2_isq57_sound (by norm_num : (0 : ℝ) ≤ 2))
              have hm : ((z2Isq57 : ℝ) / ONE_D) * ((c.kbH : ℝ) / ONE_D) ≤ (dyMulCe z2Isq57 c.kbH : ℝ) / ONE_D :=
                dyMulCe_sound (by positivity) le_rfl le_rfl
              calc (8 : ℝ) * ((∑ n ∈ Icc (58 : ℕ) (d / 2), ((n : ℝ) * Real.sqrt n)⁻¹) * ((c.kbH : ℝ) / ONE_D))
                  ≤ 8 * ((2 * ((z2Isq57 : ℝ) / ONE_D)) * ((c.kbH : ℝ) / ONE_D)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) (by norm_num)
                _ = 16 * (((z2Isq57 : ℝ) / ONE_D) * ((c.kbH : ℝ) / ONE_D)) := by ring
                _ ≤ 16 * ((dyMulCe z2Isq57 c.kbH : ℝ) / ONE_D) :=
                    mul_le_mul_of_nonneg_left hm (by norm_num)
        _ = _ := by push_cast; ring
    have hs1 := sum_le_sum (s := Icc (4 : ℕ) 20) fun n hn =>
      hshi2_term n (mem_Icc.2 (by rw [mem_Icc] at hn; omega)) c.kbT (p.hkbT _ (by rw [mem_Icc] at hn; omega))
    have hs2 := sum_le_sum (s := Icc (21 : ℕ) 57) fun n hn =>
      hshi2_term n (mem_Icc.2 (by rw [mem_Icc] at hn; omega)) c.kb3 (p.hkb3 _ (by rw [mem_Icc] at hn; omega))
    have hs3 := sum_le_sum (s := Icc (58 : ℕ) (d / 2)) fun n hn =>
      hshi2_term n (mem_Icc.2 (by rw [mem_Icc] at hn; omega)) c.kbH (p.hkbH _ (by rw [mem_Icc] at hn; omega))
    have hdiv_rw : ∀ (s : Finset ℕ) (kb : ℕ),
        ∑ n ∈ s, (xb * ((c.cPhi : ℝ) / ONE_D) * ((((n : ℝ) * Real.sqrt n)⁻¹ * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3) *
          ((kb : ℝ) / ONE_D))) / 230 =
        (xb * ((c.cPhi : ℝ) / ONE_D) *
          ∑ n ∈ s, ((n : ℝ) * Real.sqrt n)⁻¹ * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3 * ((kb : ℝ) / ONE_D)) / 230 :=
      fun s kb => by rw [← sum_div, ← mul_sum]
    rw [hdiv_rw] at hs1 hs2 hs3
    have hsum_comb : xb * ((c.cPhi : ℝ) / ONE_D) *
          (((dyMulCe z2Z4Sum c.kbT + dyDivCe (128 * dyMulCe z2Isq20 c.kb3) 27 + 16 * dyMulCe z2Isq57 c.kbH : ℕ) : ℝ) / ONE_D) ≤
        (shi2 : ℝ) / ONE_D := calc
      _ ≤ xb * ((dyMulCe c.cPhi (dyMulCe z2Z4Sum c.kbT + dyDivCe (128 * dyMulCe z2Isq20 c.kb3) 27 +
            16 * dyMulCe z2Isq57 c.kbH) : ℝ) / ONE_D) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (dyMulCe_sound (by positivity) le_rfl le_rfl) (by positivity)
      _ = ((c.xbP * dyMulCe c.cPhi (dyMulCe z2Z4Sum c.kbT + dyDivCe (128 * dyMulCe z2Isq20 c.kb3) 27 +
            16 * dyMulCe z2Isq57 c.kbH) : ℕ) : ℝ) / (c.xbQ : ℝ) / ONE_D := by dsimp only [xb]; push_cast; ring
      _ ≤ _ := dyDivCe_div_oneD p.base.hxbQ
    have hadd_nat : (dyMulCe z2Z4Sum c.kbT : ℝ) / ONE_D +
          (dyDivCe (128 * dyMulCe z2Isq20 c.kb3) 27 : ℝ) / ONE_D +
          ((16 * dyMulCe z2Isq57 c.kbH : ℕ) : ℝ) / ONE_D =
        ((dyMulCe z2Z4Sum c.kbT + dyDivCe (128 * dyMulCe z2Isq20 c.kb3) 27 + 16 * dyMulCe z2Isq57 c.kbH : ℕ) : ℝ) / ONE_D := by
      push_cast; ring
    have hsum_abc :
        ∑ n ∈ Icc (4 : ℕ) 20, ((n : ℝ) * Real.sqrt n)⁻¹ * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3 * ((c.kbT : ℝ) / ONE_D) +
        ∑ n ∈ Icc (21 : ℕ) 57, ((n : ℝ) * Real.sqrt n)⁻¹ * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3 * ((c.kb3 : ℝ) / ONE_D) +
        ∑ n ∈ Icc (58 : ℕ) (d / 2), ((n : ℝ) * Real.sqrt n)⁻¹ * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3 * ((c.kbH : ℝ) / ONE_D) ≤
        ((dyMulCe z2Z4Sum c.kbT + dyDivCe (128 * dyMulCe z2Isq20 c.kb3) 27 + 16 * dyMulCe z2Isq57 c.kbH : ℕ) : ℝ) / ONE_D := by
      linarith only [hA, hB, hC, hadd_nat]
    have htot := div_le_div_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left
      hsum_abc (by positivity : 0 ≤ xb * ((c.cPhi : ℝ) / ONE_D))) hsum_comb) (by norm_num : (0 : ℝ) ≤ 230)
    linarith [hs1, hs2, hs3, htot]
  have hshi_comb : ((shi1 : ℝ) / ONE_D) / 230 + ((shi2 : ℝ) / ONE_D) / 230 ≤ (z2NumShi c : ℝ) / ONE_D := by
    rw [← add_div, ← add_div, ← Nat.cast_add, div_right_comm]
    exact dyDivCe_div_oneD (b := 230) (by decide)
  linarith [h123_sum, hshi2_sum, hshi_comb]

private lemma z2_err_rbd_tail {c : Z2Cert} {x : ℝ} {d : ℕ}
    (p : Z2Prepared c x) (hle_xb : x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ)) :
    let q4Hi := dyDivCe (62 * 62 * c.r4) (61 * 61)
    let snj1 := dyDivCe (dyMulCe (dyMulCe z2Sq2Hi c.cPhi) (dyMulCe z2Isq61 (dyPowSqCe c.r2 61)) * ONE_D) (61 * (ONE_D - c.r2))
    let snj2 := dyDivCe (dyMulCe (dyMulCe (2 * z2Sq3Hi) c.cPhi) (dyMulCe z2Isq61 (dyPowSqCe c.r3 61)) * ONE_D) (61 * (ONE_D - c.r3))
    let snj3 := dyDivCe (dyMulCe (dyMulCe (61 * c.invLa) z2Log64Hi) (dyPowSqCe c.r4 61) * ONE_D) (ONE_D - q4Hi)
    let tailP := dyDivCe (c.xbP * dyMulCe z2Cp1Hi (dyMulCe z2Isq61 (dyPowSqCe c.qm 61)) * ONE_D) (c.xbQ * 61 * (ONE_D - c.qm))
    let tailJ := dyDivCe ((c.xbP + c.xbQ) * (snj1 + snj2 + snj3)) c.xbQ
    ∑ n ∈ Icc 61 (d / 2),
      ((n : ℝ) * (x ^ ((n - 1) / 4 + 1) * (PKernel n).eval₂ (Rat.castHom ℝ) 1 / lamInf x ^ n) +
       (n : ℝ) * ((1 + x) * (polyNorm (JErr n) x / lamInf x ^ n))) ≤
      ((tailP + tailJ : ℕ) : ℝ) / (ONE_D : ℝ) := by
  intro q4Hi snj1 snj2 snj3 tailP tailJ
  have hO := one_d_pos; have hlam := lamInf_pos x; have hx0 : 0 ≤ x := by linarith only [p.base.hx_gt1]
  have hxbQ_r : (0 : ℝ) < c.xbQ := by exact_mod_cast p.base.hxbQ
  set xb : ℝ := (c.xbP : ℝ) / (c.xbQ : ℝ)
  rw [sum_add_distrib, Nat.cast_add, add_div]
  refine add_le_add ?_ ?_
  · have hqm1 : (c.qm : ℝ) / ONE_D < 1 := (div_lt_one hO).2 (by exact_mod_cast p.base.hqm_lt)
    have h1m : (0 : ℝ) < ((ONE_D - c.qm : ℕ) : ℝ) := by exact_mod_cast (show 0 < ONE_D - c.qm by have := p.base.hqm_lt; omega)
    calc ∑ n ∈ Icc 61 (d / 2), (n : ℝ) * (x ^ ((n - 1) / 4 + 1) * (PKernel n).eval₂ (Rat.castHom ℝ) 1 / lamInf x ^ n)
        ≤ xb * ((z2Cp1Hi : ℝ) / ONE_D) * ∑ n ∈ Icc 61 (d / 2), ((c.qm : ℝ) / ONE_D) ^ n / ((n : ℝ) * Real.sqrt n) := by
          rw [mul_sum]; refine sum_le_sum fun n hn => ?_; rw [mem_Icc] at hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hp1 := PKernel_eval_one_le (n := n) (by omega)
          rw [Real.sqrt_mul (by have := Real.pi_pos; positivity : 0 ≤ 8 * Real.pi)] at hp1
          have ht := p.base.hx_tilt_qm_xb n (by omega)
          calc _ ≤ (n : ℝ) * (x ^ ((n - 1) / 4 + 1) * ((2 * Real.exp 1) ^ n / ((n : ℝ) ^ 2 * (Real.sqrt (8 * Real.pi) * Real.sqrt n))) / lamInf x ^ n) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by positivity)) (by positivity)) (by positivity)
            _ = (x ^ ((n - 1) / 4 + 1) * (2 * Real.exp 1) ^ n / lamInf x ^ n) * (1 / Real.sqrt (8 * Real.pi)) / ((n : ℝ) * Real.sqrt n) := by
                field_simp [hn0.ne', (Real.sqrt_pos.2 hn0).ne', (Real.sqrt_pos.2 (show 0 < 8 * Real.pi by positivity)).ne', (pow_pos hlam n).ne']
            _ ≤ (xb * ((c.qm : ℝ) / ONE_D) ^ n) * ((z2Cp1Hi : ℝ) / ONE_D) / ((n : ℝ) * Real.sqrt n) :=
                div_le_div_of_nonneg_right (mul_le_mul ht z2_cp1_sound (by positivity) (by positivity)) (by positivity)
            _ = _ := by ring
      _ ≤ xb * ((z2Cp1Hi : ℝ) / ONE_D) * ((((c.qm : ℝ) / ONE_D) ^ 61 / (61 * Real.sqrt 61)) / (1 - (c.qm : ℝ) / ONE_D)) :=
          mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_ofNat] using sum_geom_isq_le (by positivity) hqm1 (show 1 ≤ 61 by omega)) (by positivity)
      _ ≤ ((c.xbP * dyMulCe z2Cp1Hi (dyMulCe z2Isq61 (dyPowSqCe c.qm 61)) * ONE_D : ℕ) : ℝ) /
            ((c.xbQ * 61 * (ONE_D - c.qm) : ℕ) : ℝ) / ONE_D := by
          have hm1 : (Real.sqrt 61)⁻¹ * ((c.qm : ℝ) / ONE_D) ^ 61 ≤
              (dyMulCe z2Isq61 (dyPowSqCe c.qm 61) : ℝ) / ONE_D :=
            dyMulCe_sound (by positivity) z2_isq61_sound (dyPowSqCe_sound (by positivity) le_rfl 61)
          have hm : ((z2Cp1Hi : ℝ) / ONE_D) * ((Real.sqrt 61)⁻¹ * ((c.qm : ℝ) / ONE_D) ^ 61) ≤
              (dyMulCe z2Cp1Hi (dyMulCe z2Isq61 (dyPowSqCe c.qm 61)) : ℝ) / ONE_D :=
            dyMulCe_sound (by positivity) le_rfl hm1
          have hsub : 1 - (c.qm : ℝ) / ONE_D = ((ONE_D - c.qm : ℕ) : ℝ) / ONE_D := by
            rw [Nat.cast_sub p.base.hqm_lt.le, sub_div, div_self hO.ne']
          rw [hsub]
          have hrw : xb * ((z2Cp1Hi : ℝ) / ONE_D) * ((((c.qm : ℝ) / ONE_D) ^ 61 / (61 * Real.sqrt 61)) / (((ONE_D - c.qm : ℕ) : ℝ) / ONE_D)) =
              ((c.xbP : ℝ) * (((z2Cp1Hi : ℝ) / ONE_D) * ((Real.sqrt 61)⁻¹ * ((c.qm : ℝ) / ONE_D) ^ 61)) * ONE_D) /
                ((c.xbQ : ℝ) * 61 * ((ONE_D - c.qm : ℕ) : ℝ)) := by
            dsimp only [xb]; field_simp [hO.ne', hxbQ_r.ne', h1m.ne', (Real.sqrt_pos.2 (show (0 : ℝ) < 61 by norm_num)).ne']
          rw [hrw]; push_cast
          rw [show (c.xbP : ℝ) * (dyMulCe z2Cp1Hi (dyMulCe z2Isq61 (dyPowSqCe c.qm 61)) : ℝ) * ONE_D /
                ((c.xbQ : ℝ) * 61 * ((ONE_D - c.qm : ℕ) : ℝ)) / ONE_D =
              ((c.xbP : ℝ) * ((dyMulCe z2Cp1Hi (dyMulCe z2Isq61 (dyPowSqCe c.qm 61)) : ℝ) / ONE_D) * ONE_D) /
                ((c.xbQ : ℝ) * 61 * ((ONE_D - c.qm : ℕ) : ℝ)) by ring]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hO.le) (by positivity)
      _ ≤ _ := dyDivCe_div_oneD (Nat.mul_pos (Nat.mul_pos p.base.hxbQ (by decide)) (by have := p.base.hqm_lt; omega))
  · have hsnj : ∑ n ∈ Icc 61 (d / 2), (n : ℝ) * (polyNorm (JErr n) x / lamInf x ^ n) ≤
        ((snj1 + snj2 + snj3 : ℕ) : ℝ) / ONE_D := by
      have hdecomp : ∑ n ∈ Icc 61 (d / 2), (n : ℝ) * (polyNorm (JErr n) x / lamInf x ^ n) ≤
          (Real.sqrt 2 * ((c.cPhi : ℝ) / ONE_D)) * ∑ n ∈ Icc 61 (d / 2), ((c.r2 : ℝ) / ONE_D) ^ n / ((n : ℝ) * Real.sqrt n) +
          (2 * Real.sqrt 3 * ((c.cPhi : ℝ) / ONE_D)) * ∑ n ∈ Icc 61 (d / 2), ((c.r3 : ℝ) / ONE_D) ^ n / ((n : ℝ) * Real.sqrt n) +
          ((c.invLa : ℝ) / ONE_D) * ∑ n ∈ Icc 61 (d / 2), (n : ℝ) * Real.log n * ((c.r4 : ℝ) / ONE_D) ^ n := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun n hn => ?_; rw [mem_Icc] at hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        refine le_trans (mul_le_mul_of_nonneg_left (p.base.hje_asy_dec n hn.1) hn0.le) (le_of_eq ?_)
        field_simp [hn0.ne', (Real.sqrt_pos.2 hn0).ne']
      have hg_aux : ∀ (C : ℝ) (cN rN : ℕ), 0 ≤ C → C ≤ (cN : ℝ) / ONE_D → rN < ONE_D →
          C * ∑ n ∈ Icc 61 (d / 2), ((rN : ℝ) / ONE_D) ^ n / ((n : ℝ) * Real.sqrt n) ≤
            (dyDivCe (dyMulCe cN (dyMulCe z2Isq61 (dyPowSqCe rN 61)) * ONE_D) (61 * (ONE_D - rN)) : ℝ) / ONE_D :=
        fun C cN rN hC0 hC hrlt => by
          have h1m : (0 : ℝ) < ((ONE_D - rN : ℕ) : ℝ) := by exact_mod_cast (show 0 < ONE_D - rN by omega)
          have hm1 : (Real.sqrt 61)⁻¹ * ((rN : ℝ) / ONE_D) ^ 61 ≤
              (dyMulCe z2Isq61 (dyPowSqCe rN 61) : ℝ) / ONE_D :=
            dyMulCe_sound (by positivity) z2_isq61_sound (dyPowSqCe_sound (by positivity) le_rfl 61)
          have hm : C * ((Real.sqrt 61)⁻¹ * ((rN : ℝ) / ONE_D) ^ 61) ≤
              (dyMulCe cN (dyMulCe z2Isq61 (dyPowSqCe rN 61)) : ℝ) / ONE_D :=
            dyMulCe_sound (by positivity) hC hm1
          have hsg : ∑ n ∈ Icc 61 (d / 2), ((rN : ℝ) / ONE_D) ^ n / ((n : ℝ) * Real.sqrt n) ≤
              (((rN : ℝ) / ONE_D) ^ 61 / (61 * Real.sqrt 61)) / (1 - (rN : ℝ) / ONE_D) := by
            simpa only [Nat.cast_ofNat] using
              sum_geom_isq_le (M := d / 2) (by positivity) ((div_lt_one hO).2 (by exact_mod_cast hrlt)) (show 1 ≤ 61 by omega)
          calc _ ≤ C * ((((rN : ℝ) / ONE_D) ^ 61 / (61 * Real.sqrt 61)) / (1 - (rN : ℝ) / ONE_D)) :=
                mul_le_mul_of_nonneg_left hsg hC0
            _ = (C * ((Real.sqrt 61)⁻¹ * ((rN : ℝ) / ONE_D) ^ 61) * ONE_D) / (61 * ((ONE_D - rN : ℕ) : ℝ)) := by
                rw [show 1 - (rN : ℝ) / ONE_D = ((ONE_D - rN : ℕ) : ℝ) / ONE_D by
                  rw [Nat.cast_sub hrlt.le, sub_div, div_self hO.ne']]
                field_simp [hO.ne', h1m.ne', (Real.sqrt_pos.2 (show (0 : ℝ) < 61 by norm_num)).ne']
            _ ≤ ((dyMulCe cN (dyMulCe z2Isq61 (dyPowSqCe rN 61)) * ONE_D : ℕ) : ℝ) / ((61 * (ONE_D - rN) : ℕ) : ℝ) / ONE_D := by
                push_cast
                rw [show (dyMulCe cN (dyMulCe z2Isq61 (dyPowSqCe rN 61)) : ℝ) * ONE_D / (61 * ((ONE_D - rN : ℕ) : ℝ)) / ONE_D =
                    ((dyMulCe cN (dyMulCe z2Isq61 (dyPowSqCe rN 61)) : ℝ) / ONE_D * ONE_D) / (61 * ((ONE_D - rN : ℕ) : ℝ)) by ring]
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hO.le) (by positivity)
            _ ≤ _ := dyDivCe_div_oneD (Nat.mul_pos (by decide) (by omega))
      have h1 := hg_aux _ (dyMulCe z2Sq2Hi c.cPhi) c.r2 (by positivity)
        (dyMulCe_sound (by positivity) z2_sq2_sound le_rfl) p.base.hr2_lt
      have h2_c : 2 * Real.sqrt 3 ≤ ((2 * z2Sq3Hi : ℕ) : ℝ) / ONE_D := by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left z2_sq3_sound (by norm_num)
      have h2 := hg_aux _ (dyMulCe (2 * z2Sq3Hi) c.cPhi) c.r3 (by positivity)
        (dyMulCe_sound (by positivity) h2_c le_rfl) p.base.hr3_lt
      have h3 : ((c.invLa : ℝ) / ONE_D) * ∑ n ∈ Icc 61 (d / 2), (n : ℝ) * Real.log n * ((c.r4 : ℝ) / ONE_D) ^ n ≤
          (snj3 : ℝ) / ONE_D := by
        have h1m : (0 : ℝ) < ((ONE_D - q4Hi : ℕ) : ℝ) := by exact_mod_cast (show 0 < ONE_D - q4Hi by have := p.base.hq4_lt; omega)
        have hsr := sum_le_of_ratio (f := fun k => (k : ℝ) * Real.log k * ((c.r4 : ℝ) / ONE_D) ^ k)
          (q := (q4Hi : ℝ) / ONE_D) (N := 61) (M := d / 2) (by positivity) ((div_lt_one hO).2 (by exact_mod_cast p.base.hq4_lt))
          (fun k hk => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega)))) (by positivity))
          fun k hk => by
            have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
            have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
            have hrat : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 62 / 61 := by
              rw [div_le_div_iff₀ hk0 (by norm_num)]; push_cast; linarith [show (61 : ℝ) ≤ k by exact_mod_cast hk]
            have hll := (div_le_iff₀ hlk).1 (log_succ_div_log_le (by omega : 3 ≤ k))
            have hq4 : (62 / 61 : ℝ) ^ 2 * ((c.r4 : ℝ) / ONE_D) ≤ (q4Hi : ℝ) / ONE_D := by
              rw [show (62 / 61 : ℝ) ^ 2 * ((c.r4 : ℝ) / ONE_D) = ((62 * 62 * c.r4 : ℕ) : ℝ) / ((61 * 61 : ℕ) : ℝ) / ONE_D by push_cast; ring]
              exact dyDivCe_div_oneD (b := 61 * 61) (by decide)
            calc ((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) * ((c.r4 : ℝ) / ONE_D) ^ (k + 1)
                ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) * Real.log k) * ((c.r4 : ℝ) / ONE_D) ^ (k + 1) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hll (by positivity)) (by positivity)
              _ = ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 * ((c.r4 : ℝ) / ONE_D)) * ((k : ℝ) * Real.log k * ((c.r4 : ℝ) / ONE_D) ^ k) := by
                  rw [pow_succ]; field_simp [hk0.ne']
              _ ≤ ((q4Hi : ℝ) / ONE_D) * ((k : ℝ) * Real.log k * ((c.r4 : ℝ) / ONE_D) ^ k) :=
                  mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrat 2) (by positivity)) hq4) (by positivity)
        have h61_eq : (61 : ℝ) * ((c.invLa : ℝ) / ONE_D) = ((61 * c.invLa : ℕ) : ℝ) / ONE_D := by
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
        have hm1 : (61 : ℝ) * ((c.invLa : ℝ) / ONE_D) * Real.log 61 ≤
            (dyMulCe (61 * c.invLa) z2Log64Hi : ℝ) / ONE_D :=
          dyMulCe_sound (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 61)) (le_of_eq h61_eq)
            (le_trans (Real.log_le_log (by norm_num) (by norm_num)) z2_log64_sound)
        have hm : (61 : ℝ) * ((c.invLa : ℝ) / ONE_D) * Real.log 61 * ((c.r4 : ℝ) / ONE_D) ^ 61 ≤
            (dyMulCe (dyMulCe (61 * c.invLa) z2Log64Hi) (dyPowSqCe c.r4 61) : ℝ) / ONE_D :=
          dyMulCe_sound (by positivity) hm1 (dyPowSqCe_sound (by positivity) le_rfl 61)
        calc _ ≤ ((c.invLa : ℝ) / ONE_D) * ((61 * Real.log 61 * ((c.r4 : ℝ) / ONE_D) ^ 61) / (1 - (q4Hi : ℝ) / ONE_D)) :=
              mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_ofNat] using hsr) (by positivity)
          _ = (((61 : ℝ) * ((c.invLa : ℝ) / ONE_D) * Real.log 61 * ((c.r4 : ℝ) / ONE_D) ^ 61) * ONE_D) / ((ONE_D - q4Hi : ℕ) : ℝ) := by
              rw [show 1 - (q4Hi : ℝ) / ONE_D = ((ONE_D - q4Hi : ℕ) : ℝ) / ONE_D by
                rw [Nat.cast_sub p.base.hq4_lt.le, sub_div, div_self hO.ne']]
              field_simp [hO.ne', h1m.ne']
          _ ≤ ((dyMulCe (dyMulCe (61 * c.invLa) z2Log64Hi) (dyPowSqCe c.r4 61) * ONE_D : ℕ) : ℝ) / ((ONE_D - q4Hi : ℕ) : ℝ) / ONE_D := by
              rw [Nat.cast_mul, show (dyMulCe (dyMulCe (61 * c.invLa) z2Log64Hi) (dyPowSqCe c.r4 61) : ℝ) * ONE_D / ((ONE_D - q4Hi : ℕ) : ℝ) / ONE_D =
                (((dyMulCe (dyMulCe (61 * c.invLa) z2Log64Hi) (dyPowSqCe c.r4 61) : ℝ) / ONE_D) * ONE_D) / ((ONE_D - q4Hi : ℕ) : ℝ) by ring]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hO.le) h1m.le
          _ ≤ _ := dyDivCe_div_oneD (by have := p.base.hq4_lt; omega)
      rw [Nat.cast_add, Nat.cast_add, add_div, add_div]; linarith only [hdecomp, h1, h2, h3]
    calc _ ≤ (1 + xb) * ∑ n ∈ Icc 61 (d / 2), (n : ℝ) * (polyNorm (JErr n) x / lamInf x ^ n) := by
            rw [mul_sum]; refine sum_le_sum fun n _ => ?_
            rw [show (1 + xb) * ((n : ℝ) * (polyNorm (JErr n) x / lamInf x ^ n)) =
              (n : ℝ) * ((1 + xb) * (polyNorm (JErr n) x / lamInf x ^ n)) by ring]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hle_xb])
              (div_nonneg (polyNorm_nonneg _ (by linarith only [p.base.hx_gt1])) (by positivity))) (Nat.cast_nonneg _)
      _ ≤ (1 + xb) * (((snj1 + snj2 + snj3 : ℕ) : ℝ) / ONE_D) := mul_le_mul_of_nonneg_left hsnj (by linarith only [p.base.hxb_gt1])
      _ = (((c.xbP + c.xbQ) * (snj1 + snj2 + snj3) : ℕ) : ℝ) / (c.xbQ : ℝ) / ONE_D := by
          dsimp only [xb]; push_cast; field_simp [hO.ne', hxbQ_r.ne']; ring
      _ ≤ _ := dyDivCe_div_oneD p.base.hxbQ

private lemma z2_err_rbd_term {x : ℝ} {d m n kb : ℕ} (hx_gt1 : 1 < x) (hd : 230 ≤ d)
    (hn4 : 4 ≤ n) (hnh : n ≤ d / 2)
    (hkb : ∀ k, ((d - n : ℕ) : ℝ) ^ 3 * (|((RPoly (d - n)).coeff k : ℝ)| * x ^ k / lamInf x ^ (d - n)) ≤ (kb : ℝ) / (ONE_D : ℝ)) :
    (d : ℝ) ^ 2 * (n : ℝ) *
      ((∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
          ((PKernel n).coeff r : ℝ) * max ((RPoly (d - n)).coeff (m - r) : ℝ) 0) +
       |(((X - 1) * JErr n * RPoly (d - n)).coeff m : ℝ)|) * x ^ m / lamInf x ^ d ≤
    (((n : ℝ) * (x ^ ((n - 1) / 4 + 1) * (PKernel n).eval₂ (Rat.castHom ℝ) 1 / lamInf x ^ n) +
      (n : ℝ) * ((1 + x) * (polyNorm (JErr n) x / lamInf x ^ n))) *
        ((kb : ℝ) / (ONE_D : ℝ)) * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3) / 230 := by
  have hO := one_d_pos; have hlam := lamInf_pos x; have hx0 : 0 ≤ x := by linarith only [hx_gt1]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs0 : (0 : ℝ) < ((d - n : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - n by omega)
  have hlam_s : lamInf x ^ d = lamInf x ^ n * lamInf x ^ (d - n) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hM : ∀ k, |((RPoly (d - n)).coeff k : ℝ)| * x ^ k ≤ (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3) * lamInf x ^ (d - n) :=
    fun k => by have h := hkb k; rw [mul_div_assoc', div_le_iff₀ (pow_pos hlam _)] at h
                rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs0 3), mul_comm]; exact h
  have hA : (∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
        ((PKernel n).coeff r : ℝ) * max ((RPoly (d - n)).coeff (m - r) : ℝ) 0) * x ^ m / lamInf x ^ d ≤
      (x ^ ((n - 1) / 4 + 1) * (PKernel n).eval₂ (Rat.castHom ℝ) 1 / lamInf x ^ n) *
        (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3) := by
    rw [sum_mul, sum_div]
    calc _ ≤ ∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)), ((PKernel n).coeff r : ℝ) *
              (x ^ ((n - 1) / 4 + 1) / lamInf x ^ n * (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3)) :=
          sum_le_sum fun r hr => by
            rw [mem_range] at hr
            have hxr : x ^ r ≤ x ^ ((n - 1) / 4 + 1) := pow_le_pow_right₀ hx_gt1.le (by omega)
            have hxm : x ^ m = x ^ r * x ^ (m - r) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            have hm_le : max ((RPoly (d - n)).coeff (m - r) : ℝ) 0 * x ^ (m - r) / lamInf x ^ (d - n) ≤
                ((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3 :=
              (div_le_iff₀ (pow_pos hlam _)).2 (le_trans (mul_le_mul_of_nonneg_right
                (max_le (le_abs_self _) (abs_nonneg _)) (by positivity)) (hM (m - r)))
            rw [show ((PKernel n).coeff r : ℝ) * max ((RPoly (d - n)).coeff (m - r) : ℝ) 0 * x ^ m / lamInf x ^ d =
                  ((PKernel n).coeff r : ℝ) * (x ^ r / lamInf x ^ n *
                    (max ((RPoly (d - n)).coeff (m - r) : ℝ) 0 * x ^ (m - r) / lamInf x ^ (d - n))) by
                  rw [hlam_s, hxm]; field_simp [(pow_pos hlam _).ne']]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right hxr (by positivity))
              hm_le (by positivity) (by positivity)) (by exact_mod_cast PKernel_coeff_nonneg n r)
      _ = (∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)), ((PKernel n).coeff r : ℝ) * (1 : ℝ) ^ r) *
            (x ^ ((n - 1) / 4 + 1) / lamInf x ^ n * (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3)) := by
            rw [← sum_mul]; congr 1; exact sum_congr rfl fun _ _ => by simp
      _ ≤ _ := by
            rw [show x ^ ((n - 1) / 4 + 1) * (PKernel n).eval₂ (Rat.castHom ℝ) 1 / lamInf x ^ n *
              (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3) =
              (PKernel n).eval₂ (Rat.castHom ℝ) 1 * (x ^ ((n - 1) / 4 + 1) / lamInf x ^ n *
              (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3)) by ring]
            exact mul_le_mul_of_nonneg_right (sum_PKernel_le_eval n _ zero_le_one) (by positivity)
  have hC : |(((X - 1) * JErr n * RPoly (d - n)).coeff m : ℝ)| * x ^ m / lamInf x ^ d ≤
      ((1 + x) * (polyNorm (JErr n) x / lamInf x ^ n)) * (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3) := by
    have hab := abs_mul_coeff_mul_pow_le_peak (RPoly (d - n)) ((X - 1) * JErr n) hx0 hM m
    rw [mul_comm (RPoly (d - n)) ((X - 1) * JErr n)] at hab
    have hpn := le_trans (polyNorm_mul_le (X - 1) (JErr n) hx0) (by rw [polyNorm_X_sub_one hx0])
    rw [hlam_s]
    calc _ ≤ ((((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3) * lamInf x ^ (d - n) * ((1 + x) * polyNorm (JErr n) x)) /
              (lamInf x ^ n * lamInf x ^ (d - n)) :=
            div_le_div_of_nonneg_right (le_trans hab (mul_le_mul_of_nonneg_left hpn (by positivity))) (by positivity)
      _ = _ := by field_simp [(pow_pos hlam _).ne']
  calc _ = ((d : ℝ) ^ 2 * (n : ℝ)) * (((∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
            ((PKernel n).coeff r : ℝ) * max ((RPoly (d - n)).coeff (m - r) : ℝ) 0) * x ^ m / lamInf x ^ d) +
            |(((X - 1) * JErr n * RPoly (d - n)).coeff m : ℝ)| * x ^ m / lamInf x ^ d) := by ring
    _ ≤ ((d : ℝ) ^ 2 * (n : ℝ)) * ((x ^ ((n - 1) / 4 + 1) * (PKernel n).eval₂ (Rat.castHom ℝ) 1 / lamInf x ^ n) *
          (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3) +
          ((1 + x) * (polyNorm (JErr n) x / lamInf x ^ n)) * (((kb : ℝ) / ONE_D) / ((d - n : ℕ) : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hC) (by positivity)
    _ = (((n : ℝ) * (x ^ ((n - 1) / 4 + 1) * (PKernel n).eval₂ (Rat.castHom ℝ) 1 / lamInf x ^ n) +
          (n : ℝ) * ((1 + x) * (polyNorm (JErr n) x / lamInf x ^ n))) *
          ((kb : ℝ) / ONE_D) * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3) / (d : ℝ) := by field_simp [hd0.ne', hs0.ne']
    _ ≤ _ := div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg (add_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by positivity) (PKernel_eval₂_pos (by omega) zero_le_one).le) (by positivity)))
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (div_nonneg (polyNorm_nonneg _ hx0) (by positivity)))))
            (by positivity)) (by positivity))
          (by norm_num) (by exact_mod_cast hd)

private lemma z2_err_rbd {c : Z2Cert} {x : ℝ} {d m : ℕ}
    (p : Z2Prepared c x) (hle_xb : x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ)) (hd : 230 ≤ d) :
    ∑ n ∈ Icc 4 (d / 2), (d : ℝ) ^ 2 * (n : ℝ) *
      ((∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
          ((PKernel n).coeff r : ℝ) * max ((RPoly (d - n)).coeff (m - r) : ℝ) 0) +
       |(((X - 1) * JErr n * RPoly (d - n)).coeff m : ℝ)|) * x ^ m / lamInf x ^ d ≤
      (z2NumRbd c : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos; have hlam := lamInf_pos x
  have hx0 : 0 ≤ x := by linarith only [p.base.hx_gt1]
  have hxbQ_r : (0 : ℝ) < c.xbQ := by exact_mod_cast p.base.hxbQ
  set xb : ℝ := (c.xbP : ℝ) / (c.xbQ : ℝ)
  have hrbd_le : ∀ n : ℕ, 4 ≤ n → n ≤ 60 →
      (n : ℝ) * (x ^ ((n - 1) / 4 + 1) * (PKernel n).eval₂ (Rat.castHom ℝ) 1 / lamInf x ^ n) +
        (n : ℝ) * ((1 + x) * (polyNorm (JErr n) x / lamInf x ^ n)) ≤ (rbdTermNat c n : ℝ) / ONE_D := fun n hn4 hn60 => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold rbdTermNat; dsimp only; rw [Nat.cast_add, add_div]
    refine add_le_add ?_ ?_
    · have hp1 := PKernel_eval_one_le (n := n) (by omega)
      rw [Real.sqrt_mul (by have := Real.pi_pos; positivity : 0 ≤ 8 * Real.pi)] at hp1
      have hxb := dyPowSqCe_sound (by positivity) le_rfl (4 * ((n - 1) / 4 + 1) - n) (a := c.xbQ4)
      have hm := dyMulCe_sound (by positivity)
        (dyMulCe_sound (by positivity) hxb (p.base.hqmPow n hn60))
        (dyMulCe_sound (by positivity) z2_cp1_sound (isqNat_sound (by omega) hn60))
      calc _ ≤ (x ^ ((n - 1) / 4 + 1) * (2 * Real.exp 1) ^ n / lamInf x ^ n) *
                ((1 / Real.sqrt (8 * Real.pi)) * (Real.sqrt n)⁻¹) / (n : ℝ) := by
              refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp1 (by positivity)) (by positivity)) hn0.le) (le_of_eq ?_)
              field_simp [hn0.ne', (Real.sqrt_pos.2 hn0).ne',
                (Real.sqrt_pos.2 (show 0 < 8 * Real.pi by positivity)).ne', (pow_pos hlam n).ne']
        _ ≤ (((dyMulCe (dyMulCe (dyPowSqCe c.xbQ4 (4 * ((n - 1) / 4 + 1) - n)) (c.qmPowTab.getD n 0))
                (dyMulCe z2Cp1Hi (isqNat n)) : ℕ) : ℝ) / (n : ℝ)) / ONE_D := by
              rw [div_right_comm]; exact div_le_div_of_nonneg_right
                (le_trans (mul_le_mul (p.base.hx_tilt_qm n (by omega)) le_rfl (by positivity) (by positivity)) hm) hn0.le
        _ ≤ _ := dyDivCe_div_oneD (by omega)
    · calc _ ≤ (n : ℝ) * ((1 + xb) * ((c.jeTab.getD n 0 : ℝ) / ONE_D)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hle_xb]) (p.base.hjeTab n hn4 hn60)
                (div_nonneg (polyNorm_nonneg _ hx0) (by positivity)) (by linarith only [p.base.hxb_gt1])) hn0.le
        _ = ((n * (c.xbP + c.xbQ) * c.jeTab.getD n 0 : ℕ) : ℝ) / (c.xbQ : ℝ) / ONE_D := by
              dsimp only [xb]; push_cast; field_simp [hO.ne', hxbQ_r.ne']; ring
        _ ≤ _ := dyDivCe_div_oneD p.base.hxbQ
  have hpart : Icc 4 (d / 2) = ((Icc 4 20 ∪ Icc 21 57) ∪ Icc 58 60) ∪ Icc 61 (d / 2) := by
    ext n; simp only [mem_Icc, mem_union]; omega
  rw [hpart, sum_union (Finset.disjoint_left.2 fun n h1 h2 => by simp only [mem_union, mem_Icc] at h1 h2; omega),
      sum_union (Finset.disjoint_left.2 fun n h1 h2 => by simp only [mem_union, mem_Icc] at h1 h2; omega),
      sum_union (Finset.disjoint_left.2 fun n h1 h2 => by rw [mem_Icc] at h1 h2; omega)]
  let fRbd : ℕ → ℝ := fun n =>
    (n : ℝ) * (x ^ ((n - 1) / 4 + 1) * (PKernel n).eval₂ (Rat.castHom ℝ) 1 / lamInf x ^ n) +
    (n : ℝ) * ((1 + x) * (polyNorm (JErr n) x / lamInf x ^ n))
  have hS1 := sum_Icc_le_sumUpTo_div (a := 4) (b := 20)
    (f := fun n => fRbd n * ((c.kbT : ℝ) / ONE_D) * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3)
    (g := fun n => dyDivCe (dyMulCe (rbdTermNat c n) c.kbT * 230 ^ 3) ((230 - n) ^ 3)) (by omega) fun n h1 h2 => by
      have hdn : (0 : ℝ) < ((230 - n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 230 - n by omega)
      calc _ ≤ ((dyMulCe (rbdTermNat c n) c.kbT : ℝ) / ONE_D) * ((230 : ℝ) / ((230 - n : ℕ) : ℝ)) ^ 3 :=
              mul_le_mul (dyMulCe_sound (by positivity) (hrbd_le n h1 (by omega)) le_rfl)
                (pow_le_pow_left₀ (by positivity) (rat_mono_sub hd (by omega)) 3) (by positivity) (by positivity)
        _ = ((dyMulCe (rbdTermNat c n) c.kbT * 230 ^ 3 : ℕ) : ℝ) / (((230 - n) ^ 3 : ℕ) : ℝ) / ONE_D := by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hO.ne', hdn.ne']
        _ ≤ _ := dyDivCe_div_oneD (pow_pos (by omega) 3)
  have hS2 := sum_Icc_le_sumUpTo_div (a := 21) (b := 57)
    (f := fun n => fRbd n * ((c.kb3 : ℝ) / ONE_D) * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3)
    (g := fun n => dyDivCe (64 * dyMulCe (rbdTermNat c n) c.kb3) 27) (by omega) fun n h1 h2 => by
      have hr : (d : ℝ) / ((d - n : ℕ) : ℝ) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < d - n by omega)) (by norm_num)]
        exact_mod_cast (show d * 3 ≤ 4 * (d - n) by omega)
      calc _ ≤ ((dyMulCe (rbdTermNat c n) c.kb3 : ℝ) / ONE_D) * (64 / 27) :=
              mul_le_mul (dyMulCe_sound (by positivity) (hrbd_le n (by omega) (by omega)) le_rfl)
                (by have := pow_le_pow_left₀ (by positivity) hr 3; norm_num at this; exact this) (by positivity) (by positivity)
        _ = ((64 * dyMulCe (rbdTermNat c n) c.kb3 : ℕ) : ℝ) / ((27 : ℕ) : ℝ) / ONE_D := by
              rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]; ring
        _ ≤ _ := dyDivCe_div_oneD (b := 27) (by omega)
  have hS3 := sum_Icc_le_sumUpTo_div (a := 58) (b := 60)
    (f := fun n => fRbd n * ((c.kbH : ℝ) / ONE_D) * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3)
    (g := fun n => 8 * dyMulCe (rbdTermNat c n) c.kbH) (by omega) fun n h1 h2 => by
      have hr : (d : ℝ) / ((d - n : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by exact_mod_cast (show 0 < d - n by omega))]
        exact_mod_cast (show d ≤ 2 * (d - n) by omega)
      calc _ ≤ ((dyMulCe (rbdTermNat c n) c.kbH : ℝ) / ONE_D) * 8 :=
              mul_le_mul (dyMulCe_sound (by positivity) (hrbd_le n (by omega) h2) le_rfl)
                (by have := pow_le_pow_left₀ (by positivity) hr 3; norm_num at this; exact this) (by positivity) (by positivity)
        _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat]; ring
  let q4Hi := dyDivCe (62 * 62 * c.r4) (61 * 61)
  let snj1 := dyDivCe (dyMulCe (dyMulCe z2Sq2Hi c.cPhi) (dyMulCe z2Isq61 (dyPowSqCe c.r2 61)) * ONE_D) (61 * (ONE_D - c.r2))
  let snj2 := dyDivCe (dyMulCe (dyMulCe (2 * z2Sq3Hi) c.cPhi) (dyMulCe z2Isq61 (dyPowSqCe c.r3 61)) * ONE_D) (61 * (ONE_D - c.r3))
  let snj3 := dyDivCe (dyMulCe (dyMulCe (61 * c.invLa) z2Log64Hi) (dyPowSqCe c.r4 61) * ONE_D) (ONE_D - q4Hi)
  let tailP := dyDivCe (c.xbP * dyMulCe z2Cp1Hi (dyMulCe z2Isq61 (dyPowSqCe c.qm 61)) * ONE_D) (c.xbQ * 61 * (ONE_D - c.qm))
  let tailJ := dyDivCe ((c.xbP + c.xbQ) * (snj1 + snj2 + snj3)) c.xbQ
  have hT : ∑ n ∈ Icc 61 (d / 2), fRbd n ≤ ((tailP + tailJ : ℕ) : ℝ) / ONE_D := z2_err_rbd_tail p hle_xb (d := d)
  have hfnn : ∀ n, 61 ≤ n → 0 ≤ fRbd n := fun n hn =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (by positivity) (PKernel_eval₂_pos (by omega) zero_le_one).le) (by positivity)))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hx0]) (div_nonneg (polyNorm_nonneg _ hx0) (by positivity))))
  have hS4 : ∑ n ∈ Icc 61 (d / 2), fRbd n * ((c.kbH : ℝ) / ONE_D) * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3 ≤
      ((8 * dyMulCe c.kbH (tailP + tailJ) : ℕ) : ℝ) / ONE_D := by
    calc _ ≤ 8 * (((c.kbH : ℝ) / ONE_D) * ∑ n ∈ Icc 61 (d / 2), fRbd n) := by
            rw [mul_sum, mul_sum]; refine sum_le_sum fun n hn => ?_; rw [mem_Icc] at hn
            have hr : (d : ℝ) / ((d - n : ℕ) : ℝ) ≤ 2 := by
              rw [div_le_iff₀ (by exact_mod_cast (show 0 < d - n by omega))]
              exact_mod_cast (show d ≤ 2 * (d - n) by omega)
            have h3 : ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3 ≤ 8 := by
              have := pow_le_pow_left₀ (by positivity) hr 3; norm_num at this; exact this
            calc _ ≤ fRbd n * ((c.kbH : ℝ) / ONE_D) * 8 :=
                  mul_le_mul_of_nonneg_left h3 (mul_nonneg (hfnn n hn.1) (div_nonneg (Nat.cast_nonneg _) hO.le))
              _ = _ := by ring
      _ ≤ 8 * ((dyMulCe c.kbH (tailP + tailJ) : ℝ) / ONE_D) := mul_le_mul_of_nonneg_left
            (dyMulCe_sound (sum_nonneg fun n hn => hfnn n (mem_Icc.1 hn).1) le_rfl hT) (by norm_num)
      _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat]; ring
  have ht1 := sum_le_sum (s := Icc (4 : ℕ) 20) fun n hn =>
    z2_err_rbd_term (m := m) (n := n) p.base.hx_gt1 hd (mem_Icc.1 hn).1 (by have := (mem_Icc.1 hn).2; omega)
      (p.hkbT _ (by have := (mem_Icc.1 hn).2; omega))
  have ht2 := sum_le_sum (s := Icc (21 : ℕ) 57) fun n hn =>
    z2_err_rbd_term (m := m) (n := n) p.base.hx_gt1 hd (Nat.le_trans (by decide) (mem_Icc.1 hn).1)
      (by have := (mem_Icc.1 hn).2; omega) (p.hkb3 _ (by have := (mem_Icc.1 hn).2; omega))
  have ht3 := sum_le_sum (s := Icc (58 : ℕ) 60) fun n hn =>
    z2_err_rbd_term (m := m) (n := n) p.base.hx_gt1 hd (Nat.le_trans (by decide) (mem_Icc.1 hn).1)
      (by have := (mem_Icc.1 hn).2; omega) (p.hkbH _ (by have := (mem_Icc.1 hn).2; omega))
  have ht4 := sum_le_sum (s := Icc (61 : ℕ) (d / 2)) fun n hn =>
    z2_err_rbd_term (m := m) (n := n) p.base.hx_gt1 hd (Nat.le_trans (by decide) (mem_Icc.1 hn).1)
      (mem_Icc.1 hn).2 (p.hkbH _ (by have := (mem_Icc.1 hn).2; omega))
  rw [show ∀ (s : Finset ℕ) (kb : ℕ), ∑ n ∈ s, (fRbd n * ((kb : ℝ) / ONE_D) * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3) / 230 =
    (∑ n ∈ s, fRbd n * ((kb : ℝ) / ONE_D) * ((d : ℝ) / ((d - n : ℕ) : ℝ)) ^ 3) / 230 from fun _ _ => (sum_div _ _ _).symm] at ht1 ht2 ht3 ht4
  unfold z2NumRbd; dsimp only
  refine le_trans (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ?_
  rw [← add_div, ← add_div, ← add_div]
  refine le_trans (div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add hS1 hS2) hS3) hS4) (by norm_num : (0 : ℝ) ≤ 230)) ?_
  rw [← add_div, ← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, div_right_comm]
  exact dyDivCe_div_oneD (b := 230) (by omega)

private lemma z2_err_ret_pk {n : ℕ} (hn116 : 116 ≤ n) (r : ℕ) :
    ((PKernel n).coeff r : ℝ) ≤
      ((dyMulCe z2Cup1Hi z2Cp1Hi : ℝ) / (ONE_D : ℝ)) * (2 * Real.exp 1) ^ n / (n : ℝ) ^ 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpi8 : 0 < 8 * Real.pi := by have := Real.pi_pos; positivity
  have hp1 := PKernel_eval_one_le (n := n) (by omega)
  rw [Real.sqrt_mul hpi8.le] at hp1
  have hsqn := Real.sq_sqrt hn0.le
  have hmul : ((z2Cup1Hi : ℝ) / ONE_D) * (1 / Real.sqrt (8 * Real.pi)) ≤
      (dyMulCe z2Cup1Hi z2Cp1Hi : ℝ) / ONE_D :=
    dyMulCe_sound (by positivity) le_rfl z2_cp1_sound
  calc ((PKernel n).coeff r : ℝ)
      ≤ (((z2Cup1Hi : ℝ) / ONE_D) / Real.sqrt n) *
          ((2 * Real.exp 1) ^ n / ((n : ℝ) ^ 2 * (Real.sqrt (8 * Real.pi) * Real.sqrt n))) :=
          le_trans (z2_cup1_peak hn116 r) (mul_le_mul_of_nonneg_left hp1 (by positivity))
    _ = (((z2Cup1Hi : ℝ) / ONE_D) * (1 / Real.sqrt (8 * Real.pi))) * (2 * Real.exp 1) ^ n /
          ((n : ℝ) ^ 2 * (Real.sqrt n) ^ 2) := by
          field_simp [hn0.ne', (Real.sqrt_pos.2 hn0).ne', (Real.sqrt_pos.2 hpi8).ne']
    _ = (((z2Cup1Hi : ℝ) / ONE_D) * (1 / Real.sqrt (8 * Real.pi))) * (2 * Real.exp 1) ^ n / (n : ℝ) ^ 3 := by
          rw [hsqn, ← pow_succ]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (by positivity)) (by positivity)

private lemma z2_err_ret_term_A {K d m n s : ℕ} {x xb invX qmR hRec : ℝ}
    (hx_gt1 : 1 < x) (hn116 : 116 ≤ n) (hns : n + s = d) (hd2n : ((d : ℝ) / (n : ℝ)) ^ 2 ≤ 4)
    (hxb_nn : 0 ≤ xb) (hqm_nn : 0 ≤ qmR)
    (hinv_x : (1 + x)⁻¹ ≤ invX) (hinv_nn : 0 ≤ invX)
    (hr_s : (1 + x) * polyNorm (RPoly s) x / lamInf x ^ s ≤ hRec)
    (htilt : x ^ ((n - 1) / 4 + 1) * (2 * Real.exp 1) ^ n / lamInf x ^ n ≤ xb * qmR ^ n)
    (hpk_r : ∀ r, ((PKernel n).coeff r : ℝ) ≤ ((K : ℝ) / (ONE_D : ℝ)) * (2 * Real.exp 1) ^ n / (n : ℝ) ^ 3) :
    (d : ℝ) ^ 2 * (n : ℝ) * (∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
      ((PKernel n).coeff r : ℝ) * max ((RPoly s).coeff (m - r) : ℝ) 0) * x ^ m / lamInf x ^ d ≤
    (4 * xb * invX * ((K : ℝ) / (ONE_D : ℝ))) * (hRec * qmR ^ n) := by
  have hO := one_d_pos; have hlam := lamInf_pos x; have hx0 : 0 ≤ x := by linarith only [hx_gt1]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam_s : lamInf x ^ d = lamInf x ^ n * lamInf x ^ s := by rw [← pow_add, hns]
  have hsr : (∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
        ((PKernel n).coeff r : ℝ) * max ((RPoly s).coeff (m - r) : ℝ) 0) * x ^ m ≤
      (((K : ℝ) / ONE_D) * (2 * Real.exp 1) ^ n / (n : ℝ) ^ 3 * x ^ ((n - 1) / 4 + 1)) *
        polyNorm (RPoly s) x := by
    rw [sum_mul]
    calc _ ≤ ∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
              (((K : ℝ) / ONE_D) * (2 * Real.exp 1) ^ n / (n : ℝ) ^ 3 * x ^ ((n - 1) / 4 + 1)) *
                (|((RPoly s).coeff (m - r) : ℝ)| * x ^ (m - r)) := sum_le_sum fun r hr => by
            rw [mem_range] at hr
            rw [show ((PKernel n).coeff r : ℝ) * max ((RPoly s).coeff (m - r) : ℝ) 0 * x ^ m =
                  (((PKernel n).coeff r : ℝ) * x ^ r) * (max ((RPoly s).coeff (m - r) : ℝ) 0 * x ^ (m - r)) by
                  rw [show x ^ m = x ^ r * x ^ (m - r) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]; ring]
            exact mul_le_mul (mul_le_mul (hpk_r r) (pow_le_pow_right₀ hx_gt1.le (by omega)) (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (by positivity)) (by positivity) (by positivity)
      _ = _ * ∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)), |((RPoly s).coeff (m - r) : ℝ)| * x ^ (m - r) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_abs_rev_le_polyNorm _ m _ hx0 (min_le_left _ _)) (by positivity)
  have hpn_s : polyNorm (RPoly s) x / lamInf x ^ s ≤ invX * hRec := by
    rw [show polyNorm (RPoly s) x / lamInf x ^ s = (1 + x)⁻¹ * ((1 + x) * polyNorm (RPoly s) x / lamInf x ^ s) by
      field_simp [show 1 + x ≠ 0 by linarith only [hx_gt1]]]
    exact mul_le_mul hinv_x hr_s (div_nonneg (mul_nonneg (by linarith only [hx_gt1]) (polyNorm_nonneg _ hx0)) (by positivity)) hinv_nn
  calc _ = ((d : ℝ) ^ 2 * (n : ℝ)) * ((∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
            ((PKernel n).coeff r : ℝ) * max ((RPoly s).coeff (m - r) : ℝ) 0) * x ^ m) / (lamInf x ^ n * lamInf x ^ s) := by
          rw [hlam_s]; ring
    _ ≤ ((d : ℝ) / (n : ℝ)) ^ 2 * ((K : ℝ) / ONE_D) *
          (x ^ ((n - 1) / 4 + 1) * (2 * Real.exp 1) ^ n / lamInf x ^ n) * (polyNorm (RPoly s) x / lamInf x ^ s) := by
          refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsr (by positivity)) (by positivity)) (le_of_eq ?_)
          field_simp [hn0.ne', (pow_pos hlam _).ne']
    _ ≤ 4 * ((K : ℝ) / ONE_D) * (xb * qmR ^ n) * (invX * hRec) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hd2n (by positivity))
            htilt (by positivity) (by positivity)) hpn_s
            (div_nonneg (polyNorm_nonneg _ hx0) (by positivity)) (by positivity)
    _ = _ := by ring

private lemma z2_err_ret_term_C {d m n s : ℕ} {x hRec : ℝ}
    (hx_gt1 : 1 < x) (hn1 : 1 ≤ n) (hns : n + s = d)
    (hr_s : (1 + x) * polyNorm (RPoly s) x / lamInf x ^ s ≤ hRec) :
    (d : ℝ) ^ 2 * (n : ℝ) * |(((X - 1) * JErr n * RPoly s).coeff m : ℝ)| * x ^ m / lamInf x ^ d ≤
    ((n : ℝ) ^ 3 * (polyNorm (JErr n) x / lamInf x ^ n)) * (hRec * ((d : ℝ) / (n : ℝ)) ^ 2) := by
  have hlam := lamInf_pos x; have hx0 : 0 ≤ x := by linarith only [hx_gt1]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hab : |(((X - 1) * JErr n * RPoly s).coeff m : ℝ)| * x ^ m ≤
      polyNorm (JErr n) x * ((1 + x) * polyNorm (RPoly s) x) :=
    le_trans (abs_coeff_mul_pow_le_polyNorm _ hx0 m) (le_trans (polyNorm_mul_le _ _ hx0) (by
      have := mul_le_mul_of_nonneg_right (polyNorm_mul_le (X - 1) (JErr n) hx0) (polyNorm_nonneg (RPoly s) hx0)
      rw [polyNorm_X_sub_one hx0] at this; linarith only [this]))
  have hlam_s : lamInf x ^ d = lamInf x ^ n * lamInf x ^ s := by rw [← pow_add, hns]
  calc _ = ((d : ℝ) ^ 2 * (n : ℝ)) * (|(((X - 1) * JErr n * RPoly s).coeff m : ℝ)| * x ^ m) / (lamInf x ^ n * lamInf x ^ s) := by
          rw [hlam_s]; ring
    _ ≤ ((n : ℝ) ^ 3 * (polyNorm (JErr n) x / lamInf x ^ n)) *
          (((1 + x) * polyNorm (RPoly s) x / lamInf x ^ s) * ((d : ℝ) / (n : ℝ)) ^ 2) := by
          refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by positivity)) (by positivity)) (le_of_eq ?_)
          field_simp [hn0.ne', (pow_pos hlam _).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_s (by positivity))
          (mul_nonneg (by positivity) (div_nonneg (polyNorm_nonneg _ hx0) (by positivity)))

private lemma z2_err_ret_term {c : Z2Cert} {x : ℝ} {d m s : ℕ}
    (p : Z2Prepared c x) (hxa_le : (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ x)
    (hd : 230 ≤ d) (hs1 : 1 ≤ s) (hsh : s ≤ (d - 1) / 2) :
    (d : ℝ) ^ 2 * ((d - s : ℕ) : ℝ) *
      ((∑ r ∈ range (min (m + 1) ((d - s - 1) / 4 + 2)),
          ((PKernel (d - s)).coeff r : ℝ) * max ((RPoly s).coeff (m - r) : ℝ) 0) +
       |(((X - 1) * JErr (d - s) * RPoly s).coeff m : ℝ)|) * x ^ m / lamInf x ^ d ≤
    (4 * ((c.xbP : ℝ) / (c.xbQ : ℝ)) * ((c.xaQ : ℝ) / ((c.xaP + c.xaQ : ℕ) : ℝ)) * ((dyMulCe z2Cup1Hi z2Cp1Hi : ℝ) / (ONE_D : ℝ))) *
        (expRec (z2VR c) s * ((c.qm : ℝ) / (ONE_D : ℝ)) ^ (d - s)) +
    (((d - s : ℕ) : ℝ) ^ 3 * (polyNorm (JErr (d - s)) x / lamInf x ^ (d - s))) *
        (expRec (z2VR c) s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2) := by
  have hxaQ_r : (0 : ℝ) < c.xaQ := by exact_mod_cast p.base.hxaQ
  have hn116 : 116 ≤ d - s := by omega
  have hn0 : (0 : ℝ) < ((d - s : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - s by omega)
  have hd2n : ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2 ≤ 4 := by
    have hle2 : (d : ℝ) / ((d - s : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hn0).2 (by exact_mod_cast (show d ≤ 2 * (d - s) by omega))
    nlinarith only [hle2, show 0 ≤ (d : ℝ) / ((d - s : ℕ) : ℝ) by positivity]
  have hinv_x : (1 + x)⁻¹ ≤ (c.xaQ : ℝ) / ((c.xaP + c.xaQ : ℕ) : ℝ) := by
    rw [show (c.xaQ : ℝ) / ((c.xaP + c.xaQ : ℕ) : ℝ) = (1 + (c.xaP : ℝ) / (c.xaQ : ℝ))⁻¹ by
      rw [Nat.cast_add]; field_simp [hxaQ_r.ne']; ring]
    exact inv_anti₀ (by linarith only [p.base.hxa_gt1]) (by linarith only [hxa_le])
  rw [mul_add, add_mul, add_div]
  exact add_le_add
    (z2_err_ret_term_A (K := dyMulCe z2Cup1Hi z2Cp1Hi) (m := m) p.base.hx_gt1 hn116 (by omega) hd2n
      (by positivity) (by positivity) hinv_x (by positivity) (p.hr_maj s hs1)
      (p.base.hx_tilt_qm_xb (d - s) (by omega)) (z2_err_ret_pk hn116))
    (z2_err_ret_term_C (m := m) p.base.hx_gt1 (by omega) (by omega) (p.hr_maj s hs1))

private lemma z2_err_ret {c : Z2Cert} {x : ℝ} {d m : ℕ}
    (p : Z2Prepared c x) (hxa_le : (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ x) (hd : 230 ≤ d) :
    ∑ n ∈ Icc (d / 2 + 1) (d - 1), (d : ℝ) ^ 2 * (n : ℝ) *
      ((∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
          ((PKernel n).coeff r : ℝ) * max ((RPoly (d - n)).coeff (m - r) : ℝ) 0) +
       |(((X - 1) * JErr n * RPoly (d - n)).coeff m : ℝ)|) * x ^ m / lamInf x ^ d ≤
      (z2NumRet c : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  set xb : ℝ := (c.xbP : ℝ) / (c.xbQ : ℝ)
  have hbij : ∀ f : ℕ → ℝ, ∑ n ∈ Icc (d / 2 + 1) (d - 1), f n = ∑ s ∈ Icc 1 ((d - 1) / 2), f (d - s) := fun f =>
    sum_bij (fun n _ => d - n) (fun n hn => mem_Icc.2 (by rw [mem_Icc] at hn; omega))
      (fun _ h1 _ h2 h => by rw [mem_Icc] at h1 h2; omega)
      (fun s hs => ⟨d - s, mem_Icc.2 (by rw [mem_Icc] at hs; omega), by rw [mem_Icc] at hs; omega⟩)
      (fun n hn => by rw [mem_Icc] at hn; rw [Nat.sub_sub_self (by omega)])
  rw [hbij]
  refine le_trans (le_of_eq (sum_congr rfl fun s hs => by rw [show d - (d - s) = s by rw [mem_Icc] at hs; omega])) ?_
  have hsp : Icc 1 ((d - 1) / 2) = Icc 1 20 ∪ Icc 21 ((d - 1) / 2) := by ext s; simp only [mem_Icc, mem_union]; omega
  have hdj : Disjoint (Icc 1 20) (Icc 21 ((d - 1) / 2)) :=
    Finset.disjoint_left.2 fun s h1 h2 => by rw [mem_Icc] at h1 h2; omega
  refine le_trans (sum_le_sum fun s hs => z2_err_ret_term (m := m) p hxa_le hd (mem_Icc.1 hs).1 (mem_Icc.1 hs).2) ?_
  rw [sum_add_distrib, ← mul_sum]
  let retPsum := sumUpTo (fun s => dyMulCe (c.hHiTab.getD s 0) (dyPowSqCe c.qm (230 - s))) 20 +
    dyMulCe (z2Hrem c) (dyPowSqCe c.qm 116)
  have hret_eq : (z2NumRet c : ℝ) / ONE_D =
      (dyDivCe (4 * c.xbP * c.xaQ * dyMulCe (dyMulCe z2Cup1Hi z2Cp1Hi) retPsum) (c.xbQ * (c.xaP + c.xaQ)) : ℝ) / ONE_D +
      ((dyMulCe (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 210 15 z2Log256Hi)
          (sumUpTo (fun s => dyDivCe (c.hHiTab.getD s 0 * 230 * 230) ((230 - s) * (230 - s))) 20) +
        4 * dyMulCe (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 116 11 z2Log256Hi) (z2Hrem c) : ℕ) : ℝ) / ONE_D := by
    unfold z2NumRet; rw [Nat.cast_add, add_div]
  rw [hret_eq]
  refine add_le_add ?_ ?_
  · have hqm1 : (c.qm : ℝ) / ONE_D ≤ 1 := ((div_le_one hO).2 (by exact_mod_cast p.base.hqm_lt.le))
    have hsbq : ∑ s ∈ Icc 1 ((d - 1) / 2), expRec (z2VR c) s * ((c.qm : ℝ) / ONE_D) ^ (d - s) ≤
        (retPsum : ℝ) / ONE_D := by
      rw [hsp, sum_union hdj]; dsimp only [retPsum]; rw [Nat.cast_add, add_div]
      refine add_le_add (sum_Icc1_le_sumUpTo_div fun s h1 h2 => dyMulCe_sound (by positivity) (p.hh_hi s (by omega))
        (le_trans (pow_le_pow_of_le_one (by positivity) hqm1 (by omega)) (dyPowSqCe_sound (by positivity) le_rfl _))) ?_
      calc _ ≤ (∑ s ∈ Icc 21 ((d - 1) / 2), expRec (z2VR c) s) * ((c.qm : ℝ) / ONE_D) ^ 116 := by
              rw [sum_mul]; refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by positivity) hqm1 (by rw [mem_Icc] at hs; omega)) (expRec_nonneg p.hv_nn s)
        _ ≤ _ := dyMulCe_sound (by positivity) (p.hh_rem _) (dyPowSqCe_sound (by positivity) le_rfl 116)
    calc _ ≤ 4 * xb * ((c.xaQ : ℝ) / ((c.xaP + c.xaQ : ℕ) : ℝ)) *
              ((dyMulCe (dyMulCe z2Cup1Hi z2Cp1Hi) retPsum : ℝ) / ONE_D) := by
              rw [mul_assoc (4 * xb * _)]
              exact mul_le_mul_of_nonneg_left (dyMulCe_sound (sum_nonneg fun s _ =>
                mul_nonneg (expRec_nonneg p.hv_nn s) (by positivity)) le_rfl hsbq) (by positivity)
      _ = ((4 * c.xbP * c.xaQ * dyMulCe (dyMulCe z2Cup1Hi z2Cp1Hi) retPsum : ℕ) : ℝ) /
            ((c.xbQ * (c.xaP + c.xaQ) : ℕ) : ℝ) / ONE_D := by
            dsimp only [xb]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
      _ ≤ _ := dyDivCe_div_oneD (Nat.mul_pos p.base.hxbQ (by have := p.base.hxaP; omega))
  · rw [hsp, sum_union hdj, Nat.cast_add, add_div]
    refine add_le_add ?_ ?_
    · have hhsm := sum_Icc1_le_sumUpTo_div (b := 20)
        (f := fun s => expRec (z2VR c) s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2)
        (g := fun s => dyDivCe (c.hHiTab.getD s 0 * 230 * 230) ((230 - s) * (230 - s))) fun s h1 h2 => by
          have hds : (0 : ℝ) < ((230 - s : ℕ) : ℝ) := by exact_mod_cast (show 0 < 230 - s by omega)
          calc _ ≤ ((c.hHiTab.getD s 0 : ℝ) / ONE_D) * ((230 : ℝ) / ((230 - s : ℕ) : ℝ)) ^ 2 :=
                  mul_le_mul (p.hh_hi s (by omega)) (pow_le_pow_left₀ (by positivity) (rat_mono_sub hd (by omega)) 2)
                    (by positivity) (by positivity)
            _ = ((c.hHiTab.getD s 0 * 230 * 230 : ℕ) : ℝ) / (((230 - s) * (230 - s) : ℕ) : ℝ) / ONE_D := by
                  push_cast; field_simp [hO.ne', hds.ne']
            _ ≤ _ := dyDivCe_div_oneD (Nat.mul_pos (by omega) (by omega))
      calc _ ≤ ((jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 210 15 z2Log256Hi : ℝ) / ONE_D) *
                ∑ s ∈ Icc 1 20, expRec (z2VR c) s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2 := by
              rw [mul_sum]; refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_right
                (p.hjm210 (d - s) (by rw [mem_Icc] at hs; omega)) (mul_nonneg (expRec_nonneg p.hv_nn s) (by positivity))
        _ ≤ _ := dyMulCe_sound (sum_nonneg fun s _ => mul_nonneg (expRec_nonneg p.hv_nn s) (by positivity)) le_rfl hhsm
    · calc _ ≤ 4 * (((jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 116 11 z2Log256Hi : ℝ) / ONE_D) *
                ∑ s ∈ Icc 21 ((d - 1) / 2), expRec (z2VR c) s) := by
              rw [mul_sum, mul_sum]; refine sum_le_sum fun s hs => ?_; rw [mem_Icc] at hs
              have h2 : ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2 ≤ 4 := by
                have : (d : ℝ) / ((d - s : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ (by exact_mod_cast (show 0 < d - s by omega))).2
                  (by exact_mod_cast (show d ≤ 2 * (d - s) by omega))
                nlinarith only [this, show 0 ≤ (d : ℝ) / ((d - s : ℕ) : ℝ) by positivity]
              calc _ ≤ ((jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 116 11 z2Log256Hi : ℝ) / ONE_D) * (expRec (z2VR c) s * 4) :=
                    mul_le_mul (p.hjm116 (d - s) (by omega)) (mul_le_mul_of_nonneg_left h2 (expRec_nonneg p.hv_nn s))
                      (mul_nonneg (expRec_nonneg p.hv_nn s) (by positivity)) (by positivity)
                _ = _ := by ring
        _ ≤ ((4 * dyMulCe (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 116 11 z2Log256Hi) (z2Hrem c) : ℕ) : ℝ) / ONE_D := by
              rw [Nat.cast_mul, mul_div_assoc]
              exact mul_le_mul_of_nonneg_left (dyMulCe_sound (sum_nonneg fun s _ => expRec_nonneg p.hv_nn s) le_rfl (p.hh_rem _)) (by norm_num)

private lemma z2_err_ra1_and_mid {c : Z2Cert} {x : ℝ} {d m : ℕ}
    (p : Z2Prepared c x) (hxa_le : (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ x) (hle_xb : x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ))
    (hcup58 : ∀ n, 58 ≤ n → ∀ r, ((PKernel n).coeff r : ℝ) * x ^ r ≤
      (((c.cup58 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hcup115 : ∀ n, 115 ≤ n → ∀ r, ((PKernel n).coeff r : ℝ) * x ^ r ≤
      (((c.cup115 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hcup170 : ∀ n, 170 ≤ n → ∀ r, ((PKernel n).coeff r : ℝ) * x ^ r ≤
      (((c.cup170 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hd : 230 ≤ d) :
    ∑ n ∈ Icc (d / 2 + 1) (d - 1), (d : ℝ) ^ 2 * (n : ℝ) *
      (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) *
        max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d ≤
      (z2NumRa1 c : ℝ) / (ONE_D : ℝ) + (z2NumRmid c : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos; have hlam := lamInf_pos x; have hx0 : 0 ≤ x := by linarith only [p.base.hx_gt1]
  have hxpos : 0 < x := by linarith only [p.base.hx_gt1]
  have hxaP_r : (0 : ℝ) < c.xaP := by exact_mod_cast p.base.hxaP
  have hxaQ_r : (0 : ℝ) < c.xaQ := by exact_mod_cast p.base.hxaQ
  have hxbQ_r : (0 : ℝ) < c.xbQ := by exact_mod_cast p.base.hxbQ
  set xb : ℝ := (c.xbP : ℝ) / (c.xbQ : ℝ)
  have hpk_pk : ∀ {n cup : ℕ}, 1 ≤ n →
      (∀ r, ((PKernel n).coeff r : ℝ) * x ^ r ≤ (((cup : ℝ) / ONE_D) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x) →
      ∀ r, ((PKernel n).coeff r : ℝ) * x ^ r / lamInf x ^ n ≤
        (((cup : ℝ) / ONE_D) * ((c.cPhi : ℝ) / ONE_D)) / (n : ℝ) ^ 3 := fun {n cup} hn hc r => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsqn := Real.sq_sqrt hn0.le
    calc _ ≤ (((cup : ℝ) / ONE_D) / Real.sqrt n) * ((PKernel n).eval₂ (Rat.castHom ℝ) x / lamInf x ^ n) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hc r) (pow_pos hlam n).le
      _ ≤ (((cup : ℝ) / ONE_D) / Real.sqrt n) * (((c.cPhi : ℝ) / ONE_D) / ((n : ℝ) ^ 2 * Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left (p.base.hpk_lam n hn) (by positivity)
      _ = _ := by field_simp [hn0.ne', (Real.sqrt_pos.2 hn0).ne']; ring_nf; rw [hsqn]
  have hbij : ∑ n ∈ Icc (d / 2 + 1) (d - 1), (d : ℝ) ^ 2 * (n : ℝ) *
        (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d =
      ∑ s ∈ Icc 1 ((d - 1) / 2), (d : ℝ) ^ 2 * ((d - s : ℕ) : ℝ) *
        (∑ r ∈ Icc 1 m, ((PKernel (d - s)).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d :=
    sum_bij (fun n _ => d - n) (fun n hn => mem_Icc.2 (by rw [mem_Icc] at hn; omega))
      (fun _ h1 _ h2 h => by rw [mem_Icc] at h1 h2; omega)
      (fun s hs => ⟨d - s, mem_Icc.2 (by rw [mem_Icc] at hs; omega), by rw [mem_Icc] at hs; omega⟩)
      (fun n hn => by rw [mem_Icc] at hn; rw [Nat.sub_sub_self (by omega)])
  rw [hbij]
  have hsplit_r : ∀ s ∈ Icc 1 ((d - 1) / 2),
      ∑ r ∈ Icc 1 m, ((PKernel (d - s)).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0 =
        (if 7 ≤ s ∧ s ≤ m + 1 then ((PKernel (d - s)).coeff (m + 1 - s) : ℝ) * max (-((RPoly s).coeff (s - 2) : ℝ)) 0 else 0) +
        (if 230 ≤ s then ∑ r ∈ (Icc 1 m).filter (fun r => m - r ≠ s - 2),
          ((PKernel (d - s)).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0 else 0) := fun s hs => by
    rw [mem_Icc] at hs
    have hsp := (sum_filter_add_sum_filter_not (Icc 1 m) (fun r => m - r = s - 2)
      (fun r => ((PKernel (d - s)).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0)).symm
    rw [hsp]; congr 1
    · split_ifs with h7
      · have hsing : (Icc 1 m).filter (fun r => m - r = s - 2) = {m + 2 - s} := by
          ext r; simp only [mem_filter, mem_Icc, mem_singleton]; omega
        rw [hsing, sum_singleton, show m + 2 - s - 1 = m + 1 - s by omega, show m - (m + 2 - s) = s - 2 by omega]
      · refine sum_eq_zero fun r hr => ?_; rw [mem_filter, mem_Icc] at hr
        have hs6 : s ≤ 6 := by omega
        rw [max_eq_right (by linarith [RPoly_small_nonneg hs.1 hs6 (m - r)]), mul_zero]
    · split_ifs with h230
      · rfl
      · refine sum_eq_zero fun r hr => ?_; rw [mem_filter, mem_Icc] at hr
        have hnn : (0 : ℝ) ≤ ((RPoly s).coeff (m - r) : ℝ) := by
          by_cases hs6 : s ≤ 6
          · exact RPoly_small_nonneg hs.1 hs6 _
          · suffices h : (0 : ℚ) ≤ (RPoly s).coeff (m - r) by exact_mod_cast h
            rw [RPoly_coeff]; split_ifs with hlt
            · exact ((finite_cert_d4_to_229 s (by omega) (by omega)).1 (s - 1 - (m - r)) (by omega) (by omega)).le
            · exact le_rfl
        rw [max_eq_right (by linarith), mul_zero]
  rw [sum_congr rfl fun s hs => by rw [hsplit_r s hs, mul_add, add_mul, add_div], sum_add_distrib]
  refine add_le_add ?_ ?_
  · -- Piece 4: numRa1
    have ha1_term : ∀ {s cup : ℕ}, 7 ≤ s → s ≤ (d - 1) / 2 →
        (∀ r, ((PKernel (d - s)).coeff r : ℝ) * x ^ r ≤ (((cup : ℝ) / ONE_D) / Real.sqrt (d - s : ℕ)) * (PKernel (d - s)).eval₂ (Rat.castHom ℝ) x) →
        (d : ℝ) ^ 2 * ((d - s : ℕ) : ℝ) *
          (if 7 ≤ s ∧ s ≤ m + 1 then ((PKernel (d - s)).coeff (m + 1 - s) : ℝ) * max (-((RPoly s).coeff (s - 2) : ℝ)) 0 else 0) *
          x ^ m / lamInf x ^ d ≤
        ((c.xaQ : ℝ) / (c.xaP : ℝ)) * ((c.cPhi : ℝ) / ONE_D) * (((cup : ℝ) / ONE_D) *
          (((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2)) := fun {s cup} hs7 hsh hcu => by
      split_ifs with hcond
      · set n := d - s
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hlam_s : lamInf x ^ d = lamInf x ^ n * lamInf x ^ s := by rw [← pow_add, show n + s = d by dsimp only [n]; omega]
        have hmax : max (-((RPoly s).coeff (s - 2) : ℝ)) 0 ≤ ((s - 1 : ℕ) : ℝ) := by
          refine max_le ?_ (Nat.cast_nonneg _)
          rw [RPoly_coeff]; simp only [show s - 2 < s by omega, ↓reduceIte, show s - 1 - (s - 2) = 1 by omega]
          exact neg_a_coeff_one_le (by omega)
        have hinvx : x⁻¹ ≤ (c.xaQ : ℝ) / (c.xaP : ℝ) := by
          rw [← inv_div]; exact inv_anti₀ (div_pos hxaP_r hxaQ_r) hxa_le
        have hpk := hpk_pk (n := n) (cup := cup) (by omega) hcu (m + 1 - s)
        rw [show (d : ℝ) ^ 2 * (n : ℝ) * (((PKernel n).coeff (m + 1 - s) : ℝ) * max (-((RPoly s).coeff (s - 2) : ℝ)) 0) * x ^ m / lamInf x ^ d =
              x⁻¹ * ((((PKernel n).coeff (m + 1 - s) : ℝ) * x ^ (m + 1 - s) / lamInf x ^ n) * (n : ℝ) ^ 3) *
                (max (-((RPoly s).coeff (s - 2) : ℝ)) 0 * (x / lamInf x) ^ s * ((d : ℝ) / (n : ℝ)) ^ 2) by
              rw [hlam_s, div_pow, show x ^ m = x⁻¹ * (x ^ (m + 1 - s) * x ^ s) by
                rw [← pow_add, show m + 1 - s + s = m + 1 by omega, pow_succ', inv_mul_cancel_left₀ hxpos.ne']]
              field_simp [hxpos.ne', hn0.ne', (pow_pos hlam _).ne']]
        have hpk3 : ((PKernel n).coeff (m + 1 - s) : ℝ) * x ^ (m + 1 - s) / lamInf x ^ n * (n : ℝ) ^ 3 ≤
            ((cup : ℝ) / ONE_D) * ((c.cPhi : ℝ) / ONE_D) := by
          have := mul_le_mul_of_nonneg_right hpk (pow_pos hn0 3).le
          rwa [div_mul_cancel₀ _ (pow_pos hn0 3).ne'] at this
        have hpk3_nn : 0 ≤ ((PKernel n).coeff (m + 1 - s) : ℝ) * x ^ (m + 1 - s) / lamInf x ^ n * (n : ℝ) ^ 3 :=
          mul_nonneg (div_nonneg (mul_nonneg (by exact_mod_cast PKernel_coeff_nonneg n (m + 1 - s)) (by positivity)) (by positivity)) (by positivity)
        calc _ ≤ ((c.xaQ : ℝ) / (c.xaP : ℝ)) * (((cup : ℝ) / ONE_D) * ((c.cPhi : ℝ) / ONE_D)) *
                  (((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / (n : ℝ)) ^ 2) :=
                mul_le_mul (mul_le_mul hinvx hpk3 hpk3_nn (by positivity))
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax (by positivity)) (by positivity))
                  (by positivity) (by positivity)
          _ = _ := by ring
      · simp only [mul_zero, zero_mul, zero_div]; positivity
    have hdrop : ∑ s ∈ Icc 1 ((d - 1) / 2), (d : ℝ) ^ 2 * ((d - s : ℕ) : ℝ) *
          (if 7 ≤ s ∧ s ≤ m + 1 then ((PKernel (d - s)).coeff (m + 1 - s) : ℝ) * max (-((RPoly s).coeff (s - 2) : ℝ)) 0 else 0) *
          x ^ m / lamInf x ^ d =
        ∑ s ∈ Icc 7 ((d - 1) / 2), (d : ℝ) ^ 2 * ((d - s : ℕ) : ℝ) *
          (if 7 ≤ s ∧ s ≤ m + 1 then ((PKernel (d - s)).coeff (m + 1 - s) : ℝ) * max (-((RPoly s).coeff (s - 2) : ℝ)) 0 else 0) *
          x ^ m / lamInf x ^ d :=
      (sum_subset (fun s hs => by rw [mem_Icc] at hs ⊢; omega) fun s hs hns => by
        rw [mem_Icc] at hs hns; rw [ite_eq_right fun h' => by omega]; simp).symm
    have hsp7 : Icc 7 ((d - 1) / 2) = (Icc 7 60 ∪ Icc 61 (min 115 ((d - 1) / 2))) ∪ Icc 116 ((d - 1) / 2) := by
      ext s; simp only [mem_Icc, mem_union]; omega
    rw [hdrop, hsp7,
        sum_union (Finset.disjoint_left.2 fun s h1 h2 => by simp only [mem_union, mem_Icc] at h1 h2; omega),
        sum_union (Finset.disjoint_left.2 fun s h1 h2 => by rw [mem_Icc] at h1 h2; omega)]
    have hA1 := sum_Icc_le_sumUpTo_div (a := 7) (b := 60)
      (f := fun s => ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2)
      (g := fun s => dyDivCe ((s - 1) * c.q1PowTab.getD s 0 * 230 * 230) ((230 - s) * (230 - s))) (by omega) fun s h1 h2 => by
        have hds : (0 : ℝ) < ((230 - s : ℕ) : ℝ) := by exact_mod_cast (show 0 < 230 - s by omega)
        calc _ ≤ ((s - 1 : ℕ) : ℝ) * ((c.q1PowTab.getD s 0 : ℝ) / ONE_D) * ((230 : ℝ) / ((230 - s : ℕ) : ℝ)) ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (p.base.hq1Pow s h2) (Nat.cast_nonneg _))
                  (pow_le_pow_left₀ (by positivity) (rat_mono_sub hd (by omega)) 2) (by positivity) (by positivity)
          _ = (((s - 1) * c.q1PowTab.getD s 0 * 230 * 230 : ℕ) : ℝ) / (((230 - s) * (230 - s) : ℕ) : ℝ) / ONE_D := by
                push_cast; field_simp [hO.ne', hds.ne']
          _ ≤ _ := dyDivCe_div_oneD (Nat.mul_pos (by omega) (by omega))
    have hq_aux : ∀ (fac N M : ℕ), 2 ≤ N → dyDivCe (N * c.q1) (N - 1) < ONE_D →
        (fac : ℝ) * ∑ s ∈ Icc N M, ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s ≤
          (dyDivCe (fac * (N - 1) * dyPowSqCe c.q1 N * ONE_D) (ONE_D - dyDivCe (N * c.q1) (N - 1)) : ℝ) / ONE_D :=
      fun fac N M hN hqlt => by
        set qN := dyDivCe (N * c.q1) (N - 1)
        have h1m : (0 : ℝ) < ((ONE_D - qN : ℕ) : ℝ) := by exact_mod_cast (show 0 < ONE_D - qN by omega)
        have hst : (N : ℝ) / ((N - 1 : ℕ) : ℝ) * (x / lamInf x) ≤ (qN : ℝ) / ONE_D := calc
          _ ≤ (N : ℝ) / ((N - 1 : ℕ) : ℝ) * ((c.q1 : ℝ) / ONE_D) := mul_le_mul_of_nonneg_left p.base.hq1_le (by positivity)
          _ = ((N * c.q1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) / ONE_D := by push_cast; ring
          _ ≤ _ := dyDivCe_div_oneD (by omega)
        calc _ ≤ (fac : ℝ) * ((((N - 1 : ℕ) : ℝ) * (x / lamInf x) ^ N) / (1 - (qN : ℝ) / ONE_D)) :=
                mul_le_mul_of_nonneg_left (sum_lin_geom_le (by positivity) (by positivity)
                  ((div_lt_one hO).2 (by exact_mod_cast hqlt)) hN hst) (Nat.cast_nonneg _)
          _ ≤ ((fac * (N - 1) * dyPowSqCe c.q1 N * ONE_D : ℕ) : ℝ) / ((ONE_D - qN : ℕ) : ℝ) / ONE_D := by
                rw [show 1 - (qN : ℝ) / ONE_D = ((ONE_D - qN : ℕ) : ℝ) / ONE_D by
                  rw [Nat.cast_sub hqlt.le, sub_div, div_self hO.ne']]
                have hp := dyPowSqCe_sound (by positivity) p.base.hq1_le N
                push_cast; rw [show (fac : ℝ) * (((N - 1 : ℕ) : ℝ) * (x / lamInf x) ^ N / (((ONE_D - qN : ℕ) : ℝ) / ONE_D)) =
                  ((fac : ℝ) * ((N - 1 : ℕ) : ℝ) * (x / lamInf x) ^ N * ONE_D) / ((ONE_D - qN : ℕ) : ℝ) by field_simp [hO.ne', h1m.ne'],
                  show (fac : ℝ) * ((N - 1 : ℕ) : ℝ) * (dyPowSqCe c.q1 N : ℝ) * ONE_D / ((ONE_D - qN : ℕ) : ℝ) / ONE_D =
                  ((fac : ℝ) * ((N - 1 : ℕ) : ℝ) * ((dyPowSqCe c.q1 N : ℝ) / ONE_D) * ONE_D) / ((ONE_D - qN : ℕ) : ℝ) by ring]
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp (by positivity)) hO.le) h1m.le
          _ ≤ _ := dyDivCe_div_oneD (by omega)
    have h4_bd : ∀ s, s ≤ (d - 1) / 2 → ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2 ≤ 4 := fun s hs => by
      have hle2 : (d : ℝ) / ((d - s : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ (by exact_mod_cast (show 0 < d - s by omega))).2
        (by exact_mod_cast (show d ≤ 2 * (d - s) by omega))
      nlinarith only [hle2, show 0 ≤ (d : ℝ) / ((d - s : ℕ) : ℝ) by positivity]
    have ht1 := sum_le_sum (s := Icc (7 : ℕ) 60) fun s hs =>
      ha1_term (s := s) (mem_Icc.1 hs).1 (by have := (mem_Icc.1 hs).2; omega) (hcup170 _ (by have := (mem_Icc.1 hs).2; omega))
    have ht2 := sum_le_sum (s := Icc (61 : ℕ) (min 115 ((d - 1) / 2))) fun s hs =>
      ha1_term (s := s) (Nat.le_trans (by decide) (mem_Icc.1 hs).1) (by have := (mem_Icc.1 hs).2; omega)
        (hcup115 _ (by have := (mem_Icc.1 hs).2; omega))
    have ht3 := sum_le_sum (s := Icc (116 : ℕ) ((d - 1) / 2)) fun s hs =>
      ha1_term (s := s) (Nat.le_trans (by decide) (mem_Icc.1 hs).1) (mem_Icc.1 hs).2 (hcup58 _ (by have := (mem_Icc.1 hs).2; omega))
    rw [← mul_sum, ← mul_sum] at ht1 ht2 ht3
    let ra1Sm := sumUpTo (fun s => if 7 ≤ s then dyDivCe ((s - 1) * c.q1PowTab.getD s 0 * 230 * 230) ((230 - s) * (230 - s)) else 0) 60
    let ra1Md := dyDivCe (4 * 60 * dyPowSqCe c.q1 61 * ONE_D) (ONE_D - dyDivCe (61 * c.q1) 60)
    let ra1Bg := dyDivCe (16 * 115 * dyPowSqCe c.q1 116 * ONE_D) (ONE_D - dyDivCe (116 * c.q1) 115)
    have hA2 : ∑ s ∈ Icc 61 (min 115 ((d - 1) / 2)), ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2 ≤
        (ra1Md : ℝ) / ONE_D := by
      have h1_le : ∑ s ∈ Icc 61 (min 115 ((d - 1) / 2)), ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2 ≤
          4 * ∑ s ∈ Icc 61 (min 115 ((d - 1) / 2)), ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s := by
        rw [mul_sum]; refine sum_le_sum fun s hs => ?_
        rw [mul_comm (4 : ℝ)]; exact mul_le_mul_of_nonneg_left (h4_bd s (by rw [mem_Icc] at hs; omega)) (by positivity)
      exact le_trans h1_le (by simpa only [Nat.cast_ofNat] using hq_aux 4 61 (min 115 ((d - 1) / 2)) (by omega) p.base.hq1_61_lt)
    have hA3 : ∑ s ∈ Icc 116 ((d - 1) / 2), ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2 ≤
        (ra1Bg : ℝ) / ONE_D := by
      have h1_le : ∑ s ∈ Icc 116 ((d - 1) / 2), ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2 ≤
          16 * ∑ s ∈ Icc 116 ((d - 1) / 2), ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s := by
        rw [mul_sum]; refine sum_le_sum fun s hs => ?_
        rw [mul_comm (16 : ℝ)]; exact mul_le_mul_of_nonneg_left (le_trans (h4_bd s (by rw [mem_Icc] at hs; omega)) (by norm_num)) (by positivity)
      exact le_trans h1_le (by simpa only [Nat.cast_ofNat] using hq_aux 16 116 ((d - 1) / 2) (by omega) p.base.hq1_116_lt)
    unfold z2NumRa1; dsimp only
    let ra1Sum := dyMulCe c.cup170 ra1Sm + dyMulCe c.cup115 ra1Md + dyMulCe c.cup58 ra1Bg
    have hm1 := dyMulCe_sound (sum_nonneg fun _ _ => by positivity) le_rfl hA1 (a := c.cup170)
    have hm2 := dyMulCe_sound (sum_nonneg fun _ _ => by positivity) le_rfl hA2 (a := c.cup115)
    have hm3 := dyMulCe_sound (sum_nonneg fun _ _ => by positivity) le_rfl hA3 (a := c.cup58)
    have hsum_in :
        ((c.cup170 : ℝ) / ONE_D) * (∑ s ∈ Icc 7 60, ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2) +
        ((c.cup115 : ℝ) / ONE_D) * (∑ s ∈ Icc 61 (min 115 ((d - 1) / 2)), ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2) +
        ((c.cup58 : ℝ) / ONE_D) * (∑ s ∈ Icc 116 ((d - 1) / 2), ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2) ≤
        (ra1Sum : ℝ) / ONE_D := by
      dsimp only [ra1Sum]; push_cast; rw [add_div, add_div]; linarith [hm1, hm2, hm3]
    have hcomb := dyMulCe_sound (by positivity) le_rfl hsum_in (a := c.cPhi)
    calc _ ≤ ((c.xaQ : ℝ) / (c.xaP : ℝ)) * (((c.cPhi : ℝ) / ONE_D) *
              (((c.cup170 : ℝ) / ONE_D) * (∑ s ∈ Icc 7 60, ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2) +
               ((c.cup115 : ℝ) / ONE_D) * (∑ s ∈ Icc 61 (min 115 ((d - 1) / 2)), ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2) +
               ((c.cup58 : ℝ) / ONE_D) * (∑ s ∈ Icc 116 ((d - 1) / 2), ((s - 1 : ℕ) : ℝ) * (x / lamInf x) ^ s * ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2))) := by
            refine le_trans (add_le_add (add_le_add ht1 ht2) ht3) (le_of_eq (by ring))
      _ ≤ ((c.xaQ : ℝ) / (c.xaP : ℝ)) * ((dyMulCe c.cPhi ra1Sum : ℝ) / ONE_D) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = ((c.xaQ * dyMulCe c.cPhi ra1Sum : ℕ) : ℝ) / (c.xaP : ℝ) / ONE_D := by push_cast; ring
      _ ≤ _ := dyDivCe_div_oneD p.base.hxaP
  · -- Piece 5: numRmid
    set cb := dyDivCe (c.ch * c.xaQ) (c.xaP + c.xaQ)
    have hcb : ∀ s, 30 ≤ s → polyNorm (RPoly s) x / lamInf x ^ s ≤ ((cb : ℝ) / ONE_D) / ((s : ℝ) ^ 2 * Real.sqrt s) := fun s hs => by
      have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      have hinvx : (1 + x)⁻¹ ≤ (c.xaQ : ℝ) / ((c.xaP + c.xaQ : ℕ) : ℝ) := by
        rw [show (c.xaQ : ℝ) / ((c.xaP + c.xaQ : ℕ) : ℝ) = (1 + (c.xaP : ℝ) / (c.xaQ : ℝ))⁻¹ by
          push_cast; field_simp [hxaQ_r.ne']; ring]
        exact inv_anti₀ (by linarith only [p.base.hxa_gt1]) (by linarith only [hxa_le])
      rw [show polyNorm (RPoly s) x / lamInf x ^ s = (1 + x)⁻¹ * ((1 + x) * polyNorm (RPoly s) x / lamInf x ^ s) by
        field_simp [show 1 + x ≠ 0 by linarith]]
      calc _ ≤ ((c.xaQ : ℝ) / ((c.xaP + c.xaQ : ℕ) : ℝ)) * (((c.ch : ℝ) / ONE_D) / ((s : ℝ) ^ 2 * Real.sqrt s)) :=
              mul_le_mul hinvx (le_trans (p.hr_maj s (by omega)) ((le_div_iff₀ (by positivity)).2 (p.hch_bd s hs)))
                (div_nonneg (mul_nonneg (by linarith) (polyNorm_nonneg _ hx0)) (by positivity)) (by positivity)
        _ = (((c.ch * c.xaQ : ℕ) : ℝ) / ((c.xaP + c.xaQ : ℕ) : ℝ) / ONE_D) / ((s : ℝ) ^ 2 * Real.sqrt s) := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right (dyDivCe_div_oneD (by have := p.base.hxaP; omega)) (by positivity)
    have hdrop : ∑ s ∈ Icc 1 ((d - 1) / 2), (d : ℝ) ^ 2 * ((d - s : ℕ) : ℝ) *
          (if 230 ≤ s then ∑ r ∈ (Icc 1 m).filter (fun r => m - r ≠ s - 2),
            ((PKernel (d - s)).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0 else 0) * x ^ m / lamInf x ^ d =
        ∑ s ∈ Icc 230 ((d - 1) / 2), (d : ℝ) ^ 2 * ((d - s : ℕ) : ℝ) *
          (∑ r ∈ (Icc 1 m).filter (fun r => m - r ≠ s - 2),
            ((PKernel (d - s)).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d := by
      have hsub := (sum_subset (s₁ := Icc 230 ((d - 1) / 2)) (s₂ := Icc 1 ((d - 1) / 2))
        (f := fun s => (d : ℝ) ^ 2 * ((d - s : ℕ) : ℝ) *
          (if 230 ≤ s then ∑ r ∈ (Icc 1 m).filter (fun r => m - r ≠ s - 2),
            ((PKernel (d - s)).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0 else 0) * x ^ m / lamInf x ^ d)
        (fun s hs => by rw [mem_Icc] at hs ⊢; omega) fun s hs hns => by
        rw [mem_Icc] at hs hns
        simp only [show ¬ 230 ≤ s by omega, ↓reduceIte, mul_zero, zero_mul, zero_div]).symm
      refine hsub.trans (sum_congr rfl fun s hs => ?_)
      simp only [(mem_Icc.1 hs).1, ↓reduceIte]
    rw [hdrop]
    have hm_s : ∀ s ∈ Icc 230 ((d - 1) / 2),
        (d : ℝ) ^ 2 * ((d - s : ℕ) : ℝ) *
          (∑ r ∈ (Icc 1 m).filter (fun r => m - r ≠ s - 2),
            ((PKernel (d - s)).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d ≤
        (4 * xb * ((dyMulCe c.cup115 c.cPhi : ℝ) / ONE_D) * ((cb : ℝ) / ONE_D)) * ((s : ℝ) ^ 2 * Real.sqrt s)⁻¹ := fun s hs => by
      rw [mem_Icc] at hs; set n := d - s
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlam_s : lamInf x ^ d = lamInf x ^ n * lamInf x ^ s := by rw [← pow_add, show n + s = d by dsimp only [n]; omega]
      have hd2n : ((d : ℝ) / (n : ℝ)) ^ 2 ≤ 4 := by
        have hle2 : (d : ℝ) / (n : ℝ) ≤ 2 := (div_le_iff₀ hn0).2 (by exact_mod_cast (show d ≤ 2 * n by dsimp only [n]; omega))
        nlinarith only [hle2, show 0 ≤ (d : ℝ) / (n : ℝ) by positivity]
      have hsr : (∑ r ∈ (Icc 1 m).filter (fun r => m - r ≠ s - 2),
            ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d ≤
          x * (((dyMulCe c.cup115 c.cPhi : ℝ) / ONE_D) / (n : ℝ) ^ 3) * (polyNorm (RPoly s) x / lamInf x ^ s) := by
        rw [sum_mul, sum_div]
        calc _ ≤ ∑ r ∈ (Icc 1 m).filter (fun r => m - r ≠ s - 2),
                  (x * (((dyMulCe c.cup115 c.cPhi : ℝ) / ONE_D) / (n : ℝ) ^ 3) / lamInf x ^ s) *
                    (|((RPoly s).coeff (m - r) : ℝ)| * x ^ (m - r)) := sum_le_sum fun r hr => by
                rw [mem_filter, mem_Icc] at hr
                have hpk := le_trans (hpk_pk (n := n) (cup := c.cup115) (by omega) (hcup115 n (by omega)) (r - 1))
                  (div_le_div_of_nonneg_right (dyMulCe_sound (by positivity) le_rfl le_rfl) (by positivity))
                rw [show ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0 * x ^ m / lamInf x ^ d =
                      (x * (((PKernel n).coeff (r - 1) : ℝ) * x ^ (r - 1) / lamInf x ^ n) / lamInf x ^ s) *
                        (max (-((RPoly s).coeff (m - r) : ℝ)) 0 * x ^ (m - r)) by
                      rw [hlam_s, show x ^ m = x * x ^ (r - 1) * x ^ (m - r) by
                        rw [← pow_succ', Nat.sub_add_cancel hr.1.1, ← pow_add, Nat.add_sub_cancel' hr.1.2]]
                      field_simp [(pow_pos hlam _).ne']]
                exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpk hx0) (by positivity))
                  (mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (by positivity))
                  (by positivity) (by positivity)
          _ ≤ (x * (((dyMulCe c.cup115 c.cPhi : ℝ) / ONE_D) / (n : ℝ) ^ 3) / lamInf x ^ s) * polyNorm (RPoly s) x := by
                rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact le_trans (sum_le_sum_of_subset_of_nonneg (fun r hr => mem_range.2 (by rw [mem_filter, mem_Icc] at hr; omega))
                  fun _ _ _ => by positivity) (sum_abs_rev_le_polyNorm _ m (m + 1) hx0 le_rfl)
          _ = _ := by ring
      calc _ = ((d : ℝ) ^ 2 * (n : ℝ)) * ((∑ r ∈ (Icc 1 m).filter (fun r => m - r ≠ s - 2),
                ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly s).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d) := by ring
        _ ≤ ((d : ℝ) / (n : ℝ)) ^ 2 * x * ((dyMulCe c.cup115 c.cPhi : ℝ) / ONE_D) *
              (((cb : ℝ) / ONE_D) / ((s : ℝ) ^ 2 * Real.sqrt s)) := by
              refine le_trans (mul_le_mul_of_nonneg_left (le_trans hsr (mul_le_mul_of_nonneg_left
                (hcb s (by omega)) (by positivity))) (by positivity)) (le_of_eq ?_); field_simp [hn0.ne']
        _ ≤ _ := by
              rw [div_eq_mul_inv ((cb : ℝ) / ONE_D), ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul hd2n hle_xb hx0 (by norm_num)) (by positivity)) (by positivity)) (by positivity)
    unfold z2NumRmid; dsimp only
    calc _ ≤ (4 * xb * ((dyMulCe c.cup115 c.cPhi : ℝ) / ONE_D) * ((cb : ℝ) / ONE_D)) *
              ∑ s ∈ Icc 230 ((d - 1) / 2), ((s : ℝ) ^ 2 * Real.sqrt s)⁻¹ := by
              rw [mul_sum]; exact sum_le_sum hm_s
      _ ≤ (4 * xb * ((dyMulCe c.cup115 c.cPhi : ℝ) / ONE_D) * ((cb : ℝ) / ONE_D)) * ((2 / 3 : ℝ) / (229 * Real.sqrt 229)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_mul_sqrt_tail_le (N := 229) (by omega)) (by positivity)
      _ = (8 * xb * (((dyMulCe c.cup115 c.cPhi : ℝ) / ONE_D) * (((cb : ℝ) / ONE_D) * (Real.sqrt 229)⁻¹))) / (3 * 229) := by
            rw [inv_eq_one_div]; ring
      _ ≤ ((8 * c.xbP * dyMulCe (dyMulCe c.cup115 c.cPhi) (dyMulCe cb z2Isq229) : ℕ) : ℝ) /
            ((3 * 229 * c.xbQ : ℕ) : ℝ) / ONE_D := by
            have hm1 : ((cb : ℝ) / ONE_D) * (Real.sqrt 229)⁻¹ ≤ (dyMulCe cb z2Isq229 : ℝ) / ONE_D :=
              dyMulCe_sound (by positivity) le_rfl z2_isq229_sound
            have hm : ((dyMulCe c.cup115 c.cPhi : ℝ) / ONE_D) * (((cb : ℝ) / ONE_D) * (Real.sqrt 229)⁻¹) ≤
                (dyMulCe (dyMulCe c.cup115 c.cPhi) (dyMulCe cb z2Isq229) : ℝ) / ONE_D :=
              dyMulCe_sound (by positivity) le_rfl hm1
            dsimp only [xb]
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
                show ((3 * 229 : ℕ) : ℝ) = 687 by norm_num]
            rw [show 8 * ((c.xbP : ℝ) / (c.xbQ : ℝ)) * _ / (3 * 229) =
                  (8 * (c.xbP : ℝ) * (((dyMulCe c.cup115 c.cPhi : ℝ) / ONE_D) * (((cb : ℝ) / ONE_D) * (Real.sqrt 229)⁻¹))) / (687 * (c.xbQ : ℝ)) by
                  field_simp [hxbQ_r.ne']; ring,
                show 8 * (c.xbP : ℝ) * (dyMulCe (dyMulCe c.cup115 c.cPhi) (dyMulCe cb z2Isq229) : ℝ) / (687 * (c.xbQ : ℝ)) / ONE_D =
                  (8 * (c.xbP : ℝ) * ((dyMulCe (dyMulCe c.cup115 c.cPhi) (dyMulCe cb z2Isq229) : ℝ) / ONE_D)) / (687 * (c.xbQ : ℝ)) by ring]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
      _ ≤ _ := dyDivCe_div_oneD (Nat.mul_pos (by decide) p.base.hxbQ)

/-! ### 6. Main Interval Certificate Soundness Theorem -/

/-- **Upper-Zone Interval Certificate Soundness (`d ≥ 230`, `x ∈ [xa, xb] ⊆ [3/2, 31/2]`):**
    Combines the pure-`Nat` kernel witness `checkZ2Cert c = true` with endpoint analytic bounds
    and the 7-piece ODE error decomposition to conclude `0 < (ℛ_d)[m]`. -/
theorem zone2_interval_sound (c : Z2Cert) (hcert : checkZ2Cert c = true)
    (hla : (c.laLo : ℝ) / (ONE_D : ℝ) ≤ lamInf ((c.xaP : ℝ) / (c.xaQ : ℝ)))
    (hlb : (c.lbLo : ℝ) / (ONE_D : ℝ) ≤ lamInf ((c.xbP : ℝ) / (c.xbQ : ℝ)))
    (hcPhi : 1 / Real.sqrt (4 * Real.pi * (1 + (c.xaP : ℝ) / (c.xaQ : ℝ))) ≤ (c.cPhi : ℝ) / (ONE_D : ℝ))
    (hcPlo : (c.cPlo : ℝ) / (ONE_D : ℝ) ≤
      (1 - (1 + ((c.xbP : ℝ) / (c.xbQ : ℝ) - 1) ^ 2 / (2 * ((c.xbP : ℝ) / (c.xbQ : ℝ) + 1)) +
        ((c.xbP : ℝ) / (c.xbQ : ℝ) - 1) ^ 2 / (4 * 230)) / (12 * 230)) /
        Real.sqrt (4 * Real.pi * (1 + (c.xbP : ℝ) / (c.xbQ : ℝ))))
    (hqm : ((c.xaP : ℝ) / (c.xaQ : ℝ)) * (2 * Real.exp 1) ^ 4 ≤
      (((c.qm : ℝ) / (ONE_D : ℝ)) * ((c.laLo : ℝ) / (ONE_D : ℝ))) ^ 4)
    (hexpA : Real.exp ((c.aHi : ℝ) / (ONE_D : ℝ)) ≤ (c.expAHi : ℝ) / (ONE_D : ℝ))
    {viHi : ℕ}
    (hviHi : ∀ x : ℝ, (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ x → x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ) →
      varInf x ≤ (viHi : ℝ) / (ONE_D : ℝ))
    (hcLo : 12 * c.cLo ^ 2 * (12 * 230 * viHi + 7 * ONE_D) ≤ 12 * 230 * ONE_D ^ 3)
    (hcup58 : ∀ {x : ℝ}, (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ x → x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ) →
      ∀ n, 58 ≤ n → ∀ r, ((PKernel n).coeff r : ℝ) * x ^ r ≤
        (((c.cup58 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hcup86 : ∀ {x : ℝ}, (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ x → x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ) →
      ∀ n, 86 ≤ n → ∀ r, ((PKernel n).coeff r : ℝ) * x ^ r ≤
        (((c.cup86 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hcup105 : ∀ {x : ℝ}, (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ x → x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ) →
      ∀ n, 105 ≤ n → ∀ r, ((PKernel n).coeff r : ℝ) * x ^ r ≤
        (((c.cup105 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hcup115 : ∀ {x : ℝ}, (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ x → x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ) →
      ∀ n, 115 ≤ n → ∀ r, ((PKernel n).coeff r : ℝ) * x ^ r ≤
        (((c.cup115 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    (hcup170 : ∀ {x : ℝ}, (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ x → x ≤ (c.xbP : ℝ) / (c.xbQ : ℝ) →
      ∀ n, 170 ≤ n → ∀ r, ((PKernel n).coeff r : ℝ) * x ^ r ≤
        (((c.cup170 : ℝ) / (ONE_D : ℝ)) / Real.sqrt n) * (PKernel n).eval₂ (Rat.castHom ℝ) x)
    {d m : ℕ} (hd : 230 ≤ d) (hm1 : 1 ≤ m) (hmd : m ≤ d - 2 - d / 4)
    (hIH : ∀ s, 230 ≤ s → s < d → ∀ k, 1 ≤ k → k ≤ s - 2 - s / 4 → (0 : ℚ) < (RPoly s).coeff k)
    (h1 : (c.xaP : ℝ) / (c.xaQ : ℝ) ≤ ((PKernel d).coeff (m - 1) : ℝ) / ((PKernel d).coeff m : ℝ))
    (h2 : ((PKernel d).coeff (m - 1) : ℝ) / ((PKernel d).coeff m : ℝ) ≤ (c.xbP : ℝ) / (c.xbQ : ℝ)) :
    (0 : ℚ) < (RPoly d).coeff m := by
  set x : ℝ := ((PKernel d).coeff (m - 1) : ℝ) / ((PKernel d).coeff m : ℝ)
  have hO := one_d_pos; have hlam := lamInf_pos x
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have p := z2_prepare hcert hla hlb hcPhi hqm hexpA
    (hcup58 h1 h2) (hcup86 h1 h2) (hcup105 h1 h2) h1 h2
  have hx0 : 0 ≤ x := by linarith only [p.base.hx_gt1]
  have hmain := z2_main_lower hd hm1 hmd p.base.hx_gt1 h2 hcPlo (hviHi x h1 h2) hcLo
  dsimp only at hmain
  have hjd : -((d : ℝ) ^ 3 * (((JErr d).coeff m : ℝ) * x ^ m / lamInf x ^ d)) ≤
      (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 230 16 z2Log256Hi : ℝ) / ONE_D := by
    have hjd1 : -((d : ℝ) ^ 3 * (((JErr d).coeff m : ℝ) * x ^ m / lamInf x ^ d)) ≤
        (d : ℝ) ^ 3 * (|((JErr d).coeff m : ℝ)| * x ^ m / lamInf x ^ d) := by
      rw [show -((d : ℝ) ^ 3 * (((JErr d).coeff m : ℝ) * x ^ m / lamInf x ^ d)) =
            (d : ℝ) ^ 3 * ((-((JErr d).coeff m : ℝ)) * x ^ m / lamInf x ^ d) by ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_abs _) (by positivity)) (by positivity))
        (by positivity)
    exact le_trans hjd1 (le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (abs_coeff_mul_pow_le_polyNorm _ hx0 m) (by positivity)) (by positivity)) (p.hjm230 d hd))
  have hode := congrArg (fun t => t * ((d : ℝ) ^ 2 * x ^ m / lamInf x ^ d))
    (RPoly_ode_coeff_eq (d := d) (m := m) (by omega))
  have hsplit_ode : Ico 1 d = ({1, 2, 3} ∪ Icc 4 (d / 2)) ∪ Icc (d / 2 + 1) (d - 1) := by
    ext n; simp only [mem_Ico, mem_union, mem_insert, mem_singleton, mem_Icc]; omega
  rw [hsplit_ode,
      sum_union (Finset.disjoint_left.2 fun n h1 h2 => by simp only [mem_union, mem_insert, mem_singleton, mem_Icc] at h1 h2; omega),
      sum_union (Finset.disjoint_left.2 fun n h1 h2 => by simp only [mem_insert, mem_singleton, mem_Icc] at h1 h2; omega)] at hode
  have hstep_n : ∀ n : ℕ, 1 ≤ n →
      -(d : ℝ) ^ 2 * (n : ℝ) * (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * x ^ m / lamInf x ^ d ≤
      (d : ℝ) ^ 2 * (n : ℝ) *
        ((∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
            ((PKernel n).coeff r : ℝ) * max ((RPoly (d - n)).coeff (m - r) : ℝ) 0) +
         |(((X - 1) * JErr n * RPoly (d - n)).coeff m : ℝ)|) * x ^ m / lamInf x ^ d +
      (d : ℝ) ^ 2 * (n : ℝ) *
        (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) *
          max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d := fun n hn => by
    have hjs : (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) =
        (((X - 1) * PKernel n * RPoly (d - n)).coeff m : ℝ) +
        (((X - 1) * JErr n * RPoly (d - n)).coeff m : ℝ) := by
      rw [show (X - 1) * JPoly n * RPoly (d - n) =
            (X - 1) * PKernel n * RPoly (d - n) + (X - 1) * JErr n * RPoly (d - n) by
            rw [JPoly_eq_PKernel_add_JErr hn]; ring, coeff_add, Rat.cast_add]
    have hneg : -(((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) ≤
        ((∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
            ((PKernel n).coeff r : ℝ) * max ((RPoly (d - n)).coeff (m - r) : ℝ) 0) +
         |(((X - 1) * JErr n * RPoly (d - n)).coeff m : ℝ)|) +
        (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0) := by
      linarith [mul_X_sub_one_coeff_split (n := n) (s := d - n) (m := m) hn,
        neg_le_abs (((X - 1) * JErr n * RPoly (d - n)).coeff m : ℝ)]
    have hm := mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ (d : ℝ) ^ 2 * (n : ℝ) * x ^ m / lamInf x ^ d)
    linarith [show -(d : ℝ) ^ 2 * (n : ℝ) * (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * x ^ m / lamInf x ^ d =
      ((d : ℝ) ^ 2 * (n : ℝ) * x ^ m / lamInf x ^ d) * (-(((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ)) by ring,
      show (d : ℝ) ^ 2 * (n : ℝ) * x ^ m / lamInf x ^ d * (((∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
        ((PKernel n).coeff r : ℝ) * max ((RPoly (d - n)).coeff (m - r) : ℝ) 0) +
        |(((X - 1) * JErr n * RPoly (d - n)).coeff m : ℝ)|) +
        (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) * max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0)) =
      (d : ℝ) ^ 2 * (n : ℝ) * ((∑ r ∈ range (min (m + 1) ((n - 1) / 4 + 2)),
        ((PKernel n).coeff r : ℝ) * max ((RPoly (d - n)).coeff (m - r) : ℝ) 0) +
        |(((X - 1) * JErr n * RPoly (d - n)).coeff m : ℝ)|) * x ^ m / lamInf x ^ d +
      (d : ℝ) ^ 2 * (n : ℝ) * (∑ r ∈ Icc 1 m, ((PKernel n).coeff (r - 1) : ℝ) *
        max (-((RPoly (d - n)).coeff (m - r) : ℝ)) 0) * x ^ m / lamInf x ^ d by ring]
  have hL := sum_le_sum (s := Icc (4 : ℕ) (d / 2)) fun n hn => hstep_n n (by rw [mem_Icc] at hn; omega)
  have hR := sum_le_sum (s := Icc (d / 2 + 1) (d - 1)) fun n hn => hstep_n n (by rw [mem_Icc] at hn; omega)
  rw [sum_add_distrib] at hL hR
  have hE1 := z2_err_small123_and_shi p h2 hd hm1 hmd hIH
  have hE2 := z2_err_rbd p h2 hd (m := m)
  have hE3 := z2_err_ret p h1 hd (m := m)
  have hE4 := z2_err_ra1_and_mid p h1 h2 (hcup58 h1 h2) (hcup115 h1 h2) (hcup170 h1 h2) hd (m := m)
  have htot_r :
      ((z2NumR123 c : ℝ) / ONE_D + (z2NumRbd c : ℝ) / ONE_D + (z2NumRet c : ℝ) / ONE_D +
       (z2NumRa1 c : ℝ) / ONE_D + (z2NumRmid c : ℝ) / ONE_D + (z2NumShi c : ℝ) / ONE_D +
       (jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 230 16 z2Log256Hi : ℝ) / ONE_D) <
      ((c.cLo : ℝ) / ONE_D) * ((c.cPlo : ℝ) / ONE_D) := by
    have hnat : ((z2NumR123 c + z2NumRbd c + z2NumRet c + z2NumRa1 c + z2NumRmid c + z2NumShi c +
        jm3AsyNat c.cPhi c.invLa c.r2 c.r3 c.r4 230 16 z2Log256Hi : ℕ) : ℝ) * ONE_D <
        (c.cLo : ℝ) * (c.cPlo : ℝ) := by exact_mod_cast p.htot_lt
    have hd2 := div_lt_div_of_pos_right hnat (pow_pos hO 2)
    convert hd2 using 1
    · push_cast; field_simp [hO.ne']
    · ring
  have hode_rw : (d : ℝ) ^ 3 * (((RPoly d).coeff m : ℝ) * x ^ m / lamInf x ^ d) =
      (d : ℝ) ^ 3 * (((PKernel d).coeff m : ℝ) * x ^ m / lamInf x ^ d) +
      (d : ℝ) ^ 3 * (((JErr d).coeff m : ℝ) * x ^ m / lamInf x ^ d) +
      ∑ n ∈ ({1, 2, 3} : Finset ℕ), (d : ℝ) ^ 2 * (n : ℝ) * (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * x ^ m / lamInf x ^ d +
      ∑ n ∈ Icc 4 (d / 2), (d : ℝ) ^ 2 * (n : ℝ) * (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * x ^ m / lamInf x ^ d +
      ∑ n ∈ Icc (d / 2 + 1) (d - 1), (d : ℝ) ^ 2 * (n : ℝ) * (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * x ^ m / lamInf x ^ d := by
    simp only [add_mul, sum_mul] at hode
    have hmul_c : ∀ a : ℝ, (d : ℝ) * a * ((d : ℝ) ^ 2 * x ^ m / lamInf x ^ d) = (d : ℝ) ^ 3 * (a * x ^ m / lamInf x ^ d) := fun _ => by ring
    have hmul_s : ∀ s : Finset ℕ, ∑ n ∈ s, (n : ℝ) * (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * ((d : ℝ) ^ 2 * x ^ m / lamInf x ^ d) =
        ∑ n ∈ s, (d : ℝ) ^ 2 * (n : ℝ) * (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * x ^ m / lamInf x ^ d :=
      fun s => sum_congr rfl fun _ _ => by ring
    rw [hmul_c, hmul_c, hmul_c, hmul_s, hmul_s, hmul_s] at hode; linarith
  have hneg_sum : ∀ s : Finset ℕ,
      ∑ n ∈ s, -(d : ℝ) ^ 2 * (n : ℝ) * (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * x ^ m / lamInf x ^ d =
      -(∑ n ∈ s, (d : ℝ) ^ 2 * (n : ℝ) * (((X - 1) * JPoly n * RPoly (d - n)).coeff m : ℝ) * x ^ m / lamInf x ^ d) :=
    fun s => by rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [hneg_sum] at hL hR
  have hpos_r : 0 < (d : ℝ) ^ 3 * (((RPoly d).coeff m : ℝ) * x ^ m / lamInf x ^ d) := by
    linarith [hode_rw, hmain, hjd, hL, hR, hE1, hE2, hE3, hE4, htot_r]
  have hxpos : 0 < x := by linarith only [p.base.hx_gt1]
  have hscale_pos : 0 < (d : ℝ) ^ 3 * (x ^ m / lamInf x ^ d) := by positivity
  have hrc : (0 : ℝ) < ((RPoly d).coeff m : ℝ) := by
    by_contra hle; push Not at hle
    have : (d : ℝ) ^ 3 * (((RPoly d).coeff m : ℝ) * x ^ m / lamInf x ^ d) ≤ 0 := by
      rw [show (d : ℝ) ^ 3 * (((RPoly d).coeff m : ℝ) * x ^ m / lamInf x ^ d) =
        ((RPoly d).coeff m : ℝ) * ((d : ℝ) ^ 3 * (x ^ m / lamInf x ^ d)) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hle hscale_pos.le
    linarith
  exact_mod_cast hrc

end Permutahedra132213.ZoneTwo
