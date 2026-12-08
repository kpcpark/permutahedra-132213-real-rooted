import Permutahedra132213.PermutahedraFiniteCertSound

/-!
# Leaf-Step & Generator Soundness for the SWAR Finite Verifier (`1 ≤ d ≤ 229`)

Proves soundness of `addDivTerm`, `buildJ1DSqrt`, `buildJ2DTree`, slot-1 sign splitting
(`split_slot1_sound`), and the base-case leaf solver (`swarLeaf_spec`). CDQ soundness
(`cdq_spec`, `runSWAR_sound`) and `finite_cert_d4_to_229` (`26,335` coordinates evaluated over
`1 ≤ d ≤ 229`; `26,329` over `4 ≤ d ≤ 229`) follow in `PermutahedraFiniteCertCDQ.lean`.
-/

namespace Permutahedra132213.FiniteCert

set_option exponentiation.threshold 512

open Finset Polynomial

/-! ### 1. Parity Mask, Reciprocal Scale-Accumulate, and `addDivTerm_spec` -/

/-- Even (`isEven = true`) or odd (`isEven = false`) full-slot mask over `0 .. len - 1`. -/
def IsParityMask (isEven : Bool) (len mask : ℕ) : Prop :=
  mask < 2 ^ (len * BT) ∧
  ∀ j, slot BT mask j =
    if j < len ∧ (if isEven then Even j else Odd j) then 2 ^ BT - 1 else 0

lemma isParityMask_lowBits {isEven : Bool} {len k mask : ℕ}
    (hm : IsParityMask isEven len mask) (hk : k ≤ len) :
    IsParityMask isEven k (lowBits mask (k * BT)) := by
  refine ⟨by rw [lowBits_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _), fun j => ?_⟩
  rw [slot_lowBits_mul, hm.2 j]
  by_cases hjk : j < k
  · simp [hjk, lt_of_lt_of_le hjk hk]
  · simp [hjk]

lemma two_pow_add_self_q (n : ℕ) : (2 : ℚ) ^ n + (2 : ℚ) ^ n = (2 : ℚ) ^ (n + 1) := by
  rw [← two_mul, ← pow_succ']

lemma evenPow_zero : evenPow 0 = 1 := by
  ext j; rw [coeff_evenPow, pow_zero, coeff_one]
  rcases j with _ | j' <;> simp

lemma oddPow_zero : oddPow 0 = 0 := by
  ext j; rw [coeff_oddPow, pow_zero, coeff_one, coeff_zero]
  rcases j with _ | j' <;> simp

lemma isParityMask_ev_repMask {stride : ℕ} (hs : stride < 512) :
    let halfSt := (stride + 1) / 2
    let ev := repMask (2 ^ BT - 1) (2 * BT) 10 halfSt
    IsParityMask true (2 * halfSt) ev := by
  intro halfSt ev
  have hlt : halfSt < 2 ^ 10 := by omega
  have heq : ev = ∑ j ∈ range (2 * halfSt),
      (if Even j then 2 ^ BT - 1 else 0) * 2 ^ (j * BT) := by
    rw [show ev = ∑ i ∈ range halfSt, (2 ^ BT - 1) * 2 ^ (i * (2 * BT)) from
      repMask_eq_sum _ _ _ _ hlt]
    have hite : ∀ j, (if Even j then 2 ^ BT - 1 else 0) * 2 ^ (j * BT) =
        if Even j then (2 ^ BT - 1) * 2 ^ (j * BT) else 0 := fun j => by
      split_ifs <;> simp
    simp_rw [hite, ← sum_filter]
    symm
    refine sum_bij (fun j _ => j / 2) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_filter, mem_range] at hj; rw [mem_range]; omega
    · intro j₁ h1 j₂ h2 he
      rw [mem_filter] at h1 h2
      obtain ⟨a, rfl⟩ := h1.2; obtain ⟨b, rfl⟩ := h2.2; omega
    · intro i hi; rw [mem_range] at hi
      exact ⟨2 * i, mem_filter.2 ⟨mem_range.2 (by omega), ⟨i, by ring⟩⟩, by omega⟩
    · intro j hj; rw [mem_filter] at hj
      obtain ⟨a, rfl⟩ := hj.2
      simp only [show (a + a) / 2 = a by omega, show a * (2 * BT) = (a + a) * BT by ring]
  have hf : ∀ j < 2 * halfSt, (if Even j then 2 ^ BT - 1 else 0) < 2 ^ BT := fun j _ => by
    split_ifs; exact two_pow_sub_one_lt_pow (le_refl BT); exact Nat.two_pow_pos BT
  refine ⟨by rw [heq]; exact sum_slots_lt BT (2 * halfSt) _ hf, fun j => ?_⟩
  rw [heq, slot_sum BT (2 * halfSt) _ hf j]
  by_cases hj : j < 2 * halfSt <;> by_cases he : Even j <;> simp [hj, he]

lemma isParityMask_od_of_ev {len ev : ℕ} (hev : IsParityMask true len ev) :
    IsParityMask false (len + 1) (ev * 2 ^ BT) := by
  refine ⟨by rw [add_mul, one_mul, pow_add]
             exact Nat.mul_lt_mul_of_pos_right hev.1 (Nat.two_pow_pos BT), fun j => ?_⟩
  have hsh : slot BT (ev * 2 ^ BT) j = if 1 ≤ j then slot BT ev (j - 1) else 0 := by
    simpa [Nat.shiftLeft_eq] using slot_shiftLeft_mul BT ev 1 j
  rw [hsh]
  rcases j with _ | j'
  · simp
  · have hpo : Odd (j' + 1) ↔ Even j' := by
      rw [Nat.odd_add_one, Nat.not_odd_iff_even]
    simp only [show 1 ≤ j' + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, hev.2 j',
      Bool.false_eq_true, show j' + 1 < len + 1 ↔ j' < len by omega, hpo]

lemma enclNN_widen {sh n m lo hi : ℕ} {P : Polynomial ℚ} (hnm : n ≤ m)
    (h : EnclNN sh n lo hi P) : EnclNN sh m lo hi P :=
  ⟨lt_of_lt_of_le h.1 (two_pow_mono (Nat.mul_le_mul_right BT hnm)),
   lt_of_lt_of_le h.2.1 (two_pow_mono (Nat.mul_le_mul_right BT hnm)),
   h.2.2.1, fun j hj => h.2.2.2.1 j (by omega), fun j hj => by
     by_cases hjn : j < n
     · exact h.2.2.2.2 j hjn
     · rw [slot_eq_zero_of_lt h.1 (Nat.le_of_not_lt hjn),
           slot_eq_zero_of_lt h.2.1 (Nat.le_of_not_lt hjn),
           h.2.2.2.1 j (Nat.le_of_not_lt hjn)]; simp⟩

lemma enclNN_parity_slice {len e ql qh mask : ℕ} (isEven : Bool)
    (hQ : EnclNN SHBITS len ql qh ((1 + C (1 / 4 : ℚ) * X) ^ e))
    (hm : IsParityMask isEven len mask) :
    EnclNN SHBITS len (Nat.land ql mask) (Nat.land qh mask)
      (if isEven then evenPow e else oddPow e) ∧
    slotSumQ len (Nat.land qh mask) ≤ slotSumQ len qh := by
  have hland_lt : ∀ x, Nat.land x mask < 2 ^ (len * BT) := fun x =>
    lt_two_pow_of_testBit_eq_false fun i hi => by
      rw [nat_land, Nat.testBit_and, testBit_eq_false_of_lt_two_pow hm.1 hi, Bool.and_false]
  have hland_sl : ∀ x j, slot BT (Nat.land x mask) j =
      if j < len ∧ (if isEven then Even j else Odd j) then slot BT x j else 0 := fun x j => by
    rw [slot_land, hm.2 j]
    by_cases hcond : j < len ∧ (if isEven then Even j else Odd j)
    · rw [ite_eq_left hcond, ite_eq_left hcond, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (slot_lt BT x j)]
    · rw [ite_eq_right hcond, ite_eq_right hcond, Nat.and_zero]
  refine ⟨⟨hland_lt ql, hland_lt qh, ?_, ?_, ?_⟩, ?_⟩
  · intro j; cases isEven
    · simp only [Bool.false_eq_true, ↓reduceIte, coeff_oddPow]
      split_ifs; exact plusQuarter_coeff_nonneg e j; exact le_refl 0
    · simp only [↓reduceIte, coeff_evenPow]
      split_ifs; exact plusQuarter_coeff_nonneg e j; exact le_refl 0
  · intro j hj; cases isEven
    · simp only [Bool.false_eq_true, ↓reduceIte, coeff_oddPow]
      split_ifs; exact hQ.2.2.2.1 j hj; rfl
    · simp only [↓reduceIte, coeff_evenPow]
      split_ifs; exact hQ.2.2.2.1 j hj; rfl
  · intro j hj; rw [hland_sl ql j, hland_sl qh j]
    cases isEven <;> simp only [Bool.false_eq_true, ↓reduceIte, hj, true_and,
      coeff_evenPow, coeff_oddPow]
    · split_ifs; exact hQ.2.2.2.2 j hj; simp
    · split_ifs; exact hQ.2.2.2.2 j hj; simp
  · apply sum_le_sum; intro j hj; rw [hland_sl qh j]
    by_cases hcond : j < len ∧ (if isEven then Even j else Odd j)
    · simp [hcond]
    · simp [hcond]

lemma enclNN_scale_add {k ph cnt accL accH plo phi_ kR kLoR : ℕ} {A P : Polynomial ℚ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 229) (hph : ph ≤ k) (hcnt : cnt ≤ 229)
    (hkR : IsConstMask (2 ^ (BT - RBITS) - 1) k kR)
    (hkLoR : IsConstMask (2 ^ RBITS - 1) k kLoR)
    (hA : EnclNN SHBITS k accL accH A)
    (hP : EnclNN SHBITS k plo phi_ P)
    (hAsum : slotSumQ k accH ≤ (cnt : ℚ) * (2 : ℚ) ^ 343)
    (hPsum : slotSumQ k phi_ < (2 : ℚ) ^ 341) :
    let rLo := ph * 2 ^ RBITS / k
    let rHi := rLo + 1
    let dL := shrFl (plo * rLo) RBITS kR
    let dH := shrCe (phi_ * rHi) RBITS kR kLoR
    EnclNN SHBITS k (accL + dL) (accH + dH) (A + C ((ph : ℚ) / (k : ℚ)) * P) ∧
    slotSumQ k (accH + dH) ≤ ((cnt + 1 : ℕ) : ℚ) * (2 : ℚ) ^ 343 := by
  intro rLo rHi dL dH
  have hrLo_le : rLo ≤ 2 ^ RBITS := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right (2 ^ RBITS) hph |>.trans (by rw [mul_comm])
  have hrHi_lt : rHi < 2 ^ 41 := by
    have h1 : 2 ^ RBITS + 1 < 2 ^ 41 := by decide
    omega
  have hrLo_lt : rLo < 2 ^ 41 := lt_of_le_of_lt (Nat.le_succ rLo) hrHi_lt
  have hphi_lt : ∀ j < k, slot BT phi_ j < 2 ^ 341 := fun j hj =>
    nat_lt_two_pow_of_rat (slot_sum_le_of_rat hPsum hj)
  have hplo_le : ∀ j < k, slot BT plo j ≤ slot BT phi_ j := fun j hj => by
    have ⟨h1, h2⟩ := hP.2.2.2.2 j hj; exact_mod_cast le_trans h1 h2
  have hphi_nc : ∀ j < k, slot BT phi_ j * rHi + (2 ^ RBITS - 1) < 2 ^ BT := fun j hj =>
    add_two_pow_lt (k := 382) (mul_two_pow_lt (hphi_lt j hj) hrHi_lt (by decide))
      (two_pow_sub_one_lt_pow (by decide)) (by decide)
  have hphi_mnc : ∀ j < k, slot BT phi_ j * rHi < 2 ^ BT := fun j hj =>
    lt_of_le_of_lt (Nat.le_add_right _ _) (hphi_nc j hj)
  have hplo_mnc : ∀ j < k, slot BT plo j * rLo < 2 ^ BT := fun j hj =>
    lt_of_lt_of_le (mul_two_pow_lt (lt_of_le_of_lt (hplo_le j hj) (hphi_lt j hj)) hrLo_lt rfl)
      (two_pow_mono (by decide))
  have hdL_sl : ∀ j, slot BT dL j = if j < k then slot BT plo j * rLo / 2 ^ RBITS else 0 := fun j => by
    rw [slot_shrFl rbits_le_bt hkR j, slot_mul_scalar bt_pos hP.1 hplo_mnc j]
    split_ifs <;> simp
  have hdH_sl : ∀ j, slot BT dH j =
      if j < k then (slot BT phi_ j * rHi + (2 ^ RBITS - 1)) / 2 ^ RBITS else 0 := fun j => by
    rw [slot_shrCe rbits_le_bt (mul_scalar_lt bt_pos hP.2.1 hphi_mnc) hkR hkLoR (fun i hi => by
      rw [slot_mul_scalar bt_pos hP.2.1 hphi_mnc i]; simp [hi, hphi_nc i hi]) j,
      slot_mul_scalar bt_pos hP.2.1 hphi_mnc j]
    split_ifs <;> simp
  have hdH_sum : slotSumQ k dH ≤ (2 : ℚ) ^ 343 := by
    have hr_q : (rHi : ℚ) / (2 : ℚ) ^ RBITS ≤ 2 := by
      rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 2) RBITS)]
      have : rHi ≤ 2 * 2 ^ RBITS := by have : 1 ≤ 2 ^ RBITS := Nat.one_le_two_pow; omega
      exact_mod_cast this
    have hstep1 : slotSumQ k dH ≤ 2 * slotSumQ k phi_ + (k : ℚ) := by
      calc slotSumQ k dH
          ≤ ∑ j ∈ range k, ((slot BT phi_ j : ℚ) * (rHi : ℚ) / (2 : ℚ) ^ RBITS + 1) := by
            apply sum_le_sum; intro j hj; rw [hdH_sl j]; simp only [mem_range.1 hj, ↓reduceIte]
            have hc := ceil_div_pow_le_add_one (slot BT phi_ j * rHi) RBITS
            rw [Nat.cast_mul] at hc; exact hc
        _ = ((rHi : ℚ) / (2 : ℚ) ^ RBITS) * slotSumQ k phi_ + (k : ℚ) := by
            unfold slotSumQ
            rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, mul_sum]
            congr 1; apply sum_congr rfl; intro j _; ring
        _ ≤ 2 * slotSumQ k phi_ + (k : ℚ) := by
            have := mul_le_mul_of_nonneg_right hr_q (slotSumQ_nonneg k phi_); linarith
    have hk_le : (k : ℚ) ≤ (2 : ℚ) ^ 342 := le_trans (by exact_mod_cast hk2 : (k : ℚ) ≤ 229)
      (le_trans (by norm_num : (229 : ℚ) ≤ (2 : ℚ) ^ 8) (pow_le_pow_right₀ (by norm_num) (by decide)))
    have hp2 : 2 * slotSumQ k phi_ ≤ (2 : ℚ) ^ 342 := by
      have hle := mul_le_mul_of_nonneg_left (le_of_lt hPsum) (by norm_num : (0 : ℚ) ≤ 2)
      rwa [← pow_succ'] at hle
    calc slotSumQ k dH ≤ 2 * slotSumQ k phi_ + (k : ℚ) := hstep1
      _ ≤ (2 : ℚ) ^ 342 + (2 : ℚ) ^ 342 := add_le_add hp2 hk_le
      _ = (2 : ℚ) ^ 343 := two_pow_add_self_q 342
  have hdH_lt : ∀ j < k, slot BT dH j < 2 ^ 352 := fun j hj =>
    nat_lt_two_pow_of_rat (lt_of_le_of_lt
      (le_trans (single_le_sum (f := fun i => (slot BT dH i : ℚ)) (fun _ _ => Nat.cast_nonneg _)
        (mem_range.2 hj)) hdH_sum) (pow_lt_pow_right₀ (by norm_num) (by decide)))
  have haccH_lt : ∀ j < k, slot BT accH j < 2 ^ 352 := fun j hj => by
    have hcnt_lt : (cnt : ℚ) < (2 : ℚ) ^ 8 :=
      lt_of_le_of_lt (by exact_mod_cast hcnt : (cnt : ℚ) ≤ 229) (by norm_num)
    have hq : slotSumQ k accH < (2 : ℚ) ^ 352 := calc
      slotSumQ k accH ≤ (cnt : ℚ) * (2 : ℚ) ^ 343 := hAsum
      _ < (2 : ℚ) ^ 8 * (2 : ℚ) ^ 343 := mul_lt_mul_of_pos_right hcnt_lt (pow_pos (by norm_num) 343)
      _ = (2 : ℚ) ^ 351 := by rw [← pow_add]
      _ < (2 : ℚ) ^ 352 := pow_lt_pow_right₀ (by norm_num) (by decide)
    exact nat_lt_two_pow_of_rat (slot_sum_le_of_rat hq hj)
  have haccL_le : ∀ j < k, slot BT accL j ≤ slot BT accH j := fun j hj => by
    have ⟨h1, h2⟩ := hA.2.2.2.2 j hj; exact_mod_cast le_trans h1 h2
  have hdL_le : ∀ j < k, slot BT dL j ≤ slot BT dH j := fun j hj => by
    rw [hdL_sl j, hdH_sl j]; simp only [hj, ↓reduceIte]
    exact Nat.div_le_div_right (le_trans (Nat.mul_le_mul (hplo_le j hj) (Nat.le_succ rLo)) (Nat.le_add_right _ _))
  have hncH : ∀ j < k, slot BT accH j + slot BT dH j < 2 ^ BT := fun j hj =>
    add_two_pow_lt (haccH_lt j hj) (hdH_lt j hj) (by decide)
  have hncL : ∀ j < k, slot BT accL j + slot BT dL j < 2 ^ BT := fun j hj =>
    add_two_pow_lt (lt_of_le_of_lt (haccL_le j hj) (haccH_lt j hj))
      (lt_of_le_of_lt (hdL_le j hj) (hdH_lt j hj)) (by decide)
  refine ⟨⟨add_lt_no_carry bt_pos hA.1 (shrFl_lt hkR) hncL,
           add_lt_no_carry bt_pos hA.2.1 (shrCe_lt hkR) hncH,
    fun j => by
      rw [coeff_add, coeff_C_mul]
      exact add_nonneg (hA.2.2.1 j)
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hP.2.2.1 j)),
    fun j hj => by rw [coeff_add, coeff_C_mul, hA.2.2.2.1 j hj, hP.2.2.2.1 j hj, mul_zero, add_zero],
    fun j hj => by
      rw [slot_add_no_carry bt_pos hA.1 (shrFl_lt hkR) hncL j,
          slot_add_no_carry bt_pos hA.2.1 (shrCe_lt hkR) hncH j,
          hdL_sl j, hdH_sl j]
      simp only [hj, ↓reduceIte, coeff_add, coeff_C_mul, add_mul, Nat.cast_add]
      constructor
      · apply add_le_add (hA.2.2.2.2 j hj).1
        rw [mul_comm ((ph : ℚ) / (k : ℚ)) (P.coeff j)]
        exact floor_mul_recip_le (by omega) (hP.2.2.1 j) (hP.2.2.2.2 j hj).1
      · apply add_le_add (hA.2.2.2.2 j hj).2
        rw [mul_comm ((ph : ℚ) / (k : ℚ)) (P.coeff j)]
        exact le_ceil_mul_recip (by omega) (hP.2.2.2.2 j hj).2⟩, ?_⟩
  have hsum_add : slotSumQ k (accH + dH) = slotSumQ k accH + slotSumQ k dH := by
    unfold slotSumQ; rw [← sum_add_distrib]
    apply sum_congr rfl; intro j hj
    rw [slot_add_no_carry bt_pos hA.2.1 (shrCe_lt hkR) hncH j]
    simp only [mem_range.1 hj, ↓reduceIte, Nat.cast_add]; rfl
  rw [hsum_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact add_le_add hAsum hdH_sum

lemma powPlus_base1_encl {e k kSh kLoSh : ℕ} (hk2 : k ≤ 229) (he : e < k)
    (hkSh : IsConstMask (2 ^ (BT - SHBITS) - 1) k kSh)
    (hkLo : IsConstMask (2 ^ SHBITS - 1) k kLoSh) :
    let sOne := 2 ^ SHBITS
    let base1 := sOne + 2 ^ (SHBITS - 2) * 2 ^ BT
    let res := powPlusGo kSh kLoSh 9 e base1 base1 sOne sOne
    EnclNN SHBITS (e + 1) res.1 res.2 ((1 + C (1 / 4 : ℚ) * X) ^ e) ∧
    slotSumQ (e + 1) res.2 < (2 : ℚ) ^ 128 := by
  intro sOne base1 res
  have hs_lt : sOne < 2 ^ BT := Nat.pow_lt_pow_right (by norm_num) (by decide)
  have hq_lt : 2 ^ (SHBITS - 2) < 2 ^ BT := Nat.pow_lt_pow_right (by norm_num) (by decide)
  have hb_eq : base1 = ∑ j ∈ range 2, (if j = 0 then sOne else 2 ^ (SHBITS - 2)) * 2 ^ (j * BT) := by
    simp [base1, sum_range_succ]
  have hb_f : ∀ j < 2, (if j = 0 then sOne else 2 ^ (SHBITS - 2)) < 2 ^ BT := fun j _ => by
    split_ifs; exact hs_lt; exact hq_lt
  have hb_sl : ∀ j, slot BT base1 j = if j < 2 then (if j = 0 then sOne else 2 ^ (SHBITS - 2)) else 0 := by
    intro j; rw [hb_eq, slot_sum BT 2 _ hb_f j]
  have hS : EnclNN SHBITS 2 base1 base1 ((1 + C (1 / 4 : ℚ) * X) ^ 1) := by
    refine ⟨by rw [hb_eq]; exact sum_slots_lt BT 2 _ hb_f,
            by rw [hb_eq]; exact sum_slots_lt BT 2 _ hb_f,
      plusQuarter_coeff_nonneg 1,
      fun j hj => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (plusQuarter_natDegree_le 1) (by omega)),
      fun j hj => by
        rw [pow_one, hb_sl j]; rcases j with _ | _ | j'
        · simp only [Nat.zero_lt_two, ↓reduceIte, coeff_add, coeff_one, coeff_C_mul,
            coeff_X_zero, mul_zero, add_zero, one_mul, sOne, Nat.cast_pow, Nat.cast_ofNat, le_refl,
            and_self]
        · simp only [Nat.one_lt_two, ↓reduceIte, one_ne_zero, coeff_add, coeff_one,
            coeff_C_mul, coeff_X_one, mul_one, zero_add, SHBITS]; norm_num
        · omega⟩
  have hA : EnclNN SHBITS 1 sOne sOne ((1 + C (1 / 4 : ℚ) * X) ^ 0) :=
    ⟨by simpa using hs_lt, by simpa using hs_lt, plusQuarter_coeff_nonneg 0,
     fun j hj => by rw [pow_zero, coeff_one]; simp [show j ≠ 0 by omega],
     fun j hj => by
       have : j = 0 := by omega
       subst this; simp [sOne, slot, Nat.mod_eq_of_lt hs_lt]⟩
  have hSsum : slotSumQ 2 base1 ≤ powCap 1 := by
    unfold slotSumQ powCap
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, hb_sl, Nat.zero_lt_two,
      Nat.one_lt_two, ↓reduceIte, one_ne_zero, pow_one, sOne, SHBITS]
    norm_num
  have hAsum : slotSumQ 1 sOne ≤ powCap 0 := by
    simp [slotSumQ, powCap, sOne, slot, Nat.mod_eq_of_lt hs_lt]
  have ⟨he1, he2⟩ := powPlusGo_spec kSh kLoSh k 9 e 0 1 base1 base1 sOne sOne
    hk2 (le_refl 1) (by omega) (by omega) hkSh hkLo hS hA (fun _ => rfl) hSsum hAsum
  simp only [zero_add, mul_one] at he1 he2
  exact ⟨he1, lt_of_le_of_lt he2 (powCap_lt_128 (by omega))⟩

lemma addDivTerm_spec {k h dmax cnt kR kLoR kSh kLoSh kEv kOd loRPat phiTab lp ln hp hn : ℕ}
    {Pp Pn : Polynomial ℚ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ dmax) (hdmax : dmax ≤ 229) (hh : h ∈ k.divisors) (hcnt : cnt ≤ 229)
    (hkR : IsConstMask (2 ^ (BT - RBITS) - 1) k kR)
    (hkLoR : IsConstMask (2 ^ RBITS - 1) k kLoR)
    (hkSh : IsConstMask (2 ^ (BT - SHBITS) - 1) k kSh)
    (hkLoSh : IsConstMask (2 ^ SHBITS - 1) k kLoSh)
    (hkEv : IsParityMask true k kEv)
    (hkOd : IsParityMask false k kOd)
    (hpat : loRPat = 2 ^ RBITS - 1)
    (hphi : phiTab = buildPhiTable dmax 1 0)
    (hacc : EnclPair SHBITS k lp ln hp hn Pp Pn)
    (hhp : slotSumQ k hp ≤ (cnt : ℚ) * (2 : ℚ) ^ 343)
    (hln : slotSumQ k ln ≤ (cnt : ℚ) * (2 : ℚ) ^ 343) :
    let res := addDivTerm k h kR kLoR kSh kLoSh kEv kOd loRPat phiTab lp ln hp hn
    res.1 = true ∧
    EnclPair SHBITS k res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2
      (Pp + divPos k h) (Pn + divNeg k h) ∧
    slotSumQ k res.2.2.2.1 ≤ ((cnt + 1 : ℕ) : ℚ) * (2 : ℚ) ^ 343 ∧
    slotSumQ k res.2.2.1 ≤ ((cnt + 1 : ℕ) : ℚ) * (2 : ℚ) ^ 343 := by
  have hdvd := Nat.dvd_of_mem_divisors hh
  have hh_pos : 1 ≤ h := Nat.pos_of_mem_divisors hh
  have hh_le : h ≤ k := Nat.le_of_dvd (by omega) hdvd
  set m := k / h
  have hm1 : 1 ≤ m := Nat.div_pos hh_le hh_pos
  have hm_le : m ≤ k := Nat.div_le_self k h
  have hget : getPhi phiTab h = h.totient := by
    rw [hphi]; exact getPhi_buildPhiTable hdmax hh_pos (le_trans hh_le hk2)
  have hph_le : h.totient ≤ k := le_trans (Nat.totient_le h) hh_le
  unfold addDivTerm
  dsimp only
  rw [nat_div', hget, nat_shl, nat_shl, one_mul, nat_div']
  cases hh1 : Nat.beq h 1 with
  | true =>
    have heq1 : h = 1 := Nat.eq_of_beq_eq_true hh1
    subst heq1
    dsimp only; rw [nat_sub', nat_add', nat_add', nat_mul', nat_mul', nat_add']
    have ⟨hPt, hPt_sum⟩ := buildPtilde_init hk1 (by omega) hkR hpat
    have hPt_lt : slotSumQ k (buildPtildeGo k kR loRPat (k - 1) 1 loRPat (2 ^ SHBITS) (2 ^ SHBITS)).2 <
        (2 : ℚ) ^ 341 := calc
      _ ≤ (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ (k - 1) := hPt_sum
      _ ≤ (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ 228 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ < (2 : ℚ) ^ 37 * (2 : ℚ) ^ 304 := mul_lt_mul_of_pos_left five_halves_228_lt (by positivity)
      _ = (2 : ℚ) ^ 341 := by rw [← pow_add]
    have ⟨hP', hPsum'⟩ := enclNN_scale_add hk1 (by omega) hph_le hcnt hkR hkLoR hacc.1 hPt hhp hPt_lt
    have hdp : divPos k 1 = C ((Nat.totient 1 : ℚ) / (k : ℚ)) * Ptilde k := by
      unfold divPos; rw [Nat.div_one, Nat.sub_self, evenPow_zero, mul_one]
    have hdn : divNeg k 1 = 0 := by
      unfold divNeg; rw [Nat.div_one, Nat.sub_self, oddPow_zero, mul_zero, zero_mul]
    refine ⟨rfl, ⟨hdp ▸ hP', by rw [hdn, add_zero]; exact hacc.2⟩, hPsum',
      le_trans hln (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ cnt) (by positivity))⟩
  | false =>
    have hh_ge2 : 2 ≤ h := by
      have : h ≠ 1 := fun he => by subst he; simp at hh1
      omega
    have hm_le_114 : m ≤ 114 := by
      have : 2 * m ≤ h * m := Nat.mul_le_mul_right m hh_ge2
      have : h * m = k := Nat.mul_div_cancel' hdvd
      omega
    set e := k - m
    have he_lt : e < k := by omega
    dsimp only; rw [nat_sub', nat_add', nat_shl, nat_shl, nat_sub', one_mul]
    have ⟨hQ, hQsum⟩ := powPlus_base1_encl (e := e) (by omega) he_lt hkSh hkLoSh
    set ql := (powPlusGo kSh kLoSh 9 e (2 ^ SHBITS + 2 ^ (SHBITS - 2) * 2 ^ BT)
                (2 ^ SHBITS + 2 ^ (SHBITS - 2) * 2 ^ BT) (2 ^ SHBITS) (2 ^ SHBITS)).1
    set qh := (powPlusGo kSh kLoSh 9 e (2 ^ SHBITS + 2 ^ (SHBITS - 2) * 2 ^ BT)
                (2 ^ SHBITS + 2 ^ (SHBITS - 2) * 2 ^ BT) (2 ^ SHBITS) (2 ^ SHBITS)).2
    have hQw : EnclNN SHBITS k ql qh ((1 + C (1 / 4 : ℚ) * X) ^ e) := enclNN_widen (by omega) hQ
    have hQsum_k : slotSumQ k qh < (2 : ℚ) ^ 128 := by
      have heq : slotSumQ k qh = slotSumQ (e + 1) qh := by
        unfold slotSumQ; symm; exact sum_subset (range_mono (by omega)) fun j _ hnot => by
          rw [slot_eq_zero_of_lt hQ.2.1 (by rw [mem_range] at hnot; omega), Nat.cast_zero]
      rw [heq]; exact hQsum
    have ⟨hEv, hEv_s⟩ := enclNN_parity_slice true hQw hkEv
    have ⟨hOd, hOd_s⟩ := enclNN_parity_slice false hQw hkOd
    simp only [↓reduceIte, Bool.false_eq_true] at hEv hOd
    have hEv_lt : slotSumQ k (Nat.land qh kEv) < (2 : ℚ) ^ 128 := lt_of_le_of_lt hEv_s hQsum_k
    have hOd_lt : slotSumQ k (Nat.land qh kOd) < (2 : ℚ) ^ 128 := lt_of_le_of_lt hOd_s hQsum_k
    cases hm_eq : Nat.beq m 1 with
    | true =>
      have hm1' : m = 1 := Nat.eq_of_beq_eq_true hm_eq
      dsimp only; rw [nat_add', nat_add', nat_add', nat_add', nat_mul', nat_mul', nat_mul', nat_mul', nat_add']
      have h128_341 : (2 : ℚ) ^ 128 < (2 : ℚ) ^ 341 := pow_lt_pow_right₀ (by norm_num) (by decide)
      have ⟨hP', hPsum'⟩ := enclNN_scale_add hk1 (by omega) hph_le hcnt hkR hkLoR hacc.1 hEv hhp
        (lt_trans hEv_lt h128_341)
      have ⟨hN', hNsum'⟩ := enclNN_scale_add hk1 (by omega) hph_le hcnt hkR hkLoR hacc.2 hOd hln
        (lt_trans hOd_lt h128_341)
      have hPt1 : Ptilde m = 1 := by rw [hm1']; simp [Ptilde]
      have hdp : divPos k h = C ((h.totient : ℚ) / (k : ℚ)) * evenPow e := by
        unfold divPos; change _ * Ptilde m = _; rw [hPt1, mul_one]
      have hdn : divNeg k h = C ((h.totient : ℚ) / (k : ℚ)) * oddPow e := by
        unfold divNeg; change _ * Ptilde m = _; rw [hPt1, mul_one]
      exact ⟨rfl, ⟨hdp ▸ hP', hdn ▸ hN'⟩, hPsum', hNsum'⟩
    | false =>
      dsimp only; rw [nat_mul', nat_sub']
      have hmR : IsConstMask (2 ^ (BT - RBITS) - 1) m (lowBits kR (m * BT)) :=
        isConstMask_lowBits hkR hm_le
      have ⟨hPt, hPt_sum⟩ := buildPtilde_init hm1 (by omega) hmR hpat
      set plo := (buildPtildeGo m (lowBits kR (m * BT)) loRPat (m - 1) 1 loRPat (2 ^ SHBITS) (2 ^ SHBITS)).1
      set phi_ := (buildPtildeGo m (lowBits kR (m * BT)) loRPat (m - 1) 1 loRPat (2 ^ SHBITS) (2 ^ SHBITS)).2
      have hPt_lt : slotSumQ m phi_ < (2 : ℚ) ^ 189 := calc
        slotSumQ m phi_ ≤ (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ (m - 1) := hPt_sum
        _ ≤ (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ 114 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
        _ < (2 : ℚ) ^ 37 * (2 : ℚ) ^ 152 := mul_lt_mul_of_pos_left five_halves_114_lt (by positivity)
        _ = (2 : ℚ) ^ 189 := by rw [← pow_add]
      have hslice_encl : ∀ (mask : ℕ) (P : Polynomial ℚ),
          EnclNN SHBITS k (Nat.land ql mask) (Nat.land qh mask) P →
          (∀ j, e + 1 ≤ j → slot BT (Nat.land ql mask) j = 0 ∧ slot BT (Nat.land qh mask) j = 0) →
          (∀ j, e + 1 ≤ j → P.coeff j = 0) →
          slotSumQ k (Nat.land qh mask) < (2 : ℚ) ^ 128 →
          EnclNN SHBITS k (shrFl (plo * Nat.land ql mask) SHBITS kSh)
            (shrCe (phi_ * Nat.land qh mask) SHBITS kSh kLoSh) (P * Ptilde m) ∧
          slotSumQ k (shrCe (phi_ * Nat.land qh mask) SHBITS kSh kLoSh) < (2 : ℚ) ^ 341 := by
        intro mask P hM hMz hMp hMs
        have hlt_e : ∀ x, (∀ j, e + 1 ≤ j → slot BT x j = 0) → x < 2 ^ ((e + 1) * BT) := fun x hx =>
          lt_two_pow_of_testBit_eq_false fun i hi => by
            have hb' : i % BT < BT := Nat.mod_lt i bt_pos
            have hj' : e + 1 ≤ i / BT := (Nat.le_div_iff_mul_le bt_pos).2 hi
            have hij : i / BT * BT + i % BT = i := by have := Nat.div_add_mod i BT; linarith
            have htb := congrArg (fun n => n.testBit (i % BT)) (hx (i / BT) hj')
            rw [testBit_slot, Nat.zero_testBit] at htb; simpa [hb', hij] using htb
        have hMe : EnclNN SHBITS (e + 1) (Nat.land ql mask) (Nat.land qh mask) P :=
          ⟨hlt_e _ (fun j hj => (hMz j hj).1), hlt_e _ (fun j hj => (hMz j hj).2),
           hM.2.2.1, hMp, fun j hj => hM.2.2.2.2 j (by omega)⟩
        have hphi_k : slotSumQ k phi_ = slotSumQ m phi_ := by
          unfold slotSumQ; symm; exact sum_subset (range_mono hm_le) fun j _ hnot => by
            rw [slot_eq_zero_of_lt hPt.2.1 (by rw [mem_range] at hnot; omega), Nat.cast_zero]
        have hnc : ∀ j < k,
            (∑ i ∈ range (j + 1), slot BT phi_ i * slot BT (Nat.land qh mask) (j - i)) +
              (2 ^ SHBITS - 1) < 2 ^ BT := fun j hj => by
          have hq : ((∑ i ∈ range (j + 1), slot BT phi_ i * slot BT (Nat.land qh mask) (j - i) : ℕ) : ℚ) <
              (2 : ℚ) ^ 317 := by
            have h1 := le_trans
              (single_le_sum (f := fun t => ((∑ i ∈ range (t + 1),
                slot BT phi_ i * slot BT (Nat.land qh mask) (t - i) : ℕ) : ℚ))
                (fun _ _ => Nat.cast_nonneg _) (mem_range.2 hj))
              (slotSumQ_conv_le k phi_ (Nat.land qh mask))
            rw [hphi_k] at h1
            calc _ ≤ slotSumQ m phi_ * slotSumQ k (Nat.land qh mask) := h1
              _ < (2 : ℚ) ^ 189 * (2 : ℚ) ^ 128 :=
                  mul_lt_mul'' hPt_lt hMs (slotSumQ_nonneg _ _) (slotSumQ_nonneg _ _)
              _ = (2 : ℚ) ^ 317 := by rw [← pow_add]
          exact add_two_pow_lt (k := 317) (nat_lt_two_pow_of_rat hq)
            (two_pow_sub_one_lt_pow (by decide)) (by decide)
        have hm_e : m + (e + 1) ≤ k + 1 := by omega
        have hmul := (enclNN_mul_shr hm_e hPt hMe hkSh hkLoSh hnc).1
        rw [mul_comm (Ptilde m) P] at hmul
        refine ⟨hmul, ?_⟩
        have hsb := slotSumQ_shrCe_mul_le hm_e hm_le (by omega) hPt hMe hkSh hkLoSh hnc
        have hms_e : slotSumQ (e + 1) (Nat.land qh mask) < (2 : ℚ) ^ 128 :=
          lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
            (fun _ _ _ => Nat.cast_nonneg _)) hMs
        have hprod : slotSumQ m phi_ * slotSumQ (e + 1) (Nat.land qh mask) < (2 : ℚ) ^ 317 := by
          rw [show (317 : ℕ) = 189 + 128 by decide, pow_add]
          exact mul_lt_mul'' hPt_lt hms_e (slotSumQ_nonneg _ _) (slotSumQ_nonneg _ _)
        have hk_lt : (k : ℚ) < (2 : ℚ) ^ 317 := lt_of_le_of_lt (by exact_mod_cast hk2 : (k : ℚ) ≤ dmax)
          (lt_of_le_of_lt (by exact_mod_cast hdmax : (dmax : ℚ) ≤ 229)
            (lt_of_lt_of_le (by norm_num : (229 : ℚ) < (2 : ℚ) ^ 8)
              (pow_le_pow_right₀ (by norm_num) (by decide))))
        have hdiv : slotSumQ m phi_ * slotSumQ (e + 1) (Nat.land qh mask) / (2 : ℚ) ^ SHBITS <
            (2 : ℚ) ^ 317 := lt_of_le_of_lt
          (div_le_self (mul_nonneg (slotSumQ_nonneg _ _) (slotSumQ_nonneg _ _))
            (one_le_pow₀ (by norm_num))) hprod
        calc slotSumQ k (shrCe (phi_ * Nat.land qh mask) SHBITS kSh kLoSh)
            ≤ slotSumQ m phi_ * slotSumQ (e + 1) (Nat.land qh mask) / (2 : ℚ) ^ SHBITS + (k : ℚ) := hsb
          _ < (2 : ℚ) ^ 317 + (2 : ℚ) ^ 317 := add_lt_add hdiv hk_lt
          _ = (2 : ℚ) ^ 318 := two_pow_add_self_q 317
          _ < (2 : ℚ) ^ 341 := pow_lt_pow_right₀ (by norm_num) (by decide)
      have hz_land : ∀ mask j, e + 1 ≤ j →
          slot BT (Nat.land ql mask) j = 0 ∧ slot BT (Nat.land qh mask) j = 0 := fun mask j hj => by
        rw [slot_land, slot_land, slot_eq_zero_of_lt hQ.1 hj, slot_eq_zero_of_lt hQ.2.1 hj]; simp
      have ⟨hPEv, hPEv_s⟩ := hslice_encl kEv (evenPow e) hEv (hz_land kEv)
        (fun j hj => by rw [coeff_evenPow]; split_ifs; exact hQ.2.2.2.1 j hj; rfl) hEv_lt
      have ⟨hPOd, hPOd_s⟩ := hslice_encl kOd (oddPow e) hOd (hz_land kOd)
        (fun j hj => by rw [coeff_oddPow]; split_ifs; exact hQ.2.2.2.1 j hj; rfl) hOd_lt
      rw [nat_add', nat_add', nat_add', nat_add', nat_mul', nat_mul', nat_mul', nat_mul',
          nat_mul', nat_mul', nat_mul', nat_mul', nat_add']
      have ⟨hP', hPsum'⟩ := enclNN_scale_add hk1 (by omega) hph_le hcnt hkR hkLoR hacc.1 hPEv hhp hPEv_s
      have ⟨hN', hNsum'⟩ := enclNN_scale_add hk1 (by omega) hph_le hcnt hkR hkLoR hacc.2 hPOd hln hPOd_s
      have hdp : C ((h.totient : ℚ) / (k : ℚ)) * (evenPow e * Ptilde m) = divPos k h := by
        unfold divPos; ring
      have hdn : C ((h.totient : ℚ) / (k : ℚ)) * (oddPow e * Ptilde m) = divNeg k h := by
        unfold divNeg; ring
      exact ⟨rfl, ⟨hdp ▸ hP', hdn ▸ hN'⟩, hPsum', hNsum'⟩

/-! ### 2. `buildJ1DSqrt_spec`, `buildJ2DTree_spec`, and `swarLeaf_spec` -/

/-- Exact divisor-pair invariant set visited by `buildJ1DSqrt` before index `h`. -/
def visitedDivs (k h : ℕ) : Finset ℕ :=
  k.divisors.filter fun d => d < h ∨ k / d < h

lemma visitedDivs_one (k : ℕ) : visitedDivs k 1 = ∅ := by
  ext d; simp only [visitedDivs, mem_filter, notMem_empty, iff_false, not_and]
  intro hd
  have h1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)
  have h2 : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd)) h1
  omega

lemma visitedDivs_full {k h : ℕ} (hh : k < h * h) : visitedDivs k h = k.divisors := by
  ext d; simp only [visitedDivs, mem_filter, and_iff_left_iff_imp]
  intro hd; by_contra hnot; push Not at hnot
  have hmul : d * (k / d) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have : h * h ≤ d * (k / d) := Nat.mul_le_mul hnot.1 hnot.2
  omega

lemma visitedDivs_step_not_dvd {k h : ℕ} (hnd : ¬ h ∣ k) :
    visitedDivs k (h + 1) = visitedDivs k h := by
  ext d; simp only [visitedDivs, mem_filter, and_congr_right_iff]
  intro hd; constructor
  · rintro (h1 | h2)
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h1) with rfl | hlt
      · exact absurd (Nat.dvd_of_mem_divisors hd) hnd
      · exact Or.inl hlt
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h2) with he | hlt
      · exfalso; apply hnd
        exact ⟨d, by rw [← he, mul_comm, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]⟩
      · exact Or.inr hlt
  · rintro (h1 | h2) <;> [exact Or.inl (by omega); exact Or.inr (by omega)]

lemma visitedDivs_step_dvd_eq {k h : ℕ} (hdvd : h ∣ k) (hk : 1 ≤ k) (heq : h = k / h) :
    visitedDivs k (h + 1) = insert h (visitedDivs k h) ∧ h ∉ visitedDivs k h := by
  have hmem : h ∈ k.divisors := Nat.mem_divisors.2 ⟨hdvd, by omega⟩
  refine ⟨?_, by simp [visitedDivs, ← heq]⟩
  ext d; simp only [visitedDivs, mem_filter, mem_insert]; constructor
  · rintro ⟨hd, h1 | h2⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h1) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hd, Or.inl hlt⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h2) with he | hlt
      · left
        have hm1 : d * h = k := by rw [← he, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
        have hm2 : h * h = k := by conv_rhs => rw [← Nat.mul_div_cancel' hdvd, ← heq]
        have hhpos : 0 < h := Nat.pos_of_mem_divisors hmem
        exact Nat.eq_of_mul_eq_mul_right hhpos (hm1.trans hm2.symm)
      · exact Or.inr ⟨hd, Or.inr hlt⟩
  · rintro (rfl | ⟨hd, h1 | h2⟩)
    · exact ⟨hmem, Or.inl (by omega)⟩
    · exact ⟨hd, Or.inl (by omega)⟩
    · exact ⟨hd, Or.inr (by omega)⟩

lemma visitedDivs_step_dvd_ne {k h : ℕ} (hdvd : h ∣ k) (hk : 1 ≤ k) (hle : h * h ≤ k)
    (hne : h ≠ k / h) :
    visitedDivs k (h + 1) = insert (k / h) (insert h (visitedDivs k h)) ∧
    h ∉ visitedDivs k h ∧ k / h ∉ insert h (visitedDivs k h) := by
  have hpos : 0 < h := Nat.pos_of_dvd_of_pos hdvd hk
  have hmul : h * (k / h) = k := Nat.mul_div_cancel' hdvd
  have hlt_h2 : h < k / h := by
    have : h ≤ k / h := (Nat.le_div_iff_mul_le hpos).2 (by simpa [mul_comm] using hle)
    omega
  have hdiv2 : k / h ∣ k := ⟨h, by rw [mul_comm, hmul]⟩
  have hmem1 : h ∈ k.divisors := Nat.mem_divisors.2 ⟨hdvd, by omega⟩
  have hmem2 : k / h ∈ k.divisors := Nat.mem_divisors.2 ⟨hdiv2, by omega⟩
  have hkk : k / (k / h) = h := Nat.div_eq_of_eq_mul_left (by omega) (by rw [hmul])
  refine ⟨?_, by simp only [visitedDivs, mem_filter, not_and]; intro _; omega,
          by simp only [mem_insert, visitedDivs, mem_filter, hkk]; omega⟩
  ext d; simp only [visitedDivs, mem_filter, mem_insert]; constructor
  · rintro ⟨hd, h1 | h2⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h1) with rfl | hlt
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hd, Or.inl hlt⟩)
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h2) with he | hlt
      · left
        have hm1 : d * h = k := by rw [← he, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
        exact Nat.eq_of_mul_eq_mul_right hpos (hm1.trans (by rw [mul_comm, hmul]))
      · exact Or.inr (Or.inr ⟨hd, Or.inr hlt⟩)
  · rintro (rfl | rfl | ⟨hd, h1 | h2⟩)
    · exact ⟨hmem2, Or.inr (by rw [hkk]; omega)⟩
    · exact ⟨hmem1, Or.inl (by omega)⟩
    · exact ⟨hd, Or.inl (by omega)⟩
    · exact ⟨hd, Or.inr (by omega)⟩

/-- Row bit-cap predicate checked explicitly by `slotBoundOk` in `buildJ1DSqrt`. -/
def RowCap (len cap x : ℕ) : Prop :=
  x < 2 ^ (len * BT) ∧ ∀ j < len, slot BT x j < 2 ^ cap

lemma rowBitCap_le_bt {k : ℕ} (hk : k ≤ 229) : rowBitCap k ≤ BT := by
  unfold rowBitCap BT; rw [nat_add', nat_div', nat_mul']; omega

lemma buildJ1DSqrt_spec (k dmax kR kLoR kSh kLoSh kEv kOd kOne loRPat phiTab rem h lp ln hp hn : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ dmax) (hdmax : dmax ≤ 229)
    (hh1 : 1 ≤ h) (hcover : k < (h + rem) * (h + rem))
    (hkR : IsConstMask (2 ^ (BT - RBITS) - 1) k kR)
    (hkLoR : IsConstMask (2 ^ RBITS - 1) k kLoR)
    (hkSh : IsConstMask (2 ^ (BT - SHBITS) - 1) k kSh)
    (hkLoSh : IsConstMask (2 ^ SHBITS - 1) k kLoSh)
    (hkEv : IsParityMask true k kEv) (hkOd : IsParityMask false k kOd)
    (hkOne : IsConstMask 1 k kOne) (hpat : loRPat = 2 ^ RBITS - 1)
    (hphi : phiTab = buildPhiTable dmax 1 0)
    (hacc : EnclPair SHBITS k lp ln hp hn
      (∑ d ∈ visitedDivs k h, divPos k d) (∑ d ∈ visitedDivs k h, divNeg k d))
    (hhp : slotSumQ k hp ≤ ((visitedDivs k h).card : ℚ) * (2 : ℚ) ^ 343)
    (hln : slotSumQ k ln ≤ ((visitedDivs k h).card : ℚ) * (2 : ℚ) ^ 343)
    {rlp rln rhp rhn : ℕ}
    (hok : buildJ1DSqrt k kR kLoR kSh kLoSh kEv kOd kOne loRPat phiTab rem h lp ln hp hn =
      (true, rlp, rln, rhp, rhn)) :
    EnclPair SHBITS k rlp rln rhp rhn (kJpos k) (kJneg k) ∧
    RowCap k (rowBitCap k) rlp ∧ RowCap k (rowBitCap k) rln ∧
    RowCap k (rowBitCap k) rhp ∧ RowCap k (rowBitCap k) rhn := by
  have hcard_le : ∀ s : Finset ℕ, s ⊆ k.divisors → s.card ≤ 229 := fun s hs => by
    have h1 : s.card ≤ k.divisors.card := card_le_card hs
    have h2 : k.divisors ⊆ Icc 1 k := fun d hd =>
      mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
    have h3 : k.divisors.card ≤ (Icc 1 k).card := card_le_card h2
    simp only [Nat.card_Icc] at h3; omega
  have hfinish : ∀ h' lp' ln' hp' hn', k < h' * h' →
      EnclPair SHBITS k lp' ln' hp' hn'
        (∑ d ∈ visitedDivs k h', divPos k d) (∑ d ∈ visitedDivs k h', divNeg k d) →
      (slotBoundOk lp' k (rowBitCap k) kOne && slotBoundOk ln' k (rowBitCap k) kOne &&
       slotBoundOk hp' k (rowBitCap k) kOne && slotBoundOk hn' k (rowBitCap k) kOne) = true →
      EnclPair SHBITS k lp' ln' hp' hn' (kJpos k) (kJneg k) ∧
      RowCap k (rowBitCap k) lp' ∧ RowCap k (rowBitCap k) ln' ∧
      RowCap k (rowBitCap k) hp' ∧ RowCap k (rowBitCap k) hn' := fun h' lp' ln' hp' hn' hlt he hb => by
    simp only [Bool.and_eq_true] at hb
    rw [visitedDivs_full hlt] at he
    have hcap := rowBitCap_le_bt (le_trans hk2 hdmax)
    exact ⟨he, slotBoundOk_spec hkOne hcap hb.1.1.1, slotBoundOk_spec hkOne hcap hb.1.1.2,
           slotBoundOk_spec hkOne hcap hb.1.2, slotBoundOk_spec hkOne hcap hb.2⟩
  induction rem generalizing h lp ln hp hn with
  | zero =>
    unfold buildJ1DSqrt at hok; simp only [Prod.mk.injEq] at hok
    rcases hok with ⟨hb, rfl, rfl, rfl, rfl⟩
    exact hfinish h lp ln hp hn (by simpa using hcover) hacc hb
  | succ r ih =>
    unfold buildJ1DSqrt at hok; dsimp only at hok
    cases hsq : Nat.ble (Nat.mul h h) k with
    | false =>
      rw [hsq] at hok; simp only [Prod.mk.injEq] at hok
      rcases hok with ⟨hb, rfl, rfl, rfl, rfl⟩
      exact hfinish h lp ln hp hn (by rw [nat_mul'] at hsq; exact nat_lt_of_ble_false hsq) hacc hb
    | true =>
      rw [hsq] at hok; dsimp only at hok
      have hhle : h * h ≤ k := by rw [nat_mul'] at hsq; exact Nat.le_of_ble_eq_true hsq
      have hcov' : k < (h + 1 + r) * (h + 1 + r) := by
        rwa [show h + (r + 1) = h + 1 + r by omega] at hcover
      cases hmod : Nat.beq (Nat.mod k h) 0 with
      | false =>
        rw [hmod] at hok; dsimp only at hok; rw [nat_add'] at hok
        have hnd : ¬ h ∣ k := fun hd => by
          have : k % h = 0 := Nat.mod_eq_zero_of_dvd hd
          rw [nat_mod', this] at hmod; cases hmod
        rw [← visitedDivs_step_not_dvd hnd] at hacc hhp hln
        exact ih (h + 1) lp ln hp hn (by omega) hcov' hacc hhp hln hok
      | true =>
        rw [hmod] at hok; dsimp only at hok
        have hdvd : h ∣ k := Nat.dvd_of_mod_eq_zero (by rw [← nat_mod']; exact Nat.eq_of_beq_eq_true hmod)
        have hmem1 : h ∈ k.divisors := Nat.mem_divisors.2 ⟨hdvd, by omega⟩
        have hc1 := hcard_le (visitedDivs k h) (filter_subset _ _)
        have hstep1 := addDivTerm_spec hk1 hk2 hdmax hmem1 hc1 hkR hkLoR hkSh hkLoSh
          hkEv hkOd hpat hphi hacc hhp hln
        set res1 := addDivTerm k h kR kLoR kSh kLoSh kEv kOd loRPat phiTab lp ln hp hn
        rcases hres1 : res1 with ⟨ok1, lp1, ln1, hp1, hn1⟩
        rw [hres1] at hstep1 hok
        have : ok1 = true := hstep1.1; subst this
        dsimp only at hok; rw [nat_div'] at hok
        cases heq : Nat.beq h (k / h) with
        | true =>
          rw [heq] at hok; dsimp only at hok
          have ⟨hvs, hnm⟩ := visitedDivs_step_dvd_eq hdvd hk1 (Nat.eq_of_beq_eq_true heq)
          have hcard' : (visitedDivs k (h + 1)).card = (visitedDivs k h).card + 1 := by
            rw [hvs, card_insert_of_notMem hnm]
          have hsp : ∑ d ∈ visitedDivs k (h + 1), divPos k d =
              (∑ d ∈ visitedDivs k h, divPos k d) + divPos k h := by
            rw [hvs, sum_insert hnm, add_comm]
          have hsn : ∑ d ∈ visitedDivs k (h + 1), divNeg k d =
              (∑ d ∈ visitedDivs k h, divNeg k d) + divNeg k h := by
            rw [hvs, sum_insert hnm, add_comm]
          have hst1_e := hstep1.2.1; rw [← hsp, ← hsn] at hst1_e
          have hst1_h := hstep1.2.2.1; rw [← hcard'] at hst1_h
          have hst1_l := hstep1.2.2.2; rw [← hcard'] at hst1_l
          exact ih (h + 1) lp1 ln1 hp1 hn1 (by omega) hcov' hst1_e hst1_h hst1_l hok
        | false =>
          rw [heq] at hok; dsimp only at hok
          have hne : h ≠ k / h := fun he => by
            have hrf : Nat.beq h h = true := Nat.beq_refl h
            conv_lhs at hrf => arg 2; rw [he]
            rw [hrf] at heq; cases heq
          have ⟨hvs, hnm1, hnm2⟩ := visitedDivs_step_dvd_ne hdvd hk1 hhle hne
          have hmem2 : k / h ∈ k.divisors := Nat.mem_divisors.2
            ⟨⟨h, by rw [mul_comm, Nat.mul_div_cancel' hdvd]⟩, by omega⟩
          have hc2 : (visitedDivs k h).card + 1 ≤ 229 := by
            rw [← card_insert_of_notMem hnm1]
            exact hcard_le _ (insert_subset hmem1 (filter_subset _ _))
          have hstep2 := addDivTerm_spec hk1 hk2 hdmax hmem2 hc2 hkR hkLoR hkSh hkLoSh
            hkEv hkOd hpat hphi hstep1.2.1 hstep1.2.2.1 hstep1.2.2.2
          set res2 := addDivTerm k (k / h) kR kLoR kSh kLoSh kEv kOd loRPat phiTab lp1 ln1 hp1 hn1
          rcases hres2 : res2 with ⟨ok2, lp2, ln2, hp2, hn2⟩
          rw [hres2] at hstep2 hok
          have : ok2 = true := hstep2.1; subst this
          dsimp only at hok
          have hcard' : (visitedDivs k (h + 1)).card = (visitedDivs k h).card + 1 + 1 := by
            rw [hvs, card_insert_of_notMem hnm2, card_insert_of_notMem hnm1]
          have hsp : ∑ d ∈ visitedDivs k (h + 1), divPos k d =
              (∑ d ∈ visitedDivs k h, divPos k d) + divPos k h + divPos k (k / h) := by
            rw [hvs, sum_insert hnm2, sum_insert hnm1]; ring
          have hsn : ∑ d ∈ visitedDivs k (h + 1), divNeg k d =
              (∑ d ∈ visitedDivs k h, divNeg k d) + divNeg k h + divNeg k (k / h) := by
            rw [hvs, sum_insert hnm2, sum_insert hnm1]; ring
          have hst2_e := hstep2.2.1; rw [← hsp, ← hsn] at hst2_e
          have hst2_h := hstep2.2.2.1; rw [← hcard'] at hst2_h
          have hst2_l := hstep2.2.2.2; rw [← hcard'] at hst2_l
          exact ih (h + 1) lp2 ln2 hp2 hn2 (by omega) hcov' hst2_e hst2_h hst2_l hok

/-- 2D-packed enclosure specification for rows `lo .. lo + len - 1` of `kJpos, kJneg`. -/
def JPacked (dmax bu lo len lp2 lm2 hp2 hm2 : ℕ) : Prop :=
  lp2 < 2 ^ (len * bu) ∧ lm2 < 2 ^ (len * bu) ∧ hp2 < 2 ^ (len * bu) ∧ hm2 < 2 ^ (len * bu) ∧
  ∀ i < len,
    let k := lo + i
    if 1 ≤ k ∧ k ≤ dmax then
      EnclPair SHBITS k (slot bu lp2 i) (slot bu lm2 i) (slot bu hp2 i) (slot bu hm2 i)
        (kJpos k) (kJneg k) ∧
      RowCap k (rowBitCap k) (slot bu lp2 i) ∧ RowCap k (rowBitCap k) (slot bu lm2 i) ∧
      RowCap k (rowBitCap k) (slot bu hp2 i) ∧ RowCap k (rowBitCap k) (slot bu hm2 i)
    else
      slot bu lp2 i = 0 ∧ slot bu lm2 i = 0 ∧ slot bu hp2 i = 0 ∧ slot bu hm2 i = 0

lemma concat_2d_lt {bu h len x1 x2 : ℕ} (hle : h ≤ len)
    (h1 : x1 < 2 ^ (h * bu)) (h2 : x2 < 2 ^ ((len - h) * bu)) :
    x1 + x2 * 2 ^ (h * bu) < 2 ^ (len * bu) := by
  have heq : (len - h) * bu + h * bu = len * bu := by rw [← add_mul, Nat.sub_add_cancel hle]
  calc x1 + x2 * 2 ^ (h * bu)
      < 2 ^ (h * bu) + x2 * 2 ^ (h * bu) := Nat.add_lt_add_right h1 _
    _ = (x2 + 1) * 2 ^ (h * bu) := by ring
    _ ≤ 2 ^ ((len - h) * bu) * 2 ^ (h * bu) := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (len * bu) := by rw [← pow_add, heq]

lemma slot_concat_2d {bu h len x1 x2 i : ℕ} (hbu : 0 < bu) (hle : h ≤ len)
    (h1 : x1 < 2 ^ (h * bu)) (h2 : x2 < 2 ^ ((len - h) * bu)) (hi : i < len) :
    slot bu (x1 + x2 * 2 ^ (h * bu)) i = if i < h then slot bu x1 i else slot bu x2 (i - h) := by
  have h1' : x1 < 2 ^ (len * bu) := lt_of_lt_of_le h1 (two_pow_mono (Nat.mul_le_mul_right bu hle))
  have h2' : x2 * 2 ^ (h * bu) < 2 ^ (len * bu) := by
    have heq : (len - h) * bu + h * bu = len * bu := by rw [← add_mul, Nat.sub_add_cancel hle]
    rw [← heq, pow_add]; exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
  have hsh : ∀ j, slot bu (x2 * 2 ^ (h * bu)) j = if h ≤ j then slot bu x2 (j - h) else 0 := fun j => by
    simpa [Nat.shiftLeft_eq] using slot_shiftLeft_mul bu x2 h j
  have hnc : ∀ j < len, slot bu x1 j + slot bu (x2 * 2 ^ (h * bu)) j < 2 ^ bu := fun j _ => by
    rw [hsh j]; split_ifs with hj
    · rw [slot_eq_zero_of_lt h1 hj, zero_add]; exact slot_lt bu x2 _
    · rw [add_zero]; exact slot_lt bu x1 j
  rw [slot_add_no_carry hbu h1' h2' hnc i]; simp only [hi, ↓reduceIte, hsh i]
  by_cases hih : i < h
  · simp [hih, show ¬ (h ≤ i) by omega]
  · simp [hih, show h ≤ i by omega, slot_eq_zero_of_lt h1 (Nat.le_of_not_lt hih)]

private lemma buildJ2DTree_one (dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab
    f lo : ℕ) :
    buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab (f + 1) lo 1 =
      match Nat.beq lo 0 with
      | true => (true, 0, 0, 0, 0)
      | false =>
        match Nat.ble lo dmax with
        | false => (true, 0, 0, 0, 0)
        | true =>
          let kBits := lo * BT
          buildJ1DSqrt lo (lowBits rMask kBits) (lowBits loR kBits) (lowBits shMask kBits)
            (lowBits loSh kBits) (lowBits evMask kBits) (lowBits odMask kBits)
            (lowBits oneMask kBits) loRPat phiTab 16 1 0 0 0 0 := rfl

private lemma buildJ2DTree_two_add (dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab
    f lo n : ℕ) :
    buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab (f + 1) lo (n + 2) =
      match Nat.ble lo dmax with
      | false => (true, 0, 0, 0, 0)
      | true =>
        let h := Nat.shiftRight (n + 2) 1
        let sh := h * bu
        match buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab f lo h with
        | (false, _, _, _, _) => (false, 0, 0, 0, 0)
        | (true, lp1, lm1, hp1, hm1) =>
          match buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab f
                  (lo + h) (n + 2 - h) with
          | (false, _, _, _, _) => (false, 0, 0, 0, 0)
          | (true, lp2, lm2, hp2, hm2) =>
            (true, lp1 + Nat.shiftLeft lp2 sh, lm1 + Nat.shiftLeft lm2 sh,
                   hp1 + Nat.shiftLeft hp2 sh, hm1 + Nat.shiftLeft hm2 sh) := rfl

lemma buildJ2DTree_spec (dmax stride bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab
    fuel lo len : ℕ)
    (hdmax : dmax ≤ 229) (hst : dmax < stride) (hbu : bu = BT * stride)
    (hfuel : ∀ f', fuel = f' → len < 2 ^ f' ∧ (len = 0 ∨ ∃ k, len = 2 ^ k))
    (hrM : IsConstMask (2 ^ (BT - RBITS) - 1) stride rMask)
    (hloR : IsConstMask (2 ^ RBITS - 1) stride loR)
    (hshM : IsConstMask (2 ^ (BT - SHBITS) - 1) stride shMask)
    (hloSh : IsConstMask (2 ^ SHBITS - 1) stride loSh)
    (hevM : IsParityMask true stride evMask)
    (hodM : IsParityMask false stride odMask)
    (honeM : IsConstMask 1 stride oneMask)
    (hpat : loRPat = 2 ^ RBITS - 1) (hphi : phiTab = buildPhiTable dmax 1 0)
    {lp2 lm2 hp2 hm2 : ℕ}
    (hok : buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab fuel lo len =
      (true, lp2, lm2, hp2, hm2)) :
    JPacked dmax bu lo len lp2 lm2 hp2 hm2 := by
  have hbu_pos : 0 < bu := by rw [hbu]; nlinarith [bt_pos]
  have hzero_pack : ∀ lo' len', (∀ i < len', ¬ (1 ≤ lo' + i ∧ lo' + i ≤ dmax)) →
      JPacked dmax bu lo' len' 0 0 0 0 := fun lo' len' h =>
    ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _, fun i hi => by
      simp [h i hi, slot]⟩
  induction fuel generalizing lo len lp2 lm2 hp2 hm2 with
  | zero =>
    have hlt := (hfuel 0 rfl).1
    have h0 : len = 0 := by simp at hlt; omega
    subst h0
    unfold buildJ2DTree at hok; simp only [Prod.mk.injEq] at hok
    rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
    exact hzero_pack lo 0 (fun i hi => by omega)
  | succ f ih =>
    rcases len with _ | _ | n
    · unfold buildJ2DTree at hok; simp only [Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
      exact hzero_pack lo 0 (fun i hi => by omega)
    · change buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab
        (f + 1) lo 1 = _ at hok
      rw [buildJ2DTree_one] at hok; dsimp only at hok
      cases hlo0 : Nat.beq lo 0 with
      | true =>
        rw [hlo0] at hok; simp only [Prod.mk.injEq] at hok
        rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
        have : lo = 0 := Nat.eq_of_beq_eq_true hlo0
        exact hzero_pack lo 1 (fun i hi => by omega)
      | false =>
        rw [hlo0] at hok; dsimp only at hok
        have hlo1 : 1 ≤ lo := by cases lo with | zero => simp at hlo0 | succ _ => omega
        cases hle : Nat.ble lo dmax with
        | false =>
          rw [hle] at hok; simp only [Prod.mk.injEq] at hok
          rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
          have : dmax < lo := nat_lt_of_ble_false hle
          exact hzero_pack lo 1 (fun i hi => by omega)
        | true =>
          rw [hle] at hok; dsimp only at hok
          have hlo_d : lo ≤ dmax := Nat.le_of_ble_eq_true hle
          have hlo_st : lo ≤ stride := by omega
          have hzero_encl : EnclPair SHBITS lo 0 0 0 0
              (∑ d ∈ visitedDivs lo 1, divPos lo d) (∑ d ∈ visitedDivs lo 1, divNeg lo d) := by
            rw [visitedDivs_one, sum_empty, sum_empty]
            exact ⟨⟨Nat.two_pow_pos _, Nat.two_pow_pos _, fun _ => by simp, fun _ _ => by simp,
                    fun _ _ => by simp [slot]⟩,
                   ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, fun _ => by simp, fun _ _ => by simp,
                    fun _ _ => by simp [slot]⟩⟩
          have hres := buildJ1DSqrt_spec lo dmax
            (lowBits rMask (lo * BT)) (lowBits loR (lo * BT)) (lowBits shMask (lo * BT))
            (lowBits loSh (lo * BT)) (lowBits evMask (lo * BT)) (lowBits odMask (lo * BT))
            (lowBits oneMask (lo * BT)) loRPat phiTab 16 1 0 0 0 0
            hlo1 hlo_d hdmax (le_refl 1) (by omega)
            (isConstMask_lowBits hrM hlo_st) (isConstMask_lowBits hloR hlo_st)
            (isConstMask_lowBits hshM hlo_st) (isConstMask_lowBits hloSh hlo_st)
            (isParityMask_lowBits hevM hlo_st) (isParityMask_lowBits hodM hlo_st)
            (isConstMask_lowBits honeM hlo_st) hpat hphi hzero_encl
            (by simp [slotSumQ, slot]) (by simp [slotSumQ, slot]) hok
          have hlt_bu : ∀ x, x < 2 ^ (lo * BT) → x < 2 ^ bu := fun x hx =>
            lt_of_lt_of_le hx (two_pow_mono (by rw [hbu, mul_comm lo BT]; exact Nat.mul_le_mul_left BT hlo_st))
          have h1l := hlt_bu lp2 hres.1.1.1
          have h1m := hlt_bu lm2 hres.1.2.2.1
          have h1h := hlt_bu hp2 hres.1.1.2.1
          have h1n := hlt_bu hm2 hres.1.2.1
          refine ⟨by simpa using h1l, by simpa using h1m, by simpa using h1h, by simpa using h1n,
            fun i hi => ?_⟩
          have : i = 0 := by omega
          subst this
          simp only [add_zero, hlo1, hlo_d, and_self, ↓reduceIte, slot, zero_mul, pow_zero,
            Nat.div_one, Nat.mod_eq_of_lt h1l, Nat.mod_eq_of_lt h1m, Nat.mod_eq_of_lt h1h,
            Nat.mod_eq_of_lt h1n]
          exact hres
    · rw [buildJ2DTree_two_add] at hok; dsimp only at hok
      cases hle : Nat.ble lo dmax with
      | false =>
        rw [hle] at hok; simp only [Prod.mk.injEq] at hok
        rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
        have : dmax < lo := nat_lt_of_ble_false hle
        exact hzero_pack lo (n + 2) (fun i _ => by omega)
      | true =>
        rw [hle] at hok; dsimp only at hok
        simp only [nat_shr, pow_one, nat_shl] at hok
        set h := (n + 2) / 2
        have ⟨hflt, hpow⟩ := hfuel (f + 1) rfl
        rcases hpow with h0 | ⟨k, hk⟩
        · omega
        rcases k with _ | k'
        · simp at hk
        have hheq : h = 2 ^ k' := by change (n + 2) / 2 = 2 ^ k'; rw [hk, pow_succ']; omega
        have hreq : n + 2 - h = 2 ^ k' := by rw [hk, hheq, pow_succ']; omega
        have hklt : 2 ^ k' < 2 ^ f := by rw [hk, pow_succ', pow_succ'] at hflt; omega
        have hh_le : h ≤ n + 2 := by omega
        have hf1 : ∀ f', f = f' → h < 2 ^ f' ∧ (h = 0 ∨ ∃ m, h = 2 ^ m) := fun f' he => by
          subst he; exact ⟨hheq ▸ hklt, Or.inr ⟨k', hheq⟩⟩
        have hf2 : ∀ f', f = f' → n + 2 - h < 2 ^ f' ∧ (n + 2 - h = 0 ∨ ∃ m, n + 2 - h = 2 ^ m) :=
          fun f' he => by subst he; exact ⟨hreq ▸ hklt, Or.inr ⟨k', hreq⟩⟩
        rcases hL : buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab
            f lo h with ⟨okL, lp1, lm1, hp1, hm1⟩
        rw [hL] at hok; cases okL; · cases hok
        dsimp only at hok
        rcases hR : buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab
            f (lo + h) (n + 2 - h) with ⟨okR, lpR, lmR, hpR, hmR⟩
        rw [hR] at hok; cases okR; · cases hok
        simp only [Prod.mk.injEq] at hok
        rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
        have jpL := ih lo h hf1 hL
        have jpR := ih (lo + h) (n + 2 - h) hf2 hR
        refine ⟨concat_2d_lt hh_le jpL.1 jpR.1, concat_2d_lt hh_le jpL.2.1 jpR.2.1,
                concat_2d_lt hh_le jpL.2.2.1 jpR.2.2.1, concat_2d_lt hh_le jpL.2.2.2.1 jpR.2.2.2.1,
          fun i hi => ?_⟩
        rw [slot_concat_2d hbu_pos hh_le jpL.1 jpR.1 hi,
            slot_concat_2d hbu_pos hh_le jpL.2.1 jpR.2.1 hi,
            slot_concat_2d hbu_pos hh_le jpL.2.2.1 jpR.2.2.1 hi,
            slot_concat_2d hbu_pos hh_le jpL.2.2.2.1 jpR.2.2.2.1 hi]
        by_cases hih : i < h
        · simp only [hih, ↓reduceIte]; exact jpL.2.2.2.2 i hih
        · simp only [hih, ↓reduceIte]
          have hsub := jpR.2.2.2.2 (i - h) (by omega)
          rwa [show lo + h + (i - h) = lo + i by omega] at hsub

/-! ### 3. Positive/Negative Coordinate Split & `swarLeaf_spec` -/

/-- Nonnegative coordinate part of `Atilde d`. -/
noncomputable def Apos (d : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range d, C (max ((Atilde d).coeff j) 0) * X ^ j

/-- Single negative scalar part `max (-(Atilde d).coeff 1) 0` (nonzero only at `j = 1`). -/
noncomputable def Aneg1 (d : ℕ) : ℚ :=
  max (-((Atilde d).coeff 1)) 0

/-- Negative polynomial part `Aneg1 d · X`. -/
noncomputable def Aneg (d : ℕ) : Polynomial ℚ :=
  C (Aneg1 d) * X

lemma coeff_Apos (d j : ℕ) :
    (Apos d).coeff j = if j < d then max ((Atilde d).coeff j) 0 else 0 := by
  unfold Apos; change lcoeff ℚ j _ = _; rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j < d
  · rw [sum_eq_single j]
    · simp [hj]
    · intro b _ hbj; simp [show j ≠ b by omega]
    · intro hnot; exfalso; exact hnot (mem_range.2 hj)
  · rw [sum_eq_zero]
    · simp [hj]
    · intro b hb; rw [mem_range] at hb; simp [show j ≠ b by omega]

lemma coeff_Aneg (d j : ℕ) : (Aneg d).coeff j = if j = 1 then Aneg1 d else 0 := by
  unfold Aneg; rw [coeff_C_mul, coeff_X]
  by_cases h : j = 1
  · subst h; simp
  · simp [h, Ne.symm h]

lemma Aneg1_one : Aneg1 1 = 0 := by
  unfold Aneg1; rw [Atilde_coeff]; simp

lemma Apos_sub_Aneg {d : ℕ} (hnn : ∀ j < d, j ≠ 1 → 0 ≤ (Atilde d).coeff j) :
    Apos d - Aneg d = Atilde d := by
  ext j; rw [coeff_sub, coeff_Apos, coeff_Aneg]
  by_cases hj : j < d
  · by_cases h1 : j = 1
    · subst h1; simp only [hj, ↓reduceIte, Aneg1]
      rcases le_total 0 ((Atilde d).coeff 1) with h | h
      · simp [h, show -((Atilde d).coeff 1) ≤ 0 ↔ 0 ≤ (Atilde d).coeff 1 by constructor <;> intro x <;> linarith]
      · simp [h]
    · simp only [hj, h1, ↓reduceIte, sub_zero, max_eq_left (hnn j hj h1)]
  · simp only [hj, ↓reduceIte]
    have haz : (Atilde d).coeff j = 0 := by rw [Atilde_coeff]; simp [hj]
    rw [haz]; split_ifs with h1
    · subst h1; simp [Aneg1, haz]
    · simp

/-- Exact interval split lemma for slot `j = 1` with disjoint `(lp1, ln1)` and `(hp1, hn1)`. -/
lemma split_slot1_sound {x : ℚ} {qLP1 qLN1 qHP1 qHN1 : ℕ}
    (hlo : (qLP1 : ℚ) - (qLN1 : ℚ) ≤ x) (hhi : x ≤ (qHP1 : ℚ) - (qHN1 : ℚ)) :
    let lp1 := if qLN1 ≤ qLP1 then qLP1 - qLN1 else 0
    let ln1 := if qLN1 ≤ qLP1 then 0 else qLN1 - qLP1
    let hp1 := if qHN1 ≤ qHP1 then qHP1 - qHN1 else 0
    let hn1 := if qHN1 ≤ qHP1 then 0 else qHN1 - qHP1
    ((lp1 : ℚ) - (ln1 : ℚ) = (qLP1 : ℚ) - (qLN1 : ℚ)) ∧
    (lp1 : ℚ) ≤ max x 0 ∧ max x 0 ≤ (hp1 : ℚ) ∧
    (hn1 : ℚ) ≤ max (-x) 0 ∧ max (-x) 0 ≤ (ln1 : ℚ) := by
  intro lp1 ln1 hp1 hn1
  have hL : (lp1 : ℚ) - (ln1 : ℚ) = (qLP1 : ℚ) - (qLN1 : ℚ) := by
    dsimp only [lp1, ln1]; split_ifs with h
    · rw [Nat.cast_sub h]; simp
    · rw [Nat.cast_sub (by omega)]; ring
  have hH : (hp1 : ℚ) - (hn1 : ℚ) = (qHP1 : ℚ) - (qHN1 : ℚ) := by
    dsimp only [hp1, hn1]; split_ifs with h
    · rw [Nat.cast_sub h]; simp
    · rw [Nat.cast_sub (by omega)]; ring
  have hdisjL : lp1 = 0 ∨ ln1 = 0 := by dsimp only [lp1, ln1]; split_ifs <;> simp
  have hdisjH : hp1 = 0 ∨ hn1 = 0 := by dsimp only [hp1, hn1]; split_ifs <;> simp
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · rcases hdisjL with hl | hn
    · rw [hl, Nat.cast_zero]; exact le_max_right _ _
    · rw [hn, Nat.cast_zero, sub_zero] at hL; exact le_trans (by linarith) (le_max_left _ _)
  · exact max_le (by linarith [show (0 : ℚ) ≤ (hn1 : ℚ) from Nat.cast_nonneg _]) (Nat.cast_nonneg _)
  · rcases hdisjH with hh | hn
    · rw [hh, Nat.cast_zero, zero_sub] at hH; exact le_trans (by linarith) (le_max_left _ _)
    · rw [hn, Nat.cast_zero]; exact le_max_right _ _
  · exact max_le (by linarith [show (0 : ℚ) ≤ (lp1 : ℚ) from Nat.cast_nonneg _]) (Nat.cast_nonneg _)

/-- Exact per-degree postcondition of `swarLeaf` on `1 ≤ d ≤ 229`. -/
def AGoodRow (d alp ahp aln1 ahn1 : ℕ) : Prop :=
  EnclNN SHBITS d alp ahp (Apos d) ∧
  RowCap d (rowBitCap d) alp ∧ RowCap d (rowBitCap d) ahp ∧
  aln1 < 2 ^ rowBitCap d ∧ ahn1 < 2 ^ rowBitCap d ∧
  (aln1 : ℚ) ≤ Aneg1 d * (2 : ℚ) ^ SHBITS ∧ Aneg1 d * (2 : ℚ) ^ SHBITS ≤ (ahn1 : ℚ) ∧
  (d = 1 → aln1 = 0 ∧ ahn1 = 0) ∧
  (∀ j < d, j ≠ 1 → 0 ≤ (Atilde d).coeff j) ∧
  (4 ≤ d → (∀ j < d, j ≠ 1 → 0 < a_coeff d j) ∧ 0 < 4 * a_coeff d 1 + a_coeff d 2)

/-- Post-division body of `swarLeaf`, taking already-computed quotients as plain arguments
    so Lean's kernel typechecks without exponential `let`-unfolding. -/
private def swarLeafPost (d rowOne rowTop uLP uLN uHP uHN : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  let qLP1 := getSlot uLP 1; let qLN1 := getSlot uLN 1
  let qHP1 := getSlot uHP 1; let qHN1 := getSlot uHN 1
  let (lp1, ln1) := match Nat.ble qLN1 qLP1 with
    | true => (Nat.sub qLP1 qLN1, 0) | false => (0, Nat.sub qLN1 qLP1)
  let (hp1, hn1) := match Nat.ble qHN1 qHP1 with
    | true => (Nat.sub qHP1 qHN1, 0) | false => (0, Nat.sub qHN1 qHP1)
  let rLP := clearSlot1 uLP; let rLN := clearSlot1 uLN
  let rHP := clearSlot1 uHP; let rHN := clearSlot1 uHN
  let cap := rowBitCap d
  let alp := Nat.add (Nat.sub rLP rLN) (Nat.shiftLeft lp1 BT)
  let ahp := Nat.add (Nat.sub rHP rHN) (Nat.shiftLeft hp1 BT)
  let okCap := slotBoundOk alp d cap rowOne && slotBoundOk ahp d cap rowOne &&
               Nat.beq (Nat.shiftRight ln1 cap) 0 && Nat.beq (Nat.shiftRight hn1 cap) 0
  match Nat.ble d 3 with
  | true =>
    let ok := okCap && swarGe rLP rLN rowTop && swarGe rHP rHN rowTop
    (ok, alp, ahp, hn1, ln1)
  | false =>
    let okPos := swarGe rLP (Nat.add rLN (clearSlot1 rowOne)) rowTop
    let okHi  := swarGe rHP rHN rowTop
    let rL2 := Nat.sub (getSlot rLP 2) (getSlot rLN 2)
    let okTail := Nat.ble (Nat.add ln1 1) (Nat.add lp1 rL2)
    (okCap && okPos && okHi && okTail, alp, ahp, hn1, ln1)

private lemma swarLeafPost_spec {d uOne uTop uLP uLN uHP uHN alp ahp aln1 ahn1 : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 229)
    (hrOne : IsConstMask 1 d uOne) (hrTop : IsConstMask (2 ^ (BT - 1)) d uTop)
    (hqLP_lt : uLP < 2 ^ (d * BT)) (hqLN_lt : uLN < 2 ^ (d * BT))
    (hqHP_lt : uHP < 2 ^ (d * BT)) (hqHN_lt : uHN < 2 ^ (d * BT))
    (hqLP_340 : ∀ j < d, slot BT uLP j < 2 ^ 340)
    (hqLN_340 : ∀ j < d, slot BT uLN j < 2 ^ 340)
    (hqHP_340 : ∀ j < d, slot BT uHP j < 2 ^ 340)
    (hqHN_340 : ∀ j < d, slot BT uHN j < 2 ^ 340)
    (hAt_encl : ∀ j < d,
      (slot BT uLP j : ℚ) - (slot BT uLN j : ℚ) ≤ (Atilde d).coeff j * (2 : ℚ) ^ SHBITS ∧
      (Atilde d).coeff j * (2 : ℚ) ^ SHBITS ≤ (slot BT uHP j : ℚ) - (slot BT uHN j : ℚ))
    (hok : swarLeafPost d uOne uTop uLP uLN uHP uHN = (true, alp, ahp, aln1, ahn1)) :
    AGoodRow d alp ahp aln1 ahn1 := by
  have hrLP_lt : clearSlot1 uLP < 2 ^ (d * BT) := clearSlot1_lt hqLP_lt
  have hrLN_lt : clearSlot1 uLN < 2 ^ (d * BT) := clearSlot1_lt hqLN_lt
  have hrHP_lt : clearSlot1 uHP < 2 ^ (d * BT) := clearSlot1_lt hqHP_lt
  have hrHN_lt : clearSlot1 uHN < 2 ^ (d * BT) := clearSlot1_lt hqHN_lt
  have htop_r : ∀ x, (∀ j < d, slot BT x j < 2 ^ 340) →
      ∀ j < d, slot BT (clearSlot1 x) j < 2 ^ 340 := fun x hx j hj => by
    rw [slot_clearSlot1]; split_ifs; exact Nat.two_pow_pos 340; exact hx j hj
  have hrLP_340 := htop_r uLP hqLP_340
  have hrLN_340 := htop_r uLN hqLN_340
  have hrHP_340 := htop_r uHP hqHP_340
  have hrHN_340 := htop_r uHN hqHN_340
  have h340_bt1 : ∀ a, a < 2 ^ 340 → a < 2 ^ (BT - 1) := fun a ha =>
    lt_of_lt_of_le ha (two_pow_mono (by decide))
  set lp1 := if slot BT uLN 1 ≤ slot BT uLP 1 then slot BT uLP 1 - slot BT uLN 1 else 0
  set ln1 := if slot BT uLN 1 ≤ slot BT uLP 1 then 0 else slot BT uLN 1 - slot BT uLP 1
  set hp1 := if slot BT uHN 1 ≤ slot BT uHP 1 then slot BT uHP 1 - slot BT uHN 1 else 0
  set hn1 := if slot BT uHN 1 ≤ slot BT uHP 1 then 0 else slot BT uHN 1 - slot BT uHP 1
  have hsplit1 : ((lp1 : ℚ) - (ln1 : ℚ) = (slot BT uLP 1 : ℚ) - (slot BT uLN 1 : ℚ)) ∧
      (lp1 : ℚ) ≤ max ((Atilde d).coeff 1 * (2 : ℚ) ^ SHBITS) 0 ∧
      max ((Atilde d).coeff 1 * (2 : ℚ) ^ SHBITS) 0 ≤ (hp1 : ℚ) ∧
      (hn1 : ℚ) ≤ max (-((Atilde d).coeff 1 * (2 : ℚ) ^ SHBITS)) 0 ∧
      max (-((Atilde d).coeff 1 * (2 : ℚ) ^ SHBITS)) 0 ≤ (ln1 : ℚ) := by
    by_cases hd_gt1 : 1 < d
    · exact split_slot1_sound (hAt_encl 1 hd_gt1).1 (hAt_encl 1 hd_gt1).2
    · have hd_eq1 : d = 1 := by omega
      have h0 : slot BT uLP 1 = 0 ∧ slot BT uLN 1 = 0 ∧ slot BT uHP 1 = 0 ∧ slot BT uHN 1 = 0 :=
        ⟨slot_eq_zero_of_lt hqLP_lt (by omega), slot_eq_zero_of_lt hqLN_lt (by omega),
         slot_eq_zero_of_lt hqHP_lt (by omega), slot_eq_zero_of_lt hqHN_lt (by omega)⟩
      have haz : (Atilde d).coeff 1 = 0 := by rw [Atilde_coeff]; simp [hd_eq1]
      dsimp only [lp1, ln1, hp1, hn1]
      rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, haz, zero_mul]
      simp
  have hmax_pos : max ((Atilde d).coeff 1 * (2 : ℚ) ^ SHBITS) 0 =
      max ((Atilde d).coeff 1) 0 * (2 : ℚ) ^ SHBITS := by
    rw [max_mul_of_nonneg _ _ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ SHBITS), zero_mul]
  have hmax_neg : max (-((Atilde d).coeff 1 * (2 : ℚ) ^ SHBITS)) 0 =
      Aneg1 d * (2 : ℚ) ^ SHBITS := by
    unfold Aneg1
    rw [show -((Atilde d).coeff 1 * (2 : ℚ) ^ SHBITS) = -((Atilde d).coeff 1) * (2 : ℚ) ^ SHBITS by ring,
        max_mul_of_nonneg _ _ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ SHBITS), zero_mul]
  set rLP := clearSlot1 uLP; set rLN := clearSlot1 uLN
  set rHP := clearSlot1 uHP; set rHN := clearSlot1 uHN
  have h_build : (slotBoundOk (rLP - rLN + lp1 * 2 ^ BT) d (rowBitCap d) uOne &&
      slotBoundOk (rHP - rHN + hp1 * 2 ^ BT) d (rowBitCap d) uOne &&
      Nat.beq (Nat.shiftRight ln1 (rowBitCap d)) 0 &&
      Nat.beq (Nat.shiftRight hn1 (rowBitCap d)) 0) = true →
      (∀ j < d, slot BT rLN j ≤ slot BT rLP j) →
      (∀ j < d, slot BT rHN j ≤ slot BT rHP j) →
      (4 ≤ d → (∀ j < d, j ≠ 1 → 0 < a_coeff d j) ∧ 0 < 4 * a_coeff d 1 + a_coeff d 2) →
      AGoodRow d (rLP - rLN + lp1 * 2 ^ BT) (rHP - rHN + hp1 * 2 ^ BT) hn1 ln1 := by
    intro hcap_b hgeL hgeH hpos4
    simp only [Bool.and_eq_true] at hcap_b
    have hrc := rowBitCap_le_bt hd2
    have hcapL := slotBoundOk_spec hrOne hrc hcap_b.1.1.1
    have hcapH := slotBoundOk_spec hrOne hrc hcap_b.1.1.2
    have hlt_shr : ∀ x, Nat.beq (Nat.shiftRight x (rowBitCap d)) 0 = true → x < 2 ^ rowBitCap d := by
      intro x hx; have hd0 : x / 2 ^ rowBitCap d = 0 := by rw [← nat_shr]; exact Nat.eq_of_beq_eq_true hx
      by_contra hge; push Not at hge
      have := Nat.div_pos hge (Nat.two_pow_pos (rowBitCap d)); omega
    have hln_lt := hlt_shr ln1 hcap_b.1.2
    have hhn_lt := hlt_shr hn1 hcap_b.2
    have hd1_z : d = 1 → hn1 = 0 ∧ ln1 = 0 := fun h1 => by
      subst h1
      simp [hn1, ln1, slot_eq_zero_of_lt hqLP_lt (le_refl 1), slot_eq_zero_of_lt hqLN_lt (le_refl 1),
            slot_eq_zero_of_lt hqHP_lt (le_refl 1), slot_eq_zero_of_lt hqHN_lt (le_refl 1)]
    have hnn_all : ∀ j < d, j ≠ 1 → 0 ≤ (Atilde d).coeff j := fun j hj h1 => by
      have hle := hgeL j hj
      simp only [rLP, rLN, slot_clearSlot1, h1, ↓reduceIte] at hle
      have he := (hAt_encl j hj).1
      have hq : (0 : ℚ) ≤ (Atilde d).coeff j * (2 : ℚ) ^ SHBITS := by
        have : (slot BT uLN j : ℚ) ≤ (slot BT uLP j : ℚ) := by exact_mod_cast hle
        linarith
      exact nonneg_of_mul_nonneg_left hq (by positivity)
    have hsl_sub_add : ∀ a b c : ℕ, a < 2 ^ (d * BT) → b < 2 ^ (d * BT) →
        slot BT a 1 = 0 → slot BT b 1 = 0 → (∀ j < d, slot BT b j ≤ slot BT a j) →
        c < 2 ^ BT → (d = 1 → c = 0) →
        ∀ j < d, slot BT (a - b + c * 2 ^ BT) j = if j = 1 then c else slot BT a j - slot BT b j := by
      intro a b c ha hb ha1 hb1 hle hc hc1 j hj
      rcases eq_or_lt_of_le hd1 with rfl | hd2'
      · have hj0 : j = 0 := by omega
        rw [hc1 rfl, zero_mul, add_zero, slot_sub_no_borrow bt_pos ha hb hle j]; simp [hj0]
      · have hc_lt : c * 2 ^ BT < 2 ^ (d * BT) := calc
          c * 2 ^ BT < 2 ^ BT * 2 ^ BT := Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos BT)
          _ = 2 ^ (2 * BT) := by rw [← pow_add, two_mul]
          _ ≤ 2 ^ (d * BT) := two_pow_mono (Nat.mul_le_mul_right BT (by omega))
        have hsh : ∀ i, slot BT (c * 2 ^ BT) i = if i = 1 then c else 0 := fun i => by
          have := slot_shiftLeft_mul BT c 1 i
          rw [Nat.shiftLeft_eq, one_mul] at this; rw [this]
          rcases i with _ | _ | i'
          · simp
          · simp [slot, Nat.mod_eq_of_lt hc]
          · simp only [show ¬ (i' + 2 = 1) by omega, ↓reduceIte, show 1 ≤ i' + 2 by omega,
              show i' + 2 - 1 = i' + 1 by omega]
            exact slot_eq_zero_of_lt (len := 1) (by simpa using hc) (by omega)
        have hnc : ∀ i < d, slot BT (a - b) i + slot BT (c * 2 ^ BT) i < 2 ^ BT := fun i hi => by
          rw [slot_sub_no_borrow bt_pos ha hb hle i, hsh i]; simp only [hi, ↓reduceIte]
          split_ifs with hi1
          · subst hi1; rw [ha1, hb1]; simpa using hc
          · rw [add_zero]; exact lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt BT a i)
        rw [slot_add_no_carry bt_pos (lt_of_le_of_lt (Nat.sub_le _ _) ha) hc_lt hnc j,
            slot_sub_no_borrow bt_pos ha hb hle j, hsh j]; simp only [hj, ↓reduceIte]
        split_ifs with hj1
        · subst hj1; simp [ha1, hb1]
        · simp
    have hlp1_lt : lp1 < 2 ^ BT := by
      dsimp only [lp1]; split_ifs
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt BT uLP 1)
      · exact Nat.two_pow_pos BT
    have hhp1_lt : hp1 < 2 ^ BT := by
      dsimp only [hp1]; split_ifs
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt BT uHP 1)
      · exact Nat.two_pow_pos BT
    refine ⟨⟨hcapL.1, hcapH.1,
      fun j => by rw [coeff_Apos]; split_ifs; exact le_max_right _ _; exact le_refl 0,
      fun j hj => by rw [coeff_Apos]; simp [show ¬ (j < d) by omega],
      fun j hj => ?_⟩, hcapL, hcapH, hhn_lt, hln_lt,
      hmax_neg ▸ hsplit1.2.2.2.1, hmax_neg ▸ hsplit1.2.2.2.2, hd1_z, hnn_all, hpos4⟩
    rw [hsl_sub_add rLP rLN lp1 hrLP_lt hrLN_lt (by simp [rLP, slot_clearSlot1])
          (by simp [rLN, slot_clearSlot1]) hgeL hlp1_lt
          (fun h1 => by subst h1; simp [lp1, slot_eq_zero_of_lt hqLP_lt (le_refl 1)]) j hj,
        hsl_sub_add rHP rHN hp1 hrHP_lt hrHN_lt (by simp [rHP, slot_clearSlot1])
          (by simp [rHN, slot_clearSlot1]) hgeH hhp1_lt
          (fun h1 => by subst h1; simp [hp1, slot_eq_zero_of_lt hqHP_lt (le_refl 1)]) j hj,
        coeff_Apos]
    simp only [hj, ↓reduceIte]
    by_cases hj1 : j = 1
    · subst hj1; simp only [↓reduceIte]; exact ⟨hmax_pos ▸ hsplit1.2.1, hmax_pos ▸ hsplit1.2.2.1⟩
    · simp only [hj1, ↓reduceIte, rLP, rLN, rHP, rHN, slot_clearSlot1,
        max_eq_left (hnn_all j hj hj1)]
      have hl1 : slot BT uLN j ≤ slot BT uLP j := by
        simpa [rLP, rLN, slot_clearSlot1, hj1] using hgeL j hj
      have hh1 : slot BT uHN j ≤ slot BT uHP j := by
        simpa [rHP, rHN, slot_clearSlot1, hj1] using hgeH j hj
      rw [Nat.cast_sub hl1, Nat.cast_sub hh1]; exact hAt_encl j hj
  unfold swarLeafPost at hok
  have hs1 : (match Nat.ble (getSlot uLN 1) (getSlot uLP 1) with
      | true => (Nat.sub (getSlot uLP 1) (getSlot uLN 1), 0)
      | false => (0, Nat.sub (getSlot uLN 1) (getSlot uLP 1))) = (lp1, ln1) := by
    rw [getSlot_eq_slot, getSlot_eq_slot, nat_sub', nat_sub']
    cases hb : Nat.ble (slot BT uLN 1) (slot BT uLP 1) with
    | true => simp [lp1, ln1, Nat.le_of_ble_eq_true hb]
    | false => have := nat_lt_of_ble_false hb; simp [lp1, ln1, show ¬ (slot BT uLN 1 ≤ slot BT uLP 1) by omega]
  have hs2 : (match Nat.ble (getSlot uHN 1) (getSlot uHP 1) with
      | true => (Nat.sub (getSlot uHP 1) (getSlot uHN 1), 0)
      | false => (0, Nat.sub (getSlot uHN 1) (getSlot uHP 1))) = (hp1, hn1) := by
    rw [getSlot_eq_slot, getSlot_eq_slot, nat_sub', nat_sub']
    cases hb : Nat.ble (slot BT uHN 1) (slot BT uHP 1) with
    | true => simp [hp1, hn1, Nat.le_of_ble_eq_true hb]
    | false => have := nat_lt_of_ble_false hb; simp [hp1, hn1, show ¬ (slot BT uHN 1 ≤ slot BT uHP 1) by omega]
  dsimp only at hok
  rw [hs1, hs2] at hok
  dsimp only at hok
  simp only [nat_add', nat_sub', nat_shl] at hok
  cases hd3 : Nat.ble d 3 with
  | true =>
    have hd_le3 : d ≤ 3 := Nat.le_of_ble_eq_true hd3
    rw [hd3] at hok; simp only [Prod.mk.injEq] at hok
    rcases hok with ⟨hb, rfl, rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true] at hb
    exact h_build (by simp only [Bool.and_eq_true]; exact hb.1.1)
      (swarGe_spec (fun j hj => h340_bt1 _ (hrLP_340 j hj))
        (fun j hj => h340_bt1 _ (hrLN_340 j hj)) hrTop hb.1.2)
      (swarGe_spec (fun j hj => h340_bt1 _ (hrHP_340 j hj))
        (fun j hj => h340_bt1 _ (hrHN_340 j hj)) hrTop hb.2)
      (fun h4 => by omega)
  | false =>
    have hd_ge4 : 4 ≤ d := by have := nat_lt_of_ble_false hd3; omega
    rw [hd3] at hok; simp only [Prod.mk.injEq] at hok
    rcases hok with ⟨hb, rfl, rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true] at hb
    have h1_lt_340 : 1 < 2 ^ 340 := Nat.one_lt_two_pow (by decide)
    have hrLN1_nc : ∀ j < d, slot BT rLN j + slot BT (clearSlot1 uOne) j < 2 ^ BT := fun j hj => by
      rw [slot_clearSlot1 (x := uOne), hrOne.2 j]; simp only [hj, ↓reduceIte]
      exact add_two_pow_lt (k := 340) (hrLN_340 j hj)
        (by split_ifs; exact Nat.two_pow_pos 340; exact h1_lt_340) (by decide)
    have hrLN1_top : ∀ j < d, slot BT (rLN + clearSlot1 uOne) j < 2 ^ (BT - 1) := fun j hj => by
      rw [slot_add_no_carry bt_pos hrLN_lt (clearSlot1_lt hrOne.1) hrLN1_nc j]
      simp only [hj, ↓reduceIte]
      rw [slot_clearSlot1 (x := uOne), hrOne.2 j]; simp only [hj, ↓reduceIte]
      exact add_two_pow_lt (k := 340) (hrLN_340 j hj)
        (by split_ifs; exact Nat.two_pow_pos 340; exact h1_lt_340) (by decide)
    have hpos_ge := swarGe_spec (fun j hj => h340_bt1 _ (hrLP_340 j hj)) hrLN1_top hrTop hb.1.1.2
    have hgeL : ∀ j < d, slot BT rLN j ≤ slot BT rLP j := fun j hj => by
      have hp := hpos_ge j hj
      rw [slot_add_no_carry bt_pos hrLN_lt (clearSlot1_lt hrOne.1) hrLN1_nc j] at hp
      simp only [hj, ↓reduceIte] at hp; omega
    have hgeH := swarGe_spec (fun j hj => h340_bt1 _ (hrHP_340 j hj))
      (fun j hj => h340_bt1 _ (hrHN_340 j hj)) hrTop hb.1.2
    refine h_build (by simp only [Bool.and_eq_true]; exact hb.1.1.1) hgeL hgeH (fun _ => ⟨fun j hj hj1 => ?_, ?_⟩)
    · have hp := hpos_ge j hj
      rw [slot_add_no_carry bt_pos hrLN_lt (clearSlot1_lt hrOne.1) hrLN1_nc j] at hp
      simp only [hj, ↓reduceIte, slot_clearSlot1, hj1, hrOne.2 j, rLP, rLN] at hp
      have h1 : (1 : ℚ) ≤ (slot BT uLP j : ℚ) - (slot BT uLN j : ℚ) := by
        have : ((slot BT uLN j + 1 : ℕ) : ℚ) ≤ (slot BT uLP j : ℚ) := by exact_mod_cast hp
        push_cast at this; linarith
      have he := (hAt_encl j hj).1
      rw [Atilde_coeff] at he; simp only [hj, ↓reduceIte] at he
      exact pos_of_mul_pos_right
        (pos_of_mul_pos_left (by linarith : (0 : ℚ) < (1 / 4 : ℚ) ^ j * a_coeff d j * (2 : ℚ) ^ SHBITS)
          (by positivity)) (by positivity)
    · have htail : ln1 + 1 ≤ lp1 + (slot BT rLP 2 - slot BT rLN 2) := by
        simpa [getSlot_eq_slot] using Nat.le_of_ble_eq_true hb.2
      have h2d : 2 < d := by omega
      have h1d : 1 < d := by omega
      have hge2 := hgeL 2 h2d
      simp only [rLP, rLN, slot_clearSlot1, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at htail hge2
      have ht_q : (1 : ℚ) ≤ ((lp1 : ℚ) - (ln1 : ℚ)) +
          ((slot BT uLP 2 : ℚ) - (slot BT uLN 2 : ℚ)) := by
        have h' : ((ln1 + 1 : ℕ) : ℚ) ≤ ((lp1 + (slot BT uLP 2 - slot BT uLN 2) : ℕ) : ℚ) := by
          exact_mod_cast htail
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_sub hge2] at h'; linarith
      rw [hsplit1.1] at ht_q
      have he1 := (hAt_encl 1 h1d).1; have he2 := (hAt_encl 2 h2d).1
      rw [Atilde_coeff] at he1 he2; simp only [h1d, h2d, ↓reduceIte] at he1 he2
      have hsum_pos : (0 : ℚ) <
          ((1 / 4 : ℚ) ^ 1 * a_coeff d 1 + (1 / 4 : ℚ) ^ 2 * a_coeff d 2) *
            (2 : ℚ) ^ SHBITS := by linarith
      have hsum_q : (0 : ℚ) < (1 / 4 : ℚ) * a_coeff d 1 + (1 / 16 : ℚ) * a_coeff d 2 := by
        have := pos_of_mul_pos_left hsum_pos (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ SHBITS)
        norm_num at this ⊢; linarith
      linarith

lemma swarLeaf_spec {d stride divMask loDiv mask4 lo2 oneMask topMask
    jlp jlm jhp jhm slp slm shp shm alp ahp aln1 ahn1 : ℕ}
    {Sp Sn : Polynomial ℚ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 229) (hst : d ≤ stride)
    (hdivM : IsConstMask (2 ^ (BT - (SHBITS + RBITS)) - 1) stride divMask)
    (hloDiv : IsConstMask (2 ^ (SHBITS + RBITS) - 1) stride loDiv)
    (hm4 : IsConstMask (2 ^ (BT - 2) - 1) stride mask4)
    (hlo2 : IsConstMask 3 stride lo2)
    (hone : IsConstMask 1 stride oneMask)
    (htop : IsConstMask (2 ^ (BT - 1)) stride topMask)
    (hJ : EnclPair SHBITS d jlp jlm jhp jhm (kJpos d) (kJneg d))
    (hJcap : RowCap d (rowBitCap d) jlp ∧ RowCap d (rowBitCap d) jlm ∧
             RowCap d (rowBitCap d) jhp ∧ RowCap d (rowBitCap d) jhm)
    (hS : EnclPair (2 * SHBITS) d slp slm shp shm Sp Sn)
    (hScap : ∀ j < d, slot BT slp j < 2 ^ 375 ∧ slot BT slm j < 2 ^ 375 ∧
                      slot BT shp j < 2 ^ 375 ∧ slot BT shm j < 2 ^ 375)
    (hSdiff : Sp - Sn = ∑ k ∈ Ico 1 d, kJtilde k * Atilde (d - k))
    (hok : swarLeaf d divMask loDiv mask4 lo2 oneMask topMask
             jlp jlm jhp jhm slp slm shp shm = (true, alp, ahp, aln1, ahn1)) :
    AGoodRow d alp ahp aln1 ahn1 := by
  have hrOne := isConstMask_lowBits hone hst
  have hrTop := isConstMask_lowBits htop hst
  have hrDiv := isConstMask_lowBits hdivM hst
  have hrLoDiv := isConstMask_lowBits hloDiv hst
  have hrM4 := isConstMask_lowBits hm4 hst
  have hrLo2 := isConstMask_lowBits hlo2 hst
  set rowOne := lowBits oneMask (d * BT)
  set rowTop := lowBits topMask (d * BT)
  set rowDiv := lowBits divMask (d * BT)
  set rowLoDiv := lowBits loDiv (d * BT)
  set rowM4 := lowBits mask4 (d * BT)
  set rowLo2 := lowBits lo2 (d * BT)
  set p1 := lowBits (Nat.shiftLeft (shrCe shp 2 rowM4 rowLo2) BT) (d * BT)
  set p2 := lowBits (Nat.shiftLeft (shrFl shm 2 rowM4) BT) (d * BT)
  set p3 := lowBits (Nat.shiftLeft (shrFl slp 2 rowM4) BT) (d * BT)
  set p4 := lowBits (Nat.shiftLeft (shrCe slm 2 rowM4 rowLo2) BT) (d * BT)
  set nLP := Nat.shiftLeft jlp SHBITS + slp + p2
  set nLN := Nat.shiftLeft jlm SHBITS + slm + p1
  set nHP := Nat.shiftLeft jhp SHBITS + shp + p4
  set nHN := Nat.shiftLeft jhm SHBITS + shm + p3
  set nCap := BT - (RBITS + 2)
  have hp1_eq : p1 = lowBits (shrCe shp 2 rowM4 rowLo2 * 2 ^ BT) (d * BT) := by
    simp only [p1, nat_shl]
  have hp2_eq : p2 = lowBits (shrFl shm 2 rowM4 * 2 ^ BT) (d * BT) := by
    simp only [p2, nat_shl]
  have hp3_eq : p3 = lowBits (shrFl slp 2 rowM4 * 2 ^ BT) (d * BT) := by
    simp only [p3, nat_shl]
  have hp4_eq : p4 = lowBits (shrCe slm 2 rowM4 rowLo2 * 2 ^ BT) (d * BT) := by
    simp only [p4, nat_shl]
  have hnLP_eq : nLP = jlp * 2 ^ SHBITS + slp + lowBits (shrFl shm 2 rowM4 * 2 ^ BT) (d * BT) := by
    simp only [nLP, hp2_eq, nat_shl]
  have hnLN_eq : nLN = jlm * 2 ^ SHBITS + slm + lowBits (shrCe shp 2 rowM4 rowLo2 * 2 ^ BT) (d * BT) := by
    simp only [nLN, hp1_eq, nat_shl]
  have hnHP_eq : nHP = jhp * 2 ^ SHBITS + shp + lowBits (shrCe slm 2 rowM4 rowLo2 * 2 ^ BT) (d * BT) := by
    simp only [nHP, hp4_eq, nat_shl]
  have hnHN_eq : nHN = jhm * 2 ^ SHBITS + shm + lowBits (shrFl slp 2 rowM4 * 2 ^ BT) (d * BT) := by
    simp only [nHN, hp3_eq, nat_shl]
  have hleaf_eq : swarLeaf d divMask loDiv mask4 lo2 oneMask topMask
      jlp jlm jhp jhm slp slm shp shm =
      match slotBoundOk nLP d nCap rowOne && slotBoundOk nLN d nCap rowOne &&
            slotBoundOk nHP d nCap rowOne && slotBoundOk nHN d nCap rowOne with
      | false => (false, 0, 0, 0, 0)
      | true => swarLeafPost d rowOne rowTop
          (divFl nLP d rowDiv) (divCe nLN d rowDiv rowLoDiv)
          (divCe nHP d rowDiv rowLoDiv) (divFl nHN d rowDiv) := rfl
  rw [hleaf_eq] at hok
  cases hnb : (slotBoundOk nLP d nCap rowOne && slotBoundOk nLN d nCap rowOne &&
               slotBoundOk nHP d nCap rowOne && slotBoundOk nHN d nCap rowOne) with
  | false => rw [hnb] at hok; cases hok
  | true =>
    rw [hnb] at hok; dsimp only at hok
    simp only [Bool.and_eq_true] at hnb
    have hnCap_le : nCap ≤ BT := by decide
    have hNLP := slotBoundOk_spec hrOne hnCap_le hnb.1.1.1
    have hNLN := slotBoundOk_spec hrOne hnCap_le hnb.1.1.2
    have hNHP := slotBoundOk_spec hrOne hnCap_le hnb.1.2
    have hNHN := slotBoundOk_spec hrOne hnCap_le hnb.2
    -- Exact no-carry bounds for J * 2^SHBITS + S + (S/4) * t
    have hrc_le : rowBitCap d ≤ 319 := by unfold rowBitCap; rw [nat_add', nat_div', nat_mul']; omega
    have hj_sh : ∀ x, RowCap d (rowBitCap d) x →
        x * 2 ^ SHBITS < 2 ^ (d * BT) ∧
        ∀ j < d, slot BT (x * 2 ^ SHBITS) j = slot BT x j * 2 ^ SHBITS ∧
                 slot BT (x * 2 ^ SHBITS) j < 2 ^ 375 := fun x hx => by
      have hnc : ∀ j < d, slot BT x j * 2 ^ SHBITS < 2 ^ BT := fun j hj =>
        lt_of_lt_of_le (mul_two_pow_lt (lt_of_lt_of_le (hx.2 j hj) (two_pow_mono hrc_le))
          (by decide : 2 ^ SHBITS < 2 ^ 37) (by decide : 319 + 37 = 356)) (two_pow_mono (by decide))
      refine ⟨mul_scalar_lt bt_pos hx.1 hnc, fun j hj => ?_⟩
      rw [slot_mul_scalar bt_pos hx.1 hnc j]; simp only [hj, ↓reduceIte]
      exact ⟨trivial, lt_of_lt_of_le (mul_two_pow_lt (lt_of_lt_of_le (hx.2 j hj) (two_pow_mono hrc_le))
        (by decide : 2 ^ SHBITS < 2 ^ 37) (by decide : 319 + 37 = 356)) (two_pow_mono (by decide))⟩
    have hce2_sl : ∀ x, x < 2 ^ (d * BT) → (∀ j < d, slot BT x j < 2 ^ 375) →
        ∀ j < d, slot BT (lowBits (shrCe x 2 rowM4 rowLo2 * 2 ^ BT) (d * BT)) j =
          if 1 ≤ j then (slot BT x (j - 1) + 3) / 4 else 0 := fun x hx hxc j hj => by
      rw [slot_lowBits_mul]; simp only [hj, ↓reduceIte]
      rw [show slot BT (shrCe x 2 rowM4 rowLo2 * 2 ^ BT) j =
            if 1 ≤ j then slot BT (shrCe x 2 rowM4 rowLo2) (j - 1) else 0 by
          simpa [Nat.shiftLeft_eq] using slot_shiftLeft_mul BT _ 1 j]
      split_ifs with hj1
      · rw [slot_shrCe (by decide : 2 ≤ BT) hx hrM4 hrLo2 (fun i hi =>
          add_two_pow_lt (k := 375) (hxc i hi) (two_pow_sub_one_lt_pow (by decide)) (by decide)) (j - 1)]
        simp [show j - 1 < d by omega]
      · rfl
    have hfl2_sl : ∀ x, ∀ j < d, slot BT (lowBits (shrFl x 2 rowM4 * 2 ^ BT) (d * BT)) j =
          if 1 ≤ j then slot BT x (j - 1) / 4 else 0 := fun x j hj => by
      rw [slot_lowBits_mul]; simp only [hj, ↓reduceIte]
      rw [show slot BT (shrFl x 2 rowM4 * 2 ^ BT) j =
            if 1 ≤ j then slot BT (shrFl x 2 rowM4) (j - 1) else 0 by
          simpa [Nat.shiftLeft_eq] using slot_shiftLeft_mul BT _ 1 j]
      split_ifs with hj1
      · rw [slot_shrFl (by decide : 2 ≤ BT) hrM4 (j - 1)]; simp [show j - 1 < d by omega]
      · rfl
    have hadd3_sl : ∀ a b c : ℕ,
        a < 2 ^ (d * BT) → b < 2 ^ (d * BT) → c < 2 ^ (d * BT) →
        (∀ j < d, slot BT a j < 2 ^ 375 ∧ slot BT b j < 2 ^ 375 ∧ slot BT c j < 2 ^ 375) →
        ∀ j < d, slot BT (a + b + c) j = slot BT a j + slot BT b j + slot BT c j := by
      intro a b c ha hb hc hcap j hj
      have hab_nc : ∀ i < d, slot BT a i + slot BT b i < 2 ^ BT := fun i hi =>
        add_two_pow_lt (hcap i hi).1 (hcap i hi).2.1 (by decide)
      have hab_lt : a + b < 2 ^ (d * BT) := add_lt_no_carry bt_pos ha hb hab_nc
      have habc_nc : ∀ i < d, slot BT (a + b) i + slot BT c i < 2 ^ BT := fun i hi => by
        rw [slot_add_no_carry bt_pos ha hb hab_nc i]; simp only [hi, ↓reduceIte]
        exact add_two_pow_lt (k := 376) (add_two_pow_lt (hcap i hi).1 (hcap i hi).2.1 (le_refl 376))
          (lt_of_lt_of_le (hcap i hi).2.2 (two_pow_mono (by decide))) (by decide)
      rw [slot_add_no_carry bt_pos hab_lt hc habc_nc j,
          slot_add_no_carry bt_pos ha hb hab_nc j]; simp [hj]
    have hlt_lb : ∀ x, lowBits x (d * BT) < 2 ^ (d * BT) := fun x => by
      rw [lowBits_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hce_lt375 : ∀ x, (∀ j < d, slot BT x j < 2 ^ 375) → x < 2 ^ (d * BT) →
        ∀ j < d, slot BT (lowBits (shrCe x 2 rowM4 rowLo2 * 2 ^ BT) (d * BT)) j < 2 ^ 375 := by
      intro x hxc hx j hj; rw [hce2_sl x hx hxc j hj]; split_ifs with h1
      · apply Nat.div_lt_of_lt_mul
        have hsum : slot BT x (j - 1) + 3 < 2 ^ 376 :=
          add_two_pow_lt (k := 375) (hxc (j - 1) (by omega))
            (two_pow_sub_one_lt_pow (j := 2) (by decide)) (le_refl 376)
        exact lt_of_lt_of_le hsum (by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; exact two_pow_mono (by decide))
      · exact Nat.two_pow_pos 375
    have hfl_lt375 : ∀ x, (∀ j < d, slot BT x j < 2 ^ 375) →
        ∀ j < d, slot BT (lowBits (shrFl x 2 rowM4 * 2 ^ BT) (d * BT)) j < 2 ^ 375 := by
      intro x hxc j hj; rw [hfl2_sl x j hj]; split_ifs with h1
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) (hxc (j - 1) (by omega))
      · exact Nat.two_pow_pos 375
    -- Exact slot formulas for `nLP, nLN, nHP, nHN`
    have hnLP_sl : ∀ j < d, slot BT nLP j =
        slot BT jlp j * 2 ^ SHBITS + slot BT slp j + if 1 ≤ j then slot BT shm (j - 1) / 4 else 0 := fun j hj => by
      rw [hnLP_eq, hadd3_sl _ _ _ (hj_sh jlp hJcap.1).1 hS.1.1 (hlt_lb _)
        (fun i hi => ⟨((hj_sh jlp hJcap.1).2 i hi).2, (hScap i hi).1,
          hfl_lt375 shm (fun t ht => (hScap t ht).2.2.2) i hi⟩) j hj,
        ((hj_sh jlp hJcap.1).2 j hj).1, hfl2_sl shm j hj]
    have hnLN_sl : ∀ j < d, slot BT nLN j =
        slot BT jlm j * 2 ^ SHBITS + slot BT slm j + if 1 ≤ j then (slot BT shp (j - 1) + 3) / 4 else 0 := fun j hj => by
      rw [hnLN_eq, hadd3_sl _ _ _ (hj_sh jlm hJcap.2.1).1 hS.2.2.1 (hlt_lb _)
        (fun i hi => ⟨((hj_sh jlm hJcap.2.1).2 i hi).2, (hScap i hi).2.1,
          hce_lt375 shp (fun t ht => (hScap t ht).2.2.1) hS.1.2.1 i hi⟩) j hj,
        ((hj_sh jlm hJcap.2.1).2 j hj).1, hce2_sl shp hS.1.2.1 (fun t ht => (hScap t ht).2.2.1) j hj]
    have hnHP_sl : ∀ j < d, slot BT nHP j =
        slot BT jhp j * 2 ^ SHBITS + slot BT shp j + if 1 ≤ j then (slot BT slm (j - 1) + 3) / 4 else 0 := fun j hj => by
      rw [hnHP_eq, hadd3_sl _ _ _ (hj_sh jhp hJcap.2.2.1).1 hS.1.2.1 (hlt_lb _)
        (fun i hi => ⟨((hj_sh jhp hJcap.2.2.1).2 i hi).2, (hScap i hi).2.2.1,
          hce_lt375 slm (fun t ht => (hScap t ht).2.1) hS.2.2.1 i hi⟩) j hj,
        ((hj_sh jhp hJcap.2.2.1).2 j hj).1, hce2_sl slm hS.2.2.1 (fun t ht => (hScap t ht).2.1) j hj]
    have hnHN_sl : ∀ j < d, slot BT nHN j =
        slot BT jhm j * 2 ^ SHBITS + slot BT shm j + if 1 ≤ j then slot BT slp (j - 1) / 4 else 0 := fun j hj => by
      rw [hnHN_eq, hadd3_sl _ _ _ (hj_sh jhm hJcap.2.2.2).1 hS.2.1 (hlt_lb _)
        (fun i hi => ⟨((hj_sh jhm hJcap.2.2.2).2 i hi).2, (hScap i hi).2.2.2,
          hfl_lt375 slp (fun t ht => (hScap t ht).1) i hi⟩) j hj,
        ((hj_sh jhm hJcap.2.2.2).2 j hj).1, hfl2_sl slp j hj]
    -- Carry-free reciprocal division by `d * 2^SHBITS`
    have hrHi_lt : 2 ^ RBITS / d + 1 < 2 ^ 41 := by
      have : 2 ^ RBITS / d ≤ 2 ^ RBITS := Nat.div_le_self _ _
      have : 2 ^ RBITS + 1 < 2 ^ 41 := by decide
      omega
    have hdiv_nc : ∀ x, (∀ j < d, slot BT x j < 2 ^ nCap) →
        ∀ j < d, slot BT x j * (2 ^ RBITS / d + 1) + (2 ^ (SHBITS + RBITS) - 1) < 2 ^ BT := fun x hx j hj =>
      add_two_pow_lt (k := 415) (mul_two_pow_lt (hx j hj) hrHi_lt (by decide : nCap + 41 = 415))
        (two_pow_sub_one_lt_pow (by decide)) (by decide)
    have hdiv_fl_nc : ∀ x, (∀ j < d, slot BT x j < 2 ^ nCap) →
        ∀ j < d, slot BT x j * (2 ^ RBITS / d) < 2 ^ BT := fun x hx j hj =>
      lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_add_right _ _))
        (hdiv_nc x hx j hj)
    set qLP := divFl nLP d rowDiv
    set qLN := divCe nLN d rowDiv rowLoDiv
    set qHP' := divCe nHP d rowDiv rowLoDiv
    set qHN := divFl nHN d rowDiv
    have hq_top : ∀ x, x < 2 ^ (d * BT) → (∀ j < d, slot BT x j < 2 ^ (BT - (SHBITS + RBITS))) →
        ∀ j < d, slot BT x j < 2 ^ (BT - 1) := fun x _ hx j hj =>
      lt_of_lt_of_le (hx j hj) (two_pow_mono (by decide))
    have hq_bound : ∀ x, (∀ j < d, slot BT x j < 2 ^ nCap) → x < 2 ^ (d * BT) →
        (∀ j < d, slot BT (divFl x d rowDiv) j < 2 ^ 340) ∧
        (∀ j < d, slot BT (divCe x d rowDiv rowLoDiv) j < 2 ^ 340) := fun x hx hxl => by
      constructor
      · intro j hj; rw [slot_divFl hxl hrDiv (hdiv_fl_nc x hx) j]; simp only [hj, ↓reduceIte]
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show SHBITS + RBITS + 340 = 416 by decide]
        exact hdiv_fl_nc x hx j hj
      · intro j hj; rw [slot_divCe hxl hrDiv hrLoDiv (hdiv_nc x hx) j]; simp only [hj, ↓reduceIte]
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show SHBITS + RBITS + 340 = 416 by decide]
        exact hdiv_nc x hx j hj
    -- Exact rational enclosure `qLP_j - qLN_j ≤ 2^SHBITS * (Atilde d).coeff j ≤ qHP'_j - qHN_j`
    set Np : Polynomial ℚ := kJpos d + Sp + C (1 / 4 : ℚ) * X * Sn
    set Nn : Polynomial ℚ := kJneg d + Sn + C (1 / 4 : ℚ) * X * Sp
    have hode_diff : Np - Nn = C (d : ℚ) * Atilde d := by
      have h1 := Atilde_ode hd1
      rw [← hSdiff, ← kJpos_sub_kJneg d] at h1
      dsimp only [Np, Nn]; rw [h1]; ring
    have hq_encl : ∀ j < d,
        (slot BT qLP j : ℚ) ≤ Np.coeff j / (d : ℚ) * (2 : ℚ) ^ SHBITS ∧
        Np.coeff j / (d : ℚ) * (2 : ℚ) ^ SHBITS ≤ (slot BT qHP' j : ℚ) ∧
        (slot BT qHN j : ℚ) ≤ Nn.coeff j / (d : ℚ) * (2 : ℚ) ^ SHBITS ∧
        Nn.coeff j / (d : ℚ) * (2 : ℚ) ^ SHBITS ≤ (slot BT qLN j : ℚ) := fun j hj => by
      have hNp_c : Np.coeff j = (kJpos d).coeff j + Sp.coeff j +
          if 1 ≤ j then Sn.coeff (j - 1) / 4 else 0 := by
        dsimp only [Np]; rw [coeff_add, coeff_add]; congr 1
        rcases j with _ | j'
        · rw [mul_assoc, coeff_C_mul, coeff_X_mul_zero]; simp
        · rw [mul_assoc, coeff_C_mul, coeff_X_mul]; simp; ring
      have hNn_c : Nn.coeff j = (kJneg d).coeff j + Sn.coeff j +
          if 1 ≤ j then Sp.coeff (j - 1) / 4 else 0 := by
        dsimp only [Nn]; rw [coeff_add, coeff_add]; congr 1
        rcases j with _ | j'
        · rw [mul_assoc, coeff_C_mul, coeff_X_mul_zero]; simp
        · rw [mul_assoc, coeff_C_mul, coeff_X_mul]; simp; ring
      have h2sh : (2 : ℚ) ^ (2 * SHBITS) = (2 : ℚ) ^ SHBITS * (2 : ℚ) ^ SHBITS := by
        rw [show 2 * SHBITS = SHBITS + SHBITS by ring, pow_add]
      have hNp_nn : 0 ≤ Np.coeff j := by
        rw [hNp_c]; apply add_nonneg (add_nonneg (hJ.1.2.2.1 j) (hS.1.2.2.1 j))
        split_ifs; exact div_nonneg (hS.2.2.2.1 _) (by norm_num); exact le_refl 0
      have hNn_nn : 0 ≤ Nn.coeff j := by
        rw [hNn_c]; apply add_nonneg (add_nonneg (hJ.2.2.2.1 j) (hS.2.2.2.1 j))
        split_ifs; exact div_nonneg (hS.1.2.2.1 _) (by norm_num); exact le_refl 0
      have hfl4 : ∀ {a : ℕ} {x : ℚ}, (a : ℚ) ≤ x * (2 : ℚ) ^ (2 * SHBITS) →
          ((a / 4 : ℕ) : ℚ) ≤ x / 4 * (2 : ℚ) ^ (2 * SHBITS) := fun {a x} h => by
        calc ((a / 4 : ℕ) : ℚ) ≤ (a : ℚ) / 4 := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact_mod_cast nat_div_pow_le_rat a 2
          _ ≤ x * (2 : ℚ) ^ (2 * SHBITS) / 4 := div_le_div_of_nonneg_right h (by norm_num)
          _ = x / 4 * (2 : ℚ) ^ (2 * SHBITS) := by ring
      have hce4 : ∀ {a : ℕ} {x : ℚ}, x * (2 : ℚ) ^ (2 * SHBITS) ≤ (a : ℚ) →
          x / 4 * (2 : ℚ) ^ (2 * SHBITS) ≤ (((a + 3) / 4 : ℕ) : ℚ) := fun {a x} h => by
        calc x / 4 * (2 : ℚ) ^ (2 * SHBITS) = x * (2 : ℚ) ^ (2 * SHBITS) / 4 := by ring
          _ ≤ (a : ℚ) / 4 := div_le_div_of_nonneg_right h (by norm_num)
          _ ≤ (((a + 3) / 4 : ℕ) : ℚ) := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide, show (3 : ℕ) = 2 ^ 2 - 1 by decide]
              exact_mod_cast rat_le_ceil_div_pow a 2
      have hlp_le : (slot BT nLP j : ℚ) ≤ Np.coeff j * (2 : ℚ) ^ (2 * SHBITS) := by
        rw [hnLP_sl j hj, hNp_c, add_mul, add_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        refine add_le_add (add_le_add ?_ (hS.1.2.2.2.2 j hj).1) ?_
        · rw [h2sh, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hJ.1.2.2.2.2 j hj).1 (by positivity)
        · split_ifs with h1; exact hfl4 (hS.2.2.2.2.2 (j - 1) (by omega)).1; simp
      have hhp_ge : Np.coeff j * (2 : ℚ) ^ (2 * SHBITS) ≤ (slot BT nHP j : ℚ) := by
        rw [hnHP_sl j hj, hNp_c, add_mul, add_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        refine add_le_add (add_le_add ?_ (hS.1.2.2.2.2 j hj).2) ?_
        · rw [h2sh, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hJ.1.2.2.2.2 j hj).2 (by positivity)
        · split_ifs with h1; exact hce4 (hS.2.2.2.2.2 (j - 1) (by omega)).2; simp
      have hhn_le : (slot BT nHN j : ℚ) ≤ Nn.coeff j * (2 : ℚ) ^ (2 * SHBITS) := by
        rw [hnHN_sl j hj, hNn_c, add_mul, add_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        refine add_le_add (add_le_add ?_ (hS.2.2.2.2.2 j hj).1) ?_
        · rw [h2sh, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hJ.2.2.2.2.2 j hj).1 (by positivity)
        · split_ifs with h1; exact hfl4 (hS.1.2.2.2.2 (j - 1) (by omega)).1; simp
      have hln_ge : Nn.coeff j * (2 : ℚ) ^ (2 * SHBITS) ≤ (slot BT nLN j : ℚ) := by
        rw [hnLN_sl j hj, hNn_c, add_mul, add_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        refine add_le_add (add_le_add ?_ (hS.2.2.2.2.2 j hj).2) ?_
        · rw [h2sh, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hJ.2.2.2.2.2 j hj).2 (by positivity)
        · split_ifs with h1; exact hce4 (hS.1.2.2.2.2 (j - 1) (by omega)).2; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [slot_divFl hNLP.1 hrDiv (hdiv_fl_nc nLP hNLP.2) j]; simp only [hj, ↓reduceIte]
        exact floor_div_recip_le hd1 hNp_nn hlp_le
      · rw [slot_divCe hNHP.1 hrDiv hrLoDiv (hdiv_nc nHP hNHP.2) j]; simp only [hj, ↓reduceIte]
        exact le_ceil_div_recip hd1 hhp_ge
      · rw [slot_divFl hNHN.1 hrDiv (hdiv_fl_nc nHN hNHN.2) j]; simp only [hj, ↓reduceIte]
        exact floor_div_recip_le hd1 hNn_nn hhn_le
      · rw [slot_divCe hNLN.1 hrDiv hrLoDiv (hdiv_nc nLN hNLN.2) j]; simp only [hj, ↓reduceIte]
        exact le_ceil_div_recip hd1 hln_ge
    have hAt_encl : ∀ j < d,
        (slot BT qLP j : ℚ) - (slot BT qLN j : ℚ) ≤ (Atilde d).coeff j * (2 : ℚ) ^ SHBITS ∧
        (Atilde d).coeff j * (2 : ℚ) ^ SHBITS ≤ (slot BT qHP' j : ℚ) - (slot BT qHN j : ℚ) := fun j hj => by
      have ⟨h1, h2, h3, h4⟩ := hq_encl j hj
      have hc := congrArg (fun P => P.coeff j) hode_diff
      rw [coeff_sub, coeff_C_mul] at hc
      have hdne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hdiv : (Atilde d).coeff j = Np.coeff j / (d : ℚ) - Nn.coeff j / (d : ℚ) := by
        rw [← sub_div, hc, mul_div_cancel_left₀ _ hdne]
      rw [hdiv, sub_mul]; constructor <;> linarith
    exact swarLeafPost_spec hd1 hd2 hrOne hrTop
      (divFl_lt hrDiv) (divCe_lt hrDiv) (divCe_lt hrDiv) (divFl_lt hrDiv)
      (hq_bound nLP hNLP.2 hNLP.1).1 (hq_bound nLN hNLN.2 hNLN.1).2
      (hq_bound nHP hNHP.2 hNHP.1).2 (hq_bound nHN hNHN.2 hNHN.1).1
      hAt_encl hok

end Permutahedra132213.FiniteCert
