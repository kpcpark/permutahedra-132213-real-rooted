import Permutahedra132213.PermutahedraFiniteCert

/-!
# Bit-Packed Arithmetic Soundness for the Pure-`Nat` SWAR Verifier (`1 ≤ d ≤ 229`)

Proves carry-freedom and exact dyadic interval soundness for the primitive bit-packed operations
(`powPlusGo_spec`, even/odd mask extraction, parallel ceiling/division) of
`PermutahedraFiniteCertCore.runSWAR`. Leaf-step soundness continues in
`PermutahedraFiniteCertMain.lean`, and end-to-end `finite_cert_d4_to_229` is assembled in
`PermutahedraFiniteCertCDQ.lean`.
-/

namespace Permutahedra132213.FiniteCert

set_option exponentiation.threshold 512

open Finset Polynomial

/-! ### 1. Dyadic Rounding & Small-Exponent Carry-Freedom Bounds -/

lemma nat_div_pow_le_rat (a sh : ℕ) :
    ((a / 2 ^ sh : ℕ) : ℚ) ≤ (a : ℚ) / (2 : ℚ) ^ sh := by
  rw [le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ sh)]
  exact_mod_cast Nat.div_mul_le_self a (2 ^ sh)

lemma rat_le_ceil_div_pow (a sh : ℕ) :
    (a : ℚ) / (2 : ℚ) ^ sh ≤ (((a + (2 ^ sh - 1)) / 2 ^ sh : ℕ) : ℚ) := by
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ sh)]
  have hpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
  have hdm := Nat.div_add_mod (a + (2 ^ sh - 1)) (2 ^ sh)
  have hmod : (a + (2 ^ sh - 1)) % 2 ^ sh ≤ 2 ^ sh - 1 :=
    Nat.le_sub_one_of_lt (Nat.mod_lt _ hpos)
  exact_mod_cast (by linarith : a ≤ (a + (2 ^ sh - 1)) / 2 ^ sh * 2 ^ sh)

lemma ceil_div_pow_le_add_one (a sh : ℕ) :
    (((a + (2 ^ sh - 1)) / 2 ^ sh : ℕ) : ℚ) ≤ (a : ℚ) / (2 : ℚ) ^ sh + 1 := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ sh := by positivity
  rw [show (a : ℚ) / (2 : ℚ) ^ sh + 1 = ((a : ℚ) + (2 : ℚ) ^ sh) / (2 : ℚ) ^ sh by field_simp,
      le_div_iff₀ hpos]
  have h1 := Nat.div_mul_le_self (a + (2 ^ sh - 1)) (2 ^ sh)
  have h2 : 2 ^ sh - 1 ≤ 2 ^ sh := Nat.sub_le _ _
  exact_mod_cast (by omega : (a + (2 ^ sh - 1)) / 2 ^ sh * 2 ^ sh ≤ a + 2 ^ sh)

lemma floor_mul_recip_le {x : ℚ} {a p q sh : ℕ} (hq : 0 < q) (hx0 : 0 ≤ x)
    (hax : (a : ℚ) ≤ x * (2 : ℚ) ^ sh) :
    (((a * (p * 2 ^ RBITS / q)) / 2 ^ RBITS : ℕ) : ℚ) ≤
      x * ((p : ℚ) / (q : ℚ)) * (2 : ℚ) ^ sh := by
  have hr : ((p * 2 ^ RBITS / q : ℕ) : ℚ) / (2 : ℚ) ^ RBITS ≤ (p : ℚ) / (q : ℚ) := by
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 hq)]
    exact_mod_cast Nat.div_mul_le_self (p * 2 ^ RBITS) q
  calc (((a * (p * 2 ^ RBITS / q)) / 2 ^ RBITS : ℕ) : ℚ)
      ≤ ((a * (p * 2 ^ RBITS / q) : ℕ) : ℚ) / (2 : ℚ) ^ RBITS := nat_div_pow_le_rat _ _
    _ = (a : ℚ) * (((p * 2 ^ RBITS / q : ℕ) : ℚ) / (2 : ℚ) ^ RBITS) := by push_cast; ring
    _ ≤ (x * (2 : ℚ) ^ sh) * ((p : ℚ) / (q : ℚ)) :=
        mul_le_mul hax hr (by positivity) (by positivity)
    _ = x * ((p : ℚ) / (q : ℚ)) * (2 : ℚ) ^ sh := by ring

lemma le_ceil_mul_recip {x : ℚ} {a p q sh : ℕ} (hq : 0 < q)
    (hxa : x * (2 : ℚ) ^ sh ≤ (a : ℚ)) :
    x * ((p : ℚ) / (q : ℚ)) * (2 : ℚ) ^ sh ≤
      (((a * (p * 2 ^ RBITS / q + 1) + (2 ^ RBITS - 1)) / 2 ^ RBITS : ℕ) : ℚ) := by
  have hr : (p : ℚ) / (q : ℚ) ≤ ((p * 2 ^ RBITS / q + 1 : ℕ) : ℚ) / (2 : ℚ) ^ RBITS := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 hq) (by positivity)]
    have hdm := Nat.div_add_mod (p * 2 ^ RBITS) q
    have hm := Nat.mod_lt (p * 2 ^ RBITS) hq
    exact_mod_cast (by linarith : p * 2 ^ RBITS ≤ (p * 2 ^ RBITS / q + 1) * q)
  calc x * ((p : ℚ) / (q : ℚ)) * (2 : ℚ) ^ sh
      = (x * (2 : ℚ) ^ sh) * ((p : ℚ) / (q : ℚ)) := by ring
    _ ≤ (a : ℚ) * (((p * 2 ^ RBITS / q + 1 : ℕ) : ℚ) / (2 : ℚ) ^ RBITS) :=
        mul_le_mul hxa hr (by positivity) (by positivity)
    _ = ((a * (p * 2 ^ RBITS / q + 1) : ℕ) : ℚ) / (2 : ℚ) ^ RBITS := by push_cast; ring
    _ ≤ _ := rat_le_ceil_div_pow _ _

lemma floor_div_recip_le {x : ℚ} {a d : ℕ} (hd : 0 < d) (hx0 : 0 ≤ x)
    (hax : (a : ℚ) ≤ x * (2 : ℚ) ^ (2 * SHBITS)) :
    (((a * (2 ^ RBITS / d)) / 2 ^ (SHBITS + RBITS) : ℕ) : ℚ) ≤
      (x / (d : ℚ)) * (2 : ℚ) ^ SHBITS := by
  have hr : ((2 ^ RBITS / d : ℕ) : ℚ) / (2 : ℚ) ^ RBITS ≤ 1 / (d : ℚ) := by
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 hd)]
    have := Nat.div_mul_le_self (2 ^ RBITS) d
    exact_mod_cast (by linarith : 2 ^ RBITS / d * d ≤ 1 * 2 ^ RBITS)
  calc (((a * (2 ^ RBITS / d)) / 2 ^ (SHBITS + RBITS) : ℕ) : ℚ)
      ≤ ((a * (2 ^ RBITS / d) : ℕ) : ℚ) / (2 : ℚ) ^ (SHBITS + RBITS) := nat_div_pow_le_rat _ _
    _ = (a : ℚ) * (((2 ^ RBITS / d : ℕ) : ℚ) / (2 : ℚ) ^ RBITS) / (2 : ℚ) ^ SHBITS := by
        push_cast; rw [pow_add]; ring
    _ ≤ (x * (2 : ℚ) ^ (2 * SHBITS)) * (1 / (d : ℚ)) / (2 : ℚ) ^ SHBITS :=
        div_le_div_of_nonneg_right (mul_le_mul hax hr (by positivity) (by positivity)) (by positivity)
    _ = (x / (d : ℚ)) * (2 : ℚ) ^ SHBITS := by
        rw [show 2 * SHBITS = SHBITS + SHBITS by ring, pow_add]; field_simp

lemma le_ceil_div_recip {x : ℚ} {a d : ℕ} (hd : 0 < d)
    (hxa : x * (2 : ℚ) ^ (2 * SHBITS) ≤ (a : ℚ)) :
    (x / (d : ℚ)) * (2 : ℚ) ^ SHBITS ≤
      (((a * (2 ^ RBITS / d + 1) + (2 ^ (SHBITS + RBITS) - 1)) /
        2 ^ (SHBITS + RBITS) : ℕ) : ℚ) := by
  have hr : 1 / (d : ℚ) ≤ ((2 ^ RBITS / d + 1 : ℕ) : ℚ) / (2 : ℚ) ^ RBITS := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 hd) (by positivity)]
    have hdm := Nat.div_add_mod (2 ^ RBITS) d
    have hm := Nat.mod_lt (2 ^ RBITS) hd
    exact_mod_cast (by linarith : 1 * 2 ^ RBITS ≤ (2 ^ RBITS / d + 1) * d)
  calc (x / (d : ℚ)) * (2 : ℚ) ^ SHBITS
      = (x * (2 : ℚ) ^ (2 * SHBITS)) * (1 / (d : ℚ)) / (2 : ℚ) ^ SHBITS := by
        rw [show 2 * SHBITS = SHBITS + SHBITS by ring, pow_add]; field_simp
    _ ≤ (a : ℚ) * (((2 ^ RBITS / d + 1 : ℕ) : ℚ) / (2 : ℚ) ^ RBITS) / (2 : ℚ) ^ SHBITS :=
        div_le_div_of_nonneg_right (mul_le_mul hxa hr (by positivity) (by positivity)) (by positivity)
    _ = ((a * (2 ^ RBITS / d + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (SHBITS + RBITS) := by
        push_cast; rw [pow_add]; ring
    _ ≤ _ := rat_le_ceil_div_pow _ _

lemma five_halves_pow_lt (r : ℕ) (hr : 1 ≤ r) : (5 / 2 : ℚ) ^ (3 * r) < (2 : ℚ) ^ (4 * r) := by
  rw [pow_mul, pow_mul]
  exact pow_lt_pow_left₀ (by norm_num : (5 / 2 : ℚ) ^ 3 < (2 : ℚ) ^ 4) (by positivity) (by omega)

lemma five_halves_228_lt : (5 / 2 : ℚ) ^ 228 < (2 : ℚ) ^ 304 := five_halves_pow_lt 76 (by decide)
lemma five_halves_114_lt : (5 / 2 : ℚ) ^ 114 < (2 : ℚ) ^ 152 := five_halves_pow_lt 38 (by decide)

lemma thirteen_tenths_230_lt : (13 / 10 : ℚ) ^ 230 < (2 : ℚ) ^ 92 := by
  rw [show (230 : ℕ) = 5 * 46 by decide, show (92 : ℕ) = 2 * 46 by decide, pow_mul, pow_mul]
  exact pow_lt_pow_left₀ (by norm_num : (13 / 10 : ℚ) ^ 5 < (2 : ℚ) ^ 2) (by positivity) (by decide)

lemma nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · calc n.choose k ≤ ∑ i ∈ range (n + 1), n.choose i :=
            single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

lemma slot_sum_le_of_rat {x len : ℕ} {B : ℚ}
    (h : (∑ j ∈ range len, (slot BT x j : ℚ)) < B) {j : ℕ} (hj : j < len) :
    (slot BT x j : ℚ) < B :=
  lt_of_le_of_lt
    (single_le_sum (f := fun i => (slot BT x i : ℚ)) (fun _ _ => by positivity) (mem_range.2 hj)) h

lemma nat_lt_two_pow_of_rat {a k : ℕ} (h : (a : ℚ) < (2 : ℚ) ^ k) : a < 2 ^ k := by
  exact_mod_cast h

lemma add_two_pow_lt {a b k m : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hkm : k < m) :
    a + b < 2 ^ m :=
  lt_of_lt_of_le (by rw [pow_succ', two_mul]; exact Nat.add_lt_add ha hb)
    (Nat.pow_le_pow_right (by norm_num) hkm)

lemma mul_two_pow_lt {a b j k m : ℕ} (ha : a < 2 ^ j) (hb : b < 2 ^ k) (hjk : j + k = m) :
    a * b < 2 ^ m := by
  rw [← hjk, pow_add]; exact Nat.mul_lt_mul'' ha hb

lemma two_pow_sub_one_lt_pow {j k : ℕ} (h : j ≤ k) : 2 ^ j - 1 < 2 ^ k :=
  lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos j) (by norm_num))
    (Nat.pow_le_pow_right (by norm_num) h)

lemma two_pow_mono {j k : ℕ} (h : j ≤ k) : 2 ^ j ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by norm_num) h

/-! ### 2. Totient Table Soundness (`totientGo`, `buildPhiTable`, `getPhi`) -/

lemma totientGo_eq (n k acc : ℕ) :
    totientGo n k acc = acc + ((Icc 1 k).filter fun m => n.Coprime m).card := by
  induction k generalizing acc with
  | zero => simp [totientGo]
  | succ k ih =>
    unfold totientGo
    have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hsplit, filter_insert, nat_add']
    cases hg : Nat.beq (Nat.gcd (k + 1) n) 1 with
    | true =>
      have hcop : n.Coprime (k + 1) := by rw [Nat.coprime_comm]; exact Nat.eq_of_beq_eq_true hg
      dsimp only
      rw [ih (acc + 1), ite_eq_left hcop,
          card_insert_of_notMem (fun hm => hnot (mem_filter.1 hm).1)]; omega
    | false =>
      have hncop : ¬ n.Coprime (k + 1) := fun hc => by
        have h1 : Nat.gcd (k + 1) n = 1 := hc.symm; rw [h1] at hg; cases hg
      dsimp only; rw [ih acc]; simp [hncop]

lemma totientGo_self (n : ℕ) (hn : 1 ≤ n) : totientGo n n 0 = n.totient := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rfl
  · rw [totientGo_eq, zero_add, Nat.totient]
    congr 1; ext m; simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, hmn⟩, hcop⟩
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · have : m = 1 := by simpa [Nat.coprime_self] using hcop
        omega
      · exact ⟨hlt, hcop⟩
    · rintro ⟨hmlt, hcop⟩
      rcases eq_or_ne m 0 with rfl | hne
      · have : n = 1 := by simpa [Nat.coprime_zero_right] using hcop
        omega
      · exact ⟨⟨by omega, le_of_lt hmlt⟩, hcop⟩

lemma buildPhiTable_eq (rem h acc : ℕ) (hh : 1 ≤ h) (hmax : h + rem ≤ 65536)
    (hacc : acc < 2 ^ (h * 16)) :
    buildPhiTable rem h acc =
      acc + ∑ i ∈ Ico h (h + rem), i.totient * 2 ^ (i * 16) := by
  induction rem generalizing h acc with
  | zero => simp [buildPhiTable]
  | succ r ih =>
    unfold buildPhiTable
    simp only [nat_add', nat_shl, nat_mul']
    have hphi : totientGo h h 0 = h.totient := totientGo_self h hh
    have hphi_lt : h.totient < 2 ^ 16 := lt_of_le_of_lt (Nat.totient_le h) (by omega)
    have hacc' : acc + h.totient * 2 ^ (h * 16) < 2 ^ ((h + 1) * 16) := by
      rw [add_mul, one_mul, pow_add]
      have : (h.totient + 1) * 2 ^ (h * 16) ≤ 2 ^ 16 * 2 ^ (h * 16) :=
        Nat.mul_le_mul_right _ hphi_lt
      linarith
    change buildPhiTable r (h + 1) (acc + totientGo h h 0 * 2 ^ (h * 16)) = _
    rw [hphi, ih (h + 1) (acc + h.totient * 2 ^ (h * 16)) (by omega) (by omega) hacc']
    have hsplit : Ico h (h + (r + 1)) = insert h (Ico (h + 1) (h + 1 + r)) := by
      ext m; simp only [mem_Ico, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]; ring

lemma getPhi_buildPhiTable {dmax h : ℕ} (hd : dmax ≤ 229) (hh1 : 1 ≤ h) (hh2 : h ≤ dmax) :
    getPhi (buildPhiTable dmax 1 0) h = h.totient := by
  unfold getPhi
  rw [nat_land, nat_shr, nat_mul',
      show (65535 : ℕ) = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  change slot 16 (buildPhiTable dmax 1 0) h = h.totient
  rw [buildPhiTable_eq dmax 1 0 (by omega) (by omega) (by decide), zero_add]
  have hsum : ∑ i ∈ Ico 1 (1 + dmax), i.totient * 2 ^ (i * 16) =
      ∑ i ∈ range (dmax + 1), (if 1 ≤ i then i.totient else 0) * 2 ^ (i * 16) := by
    rw [sum_range_succ']
    simp only [Nat.not_le_of_gt (by decide : 0 < 1), ↓reduceIte, zero_mul, add_zero]
    refine sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega
    · intro i₁ h1 i₂ h2 he; rw [mem_Ico] at h1 h2; omega
    · intro j hj; rw [mem_range] at hj
      exact ⟨j + 1, mem_Ico.2 (by omega), by omega⟩
    · intro i hi; rw [mem_Ico] at hi; simp [show i - 1 + 1 = i by omega]
  rw [hsum, slot_sum 16 (dmax + 1) _ (fun i hi => by
    split_ifs
    · exact lt_of_le_of_lt (Nat.totient_le i) (by omega)
    · decide) h]
  simp [hh1, show h < dmax + 1 by omega]

/-! ### 3. Dyadic Polynomial Enclosure & Even/Odd Splitting -/

/-- Exact dyadic interval enclosure of a nonnegative rational polynomial `P` of degree `< len`
    packed in `BT`-bit slots at scale `2 ^ sh`. -/
def EnclNN (sh len lo hi : ℕ) (P : Polynomial ℚ) : Prop :=
  lo < 2 ^ (len * BT) ∧ hi < 2 ^ (len * BT) ∧
  (∀ j, 0 ≤ P.coeff j) ∧ (∀ j, len ≤ j → P.coeff j = 0) ∧
  ∀ j < len, (slot BT lo j : ℚ) ≤ P.coeff j * (2 : ℚ) ^ sh ∧
             P.coeff j * (2 : ℚ) ^ sh ≤ (slot BT hi j : ℚ)

/-- Signed-pair dyadic enclosure of `P = Pp - Pn` (`lp ≤ Pp ≤ hp` and `hn ≤ Pn ≤ ln`). -/
def EnclPair (sh len lp ln hp hn : ℕ) (Pp Pn : Polynomial ℚ) : Prop :=
  EnclNN sh len lp hp Pp ∧ EnclNN sh len hn ln Pn

/-- Sum of packed `BT`-bit slot values across `0 .. len - 1` as a rational. -/
def slotSumQ (len x : ℕ) : ℚ :=
  ∑ j ∈ range len, (slot BT x j : ℚ)

lemma slotSumQ_nonneg (len x : ℕ) : 0 ≤ slotSumQ len x :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Even-degree and odd-degree nonnegative slices of `(1 + t/4)^e`. -/
noncomputable def evenPow (e : ℕ) : Polynomial ℚ :=
  ∑ j ∈ (range (e + 1)).filter Even, C (((1 + C (1 / 4 : ℚ) * X) ^ e).coeff j) * X ^ j

noncomputable def oddPow (e : ℕ) : Polynomial ℚ :=
  ∑ j ∈ (range (e + 1)).filter Odd, C (((1 + C (1 / 4 : ℚ) * X) ^ e).coeff j) * X ^ j

lemma plusQuarter_natDegree_le (e : ℕ) : ((1 + C (1 / 4 : ℚ) * X) ^ e).natDegree ≤ e := by
  calc ((1 + C (1 / 4 : ℚ) * X) ^ e).natDegree
      ≤ e * (1 + C (1 / 4 : ℚ) * X).natDegree := natDegree_pow_le
    _ ≤ e * 1 := Nat.mul_le_mul_left _
        (le_trans (natDegree_add_le _ _) (by simp))
    _ = e := mul_one e

lemma plusQuarter_coeff_nonneg (e j : ℕ) : 0 ≤ ((1 + C (1 / 4 : ℚ) * X) ^ e).coeff j := by
  induction e generalizing j with
  | zero => rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ e ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add]
    apply add_nonneg (ih j)
    rw [← mul_assoc, mul_comm _ (C (1 / 4 : ℚ)), mul_assoc, coeff_C_mul]
    apply mul_nonneg (by norm_num)
    rcases j with _ | j'
    · simp
    · rw [coeff_mul_X]; exact ih j'

lemma coeff_evenPow (e j : ℕ) :
    (evenPow e).coeff j = if Even j then ((1 + C (1 / 4 : ℚ) * X) ^ e).coeff j else 0 := by
  unfold evenPow
  change lcoeff ℚ j _ = _; rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : Even j
  · by_cases hle : j ≤ e
    · rw [sum_eq_single j]
      · simp [hj]
      · intro b _ hbj; simp [show j ≠ b by omega]
      · intro hnot; exfalso; exact hnot (mem_filter.2 ⟨mem_range.2 (by omega), hj⟩)
    · rw [sum_eq_zero]
      · have hz : ((1 + C (1 / 4 : ℚ) * X) ^ e).coeff j = 0 :=
          coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (plusQuarter_natDegree_le e) (by omega))
        simp only [hj, ↓reduceIte]; exact hz.symm
      · intro b hb; rw [mem_filter, mem_range] at hb; simp [show j ≠ b by omega]
  · rw [sum_eq_zero]
    · simp [hj]
    · intro b hb; rw [mem_filter] at hb
      simp [show j ≠ b by intro he; subst he; exact hj hb.2]

lemma coeff_oddPow (e j : ℕ) :
    (oddPow e).coeff j = if Odd j then ((1 + C (1 / 4 : ℚ) * X) ^ e).coeff j else 0 := by
  unfold oddPow
  change lcoeff ℚ j _ = _; rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : Odd j
  · by_cases hle : j ≤ e
    · rw [sum_eq_single j]
      · simp [hj]
      · intro b _ hbj; simp [show j ≠ b by omega]
      · intro hnot; exfalso; exact hnot (mem_filter.2 ⟨mem_range.2 (by omega), hj⟩)
    · rw [sum_eq_zero]
      · have hz : ((1 + C (1 / 4 : ℚ) * X) ^ e).coeff j = 0 :=
          coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (plusQuarter_natDegree_le e) (by omega))
        simp only [hj, ↓reduceIte]; exact hz.symm
      · intro b hb; rw [mem_filter, mem_range] at hb; simp [show j ≠ b by omega]
  · rw [sum_eq_zero]
    · simp [hj]
    · intro b hb; rw [mem_filter] at hb
      simp [show j ≠ b by intro he; subst he; exact hj hb.2]

lemma evenPow_sub_oddPow (e : ℕ) :
    evenPow e - oddPow e = (1 - C (1 / 4 : ℚ) * X) ^ e := by
  apply poly_eq_of_eval_ne 0; intro t _
  have h1 : ((1 - C (1 / 4 : ℚ) * X) ^ e).eval t = ((1 + C (1 / 4 : ℚ) * X) ^ e).eval (-t) := by
    simp only [eval_pow, eval_sub, eval_add, eval_one, eval_mul, eval_C, eval_X]; ring
  rw [eval_sub, h1,
      Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (plusQuarter_natDegree_le e) (Nat.lt_succ_self e))]
  unfold evenPow oddPow
  have hev_s : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial ℚ,
      eval t (∑ j ∈ s, f j) = ∑ j ∈ s, eval t (f j) := fun s f => map_sum (evalRingHom t) f s
  rw [hev_s, hev_s]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [← sum_filter_add_sum_filter_not (range (e + 1)) Even]
  have hodd_f : (range (e + 1)).filter (fun j => ¬ Even j) = (range (e + 1)).filter Odd := by
    ext j; simp [Nat.not_even_iff_odd]
  rw [hodd_f, sub_eq_add_neg]; congr 1
  · apply sum_congr rfl; intro j hj; rw [(mem_filter.1 hj).2.neg_pow]
  · rw [← sum_neg_distrib]; apply sum_congr rfl; intro j hj
    rw [(mem_filter.1 hj).2.neg_pow]; ring

/-- Single divisor positive/negative parts of `kJtilde k`. -/
noncomputable def divPos (k h : ℕ) : Polynomial ℚ :=
  C ((h.totient : ℚ) / (k : ℚ)) * evenPow (k - k / h) * Ptilde (k / h)

noncomputable def divNeg (k h : ℕ) : Polynomial ℚ :=
  C ((h.totient : ℚ) / (k : ℚ)) * oddPow (k - k / h) * Ptilde (k / h)

noncomputable def kJpos (k : ℕ) : Polynomial ℚ := ∑ h ∈ k.divisors, divPos k h
noncomputable def kJneg (k : ℕ) : Polynomial ℚ := ∑ h ∈ k.divisors, divNeg k h

lemma kJpos_sub_kJneg (k : ℕ) : kJpos k - kJneg k = kJtilde k := by
  unfold kJpos kJneg kJtilde divPos divNeg
  rw [← sum_sub_distrib]
  apply sum_congr rfl; intro h _
  rw [← sub_mul, ← mul_sub, evenPow_sub_oddPow]

lemma poly_mul_coeff_nonneg {P Q : Polynomial ℚ}
    (hP : ∀ j, 0 ≤ P.coeff j) (hQ : ∀ j, 0 ≤ Q.coeff j) (j : ℕ) :
    0 ≤ (P * Q).coeff j := by
  rw [coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

lemma poly_mul_coeff_eq_zero {P Q : Polynomial ℚ} {a b j : ℕ}
    (hP : ∀ i, a ≤ i → P.coeff i = 0) (hQ : ∀ i, b ≤ i → Q.coeff i = 0)
    (hj : a + b ≤ j + 1) :
    (P * Q).coeff j = 0 := by
  rw [coeff_mul]; apply sum_eq_zero; intro x hx; rw [mem_antidiagonal] at hx
  by_cases h1 : a ≤ x.1
  · rw [hP x.1 h1, zero_mul]
  · rw [hQ x.2 (by omega), mul_zero]

/-- Helper for `EnclNN` multiplication with `shrFl` / `shrCe` at shift `SHBITS`. -/
lemma enclNN_mul_shr {len na nb la ha lb hb kSh kLoSh : ℕ} {P Q : Polynomial ℚ}
    (hdeg : na + nb ≤ len + 1)
    (hP : EnclNN SHBITS na la ha P) (hQ : EnclNN SHBITS nb lb hb Q)
    (hkSh : IsConstMask (2 ^ (BT - SHBITS) - 1) len kSh)
    (hkLo : IsConstMask (2 ^ SHBITS - 1) len kLoSh)
    (hnc_hi : ∀ k < len,
      (∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i)) + (2 ^ SHBITS - 1) < 2 ^ BT) :
    EnclNN SHBITS len
      (shrFl (la * lb) SHBITS kSh) (shrCe (ha * hb) SHBITS kSh kLoSh) (P * Q) ∧
    ∀ k < len,
      slot BT (shrCe (ha * hb) SHBITS kSh kLoSh) k =
        ((∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i)) + (2 ^ SHBITS - 1)) /
          2 ^ SHBITS := by
  have hla_le : ∀ i, slot BT la i ≤ slot BT ha i := fun i => by
    by_cases hi : i < na
    · have ⟨h1, h2⟩ := hP.2.2.2.2 i hi; exact_mod_cast le_trans h1 h2
    · rw [slot_eq_zero_of_lt hP.1 (by omega)]; exact Nat.zero_le _
  have hlb_le : ∀ i, slot BT lb i ≤ slot BT hb i := fun i => by
    by_cases hi : i < nb
    · have ⟨h1, h2⟩ := hQ.2.2.2.2 i hi; exact_mod_cast le_trans h1 h2
    · rw [slot_eq_zero_of_lt hQ.1 (by omega)]; exact Nat.zero_le _
  have hnc_h0 : ∀ k < len, (∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i)) < 2 ^ BT :=
    fun k hk => by have := hnc_hi k hk; omega
  have hnc_l0 : ∀ k < len, (∑ i ∈ range (k + 1), slot BT la i * slot BT lb (k - i)) < 2 ^ BT :=
    fun k hk => lt_of_le_of_lt
      (sum_le_sum fun i _ => Nat.mul_le_mul (hla_le i) (hlb_le (k - i))) (hnc_h0 k hk)
  have hhab_lt : ha * hb < 2 ^ (len * BT) := by
    have hzero : ∀ k, len ≤ k → (∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i)) = 0 := by
      intro k hk; apply sum_eq_zero; intro i hi; rw [mem_range] at hi
      by_cases h1 : na ≤ i
      · rw [slot_eq_zero_of_lt hP.2.1 h1, zero_mul]
      · rw [slot_eq_zero_of_lt hQ.2.1 (by omega), mul_zero]
    have hbig : ha * hb < 2 ^ ((na + nb) * BT) := by
      rw [add_mul, pow_add]; exact Nat.mul_lt_mul'' hP.2.1 hQ.2.1
    have hnc_all : ∀ k < na + nb,
        (∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i)) < 2 ^ BT := fun k _ => by
      by_cases hkl : k < len
      · exact hnc_h0 k hkl
      · rw [hzero k (by omega)]; exact Nat.two_pow_pos BT
    have hmod := mul_mod_eq_sum_conv (M := na + nb) bt_pos hP.2.1 hQ.2.1 hnc_all
    rw [Nat.mod_eq_of_lt hbig] at hmod
    rw [hmod]
    rcases le_or_gt (na + nb) len with hle | hgt
    · exact lt_of_lt_of_le (sum_slots_lt BT (na + nb) _ hnc_all)
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right BT hle))
    · have : na + nb = len + 1 := by omega
      rw [this, sum_range_succ, hzero len (le_refl len), zero_mul, add_zero]
      exact sum_slots_lt BT len _ hnc_h0
  have hce_sl : ∀ k < len, slot BT (shrCe (ha * hb) SHBITS kSh kLoSh) k =
      ((∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i)) + (2 ^ SHBITS - 1)) /
        2 ^ SHBITS := fun k hk => by
    rw [slot_shrCe shbits_le_bt hhab_lt hkSh hkLo (fun j hj => by
      rw [slot_mul_poly bt_pos hP.2.1 hQ.2.1 hnc_h0 hj]; exact hnc_hi j hj) k]
    simp [hk, slot_mul_poly bt_pos hP.2.1 hQ.2.1 hnc_h0 hk]
  refine ⟨⟨shrFl_lt hkSh, shrCe_lt hkSh, poly_mul_coeff_nonneg hP.2.2.1 hQ.2.2.1,
    fun j hj => poly_mul_coeff_eq_zero hP.2.2.2.1 hQ.2.2.2.1 (by omega), fun k hk => ?_⟩, hce_sl⟩
  have hcoeff_eq : (P * Q).coeff k * (2 : ℚ) ^ (2 * SHBITS) =
      ∑ i ∈ range (k + 1),
        (P.coeff i * (2 : ℚ) ^ SHBITS) * (Q.coeff (k - i) * (2 : ℚ) ^ SHBITS) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b),
        sum_mul]
    apply sum_congr rfl; intro i _
    rw [show 2 * SHBITS = SHBITS + SHBITS by ring, pow_add]; ring
  have hlo_sum : ((∑ i ∈ range (k + 1), slot BT la i * slot BT lb (k - i) : ℕ) : ℚ) ≤
      (P * Q).coeff k * (2 : ℚ) ^ (2 * SHBITS) := by
    rw [hcoeff_eq, Nat.cast_sum]; apply sum_le_sum; intro i _
    push_cast
    apply mul_le_mul
    · by_cases hi : i < na
      · exact (hP.2.2.2.2 i hi).1
      · rw [slot_eq_zero_of_lt hP.1 (by omega), hP.2.2.2.1 i (by omega)]; simp
    · by_cases hi : k - i < nb
      · exact (hQ.2.2.2.2 (k - i) hi).1
      · rw [slot_eq_zero_of_lt hQ.1 (by omega), hQ.2.2.2.1 (k - i) (by omega)]; simp
    · positivity
    · exact mul_nonneg (hP.2.2.1 i) (by positivity)
  have hhi_sum : (P * Q).coeff k * (2 : ℚ) ^ (2 * SHBITS) ≤
      ((∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i) : ℕ) : ℚ) := by
    rw [hcoeff_eq, Nat.cast_sum]; apply sum_le_sum; intro i _
    push_cast
    apply mul_le_mul
    · by_cases hi : i < na
      · exact (hP.2.2.2.2 i hi).2
      · rw [slot_eq_zero_of_lt hP.2.1 (by omega), hP.2.2.2.1 i (by omega)]; simp
    · by_cases hi : k - i < nb
      · exact (hQ.2.2.2.2 (k - i) hi).2
      · rw [slot_eq_zero_of_lt hQ.2.1 (by omega), hQ.2.2.2.1 (k - i) (by omega)]; simp
    · exact mul_nonneg (hQ.2.2.1 _) (by positivity)
    · positivity
  constructor
  · rw [slot_shrFl shbits_le_bt hkSh k]; simp only [hk, ↓reduceIte]
    rw [slot_mul_poly bt_pos hP.1 hQ.1 hnc_l0 hk]
    calc (((∑ i ∈ range (k + 1), slot BT la i * slot BT lb (k - i)) / 2 ^ SHBITS : ℕ) : ℚ)
        ≤ ((∑ i ∈ range (k + 1), slot BT la i * slot BT lb (k - i) : ℕ) : ℚ) /
            (2 : ℚ) ^ SHBITS := nat_div_pow_le_rat _ _
      _ ≤ (P * Q).coeff k * (2 : ℚ) ^ (2 * SHBITS) / (2 : ℚ) ^ SHBITS :=
          div_le_div_of_nonneg_right hlo_sum (by positivity)
      _ = (P * Q).coeff k * (2 : ℚ) ^ SHBITS := by
          rw [show 2 * SHBITS = SHBITS + SHBITS by ring, pow_add]; field_simp
  · rw [hce_sl k hk]
    calc (P * Q).coeff k * (2 : ℚ) ^ SHBITS
        = (P * Q).coeff k * (2 : ℚ) ^ (2 * SHBITS) / (2 : ℚ) ^ SHBITS := by
          rw [show 2 * SHBITS = SHBITS + SHBITS by ring, pow_add]; field_simp
      _ ≤ ((∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i) : ℕ) : ℚ) /
            (2 : ℚ) ^ SHBITS := div_le_div_of_nonneg_right hhi_sum (by positivity)
      _ ≤ _ := rat_le_ceil_div_pow _ _

lemma slotSumQ_conv_le (len ha hb : ℕ) :
    ∑ k ∈ range len, ((∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i) : ℕ) : ℚ) ≤
      slotSumQ len ha * slotSumQ len hb := by
  unfold slotSumQ
  rw [sum_mul_sum, ← sum_product']
  have hcast : ∀ k ∈ range len,
      ((∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i) : ℕ) : ℚ) =
      ∑ p ∈ (range len ×ˢ range len).filter (fun p => p.1 + p.2 = k),
        (slot BT ha p.1 : ℚ) * (slot BT hb p.2 : ℚ) := fun k hk => by
    rw [mem_range] at hk; rw [Nat.cast_sum]
    refine sum_bij (fun i _ => (i, k - i)) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_range] at hi; rw [mem_filter, mem_product, mem_range, mem_range]; omega
    · intro i₁ _ i₂ _ he; exact congrArg Prod.fst he
    · intro p hp; rw [mem_filter] at hp; exact ⟨p.1, mem_range.2 (by omega), by ext <;> omega⟩
    · intro i _; push_cast; rfl
  rw [sum_congr rfl hcast]
  have hfib := sum_fiberwise_of_maps_to
    (s := (range len ×ˢ range len).filter (fun p => p.1 + p.2 < len))
    (t := range len) (g := fun p : ℕ × ℕ => p.1 + p.2)
    (fun p hp => mem_range.2 (mem_filter.1 hp).2)
    (fun p => (slot BT ha p.1 : ℚ) * (slot BT hb p.2 : ℚ))
  have hcongr : ∑ k ∈ range len,
        ∑ p ∈ (range len ×ˢ range len).filter (fun p => p.1 + p.2 = k),
          (slot BT ha p.1 : ℚ) * (slot BT hb p.2 : ℚ) =
      ∑ p ∈ (range len ×ˢ range len).filter (fun p => p.1 + p.2 < len),
        (slot BT ha p.1 : ℚ) * (slot BT hb p.2 : ℚ) := by
    rw [← hfib]; apply sum_congr rfl; intro k hk; rw [mem_range] at hk
    congr 1; ext p; simp only [mem_filter]
    constructor
    · rintro ⟨hp, he⟩; exact ⟨⟨hp, by omega⟩, he⟩
    · rintro ⟨⟨hp, _⟩, he⟩; exact ⟨hp, he⟩
  rw [hcongr]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Helper to bound `slotSumQ` after `enclNN_mul_shr`. -/
lemma slotSumQ_shrCe_mul_le {len na nb la ha lb hb kSh kLoSh : ℕ} {P Q : Polynomial ℚ}
    (hdeg : na + nb ≤ len + 1) (hna : na ≤ len) (hnb : nb ≤ len)
    (hP : EnclNN SHBITS na la ha P) (hQ : EnclNN SHBITS nb lb hb Q)
    (hkSh : IsConstMask (2 ^ (BT - SHBITS) - 1) len kSh)
    (hkLo : IsConstMask (2 ^ SHBITS - 1) len kLoSh)
    (hnc_hi : ∀ k < len,
      (∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i)) + (2 ^ SHBITS - 1) < 2 ^ BT) :
    slotSumQ len (shrCe (ha * hb) SHBITS kSh kLoSh) ≤
      slotSumQ na ha * slotSumQ nb hb / (2 : ℚ) ^ SHBITS + (len : ℚ) := by
  have hce := (enclNN_mul_shr hdeg hP hQ hkSh hkLo hnc_hi).2
  have hsa : slotSumQ len ha = slotSumQ na ha := by
    unfold slotSumQ; symm
    exact sum_subset (range_mono hna) fun j _ hnot => by
      have : na ≤ j := by rw [mem_range] at hnot; omega
      rw [slot_eq_zero_of_lt hP.2.1 this, Nat.cast_zero]
  have hsb : slotSumQ len hb = slotSumQ nb hb := by
    unfold slotSumQ; symm
    exact sum_subset (range_mono hnb) fun j _ hnot => by
      have : nb ≤ j := by rw [mem_range] at hnot; omega
      rw [slot_eq_zero_of_lt hQ.2.1 this, Nat.cast_zero]
  have hconv := slotSumQ_conv_le len ha hb
  rw [hsa, hsb] at hconv
  have hpow_pos : (0 : ℚ) ≤ (2 : ℚ) ^ SHBITS := by positivity
  calc slotSumQ len (shrCe (ha * hb) SHBITS kSh kLoSh)
      = ∑ k ∈ range len, (slot BT (shrCe (ha * hb) SHBITS kSh kLoSh) k : ℚ) := rfl
    _ ≤ ∑ k ∈ range len,
          (((∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i) : ℕ) : ℚ) /
            (2 : ℚ) ^ SHBITS + 1) := by
        apply sum_le_sum; intro k hk; rw [hce k (mem_range.1 hk)]
        exact ceil_div_pow_le_add_one _ SHBITS
    _ = (∑ k ∈ range len,
          ((∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i) : ℕ) : ℚ)) /
          (2 : ℚ) ^ SHBITS + (len : ℚ) := by
        rw [sum_add_distrib, sum_div, sum_const, card_range, nsmul_eq_mul, mul_one]
    _ ≤ slotSumQ na ha * slotSumQ nb hb / (2 : ℚ) ^ SHBITS + (len : ℚ) := by
        have := div_le_div_of_nonneg_right hconv hpow_pos; linarith

/-! ### 4. Carry-Freedom & Soundness of `buildPtildeGo` and `powPlusGo` -/

/-- Partial product `∏_{i=1}^{q-1} (1 + (2m - i)/(4i) · t)`. -/
noncomputable def PtildePart (m q : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Ico 1 q, (1 + C (((2 * m - i : ℕ) : ℚ) / ((4 * i : ℕ) : ℚ)) * X)

lemma PtildePart_sum_bound {m q : ℕ} (hm1 : 1 ≤ m) (hq1 : 1 ≤ q) (hqm : q ≤ m) :
    (2 : ℚ) ^ SHBITS * (5 / 8 : ℚ) ^ (q - 1) * ((m + q - 1).choose (q - 1) : ℚ) ≤
      (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ (m - 1) := by
  have hch : ((m + q - 1).choose (q - 1) : ℚ) ≤
      (2 : ℚ) ^ (2 * q - 1) * (2 : ℚ) ^ (m - q) := by
    rw [← pow_add, show 2 * q - 1 + (m - q) = m + q - 1 by omega]
    exact_mod_cast nat_choose_le_two_pow (m + q - 1) (q - 1)
  have h52 : (5 / 8 : ℚ) ^ (q - 1) * (2 : ℚ) ^ (2 * q - 1) = 2 * (5 / 2 : ℚ) ^ (q - 1) := by
    rw [show 2 * q - 1 = 1 + 2 * (q - 1) by omega, pow_add, pow_one, pow_mul,
        show (2 : ℚ) ^ 2 = 4 by norm_num, mul_left_comm, ← mul_pow]; norm_num
  calc (2 : ℚ) ^ SHBITS * (5 / 8 : ℚ) ^ (q - 1) * ((m + q - 1).choose (q - 1) : ℚ)
      ≤ (2 : ℚ) ^ SHBITS * (5 / 8 : ℚ) ^ (q - 1) *
          ((2 : ℚ) ^ (2 * q - 1) * (2 : ℚ) ^ (m - q)) :=
        mul_le_mul_of_nonneg_left hch (by positivity)
    _ = (2 : ℚ) ^ SHBITS * ((5 / 8 : ℚ) ^ (q - 1) * (2 : ℚ) ^ (2 * q - 1)) *
          (2 : ℚ) ^ (m - q) := by ring
    _ = (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ (q - 1) * (2 : ℚ) ^ (m - q) := by
        rw [h52]; unfold SHBITS; rw [show (37 : ℕ) = 36 + 1 by decide, pow_add, pow_one]; ring
    _ ≤ (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ (q - 1) * (5 / 2 : ℚ) ^ (m - q) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    _ = (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ (m - 1) := by
        rw [mul_assoc, ← pow_add, show q - 1 + (m - q) = m - 1 by omega]

lemma buildPtildeGo_spec (m mR loRPat rem q curLoR lo hi : ℕ)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 229) (hq1 : 1 ≤ q) (hqr : q + rem = m)
    (hmR : IsConstMask (2 ^ (BT - RBITS) - 1) m mR)
    (hpat : loRPat = 2 ^ RBITS - 1)
    (hcur : IsConstMask (2 ^ RBITS - 1) q curLoR)
    (hencl : EnclNN SHBITS q lo hi (PtildePart m q))
    (hlo0 : 2 ^ SHBITS ≤ slot BT hi 0)
    (hsum : slotSumQ q hi ≤
      (2 : ℚ) ^ SHBITS * (5 / 8 : ℚ) ^ (q - 1) * ((m + q - 1).choose (q - 1) : ℚ)) :
    let res := buildPtildeGo m mR loRPat rem q curLoR lo hi
    EnclNN SHBITS m res.1 res.2 (Ptilde m) ∧
    slotSumQ m res.2 ≤ (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ (m - 1) := by
  induction rem generalizing q curLoR lo hi with
  | zero =>
    have hqm : q = m := by omega
    subst hqm
    exact ⟨hencl, le_trans hsum (PtildePart_sum_bound hm1 hq1 (le_refl _))⟩
  | succ r ih =>
    have hqm : q < m := by omega
    set num := 2 * m - q
    set den := 4 * q
    set rLo := num * 2 ^ RBITS / den
    set rHi := rLo + 1
    have hden_pos : 0 < den := by omega
    have hsum_lt_341 : slotSumQ q hi < (2 : ℚ) ^ 341 := calc
      slotSumQ q hi ≤ (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ (m - 1) :=
          le_trans hsum (PtildePart_sum_bound hm1 hq1 (le_of_lt hqm))
      _ ≤ (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ 228 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ < (2 : ℚ) ^ 37 * (2 : ℚ) ^ 304 := mul_lt_mul_of_pos_left five_halves_228_lt (by positivity)
      _ = (2 : ℚ) ^ 341 := by rw [← pow_add]
    have hhi_lt : ∀ j < q, slot BT hi j < 2 ^ 341 := fun j hj =>
      nat_lt_two_pow_of_rat (slot_sum_le_of_rat hsum_lt_341 hj)
    have hlo_le : ∀ j < q, slot BT lo j ≤ slot BT hi j := fun j hj => by
      have ⟨h1, h2⟩ := hencl.2.2.2.2 j hj; exact_mod_cast le_trans h1 h2
    have hrLo_lt : rLo < 2 ^ 47 := by
      refine Nat.div_lt_of_lt_mul ?_
      have hnum : num < 128 * den := by omega
      calc num * 2 ^ RBITS < (128 * den) * 2 ^ RBITS :=
            Nat.mul_lt_mul_of_pos_right hnum (Nat.two_pow_pos RBITS)
        _ = den * 2 ^ 47 := by unfold RBITS; rw [show (47 : ℕ) = 7 + 40 by decide, pow_add]; ring
    have hrHi_lt : rHi < 2 ^ 48 :=
      add_two_pow_lt hrLo_lt (by decide : 1 < 2 ^ 47) (by decide)
    have hhi_nc : ∀ j < q, slot BT hi j * rHi + (2 ^ RBITS - 1) < 2 ^ BT := fun j hj =>
      add_two_pow_lt (k := 389) (mul_two_pow_lt (hhi_lt j hj) hrHi_lt (by decide))
        (two_pow_sub_one_lt_pow (by decide)) (by decide)
    have hlo_nc : ∀ j < q, slot BT lo j * rLo < 2 ^ BT := fun j hj =>
      lt_of_lt_of_le (mul_two_pow_lt (lt_of_le_of_lt (hlo_le j hj) (hhi_lt j hj)) hrLo_lt rfl)
        (two_pow_mono (by decide))
    set dLo := shrFl (lo * rLo) RBITS mR
    set dHi := shrCe (hi * rHi) RBITS mR curLoR
    set lo' := lo + dLo * 2 ^ BT
    set hi' := hi + dHi * 2 ^ BT
    have hhm_nc : ∀ i < q, slot BT hi i * rHi < 2 ^ BT := fun i h => by have := hhi_nc i h; omega
    have hdLo_sl : ∀ j, slot BT dLo j =
        if j < q then slot BT lo j * rLo / 2 ^ RBITS else 0 := fun j => by
      rw [slot_shrFl rbits_le_bt hmR j, slot_mul_scalar bt_pos hencl.1 hlo_nc j]
      by_cases hj : j < q <;> simp [hj, show j < q → j < m from fun h => lt_trans h hqm]
    have hdHi_sl : ∀ j, slot BT dHi j =
        if j < q then (slot BT hi j * rHi + (2 ^ RBITS - 1)) / 2 ^ RBITS else 0 := fun j => by
      have hml := mul_scalar_lt bt_pos hencl.2.1 hhm_nc
      rw [slot_shrCe_sub rbits_le_bt (le_of_lt hqm) hml hmR hcur (fun i h => by
        rw [slot_mul_scalar bt_pos hencl.2.1 hhm_nc i]; simp [h, hhi_nc i h]) j]
      split_ifs with hj
      · rw [slot_mul_scalar bt_pos hencl.2.1 hhm_nc j]; simp [hj]
      · rfl
    have hdLo_lt : dLo < 2 ^ (q * BT) := shrFl_sub_lt rbits_le_bt (mul_scalar_lt bt_pos hencl.1 hlo_nc) hmR
    have hdHi_lt : dHi < 2 ^ (q * BT) := shrCe_sub_lt rbits_le_bt (le_of_lt hqm)
      (mul_scalar_lt bt_pos hencl.2.1 hhm_nc) hmR hcur (fun i h => by
        rw [slot_mul_scalar bt_pos hencl.2.1 hhm_nc i]; simp [h, hhi_nc i h])
    have hhi_sh_lt : dHi * 2 ^ BT < 2 ^ ((q + 1) * BT) := by
      rw [add_mul, one_mul, pow_add]; exact Nat.mul_lt_mul_of_pos_right hdHi_lt (Nat.two_pow_pos BT)
    have hlo_sh_lt : dLo * 2 ^ BT < 2 ^ ((q + 1) * BT) := by
      rw [add_mul, one_mul, pow_add]; exact Nat.mul_lt_mul_of_pos_right hdLo_lt (Nat.two_pow_pos BT)
    have hhi_q1 : hi < 2 ^ ((q + 1) * BT) :=
      lt_of_lt_of_le hencl.2.1 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right BT (by omega)))
    have hlo_q1 : lo < 2 ^ ((q + 1) * BT) :=
      lt_of_lt_of_le hencl.1 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right BT (by omega)))
    have hdHi_s_lt : ∀ j < q, slot BT dHi j < 2 ^ 350 := fun j hj => by
      rw [hdHi_sl j]; simp only [hj, ↓reduceIte]
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add, show RBITS + 350 = 390 by decide]
      exact add_two_pow_lt (k := 389) (mul_two_pow_lt (hhi_lt j hj) hrHi_lt (by decide))
        (two_pow_sub_one_lt_pow (by decide)) (by decide)
    have hdLo_le_dHi : ∀ j < q, slot BT dLo j ≤ slot BT dHi j := fun j hj => by
      rw [hdLo_sl j, hdHi_sl j]; simp only [hj, ↓reduceIte]
      apply Nat.div_le_div_right
      exact le_trans (Nat.mul_le_mul (hlo_le j hj) (Nat.le_succ rLo)) (Nat.le_add_right _ _)
    have hadd_bound : ∀ a b : ℕ, a < 2 ^ 350 → b < 2 ^ 350 → a + b < 2 ^ BT := fun a b ha hb =>
      add_two_pow_lt ha hb (by decide)
    have hhi_anc : ∀ j < q + 1, slot BT hi j + slot BT (dHi * 2 ^ BT) j < 2 ^ BT := fun j hj => by
      have hsh : slot BT (dHi * 2 ^ BT) j = if 1 ≤ j then slot BT dHi (j - 1) else 0 := by
        simpa [Nat.shiftLeft_eq] using slot_shiftLeft_mul BT dHi 1 j
      rw [hsh]; apply hadd_bound
      · by_cases h : j < q
        · exact lt_of_lt_of_le (hhi_lt j h) (two_pow_mono (by decide))
        · rw [slot_eq_zero_of_lt hencl.2.1 (Nat.le_of_not_lt h)]; exact Nat.two_pow_pos 350
      · split_ifs with h1; exact hdHi_s_lt (j - 1) (by omega); exact Nat.two_pow_pos 350
    have hlo_anc : ∀ j < q + 1, slot BT lo j + slot BT (dLo * 2 ^ BT) j < 2 ^ BT := fun j hj => by
      have hsh : slot BT (dLo * 2 ^ BT) j = if 1 ≤ j then slot BT dLo (j - 1) else 0 := by
        simpa [Nat.shiftLeft_eq] using slot_shiftLeft_mul BT dLo 1 j
      rw [hsh]; apply hadd_bound
      · by_cases h : j < q
        · exact lt_of_lt_of_le (lt_of_le_of_lt (hlo_le j h) (hhi_lt j h))
            (two_pow_mono (by decide))
        · rw [slot_eq_zero_of_lt hencl.1 (by omega)]; exact Nat.two_pow_pos _
      · split_ifs with h1
        · exact lt_of_le_of_lt (hdLo_le_dHi (j - 1) (by omega)) (hdHi_s_lt (j - 1) (by omega))
        · exact Nat.two_pow_pos _
    have hhi'_sl : ∀ j < q + 1, slot BT hi' j =
        slot BT hi j + if 1 ≤ j then slot BT dHi (j - 1) else 0 := fun j hj => by
      rw [slot_add_no_carry bt_pos hhi_q1 hhi_sh_lt hhi_anc j]; simp only [hj, ↓reduceIte]
      congr 1; simpa [Nat.shiftLeft_eq] using slot_shiftLeft_mul BT dHi 1 j
    have hlo'_sl : ∀ j < q + 1, slot BT lo' j =
        slot BT lo j + if 1 ≤ j then slot BT dLo (j - 1) else 0 := fun j hj => by
      rw [slot_add_no_carry bt_pos hlo_q1 hlo_sh_lt hlo_anc j]; simp only [hj, ↓reduceIte]
      congr 1; simpa [Nat.shiftLeft_eq] using slot_shiftLeft_mul BT dLo 1 j
    have hPcoeff : ∀ j, (PtildePart m (q + 1)).coeff j =
        (PtildePart m q).coeff j +
        if 1 ≤ j then (PtildePart m q).coeff (j - 1) * ((num : ℚ) / (den : ℚ)) else 0 := fun j => by
      have hs : PtildePart m (q + 1) = PtildePart m q * (1 + C ((num : ℚ) / (den : ℚ)) * X) := by
        unfold PtildePart; exact Finset.prod_Ico_succ_top hq1 _
      rw [hs, mul_add, mul_one, coeff_add]; congr 1
      rcases j with _ | j'
      · simp
      · rw [← mul_assoc, coeff_mul_X, mul_comm _ (C _), coeff_C_mul]; simp [mul_comm]
    have hencl' : EnclNN SHBITS (q + 1) lo' hi' (PtildePart m (q + 1)) := by
      refine ⟨add_lt_no_carry bt_pos hlo_q1 hlo_sh_lt hlo_anc,
              add_lt_no_carry bt_pos hhi_q1 hhi_sh_lt hhi_anc, ?_, ?_, ?_⟩
      · intro j; rw [hPcoeff j]; apply add_nonneg (hencl.2.2.1 j)
        split_ifs; exact mul_nonneg (hencl.2.2.1 _) (by positivity); exact le_refl 0
      · intro j hj; rw [hPcoeff j, hencl.2.2.2.1 j (by omega), zero_add]
        split_ifs with h1; rw [hencl.2.2.2.1 (j - 1) (by omega), zero_mul]; rfl
      · intro j hj; rw [hlo'_sl j hj, hhi'_sl j hj, hPcoeff j, add_mul]; push_cast
        have hm0 : (slot BT lo j : ℚ) ≤ (PtildePart m q).coeff j * (2 : ℚ) ^ SHBITS ∧
            (PtildePart m q).coeff j * (2 : ℚ) ^ SHBITS ≤ (slot BT hi j : ℚ) := by
          by_cases h : j < q
          · exact hencl.2.2.2.2 j h
          · rw [slot_eq_zero_of_lt hencl.1 (by omega), slot_eq_zero_of_lt hencl.2.1 (by omega),
                hencl.2.2.2.1 j (by omega)]; simp
        constructor
        · apply add_le_add hm0.1; split_ifs with h1
          · rw [hdLo_sl (j - 1)]; simp only [show j - 1 < q by omega, ↓reduceIte]
            exact floor_mul_recip_le hden_pos (hencl.2.2.1 _) (hencl.2.2.2.2 (j - 1) (by omega)).1
          · simp
        · apply add_le_add hm0.2; split_ifs with h1
          · rw [hdHi_sl (j - 1)]; simp only [show j - 1 < q by omega, ↓reduceIte]
            exact le_ceil_mul_recip hden_pos (hencl.2.2.2.2 (j - 1) (by omega)).2
          · simp
    have hsum' : slotSumQ (q + 1) hi' ≤
        (2 : ℚ) ^ SHBITS * (5 / 8 : ℚ) ^ q * ((m + q).choose q : ℚ) := by
      have hsq : slotSumQ (q + 1) hi' = slotSumQ q hi + slotSumQ q dHi := by
        unfold slotSumQ
        rw [sum_congr rfl (fun j hj => by rw [hhi'_sl j (mem_range.1 hj), Nat.cast_add]),
            sum_add_distrib]
        congr 1
        · rw [sum_range_succ, slot_eq_zero_of_lt hencl.2.1 (le_refl q)]; simp
        · rw [sum_range_succ']; simp
      have hr_le : ((rHi : ℕ) : ℚ) / (2 : ℚ) ^ RBITS ≤
          (num : ℚ) / (den : ℚ) + 1 / (2 : ℚ) ^ RBITS := by
        have : ((rLo : ℕ) : ℚ) / (2 : ℚ) ^ RBITS ≤ (num : ℚ) / (den : ℚ) := by
          rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 hden_pos)]
          exact_mod_cast Nat.div_mul_le_self (num * 2 ^ RBITS) den
        simp only [rHi, Nat.cast_add, Nat.cast_one, add_div]; linarith
      have hdHi_sum : slotSumQ q dHi ≤
          ((num : ℚ) / (den : ℚ) + 1 / (2 : ℚ) ^ RBITS) * slotSumQ q hi + (q : ℚ) := by
        have hstep1 : slotSumQ q dHi ≤
            ((rHi : ℚ) / (2 : ℚ) ^ RBITS) * slotSumQ q hi + (q : ℚ) := by
          unfold slotSumQ
          calc ∑ j ∈ range q, (slot BT dHi j : ℚ)
              ≤ ∑ j ∈ range q, ((slot BT hi j : ℚ) * (rHi : ℚ) / (2 : ℚ) ^ RBITS + 1) := by
                apply sum_le_sum; intro j hj; rw [mem_range] at hj
                rw [hdHi_sl j]; simp only [hj, ↓reduceIte]
                have hc := ceil_div_pow_le_add_one (slot BT hi j * rHi) RBITS
                rw [Nat.cast_mul] at hc; exact hc
            _ = ((rHi : ℚ) / (2 : ℚ) ^ RBITS) * (∑ j ∈ range q, (slot BT hi j : ℚ)) + (q : ℚ) := by
                rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, mul_sum]
                congr 1; apply sum_congr rfl; intro j _; ring
        have hm := mul_le_mul_of_nonneg_right hr_le (slotSumQ_nonneg q hi)
        linarith
      have hS_ge : (2 : ℚ) ^ SHBITS ≤ slotSumQ q hi := by
        have h0 : (2 : ℚ) ^ SHBITS ≤ (slot BT hi 0 : ℚ) := by exact_mod_cast hlo0
        exact le_trans h0 (single_le_sum (f := fun i => (slot BT hi i : ℚ))
          (fun _ _ => Nat.cast_nonneg _) (mem_range.2 (by omega)))
      have hq_frac : (q : ℚ) ≤ ((q : ℚ) / (2 : ℚ) ^ SHBITS) * slotSumQ q hi := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 2) SHBITS)]
        exact mul_le_mul_of_nonneg_left hS_ge (Nat.cast_nonneg _)
      have hfac : 1 + (num : ℚ) / (den : ℚ) + 1 / (2 : ℚ) ^ RBITS + (q : ℚ) / (2 : ℚ) ^ SHBITS ≤
          (5 / 8 : ℚ) * ((m + q : ℕ) : ℚ) / (q : ℚ) := by
        have hqpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.2 (by omega)
        have hq228 : (q : ℚ) ≤ 228 := by exact_mod_cast (show q ≤ 228 by omega)
        have hm_q : (1 : ℚ) ≤ (m : ℚ) - (q : ℚ) := by
          have h' : ((q + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show q + 1 ≤ m by omega)
          push_cast at h'; linarith
        have herr : 8 * (q : ℚ) * (1 / (2 : ℚ) ^ RBITS + (q : ℚ) / (2 : ℚ) ^ SHBITS) ≤ 1 := by
          have h1 : 8 * (q : ℚ) ≤ 8 * 228 := by linarith
          have h2 : 1 / (2 : ℚ) ^ RBITS + (q : ℚ) / (2 : ℚ) ^ SHBITS ≤
              1 / (2 : ℚ) ^ 40 + 228 / (2 : ℚ) ^ 36 := by
            unfold RBITS SHBITS
            exact add_le_add (le_refl _)
              (div_le_div_of_nonneg_right hq228 (by norm_num : (0 : ℚ) ≤ (2 : ℚ) ^ 36))
          have h3 : (8 * 228 : ℚ) * (1 / (2 : ℚ) ^ 40 + 228 / (2 : ℚ) ^ 36) ≤ 1 := by norm_num
          exact le_trans (mul_le_mul h1 h2
            (add_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) (by positivity)))
            (by norm_num)) h3
        have hnum_q : (num : ℚ) = 2 * (m : ℚ) - (q : ℚ) := by
          have h' : ((num + q : ℕ) : ℚ) = ((2 * m : ℕ) : ℚ) := by
            exact_mod_cast (show num + q = 2 * m by omega)
          push_cast at h'; linarith
        rw [hnum_q, show (den : ℚ) = 4 * (q : ℚ) by push_cast [den]; ring]; push_cast
        have hdiff : (5 / 8 : ℚ) * ((m : ℚ) + (q : ℚ)) / (q : ℚ) -
            (1 + (2 * (m : ℚ) - (q : ℚ)) / (4 * (q : ℚ))) =
            ((m : ℚ) - (q : ℚ)) / (8 * (q : ℚ)) := by field_simp; ring
        have hinv : 1 / (2 : ℚ) ^ RBITS + (q : ℚ) / (2 : ℚ) ^ SHBITS ≤ 1 / (8 * (q : ℚ)) := by
          rw [le_div_iff₀ (by positivity : (0 : ℚ) < 8 * (q : ℚ))]; linarith
        linarith [div_le_div_of_nonneg_right hm_q (by positivity : (0 : ℚ) ≤ 8 * (q : ℚ))]
      have hch_id : ((m + q : ℕ) : ℚ) * ((m + q - 1).choose (q - 1) : ℚ) =
          (q : ℚ) * ((m + q).choose q : ℚ) := by
        have hnat := Nat.add_one_mul_choose_eq (m + q - 1) (q - 1)
        rw [show m + q - 1 + 1 = m + q by omega, show q - 1 + 1 = q by omega, mul_comm _ q] at hnat
        exact_mod_cast hnat
      calc slotSumQ (q + 1) hi'
          ≤ (1 + (num : ℚ) / (den : ℚ) + 1 / (2 : ℚ) ^ RBITS +
              (q : ℚ) / (2 : ℚ) ^ SHBITS) * slotSumQ q hi := by linarith
        _ ≤ ((5 / 8 : ℚ) * ((m + q : ℕ) : ℚ) / (q : ℚ)) * slotSumQ q hi :=
            mul_le_mul_of_nonneg_right hfac (le_trans (by positivity) hS_ge)
        _ ≤ ((5 / 8 : ℚ) * ((m + q : ℕ) : ℚ) / (q : ℚ)) *
              ((2 : ℚ) ^ SHBITS * (5 / 8 : ℚ) ^ (q - 1) * ((m + q - 1).choose (q - 1) : ℚ)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (2 : ℚ) ^ SHBITS * (5 / 8 : ℚ) ^ q *
              (((m + q : ℕ) : ℚ) * ((m + q - 1).choose (q - 1) : ℚ) / (q : ℚ)) := by
            rw [show (5 / 8 : ℚ) ^ q = (5 / 8 : ℚ) * (5 / 8 : ℚ) ^ (q - 1) by
              rw [← pow_succ', show q - 1 + 1 = q by omega]]; ring
        _ = _ := by rw [hch_id, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (by omega))]
    have hcur' : IsConstMask (2 ^ RBITS - 1) (q + 1) (curLoR * 2 ^ BT + loRPat) := by
      have hpl : loRPat < 2 ^ BT := by
        rw [hpat]; exact lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.pow_lt_pow_right (by norm_num) (by decide))
      have hsl : curLoR * 2 ^ BT < 2 ^ ((q + 1) * BT) := by
        rw [add_mul, one_mul, pow_add]; exact Nat.mul_lt_mul_of_pos_right hcur.1 (Nat.two_pow_pos BT)
      have hpl' : loRPat < 2 ^ ((q + 1) * BT) := lt_of_lt_of_le hpl
        (Nat.pow_le_pow_right (by norm_num) (by nlinarith [bt_pos]))
      have hnc : ∀ j < q + 1, slot BT (curLoR * 2 ^ BT) j + slot BT loRPat j < 2 ^ BT := fun j hj => by
        rw [show slot BT (curLoR * 2 ^ BT) j = if 1 ≤ j then slot BT curLoR (j - 1) else 0 by
          simpa [Nat.shiftLeft_eq] using slot_shiftLeft_mul BT curLoR 1 j]
        rcases j with _ | j'
        · simp only [Nat.not_le_of_gt (by decide : 0 < 1), ↓reduceIte, zero_add,
            slot, zero_mul, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hpl, hpl]
        · simp only [show 1 ≤ j' + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
          rw [slot_eq_zero_of_lt (x := loRPat) (len := 1) (by simpa using hpl) (by omega),
              add_zero, hcur.2 j']
          simp [show j' < q by omega, hpat ▸ hpl]
      refine ⟨add_lt_no_carry bt_pos hsl hpl' hnc, fun j => ?_⟩
      rw [slot_add_no_carry bt_pos hsl hpl' hnc j]
      split_ifs with hj
      · rw [show slot BT (curLoR * 2 ^ BT) j = if 1 ≤ j then slot BT curLoR (j - 1) else 0 by
          simpa [Nat.shiftLeft_eq] using slot_shiftLeft_mul BT curLoR 1 j]
        rcases j with _ | j'
        · simp only [Nat.not_le_of_gt (by decide : 0 < 1), ↓reduceIte, zero_add,
            slot, zero_mul, pow_zero, Nat.div_one]
          rw [Nat.mod_eq_of_lt hpl, hpat]
        · simp only [show 1 ≤ j' + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
          rw [slot_eq_zero_of_lt (x := loRPat) (len := 1) (by simpa using hpl) (by omega),
              add_zero, hcur.2 j']
          simp [show j' < q by omega]
      · rfl
    have hstep : buildPtildeGo m mR loRPat (r + 1) q curLoR lo hi =
        buildPtildeGo m mR loRPat r (q + 1) (curLoR * 2 ^ BT + loRPat) lo' hi' := by
      conv_lhs => unfold buildPtildeGo
      dsimp only
      simp only [nat_add', nat_mul', nat_shl, nat_div', nat_sub']
      have hq4 : q * 2 ^ 2 = 4 * q := by ring
      rw [hq4]
    rw [hstep]
    simpa [Nat.add_sub_cancel, show m + (q + 1) - 1 = m + q by omega] using
      ih (q + 1) (curLoR * 2 ^ BT + loRPat) lo' hi' (by omega) (by omega) hcur' hencl'
        (by rw [hhi'_sl 0 (by omega)]; simp [hlo0]) hsum'

lemma buildPtilde_init {m mR loRPat : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 229)
    (hmR : IsConstMask (2 ^ (BT - RBITS) - 1) m mR) (hpat : loRPat = 2 ^ RBITS - 1) :
    let res := buildPtildeGo m mR loRPat (m - 1) 1 loRPat (2 ^ SHBITS) (2 ^ SHBITS)
    EnclNN SHBITS m res.1 res.2 (Ptilde m) ∧
    slotSumQ m res.2 ≤ (2 : ℚ) ^ 37 * (5 / 2 : ℚ) ^ (m - 1) := by
  have hs_lt : 2 ^ SHBITS < 2 ^ BT := Nat.pow_lt_pow_right (by norm_num) (by decide)
  have hp_lt : loRPat < 2 ^ BT := by
    rw [hpat]; exact lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.pow_lt_pow_right (by norm_num) (by decide))
  refine buildPtildeGo_spec m mR loRPat (m - 1) 1 loRPat (2 ^ SHBITS) (2 ^ SHBITS)
    hm1 hm2 (le_refl 1) (by omega) hmR hpat
    ⟨by simpa using hp_lt, fun j => by
      rcases j with _ | j'
      · simp only [Nat.zero_lt_one, ↓reduceIte, slot, zero_mul, pow_zero, Nat.div_one]
        rw [Nat.mod_eq_of_lt hp_lt, hpat]
      · simp only [show ¬ (j' + 1 < 1) by omega, ↓reduceIte]
        exact slot_eq_zero_of_lt (len := 1) (by simpa using hp_lt) (by omega)⟩
    ⟨by simpa using hs_lt, by simpa using hs_lt,
      fun j => by simp [PtildePart, coeff_one]; split_ifs <;> norm_num,
      fun j hj => by simp [PtildePart, coeff_one, show j ≠ 0 by omega],
      fun j hj => by
        have : j = 0 := by omega
        subst this; simp [PtildePart, slot, Nat.mod_eq_of_lt hs_lt]⟩
    (by simp [slot, Nat.mod_eq_of_lt hs_lt])
    (by simp [slotSumQ, slot, Nat.mod_eq_of_lt hs_lt])

/-- Envelope `powCap u` bounding `slotSumQ` during `powPlusGo` binary exponentiation. -/
def powCap (u : ℕ) : ℚ :=
  if u = 0 then (2 : ℚ) ^ SHBITS
  else (2 : ℚ) ^ SHBITS * (13 / 10 : ℚ) ^ u / (1 + 1 / (2 : ℚ) ^ 20)

lemma powCap_lt_128 {u : ℕ} (hu : u ≤ 228) : powCap u < (2 : ℚ) ^ 128 := by
  unfold powCap; split_ifs with h0
  · unfold SHBITS; norm_num
  · have hden : (1 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ 20 := by norm_num
    calc (2 : ℚ) ^ SHBITS * (13 / 10 : ℚ) ^ u / (1 + 1 / (2 : ℚ) ^ 20)
        ≤ (2 : ℚ) ^ SHBITS * (13 / 10 : ℚ) ^ u := div_le_self (by positivity) hden
      _ ≤ (2 : ℚ) ^ SHBITS * (13 / 10 : ℚ) ^ 230 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ < (2 : ℚ) ^ 36 * (2 : ℚ) ^ 92 := mul_lt_mul_of_pos_left thirteen_tenths_230_lt (by positivity)
      _ = (2 : ℚ) ^ 128 := by rw [← pow_add]

lemma powPlus_mul_step {len u v la ha lb hb kSh kLoSh : ℕ}
    (hlen : len ≤ 229) (hv : 1 ≤ v) (huv : u + v < len)
    (hkSh : IsConstMask (2 ^ (BT - SHBITS) - 1) len kSh)
    (hkLo : IsConstMask (2 ^ SHBITS - 1) len kLoSh)
    (hA : EnclNN SHBITS (u + 1) la ha ((1 + C (1 / 4 : ℚ) * X) ^ u))
    (hB : EnclNN SHBITS (v + 1) lb hb ((1 + C (1 / 4 : ℚ) * X) ^ v))
    (hA0 : u = 0 → ha = 2 ^ SHBITS)
    (hAsum : slotSumQ (u + 1) ha ≤ powCap u)
    (hBsum : slotSumQ (v + 1) hb ≤ powCap v) :
    EnclNN SHBITS (u + v + 1)
      (shrFl (la * lb) SHBITS kSh) (shrCe (ha * hb) SHBITS kSh kLoSh)
      ((1 + C (1 / 4 : ℚ) * X) ^ (u + v)) ∧
    slotSumQ (u + v + 1) (shrCe (ha * hb) SHBITS kSh kLoSh) ≤ powCap (u + v) := by
  have ha_lt : slotSumQ (u + 1) ha < (2 : ℚ) ^ 128 :=
    lt_of_le_of_lt hAsum (powCap_lt_128 (by omega))
  have hb_lt : slotSumQ (v + 1) hb < (2 : ℚ) ^ 128 :=
    lt_of_le_of_lt hBsum (powCap_lt_128 (by omega))
  have hnc : ∀ k < len,
      (∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i)) + (2 ^ SHBITS - 1) < 2 ^ BT := by
    intro k hk
    have hq : ((∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i) : ℕ) : ℚ) < (2 : ℚ) ^ 256 := by
      have h1 : ((∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i) : ℕ) : ℚ) ≤
          slotSumQ len ha * slotSumQ len hb :=
        le_trans
          (single_le_sum
            (f := fun t => ((∑ i ∈ range (t + 1), slot BT ha i * slot BT hb (t - i) : ℕ) : ℚ))
            (fun _ _ => Nat.cast_nonneg _) (mem_range.2 hk))
          (slotSumQ_conv_le len ha hb)
      have hsa : slotSumQ len ha = slotSumQ (u + 1) ha := by
        unfold slotSumQ; symm; exact sum_subset (range_mono (by omega)) fun j _ hn => by
          have : u + 1 ≤ j := by rw [mem_range] at hn; omega
          rw [slot_eq_zero_of_lt hA.2.1 this]; rfl
      have hsb : slotSumQ len hb = slotSumQ (v + 1) hb := by
        unfold slotSumQ; symm; exact sum_subset (range_mono (by omega)) fun j _ hn => by
          have : v + 1 ≤ j := by rw [mem_range] at hn; omega
          rw [slot_eq_zero_of_lt hB.2.1 this]; rfl
      rw [hsa, hsb] at h1
      calc _ ≤ slotSumQ (u + 1) ha * slotSumQ (v + 1) hb := h1
        _ < (2 : ℚ) ^ 128 * (2 : ℚ) ^ 128 :=
            mul_lt_mul'' ha_lt hb_lt (slotSumQ_nonneg _ _) (slotSumQ_nonneg _ _)
        _ = (2 : ℚ) ^ 256 := by rw [← pow_add]
    have hnat : ∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i) < 2 ^ 256 :=
      nat_lt_two_pow_of_rat hq
    exact add_two_pow_lt (k := 256) hnat (two_pow_sub_one_lt_pow (by decide)) (by decide)
  have ⟨hmul, hce⟩ := enclNN_mul_shr (len := len) (by omega) hA hB hkSh hkLo hnc
  rw [← pow_add] at hmul
  have hzero_hi : ∀ k, u + v + 1 ≤ k → slot BT (shrCe (ha * hb) SHBITS kSh kLoSh) k = 0 := by
    intro k hk
    by_cases hkl : k < len
    · rw [hce k hkl]
      have hz : ∑ i ∈ range (k + 1), slot BT ha i * slot BT hb (k - i) = 0 := by
        apply sum_eq_zero; intro i hi; rw [mem_range] at hi
        by_cases h1 : u + 1 ≤ i
        · rw [slot_eq_zero_of_lt hA.2.1 h1, zero_mul]
        · rw [slot_eq_zero_of_lt hB.2.1 (by omega), mul_zero]
      rw [hz, zero_add]; exact Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos SHBITS) (by norm_num))
    · exact slot_eq_zero_of_lt hmul.2.1 (by omega)
  have hzero_lo : ∀ k, u + v + 1 ≤ k → slot BT (shrFl (la * lb) SHBITS kSh) k = 0 := by
    intro k hk
    by_cases hkl : k < len
    · have ⟨h1, h2⟩ := hmul.2.2.2.2 k hkl
      have hp0 : ((1 + C (1 / 4 : ℚ) * X) ^ (u + v)).coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (plusQuarter_natDegree_le _) (by omega))
      rw [hp0, zero_mul] at h1
      have : slot BT (shrFl (la * lb) SHBITS kSh) k ≤ 0 := by exact_mod_cast h1
      omega
    · exact slot_eq_zero_of_lt hmul.1 (by omega)
  have hlt_of_zero : ∀ x, (∀ k, u + v + 1 ≤ k → slot BT x k = 0) → x < 2 ^ ((u + v + 1) * BT) := by
    intro x hx; apply lt_two_pow_of_testBit_eq_false; intro i hi
    have hb' : i % BT < BT := Nat.mod_lt i bt_pos
    have hj' : u + v + 1 ≤ i / BT := (Nat.le_div_iff_mul_le bt_pos).2 hi
    have hij : i / BT * BT + i % BT = i := by have := Nat.div_add_mod i BT; linarith
    have htb := congrArg (fun n => n.testBit (i % BT)) (hx (i / BT) hj')
    rw [testBit_slot, Nat.zero_testBit] at htb; simpa [hb', hij] using htb
  refine ⟨⟨hlt_of_zero _ hzero_lo, hlt_of_zero _ hzero_hi, hmul.2.2.1,
    fun j hj => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (plusQuarter_natDegree_le _) (by omega)),
    fun j hj => hmul.2.2.2.2 j (by omega)⟩, ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [zero_add]
    have hha : ha = 2 ^ SHBITS := hA0 rfl
    have heq_sl : ∀ k < v + 1, slot BT (shrCe (ha * hb) SHBITS kSh kLoSh) k = slot BT hb k := by
      intro k hk; rw [hce k (by omega), hha, sum_range_succ']
      have hhs : 2 ^ SHBITS < 2 ^ BT := Nat.pow_lt_pow_right (by norm_num) (by decide)
      have hz : ∑ i ∈ range k, slot BT (2 ^ SHBITS) (i + 1) * slot BT hb (k - (i + 1)) = 0 :=
        sum_eq_zero fun i _ => by
          rw [slot_eq_zero_of_lt (len := 1) (by simpa using hhs) (by omega), zero_mul]
      rw [hz, zero_add, Nat.sub_zero, show slot BT (2 ^ SHBITS) 0 = 2 ^ SHBITS by
        simp [slot, Nat.mod_eq_of_lt hhs], mul_comm, add_comm,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos SHBITS),
        Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos SHBITS) (by norm_num)), zero_add]
    have : slotSumQ (v + 1) (shrCe (ha * hb) SHBITS kSh kLoSh) = slotSumQ (v + 1) hb :=
      sum_congr rfl fun k hk => by rw [heq_sl k (mem_range.1 hk)]
    rw [this]; exact hBsum
  · have hsum_le : slotSumQ (u + v + 1) (shrCe (ha * hb) SHBITS kSh kLoSh) ≤
        slotSumQ (u + 1) ha * slotSumQ (v + 1) hb / (2 : ℚ) ^ SHBITS + (len : ℚ) := by
      have hsub : slotSumQ (u + v + 1) (shrCe (ha * hb) SHBITS kSh kLoSh) ≤
          slotSumQ len (shrCe (ha * hb) SHBITS kSh kLoSh) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
      exact le_trans hsub (slotSumQ_shrCe_mul_le (by omega) (by omega) (by omega) hA hB hkSh hkLo hnc)
    have hcoeff0 : ∀ n, ((1 + C (1 / 4 : ℚ) * X) ^ n).coeff 0 = 1 := fun n => by
      rw [coeff_zero_eq_eval_zero]; simp
    have hA_ge : (2 : ℚ) ^ SHBITS ≤ slotSumQ (u + 1) ha := by
      have h0 := (hA.2.2.2.2 0 (by omega)).2; rw [hcoeff0, one_mul] at h0
      exact le_trans h0 (single_le_sum (f := fun i => (slot BT ha i : ℚ))
        (fun _ _ => by positivity) (mem_range.2 (by omega)))
    have hB_ge : (2 : ℚ) ^ SHBITS ≤ slotSumQ (v + 1) hb := by
      have h0 := (hB.2.2.2.2 0 (by omega)).2; rw [hcoeff0, one_mul] at h0
      exact le_trans h0 (single_le_sum (f := fun i => (slot BT hb i : ℚ))
        (fun _ _ => by positivity) (mem_range.2 (by omega)))
    have hprod_ge : (2 : ℚ) ^ SHBITS ≤
        slotSumQ (u + 1) ha * slotSumQ (v + 1) hb / (2 : ℚ) ^ SHBITS := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul hA_ge hB_ge (by positivity) (le_trans (by positivity) hA_ge)
    have hlen_c : (len : ℚ) ≤ (1 / (2 : ℚ) ^ 20) * (2 : ℚ) ^ SHBITS := by
      have hl : (len : ℚ) ≤ 229 := by exact_mod_cast hlen
      have hnum : (229 : ℚ) ≤ (1 / (2 : ℚ) ^ 20) * (2 : ℚ) ^ 36 := by norm_num
      unfold SHBITS; exact le_trans hl hnum
    have hstep_eps : slotSumQ (u + 1) ha * slotSumQ (v + 1) hb / (2 : ℚ) ^ SHBITS + (len : ℚ) ≤
        (1 + 1 / (2 : ℚ) ^ 20) *
          (slotSumQ (u + 1) ha * slotSumQ (v + 1) hb / (2 : ℚ) ^ SHBITS) := by
      have : (len : ℚ) ≤ (1 / (2 : ℚ) ^ 20) *
          (slotSumQ (u + 1) ha * slotSumQ (v + 1) hb / (2 : ℚ) ^ SHBITS) :=
        le_trans hlen_c (mul_le_mul_of_nonneg_left hprod_ge (by norm_num))
      linarith
    have heps : (1 : ℚ) + 1 / (2 : ℚ) ^ 20 ≠ 0 := by norm_num
    calc slotSumQ (u + v + 1) (shrCe (ha * hb) SHBITS kSh kLoSh)
        ≤ (1 + 1 / (2 : ℚ) ^ 20) *
            (slotSumQ (u + 1) ha * slotSumQ (v + 1) hb / (2 : ℚ) ^ SHBITS) :=
          le_trans hsum_le hstep_eps
      _ ≤ (1 + 1 / (2 : ℚ) ^ 20) * (powCap u * powCap v / (2 : ℚ) ^ SHBITS) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul hAsum hBsum
              (sum_nonneg fun _ _ => by positivity)
              (le_trans (sum_nonneg fun _ _ => by positivity) hAsum))
              (by positivity)) (by norm_num)
      _ = powCap (u + v) := by
          unfold powCap
          simp only [hu0, show v ≠ 0 by omega, show u + v ≠ 0 by omega, ↓reduceIte]
          rw [pow_add]; field_simp [heps]

lemma powPlusGo_spec (kSh kLoSh len fuel e u v sl sh al ah : ℕ)
    (hlen : len ≤ 229) (hv : 1 ≤ v) (he_fuel : e < 2 ^ fuel) (hdeg : u + e * v < len)
    (hkSh : IsConstMask (2 ^ (BT - SHBITS) - 1) len kSh)
    (hkLo : IsConstMask (2 ^ SHBITS - 1) len kLoSh)
    (hS : EnclNN SHBITS (v + 1) sl sh ((1 + C (1 / 4 : ℚ) * X) ^ v))
    (hA : EnclNN SHBITS (u + 1) al ah ((1 + C (1 / 4 : ℚ) * X) ^ u))
    (hA0 : u = 0 → ah = 2 ^ SHBITS)
    (hSsum : slotSumQ (v + 1) sh ≤ powCap v)
    (hAsum : slotSumQ (u + 1) ah ≤ powCap u) :
    let res := powPlusGo kSh kLoSh fuel e sl sh al ah
    EnclNN SHBITS (u + e * v + 1) res.1 res.2 ((1 + C (1 / 4 : ℚ) * X) ^ (u + e * v)) ∧
    slotSumQ (u + e * v + 1) res.2 ≤ powCap (u + e * v) := by
  induction fuel generalizing e u v sl sh al ah with
  | zero =>
    have he0 : e = 0 := by simp at he_fuel; omega
    subst he0; simpa [powPlusGo] using And.intro hA hAsum
  | succ f ih =>
    unfold powPlusGo
    cases he0 : Nat.beq e 0 with
    | true =>
      have : e = 0 := Nat.eq_of_beq_eq_true he0; subst this; simpa using And.intro hA hAsum
    | false =>
      dsimp only
      have hne0 : e ≠ 0 := fun h => by subst h; simp at he0
      cases he1 : Nat.beq e 1 with
      | true =>
        have : e = 1 := Nat.eq_of_beq_eq_true he1; subst this; dsimp only
        rw [nat_mul', nat_mul', one_mul]
        exact powPlus_mul_step hlen hv (by omega) hkSh hkLo hA hS hA0 hAsum hSsum
      | false =>
        dsimp only
        have hge2 : 2 ≤ e := by
          have : e ≠ 1 := fun h => by subst h; simp at he1
          omega
        have hvv : v + v < len := by nlinarith
        have ⟨hS', hSsum'⟩ := powPlus_mul_step hlen hv hvv hkSh hkLo hS hS (fun h => by omega) hSsum hSsum
        rw [nat_mul', nat_mul', nat_shr, nat_land, pow_one, Nat.and_one_is_mod]
        set e' := e / 2
        have he'_lt : e' < 2 ^ f := by rw [pow_succ'] at he_fuel; omega
        have hdiv := Nat.div_add_mod e 2
        cases hpar : e % 2 with
        | zero =>
          dsimp only
          have he2 : 2 * e' = e := by change 2 * (e / 2) = e; omega
          have htot : u + e' * (v + v) = u + e * v := by rw [← he2]; ring
          rw [← htot]
          exact ih e' u (v + v) _ _ al ah (by omega) he'_lt (by omega) hS' hA hA0 hSsum' hAsum
        | succ r =>
          have hr : r = 0 := by have := Nat.mod_lt e (by decide : 0 < 2); omega
          subst hr; dsimp only; rw [nat_mul', nat_mul']
          have he2 : 2 * e' + 1 = e := by change 2 * (e / 2) + 1 = e; omega
          have huv : u + v < len := by nlinarith
          have ⟨hA', hAsum'⟩ := powPlus_mul_step hlen hv huv hkSh hkLo hA hS hA0 hAsum hSsum
          have htot : (u + v) + e' * (v + v) = u + e * v := by rw [← he2]; ring
          rw [← htot]
          exact ih e' (u + v) (v + v) _ _ _ _ (by omega) he'_lt (by omega) hS' hA'
            (fun h => by omega) hSsum' hAsum'

end Permutahedra132213.FiniteCert
