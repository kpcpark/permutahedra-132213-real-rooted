import Permutahedra132213.PermutahedraFiniteCertMain
import Permutahedra132213.PermutahedraFiniteCertRun

/-!
# CDQ Soundness & End-to-End Finite Certificate (`finite_cert_d4_to_229`)

Proves carry-free 2D Kronecker slice lemmas (`mulSlice_slot_spec`, `mulSliceSh_slot_spec`),
structural soundness of the bivariate CDQ divide-and-conquer solver (`cdq_spec`), and top-level
soundness of `runSWAR` (`runSWAR_sound`). Combining `runSWAR_sound` with the pure kernel `rfl`
certificate `cert_swar_d229` yields `finite_cert_d4_to_229`, discharging the exact finite range
`4 ≤ d ≤ 229` (`26,329` coordinates; `26,335` total tilted coordinates evaluated across
`1 ≤ d ≤ 229`) of `MainTheorem3Statement`.
-/

namespace Permutahedra132213.FiniteCert

set_option exponentiation.threshold 512

open Finset Polynomial

/-! ### 1. Prefix No-Carry Addition, Convolution Envelopes & Bit-Cap Bounds -/

private lemma slot_add_no_carry_prefix {w m x y i : ℕ} (hw : 0 < w)
    (hnc : ∀ i' < m, slot w x i' + slot w y i' < 2 ^ w) (hi : i < m) :
    slot w (x + y) i = slot w x i + slot w y i := by
  have hx' : x % 2 ^ (m * w) < 2 ^ (m * w) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hy' : y % 2 ^ (m * w) < 2 ^ (m * w) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hnc' : ∀ i' < m, slot w (x % 2 ^ (m * w)) i' + slot w (y % 2 ^ (m * w)) i' < 2 ^ w :=
    fun i' hi' => by simpa [slot_mod_mul, hi'] using hnc i' hi'
  have hmod : (x + y) % 2 ^ (m * w) = x % 2 ^ (m * w) + y % 2 ^ (m * w) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (add_lt_no_carry hw hx' hy' hnc')]
  have h1 := slot_mod_mul w (x + y) m i
  simp only [hi, ↓reduceIte] at h1
  rw [← h1, hmod, slot_add_no_carry hw hx' hy' hnc' i]
  simp [hi, slot_mod_mul]

private lemma sum_slots_no_carry {α : Type*} [DecidableEq α] {w len : ℕ} (hw : 0 < w)
    (s : Finset α) (f : α → ℕ)
    (hflt : ∀ a ∈ s, f a < 2 ^ (len * w))
    (hnc : ∀ j < len, (∑ a ∈ s, slot w (f a) j) < 2 ^ w) :
    (∑ a ∈ s, f a) < 2 ^ (len * w) ∧
    ∀ j < len, slot w (∑ a ∈ s, f a) j = ∑ a ∈ s, slot w (f a) j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Nat.two_pow_pos _, fun _ _ => by simp [slot]⟩
  | @insert a t hat ih =>
    have hflt_t : ∀ b ∈ t, f b < 2 ^ (len * w) := fun b hb => hflt b (mem_insert_of_mem hb)
    have hnc_t : ∀ j < len, (∑ b ∈ t, slot w (f b) j) < 2 ^ w := fun j hj => by
      have h := hnc j hj; rw [sum_insert hat] at h; exact lt_of_le_of_lt (Nat.le_add_left _ _) h
    have ⟨hlt_t, hsl_t⟩ := ih hflt_t hnc_t
    have hfa := hflt a (mem_insert_self a t)
    have hpair : ∀ j < len, slot w (f a) j + slot w (∑ b ∈ t, f b) j < 2 ^ w := fun j hj => by
      have h := hnc j hj; rw [sum_insert hat] at h; rw [hsl_t j hj]; exact h
    rw [sum_insert hat]
    refine ⟨add_lt_no_carry hw hfa hlt_t hpair, fun j hj => ?_⟩
    rw [slot_add_no_carry hw hfa hlt_t hpair j]; simp only [hj, ↓reduceIte]
    rw [hsl_t j hj, sum_insert hat]

private lemma slot_div_pow_mul (w x k i : ℕ) :
    slot w (x / 2 ^ (k * w)) i = slot w x (i + k) := by
  unfold slot
  rw [Nat.div_div_eq_div_mul, ← pow_add, ← add_mul, add_comm k i]

private lemma rowBitCap_add_le {k s : ℕ} (h : k + s ≤ 229) :
    rowBitCap k + rowBitCap s ≤ 359 := by
  unfold rowBitCap; rw [nat_add', nat_div', nat_mul', nat_add', nat_div', nat_mul']; omega

/-- Strict upper envelope for every `BT`-slot in the partial convolution accumulator. -/
def convBound (lo d : ℕ) : ℕ :=
  (min lo d - 1) * (d + 1) * 2 ^ 359

private lemma convBound_lt_375 {d : ℕ} (hd : d ≤ 229) : convBound d d < 2 ^ 375 := by
  unfold convBound
  have hc : (min d d - 1) * (d + 1) < 2 ^ 16 := by
    rw [min_self]
    calc (d - 1) * (d + 1) ≤ 229 * 230 := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 16 := by decide
  calc (min d d - 1) * (d + 1) * 2 ^ 359
      < 2 ^ 16 * 2 ^ 359 := Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 359)
    _ = 2 ^ 375 := by rw [← pow_add]

private lemma convBound_lt_bt {lo d : ℕ} (hd : d ≤ 229) : convBound lo d < 2 ^ BT := by
  have hle : convBound lo d ≤ convBound d d := by
    unfold convBound
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (by omega) 1))
  exact lt_of_le_of_lt hle (lt_of_lt_of_le (convBound_lt_375 hd) (two_pow_mono (by decide)))

/-- Positive-part partial ODE convolution sum over `s ∈ [1, min lo d)`. -/
noncomputable def convPos (lo d : ℕ) : Polynomial ℚ :=
  ∑ s ∈ Ico 1 (min lo d), (kJpos (d - s) * Apos s + kJneg (d - s) * Aneg s)

/-- Negative-part partial ODE convolution sum over `s ∈ [1, min lo d)`. -/
noncomputable def convNeg (lo d : ℕ) : Polynomial ℚ :=
  ∑ s ∈ Ico 1 (min lo d), (kJneg (d - s) * Apos s + kJpos (d - s) * Aneg s)

private lemma convPos_sub_convNeg {d : ℕ}
    (hnn : ∀ s ∈ Ico 1 d, ∀ j < s, j ≠ 1 → 0 ≤ (Atilde s).coeff j) :
    convPos d d - convNeg d d = ∑ k ∈ Ico 1 d, kJtilde k * Atilde (d - k) := by
  unfold convPos convNeg; rw [min_self, ← sum_sub_distrib]
  have hterm : ∀ s ∈ Ico 1 d,
      (kJpos (d - s) * Apos s + kJneg (d - s) * Aneg s) -
      (kJneg (d - s) * Apos s + kJpos (d - s) * Aneg s) = kJtilde (d - s) * Atilde s := by
    intro s hs
    have hsub : (kJpos (d - s) * Apos s + kJneg (d - s) * Aneg s) -
        (kJneg (d - s) * Apos s + kJpos (d - s) * Aneg s) =
        (kJpos (d - s) - kJneg (d - s)) * (Apos s - Aneg s) := by ring
    rw [hsub, kJpos_sub_kJneg, Apos_sub_Aneg (hnn s hs)]
  rw [sum_congr rfl hterm]
  refine sum_bij (fun s _ => d - s) ?_ ?_ ?_ ?_
  · intro s hs; rw [mem_Ico] at hs ⊢; omega
  · intro s₁ h1 s₂ h2 heq; rw [mem_Ico] at h1 h2; omega
  · intro k hk; rw [mem_Ico] at hk; exact ⟨d - k, mem_Ico.2 (by omega), by omega⟩
  · intro s hs; rw [mem_Ico] at hs; rw [show d - (d - s) = s by omega]

private lemma conv_split_ico {lo mid d : ℕ} (h : lo ≤ mid) :
    Ico 1 (min mid d) = Ico 1 (min lo d) ∪ Ico (max 1 lo) (min mid d) ∧
    Disjoint (Ico 1 (min lo d)) (Ico (max 1 lo) (min mid d)) := by
  refine ⟨?_, ?_⟩
  · ext s; simp only [mem_union, mem_Ico]; omega
  · rw [disjoint_left]; intro s h1 h2; rw [mem_Ico] at h1 h2; omega

/-! ### 2. 2D Packed Invariants (`APacked`, `CPacked`) and Slice Lemmas -/

/-- 2D-packed output invariant for `cdq` on `u`-indices `[lo, lo + len)`. -/
def APacked (dmax bu lo len alp ahp aln1 ahn1 : ℕ) : Prop :=
  alp < 2 ^ (len * bu) ∧ ahp < 2 ^ (len * bu) ∧
  aln1 < 2 ^ (len * bu) ∧ ahn1 < 2 ^ (len * bu) ∧
  ∀ i < len,
    let d := lo + i
    if 1 ≤ d ∧ d ≤ dmax then
      AGoodRow d (slot bu alp i) (slot bu ahp i) (slot bu aln1 i) (slot bu ahn1 i)
    else
      slot bu alp i = 0 ∧ slot bu ahp i = 0 ∧ slot bu aln1 i = 0 ∧ slot bu ahn1 i = 0

/-- 2D-packed partial convolution accumulator invariant on active rows `1 ≤ lo + i ≤ dmax`. -/
def CPacked (dmax bu lo len clp clm chp chm : ℕ) : Prop :=
  ∀ i < len,
    let d := lo + i
    1 ≤ d → d ≤ dmax →
      EnclPair (2 * SHBITS) d (slot bu clp i) (slot bu clm i) (slot bu chp i) (slot bu chm i)
        (convPos lo d) (convNeg lo d) ∧
      ∀ j < d,
        slot BT (slot bu clp i) j ≤ convBound lo d ∧
        slot BT (slot bu clm i) j ≤ convBound lo d ∧
        slot BT (slot bu chp i) j ≤ convBound lo d ∧
        slot BT (slot bu chm i) j ≤ convBound lo d

private lemma mulSlice_eq (g a shBits : ℕ) :
    mulSlice g a shBits = lowBits ((g * a) / 2 ^ shBits) shBits := by
  unfold mulSlice
  cases hg : Nat.beq g 0 with
  | true => have := Nat.eq_of_beq_eq_true hg; subst this; simp [lowBits_eq]
  | false =>
    cases ha : Nat.beq a 0 with
    | true => have := Nat.eq_of_beq_eq_true ha; subst this; simp [lowBits_eq]
    | false => dsimp only; rw [nat_shr, nat_mul']

private lemma mulSliceSh_eq (g a shBits : ℕ) :
    mulSliceSh g a shBits = lowBits ((g * a * 2 ^ BT) / 2 ^ shBits) shBits := by
  unfold mulSliceSh
  cases hg : Nat.beq g 0 with
  | true => have := Nat.eq_of_beq_eq_true hg; subst this; simp [lowBits_eq]
  | false =>
    cases ha : Nat.beq a 0 with
    | true => have := Nat.eq_of_beq_eq_true ha; subst this; simp [lowBits_eq]
    | false => dsimp only; rw [nat_shr, nat_shl, nat_mul']

private lemma mulSlice_slot_spec {dmax stride bu lo half g a : ℕ}
    (hdmax : dmax ≤ 229) (hst : dmax < stride) (hbu : bu = BT * stride)
    (hg_lt : g < 2 ^ ((2 * half) * bu))
    (hg_cap : ∀ k < 2 * half, if 1 ≤ k ∧ k ≤ dmax then RowCap k (rowBitCap k) (slot bu g k)
                              else slot bu g k = 0)
    (ha_lt : a < 2 ^ (half * bu))
    (ha_cap : ∀ s' < half, if 1 ≤ lo + s' ∧ lo + s' ≤ dmax
                           then RowCap (lo + s') (rowBitCap (lo + s')) (slot bu a s')
                           else slot bu a s' = 0)
    {i : ℕ} (hi : i < half) (hd : lo + (half + i) ≤ dmax) :
    let d := lo + (half + i)
    let r := slot bu (mulSlice g a (half * bu)) i
    r < 2 ^ (d * BT) ∧
    ∀ j < d,
      slot BT r j =
        ∑ s ∈ Ico (max 1 lo) (lo + half),
          ∑ t ∈ range (j + 1), slot BT (slot bu g (d - s)) t * slot BT (slot bu a (s - lo)) (j - t) ∧
      slot BT r j ≤ (min (lo + half) d - 1 - (min lo d - 1)) * d * 2 ^ 359 := by
  have hbu_pos : 0 < bu := by rw [hbu]; nlinarith [bt_pos]
  set M := min (2 * half) (dmax + 1 - lo)
  have hterm : ∀ {u k : ℕ}, u < M → k ≤ u →
      let du := lo + u
      slot bu g k * slot bu a (u - k) < 2 ^ (du * BT) ∧
      ∀ j < du,
        slot BT (slot bu g k * slot bu a (u - k)) j =
          (if 1 ≤ k ∧ u - k < half ∧ 1 ≤ lo + (u - k) then
            ∑ t ∈ range (j + 1), slot BT (slot bu g k) t * slot BT (slot bu a (u - k)) (j - t)
          else 0) ∧
        slot BT (slot bu g k * slot bu a (u - k)) j ≤
          if 1 ≤ k ∧ u - k < half ∧ 1 ≤ lo + (u - k) then du * 2 ^ 359 else 0 := by
    intro u k hu hku du
    have hdu : du ≤ dmax := by omega
    have hk2h : k < 2 * half := by omega
    by_cases hact : 1 ≤ k ∧ u - k < half ∧ 1 ≤ lo + (u - k)
    · have hk_le : k ≤ dmax := by omega
      have hs_le : lo + (u - k) ≤ dmax := by omega
      have hgk := hg_cap k hk2h; simp only [hact.1, hk_le, and_self, ↓reduceIte] at hgk
      have has := ha_cap (u - k) hact.2.1; simp only [hact.2.2, hs_le, and_self, ↓reduceIte] at has
      have hks : k + (lo + (u - k)) = du := by omega
      have hsum_rc : rowBitCap k + rowBitCap (lo + (u - k)) ≤ 359 := rowBitCap_add_le (by omega)
      have hprod_lt : slot bu g k * slot bu a (u - k) < 2 ^ (du * BT) := by
        rw [← hks, add_mul, pow_add]; exact Nat.mul_lt_mul'' hgk.1 has.1
      have ht_le : ∀ j t, t < j + 1 →
          slot BT (slot bu g k) t * slot BT (slot bu a (u - k)) (j - t) ≤ 2 ^ 359 := by
        intro j t _
        by_cases htk : t < k
        · by_cases hts : j - t < lo + (u - k)
          · exact le_of_lt (lt_of_lt_of_le (mul_two_pow_lt (hgk.2 t htk) (has.2 (j - t) hts) rfl)
              (two_pow_mono hsum_rc))
          · rw [slot_eq_zero_of_lt has.1 (by omega), mul_zero]; exact Nat.zero_le _
        · rw [slot_eq_zero_of_lt hgk.1 (by omega), zero_mul]; exact Nat.zero_le _
      have hconv_le : ∀ j < du,
          (∑ t ∈ range (j + 1), slot BT (slot bu g k) t * slot BT (slot bu a (u - k)) (j - t)) ≤
          du * 2 ^ 359 := fun j hj => calc
        _ ≤ ∑ _t ∈ range (j + 1), 2 ^ 359 := sum_le_sum fun t ht => ht_le j t (mem_range.1 ht)
        _ = (j + 1) * 2 ^ 359 := by rw [sum_const, card_range, smul_eq_mul]
        _ ≤ du * 2 ^ 359 := Nat.mul_le_mul_right _ (by omega)
      have hconv_bt : ∀ j < du,
          (∑ t ∈ range (j + 1), slot BT (slot bu g k) t * slot BT (slot bu a (u - k)) (j - t)) <
          2 ^ BT := fun j hj => calc
        _ ≤ du * 2 ^ 359 := hconv_le j hj
        _ < 2 ^ 16 * 2 ^ 359 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos 359)
        _ = 2 ^ 375 := by rw [← pow_add]
        _ ≤ 2 ^ BT := two_pow_mono (by decide)
      refine ⟨hprod_lt, fun j hj => ?_⟩
      simp only [hact, and_self, ↓reduceIte]
      rw [slot_mul_poly bt_pos hgk.1 has.1 hconv_bt hj]
      exact ⟨rfl, hconv_le j hj⟩
    · have hz : slot bu g k * slot bu a (u - k) = 0 := by
        by_cases hk1 : 1 ≤ k
        · by_cases hsh : u - k < half
          · have hs0 : ¬ (1 ≤ lo + (u - k)) := by omega
            have has := ha_cap (u - k) hsh; simp only [hs0, false_and, ↓reduceIte] at has
            rw [has, mul_zero]
          · rw [slot_eq_zero_of_lt ha_lt (by omega), mul_zero]
        · have hgk := hg_cap k hk2h; simp only [hk1, false_and, ↓reduceIte] at hgk
          rw [hgk, zero_mul]
      refine ⟨by rw [hz]; exact Nat.two_pow_pos _, fun j _ => ?_⟩
      rw [hz]; simp [hact, slot]
  have hrow : ∀ u < M,
      (∑ k ∈ range (u + 1), slot bu g k * slot bu a (u - k)) < 2 ^ ((lo + u) * BT) ∧
      ∀ j < lo + u,
        slot BT (∑ k ∈ range (u + 1), slot bu g k * slot bu a (u - k)) j =
        ∑ k ∈ range (u + 1), slot BT (slot bu g k * slot bu a (u - k)) j := fun u hu => by
    apply sum_slots_no_carry bt_pos
    · intro k hk; exact (hterm hu (Nat.lt_succ_iff.1 (mem_range.1 hk))).1
    · intro j hj
      calc ∑ k ∈ range (u + 1), slot BT (slot bu g k * slot bu a (u - k)) j
          ≤ ∑ _k ∈ range (u + 1), (lo + u) * 2 ^ 359 := sum_le_sum fun k hk => by
              have hle := ((hterm hu (Nat.lt_succ_iff.1 (mem_range.1 hk))).2 j hj).2
              split_ifs at hle; exact hle; exact le_trans hle (Nat.zero_le _)
        _ = (u + 1) * ((lo + u) * 2 ^ 359) := by rw [sum_const, card_range, smul_eq_mul]
        _ = (u + 1) * (lo + u) * 2 ^ 359 := by ring
        _ < 2 ^ 16 * 2 ^ 359 := Nat.mul_lt_mul_of_pos_right
              (by nlinarith [show u + 1 ≤ 230 by omega, show lo + u ≤ 229 by omega,
                             show (2 ^ 16 : ℕ) = 65536 by decide]) (Nat.two_pow_pos 359)
        _ = 2 ^ 375 := by rw [← pow_add]
        _ ≤ 2 ^ BT := two_pow_mono (by decide)
  have hnc_bu : ∀ u < M, (∑ k ∈ range (u + 1), slot bu g k * slot bu a (u - k)) < 2 ^ bu :=
    fun u hu => lt_of_lt_of_le (hrow u hu).1
      (two_pow_mono (by rw [hbu, mul_comm (lo + u) BT]; exact Nat.mul_le_mul_left BT (by omega)))
  have hhiM : half + i < M := by omega
  have hr_eq : slot bu (mulSlice g a (half * bu)) i =
      ∑ k ∈ range (half + i + 1), slot bu g k * slot bu a (half + i - k) := by
    rw [mulSlice_eq, slot_lowBits_mul]; simp only [hi, ↓reduceIte]
    rw [slot_div_pow_mul, add_comm i half, slot_mul_poly hbu_pos hg_lt ha_lt hnc_bu hhiM]
  intro d r
  refine ⟨by rw [show r = _ from hr_eq]; exact (hrow (half + i) hhiM).1, fun j hj => ?_⟩
  rw [show r = _ from hr_eq, (hrow (half + i) hhiM).2 j hj]
  have hsum_eq : ∑ k ∈ range (half + i + 1), slot BT (slot bu g k * slot bu a (half + i - k)) j =
      ∑ s ∈ Ico (max 1 lo) (lo + half),
        ∑ t ∈ range (j + 1), slot BT (slot bu g (d - s)) t * slot BT (slot bu a (s - lo)) (j - t) := by
    have hrew := sum_congr rfl fun k hk =>
      ((hterm hhiM (Nat.lt_succ_iff.1 (mem_range.1 hk))).2 j hj).1
    rw [hrew, ← sum_filter]
    refine sum_bij (fun k _ => lo + (half + i - k)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_filter, mem_range] at hk; rw [mem_Ico]; omega
    · intro k₁ h1 k₂ h2 heq; simp only [mem_filter, mem_range] at h1 h2; omega
    · intro s hs; rw [mem_Ico] at hs
      exact ⟨d - s, by simp only [mem_filter, mem_range]; omega, by omega⟩
    · intro k hk; simp only [mem_filter, mem_range] at hk
      rw [show d - (lo + (half + i - k)) = k by omega,
          show lo + (half + i - k) - lo = half + i - k by omega]
  refine ⟨hsum_eq, ?_⟩
  have hle_sum : ∑ k ∈ range (half + i + 1), slot BT (slot bu g k * slot bu a (half + i - k)) j ≤
      ∑ _k ∈ (range (half + i + 1)).filter (fun k => 1 ≤ k ∧ half + i - k < half ∧ 1 ≤ lo + (half + i - k)),
        d * 2 ^ 359 := by
    rw [sum_filter]
    exact sum_le_sum fun k hk => ((hterm hhiM (Nat.lt_succ_iff.1 (mem_range.1 hk))).2 j hj).2
  have hcard : ((range (half + i + 1)).filter
      (fun k => 1 ≤ k ∧ half + i - k < half ∧ 1 ≤ lo + (half + i - k))).card =
      (Ico (max 1 lo) (lo + half)).card := by
    refine card_bij (fun k _ => lo + (half + i - k)) ?_ ?_ ?_
    · intro k hk; simp only [mem_filter, mem_range] at hk; rw [mem_Ico]; omega
    · intro k₁ h1 k₂ h2 heq; simp only [mem_filter, mem_range] at h1 h2; omega
    · intro s hs; rw [mem_Ico] at hs
      exact ⟨d - s, by simp only [mem_filter, mem_range]; omega, by omega⟩
  rw [sum_const, hcard, Nat.card_Ico, smul_eq_mul, ← mul_assoc] at hle_sum
  exact le_trans hle_sum (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

private lemma mulSliceSh_slot_spec {dmax stride bu lo half g a : ℕ}
    (hdmax : dmax ≤ 229) (hd1 : 1 ≤ dmax) (hst : dmax < stride) (hbu : bu = BT * stride)
    (hg_lt : g < 2 ^ ((2 * half) * bu))
    (hg_cap : ∀ k < 2 * half, if 1 ≤ k ∧ k ≤ dmax then RowCap k (rowBitCap k) (slot bu g k)
                              else slot bu g k = 0)
    (ha_lt : a < 2 ^ (half * bu))
    (ha_cap : ∀ s' < half, if 2 ≤ lo + s' ∧ lo + s' ≤ dmax
                           then slot bu a s' < 2 ^ rowBitCap (lo + s')
                           else slot bu a s' = 0)
    {i : ℕ} (hi : i < half) (hd : lo + (half + i) ≤ dmax) :
    let d := lo + (half + i)
    let r := slot bu (mulSliceSh g a (half * bu)) i
    r < 2 ^ (d * BT) ∧
    ∀ j < d,
      slot BT r j =
        (if 1 ≤ j then
          ∑ s ∈ Ico (max 1 lo) (lo + half), slot BT (slot bu g (d - s)) (j - 1) * slot bu a (s - lo)
        else 0) ∧
      slot BT r j ≤ (min (lo + half) d - 1 - (min lo d - 1)) * 2 ^ 359 := by
  have hbu_pos : 0 < bu := by rw [hbu]; nlinarith [bt_pos]
  have h2st : 2 ≤ stride := by omega
  have ha_sh_nc : ∀ s' < half, slot bu a s' * 2 ^ BT < 2 ^ bu := fun s' hs' => by
    have hlt_bt : slot bu a s' < 2 ^ BT := by
      have hc := ha_cap s' hs'; split_ifs at hc with h
      · exact lt_of_lt_of_le hc (two_pow_mono (rowBitCap_le_bt (by omega)))
      · rw [hc]; exact Nat.two_pow_pos BT
    calc slot bu a s' * 2 ^ BT
        < 2 ^ BT * 2 ^ BT := Nat.mul_lt_mul_of_pos_right hlt_bt (Nat.two_pow_pos BT)
      _ = 2 ^ (BT * 2) := by rw [← pow_add, mul_two]
      _ ≤ 2 ^ bu := two_pow_mono (by rw [hbu]; exact Nat.mul_le_mul_left BT h2st)
  have ha_sh_lt : a * 2 ^ BT < 2 ^ (half * bu) := mul_scalar_lt hbu_pos ha_lt ha_sh_nc
  set M := min (2 * half) (dmax + 1 - lo)
  have hterm : ∀ {u k : ℕ}, u < M → k ≤ u →
      let du := lo + u
      slot bu g k * slot bu (a * 2 ^ BT) (u - k) < 2 ^ (du * BT) ∧
      ∀ j < du,
        slot BT (slot bu g k * slot bu (a * 2 ^ BT) (u - k)) j =
          (if 1 ≤ k ∧ u - k < half ∧ 1 ≤ lo + (u - k) ∧ 1 ≤ j then
            slot BT (slot bu g k) (j - 1) * slot bu a (u - k)
          else 0) ∧
        slot BT (slot bu g k * slot bu (a * 2 ^ BT) (u - k)) j ≤
          if 1 ≤ k ∧ u - k < half ∧ 1 ≤ lo + (u - k) then 2 ^ 359 else 0 := by
    intro u k hu hku du
    have hdu : du ≤ dmax := by omega
    have hk2h : k < 2 * half := by omega
    by_cases hact : 1 ≤ k ∧ u - k < half ∧ 2 ≤ lo + (u - k)
    · have hk_le : k ≤ dmax := by omega
      have hs_le : lo + (u - k) ≤ dmax := by omega
      have hgk := hg_cap k hk2h; simp only [hact.1, hk_le, and_self, ↓reduceIte] at hgk
      have has := ha_cap (u - k) hact.2.1; simp only [hact.2.2, hs_le, and_self, ↓reduceIte] at has
      have hsum_rc : rowBitCap k + rowBitCap (lo + (u - k)) ≤ 359 := rowBitCap_add_le (by omega)
      have hsc_359 : ∀ t < k, slot BT (slot bu g k) t * slot bu a (u - k) < 2 ^ 359 := fun t ht =>
        lt_of_lt_of_le (mul_two_pow_lt (hgk.2 t ht) has rfl) (two_pow_mono hsum_rc)
      have hsc_bt : ∀ t < k, slot BT (slot bu g k) t * slot bu a (u - k) < 2 ^ BT := fun t ht =>
        lt_of_lt_of_le (hsc_359 t ht) (two_pow_mono (by decide))
      have hga_lt : slot bu g k * slot bu a (u - k) < 2 ^ (k * BT) :=
        mul_scalar_lt bt_pos hgk.1 hsc_bt
      have hrew : slot bu g k * slot bu (a * 2 ^ BT) (u - k) =
          (slot bu g k * slot bu a (u - k)) * 2 ^ BT := by
        rw [slot_mul_scalar hbu_pos ha_lt ha_sh_nc (u - k)]; simp only [hact.2.1, ↓reduceIte]; ring
      have hprod_lt : slot bu g k * slot bu (a * 2 ^ BT) (u - k) < 2 ^ (du * BT) := by
        rw [hrew]
        calc (slot bu g k * slot bu a (u - k)) * 2 ^ BT
            < 2 ^ (k * BT) * 2 ^ BT := Nat.mul_lt_mul_of_pos_right hga_lt (Nat.two_pow_pos BT)
          _ = 2 ^ ((k + 1) * BT) := by rw [← pow_add, add_mul, one_mul]
          _ ≤ 2 ^ (du * BT) := two_pow_mono (Nat.mul_le_mul_right BT (by omega))
      refine ⟨hprod_lt, fun j hj => ?_⟩
      rw [hrew, show slot BT ((slot bu g k * slot bu a (u - k)) * 2 ^ BT) j =
            if 1 ≤ j then slot BT (slot bu g k * slot bu a (u - k)) (j - 1) else 0 by
          simpa [Nat.shiftLeft_eq] using slot_shiftLeft_mul BT _ 1 j]
      by_cases hj1 : 1 ≤ j
      · simp only [hj1, hact.1, hact.2.1, show 1 ≤ lo + (u - k) by omega, and_self, ↓reduceIte]
        rw [slot_mul_scalar bt_pos hgk.1 hsc_bt (j - 1)]
        by_cases hjk : j - 1 < k
        · simp only [hjk, ↓reduceIte]; exact ⟨trivial, le_of_lt (hsc_359 (j - 1) hjk)⟩
        · simp only [hjk, ↓reduceIte]; rw [slot_eq_zero_of_lt hgk.1 (by omega), zero_mul]
          exact ⟨rfl, Nat.zero_le _⟩
      · simp [hj1, hact.1, hact.2.1, show 1 ≤ lo + (u - k) by omega]
    · have hz_a : ∀ (_ : 1 ≤ k) (_ : u - k < half), slot bu a (u - k) = 0 := fun _ h2 => by
        have hlt2 : ¬ (2 ≤ lo + (u - k)) := by omega
        have has := ha_cap (u - k) h2; simpa [hlt2] using has
      have hz : slot bu g k * slot bu (a * 2 ^ BT) (u - k) = 0 := by
        by_cases hk1 : 1 ≤ k
        · by_cases hsh : u - k < half
          · rw [slot_mul_scalar hbu_pos ha_lt ha_sh_nc (u - k)]
            simp [hsh, hz_a hk1 hsh]
          · rw [slot_eq_zero_of_lt ha_sh_lt (by omega), mul_zero]
        · have hgk := hg_cap k hk2h; simp only [hk1, false_and, ↓reduceIte] at hgk
          rw [hgk, zero_mul]
      refine ⟨by rw [hz]; exact Nat.two_pow_pos _, fun j _ => ?_⟩
      rw [hz, show slot BT 0 j = 0 by simp [slot]]
      split_ifs with h1 <;> first
        | exact ⟨rfl, Nat.zero_le _⟩
        | (rw [hz_a h1.1 h1.2.1, mul_zero]; exact ⟨rfl, Nat.zero_le _⟩)
  have hrow : ∀ u < M,
      (∑ k ∈ range (u + 1), slot bu g k * slot bu (a * 2 ^ BT) (u - k)) < 2 ^ ((lo + u) * BT) ∧
      ∀ j < lo + u,
        slot BT (∑ k ∈ range (u + 1), slot bu g k * slot bu (a * 2 ^ BT) (u - k)) j =
        ∑ k ∈ range (u + 1), slot BT (slot bu g k * slot bu (a * 2 ^ BT) (u - k)) j := fun u hu => by
    apply sum_slots_no_carry bt_pos
    · intro k hk; exact (hterm hu (Nat.lt_succ_iff.1 (mem_range.1 hk))).1
    · intro j hj
      calc ∑ k ∈ range (u + 1), slot BT (slot bu g k * slot bu (a * 2 ^ BT) (u - k)) j
          ≤ ∑ _k ∈ range (u + 1), 2 ^ 359 := sum_le_sum fun k hk => by
              have hle := ((hterm hu (Nat.lt_succ_iff.1 (mem_range.1 hk))).2 j hj).2
              split_ifs at hle; exact hle; exact le_trans hle (Nat.zero_le _)
        _ = (u + 1) * 2 ^ 359 := by rw [sum_const, card_range, smul_eq_mul]
        _ < 2 ^ 16 * 2 ^ 359 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos 359)
        _ = 2 ^ 375 := by rw [← pow_add]
        _ ≤ 2 ^ BT := two_pow_mono (by decide)
  have hnc_bu : ∀ u < M,
      (∑ k ∈ range (u + 1), slot bu g k * slot bu (a * 2 ^ BT) (u - k)) < 2 ^ bu := fun u hu =>
    lt_of_lt_of_le (hrow u hu).1
      (two_pow_mono (by rw [hbu, mul_comm (lo + u) BT]; exact Nat.mul_le_mul_left BT (by omega)))
  have hhiM : half + i < M := by omega
  have hr_eq : slot bu (mulSliceSh g a (half * bu)) i =
      ∑ k ∈ range (half + i + 1), slot bu g k * slot bu (a * 2 ^ BT) (half + i - k) := by
    rw [mulSliceSh_eq, mul_assoc, slot_lowBits_mul]; simp only [hi, ↓reduceIte]
    rw [slot_div_pow_mul, add_comm i half, slot_mul_poly hbu_pos hg_lt ha_sh_lt hnc_bu hhiM]
  intro d r
  refine ⟨by rw [show r = _ from hr_eq]; exact (hrow (half + i) hhiM).1, fun j hj => ?_⟩
  rw [show r = _ from hr_eq, (hrow (half + i) hhiM).2 j hj]
  have hrew := sum_congr rfl fun k hk =>
    ((hterm hhiM (Nat.lt_succ_iff.1 (mem_range.1 hk))).2 j hj).1
  refine ⟨?_, ?_⟩
  · rw [hrew]
    by_cases hj1 : 1 ≤ j
    · simp only [hj1, and_true, ↓reduceIte, ← sum_filter]
      refine sum_bij (fun k _ => lo + (half + i - k)) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_filter, mem_range] at hk; rw [mem_Ico]; omega
      · intro k₁ h1 k₂ h2 heq; simp only [mem_filter, mem_range] at h1 h2; omega
      · intro s hs; rw [mem_Ico] at hs
        exact ⟨d - s, by simp only [mem_filter, mem_range]; omega, by omega⟩
      · intro k hk; simp only [mem_filter, mem_range] at hk
        rw [show d - (lo + (half + i - k)) = k by omega,
            show lo + (half + i - k) - lo = half + i - k by omega]
    · simp [hj1]
  · have hle_sum : ∑ k ∈ range (half + i + 1),
        slot BT (slot bu g k * slot bu (a * 2 ^ BT) (half + i - k)) j ≤
        ∑ _k ∈ (range (half + i + 1)).filter
          (fun k => 1 ≤ k ∧ half + i - k < half ∧ 1 ≤ lo + (half + i - k)), 2 ^ 359 := by
      rw [sum_filter]
      exact sum_le_sum fun k hk => ((hterm hhiM (Nat.lt_succ_iff.1 (mem_range.1 hk))).2 j hj).2
    have hcard : ((range (half + i + 1)).filter
        (fun k => 1 ≤ k ∧ half + i - k < half ∧ 1 ≤ lo + (half + i - k))).card =
        (Ico (max 1 lo) (lo + half)).card := by
      refine card_bij (fun k _ => lo + (half + i - k)) ?_ ?_ ?_
      · intro k hk; simp only [mem_filter, mem_range] at hk; rw [mem_Ico]; omega
      · intro k₁ h1 k₂ h2 heq; simp only [mem_filter, mem_range] at h1 h2; omega
      · intro s hs; rw [mem_Ico] at hs
        exact ⟨d - s, by simp only [mem_filter, mem_range]; omega, by omega⟩
    rw [sum_const, hcard, Nat.card_Ico, smul_eq_mul] at hle_sum
    exact le_trans hle_sum (Nat.mul_le_mul_right _ (by omega))

/-! ### 3. Structural CDQ Soundness (`cdq_spec`) -/

private lemma cdq_zero (dmax bu divMask loDiv mask4 lo2 oneMask topMask
    jlp2 jlm2 jhp2 jhm2 lo half jslp jslm jshp jshm clp clm chp chm : ℕ) :
    cdq dmax bu divMask loDiv mask4 lo2 oneMask topMask jlp2 jlm2 jhp2 jhm2
        0 lo half jslp jslm jshp jshm clp clm chp chm =
      match Nat.ble lo dmax with
      | false => (true, 0, 0, 0, 0)
      | true =>
        match Nat.beq lo 0 with
        | true => (true, 0, 0, 0, 0)
        | false =>
          swarLeaf lo divMask loDiv mask4 lo2 oneMask topMask
            (lowBits jslp bu) (lowBits jslm bu) (lowBits jshp bu) (lowBits jshm bu)
            (lowBits clp bu) (lowBits clm bu) (lowBits chp bu) (lowBits chm bu) := rfl

private lemma cdq_succ (dmax bu divMask loDiv mask4 lo2 oneMask topMask
    jlp2 jlm2 jhp2 jhm2 lvl lo half jslp jslm jshp jshm clp clm chp chm : ℕ) :
    cdq dmax bu divMask loDiv mask4 lo2 oneMask topMask jlp2 jlm2 jhp2 jhm2
        (lvl + 1) lo half jslp jslm jshp jshm clp clm chp chm =
      match Nat.ble lo dmax with
      | false => (true, 0, 0, 0, 0)
      | true =>
        let shHalf := half * bu
        let qtr := Nat.shiftRight half 1
        match cdq dmax bu divMask loDiv mask4 lo2 oneMask topMask jlp2 jlm2 jhp2 jhm2
                lvl lo qtr (lowBits jslp shHalf) (lowBits jslm shHalf)
                (lowBits jshp shHalf) (lowBits jshm shHalf)
                (lowBits clp shHalf) (lowBits clm shHalf)
                (lowBits chp shHalf) (lowBits chm shHalf) with
        | (false, _, _, _, _) => (false, 0, 0, 0, 0)
        | (true, aL_lp, aL_hp, aL_ln1, aL_hn1) =>
          let mid := lo + half
          match Nat.ble mid dmax with
          | false => (true, aL_lp, aL_hp, aL_ln1, aL_hn1)
          | true =>
            let shFull := Nat.shiftLeft shHalf 1
            let g_lp := lowBits jlp2 shFull
            let g_lm := lowBits jlm2 shFull
            let g_hp := lowBits jhp2 shFull
            let g_hm := lowBits jhm2 shFull
            let clpR := Nat.shiftRight clp shHalf + (mulSlice g_lp aL_lp shHalf + mulSliceSh g_hm aL_ln1 shHalf)
            let clmR := Nat.shiftRight clm shHalf + (mulSlice g_lm aL_hp shHalf + mulSliceSh g_hp aL_hn1 shHalf)
            let chpR := Nat.shiftRight chp shHalf + (mulSlice g_hp aL_hp shHalf + mulSliceSh g_lm aL_hn1 shHalf)
            let chmR := Nat.shiftRight chm shHalf + (mulSlice g_hm aL_lp shHalf + mulSliceSh g_lp aL_ln1 shHalf)
            match cdq dmax bu divMask loDiv mask4 lo2 oneMask topMask jlp2 jlm2 jhp2 jhm2
                    lvl mid qtr (Nat.shiftRight jslp shHalf) (Nat.shiftRight jslm shHalf)
                    (Nat.shiftRight jshp shHalf) (Nat.shiftRight jshm shHalf)
                    clpR clmR chpR chmR with
            | (false, _, _, _, _) => (false, 0, 0, 0, 0)
            | (true, aR_lp, aR_hp, aR_ln1, aR_hn1) =>
              (true, aL_lp + Nat.shiftLeft aR_lp shHalf, aL_hp + Nat.shiftLeft aR_hp shHalf,
                     aL_ln1 + Nat.shiftLeft aR_ln1 shHalf, aL_hn1 + Nat.shiftLeft aR_hn1 shHalf) := rfl

private lemma poly_aneg_mul_coeff (P : Polynomial ℚ) (s j : ℕ) :
    (P * Aneg s).coeff j = if 1 ≤ j then P.coeff (j - 1) * Aneg1 s else 0 := by
  unfold Aneg
  rw [show P * (C (Aneg1 s) * X) = C (Aneg1 s) * (X * P) by ring, coeff_C_mul]
  rcases j with _ | j'
  · rw [coeff_X_mul_zero, mul_zero]; simp
  · rw [coeff_X_mul, mul_comm]; simp

private lemma encl_conv_poly_lo {d lo half bu gx ax j : ℕ} {J : ℕ → Polynomial ℚ}
    (hJ : ∀ s ∈ Ico (max 1 lo) (lo + half),
      (∀ t, 0 ≤ (J (d - s)).coeff t) ∧ (∀ t ≥ d - s, (J (d - s)).coeff t = 0) ∧
      slot bu gx (d - s) < 2 ^ ((d - s) * BT) ∧
      ∀ t < d - s, (slot BT (slot bu gx (d - s)) t : ℚ) ≤ (J (d - s)).coeff t * (2 : ℚ) ^ SHBITS)
    (hA : ∀ s ∈ Ico (max 1 lo) (lo + half),
      (∀ t ≥ s, (Apos s).coeff t = 0) ∧ slot bu ax (s - lo) < 2 ^ (s * BT) ∧
      ∀ t < s, (slot BT (slot bu ax (s - lo)) t : ℚ) ≤ (Apos s).coeff t * (2 : ℚ) ^ SHBITS) :
    ((∑ s ∈ Ico (max 1 lo) (lo + half),
        ∑ t ∈ range (j + 1), slot BT (slot bu gx (d - s)) t * slot BT (slot bu ax (s - lo)) (j - t) : ℕ) : ℚ) ≤
    ∑ s ∈ Ico (max 1 lo) (lo + half), (J (d - s) * Apos s).coeff j * (2 : ℚ) ^ (2 * SHBITS) := by
  have h2sh : (2 : ℚ) ^ (2 * SHBITS) = (2 : ℚ) ^ SHBITS * (2 : ℚ) ^ SHBITS := by
    rw [show 2 * SHBITS = SHBITS + SHBITS by ring, pow_add]
  rw [Nat.cast_sum]; refine sum_le_sum fun s hs => ?_
  have ⟨hJn, hJd, hJl, hJe⟩ := hJ s hs; have ⟨hAd, hAl, hAe⟩ := hA s hs
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (J (d - s)).coeff a * (Apos s).coeff b),
      sum_mul, Nat.cast_sum]
  refine sum_le_sum fun t _ => ?_
  rw [Nat.cast_mul, h2sh,
      show (J (d - s)).coeff t * (Apos s).coeff (j - t) * ((2 : ℚ) ^ SHBITS * (2 : ℚ) ^ SHBITS) =
           ((J (d - s)).coeff t * (2 : ℚ) ^ SHBITS) * ((Apos s).coeff (j - t) * (2 : ℚ) ^ SHBITS) by ring]
  refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (mul_nonneg (hJn t) (by positivity))
  · by_cases h : t < d - s; exact hJe t h; rw [slot_eq_zero_of_lt hJl (by omega), hJd t (by omega)]; simp
  · by_cases h : j - t < s; exact hAe (j - t) h; rw [slot_eq_zero_of_lt hAl (by omega), hAd (j - t) (by omega)]; simp

private lemma encl_conv_poly_hi {d lo half bu gx ax j : ℕ} {J : ℕ → Polynomial ℚ}
    (hJ : ∀ s ∈ Ico (max 1 lo) (lo + half),
      (∀ t ≥ d - s, (J (d - s)).coeff t = 0) ∧ slot bu gx (d - s) < 2 ^ ((d - s) * BT) ∧
      ∀ t < d - s, (J (d - s)).coeff t * (2 : ℚ) ^ SHBITS ≤ (slot BT (slot bu gx (d - s)) t : ℚ))
    (hA : ∀ s ∈ Ico (max 1 lo) (lo + half),
      (∀ t, 0 ≤ (Apos s).coeff t) ∧ (∀ t ≥ s, (Apos s).coeff t = 0) ∧
      slot bu ax (s - lo) < 2 ^ (s * BT) ∧
      ∀ t < s, (Apos s).coeff t * (2 : ℚ) ^ SHBITS ≤ (slot BT (slot bu ax (s - lo)) t : ℚ)) :
    ∑ s ∈ Ico (max 1 lo) (lo + half), (J (d - s) * Apos s).coeff j * (2 : ℚ) ^ (2 * SHBITS) ≤
    ((∑ s ∈ Ico (max 1 lo) (lo + half),
        ∑ t ∈ range (j + 1), slot BT (slot bu gx (d - s)) t * slot BT (slot bu ax (s - lo)) (j - t) : ℕ) : ℚ) := by
  have h2sh : (2 : ℚ) ^ (2 * SHBITS) = (2 : ℚ) ^ SHBITS * (2 : ℚ) ^ SHBITS := by
    rw [show 2 * SHBITS = SHBITS + SHBITS by ring, pow_add]
  rw [Nat.cast_sum]; refine sum_le_sum fun s hs => ?_
  have ⟨hJd, hJl, hJe⟩ := hJ s hs; have ⟨hAn, hAd, hAl, hAe⟩ := hA s hs
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (J (d - s)).coeff a * (Apos s).coeff b),
      sum_mul, Nat.cast_sum]
  refine sum_le_sum fun t _ => ?_
  rw [Nat.cast_mul, h2sh,
      show (J (d - s)).coeff t * (Apos s).coeff (j - t) * ((2 : ℚ) ^ SHBITS * (2 : ℚ) ^ SHBITS) =
           ((J (d - s)).coeff t * (2 : ℚ) ^ SHBITS) * ((Apos s).coeff (j - t) * (2 : ℚ) ^ SHBITS) by ring]
  refine mul_le_mul ?_ ?_ (mul_nonneg (hAn _) (by positivity)) (Nat.cast_nonneg _)
  · by_cases h : t < d - s; exact hJe t h; rw [slot_eq_zero_of_lt hJl (by omega), hJd t (by omega)]; simp
  · by_cases h : j - t < s; exact hAe (j - t) h; rw [slot_eq_zero_of_lt hAl (by omega), hAd (j - t) (by omega)]; simp

private lemma encl_conv_aneg_lo {d lo half bu gx ax j : ℕ} {J : ℕ → Polynomial ℚ}
    (hJ : ∀ s ∈ Ico (max 1 lo) (lo + half),
      (∀ t, 0 ≤ (J (d - s)).coeff t) ∧ (∀ t ≥ d - s, (J (d - s)).coeff t = 0) ∧
      slot bu gx (d - s) < 2 ^ ((d - s) * BT) ∧
      ∀ t < d - s, (slot BT (slot bu gx (d - s)) t : ℚ) ≤ (J (d - s)).coeff t * (2 : ℚ) ^ SHBITS)
    (hA : ∀ s ∈ Ico (max 1 lo) (lo + half), (slot bu ax (s - lo) : ℚ) ≤ Aneg1 s * (2 : ℚ) ^ SHBITS) :
    ((if 1 ≤ j then ∑ s ∈ Ico (max 1 lo) (lo + half),
        slot BT (slot bu gx (d - s)) (j - 1) * slot bu ax (s - lo) else 0 : ℕ) : ℚ) ≤
    ∑ s ∈ Ico (max 1 lo) (lo + half), (J (d - s) * Aneg s).coeff j * (2 : ℚ) ^ (2 * SHBITS) := by
  have h2sh : (2 : ℚ) ^ (2 * SHBITS) = (2 : ℚ) ^ SHBITS * (2 : ℚ) ^ SHBITS := by
    rw [show 2 * SHBITS = SHBITS + SHBITS by ring, pow_add]
  split_ifs with hj1
  · rw [Nat.cast_sum]; refine sum_le_sum fun s hs => ?_
    have ⟨hJn, hJd, hJl, hJe⟩ := hJ s hs
    rw [poly_aneg_mul_coeff]; simp only [hj1, ↓reduceIte]
    rw [Nat.cast_mul, h2sh,
        show (J (d - s)).coeff (j - 1) * Aneg1 s * ((2 : ℚ) ^ SHBITS * (2 : ℚ) ^ SHBITS) =
             ((J (d - s)).coeff (j - 1) * (2 : ℚ) ^ SHBITS) * (Aneg1 s * (2 : ℚ) ^ SHBITS) by ring]
    refine mul_le_mul ?_ (hA s hs) (Nat.cast_nonneg _) (mul_nonneg (hJn _) (by positivity))
    by_cases h : j - 1 < d - s; exact hJe (j - 1) h; rw [slot_eq_zero_of_lt hJl (by omega), hJd (j - 1) (by omega)]; simp
  · rw [Nat.cast_zero]; exact sum_nonneg fun s _ => by rw [poly_aneg_mul_coeff]; simp [hj1]

private lemma encl_conv_aneg_hi {d lo half bu gx ax j : ℕ} {J : ℕ → Polynomial ℚ}
    (hJ : ∀ s ∈ Ico (max 1 lo) (lo + half),
      (∀ t ≥ d - s, (J (d - s)).coeff t = 0) ∧ slot bu gx (d - s) < 2 ^ ((d - s) * BT) ∧
      ∀ t < d - s, (J (d - s)).coeff t * (2 : ℚ) ^ SHBITS ≤ (slot BT (slot bu gx (d - s)) t : ℚ))
    (hA : ∀ s ∈ Ico (max 1 lo) (lo + half), Aneg1 s * (2 : ℚ) ^ SHBITS ≤ (slot bu ax (s - lo) : ℚ)) :
    ∑ s ∈ Ico (max 1 lo) (lo + half), (J (d - s) * Aneg s).coeff j * (2 : ℚ) ^ (2 * SHBITS) ≤
    ((if 1 ≤ j then ∑ s ∈ Ico (max 1 lo) (lo + half),
        slot BT (slot bu gx (d - s)) (j - 1) * slot bu ax (s - lo) else 0 : ℕ) : ℚ) := by
  have h2sh : (2 : ℚ) ^ (2 * SHBITS) = (2 : ℚ) ^ SHBITS * (2 : ℚ) ^ SHBITS := by
    rw [show 2 * SHBITS = SHBITS + SHBITS by ring, pow_add]
  split_ifs with hj1
  · rw [Nat.cast_sum]; refine sum_le_sum fun s hs => ?_
    have ⟨hJd, hJl, hJe⟩ := hJ s hs
    rw [poly_aneg_mul_coeff]; simp only [hj1, ↓reduceIte]
    rw [Nat.cast_mul, h2sh,
        show (J (d - s)).coeff (j - 1) * Aneg1 s * ((2 : ℚ) ^ SHBITS * (2 : ℚ) ^ SHBITS) =
             ((J (d - s)).coeff (j - 1) * (2 : ℚ) ^ SHBITS) * (Aneg1 s * (2 : ℚ) ^ SHBITS) by ring]
    refine mul_le_mul ?_ (hA s hs) (mul_nonneg (le_max_right _ _) (by positivity)) (Nat.cast_nonneg _)
    by_cases h : j - 1 < d - s; exact hJe (j - 1) h; rw [slot_eq_zero_of_lt hJl (by omega), hJd (j - 1) (by omega)]; simp
  · rw [Nat.cast_zero]; exact le_of_eq (sum_eq_zero fun s _ => by rw [poly_aneg_mul_coeff]; simp [hj1])

private lemma cdq_update_encl {d lo half c_old sl1 sl2 : ℕ}
    (hc_lt : c_old < 2 ^ (d * BT)) (hs1_lt : sl1 < 2 ^ (d * BT)) (hs2_lt : sl2 < 2 ^ (d * BT))
    (hc_bd : ∀ j < d, slot BT c_old j ≤ convBound lo d)
    (hs1_bd : ∀ j < d, slot BT sl1 j ≤ (min (lo + half) d - 1 - (min lo d - 1)) * d * 2 ^ 359)
    (hs2_bd : ∀ j < d, slot BT sl2 j ≤ (min (lo + half) d - 1 - (min lo d - 1)) * 2 ^ 359)
    (hd229 : d ≤ 229) :
    let sum3 := c_old + (sl1 + sl2)
    sum3 < 2 ^ (d * BT) ∧
    ∀ j < d,
      slot BT sum3 j = slot BT c_old j + (slot BT sl1 j + slot BT sl2 j) ∧
      slot BT sum3 j ≤ convBound (lo + half) d := by
  have htot_le : ∀ j < d, slot BT c_old j + (slot BT sl1 j + slot BT sl2 j) ≤
      convBound (lo + half) d := fun j hj => by
    have h0 := hc_bd j hj; have h1 := hs1_bd j hj; have h2 := hs2_bd j hj
    have hsub : min lo d - 1 + (min (lo + half) d - 1 - (min lo d - 1)) = min (lo + half) d - 1 := by omega
    unfold convBound at h0 ⊢
    calc slot BT c_old j + (slot BT sl1 j + slot BT sl2 j)
        ≤ (min lo d - 1) * (d + 1) * 2 ^ 359 +
          ((min (lo + half) d - 1 - (min lo d - 1)) * d * 2 ^ 359 +
           (min (lo + half) d - 1 - (min lo d - 1)) * 2 ^ 359) := Nat.add_le_add h0 (Nat.add_le_add h1 h2)
      _ = (min lo d - 1 + (min (lo + half) d - 1 - (min lo d - 1))) * (d + 1) * 2 ^ 359 := by ring
      _ = (min (lo + half) d - 1) * (d + 1) * 2 ^ 359 := by rw [hsub]
  have h12_nc : ∀ j < d, slot BT sl1 j + slot BT sl2 j < 2 ^ BT := fun j hj =>
    lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (htot_le j hj)) (convBound_lt_bt hd229)
  have h12_lt : sl1 + sl2 < 2 ^ (d * BT) := add_lt_no_carry bt_pos hs1_lt hs2_lt h12_nc
  have h3_nc : ∀ j < d, slot BT c_old j + slot BT (sl1 + sl2) j < 2 ^ BT := fun j hj => by
    rw [slot_add_no_carry bt_pos hs1_lt hs2_lt h12_nc j]; simp only [hj, ↓reduceIte]
    exact lt_of_le_of_lt (htot_le j hj) (convBound_lt_bt hd229)
  refine ⟨add_lt_no_carry bt_pos hc_lt h12_lt h3_nc, fun j hj => ?_⟩
  rw [slot_add_no_carry bt_pos hc_lt h12_lt h3_nc j,
      slot_add_no_carry bt_pos hs1_lt hs2_lt h12_nc j]
  simp only [hj, ↓reduceIte]
  exact ⟨trivial, htot_le j hj⟩

lemma cdq_spec {dmax stride bu nFull divMask loDiv mask4 lo2 oneMask topMask
    jlp2 jlm2 jhp2 jhm2 : ℕ}
    (hd1 : 1 ≤ dmax) (hdmax : dmax ≤ 229) (hst : dmax < stride) (hbu : bu = BT * stride)
    (hdivM : IsConstMask (2 ^ (BT - (SHBITS + RBITS)) - 1) stride divMask)
    (hloDiv : IsConstMask (2 ^ (SHBITS + RBITS) - 1) stride loDiv)
    (hm4 : IsConstMask (2 ^ (BT - 2) - 1) stride mask4)
    (hlo2 : IsConstMask 3 stride lo2)
    (hone : IsConstMask 1 stride oneMask)
    (htop : IsConstMask (2 ^ (BT - 1)) stride topMask)
    (hJfull : JPacked dmax bu 0 nFull jlp2 jlm2 jhp2 jhm2) :
    ∀ (lvl lo half jslp jslm jshp jshm clp clm chp chm alp ahp aln1 ahn1 : ℕ),
      2 ^ lvl ≤ nFull →
      (∀ l', lvl = l' + 1 → half = 2 ^ l') →
      JPacked dmax bu lo (2 ^ lvl) jslp jslm jshp jshm →
      CPacked dmax bu lo (2 ^ lvl) clp clm chp chm →
      (∀ s, 1 ≤ s → s < lo → s ≤ dmax → ∀ j < s, j ≠ 1 → 0 ≤ (Atilde s).coeff j) →
      cdq dmax bu divMask loDiv mask4 lo2 oneMask topMask jlp2 jlm2 jhp2 jhm2
          lvl lo half jslp jslm jshp jshm clp clm chp chm =
        (true, alp, ahp, aln1, ahn1) →
      APacked dmax bu lo (2 ^ lvl) alp ahp aln1 ahn1 := by
  have hbu_pos : 0 < bu := by rw [hbu]; nlinarith [bt_pos]
  have hzeroA : ∀ lo' len', (∀ i < len', ¬ (1 ≤ lo' + i ∧ lo' + i ≤ dmax)) →
      APacked dmax bu lo' len' 0 0 0 0 := fun lo' len' h =>
    ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _,
     fun i hi => by simp [h i hi, slot]⟩
  intro lvl
  induction lvl with
  | zero =>
    intro lo half jslp jslm jshp jshm clp clm chp chm alp ahp aln1 ahn1
      _ _ hJ hC hprev hok
    rw [cdq_zero] at hok
    cases hle : Nat.ble lo dmax with
    | false =>
      rw [hle] at hok; simp only [Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
      have := nat_lt_of_ble_false hle
      exact hzeroA lo 1 (fun i _ => by omega)
    | true =>
      rw [hle] at hok
      have hlo_d : lo ≤ dmax := Nat.le_of_ble_eq_true hle
      cases hlo0 : Nat.beq lo 0 with
      | true =>
        rw [hlo0] at hok; simp only [Prod.mk.injEq] at hok
        rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
        have := Nat.eq_of_beq_eq_true hlo0
        exact hzeroA lo 1 (fun i hi => by omega)
      | false =>
        rw [hlo0] at hok
        have hlo1 : 1 ≤ lo := by cases lo with | zero => simp at hlo0 | succ _ => omega
        have hlb0 : ∀ x, lowBits x bu = slot bu x 0 := fun x => by rw [lowBits_eq]; simp [slot]
        rw [hlb0, hlb0, hlb0, hlb0, hlb0, hlb0, hlb0, hlb0] at hok
        have hJ0 := hJ.2.2.2.2 0 (by decide)
        simp only [add_zero, hlo1, hlo_d, and_self, ↓reduceIte] at hJ0
        have hC0 := hC 0 (by decide) (by omega) (by omega)
        simp only [add_zero] at hC0
        have hScap : ∀ j < lo,
            slot BT (slot bu clp 0) j < 2 ^ 375 ∧ slot BT (slot bu clm 0) j < 2 ^ 375 ∧
            slot BT (slot bu chp 0) j < 2 ^ 375 ∧ slot BT (slot bu chm 0) j < 2 ^ 375 := fun j hj => by
          have hb := hC0.2 j hj; have hlt := convBound_lt_375 (by omega : lo ≤ 229)
          exact ⟨lt_of_le_of_lt hb.1 hlt, lt_of_le_of_lt hb.2.1 hlt,
                 lt_of_le_of_lt hb.2.2.1 hlt, lt_of_le_of_lt hb.2.2.2 hlt⟩
        have hdiff := convPos_sub_convNeg (d := lo) fun s hs => by
          have hs' := mem_Ico.1 hs
          exact hprev s hs'.1 hs'.2 (by omega)
        have hgood := swarLeaf_spec hlo1 (by omega) (by omega)
          hdivM hloDiv hm4 hlo2 hone htop hJ0.1 hJ0.2 hC0.1 hScap hdiff hok
        have hlt_bu : ∀ x, x < 2 ^ (lo * BT) → x < 2 ^ bu := fun x hx =>
          lt_of_lt_of_le hx (two_pow_mono (by rw [hbu, mul_comm lo BT]; exact Nat.mul_le_mul_left BT (by omega)))
        have hlt_rc : ∀ x, x < 2 ^ rowBitCap lo → x < 2 ^ bu := fun x hx =>
          lt_of_lt_of_le hx (two_pow_mono (le_trans (rowBitCap_le_bt (by omega))
            (by rw [hbu]; exact Nat.le_mul_of_pos_right BT (by omega))))
        have h1 := hlt_bu alp hgood.1.1; have h2 := hlt_bu ahp hgood.1.2.1
        have h3 := hlt_rc aln1 hgood.2.2.2.1; have h4 := hlt_rc ahn1 hgood.2.2.2.2.1
        refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
          fun i hi => ?_⟩
        have : i = 0 := by simp at hi; omega
        subst this
        simp only [add_zero, hlo1, hlo_d, and_self, ↓reduceIte, slot, zero_mul, pow_zero,
          Nat.div_one, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
          Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]
        exact hgood
  | succ l ih =>
    intro lo half jslp jslm jshp jshm clp clm chp chm alp ahp aln1 ahn1
      hnFull hhalf hJ hC hprev hok
    have hh_eq : half = 2 ^ l := hhalf l rfl
    have h2h : 2 ^ (l + 1) = 2 * half := by rw [pow_succ', hh_eq]
    have hqtr : ∀ l', l = l' + 1 → Nat.shiftRight half 1 = 2 ^ l' := fun l' hl' => by
      rw [nat_shr, pow_one, hh_eq, hl', pow_succ']; omega
    rw [cdq_succ] at hok
    cases hle : Nat.ble lo dmax with
    | false =>
      rw [hle] at hok; simp only [Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
      have := nat_lt_of_ble_false hle
      exact hzeroA lo (2 ^ (l + 1)) (fun i _ => by omega)
    | true =>
      rw [hle] at hok; dsimp only at hok
      set shHalf := half * bu
      have hlb_lt : ∀ x, lowBits x shHalf < 2 ^ (2 ^ l * bu) := fun x => by
        rw [lowBits_eq, show shHalf = half * bu from rfl, hh_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hlb_sl : ∀ x i, i < half → slot bu (lowBits x shHalf) i = slot bu x i := fun x i hi => by
        rw [show shHalf = half * bu from rfl, slot_lowBits_mul]; simp [hi]
      have hJL : JPacked dmax bu lo (2 ^ l) (lowBits jslp shHalf) (lowBits jslm shHalf)
          (lowBits jshp shHalf) (lowBits jshm shHalf) := by
        refine ⟨hlb_lt _, hlb_lt _, hlb_lt _, hlb_lt _, fun i hi => ?_⟩
        have hih : i < half := by omega
        rw [hlb_sl _ i hih, hlb_sl _ i hih, hlb_sl _ i hih, hlb_sl _ i hih]
        exact hJ.2.2.2.2 i (by rw [h2h]; omega)
      have hCL : CPacked dmax bu lo (2 ^ l) (lowBits clp shHalf) (lowBits clm shHalf)
          (lowBits chp shHalf) (lowBits chm shHalf) := fun i hi h1 h2 => by
        have hih : i < half := by omega
        rw [hlb_sl _ i hih, hlb_sl _ i hih, hlb_sl _ i hih, hlb_sl _ i hih]
        exact hC i (by rw [h2h]; omega) h1 h2
      rcases hL : cdq dmax bu divMask loDiv mask4 lo2 oneMask topMask jlp2 jlm2 jhp2 jhm2
          l lo (Nat.shiftRight half 1) (lowBits jslp shHalf) (lowBits jslm shHalf)
          (lowBits jshp shHalf) (lowBits jshm shHalf) (lowBits clp shHalf) (lowBits clm shHalf)
          (lowBits chp shHalf) (lowBits chm shHalf) with ⟨okL, aL_lp, aL_hp, aL_ln1, aL_hn1⟩
      rw [hL] at hok; cases okL; · cases hok
      dsimp only at hok
      have hAL := ih lo (Nat.shiftRight half 1) _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [pow_succ'] at hnFull; omega) hqtr hJL hCL hprev hL
      have hAL_lt : aL_lp < 2 ^ (half * bu) ∧ aL_hp < 2 ^ (half * bu) ∧
          aL_ln1 < 2 ^ (half * bu) ∧ aL_hn1 < 2 ^ (half * bu) := by
        rw [hh_eq]; exact ⟨hAL.1, hAL.2.1, hAL.2.2.1, hAL.2.2.2.1⟩
      cases hmid : Nat.ble (lo + half) dmax with
      | false =>
        rw [hmid] at hok; simp only [Prod.mk.injEq] at hok
        rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
        have hdm : dmax < lo + half := nat_lt_of_ble_false hmid
        have hw : ∀ x, x < 2 ^ (half * bu) → x < 2 ^ (2 ^ (l + 1) * bu) := fun x hx =>
          lt_of_lt_of_le hx (two_pow_mono (Nat.mul_le_mul_right bu (by rw [h2h]; omega)))
        refine ⟨hw _ hAL_lt.1, hw _ hAL_lt.2.1, hw _ hAL_lt.2.2.1, hw _ hAL_lt.2.2.2, fun i hi => ?_⟩
        by_cases hih : i < half
        · exact hAL.2.2.2.2 i (by omega)
        · have hnot : ¬ (1 ≤ lo + i ∧ lo + i ≤ dmax) := by omega
          simp only [hnot, ↓reduceIte]
          exact ⟨slot_eq_zero_of_lt hAL_lt.1 (by omega), slot_eq_zero_of_lt hAL_lt.2.1 (by omega),
                 slot_eq_zero_of_lt hAL_lt.2.2.1 (by omega), slot_eq_zero_of_lt hAL_lt.2.2.2 (by omega)⟩
      | true =>
        rw [hmid] at hok; dsimp only at hok
        have hmid_d : lo + half ≤ dmax := Nat.le_of_ble_eq_true hmid
        have hshF : Nat.shiftLeft shHalf 1 = (2 * half) * bu := by
          rw [nat_shl, pow_one]; dsimp only [shHalf]; ring
        set g_lp := lowBits jlp2 (Nat.shiftLeft shHalf 1)
        set g_lm := lowBits jlm2 (Nat.shiftLeft shHalf 1)
        set g_hp := lowBits jhp2 (Nat.shiftLeft shHalf 1)
        set g_hm := lowBits jhm2 (Nat.shiftLeft shHalf 1)
        have hg_lt : ∀ x, lowBits x (Nat.shiftLeft shHalf 1) < 2 ^ ((2 * half) * bu) := fun x => by
          rw [hshF, lowBits_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have hg_sl : ∀ x k, k < 2 * half →
            slot bu (lowBits x (Nat.shiftLeft shHalf 1)) k = slot bu x k := fun x k hk => by
          rw [hshF, slot_lowBits_mul]; simp [hk]
        have hg_info : ∀ k < 2 * half,
            if 1 ≤ k ∧ k ≤ dmax then
              EnclPair SHBITS k (slot bu g_lp k) (slot bu g_lm k) (slot bu g_hp k) (slot bu g_hm k)
                (kJpos k) (kJneg k) ∧
              RowCap k (rowBitCap k) (slot bu g_lp k) ∧ RowCap k (rowBitCap k) (slot bu g_lm k) ∧
              RowCap k (rowBitCap k) (slot bu g_hp k) ∧ RowCap k (rowBitCap k) (slot bu g_hm k)
            else
              slot bu g_lp k = 0 ∧ slot bu g_lm k = 0 ∧ slot bu g_hp k = 0 ∧ slot bu g_hm k = 0 := fun k hk => by
          rw [hg_sl _ k hk, hg_sl _ k hk, hg_sl _ k hk, hg_sl _ k hk]
          have := hJfull.2.2.2.2 k (by rw [← h2h] at hk; omega); dsimp only at this; simpa only [zero_add] using this
        have ha_p_cap : ∀ (isHi : Bool) s', s' < half →
            if 1 ≤ lo + s' ∧ lo + s' ≤ dmax
            then RowCap (lo + s') (rowBitCap (lo + s')) (slot bu (if isHi then aL_hp else aL_lp) s')
            else slot bu (if isHi then aL_hp else aL_lp) s' = 0 := fun isHi s' hs' => by
          have h := hAL.2.2.2.2 s' (by omega)
          dsimp only at h
          by_cases hact : 1 ≤ lo + s' ∧ lo + s' ≤ dmax
          · simp only [hact] at h ⊢
            cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact h.2.1
            · exact h.2.2.1
          · simp only [hact] at h ⊢
            cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact h.1
            · exact h.2.1
        have ha_n_cap : ∀ (isHi : Bool) s', s' < half →
            if 2 ≤ lo + s' ∧ lo + s' ≤ dmax
            then slot bu (if isHi then aL_hn1 else aL_ln1) s' < 2 ^ rowBitCap (lo + s')
            else slot bu (if isHi then aL_hn1 else aL_ln1) s' = 0 := fun isHi s' hs' => by
          have h := hAL.2.2.2.2 s' (by omega)
          dsimp only at h
          by_cases hact : 1 ≤ lo + s' ∧ lo + s' ≤ dmax
          · simp only [hact] at h
            by_cases h2 : 2 ≤ lo + s'
            · simp only [h2, hact.2, and_self, ↓reduceIte]
              cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · exact h.2.2.2.1
              · exact h.2.2.2.2.1
            · have h1 : lo + s' = 1 := by omega
              simp only [h2, false_and, ↓reduceIte]
              cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · exact (h.2.2.2.2.2.2.2.1 h1).1
              · exact (h.2.2.2.2.2.2.2.1 h1).2
          · simp only [hact, ↓reduceIte] at h
            simp only [show ¬ (2 ≤ lo + s' ∧ lo + s' ≤ dmax) by omega, ↓reduceIte]
            cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact h.2.2.1
            · exact h.2.2.2
        have hJR : JPacked dmax bu (lo + half) (2 ^ l)
            (Nat.shiftRight jslp shHalf) (Nat.shiftRight jslm shHalf)
            (Nat.shiftRight jshp shHalf) (Nat.shiftRight jshm shHalf) := by
          have hshr_lt : ∀ x, x < 2 ^ (2 ^ (l + 1) * bu) → Nat.shiftRight x shHalf < 2 ^ (2 ^ l * bu) := by
            intro x hx; rw [nat_shr]; apply Nat.div_lt_of_lt_mul
            rw [← pow_add, show shHalf + 2 ^ l * bu = 2 ^ (l + 1) * bu by
              dsimp only [shHalf]; rw [h2h, hh_eq]; ring]
            exact hx
          refine ⟨hshr_lt _ hJ.1, hshr_lt _ hJ.2.1, hshr_lt _ hJ.2.2.1, hshr_lt _ hJ.2.2.2.1, fun i hi => ?_⟩
          simp only [nat_shr, show shHalf = half * bu from rfl, slot_div_pow_mul, add_comm i half]
          have := hJ.2.2.2.2 (half + i) (by rw [h2h]; omega)
          rwa [show lo + (half + i) = lo + half + i by omega] at this
        have hprevR : ∀ s, 1 ≤ s → s < lo + half → s ≤ dmax → ∀ j < s, j ≠ 1 → 0 ≤ (Atilde s).coeff j := by
          intro s hs1 hslt hsd
          by_cases hsl : s < lo
          · exact hprev s hs1 hsl hsd
          · have h := hAL.2.2.2.2 (s - lo) (by omega)
            dsimp only at h
            rw [show lo + (s - lo) = s by omega] at h
            simp only [hs1, hsd, and_self, ↓reduceIte] at h; exact h.2.2.2.2.2.2.2.2.1
        set clpR := Nat.shiftRight clp shHalf + (mulSlice g_lp aL_lp shHalf + mulSliceSh g_hm aL_ln1 shHalf)
        set clmR := Nat.shiftRight clm shHalf + (mulSlice g_lm aL_hp shHalf + mulSliceSh g_hp aL_hn1 shHalf)
        set chpR := Nat.shiftRight chp shHalf + (mulSlice g_hp aL_hp shHalf + mulSliceSh g_lm aL_hn1 shHalf)
        set chmR := Nat.shiftRight chm shHalf + (mulSlice g_hm aL_lp shHalf + mulSliceSh g_lp aL_ln1 shHalf)
        have hCR : CPacked dmax bu (lo + half) (2 ^ l) clpR clmR chpR chmR := by
          have hg_c1 : ∀ k < 2 * half, if 1 ≤ k ∧ k ≤ dmax then RowCap k (rowBitCap k) (slot bu g_lp k) else slot bu g_lp k = 0 :=
            fun k hk => by have := hg_info k hk; split_ifs at this ⊢; exact this.2.1; exact this.1
          have hg_c2 : ∀ k < 2 * half, if 1 ≤ k ∧ k ≤ dmax then RowCap k (rowBitCap k) (slot bu g_lm k) else slot bu g_lm k = 0 :=
            fun k hk => by have := hg_info k hk; split_ifs at this ⊢; exact this.2.2.1; exact this.2.1
          have hg_c3 : ∀ k < 2 * half, if 1 ≤ k ∧ k ≤ dmax then RowCap k (rowBitCap k) (slot bu g_hp k) else slot bu g_hp k = 0 :=
            fun k hk => by have := hg_info k hk; split_ifs at this ⊢; exact this.2.2.2.1; exact this.2.2.1
          have hg_c4 : ∀ k < 2 * half, if 1 ≤ k ∧ k ≤ dmax then RowCap k (rowBitCap k) (slot bu g_hm k) else slot bu g_hm k = 0 :=
            fun k hk => by have := hg_info k hk; split_ifs at this ⊢; exact this.2.2.2.2; exact this.2.2.2
          set mR := min half (dmax + 1 - (lo + half))
          have hm := fun {i'} (hi' : i' < mR) =>
            let hih : i' < half := by omega
            let hd' : lo + (half + i') ≤ dmax := by omega
            And.intro (mulSlice_slot_spec hdmax hst hbu (hg_lt jlp2) hg_c1 hAL_lt.1 (by simpa using ha_p_cap false) hih hd') <|
            And.intro (mulSliceSh_slot_spec hdmax hd1 hst hbu (hg_lt jhm2) hg_c4 hAL_lt.2.2.1 (by simpa using ha_n_cap false) hih hd') <|
            And.intro (mulSlice_slot_spec hdmax hst hbu (hg_lt jlm2) hg_c2 hAL_lt.2.1 (by simpa using ha_p_cap true) hih hd') <|
            And.intro (mulSliceSh_slot_spec hdmax hd1 hst hbu (hg_lt jhp2) hg_c3 hAL_lt.2.2.2 (by simpa using ha_n_cap true) hih hd') <|
            And.intro (mulSlice_slot_spec hdmax hst hbu (hg_lt jhp2) hg_c3 hAL_lt.2.1 (by simpa using ha_p_cap true) hih hd') <|
            And.intro (mulSliceSh_slot_spec hdmax hd1 hst hbu (hg_lt jlm2) hg_c2 hAL_lt.2.2.2 (by simpa using ha_n_cap true) hih hd') <|
            And.intro (mulSlice_slot_spec hdmax hst hbu (hg_lt jhm2) hg_c4 hAL_lt.1 (by simpa using ha_p_cap false) hih hd')
                      (mulSliceSh_slot_spec hdmax hd1 hst hbu (hg_lt jlp2) hg_c1 hAL_lt.2.2.1 (by simpa using ha_n_cap false) hih hd')
          have hlt_bu_d : ∀ {d x}, d ≤ dmax → x < 2 ^ (d * BT) → x < 2 ^ bu := fun {d x} hdd hx =>
            lt_of_lt_of_le hx (two_pow_mono (by rw [hbu, mul_comm d BT]; exact Nat.mul_le_mul_left BT (by omega)))
          have hadd3_bu : ∀ {c s1 s2 i'}, i' < mR →
              (∀ t < mR, let dt := lo + (half + t)
                slot bu c (half + t) < 2 ^ (dt * BT) ∧ slot bu s1 t < 2 ^ (dt * BT) ∧ slot bu s2 t < 2 ^ (dt * BT) ∧
                (∀ j < dt, slot BT (slot bu c (half + t)) j ≤ convBound lo dt) ∧
                (∀ j < dt, slot BT (slot bu s1 t) j ≤ (min (lo + half) dt - 1 - (min lo dt - 1)) * dt * 2 ^ 359) ∧
                (∀ j < dt, slot BT (slot bu s2 t) j ≤ (min (lo + half) dt - 1 - (min lo dt - 1)) * 2 ^ 359)) →
              let di := lo + (half + i')
              slot bu (Nat.shiftRight c shHalf + (s1 + s2)) i' < 2 ^ (di * BT) ∧
              ∀ j < di,
                slot BT (slot bu (Nat.shiftRight c shHalf + (s1 + s2)) i') j =
                  slot BT (slot bu c (half + i')) j + (slot BT (slot bu s1 i') j + slot BT (slot bu s2 i') j) ∧
                slot BT (slot bu (Nat.shiftRight c shHalf + (s1 + s2)) i') j ≤ convBound (lo + half) di := by
            intro c s1 s2 i' hi' hall
            have hu : ∀ t < mR, let dt := lo + (half + t)
                slot bu c (half + t) + (slot bu s1 t + slot bu s2 t) < 2 ^ (dt * BT) ∧
                ∀ j < dt,
                  slot BT (slot bu c (half + t) + (slot bu s1 t + slot bu s2 t)) j =
                    slot BT (slot bu c (half + t)) j + (slot BT (slot bu s1 t) j + slot BT (slot bu s2 t) j) ∧
                  slot BT (slot bu c (half + t) + (slot bu s1 t + slot bu s2 t)) j ≤ convBound (lo + half) dt :=
              fun t ht => let ⟨h1, h2, h3, h4, h5, h6⟩ := hall t ht; cdq_update_encl h1 h2 h3 h4 h5 h6 (by omega)
            have hnc12 : ∀ t < mR, slot bu s1 t + slot bu s2 t < 2 ^ bu := fun t ht =>
              hlt_bu_d (by omega) (lt_of_le_of_lt (Nat.le_add_left _ _) (hu t ht).1)
            have hnc3 : ∀ t < mR, slot bu (Nat.shiftRight c shHalf) t + slot bu (s1 + s2) t < 2 ^ bu := fun t ht => by
              rw [nat_shr, show shHalf = half * bu from rfl, slot_div_pow_mul, add_comm t half,
                  slot_add_no_carry_prefix hbu_pos hnc12 ht]
              exact hlt_bu_d (by omega) (hu t ht).1
            have hseq : slot bu (Nat.shiftRight c shHalf + (s1 + s2)) i' =
                slot bu c (half + i') + (slot bu s1 i' + slot bu s2 i') := by
              rw [slot_add_no_carry_prefix hbu_pos hnc3 hi',
                  slot_add_no_carry_prefix hbu_pos hnc12 hi',
                  nat_shr, show shHalf = half * bu from rfl, slot_div_pow_mul, add_comm i' half]
            exact ⟨hseq ▸ (hu i' hi').1, fun j hj => hseq ▸ (hu i' hi').2 j hj⟩
          intro i hi; dsimp only; intro hd1' hdd'
          have him : i < mR := by omega
          rw [show lo + half + i = lo + (half + i) by omega]
          set d := lo + (half + i)
          have hC_old := fun t (ht : t < mR) => hC (half + t) (by rw [h2h]; omega) (by omega) (by omega)
          have hP1 := hadd3_bu (c := clp) (s1 := mulSlice g_lp aL_lp shHalf) (s2 := mulSliceSh g_hm aL_ln1 shHalf) him fun t ht =>
            let hco := hC_old t ht; let ⟨ms, mh, _⟩ := hm ht
            ⟨hco.1.1.1, ms.1, mh.1, fun j hj => (hco.2 j hj).1, fun j hj => (ms.2 j hj).2, fun j hj => (mh.2 j hj).2⟩
          have hP2 := hadd3_bu (c := clm) (s1 := mulSlice g_lm aL_hp shHalf) (s2 := mulSliceSh g_hp aL_hn1 shHalf) him fun t ht =>
            let hco := hC_old t ht; let ⟨_, _, ms, mh, _⟩ := hm ht
            ⟨hco.1.2.2.1, ms.1, mh.1, fun j hj => (hco.2 j hj).2.1, fun j hj => (ms.2 j hj).2, fun j hj => (mh.2 j hj).2⟩
          have hP3 := hadd3_bu (c := chp) (s1 := mulSlice g_hp aL_hp shHalf) (s2 := mulSliceSh g_lm aL_hn1 shHalf) him fun t ht =>
            let hco := hC_old t ht; let ⟨_, _, _, _, ms, mh, _⟩ := hm ht
            ⟨hco.1.1.2.1, ms.1, mh.1, fun j hj => (hco.2 j hj).2.2.1, fun j hj => (ms.2 j hj).2, fun j hj => (mh.2 j hj).2⟩
          have hP4 := hadd3_bu (c := chm) (s1 := mulSlice g_hm aL_lp shHalf) (s2 := mulSliceSh g_lp aL_ln1 shHalf) him fun t ht =>
            let hco := hC_old t ht; let ⟨_, _, _, _, _, _, ms, mh⟩ := hm ht
            ⟨hco.1.2.1, ms.1, mh.1, fun j hj => (hco.2 j hj).2.2.2, fun j hj => (ms.2 j hj).2, fun j hj => (mh.2 j hj).2⟩
          have hco := hC_old i him
          have ⟨ms1, mh1, ms2, mh2, ms3, mh3, ms4, mh4⟩ := hm him
          have hspl := conv_split_ico (lo := lo) (mid := lo + half) (d := d) (by omega)
          have hmin_eq : min (lo + half) d = lo + half := by omega
          have hJA : ∀ s ∈ Ico (max 1 lo) (lo + half),
              EnclPair SHBITS (d - s) (slot bu g_lp (d - s)) (slot bu g_lm (d - s))
                (slot bu g_hp (d - s)) (slot bu g_hm (d - s)) (kJpos (d - s)) (kJneg (d - s)) ∧
              AGoodRow s (slot bu aL_lp (s - lo)) (slot bu aL_hp (s - lo))
                (slot bu aL_ln1 (s - lo)) (slot bu aL_hn1 (s - lo)) := fun s hs => by
            rw [mem_Ico] at hs
            have hjI := hg_info (d - s) (by omega)
            simp only [show 1 ≤ d - s ∧ d - s ≤ dmax by omega] at hjI
            have haI := hAL.2.2.2.2 (s - lo) (by omega)
            dsimp only at haI
            rw [show lo + (s - lo) = s by omega] at haI
            simp only [show 1 ≤ s ∧ s ≤ dmax by omega] at haI
            exact ⟨hjI.1, haI⟩
          have hnn_P : ∀ s ∈ Ico (max 1 lo) (lo + half), ∀ j,
              0 ≤ (kJpos (d - s) * Apos s + kJneg (d - s) * Aneg s).coeff j ∧
              0 ≤ (kJneg (d - s) * Apos s + kJpos (d - s) * Aneg s).coeff j := fun s hs j => by
            have ⟨hjI, haI⟩ := hJA s hs
            have han : ∀ t, 0 ≤ (Aneg s).coeff t := fun t => by
              rw [coeff_Aneg]; split_ifs; exact le_max_right _ _; exact le_refl 0
            exact ⟨by rw [coeff_add]; exact add_nonneg (poly_mul_coeff_nonneg hjI.1.2.2.1 haI.1.2.2.1 _)
                        (poly_mul_coeff_nonneg hjI.2.2.2.1 han _),
                   by rw [coeff_add]; exact add_nonneg (poly_mul_coeff_nonneg hjI.2.2.2.1 haI.1.2.2.1 _)
                        (poly_mul_coeff_nonneg hjI.1.2.2.1 han _)⟩
          have hdeg_P : ∀ s ∈ Ico (max 1 lo) (lo + half), ∀ j ≥ d,
              (kJpos (d - s) * Apos s + kJneg (d - s) * Aneg s).coeff j = 0 ∧
              (kJneg (d - s) * Apos s + kJpos (d - s) * Aneg s).coeff j = 0 := fun s hs j hj => by
            rw [mem_Ico] at hs
            have ⟨hjI, haI⟩ := hJA s (mem_Ico.2 hs)
            have han : ∀ t ≥ s, (Aneg s).coeff t = 0 := fun t ht => by
              rw [coeff_Aneg]; split_ifs with h1
              · have hs1 : s = 1 := by omega
                subst hs1; exact Aneg1_one
              · rfl
            exact ⟨by rw [coeff_add, poly_mul_coeff_eq_zero hjI.1.2.2.2.1 haI.1.2.2.2.1 (by omega),
                          poly_mul_coeff_eq_zero hjI.2.2.2.2.1 han (by omega), add_zero],
                   by rw [coeff_add, poly_mul_coeff_eq_zero hjI.2.2.2.2.1 haI.1.2.2.2.1 (by omega),
                          poly_mul_coeff_eq_zero hjI.1.2.2.2.1 han (by omega), add_zero]⟩
          have hP_spl : convPos (lo + half) d = convPos lo d +
              ∑ s ∈ Ico (max 1 lo) (lo + half), (kJpos (d - s) * Apos s + kJneg (d - s) * Aneg s) := by
            unfold convPos; rw [hspl.1, sum_union hspl.2, hmin_eq]
          have hN_spl : convNeg (lo + half) d = convNeg lo d +
              ∑ s ∈ Ico (max 1 lo) (lo + half), (kJneg (d - s) * Apos s + kJpos (d - s) * Aneg s) := by
            unfold convNeg; rw [hspl.1, sum_union hspl.2, hmin_eq]
          refine ⟨⟨⟨hP1.1, hP3.1, ?_, ?_, ?_⟩, ⟨hP4.1, hP2.1, ?_, ?_, ?_⟩⟩,
            fun j hj => ⟨(hP1.2 j hj).2, (hP2.2 j hj).2, (hP3.2 j hj).2, (hP4.2 j hj).2⟩⟩
          · intro j; rw [hP_spl, coeff_add]
            refine add_nonneg (hco.1.1.2.2.1 j) ?_
            change 0 ≤ lcoeff ℚ j _; rw [map_sum]; exact sum_nonneg fun s hs => (hnn_P s hs j).1
          · intro j hj; rw [hP_spl, coeff_add, show (convPos lo d).coeff j = 0 from hco.1.1.2.2.2.1 j hj, zero_add]
            change lcoeff ℚ j _ = 0; rw [map_sum]; exact sum_eq_zero fun s hs => (hdeg_P s hs j hj).1
          · intro j hj
            rw [(hP1.2 j hj).1, (hP3.2 j hj).1, (ms1.2 j hj).1, (mh1.2 j hj).1, (ms3.2 j hj).1, (mh3.2 j hj).1]
            have hcs : (∑ s ∈ Ico (max 1 lo) (lo + half), (kJpos (d - s) * Apos s + kJneg (d - s) * Aneg s)).coeff j =
                ∑ s ∈ Ico (max 1 lo) (lo + half), (kJpos (d - s) * Apos s + kJneg (d - s) * Aneg s).coeff j := by
              change lcoeff ℚ j _ = _; rw [map_sum]; rfl
            rw [hP_spl, coeff_add, hcs, add_mul, sum_mul]
            simp only [coeff_add, add_mul, Nat.cast_add, sum_add_distrib]
            exact ⟨add_le_add (hco.1.1.2.2.2.2 j hj).1 (add_le_add
              (encl_conv_poly_lo (fun s hs => let e := (hJA s hs).1.1; ⟨e.2.2.1, e.2.2.2.1, e.1, fun t ht => (e.2.2.2.2 t ht).1⟩)
                (fun s hs => let e := (hJA s hs).2.1; ⟨e.2.2.2.1, e.1, fun t ht => (e.2.2.2.2 t ht).1⟩))
              (encl_conv_aneg_lo (fun s hs => let e := (hJA s hs).1.2; ⟨e.2.2.1, e.2.2.2.1, e.1, fun t ht => (e.2.2.2.2 t ht).1⟩)
                (fun s hs => (hJA s hs).2.2.2.2.2.2.1))),
              add_le_add (hco.1.1.2.2.2.2 j hj).2 (add_le_add
              (encl_conv_poly_hi (fun s hs => let e := (hJA s hs).1.1; ⟨e.2.2.2.1, e.2.1, fun t ht => (e.2.2.2.2 t ht).2⟩)
                (fun s hs => let e := (hJA s hs).2.1; ⟨e.2.2.1, e.2.2.2.1, e.2.1, fun t ht => (e.2.2.2.2 t ht).2⟩))
              (encl_conv_aneg_hi (fun s hs => let e := (hJA s hs).1.2; ⟨e.2.2.2.1, e.2.1, fun t ht => (e.2.2.2.2 t ht).2⟩)
                (fun s hs => (hJA s hs).2.2.2.2.2.2.2.1)))⟩
          · intro j; rw [hN_spl, coeff_add]
            refine add_nonneg (hco.1.2.2.2.1 j) ?_
            change 0 ≤ lcoeff ℚ j _; rw [map_sum]; exact sum_nonneg fun s hs => (hnn_P s hs j).2
          · intro j hj; rw [hN_spl, coeff_add, show (convNeg lo d).coeff j = 0 from hco.1.2.2.2.2.1 j hj, zero_add]
            change lcoeff ℚ j _ = 0; rw [map_sum]; exact sum_eq_zero fun s hs => (hdeg_P s hs j hj).2
          · intro j hj
            rw [(hP4.2 j hj).1, (hP2.2 j hj).1, (ms4.2 j hj).1, (mh4.2 j hj).1, (ms2.2 j hj).1, (mh2.2 j hj).1]
            have hcs : (∑ s ∈ Ico (max 1 lo) (lo + half), (kJneg (d - s) * Apos s + kJpos (d - s) * Aneg s)).coeff j =
                ∑ s ∈ Ico (max 1 lo) (lo + half), (kJneg (d - s) * Apos s + kJpos (d - s) * Aneg s).coeff j := by
              change lcoeff ℚ j _ = _; rw [map_sum]; rfl
            rw [hN_spl, coeff_add, hcs, add_mul, sum_mul]
            simp only [coeff_add, add_mul, Nat.cast_add, sum_add_distrib]
            exact ⟨add_le_add (hco.1.2.2.2.2.2 j hj).1 (add_le_add
              (encl_conv_poly_lo (fun s hs => let e := (hJA s hs).1.2; ⟨e.2.2.1, e.2.2.2.1, e.1, fun t ht => (e.2.2.2.2 t ht).1⟩)
                (fun s hs => let e := (hJA s hs).2.1; ⟨e.2.2.2.1, e.1, fun t ht => (e.2.2.2.2 t ht).1⟩))
              (encl_conv_aneg_lo (fun s hs => let e := (hJA s hs).1.1; ⟨e.2.2.1, e.2.2.2.1, e.1, fun t ht => (e.2.2.2.2 t ht).1⟩)
                (fun s hs => (hJA s hs).2.2.2.2.2.2.1))),
              add_le_add (hco.1.2.2.2.2.2 j hj).2 (add_le_add
              (encl_conv_poly_hi (fun s hs => let e := (hJA s hs).1.2; ⟨e.2.2.2.1, e.2.1, fun t ht => (e.2.2.2.2 t ht).2⟩)
                (fun s hs => let e := (hJA s hs).2.1; ⟨e.2.2.1, e.2.2.2.1, e.2.1, fun t ht => (e.2.2.2.2 t ht).2⟩))
              (encl_conv_aneg_hi (fun s hs => let e := (hJA s hs).1.1; ⟨e.2.2.2.1, e.2.1, fun t ht => (e.2.2.2.2 t ht).2⟩)
                (fun s hs => (hJA s hs).2.2.2.2.2.2.2.1)))⟩
        rcases hR : cdq dmax bu divMask loDiv mask4 lo2 oneMask topMask jlp2 jlm2 jhp2 jhm2
            l (lo + half) (Nat.shiftRight half 1)
            (Nat.shiftRight jslp shHalf) (Nat.shiftRight jslm shHalf)
            (Nat.shiftRight jshp shHalf) (Nat.shiftRight jshm shHalf)
            clpR clmR chpR chmR with ⟨okR, aR_lp, aR_hp, aR_ln1, aR_hn1⟩
        rw [hR] at hok; cases okR; · cases hok
        simp only [Prod.mk.injEq, nat_shl] at hok
        rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
        have hAR := ih (lo + half) (Nat.shiftRight half 1) _ _ _ _ _ _ _ _ _ _ _ _
          (by rw [pow_succ'] at hnFull; omega) hqtr hJR hCR hprevR hR
        have hle_len : half ≤ 2 ^ (l + 1) := by rw [h2h]; omega
        have hsub_eq : 2 ^ (l + 1) - half = 2 ^ l := by rw [h2h, hh_eq]; omega
        have hAR_lt : aR_lp < 2 ^ ((2 ^ (l + 1) - half) * bu) ∧ aR_hp < 2 ^ ((2 ^ (l + 1) - half) * bu) ∧
            aR_ln1 < 2 ^ ((2 ^ (l + 1) - half) * bu) ∧ aR_hn1 < 2 ^ ((2 ^ (l + 1) - half) * bu) := by
          rw [hsub_eq]; exact ⟨hAR.1, hAR.2.1, hAR.2.2.1, hAR.2.2.2.1⟩
        refine ⟨concat_2d_lt hle_len hAL_lt.1 hAR_lt.1, concat_2d_lt hle_len hAL_lt.2.1 hAR_lt.2.1,
                concat_2d_lt hle_len hAL_lt.2.2.1 hAR_lt.2.2.1, concat_2d_lt hle_len hAL_lt.2.2.2 hAR_lt.2.2.2,
          fun i hi => ?_⟩
        rw [slot_concat_2d hbu_pos hle_len hAL_lt.1 hAR_lt.1 hi,
            slot_concat_2d hbu_pos hle_len hAL_lt.2.1 hAR_lt.2.1 hi,
            slot_concat_2d hbu_pos hle_len hAL_lt.2.2.1 hAR_lt.2.2.1 hi,
            slot_concat_2d hbu_pos hle_len hAL_lt.2.2.2 hAR_lt.2.2.2 hi]
        by_cases hih : i < half
        · simp only [hih, ↓reduceIte]; exact hAL.2.2.2.2 i (by omega)
        · simp only [hih, ↓reduceIte]
          have hr := hAR.2.2.2.2 (i - half) (by rw [h2h] at hi; omega)
          rwa [show lo + half + (i - half) = lo + i by omega] at hr

/-! ### 4. Top-Level `runSWAR_sound` and `finite_cert_d4_to_229` -/

private lemma isParityMask_od_of_ev_even {k ev : ℕ} (hev : IsParityMask true (2 * k) ev) :
    IsParityMask false (2 * k) (ev * 2 ^ BT) := by
  have h1 := isParityMask_od_of_ev hev
  have htop_z : slot BT (ev * 2 ^ BT) (2 * k) = 0 := by
    rw [h1.2 (2 * k)]; simp [show ¬ Odd (2 * k) by simp]
  have hlt : ev * 2 ^ BT < 2 ^ (2 * k * BT) := by
    rw [eq_sum_slots bt_pos h1.1, sum_range_succ, htop_z, zero_mul, add_zero]
    exact sum_slots_lt BT (2 * k) _ fun _ _ => slot_lt BT _ _
  refine ⟨hlt, fun j => ?_⟩
  rw [h1.2 j]
  by_cases hj : j < 2 * k
  · simp [hj, show j < 2 * k + 1 by omega]
  · by_cases hje : j = 2 * k
    · subst hje; simp [show ¬ Odd (2 * k) by simp]
    · simp [hj, show ¬ (j < 2 * k + 1) by omega]

private lemma runSWAR_unfold (dmax lvl stride : ℕ) :
    runSWAR dmax lvl stride =
      let bu := BT * stride
      let nFull := Nat.shiftLeft 1 lvl
      let rPat    := Nat.shiftLeft 1 (BT - RBITS) - 1
      let loRPat  := Nat.shiftLeft 1 RBITS - 1
      let shPat   := Nat.shiftLeft 1 (BT - SHBITS) - 1
      let loShP   := Nat.shiftLeft 1 SHBITS - 1
      let dSh     := SHBITS + RBITS
      let divPat  := Nat.shiftLeft 1 (BT - dSh) - 1
      let loDivP  := Nat.shiftLeft 1 dSh - 1
      let m4Pat   := Nat.shiftLeft 1 (BT - 2) - 1
      let topPat  := Nat.shiftLeft 1 (BT - 1)
      let slotPat := Nat.shiftLeft 1 BT - 1
      let halfSt  := Nat.shiftRight (stride + 1) 1
      let rMask   := repMask rPat BT 10 stride
      let loR     := repMask loRPat BT 10 stride
      let shMask  := repMask shPat BT 10 stride
      let loSh    := repMask loShP BT 10 stride
      let divMask := repMask divPat BT 10 stride
      let loDiv   := repMask loDivP BT 10 stride
      let mask4   := repMask m4Pat BT 10 stride
      let lo2     := repMask 3 BT 10 stride
      let oneMask := repMask 1 BT 10 stride
      let topMask := repMask topPat BT 10 stride
      let evMask  := repMask slotPat (2 * BT) 10 halfSt
      let phiTab  := buildPhiTable dmax 1 0
      let odMask  := Nat.shiftLeft evMask BT
      match buildJ2DTree dmax bu rMask loR shMask loSh evMask odMask oneMask loRPat phiTab
              (lvl + 1) 0 nFull with
      | (false, _, _, _, _) => false
      | (true, jlp2, jlm2, jhp2, jhm2) =>
        (cdq dmax bu divMask loDiv mask4 lo2 oneMask topMask jlp2 jlm2 jhp2 jhm2
              lvl 0 (Nat.shiftRight nFull 1) jlp2 jlm2 jhp2 jhm2 0 0 0 0).1 := rfl

theorem runSWAR_sound {dmax lvl stride : ℕ}
    (hdmax : dmax ≤ 229) (hlvl : dmax < 2 ^ lvl)
    (hst : dmax < stride) (hst_lt : stride < 512) (heven : Even stride)
    (hok : runSWAR dmax lvl stride = true) :
    ∀ d : ℕ, 4 ≤ d → d ≤ dmax →
      (∀ j : ℕ, j < d → j ≠ 1 → 0 < a_coeff d j) ∧
      0 < 4 * a_coeff d 1 + a_coeff d 2 := by
  by_cases hd0 : dmax = 0
  · intro d hd4 hdd; omega
  have hd1 : 1 ≤ dmax := by omega
  obtain ⟨k, hk_eq⟩ := heven
  have hst2k : stride = 2 * k := by omega
  have hst10 : stride < 2 ^ 10 := by omega
  rw [runSWAR_unfold] at hok; dsimp only at hok
  have hsh1 : ∀ n, Nat.shiftLeft 1 n = 2 ^ n := fun n => by rw [nat_shl, one_mul]
  rcases hJ : buildJ2DTree dmax (BT * stride)
      (repMask (Nat.shiftLeft 1 (BT - RBITS) - 1) BT 10 stride)
      (repMask (Nat.shiftLeft 1 RBITS - 1) BT 10 stride)
      (repMask (Nat.shiftLeft 1 (BT - SHBITS) - 1) BT 10 stride)
      (repMask (Nat.shiftLeft 1 SHBITS - 1) BT 10 stride)
      (repMask (Nat.shiftLeft 1 BT - 1) (2 * BT) 10 (Nat.shiftRight (stride + 1) 1))
      (Nat.shiftLeft (repMask (Nat.shiftLeft 1 BT - 1) (2 * BT) 10 (Nat.shiftRight (stride + 1) 1)) BT)
      (repMask 1 BT 10 stride) (Nat.shiftLeft 1 RBITS - 1) (buildPhiTable dmax 1 0)
      (lvl + 1) 0 (Nat.shiftLeft 1 lvl) with ⟨okJ, jlp2, jlm2, jhp2, jhm2⟩
  rw [hJ] at hok; cases okJ; · cases hok
  have hevM : IsParityMask true stride
      (repMask (2 ^ BT - 1) (2 * BT) 10 ((stride + 1) / 2)) := by
    have h := isParityMask_ev_repMask hst_lt; dsimp only at h
    rwa [show 2 * ((stride + 1) / 2) = stride by omega] at h
  have hodM : IsParityMask false stride
      (repMask (2 ^ BT - 1) (2 * BT) 10 ((stride + 1) / 2) * 2 ^ BT) := by
    rw [hst2k] at hevM ⊢; exact isParityMask_od_of_ev_even hevM
  simp only [hsh1, nat_shl, nat_shr, pow_one] at hJ hok
  have hJP : JPacked dmax (BT * stride) 0 (2 ^ lvl) jlp2 jlm2 jhp2 jhm2 :=
    buildJ2DTree_spec dmax stride (BT * stride) _ _ _ _ _ _ _ _ _ (lvl + 1) 0 (2 ^ lvl)
      hdmax hst rfl
      (fun f' hf => by subst hf; exact ⟨by rw [pow_succ']; omega, Or.inr ⟨lvl, rfl⟩⟩)
      (isConstMask_repMask (two_pow_sub_one_lt_pow (by decide)) hst10)
      (isConstMask_repMask (two_pow_sub_one_lt_pow (by decide)) hst10)
      (isConstMask_repMask (two_pow_sub_one_lt_pow (by decide)) hst10)
      (isConstMask_repMask (two_pow_sub_one_lt_pow (by decide)) hst10)
      hevM hodM
      (isConstMask_repMask (Nat.one_lt_two_pow (by decide)) hst10)
      rfl rfl hJ
  have hC0 : CPacked dmax (BT * stride) 0 (2 ^ lvl) 0 0 0 0 := fun i _ _ _ => by
    have hzP : convPos 0 (0 + i) = 0 := by unfold convPos; simp
    have hzN : convNeg 0 (0 + i) = 0 := by unfold convNeg; simp
    have hsz : slot (BT * stride) 0 i = 0 := by simp [slot]
    rw [hzP, hzN, hsz]
    exact ⟨⟨⟨Nat.two_pow_pos _, Nat.two_pow_pos _, fun _ => by simp, fun _ _ => by simp,
             fun _ _ => by simp [slot]⟩,
            ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, fun _ => by simp, fun _ _ => by simp,
             fun _ _ => by simp [slot]⟩⟩,
           fun _ _ => by simp [slot]⟩
  rcases hCDQ : cdq dmax (BT * stride)
      (repMask (2 ^ (BT - (SHBITS + RBITS)) - 1) BT 10 stride)
      (repMask (2 ^ (SHBITS + RBITS) - 1) BT 10 stride)
      (repMask (2 ^ (BT - 2) - 1) BT 10 stride)
      (repMask 3 BT 10 stride) (repMask 1 BT 10 stride)
      (repMask (2 ^ (BT - 1)) BT 10 stride)
      jlp2 jlm2 jhp2 jhm2 lvl 0 (2 ^ lvl / 2) jlp2 jlm2 jhp2 jhm2 0 0 0 0
      with ⟨okC, alp, ahp, aln1, ahn1⟩
  rw [hCDQ] at hok; dsimp only at hok; subst hok
  have h3_lt : 3 < 2 ^ BT := lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (two_pow_mono (by decide))
  have hAP := cdq_spec hd1 hdmax hst rfl
    (isConstMask_repMask (two_pow_sub_one_lt_pow (by decide)) hst10)
    (isConstMask_repMask (two_pow_sub_one_lt_pow (by decide)) hst10)
    (isConstMask_repMask (two_pow_sub_one_lt_pow (by decide)) hst10)
    (isConstMask_repMask h3_lt hst10)
    (isConstMask_repMask (Nat.one_lt_two_pow (by decide)) hst10)
    (isConstMask_repMask (Nat.pow_lt_pow_right (by decide) (by decide)) hst10)
    hJP lvl 0 (2 ^ lvl / 2) jlp2 jlm2 jhp2 jhm2 0 0 0 0 alp ahp aln1 ahn1
    (le_refl _) (fun l' hl => by subst hl; rw [pow_succ']; omega) hJP hC0
    (fun s h1 h0 => by omega) hCDQ
  intro d hd4 hdd
  have hg := hAP.2.2.2.2 d (by omega)
  dsimp only at hg
  simp only [zero_add, show 1 ≤ d ∧ d ≤ dmax by omega] at hg
  exact hg.2.2.2.2.2.2.2.2.2 hd4

/-- **End-to-End Exact Finite Certificate (`4 ≤ d ≤ 229`):**
    Combines `runSWAR_sound` with the pure kernel `rfl` witness `cert_swar_d229`
    to discharge the final clause of `MainTheorem3Statement` (`26,329` coordinates across
    `4 ≤ d ≤ 229`, out of `26,335` total coordinates evaluated for `1 ≤ d ≤ 229`). -/
theorem finite_cert_d4_to_229 :
    ∀ d : ℕ, 4 ≤ d → d ≤ 229 →
      (∀ j : ℕ, j < d → j ≠ 1 → 0 < a_coeff d j) ∧
      0 < 4 * a_coeff d 1 + a_coeff d 2 :=
  runSWAR_sound (by decide) (by decide) (by decide) (by decide) ⟨115, by decide⟩ cert_swar_d229

end Permutahedra132213.FiniteCert
