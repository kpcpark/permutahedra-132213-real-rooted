import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic
import Permutahedra132213.Permutahedra132213Statement
import Permutahedra132213.PermutahedraFiniteCertCore

/-!
# SWAR Bit-Slot Algebra & Tilted ODE Recurrence (`FPoly_ode`, `Atilde_ode`)

Reusable algebraic foundation for the `1 ≤ d ≤ 229` pure-`Nat` SWAR finite certificate
(`PermutahedraFiniteCertSound.lean` → `PermutahedraFiniteCertMain.lean` →
`PermutahedraFiniteCertCDQ.lean`) and the asymptotic coordinate modules:
1. Generic `w`-bit slot extraction, no-carry arithmetic, `shrFl`/`shrCe`, `divFl`/`divCe`,
   `slotBoundOk`, `swarGe`, `clearSlot1`, and unified truncated polynomial convolution
   `slot_mul_poly`.
2. Exact rational exponential ODE `FPoly_ode` and tilted specialization `Atilde_ode` at
   `w = t / 4`, plus `a_coeff_zero`.
-/

namespace Permutahedra132213.FiniteCert

open Finset Polynomial

/-! ### 1. Generic SWAR Bit-Slot & Bitwise Arithmetic Lemmas -/

/-- Extract the `j`-th `w`-bit unsigned slot of `x`. -/
def slot (w x j : ℕ) : ℕ :=
  (x / 2 ^ (j * w)) % 2 ^ w

lemma bt_pos : 0 < BT := by decide
lemma shbits_le_bt : SHBITS ≤ BT := by decide
lemma rbits_le_bt : RBITS ≤ BT := by decide
lemma divsh_le_bt : SHBITS + RBITS ≤ BT := by decide

lemma nat_shr (x n : ℕ) : Nat.shiftRight x n = x / 2 ^ n := Nat.shiftRight_eq_div_pow x n
lemma nat_shl (x n : ℕ) : Nat.shiftLeft x n = x * 2 ^ n := Nat.shiftLeft_eq x n
lemma nat_land (x y : ℕ) : Nat.land x y = x &&& y := rfl
lemma nat_add' (x y : ℕ) : Nat.add x y = x + y := rfl
lemma nat_sub' (x y : ℕ) : Nat.sub x y = x - y := rfl
lemma nat_mul' (x y : ℕ) : Nat.mul x y = x * y := rfl
lemma nat_div' (x y : ℕ) : Nat.div x y = x / y := rfl
lemma nat_mod' (x y : ℕ) : Nat.mod x y = x % y := rfl

lemma nat_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

lemma nat_lt_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle; push Not at hle
  have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hle
  rw [ht] at h; cases h

lemma two_pow_bt_sub_one_add : 2 ^ (BT - 1) + 2 ^ (BT - 1) = 2 ^ BT := by
  rw [← two_mul, ← pow_succ', show BT - 1 + 1 = BT by decide]

lemma two_pow_bt_sub_one_lt : 2 ^ (BT - 1) < 2 ^ BT :=
  Nat.pow_lt_pow_right (by norm_num) (by decide)

lemma lowBits_eq (x bits : ℕ) : lowBits x bits = x % 2 ^ bits := by
  unfold lowBits
  rw [nat_shr]
  cases h : x / 2 ^ bits with
  | zero =>
    exact (Nat.mod_eq_of_lt (by
      by_contra hge; push Not at hge
      have := Nat.div_pos hge (by positivity : 0 < 2 ^ bits); omega)).symm
  | succ h' =>
    dsimp only
    rw [nat_sub', nat_shl]
    have hdm := Nat.div_add_mod x (2 ^ bits)
    rw [h, mul_comm] at hdm
    change x - (h' + 1) * 2 ^ bits = x % 2 ^ bits
    omega

lemma getSlot_eq_slot (x j : ℕ) : getSlot x j = slot BT x j := by
  unfold getSlot slot; rw [lowBits_eq, nat_shr, nat_mul']

lemma slot_lt (w x j : ℕ) : slot w x j < 2 ^ w :=
  Nat.mod_lt _ (by positivity)

lemma testBit_slot (w x j b : ℕ) :
    (slot w x j).testBit b = (decide (b < w) && x.testBit (j * w + b)) := by
  unfold slot; rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

lemma lt_two_pow_of_testBit_eq_false {x k : ℕ} (h : ∀ i, k ≤ i → x.testBit i = false) :
    x < 2 ^ k := by
  have heq : x % 2 ^ k = x := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · simp [hi]
    · simp [hi, h i (by omega)]
  rw [← heq]; exact Nat.mod_lt _ (by positivity)

lemma testBit_eq_false_of_lt_two_pow {x k i : ℕ} (hx : x < 2 ^ k) (hi : k ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))

lemma slot_eq_zero_of_lt {w len x j : ℕ} (hx : x < 2 ^ (len * w)) (hj : len ≤ j) :
    slot w x j = 0 := by
  unfold slot
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_right w hj))), Nat.zero_mod]

lemma slot_and (w x y j : ℕ) : slot w (x &&& y) j = slot w x j &&& slot w y j := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_and, testBit_slot, testBit_slot, testBit_slot, Nat.testBit_and]
  by_cases hb : b < w <;> simp [hb]

lemma slot_land (w x y j : ℕ) : slot w (Nat.land x y) j = slot w x j &&& slot w y j :=
  slot_and w x y j

lemma slot_mod_mul (w x len j : ℕ) :
    slot w (x % 2 ^ (len * w)) j = if j < len then slot w x j else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  split_ifs with hj
  · rw [testBit_slot, testBit_slot, Nat.testBit_mod_two_pow]
    by_cases hb : b < w
    · have : (j + 1) * w ≤ len * w := Nat.mul_le_mul_right w (by omega)
      simp [hb, show j * w + b < len * w by linarith]
    · simp [hb]
  · rw [Nat.zero_testBit, testBit_slot, Nat.testBit_mod_two_pow]
    by_cases hb : b < w
    · have : len * w ≤ j * w := Nat.mul_le_mul_right w (by omega)
      simp [hb, show ¬ (j * w + b < len * w) by omega]
    · simp [hb]

lemma slot_lowBits_mul (w x len j : ℕ) :
    slot w (lowBits x (len * w)) j = if j < len then slot w x j else 0 := by
  rw [lowBits_eq, slot_mod_mul]

lemma slot_shiftRight_mul (w x k j : ℕ) :
    slot w (x >>> (k * w)) j = slot w x (k + j) := by
  unfold slot; rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, ← add_mul]

lemma slot_shiftLeft_mul (w x k j : ℕ) :
    slot w (x <<< (k * w)) j = if k ≤ j then slot w x (j - k) else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_slot, Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]
  split_ifs with hkj
  · rw [testBit_slot]
    by_cases hb : b < w
    · have hkm : k * w ≤ j * w := Nat.mul_le_mul_right w hkj
      have hsub : j * w + b - k * w = (j - k) * w + b := by rw [Nat.sub_mul]; omega
      simp [hb, show k * w ≤ j * w + b by omega, hsub]
    · simp [hb]
  · rw [Nat.zero_testBit]
    by_cases hb : b < w
    · have : (j + 1) * w ≤ k * w := Nat.mul_le_mul_right w (by omega)
      simp [hb, show ¬ (k * w ≤ j * w + b) by linarith]
    · simp [hb]

lemma eq_of_slot_eq {w len x y : ℕ} (hw : 0 < w)
    (hx : x < 2 ^ (len * w)) (hy : y < 2 ^ (len * w))
    (h : ∀ j < len, slot w x j = slot w y j) : x = y := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < len * w
  · have hb : i % w < w := Nat.mod_lt i hw
    have hj : i / w < len := (Nat.div_lt_iff_lt_mul hw).2 hi
    have hij : i / w * w + i % w = i := by have := Nat.div_add_mod i w; linarith
    have htb := congrArg (fun n => n.testBit (i % w)) (h (i / w) hj)
    rw [testBit_slot, testBit_slot] at htb
    simpa [hb, hij] using htb
  · rw [testBit_eq_false_of_lt_two_pow hx (by omega),
        testBit_eq_false_of_lt_two_pow hy (by omega)]

lemma sum_slots_lt (w len : ℕ) (f : ℕ → ℕ) (hf : ∀ j < len, f j < 2 ^ w) :
    (∑ j ∈ Finset.range len, f j * 2 ^ (j * w)) < 2 ^ (len * w) := by
  induction len with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, pow_add]
    have hih := ih (fun j hj => hf j (by omega))
    have hfn : f n + 1 ≤ 2 ^ w := hf n (by omega)
    calc (∑ j ∈ Finset.range n, f j * 2 ^ (j * w)) + f n * 2 ^ (n * w)
        < 2 ^ (n * w) + f n * 2 ^ (n * w) := Nat.add_lt_add_right hih _
      _ = (f n + 1) * 2 ^ (n * w) := by ring
      _ ≤ 2 ^ w * 2 ^ (n * w) := Nat.mul_le_mul_right _ hfn
      _ = 2 ^ (n * w) * 2 ^ w := by ring

lemma slot_sum (w len : ℕ) (f : ℕ → ℕ) (hf : ∀ j < len, f j < 2 ^ w) (j : ℕ) :
    slot w (∑ i ∈ Finset.range len, f i * 2 ^ (i * w)) j = if j < len then f j else 0 := by
  split_ifs with hj
  · have hsplit : Finset.range len = Finset.range j ∪ {j} ∪ Finset.Ico (j + 1) len := by
      ext i; simp only [mem_union, mem_range, mem_singleton, mem_Ico]; omega
    have hd1 : Disjoint (Finset.range j) {j} := by simp
    have hd2 : Disjoint (Finset.range j ∪ {j}) (Finset.Ico (j + 1) len) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [mem_union, mem_range, mem_singleton, mem_Ico] at h1 h2; omega
    rw [hsplit, sum_union hd2, sum_union hd1, sum_singleton]
    set L := ∑ i ∈ Finset.range j, f i * 2 ^ (i * w)
    set H := ∑ i ∈ Finset.Ico (j + 1) len, f i * 2 ^ ((i - (j + 1)) * w)
    have hH : ∑ i ∈ Finset.Ico (j + 1) len, f i * 2 ^ (i * w) = H * 2 ^ w * 2 ^ (j * w) := by
      rw [sum_mul, sum_mul]; apply sum_congr rfl; intro i hi
      simp only [mem_Ico] at hi
      have hexp : (i - (j + 1)) * w + (w + j * w) = i * w := by
        rw [Nat.sub_mul]
        have h1 : (j + 1) * w ≤ i * w := Nat.mul_le_mul_right w hi.1
        have h2 : w + j * w = (j + 1) * w := by ring
        omega
      rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, hexp]
    have hL : L < 2 ^ (j * w) := sum_slots_lt w j f (fun i hi => hf i (by omega))
    rw [hH, show L + f j * 2 ^ (j * w) + H * 2 ^ w * 2 ^ (j * w) =
      L + (f j + H * 2 ^ w) * 2 ^ (j * w) by ring]
    unfold slot
    rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (j * w)),
        Nat.div_eq_of_lt hL, zero_add, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hf j hj)]
  · exact slot_eq_zero_of_lt (sum_slots_lt w len f hf) (by omega)

lemma eq_sum_slots {w len x : ℕ} (hw : 0 < w) (hx : x < 2 ^ (len * w)) :
    x = ∑ j ∈ Finset.range len, slot w x j * 2 ^ (j * w) :=
  eq_of_slot_eq hw hx (sum_slots_lt w len _ fun _ _ => slot_lt w x _) fun j hj => by
    rw [slot_sum w len _ (fun _ _ => slot_lt w x _) j]; simp [hj]

lemma slot_add_no_carry {w len x y : ℕ} (hw : 0 < w)
    (hx : x < 2 ^ (len * w)) (hy : y < 2 ^ (len * w))
    (hnc : ∀ j < len, slot w x j + slot w y j < 2 ^ w) (j : ℕ) :
    slot w (x + y) j = if j < len then slot w x j + slot w y j else 0 := by
  have heq : x + y = ∑ i ∈ Finset.range len, (slot w x i + slot w y i) * 2 ^ (i * w) := by
    conv_lhs => rw [eq_sum_slots hw hx, eq_sum_slots hw hy]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [heq, slot_sum w len _ hnc j]

lemma add_lt_no_carry {w len x y : ℕ} (hw : 0 < w)
    (hx : x < 2 ^ (len * w)) (hy : y < 2 ^ (len * w))
    (hnc : ∀ j < len, slot w x j + slot w y j < 2 ^ w) :
    x + y < 2 ^ (len * w) := by
  have heq : x + y = ∑ i ∈ Finset.range len, (slot w x i + slot w y i) * 2 ^ (i * w) := by
    conv_lhs => rw [eq_sum_slots hw hx, eq_sum_slots hw hy]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [heq]; exact sum_slots_lt w len _ hnc

lemma slot_sub_no_borrow {w len x y : ℕ} (hw : 0 < w)
    (hx : x < 2 ^ (len * w)) (hy : y < 2 ^ (len * w))
    (hle : ∀ j < len, slot w y j ≤ slot w x j) (j : ℕ) :
    slot w (x - y) j = if j < len then slot w x j - slot w y j else 0 := by
  set d := ∑ i ∈ Finset.range len, (slot w x i - slot w y i) * 2 ^ (i * w)
  have hd_lt : ∀ i < len, slot w x i - slot w y i < 2 ^ w := fun i _ =>
    lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt w x i)
  have hsum : y + d = x := by
    conv_rhs => rw [eq_sum_slots hw hx]
    conv_lhs => arg 1; rw [eq_sum_slots hw hy]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by
      rw [← add_mul, Nat.add_sub_cancel' (hle i (mem_range.1 hi))]
  rw [show x - y = d by omega, slot_sum w len _ hd_lt j]

lemma slot_mul_scalar {w len x c : ℕ} (hw : 0 < w) (hx : x < 2 ^ (len * w))
    (hnc : ∀ j < len, slot w x j * c < 2 ^ w) (j : ℕ) :
    slot w (x * c) j = if j < len then slot w x j * c else 0 := by
  have heq : x * c = ∑ i ∈ Finset.range len, (slot w x i * c) * 2 ^ (i * w) := by
    conv_lhs => arg 1; rw [eq_sum_slots hw hx]
    rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [heq, slot_sum w len _ hnc j]

lemma mul_scalar_lt {w len x c : ℕ} (hw : 0 < w) (hx : x < 2 ^ (len * w))
    (hnc : ∀ j < len, slot w x j * c < 2 ^ w) : x * c < 2 ^ (len * w) := by
  have heq : x * c = ∑ i ∈ Finset.range len, (slot w x i * c) * 2 ^ (i * w) := by
    conv_lhs => arg 1; rw [eq_sum_slots hw hx]
    rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [heq]; exact sum_slots_lt w len _ hnc

/-- Unified truncated polynomial-multiplication slot identity (used at both `w = BT` for 1D
    `t`-polynomials and `w = bu` for 2D `(u, t)`-packing). Higher degrees `≥ M` cannot carry
    down into any slot `k < M`. -/
lemma mul_mod_eq_sum_conv {w nx ny M x y : ℕ} (hw : 0 < w)
    (hx : x < 2 ^ (nx * w)) (hy : y < 2 ^ (ny * w))
    (hnc : ∀ k < M, (∑ i ∈ Finset.range (k + 1), slot w x i * slot w y (k - i)) < 2 ^ w) :
    (x * y) % 2 ^ (M * w) =
      ∑ k ∈ Finset.range M,
        (∑ i ∈ Finset.range (k + 1), slot w x i * slot w y (k - i)) * 2 ^ (k * w) := by
  set S := Finset.range nx ×ˢ Finset.range ny
  set f : ℕ × ℕ → ℕ := fun p => slot w x p.1 * slot w y p.2 * 2 ^ ((p.1 + p.2) * w)
  have hexp : x * y = ∑ p ∈ S, f p := by
    conv_lhs => rw [eq_sum_slots hw hx, eq_sum_slots hw hy]
    rw [sum_mul_sum, ← sum_product']
    exact sum_congr rfl fun p _ => by simp only [f, add_mul, pow_add]; ring
  rw [hexp, ← sum_filter_add_sum_filter_not S (fun p => p.1 + p.2 < M)]
  obtain ⟨q, hq⟩ : 2 ^ (M * w) ∣ ∑ p ∈ S.filter (fun p => ¬ p.1 + p.2 < M), f p :=
    dvd_sum fun p hp => dvd_mul_of_dvd_right
      (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right w (by simp only [mem_filter] at hp; omega))) _
  rw [hq, Nat.add_mul_mod_self_left]
  have hlo : ∑ p ∈ S.filter (fun p => p.1 + p.2 < M), f p =
      ∑ k ∈ Finset.range M,
        (∑ i ∈ Finset.range (k + 1), slot w x i * slot w y (k - i)) * 2 ^ (k * w) := by
    rw [← sum_fiberwise_of_maps_to (t := Finset.range M) (g := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => mem_range.2 (mem_filter.1 hp).2) f]
    apply sum_congr rfl; intro k hk
    rw [mem_range] at hk; rw [sum_mul]
    have hinner : ∑ p ∈ (S.filter (fun p => p.1 + p.2 < M)).filter (fun p => p.1 + p.2 = k), f p =
        ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i < nx ∧ k - i < ny),
          slot w x i * slot w y (k - i) * 2 ^ (k * w) := by
      refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; simp only [S, mem_filter, mem_product, mem_range] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ heq; simp only [mem_filter] at hp₁ hp₂; ext <;> omega
      · intro i hi; simp only [mem_filter, mem_range] at hi
        exact ⟨(i, k - i), by simp only [S, mem_filter, mem_product, mem_range]; omega, rfl⟩
      · intro p hp; simp only [mem_filter] at hp
        dsimp only [f]; rw [hp.2, show p.2 = k - p.1 by omega]
    rw [hinner]
    apply sum_subset (filter_subset _ _)
    intro i hi hnot
    simp only [mem_range] at hi
    simp only [mem_filter, mem_range, hi, true_and, not_and_or, not_lt] at hnot
    rcases hnot with hix | hiy
    · rw [slot_eq_zero_of_lt hx hix]; ring
    · rw [slot_eq_zero_of_lt hy hiy]; ring
  rw [hlo, Nat.mod_eq_of_lt (sum_slots_lt w M _ hnc)]

lemma slot_mul_poly {w nx ny M x y : ℕ} (hw : 0 < w)
    (hx : x < 2 ^ (nx * w)) (hy : y < 2 ^ (ny * w))
    (hnc : ∀ k < M, (∑ i ∈ Finset.range (k + 1), slot w x i * slot w y (k - i)) < 2 ^ w)
    {k : ℕ} (hk : k < M) :
    slot w (x * y) k = ∑ i ∈ Finset.range (k + 1), slot w x i * slot w y (k - i) := by
  have := slot_mod_mul w (x * y) M k
  simp only [hk, ↓reduceIte] at this
  rw [← this, mul_mod_eq_sum_conv hw hx hy hnc, slot_sum w M _ hnc k]
  simp [hk]

lemma repMask_eq_sum (pat step fuel len : ℕ) (hlen : len < 2 ^ fuel) :
    repMask pat step fuel len = ∑ j ∈ Finset.range len, pat * 2 ^ (j * step) := by
  induction fuel generalizing len with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hlen; subst hlen; simp [repMask]
  | succ f ih =>
    match len with
    | 0 => simp [repMask]
    | 1 => simp [repMask]
    | n + 2 =>
      unfold repMask
      simp only [nat_add', nat_shr, pow_one, nat_shl, nat_mul', nat_land]
      set h := (n + 2) / 2
      rw [ih h (by rw [pow_succ'] at hlen; omega)]
      set m1 := ∑ j ∈ Finset.range h, pat * 2 ^ (j * step)
      have hm2 : m1 + m1 * 2 ^ (h * step) = ∑ j ∈ Finset.range (2 * h), pat * 2 ^ (j * step) := by
        have hsplit : Finset.range (2 * h) = Finset.range h ∪ Finset.Ico h (2 * h) := by
          ext i; simp only [mem_union, mem_range, mem_Ico]; omega
        have hd : Disjoint (Finset.range h) (Finset.Ico h (2 * h)) := by
          rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
        rw [hsplit, sum_union hd]; congr 1; rw [sum_mul]
        refine sum_bij (fun j _ => j + h) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_range, mem_Ico] at hj ⊢; omega
        · intro j₁ _ j₂ _ heq; omega
        · intro i hi; simp only [mem_Ico] at hi
          exact ⟨i - h, mem_range.2 (by omega), by omega⟩
        · intro j _; rw [mul_assoc, ← pow_add, ← add_mul]
      rw [Nat.and_one_is_mod]
      have hdiv := Nat.div_add_mod (n + 2) 2
      cases hpar : (n + 2) % 2 with
      | zero =>
        change m1 + m1 * 2 ^ (h * step) = _
        rw [hm2, show 2 * h = n + 2 by omega]
      | succ r =>
        have hr : r = 0 := by have := Nat.mod_lt (n + 2) (by decide : 0 < 2); omega
        subst hr
        change m1 + m1 * 2 ^ (h * step) + pat * 2 ^ (h * 2 * step) = _
        rw [hm2, show h * 2 = 2 * h by ring, show n + 2 = 2 * h + 1 by omega, sum_range_succ]

lemma slot_repMask {pat step fuel len : ℕ} (hpat : pat < 2 ^ step) (hlen : len < 2 ^ fuel)
    (j : ℕ) :
    slot step (repMask pat step fuel len) j = if j < len then pat else 0 := by
  rw [repMask_eq_sum pat step fuel len hlen, slot_sum step len _ (fun _ _ => hpat) j]

lemma repMask_lt {pat step fuel len : ℕ} (hpat : pat < 2 ^ step) (hlen : len < 2 ^ fuel) :
    repMask pat step fuel len < 2 ^ (len * step) := by
  rw [repMask_eq_sum pat step fuel len hlen]; exact sum_slots_lt step len _ (fun _ _ => hpat)

/-- Mask-invariant slot characterization of a constant `BT`-bit pattern across `0 .. len - 1`. -/
def IsConstMask (pat len mask : ℕ) : Prop :=
  mask < 2 ^ (len * BT) ∧ ∀ j, slot BT mask j = if j < len then pat else 0

lemma isConstMask_repMask {pat fuel len : ℕ} (hpat : pat < 2 ^ BT) (hlen : len < 2 ^ fuel) :
    IsConstMask pat len (repMask pat BT fuel len) :=
  ⟨repMask_lt hpat hlen, slot_repMask hpat hlen⟩

lemma isConstMask_lowBits {pat len k mask : ℕ} (hm : IsConstMask pat len mask) (hk : k ≤ len) :
    IsConstMask pat k (lowBits mask (k * BT)) := by
  refine ⟨by rw [lowBits_eq]; exact Nat.mod_lt _ (by positivity), fun j => ?_⟩
  rw [slot_lowBits_mul, hm.2 j]; split_ifs <;> first | rfl | omega

lemma slot_shrFl {x sh len vMask : ℕ} (hsh : sh ≤ BT)
    (hv : IsConstMask (2 ^ (BT - sh) - 1) len vMask) (j : ℕ) :
    slot BT (shrFl x sh vMask) j = if j < len then slot BT x j / 2 ^ sh else 0 := by
  unfold shrFl
  cases hx0 : Nat.beq x 0 with
  | true =>
    have : x = 0 := Nat.eq_of_beq_eq_true hx0; subst this; simp [slot]
  | false =>
    apply Nat.eq_of_testBit_eq; intro b
    rw [slot_land, Nat.testBit_and, hv.2 j]
    split_ifs with hj
    · rw [testBit_slot, nat_shr, Nat.testBit_div_two_pow,
          Nat.testBit_div_two_pow, testBit_slot, Nat.testBit_two_pow_sub_one]
      by_cases hb : b < BT - sh
      · have hadd : j * BT + b + sh = j * BT + (b + sh) := by omega
        simp [hb, show b < BT by omega, show b + sh < BT by omega, hadd]
      · simp [hb, show ¬ (b + sh < BT) by omega]
    · simp

lemma shrFl_lt {x sh len vMask : ℕ} (hv : IsConstMask (2 ^ (BT - sh) - 1) len vMask) :
    shrFl x sh vMask < 2 ^ (len * BT) := by
  unfold shrFl
  cases Nat.beq x 0 with
  | true => positivity
  | false =>
    apply lt_two_pow_of_testBit_eq_false; intro i hi
    rw [nat_land, Nat.testBit_and, testBit_eq_false_of_lt_two_pow hv.1 hi, Bool.and_false]

lemma shrFl_sub_lt {x sh len lenLo vMask : ℕ} (hsh : sh ≤ BT)
    (hx : x < 2 ^ (lenLo * BT)) (hv : IsConstMask (2 ^ (BT - sh) - 1) len vMask) :
    shrFl x sh vMask < 2 ^ (lenLo * BT) := by
  apply lt_two_pow_of_testBit_eq_false; intro i hi
  have hb : i % BT < BT := Nat.mod_lt i bt_pos
  have hj : lenLo ≤ i / BT := (Nat.le_div_iff_mul_le bt_pos).2 hi
  have hij : i / BT * BT + i % BT = i := by have := Nat.div_add_mod i BT; linarith
  have hzero : slot BT (shrFl x sh vMask) (i / BT) = 0 := by
    rw [slot_shrFl hsh hv]; split_ifs
    · rw [slot_eq_zero_of_lt hx hj]; simp
    · rfl
  have htb := congrArg (fun n => n.testBit (i % BT)) hzero
  rw [testBit_slot, Nat.zero_testBit] at htb
  simpa [hb, hij] using htb

lemma slot_shrCe_sub {x sh len lenLo vMask loMask : ℕ} (hsh : sh ≤ BT)
    (hlen : lenLo ≤ len) (hx : x < 2 ^ (lenLo * BT))
    (hv : IsConstMask (2 ^ (BT - sh) - 1) len vMask)
    (hl : IsConstMask (2 ^ sh - 1) lenLo loMask)
    (hnc : ∀ j < lenLo, slot BT x j + (2 ^ sh - 1) < 2 ^ BT) (j : ℕ) :
    slot BT (shrCe x sh vMask loMask) j =
      if j < lenLo then (slot BT x j + (2 ^ sh - 1)) / 2 ^ sh else 0 := by
  unfold shrCe
  cases hx0 : Nat.beq x 0 with
  | true =>
    have : x = 0 := Nat.eq_of_beq_eq_true hx0; subst this
    have hz : (2 ^ sh - 1) / 2 ^ sh = 0 :=
      Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos sh) (by norm_num))
    simp [slot, hz]
  | false =>
    have hfl := slot_shrFl (x := x + loMask) hsh hv j
    unfold shrFl at hfl
    have hxne : x ≠ 0 := fun h => by subst h; simp at hx0
    have hne : Nat.beq (x + loMask) 0 = false := nat_beq_false_of_ne (by omega)
    rw [hne] at hfl
    change slot BT (Nat.land (Nat.shiftRight (x + loMask) sh) vMask) j = _
    rw [hfl]
    have hsum := slot_add_no_carry bt_pos hx hl.1
      (fun i hi => by rw [hl.2 i]; simp [hi, hnc i hi]) j
    by_cases hj : j < lenLo
    · have hj' : j < len := lt_of_lt_of_le hj hlen
      simp [hj, hj', hsum, hl.2 j]
    · simp only [hj, ↓reduceIte]
      split_ifs
      · simp [hsum, hj]
      · rfl

lemma slot_shrCe {x sh len vMask loMask : ℕ} (hsh : sh ≤ BT)
    (hx : x < 2 ^ (len * BT))
    (hv : IsConstMask (2 ^ (BT - sh) - 1) len vMask)
    (hl : IsConstMask (2 ^ sh - 1) len loMask)
    (hnc : ∀ j < len, slot BT x j + (2 ^ sh - 1) < 2 ^ BT) (j : ℕ) :
    slot BT (shrCe x sh vMask loMask) j =
      if j < len then (slot BT x j + (2 ^ sh - 1)) / 2 ^ sh else 0 :=
  slot_shrCe_sub hsh (le_refl len) hx hv hl hnc j

lemma shrCe_sub_lt {x sh len lenLo vMask loMask : ℕ} (hsh : sh ≤ BT)
    (hlen : lenLo ≤ len) (hx : x < 2 ^ (lenLo * BT))
    (hv : IsConstMask (2 ^ (BT - sh) - 1) len vMask)
    (hl : IsConstMask (2 ^ sh - 1) lenLo loMask)
    (hnc : ∀ j < lenLo, slot BT x j + (2 ^ sh - 1) < 2 ^ BT) :
    shrCe x sh vMask loMask < 2 ^ (lenLo * BT) := by
  apply lt_two_pow_of_testBit_eq_false; intro i hi
  have hb : i % BT < BT := Nat.mod_lt i bt_pos
  have hj : lenLo ≤ i / BT := (Nat.le_div_iff_mul_le bt_pos).2 hi
  have hij : i / BT * BT + i % BT = i := by have := Nat.div_add_mod i BT; linarith
  have hzero : slot BT (shrCe x sh vMask loMask) (i / BT) = 0 := by
    rw [slot_shrCe_sub hsh hlen hx hv hl hnc]; simp [show ¬ (i / BT < lenLo) by omega]
  have htb := congrArg (fun n => n.testBit (i % BT)) hzero
  rw [testBit_slot, Nat.zero_testBit] at htb
  simpa [hb, hij] using htb

lemma shrCe_lt {x sh len vMask loMask : ℕ}
    (hv : IsConstMask (2 ^ (BT - sh) - 1) len vMask) :
    shrCe x sh vMask loMask < 2 ^ (len * BT) := by
  unfold shrCe
  cases Nat.beq x 0 with
  | true => positivity
  | false =>
    apply lt_two_pow_of_testBit_eq_false; intro i hi
    rw [nat_land, Nat.testBit_and, testBit_eq_false_of_lt_two_pow hv.1 hi, Bool.and_false]

lemma slotBoundOk_spec {x len cap oneRow : ℕ}
    (ho : IsConstMask 1 len oneRow) (hcap : cap ≤ BT)
    (hok : slotBoundOk x len cap oneRow = true) :
    x < 2 ^ (len * BT) ∧ ∀ j < len, slot BT x j < 2 ^ cap := by
  unfold slotBoundOk at hok
  cases hshr : Nat.beq (Nat.shiftRight x (Nat.mul len BT)) 0 with
  | false => rw [hshr] at hok; cases hok
  | true =>
    rw [hshr] at hok; dsimp only at hok
    have hdiv : x / 2 ^ (len * BT) = 0 := by
      rw [← nat_shr, ← nat_mul']; exact Nat.eq_of_beq_eq_true hshr
    have hxlt : x < 2 ^ (len * BT) := by
      by_contra hge; push Not at hge
      have := Nat.div_pos hge (Nat.two_pow_pos (len * BT)); omega
    refine ⟨hxlt, fun j hj => ?_⟩
    cases hble : Nat.ble BT cap with
    | true =>
      have : cap = BT := by have := Nat.le_of_ble_eq_true hble; omega
      rw [this]; exact slot_lt BT x j
    | false =>
      have hlt : cap < BT := nat_lt_of_ble_false hble
      rw [hble] at hok; dsimp only at hok
      set hiPat := (2 ^ (BT - cap) - 1) * 2 ^ cap
      have hhi_lt : hiPat < 2 ^ BT := calc
        hiPat < 2 ^ (BT - cap) * 2 ^ cap :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.sub_lt (Nat.two_pow_pos (BT - cap)) (by norm_num)) (Nat.two_pow_pos cap)
        _ = 2 ^ BT := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hzero : Nat.land x (oneRow * hiPat) = 0 := by
        have hm : Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub BT cap)) 1) cap = hiPat := by
          rw [nat_shl, nat_sub', nat_shl, nat_sub', one_mul]
        rw [hm, nat_mul'] at hok; exact Nat.eq_of_beq_eq_true hok
      apply lt_two_pow_of_testBit_eq_false; intro b hb
      by_cases hbBT : b < BT
      · have hslot : slot BT (Nat.land x (oneRow * hiPat)) j = 0 := by rw [hzero]; simp [slot]
        rw [slot_land, slot_mul_scalar bt_pos ho.1 (fun i hi => by
          rw [ho.2 i]; simp [hi, hhi_lt]) j, ho.2 j] at hslot
        simp only [hj, ↓reduceIte, one_mul] at hslot
        have htb := congrArg (fun n => n.testBit b) hslot
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_mul_two_pow,
            Nat.testBit_two_pow_sub_one] at htb
        simpa [hb, show b - cap < BT - cap by omega] using htb
      · exact testBit_eq_false_of_lt_two_pow (slot_lt BT x j) (by omega)

lemma swarGe_spec {x y len topMask : ℕ}
    (hx_top : ∀ j < len, slot BT x j < 2 ^ (BT - 1))
    (hy_top : ∀ j < len, slot BT y j < 2 ^ (BT - 1))
    (ht : IsConstMask (2 ^ (BT - 1)) len topMask)
    (hok : swarGe x y topMask = true) :
    ∀ j < len, slot BT y j ≤ slot BT x j := by
  unfold swarGe at hok
  rw [nat_add', nat_sub'] at hok
  have hand : Nat.land ((x + topMask) - y) topMask = topMask := Nat.eq_of_beq_eq_true hok
  by_contra hbad; push Not at hbad
  classical
  set j₀ := Nat.find hbad
  have hj₀ : j₀ < len ∧ slot BT x j₀ < slot BT y j₀ := Nat.find_spec hbad
  have hprev : ∀ j < j₀, slot BT y j ≤ slot BT x j := fun j hj => by
    have := Nat.find_min hbad hj; push Not at this; exact this (lt_trans hj hj₀.1)
  have hbt1 : BT - 1 < BT := by decide
  have hbit_top : topMask.testBit (j₀ * BT + (BT - 1)) = true := by
    have htb := congrArg (fun n => n.testBit (BT - 1)) (ht.2 j₀)
    rw [testBit_slot] at htb; simpa [hj₀.1, hbt1, Nat.testBit_two_pow_self] using htb
  have hbit_diff : ((x + topMask) - y).testBit (j₀ * BT + (BT - 1)) = true := by
    have htb := congrArg (fun n => n.testBit (j₀ * BT + (BT - 1))) hand
    rw [nat_land, Nat.testBit_and, hbit_top, Bool.and_true] at htb; exact htb
  by_cases hle_all : y ≤ x + topMask
  · set M := j₀ * BT
    have hxL := eq_sum_slots bt_pos (Nat.mod_lt x (Nat.two_pow_pos M))
    have hyL := eq_sum_slots bt_pos (Nat.mod_lt y (Nat.two_pow_pos M))
    have htL := eq_sum_slots bt_pos (Nat.mod_lt topMask (Nat.two_pow_pos M))
    have hyL_le : y % 2 ^ M ≤ x % 2 ^ M := by
      rw [hxL, hyL]; apply sum_le_sum; intro j hj; rw [mem_range] at hj
      rw [slot_mod_mul, slot_mod_mul]; simp only [hj, ↓reduceIte]
      exact Nat.mul_le_mul_right _ (hprev j hj)
    have hL_le : y % 2 ^ M ≤ x % 2 ^ M + topMask % 2 ^ M := le_trans hyL_le (Nat.le_add_right _ _)
    have hL_lt : x % 2 ^ M + topMask % 2 ^ M - y % 2 ^ M < 2 ^ M := by
      set dL := ∑ j ∈ Finset.range j₀, (slot BT x j + 2 ^ (BT - 1) - slot BT y j) * 2 ^ (j * BT)
      have hdL : ∀ j < j₀, slot BT x j + 2 ^ (BT - 1) - slot BT y j < 2 ^ BT := fun j hj => by
        have h1 := hx_top j (lt_trans hj hj₀.1)
        have h2 := two_pow_bt_sub_one_add
        omega
      have heqL : y % 2 ^ M + dL = x % 2 ^ M + topMask % 2 ^ M := by
        rw [hxL, hyL, htL, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro j hj; rw [mem_range] at hj
        rw [slot_mod_mul, slot_mod_mul, slot_mod_mul, ht.2 j]
        simp only [hj, lt_trans hj hj₀.1, ↓reduceIte]
        have hsub : slot BT y j + (slot BT x j + 2 ^ (BT - 1) - slot BT y j) =
            slot BT x j + 2 ^ (BT - 1) :=
          Nat.add_sub_cancel' (le_trans (hprev j hj) (Nat.le_add_right _ _))
        rw [← add_mul, ← add_mul, hsub]
      rw [show x % 2 ^ M + topMask % 2 ^ M - y % 2 ^ M = dL by omega]
      exact sum_slots_lt BT j₀ _ hdL
    have hdm_x := Nat.div_add_mod x (2 ^ M)
    have hdm_y := Nat.div_add_mod y (2 ^ M)
    have hdm_t := Nat.div_add_mod topMask (2 ^ M)
    have hq_le : y / 2 ^ M ≤ x / 2 ^ M + topMask / 2 ^ M := by
      by_contra hq; push Not at hq
      have h1 : (x / 2 ^ M + topMask / 2 ^ M + 1) * 2 ^ M ≤ (y / 2 ^ M) * 2 ^ M :=
        Nat.mul_le_mul_right _ hq
      have h2 : x % 2 ^ M + topMask % 2 ^ M < y % 2 ^ M + 2 ^ M := by omega
      linarith
    have hdiv_eq : ((x + topMask) - y) / 2 ^ M = (x / 2 ^ M + topMask / 2 ^ M) - y / 2 ^ M := by
      have hdecomp : y + ((x % 2 ^ M + topMask % 2 ^ M - y % 2 ^ M) +
          ((x / 2 ^ M + topMask / 2 ^ M) - y / 2 ^ M) * 2 ^ M) = x + topMask := by
        have hm1 : (y / 2 ^ M + ((x / 2 ^ M + topMask / 2 ^ M) - y / 2 ^ M)) * 2 ^ M =
            (x / 2 ^ M + topMask / 2 ^ M) * 2 ^ M := by rw [Nat.add_sub_cancel' hq_le]
        have hm2 : y % 2 ^ M + (x % 2 ^ M + topMask % 2 ^ M - y % 2 ^ M) =
            x % 2 ^ M + topMask % 2 ^ M := Nat.add_sub_cancel' hL_le
        linarith
      rw [show (x + topMask) - y = (x % 2 ^ M + topMask % 2 ^ M - y % 2 ^ M) +
            ((x / 2 ^ M + topMask / 2 ^ M) - y / 2 ^ M) * 2 ^ M by omega,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt hL_lt, zero_add]
    have hsl_lt : slot BT ((x + topMask) - y) j₀ < 2 ^ (BT - 1) := by
      change (((x + topMask) - y) / 2 ^ M) % 2 ^ BT < 2 ^ (BT - 1)
      rw [hdiv_eq]
      set ax := x / 2 ^ M; set at_ := topMask / 2 ^ M; set ay := y / 2 ^ M
      have hax_m : ax % 2 ^ BT = slot BT x j₀ := rfl
      have hay_m : ay % 2 ^ BT = slot BT y j₀ := rfl
      have hat_m : at_ % 2 ^ BT = 2 ^ (BT - 1) := by
        change slot BT topMask j₀ = _; rw [ht.2 j₀]; simp [hj₀.1]
      have hrem_le : ay % 2 ^ BT ≤ ax % 2 ^ BT + at_ % 2 ^ BT := by
        rw [hax_m, hay_m, hat_m]; have := hy_top j₀ hj₀.1; omega
      have hrem_lt : ax % 2 ^ BT + at_ % 2 ^ BT - ay % 2 ^ BT < 2 ^ (BT - 1) := by
        rw [hax_m, hay_m, hat_m]; have := hj₀.2; omega
      have hrem_lt_bt : ax % 2 ^ BT + at_ % 2 ^ BT - ay % 2 ^ BT < 2 ^ BT :=
        lt_trans hrem_lt two_pow_bt_sub_one_lt
      have h1 := Nat.div_add_mod ax (2 ^ BT)
      have h2 := Nat.div_add_mod ay (2 ^ BT)
      have h3 := Nat.div_add_mod at_ (2 ^ BT)
      have hqq : ay / 2 ^ BT ≤ ax / 2 ^ BT + at_ / 2 ^ BT := by
        by_contra hq; push Not at hq
        have hm := Nat.mul_le_mul_right (2 ^ BT) hq
        have hr : ax % 2 ^ BT + at_ % 2 ^ BT < ay % 2 ^ BT + 2 ^ BT := by omega
        linarith
      have hsum2 : ay + ((ax % 2 ^ BT + at_ % 2 ^ BT - ay % 2 ^ BT) +
          (ax / 2 ^ BT + at_ / 2 ^ BT - ay / 2 ^ BT) * 2 ^ BT) = ax + at_ := by
        have hm1 : (ay / 2 ^ BT + (ax / 2 ^ BT + at_ / 2 ^ BT - ay / 2 ^ BT)) * 2 ^ BT =
            (ax / 2 ^ BT + at_ / 2 ^ BT) * 2 ^ BT := by rw [Nat.add_sub_cancel' hqq]
        have hm2 : ay % 2 ^ BT + (ax % 2 ^ BT + at_ % 2 ^ BT - ay % 2 ^ BT) =
            ax % 2 ^ BT + at_ % 2 ^ BT := Nat.add_sub_cancel' hrem_le
        linarith
      rw [show ax + at_ - ay = (ax % 2 ^ BT + at_ % 2 ^ BT - ay % 2 ^ BT) +
            (ax / 2 ^ BT + at_ / 2 ^ BT - ay / 2 ^ BT) * 2 ^ BT by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt_bt]
      exact hrem_lt
    have hbf := testBit_eq_false_of_lt_two_pow hsl_lt (le_refl (BT - 1))
    rw [testBit_slot] at hbf
    simp only [hbt1, decide_true, Bool.true_and] at hbf
    change ((x + topMask) - y).testBit (M + (BT - 1)) = false at hbf
    rw [hbf] at hbit_diff; cases hbit_diff
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_testBit] at hbit_diff; cases hbit_diff

lemma slot_clearSlot1 (x j : ℕ) :
    slot BT (clearSlot1 x) j = if j = 1 then 0 else slot BT x j := by
  unfold clearSlot1 slot
  rw [nat_add', nat_shl, nat_shr, nat_mul', lowBits_eq]
  have hmod_lt : x % 2 ^ BT < 2 ^ BT := Nat.mod_lt x (Nat.two_pow_pos BT)
  rcases j with _ | _ | j'
  · simp only [zero_mul, pow_zero, Nat.div_one, zero_ne_one, ↓reduceIte]
    rw [show 2 * BT = BT + BT by ring, pow_add, ← mul_assoc,
        Nat.add_mul_mod_self_right, Nat.mod_mod]
  · simp only [zero_add, one_mul, ↓reduceIte]
    rw [show 2 * BT = BT + BT by ring, pow_add, ← mul_assoc,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos BT),
        Nat.div_eq_of_lt hmod_lt, zero_add, Nat.mul_mod_left]
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hlt2 : x % 2 ^ BT < 2 ^ (2 * BT) :=
      lt_of_lt_of_le hmod_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hexp : (j' + 2) * BT = 2 * BT + j' * BT := by ring
    rw [hexp, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos (2 * BT)),
        Nat.div_eq_of_lt hlt2, zero_add, Nat.div_div_eq_div_mul, ← pow_add, ← hexp]

lemma clearSlot1_lt {x len : ℕ} (hx : x < 2 ^ (len * BT)) :
    clearSlot1 x < 2 ^ (len * BT) := by
  apply lt_two_pow_of_testBit_eq_false; intro i hi
  have hb : i % BT < BT := Nat.mod_lt i bt_pos
  have hj : len ≤ i / BT := (Nat.le_div_iff_mul_le bt_pos).2 hi
  have hij : i / BT * BT + i % BT = i := by have := Nat.div_add_mod i BT; linarith
  have hzero : slot BT (clearSlot1 x) (i / BT) = 0 := by
    rw [slot_clearSlot1]; split_ifs
    · rfl
    · exact slot_eq_zero_of_lt hx hj
  have htb := congrArg (fun n => n.testBit (i % BT)) hzero
  rw [testBit_slot, Nat.zero_testBit] at htb
  simpa [hb, hij] using htb

lemma slot_divFl {x d len vMask : ℕ} (hx : x < 2 ^ (len * BT))
    (hv : IsConstMask (2 ^ (BT - (SHBITS + RBITS)) - 1) len vMask)
    (hnc : ∀ j < len, slot BT x j * (2 ^ RBITS / d) < 2 ^ BT) (j : ℕ) :
    slot BT (divFl x d vMask) j =
      if j < len then (slot BT x j * (2 ^ RBITS / d)) / 2 ^ (SHBITS + RBITS) else 0 := by
  unfold divFl
  cases hx0 : Nat.beq x 0 with
  | true => have : x = 0 := Nat.eq_of_beq_eq_true hx0; subst this; simp [slot]
  | false =>
    dsimp only
    rw [nat_mul', nat_div', nat_shl, nat_add', one_mul]
    have hfl := slot_shrFl (x := x * (2 ^ RBITS / d)) divsh_le_bt hv j
    unfold shrFl at hfl
    cases hm0 : Nat.beq (x * (2 ^ RBITS / d)) 0 with
    | true =>
      have hmz : x * (2 ^ RBITS / d) = 0 := Nat.eq_of_beq_eq_true hm0
      have hlz : slot BT (Nat.land (Nat.shiftRight (x * (2 ^ RBITS / d)) (SHBITS + RBITS)) vMask) j = 0 := by
        rw [hmz, nat_shr, Nat.zero_div, nat_land, Nat.zero_and]; simp [slot]
      rw [hlz]
      split_ifs with hj
      · have hs : slot BT (x * (2 ^ RBITS / d)) j = slot BT x j * (2 ^ RBITS / d) := by
          rw [slot_mul_scalar bt_pos hx hnc j]; simp [hj]
        rw [← hs, hmz]; simp [slot]
      · rfl
    | false =>
      rw [hm0] at hfl; dsimp only at hfl
      rw [hfl, slot_mul_scalar bt_pos hx hnc j]
      split_ifs <;> simp

lemma slot_divCe {x d len vMask loDiv : ℕ} (hx : x < 2 ^ (len * BT))
    (hv : IsConstMask (2 ^ (BT - (SHBITS + RBITS)) - 1) len vMask)
    (hl : IsConstMask (2 ^ (SHBITS + RBITS) - 1) len loDiv)
    (hnc : ∀ j < len, slot BT x j * (2 ^ RBITS / d + 1) + (2 ^ (SHBITS + RBITS) - 1) < 2 ^ BT)
    (j : ℕ) :
    slot BT (divCe x d vMask loDiv) j =
      if j < len then
        (slot BT x j * (2 ^ RBITS / d + 1) + (2 ^ (SHBITS + RBITS) - 1)) / 2 ^ (SHBITS + RBITS)
      else 0 := by
  unfold divCe
  cases hx0 : Nat.beq x 0 with
  | true =>
    have : x = 0 := Nat.eq_of_beq_eq_true hx0; subst this
    have hz : (2 ^ (SHBITS + RBITS) - 1) / 2 ^ (SHBITS + RBITS) = 0 :=
      Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num))
    simp [slot, hz]
  | false =>
    dsimp only
    rw [nat_mul', nat_div', nat_shl, nat_add', nat_add', nat_add', one_mul]
    set rHi := 2 ^ RBITS / d + 1
    have hmul_nc : ∀ i < len, slot BT x i * rHi < 2 ^ BT := fun i hi => by
      have := hnc i hi; omega
    have hmul_lt : x * rHi < 2 ^ (len * BT) := mul_scalar_lt bt_pos hx hmul_nc
    have hce := slot_shrCe divsh_le_bt hmul_lt hv hl (fun i hi => by
      rw [slot_mul_scalar bt_pos hx hmul_nc i]; simp [hi, hnc i hi]) j
    unfold shrCe at hce
    have hxne : x ≠ 0 := fun h => by subst h; simp at hx0
    have hmne : Nat.beq (x * rHi) 0 = false := nat_beq_false_of_ne (by positivity)
    rw [hmne] at hce; dsimp only at hce; rw [nat_add'] at hce
    rw [hce, slot_mul_scalar bt_pos hx hmul_nc j]
    split_ifs <;> simp

lemma divFl_lt {x d len vMask : ℕ}
    (hv : IsConstMask (2 ^ (BT - (SHBITS + RBITS)) - 1) len vMask) :
    divFl x d vMask < 2 ^ (len * BT) := by
  unfold divFl
  cases Nat.beq x 0 with
  | true => exact Nat.two_pow_pos _
  | false =>
    apply lt_two_pow_of_testBit_eq_false; intro i hi
    rw [nat_land, Nat.testBit_and, testBit_eq_false_of_lt_two_pow hv.1 hi, Bool.and_false]

lemma divCe_lt {x d len vMask loDiv : ℕ}
    (hv : IsConstMask (2 ^ (BT - (SHBITS + RBITS)) - 1) len vMask) :
    divCe x d vMask loDiv < 2 ^ (len * BT) := by
  unfold divCe
  cases Nat.beq x 0 with
  | true => exact Nat.two_pow_pos _
  | false =>
    apply lt_two_pow_of_testBit_eq_false; intro i hi
    rw [nat_land, Nat.testBit_and, testBit_eq_false_of_lt_two_pow hv.1 hi, Bool.and_false]

/-! ### 2. Rational ODE for `FPoly` and Tilted Recurrence for `APoly` / `Atilde` -/

private lemma coeff_finset_sum' {R α : Type*} [Semiring R] (s : Finset α)
    (f : α → Polynomial R) (n : ℕ) :
    (∑ a ∈ s, f a).coeff n = ∑ a ∈ s, (f a).coeff n :=
  map_sum (lcoeff R n) f s

private lemma eval_finset_sum' {R α : Type*} [CommSemiring R] (x : R) (s : Finset α)
    (f : α → Polynomial R) :
    (∑ a ∈ s, f a).eval x = ∑ a ∈ s, (f a).eval x :=
  map_sum (evalRingHom x) f s

private lemma eval_finset_prod' {R α : Type*} [CommSemiring R] (x : R) (s : Finset α)
    (f : α → Polynomial R) :
    (∏ a ∈ s, f a).eval x = ∏ a ∈ s, (f a).eval x :=
  map_prod (evalRingHom x) f s

lemma binomPoly_natDegree_le (p : Polynomial ℚ) (k : ℕ) :
    (binomPoly p k).natDegree ≤ k * p.natDegree := by
  unfold binomPoly
  calc (C ((k.factorial : ℚ)⁻¹) * ∏ j ∈ range k, (p - C (j : ℚ))).natDegree
      ≤ (C ((k.factorial : ℚ)⁻¹)).natDegree +
          (∏ j ∈ range k, (p - C (j : ℚ))).natDegree := natDegree_mul_le
    _ = (∏ j ∈ range k, (p - C (j : ℚ))).natDegree := by simp
    _ ≤ ∑ j ∈ range k, (p - C (j : ℚ)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ range k, p.natDegree := sum_le_sum fun j _ =>
        le_trans (natDegree_sub_le _ _) (by simp)
    _ = k * p.natDegree := by simp

lemma KPoly_natDegree_le {k : ℕ} (hk : 1 ≤ k) : (KPoly k).natDegree ≤ k - 1 := by
  unfold KPoly
  simp only [show k ≠ 0 by omega, ↓reduceIte]
  refine le_trans natDegree_mul_le ?_
  rw [natDegree_C, zero_add]
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun h _ => ?_)
  refine le_trans natDegree_mul_le ?_
  rw [natDegree_C, zero_add]
  have hd_le : k / h ≤ k := Nat.div_le_self k h
  have hlin : ((1 + X) * C ((k / h : ℕ) : ℚ) - 1 : Polynomial ℚ).natDegree ≤ 1 := by
    refine le_trans (natDegree_sub_le _ _) ?_
    simp only [natDegree_one, max_le_iff, zero_le_one, and_true]
    exact le_trans natDegree_mul_le (by simp)
  calc (binomPoly _ (k / h - 1)).natDegree
      ≤ (k / h - 1) * _ := binomPoly_natDegree_le _ _
    _ ≤ (k / h - 1) * 1 := Nat.mul_le_mul_left _ hlin
    _ ≤ k - 1 := by omega

lemma KTrunc_coeff (d n : ℕ) :
    (KTrunc d).coeff n = if 1 ≤ n ∧ n ≤ d then KPoly n else 0 := by
  unfold KTrunc
  rw [coeff_finset_sum']
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : 1 ≤ n ∧ n ≤ d
  · rw [Finset.sum_eq_single n]
    · simp [hn]
    · intro b _ hbn; simp [Ne.symm hbn]
    · intro hnot; exfalso; exact hnot (mem_Icc.2 hn)
  · rw [Finset.sum_eq_zero]
    · simp [hn]
    · intro b hb; simp only [mem_Icc] at hb; simp [show n ≠ b by intro he; subst he; exact hn hb]

lemma pow_coeff_eq_zero_of_coeff_zero {R : Type*} [Semiring R] {p : Polynomial R}
    (hp0 : p.coeff 0 = 0) : ∀ k m : ℕ, m < k → (p ^ k).coeff m = 0 := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    rw [pow_succ, coeff_mul]
    apply sum_eq_zero; intro x hx
    rw [mem_antidiagonal] at hx
    rcases eq_or_ne x.2 0 with h2 | h2
    · rw [h2, hp0, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

lemma pow_coeff_congr {R : Type*} [Semiring R] {p q : Polynomial R} {N : ℕ}
    (h : ∀ m ≤ N, p.coeff m = q.coeff m) :
    ∀ k m : ℕ, m ≤ N → (p ^ k).coeff m = (q ^ k).coeff m := by
  intro k
  induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hm
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    apply sum_congr rfl; intro x hx
    rw [mem_antidiagonal] at hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

lemma FPoly_zero : FPoly 0 = 1 := by
  unfold FPoly; simp

/-- Truncated exponential polynomial `E_d(u) = ∑_{k=0}^d (1/k!) (KTrunc d)^k`. -/
noncomputable def ETrunc (d : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ k ∈ range (d + 1), C (C ((k.factorial : ℚ)⁻¹)) * (KTrunc d) ^ k

lemma ETrunc_coeff_eq_FPoly {d m : ℕ} (hm : m ≤ d) :
    (ETrunc d).coeff m = FPoly m := by
  unfold ETrunc FPoly
  rw [coeff_finset_sum']
  have hk0 : (KTrunc d).coeff 0 = 0 := by rw [KTrunc_coeff]; simp
  have hsub : range (m + 1) ⊆ range (d + 1) := range_mono (by omega)
  rw [← sum_subset hsub]
  · apply sum_congr rfl; intro k _
    rw [coeff_C_mul]
    congr 1
    exact pow_coeff_congr (N := m) (fun r hr => by
      rw [KTrunc_coeff, KTrunc_coeff]
      by_cases h1 : 1 ≤ r <;> simp [h1, hr, le_trans hr hm]) k m (le_refl m)
  · intro k hk hnot
    simp only [mem_range] at hk hnot
    rw [coeff_C_mul, pow_coeff_eq_zero_of_coeff_zero hk0 k m (by omega), mul_zero]

/-- **Exponential ODE Recurrence (`v2` eq. `(14)`):**
    `d · ℱ_d(y) = ∑_{k=1}^d k · K_k(y) · ℱ_{d-k}(y)` for all `d ≥ 1`. -/
theorem FPoly_ode {d : ℕ} (hd : 1 ≤ d) :
    C (d : ℚ) * FPoly d = ∑ k ∈ Icc 1 d, C (k : ℚ) * KPoly k * FPoly (d - k) := by
  have hderiv : derivative (ETrunc d) =
      derivative (KTrunc d) *
        (ETrunc d - C (C ((d.factorial : ℚ)⁻¹)) * (KTrunc d) ^ d) := by
    have hsplit : ETrunc d - C (C ((d.factorial : ℚ)⁻¹)) * (KTrunc d) ^ d =
        ∑ k ∈ range d, C (C ((k.factorial : ℚ)⁻¹)) * (KTrunc d) ^ k := by
      unfold ETrunc; rw [sum_range_succ]; ring
    rw [hsplit]
    unfold ETrunc
    rw [map_sum, sum_range_succ']
    simp only [pow_zero, mul_one, derivative_C, add_zero, mul_sum]
    apply sum_congr rfl; intro k _
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, Nat.add_sub_cancel]
    have hfac : ((k + 1 : ℕ) : ℚ) * ((k + 1).factorial : ℚ)⁻¹ = (k.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hne]
    have hcast : ((k + 1 : ℕ) : Polynomial ℚ) = C ((k + 1 : ℕ) : ℚ) := by simp
    rw [hcast]
    calc C (C (((k + 1).factorial : ℚ)⁻¹)) *
          (C (C ((k + 1 : ℕ) : ℚ)) * (KTrunc d) ^ k * derivative (KTrunc d))
        = derivative (KTrunc d) *
          (C (C (((k + 1 : ℕ) : ℚ) * ((k + 1).factorial : ℚ)⁻¹)) * (KTrunc d) ^ k) := by
            simp only [map_mul]; ring
      _ = derivative (KTrunc d) * (C (C ((k.factorial : ℚ)⁻¹)) * (KTrunc d) ^ k) := by
            rw [hfac]
  have hcoeff := congrArg (fun P => P.coeff (d - 1)) hderiv
  rw [coeff_derivative, show d - 1 + 1 = d by omega, ETrunc_coeff_eq_FPoly (le_refl d)] at hcoeff
  have hzero_tail : (derivative (KTrunc d) *
      (C (C ((d.factorial : ℚ)⁻¹)) * (KTrunc d) ^ d)).coeff (d - 1) = 0 := by
    rw [coeff_mul]
    apply sum_eq_zero; intro x hx
    rw [mem_antidiagonal] at hx
    rw [coeff_C_mul, pow_coeff_eq_zero_of_coeff_zero
      (by rw [KTrunc_coeff]; simp) d x.2 (by omega), mul_zero, mul_zero]
  rw [mul_sub, coeff_sub, hzero_tail, sub_zero, coeff_mul] at hcoeff
  have hd_cast : (((d - 1 : ℕ) : Polynomial ℚ) + 1) = C (d : ℚ) := by
    rw [show ((d - 1 : ℕ) : Polynomial ℚ) + 1 = ((d - 1 + 1 : ℕ) : Polynomial ℚ) by push_cast; rfl,
        show d - 1 + 1 = d by omega]; simp
  rw [hd_cast] at hcoeff
  rw [mul_comm, hcoeff]
  refine sum_bij (fun x _ => x.1 + 1) ?_ ?_ ?_ ?_
  · intro x hx; rw [mem_antidiagonal] at hx; rw [mem_Icc]; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [mem_antidiagonal] at hx₁ hx₂; ext <;> omega
  · intro k hk; rw [mem_Icc] at hk
    exact ⟨(k - 1, d - k), mem_antidiagonal.2 (by omega), by omega⟩
  · intro x hx
    rw [mem_antidiagonal] at hx
    rw [coeff_derivative, KTrunc_coeff, ETrunc_coeff_eq_FPoly (by omega)]
    have hrange : 1 ≤ x.1 + 1 ∧ x.1 + 1 ≤ d := by omega
    simp only [hrange, and_self, ↓reduceIte, show d - (x.1 + 1) = x.2 by omega]
    have hx_cast : ((x.1 : Polynomial ℚ) + 1) = C ((x.1 + 1 : ℕ) : ℚ) := by
      rw [← Nat.cast_succ]; simp
    rw [hx_cast]; ring

lemma FPoly_natDegree_le {d : ℕ} (hd : 1 ≤ d) : (FPoly d).natDegree ≤ d - 1 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hode := FPoly_ode hd
    have hne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hf : FPoly d = C ((d : ℚ)⁻¹) *
        ∑ k ∈ Icc 1 d, C (k : ℚ) * KPoly k * FPoly (d - k) := by
      rw [← hode, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
    rw [hf]
    refine le_trans natDegree_mul_le ?_
    rw [natDegree_C, zero_add]
    refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
    dsimp only [Function.comp_apply]
    rw [mem_Icc] at hk
    rcases eq_or_lt_of_le hk.2 with rfl | hlt
    · rw [Nat.sub_self, FPoly_zero, mul_one]
      exact le_trans natDegree_mul_le (by rw [natDegree_C, zero_add]; exact KPoly_natDegree_le hk.1)
    · refine le_trans natDegree_mul_le ?_
      have h1 : (C (k : ℚ) * KPoly k).natDegree ≤ k - 1 :=
        le_trans natDegree_mul_le (by rw [natDegree_C, zero_add]; exact KPoly_natDegree_le hk.1)
      have h2 : (FPoly (d - k)).natDegree ≤ d - k - 1 := ih (d - k) (by omega) (by omega)
      omega

/-- Homogenized substitution `P ↦ (1 - w)^n P(2w / (1 - w))` for `deg P ≤ n`. -/
noncomputable def homog (n : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  ∑ q ∈ range (n + 1), C (P.coeff q) * (2 * X) ^ q * (1 - X) ^ (n - q)

lemma eval_homog {n : ℕ} {P : Polynomial ℚ} (hdeg : P.natDegree ≤ n) {w : ℚ} (hw : w ≠ 1) :
    (homog n P).eval w = (1 - w) ^ n * P.eval (2 * w / (1 - w)) := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  unfold homog
  rw [eval_finset_sum', Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self n)),
      mul_sum]
  apply sum_congr rfl; intro q hq
  rw [mem_range] at hq
  simp only [eval_mul, eval_pow, eval_C, eval_X, eval_sub, eval_one, eval_ofNat]
  rw [div_pow, show (1 - w) ^ n = (1 - w) ^ q * (1 - w) ^ (n - q) by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
  field_simp [h1w]

lemma poly_eq_of_eval_ne (c : ℚ) {P Q : Polynomial ℚ}
    (h : ∀ w : ℚ, w ≠ c → P.eval w = Q.eval w) :
    P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.2 hne
  set S : Finset ℚ := (range ((P - Q).natDegree + 1)).image (fun n : ℕ => c + (n : ℚ) + 1)
  have hcard : S.card = (P - Q).natDegree + 1 := by
    rw [card_image_of_injective _ (fun a b hab => by
      have : (a : ℚ) = (b : ℚ) := by linarith
      exact Nat.cast_injective this), card_range]
  have hsub_roots : S ⊆ (P - Q).roots.toFinset := by
    intro w hw
    rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot, eval_sub, sub_eq_zero]
    rw [mem_image] at hw; obtain ⟨n, _, rfl⟩ := hw
    refine h _ (fun he => ?_)
    have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    linarith
  have hle1 : S.card ≤ (P - Q).roots.card :=
    le_trans (card_le_card hsub_roots) (Multiset.toFinset_card_le _)
  have hle2 : (P - Q).roots.card ≤ (P - Q).natDegree := card_roots' _
  omega

/-- Coordinate polynomial `A_d(w) = ∑_{j=0}^{d-1} a_{d,j} w^j`. -/
noncomputable def APoly (d : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range d, C (a_coeff d j) * X ^ j

lemma APoly_coeff (d j : ℕ) : (APoly d).coeff j = if j < d then a_coeff d j else 0 := by
  unfold APoly; rw [coeff_finset_sum']
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j < d
  · rw [sum_eq_single j]
    · simp [hj]
    · intro b _ hbj; simp [show j ≠ b by omega]
    · intro hnot; exfalso; exact hnot (mem_range.2 hj)
  · rw [sum_eq_zero]
    · simp [hj]
    · intro b hb; rw [mem_range] at hb; simp [show j ≠ b by omega]

lemma APoly_eq_homog {d : ℕ} (hd : 1 ≤ d) : APoly d = homog (d - 1) (FPoly d) := by
  ext j
  rw [APoly_coeff]
  unfold homog
  rw [coeff_finset_sum']
  have hterm : ∀ q ∈ range d,
      (C (C_coeff d q) * (2 * X) ^ q * (1 - X) ^ (d - 1 - q)).coeff j =
        if q ≤ j then (-1 : ℚ) ^ (j - q) * (Nat.choose (d - 1 - q) (j - q) : ℚ) *
          (2 : ℚ) ^ q * C_coeff d q else 0 := by
    intro q _
    have hpow : (2 * X : Polynomial ℚ) ^ q = C ((2 : ℚ) ^ q) * X ^ q := by
      rw [mul_pow, show (2 : Polynomial ℚ) = C 2 from (map_ofNat C 2).symm, ← map_pow]
    rw [hpow, show C (C_coeff d q) * (C ((2 : ℚ) ^ q) * X ^ q) * (1 - X) ^ (d - 1 - q) =
      C (C_coeff d q * (2 : ℚ) ^ q) * (X ^ q * (1 - X) ^ (d - 1 - q)) by rw [map_mul]; ring,
      coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hqj
    · rw [sub_eq_add_neg, add_comm, add_pow, coeff_finset_sum']
      have hterm_r : ∀ r : ℕ, ((-X : Polynomial ℚ) ^ r * 1 ^ (d - 1 - q - r) *
          ((d - 1 - q).choose r : Polynomial ℚ)).coeff (j - q) =
          if r = j - q then (-1 : ℚ) ^ r * ((d - 1 - q).choose r : ℚ) else 0 := fun r => by
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow,
            show (-1 : Polynomial ℚ) ^ r = C ((-1 : ℚ) ^ r) by
              rw [show (-1 : Polynomial ℚ) = C (-1) by simp, ← map_pow],
            show ((d - 1 - q).choose r : Polynomial ℚ) = C (((d - 1 - q).choose r : ℚ)) by simp,
            show C ((-1 : ℚ) ^ r) * X ^ r * C (((d - 1 - q).choose r : ℚ)) =
              C ((-1 : ℚ) ^ r * ((d - 1 - q).choose r : ℚ)) * X ^ r by rw [map_mul]; ring,
            coeff_C_mul, coeff_X_pow]
        by_cases h : r = j - q
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hterm_r]
      by_cases hle : j - q ≤ d - 1 - q
      · rw [sum_eq_single (j - q)]
        · simp; ring
        · intro r _ hr; simp [hr]
        · intro hnot; exfalso; exact hnot (mem_range.2 (by omega))
      · rw [Nat.choose_eq_zero_of_lt (by omega), sum_eq_zero]
        · simp
        · intro r hr; rw [mem_range] at hr; simp [show r ≠ j - q by omega]
    · simp
  rw [show d - 1 + 1 = d by omega]
  have hsum_eq : ∑ q ∈ range d, (C ((FPoly d).coeff q) * (2 * X) ^ q * (1 - X) ^ (d - 1 - q)).coeff j =
      ∑ q ∈ range d, if q ≤ j then (-1 : ℚ) ^ (j - q) *
        (Nat.choose (d - 1 - q) (j - q) : ℚ) * (2 : ℚ) ^ q * C_coeff d q else 0 :=
    sum_congr rfl fun q hq => hterm q hq
  rw [hsum_eq]
  split_ifs with hj
  · unfold a_coeff
    rw [← sum_filter]
    congr 1; ext q; simp only [mem_filter, mem_range]; omega
  · symm; apply sum_eq_zero; intro q hq; rw [mem_range] at hq
    split_ifs with hqj
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rfl

/-- Tilted coordinate polynomial `Ã_d(t) = A_d(t/4) = ∑_{j=0}^{d-1} 4^{-j} a_{d,j} t^j`. -/
noncomputable def Atilde (d : ℕ) : Polynomial ℚ :=
  (APoly d).comp (C (1 / 4 : ℚ) * X)

/-- Tilted primitive kernel `∏_{q=1}^{m-1} (1 + (2m - q)/(4q) · t)`. -/
noncomputable def Ptilde (m : ℕ) : Polynomial ℚ :=
  ∏ q ∈ Ico 1 m, (1 + C (((2 * m - q : ℕ) : ℚ) / ((4 * q : ℕ) : ℚ)) * X)

/-- Scaled tilted connected polynomial `k · J̃_k(t)` entering `Atilde_ode`. -/
noncomputable def kJtilde (k : ℕ) : Polynomial ℚ :=
  ∑ h ∈ k.divisors,
    C ((Nat.totient h : ℚ) / (k : ℚ)) * (1 - C (1 / 4 : ℚ) * X) ^ (k - k / h) * Ptilde (k / h)

lemma eval_Ptilde_eq_binom {m : ℕ} (hm : 1 ≤ m) {t : ℚ} (ht : t ≠ 4) :
    (Ptilde m).eval t =
      (1 - t / 4) ^ (m - 1) *
        (binomPoly ((1 + X) * C (m : ℚ) - 1) (m - 1)).eval (2 * (t / 4) / (1 - t / 4)) := by
  have h1w : 1 - t / 4 ≠ 0 := by intro h; apply ht; linarith
  unfold Ptilde binomPoly
  rw [eval_finset_prod', eval_mul, eval_C, eval_finset_prod']
  have hfac : ((m - 1).factorial : ℚ) = ∏ q ∈ Ico 1 m, (q : ℚ) := by
    have hnat : ∀ n : ℕ, n.factorial = ∏ q ∈ Ico 1 (n + 1), q := fun n => by
      induction n with
      | zero => simp
      | succ r ih =>
        rw [Nat.factorial_succ, ih, Finset.prod_Ico_succ_top (a := 1) (b := r + 1) (Nat.succ_pos r)]
        ring
    have h1 := hnat (m - 1)
    rw [show m - 1 + 1 = m by omega] at h1
    rw [h1, Nat.cast_prod]
  rw [hfac, show (1 - t / 4) ^ (m - 1) = ∏ _x ∈ range (m - 1), (1 - t / 4) by
    rw [Finset.prod_const, card_range]]
  rw [show (∏ _x ∈ range (m - 1), (1 - t / 4)) *
        (((∏ q ∈ Ico 1 m, (q : ℚ))⁻¹) *
          ∏ j ∈ range (m - 1), eval (2 * (t / 4) / (1 - t / 4))
            ((1 + X) * C (m : ℚ) - 1 - C (j : ℚ))) =
      ((∏ q ∈ Ico 1 m, (q : ℚ))⁻¹) *
        ∏ j ∈ range (m - 1),
          ((1 - t / 4) * eval (2 * (t / 4) / (1 - t / 4))
            ((1 + X) * C (m : ℚ) - 1 - C (j : ℚ))) by
    rw [Finset.prod_mul_distrib]; ring]
  have hrev : ∏ j ∈ range (m - 1),
        ((1 - t / 4) * eval (2 * (t / 4) / (1 - t / 4))
          ((1 + X) * C (m : ℚ) - 1 - C (j : ℚ))) =
      ∏ q ∈ Ico 1 m, ((q : ℚ) * (1 + ((2 * m - q : ℕ) : ℚ) / ((4 * q : ℕ) : ℚ) * t)) := by
    refine prod_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [mem_range] at hj₁ hj₂; omega
    · intro q hq; rw [mem_Ico] at hq
      exact ⟨m - 1 - q, mem_range.2 (by omega), by omega⟩
    · intro j hj
      rw [mem_range] at hj
      set q := m - 1 - j
      have hqm : q ≤ 2 * m := by omega
      have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hjq : (j : ℚ) = (m : ℚ) - 1 - (q : ℚ) := by
        have h' : ((j + 1 + q : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast (show j + 1 + q = m by omega)
        push_cast at h'; linarith
      simp only [eval_sub, eval_mul, eval_add, eval_one, eval_X, eval_C, Nat.cast_sub hqm,
        Nat.cast_mul, Nat.cast_ofNat]
      rw [hjq]; field_simp [h1w, hqne]; ring
  rw [hrev, Finset.prod_mul_distrib, ← mul_assoc, inv_mul_cancel₀, one_mul]
  · apply prod_congr rfl; intro q _
    simp [eval_add, eval_one, eval_mul, eval_C, eval_X]
  · exact Finset.prod_ne_zero_iff.2 fun q hq =>
      Nat.cast_ne_zero.2 (by rw [mem_Ico] at hq; omega)

lemma kJtilde_eq_homog {k : ℕ} (hk : 1 ≤ k) :
    kJtilde k = C (k : ℚ) * (homog (k - 1) (KPoly k)).comp (C (1 / 4 : ℚ) * X) := by
  apply poly_eq_of_eval_ne 4; intro t ht
  have hw : t / 4 ≠ 1 := by intro h; apply ht; linarith
  have hkne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [eval_mul, eval_C, eval_comp, eval_X, show (1 / 4 : ℚ) * t = t / 4 by ring]
  rw [eval_homog (KPoly_natDegree_le hk) hw]
  unfold kJtilde KPoly
  simp only [show k ≠ 0 by omega, ↓reduceIte]
  rw [eval_finset_sum', eval_mul, eval_C, eval_finset_sum', mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl; intro h hh
  have hdvd := Nat.dvd_of_mem_divisors hh
  have hh_pos : 0 < h := Nat.pos_of_mem_divisors hh
  have hm_pos : 1 ≤ k / h := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hh_pos
  have hm_le : k / h ≤ k := Nat.div_le_self k h
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X,
    show (1 / 4 : ℚ) * t = t / 4 by ring]
  rw [eval_Ptilde_eq_binom hm_pos ht, show (1 - t / 4) ^ (k - 1) =
    (1 - t / 4) ^ (k - k / h) * (1 - t / 4) ^ (k / h - 1) by
      rw [← pow_add, show k - k / h + (k / h - 1) = k - 1 by omega]]
  push_cast; field_simp [hkne]

/-- **Tilted ODE Recurrence:**
    `d · Ã_d(t) = (d · J̃_d(t)) + (1 - t/4) ∑_{k=1}^{d-1} (k · J̃_k(t)) · Ã_{d-k}(t)`. -/
theorem Atilde_ode {d : ℕ} (hd : 1 ≤ d) :
    C (d : ℚ) * Atilde d =
      kJtilde d + (1 - C (1 / 4 : ℚ) * X) * ∑ k ∈ Ico 1 d, kJtilde k * Atilde (d - k) := by
  apply poly_eq_of_eval_ne 4; intro t ht
  have hw : t / 4 ≠ 1 := by intro h; apply ht; linarith
  have hode := congrArg (fun P => P.eval (2 * (t / 4) / (1 - t / 4))) (FPoly_ode hd)
  rw [eval_mul, eval_C, eval_finset_sum'] at hode
  simp only [eval_mul, eval_C] at hode
  have hscale : (d : ℚ) * ((1 - t / 4) ^ (d - 1) * (FPoly d).eval (2 * (t / 4) / (1 - t / 4))) =
      ∑ k ∈ Icc 1 d, (1 - t / 4) ^ (d - 1) *
        ((k : ℚ) * (KPoly k).eval (2 * (t / 4) / (1 - t / 4)) *
          (FPoly (d - k)).eval (2 * (t / 4) / (1 - t / 4))) := by
    rw [← mul_sum, ← hode]; ring
  have hAt : ∀ n, 1 ≤ n → (Atilde n).eval t =
      (1 - t / 4) ^ (n - 1) * (FPoly n).eval (2 * (t / 4) / (1 - t / 4)) := fun n hn => by
    unfold Atilde; rw [APoly_eq_homog hn, eval_comp]
    simp only [eval_mul, eval_C, eval_X, show (1 / 4 : ℚ) * t = t / 4 by ring]
    exact eval_homog (FPoly_natDegree_le hn) hw
  have hJt : ∀ n, 1 ≤ n → (kJtilde n).eval t =
      (n : ℚ) * ((1 - t / 4) ^ (n - 1) * (KPoly n).eval (2 * (t / 4) / (1 - t / 4))) := fun n hn => by
    rw [kJtilde_eq_homog hn, eval_mul, eval_C, eval_comp]
    simp only [eval_mul, eval_C, eval_X, show (1 / 4 : ℚ) * t = t / 4 by ring]
    rw [eval_homog (KPoly_natDegree_le hn) hw]
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_one, eval_X,
    show (1 / 4 : ℚ) * t = t / 4 by ring]
  rw [eval_finset_sum', hAt d hd, hscale, hJt d hd]
  have hsplit : Icc 1 d = insert d (Ico 1 d) := by
    ext k; simp only [mem_Icc, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp), Nat.sub_self, FPoly_zero, eval_one, mul_one, mul_sum]
  congr 1; · ring
  apply sum_congr rfl; intro k hk
  rw [mem_Ico] at hk
  rw [eval_mul, hJt k hk.1, hAt (d - k) (by omega)]
  have hexp : (1 - t / 4) ^ (d - 1) =
      (1 - t / 4) * (1 - t / 4) ^ (k - 1) * (1 - t / 4) ^ (d - k - 1) := by
    rw [← pow_succ', ← pow_add, show k - 1 + 1 + (d - k - 1) = d - 1 by omega]
  rw [hexp]; ring

lemma Atilde_coeff (d j : ℕ) :
    (Atilde d).coeff j = if j < d then (1 / 4 : ℚ) ^ j * a_coeff d j else 0 := by
  unfold Atilde APoly
  rw [Polynomial.sum_comp, coeff_finset_sum']
  have hterm : ∀ i : ℕ, ((C (a_coeff d i) * X ^ i).comp (C (1 / 4 : ℚ) * X)).coeff j =
      if i = j then (1 / 4 : ℚ) ^ i * a_coeff d i else 0 := fun i => by
    rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow,
        show C (a_coeff d i) * (C ((1 / 4 : ℚ) ^ i) * X ^ i) =
          C ((1 / 4 : ℚ) ^ i * a_coeff d i) * X ^ i by rw [map_mul]; ring,
        coeff_C_mul, coeff_X_pow]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  by_cases hj : j < d
  · rw [sum_eq_single j]
    · simp [hj]
    · intro b _ hbj; simp [hbj]
    · intro hnot; exfalso; exact hnot (mem_range.2 hj)
  · rw [sum_eq_zero]
    · simp [hj]
    · intro i hi; rw [mem_range] at hi; simp [show i ≠ j by omega]

lemma FPoly_eval_zero (d : ℕ) : (FPoly d).eval 0 = 1 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | d'
    · rw [FPoly_zero, eval_one]
    · have hd : 1 ≤ d' + 1 := by omega
      have hode := congrArg (fun P => P.eval 0) (FPoly_ode hd)
      rw [eval_mul, eval_C, eval_finset_sum'] at hode
      have hK0 : ∀ k : ℕ, 1 ≤ k → (k : ℚ) * (KPoly k).eval 0 = 1 := fun k hk => by
        have hkne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        unfold KPoly; simp only [show k ≠ 0 by omega, ↓reduceIte]
        rw [eval_mul, eval_C, eval_finset_sum']
        have hbin : ∀ h ∈ k.divisors,
            (binomPoly ((1 + X) * C ((k / h : ℕ) : ℚ) - 1) (k / h - 1)).eval 0 = 1 := by
          intro h hh
          have hm : 1 ≤ k / h :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hh))
              (Nat.pos_of_mem_divisors hh)
          unfold binomPoly; rw [eval_mul, eval_C, eval_finset_prod']
          have hpr : ∏ j ∈ range (k / h - 1),
              eval 0 ((1 + X) * C ((k / h : ℕ) : ℚ) - 1 - C (j : ℚ)) =
              ((k / h - 1).factorial : ℚ) := by
            have hnat : ∏ j ∈ range (k / h - 1), (k / h - 1 - j) = (k / h - 1).factorial := by
              set n := k / h - 1
              induction n with
              | zero => simp
              | succ r ihr =>
                rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
                simp only [Nat.reduceSubDiff]
                rw [ihr, mul_comm]
            rw [← hnat, Nat.cast_prod]
            apply prod_congr rfl; intro j hj; rw [mem_range] at hj
            simp only [eval_sub, eval_mul, eval_add, eval_one, eval_X, eval_C, add_zero, one_mul]
            have h' : ((k / h - 1 - j + j + 1 : ℕ) : ℚ) = ((k / h : ℕ) : ℚ) := by
              exact_mod_cast (show k / h - 1 - j + j + 1 = k / h by omega)
            push_cast at h'; linarith
          rw [hpr, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
        have hsum_phi : ∑ h ∈ k.divisors, eval 0 (C (h.totient : ℚ) *
            binomPoly ((1 + X) * C ((k / h : ℕ) : ℚ) - 1) (k / h - 1)) = (k : ℚ) := by
          calc ∑ h ∈ k.divisors, _
              = ∑ h ∈ k.divisors, (h.totient : ℚ) := sum_congr rfl fun h hh => by
                  rw [eval_mul, eval_C, hbin h hh, mul_one]
            _ = (k : ℚ) := by exact_mod_cast Nat.sum_totient k
        rw [hsum_phi]; push_cast; field_simp [hkne]
      have hrhs : ∑ k ∈ Icc 1 (d' + 1), eval 0 (C (k : ℚ) * KPoly k * FPoly (d' + 1 - k)) =
          ((d' + 1 : ℕ) : ℚ) := by
        calc ∑ k ∈ Icc 1 (d' + 1), _
            = ∑ _k ∈ Icc 1 (d' + 1), (1 : ℚ) := sum_congr rfl fun k hk => by
                rw [mem_Icc] at hk
                rw [eval_mul, eval_mul, eval_C, hK0 k hk.1, ih (d' + 1 - k) (by omega), one_mul]
          _ = ((d' + 1 : ℕ) : ℚ) := by simp
      rw [hrhs] at hode
      have hne : ((d' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact mul_left_cancel₀ hne (by linarith)

/-- Exact constant coordinate `a_{d,0} = 1` for all `d ≥ 1` (used in `NonVacuityStatement`). -/
theorem a_coeff_zero (d : ℕ) : a_coeff d 0 = 1 := by
  unfold a_coeff C_coeff
  rw [range_one, sum_singleton, Nat.sub_zero, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, mul_one, mul_one, one_mul, coeff_zero_eq_eval_zero]
  exact FPoly_eval_zero d

end Permutahedra132213.FiniteCert
