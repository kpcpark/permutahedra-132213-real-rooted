import Permutahedra132213.PermutahedraLowerTailAndBook

/-!
# Permutahedra Zone 1 Positivity (`d ≥ 165`) & Top Coordinate `a_{d, d-1} > 0` (`d ≥ 3`)

Proves Uniform Zone 1 positivity (`t₁ = 3/2`, `d ≥ 165`) via exponential splitting of the
reversed coordinate polynomial `ℛ_d(z)` and our `𝔓_n` pointwise convolution-dominance lemma
(`PermutahedraBookBase.PKernel_conv_dominance`), together with `a_{d, d-1} > 0` for all
`d ≥ 3` (`MainTheorem3Statement` clause 4).
-/

namespace Permutahedra132213.LowerTailAndBook

open Polynomial Finset BigOperators

/-! ### 1. Positive/Negative Part Splitting of `(X - 1)^k` and `DomPoly` Algebra -/

mutual
/-- Even-parity (positive) part of `(X - 1)^k`. -/
noncomputable def posPartPow : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 => X * posPartPow k + negPartPow k
/-- Odd-parity (negative) part of `(X - 1)^k`. -/
noncomputable def negPartPow : ℕ → Polynomial ℚ
  | 0 => 0
  | k + 1 => X * negPartPow k + posPartPow k
end

lemma posPartPow_sub_negPartPow : ∀ k, posPartPow k - negPartPow k = (X - 1) ^ k
  | 0 => by simp [posPartPow, negPartPow]
  | k + 1 => by rw [posPartPow, negPartPow, pow_succ', ← posPartPow_sub_negPartPow k]; ring

lemma posPartPow_add_negPartPow : ∀ k, posPartPow k + negPartPow k = (X + 1) ^ k
  | 0 => by simp [posPartPow, negPartPow]
  | k + 1 => by rw [posPartPow, negPartPow, pow_succ', ← posPartPow_add_negPartPow k]; ring

lemma posNegPartPow_nonneg : ∀ k j, 0 ≤ (posPartPow k).coeff j ∧ 0 ≤ (negPartPow k).coeff j
  | 0, j => by simp [posPartPow, negPartPow, coeff_one]; split_ifs <;> norm_num
  | k + 1, j => by
    have h := posNegPartPow_nonneg k
    rw [posPartPow, negPartPow, coeff_add, coeff_add]
    rcases j with _ | j'
    · simp only [coeff_X_mul_zero, zero_add]; exact ⟨(h 0).2, (h 0).1⟩
    · simp only [coeff_X_mul]
      exact ⟨add_nonneg (h j').1 (h (j' + 1)).2, add_nonneg (h j').2 (h (j' + 1)).1⟩

lemma posPartPow_eval (k : ℕ) (t : ℚ) :
    (posPartPow k).eval t = ((t + 1) ^ k + (t - 1) ^ k) / 2 := by
  have h1 := congrArg (eval t) (posPartPow_add_negPartPow k)
  have h2 := congrArg (eval t) (posPartPow_sub_negPartPow k)
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one] at h1 h2; linarith

lemma negPartPow_eval (k : ℕ) (t : ℚ) :
    (negPartPow k).eval t = ((t + 1) ^ k - (t - 1) ^ k) / 2 := by
  have h1 := congrArg (eval t) (posPartPow_add_negPartPow k)
  have h2 := congrArg (eval t) (posPartPow_sub_negPartPow k)
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one] at h1 h2; linarith

/-- Zone 1 ratio condition at `(d, m)` with threshold `t`. -/
def Zone1Rat (d m : ℕ) (t : ℚ) : Prop :=
  (if m = 0 then 0 else (PKernel d).coeff (m - 1)) ≤ t * (PKernel d).coeff m

/-- Nonnegative polynomial majorization closed under multiplication via `PBar_conv_dominance`. -/
inductive DomPoly (t : ℚ) : ℕ → Polynomial ℚ → ℚ → Prop where
  | zero {n : ℕ} : DomPoly t n 0 0
  | pbar {n a : ℕ} (ha : a ≤ n) : DomPoly t n (PBar a) (cBar a)
  | nonneg_mul {n : ℕ} {Q P : Polynomial ℚ} {w : ℚ}
      (hQ : ∀ k, 0 ≤ Q.coeff k) (hP : DomPoly t n P w) :
      DomPoly t n (Q * P) (Q.eval t * w)
  | add {n : ℕ} {P₁ P₂ : Polynomial ℚ} {w₁ w₂ : ℚ}
      (h₁ : DomPoly t n P₁ w₁) (h₂ : DomPoly t n P₂ w₂) :
      DomPoly t n (P₁ + P₂) (w₁ + w₂)
  | le_coeff {n : ℕ} {P' P : Polynomial ℚ} {w : ℚ}
      (hle : ∀ k, P'.coeff k ≤ P.coeff k) (hP : DomPoly t n P w) :
      DomPoly t n P' w
  | mono_w {n : ℕ} {P : Polynomial ℚ} {w w' : ℚ}
      (hw : w ≤ w') (hP : DomPoly t n P w) :
      DomPoly t n P w'

lemma DomPoly.smul {t : ℚ} {n : ℕ} {c : ℚ} {P : Polynomial ℚ} {w : ℚ}
    (hc : 0 ≤ c) (hP : DomPoly t n P w) : DomPoly t n (C c * P) (c * w) := by
  simpa [eval_C] using
    DomPoly.nonneg_mul (Q := C c) (fun k => by rw [coeff_C]; split_ifs <;> linarith) hP

lemma DomPoly.of_nonneg {t : ℚ} {n : ℕ} {Q : Polynomial ℚ} (hQ : ∀ k, 0 ≤ Q.coeff k) :
    DomPoly t n Q (Q.eval t) := by
  simpa [PBar, cBar] using DomPoly.nonneg_mul hQ (DomPoly.pbar (t := t) (n := n) (Nat.zero_le n))

lemma DomPoly.sum {ι : Type*} {t : ℚ} {n : ℕ} (s : Finset ι)
    {P : ι → Polynomial ℚ} {w : ι → ℚ} (h : ∀ i ∈ s, DomPoly t n (P i) (w i)) :
    DomPoly t n (∑ i ∈ s, P i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [DomPoly.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact DomPoly.add (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma DomPoly.w_nonneg {t : ℚ} (ht : 0 ≤ t) {n : ℕ} {P : Polynomial ℚ} {w : ℚ}
    (h : DomPoly t n P w) : 0 ≤ w := by
  induction h with
  | zero => norm_num
  | pbar _ => exact le_of_lt (cBar_pos _)
  | @nonneg_mul Q _ _ hQ _ ih =>
    have hQe : 0 ≤ Q.eval t := by
      rw [Polynomial.eval_eq_sum_range]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hQ k) (pow_nonneg ht k)
    exact mul_nonneg hQe ih
  | add _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
  | le_coeff _ _ ih => exact ih
  | mono_w hw _ ih => exact le_trans ih hw

private lemma coeff_mul_le_of_nonneg_left {Q P₁ P₂ : Polynomial ℚ}
    (hQ : ∀ k, 0 ≤ Q.coeff k) (hP : ∀ k, P₁.coeff k ≤ P₂.coeff k) (m : ℕ) :
    (Q * P₁).coeff m ≤ (Q * P₂).coeff m := by
  rw [coeff_mul, coeff_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hP x.2) (hQ x.1)

private lemma DomPoly.mul_pbar {t : ℚ} (_ht : 0 ≤ t) {n₁ n₂ a : ℕ} (ha : a ≤ n₂)
    {P₁ : Polynomial ℚ} {w₁ : ℚ} (h₁ : DomPoly t n₁ P₁ w₁) :
    DomPoly t (n₁ + n₂) (P₁ * PBar a) (w₁ * cBar a) := by
  induction h₁ with
  | zero => rw [zero_mul, zero_mul]; exact DomPoly.zero
  | @pbar b hb =>
    have hc : 0 ≤ cBar b * cBar a / cBar (b + a) :=
      div_nonneg (mul_nonneg (le_of_lt (cBar_pos b)) (le_of_lt (cBar_pos a))) (le_of_lt (cBar_pos _))
    refine DomPoly.le_coeff (P := C (cBar b * cBar a / cBar (b + a)) * PBar (b + a))
      (fun k => by rw [coeff_C_mul]; exact PBar_conv_dominance b a k) ?_
    have hsm := DomPoly.smul hc (DomPoly.pbar (t := t) (n := n₁ + n₂) (a := b + a) (by omega))
    rwa [div_mul_cancel₀ _ (ne_of_gt (cBar_pos _))] at hsm
  | nonneg_mul hQ _ ih => rw [mul_assoc, mul_assoc]; exact DomPoly.nonneg_mul hQ ih
  | add _ _ ih₁ ih₂ => rw [add_mul, add_mul]; exact DomPoly.add ih₁ ih₂
  | le_coeff hle _ ih =>
    refine DomPoly.le_coeff (fun k => ?_) ih
    rw [mul_comm _ (PBar a), mul_comm _ (PBar a)]
    exact coeff_mul_le_of_nonneg_left (PBar_coeff_nonneg a) hle k
  | mono_w hw _ ih =>
    exact DomPoly.mono_w (mul_le_mul_of_nonneg_right hw (le_of_lt (cBar_pos a))) ih

lemma DomPoly.mul {t : ℚ} (ht : 0 ≤ t) {n₁ n₂ : ℕ} {P₁ P₂ : Polynomial ℚ} {w₁ w₂ : ℚ}
    (hP₁_nn : ∀ k, 0 ≤ P₁.coeff k) (h₁ : DomPoly t n₁ P₁ w₁) (h₂ : DomPoly t n₂ P₂ w₂) :
    DomPoly t (n₁ + n₂) (P₁ * P₂) (w₁ * w₂) := by
  induction h₂ with
  | zero => rw [mul_zero, mul_zero]; exact DomPoly.zero
  | pbar ha => exact h₁.mul_pbar ht ha
  | @nonneg_mul Q P w hQ _ ih =>
    rw [show P₁ * (Q * P) = Q * (P₁ * P) by ring,
        show w₁ * (Q.eval t * w) = Q.eval t * (w₁ * w) by ring]
    exact DomPoly.nonneg_mul hQ ih
  | add _ _ ih₁ ih₂ => rw [mul_add, mul_add]; exact DomPoly.add ih₁ ih₂
  | le_coeff hle _ ih => exact DomPoly.le_coeff (coeff_mul_le_of_nonneg_left hP₁_nn hle) ih
  | mono_w hw _ ih => exact DomPoly.mono_w (mul_le_mul_of_nonneg_left hw (h₁.w_nonneg ht)) ih

lemma DomPoly.coeff_le {t : ℚ} (ht : 0 ≤ t) {n d m : ℕ} (hnd : n ≤ d) (hd : 1 ≤ d) (hm : m < d)
    (hrat : Zone1Rat d m t) {P : Polynomial ℚ} {w : ℚ} (h : DomPoly t n P w) :
    P.coeff m ≤ (w / cCentral d) * (PKernel d).coeff m := by
  have hcd : 0 < cCentral d := cCentral_pos hd
  induction h generalizing m with
  | zero => simp
  | pbar ha => exact PBar_mono_le hd (le_trans ha hnd) m
  | @nonneg_mul Q P w hQ hP ih =>
    have hpk_nn : 0 ≤ (PKernel d).coeff m := PKernel_coeff_nonneg d m
    have hstep : ∀ k ≤ m, P.coeff (m - k) ≤ t ^ k * ((w / cCentral d) * (PKernel d).coeff m) := by
      intro k hk
      have hrat_sub : Zone1Rat d (m - k) t := by
        unfold Zone1Rat
        by_cases h0 : m - k = 0
        · rw [ite_eq_left h0]; exact mul_nonneg ht (PKernel_coeff_nonneg d _)
        · rw [ite_eq_right h0]
          have hdec : ∀ j, 1 ≤ j → j ≤ m → (PKernel d).coeff (j - 1) ≤ t * (PKernel d).coeff j := by
            intro j hj1 hjm
            induction hdiff : m - j generalizing j with
            | zero =>
              have heq : j = m := by omega
              subst heq; rwa [Zone1Rat, ite_eq_right (by omega)] at hrat
            | succ r ihr =>
              have hn := ihr (j + 1) (by omega) (by omega) (by omega)
              rw [Nat.add_sub_cancel] at hn
              have hlc := PKernel_logConcave d j hj1
              have hpos := PKernel_coeff_pos hd (show j + 1 < d by omega)
              nlinarith [sq ((PKernel d).coeff j), mul_le_mul_of_nonneg_left hn (PKernel_coeff_nonneg d j)]
          exact hdec (m - k) (by omega) (by omega)
      calc P.coeff (m - k) ≤ (w / cCentral d) * (PKernel d).coeff (m - k) := ih (by omega) hrat_sub
        _ ≤ (w / cCentral d) * (t ^ k * (PKernel d).coeff m) :=
            mul_le_mul_of_nonneg_left (PKernel_coeff_ratio_pow_le hd hm ht hrat k hk)
              (div_nonneg (hP.w_nonneg ht) (le_of_lt hcd))
        _ = t ^ k * ((w / cCentral d) * (PKernel d).coeff m) := by ring
    have hmul : (Q * P).coeff m ≤ Q.eval t * ((w / cCentral d) * (PKernel d).coeff m) := by
      rw [coeff_mul]
      have hbij : ∑ x ∈ antidiagonal m, Q.coeff x.1 * P.coeff x.2 =
          ∑ k ∈ range (m + 1), Q.coeff k * P.coeff (m - k) :=
        sum_bij (fun x _ => x.1)
          (fun x hx => mem_range.2 (by rw [mem_antidiagonal] at hx; omega))
          (fun x₁ h₁ x₂ h₂ he => by rw [mem_antidiagonal] at h₁ h₂; exact Prod.ext he (by omega))
          (fun k hk => ⟨(k, m - k), mem_antidiagonal.2 (by rw [mem_range] at hk; omega), rfl⟩)
          (fun x hx => by rw [mem_antidiagonal] at hx; rw [show x.2 = m - x.1 by omega])
      rw [hbij]
      calc ∑ k ∈ range (m + 1), Q.coeff k * P.coeff (m - k)
          ≤ (∑ k ∈ range (m + 1), Q.coeff k * t ^ k) * ((w / cCentral d) * (PKernel d).coeff m) := by
            rw [sum_mul]; refine sum_le_sum fun k hk => ?_; rw [mem_range] at hk; rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hstep k (by omega)) (hQ k)
        _ ≤ Q.eval t * ((w / cCentral d) * (PKernel d).coeff m) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (div_nonneg (hP.w_nonneg ht) (le_of_lt hcd)) hpk_nn)
            rw [Polynomial.eval_eq_sum_range' (n := max (m + 1) (Q.natDegree + 1)) (by omega)]
            exact sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2 (by rw [mem_range] at hk; omega))
              (fun k _ _ => mul_nonneg (hQ k) (pow_nonneg ht k))
    linarith [show Q.eval t * w / cCentral d * (PKernel d).coeff m =
      Q.eval t * ((w / cCentral d) * (PKernel d).coeff m) by ring]
  | add _ _ ih₁ ih₂ => rw [coeff_add, add_div, add_mul]; exact add_le_add (ih₁ hm hrat) (ih₂ hm hrat)
  | le_coeff hle _ ih => exact le_trans (hle m) (ih hm hrat)
  | mono_w hw _ ih =>
    exact le_trans (ih hm hrat) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw (le_of_lt hcd)) (PKernel_coeff_nonneg d m))

/-- Signed majorization `P = Pp - Pn` with `Pp, Pn ≥ 0` and `wn ≤ wp` (so `wn ≤ wsum / 2`). -/
def SDomPoly (t : ℚ) (n : ℕ) (P : Polynomial ℚ) (wsum : ℚ) : Prop :=
  ∃ (Pp Pn : Polynomial ℚ) (wp wn : ℚ),
    P = Pp - Pn ∧ (∀ k, 0 ≤ Pp.coeff k) ∧ (∀ k, 0 ≤ Pn.coeff k) ∧
    DomPoly t n Pp wp ∧ DomPoly t n Pn wn ∧ wn ≤ wp ∧ wp + wn ≤ wsum

lemma SDomPoly.zero {t : ℚ} {n : ℕ} : SDomPoly t n 0 0 :=
  ⟨0, 0, 0, 0, by ring, fun _ => by simp, fun _ => by simp, DomPoly.zero, DomPoly.zero, le_refl _, by norm_num⟩

lemma SDomPoly.of_nonneg_dom {t : ℚ} (ht : 0 ≤ t) {n : ℕ} {P : Polynomial ℚ} {w : ℚ}
    (hnn : ∀ k, 0 ≤ P.coeff k) (h : DomPoly t n P w) : SDomPoly t n P w :=
  ⟨P, 0, w, 0, by ring, hnn, fun _ => by simp, h, DomPoly.zero, h.w_nonneg ht, by linarith⟩

lemma SDomPoly.add {t : ℚ} {n : ℕ} {P₁ P₂ : Polynomial ℚ} {w₁ w₂ : ℚ}
    (h₁ : SDomPoly t n P₁ w₁) (h₂ : SDomPoly t n P₂ w₂) :
    SDomPoly t n (P₁ + P₂) (w₁ + w₂) := by
  rcases h₁ with ⟨Pp₁, Pn₁, wp₁, wn₁, rfl, h1p, h1n, hd1p, hd1n, hle1, hs1⟩
  rcases h₂ with ⟨Pp₂, Pn₂, wp₂, wn₂, rfl, h2p, h2n, hd2p, hd2n, hle2, hs2⟩
  exact ⟨Pp₁ + Pp₂, Pn₁ + Pn₂, wp₁ + wp₂, wn₁ + wn₂, by ring,
    fun k => by rw [coeff_add]; exact add_nonneg (h1p k) (h2p k),
    fun k => by rw [coeff_add]; exact add_nonneg (h1n k) (h2n k),
    DomPoly.add hd1p hd2p, DomPoly.add hd1n hd2n, by linarith, by linarith⟩

lemma SDomPoly.smul {t : ℚ} {n : ℕ} {c : ℚ} {P : Polynomial ℚ} {w : ℚ}
    (hc : 0 ≤ c) (h : SDomPoly t n P w) : SDomPoly t n (C c * P) (c * w) := by
  rcases h with ⟨Pp, Pn, wp, wn, rfl, hp, hn, hdp, hdn, hle, hs⟩
  exact ⟨C c * Pp, C c * Pn, c * wp, c * wn, by ring,
    fun k => by rw [coeff_C_mul]; exact mul_nonneg hc (hp k),
    fun k => by rw [coeff_C_mul]; exact mul_nonneg hc (hn k),
    hdp.smul hc, hdn.smul hc, mul_le_mul_of_nonneg_left hle hc, by nlinarith⟩

lemma SDomPoly.sum {ι : Type*} {t : ℚ} {n : ℕ} (s : Finset ι)
    {P : ι → Polynomial ℚ} {w : ι → ℚ} (h : ∀ i ∈ s, SDomPoly t n (P i) (w i)) :
    SDomPoly t n (∑ i ∈ s, P i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SDomPoly.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact SDomPoly.add (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma SDomPoly.mul {t : ℚ} (ht : 0 ≤ t) {n₁ n₂ : ℕ} {P₁ P₂ : Polynomial ℚ} {w₁ w₂ : ℚ}
    (h₁ : SDomPoly t n₁ P₁ w₁) (h₂ : SDomPoly t n₂ P₂ w₂) :
    SDomPoly t (n₁ + n₂) (P₁ * P₂) (w₁ * w₂) := by
  rcases h₁ with ⟨Pp₁, Pn₁, wp₁, wn₁, rfl, h1p, h1n, hd1p, hd1n, hle1, hs1⟩
  rcases h₂ with ⟨Pp₂, Pn₂, wp₂, wn₂, rfl, h2p, h2n, hd2p, hd2n, hle2, hs2⟩
  refine ⟨Pp₁ * Pp₂ + Pn₁ * Pn₂, Pp₁ * Pn₂ + Pn₁ * Pp₂,
    wp₁ * wp₂ + wn₁ * wn₂, wp₁ * wn₂ + wn₁ * wp₂, by ring,
    fun k => by rw [coeff_add]; exact add_nonneg (coeff_mul_nonneg_q h1p h2p k) (coeff_mul_nonneg_q h1n h2n k),
    fun k => by rw [coeff_add]; exact add_nonneg (coeff_mul_nonneg_q h1p h2n k) (coeff_mul_nonneg_q h1n h2p k),
    DomPoly.add (hd1p.mul ht h1p hd2p) (hd1n.mul ht h1n hd2n),
    DomPoly.add (hd1p.mul ht h1p hd2n) (hd1n.mul ht h1n hd2p),
    by nlinarith, ?_⟩
  have hnn1 : 0 ≤ wp₁ + wn₁ := add_nonneg (hd1p.w_nonneg ht) (hd1n.w_nonneg ht)
  have hnn2 : 0 ≤ wp₂ + wn₂ := add_nonneg (hd2p.w_nonneg ht) (hd2n.w_nonneg ht)
  nlinarith

lemma SDomPoly.x_sub_one_pow {t : ℚ} (ht : 1 ≤ t) (k : ℕ) :
    SDomPoly t 0 ((X - 1) ^ k) ((t + 1) ^ k) :=
  ⟨posPartPow k, negPartPow k, (posPartPow k).eval t, (negPartPow k).eval t,
    (posPartPow_sub_negPartPow k).symm,
    fun j => (posNegPartPow_nonneg k j).1, fun j => (posNegPartPow_nonneg k j).2,
    DomPoly.of_nonneg fun j => (posNegPartPow_nonneg k j).1,
    DomPoly.of_nonneg fun j => (posNegPartPow_nonneg k j).2,
    by rw [posPartPow_eval, negPartPow_eval]; linarith [pow_nonneg (show 0 ≤ t - 1 by linarith) k],
    by rw [posPartPow_eval, negPartPow_eval]; ring_nf; exact le_refl _⟩

lemma SDomPoly.neg_coeff_le {t : ℚ} (ht : 0 ≤ t) {n d m : ℕ} (hnd : n ≤ d) (hd : 1 ≤ d) (hm : m < d)
    (hrat : Zone1Rat d m t) {P : Polynomial ℚ} {wsum : ℚ} (h : SDomPoly t n P wsum) :
    -P.coeff m ≤ (wsum / (2 * cCentral d)) * (PKernel d).coeff m := by
  rcases h with ⟨Pp, Pn, wp, wn, rfl, hp, _, _, hdn, hle, hs⟩
  rw [coeff_sub]
  have h1 : Pn.coeff m ≤ (wn / cCentral d) * (PKernel d).coeff m := hdn.coeff_le ht hnd hd hm hrat
  have h3 : wn / cCentral d ≤ wsum / (2 * cCentral d) := by
    rw [show wsum / (2 * cCentral d) = (wsum / 2) / cCentral d by ring]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (cCentral_pos hd))
  linarith [hp m, mul_le_mul_of_nonneg_right h3 (PKernel_coeff_nonneg d m)]

/-! ### 2. Normalized Reversed Exponential Splitting -/

/-- `r`-fold Cauchy power `[u^d] (∑_{n≥1} v(n) u^n)^r` over any commutative semiring. -/
def cPow {R : Type*} [CommSemiring R] (v : ℕ → R) : ℕ → ℕ → R
  | 0, d => if d = 0 then 1 else 0
  | r + 1, d => ∑ k ∈ Icc 1 d, v k * cPow v r (d - k)

lemma cPow_zero_of_lt {R : Type*} [CommSemiring R] (v : ℕ → R) :
    ∀ {r d : ℕ}, d < r → cPow v r d = 0
  | 0, _, h => by omega
  | r + 1, d, h => by
    unfold cPow; refine sum_eq_zero fun k hk => ?_; rw [mem_Icc] at hk
    rw [cPow_zero_of_lt v (by omega), mul_zero]

lemma cPow_scale {R : Type*} [CommSemiring R] (v : ℕ → R) (c : R) :
    ∀ r d, cPow (fun k => c * v k) r d = c ^ r * cPow v r d
  | 0, d => by simp [cPow]
  | r + 1, d => by
    unfold cPow; rw [pow_succ', mul_sum]
    refine sum_congr rfl fun k _ => ?_; rw [cPow_scale v c r (d - k)]; ring

lemma cPow_euler_deriv {R : Type*} [CommSemiring R] (v : ℕ → R) :
    ∀ (r d : ℕ), (d : R) * cPow v (r + 1) d = ((r + 1 : ℕ) : R) * ∑ k ∈ Icc 1 d, (k : R) * v k * cPow v r (d - k)
  | 0, d => by
    by_cases hd : d = 0
    · subst hd; simp [cPow]
    · have h1 : cPow v 1 d = v d := by
        rw [cPow, sum_eq_single d]
        · simp [cPow]
        · intro k hk hne; rw [mem_Icc] at hk; simp [cPow, show d - k ≠ 0 by omega]
        · intro h; exact absurd (mem_Icc.2 ⟨by omega, le_refl d⟩) h
      have h2 : ∑ k ∈ Icc 1 d, (k : R) * v k * cPow v 0 (d - k) = (d : R) * v d := by
        rw [sum_eq_single d]
        · simp [cPow]
        · intro k hk hne; rw [mem_Icc] at hk; simp [cPow, show d - k ≠ 0 by omega]
        · intro h; exact absurd (mem_Icc.2 ⟨by omega, le_refl d⟩) h
      rw [h1, h2]; simp
  | r + 1, d => by
    have hsplit : (d : R) * cPow v (r + 2) d =
        (∑ k ∈ Icc 1 d, (k : R) * v k * cPow v (r + 1) (d - k)) +
        ∑ k ∈ Icc 1 d, v k * (((d - k : ℕ) : R) * cPow v (r + 1) (d - k)) := by
      rw [cPow, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_; rw [mem_Icc] at hk
      have hdk : (d : R) = (k : R) + ((d - k : ℕ) : R) := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' hk.2]
      rw [hdk]; ring
    rw [hsplit]
    have h2 : ∑ k ∈ Icc 1 d, v k * (((d - k : ℕ) : R) * cPow v (r + 1) (d - k)) =
        ((r + 1 : ℕ) : R) * ∑ j ∈ Icc 1 d, (j : R) * v j * cPow v (r + 1) (d - j) := by
      have hsub : ∀ k ∈ Icc 1 d, v k * (((d - k : ℕ) : R) * cPow v (r + 1) (d - k)) =
          ((r + 1 : ℕ) : R) * ∑ j ∈ Icc 1 (d - k), (j : R) * v j * (v k * cPow v r (d - k - j)) := fun k _ => by
        rw [cPow_euler_deriv v r (d - k), ← mul_assoc, mul_comm (v k), mul_assoc, mul_sum]
        congr 1; exact sum_congr rfl fun j _ => by ring
      rw [sum_congr rfl hsub, ← mul_sum]; congr 1
      have hswap : ∑ k ∈ Icc 1 d, ∑ j ∈ Icc 1 (d - k), (j : R) * v j * (v k * cPow v r (d - k - j)) =
          ∑ j ∈ Icc 1 d, ∑ k ∈ Icc 1 (d - j), (j : R) * v j * (v k * cPow v r (d - j - k)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        exact sum_bij (fun p _ => ⟨p.2, p.1⟩)
          (fun p hp => by simp only [mem_sigma, mem_Icc] at hp ⊢; omega)
          (fun p₁ _ p₂ _ he => by
            cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at he
            obtain ⟨h1, h2⟩ := he; subst h1; rw [eq_of_heq h2])
          (fun q hq => ⟨⟨q.2, q.1⟩, by simp only [mem_sigma, mem_Icc] at hq ⊢; omega, rfl⟩)
          (fun p _ => by simp only [show d - p.1 - p.2 = d - p.2 - p.1 by omega])
      rw [hswap]; refine sum_congr rfl fun j _ => ?_; rw [← mul_sum]; rfl
    rw [h2]; push_cast; ring

lemma expRec_eq_sum_cPow (v : ℕ → ℝ) (d : ℕ) :
    expRec v d = ∑ r ∈ range (d + 1), (Nat.factorial r : ℝ)⁻¹ * cPow v r d := by
  refine (expRec_eq_of_ode (v := v) (h := fun n => ∑ r ∈ range (n + 1), (Nat.factorial r : ℝ)⁻¹ * cPow v r n)
    (by simp [cPow]) (fun n hn => ?_) d).symm
  rw [mul_sum]
  have h0 : ∑ r ∈ range (n + 1), (n : ℝ) * ((Nat.factorial r : ℝ)⁻¹ * cPow v r n) =
      ∑ r ∈ range n, (n : ℝ) * ((Nat.factorial (r + 1) : ℝ)⁻¹ * cPow v (r + 1) n) := by
    rw [sum_range_succ']; simp [cPow, show n ≠ 0 by omega]
  rw [h0]
  have h1 : ∀ r ∈ range n, (n : ℝ) * ((Nat.factorial (r + 1) : ℝ)⁻¹ * cPow v (r + 1) n) =
      (Nat.factorial r : ℝ)⁻¹ * ∑ k ∈ Icc 1 n, (k : ℝ) * v k * cPow v r (n - k) := fun r _ => by
    rw [show (n : ℝ) * ((Nat.factorial (r + 1) : ℝ)⁻¹ * cPow v (r + 1) n) =
        (Nat.factorial (r + 1) : ℝ)⁻¹ * ((n : ℝ) * cPow v (r + 1) n) by ring,
        cPow_euler_deriv v r n, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hr0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast; field_simp [hr0]
  rw [sum_congr rfl h1]
  calc ∑ r ∈ range n, (Nat.factorial r : ℝ)⁻¹ * ∑ k ∈ Icc 1 n, (k : ℝ) * v k * cPow v r (n - k)
      = ∑ r ∈ range n, ∑ k ∈ Icc 1 n, (k : ℝ) * v k * ((Nat.factorial r : ℝ)⁻¹ * cPow v r (n - k)) :=
        sum_congr rfl fun r _ => by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ Icc 1 n, ∑ r ∈ range n, (k : ℝ) * v k * ((Nat.factorial r : ℝ)⁻¹ * cPow v r (n - k)) := sum_comm
    _ = ∑ k ∈ Icc 1 n, (k : ℝ) * v k * ∑ r ∈ range (n - k + 1), (Nat.factorial r : ℝ)⁻¹ * cPow v r (n - k) := by
        refine sum_congr rfl fun k hk => ?_; rw [mem_Icc] at hk; rw [← mul_sum]; congr 1
        refine (sum_subset (fun r hr => mem_range.2 (by rw [mem_range] at hr; omega)) fun r hr hnr => ?_).symm
        rw [mem_range] at hr hnr; rw [cPow_zero_of_lt v (by omega), mul_zero]

/-- Normalized `j_n(z) = 4^{-n} J_n(z)` and `r_d(z) = 4^{-d} ℛ_d(z)`. -/
noncomputable def jNorm (n : ℕ) : Polynomial ℚ := C ((4 : ℚ)⁻¹ ^ n) * JPoly n
noncomputable def rNorm (d : ℕ) : Polynomial ℚ := C ((4 : ℚ)⁻¹ ^ d) * RPoly d

lemma rNorm_eq_sum_cPow {d : ℕ} (hd : 1 ≤ d) :
    rNorm d = ∑ r ∈ Icc 1 d, C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) * cPow jNorm r d := by
  let g : ℕ → Polynomial ℚ := fun n => if n = 0 then 1 else (X - 1) * rNorm n
  let h : ℕ → Polynomial ℚ := fun n =>
    ∑ r ∈ range (n + 1), C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ r * cPow jNorm r n
  have hgh : ∀ n, g n = h n := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [g, h, cPow]
      · have hg_ode : C (n : ℚ) * g n = ∑ k ∈ Icc 1 n, C (k : ℚ) * ((X - 1) * jNorm k) * g (n - k) := by
          dsimp only [g]; rw [ite_eq_right (by omega)]
          have hode := congrArg (fun P => C ((4 : ℚ)⁻¹ ^ n) * (X - 1) * P) (RPoly_ode hn)
          rw [show C ((4 : ℚ)⁻¹ ^ n) * (X - 1) * (C (n : ℚ) * RPoly n) = C (n : ℚ) * ((X - 1) * rNorm n) by
            unfold rNorm; ring] at hode
          rw [hode, show Icc 1 n = insert n (Ico 1 n) by ext x; simp only [mem_Icc, mem_insert, mem_Ico]; omega,
              sum_insert (by simp), Nat.sub_self, ite_eq_left rfl, mul_one, mul_add]
          congr 1; · unfold jNorm; ring
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun k hk => ?_; rw [mem_Ico] at hk
          rw [ite_eq_right (by omega : n - k ≠ 0)]; unfold jNorm rNorm
          rw [show (4 : ℚ)⁻¹ ^ n = (4 : ℚ)⁻¹ ^ k * (4 : ℚ)⁻¹ ^ (n - k) by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)], map_mul]; ring
        have hh_ode : C (n : ℚ) * h n = ∑ k ∈ Icc 1 n, C (k : ℚ) * ((X - 1) * jNorm k) * h (n - k) := by
          dsimp only [h]; rw [mul_sum]
          have h0 : ∑ r ∈ range (n + 1), C (n : ℚ) * (C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ r * cPow jNorm r n) =
              ∑ r ∈ range n, C (n : ℚ) * (C ((Nat.factorial (r + 1) : ℚ)⁻¹) * (X - 1) ^ (r + 1) * cPow jNorm (r + 1) n) := by
            rw [sum_range_succ']; rw [show cPow jNorm 0 n = 0 by simp [cPow, show n ≠ 0 by omega]]; simp
          rw [h0]
          have h1 : ∀ r ∈ range n, C (n : ℚ) * (C ((Nat.factorial (r + 1) : ℚ)⁻¹) * (X - 1) ^ (r + 1) * cPow jNorm (r + 1) n) =
              ∑ k ∈ Icc 1 n, C (k : ℚ) * ((X - 1) * jNorm k) * (C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ r * cPow jNorm r (n - k)) := by
            intro r _
            have hed := cPow_euler_deriv jNorm r n
            have heq_fac : ((r + 1 : ℕ) : Polynomial ℚ) * C ((Nat.factorial (r + 1) : ℚ)⁻¹) = C ((Nat.factorial r : ℚ)⁻¹) := by
              rw [← map_natCast C (r + 1), ← map_mul,
                  Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 (by omega))]
            calc C (n : ℚ) * (C ((Nat.factorial (r + 1) : ℚ)⁻¹) * (X - 1) ^ (r + 1) * cPow jNorm (r + 1) n)
                = C ((Nat.factorial (r + 1) : ℚ)⁻¹) * (X - 1) ^ (r + 1) * ((n : Polynomial ℚ) * cPow jNorm (r + 1) n) := by
                  simp only [map_natCast]; ring
              _ = (((r + 1 : ℕ) : Polynomial ℚ) * C ((Nat.factorial (r + 1) : ℚ)⁻¹)) * (X - 1) ^ (r + 1) *
                    ∑ k ∈ Icc 1 n, (k : Polynomial ℚ) * jNorm k * cPow jNorm r (n - k) := by rw [hed]; ring
              _ = C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r + 1) *
                    ∑ k ∈ Icc 1 n, C (k : ℚ) * jNorm k * cPow jNorm r (n - k) := by
                  rw [heq_fac]; simp only [map_natCast]
              _ = _ := by rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [pow_succ']; ring
          rw [sum_congr rfl h1, sum_comm]
          refine sum_congr rfl fun k hk => ?_; rw [mem_Icc] at hk; rw [← mul_sum]; congr 1
          refine (sum_subset (fun r hr => mem_range.2 (by rw [mem_range] at hr; omega)) fun r hr hnr => ?_).symm
          rw [mem_range] at hr hnr; rw [cPow_zero_of_lt jNorm (by omega), mul_zero]
        exact mul_left_cancel₀ (C_ne_zero.2 (Nat.cast_ne_zero.2 (ne_of_gt hn)))
          (by
            rw [hg_ode, hh_ode]
            refine sum_congr rfl fun k hk => ?_
            have hkm := mem_Icc.1 hk
            have hlt : n - k < n := Nat.sub_lt hn hkm.1
            rw [ih (n - k) hlt])
  have hx1 : (X - 1 : Polynomial ℚ) ≠ 0 := fun h => by
    have := congrArg (eval 2) h; simp only [eval_sub, eval_X, eval_one, eval_zero] at this; norm_num at this
  refine mul_left_cancel₀ hx1 ?_
  have hg := hgh d; dsimp only [g, h] at hg; rw [ite_eq_right (by omega)] at hg
  rw [hg, mul_sum, sum_range_succ', show cPow jNorm 0 d = 0 by simp [cPow, show d ≠ 0 by omega]]
  simp only [mul_zero, add_zero]
  refine sum_bij (fun r _ => r + 1)
    (fun r hr => mem_Icc.2 (by rw [mem_range] at hr; omega))
    (fun _ _ _ _ he => by omega)
    (fun r hr => ⟨r - 1, mem_range.2 (by rw [mem_Icc] at hr; omega), by rw [mem_Icc] at hr; omega⟩)
    (fun r _ => by rw [Nat.add_sub_cancel, pow_succ']; ring)

/-- Main part `j0_n`: full `j_n` for `1 ≤ n ≤ 4`, pure `4^{-n} 𝔓_n` for `n ≥ 5`. -/
noncomputable def j0Poly (n : ℕ) : Polynomial ℚ :=
  if n ≤ 4 then jNorm n else C ((4 : ℚ)⁻¹ ^ n) * PKernel n

/-- Divisor perturbation `e_n = j_n - j0_n` (`0` for `n ≤ 4`). -/
noncomputable def eNorm (n : ℕ) : Polynomial ℚ := jNorm n - j0Poly n

/-- Normalized scalar weight `c̄_n = c_n / 4^n`. -/
def cBar4 (n : ℕ) : ℚ := (4 : ℚ)⁻¹ ^ n * cCentral n

/-- Zone 1 weight `jw(n)` at `t₁ = 3/2`. -/
def jwQ (n : ℕ) : ℚ :=
  match n with
  | 0 => 0
  | 1 => 1 / 4
  | 2 => 5 / 64
  | 3 => 31 / 768
  | 4 => 245 / 8192
  | k => cBar4 k

/-- Zone 1 divisor error weight `em(n)` at `t₁ = 3/2`. -/
def emQ (n : ℕ) : ℚ :=
  if n ≤ 4 then 0
  else ∑ h ∈ n.divisors.erase 1,
    ((h.totient : ℚ) / ((h * h : ℕ) : ℚ)) * cBar4 (n / h) * (5 / 8 : ℚ) ^ (n - n / h)

lemma j0Poly_nonneg (n k : ℕ) : 0 ≤ (j0Poly n).coeff k := by
  unfold j0Poly jNorm
  split_ifs with h
  · rw [coeff_C_mul]; refine mul_nonneg (by positivity) ?_
    match n with
    | 0 => unfold JPoly; simp
    | 1 => rw [JPoly_one, coeff_one]; split_ifs <;> norm_num
    | 2 =>
      rw [JPoly_two, coeff_C_mul]; refine mul_nonneg (by norm_num) ?_
      rcases k with _ | _ | k <;> simp [coeff_one, coeff_X]
    | 3 =>
      rw [JPoly_three, coeff_C_mul]; refine mul_nonneg (by norm_num) ?_
      rcases k with _ | _ | _ | k <;> simp [coeff_X, coeff_X_pow]
    | 4 =>
      rw [JPoly_four, coeff_C_mul]; refine mul_nonneg (by norm_num) ?_
      rcases k with _ | _ | _ | _ | k <;> simp [coeff_X, coeff_X_pow]
  · rw [coeff_C_mul]; exact mul_nonneg (by positivity) (PKernel_coeff_nonneg n k)

lemma j0Poly_dom (n : ℕ) : DomPoly (3 / 2) n (j0Poly n) (jwQ n) := by
  unfold j0Poly jNorm
  split_ifs with h
  · match n with
    | 0 => unfold JPoly jwQ; simp [DomPoly.zero]
    | 1 =>
      rw [JPoly_one, mul_one, pow_one]; unfold jwQ
      simpa using DomPoly.of_nonneg (t := 3 / 2) (n := 1) (Q := C ((4 : ℚ)⁻¹))
        (fun k => by rw [coeff_C]; split_ifs <;> norm_num)
    | 2 =>
      have hnn := j0Poly_nonneg 2; unfold j0Poly jNorm at hnn; simp only [show (2 : ℕ) ≤ 4 by decide, ↓reduceIte] at hnn
      have hev : (C ((4 : ℚ)⁻¹ ^ 2) * JPoly 2).eval (3 / 2) = jwQ 2 := by rw [JPoly_two]; unfold jwQ; simp; norm_num
      rw [← hev]; exact DomPoly.of_nonneg hnn
    | 3 =>
      have hnn := j0Poly_nonneg 3; unfold j0Poly jNorm at hnn; simp only [show (3 : ℕ) ≤ 4 by decide, ↓reduceIte] at hnn
      have hev : (C ((4 : ℚ)⁻¹ ^ 3) * JPoly 3).eval (3 / 2) = jwQ 3 := by rw [JPoly_three]; unfold jwQ; simp; norm_num
      rw [← hev]; exact DomPoly.of_nonneg hnn
    | 4 =>
      have hnn := j0Poly_nonneg 4; unfold j0Poly jNorm at hnn; simp only [show (4 : ℕ) ≤ 4 by decide, ↓reduceIte] at hnn
      have hev : (C ((4 : ℚ)⁻¹ ^ 4) * JPoly 4).eval (3 / 2) = jwQ 4 := by rw [JPoly_four]; unfold jwQ; simp; norm_num
      rw [← hev]; exact DomPoly.of_nonneg hnn
  · have hn0 : n ≠ 0 := by omega
    have hjw : jwQ n = cBar4 n := by rcases n with _ | _ | _ | _ | _ | k <;> [omega; omega; omega; omega; omega; rfl]
    rw [hjw, cBar4, show PKernel n = PBar n by unfold PBar; simp [hn0],
        show cCentral n = cBar n by unfold cBar; simp [hn0]]
    exact (DomPoly.pbar (le_refl n)).smul (by positivity)

lemma eNorm_sdom (n : ℕ) : SDomPoly (3 / 2) n (eNorm n) (emQ n) := by
  unfold eNorm j0Poly jNorm emQ
  split_ifs with h
  · rw [sub_self]; exact SDomPoly.zero
  · have hn0 : n ≠ 0 := by omega
    have heq : C ((4 : ℚ)⁻¹ ^ n) * JPoly n - C ((4 : ℚ)⁻¹ ^ n) * PKernel n =
        ∑ d ∈ n.divisors.erase 1,
          C ((4 : ℚ)⁻¹ ^ n * ((d.totient : ℚ) / ((d * d : ℕ) : ℚ))) *
            ((X - 1) ^ (n - n / d) * PKernel (n / d)) := by
      unfold JPoly; rw [ite_eq_right hn0, ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.2 hn0)]
      simp only [Nat.totient_one, Nat.cast_one, mul_one, div_one, Nat.div_one, Nat.sub_self, pow_zero, one_mul, map_one]
      rw [mul_add, add_sub_cancel_left, mul_sum]
      exact sum_congr rfl fun d _ => by rw [map_mul]; ring
    rw [heq]; refine SDomPoly.sum _ fun d hd => ?_
    have hd_mem := (mem_erase.1 hd).2
    have hm_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd_mem)) (Nat.pos_of_mem_divisors hd_mem)
    have hm_le : n / d ≤ n := Nat.div_le_self n d
    have hpow : (4 : ℚ)⁻¹ ^ n = (4 : ℚ)⁻¹ ^ (n - n / d) * (4 : ℚ)⁻¹ ^ (n / d) := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    have h1 := SDomPoly.x_sub_one_pow (t := 3 / 2) (by norm_num) (n - n / d)
    have h2 : SDomPoly (3 / 2) n (PKernel (n / d)) (cCentral (n / d)) := by
      rw [show PKernel (n / d) = PBar (n / d) by unfold PBar; simp [show n / d ≠ 0 by omega],
          show cCentral (n / d) = cBar (n / d) by unfold cBar; simp [show n / d ≠ 0 by omega]]
      exact SDomPoly.of_nonneg_dom (by norm_num) (PBar_coeff_nonneg _) (DomPoly.pbar hm_le)
    have hmul := (h1.mul (by norm_num) h2).smul (c := (4 : ℚ)⁻¹ ^ n * ((d.totient : ℚ) / ((d * d : ℕ) : ℚ))) (by positivity)
    rw [zero_add] at hmul
    convert hmul using 1; unfold cBar4
    rw [hpow, show (3 / 2 : ℚ) + 1 = 5 / 2 by norm_num,
        show (5 / 8 : ℚ) = (4 : ℚ)⁻¹ * (5 / 2) by norm_num, mul_pow]; ring

lemma jNorm_sdom (n : ℕ) : SDomPoly (3 / 2) n (jNorm n) (jwQ n + emQ n) := by
  rw [show jNorm n = j0Poly n + eNorm n by unfold eNorm; ring]
  exact SDomPoly.add (SDomPoly.of_nonneg_dom (by norm_num) (j0Poly_nonneg n) (j0Poly_dom n)) (eNorm_sdom n)

lemma cPow_j0_dom : ∀ r d, (∀ k, 0 ≤ (cPow j0Poly r d).coeff k) ∧ DomPoly (3 / 2) d (cPow j0Poly r d) (cPow jwQ r d)
  | 0, d => by
    unfold cPow; split_ifs with h
    · subst h; exact ⟨fun k => by simp [coeff_one]; split_ifs <;> norm_num, by
        simpa [PBar, cBar] using DomPoly.pbar (t := 3 / 2) (n := 0) (le_refl 0)⟩
    · exact ⟨fun _ => by simp, DomPoly.zero⟩
  | r + 1, d => by
    unfold cPow; constructor
    · intro k; rw [coeff_finset_sum_q]
      exact sum_nonneg fun i _ => coeff_mul_nonneg_q (j0Poly_nonneg i) (cPow_j0_dom r (d - i)).1 k
    · refine DomPoly.sum _ fun i hi => ?_; rw [mem_Icc] at hi
      have hm := (j0Poly_dom i).mul (by norm_num) (j0Poly_nonneg i) (cPow_j0_dom r (d - i)).2
      rwa [Nat.add_sub_cancel' hi.2] at hm

lemma cPow_jNorm_sdom : ∀ r d, SDomPoly (3 / 2) d (cPow jNorm r d) (cPow (fun k => jwQ k + emQ k) r d)
  | 0, d => by
    unfold cPow; split_ifs with h
    · subst h; exact SDomPoly.of_nonneg_dom (by norm_num) (fun k => by simp [coeff_one]; split_ifs <;> norm_num)
        (by simpa [PBar, cBar] using DomPoly.pbar (t := 3 / 2) (n := 0) (le_refl 0))
    · exact SDomPoly.zero
  | r + 1, d => by
    unfold cPow; refine SDomPoly.sum _ fun i hi => ?_; rw [mem_Icc] at hi
    have hm := (jNorm_sdom i).mul (by norm_num) (cPow_jNorm_sdom r (d - i))
    rwa [Nat.add_sub_cancel' hi.2] at hm

lemma cPow_eDiff_sdom : ∀ r d,
    SDomPoly (3 / 2) d (cPow jNorm r d - cPow j0Poly r d)
      (cPow (fun k => jwQ k + emQ k) r d - cPow jwQ r d)
  | 0, d => by unfold cPow; split_ifs <;> (rw [sub_self, sub_self]; exact SDomPoly.zero)
  | r + 1, d => by
    unfold cPow; rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine SDomPoly.sum _ fun i hi => ?_; rw [mem_Icc] at hi
    rw [show jNorm i * cPow jNorm r (d - i) - j0Poly i * cPow j0Poly r (d - i) =
          j0Poly i * (cPow jNorm r (d - i) - cPow j0Poly r (d - i)) + eNorm i * cPow jNorm r (d - i) by unfold eNorm; ring,
        show (jwQ i + emQ i) * cPow (fun k => jwQ k + emQ k) r (d - i) - jwQ i * cPow jwQ r (d - i) =
          jwQ i * (cPow (fun k => jwQ k + emQ k) r (d - i) - cPow jwQ r (d - i)) +
            emQ i * cPow (fun k => jwQ k + emQ k) r (d - i) by ring]
    have h1 := (SDomPoly.of_nonneg_dom (by norm_num) (j0Poly_nonneg i) (j0Poly_dom i)).mul
      (by norm_num) (cPow_eDiff_sdom r (d - i))
    have h2 := (eNorm_sdom i).mul (by norm_num) (cPow_jNorm_sdom r (d - i))
    rw [Nat.add_sub_cancel' hi.2] at h1 h2; exact SDomPoly.add h1 h2

/-- Master algebraic lower bound for Uniform Zone 1 (`t₁ = 3/2`, `d ≥ 5`). -/
theorem zone1_algebraic_lower_bound {d m : ℕ} (hd : 5 ≤ d) (hm : m < d)
    (hrat : Zone1Rat d m (3 / 2)) :
    ((PKernel d).coeff m : ℝ) *
      (1 - ((1 / 5 : ℝ) * expRec (fun k => (5 / 2 : ℝ) * (jwQ k : ℝ)) d -
        expRec (fun k => (1 / 2 : ℝ) * (jwQ k : ℝ)) d +
        (1 / 5 : ℝ) * ∑ s ∈ Icc 5 d,
          expRec (fun k => (5 / 2 : ℝ) * (emQ k : ℝ)) s *
            expRec (fun k => (5 / 2 : ℝ) * (jwQ k : ℝ)) (d - s)) / (cBar4 d : ℝ)) ≤
      (a_coeff d (d - 1 - m) : ℝ) := by
  let vp : ℕ → ℝ := fun k => (5 / 2 : ℝ) * (jwQ k : ℝ)
  let vm : ℕ → ℝ := fun k => (1 / 2 : ℝ) * (jwQ k : ℝ)
  let ve : ℕ → ℝ := fun k => (5 / 2 : ℝ) * (emQ k : ℝ)
  change ((PKernel d).coeff m : ℝ) * (1 - ((1 / 5 : ℝ) * expRec vp d - expRec vm d +
    (1 / 5 : ℝ) * ∑ s ∈ Icc 5 d, expRec ve s * expRec vp (d - s)) / (cBar4 d : ℝ)) ≤ _
  have hr := rNorm_eq_sum_cPow (show 1 ≤ d by omega)
  rw [show Icc 1 d = insert 1 (Icc 2 d) by ext x; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp)] at hr
  have hc1_j : cPow jNorm 1 d = jNorm d := by
    rw [cPow, sum_eq_single d]
    · simp [cPow]
    · intro k hk hne; rw [mem_Icc] at hk; simp [cPow, show d - k ≠ 0 by omega]
    · intro h; exact absurd (mem_Icc.2 ⟨by omega, le_refl d⟩) h
  have hr_split : rNorm d - j0Poly d =
      eNorm d +
      (∑ r ∈ Icc 2 d, C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) * cPow j0Poly r d) +
      (∑ r ∈ Icc 2 d, C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) * (cPow jNorm r d - cPow j0Poly r d)) := by
    rw [hr, hc1_j, Nat.factorial_one, Nat.cast_one, inv_one, map_one, Nat.sub_self, pow_zero, one_mul, one_mul,
        add_assoc, ← sum_add_distrib]
    rw [show ∑ r ∈ Icc 2 d, (C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) * cPow j0Poly r d +
        C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) * (cPow jNorm r d - cPow j0Poly r d)) =
        ∑ r ∈ Icc 2 d, C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) * cPow jNorm r d from
      sum_congr rfl fun r _ => by ring]
    unfold eNorm; ring
  have hterm_j0 : -(∑ r ∈ Icc 2 d, C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) * cPow j0Poly r d).coeff m ≤
      ((∑ r ∈ Icc 2 d, (Nat.factorial r : ℚ)⁻¹ * (((5 / 2 : ℚ) ^ (r - 1) - (1 / 2 : ℚ) ^ (r - 1)) / 2) * cPow jwQ r d) /
        cCentral d) * (PKernel d).coeff m := by
    rw [coeff_finset_sum_q, ← sum_neg_distrib, sum_div, sum_mul]
    refine sum_le_sum fun r _ => ?_
    rw [← posPartPow_sub_negPartPow (r - 1), mul_sub, sub_mul, coeff_sub]
    have hp_nn : 0 ≤ (C ((Nat.factorial r : ℚ)⁻¹) * posPartPow (r - 1) * cPow j0Poly r d).coeff m := by
      rw [mul_assoc, coeff_C_mul]
      exact mul_nonneg (by positivity) (coeff_mul_nonneg_q (fun k => (posNegPartPow_nonneg _ k).1) (cPow_j0_dom r d).1 m)
    have hdom_n : DomPoly (3 / 2) d (C ((Nat.factorial r : ℚ)⁻¹) * negPartPow (r - 1) * cPow j0Poly r d)
        ((Nat.factorial r : ℚ)⁻¹ * (((5 / 2 : ℚ) ^ (r - 1) - (1 / 2 : ℚ) ^ (r - 1)) / 2) * cPow jwQ r d) := by
      rw [mul_assoc, mul_assoc]
      have h1 := DomPoly.nonneg_mul (fun k => (posNegPartPow_nonneg (r - 1) k).2) (cPow_j0_dom r d).2
      rw [negPartPow_eval, show (3 / 2 : ℚ) + 1 = 5 / 2 by norm_num, show (3 / 2 : ℚ) - 1 = 1 / 2 by norm_num] at h1
      exact h1.smul (by positivity)
    linarith [hdom_n.coeff_le (by norm_num) (le_refl d) (by omega) hm hrat]
  have hterm_e : -(eNorm d + ∑ r ∈ Icc 2 d, C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) *
      (cPow jNorm r d - cPow j0Poly r d)).coeff m ≤
      ((∑ r ∈ Icc 1 d, (Nat.factorial r : ℚ)⁻¹ * (5 / 2 : ℚ) ^ (r - 1) *
        (cPow (fun k => jwQ k + emQ k) r d - cPow jwQ r d)) / (2 * cCentral d)) * (PKernel d).coeff m := by
    have hs : SDomPoly (3 / 2) d
        (eNorm d + ∑ r ∈ Icc 2 d, C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) *
          (cPow jNorm r d - cPow j0Poly r d))
        (∑ r ∈ Icc 1 d, (Nat.factorial r : ℚ)⁻¹ * (5 / 2 : ℚ) ^ (r - 1) *
          (cPow (fun k => jwQ k + emQ k) r d - cPow jwQ r d)) := by
      rw [show Icc 1 d = insert 1 (Icc 2 d) by ext x; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp)]
      have hc1_s : cPow (fun k => jwQ k + emQ k) 1 d - cPow jwQ 1 d = emQ d := by
        have ha : ∀ f : ℕ → ℚ, cPow f 1 d = f d := fun f => by
          rw [cPow, sum_eq_single d]
          · simp [cPow]
          · intro k hk hne; rw [mem_Icc] at hk; simp [cPow, show d - k ≠ 0 by omega]
          · intro h; exact absurd (mem_Icc.2 ⟨by omega, le_refl d⟩) h
        rw [ha, ha]; ring
      rw [hc1_s, Nat.factorial_one, Nat.cast_one, inv_one, Nat.sub_self, pow_zero, one_mul, one_mul]
      refine SDomPoly.add (eNorm_sdom d) (SDomPoly.sum _ fun r _ => ?_)
      rw [mul_assoc]
      have h1 := (SDomPoly.x_sub_one_pow (t := 3 / 2) (by norm_num) (r - 1)).mul (by norm_num) (cPow_eDiff_sdom r d)
      rw [zero_add, show (3 / 2 : ℚ) + 1 = 5 / 2 by norm_num] at h1
      simpa [mul_assoc] using h1.smul (c := (Nat.factorial r : ℚ)⁻¹) (by positivity)
    exact hs.neg_coeff_le (by norm_num) (le_refl d) (by omega) hm hrat
  have hQ_cast : ∀ (f : ℕ → ℚ) (r n : ℕ), ((cPow f r n : ℚ) : ℝ) = cPow (fun k => (f k : ℝ)) r n := fun f r => by
    induction r with
    | zero => intro n; unfold cPow; split_ifs <;> simp
    | succ r ih => intro n; unfold cPow; push_cast; exact sum_congr rfl fun k _ => by rw [ih]
  have hsum_j0_eq : ((∑ r ∈ Icc 2 d, (Nat.factorial r : ℚ)⁻¹ *
      (((5 / 2 : ℚ) ^ (r - 1) - (1 / 2 : ℚ) ^ (r - 1)) / 2) * cPow jwQ r d : ℚ) : ℝ) =
      (1 / 5 : ℝ) * expRec vp d - expRec vm d := by
    rw [expRec_eq_sum_cPow vp d, expRec_eq_sum_cPow vm d, mul_sum, ← sum_sub_distrib]; push_cast
    rw [show range (d + 1) = insert 0 (insert 1 (Icc 2 d)) by ext x; simp only [mem_range, mem_insert, mem_Icc]; omega,
        sum_insert (by simp), sum_insert (by simp)]
    have h0 : cPow vp 0 d = 0 ∧ cPow vm 0 d = 0 := by simp [cPow, show d ≠ 0 by omega]
    have h1 : (1 / 5 : ℝ) * ((Nat.factorial 1 : ℝ)⁻¹ * cPow vp 1 d) - (Nat.factorial 1 : ℝ)⁻¹ * cPow vm 1 d = 0 := by
      dsimp only [vp, vm]; rw [cPow_scale, cPow_scale]; ring
    rw [h0.1, h0.2]; simp only [mul_zero, sub_self, zero_add, h1]
    refine sum_congr rfl fun r hr => ?_; rw [mem_Icc] at hr
    rw [hQ_cast]; dsimp only [vp, vm]; rw [cPow_scale, cPow_scale]
    rw [show (5 / 2 : ℝ) ^ r = (5 / 2) * (5 / 2) ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
        show (1 / 2 : ℝ) ^ r = (1 / 2) * (1 / 2) ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; ring
  have hsum_e_eq : ((∑ r ∈ Icc 1 d, (Nat.factorial r : ℚ)⁻¹ * (5 / 2 : ℚ) ^ (r - 1) *
      (cPow (fun k => jwQ k + emQ k) r d - cPow jwQ r d) : ℚ) : ℝ) / 2 =
      (1 / 5 : ℝ) * ∑ s ∈ Icc 5 d, expRec ve s * expRec vp (d - s) := by
    have hadd : expRec (fun k => vp k + ve k) d = ∑ s ∈ range (d + 1), expRec ve s * expRec vp (d - s) := by
      rw [show (fun k => vp k + ve k) = (fun k => ve k + vp k) by ext k; ring]
      exact expRec_add_eq_conv ve vp d
    have hve0 : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → expRec ve s = 0 := by
      intro s h1 h4
      have hode := expRec_succ ve (s - 1); rw [show s - 1 + 1 = s by omega] at hode
      have hsz : ∑ k ∈ Icc 1 s, (k : ℝ) * ve k * expRec ve (s - k) = 0 :=
        sum_eq_zero fun k hk => by
          rw [mem_Icc] at hk; dsimp only [ve]; unfold emQ; rw [ite_eq_left (by omega : k ≤ 4)]; simp
      rw [hsz] at hode; exact (mul_eq_zero.1 hode).resolve_left (Nat.cast_ne_zero.2 (by omega))
    have hconv : expRec (fun k => vp k + ve k) d - expRec vp d =
        ∑ s ∈ Icc 5 d, expRec ve s * expRec vp (d - s) := by
      rw [hadd, show range (d + 1) = insert 0 (Icc 1 4 ∪ Icc 5 d) by
            ext x; simp only [mem_range, mem_insert, mem_union, mem_Icc]; omega,
          sum_insert (by simp), Nat.sub_zero, expRec_zero, one_mul,
          sum_union (Finset.disjoint_left.2 fun x h₁ h₂ => by rw [mem_Icc] at h₁ h₂; omega)]
      rw [sum_eq_zero fun s hs => by rw [mem_Icc] at hs; rw [hve0 s hs.1 hs.2, zero_mul], zero_add]; ring
    rw [← hconv, expRec_eq_sum_cPow, expRec_eq_sum_cPow, ← sum_sub_distrib, mul_sum, Rat.cast_sum, sum_div]
    rw [show range (d + 1) = insert 0 (Icc 1 d) by ext x; simp only [mem_range, mem_Icc, mem_insert]; omega,
        sum_insert (by simp), show cPow (fun k => vp k + ve k) 0 d = 0 by simp [cPow, show d ≠ 0 by omega],
        show cPow vp 0 d = 0 by simp [cPow, show d ≠ 0 by omega]]
    simp only [mul_zero, sub_self, zero_add]; push_cast
    refine sum_congr rfl fun r hr => ?_; rw [mem_Icc] at hr
    rw [hQ_cast, hQ_cast]
    have hsc1 : cPow (fun k => vp k + ve k) r d = (5 / 2 : ℝ) ^ r * cPow (fun k => ((jwQ k + emQ k : ℚ) : ℝ)) r d := by
      rw [show (fun k => vp k + ve k) = fun k => (5 / 2 : ℝ) * ((jwQ k + emQ k : ℚ) : ℝ) by
        ext k; dsimp only [vp, ve]; push_cast; ring, cPow_scale]
    have hsc2 : cPow vp r d = (5 / 2 : ℝ) ^ r * cPow (fun k => (jwQ k : ℝ)) r d := cPow_scale _ _ _ _
    rw [hsc1, hsc2, show (5 / 2 : ℝ) ^ r = (5 / 2) * (5 / 2) ^ (r - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; ring
  have hcomb : -(((1 / 5 : ℝ) * expRec vp d - expRec vm d +
      (1 / 5 : ℝ) * ∑ s ∈ Icc 5 d, expRec ve s * expRec vp (d - s)) / (cCentral d : ℝ)) *
      ((PKernel d).coeff m : ℝ) ≤
      ((rNorm d).coeff m : ℝ) - ((j0Poly d).coeff m : ℝ) := by
    have hq := congrArg (fun P => P.coeff m) hr_split; rw [coeff_sub, coeff_add, coeff_add] at hq
    have hqR : ((rNorm d).coeff m : ℝ) - ((j0Poly d).coeff m : ℝ) =
        (((eNorm d + ∑ r ∈ Icc 2 d, C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) *
          (cPow jNorm r d - cPow j0Poly r d)).coeff m : ℚ) : ℝ) +
        (((∑ r ∈ Icc 2 d, C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) * cPow j0Poly r d).coeff m : ℚ) : ℝ) := by
      rw [coeff_add]; exact_mod_cast (by linarith : (rNorm d).coeff m - (j0Poly d).coeff m = _)
    have hjR : -(((∑ r ∈ Icc 2 d, C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) * cPow j0Poly r d).coeff m : ℚ) : ℝ) ≤
        ((1 / 5 : ℝ) * expRec vp d - expRec vm d) / (cCentral d : ℝ) * ((PKernel d).coeff m : ℝ) := by
      rw [← hsum_j0_eq]; exact_mod_cast hterm_j0
    have heR : -(((eNorm d + ∑ r ∈ Icc 2 d, C ((Nat.factorial r : ℚ)⁻¹) * (X - 1) ^ (r - 1) *
        (cPow jNorm r d - cPow j0Poly r d)).coeff m : ℚ) : ℝ) ≤
        ((1 / 5 : ℝ) * ∑ s ∈ Icc 5 d, expRec ve s * expRec vp (d - s)) / (cCentral d : ℝ) * ((PKernel d).coeff m : ℝ) := by
      rw [← hsum_e_eq, show ∀ a b : ℝ, a / 2 / b = a / (2 * b) by intros; ring]; exact_mod_cast hterm_e
    rw [hqR, add_div, neg_add, add_mul]; linarith
  have hr_cf : ((rNorm d).coeff m : ℝ) = (4 : ℝ)⁻¹ ^ d * (a_coeff d (d - 1 - m) : ℝ) := by
    unfold rNorm; rw [coeff_C_mul, RPoly_coeff, ite_eq_left hm]; push_cast; rfl
  have hj0_cf : ((j0Poly d).coeff m : ℝ) = (4 : ℝ)⁻¹ ^ d * ((PKernel d).coeff m : ℝ) := by
    unfold j0Poly; rw [ite_eq_right (by omega : ¬ d ≤ 4), coeff_C_mul]; push_cast; rfl
  rw [hr_cf, hj0_cf] at hcomb
  have hcb4 : (cBar4 d : ℝ) = (4 : ℝ)⁻¹ ^ d * (cCentral d : ℝ) := by unfold cBar4; push_cast; rfl
  have hcd0 : (0 : ℝ) < (cCentral d : ℝ) := by exact_mod_cast cCentral_pos (show 1 ≤ d by omega)
  have h4p : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
  have h4inv : (4 : ℝ) ^ d * (4 : ℝ)⁻¹ ^ d = 1 := by rw [← mul_pow]; norm_num
  have hm4 := mul_le_mul_of_nonneg_left hcomb (le_of_lt h4p)
  set S : ℝ := (1 / 5 : ℝ) * expRec vp d - expRec vm d +
    (1 / 5 : ℝ) * ∑ s ∈ Icc 5 d, expRec ve s * expRec vp (d - s)
  have hlhs : (4 : ℝ) ^ d * (-(S / (cCentral d : ℝ)) * ((PKernel d).coeff m : ℝ)) =
      -(S / (cBar4 d : ℝ)) * ((PKernel d).coeff m : ℝ) := by
    rw [hcb4]; field_simp [ne_of_gt hcd0, show (4 : ℝ)⁻¹ ^ d ≠ 0 by positivity]; linear_combination -S * ((PKernel d).coeff m : ℝ) * h4inv
  have hrhs : (4 : ℝ) ^ d * ((4 : ℝ)⁻¹ ^ d * (a_coeff d (d - 1 - m) : ℝ) - (4 : ℝ)⁻¹ ^ d * ((PKernel d).coeff m : ℝ)) =
      (a_coeff d (d - 1 - m) : ℝ) - ((PKernel d).coeff m : ℝ) := by
    linear_combination ((a_coeff d (d - 1 - m) : ℝ) - ((PKernel d).coeff m : ℝ)) * h4inv
  rw [hlhs, hrhs] at hm4; linarith

/-- Elementary central-binomial tail bound: `emQ n ≤ (1 / (4n)) * (√(5/8))^n`. -/
lemma emQ_le_ub {n : ℕ} (hn : 5 ≤ n) :
    (emQ n : ℝ) ≤ (1 / (4 * (n : ℝ))) * Real.sqrt (5 / 8) ^ n := by
  unfold emQ; rw [ite_eq_right (by omega : ¬ n ≤ 4), Rat.cast_sum]
  have hterm : ∀ h ∈ n.divisors.erase 1,
      ((((h.totient : ℚ) / ((h * h : ℕ) : ℚ)) * cBar4 (n / h) * (5 / 8 : ℚ) ^ (n - n / h) : ℚ) : ℝ) ≤
        (h.totient : ℝ) / (4 * (n : ℝ) ^ 2) * Real.sqrt (5 / 8) ^ n := by
    intro h hh
    have hh_ne := (mem_erase.1 hh).1; have hh_mem := (mem_erase.1 hh).2
    have hdvd := Nat.dvd_of_mem_divisors hh_mem
    have hh2 : 2 ≤ h := by have := Nat.pos_of_mem_divisors hh_mem; omega
    have hm1 : 1 ≤ n / h := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have h2m : 2 * (n / h) ≤ n := le_trans (Nat.mul_le_mul_right _ hh2) (Nat.mul_div_cancel' hdvd).le
    have hnm : n ≤ 2 * (n - n / h) := by omega
    unfold cBar4 cCentral; push_cast
    have hhm : (h : ℝ) * ((n / h : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
    have hcb := centralBinom_le_half_four_pow hm1
    have hpow : (5 / 8 : ℝ) ^ (n - n / h) ≤ Real.sqrt (5 / 8) ^ n := by
      rw [show (5 / 8 : ℝ) ^ (n - n / h) = Real.sqrt (5 / 8) ^ (2 * (n - n / h)) by
        rw [pow_mul, Real.sq_sqrt (by norm_num)]]
      exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) hnm
    have h4inv : (4 : ℝ)⁻¹ ^ (n / h) * (4 : ℝ) ^ (n / h) = 1 := by rw [← mul_pow]; norm_num
    have hpre : (h.totient : ℝ) / ((h : ℝ) * (h : ℝ)) *
        ((4 : ℝ)⁻¹ ^ (n / h) * ((Nat.choose (2 * (n / h)) (n / h) : ℝ) / (2 * ((n / h : ℕ) : ℝ) * ((n / h : ℕ) : ℝ)))) ≤
        (h.totient : ℝ) / (4 * (n : ℝ) ^ 2) := by
      have hsq : (h : ℝ) * (h : ℝ) * (2 * ((n / h : ℕ) : ℝ) * ((n / h : ℕ) : ℝ)) = 2 * (n : ℝ) ^ 2 := by
        linear_combination 2 * ((h : ℝ) * ((n / h : ℕ) : ℝ) + (n : ℝ)) * hhm
      have h1 : (4 : ℝ)⁻¹ ^ (n / h) * (Nat.choose (2 * (n / h)) (n / h) : ℝ) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hcb (pow_nonneg (show (0 : ℝ) ≤ (4 : ℝ)⁻¹ by norm_num) (n / h))
        linear_combination this + (1 / 2 : ℝ) * h4inv
      have hden : 0 < (h : ℝ) * (h : ℝ) * (2 * ((n / h : ℕ) : ℝ) * ((n / h : ℕ) : ℝ)) := by positivity
      calc (h.totient : ℝ) / ((h : ℝ) * (h : ℝ)) *
            ((4 : ℝ)⁻¹ ^ (n / h) * ((Nat.choose (2 * (n / h)) (n / h) : ℝ) / (2 * ((n / h : ℕ) : ℝ) * ((n / h : ℕ) : ℝ))))
          = (h.totient : ℝ) * ((4 : ℝ)⁻¹ ^ (n / h) * (Nat.choose (2 * (n / h)) (n / h) : ℝ)) / (2 * (n : ℝ) ^ 2) := by
              rw [← hsq]; ring
        _ ≤ (h.totient : ℝ) * (1 / 2) / (2 * (n : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        _ = (h.totient : ℝ) / (4 * (n : ℝ) ^ 2) := by ring
    exact mul_le_mul hpre hpow (by positivity) (by positivity)
  calc ∑ h ∈ n.divisors.erase 1, _ ≤ ∑ h ∈ n.divisors.erase 1, (h.totient : ℝ) / (4 * (n : ℝ) ^ 2) * Real.sqrt (5 / 8) ^ n :=
        sum_le_sum hterm
    _ = ((∑ h ∈ n.divisors.erase 1, (h.totient : ℝ)) / (4 * (n : ℝ) ^ 2)) * Real.sqrt (5 / 8) ^ n := by
        rw [← sum_mul, ← sum_div]
    _ ≤ ((n : ℝ) / (4 * (n : ℝ) ^ 2)) * Real.sqrt (5 / 8) ^ n := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
        exact le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity)
          (by exact_mod_cast (Nat.sum_totient n).le)
    _ = _ := by field_simp [Nat.cast_ne_zero.2 (show n ≠ 0 by omega)]

lemma centralBinom_norm_succ (n : ℕ) :
    (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1) =
      ((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 2 : ℕ) : ℝ) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
  have hrec : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = (4 * n + 2) * Nat.choose (2 * n) n := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
    rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega, mul_assoc] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega, mul_assoc] at h2
    have hf : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
          show 2 * n + 1 = 2 * n + 1 by rfl, Nat.factorial_succ]; ring
    refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < n.factorial * n.factorial * (n + 1)) ?_
    calc (n + 1) * (2 * (n + 1)).choose (n + 1) * (n.factorial * n.factorial * (n + 1))
        = (2 * (n + 1)).choose (n + 1) * ((n + 1).factorial * (n + 1).factorial) := by rw [Nat.factorial_succ n]; ring
      _ = (2 * n + 2) * (2 * n + 1) * ((2 * n).choose n * (n.factorial * n.factorial)) := by rw [h1, hf, h2]
      _ = (4 * n + 2) * (2 * n).choose n * (n.factorial * n.factorial * (n + 1)) := by ring
  have hR : ((n + 1 : ℕ) : ℝ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
      (4 * (n : ℝ) + 2) * (Nat.choose (2 * n) n : ℝ) := by exact_mod_cast hrec
  rw [pow_succ]; push_cast
  have h1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have h2 : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h1, h2]; push_cast at hR; linarith

lemma mul_cBar4_antitone {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b : ℝ) * (cBar4 b : ℝ) ≤ (a : ℝ) * (cBar4 a : ℝ) := by
  induction hab with
  | refl => exact le_refl _
  | @step m hm ih =>
    refine le_trans ?_ ih
    have hm1 : 1 ≤ m := le_trans ha hm
    have heq : ∀ k : ℕ, 1 ≤ k →
        (k : ℝ) * (cBar4 k : ℝ) = ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) / (2 * (k : ℝ)) := fun k hk => by
      unfold cBar4 cCentral; push_cast
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [inv_pow]; field_simp [hk0, show (4 : ℝ) ^ k ≠ 0 by positivity]
    rw [heq (m + 1) (by omega), heq m hm1, centralBinom_norm_succ]
    have hrat : ((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    have hnum : ((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ≤
        (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
      simpa using mul_le_mul_of_nonneg_right hrat (by positivity)
    exact div_le_div₀ (by positivity) hnum (by exact_mod_cast (show 0 < 2 * m by omega)) (by push_cast; linarith)

/-! ### 3. Pure-`ℕ` Shallow Witness Tables & `rfl` Certificates -/

private def phiFast (h : ℕ) : ℕ :=
  if h = 0 then 0 else sumUpTo (fun i => if Nat.gcd h (i - 1) == 1 then 1 else 0) h

private lemma phiFast_eq_totient (h : ℕ) : phiFast h = h.totient := by
  unfold phiFast; split_ifs with h0
  · subst h0; simp
  · rw [sumUpTo_eq, Nat.totient, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine sum_bij (fun i _ => i - 1)
      (fun i hi => mem_range.2 (by rw [mem_Icc] at hi; omega))
      (fun _ h₁ _ h₂ he => by rw [mem_Icc] at h₁ h₂; omega)
      (fun j hj => ⟨j + 1, mem_Icc.2 (by rw [mem_range] at hj; omega), by omega⟩)
      (fun i _ => by simp only [Nat.Coprime, beq_iff_eq])

private def uHiTab : List ℕ := [
  1073741824, 536870912, 402653184, 335544320, 293601280, 264241152, 242221056, 224919552, 210862080, 199147520,
  189190144, 180590592, 173065984, 166409600, 160466400, 155117520, 150270098, 145850390, 141798991, 138067439,
  134615754, 131410617, 128424013, 125632187, 123014850, 120554553, 118236197, 116046638, 113974377, 112009302,
  110142481, 108365990, 106672772, 105056518, 103511570, 102032834, 100615712, 99256041, 97950041, 96694272,
  95485594, 94321136, 93198266, 92114566, 91067810, 90055946, 89077078, 88129450, 87211435, 86321523,
  85458308, 84620482, 83806824, 83016194, 82247526, 81499822, 80772146, 80063619, 79373416, 78700760,
  78044921, 77405209, 76780974, 76171602, 75576512, 74995155, 74427010, 73871585, 73328412, 72797047,
  72277069, 71768076, 71269687, 70781539, 70303286, 69834598, 69375160, 68924672, 68482848, 68049413,
  67624105, 67206673, 66796877, 66394487, 65999282, 65611051, 65229592, 64854710, 64486218, 64123936,
  63767692, 63417321, 63072662, 62733562, 62399873, 62071453, 61748165, 61429876, 61116459, 60807791,
  60503753, 60204230, 59909112, 59618292, 59331666, 59049135, 58770602, 58495974, 58225160, 57958073,
  57694628, 57434743, 57178338, 56925337, 56675665, 56429250, 56186021, 55945910, 55708852, 55474782,
  55243638
]
private def uLoTab : List ℕ := [
  1073741824, 536870912, 402653184, 335544320, 293601280, 264241152, 242221056, 224919552, 210862080, 199147520,
  189190144, 180590592, 173065984, 166409600, 160466400, 155117520, 150270097, 145850388, 141798988, 138067435,
  134615749, 131410612, 128424007, 125632180, 123014842, 120554545, 118236188, 116046628, 113974366, 112009290,
  110142468, 108365976, 106672757, 105056503, 103511554, 102032817, 100615694, 99256022, 97950021, 96694251,
  95485572, 94321113, 93198242, 92114541, 91067784, 90055919, 89077050, 88129421, 87211406, 86321493,
  85458278, 84620451, 83806792, 83016161, 82247492, 81499787, 80772110, 80063582, 79373378, 78700722,
  78044882, 77405169, 76780933, 76171560, 75576469, 74995111, 74426966, 73871540, 73328366, 72797001,
  72277022, 71768028, 71269638, 70781489, 70303235, 69834546, 69375108, 68924620, 68482795, 68049359,
  67624050, 67206617, 66796820, 66394429, 65999224, 65610993, 65229533, 64854650, 64486157, 64123875,
  63767631, 63417259, 63072599, 62733499, 62399810, 62071389, 61748100, 61429810, 61116392, 60807723,
  60503684, 60204160, 59909041, 59618220, 59331593, 59049061, 58770527, 58495898, 58225083, 57957995,
  57694549, 57434663, 57178258, 56925256, 56675583, 56429167, 56185937, 55945826, 55708767, 55474696,
  55243551
]
private def vpHiTab : List ℕ := [
  0, 671088640, 209715200, 108352854, 80281600, 13212058, 8410454, 5737744, 4118400, 3073265,
  2364877, 1865606, 1502309, 1230841, 1023383, 861764, 733741, 630841, 547065, 478073,
  420675, 372480, 331674, 296863, 266960, 241110, 218633, 198983, 181720, 166483,
  152976, 140955, 130216, 120589, 111929, 104116, 97045, 90629, 84791, 79467,
  74599, 70138, 66042, 62274, 58799, 55591, 52622, 49870, 47316, 44941,
  42730, 40668, 38743, 36943, 35257, 33678, 32196, 30804, 29494, 28261,
  27099, 26003, 24968, 23990, 23065, 22188, 21358, 20571, 19823, 19113,
  18439, 17797, 17186, 16603, 16049, 15519, 15014, 14532, 14071, 13630,
  13208, 12805, 12418, 12048, 11693, 11352, 11025, 10711, 10410, 10120,
  9841, 9573, 9315, 9067, 8828, 8598, 8376, 8162, 7955, 7756,
  7563, 7378, 7198, 7025, 6857, 6695, 6539, 6387, 6240, 6098,
  5961, 5827, 5698, 5573, 5452, 5334, 5220, 5109, 5002, 4897,
  4796
]
private def vpLoTab : List ℕ := [
  0, 671088640, 209715200, 108352853, 80281600, 13212057, 8410453, 5737743, 4118400, 3073264,
  2364876, 1865605, 1502308, 1230840, 1023382, 861764, 733740, 630840, 547063, 478072,
  420674, 372479, 331673, 296862, 266959, 241109, 218632, 198982, 181719, 166482,
  152975, 140954, 130215, 120588, 111928, 104115, 97044, 90628, 84790, 79466,
  74598, 70137, 66041, 62273, 58798, 55590, 52621, 49869, 47315, 44940,
  42729, 40667, 38742, 36942, 35256, 33677, 32195, 30803, 29493, 28260,
  27098, 26002, 24967, 23989, 23064, 22187, 21357, 20570, 19822, 19112,
  18438, 17796, 17185, 16602, 16048, 15518, 15013, 14531, 14070, 13629,
  13207, 12804, 12417, 12047, 11692, 11351, 11024, 10710, 10409, 10119,
  9840, 9572, 9314, 9066, 8827, 8597, 8375, 8161, 7954, 7755,
  7562, 7377, 7197, 7024, 6856, 6694, 6538, 6386, 6239, 6097,
  5960, 5826, 5697, 5572, 5451, 5333, 5219, 5108, 5001, 4896,
  4795
]
private def vmLoTab : List ℕ := [
  0, 134217728, 41943040, 21670570, 16056320, 2642411, 1682090, 1147548, 823680, 614652,
  472975, 373121, 300461, 246168, 204676, 172352, 146748, 126168, 109412, 95614,
  84134, 74495, 66334, 59372, 53391, 48221, 43726, 39796, 36343, 33296,
  30595, 28190, 26043, 24117, 22385, 20823, 19408, 18125, 16958, 15893,
  14919, 14027, 13208, 12454, 11759, 11118, 10524, 9973, 9463, 8988,
  8545, 8133, 7748, 7388, 7051, 6735, 6439, 6160, 5898, 5652,
  5419, 5200, 4993, 4797, 4612, 4437, 4271, 4114, 3964, 3822,
  3687, 3559, 3437, 3320, 3209, 3103, 3002, 2906, 2814, 2725,
  2641, 2560, 2483, 2409, 2338, 2270, 2204, 2142, 2081, 2023,
  1968, 1914, 1862, 1813, 1765, 1719, 1675, 1632, 1590, 1551,
  1512, 1475, 1439, 1404, 1371, 1338, 1307, 1277, 1247, 1219,
  1192, 1165, 1139, 1114, 1090, 1066, 1043, 1021, 1000, 979,
  959
]
private def p58HiTab : List ℕ := [
  1073741824, 671088640, 419430400, 262144000, 163840000, 102400000, 64000000, 40000000, 25000000, 15625000,
  9765625, 6103516, 3814698, 2384187, 1490117, 931324, 582078, 363799, 227375, 142110,
  88819, 55512, 34695, 21685, 13554
]
private def sp58HiTab : List ℕ := [
  1073741824, 848867446, 671088641, 530542155, 419430402, 331588848, 262144002, 207243031, 163840002, 129526895,
  102400002, 80954310, 64000002, 50596445, 40000002, 31622779, 25000002, 19764237, 15625002, 12352649,
  9765627, 7720407, 6103518, 4825255, 3814700, 3015786, 2384189, 1884867, 1490119, 1178043,
  931325, 736278, 582079, 460174, 363800, 287610, 227376, 179757, 142111, 112349,
  88820, 70219, 55513, 43887, 34696, 27430, 21686, 17145, 13555, 10717,
  8473, 6699, 5297, 4188, 3311, 2618, 2070, 1637, 1295, 1024,
  810, 641, 507, 401, 318, 252, 200, 159, 126, 100,
  80, 64, 51, 41, 33, 27, 22, 18, 15, 12,
  10, 8, 7, 6, 5, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4
]
private def veHiTab : List ℕ := [
  0, 0, 0, 0, 0, 16384000, 10666668, 4897960, 3375000, 1774692,
  1174375, 504423, 498321, 169292, 153792, 86308, 63264, 20142, 29331, 7086,
  11644, 4490, 4230, 902, 2614, 75395, 57313, 43632, 33262, 25389,
  19403, 14845, 11369, 8716, 6688, 5136, 3948, 3037, 2338, 1801,
  1388, 1071, 827, 638, 493, 381, 295, 228, 177, 137,
  106, 83, 64, 50, 39, 30, 24, 18, 14, 11,
  9, 7, 6, 4, 4, 3, 2, 2, 2, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1
]
private def hpHiTab : List ℕ := [
  1073741824, 671088640, 419430400, 283115521, 216268801, 127900059, 77886124, 49470286, 32490377, 21334747,
  14672462, 10529239, 7833067, 6006466, 4736312, 3820466, 3139443, 2619949, 2215155, 1893867,
  1634852, 1423225, 1248289, 1102190, 979053, 874414, 784834, 707626, 640671, 582278,
  531085, 485988, 446082, 410624, 378994, 350676, 325237, 302311, 281586, 262800,
  245723, 230161, 215945, 202930, 190987, 180007, 169891, 160553, 151919, 143921,
  136501, 129606, 123189, 117208, 111625, 106408, 101527, 96954, 92663, 88634,
  84846, 81281, 77922, 74754, 71765, 68939, 66267, 63738, 61342, 59070,
  56915, 54868, 52923, 51072, 49312, 47634, 46036, 44512, 43057, 41668,
  40341, 39073, 37860, 36699, 35587, 34522, 33500, 32521, 31582, 30679,
  29812, 28980, 28179, 27409, 26669, 25956, 25270, 24609, 23971, 23357,
  22763, 22192, 21639, 21107, 20592, 20094, 19614, 19149, 18700, 18265,
  17844, 17437, 17042, 16660, 16290, 15932, 15584, 15247, 14920, 14602,
  14294
]
private def hpLoTab : List ℕ := [
  1073741824, 671088640, 419430400, 283115519, 216268799, 127900056, 77886121, 49470283, 32490374, 21334743,
  14672459, 10529236, 7833063, 6006462, 4736308, 3820463, 3139440, 2619946, 2215151, 1893863,
  1634848, 1423221, 1248285, 1102186, 979049, 874410, 784830, 707622, 640667, 582274,
  531081, 485984, 446079, 410620, 378990, 350673, 325233, 302307, 281583, 262796,
  245719, 230157, 215941, 202926, 190983, 180003, 169887, 160549, 151915, 143917,
  136497, 129602, 123185, 117204, 111621, 106405, 101523, 96950, 92659, 88630,
  84842, 81277, 77918, 74751, 71761, 68935, 66263, 63735, 61338, 59066,
  56911, 54864, 52919, 51068, 49308, 47630, 46032, 44508, 43053, 41665,
  40337, 39069, 37856, 36695, 35583, 34518, 33497, 32517, 31578, 30675,
  29809, 28976, 28175, 27405, 26665, 25952, 25266, 24605, 23967, 23353,
  22759, 22188, 21636, 21103, 20588, 20090, 19610, 19145, 18696, 18261,
  17841, 17433, 17038, 16656, 16287, 15928, 15580, 15243, 14916, 14598,
  14290
]
private def hmLoTab : List ℕ := [
  1073741824, 134217728, 50331648, 27262975, 19922943, 5781585, 3114078, 1941665, 1303728, 898057,
  671041, 519362, 412426, 334272, 275627, 230510, 195130, 166931, 144134, 125476,
  110037, 97135, 86257, 77013, 69099, 62279, 56367, 51211, 46693, 42714,
  39194, 36067, 33279, 30783, 28542, 26523, 24698, 23044, 21542, 20173,
  18923, 17778, 16729, 15764, 14875, 14055, 13297, 12594, 11943, 11338,
  10774, 10250, 9761, 9303, 8875, 8474, 8098, 7745, 7413, 7101,
  6806, 6529, 6267, 6019, 5785, 5564, 5355, 5156, 4967, 4788,
  4618, 4456, 4303, 4155, 4015, 3882, 3755, 3634, 3518, 3407,
  3301, 3199, 3102, 3009, 2920, 2835, 2752, 2674, 2597, 2525,
  2455, 2388, 2323, 2261, 2201, 2143, 2088, 2034, 1982, 1933,
  1884, 1838, 1793, 1749, 1707, 1666, 1627, 1590, 1553, 1517,
  1484, 1450, 1417, 1386, 1356, 1326, 1298, 1270, 1244, 1217,
  1192
]
private def heHiTab : List ℕ := [
  1073741824, 0, 0, 0, 0, 16384000, 10666668, 4897960, 3375000, 1774692,
  1299375, 667184, 626040, 269448, 225571, 137889, 97269, 45071, 45635, 18045,
  19224, 9627, 7523, 3179, 4095, 76395, 57996, 44083, 33554, 25593,
  20684, 16541, 12995, 10183, 7928, 6170, 4783, 3718, 2877, 2229,
  1726, 1337, 1034, 800, 619, 479, 371, 287, 223, 173,
  136, 109, 85, 68, 54, 42, 34, 26, 21, 17,
  14, 11, 9, 7, 6, 5, 4, 3, 3, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2
]
private def sqZTab : List ℕ := [
  0, 1073741824, 1518500249, 1859775393, 2147483648, 2400959708, 2630119584, 2840853838, 3037000499, 3221225472,
  3395469782, 3561198751, 3719550786, 3871431203, 4017574027, 4158584202, 4294967296, 4427150954, 4555500749, 4680332102,
  4801919417, 4920503185, 5036295573, 5149484887, 5260239168, 5368709120, 5475030513, 5579326180, 5681707677, 5782276682,
  5881126179, 5978341462, 6074000999, 6168177174, 6260936923, 6352342297, 6442450944, 6531316534, 6618989135, 6705515541,
  6790939565, 6875302297, 6958642338, 7040996001, 7122397503, 7202879126, 7282471367, 7361203075, 7439101573, 7516192768,
  7592501249, 7668050386, 7742862406, 7816958471, 7890358752, 7963082490, 8035148054, 8106572997, 8177374105, 8247567445,
  8317168404, 8386191732, 8454651576, 8522561515, 8589934592, 8656783340, 8723119814, 8788955615, 8854301909, 8919169457,
  8983568629, 9047509426, 9111001499, 9174054165, 9236676422, 9298876966, 9360664204, 9422046266, 9483031021, 9543626085,
  9603838834, 9663676416, 9723145755, 9782253568, 9841006370, 9899410482, 9957472038, 10015196997, 10072591146, 10129660108,
  10186409348, 10242844181, 10298969774, 10354791158, 10410313224, 10465540737, 10520478337, 10575130540, 10629501749, 10683596255,
  10737418240, 10790971780, 10844260854, 10897289340, 10950061026, 11002579605, 11054848686, 11106871791, 11158652360, 11210193753,
  11261499256, 11312572077, 11363415354, 11414032154, 11464425477, 11514598257, 11564553365, 11614293609, 11663821738, 11713140443,
  11762252358
]
private def r15wTab : List ℕ := [
  1073741824, 1083577589, 1093564441, 1103705647, 1114004570, 1124464664, 1135089483, 1145882682, 1156848021, 1167989366,
  1179310701, 1190816120, 1202509844, 1214396214, 1226479703, 1238764919, 1251256607, 1263959660, 1276879117, 1290020176,
  1303388195, 1316988699, 1330827389, 1344910146, 1359243039, 1373832332, 1388684493, 1403806202, 1419204357, 1434886085,
  1450858751, 1467129970, 1483707612, 1500599818, 1517815008, 1535361895, 1553249494, 1571487142, 1590084503, 1609051590,
  1628398774, 1648136808, 1668276834, 1688830409, 1709809520, 1731226604, 1753094569, 1775426817, 1798237267, 1821540377,
  1845351176, 1869685282, 1894558942, 1919989052, 1945993199, 1972589689, 1999797584, 2027636746, 2056127870, 2085292535,
  2115153244, 2145733479, 2177057749, 2209151645, 2242041906, 2275756471, 2310324557, 2345776725, 2382144954, 2419462731,
  2457765131, 2497088910, 2537472612, 2578956669, 2621583517, 2665397722, 2710446107, 2756777897, 2804444872, 2853501528,
  2904005254
]
private def r25wTab : List ℕ := [
  1073741824, 1090184770, 1106982409, 1124144641, 1141681702, 1159604185, 1177923049, 1196649637, 1215795690, 1235373368,
  1255395262, 1275874415, 1296824341, 1318259048, 1340193053, 1362641411, 1385619733, 1409144215, 1433231662, 1457899514,
  1483165876, 1509049551, 1535570064, 1562747704, 1590603556, 1619159534, 1648438427, 1678463937, 1709260721, 1740854441,
  1773271807, 1806540635, 1840689895, 1875749773, 1911751728, 1948728559, 1986714470, 2025745144, 2065857819, 2107091367,
  2149486382, 2193085269, 2237932338, 2284073914, 2331558436, 2380436580, 2430761377, 2482588346, 2535975632, 2590984157,
  2647677773, 2706123434, 2766391375, 2828555300, 2892692593, 2958884533, 3027216526, 3097778361, 3170664472, 3245974228,
  3323812240, 3404288692, 3487519694, 3573627661, 3662741727, 3754998177, 3850540929, 3949522036, 4052102242, 4158451569,
  4268749963, 4383187980, 4501967538, 4625302721, 4753420663, 4886562489, 5024984354, 5168958557, 5318774757, 5474741303,
  5637186669
]
private def u50HiTab : List ℕ := [
  1125899906842624, 562949953421312, 422212465065984, 351843720888320, 307863255777280, 277076930199552,
  253987186016256, 235845244157952, 221104916398080, 208821309931520, 198380244434944, 189362960596992,
  181472837238784, 174493112729600, 168261215846400, 162652508651520, 157569617756160, 152935217233920,
  148687016755200, 144774200524800, 141154845511680, 137794015856640, 134662333678080, 131734891641600,
  128990414732400, 126410606437752, 123979633237026, 121683714103007, 119510790636882, 117450259763833,
  115492755434436, 113629969056462, 111854500789955, 110159735626471, 108539739514318, 106989171806971,
  105503211087430, 104077492018681, 102708051334225, 101391281445325, 100123890427259, 98902867373269,
  97725452285492, 96589109817057, 95491506296409, 94430489559783, 93404071195003, 92410410863142,
  91447802416651, 90514661575665, 89609514959909, 88730990303440, 87877807704369, 87048771782630,
  86242764636495, 85458739503436, 84695715043584, 83952770174781, 83229039397413, 82523708555063,
  81836010983771, 81165224008495, 80510665750362, 79871692212661, 79247694617250, 78638096966349,
  78042353807514, 77459948182085, 76890389739570, 76333213002327, 75787975766597, 75254257627396,
  74731658616095, 74219797940643, 73718312819423, 73226857400627, 72745101759834, 72272730969186,
  71809444232205, 71354954078837, 70908985615845, 70471275828093, 70041572926703, 69619635740398,
  69205233146706, 68798143539961, 68398154333334, 68005061492338, 67618669097496, 67238788934027,
  66865240106616, 66497848677459, 66136447325952, 65780875028501, 65430976757073, 65086603195194,
  64747610470220, 64413859900786, 64085217758436, 63761555042485, 63442747267273, 63128674261000,
  62819219975407, 62514272305624, 62213722919540, 61917467096114, 61625403572076, 61337434396506,
  61053464792819, 60773403027715, 60497160286680, 60224650555659, 59955790508536, 59690499400092,
  59428698964127, 59170313316457, 58915268862507, 58663494209249, 58414920081244, 58169479240567,
  57927106410398, 57687738202091, 57451313045526, 57217771122577, 56987054303535, 56759106086321,
  56533871538360, 56311297240965, 56091331236118, 55873922975513, 55659023271762, 55446584251641,
  55236559311294, 55028903073282, 54823571345397, 54620521081155, 54419710341887, 54221098260348,
  54024645005782, 53830311750366, 53638060636972, 53447854748189, 53259658076541, 53073435495854,
  52889152733716, 52706776344980, 52526273686265, 52347612891414, 52170762847862, 51995693173876,
  51822374196630, 51650776931079, 51480873059596, 51312634912343, 51146035448342, 50981048237219,
  50817647441587, 50655807800054, 50495504610814, 50336713715812, 50179411485451, 50023574803820,
  49869181054426, 49716208106407, 49564634301205
]
private def u50LoTab : List ℕ := [
  1125899906842624, 562949953421312, 422212465065984, 351843720888320, 307863255777280, 277076930199552,
  253987186016256, 235845244157952, 221104916398080, 208821309931520, 198380244434944, 189362960596992,
  181472837238784, 174493112729600, 168261215846400, 162652508651520, 157569617756160, 152935217233920,
  148687016755200, 144774200524800, 141154845511680, 137794015856640, 134662333678080, 131734891641600,
  128990414732400, 126410606437752, 123979633237026, 121683714103007, 119510790636881, 117450259763831,
  115492755434433, 113629969056458, 111854500789950, 110159735626465, 108539739514311, 106989171806963,
  105503211087421, 104077492018672, 102708051334215, 101391281445314, 100123890427247, 98902867373256,
  97725452285479, 96589109817043, 95491506296394, 94430489559767, 93404071194986, 92410410863124,
  91447802416633, 90514661575646, 89609514959889, 88730990303419, 87877807704347, 87048771782607,
  86242764636471, 85458739503412, 84695715043560, 83952770174756, 83229039397387, 82523708555036,
  81836010983744, 81165224008467, 80510665750334, 79871692212632, 79247694617220, 78638096966318,
  78042353807482, 77459948182053, 76890389739537, 76333213002293, 75787975766562, 75254257627360,
  74731658616058, 74219797940605, 73718312819384, 73226857400588, 72745101759794, 72272730969145,
  71809444232163, 71354954078794, 70908985615801, 70471275828049, 70041572926658, 69619635740352,
  69205233146659, 68798143539913, 68398154333285, 68005061492289, 67618669097446, 67238788933977,
  66865240106566, 66497848677409, 66136447325901, 65780875028449, 65430976757021, 65086603195141,
  64747610470166, 64413859900732, 64085217758381, 63761555042429, 63442747267216, 63128674260942,
  62819219975349, 62514272305565, 62213722919480, 61917467096053, 61625403572015, 61337434396444,
  61053464792756, 60773403027651, 60497160286616, 60224650555595, 59955790508471, 59690499400026,
  59428698964060, 59170313316390, 58915268862440, 58663494209181, 58414920081175, 58169479240497,
  57927106410328, 57687738202020, 57451313045454, 57217771122505, 56987054303462, 56759106086248,
  56533871538286, 56311297240891, 56091331236043, 55873922975438, 55659023271686, 55446584251565,
  55236559311218, 55028903073205, 54823571345319, 54620521081077, 54419710341808, 54221098260268,
  54024645005701, 53830311750284, 53638060636890, 53447854748106, 53259658076457, 53073435495770,
  52889152733631, 52706776344894, 52526273686178, 52347612891327, 52170762847775, 51995693173789,
  51822374196543, 51650776930991, 51480873059507, 51312634912253, 51146035448252, 50981048237128,
  50817647441496, 50655807799962, 50495504610721, 50336713715718, 50179411485356, 50023574803724,
  49869181054329, 49716208106309, 49564634301106
]
private def j50LoTab : List ℕ := [
  0, 281474976710656, 35184372088832, 23456248059220, 9895604649984, 5717460464435,
  3481786821288, 2414998753864, 1737314271232, 1290399063153, 990634206820, 782513757462,
  630353559549, 516253004090, 429201330759, 361451417325, 307759824896, 264593805070,
  229454089782, 200518283479, 176443793097, 156229044953, 139113934432, 124513130096,
  111970855603, 101128485150, 91700910232, 83459337523, 76218616874, 69827740644,
  64162641820, 59120691496, 54616455479, 50578391013, 46946254110, 43669049717,
  40703399336, 38012232293, 35563729684, 33330467273, 31288715756, 29417866559,
  27699958126, 26119283346, 24662062574, 23316170261, 22070905289, 20916797388,
  19845443230, 18849367258, 17921902988, 17057091561, 16249594617, 15494619398,
  14787854014, 14125411488, 13503781095, 12919786114, 12370546876, 11853448514,
  11366112632, 10906372481, 10472251006, 10061941573, 9673790845, 9306283664,
  8958029588, 8627750967, 8314272244, 8016510502, 7733466910, 7464219165,
  7207914601, 6963764115, 6731036595, 6509053991, 6297186784, 6094849972,
  5901499357, 5716628271, 5539764499, 5370467598, 5208326360, 5052956578,
  4903998943, 4761117199, 4623996369, 4492341226, 4365874810, 4244337137,
  4127483951, 4015085658, 3906926234, 3802802348, 3702522449, 3605905994,
  3512782684, 3422991811, 3336381596, 3252808644, 3172137360, 3094239499,
  3018993651, 2946284866, 2876004201, 2808048394, 2742319487, 2678724534,
  2617175270, 2557587872, 2499882652, 2443983871, 2389819453, 2337320831,
  2286422701, 2237062885, 2189182104, 2142723873, 2097634301, 2053861988,
  2011357857, 1970075070, 1929968858, 1890996467, 1853117008, 1816291394,
  1780482216, 1745653705, 1711771582, 1678803045, 1646716660, 1615482321,
  1585071142, 1555455454, 1526608689, 1498505379, 1471121060, 1444432262,
  1418416426, 1393051905, 1368317869, 1344194324, 1320662021, 1297702467,
  1275297854, 1253431066, 1232085607, 1211245612, 1190895789, 1171021421,
  1151608309, 1132642799, 1114111689, 1096002283, 1078302311, 1060999963,
  1044083810, 1027542857, 1011366457, 995544355, 980066628, 964923706,
  950106325, 935605557, 921412741
]
private def j50HiTab : List ℕ := [
  0, 281474976710656, 35184372088832, 23456248059222, 9895604649984, 5717460464437,
  3481786821292, 2414998753866, 1737314271232, 1290399063156, 990634206824, 782513757464,
  630353559555, 516253004092, 429201330763, 361451417329, 307759824896, 264593805072,
  229454089788, 200518283481, 176443793103, 156229044957, 139113934436, 124513130098,
  111970855611, 101128485153, 91700910236, 83459337527, 76218616880, 69827740646,
  64162641828, 59120691498, 54616455485, 50578391017, 46946254114, 43669049721,
  40703399345, 38012232295, 35563729688, 33330467277, 31288715764, 29417866561,
  27699958134, 26119283348, 24662062580, 23316170267, 22070905293, 20916797390,
  19845443240, 18849367261, 17921902994, 17057091565, 16249594623, 15494619400,
  14787854022, 14125411492, 13503781103, 12919786118, 12370546880, 11853448516,
  11366112644, 10906372483, 10472251010, 10061941579, 9673790852, 9306283668,
  8958029596, 8627750969, 8314272250, 8016510506, 7733466918, 7464219167,
  7207914613, 6963764117, 6731036599, 6509053997, 6297186790, 6094849976,
  5901499365, 5716628273, 5539764509, 5370467603, 5208326364, 5052956580,
  4903998955, 4761117203, 4623996373, 4492341230, 4365874818, 4244337139,
  4127483963, 4015085662, 3906926240, 3802802352, 3702522453, 3605905998,
  3512782696, 3422991813, 3336381602, 3252808650, 3172137369, 3094239501,
  3018993659, 2946284868, 2876004209, 2808048402, 2742319491, 2678724536,
  2617175282, 2557587874, 2499882660, 2443983875, 2389819463, 2337320833,
  2286422709, 2237062889, 2189182110, 2142723879, 2097634305, 2053861992,
  2011357873, 1970075073, 1929968862, 1890996471, 1853117014, 1816291398,
  1780482228, 1745653707, 1711771590, 1678803049, 1646716668, 1615482323,
  1585071154, 1555455458, 1526608693, 1498505387, 1471121068, 1444432264,
  1418416434, 1393051907, 1368317881, 1344194328, 1320662025, 1297702471,
  1275297869, 1253431070, 1232085611, 1211245618, 1190895795, 1171021423,
  1151608321, 1132642801, 1114111697, 1096002289, 1078302319, 1060999967,
  1044083822, 1027542859, 1011366461, 995544359, 980066640, 964923710,
  950106335, 935605559, 921412747
]
private def r50LoTab : List ℕ := [
  0, 281474976710656, 0, 17592186044414, 4398046511103, 3298534883327,
  1924145348604, 1443109011454, 1047972020223, 790273982463, 615254065148, 492579061758,
  400572809212, 330762813438, 277050556413, 234850615293, 201110061055, 173786464254,
  151400710140, 132857921534, 117347036155, 104259406332, 93129283196, 83595367454,
  75374708491, 68243466608, 62022741020, 56568263237, 51762763347, 47510196989,
  43731343864, 40360430802, 37342515237, 34631438477, 32188212339, 29979738588,
  27977785279, 26158163092, 24500058379, 22985490147, 21598865345, 20326612877,
  19156880799, 18079284738, 17084697785, 16165074426, 15313302262, 14523076764,
  13788794971, 13105465078, 12468629144, 11874296924, 11318888926, 10799187388,
  10312293817, 9855592250, 9426717223, 9023525954, 8644073944, 8286593675,
  7949475859, 7631252998, 7330584809, 7046245427, 6777112013, 6522154697,
  6280427588, 6051060832, 5833253449, 5626267027, 5429419980, 5242082500,
  5063671916, 4893648631, 4731512373, 4576798878, 4429076836, 4287945204,
  4153030676, 4023985502, 3900485381, 3782227674, 3668929676, 3560327106,
  3456172677, 3356234858, 3260296662, 3168154607, 3079617712, 2994506624,
  2912652759, 2833897588, 2758091884, 2685095131, 2614774898, 2547006315,
  2481671549, 2418659364, 2357864661, 2299188111, 2242535751, 2187818686,
  2134952722, 2083858122, 2034459290, 1986684544, 1940465867, 1895738704,
  1852441721, 1810516663, 1769908129, 1730563446, 1692432476, 1655467507,
  1619623087, 1584855925, 1551124737, 1518390179, 1486614697, 1455762471,
  1425799284, 1396692477, 1368410826, 1340924502, 1314204970, 1288224951,
  1262958326, 1238380121, 1214466391, 1191194219, 1168541643, 1146487621,
  1125011959, 1104095311, 1083719098, 1063865505, 1044517414, 1025658407,
  1007272691, 989345114, 971861091, 954806620, 938168222, 921932939,
  906088293, 890622290, 875523372, 860780413, 846382690, 832319887,
  818582041, 805159578, 792043233, 779224097, 766693559, 754443333,
  742465388, 730752011, 719295724, 708089322, 697125835, 686398541,
  675900932, 665626734, 655569857
]
private def r50HiTab : List ℕ := [
  0, 281474976710656, 0, 17592186044417, 4398046511105, 3298534883330,
  1924145348610, 1443109011458, 1047972020225, 790273982467, 615254065154, 492579061762,
  400572809220, 330762813442, 277050556419, 234850615299, 201110061057, 173786464258,
  151400710148, 132857921539, 117347036163, 104259406339, 93129283202, 83595367459,
  75374708500, 68243466615, 62022741025, 56568263243, 51762763355, 47510196994,
  43731343874, 40360430807, 37342515244, 34631438484, 32188212345, 29979738594,
  27977785290, 26158163097, 24500058384, 22985490154, 21598865355, 20326612882,
  19156880809, 18079284744, 17084697793, 16165074434, 15313302269, 14523076769,
  13788794983, 13105465084, 12468629152, 11874296931, 11318888934, 10799187392,
  10312293827, 9855592257, 9426717234, 9023525961, 8644073950, 8286593679,
  7949475873, 7631253004, 7330584815, 7046245435, 6777112023, 6522154704,
  6280427598, 6051060837, 5833253457, 5626267034, 5429419990, 5242082505,
  5063671929, 4893648637, 4731512379, 4576798886, 4429076845, 4287945211,
  4153030687, 4023985507, 3900485393, 3782227683, 3668929683, 3560327111,
  3456172691, 3356234867, 3260296668, 3168154614, 3079617722, 2994506629,
  2912652773, 2833897596, 2758091892, 2685095138, 2614774904, 2547006322,
  2481671564, 2418659370, 2357864669, 2299188120, 2242535763, 2187818692,
  2134952732, 2083858128, 2034459299, 1986684555, 1940465874, 1895738708,
  1852441734, 1810516669, 1769908138, 1730563454, 1692432488, 1655467513,
  1619623096, 1584855932, 1551124745, 1518390188, 1486614704, 1455762478,
  1425799302, 1396692485, 1368410832, 1340924508, 1314204978, 1288224958,
  1262958326 + 14, 1238380127, 1214466401, 1191194226, 1168541653, 1146487626,
  1125011972, 1104095319, 1083719104, 1063865516, 1044517425, 1025658412,
  1007272700, 989345119, 971861104, 954806629, 938168228, 921932946,
  906088293 + 17, 890622299, 875523378, 860780422, 846382699, 832319892,
  818582055, 805159585, 792043243, 779224107, 766693570, 754443340,
  742465402, 730752018, 719295729, 708089328, 697125849, 686398549,
  675900944, 665626740, 655569865
]

private def ONE50 : ℕ := 1125899906842624
private def sq58Z : ℕ := 848867446

section Zone1CertRfl
set_option maxRecDepth 8000

private lemma z1_uHi_ok : allRange1 (fun n =>
    decide (dyDivCe (uHiTab.getD (n - 1) 0 * (2 * n - 1)) (2 * n) ≤ uHiTab.getD n 0)) 120 = true := by rfl
private lemma z1_uLo_ok : allRange1 (fun n =>
    decide (uLoTab.getD n 0 ≤ uLoTab.getD (n - 1) 0 * (2 * n - 1) / (2 * n))) 120 = true := by rfl
private lemma z1_vpHi_ok : allRange1 (fun n =>
    if n ≤ 4 then true else decide (dyDivCe (5 * uHiTab.getD n 0) (4 * n * n) ≤ vpHiTab.getD n 0)) 120 = true := by rfl
private lemma z1_vpLo_ok : allRange1 (fun n =>
    if n ≤ 4 then true else decide (vpLoTab.getD n 0 ≤ 5 * uLoTab.getD n 0 / (4 * n * n))) 120 = true := by rfl
private lemma z1_vmLo_ok : allRange1 (fun n =>
    if n ≤ 4 then true else decide (vmLoTab.getD n 0 ≤ uLoTab.getD n 0 / (4 * n * n))) 120 = true := by rfl
private lemma z1_p58_ok : allRange1 (fun k =>
    decide (dyDivCe (5 * p58HiTab.getD (k - 1) 0) 8 ≤ p58HiTab.getD k 0)) 24 = true := by rfl
private lemma z1_sp58_ok : allRange1 (fun k =>
    decide (dyMulCe (sp58HiTab.getD (k - 1) 0) sq58Z ≤ sp58HiTab.getD k 0)) 120 = true := by rfl
private lemma z1_veHi_sm_ok : allRange1 (fun n =>
    if n ≤ 4 then true
    else decide (sumUpTo (fun h => if h ≥ 2 && n % h == 0 then
        dyDivCe (5 * phiFast h * dyMulCe (uHiTab.getD (n / h) 0) (p58HiTab.getD (n - n / h) 0)) (4 * n * n)
      else 0) n ≤ veHiTab.getD n 0)) 24 = true := by rfl
private lemma z1_veHi_lg_ok : allRange1 (fun n =>
    if n ≤ 24 then true else decide (dyDivCe (5 * sp58HiTab.getD n 0) (8 * n) ≤ veHiTab.getD n 0)) 120 = true := by rfl
private lemma z1_hpHi_ok : allRange1 (fun t =>
    decide (dyDivCe (sumUpTo (fun k => k * vpHiTab.getD k 0 * hpHiTab.getD (t - k) 0) t) (t * ONE_D) ≤
      hpHiTab.getD t 0)) 120 = true := by rfl
private lemma z1_hpLo_ok : allRange1 (fun t =>
    decide (hpLoTab.getD t 0 ≤
      sumUpTo (fun k => k * vpLoTab.getD k 0 * hpLoTab.getD (t - k) 0) t / (t * ONE_D))) 40 = true := by rfl
private lemma z1_hmLo_ok : allRange1 (fun t =>
    decide (hmLoTab.getD t 0 ≤
      sumUpTo (fun k => k * vmLoTab.getD k 0 * hmLoTab.getD (t - k) 0) t / (t * ONE_D))) 120 = true := by rfl
private lemma z1_heHi_ok : allRange1 (fun t =>
    decide (dyDivCe (sumUpTo (fun k => k * veHiTab.getD k 0 * heHiTab.getD (t - k) 0) t) (t * ONE_D) ≤
      heHiTab.getD t 0)) 120 = true := by rfl
private lemma z1_sq_ok : allRange1 (fun n =>
    let s := sqZTab.getD n 0
    decide (0 < s) && decide (s * s ≤ n * (ONE_D * ONE_D)) &&
      decide (n * (ONE_D * ONE_D) ≤ (s + 1) * (s + 1))) 120 = true := by rfl
private lemma z1_r15_ok : allRange1 (fun t =>
    let r := r15wTab.getD t 0
    decide (165 ^ 3 * (ONE_D * ONE_D) ≤ r * r * (165 - t) ^ 3)) 80 = true := by rfl
private lemma z1_r25_ok : allRange1 (fun t =>
    let r := r25wTab.getD t 0
    decide (165 ^ 5 * (ONE_D * ONE_D) ≤ r * r * (165 - t) ^ 5)) 80 = true := by rfl
private lemma z1_base_ok : allRange1 (fun s =>
    if s < 60 then true
    else decide (dyMulCe (hpHiTab.getD s 0 * s * s) (sqZTab.getD s 0 + 1) * 100 ≤ 329 * ONE_D) &&
      decide (dyMulCe (heHiTab.getD s 0 * s * s) (sqZTab.getD s 0 + 1) * 20000 ≤ 11 * ONE_D)) 120 = true := by rfl
private lemma z1_sums_ok :
    sumUpTo (fun k => vpHiTab.getD k 0) 120 = 1120685103 ∧
    sumUpTo (fun k => k * vpHiTab.getD k 0) 40 = 2205320635 ∧
    sumUpTo (fun k => k * vpHiTab.getD k 0) 120 = 2205320635 + 99814663 ∧
    sumUpTo (fun t => hpLoTab.getD t 0) 40 = 1970449783 ∧
    sumUpTo (fun k => veHiTab.getD k 0) 120 = 40146971 ∧
    sumUpTo (fun k => k * veHiTab.getD k 0) 40 = 263410324 ∧
    sumUpTo (fun k => k * veHiTab.getD k 0) 120 = 263410324 + 214867 ∧
    ONE_D + sumUpTo (fun t => hmLoTab.getD t 0) 120 = 1322988145 ∧
    sumUpTo (fun t => dyMulCe (hpHiTab.getD t 0) (r15wTab.getD t 0)) 80 = 2037649108 ∧
    sumUpTo (fun k => k * dyMulCe (vpHiTab.getD k 0) (r25wTab.getD k 0)) 40 = 2386657858 ∧
    sumUpTo (fun s => if s ≤ 4 then 0 else dyMulCe (heHiTab.getD s 0) (r25wTab.getD s 0)) 80 = 45442783 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma top_u50_ok : allRange1 (fun n =>
    decide (dyDivCe (u50HiTab.getD (n - 1) 0 * (2 * n - 1)) (2 * n) ≤ u50HiTab.getD n 0) &&
    decide (u50LoTab.getD n 0 ≤ u50LoTab.getD (n - 1) 0 * (2 * n - 1) / (2 * n))) 164 = true := by rfl
private lemma top_j50_ok : allRange1 (fun k =>
    let posLo := sumUpTo (fun h => if k % h == 0 && (k - k / h) % 2 == 0 then
        phiFast h * u50LoTab.getD (k / h) 0 / (2 * k * k * 4 ^ (k - k / h)) else 0) k
    let posHi := sumUpTo (fun h => if k % h == 0 && (k - k / h) % 2 == 0 then
        dyDivCe (phiFast h * u50HiTab.getD (k / h) 0) (2 * k * k * 4 ^ (k - k / h)) else 0) k
    let negLo := sumUpTo (fun h => if k % h == 0 && (k - k / h) % 2 == 1 then
        phiFast h * u50LoTab.getD (k / h) 0 / (2 * k * k * 4 ^ (k - k / h)) else 0) k
    let negHi := sumUpTo (fun h => if k % h == 0 && (k - k / h) % 2 == 1 then
        dyDivCe (phiFast h * u50HiTab.getD (k / h) 0) (2 * k * k * 4 ^ (k - k / h)) else 0) k
    decide (j50LoTab.getD k 0 + negHi ≤ posLo) && decide (posHi ≤ j50HiTab.getD k 0 + negLo)) 164 = true := by rfl
private lemma top_r50_ok : allRange1 (fun d =>
    let sHi := sumUpTo (fun k => if k < d then k * j50HiTab.getD k 0 * r50HiTab.getD (d - k) 0 else 0) (d - 1)
    let sLo := sumUpTo (fun k => if k < d then k * j50LoTab.getD k 0 * r50LoTab.getD (d - k) 0 else 0) (d - 1)
    decide (r50LoTab.getD d 0 * (d * ONE50) + sHi ≤ d * j50LoTab.getD d 0 * ONE50) &&
    decide (d * j50HiTab.getD d 0 * ONE50 ≤ r50HiTab.getD d 0 * (d * ONE50) + sLo) &&
    (if d ≥ 3 then decide (0 < r50LoTab.getD d 0) else true)) 164 = true := by rfl

end Zone1CertRfl

/-! ### 4. Witness Soundness, Uniform Zone 1 (`d ≥ 165`) & `a_{d, d-1} > 0` (`d ≥ 3`) -/

private lemma le_of_pow_le_z1 {a b : ℝ} {q : ℕ} (hq : q ≠ 0) (hb : 0 ≤ b) (hle : a ^ q ≤ b ^ q) : a ≤ b := by
  by_contra hgt; push Not at hgt; exact not_lt_of_ge hle (pow_lt_pow_left₀ hgt hb hq)

private lemma nat_div_one_le_rat {a p q : ℕ} (hq : 0 < q) (h : a * q ≤ p * ONE_D) :
    (a : ℝ) / (ONE_D : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
  rw [div_le_div_iff₀ one_d_pos (by exact_mod_cast hq)]; exact_mod_cast h

private lemma rat_le_nat_div_one {a p q : ℕ} (hq : 0 < q) (h : p * ONE_D ≤ a * q) :
    (p : ℝ) / (q : ℝ) ≤ (a : ℝ) / (ONE_D : ℝ) := by
  rw [div_le_div_iff₀ (by exact_mod_cast hq) one_d_pos]; exact_mod_cast h

private lemma z1_u_bounds : ∀ n ≤ 120,
    (uLoTab.getD n 0 : ℝ) / (ONE_D : ℝ) ≤ (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n ∧
    (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n ≤ (uHiTab.getD n 0 : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  intro n; induction n with
  | zero =>
    intro _; simp only [Nat.mul_zero, Nat.choose_self, Nat.cast_one, pow_zero, div_one,
      show uLoTab.getD 0 0 = ONE_D by rfl, show uHiTab.getD 0 0 = ONE_D by rfl, div_self (ne_of_gt hO)]
    exact ⟨le_refl _, le_refl _⟩
  | succ k ih =>
    intro hk; obtain ⟨ihl, ihu⟩ := ih (by omega)
    rw [centralBinom_norm_succ]
    have hlo := of_decide_eq_true (allRange1_eq_true z1_uLo_ok (k + 1) (by omega) hk)
    have hhi := of_decide_eq_true (allRange1_eq_true z1_uHi_ok (k + 1) (by omega) hk)
    rw [Nat.add_sub_cancel, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega] at hlo hhi
    have hd1 := dyDivFl_sound (a := uLoTab.getD k 0 * (2 * k + 1)) (b := 2 * k + 2) (by omega)
    have hd2 := dyDivCe_sound (a := uHiTab.getD k 0 * (2 * k + 1)) (b := 2 * k + 2) (by omega)
    constructor
    · refine le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo) (le_of_lt hO))
        (le_trans (div_le_div_of_nonneg_right hd1 (le_of_lt hO)) ?_)
      push_cast; rw [show ((uLoTab.getD k 0 : ℝ) * (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) / (ONE_D : ℝ) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((uLoTab.getD k 0 : ℝ) / (ONE_D : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left ihl (by positivity)
    · refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right hd2 (le_of_lt hO))
        (div_le_div_of_nonneg_right (by exact_mod_cast hhi) (le_of_lt hO)))
      push_cast; rw [show ((uHiTab.getD k 0 : ℝ) * (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) / (ONE_D : ℝ) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((uHiTab.getD k 0 : ℝ) / (ONE_D : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left ihu (by positivity)

private lemma cBar4_eq_u {n : ℕ} (hn : 1 ≤ n) :
    (cBar4 n : ℝ) = ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) / (2 * (n : ℝ) * (n : ℝ)) := by
  unfold cBar4 cCentral; push_cast; rw [inv_pow]
  field_simp [Nat.cast_ne_zero.2 (show n ≠ 0 by omega), show (4 : ℝ) ^ n ≠ 0 by positivity]

private lemma z1_vpm_bounds : ∀ n, 1 ≤ n → n ≤ 120 →
    (vpLoTab.getD n 0 : ℝ) / (ONE_D : ℝ) ≤ (5 / 2 : ℝ) * (jwQ n : ℝ) ∧
    (5 / 2 : ℝ) * (jwQ n : ℝ) ≤ (vpHiTab.getD n 0 : ℝ) / (ONE_D : ℝ) ∧
    (vmLoTab.getD n 0 : ℝ) / (ONE_D : ℝ) ≤ (1 / 2 : ℝ) * (jwQ n : ℝ) := by
  have hO := one_d_pos
  intro n h1 h2
  match n with
  | 1 =>
    rw [show (jwQ 1 : ℝ) = 1 / 4 by unfold jwQ; norm_num,
        show vpLoTab.getD 1 0 = 671088640 by rfl, show vpHiTab.getD 1 0 = 671088640 by rfl,
        show vmLoTab.getD 1 0 = 134217728 by rfl]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (5 / 2 : ℝ) * (1 / 4) = 5 / 8 by norm_num]; exact nat_div_one_le_rat (by decide) (by decide)
    · rw [show (5 / 2 : ℝ) * (1 / 4) = 5 / 8 by norm_num]; exact rat_le_nat_div_one (by decide) (by decide)
    · rw [show (1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num]; exact nat_div_one_le_rat (by decide) (by decide)
  | 2 =>
    rw [show (jwQ 2 : ℝ) = 5 / 64 by unfold jwQ; norm_num,
        show vpLoTab.getD 2 0 = 209715200 by rfl, show vpHiTab.getD 2 0 = 209715200 by rfl,
        show vmLoTab.getD 2 0 = 41943040 by rfl]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (5 / 2 : ℝ) * (5 / 64) = 25 / 128 by norm_num]; exact nat_div_one_le_rat (by decide) (by decide)
    · rw [show (5 / 2 : ℝ) * (5 / 64) = 25 / 128 by norm_num]; exact rat_le_nat_div_one (by decide) (by decide)
    · rw [show (1 / 2 : ℝ) * (5 / 64) = 5 / 128 by norm_num]; exact nat_div_one_le_rat (by decide) (by decide)
  | 3 =>
    rw [show (jwQ 3 : ℝ) = 31 / 768 by unfold jwQ; norm_num,
        show vpLoTab.getD 3 0 = 108352853 by rfl, show vpHiTab.getD 3 0 = 108352854 by rfl,
        show vmLoTab.getD 3 0 = 21670570 by rfl]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (5 / 2 : ℝ) * (31 / 768) = 155 / 1536 by norm_num]; exact nat_div_one_le_rat (by decide) (by decide)
    · rw [show (5 / 2 : ℝ) * (31 / 768) = 155 / 1536 by norm_num]; exact rat_le_nat_div_one (by decide) (by decide)
    · rw [show (1 / 2 : ℝ) * (31 / 768) = 31 / 1536 by norm_num]; exact nat_div_one_le_rat (by decide) (by decide)
  | 4 =>
    rw [show (jwQ 4 : ℝ) = 245 / 8192 by unfold jwQ; norm_num,
        show vpLoTab.getD 4 0 = 80281600 by rfl, show vpHiTab.getD 4 0 = 80281600 by rfl,
        show vmLoTab.getD 4 0 = 16056320 by rfl]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (5 / 2 : ℝ) * (245 / 8192) = 1225 / 16384 by norm_num]; exact nat_div_one_le_rat (by decide) (by decide)
    · rw [show (5 / 2 : ℝ) * (245 / 8192) = 1225 / 16384 by norm_num]; exact rat_le_nat_div_one (by decide) (by decide)
    · rw [show (1 / 2 : ℝ) * (245 / 8192) = 245 / 16384 by norm_num]; exact nat_div_one_le_rat (by decide) (by decide)
  | j + 5 =>
    set m := j + 5
    have hjw : (jwQ m : ℝ) = (cBar4 m : ℝ) := rfl
    rw [hjw, cBar4_eq_u (by omega)]
    obtain ⟨hul, huh⟩ := z1_u_bounds m h2
    have hpl := allRange1_eq_true z1_vpLo_ok m (by omega) h2; rw [ite_eq_right (by omega), decide_eq_true_eq] at hpl
    have hph := allRange1_eq_true z1_vpHi_ok m (by omega) h2; rw [ite_eq_right (by omega), decide_eq_true_eq] at hph
    have hml := allRange1_eq_true z1_vmLo_ok m (by omega) h2; rw [ite_eq_right (by omega), decide_eq_true_eq] at hml
    have h4m : 0 < 4 * m * m := by positivity
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hpl) (le_of_lt hO))
        (le_trans (div_le_div_of_nonneg_right (dyDivFl_sound h4m) (le_of_lt hO)) ?_)
      push_cast; rw [show (5 * (uLoTab.getD m 0 : ℝ) / (4 * (m : ℝ) * (m : ℝ))) / (ONE_D : ℝ) =
        (5 / 2 : ℝ) * (((uLoTab.getD m 0 : ℝ) / (ONE_D : ℝ)) / (2 * (m : ℝ) * (m : ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hul (by positivity)) (by norm_num)
    · refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right (dyDivCe_sound h4m) (le_of_lt hO))
        (div_le_div_of_nonneg_right (by exact_mod_cast hph) (le_of_lt hO)))
      push_cast; rw [show (5 * (uHiTab.getD m 0 : ℝ) / (4 * (m : ℝ) * (m : ℝ))) / (ONE_D : ℝ) =
        (5 / 2 : ℝ) * (((uHiTab.getD m 0 : ℝ) / (ONE_D : ℝ)) / (2 * (m : ℝ) * (m : ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right huh (by positivity)) (by norm_num)
    · refine le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hml) (le_of_lt hO))
        (le_trans (div_le_div_of_nonneg_right (dyDivFl_sound h4m) (le_of_lt hO)) ?_)
      push_cast; rw [show ((uLoTab.getD m 0 : ℝ) / (4 * (m : ℝ) * (m : ℝ))) / (ONE_D : ℝ) =
        (1 / 2 : ℝ) * (((uLoTab.getD m 0 : ℝ) / (ONE_D : ℝ)) / (2 * (m : ℝ) * (m : ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hul (by positivity)) (by norm_num)

private lemma z1_veHi_le : ∀ n, 1 ≤ n → n ≤ 120 →
    (5 / 2 : ℝ) * (emQ n : ℝ) ≤ (veHiTab.getD n 0 : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  have hp58 : ∀ k ≤ 24, (5 / 8 : ℝ) ^ k ≤ (p58HiTab.getD k 0 : ℝ) / (ONE_D : ℝ) := by
    intro k; induction k with
    | zero => intro _; rw [pow_zero, show p58HiTab.getD 0 0 = ONE_D by rfl, div_self (ne_of_gt hO)]
    | succ r ih =>
      intro hr; have hok := of_decide_eq_true (allRange1_eq_true z1_p58_ok (r + 1) (by omega) hr)
      rw [Nat.add_sub_cancel] at hok; rw [pow_succ']
      refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right (dyDivCe_sound (by decide : 0 < 8)) (le_of_lt hO))
        (div_le_div_of_nonneg_right (by exact_mod_cast hok) (le_of_lt hO)))
      push_cast; rw [show (5 * (p58HiTab.getD r 0 : ℝ) / 8) / (ONE_D : ℝ) = (5 / 8 : ℝ) * ((p58HiTab.getD r 0 : ℝ) / (ONE_D : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
  have hsq58 : Real.sqrt (5 / 8) ≤ (sq58Z : ℝ) / (ONE_D : ℝ) := by
    refine le_of_pow_le_z1 (q := 2) (by decide) (by positivity) ?_
    rw [Real.sq_sqrt (by norm_num), div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast (by decide : 5 * ONE_D ^ 2 ≤ sq58Z ^ 2 * 8)
  have hsp58 : ∀ k ≤ 120, Real.sqrt (5 / 8) ^ k ≤ (sp58HiTab.getD k 0 : ℝ) / (ONE_D : ℝ) := by
    intro k; induction k with
    | zero => intro _; rw [pow_zero, show sp58HiTab.getD 0 0 = ONE_D by rfl, div_self (ne_of_gt hO)]
    | succ r ih =>
      intro hr; have hok := of_decide_eq_true (allRange1_eq_true z1_sp58_ok (r + 1) (by omega) hr)
      rw [Nat.add_sub_cancel] at hok; rw [pow_succ]
      exact le_trans (dyMulCe_sound (Real.sqrt_nonneg _) (ih (by omega)) hsq58)
        (div_le_div_of_nonneg_right (by exact_mod_cast hok) (le_of_lt hO))
  intro n h1 h2
  by_cases h4 : n ≤ 4
  · unfold emQ; rw [ite_eq_left h4, Rat.cast_zero, mul_zero]; positivity
  · by_cases h24 : n ≤ 24
    · have hok := allRange1_eq_true z1_veHi_sm_ok n h1 h24
      rw [ite_eq_right h4, decide_eq_true_eq, sumUpTo_eq] at hok
      have hokR : ((∑ k ∈ Icc 1 n, if (decide (k ≥ 2) && n % k == 0) = true then
          dyDivCe (5 * phiFast k * dyMulCe (uHiTab.getD (n / k) 0) (p58HiTab.getD (n - n / k) 0)) (4 * n * n)
          else 0 : ℕ) : ℝ) ≤ (veHiTab.getD n 0 : ℝ) := by exact_mod_cast hok
      refine le_trans ?_ (div_le_div_of_nonneg_right hokR (le_of_lt hO))
      unfold emQ; rw [ite_eq_right h4, Rat.cast_sum, mul_sum, Nat.cast_sum, sum_div]
      have hsub : n.divisors.erase 1 ⊆ Icc 1 n := fun h hh => by
        have hm := (mem_erase.1 hh).2
        exact mem_Icc.2 ⟨Nat.pos_of_mem_divisors hm, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hm)⟩
      refine le_trans (sum_le_sum fun h hh => ?_)
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      have hne := (mem_erase.1 hh).1; have hm := (mem_erase.1 hh).2
      have hdvd := Nat.dvd_of_mem_divisors hm; have hp := Nat.pos_of_mem_divisors hm
      have hcond : (decide (h ≥ 2) && n % h == 0) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨by omega, Nat.mod_eq_zero_of_dvd hdvd⟩
      rw [ite_eq_left hcond, phiFast_eq_totient]
      have hm1 : 1 ≤ n / h := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp
      have hm_le : n / h ≤ n := Nat.div_le_self n h
      have hhm : (h : ℝ) * ((n / h : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
      have hsq : (h : ℝ) * (h : ℝ) * (2 * ((n / h : ℕ) : ℝ) * ((n / h : ℕ) : ℝ)) = 2 * (n : ℝ) * (n : ℝ) := by
        linear_combination 2 * ((h : ℝ) * ((n / h : ℕ) : ℝ) + (n : ℝ)) * hhm
      push_cast; rw [cBar4_eq_u hm1]
      have hmul := dyMulCe_sound (pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 8) _)
        (z1_u_bounds (n / h) (by omega)).2 (hp58 (n - n / h) (by omega))
      have hhd := dyDivCe_sound (a := 5 * h.totient * dyMulCe (uHiTab.getD (n / h) 0) (p58HiTab.getD (n - n / h) 0))
        (b := 4 * n * n) (by positivity)
      push_cast at hhd
      calc (5 / 2 : ℝ) * ((h.totient : ℝ) / ((h : ℝ) * (h : ℝ)) *
            (((Nat.choose (2 * (n / h)) (n / h) : ℝ) / (4 : ℝ) ^ (n / h)) / (2 * ((n / h : ℕ) : ℝ) * ((n / h : ℕ) : ℝ))) *
            (5 / 8 : ℝ) ^ (n - n / h))
          = (5 * (h.totient : ℝ) / (4 * (n : ℝ) * (n : ℝ))) *
            (((Nat.choose (2 * (n / h)) (n / h) : ℝ) / (4 : ℝ) ^ (n / h)) * (5 / 8 : ℝ) ^ (n - n / h)) := by
              have : (h : ℝ) * (h : ℝ) * (2 * ((n / h : ℕ) : ℝ) * ((n / h : ℕ) : ℝ)) ≠ 0 := by positivity
              rw [show 4 * (n : ℝ) * (n : ℝ) = 2 * ((h : ℝ) * (h : ℝ) * (2 * ((n / h : ℕ) : ℝ) * ((n / h : ℕ) : ℝ))) by linarith [hsq]]
              field_simp [this]
        _ ≤ (5 * (h.totient : ℝ) / (4 * (n : ℝ) * (n : ℝ))) *
            ((dyMulCe (uHiTab.getD (n / h) 0) (p58HiTab.getD (n - n / h) 0) : ℝ) / (ONE_D : ℝ)) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (5 * (h.totient : ℝ) * (dyMulCe (uHiTab.getD (n / h) 0) (p58HiTab.getD (n - n / h) 0) : ℝ) / (4 * (n : ℝ) * (n : ℝ))) / (ONE_D : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hhd (le_of_lt hO)
    · have hok := allRange1_eq_true z1_veHi_lg_ok n h1 h2
      rw [ite_eq_right h24, decide_eq_true_eq] at hok
      have hhd := dyDivCe_sound (a := 5 * sp58HiTab.getD n 0) (b := 8 * n) (by omega)
      push_cast at hhd
      calc (5 / 2 : ℝ) * (emQ n : ℝ) ≤ (5 / 2 : ℝ) * ((1 / (4 * (n : ℝ))) * Real.sqrt (5 / 8) ^ n) :=
            mul_le_mul_of_nonneg_left (emQ_le_ub (by omega)) (by norm_num)
        _ = (5 / (8 * (n : ℝ))) * Real.sqrt (5 / 8) ^ n := by ring
        _ ≤ (5 / (8 * (n : ℝ))) * ((sp58HiTab.getD n 0 : ℝ) / (ONE_D : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsp58 n h2) (by positivity)
        _ = (5 * (sp58HiTab.getD n 0 : ℝ) / (8 * (n : ℝ))) / (ONE_D : ℝ) := by ring
        _ ≤ _ := le_trans (div_le_div_of_nonneg_right hhd (le_of_lt hO))
            (div_le_div_of_nonneg_right (by exact_mod_cast hok) (le_of_lt hO))

private lemma z1_cBar4_wallis {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ) ^ 2 * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))) ≤ (cBar4 n : ℝ) ∧
    (cBar4 n : ℝ) ≤ 1 / (2 * (n : ℝ) ^ 2 * Real.sqrt (Real.pi * (n : ℝ))) := by
  obtain ⟨wl, wu⟩ := centralBinom_wallis_bounds hn
  rw [cBar4_eq_u hn]
  have hn2 : 2 * (n : ℝ) * (n : ℝ) = 2 * (n : ℝ) ^ 2 := by ring
  rw [hn2]; constructor
  · rw [show 1 / (2 * (n : ℝ) ^ 2 * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))) =
      (1 / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))) / (2 * (n : ℝ) ^ 2) by ring]
    exact div_le_div_of_nonneg_right wl (by positivity)
  · rw [show 1 / (2 * (n : ℝ) ^ 2 * Real.sqrt (Real.pi * (n : ℝ))) =
      (1 / Real.sqrt (Real.pi * (n : ℝ))) / (2 * (n : ℝ) ^ 2) by ring]
    exact div_le_div_of_nonneg_right wu (by positivity)

private lemma z1_pi_consts :
    (5 / 4 : ℝ) / Real.sqrt Real.pi ≤ 7055 / 10000 ∧ 2 * Real.sqrt Real.pi ≤ 3545 / 1000 := by
  have hplo := Real.pi_gt_d6; have hphi := Real.pi_lt_d6
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  constructor
  · rw [div_le_iff₀ hsp]
    exact le_of_pow_le_z1 (q := 2) (by decide) (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]; nlinarith only [hplo])
  · exact le_of_pow_le_z1 (q := 2) (by decide) (by norm_num)
      (by rw [mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]; nlinarith only [hphi])

private lemma z1_exp_consts :
    Real.exp (47 / 45 : ℝ) ≤ 2843 / 1000 ∧ Real.exp (1 / 26 : ℝ) ≤ 104 / 100 := by
  have he1 : Real.exp 1 ≤ 27183 / 10000 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  constructor
  · refine le_of_pow_le_z1 (q := 45) (by decide) (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((45 : ℕ) : ℝ) * (47 / 45) = ((47 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    refine le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 47) ?_
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide : 27183 ^ 47 * 1000 ^ 45 ≤ 2843 ^ 45 * 10000 ^ 47)
  · refine le_of_pow_le_z1 (q := 26) (by decide) (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((26 : ℕ) : ℝ) * (1 / 26) = 1 by norm_num]
    refine le_trans he1 ?_
    rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast (by decide : 27183 * 100 ^ 26 ≤ 104 ^ 26 * 10000)

private lemma z1_ch_bounds :
    let vp : ℕ → ℝ := fun k => (5 / 2 : ℝ) * (jwQ k : ℝ)
    let ve : ℕ → ℝ := fun k => (5 / 2 : ℝ) * (emQ k : ℝ)
    (∀ s : ℕ, 60 ≤ s → expRec vp s * ((s : ℝ) ^ 2 * Real.sqrt s) ≤ 329 / 100) ∧
    (∀ s : ℕ, 60 ≤ s → expRec ve s * ((s : ℝ) ^ 2 * Real.sqrt s) ≤ 11 / 20000) ∧
    (∀ M : ℕ, ∑ k ∈ Icc (1 : ℕ) M, vp k ≤ 47 / 45) ∧
    (∀ M : ℕ, ∑ k ∈ Icc (41 : ℕ) M, (k : ℝ) * vp k ≤ 222 / 1000) := by
  intro vp ve
  have hO := one_d_pos
  obtain ⟨hsVp, hkvsP, hkvTotP, hhsLoP, hsVe, hkvsE, hkvTotE, _, _, _, _⟩ := z1_sums_ok
  have hvp_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ vp k := fun k hk => by
    dsimp only [vp]; refine mul_nonneg (by norm_num) ?_
    rcases k with _ | _ | _ | _ | _ | r
    · omega
    · unfold jwQ; norm_num
    · unfold jwQ; norm_num
    · unfold jwQ; norm_num
    · unfold jwQ; norm_num
    · show (0 : ℝ) ≤ (cBar4 (r + 5) : ℝ); unfold cBar4; push_cast
      exact mul_nonneg (by positivity) (le_of_lt (by exact_mod_cast cCentral_pos (by omega)))
  have hve_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ ve k := fun k _ => by
    dsimp only [ve]; unfold emQ; split_ifs
    · norm_num
    · push_cast; refine mul_nonneg (by norm_num) (sum_nonneg fun h hh => ?_)
      have hm := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors (mem_erase.1 hh).2))
        (Nat.pos_of_mem_divisors (mem_erase.1 hh).2)
      unfold cBar4; push_cast
      exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (le_of_lt (by exact_mod_cast cCentral_pos hm)))) (by positivity)
  have hsq120 : (Real.sqrt (120 : ℝ))⁻¹ ≤ 913 / 10000 := by
    have h1 := inv_sqrt_le_of_sq_le (n := 120) (s := 11762252358) (by decide) (by decide)
    rw [show dyDivCe (ONE_D * ONE_D) 11762252358 = 98018770 by rfl, Nat.cast_ofNat] at h1
    have h2 := nat_div_one_le_rat (a := 98018770) (p := 913) (q := 10000) (by decide) (by decide)
    push_cast at h2; exact le_trans h1 h2
  have hmt_p : ∀ k : ℕ, 60 ≤ k → vp k * ((k : ℝ) ^ 2 * Real.sqrt k) ≤ 7055 / 10000 := fun k hk => by
    have hjw : (jwQ k : ℝ) = (cBar4 k : ℝ) := by
      rcases k with _ | _ | _ | _ | _ | r <;> [omega; omega; omega; omega; omega; rfl]
    have hw := (z1_cBar4_wallis (show 1 ≤ k by omega)).2
    rw [Real.sqrt_mul (le_of_lt Real.pi_pos)] at hw
    calc vp k * ((k : ℝ) ^ 2 * Real.sqrt k)
        ≤ (5 / 2 : ℝ) * (1 / (2 * (k : ℝ) ^ 2 * (Real.sqrt Real.pi * Real.sqrt k))) * ((k : ℝ) ^ 2 * Real.sqrt k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [hjw]; exact hw) (by norm_num)) (by positivity)
      _ = (5 / 4 : ℝ) / Real.sqrt Real.pi := by
          field_simp [Nat.cast_ne_zero.2 (show k ≠ 0 by omega), ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < k by positivity)),
            ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)]; norm_num
      _ ≤ 7055 / 10000 := z1_pi_consts.1
  have hmt_e : ∀ k : ℕ, 60 ≤ k → ve k * ((k : ℝ) ^ 2 * Real.sqrt k) ≤ 22 / 100000 := fun k hk => by
    have hdec : ∀ r : ℕ, 60 ≤ r → (r : ℝ) * Real.sqrt r * Real.sqrt (5 / 8) ^ r ≤ 35 / 100000 := by
      intro r hr; induction r with
      | zero => omega
      | succ s ih =>
        rcases eq_or_lt_of_le hr with he | _
        · rw [← he, Nat.cast_ofNat, show (60 : ℕ) = 2 * 30 by rfl, pow_mul, Real.sq_sqrt (by norm_num),
              show (30 : ℕ) = 10 * 3 by rfl, pow_mul]
          have hs60 : Real.sqrt 60 ≤ 7746 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
          have hp10 : ((5 / 8 : ℝ) ^ 10) ^ 3 ≤ 1 / 1329000 := by norm_num
          have h1 : (60 : ℝ) * Real.sqrt 60 * ((5 / 8 : ℝ) ^ 10) ^ 3 ≤ (60 * (7746 / 1000)) * (1 / 1329000) :=
            mul_le_mul (by linarith only [hs60]) hp10 (by positivity) (by norm_num)
          linarith only [h1]
        · refine le_trans ?_ (ih (by omega))
          rw [show ((s + 1 : ℕ) : ℝ) * Real.sqrt (s + 1 : ℕ) * Real.sqrt (5 / 8) ^ (s + 1) =
              (((s + 1 : ℕ) : ℝ) * Real.sqrt (s + 1 : ℕ) * Real.sqrt (5 / 8)) * Real.sqrt (5 / 8) ^ s by
            rw [pow_succ]; ring]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.sqrt_nonneg _) s)
          refine le_of_pow_le_z1 (q := 2) (by decide) (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) ?_
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by positivity)]
          have hsR : (60 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 60 ≤ s by omega)
          have hs2 : (3600 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hsR]
          have hs3 : (60 : ℝ) * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 := by nlinarith only [hsR, hs2]
          push_cast; nlinarith only [hsR, hs2, hs3]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (emQ_le_ub (by omega : 5 ≤ k)) (by norm_num : (0 : ℝ) ≤ 5 / 2))
      (by positivity : 0 ≤ (k : ℝ) ^ 2 * Real.sqrt k)
    have h2 : (5 / 2 : ℝ) * (1 / (4 * (k : ℝ)) * Real.sqrt (5 / 8) ^ k) * ((k : ℝ) ^ 2 * Real.sqrt k) =
        (5 / 8 : ℝ) * ((k : ℝ) * Real.sqrt k * Real.sqrt (5 / 8) ^ k) := by
      field_simp [Nat.cast_ne_zero.2 (show k ≠ 0 by omega)]; norm_num
    rw [h2] at h1
    have hd' := hdec k hk
    dsimp only [ve]; linarith only [h1, hd']
  have hAp : ∀ M : ℕ, ∑ k ∈ Icc (1 : ℕ) M, vp k ≤ 47 / 45 := fun M => by
    have hsp : ∑ k ∈ Icc (1 : ℕ) M, vp k ≤ (∑ k ∈ Icc (1 : ℕ) 120, vp k) + ∑ k ∈ Icc (121 : ℕ) M, vp k := by
      rw [← sum_union (Finset.disjoint_left.2 fun x a b => by rw [mem_Icc] at a b; omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => by rw [mem_Icc] at hx; rw [mem_union, mem_Icc, mem_Icc]; omega)
        fun x hx _ => hvp_nn x (by rw [mem_union, mem_Icc, mem_Icc] at hx; omega)
    have hhd : ∑ k ∈ Icc (1 : ℕ) 120, vp k ≤ 1044 / 1000 := by
      have hs : ∑ k ∈ Icc (1 : ℕ) 120, vpHiTab.getD k 0 = 1120685103 := by rw [← sumUpTo_eq, hsVp]
      have h1 : ∑ k ∈ Icc (1 : ℕ) 120, vp k ≤ (1120685103 : ℝ) / (ONE_D : ℝ) := by
        rw [← show ((1120685103 : ℕ) : ℝ) = 1120685103 by norm_num, ← hs, Nat.cast_sum, sum_div]
        exact sum_le_sum fun k hk => (z1_vpm_bounds k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2).2.1
      have h2 := nat_div_one_le_rat (a := 1120685103) (p := 1044) (q := 1000) (by decide) (by decide)
      push_cast at h2; exact le_trans h1 h2
    have htl : ∑ k ∈ Icc (121 : ℕ) M, vp k ≤ (7055 / 10000 : ℝ) * (2 / 360 * (913 / 10000)) := by
      have h1 : ∑ k ∈ Icc (121 : ℕ) M, vp k ≤ (7055 / 10000 : ℝ) * ∑ k ∈ Icc (121 : ℕ) M, ((k : ℝ) ^ 2 * Real.sqrt k)⁻¹ := by
        rw [mul_sum]; refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
        have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos (pow_pos hkp 2) (Real.sqrt_pos.2 hkp))]; exact hmt_p k (by omega)
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (sum_inv_sq_mul_sqrt_tail_le (N := 120) (M := M) (by decide)) (by norm_num))
      rw [show ((120 : ℕ) : ℝ) = 120 by norm_num, show (2 : ℝ) / 3 / (120 * Real.sqrt 120) = 2 / 360 * (Real.sqrt 120)⁻¹ by ring] at h2
      nlinarith only [h2, hsq120]
    linarith only [hsp, hhd, htl]
  have hAe : ∀ M : ℕ, ∑ k ∈ Icc (1 : ℕ) M, ve k ≤ 1 / 26 := fun M => by
    have hsp : ∑ k ∈ Icc (1 : ℕ) M, ve k ≤ (∑ k ∈ Icc (1 : ℕ) 120, ve k) + ∑ k ∈ Icc (121 : ℕ) M, ve k := by
      rw [← sum_union (Finset.disjoint_left.2 fun x a b => by rw [mem_Icc] at a b; omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => by rw [mem_Icc] at hx; rw [mem_union, mem_Icc, mem_Icc]; omega)
        fun x hx _ => hve_nn x (by rw [mem_union, mem_Icc, mem_Icc] at hx; omega)
    have hhd : ∑ k ∈ Icc (1 : ℕ) 120, ve k ≤ 38 / 1000 := by
      have hs : ∑ k ∈ Icc (1 : ℕ) 120, veHiTab.getD k 0 = 40146971 := by rw [← sumUpTo_eq, hsVe]
      have h1 : ∑ k ∈ Icc (1 : ℕ) 120, ve k ≤ (40146971 : ℝ) / (ONE_D : ℝ) := by
        rw [← show ((40146971 : ℕ) : ℝ) = 40146971 by norm_num, ← hs, Nat.cast_sum, sum_div]
        exact sum_le_sum fun k hk => z1_veHi_le k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2
      have h2 := nat_div_one_le_rat (a := 40146971) (p := 38) (q := 1000) (by decide) (by decide)
      push_cast at h2; exact le_trans h1 h2
    have htl : ∑ k ∈ Icc (121 : ℕ) M, ve k ≤ (22 / 100000 : ℝ) * (2 / 360 * (913 / 10000)) := by
      have h1 : ∑ k ∈ Icc (121 : ℕ) M, ve k ≤ (22 / 100000 : ℝ) * ∑ k ∈ Icc (121 : ℕ) M, ((k : ℝ) ^ 2 * Real.sqrt k)⁻¹ := by
        rw [mul_sum]; refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
        have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos (pow_pos hkp 2) (Real.sqrt_pos.2 hkp))]; exact hmt_e k (by omega)
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (sum_inv_sq_mul_sqrt_tail_le (N := 120) (M := M) (by decide)) (by norm_num))
      rw [show ((120 : ℕ) : ℝ) = 120 by norm_num, show (2 : ℝ) / 3 / (120 * Real.sqrt 120) = 2 / 360 * (Real.sqrt 120)⁻¹ by ring] at h2
      nlinarith only [h2, hsq120]
    linarith only [hsp, hhd, htl]
  have hkvr_p : ∀ M : ℕ, ∑ k ∈ Icc (41 : ℕ) M, (k : ℝ) * vp k ≤ 222 / 1000 := fun M => by
    have hsp : ∑ k ∈ Icc (41 : ℕ) M, (k : ℝ) * vp k ≤ (∑ k ∈ Icc (41 : ℕ) 120, (k : ℝ) * vp k) + ∑ k ∈ Icc (121 : ℕ) M, (k : ℝ) * vp k := by
      rw [← sum_union (Finset.disjoint_left.2 fun x a b => by rw [mem_Icc] at a b; omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => by rw [mem_Icc] at hx; rw [mem_union, mem_Icc, mem_Icc]; omega)
        fun x hx _ => mul_nonneg (by positivity) (hvp_nn x (by rw [mem_union, mem_Icc, mem_Icc] at hx; omega))
    have hmid : ∑ k ∈ Icc (41 : ℕ) 120, (k : ℝ) * vp k ≤ 93 / 1000 := by
      have ht : ∑ k ∈ Icc (1 : ℕ) 120, k * vpHiTab.getD k 0 = 2205320635 + 99814663 := by rw [← sumUpTo_eq, hkvTotP]
      have h4 : ∑ k ∈ Icc (1 : ℕ) 40, k * vpHiTab.getD k 0 = 2205320635 := by rw [← sumUpTo_eq, hkvsP]
      rw [show Icc (1 : ℕ) 120 = Icc 1 40 ∪ Icc 41 120 by ext x; simp only [mem_Icc, mem_union]; omega,
          sum_union (Finset.disjoint_left.2 fun x a b => by rw [mem_Icc] at a b; omega), h4] at ht
      have hm : ∑ k ∈ Icc (41 : ℕ) 120, k * vpHiTab.getD k 0 = 99814663 := by omega
      have h1 : ∑ k ∈ Icc (41 : ℕ) 120, (k : ℝ) * vp k ≤ (99814663 : ℝ) / (ONE_D : ℝ) := by
        rw [← show ((99814663 : ℕ) : ℝ) = 99814663 by norm_num, ← hm, Nat.cast_sum, sum_div]
        refine sum_le_sum fun k hk => ?_; rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (z1_vpm_bounds k (by have := (mem_Icc.1 hk).1; omega) (mem_Icc.1 hk).2).2.1 (by positivity)
      have h2 := nat_div_one_le_rat (a := 99814663) (p := 93) (q := 1000) (by decide) (by decide)
      push_cast at h2; exact le_trans h1 h2
    have htl : ∑ k ∈ Icc (121 : ℕ) M, (k : ℝ) * vp k ≤ (7055 / 10000 : ℝ) * (2 * (913 / 10000)) := by
      have h1 : ∑ k ∈ Icc (121 : ℕ) M, (k : ℝ) * vp k ≤ (7055 / 10000 : ℝ) * ∑ k ∈ Icc (121 : ℕ) M, ((k : ℝ) * Real.sqrt k)⁻¹ := by
        rw [mul_sum]; refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
        have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos hkp (Real.sqrt_pos.2 hkp))]
        linarith only [hmt_p k (by omega), show (k : ℝ) * vp k * ((k : ℝ) * Real.sqrt k) = vp k * ((k : ℝ) ^ 2 * Real.sqrt k) by ring]
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_tail_le (N := 120) (M := M) (by decide)) (by norm_num))
      rw [show ((120 : ℕ) : ℝ) = 120 by norm_num, show (2 : ℝ) / Real.sqrt 120 = 2 * (Real.sqrt 120)⁻¹ by rw [div_eq_mul_inv]] at h2
      nlinarith only [h2, hsq120]
    linarith only [hsp, hmid, htl]
  have hkvr_e : ∀ M : ℕ, ∑ k ∈ Icc (41 : ℕ) M, (k : ℝ) * ve k ≤ 25 / 100000 := fun M => by
    have hsp : ∑ k ∈ Icc (41 : ℕ) M, (k : ℝ) * ve k ≤ (∑ k ∈ Icc (41 : ℕ) 120, (k : ℝ) * ve k) + ∑ k ∈ Icc (121 : ℕ) M, (k : ℝ) * ve k := by
      rw [← sum_union (Finset.disjoint_left.2 fun x a b => by rw [mem_Icc] at a b; omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => by rw [mem_Icc] at hx; rw [mem_union, mem_Icc, mem_Icc]; omega)
        fun x hx _ => mul_nonneg (by positivity) (hve_nn x (by rw [mem_union, mem_Icc, mem_Icc] at hx; omega))
    have hmid : ∑ k ∈ Icc (41 : ℕ) 120, (k : ℝ) * ve k ≤ 201 / 1000000 := by
      have ht : ∑ k ∈ Icc (1 : ℕ) 120, k * veHiTab.getD k 0 = 263410324 + 214867 := by rw [← sumUpTo_eq, hkvTotE]
      have h4 : ∑ k ∈ Icc (1 : ℕ) 40, k * veHiTab.getD k 0 = 263410324 := by rw [← sumUpTo_eq, hkvsE]
      rw [show Icc (1 : ℕ) 120 = Icc 1 40 ∪ Icc 41 120 by ext x; simp only [mem_Icc, mem_union]; omega,
          sum_union (Finset.disjoint_left.2 fun x a b => by rw [mem_Icc] at a b; omega), h4] at ht
      have hm : ∑ k ∈ Icc (41 : ℕ) 120, k * veHiTab.getD k 0 = 214867 := by omega
      have h1 : ∑ k ∈ Icc (41 : ℕ) 120, (k : ℝ) * ve k ≤ (214867 : ℝ) / (ONE_D : ℝ) := by
        rw [← show ((214867 : ℕ) : ℝ) = 214867 by norm_num, ← hm, Nat.cast_sum, sum_div]
        refine sum_le_sum fun k hk => ?_; rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (z1_veHi_le k (by have := (mem_Icc.1 hk).1; omega) (mem_Icc.1 hk).2) (by positivity)
      have h2 := nat_div_one_le_rat (a := 214867) (p := 201) (q := 1000000) (by decide) (by decide)
      push_cast at h2; exact le_trans h1 h2
    have htl : ∑ k ∈ Icc (121 : ℕ) M, (k : ℝ) * ve k ≤ (22 / 100000 : ℝ) * (2 * (913 / 10000)) := by
      have h1 : ∑ k ∈ Icc (121 : ℕ) M, (k : ℝ) * ve k ≤ (22 / 100000 : ℝ) * ∑ k ∈ Icc (121 : ℕ) M, ((k : ℝ) * Real.sqrt k)⁻¹ := by
        rw [mul_sum]; refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
        have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos hkp (Real.sqrt_pos.2 hkp))]
        linarith only [hmt_e k (by omega), show (k : ℝ) * ve k * ((k : ℝ) * Real.sqrt k) = ve k * ((k : ℝ) ^ 2 * Real.sqrt k) by ring]
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_tail_le (N := 120) (M := M) (by decide)) (by norm_num))
      rw [show ((120 : ℕ) : ℝ) = 120 by norm_num, show (2 : ℝ) / Real.sqrt 120 = 2 * (Real.sqrt 120)⁻¹ by rw [div_eq_mul_inv]] at h2
      nlinarith only [h2, hsq120]
    linarith only [hsp, hmid, htl]
  have h121_81 : Real.sqrt ((121 : ℝ) / 81) = 11 / 9 := by
    rw [show (121 : ℝ) / 81 = (11 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr25 : (((120 + 1 : ℕ) : ℝ) / ((120 + 1 - 40 : ℕ) : ℝ)) ^ 2 *
      Real.sqrt (((120 + 1 : ℕ) : ℝ) / ((120 + 1 - 40 : ℕ) : ℝ)) ≤ 273 / 100 := by
    rw [show ((120 + 1 : ℕ) : ℝ) = 121 by norm_num, show ((120 + 1 - 40 : ℕ) : ℝ) = 81 by norm_num, h121_81]; norm_num
  have hr15 : (((120 + 1 : ℕ) : ℝ) / ((120 + 1 - 40 : ℕ) : ℝ)) *
      Real.sqrt (((120 + 1 : ℕ) : ℝ) / ((120 + 1 - 40 : ℕ) : ℝ)) ≤ 183 / 100 := by
    rw [show ((120 + 1 : ℕ) : ℝ) = 121 by norm_num, show ((120 + 1 - 40 : ℕ) : ℝ) = 81 by norm_num, h121_81]; norm_num
  have hsq32 : 4 * Real.sqrt 2 ≤ 566 / 100 := by
    have h := Real.sqrt_le_iff.2 (show (0 : ℝ) ≤ 566 / 400 ∧ (2 : ℝ) ≤ (566 / 400) ^ 2 by norm_num)
    linarith only [h]
  have hsq8 : 2 * Real.sqrt 2 ≤ 283 / 100 := by
    have h := Real.sqrt_le_iff.2 (show (0 : ℝ) ≤ 283 / 200 ∧ (2 : ℝ) ≤ (283 / 200) ^ 2 by norm_num)
    linarith only [h]
  have hhp_hi := expRecHiWitness_sound (vR := vp) (vTab := vpHiTab) (hTab := hpHiTab) (N := 120)
    hvp_nn (fun k h1 h2 => (z1_vpm_bounds k h1 h2).2.1) (by decide)
    fun t h1 h2 => of_decide_eq_true (allRange1_eq_true z1_hpHi_ok t h1 h2)
  have hhp_lo := expRecLoWitness_sound (vR := vp) (vTab := vpLoTab) (hTab := hpLoTab) (N := 40)
    (fun k h1 h2 => (z1_vpm_bounds k h1 (by omega)).1) (by decide)
    fun t h1 h2 => of_decide_eq_true (allRange1_eq_true z1_hpLo_ok t h1 h2)
  have hhe_hi := expRecHiWitness_sound (vR := ve) (vTab := veHiTab) (hTab := heHiTab) (N := 120)
    hve_nn z1_veHi_le (by decide)
    fun t h1 h2 => of_decide_eq_true (allRange1_eq_true z1_heHi_ok t h1 h2)
  have hCp := rigorous_ch_bound (v := vp) (n_ex := 120) (k1 := 40)
    (mt := 7055 / 10000) (A := 47 / 45) (expA := 2843 / 1000)
    (kvs := 2054 / 1000) (kv_rest := 222 / 1000) (hs_sm_lo := 1835 / 1000)
    (r25 := 273 / 100) (r15 := 183 / 100) (sq32 := 566 / 100) (sq8 := 283 / 100)
    (eps := 57 / 1000) (C_h := 329 / 100)
    (by decide) (by decide) (by decide) hvp_nn (by norm_num) (by norm_num) (by norm_num)
    hmt_p hAp z1_exp_consts.1
    (by
      have h4 : ∑ k ∈ Icc (1 : ℕ) 40, k * vpHiTab.getD k 0 = 2205320635 := by rw [← sumUpTo_eq, hkvsP]
      have h1 : ∑ k ∈ Icc (1 : ℕ) 40, (k : ℝ) * vp k ≤ (2205320635 : ℝ) / (ONE_D : ℝ) := by
        rw [← show ((2205320635 : ℕ) : ℝ) = 2205320635 by norm_num, ← h4, Nat.cast_sum, sum_div]
        refine sum_le_sum fun k hk => ?_; rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (z1_vpm_bounds k (mem_Icc.1 hk).1 (by have := (mem_Icc.1 hk).2; omega)).2.1 (by positivity)
      have h2 := nat_div_one_le_rat (a := 2205320635) (p := 2054) (q := 1000) (by decide) (by decide)
      push_cast at h2; exact le_trans h1 h2)
    hkvr_p
    (by
      have h4 : ∑ t ∈ Icc (1 : ℕ) 40, hpLoTab.getD t 0 = 1970449783 := by rw [← sumUpTo_eq, hhsLoP]
      have h1 : (1835 / 1000 : ℝ) ≤ (1970449783 : ℝ) / (ONE_D : ℝ) := by
        have h := rat_le_nat_div_one (a := 1970449783) (p := 1835) (q := 1000) (by decide) (by decide)
        push_cast at h; exact h
      refine le_trans h1 ?_
      rw [← show ((1970449783 : ℕ) : ℝ) = 1970449783 by norm_num, ← h4, Nat.cast_sum, sum_div]
      exact sum_le_sum fun t ht => hhp_lo t (mem_Icc.1 ht).2)
    hr25 hr15 hsq32 hsq8 (by norm_num) (by norm_num) (by norm_num)
    (fun s h1 h2 => by
      have hb := allRange1_eq_true z1_base_ok s (by omega) h2
      rw [ite_eq_right (by omega : ¬ s < 60), Bool.and_eq_true, decide_eq_true_eq] at hb
      have hsq := allRange1_eq_true z1_sq_ok s (by omega) h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsq
      have hm := dyMulCe_sound (Real.sqrt_nonneg (s : ℝ))
        (show expRec vp s * (s : ℝ) ^ 2 ≤ ((hpHiTab.getD s 0 * s * s : ℕ) : ℝ) / (ONE_D : ℝ) by
          push_cast; rw [show ((hpHiTab.getD s 0 : ℝ) * (s : ℝ) * (s : ℝ)) / (ONE_D : ℝ) = ((hpHiTab.getD s 0 : ℝ) / (ONE_D : ℝ)) * (s : ℝ) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (hhp_hi s h2) (sq_nonneg _))
        (sqrt_le_of_lt_sq hsq.2)
      rw [← mul_assoc]; exact le_trans hm (nat_div_one_le_rat (by decide) hb.1))
  have hCe := rigorous_ch_bound (v := ve) (n_ex := 120) (k1 := 40)
    (mt := 22 / 100000) (A := 1 / 26) (expA := 104 / 100)
    (kvs := 246 / 1000) (kv_rest := 25 / 100000) (hs_sm_lo := 0)
    (r25 := 273 / 100) (r15 := 183 / 100) (sq32 := 566 / 100) (sq8 := 283 / 100)
    (eps := 1 / 100) (C_h := 11 / 20000)
    (by decide) (by decide) (by decide) hve_nn (by norm_num) (by norm_num) (by norm_num)
    hmt_e hAe z1_exp_consts.2
    (by
      have h4 : ∑ k ∈ Icc (1 : ℕ) 40, k * veHiTab.getD k 0 = 263410324 := by rw [← sumUpTo_eq, hkvsE]
      have h1 : ∑ k ∈ Icc (1 : ℕ) 40, (k : ℝ) * ve k ≤ (263410324 : ℝ) / (ONE_D : ℝ) := by
        rw [← show ((263410324 : ℕ) : ℝ) = 263410324 by norm_num, ← h4, Nat.cast_sum, sum_div]
        refine sum_le_sum fun k hk => ?_; rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (z1_veHi_le k (mem_Icc.1 hk).1 (by have := (mem_Icc.1 hk).2; omega)) (by positivity)
      have h2 := nat_div_one_le_rat (a := 263410324) (p := 246) (q := 1000) (by decide) (by decide)
      push_cast at h2; exact le_trans h1 h2)
    hkvr_e (sum_nonneg fun t _ => expRec_nonneg hve_nn t)
    hr25 hr15 hsq32 hsq8 (by norm_num) (by norm_num) (by norm_num)
    (fun s h1 h2 => by
      have hb := allRange1_eq_true z1_base_ok s (by omega) h2
      rw [ite_eq_right (by omega : ¬ s < 60), Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
      have hsq := allRange1_eq_true z1_sq_ok s (by omega) h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsq
      have hm := dyMulCe_sound (Real.sqrt_nonneg (s : ℝ))
        (show expRec ve s * (s : ℝ) ^ 2 ≤ ((heHiTab.getD s 0 * s * s : ℕ) : ℝ) / (ONE_D : ℝ) by
          push_cast; rw [show ((heHiTab.getD s 0 : ℝ) * (s : ℝ) * (s : ℝ)) / (ONE_D : ℝ) = ((heHiTab.getD s 0 : ℝ) / (ONE_D : ℝ)) * (s : ℝ) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (hhe_hi s h2) (sq_nonneg _))
        (sqrt_le_of_lt_sq hsq.2)
      rw [← mul_assoc]; exact le_trans hm (nat_div_one_le_rat (by decide) hb.2))
  exact ⟨hCp, hCe, hAp, hkvr_p⟩

/-- **Uniform Zone 1 Positivity (`d ≥ 165`, `t₁ = 3/2`):**
    Whenever `(𝔓_d)[m - 1] ≤ (3/2) (𝔓_d)[m]` (`0 ≤ m < d`), we have `a_{d, d-1-m} > 0`. -/
theorem zone1_pos_d_ge_165 :
    ∀ d : ℕ, 165 ≤ d → ∀ m : ℕ, m < d → Zone1Rat d m (3 / 2) → 0 < a_coeff d (d - 1 - m) := by
  intro d hd m hm hrat
  set vp : ℕ → ℝ := fun k => (5 / 2 : ℝ) * (jwQ k : ℝ)
  set vm : ℕ → ℝ := fun k => (1 / 2 : ℝ) * (jwQ k : ℝ)
  set ve : ℕ → ℝ := fun k => (5 / 2 : ℝ) * (emQ k : ℝ)
  obtain ⟨hCp, hCe, hAp, hkvr_p⟩ := z1_ch_bounds
  have hjw_ge5 : ∀ n : ℕ, 5 ≤ n → jwQ n = cBar4 n := fun n hn => by
    rcases n with _ | _ | _ | _ | _ | r <;> first | omega | rfl
  have hpow_sq_pos : ∀ n : ℕ, 0 < n → (0 : ℝ) < (n : ℝ) ^ 2 * Real.sqrt n := fun n hn => by
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact mul_pos (pow_pos hnp 2) (Real.sqrt_pos.2 hnp)
  have hO := one_d_pos
  have hcb_pos : (0 : ℝ) < (cBar4 d : ℝ) := by
    unfold cBar4; push_cast; exact mul_pos (by positivity) (by exact_mod_cast cCentral_pos (by omega))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd165 : (165 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hef : Real.sqrt (((d : ℝ) + 1 / 2) / (d : ℝ)) ≤ 10016 / 10000 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ hd_pos]; nlinarith only [hd165]⟩
  have h2sp : 2 * Real.sqrt Real.pi ≤ 3545 / 1000 := z1_pi_consts.2
  have hsq80 : (Real.sqrt (80 : ℝ))⁻¹ ≤ 112 / 1000 := by
    have h1 := inv_sqrt_le_of_sq_le (n := 80) (s := 9603838834) (by decide) (by decide)
    rw [show dyDivCe (ONE_D * ONE_D) 9603838834 = 120047986 by rfl, Nat.cast_ofNat] at h1
    have h2 := nat_div_one_le_rat (a := 120047986) (p := 112) (q := 1000) (by decide) (by decide)
    push_cast at h2; exact le_trans h1 h2
  have hsq32 : 4 * Real.sqrt 2 ≤ 566 / 100 := by
    have h := Real.sqrt_le_iff.2 (show (0 : ℝ) ≤ 566 / 400 ∧ (2 : ℝ) ≤ (566 / 400) ^ 2 by norm_num)
    linarith only [h]
  have hsq8 : 2 * Real.sqrt 2 ≤ 283 / 100 := by
    have h := Real.sqrt_le_iff.2 (show (0 : ℝ) ≤ 283 / 200 ∧ (2 : ℝ) ≤ (283 / 200) ^ 2 by norm_num)
    linarith only [h]
  have hvp_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ vp k := fun k hk => by
    dsimp only [vp]; refine mul_nonneg (by norm_num) ?_
    rcases k with _ | _ | _ | _ | _ | r <;> [omega; (unfold jwQ; norm_num); (unfold jwQ; norm_num);
      (unfold jwQ; norm_num); (unfold jwQ; norm_num);
      (show (0 : ℝ) ≤ (cBar4 (r + 5) : ℝ); unfold cBar4; push_cast; exact mul_nonneg (by positivity) (le_of_lt (by exact_mod_cast cCentral_pos (by omega))))]
  have hvm_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ vm k := fun k hk => by
    have := hvp_nn k hk; dsimp only [vp, vm] at *; linarith
  have hve_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ ve k := fun k _ => by
    dsimp only [ve]; unfold emQ; split_ifs
    · norm_num
    · push_cast; refine mul_nonneg (by norm_num) (sum_nonneg fun h hh => ?_)
      have hm := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors (mem_erase.1 hh).2))
        (Nat.pos_of_mem_divisors (mem_erase.1 hh).2)
      unfold cBar4; push_cast
      exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (le_of_lt (by exact_mod_cast cCentral_pos hm)))) (by positivity)
  have hhp_hi := expRecHiWitness_sound (vR := vp) (vTab := vpHiTab) (hTab := hpHiTab) (N := 120)
    hvp_nn (fun k h1 h2 => (z1_vpm_bounds k h1 h2).2.1) (by decide)
    fun t h1 h2 => of_decide_eq_true (allRange1_eq_true z1_hpHi_ok t h1 h2)
  have hhm_lo := expRecLoWitness_sound (vR := vm) (vTab := vmLoTab) (hTab := hmLoTab) (N := 120)
    (fun k h1 h2 => (z1_vpm_bounds k h1 h2).2.2) (by decide)
    fun t h1 h2 => of_decide_eq_true (allRange1_eq_true z1_hmLo_ok t h1 h2)
  have hhe_hi := expRecHiWitness_sound (vR := ve) (vTab := veHiTab) (hTab := heHiTab) (N := 120)
    hve_nn z1_veHi_le (by decide)
    fun t h1 h2 => of_decide_eq_true (allRange1_eq_true z1_heHi_ok t h1 h2)
  have hratio_mono : ∀ t : ℕ, t ≤ 80 → (d : ℝ) / ((d - t : ℕ) : ℝ) ≤ (165 : ℝ) / ((165 - t : ℕ) : ℝ) := by
    intro t ht; rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < d - t by omega)) (by exact_mod_cast (show 0 < 165 - t by omega))]
    have : d * (165 - t) ≤ 165 * (d - t) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm 165 d]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right t hd) (d * 165)
    exact_mod_cast this
  have hr15_le : ∀ t : ℕ, 1 ≤ t → t ≤ 80 →
      ((d : ℝ) / ((d - t : ℕ) : ℝ)) * Real.sqrt ((d : ℝ) / ((d - t : ℕ) : ℝ)) ≤ (r15wTab.getD t 0 : ℝ) / (ONE_D : ℝ) := by
    intro t h1 h2
    have hrm := hratio_mono t h2
    have hok := of_decide_eq_true (allRange1_eq_true z1_r15_ok t h1 h2)
    refine le_trans (mul_le_mul hrm (Real.sqrt_le_sqrt hrm) (Real.sqrt_nonneg _) (by positivity))
      (le_of_pow_le_z1 (q := 2) (by decide) (by positivity) ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_succ, div_pow, div_pow,
        div_le_div_iff₀ (by exact_mod_cast pow_pos (show 0 < 165 - t by omega) 3) (by positivity)]
    have hR : (165 ^ 3 * (ONE_D * ONE_D) : ℝ) ≤ (r15wTab.getD t 0 : ℝ) * (r15wTab.getD t 0 : ℝ) * ((165 - t : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast hok
    rw [show (2 : ℕ) + 1 = 3 by rfl, sq, sq]; exact hR
  have hr25_le : ∀ t : ℕ, 1 ≤ t → t ≤ 80 →
      ((d : ℝ) / ((d - t : ℕ) : ℝ)) ^ 2 * Real.sqrt ((d : ℝ) / ((d - t : ℕ) : ℝ)) ≤ (r25wTab.getD t 0 : ℝ) / (ONE_D : ℝ) := by
    intro t h1 h2
    have hrm := hratio_mono t h2
    have hok := of_decide_eq_true (allRange1_eq_true z1_r25_ok t h1 h2)
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hrm 2) (Real.sqrt_le_sqrt hrm) (Real.sqrt_nonneg _) (by positivity))
      (le_of_pow_le_z1 (q := 2) (by decide) (by positivity) ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, show 2 * 2 = 4 by rfl, ← pow_succ, div_pow, div_pow,
        div_le_div_iff₀ (by exact_mod_cast pow_pos (show 0 < 165 - t by omega) 5) (by positivity)]
    have hR : (165 ^ 5 * (ONE_D * ONE_D) : ℝ) ≤ (r25wTab.getD t 0 : ℝ) * (r25wTab.getD t 0 : ℝ) * ((165 - t : ℕ) : ℝ) ^ 5 := by
      exact_mod_cast hok
    rw [show (4 : ℕ) + 1 = 5 by rfl, sq, sq]; exact hR
  have hcb_ratio : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      (k : ℝ) * (cBar4 k : ℝ) / ((d : ℝ) * (cBar4 d : ℝ)) ≤
        (10016 / 10000 : ℝ) * (((d : ℝ) / (k : ℝ)) * Real.sqrt ((d : ℝ) / (k : ℝ))) := fun k hk1 hkd => by
    have wu := (z1_cBar4_wallis hk1).2; have wl := (z1_cBar4_wallis (show 1 ≤ d by omega)).1
    have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hsq_eq : Real.sqrt (Real.pi * ((d : ℝ) + 1 / 2)) / Real.sqrt (Real.pi * (k : ℝ)) =
        Real.sqrt (((d : ℝ) + 1 / 2) / (d : ℝ)) * Real.sqrt ((d : ℝ) / (k : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
      exact congrArg Real.sqrt (by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hd_pos, ne_of_gt hkp])
    calc (k : ℝ) * (cBar4 k : ℝ) / ((d : ℝ) * (cBar4 d : ℝ))
        ≤ (k : ℝ) * (1 / (2 * (k : ℝ) ^ 2 * Real.sqrt (Real.pi * (k : ℝ)))) /
            ((d : ℝ) * (1 / (2 * (d : ℝ) ^ 2 * Real.sqrt (Real.pi * ((d : ℝ) + 1 / 2))))) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left wu (le_of_lt hkp))
            (by positivity) (mul_le_mul_of_nonneg_left wl (le_of_lt hd_pos))
      _ = ((d : ℝ) / (k : ℝ)) * (Real.sqrt (Real.pi * ((d : ℝ) + 1 / 2)) / Real.sqrt (Real.pi * (k : ℝ))) := by
          field_simp [ne_of_gt hd_pos, ne_of_gt hkp,
            ne_of_gt (Real.sqrt_pos.2 (mul_pos Real.pi_pos hkp)),
            ne_of_gt (Real.sqrt_pos.2 (mul_pos Real.pi_pos (by linarith only [hd_pos])))]
      _ = Real.sqrt (((d : ℝ) + 1 / 2) / (d : ℝ)) * (((d : ℝ) / (k : ℝ)) * Real.sqrt ((d : ℝ) / (k : ℝ))) := by
          rw [hsq_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hef (by positivity)
  have hinv_cb_s : ∀ {s : ℕ} {C : ℝ}, 1 ≤ s → s ≤ d → 0 ≤ C →
      C / ((s : ℝ) ^ 2 * Real.sqrt s) / (cBar4 d : ℝ) ≤
        (3545 / 1000 : ℝ) * C * (10016 / 10000 : ℝ) * (((d : ℝ) / (s : ℝ)) ^ 2 * Real.sqrt ((d : ℝ) / (s : ℝ))) := by
    intro s C hs1 hsd hC
    have wl := (z1_cBar4_wallis (show 1 ≤ d by omega)).1
    have hsp : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    have hsq_eq : Real.sqrt (Real.pi * ((d : ℝ) + 1 / 2)) / Real.sqrt (s : ℝ) =
        Real.sqrt Real.pi * Real.sqrt (((d : ℝ) + 1 / 2) / (d : ℝ)) * Real.sqrt ((d : ℝ) / (s : ℝ)) := by
      rw [← Real.sqrt_mul (le_of_lt Real.pi_pos), ← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
      exact congrArg Real.sqrt (by field_simp [ne_of_gt hd_pos, ne_of_gt hsp])
    calc C / ((s : ℝ) ^ 2 * Real.sqrt s) / (cBar4 d : ℝ)
        ≤ C / ((s : ℝ) ^ 2 * Real.sqrt s) / (1 / (2 * (d : ℝ) ^ 2 * Real.sqrt (Real.pi * ((d : ℝ) + 1 / 2)))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) wl
      _ = (2 * Real.sqrt Real.pi) * C * Real.sqrt (((d : ℝ) + 1 / 2) / (d : ℝ)) *
            (((d : ℝ) / (s : ℝ)) ^ 2 * Real.sqrt ((d : ℝ) / (s : ℝ))) := by
          rw [div_div_eq_mul_div, div_one, show C / ((s : ℝ) ^ 2 * Real.sqrt s) *
            (2 * (d : ℝ) ^ 2 * Real.sqrt (Real.pi * ((d : ℝ) + 1 / 2))) = 2 * C * ((d : ℝ) / (s : ℝ)) ^ 2 *
            (Real.sqrt (Real.pi * ((d : ℝ) + 1 / 2)) / Real.sqrt s) by rw [div_pow]; field_simp [ne_of_gt hsp, ne_of_gt (Real.sqrt_pos.2 hsp)],
            hsq_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right h2sp hC) hef (Real.sqrt_nonneg _) (by positivity)) (by positivity)
  have hhm_lb : (616 / 1000 : ℝ) ≤ expRec vm d / (cBar4 d : ℝ) := by
    have hode := expRec_succ vm (d - 1); rw [show d - 1 + 1 = d by omega] at hode
    have hsub : ∑ t ∈ range 121, ((d - t : ℕ) : ℝ) * vm (d - t) * expRec vm t ≤
        ∑ k ∈ Icc (1 : ℕ) d, (k : ℝ) * vm k * expRec vm (d - k) := by
      have heq : ∑ t ∈ range 121, ((d - t : ℕ) : ℝ) * vm (d - t) * expRec vm t =
          ∑ k ∈ Icc (d - 120) d, (k : ℝ) * vm k * expRec vm (d - k) :=
        sum_bij (fun t _ => d - t) (fun t ht => mem_Icc.2 (by rw [mem_range] at ht; omega))
          (fun _ h₁ _ h₂ he => by rw [mem_range] at h₁ h₂; omega)
          (fun k hk => ⟨d - k, mem_range.2 (by rw [mem_Icc] at hk; omega), by rw [mem_Icc] at hk; omega⟩)
          (fun t ht => by rw [mem_range] at ht; rw [show d - (d - t) = t by omega])
      rw [heq]; exact sum_le_sum_of_subset_of_nonneg (fun k hk => mem_Icc.2 (by rw [mem_Icc] at hk; omega))
        fun k hk _ => mul_nonneg (mul_nonneg (by positivity) (hvm_nn k (mem_Icc.1 hk).1)) (expRec_nonneg hvm_nn _)
    have hterm : ∀ t ∈ range 121, (1 / 2 : ℝ) * ((d : ℝ) * (cBar4 d : ℝ)) * expRec vm t ≤
        ((d - t : ℕ) : ℝ) * vm (d - t) * expRec vm t := fun t ht => by
      rw [mem_range] at ht
      have hvm_eq : vm (d - t) = (1 / 2 : ℝ) * (cBar4 (d - t) : ℝ) := by
        dsimp only [vm]; rw [hjw_ge5 (d - t) (by omega)]
      rw [hvm_eq, show ((d - t : ℕ) : ℝ) * ((1 / 2 : ℝ) * (cBar4 (d - t) : ℝ)) =
        (1 / 2 : ℝ) * (((d - t : ℕ) : ℝ) * (cBar4 (d - t) : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_cBar4_antitone (by omega) (by omega)) (by norm_num))
        (expRec_nonneg hvm_nn t)
    have hsum_lo : (1322988145 : ℝ) / (ONE_D : ℝ) ≤ ∑ t ∈ range 121, expRec vm t := by
      have heq : ∑ t ∈ range 121, hmLoTab.getD t 0 = 1322988145 := by
        rw [show range 121 = insert 0 (Icc 1 120) by ext x; simp only [mem_range, mem_insert, mem_Icc]; omega,
            sum_insert (by simp), ← sumUpTo_eq, show hmLoTab.getD 0 0 = ONE_D by rfl, z1_sums_ok.2.2.2.2.2.2.2.1]
      rw [← show ((1322988145 : ℕ) : ℝ) = 1322988145 by norm_num, ← heq, Nat.cast_sum, sum_div]
      exact sum_le_sum fun t ht => hhm_lo t (by rw [mem_range] at ht; omega)
    have h616 : (616 / 1000 : ℝ) ≤ (1 / 2 : ℝ) * ((1322988145 : ℝ) / (ONE_D : ℝ)) := by
      have := rat_le_nat_div_one (a := 1322988145) (p := 1232) (q := 1000) (by decide) (by decide)
      push_cast at this; linarith only [this]
    rw [le_div_iff₀ hcb_pos]
    have h1 : (1 / 2 : ℝ) * ((d : ℝ) * (cBar4 d : ℝ)) * ((1322988145 : ℝ) / (ONE_D : ℝ)) ≤ (d : ℝ) * expRec vm d := by
      rw [hode]
      refine le_trans (le_trans ?_ (sum_le_sum hterm)) hsub
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum_lo (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h616 (mul_nonneg (le_of_lt hd_pos) (le_of_lt hcb_pos))
    nlinarith only [h1, h2, hd_pos]
  have hhp_ub : expRec vp d / (cBar4 d : ℝ) ≤
      (5 / 2 : ℝ) + (5 / 2) * (10016 / 10000) * (1898 / 1000) +
      (5 / 2) * (10016 / 10000) * (283 / 100) * ((329 / 100) * (2 / 240) * (112 / 1000)) +
      ((3545 / 1000) * (329 / 100) * (10016 / 10000) / 165) * ((2223 / 1000) + (566 / 100) * (222 / 1000)) := by
    have hode := expRec_succ vp (d - 1); rw [show d - 1 + 1 = d by omega] at hode
    rw [show expRec vp d / (cBar4 d : ℝ) = ((d : ℝ) * expRec vp d) / ((d : ℝ) * (cBar4 d : ℝ)) by
          field_simp [ne_of_gt hd_pos, ne_of_gt hcb_pos], hode, sum_div]
    set m0 := (d + 1) / 2
    have hpart : Icc (1 : ℕ) d = Icc 1 40 ∪ Icc 41 (m0 - 1) ∪ Icc m0 (d - 81) ∪ Icc (d - 80) (d - 1) ∪ {d} := by
      ext x; simp only [mem_Icc, mem_union, mem_singleton]; omega
    rw [hpart,
        sum_union (Finset.disjoint_left.2 fun x a b => by simp only [mem_union, mem_Icc, mem_singleton] at a b; omega),
        sum_union (Finset.disjoint_left.2 fun x a b => by simp only [mem_union, mem_Icc] at a b; omega),
        sum_union (Finset.disjoint_left.2 fun x a b => by simp only [mem_union, mem_Icc] at a b; omega),
        sum_union (Finset.disjoint_left.2 fun x a b => by simp only [mem_Icc] at a b; omega)]
    have h_d : ∑ k ∈ ({d} : Finset ℕ), (k : ℝ) * vp k * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ)) = 5 / 2 := by
      rw [sum_singleton, Nat.sub_self, expRec_zero, mul_one]
      have hvp_d : vp d = (5 / 2 : ℝ) * (cBar4 d : ℝ) := by
        dsimp only [vp]; rw [hjw_ge5 d (by omega)]
      rw [hvp_d]; field_simp [ne_of_gt hd_pos, ne_of_gt hcb_pos]
    have h_lg : ∑ k ∈ Icc (d - 80) (d - 1), (k : ℝ) * vp k * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ)) ≤
        (5 / 2 : ℝ) * (10016 / 10000) * (1898 / 1000) := by
      have hbij : ∑ k ∈ Icc (d - 80) (d - 1), (k : ℝ) * vp k * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ)) =
          ∑ t ∈ Icc (1 : ℕ) 80, ((d - t : ℕ) : ℝ) * vp (d - t) * expRec vp t / ((d : ℝ) * (cBar4 d : ℝ)) :=
        sum_bij (fun k _ => d - k) (fun k hk => mem_Icc.2 (by rw [mem_Icc] at hk; omega))
          (fun _ h₁ _ h₂ he => by rw [mem_Icc] at h₁ h₂; omega)
          (fun t ht => ⟨d - t, mem_Icc.2 (by rw [mem_Icc] at ht; omega), by rw [mem_Icc] at ht; omega⟩)
          (fun k hk => by rw [mem_Icc] at hk; rw [show d - (d - k) = k by omega])
      rw [hbij]
      have h1 : ∀ t ∈ Icc (1 : ℕ) 80,
          ((d - t : ℕ) : ℝ) * vp (d - t) * expRec vp t / ((d : ℝ) * (cBar4 d : ℝ)) ≤
            (5 / 2 : ℝ) * (10016 / 10000) * ((dyMulCe (hpHiTab.getD t 0) (r15wTab.getD t 0) : ℝ) / (ONE_D : ℝ)) := by
        intro t ht; rw [mem_Icc] at ht
        have hvp_t : vp (d - t) = (5 / 2 : ℝ) * (cBar4 (d - t) : ℝ) := by
          dsimp only [vp]; rw [hjw_ge5 (d - t) (by omega)]
        rw [hvp_t, show ((d - t : ℕ) : ℝ) * ((5 / 2 : ℝ) * (cBar4 (d - t) : ℝ)) * expRec vp t / ((d : ℝ) * (cBar4 d : ℝ)) =
          (5 / 2 : ℝ) * (((d - t : ℕ) : ℝ) * (cBar4 (d - t) : ℝ) / ((d : ℝ) * (cBar4 d : ℝ))) * expRec vp t by ring]
        have hr := hcb_ratio (d - t) (by omega) (by omega)
        have hdm := dyMulCe_sound (by positivity) (hhp_hi t (by omega)) (hr15_le t ht.1 ht.2)
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 5 / 2)) (expRec_nonneg hvp_nn t)
        calc _ ≤ (5 / 2 : ℝ) * (10016 / 10000) * (expRec vp t * (((d : ℝ) / ((d - t : ℕ) : ℝ)) * Real.sqrt ((d : ℝ) / ((d - t : ℕ) : ℝ)))) := by
              linarith only [hmul]
          _ ≤ _ := mul_le_mul_of_nonneg_left hdm (by norm_num)
      refine le_trans (sum_le_sum h1) ?_
      rw [← mul_sum, ← sum_div, ← Nat.cast_sum, show ∑ t ∈ Icc (1 : ℕ) 80, dyMulCe (hpHiTab.getD t 0) (r15wTab.getD t 0) = 2037649108 by
        rw [← sumUpTo_eq, z1_sums_ok.2.2.2.2.2.2.2.2.1]]
      exact mul_le_mul_of_nonneg_left (nat_div_one_le_rat (by decide) (by decide)) (by norm_num)
    have h_lgrem : ∑ k ∈ Icc m0 (d - 81), (k : ℝ) * vp k * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ)) ≤
        (5 / 2 : ℝ) * (10016 / 10000) * (283 / 100) * ((329 / 100) * (2 / 240) * (112 / 1000)) := by
      have h1 : ∀ k ∈ Icc m0 (d - 81),
          (k : ℝ) * vp k * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ)) ≤
            (5 / 2 : ℝ) * (10016 / 10000) * (283 / 100) * ((329 / 100) * (((d - k : ℕ) : ℝ) ^ 2 * Real.sqrt (d - k : ℕ))⁻¹) := by
        intro k hk; rw [mem_Icc] at hk
        have hvp_k : vp k = (5 / 2 : ℝ) * (cBar4 k : ℝ) := by
          dsimp only [vp]; rw [hjw_ge5 k (by omega)]
        have hdk2 : (d : ℝ) / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ (by exact_mod_cast (show 0 < k by omega))]; exact_mod_cast (show d ≤ 2 * k by omega)
        have h15 : ((d : ℝ) / (k : ℝ)) * Real.sqrt ((d : ℝ) / (k : ℝ)) ≤ 283 / 100 :=
          le_trans (mul_le_mul hdk2 (Real.sqrt_le_sqrt hdk2) (Real.sqrt_nonneg _) (by norm_num)) hsq8
        have hr := le_trans (hcb_ratio k (by omega) (by omega)) (mul_le_mul_of_nonneg_left h15 (by norm_num))
        have hcp := hCp (d - k) (by omega)
        have hce : expRec vp (d - k) ≤ (329 / 100) * (((d - k : ℕ) : ℝ) ^ 2 * Real.sqrt (d - k : ℕ))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (hpow_sq_pos (d - k) (by omega))]; exact hcp
        rw [hvp_k, show (k : ℝ) * ((5 / 2 : ℝ) * (cBar4 k : ℝ)) * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ)) =
          ((5 / 2 : ℝ) * ((k : ℝ) * (cBar4 k : ℝ) / ((d : ℝ) * (cBar4 d : ℝ)))) * expRec vp (d - k) by ring]
        exact mul_le_mul (by have := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 5 / 2); linarith only [this]) hce (expRec_nonneg hvp_nn _) (by norm_num)
      refine le_trans (sum_le_sum h1) ?_; rw [← mul_sum, ← mul_sum]
      have hbij : ∑ k ∈ Icc m0 (d - 81), (((d - k : ℕ) : ℝ) ^ 2 * Real.sqrt (d - k : ℕ))⁻¹ =
          ∑ t ∈ Icc (81 : ℕ) (d - m0), ((t : ℝ) ^ 2 * Real.sqrt t)⁻¹ :=
        sum_bij (fun k _ => d - k) (fun k hk => mem_Icc.2 (by rw [mem_Icc] at hk; omega))
          (fun _ h₁ _ h₂ he => by rw [mem_Icc] at h₁ h₂; omega)
          (fun t ht => ⟨d - t, mem_Icc.2 (by rw [mem_Icc] at ht; omega), by rw [mem_Icc] at ht; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      have htl := sum_inv_sq_mul_sqrt_tail_le (N := 80) (M := d - m0) (by decide)
      rw [show ((80 : ℕ) : ℝ) = 80 by norm_num, show (2 : ℝ) / 3 / (80 * Real.sqrt 80) = 2 / 240 * (Real.sqrt 80)⁻¹ by ring] at htl
      have htl' : ∑ t ∈ Icc (81 : ℕ) (d - m0), ((t : ℝ) ^ 2 * Real.sqrt t)⁻¹ ≤ 2 / 240 * (112 / 1000) := by
        nlinarith only [htl, hsq80]
      nlinarith only [htl']
    have h_sm1 : ∑ k ∈ Icc (1 : ℕ) 40, (k : ℝ) * vp k * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ)) ≤
        ((3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) / 165) * (2223 / 1000) := by
      have h1 : ∀ k ∈ Icc (1 : ℕ) 40,
          (k : ℝ) * vp k * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ)) ≤
            ((3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) / 165) *
              (((k * dyMulCe (vpHiTab.getD k 0) (r25wTab.getD k 0) : ℕ) : ℝ) / (ONE_D : ℝ)) := by
        intro k hk; rw [mem_Icc] at hk
        have hcp : expRec vp (d - k) ≤ (329 / 100) / (((d - k : ℕ) : ℝ) ^ 2 * Real.sqrt (d - k : ℕ)) := by
          rw [le_div_iff₀ (hpow_sq_pos (d - k) (by omega))]; exact hCp (d - k) (by omega)
        have hrat_s := le_trans (div_le_div_of_nonneg_right hcp (le_of_lt hcb_pos))
          (hinv_cb_s (s := d - k) (C := 329 / 100) (by omega) (by omega) (by norm_num))
        have hdm := dyMulCe_sound (by positivity) (z1_vpm_bounds k hk.1 (by omega)).2.1 (hr25_le k hk.1 (by omega))
        have hdinv : (d : ℝ)⁻¹ ≤ 1 / 165 := by rw [inv_eq_one_div, div_le_div_iff₀ hd_pos (by norm_num)]; linarith only [hd165]
        calc (k : ℝ) * vp k * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ))
            = (d : ℝ)⁻¹ * ((k : ℝ) * vp k) * (expRec vp (d - k) / (cBar4 d : ℝ)) := by ring
          _ ≤ (1 / 165) * ((k : ℝ) * vp k) * ((3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) *
                (((d : ℝ) / ((d - k : ℕ) : ℝ)) ^ 2 * Real.sqrt ((d : ℝ) / ((d - k : ℕ) : ℝ)))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hdinv (mul_nonneg (Nat.cast_nonneg k) (hvp_nn k hk.1)))
                hrat_s (div_nonneg (expRec_nonneg hvp_nn _) (le_of_lt hcb_pos))
                (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg k) (hvp_nn k hk.1)))
          _ = ((3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) / 165) *
                ((k : ℝ) * (vp k * (((d : ℝ) / ((d - k : ℕ) : ℝ)) ^ 2 * Real.sqrt ((d : ℝ) / ((d - k : ℕ) : ℝ))))) := by ring
          _ ≤ _ := by
              rw [Nat.cast_mul, show ((k : ℝ) * (dyMulCe (vpHiTab.getD k 0) (r25wTab.getD k 0) : ℝ)) / (ONE_D : ℝ) =
                (k : ℝ) * ((dyMulCe (vpHiTab.getD k 0) (r25wTab.getD k 0) : ℝ) / (ONE_D : ℝ)) by ring]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdm (Nat.cast_nonneg k)) (by norm_num)
      refine le_trans (sum_le_sum h1) ?_
      rw [← mul_sum, ← sum_div, ← Nat.cast_sum,
          show ∑ k ∈ Icc (1 : ℕ) 40, k * dyMulCe (vpHiTab.getD k 0) (r25wTab.getD k 0) = 2386657858 by rw [← sumUpTo_eq, z1_sums_ok.2.2.2.2.2.2.2.2.2.1]]
      exact mul_le_mul_of_nonneg_left (nat_div_one_le_rat (by decide) (by decide)) (by norm_num)
    have h_sm2 : ∑ k ∈ Icc (41 : ℕ) (m0 - 1), (k : ℝ) * vp k * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ)) ≤
        ((3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) / 165) * ((566 / 100) * (222 / 1000)) := by
      have h1 : ∀ k ∈ Icc (41 : ℕ) (m0 - 1),
          (k : ℝ) * vp k * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ)) ≤
            ((3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) / 165) * (566 / 100) * ((k : ℝ) * vp k) := by
        intro k hk; rw [mem_Icc] at hk
        have hcp : expRec vp (d - k) ≤ (329 / 100) / (((d - k : ℕ) : ℝ) ^ 2 * Real.sqrt (d - k : ℕ)) := by
          rw [le_div_iff₀ (hpow_sq_pos (d - k) (by omega))]; exact hCp (d - k) (by omega)
        have hdk2 : (d : ℝ) / ((d - k : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (by exact_mod_cast (show 0 < d - k by omega))]; exact_mod_cast (show d ≤ 2 * (d - k) by omega)
        have h25 : ((d : ℝ) / ((d - k : ℕ) : ℝ)) ^ 2 * Real.sqrt ((d : ℝ) / ((d - k : ℕ) : ℝ)) ≤ 566 / 100 :=
          le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hdk2 2) (Real.sqrt_le_sqrt hdk2) (Real.sqrt_nonneg _) (by norm_num))
            (by linarith only [hsq32])
        have hrat_s := le_trans (div_le_div_of_nonneg_right hcp (le_of_lt hcb_pos))
          (le_trans (hinv_cb_s (s := d - k) (C := 329 / 100) (by omega) (by omega) (by norm_num))
            (mul_le_mul_of_nonneg_left h25 (by norm_num)))
        have hdinv : (d : ℝ)⁻¹ ≤ 1 / 165 := by rw [inv_eq_one_div, div_le_div_iff₀ hd_pos (by norm_num)]; linarith only [hd165]
        calc (k : ℝ) * vp k * expRec vp (d - k) / ((d : ℝ) * (cBar4 d : ℝ))
            = (d : ℝ)⁻¹ * (expRec vp (d - k) / (cBar4 d : ℝ)) * ((k : ℝ) * vp k) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by
              have := mul_le_mul hdinv hrat_s (div_nonneg (expRec_nonneg hvp_nn _) (le_of_lt hcb_pos)) (by norm_num)
              linarith only [this]) (mul_nonneg (by positivity) (hvp_nn k (by omega)))
      refine le_trans (sum_le_sum h1) ?_; rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hkvr_p (m0 - 1)) (by norm_num)) (by norm_num)
    linarith only [h_d, h_lg, h_lgrem, h_sm1, h_sm2]
  have he_ub : (∑ s ∈ Icc (5 : ℕ) d, expRec ve s * expRec vp (d - s)) / (cBar4 d : ℝ) ≤
      (3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) *
        ((424 / 10000) + (566 / 100) * ((11 / 20000) * (2 / 240) * (112 / 1000))) +
      (3545 / 1000) * (11 / 20000) * (10016 / 10000) * (566 / 100) * (2843 / 1000) := by
    rw [sum_div]
    set m1 := d / 2
    rw [show Icc (5 : ℕ) d = Icc 5 80 ∪ Icc 81 m1 ∪ Icc (m1 + 1) d by ext x; simp only [mem_Icc, mem_union]; omega,
        sum_union (Finset.disjoint_left.2 fun x a b => by simp only [mem_union, mem_Icc] at a b; omega),
        sum_union (Finset.disjoint_left.2 fun x a b => by simp only [mem_Icc] at a b; omega)]
    have he1 : ∑ s ∈ Icc (5 : ℕ) 80, expRec ve s * expRec vp (d - s) / (cBar4 d : ℝ) ≤
        (3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) * (424 / 10000) := by
      have h1 : ∀ s ∈ Icc (5 : ℕ) 80, expRec ve s * expRec vp (d - s) / (cBar4 d : ℝ) ≤
          (3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) *
            ((dyMulCe (heHiTab.getD s 0) (r25wTab.getD s 0) : ℝ) / (ONE_D : ℝ)) := by
        intro s hs; rw [mem_Icc] at hs
        have hcp : expRec vp (d - s) ≤ (329 / 100) / (((d - s : ℕ) : ℝ) ^ 2 * Real.sqrt (d - s : ℕ)) := by
          rw [le_div_iff₀ (hpow_sq_pos (d - s) (by omega))]; exact hCp (d - s) (by omega)
        have hrat_s := le_trans (div_le_div_of_nonneg_right hcp (le_of_lt hcb_pos))
          (hinv_cb_s (s := d - s) (C := 329 / 100) (by omega) (by omega) (by norm_num))
        have hdm := dyMulCe_sound (by positivity) (hhe_hi s (by omega)) (hr25_le s (by omega) hs.2)
        rw [mul_div_assoc]
        calc expRec ve s * (expRec vp (d - s) / (cBar4 d : ℝ))
            ≤ expRec ve s * ((3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) *
                (((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2 * Real.sqrt ((d : ℝ) / ((d - s : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left hrat_s (expRec_nonneg hve_nn s)
          _ = (3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) *
                (expRec ve s * (((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2 * Real.sqrt ((d : ℝ) / ((d - s : ℕ) : ℝ)))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hdm (by norm_num)
      refine le_trans (sum_le_sum h1) ?_; rw [← mul_sum, ← sum_div, ← Nat.cast_sum]
      have hseq : ∑ s ∈ Icc (5 : ℕ) 80, dyMulCe (heHiTab.getD s 0) (r25wTab.getD s 0) = 45442783 := by
        rw [← z1_sums_ok.2.2.2.2.2.2.2.2.2.2, sumUpTo_eq,
            show Icc (1 : ℕ) 80 = Icc 1 4 ∪ Icc 5 80 by ext x; simp only [mem_Icc, mem_union]; omega,
            sum_union (Finset.disjoint_left.2 fun x a b => by rw [mem_Icc] at a b; omega)]
        rw [sum_eq_zero fun s hs => ite_eq_left (mem_Icc.1 hs).2, zero_add]
        exact sum_congr rfl fun s hs => (ite_eq_right (by have := (mem_Icc.1 hs).1; omega)).symm
      rw [hseq]; exact mul_le_mul_of_nonneg_left (nat_div_one_le_rat (by decide) (by decide)) (by norm_num)
    have he2 : ∑ s ∈ Icc (81 : ℕ) m1, expRec ve s * expRec vp (d - s) / (cBar4 d : ℝ) ≤
        (3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) *
          ((566 / 100) * ((11 / 20000) * (2 / 240) * (112 / 1000))) := by
      have h1 : ∀ s ∈ Icc (81 : ℕ) m1, expRec ve s * expRec vp (d - s) / (cBar4 d : ℝ) ≤
          (3545 / 1000 : ℝ) * (329 / 100) * (10016 / 10000) * (566 / 100) *
            ((11 / 20000) * ((s : ℝ) ^ 2 * Real.sqrt s)⁻¹) := by
        intro s hs; rw [mem_Icc] at hs
        have hcp : expRec vp (d - s) ≤ (329 / 100) / (((d - s : ℕ) : ℝ) ^ 2 * Real.sqrt (d - s : ℕ)) := by
          rw [le_div_iff₀ (hpow_sq_pos (d - s) (by omega))]; exact hCp (d - s) (by omega)
        have hds2 : (d : ℝ) / ((d - s : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (by exact_mod_cast (show 0 < d - s by omega))]; exact_mod_cast (show d ≤ 2 * (d - s) by omega)
        have h25 : ((d : ℝ) / ((d - s : ℕ) : ℝ)) ^ 2 * Real.sqrt ((d : ℝ) / ((d - s : ℕ) : ℝ)) ≤ 566 / 100 :=
          le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hds2 2) (Real.sqrt_le_sqrt hds2) (Real.sqrt_nonneg _) (by norm_num))
            (by linarith only [hsq32])
        have hrat_s := le_trans (div_le_div_of_nonneg_right hcp (le_of_lt hcb_pos))
          (le_trans (hinv_cb_s (s := d - s) (C := 329 / 100) (by omega) (by omega) (by norm_num))
            (mul_le_mul_of_nonneg_left h25 (by norm_num)))
        have hce : expRec ve s ≤ (11 / 20000) * ((s : ℝ) ^ 2 * Real.sqrt s)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (hpow_sq_pos s (by omega))]; exact hCe s (by omega)
        rw [mul_div_assoc, mul_comm (expRec ve s)]
        exact mul_le_mul hrat_s hce (expRec_nonneg hve_nn s) (by norm_num)
      refine le_trans (sum_le_sum h1) ?_; rw [← mul_sum, ← mul_sum]
      have htl := sum_inv_sq_mul_sqrt_tail_le (N := 80) (M := m1) (by decide)
      rw [show ((80 : ℕ) : ℝ) = 80 by norm_num, show (2 : ℝ) / 3 / (80 * Real.sqrt 80) = 2 / 240 * (Real.sqrt 80)⁻¹ by ring] at htl
      nlinarith only [htl, hsq80]
    have he3 : ∑ s ∈ Icc (m1 + 1) d, expRec ve s * expRec vp (d - s) / (cBar4 d : ℝ) ≤
        (3545 / 1000 : ℝ) * (11 / 20000) * (10016 / 10000) * (566 / 100) * (2843 / 1000) := by
      have h1 : ∀ s ∈ Icc (m1 + 1) d, expRec ve s * expRec vp (d - s) / (cBar4 d : ℝ) ≤
          (3545 / 1000 : ℝ) * (11 / 20000) * (10016 / 10000) * (566 / 100) * expRec vp (d - s) := by
        intro s hs; rw [mem_Icc] at hs
        have hce : expRec ve s ≤ (11 / 20000) / ((s : ℝ) ^ 2 * Real.sqrt s) := by
          rw [le_div_iff₀ (hpow_sq_pos s (by omega))]; exact hCe s (by omega)
        have hds2 : (d : ℝ) / (s : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (by exact_mod_cast (show 0 < s by omega))]; exact_mod_cast (show d ≤ 2 * s by omega)
        have h25 : ((d : ℝ) / (s : ℝ)) ^ 2 * Real.sqrt ((d : ℝ) / (s : ℝ)) ≤ 566 / 100 :=
          le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hds2 2) (Real.sqrt_le_sqrt hds2) (Real.sqrt_nonneg _) (by norm_num))
            (by linarith only [hsq32])
        have hrat_s := le_trans (div_le_div_of_nonneg_right hce (le_of_lt hcb_pos))
          (le_trans (hinv_cb_s (s := s) (C := 11 / 20000) (by omega) hs.2 (by norm_num))
            (mul_le_mul_of_nonneg_left h25 (by norm_num)))
        rw [show expRec ve s * expRec vp (d - s) / (cBar4 d : ℝ) = (expRec ve s / (cBar4 d : ℝ)) * expRec vp (d - s) by ring]
        exact mul_le_mul_of_nonneg_right hrat_s (expRec_nonneg hvp_nn _)
      refine le_trans (sum_le_sum h1) ?_; rw [← mul_sum]
      have hsum_vp : ∑ s ∈ Icc (m1 + 1) d, expRec vp (d - s) ≤ 2843 / 1000 := by
        have hbij : ∑ s ∈ Icc (m1 + 1) d, expRec vp (d - s) = ∑ t ∈ range (d - m1), expRec vp t :=
          sum_bij (fun s _ => d - s) (fun s hs => mem_range.2 (by rw [mem_Icc] at hs; omega))
            (fun _ h₁ _ h₂ he => by rw [mem_Icc] at h₁ h₂; omega)
            (fun t ht => ⟨d - t, mem_Icc.2 (by rw [mem_range] at ht; omega), by rw [mem_range] at ht; omega⟩)
            (fun _ _ => rfl)
        rw [hbij]
        have h := expRec_sum_le_exp hvp_nn (by norm_num : (0 : ℝ) ≤ 47 / 45) hAp (d - m1 - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ d - m1)] at h
        exact le_trans h z1_exp_consts.1
      exact mul_le_mul_of_nonneg_left hsum_vp (by norm_num)
    linarith only [he1, he2, he3]
  have hval_lt : ((1 / 5 : ℝ) * expRec vp d - expRec vm d +
      (1 / 5 : ℝ) * ∑ s ∈ Icc (5 : ℕ) d, expRec ve s * expRec vp (d - s)) / (cBar4 d : ℝ) < 1 := by
    rw [show ((1 / 5 : ℝ) * expRec vp d - expRec vm d +
          (1 / 5 : ℝ) * ∑ s ∈ Icc (5 : ℕ) d, expRec ve s * expRec vp (d - s)) / (cBar4 d : ℝ) =
        (1 / 5 : ℝ) * (expRec vp d / (cBar4 d : ℝ)) - (expRec vm d / (cBar4 d : ℝ)) +
        (1 / 5 : ℝ) * ((∑ s ∈ Icc (5 : ℕ) d, expRec ve s * expRec vp (d - s)) / (cBar4 d : ℝ)) by ring]
    linarith only [hhp_ub, hhm_lb, he_ub]
  have hpk_pos : (0 : ℝ) < ((PKernel d).coeff m : ℝ) := by
    exact_mod_cast PKernel_coeff_pos (by omega) hm
  have hlb := zone1_algebraic_lower_bound (by omega : 5 ≤ d) hm hrat
  have ha_pos : (0 : ℝ) < (a_coeff d (d - 1 - m) : ℝ) := lt_of_lt_of_le (mul_pos hpk_pos (by linarith only [hval_lt])) hlb
  exact_mod_cast ha_pos

private lemma a_coeff_top_pos_le_164 {d : ℕ} (h3 : 3 ≤ d) (h164 : d ≤ 164) :
    0 < a_coeff d (d - 1) := by
  have hO50 : (0 : ℝ) < (ONE50 : ℝ) := by norm_num [ONE50]
  have hu50 : ∀ n ≤ 164,
      (u50LoTab.getD n 0 : ℝ) / (ONE50 : ℝ) ≤ (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n ∧
      (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n ≤ (u50HiTab.getD n 0 : ℝ) / (ONE50 : ℝ) := by
    intro n; induction n with
    | zero =>
      intro _; simp only [Nat.mul_zero, Nat.choose_self, Nat.cast_one, pow_zero, div_one,
        show u50LoTab.getD 0 0 = ONE50 by rfl, show u50HiTab.getD 0 0 = ONE50 by rfl, div_self (ne_of_gt hO50)]
      exact ⟨le_refl _, le_refl _⟩
    | succ k ih =>
      intro hk; obtain ⟨ihl, ihu⟩ := ih (by omega); rw [centralBinom_norm_succ]
      have hok := allRange1_eq_true top_u50_ok (k + 1) (by omega) hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel,
        show 2 * (k + 1) = 2 * k + 2 by omega] at hok
      rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega] at hok
      constructor
      · refine le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hok.2) (le_of_lt hO50))
          (le_trans (div_le_div_of_nonneg_right (dyDivFl_sound (by omega : 0 < 2 * k + 2)) (le_of_lt hO50)) ?_)
        push_cast; rw [show ((u50LoTab.getD k 0 : ℝ) * (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) / (ONE50 : ℝ) =
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((u50LoTab.getD k 0 : ℝ) / (ONE50 : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left ihl (by positivity)
      · refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right (dyDivCe_sound (by omega : 0 < 2 * k + 2)) (le_of_lt hO50))
          (div_le_div_of_nonneg_right (by exact_mod_cast hok.1) (le_of_lt hO50)))
        push_cast; rw [show ((u50HiTab.getD k 0 : ℝ) * (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) / (ONE50 : ℝ) =
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((u50HiTab.getD k 0 : ℝ) / (ONE50 : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left ihu (by positivity)
  have hj50 : ∀ k, 1 ≤ k → k ≤ 164 →
      (j50LoTab.getD k 0 : ℝ) / (ONE50 : ℝ) ≤ (((JPoly k).eval 0 : ℚ) : ℝ) / (4 : ℝ) ^ k ∧
      (((JPoly k).eval 0 : ℚ) : ℝ) / (4 : ℝ) ^ k ≤ (j50HiTab.getD k 0 : ℝ) / (ONE50 : ℝ) := by
    intro k hk1 hk2
    have hok := allRange1_eq_true top_j50_ok k hk1 hk2
    simp only [Bool.and_eq_true, decide_eq_true_eq, sumUpTo_eq] at hok
    have hJ0 : (((JPoly k).eval 0 : ℚ) : ℝ) / (4 : ℝ) ^ k =
        (∑ h ∈ Icc (1 : ℕ) k, if k % h == 0 && (k - k / h) % 2 == 0 then
            (h.totient : ℝ) * ((Nat.choose (2 * (k / h)) (k / h) : ℝ) / (4 : ℝ) ^ (k / h)) /
              ((2 * k * k * 4 ^ (k - k / h) : ℕ) : ℝ) else 0) -
        (∑ h ∈ Icc (1 : ℕ) k, if k % h == 0 && (k - k / h) % 2 == 1 then
            (h.totient : ℝ) * ((Nat.choose (2 * (k / h)) (k / h) : ℝ) / (4 : ℝ) ^ (k / h)) /
              ((2 * k * k * 4 ^ (k - k / h) : ℕ) : ℝ) else 0) := by
      unfold JPoly; rw [ite_eq_right (by omega), eval_finset_sum_q, Rat.cast_sum, sum_div, ← sum_sub_distrib]
      have hdiv_eq : k.divisors = (Icc 1 k).filter (fun h => k % h == 0) := by
        ext h; simp only [Nat.mem_divisors, mem_filter, mem_Icc, beq_iff_eq]
        constructor
        · rintro ⟨hdvd, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), Nat.le_of_dvd (by omega) hdvd⟩, Nat.mod_eq_zero_of_dvd hdvd⟩
        · rintro ⟨⟨_, _⟩, hm⟩; exact ⟨Nat.dvd_of_mod_eq_zero hm, by omega⟩
      rw [hdiv_eq, Finset.sum_filter]
      refine sum_congr rfl fun h hh => ?_; rw [mem_Icc] at hh
      by_cases hmod : k % h = 0
      · have hdvd := Nat.dvd_of_mod_eq_zero hmod
        have hm1 : 1 ≤ k / h := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hh.1
        have hhm : (h : ℝ) * ((k / h : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
        have hsq : (h : ℝ) * (h : ℝ) * (2 * ((k / h : ℕ) : ℝ) * ((k / h : ℕ) : ℝ)) = 2 * (k : ℝ) * (k : ℝ) := by
          linear_combination 2 * ((h : ℝ) * ((k / h : ℕ) : ℝ) + (k : ℝ)) * hhm
        have h4s : (4 : ℝ) ^ k = (4 : ℝ) ^ (k / h) * (4 : ℝ) ^ (k - k / h) := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self k h)]
        simp only [hmod, beq_self_eq_true, Bool.true_and, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one,
          ← coeff_zero_eq_eval_zero, PKernel_coeff_zero hm1]
        unfold cCentral; push_cast
        have hmag : (h.totient : ℝ) / ((h : ℝ) * (h : ℝ)) *
            ((Nat.choose (2 * (k / h)) (k / h) : ℝ) / (2 * ((k / h : ℕ) : ℝ) * ((k / h : ℕ) : ℝ))) / (4 : ℝ) ^ k =
            (h.totient : ℝ) * ((Nat.choose (2 * (k / h)) (k / h) : ℝ) / (4 : ℝ) ^ (k / h)) /
              (2 * (k : ℝ) * (k : ℝ) * (4 : ℝ) ^ (k - k / h)) := by
          rw [h4s, show 2 * (k : ℝ) * (k : ℝ) = (h : ℝ) * (h : ℝ) * (2 * ((k / h : ℕ) : ℝ) * ((k / h : ℕ) : ℝ)) by linarith [hsq]]
          field_simp [Nat.cast_ne_zero.2 (show h ≠ 0 by omega), Nat.cast_ne_zero.2 (show k / h ≠ 0 by omega),
            show (4 : ℝ) ^ (k / h) ≠ 0 by positivity, show (4 : ℝ) ^ (k - k / h) ≠ 0 by positivity]
        rcases Nat.mod_two_eq_zero_or_one (k - k / h) with he | ho
        · simp only [he, beq_self_eq_true, ↓reduceIte, show ((0 : ℕ) == 1) = false by rfl, Bool.false_eq_true, sub_zero]
          rw [show ((0 : ℝ) - 1) ^ (k - k / h) = 1 by rw [show (0 : ℝ) - 1 = -1 by ring, neg_one_pow_eq_one_iff_even (by norm_num), Nat.even_iff]; exact he]
          linarith [hmag, show (h.totient : ℝ) / ((h : ℝ) * (h : ℝ)) * 1 * ((Nat.choose (2 * (k / h)) (k / h) : ℝ) / (2 * ((k / h : ℕ) : ℝ) * ((k / h : ℕ) : ℝ))) / (4 : ℝ) ^ k =
            (h.totient : ℝ) / ((h : ℝ) * (h : ℝ)) * ((Nat.choose (2 * (k / h)) (k / h) : ℝ) / (2 * ((k / h : ℕ) : ℝ) * ((k / h : ℕ) : ℝ))) / (4 : ℝ) ^ k by ring]
        · simp only [ho, beq_self_eq_true, ↓reduceIte, show ((1 : ℕ) == 0) = false by rfl, Bool.false_eq_true, zero_sub]
          rw [show (-1 : ℝ) ^ (k - k / h) = -1 by rw [neg_one_pow_eq_neg_one_iff_odd (by norm_num), Nat.odd_iff]; exact ho]
          linarith [hmag, show (h.totient : ℝ) / ((h : ℝ) * (h : ℝ)) * (-1) * ((Nat.choose (2 * (k / h)) (k / h) : ℝ) / (2 * ((k / h : ℕ) : ℝ) * ((k / h : ℕ) : ℝ))) / (4 : ℝ) ^ k =
            -((h.totient : ℝ) / ((h : ℝ) * (h : ℝ)) * ((Nat.choose (2 * (k / h)) (k / h) : ℝ) / (2 * ((k / h : ℕ) : ℝ) * ((k / h : ℕ) : ℝ))) / (4 : ℝ) ^ k) by ring]
      · simp [hmod]
    have hterm_bd : ∀ (p : ℕ),
        ((∑ h ∈ Icc (1 : ℕ) k, if k % h == 0 && (k - k / h) % 2 == p then
            phiFast h * u50LoTab.getD (k / h) 0 / (2 * k * k * 4 ^ (k - k / h)) else 0 : ℕ) : ℝ) / (ONE50 : ℝ) ≤
          ∑ h ∈ Icc (1 : ℕ) k, (if k % h == 0 && (k - k / h) % 2 == p then
            (h.totient : ℝ) * ((Nat.choose (2 * (k / h)) (k / h) : ℝ) / (4 : ℝ) ^ (k / h)) /
              ((2 * k * k * 4 ^ (k - k / h) : ℕ) : ℝ) else 0) ∧
        ∑ h ∈ Icc (1 : ℕ) k, (if k % h == 0 && (k - k / h) % 2 == p then
            (h.totient : ℝ) * ((Nat.choose (2 * (k / h)) (k / h) : ℝ) / (4 : ℝ) ^ (k / h)) /
              ((2 * k * k * 4 ^ (k - k / h) : ℕ) : ℝ) else 0) ≤
          ((∑ h ∈ Icc (1 : ℕ) k, if k % h == 0 && (k - k / h) % 2 == p then
            dyDivCe (phiFast h * u50HiTab.getD (k / h) 0) (2 * k * k * 4 ^ (k - k / h)) else 0 : ℕ) : ℝ) / (ONE50 : ℝ) := fun p => by
      rw [Nat.cast_sum, sum_div, Nat.cast_sum, sum_div]
      constructor <;> refine sum_le_sum fun h _ => ?_ <;> split_ifs
      · rw [phiFast_eq_totient]
        have hd := dyDivFl_sound (a := h.totient * u50LoTab.getD (k / h) 0) (b := 2 * k * k * 4 ^ (k - k / h)) (by positivity)
        refine le_trans (div_le_div_of_nonneg_right hd (le_of_lt hO50)) ?_
        rw [Nat.cast_mul, show (h.totient : ℝ) * (u50LoTab.getD (k / h) 0 : ℝ) / ((2 * k * k * 4 ^ (k - k / h) : ℕ) : ℝ) / (ONE50 : ℝ) =
          (h.totient : ℝ) * ((u50LoTab.getD (k / h) 0 : ℝ) / (ONE50 : ℝ)) / ((2 * k * k * 4 ^ (k - k / h) : ℕ) : ℝ) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu50 (k / h) (le_trans (Nat.div_le_self k h) hk2)).1 (by positivity)) (by positivity)
      · simp
      · rw [phiFast_eq_totient]
        have hd := dyDivCe_sound (a := h.totient * u50HiTab.getD (k / h) 0) (b := 2 * k * k * 4 ^ (k - k / h)) (by positivity)
        refine le_trans ?_ (div_le_div_of_nonneg_right hd (le_of_lt hO50))
        rw [Nat.cast_mul h.totient, show (h.totient : ℝ) * (u50HiTab.getD (k / h) 0 : ℝ) / ((2 * k * k * 4 ^ (k - k / h) : ℕ) : ℝ) / (ONE50 : ℝ) =
          (h.totient : ℝ) * ((u50HiTab.getD (k / h) 0 : ℝ) / (ONE50 : ℝ)) / ((2 * k * k * 4 ^ (k - k / h) : ℕ) : ℝ) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu50 (k / h) (le_trans (Nat.div_le_self k h) hk2)).2 (by positivity)) (by positivity)
      · simp
    obtain ⟨hp_l, hp_h⟩ := hterm_bd 0; obtain ⟨hn_l, hn_h⟩ := hterm_bd 1
    have hok_raw := allRange1_eq_true top_j50_ok k hk1 hk2
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, sumUpTo_eq, sumUpTo_eq, sumUpTo_eq, sumUpTo_eq] at hok_raw
    have hok1 : (j50LoTab.getD k 0 : ℝ) / (ONE50 : ℝ) +
        ((∑ h ∈ Icc (1 : ℕ) k, if k % h == 0 && (k - k / h) % 2 == 1 then
          dyDivCe (phiFast h * u50HiTab.getD (k / h) 0) (2 * k * k * 4 ^ (k - k / h)) else 0 : ℕ) : ℝ) / (ONE50 : ℝ) ≤
        ((∑ h ∈ Icc (1 : ℕ) k, if k % h == 0 && (k - k / h) % 2 == 0 then
          phiFast h * u50LoTab.getD (k / h) 0 / (2 * k * k * 4 ^ (k - k / h)) else 0 : ℕ) : ℝ) / (ONE50 : ℝ) := by
      rw [← add_div, ← Nat.cast_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast hok_raw.1) (le_of_lt hO50)
    have hok2 : ((∑ h ∈ Icc (1 : ℕ) k, if k % h == 0 && (k - k / h) % 2 == 0 then
          dyDivCe (phiFast h * u50HiTab.getD (k / h) 0) (2 * k * k * 4 ^ (k - k / h)) else 0 : ℕ) : ℝ) / (ONE50 : ℝ) ≤
        (j50HiTab.getD k 0 : ℝ) / (ONE50 : ℝ) +
        ((∑ h ∈ Icc (1 : ℕ) k, if k % h == 0 && (k - k / h) % 2 == 1 then
          phiFast h * u50LoTab.getD (k / h) 0 / (2 * k * k * 4 ^ (k - k / h)) else 0 : ℕ) : ℝ) / (ONE50 : ℝ) := by
      rw [← add_div, ← Nat.cast_add]; exact div_le_div_of_nonneg_right (by exact_mod_cast hok_raw.2) (le_of_lt hO50)
    rw [hJ0]; exact ⟨by linarith only [hp_l, hn_h, hok1], by linarith only [hp_h, hn_l, hok2]⟩
  have hr50 : ∀ n, 1 ≤ n → n ≤ 164 →
      (r50LoTab.getD n 0 : ℝ) / (ONE50 : ℝ) ≤ (a_coeff n (n - 1) : ℝ) / (4 : ℝ) ^ n ∧
      (a_coeff n (n - 1) : ℝ) / (4 : ℝ) ^ n ≤ (r50HiTab.getD n 0 : ℝ) / (ONE50 : ℝ) := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn1 hn2
      have hode := congrArg (fun P => ((P.eval 0 : ℚ) : ℝ) / (4 : ℝ) ^ n) (RPoly_ode hn1)
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_one, eval_finset_sum_q] at hode
      have hR0 : ∀ t : ℕ, 1 ≤ t → ((RPoly t).eval 0 : ℚ) = a_coeff t (t - 1) := fun t ht => by
        rw [← coeff_zero_eq_eval_zero, RPoly_coeff, ite_eq_left (show 0 < t by omega), Nat.sub_zero]
      rw [hR0 n hn1] at hode; push_cast at hode
      have hrec : (n : ℝ) * ((a_coeff n (n - 1) : ℝ) / (4 : ℝ) ^ n) =
          (n : ℝ) * ((((JPoly n).eval 0 : ℚ) : ℝ) / (4 : ℝ) ^ n) -
          ∑ k ∈ Icc (1 : ℕ) (n - 1), (k : ℝ) * ((((JPoly k).eval 0 : ℚ) : ℝ) / (4 : ℝ) ^ k) *
            ((a_coeff (n - k) (n - k - 1) : ℝ) / (4 : ℝ) ^ (n - k)) := by
        rw [show Icc (1 : ℕ) (n - 1) = Ico 1 n by ext x; simp only [mem_Icc, mem_Ico]; omega]
        rw [add_div, show (0 : ℝ) - 1 = -1 by ring, neg_one_mul, neg_div, ← sub_eq_add_neg, sum_div] at hode
        rw [show (n : ℝ) * ((a_coeff n (n - 1) : ℝ) / (4 : ℝ) ^ n) = (n : ℝ) * (a_coeff n (n - 1) : ℝ) / (4 : ℝ) ^ n by ring,
            hode, show (n : ℝ) * (((JPoly n).eval 0 : ℚ) : ℝ) / (4 : ℝ) ^ n = (n : ℝ) * ((((JPoly n).eval 0 : ℚ) : ℝ) / (4 : ℝ) ^ n) by ring]
        congr 1; refine sum_congr rfl fun k hk => ?_; rw [mem_Ico] at hk
        rw [hR0 (n - k) (by omega)]
        rw [show (4 : ℝ) ^ n = (4 : ℝ) ^ k * (4 : ℝ) ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]; ring
      have hok := allRange1_eq_true top_r50_ok n hn1 hn2
      simp only [Bool.and_eq_true, decide_eq_true_eq, sumUpTo_eq] at hok
      have hs_lo : ((∑ k ∈ Icc (1 : ℕ) (n - 1), if k < n then k * j50LoTab.getD k 0 * r50LoTab.getD (n - k) 0 else 0 : ℕ) : ℝ) /
          ((ONE50 : ℝ) * (ONE50 : ℝ)) ≤
          ∑ k ∈ Icc (1 : ℕ) (n - 1), (k : ℝ) * ((((JPoly k).eval 0 : ℚ) : ℝ) / (4 : ℝ) ^ k) *
            ((a_coeff (n - k) (n - k - 1) : ℝ) / (4 : ℝ) ^ (n - k)) := by
        rw [Nat.cast_sum, sum_div]; refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
        rw [ite_eq_left (by omega : k < n)]; push_cast
        rw [show (k : ℝ) * (j50LoTab.getD k 0 : ℝ) * (r50LoTab.getD (n - k) 0 : ℝ) / ((ONE50 : ℝ) * (ONE50 : ℝ)) =
          ((k : ℝ) * ((j50LoTab.getD k 0 : ℝ) / (ONE50 : ℝ))) * ((r50LoTab.getD (n - k) 0 : ℝ) / (ONE50 : ℝ)) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hj50 k hk.1 (by omega)).1 (by positivity))
          (ih (n - k) (by omega) (by omega) (by omega)).1 (by positivity)
          (mul_nonneg (by positivity) (le_trans (by positivity) (hj50 k hk.1 (by omega)).1))
      have hs_hi : ∑ k ∈ Icc (1 : ℕ) (n - 1), (k : ℝ) * ((((JPoly k).eval 0 : ℚ) : ℝ) / (4 : ℝ) ^ k) *
            ((a_coeff (n - k) (n - k - 1) : ℝ) / (4 : ℝ) ^ (n - k)) ≤
          ((∑ k ∈ Icc (1 : ℕ) (n - 1), if k < n then k * j50HiTab.getD k 0 * r50HiTab.getD (n - k) 0 else 0 : ℕ) : ℝ) /
          ((ONE50 : ℝ) * (ONE50 : ℝ)) := by
        rw [Nat.cast_sum, sum_div]; refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
        rw [ite_eq_left (by omega : k < n)]; push_cast
        rw [show (k : ℝ) * (j50HiTab.getD k 0 : ℝ) * (r50HiTab.getD (n - k) 0 : ℝ) / ((ONE50 : ℝ) * (ONE50 : ℝ)) =
          ((k : ℝ) * ((j50HiTab.getD k 0 : ℝ) / (ONE50 : ℝ))) * ((r50HiTab.getD (n - k) 0 : ℝ) / (ONE50 : ℝ)) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hj50 k hk.1 (by omega)).2 (by positivity))
          (ih (n - k) (by omega) (by omega) (by omega)).2
          (le_trans (by positivity) (ih (n - k) (by omega) (by omega) (by omega)).1) (by positivity)
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      obtain ⟨hjl, hjh⟩ := hj50 n hn1 hn2
      have hok1 : (n : ℝ) * ((r50LoTab.getD n 0 : ℝ) / (ONE50 : ℝ)) +
          ((∑ k ∈ Icc (1 : ℕ) (n - 1), if k < n then k * j50HiTab.getD k 0 * r50HiTab.getD (n - k) 0 else 0 : ℕ) : ℝ) / ((ONE50 : ℝ) * (ONE50 : ℝ)) ≤
          (n : ℝ) * ((j50LoTab.getD n 0 : ℝ) / (ONE50 : ℝ)) := by
        set sH := ∑ k ∈ Icc (1 : ℕ) (n - 1), if k < n then k * j50HiTab.getD k 0 * r50HiTab.getD (n - k) 0 else 0
        have hR : (r50LoTab.getD n 0 : ℝ) * ((n : ℝ) * (ONE50 : ℝ)) + (sH : ℝ) ≤
            (n : ℝ) * (j50LoTab.getD n 0 : ℝ) * (ONE50 : ℝ) := by exact_mod_cast hok.1.1
        rw [← mul_le_mul_iff_left₀ (mul_pos hO50 hO50)]
        field_simp [ne_of_gt hO50]; linarith only [hR]
      have hok2 : (n : ℝ) * ((j50HiTab.getD n 0 : ℝ) / (ONE50 : ℝ)) ≤
          (n : ℝ) * ((r50HiTab.getD n 0 : ℝ) / (ONE50 : ℝ)) +
          ((∑ k ∈ Icc (1 : ℕ) (n - 1), if k < n then k * j50LoTab.getD k 0 * r50LoTab.getD (n - k) 0 else 0 : ℕ) : ℝ) / ((ONE50 : ℝ) * (ONE50 : ℝ)) := by
        set sL := ∑ k ∈ Icc (1 : ℕ) (n - 1), if k < n then k * j50LoTab.getD k 0 * r50LoTab.getD (n - k) 0 else 0
        have hR : (n : ℝ) * (j50HiTab.getD n 0 : ℝ) * (ONE50 : ℝ) ≤
            (r50HiTab.getD n 0 : ℝ) * ((n : ℝ) * (ONE50 : ℝ)) + (sL : ℝ) := by exact_mod_cast hok.1.2
        rw [← mul_le_mul_iff_left₀ (mul_pos hO50 hO50)]
        field_simp [ne_of_gt hO50]; linarith only [hR]
      exact ⟨by nlinarith only [hrec, hs_hi, hjl, hok1, hnR], by nlinarith only [hrec, hs_lo, hjh, hok2, hnR]⟩
  have hok := allRange1_eq_true top_r50_ok d (by omega) h164
  simp only [Bool.and_eq_true, ite_eq_left h3, decide_eq_true_eq] at hok
  have hpos : (0 : ℝ) < (r50LoTab.getD d 0 : ℝ) / (ONE50 : ℝ) := div_pos (by exact_mod_cast hok.2) hO50
  have hle := (hr50 d (by omega) h164).1
  have ha_pos : (0 : ℝ) < (a_coeff d (d - 1) : ℝ) := by
    have := lt_of_lt_of_le hpos hle; rw [lt_div_iff₀ (by positivity)] at this; linarith
  exact_mod_cast ha_pos

/-- **Top-Coordinate Positivity (`MainTheorem3Statement` clause 4):**
    `a_{d, d-1} > 0` for every `d ≥ 3`. -/
theorem a_coeff_top_pos : ∀ d : ℕ, 3 ≤ d → 0 < a_coeff d (d - 1) := by
  intro d hd
  by_cases h : d ≤ 164
  · exact a_coeff_top_pos_le_164 hd h
  · simpa [Nat.sub_zero] using zone1_pos_d_ge_165 d (by omega) 0 (by omega)
      (by unfold Zone1Rat; rw [ite_eq_left rfl]; exact mul_nonneg (by norm_num) (PKernel_coeff_nonneg d 0))

end Permutahedra132213.LowerTailAndBook
