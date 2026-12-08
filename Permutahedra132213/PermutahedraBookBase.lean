import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic
import Permutahedra132213.Permutahedra132213Statement
import Permutahedra132213.PermutahedraFiniteCert

/-!
# Reversed Polynomials, Pointwise Convolution-Dominance & Stirling/Convexity Base

Provides the shared analytic base for `MainTheorem3Statement` in
`arXiv:2609.06096v2` (de Castro, flat `v2` numbering):
1. Reversed polynomials `RPoly d`, `JPoly n`, exponential ODE recurrence `RPoly_ode`,
   exact `JPoly 1..4` (`JPoly 4 = (27 + 29 X + 5 X^2 + 3 X^3) / 12`), and `|a_{d, d-1}| ≤ 4^d`.
2. **Pointwise Convolution-Dominance Lemma (`PKernel_conv_dominance`):**
   `[z^m](𝔓_n 𝔓_s) ≤ (c_n c_s / c_{n+s}) [z^m] 𝔓_{n+s}` for all `n, s ≥ 1, m ≥ 0`, plus
   single-kernel monotonicity and log-concavity of `𝔓_d`.
3. Integral-free tail bounds (`n^{-3/2}`, `n^{-5/2}`), Wallis/Stirling central binomial bounds,
   and convexity (midpoint/trapezoid) bounds on `binom((1+y)n - 1, n - 1)`.

*(Downstream: `rigorous_ch_bound` and `lower_tail_pos_d_ge_60` live in
`PermutahedraLowerTailAndBook.lean`; `zone1_pos_d_ge_165` and `a_coeff_top_pos` live in
`PermutahedraZoneOne.lean`.)*
-/

namespace Permutahedra132213.LowerTailAndBook

open Finset Polynomial Permutahedra132213.FiniteCert

/-! ### 1. Reversed Polynomials `PKernel`, `JPoly`, `RPoly` & Exact ODE -/

lemma eval_finset_sum_q (x : ℚ) {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) :
    (∑ a ∈ s, f a).eval x = ∑ a ∈ s, (f a).eval x :=
  map_sum (evalRingHom x) f s

lemma eval_finset_prod_q (x : ℚ) {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) :
    (∏ a ∈ s, f a).eval x = ∏ a ∈ s, (f a).eval x :=
  map_prod (evalRingHom x) f s

lemma coeff_finset_sum_q {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) (n : ℕ) :
    (∑ a ∈ s, f a).coeff n = ∑ a ∈ s, (f a).coeff n :=
  map_sum (lcoeff ℚ n) f s

lemma prod_Ico_one_eq_factorial (m : ℕ) : ∏ q ∈ Ico 1 (m + 1), q = m.factorial := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_Ico_succ_top (a := 1) (b := r + 1) (Nat.succ_pos r), ih, Nat.factorial_succ]
    ring

lemma prod_Ico_two_mul_sub (n : ℕ) (hn : 1 ≤ n) :
    ∏ q ∈ Ico 1 n, (2 * n - q) = (2 * n - 1).factorial / n.factorial := by
  refine Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero n) ?_
  have h1 : ∏ q ∈ Ico 1 (2 * n), q = (2 * n - 1).factorial := by
    have := prod_Ico_one_eq_factorial (2 * n - 1)
    rwa [show 2 * n - 1 + 1 = 2 * n by omega] at this
  have hsplit := Finset.prod_Ico_consecutive (f := fun q : ℕ => q) (m := 1) (n := n + 1) (k := 2 * n)
    (by omega) (by omega)
  rw [h1, prod_Ico_one_eq_factorial n] at hsplit
  rw [← hsplit, mul_comm]; congr 1
  refine prod_bij (fun q _ => 2 * n - q) ?_ ?_ ?_ ?_
  · intro q hq; rw [mem_Ico] at hq ⊢; omega
  · intro q₁ hq₁ q₂ hq₂ he; rw [mem_Ico] at hq₁ hq₂; omega
  · intro r hr; rw [mem_Ico] at hr; exact ⟨2 * n - r, mem_Ico.2 (by omega), by omega⟩
  · intro q _; rfl

lemma cCentral_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cCentral n := by
  unfold cCentral
  exact div_pos (by exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n))
    (by exact_mod_cast (show 0 < 2 * n * n by nlinarith))

lemma cCentral_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    cCentral n = ((n * n * (n - 1).factorial : ℕ) : ℚ)⁻¹ *
      ∏ q ∈ Ico 1 n, ((2 * n - q : ℕ) : ℚ) := by
  unfold cCentral
  have hprod := prod_Ico_two_mul_sub n hn
  have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega, mul_assoc] at hnat
  have h2n : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial := by
    have := Nat.factorial_succ (2 * n - 1); rwa [show 2 * n - 1 + 1 = 2 * n by omega] at this
  have hnf : n.factorial = n * (n - 1).factorial := by
    have := Nat.mul_factorial_pred (show n ≠ 0 by omega); exact this.symm
  have hmul_div : ((2 * n - 1).factorial / n.factorial) * n.factorial = (2 * n - 1).factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  have hkey : Nat.choose (2 * n) n * (n * (n - 1).factorial) =
      2 * n * (∏ q ∈ Ico 1 n, (2 * n - q)) := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) ?_
    calc Nat.choose (2 * n) n * (n * (n - 1).factorial) * n.factorial
        = Nat.choose (2 * n) n * (n.factorial * n.factorial) := by rw [← hnf]; ring
      _ = (2 * n) * (2 * n - 1).factorial := by rw [hnat, h2n]
      _ = 2 * n * ((2 * n - 1).factorial / n.factorial * n.factorial) := by rw [hmul_div]
      _ = 2 * n * (∏ q ∈ Ico 1 n, (2 * n - q)) * n.factorial := by rw [hprod]; ring
  have hkeyQ : (Nat.choose (2 * n) n : ℚ) * ((n : ℚ) * ((n - 1).factorial : ℚ)) =
      2 * (n : ℚ) * (∏ q ∈ Ico 1 n, ((2 * n - q : ℕ) : ℚ)) := by
    rw [← Nat.cast_prod]; exact_mod_cast hkey
  have hkeyQ' : (Nat.choose (2 * n) n : ℚ) * ((n - 1).factorial : ℚ) =
      2 * (∏ q ∈ Ico 1 n, ((2 * n - q : ℕ) : ℚ)) := by
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact mul_left_cancel₀ hn0 (by linear_combination hkeyQ)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hf0 : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast; field_simp [hn0, hf0]; linarith [hkeyQ']

lemma PKernel_coeff_zero {n : ℕ} (hn : 1 ≤ n) : (PKernel n).coeff 0 = cCentral n := by
  rw [coeff_zero_eq_eval_zero, PKernel, ite_eq_right (by omega), eval_mul, eval_C, eval_finset_prod_q]
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero]
  exact (cCentral_eq_prod hn).symm

lemma PKernel_eq_cCentral_mul_prod {n : ℕ} (hn : 1 ≤ n) :
    PKernel n = C (cCentral n) *
      ∏ q ∈ Ico 1 n, (1 + C ((q : ℚ) / ((2 * n - q : ℕ) : ℚ)) * X) := by
  rw [PKernel, ite_eq_right (by omega), cCentral_eq_prod hn, map_mul]
  rw [mul_assoc (C (((n * n * (n - 1).factorial : ℕ) : ℚ)⁻¹))]
  congr 1
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun q hq => ?_
  rw [mem_Ico] at hq
  have hne : ((2 * n - q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hne]

lemma coeff_mul_nonneg_q {P Q : Polynomial ℚ}
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) (m : ℕ) :
    0 ≤ (P * Q).coeff m := by
  rw [coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)

lemma coeff_prod_one_add_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∀ m, 0 ≤ (∏ i ∈ s, (1 + C (f i) * X)).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m; simp [coeff_one]; split_ifs <;> norm_num
  | @insert a s ha ih =>
    intro m; rw [Finset.prod_insert ha]
    refine coeff_mul_nonneg_q ?_ (ih fun i hi => hf i (mem_insert_of_mem hi)) m
    intro k; rw [coeff_add, coeff_one, coeff_C_mul, coeff_X]
    split_ifs <;> linarith [hf a (mem_insert_self a s)]

lemma PKernel_coeff_nonneg (n m : ℕ) : 0 ≤ (PKernel n).coeff m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [PKernel]
  · rw [PKernel_eq_cCentral_mul_prod hn, coeff_C_mul]
    exact mul_nonneg (le_of_lt (cCentral_pos hn))
      (coeff_prod_one_add_nonneg _ _ (fun _ _ => by positivity) m)

lemma PKernel_natDegree_le {n : ℕ} (hn : 1 ≤ n) : (PKernel n).natDegree ≤ n - 1 := by
  rw [PKernel_eq_cCentral_mul_prod hn]
  refine le_trans natDegree_mul_le ?_; rw [natDegree_C, zero_add]
  refine le_trans (natDegree_prod_le _ _) ?_
  have hterm : ∀ q ∈ Ico 1 n,
      (1 + C ((q : ℚ) / ((2 * n - q : ℕ) : ℚ)) * X).natDegree ≤ 1 := fun q _ =>
    le_trans (natDegree_add_le _ _)
      (max_le (by simp) (le_trans natDegree_mul_le (by simp)))
  have hsum_le : ∑ q ∈ Ico 1 n, (1 + C ((q : ℚ) / ((2 * n - q : ℕ) : ℚ)) * X).natDegree ≤
      ∑ _q ∈ Ico 1 n, (1 : ℕ) :=
    Finset.sum_le_sum (f := fun q : ℕ => (1 + C ((q : ℚ) / ((2 * n - q : ℕ) : ℚ)) * X).natDegree)
      (g := fun _ => (1 : ℕ)) hterm
  refine le_trans hsum_le ?_
  simp

lemma PKernel_coeff_eq_zero_of_ge {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    (PKernel n).coeff m = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (PKernel_natDegree_le hn) (by omega))

lemma PKernel_coeff_pos {n m : ℕ} (hn : 1 ≤ n) (hm : m < n) : 0 < (PKernel n).coeff m := by
  rw [PKernel_eq_cCentral_mul_prod hn, coeff_C_mul]
  refine mul_pos (cCentral_pos hn) ?_
  have hgen : ∀ (s : Finset ℕ) (f : ℕ → ℚ), (∀ i ∈ s, 0 < f i) →
      ∀ k ≤ s.card, 0 < (∏ i ∈ s, (1 + C (f i) * X)).coeff k := by
    classical
    intro s f hf
    induction s using Finset.induction_on with
    | empty => intro k hk; simp only [card_empty, Nat.le_zero] at hk; subst hk; simp
    | @insert a s ha ih =>
      intro k hk; rw [card_insert_of_notMem ha] at hk
      rw [Finset.prod_insert ha, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul]
      have hnn := coeff_prod_one_add_nonneg s f fun i hi => le_of_lt (hf i (mem_insert_of_mem hi))
      rcases k with _ | k'
      · simp only [coeff_X_mul_zero, mul_zero, add_zero]
        exact ih (fun i hi => hf i (mem_insert_of_mem hi)) 0 (Nat.zero_le _)
      · rw [coeff_X_mul]
        have h2 : 0 < f a * (∏ i ∈ s, (1 + C (f i) * X)).coeff k' :=
          mul_pos (hf a (mem_insert_self a s))
            (ih (fun i hi => hf i (mem_insert_of_mem hi)) k' (by omega))
        linarith [hnn (k' + 1)]
  refine hgen (Ico 1 n) (fun q => (q : ℚ) / ((2 * n - q : ℕ) : ℚ)) (fun q hq => ?_) m (by simp; omega)
  rw [mem_Ico] at hq
  exact div_pos (by exact_mod_cast (show 0 < q by omega))
    (by exact_mod_cast (show 0 < 2 * n - q by omega))

lemma PKernel_eval_eq_binom {m : ℕ} (hm : 1 ≤ m) {z : ℚ} (hz : z ≠ 1) :
    (PKernel m).eval z =
      ((m * m : ℕ) : ℚ)⁻¹ * (z - 1) ^ (m - 1) *
        (binomPoly ((1 + X) * C (m : ℚ) - 1) (m - 1)).eval (2 / (z - 1)) := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 hz
  unfold PKernel binomPoly
  rw [ite_eq_right (by omega), eval_mul, eval_C, eval_finset_prod_q, eval_mul, eval_C, eval_finset_prod_q]
  have h1 : (z - 1) ^ (m - 1) * ∏ j ∈ range (m - 1),
      eval (2 / (z - 1)) ((1 + X) * C (m : ℚ) - 1 - C (j : ℚ)) =
      ∏ q ∈ Ico 1 m, eval z (C ((2 * m - q : ℕ) : ℚ) + C (q : ℚ) * X) := by
    rw [show (z - 1) ^ (m - 1) = ∏ _j ∈ range (m - 1), (z - 1) by simp, ← Finset.prod_mul_distrib]
    refine prod_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
    · intro j₁ h₁ j₂ h₂ he; rw [mem_range] at h₁ h₂; omega
    · intro q hq; rw [mem_Ico] at hq; exact ⟨m - 1 - q, mem_range.2 (by omega), by omega⟩
    · intro j hj; rw [mem_range] at hj
      set q := m - 1 - j
      have hjq : (j : ℚ) = (m : ℚ) - 1 - (q : ℚ) := by
        have : ((j + 1 + q : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast (show j + 1 + q = m by omega)
        push_cast at this; linarith
      simp only [eval_sub, eval_mul, eval_add, eval_one, eval_X, eval_C,
        Nat.cast_sub (show q ≤ 2 * m by omega), Nat.cast_mul, Nat.cast_ofNat]
      rw [hjq]; field_simp [hz1]; ring
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hf0 : ((m - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  rw [← h1]; field_simp [hm0, hf0]

/-- Reversed connected polynomial `J_n(z) = ∑_{h ∣ n} (φ(h)/h^2) (z - 1)^{n - n/h} 𝔓_{n/h}(z)`
    (`v2` §8). -/
noncomputable def JPoly (n : ℕ) : Polynomial ℚ :=
  if n = 0 then 0
  else
    ∑ h ∈ n.divisors,
      C ((h.totient : ℚ) / ((h * h : ℕ) : ℚ)) * (X - 1) ^ (n - n / h) * PKernel (n / h)

/-- Reversed coordinate polynomial `ℛ_d(z) = ∑_{m=0}^{d-1} a_{d, d-1-m} z^m` (`v2` §8). -/
noncomputable def RPoly (d : ℕ) : Polynomial ℚ :=
  ∑ m ∈ range d, C (a_coeff d (d - 1 - m)) * X ^ m

lemma RPoly_coeff (d m : ℕ) :
    (RPoly d).coeff m = if m < d then a_coeff d (d - 1 - m) else 0 := by
  unfold RPoly; rw [coeff_finset_sum_q]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < d
  · rw [sum_eq_single m] <;> simp [hm]
    intro b _ hb; simp [Ne.symm hb]
  · rw [sum_eq_zero]
    · simp [hm]
    · intro b hb; rw [mem_range] at hb; simp [show m ≠ b by omega]

lemma RPoly_eval_eq_homog {d : ℕ} (hd : 1 ≤ d) {z : ℚ} (hz : z ≠ 1) :
    (RPoly d).eval z = (z - 1) ^ (d - 1) * (FPoly d).eval (2 / (z - 1)) := by
  by_cases hz0 : z = 0
  · subst hz0
    have h1 : (RPoly d).eval 0 = a_coeff d (d - 1) := by
      rw [← coeff_zero_eq_eval_zero, RPoly_coeff, ite_eq_left (by omega), Nat.sub_zero]
    rw [h1, show (0 : ℚ) - 1 = -1 by ring, show (2 : ℚ) / -1 = -2 by ring,
        Polynomial.eval_eq_sum_range' (n := d) (lt_of_le_of_lt (FPoly_natDegree_le hd) (by omega)),
        mul_sum]
    unfold a_coeff C_coeff; rw [show d - 1 + 1 = d by omega]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hq; rw [Nat.choose_self, Nat.cast_one, mul_one]
    have hpow : (-1 : ℚ) ^ (d - 1) * (-2 : ℚ) ^ q = (-1 : ℚ) ^ (d - 1 - q) * (2 : ℚ) ^ q := by
      rw [show (-2 : ℚ) ^ q = (-1 : ℚ) ^ q * (2 : ℚ) ^ q by rw [← mul_pow]; norm_num,
          ← mul_assoc, ← pow_add, show d - 1 + q = (d - 1 - q) + 2 * q by omega, pow_add, pow_mul]
      norm_num
    linear_combination (FPoly d).coeff q * hpow.symm
  · have hw1 : z⁻¹ ≠ 1 := fun h => hz (by rw [← inv_inv z, h, inv_one])
    have hA : (RPoly d).eval z = z ^ (d - 1) * (APoly d).eval z⁻¹ := by
      unfold RPoly APoly; rw [eval_finset_sum_q, eval_finset_sum_q, mul_sum]
      refine sum_bij (fun m _ => d - 1 - m) ?_ ?_ ?_ ?_
      · intro m hm; rw [mem_range] at hm ⊢; omega
      · intro m₁ h₁ m₂ h₂ he; rw [mem_range] at h₁ h₂; omega
      · intro j hj; rw [mem_range] at hj; exact ⟨d - 1 - j, mem_range.2 (by omega), by omega⟩
      · intro m hm; rw [mem_range] at hm
        simp only [eval_mul, eval_C, eval_pow, eval_X, inv_pow]
        have : z ^ (d - 1) = z ^ m * z ^ (d - 1 - m) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [this]; field_simp [hz0]
    rw [hA, APoly_eq_homog hd, eval_homog (FPoly_natDegree_le hd) hw1]
    have hsub : 2 * z⁻¹ / (1 - z⁻¹) = 2 / (z - 1) := by
      have : 1 - z⁻¹ ≠ 0 := sub_ne_zero.2 (Ne.symm hw1)
      have : z - 1 ≠ 0 := sub_ne_zero.2 hz
      field_simp [hz0]
    have hmul : z ^ (d - 1) * (1 - z⁻¹) ^ (d - 1) = (z - 1) ^ (d - 1) := by
      rw [← mul_pow]; congr 1; field_simp [hz0]
    rw [hsub, ← mul_assoc, hmul]

lemma JPoly_eval_eq_homog {n : ℕ} (hn : 1 ≤ n) {z : ℚ} (hz : z ≠ 1) :
    (JPoly n).eval z = (z - 1) ^ (n - 1) * (KPoly n).eval (2 / (z - 1)) := by
  unfold JPoly KPoly; simp only [show n ≠ 0 by omega, ↓reduceIte]
  rw [eval_finset_sum_q, eval_mul, eval_C, eval_finset_sum_q, mul_sum, mul_sum]
  refine sum_congr rfl fun h hh => ?_
  have hdvd := Nat.dvd_of_mem_divisors hh
  have hh_pos : 0 < h := Nat.pos_of_mem_divisors hh
  have hm_pos : 1 ≤ n / h := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hh_pos
  have hm_le : n / h ≤ n := Nat.div_le_self n h
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
  rw [PKernel_eval_eq_binom hm_pos hz,
      show (z - 1) ^ (n - 1) = (z - 1) ^ (n - n / h) * (z - 1) ^ (n / h - 1) by
        rw [← pow_add, show n - n / h + (n / h - 1) = n - 1 by omega]]
  have hhm : (h : ℚ) * ((n / h : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hsq : (h : ℚ) * (h : ℚ) * (((n / h : ℕ) : ℚ) * ((n / h : ℕ) : ℚ)) = (n : ℚ) * (n : ℚ) := by
    linear_combination ((h : ℚ) * ((n / h : ℕ) : ℚ) + (n : ℚ)) * hhm
  have hh0 : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm0 : ((n / h : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast; field_simp [hh0, hm0, hn0]
  rw [show (h : ℚ) ^ 2 * ((n / h : ℕ) : ℚ) ^ 2 = (n : ℚ) ^ 2 by nlinarith [hhm]]
  ring

/-- **Direct Reversed Exponential ODE (`v2` §8):**
    `d · ℛ_d(z) = d · J_d(z) + (z - 1) ∑_{k=1}^{d-1} k · J_k(z) · ℛ_{d-k}(z)`. -/
theorem RPoly_ode {d : ℕ} (hd : 1 ≤ d) :
    C (d : ℚ) * RPoly d =
      C (d : ℚ) * JPoly d + (X - 1) * ∑ k ∈ Ico 1 d, C (k : ℚ) * JPoly k * RPoly (d - k) := by
  apply poly_eq_of_eval_ne 1; intro z hz
  have hode := congrArg (fun P => P.eval (2 / (z - 1))) (FPoly_ode hd)
  rw [eval_mul, eval_C, eval_finset_sum_q] at hode
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_one]
  rw [eval_finset_sum_q, RPoly_eval_eq_homog hd hz, JPoly_eval_eq_homog hd hz]
  have hsplit : Icc 1 d = insert d (Ico 1 d) := by ext k; simp only [mem_Icc, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp), Nat.sub_self, FPoly_zero, eval_mul, eval_mul, eval_C,
      eval_one, mul_one] at hode
  rw [show (d : ℚ) * ((z - 1) ^ (d - 1) * (FPoly d).eval (2 / (z - 1))) =
      (z - 1) ^ (d - 1) * ((d : ℚ) * (FPoly d).eval (2 / (z - 1))) by ring,
      hode, mul_add, mul_sum, mul_sum]
  congr 1; · ring
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Ico] at hk; simp only [eval_mul, eval_C]
  rw [JPoly_eval_eq_homog hk.1 hz, RPoly_eval_eq_homog (by omega : 1 ≤ d - k) hz,
      show (z - 1) ^ (d - 1) = (z - 1) * (z - 1) ^ (k - 1) * (z - 1) ^ (d - k - 1) by
        rw [← pow_succ', ← pow_add, show k - 1 + 1 + (d - k - 1) = d - 1 by omega]]
  ring

lemma JPoly_one : JPoly 1 = 1 := by unfold JPoly PKernel; norm_num

lemma JPoly_two : JPoly 2 = C (1 / 2 : ℚ) * (1 + X) := by
  unfold JPoly PKernel
  rw [show Nat.divisors 2 = {1, 2} by decide, sum_pair (by decide)]
  simp only [show (2 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
    show Nat.totient 1 = 1 by decide, show Nat.totient 2 = 1 by decide,
    show Ico 1 2 = {1} by decide, show Ico 1 1 = ∅ by decide, prod_singleton, prod_empty]
  apply Polynomial.funext; intro x; simp; ring

lemma JPoly_three : JPoly 3 = C (1 / 3 : ℚ) * (4 + X + X ^ 2) := by
  unfold JPoly PKernel
  rw [show Nat.divisors 3 = {1, 3} by decide, sum_pair (by decide)]
  simp only [show (3 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
    show Nat.totient 1 = 1 by decide, show Nat.totient 3 = 2 by decide,
    show Ico 1 3 = {1, 2} by decide, show Ico 1 1 = ∅ by decide, prod_empty]
  rw [Finset.prod_pair (show (1 : ℕ) ≠ 2 by decide)]
  apply Polynomial.funext; intro x; simp; ring

lemma JPoly_four : JPoly 4 = C (1 / 12 : ℚ) * (27 + 29 * X + 5 * X ^ 2 + 3 * X ^ 3) := by
  unfold JPoly PKernel
  rw [show Nat.divisors 4 = {1, 2, 4} by decide, sum_insert (by decide), sum_pair (by decide)]
  simp only [show (4 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 0 by decide,
    ↓reduceIte, show Nat.totient 1 = 1 by decide, show Nat.totient 2 = 1 by decide,
    show Nat.totient 4 = 2 by decide, show Ico 1 4 = {1, 2, 3} by decide,
    show Ico 1 2 = {1} by decide, show Ico 1 1 = ∅ by decide,
    prod_singleton, prod_empty]
  rw [Finset.prod_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
      Finset.prod_pair (show (2 : ℕ) ≠ 3 by decide)]
  apply Polynomial.funext; intro x; simp; ring

lemma centralBinom_le_half_four_pow {m : ℕ} (hm : 1 ≤ m) :
    (Nat.choose (2 * m) m : ℝ) ≤ (1 / 2) * (4 : ℝ) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · norm_num [Nat.choose]
    · have hrec : (k' + 2) * Nat.choose (2 * (k' + 2)) (k' + 2) =
          (4 * (k' + 1) + 2) * Nat.choose (2 * (k' + 1)) (k' + 1) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show k' + 2 ≤ 2 * (k' + 2) by omega)
        rw [show 2 * (k' + 2) - (k' + 2) = k' + 2 by omega, mul_assoc] at h1
        have h2 := Nat.choose_mul_factorial_mul_factorial (show k' + 1 ≤ 2 * (k' + 1) by omega)
        rw [show 2 * (k' + 1) - (k' + 1) = k' + 1 by omega, mul_assoc] at h2
        have hf : (2 * (k' + 2)).factorial =
            (2 * k' + 4) * (2 * k' + 3) * (2 * (k' + 1)).factorial := by
          rw [show 2 * (k' + 2) = (2 * k' + 3) + 1 by omega, Nat.factorial_succ,
              show 2 * k' + 3 = (2 * (k' + 1)) + 1 by omega, Nat.factorial_succ]; ring
        refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (k' + 1).factorial * (k' + 1).factorial * (k' + 2)) ?_
        calc (k' + 2) * (2 * (k' + 2)).choose (k' + 2) * ((k' + 1).factorial * (k' + 1).factorial * (k' + 2))
            = (2 * (k' + 2)).choose (k' + 2) * ((k' + 2).factorial * (k' + 2).factorial) := by
              rw [Nat.factorial_succ (k' + 1)]; ring
          _ = (2 * k' + 4) * (2 * k' + 3) * ((2 * (k' + 1)).choose (k' + 1) *
              ((k' + 1).factorial * (k' + 1).factorial)) := by rw [h1, hf, h2]
          _ = (4 * (k' + 1) + 2) * (2 * (k' + 1)).choose (k' + 1) *
              ((k' + 1).factorial * (k' + 1).factorial * (k' + 2)) := by ring
      have hrecR : ((k' + 2 : ℕ) : ℝ) * (Nat.choose (2 * (k' + 2)) (k' + 2) : ℝ) =
          (4 * ((k' + 1 : ℕ) : ℝ) + 2) * (Nat.choose (2 * (k' + 1)) (k' + 1) : ℝ) := by exact_mod_cast hrec
      rw [pow_succ']
      have hch_nn : (0 : ℝ) ≤ (Nat.choose (2 * (k' + 1)) (k' + 1) : ℝ) := by positivity
      have hpos : (0 : ℝ) < ((k' + 2 : ℕ) : ℝ) := by positivity
      have hratio : 4 * ((k' + 1 : ℕ) : ℝ) + 2 ≤ 4 * ((k' + 2 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [ih (by omega)]

lemma abs_JPoly_eval_zero_le {n : ℕ} (hn : 1 ≤ n) :
    |(((JPoly n).eval 0 : ℚ) : ℝ)| ≤ (4 : ℝ) ^ n / (4 * (n : ℝ)) := by
  unfold JPoly; rw [ite_eq_right (by omega), eval_finset_sum_q, Rat.cast_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc ∑ h ∈ n.divisors, |((eval 0 (C ((h.totient : ℚ) / ((h * h : ℕ) : ℚ)) *
          (X - 1) ^ (n - n / h) * PKernel (n / h)) : ℚ) : ℝ)|
      ≤ ∑ h ∈ n.divisors, (h.totient : ℝ) * (4 : ℝ) ^ n / (4 * (n : ℝ) ^ 2) := by
        refine sum_le_sum fun h hh => ?_
        have hdvd := Nat.dvd_of_mem_divisors hh
        have hh_pos : 0 < h := Nat.pos_of_mem_divisors hh
        have hm_pos : 1 ≤ n / h := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hh_pos
        have hhm : (h : ℝ) * ((n / h : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one,
          ← coeff_zero_eq_eval_zero, PKernel_coeff_zero hm_pos]
        unfold cCentral; push_cast
        rw [show (0 : ℝ) - 1 = -1 by ring, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            mul_one, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hcb := centralBinom_le_half_four_pow hm_pos
        have h4le : (4 : ℝ) ^ (n / h) ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self n h)
        have hsq : (h : ℝ) * (h : ℝ) * (2 * ((n / h : ℕ) : ℝ) * ((n / h : ℕ) : ℝ)) = 2 * (n : ℝ) ^ 2 := by
          linear_combination 2 * ((h : ℝ) * ((n / h : ℕ) : ℝ) + (n : ℝ)) * hhm
        rw [div_mul_div_comm, hsq]
        have hnum : (h.totient : ℝ) * (Nat.choose (2 * (n / h)) (n / h) : ℝ) ≤
            (h.totient : ℝ) * ((1 / 2) * (4 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (le_trans hcb (by linarith)) (by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (show (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 by positivity)
        linarith [show (h.totient : ℝ) * ((1 / 2) * (4 : ℝ) ^ n) / (2 * (n : ℝ) ^ 2) =
          (h.totient : ℝ) * (4 : ℝ) ^ n / (4 * (n : ℝ) ^ 2) by ring]
    _ = (4 : ℝ) ^ n / (4 * (n : ℝ)) := by
        rw [← sum_div, ← sum_mul, show ∑ h ∈ n.divisors, (h.totient : ℝ) = (n : ℝ) by
          exact_mod_cast Nat.sum_totient n]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hn0]

/-- Elementary global bound `|a_{d, d-1}| ≤ 4^d` for all `d ≥ 1`. -/
lemma abs_a_coeff_top_le_four_pow {d : ℕ} (hd : 1 ≤ d) :
    |(a_coeff d (d - 1) : ℝ)| ≤ (4 : ℝ) ^ d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have h0 := congrArg (fun P => P.eval 0) (RPoly_ode hd)
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_one,
      show (0 : ℚ) - 1 = -1 by ring] at h0
    rw [eval_finset_sum_q, ← coeff_zero_eq_eval_zero, RPoly_coeff, ite_eq_left (by omega), Nat.sub_zero] at h0
    have h0R : (d : ℝ) * (a_coeff d (d - 1) : ℝ) =
        (d : ℝ) * (((JPoly d).eval 0 : ℚ) : ℝ) -
          ∑ k ∈ Ico 1 d, (k : ℝ) * (((JPoly k).eval 0 : ℚ) : ℝ) * (a_coeff (d - k) (d - k - 1) : ℝ) := by
      have hc := congrArg (Rat.cast (K := ℝ)) h0; push_cast at hc
      rw [hc, sub_eq_add_neg]; congr 1
      rw [neg_one_mul, ← sum_neg_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      simp only [eval_mul, eval_C, ← coeff_zero_eq_eval_zero, RPoly_coeff,
        ite_eq_left (show 0 < d - k by omega), Nat.sub_zero]; push_cast; ring
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hbound : (d : ℝ) * |(a_coeff d (d - 1) : ℝ)| ≤ (d : ℝ) * (4 : ℝ) ^ d := by
      calc (d : ℝ) * |(a_coeff d (d - 1) : ℝ)|
          = |(d : ℝ) * (a_coeff d (d - 1) : ℝ)| := by rw [abs_mul, abs_of_pos hd_pos]
        _ ≤ (d : ℝ) * |(((JPoly d).eval 0 : ℚ) : ℝ)| +
            ∑ k ∈ Ico 1 d, (k : ℝ) * |(((JPoly k).eval 0 : ℚ) : ℝ)| * |(a_coeff (d - k) (d - k - 1) : ℝ)| := by
            rw [h0R]
            refine le_trans (abs_sub _ _) (add_le_add (by rw [abs_mul, abs_of_pos hd_pos]) ?_)
            refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun k _ => ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (4 : ℝ) ^ d / 4 + ∑ _k ∈ Ico 1 d, (4 : ℝ) ^ d / 4 := by
            refine add_le_add ?_ (sum_le_sum fun k hk => ?_)
            · have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
              calc (d : ℝ) * |(((JPoly d).eval 0 : ℚ) : ℝ)|
                  ≤ (d : ℝ) * ((4 : ℝ) ^ d / (4 * (d : ℝ))) :=
                    mul_le_mul_of_nonneg_left (abs_JPoly_eval_zero_le hd) (le_of_lt hd_pos)
                _ = (4 : ℝ) ^ d / 4 := by field_simp [hd0]
            · rw [mem_Ico] at hk
              have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
              calc (k : ℝ) * |(((JPoly k).eval 0 : ℚ) : ℝ)| * |(a_coeff (d - k) (d - k - 1) : ℝ)|
                  ≤ (k : ℝ) * ((4 : ℝ) ^ k / (4 * (k : ℝ))) * (4 : ℝ) ^ (d - k) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (abs_JPoly_eval_zero_le hk.1) (by positivity))
                      (ih (d - k) (by omega) (by omega)) (abs_nonneg _) (by positivity)
                _ = ((4 : ℝ) ^ k * (4 : ℝ) ^ (d - k)) / 4 := by field_simp [hk0]
                _ = (4 : ℝ) ^ d / 4 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        _ = (d : ℝ) * ((4 : ℝ) ^ d / 4) := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]; ring
        _ ≤ (d : ℝ) * (4 : ℝ) ^ d := by nlinarith [show (0 : ℝ) < (4 : ℝ) ^ d by positivity]
    nlinarith

/-! ### 2. Pointwise Convolution-Dominance Lemma (`PKernel_conv_dominance`) & Log-Concavity -/

private lemma list_prod_one_add_nonneg : ∀ (l : List ℚ), (∀ x ∈ l, 0 ≤ x) →
    ∀ m, 0 ≤ (l.map (fun a => 1 + C a * X)).prod.coeff m
  | [], _, m => by simp [coeff_one]; split_ifs <;> norm_num
  | a :: t, h, m => by
    simp only [List.map_cons, List.prod_cons]
    refine coeff_mul_nonneg_q (fun k => ?_)
      (list_prod_one_add_nonneg t (fun x hx => h x (by simp [hx]))) m
    rw [coeff_add, coeff_one, coeff_C_mul, coeff_X]
    split_ifs <;> linarith [h a (by simp)]

private lemma list_prod_one_add_mono : ∀ (l₁ l₂ : List ℚ), l₁.length = l₂.length →
    (∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), 0 ≤ l₁[i] ∧ l₁[i] ≤ l₂[i]) →
    ∀ m, (l₁.map (fun a => 1 + C a * X)).prod.coeff m ≤
         (l₂.map (fun a => 1 + C a * X)).prod.coeff m
  | [], [], _, _, _ => le_refl _
  | a :: t₁, b :: t₂, hlen, hle, m => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hab : 0 ≤ a ∧ a ≤ b := hle 0 (by simp) (by simp)
    have ht : ∀ i (h₁ : i < t₁.length) (h₂ : i < t₂.length), 0 ≤ t₁[i] ∧ t₁[i] ≤ t₂[i] :=
      fun i h₁ h₂ => hle (i + 1) (by simp [h₁]) (by simp [h₂])
    have ih := list_prod_one_add_mono t₁ t₂ hlen ht
    have hnn₁ : ∀ k, 0 ≤ (t₁.map (fun x => 1 + C x * X)).prod.coeff k :=
      list_prod_one_add_nonneg t₁ fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact (ht i hi (hlen ▸ hi)).1
    simp only [List.map_cons, List.prod_cons, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul]
    rcases m with _ | m'
    · simp only [coeff_X_mul_zero, mul_zero, add_zero]; exact ih 0
    · simp only [coeff_X_mul]
      exact add_le_add (ih (m' + 1)) (mul_le_mul hab.2 (ih m') (hnn₁ m') (le_trans hab.1 hab.2))

private lemma list_sorted_getElem_le_of_count {l : List ℚ} (hs : l.Pairwise (· ≤ ·))
    {i : ℕ} (hi : i < l.length) {x : ℚ}
    (hcnt : i + 1 ≤ (l.filter (fun y => decide (y ≤ x))).length) :
    l[i] ≤ x := by
  by_contra hgt; push Not at hgt
  have hsub : (l.filter (fun y => decide (y ≤ x))).length ≤ i := by
    rw [← List.take_append_drop i l, List.filter_append, List.length_append]
    have hdrop : (l.drop i).filter (fun y => decide (y ≤ x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      simp only [decide_eq_true_eq, not_le]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_drop]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simpa using hgt
      · have hij_lt : i + j < l.length := by rw [List.length_drop] at hj; omega
        exact lt_of_lt_of_le hgt (List.pairwise_iff_getElem.1 hs i (i + j) hi hij_lt (by omega))
    rw [hdrop, List.length_nil, add_zero]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
  omega

private lemma nat_floor_sum_ge {n s t : ℕ} (hns : 0 < n + s) :
    t ≤ (n * (t + 1)) / (n + s) + (s * (t + 1)) / (n + s) := by
  have hmod1 : (n * (t + 1)) % (n + s) < n + s := Nat.mod_lt _ hns
  have hmod2 : (s * (t + 1)) % (n + s) < n + s := Nat.mod_lt _ hns
  have hdiv1 := Nat.div_add_mod (n * (t + 1)) (n + s)
  have hdiv2 := Nat.div_add_mod (s * (t + 1)) (n + s)
  nlinarith

private lemma list_map_ratio_count (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M) (t : ℕ) (ht : t + 1 < M) :
    (n * (t + 1)) / M ≤
      ((List.range (n - 1)).map (fun k => ((k + 1 : ℕ) : ℚ) / (n : ℚ))
        |>.filter (fun y => decide (y ≤ ((t + 1 : ℕ) : ℚ) / (M : ℚ)))).length := by
  set c := (n * (t + 1)) / M
  have hc_lt : c < n := (Nat.div_lt_iff_lt_mul hM).2 (by nlinarith)
  rw [List.filter_map, List.length_map]
  have htake : List.range c = (List.range (n - 1)).take c := by
    rw [List.take_range]; simp [show min c (n - 1) = c by omega]
  calc c = (List.range c).length := List.length_range.symm
    _ = ((List.range c).filter (fun k => decide (((k + 1 : ℕ) : ℚ) / (n : ℚ) ≤
          ((t + 1 : ℕ) : ℚ) / (M : ℚ)))).length := by
        congr 1; symm; rw [List.filter_eq_self]
        intro k hk; rw [List.mem_range] at hk
        simp only [decide_eq_true_eq]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnat : (k + 1) * M ≤ (t + 1) * n := by
          calc (k + 1) * M ≤ c * M := Nat.mul_le_mul_right M (by omega)
            _ = M * ((n * (t + 1)) / M) := by ring
            _ ≤ n * (t + 1) := Nat.mul_div_le _ _
            _ = (t + 1) * n := by ring
        exact_mod_cast hnat
    _ ≤ ((List.range (n - 1)).filter (fun k => decide (((k + 1 : ℕ) : ℚ) / (n : ℚ) ≤
          ((t + 1 : ℕ) : ℚ) / (M : ℚ)))).length := by
        rw [← List.take_append_drop c (List.range (n - 1)), List.filter_append,
            List.length_append, ← htake]; omega

private lemma ratio_transform_mono {u v : ℚ} (hv : v < 2) (huv : u ≤ v) :
    u / (2 - u) ≤ v / (2 - v) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma finset_prod_Ico_eq_list_range (n : ℕ) (f : ℕ → Polynomial ℚ) :
    ∏ q ∈ Ico 1 n, f q = ((List.range (n - 1)).map (fun k => f (k + 1))).prod := by
  rcases n with _ | n'
  · simp
  · rw [show n' + 1 - 1 = n' by omega]
    induction n' with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_Ico_succ_top (a := 1) (b := r + 1) (by omega), ih,
          List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- **Pointwise Convolution-Dominance Lemma (`MainTheorem3Statement` clause 1):**
    For all `n, s ≥ 1` and `m ≥ 0`,
    `[z^m](𝔓_n 𝔓_s) ≤ (c_n c_s / c_{n+s}) [z^m] 𝔓_{n+s}`. -/
theorem PKernel_conv_dominance :
    ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∀ m : ℕ,
      (PKernel n * PKernel s).coeff m ≤
        (cCentral n * cCentral s / cCentral (n + s)) * (PKernel (n + s)).coeff m := by
  intro n s hn hs m
  have hns : 1 ≤ n + s := by omega
  rw [PKernel_eq_cCentral_mul_prod hn, PKernel_eq_cCentral_mul_prod hs,
      PKernel_eq_cCentral_mul_prod hns]
  have hrew : C (cCentral n) * (∏ q ∈ Ico 1 n, (1 + C ((q : ℚ) / ((2 * n - q : ℕ) : ℚ)) * X)) *
      (C (cCentral s) * (∏ q ∈ Ico 1 s, (1 + C ((q : ℚ) / ((2 * s - q : ℕ) : ℚ)) * X))) =
      C (cCentral n * cCentral s) *
        ((∏ q ∈ Ico 1 n, (1 + C ((q : ℚ) / ((2 * n - q : ℕ) : ℚ)) * X)) *
         (∏ q ∈ Ico 1 s, (1 + C ((q : ℚ) / ((2 * s - q : ℕ) : ℚ)) * X))) := by
    rw [map_mul]; ring
  rw [hrew, coeff_C_mul, coeff_C_mul, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt (cCentral_pos hns))]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (mul_pos (cCentral_pos hn) (cCentral_pos hs)))
  have htrans : ∀ (k N : ℕ), 1 ≤ N → k + 1 < N →
      ((k + 1 : ℕ) : ℚ) / ((2 * N - (k + 1) : ℕ) : ℚ) =
        (((k + 1 : ℕ) : ℚ) / (N : ℚ)) / (2 - ((k + 1 : ℕ) : ℚ) / (N : ℚ)) := fun k N hN hk => by
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsub : ((2 * N - (k + 1) : ℕ) : ℚ) = 2 * (N : ℚ) - ((k + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hne : 2 * (N : ℚ) - ((k + 1 : ℕ) : ℚ) ≠ 0 := by
      rw [← hsub]; exact Nat.cast_ne_zero.2 (by omega)
    have hne2 : 2 - ((k + 1 : ℕ) : ℚ) / (N : ℚ) ≠ 0 := by
      rw [show (2 : ℚ) - ((k + 1 : ℕ) : ℚ) / (N : ℚ) = (2 * (N : ℚ) - ((k + 1 : ℕ) : ℚ)) / (N : ℚ) by
        field_simp [hN0]]
      exact div_ne_zero hne hN0
    rw [hsub]; field_simp [hN0, hne, hne2]
  let lA : List ℚ :=
    (List.range (n - 1)).map (fun k => ((k + 1 : ℕ) : ℚ) / (n : ℚ)) ++
    (List.range (s - 1)).map (fun k => ((k + 1 : ℕ) : ℚ) / (s : ℚ))
  let lAs : List ℚ := lA.mergeSort (fun a b => decide (a ≤ b))
  let lB : List ℚ := (List.range (n + s - 2)).map (fun k => ((k + 2 : ℕ) : ℚ) / ((n + s : ℕ) : ℚ))
  have hperm : lAs.Perm lA := List.mergeSort_perm lA _
  have hsort_b : lAs.Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (le := fun a b : ℚ => decide (a ≤ b))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by
        rw [Bool.or_eq_true]
        rcases le_total a b with h | h
        · left; exact decide_eq_true h
        · right; exact decide_eq_true h) lA
  have hsort : lAs.Pairwise (· ≤ ·) := hsort_b.imp (fun h => of_decide_eq_true h)
  have hlenA : lAs.length = n + s - 2 := by rw [hperm.length_eq]; simp [lA]; omega
  have hlenB : lB.length = n + s - 2 := by simp [lB]
  have hphi : ∀ (N : ℕ), 1 ≤ N →
      ∏ q ∈ Ico 1 N, (1 + C ((q : ℚ) / ((2 * N - q : ℕ) : ℚ)) * X) =
        (((List.range (N - 1)).map (fun k => ((k + 1 : ℕ) : ℚ) / (N : ℚ))).map
          (fun u => 1 + C (u / (2 - u)) * X)).prod := fun N hN => by
    rw [finset_prod_Ico_eq_list_range, List.map_map]
    congr 1; refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range] at hk; dsimp only [Function.comp_apply]; rw [htrans k N hN (by omega)]
  rw [hphi n hn, hphi s hs, ← List.prod_append, ← List.map_append]
  rw [(hperm.symm.map (fun u => 1 + C (u / (2 - u)) * X)).prod_eq]
  have hstep1 : (lAs.map (fun u => 1 + C (u / (2 - u)) * X)).prod.coeff m ≤
      (lB.map (fun u => 1 + C (u / (2 - u)) * X)).prod.coeff m := by
    have hmap : ∀ l : List ℚ, l.map (fun u => 1 + C (u / (2 - u)) * X) =
        (l.map (fun u => u / (2 - u))).map (fun a => 1 + C a * X) := fun l => by
      rw [List.map_map]; rfl
    rw [hmap lAs, hmap lB]
    refine list_prod_one_add_mono _ _ (by simp [hlenA, hlenB]) (fun i h₁ h₂ => ?_) m
    simp only [List.length_map] at h₁ h₂
    rw [List.getElem_map, List.getElem_map]
    have hmem : lAs[i] ∈ lA := hperm.mem_iff.1 (List.getElem_mem h₁)
    have hu0 : 0 ≤ lAs[i] := by
      simp only [lA, List.mem_append, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨k, _, hk⟩ | ⟨k, _, hk⟩ <;> rw [← hk] <;> positivity
    have hBi : lB[i] = ((i + 2 : ℕ) : ℚ) / ((n + s : ℕ) : ℚ) := by simp [lB]
    have hv_lt : lB[i] < 2 := by
      rw [hBi, div_lt_iff₀ (by positivity)]
      have : ((i + 2 : ℕ) : ℚ) ≤ ((n + s : ℕ) : ℚ) := by
        rw [hlenB] at h₂; exact_mod_cast (show i + 2 ≤ n + s by omega)
      linarith [show (0 : ℚ) < ((n + s : ℕ) : ℚ) by positivity]
    have hle_uv : lAs[i] ≤ lB[i] := by
      rw [hBi]
      refine list_sorted_getElem_le_of_count hsort h₁ ?_
      rw [(hperm.filter _).length_eq]
      simp only [lA, List.filter_append, List.length_append]
      have ht_lt : (i + 1) + 1 < n + s := by rw [hlenA] at h₁; omega
      have hc1 := list_map_ratio_count n (n + s) hn hns (i + 1) ht_lt
      have hc2 := list_map_ratio_count s (n + s) hs hns (i + 1) ht_lt
      rw [show i + 1 + 1 = i + 2 by omega] at hc1 hc2
      have hfl := nat_floor_sum_ge (n := n) (s := s) (t := i + 1) (by omega)
      rw [show i + 1 + 1 = i + 2 by omega] at hfl
      omega
    exact ⟨div_nonneg hu0 (by linarith), ratio_transform_mono hv_lt hle_uv⟩
  refine le_trans hstep1 ?_
  rw [hphi (n + s) hns]
  have hrange_split : List.range (n + s - 1) = 0 :: (List.range (n + s - 2)).map (· + 1) := by
    rw [show n + s - 1 = (n + s - 2) + 1 by omega, List.range_succ_eq_map]
  rw [hrange_split, List.map_cons, List.map_cons, List.prod_cons]
  have htail_eq : ((List.range (n + s - 2)).map (· + 1)).map
      (fun k => ((k + 1 : ℕ) : ℚ) / ((n + s : ℕ) : ℚ)) = lB := by
    rw [List.map_map]; dsimp only [lB]
    refine List.map_congr_left fun k _ => ?_
    dsimp only [Function.comp_apply]
  rw [htail_eq, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul]
  have hnnB : ∀ k, 0 ≤ (lB.map (fun u => 1 + C (u / (2 - u)) * X)).prod.coeff k := by
    have hrewB : lB.map (fun u => 1 + C (u / (2 - u)) * X) =
        (lB.map (fun u => u / (2 - u))).map (fun a => 1 + C a * X) := by
      exact (@List.map_map _ _ _ (fun a => 1 + C a * X) (fun u => u / (2 - u)) lB).symm
    rw [hrewB]
    refine list_prod_one_add_nonneg _ fun a ha => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
    rw [List.mem_range] at hk
    refine div_nonneg (by positivity) ?_
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    exact_mod_cast (show k + 2 ≤ 2 * (n + s) by omega)
  have hu0_pos : 0 ≤ (((0 + 1 : ℕ) : ℚ) / ((n + s : ℕ) : ℚ)) /
      (2 - ((0 + 1 : ℕ) : ℚ) / ((n + s : ℕ) : ℚ)) := by
    refine div_nonneg (by positivity) ?_
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    exact_mod_cast (show 1 ≤ 2 * (n + s) by omega)
  rcases m with _ | m'
  · simp
  · rw [coeff_X_mul]; linarith [mul_nonneg hu0_pos (hnnB m')]

/-- Extended primitive kernel `PBar 0 = 1`, `PBar n = PKernel n` (`n ≥ 1`). -/
noncomputable def PBar (n : ℕ) : Polynomial ℚ := if n = 0 then 1 else PKernel n

/-- Extended central term `cBar 0 = 1`, `cBar n = cCentral n` (`n ≥ 1`). -/
def cBar (n : ℕ) : ℚ := if n = 0 then 1 else cCentral n

lemma cBar_pos (n : ℕ) : 0 < cBar n := by
  unfold cBar
  by_cases h : n = 0
  · rw [ite_eq_left h]; norm_num
  · rw [ite_eq_right h]; exact cCentral_pos (by omega)

lemma PBar_coeff_nonneg (n m : ℕ) : 0 ≤ (PBar n).coeff m := by
  unfold PBar; split_ifs
  · simp [coeff_one]; split_ifs <;> norm_num
  · exact PKernel_coeff_nonneg n m

private lemma coeff_le_mul_of_coeff_zero_one {P₁ P₂ : Polynomial ℚ} (m : ℕ)
    (h0 : P₁.coeff 0 = 1) (h1 : ∀ k, 0 ≤ P₁.coeff k) (h2 : ∀ k, 0 ≤ P₂.coeff k) :
    P₂.coeff m ≤ (P₁ * P₂).coeff m := by
  have h0m : (0, m) ∈ antidiagonal m := mem_antidiagonal.2 (zero_add m)
  rw [coeff_mul, ← Finset.add_sum_erase _ _ h0m, h0, one_mul]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => mul_nonneg (h1 x.1) (h2 x.2))

lemma PBar_mono_le {N d : ℕ} (hd : 1 ≤ d) (hNd : N ≤ d) (m : ℕ) :
    (PBar N).coeff m ≤ (cBar N / cCentral d) * (PKernel d).coeff m := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · unfold PBar cBar; simp only [↓reduceIte, coeff_one]
    split_ifs with hm
    · subst hm; rw [PKernel_coeff_zero hd, one_div, inv_mul_cancel₀ (ne_of_gt (cCentral_pos hd))]
    · exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt (cCentral_pos hd)))
        (PKernel_coeff_nonneg d m)
  · unfold PBar cBar; simp only [show N ≠ 0 by omega, ↓reduceIte]
    rw [PKernel_eq_cCentral_mul_prod hN, PKernel_eq_cCentral_mul_prod hd, coeff_C_mul, coeff_C_mul,
        ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt (cCentral_pos hd))]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (cCentral_pos hN))
    have hsplit : ∏ q ∈ Ico 1 d, (1 + C ((q : ℚ) / ((2 * d - q : ℕ) : ℚ)) * X) =
        (∏ q ∈ Ico 1 (d - N + 1), (1 + C ((q : ℚ) / ((2 * d - q : ℕ) : ℚ)) * X)) *
        (∏ q ∈ Ico (d - N + 1) d, (1 + C ((q : ℚ) / ((2 * d - q : ℕ) : ℚ)) * X)) :=
      (Finset.prod_Ico_consecutive _ (by omega) (by omega)).symm
    rw [hsplit]
    have hshift : ∏ q ∈ Ico (d - N + 1) d, (1 + C ((q : ℚ) / ((2 * d - q : ℕ) : ℚ)) * X) =
        ((List.range (N - 1)).map (fun k =>
          ((k + 1 + (d - N) : ℕ) : ℚ) / ((2 * d - (k + 1 + (d - N)) : ℕ) : ℚ))
          |>.map (fun a => 1 + C a * X)).prod := by
      have heq : ∏ q ∈ Ico (d - N + 1) d, (1 + C ((q : ℚ) / ((2 * d - q : ℕ) : ℚ)) * X) =
          ∏ q ∈ Ico 1 N, (1 + C (((q + (d - N) : ℕ) : ℚ) / ((2 * d - (q + (d - N)) : ℕ) : ℚ)) * X) := by
        refine prod_bij (fun q _ => q - (d - N)) ?_ ?_ ?_ ?_
        · intro q hq; rw [mem_Ico] at hq ⊢; omega
        · intro q₁ h₁ q₂ h₂ he; rw [mem_Ico] at h₁ h₂; omega
        · intro r hr; rw [mem_Ico] at hr; exact ⟨r + (d - N), mem_Ico.2 (by omega), by omega⟩
        · intro q hq; rw [mem_Ico] at hq; rw [show q - (d - N) + (d - N) = q by omega]
      rw [heq, finset_prod_Ico_eq_list_range, List.map_map]; rfl
    have hlhs : ∏ q ∈ Ico 1 N, (1 + C ((q : ℚ) / ((2 * N - q : ℕ) : ℚ)) * X) =
        ((List.range (N - 1)).map (fun k => ((k + 1 : ℕ) : ℚ) / ((2 * N - (k + 1) : ℕ) : ℚ))
          |>.map (fun a => 1 + C a * X)).prod := by
      rw [finset_prod_Ico_eq_list_range, List.map_map]; rfl
    have hstep : (∏ q ∈ Ico 1 N, (1 + C ((q : ℚ) / ((2 * N - q : ℕ) : ℚ)) * X)).coeff m ≤
        (∏ q ∈ Ico (d - N + 1) d, (1 + C ((q : ℚ) / ((2 * d - q : ℕ) : ℚ)) * X)).coeff m := by
      rw [hlhs, hshift]
      refine list_prod_one_add_mono _ _ (by simp) (fun i h₁ h₂ => ?_) m
      simp only [List.length_map, List.length_range] at h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < 2 * N - (i + 1) by omega))
          (by exact_mod_cast (show 0 < 2 * d - (i + 1 + (d - N)) by omega))]
      have hnat : (i + 1) * (2 * d - (i + 1 + (d - N))) ≤
          (i + 1 + (d - N)) * (2 * N - (i + 1)) := by
        set q := i + 1
        set r := 2 * N - q
        set δ := d - N
        have h1 : 2 * d - (q + δ) = r + δ := by omega
        have h2 : q ≤ r := by omega
        rw [h1]
        nlinarith
      exact_mod_cast hnat
    refine le_trans hstep (coeff_le_mul_of_coeff_zero_one m ?_
      (coeff_prod_one_add_nonneg _ _ fun _ _ => by positivity)
      (coeff_prod_one_add_nonneg _ _ fun _ _ => by positivity))
    rw [coeff_zero_eq_eval_zero, eval_finset_prod_q]
    exact prod_eq_one fun _ _ => by simp

lemma PBar_conv_dominance (n s m : ℕ) :
    (PBar n * PBar s).coeff m ≤ (cBar n * cBar s / cBar (n + s)) * (PBar (n + s)).coeff m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show PBar 0 = 1 from by simp [PBar], show cBar 0 = 1 from by simp [cBar],
        one_mul, one_mul, zero_add, div_self (ne_of_gt (cBar_pos s)), one_mul]
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [show PBar 0 = 1 from by simp [PBar], show cBar 0 = 1 from by simp [cBar],
          mul_one, mul_one, add_zero, div_self (ne_of_gt (cBar_pos n)), one_mul]
    · simp only [PBar, cBar, show n ≠ 0 by omega, show s ≠ 0 by omega,
        show n + s ≠ 0 by omega, ↓reduceIte]
      exact PKernel_conv_dominance n s hn hs m

private lemma logConcave_mul_one_add {P : Polynomial ℚ} {c : ℚ} (hc : 0 ≤ c)
    (hnn : ∀ k, 0 ≤ P.coeff k)
    (hno0 : ∀ a b, a ≤ b → P.coeff a = 0 → P.coeff b = 0)
    (hlc : ∀ k, 1 ≤ k → P.coeff (k - 1) * P.coeff (k + 1) ≤ (P.coeff k) ^ 2) :
    ∀ k, 1 ≤ k → ((1 + C c * X) * P).coeff (k - 1) * ((1 + C c * X) * P).coeff (k + 1) ≤
      (((1 + C c * X) * P).coeff k) ^ 2 := by
  intro k hk
  have hcf : ∀ j, ((1 + C c * X) * P).coeff j =
      P.coeff j + c * (if j = 0 then 0 else P.coeff (j - 1)) := fun j => by
    rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul]
    rcases j with _ | j'
    · simp
    · simp [coeff_X_mul]
  rw [hcf (k - 1), hcf (k + 1), hcf k]
  simp only [show k + 1 ≠ 0 by omega, show k ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
    nlinarith [hlc 1 (le_refl 1), sq_nonneg (c * P.coeff 0), mul_nonneg hc (mul_nonneg (hnn 0) (hnn 1))]
  · rw [ite_eq_right (by omega : k - 1 ≠ 0), show k - 1 - 1 = k - 2 by omega]
    have h1 := hlc k (by omega)
    have h2 := hlc (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega] at h2
    have hcross : P.coeff (k - 2) * P.coeff (k + 1) ≤ P.coeff (k - 1) * P.coeff k := by
      rcases eq_or_lt_of_le (hnn (k - 1)) with hz | hpos
      · have hkp := hno0 (k - 1) (k + 1) (by omega) hz.symm
        rw [hkp, mul_zero]; exact mul_nonneg (hnn _) (hnn _)
      · rcases eq_or_lt_of_le (hnn k) with hzk | hposk
        · have hkp := hno0 k (k + 1) (by omega) hzk.symm
          rw [hkp, mul_zero]; exact mul_nonneg (hnn _) (hnn _)
        · have hm : (P.coeff (k - 2) * P.coeff (k + 1)) * (P.coeff (k - 1) * P.coeff k) ≤
              (P.coeff (k - 1) * P.coeff k) ^ 2 := by
            calc (P.coeff (k - 2) * P.coeff (k + 1)) * (P.coeff (k - 1) * P.coeff k)
                = (P.coeff (k - 2) * P.coeff k) * (P.coeff (k - 1) * P.coeff (k + 1)) := by ring
              _ ≤ (P.coeff (k - 1)) ^ 2 * (P.coeff k) ^ 2 :=
                  mul_le_mul h2 h1 (mul_nonneg (hnn _) (hnn _)) (sq_nonneg _)
              _ = (P.coeff (k - 1) * P.coeff k) ^ 2 := by ring
          nlinarith [mul_pos hpos hposk]
    nlinarith [sq_nonneg c, h1, h2, hcross]

lemma PKernel_logConcave (d k : ℕ) (hk : 1 ≤ k) :
    (PKernel d).coeff (k - 1) * (PKernel d).coeff (k + 1) ≤ ((PKernel d).coeff k) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [PKernel]
  · rw [PKernel_eq_cCentral_mul_prod hd, coeff_C_mul, coeff_C_mul, coeff_C_mul]
    have hprod : ∀ (s : Finset ℕ) (f : ℕ → ℚ), (∀ i ∈ s, 0 < f i) →
        (∀ a b, a ≤ b → (∏ i ∈ s, (1 + C (f i) * X)).coeff a = 0 →
          (∏ i ∈ s, (1 + C (f i) * X)).coeff b = 0) ∧
        ∀ j, 1 ≤ j →
          (∏ i ∈ s, (1 + C (f i) * X)).coeff (j - 1) *
            (∏ i ∈ s, (1 + C (f i) * X)).coeff (j + 1) ≤
          ((∏ i ∈ s, (1 + C (f i) * X)).coeff j) ^ 2 := by
      classical
      intro s f hf
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨fun a b hab ha => ?_, fun j hj => ?_⟩
        · simp only [prod_empty, coeff_one] at ha ⊢
          by_cases ha0 : a = 0
          · rw [ite_eq_left ha0] at ha; norm_num at ha
          · rw [ite_eq_right (show b ≠ 0 by omega)]
        · simp only [prod_empty, coeff_one, ite_eq_right (show j + 1 ≠ 0 by omega), mul_zero]
          exact sq_nonneg _
      | @insert a s ha ih =>
        have hfs : ∀ i ∈ s, 0 < f i := fun i hi => hf i (mem_insert_of_mem hi)
        have hfa : 0 < f a := hf a (mem_insert_self a s)
        have hnn := coeff_prod_one_add_nonneg s f fun i hi => le_of_lt (hfs i hi)
        obtain ⟨ih0, ihlc⟩ := ih hfs
        rw [Finset.prod_insert ha]
        refine ⟨fun u v huv hu => ?_, logConcave_mul_one_add (le_of_lt hfa) hnn ih0 ihlc⟩
        set P := ∏ i ∈ s, (1 + C (f i) * X)
        have hcf : ∀ j, ((1 + C (f a) * X) * P).coeff j =
            P.coeff j + f a * (if j = 0 then 0 else P.coeff (j - 1)) := fun j => by
          rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul]
          rcases j with _ | j' <;> simp [coeff_X_mul]
        rw [hcf u] at hu; rw [hcf v]
        have hu1 : P.coeff u = 0 := by
          have : 0 ≤ f a * (if u = 0 then 0 else P.coeff (u - 1)) := by
            split_ifs <;> [norm_num; exact mul_nonneg (le_of_lt hfa) (hnn _)]
          linarith [hnn u]
        have hv1 : P.coeff v = 0 := ih0 u v huv hu1
        rw [hv1, zero_add]
        rcases eq_or_lt_of_le huv with rfl | hlt
        · linarith
        · rw [ite_eq_right (by omega), ih0 u (v - 1) (by omega) hu1, mul_zero]
    have hp := (hprod (Ico 1 d) (fun q => (q : ℚ) / ((2 * d - q : ℕ) : ℚ)) (fun q hq => by
      rw [mem_Ico] at hq
      exact div_pos (by exact_mod_cast (show 0 < q by omega))
        (by exact_mod_cast (show 0 < 2 * d - q by omega)))).2 k hk
    nlinarith [sq_nonneg (cCentral d)]

lemma PKernel_coeff_ratio_pow_le {d m : ℕ} {t : ℚ} (hd : 1 ≤ d) (hm : m < d) (ht : 0 ≤ t)
    (hrat : (if m = 0 then 0 else (PKernel d).coeff (m - 1)) ≤ t * (PKernel d).coeff m) :
    ∀ k ≤ m, (PKernel d).coeff (m - k) ≤ t ^ k * (PKernel d).coeff m := by
  have hstep : ∀ j, 1 ≤ j → j ≤ m → (PKernel d).coeff (j - 1) ≤ t * (PKernel d).coeff j := by
    intro j hj1 hjm
    induction hdiff : m - j generalizing j with
    | zero =>
      obtain rfl : j = m := by omega
      rwa [ite_eq_right (by omega)] at hrat
    | succ r ih =>
      have hnext := ih (j + 1) (by omega) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hnext
      have hlc := PKernel_logConcave d j hj1
      have hpos : 0 < (PKernel d).coeff (j + 1) := PKernel_coeff_pos hd (by omega)
      have hposj : 0 ≤ (PKernel d).coeff j := PKernel_coeff_nonneg d j
      have hmul : (PKernel d).coeff (j - 1) * (PKernel d).coeff (j + 1) ≤
          (t * (PKernel d).coeff j) * (PKernel d).coeff (j + 1) :=
        calc (PKernel d).coeff (j - 1) * (PKernel d).coeff (j + 1)
            ≤ (PKernel d).coeff j * (PKernel d).coeff j := by linarith [sq ((PKernel d).coeff j)]
          _ ≤ (PKernel d).coeff j * (t * (PKernel d).coeff (j + 1)) :=
              mul_le_mul_of_nonneg_left hnext hposj
          _ = (t * (PKernel d).coeff j) * (PKernel d).coeff (j + 1) := by ring
      nlinarith
  intro k hk
  induction k with
  | zero => simp
  | succ k' ih =>
    have hs := hstep (m - k') (by omega) (by omega)
    rw [show m - k' - 1 = m - (k' + 1) by omega] at hs
    calc (PKernel d).coeff (m - (k' + 1))
        ≤ t * (PKernel d).coeff (m - k') := hs
      _ ≤ t * (t ^ k' * (PKernel d).coeff m) := mul_le_mul_of_nonneg_left (ih (by omega)) ht
      _ = t ^ (k' + 1) * (PKernel d).coeff m := by rw [pow_succ']; ring

/-! ### 3. Integral-Free Tails, Wallis/Stirling & Convexity Binomial Bounds -/

lemma sum_inv_mul_sqrt_tail_le {N M : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Icc (N + 1) M, ((k : ℝ) * Real.sqrt k)⁻¹ ≤ 2 / Real.sqrt N := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      ((k : ℝ) * Real.sqrt k)⁻¹ ≤ 2 * ((Real.sqrt (k - 1 : ℕ))⁻¹ - (Real.sqrt k)⁻¹) := by
    intro k hk
    set a := Real.sqrt ((k - 1 : ℕ) : ℝ)
    set b := Real.sqrt (k : ℝ)
    have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k - 1 by omega))
    have hb : 0 < b := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k by omega))
    have ha2 : a ^ 2 = (k : ℝ) - 1 := by
      rw [Real.sq_sqrt (by positivity), Nat.cast_sub (by omega), Nat.cast_one]
    have hb2 : b ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
    have hab : a < b := by nlinarith
    have hdiff : a⁻¹ - b⁻¹ = 1 / (a * b * (a + b)) := by
      field_simp [ne_of_gt ha, ne_of_gt hb, show a + b ≠ 0 by linarith]; nlinarith
    rw [hdiff, show ((k : ℝ) * b)⁻¹ = 1 / b ^ 3 by rw [← hb2]; ring,
        mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (b - a)]
  by_cases hNM : N + 1 ≤ M
  · calc ∑ k ∈ Icc (N + 1) M, ((k : ℝ) * Real.sqrt k)⁻¹
        ≤ ∑ k ∈ Icc (N + 1) M, 2 * ((Real.sqrt (k - 1 : ℕ))⁻¹ - (Real.sqrt k)⁻¹) :=
          sum_le_sum fun k hk => hstep k (by rw [mem_Icc] at hk; omega)
      _ = 2 * ((Real.sqrt N)⁻¹ - (Real.sqrt M)⁻¹) := by
          rw [← mul_sum]; congr 1
          induction M with
          | zero => omega
          | succ r ih =>
            rcases eq_or_lt_of_le (show N + 1 ≤ r + 1 by omega) with he | hlt
            · obtain rfl : r = N := by omega
              simp
            · rw [show Icc (N + 1) (r + 1) = insert (r + 1) (Icc (N + 1) r) by
                    ext x; simp only [mem_Icc, mem_insert]; omega,
                  sum_insert (by simp), ih (by omega), Nat.add_sub_cancel]; ring
      _ ≤ 2 / Real.sqrt N := by
          rw [div_eq_mul_inv]; linarith [inv_nonneg.2 (Real.sqrt_nonneg (M : ℝ))]
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity

lemma sum_inv_sq_mul_sqrt_tail_le {N M : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Icc (N + 1) M, ((k : ℝ) ^ 2 * Real.sqrt k)⁻¹ ≤
      (2 / 3) / ((N : ℝ) * Real.sqrt N) := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      ((k : ℝ) ^ 2 * Real.sqrt k)⁻¹ ≤
        (2 / 3) * ((((k - 1 : ℕ) : ℝ) * Real.sqrt (k - 1 : ℕ))⁻¹ - ((k : ℝ) * Real.sqrt k)⁻¹) := by
    intro k hk
    set a := Real.sqrt ((k - 1 : ℕ) : ℝ)
    set b := Real.sqrt (k : ℝ)
    have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k - 1 by omega))
    have hb : 0 < b := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k by omega))
    have ha2 : a ^ 2 = (k : ℝ) - 1 := by
      rw [Real.sq_sqrt (by positivity), Nat.cast_sub (by omega), Nat.cast_one]
    have hb2 : b ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
    have hab : a < b := by nlinarith
    rw [show ((k - 1 : ℕ) : ℝ) * a = a ^ 3 by rw [Nat.cast_sub (by omega), Nat.cast_one, ← ha2]; ring,
        show (k : ℝ) * b = b ^ 3 by rw [← hb2]; ring,
        show (k : ℝ) ^ 2 * b = b ^ 5 by rw [← hb2]; ring]
    have hdiff : (a ^ 3)⁻¹ - (b ^ 3)⁻¹ = (b ^ 2 + a * b + a ^ 2) / (a ^ 3 * b ^ 3 * (a + b)) := by
      field_simp [ne_of_gt ha, ne_of_gt hb, show a + b ≠ 0 by linarith]
      have hba : b ^ 2 - a ^ 2 = 1 := by linarith
      linear_combination (b ^ 2 + a * b + a ^ 2) * hba
    have hrhs_eq : (2 / 3 : ℝ) * ((b ^ 2 + a * b + a ^ 2) / (a ^ 3 * b ^ 3 * (a + b))) =
        (2 * (b ^ 2 + a * b + a ^ 2)) / (3 * (a ^ 3 * b ^ 3 * (a + b))) := by
      field_simp [ne_of_gt ha, ne_of_gt hb, show a + b ≠ 0 by linarith]
    rw [hdiff, show (b ^ 5)⁻¹ = 1 / b ^ 5 by ring, hrhs_eq,
        div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 2 * b ^ 2 * (b ^ 2 + a * b + a ^ 2) - 3 * a ^ 3 * (a + b) =
        (b - a) * (2 * b ^ 3 + 4 * a * b ^ 2 + 6 * a ^ 2 * b + 3 * a ^ 3) := by ring
    have hpos : 0 < (b - a) * (2 * b ^ 3 + 4 * a * b ^ 2 + 6 * a ^ 2 * b + 3 * a ^ 3) :=
      mul_pos (by linarith) (by positivity)
    nlinarith [pow_pos hb 3]
  by_cases hNM : N + 1 ≤ M
  · calc ∑ k ∈ Icc (N + 1) M, ((k : ℝ) ^ 2 * Real.sqrt k)⁻¹
        ≤ ∑ k ∈ Icc (N + 1) M,
            (2 / 3) * ((((k - 1 : ℕ) : ℝ) * Real.sqrt (k - 1 : ℕ))⁻¹ - ((k : ℝ) * Real.sqrt k)⁻¹) :=
          sum_le_sum fun k hk => hstep k (by rw [mem_Icc] at hk; omega)
      _ = (2 / 3) * (((N : ℝ) * Real.sqrt N)⁻¹ - ((M : ℝ) * Real.sqrt M)⁻¹) := by
          rw [← mul_sum]; congr 1
          induction M with
          | zero => omega
          | succ r ih =>
            rcases eq_or_lt_of_le (show N + 1 ≤ r + 1 by omega) with he | hlt
            · obtain rfl : r = N := by omega
              simp
            · rw [show Icc (N + 1) (r + 1) = insert (r + 1) (Icc (N + 1) r) by
                    ext x; simp only [mem_Icc, mem_insert]; omega,
                  sum_insert (by simp), ih (by omega), Nat.add_sub_cancel]; ring
      _ ≤ (2 / 3) / ((N : ℝ) * Real.sqrt N) := by
          rw [div_eq_mul_inv (2 / 3 : ℝ)]
          have hmnn : 0 ≤ ((M : ℝ) * Real.sqrt M)⁻¹ := inv_nonneg.2 (by positivity)
          linarith
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity

lemma centralBinom_wallis_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) ≤ (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n ∧
    (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n ≤ 1 / Real.sqrt (Real.pi * (n : ℝ)) := by
  let r : ℕ → ℝ := fun k => ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2
  have hstep : ∀ k : ℕ, 1 ≤ k →
      r (k + 1) = r k * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 := fun k _ => by
    have hnat : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
      rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega, mul_assoc] at h1
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rw [show 2 * k - k = k by omega, mul_assoc] at h2
      have hf : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
      refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < k.factorial * k.factorial * (k + 1)) ?_
      calc (k + 1) * (2 * (k + 1)).choose (k + 1) * (k.factorial * k.factorial * (k + 1))
          = (2 * (k + 1)).choose (k + 1) * ((k + 1).factorial * (k + 1).factorial) := by
            rw [Nat.factorial_succ k]; ring
        _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * (k.factorial * k.factorial)) := by
            rw [h1, hf, h2]
        _ = (4 * k + 2) * (2 * k).choose k * (k.factorial * k.factorial * (k + 1)) := by ring
    have hR : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        (4 * (k : ℝ) + 2) * (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hnat
    dsimp only [r]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hratio : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) =
        ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
      rw [pow_succ']; field_simp [h4, hk1]; linarith
    rw [hratio, mul_pow]
  have hlim : Filter.Tendsto (fun k : ℕ => (k : ℝ) * r k) Filter.atTop (nhds Real.pi⁻¹) := by
    have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
    have hs2 : Filter.Tendsto (fun k : ℕ => Stirling.stirlingSeq (2 * k)) Filter.atTop (nhds √Real.pi) :=
      hs.comp (Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩)
    have hq : Filter.Tendsto (fun k : ℕ =>
        (Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2) ^ 2)
        Filter.atTop (nhds ((√Real.pi / (√Real.pi) ^ 2) ^ 2)) :=
      (hs2.div (hs.pow 2) (by positivity)).pow 2
    have hval : (√Real.pi / (√Real.pi) ^ 2) ^ 2 = Real.pi⁻¹ := by
      have hp : 0 < Real.pi := Real.pi_pos
      rw [Real.sq_sqrt (le_of_lt hp), div_pow, Real.sq_sqrt (le_of_lt hp)]
      field_simp [ne_of_gt hp]
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    unfold Stirling.stirlingSeq
    have hch : (Nat.choose (2 * k) k : ℝ) * (k.factorial : ℝ) ^ 2 = ((2 * k).factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rw [show 2 * k - k = k by omega, mul_assoc, show k.factorial * k.factorial = k.factorial ^ 2 by ring] at this
      exact_mod_cast this
    have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hsq1 : (Real.sqrt (2 * (k : ℝ))) ^ 2 = 2 * (k : ℝ) := Real.sq_sqrt (by positivity)
    have hsq2 : (Real.sqrt (2 * (2 * (k : ℝ)))) ^ 2 = 4 * (k : ℝ) := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hpow : (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) =
        (4 : ℝ) ^ k * ((k : ℝ) / Real.exp 1) ^ (2 * k) := by
      rw [show 2 * (k : ℝ) / Real.exp 1 = 2 * ((k : ℝ) / Real.exp 1) by ring, mul_pow, pow_mul]; norm_num
    dsimp only [r]
    have h2k_eq : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [h2k_eq]
    have hratio1 :
        (((2 * k).factorial : ℝ) / (Real.sqrt (2 * (2 * (k : ℝ))) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k))) /
        (((k.factorial : ℝ) / (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k)) ^ 2) =
        ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) * (2 * (k : ℝ) / Real.sqrt (2 * (2 * (k : ℝ)))) := by
      rw [← hch, hpow,
          div_pow (k.factorial : ℝ) (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) 2,
          mul_pow (Real.sqrt (2 * (k : ℝ))) (((k : ℝ) / Real.exp 1) ^ k) 2, hsq1,
          show (((k : ℝ) / Real.exp 1) ^ k) ^ 2 = ((k : ℝ) / Real.exp 1) ^ (2 * k) by
            rw [← pow_mul, mul_comm]]
      have hden1 : Real.sqrt (2 * (2 * (k : ℝ))) ≠ 0 := by positivity
      have hden2 : ((k : ℝ) / Real.exp 1) ^ (2 * k) ≠ 0 := by positivity
      have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hkf, hden1, hden2, h4k, ne_of_gt hk0]
    rw [hratio1, mul_pow, div_pow (2 * (k : ℝ)) (Real.sqrt (2 * (2 * (k : ℝ)))) 2, hsq2]
    field_simp [ne_of_gt hk0]; ring
  have hinc : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * r k ≤ ((k + 1 : ℕ) : ℝ) * r (k + 1) := fun k hk => by
    rw [hstep k hk]; push_cast
    have hr_nn : 0 ≤ r k := sq_nonneg _
    rw [div_pow, ← mul_assoc, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h4 : (k : ℝ) * (2 * (k : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hr_nn]
  have hdec : ∀ k : ℕ, 1 ≤ k → (((k + 1 : ℕ) : ℝ) + 1 / 2) * r (k + 1) ≤ ((k : ℝ) + 1 / 2) * r k :=
    fun k hk => by
    rw [hstep k hk]; push_cast
    have hr_nn : 0 ≤ r k := sq_nonneg _
    rw [div_pow, ← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    have h4 : ((k : ℝ) + 1 + 1 / 2) * (2 * (k : ℝ) + 1) ^ 2 ≤
        ((k : ℝ) + 1 / 2) * (2 * (k : ℝ) + 2) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hr_nn]
  have hlo_seq : ∀ m, n ≤ m → (n : ℝ) * r n ≤ (m : ℝ) * r m := fun m hm => by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact le_refl _
      · exact le_trans (ih (by omega)) (hinc k (by omega))
  have hhi_seq : ∀ m, n ≤ m → ((m : ℝ) + 1 / 2) * r m ≤ ((n : ℝ) + 1 / 2) * r n := fun m hm => by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact le_refl _
      · exact le_trans (hdec k (by omega)) (ih (by omega))
  have hlim2 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1 / 2) * r k) Filter.atTop (nhds Real.pi⁻¹) := by
    have hr0 : Filter.Tendsto r Filter.atTop (nhds 0) := by
      have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlim
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simp only [Function.comp_apply]
      field_simp [hk0]
    have := hlim.add (hr0.const_mul (1 / 2 : ℝ))
    rw [mul_zero, add_zero] at this
    exact this.congr fun k => by ring
  have hub_sq : (n : ℝ) * r n ≤ Real.pi⁻¹ :=
    ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨n, hlo_seq⟩)
  have hlb_sq : Real.pi⁻¹ ≤ ((n : ℝ) + 1 / 2) * r n :=
    le_of_tendsto hlim2 (Filter.eventually_atTop.2 ⟨n, hhi_seq⟩)
  have hp : 0 < Real.pi := Real.pi_pos
  have hc_nn : 0 ≤ (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n := by positivity
  constructor
  · rw [one_div, ← Real.sqrt_inv]
    refine Real.sqrt_le_iff.2 ⟨hc_nn, ?_⟩
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : 1 ≤ Real.pi * (((n : ℝ) + 1 / 2) * r n) := by
      rw [inv_le_iff_one_le_mul₀ hp] at hlb_sq; linarith
    dsimp only [r] at this; linarith
  · rw [one_div, ← Real.sqrt_inv]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← one_div, le_div_iff₀ (by positivity)]
    have : Real.pi * ((n : ℝ) * r n) ≤ 1 := by
      rw [← one_div, le_div_iff₀ hp] at hub_sq; linarith
    dsimp only [r] at this; linarith

/-- Exponential base `ℰ(y) = (1 + y)^{1 + y} / y^y` (`v2` Lemma 18). -/
noncomputable def EY (y : ℝ) : ℝ :=
  Real.exp ((1 + y) * Real.log (1 + y) - y * Real.log y)

lemma EY_pos (y : ℝ) : 0 < EY y := Real.exp_pos _

lemma EY_rat_pow {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    EY ((p : ℝ) / (q : ℝ)) ^ q =
      ((p + q : ℕ) : ℝ) ^ (p + q) / ((p : ℝ) ^ p * (q : ℝ) ^ q) := by
  unfold EY
  rw [← Real.exp_nat_mul]
  have hp0 : (0 : ℝ) < p := by positivity
  have hq0 : (0 : ℝ) < q := by positivity
  have hpq : (0 : ℝ) < (p + q : ℕ) := by positivity
  have h1 : 1 + (p : ℝ) / (q : ℝ) = ((p + q : ℕ) : ℝ) / (q : ℝ) := by
    push_cast; field_simp [ne_of_gt hq0]; ring
  have harg : (q : ℝ) * ((1 + (p : ℝ) / (q : ℝ)) * Real.log (1 + (p : ℝ) / (q : ℝ)) -
      (p : ℝ) / (q : ℝ) * Real.log ((p : ℝ) / (q : ℝ))) =
      Real.log (((p + q : ℕ) : ℝ) ^ (p + q) / ((p : ℝ) ^ p * (q : ℝ) ^ q)) := by
    rw [h1, Real.log_div (ne_of_gt hpq) (ne_of_gt hq0), Real.log_div (ne_of_gt hp0) (ne_of_gt hq0),
        Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; field_simp [ne_of_gt hq0]; ring
  rw [harg, Real.exp_log (by positivity)]

private noncomputable def logG (a t : ℝ) : ℝ := (t + a) * Real.log (t + a) - t * Real.log t
private noncomputable def logF (a t : ℝ) : ℝ := Real.log (t + a) - Real.log t

private lemma hasDerivAt_logG {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (logG a) (logF a t) t := by
  have hta : t + a ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => (x + a) * Real.log (x + a)) (Real.log (t + a) + 1) t := by
    have ha' : HasDerivAt (fun x : ℝ => x + a) 1 t := (hasDerivAt_id t).add_const a
    have hl : HasDerivAt (fun x : ℝ => Real.log (x + a)) (t + a)⁻¹ t := by
      have := (Real.hasDerivAt_log hta).comp t ha'
      rwa [mul_one] at this
    have hm := ha'.mul hl
    have heq : 1 * Real.log (t + a) + (t + a) * (t + a)⁻¹ = Real.log (t + a) + 1 := by
      rw [one_mul, mul_inv_cancel₀ hta]
    exact heq ▸ hm
  have h2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log t + 1) t := by
    have hm := (hasDerivAt_id t).mul (Real.hasDerivAt_log (ne_of_gt ht))
    have heq : 1 * Real.log t + t * t⁻¹ = Real.log t + 1 := by
      rw [one_mul, mul_inv_cancel₀ (ne_of_gt ht)]
    exact heq ▸ hm
  have hs := h1.sub h2
  have heq : Real.log (t + a) + 1 - (Real.log t + 1) = logF a t := by unfold logF; ring
  exact heq ▸ hs

private lemma hasDerivAt_logF {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (logF a) (-a / (t * (t + a))) t := by
  have hta : t + a ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => Real.log (x + a)) (t + a)⁻¹ t := by
    have := (Real.hasDerivAt_log hta).comp t ((hasDerivAt_id t).add_const a)
    rwa [mul_one] at this
  have hs := h1.sub (Real.hasDerivAt_log (ne_of_gt ht))
  have heq : (t + a)⁻¹ - t⁻¹ = -a / (t * (t + a)) := by
    field_simp [ne_of_gt ht, hta]; ring
  exact heq ▸ hs

private lemma logF_deriv_mono {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (hst : s ≤ t) :
    -a / (s * (s + a)) ≤ -a / (t * (t + a)) := by
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (le_of_lt ha) (by positivity) (by nlinarith)

private lemma logF_midpoint_le {a q : ℝ} (ha : 0 < a) (hq : 1 ≤ q) :
    logF a q ≤ logG a (q + 1 / 2) - logG a (q - 1 / 2) := by
  let M : ℝ → ℝ := fun x => logG a (q + x) - logG a (q - x) - 2 * x * logF a q
  have hMd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt M (logF a (q + x) + logF a (q - x) - 2 * logF a q) x := fun x hx => by
    have hqx1 : 0 < q + x := by linarith [hx.1]
    have hqx2 : 0 < q - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ => logG a (q + t)) (logF a (q + x)) x := by
      have := (hasDerivAt_logG ha hqx1).comp x ((hasDerivAt_id x).const_add q)
      rwa [mul_one] at this
    have hd2 : HasDerivAt (fun t : ℝ => logG a (q - t)) (-logF a (q - x)) x := by
      have := (hasDerivAt_logG ha hqx2).comp x ((hasDerivAt_id x).const_sub q)
      rwa [mul_neg, mul_one] at this
    have hd3 : HasDerivAt (fun t : ℝ => 2 * t * logF a q) (2 * logF a q) x := by
      have := ((hasDerivAt_id x).const_mul 2).mul_const (logF a q)
      rwa [mul_one] at this
    have hsub := (hd1.sub hd2).sub hd3
    have heq : logF a (q + x) - -logF a (q - x) - 2 * logF a q =
        logF a (q + x) + logF a (q - x) - 2 * logF a q := by ring
    exact heq ▸ hsub
  have hmono : MonotoneOn M (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun x hx => (hMd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hMd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' : x ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hx
    rw [interior_Icc] at hx
    rw [(hMd x hx').deriv]
    obtain ⟨c₁, hc₁, he₁⟩ := exists_hasDerivAt_eq_slope (logF a) (fun t => -a / (t * (t + a)))
      (show q < q + x by linarith [hx.1])
      (fun t ht => (hasDerivAt_logF ha (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => hasDerivAt_logF ha (by linarith [ht.1]))
    obtain ⟨c₂, hc₂, he₂⟩ := exists_hasDerivAt_eq_slope (logF a) (fun t => -a / (t * (t + a)))
      (show q - x < q by linarith [hx.1])
      (fun t ht => (hasDerivAt_logF ha (by linarith [ht.1, hx.2])).continuousAt.continuousWithinAt)
      (fun t ht => hasDerivAt_logF ha (by linarith [ht.1, hx.2]))
    have hle := logF_deriv_mono ha (by linarith [hc₂.1, hx.2]) (le_of_lt (lt_trans hc₂.2 hc₁.1))
    rw [he₁, he₂, show (q + x) - q = x by ring, show q - (q - x) = x by ring,
        div_le_div_iff_of_pos_right hx.1] at hle
    linarith
  have := hmono ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  dsimp only [M] at this
  linarith [show logG a (q + 0) - logG a (q - 0) - 2 * 0 * logF a q = 0 by simp]

private lemma logF_trapezoid_ge {a q : ℝ} (ha : 0 < a) (hq : 1 ≤ q) :
    logG a (q + 1) - logG a q ≤ (logF a q + logF a (q + 1)) / 2 := by
  let T : ℝ → ℝ := fun x => (x / 2) * (logF a q + logF a (q + x)) - (logG a (q + x) - logG a q)
  have hTd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt T ((logF a q - logF a (q + x) + x * (-a / ((q + x) * (q + x + a)))) / 2) x :=
    fun x hx => by
    have hqx : 0 < q + x := by linarith [hx.1]
    have hlf : HasDerivAt (fun t : ℝ => logF a (q + t)) (-a / ((q + x) * (q + x + a))) x := by
      have := (hasDerivAt_logF ha hqx).comp x ((hasDerivAt_id x).const_add q)
      rwa [mul_one] at this
    have hlg : HasDerivAt (fun t : ℝ => logG a (q + t)) (logF a (q + x)) x := by
      have := (hasDerivAt_logG ha hqx).comp x ((hasDerivAt_id x).const_add q)
      rwa [mul_one] at this
    have h1 := ((hasDerivAt_id x).div_const 2).mul (hlf.const_add (logF a q))
    have hsub := h1.sub (hlg.sub_const (logG a q))
    have heq : (1 / 2) * (logF a q + logF a (q + x)) + (x / 2) * (-a / ((q + x) * (q + x + a))) -
        logF a (q + x) =
        (logF a q - logF a (q + x) + x * (-a / ((q + x) * (q + x + a)))) / 2 := by ring
    exact heq ▸ hsub
  have hmono : MonotoneOn T (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx => (hTd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hTd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
    rw [interior_Icc] at hx
    rw [(hTd x hx').deriv]
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (logF a) (fun t => -a / (t * (t + a)))
      (show q < q + x by linarith [hx.1])
      (fun t ht => (hasDerivAt_logF ha (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => hasDerivAt_logF ha (by linarith [ht.1]))
    have hle := logF_deriv_mono ha (by linarith [hc.1]) (le_of_lt hc.2)
    rw [he, show (q + x) - q = x by ring, div_le_iff₀ hx.1] at hle
    linarith
  have := hmono ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl 1⟩ (by norm_num : (0 : ℝ) ≤ 1)
  dsimp only [T] at this
  linarith [show (0 / 2) * (logF a q + logF a (q + 0)) - (logG a (q + 0) - logG a q) = 0 by simp]

private lemma logF_sum_midpoint_le (a : ℝ) (ha : 0 < a) :
    ∀ m : ℕ, 1 ≤ m → ∑ q ∈ Ico 1 m, logF a (q : ℝ) ≤ logG a ((m : ℝ) - 1 / 2) - logG a (1 / 2) := by
  intro m hm
  induction m with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r'
    · simp; norm_num
    · rw [Finset.sum_Ico_succ_top (a := 1) (b := r' + 1) (by omega)]
      have h1 := ih (by omega)
      have h2 := logF_midpoint_le ha (q := ((r' + 1 : ℕ) : ℝ)) (by exact_mod_cast (show 1 ≤ r' + 1 by omega))
      rw [show ((r' + 1 + 1 : ℕ) : ℝ) - 1 / 2 = ((r' + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring]
      linarith

private lemma logF_sum_trapezoid_ge (a : ℝ) (ha : 0 < a) :
    ∀ m : ℕ, 1 ≤ m →
      logG a (m : ℝ) - logG a 1 + (logF a 1 - logF a (m : ℝ)) / 2 ≤ ∑ q ∈ Ico 1 m, logF a (q : ℝ) := by
  intro m hm
  induction m with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r'
    · simp
    · rw [Finset.sum_Ico_succ_top (a := 1) (b := r' + 1) (by omega)]
      have h1 := ih (by omega)
      have h2 := logF_trapezoid_ge ha (q := ((r' + 1 : ℕ) : ℝ)) (by exact_mod_cast (show 1 ≤ r' + 1 by omega))
      push_cast at h1 h2 ⊢; linarith

private lemma half_sub_mul_log_anti {M₁ M₂ : ℝ} (h1 : 1 / 2 < M₁) (h12 : M₁ ≤ M₂) :
    (M₂ - 1 / 2) * Real.log (1 - 1 / (2 * M₂)) ≤ (M₁ - 1 / 2) * Real.log (1 - 1 / (2 * M₁)) := by
  let h : ℝ → ℝ := fun M => (M - 1 / 2) * Real.log (1 - 1 / (2 * M))
  have hd : ∀ M : ℝ, 1 / 2 < M → HasDerivAt h (Real.log (1 - 1 / (2 * M)) + 1 / (2 * M)) M := by
    intro M hM
    have hM0 : M ≠ 0 := by linarith
    have harg : 0 < 1 - 1 / (2 * M) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hi : HasDerivAt (fun x : ℝ => 1 - (2 * x)⁻¹) (1 / (2 * M ^ 2)) M := by
      have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 M := by
        have := (hasDerivAt_id M).const_mul 2; rwa [mul_one] at this
      have hinv := (h2x.inv (show 2 * M ≠ 0 by linarith)).const_sub 1
      have heq : -(-(2) / (2 * M) ^ 2) = 1 / (2 * M ^ 2) := by field_simp [hM0]
      exact heq ▸ hinv
    have hi' : HasDerivAt (fun x : ℝ => 1 - 1 / (2 * x)) (1 / (2 * M ^ 2)) M := by
      simpa only [one_div] using hi
    have hl : HasDerivAt (fun x : ℝ => Real.log (1 - 1 / (2 * x)))
        ((1 / (2 * M ^ 2)) / (1 - 1 / (2 * M))) M :=
      hi'.log (ne_of_gt harg)
    have hm := ((hasDerivAt_id M).sub_const (1 / 2 : ℝ)).mul hl
    have heq : 1 * Real.log (1 - 1 / (2 * M)) +
        (M - 1 / 2) * ((1 / (2 * M ^ 2)) / (1 - 1 / (2 * M))) =
        Real.log (1 - 1 / (2 * M)) + 1 / (2 * M) := by
      have h2m1 : 2 * M - 1 ≠ 0 := by linarith
      field_simp [hM0, ne_of_gt harg, h2m1]
    exact heq ▸ hm
  have hanti : AntitoneOn h (Set.Icc M₁ M₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc M₁ M₂) ?_ ?_ ?_
    · intro x hx; exact (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hd x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hd x (by linarith [hx.1])).deriv]
      have harg : 0 < 1 - 1 / (2 * x) := by rw [sub_pos, div_lt_one (by linarith [hx.1])]; linarith [hx.1]
      linarith [Real.log_le_sub_one_of_pos harg]
  exact hanti ⟨le_refl _, h12⟩ ⟨h12, le_refl _⟩ h12

private lemma two_add_mul_log_ge {u : ℝ} (hu : 0 ≤ u) : 2 * u ≤ (2 + u) * Real.log (1 + u) := by
  let k : ℝ → ℝ := fun x => (2 + x) * Real.log (1 + x) - 2 * x
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt k (Real.log (1 + x) - x / (1 + x)) x := fun x hx => by
    have hx1 : 0 < 1 + x := by linarith
    have hl : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 + x)⁻¹ x := by
      have := (Real.hasDerivAt_log (ne_of_gt hx1)).comp x ((hasDerivAt_id x).const_add 1)
      rwa [mul_one] at this
    have h1 := ((hasDerivAt_id x).const_add 2).mul hl
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      have := (hasDerivAt_id x).const_mul 2; rwa [mul_one] at this
    have heq : 1 * Real.log (1 + x) + (2 + x) * (1 + x)⁻¹ - 2 = Real.log (1 + x) - x / (1 + x) := by
      field_simp [ne_of_gt hx1]; ring
    exact heq ▸ (h1.sub h2)
  have hmono : MonotoneOn k (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · intro x hx; exact (hd x hx.1).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx; exact (hd x (le_of_lt hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hd x (le_of_lt hx.1)).deriv]
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have hlog := Real.one_sub_inv_le_log_of_pos hx1
      have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [ne_of_gt hx1]; ring
      linarith
  have := hmono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
  dsimp only [k] at this; simp at this; linarith

/-- Integral-free upper bound `∏_{q=1}^{n-1} (1 + n y / q) ≤ ℰ(y)^n / √(2 e y (1 + y) n)`. -/
lemma binom_real_le_E {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    ∏ q ∈ Ico 1 n, (1 + (n : ℝ) * y / (q : ℝ)) ≤
      EY y ^ n / Real.sqrt (2 * Real.exp 1 * y * (1 + y) * (n : ℝ)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos_p : ∀ q ∈ Ico 1 n, 0 < 1 + (n : ℝ) * y / (q : ℝ) := fun q hq => by
    rw [mem_Ico] at hq; positivity
  rw [← Real.exp_log (prod_pos hpos_p), Real.log_prod (fun q hq => ne_of_gt (hpos_p q hq))]
  have hsum_f : ∑ q ∈ Ico 1 n, Real.log (1 + (n : ℝ) * y / (q : ℝ)) =
      ∑ q ∈ Ico 1 n, logF ((n : ℝ) * y) (q : ℝ) :=
    sum_congr rfl fun q hq => by
      rw [mem_Ico] at hq; unfold logF
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      rw [← Real.log_div (by positivity) (ne_of_gt hq0)]; congr 1; field_simp [ne_of_gt hq0]
  have htel := logF_sum_midpoint_le ((n : ℝ) * y) (by positivity) n hn
  set A : ℝ := (n : ℝ) * (1 + y)
  set B : ℝ := (n : ℝ) * y
  have hA : 1 / 2 < A := by nlinarith
  have hB : 0 < B := by positivity
  have h1A : 0 < 1 - 1 / (2 * A) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h1n : 0 < 1 - 1 / (2 * (n : ℝ)) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h1B : 0 < 1 + 1 / (2 * B) := by positivity
  have hl1 : Real.log ((n : ℝ) - 1 / 2 + B) = Real.log A + Real.log (1 - 1 / (2 * A)) := by
    rw [← Real.log_mul (by linarith) (ne_of_gt h1A)]; congr 1
    dsimp only [A, B]; field_simp [show (n : ℝ) * (1 + y) ≠ 0 by positivity]; ring
  have hl2 : Real.log ((n : ℝ) - 1 / 2) = Real.log n + Real.log (1 - 1 / (2 * (n : ℝ))) := by
    rw [← Real.log_mul (by linarith) (ne_of_gt h1n)]; congr 1
    field_simp [show (n : ℝ) ≠ 0 by linarith]
  have hl3 : Real.log (1 / 2 + B) = Real.log B + Real.log (1 + 1 / (2 * B)) := by
    rw [← Real.log_mul (by linarith) (ne_of_gt h1B)]; congr 1
    field_simp [ne_of_gt hB]; ring
  have hl4 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlogA : Real.log A = Real.log n + Real.log (1 + y) := Real.log_mul (by linarith) (by linarith)
  have hlogB : Real.log B = Real.log n + Real.log y := Real.log_mul (by linarith) (ne_of_gt hy)
  have hdiff_id : logG B ((n : ℝ) - 1 / 2) - logG B (1 / 2) =
      (n : ℝ) * ((1 + y) * Real.log (1 + y) - y * Real.log y) -
      (1 / 2) * (Real.log 2 + Real.log y + Real.log (1 + y) + Real.log n) +
      ((A - 1 / 2) * Real.log (1 - 1 / (2 * A)) - ((n : ℝ) - 1 / 2) * Real.log (1 - 1 / (2 * (n : ℝ)))) -
      (B + 1 / 2) * Real.log (1 + 1 / (2 * B)) := by
    unfold logG; rw [hl1, hl2, hl3, hl4, hlogA, hlogB]; dsimp only [A, B]; ring
  have hanti := half_sub_mul_log_anti (show 1 / 2 < (n : ℝ) by linarith) (show (n : ℝ) ≤ A by dsimp only [A]; nlinarith)
  have hBge : (1 / 2 : ℝ) ≤ (B + 1 / 2) * Real.log (1 + 1 / (2 * B)) := by
    have hk := two_add_mul_log_ge (show 0 ≤ 1 / (2 * B) by positivity)
    have hlog_nn : 0 ≤ Real.log (1 + 1 / (2 * B)) := Real.log_nonneg (by linarith [show 0 < 1 / (2 * B) by positivity])
    have heq : (B + 1 / 4) * Real.log (1 + 1 / (2 * B)) =
        (B / 2) * ((2 + 1 / (2 * B)) * Real.log (1 + 1 / (2 * B))) := by
      field_simp [ne_of_gt hB]; ring
    calc (1 / 2 : ℝ) = (B / 2) * (2 * (1 / (2 * B))) := by field_simp [ne_of_gt hB]
      _ ≤ (B / 2) * ((2 + 1 / (2 * B)) * Real.log (1 + 1 / (2 * B))) :=
          mul_le_mul_of_nonneg_left hk (by linarith)
      _ = (B + 1 / 4) * Real.log (1 + 1 / (2 * B)) := heq.symm
      _ ≤ (B + 1 / 2) * Real.log (1 + 1 / (2 * B)) := by nlinarith
  have hEY_pos : 0 < EY y ^ n := pow_pos (EY_pos y) n
  have hsq_pos : 0 < Real.sqrt (2 * Real.exp 1 * y * (1 + y) * (n : ℝ)) :=
    Real.sqrt_pos.2 (by positivity)
  have hlog_rhs : Real.log (EY y ^ n / Real.sqrt (2 * Real.exp 1 * y * (1 + y) * (n : ℝ))) =
      (n : ℝ) * ((1 + y) * Real.log (1 + y) - y * Real.log y) -
      (1 / 2) * (Real.log 2 + 1 + Real.log y + Real.log (1 + y) + Real.log n) := by
    have he1 : 0 < Real.exp 1 := Real.exp_pos 1
    rw [Real.log_div (ne_of_gt hEY_pos) (ne_of_gt hsq_pos), Real.log_pow, Real.log_sqrt (by positivity)]
    unfold EY; rw [Real.log_exp]
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by positivity) (ne_of_gt hy), Real.log_mul (by norm_num) (ne_of_gt he1),
        Real.log_exp]
    ring
  rw [← Real.exp_log (div_pos hEY_pos hsq_pos)]
  apply Real.exp_le_exp.2
  rw [hsum_f, hlog_rhs]; linarith

/-- Integral-free lower bound
    `ℰ(y)^n / (exp(1 + 1/(2ny)) √(y(1+y)n)) ≤ ∏_{q=1}^{n-1} (1 + n y / q)`. -/
lemma binom_real_ge_E {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    EY y ^ n / (Real.exp (1 + 1 / (2 * (n : ℝ) * y)) * Real.sqrt (y * (1 + y) * (n : ℝ))) ≤
      ∏ q ∈ Ico 1 n, (1 + (n : ℝ) * y / (q : ℝ)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hEY_pos : 0 < EY y ^ n := pow_pos (EY_pos y) n
  have hden_pos : 0 < Real.exp (1 + 1 / (2 * (n : ℝ) * y)) * Real.sqrt (y * (1 + y) * (n : ℝ)) :=
    mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by positivity))
  have hpos_p : ∀ q ∈ Ico 1 n, 0 < 1 + (n : ℝ) * y / (q : ℝ) := fun q hq => by
    rw [mem_Ico] at hq; positivity
  rw [← Real.exp_log (prod_pos hpos_p), Real.log_prod (fun q hq => ne_of_gt (hpos_p q hq))]
  rw [← Real.exp_log (div_pos hEY_pos hden_pos)]
  apply Real.exp_le_exp.2
  have hsum_f : ∑ q ∈ Ico 1 n, Real.log (1 + (n : ℝ) * y / (q : ℝ)) =
      ∑ q ∈ Ico 1 n, logF ((n : ℝ) * y) (q : ℝ) :=
    sum_congr rfl fun q hq => by
      rw [mem_Ico] at hq; unfold logF
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      rw [← Real.log_div (by positivity) (ne_of_gt hq0)]; congr 1; field_simp [ne_of_gt hq0]
  have htel := logF_sum_trapezoid_ge ((n : ℝ) * y) (by positivity) n hn
  set B : ℝ := (n : ℝ) * y
  have hB : 0 < B := by positivity
  have hl1 : Real.log ((n : ℝ) + B) = Real.log n + Real.log (1 + y) := by
    rw [show (n : ℝ) + B = (n : ℝ) * (1 + y) by dsimp only [B]; ring]
    exact Real.log_mul (by linarith) (by linarith)
  have hl2 : Real.log (1 + B) = Real.log n + Real.log y + Real.log (1 + 1 / B) := by
    rw [← Real.log_mul (by linarith) (ne_of_gt hy), ← Real.log_mul (by positivity) (by positivity)]
    congr 1; dsimp only [B]; field_simp [show (n : ℝ) * y ≠ 0 by positivity]; ring
  have hlb_id : logG B (n : ℝ) - logG B 1 + (logF B 1 - logF B (n : ℝ)) / 2 =
      (n : ℝ) * ((1 + y) * Real.log (1 + y) - y * Real.log y) -
      (1 / 2) * (Real.log y + Real.log (1 + y) + Real.log n) -
      (B + 1 / 2) * Real.log (1 + 1 / B) := by
    unfold logG logF; rw [hl1, hl2, Real.log_one]; dsimp only [B]; ring
  have hlog_ub : (B + 1 / 2) * Real.log (1 + 1 / B) ≤ 1 + 1 / (2 * B) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / B by positivity)
    have h2 : (B + 1 / 2) * (1 / B) = 1 + 1 / (2 * B) := by field_simp [ne_of_gt hB]
    nlinarith
  have hlog_lhs : Real.log (EY y ^ n /
      (Real.exp (1 + 1 / (2 * (n : ℝ) * y)) * Real.sqrt (y * (1 + y) * (n : ℝ)))) =
      (n : ℝ) * ((1 + y) * Real.log (1 + y) - y * Real.log y) -
      (1 + 1 / (2 * B)) - (1 / 2) * (Real.log y + Real.log (1 + y) + Real.log n) := by
    rw [Real.log_div (ne_of_gt hEY_pos) (ne_of_gt hden_pos), Real.log_pow,
        Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp,
        Real.log_sqrt (by positivity),
        Real.log_mul (by positivity) (by linarith), Real.log_mul (ne_of_gt hy) (by linarith)]
    unfold EY; rw [Real.log_exp]; dsimp only [B]; ring
  rw [hsum_f, hlog_lhs]; linarith


end Permutahedra132213.LowerTailAndBook
