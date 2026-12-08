import Permutahedra132213.PermutahedraBookBase

/-!
# Exponential Fixed-Point Induction `rigorous_ch` & Cauchy-Free Lower-Tail Positivity (`d ≥ 60`)

Builds on `PermutahedraBookBase.lean` (re-exporting `PKernel_conv_dominance`, `RPoly_ode`,
`JPoly 1..4`, Wallis/Stirling bounds, and integral-free convexity binomial bounds):
1. Scalar exponential recurrence `expRec`, `expRec_sum_le_exp`, `expRec_add_eq_conv`,
   and the general monotone fixed-point induction theorem `rigorous_ch_bound`.
2. Weighted-tail identity `weightedTail_mul_pow`, coefficient nonnegativity of `KPoly`/`FPoly`,
   and real-variable Chernoff tail bound `abs_a_coeff_tail_chernoff`.
3. Pure-`Nat` dyadic (`SH_D = 30`) upper/lower recurrence helpers with kernel-verified witness
   square-root tables (zero `Nat.sqrt` inside kernel `rfl`).
4. **Cauchy-Free Lower-Tail Positivity (`lower_tail_pos_d_ge_60`):**
   `S_{d,r}(1/4) > 0` and `S_{d,r}(c_*) > 0` for all `d ≥ 60`, `1 ≤ r ≤ ⌊d/4⌋`
   (upgrading `v2` Proposition 20 of `arXiv:2609.06096v2` from `d ≥ 2^{12} = 4096`).
-/

namespace Permutahedra132213.LowerTailAndBook

open Finset Polynomial Permutahedra132213.FiniteCert

/-! ### 1. Exponential Recurrence `expRec` & Fixed-Point Induction `rigorous_ch_bound` -/

/-- Scalar exponential recurrence `h(0) = 1`, `s · h(s) = ∑_{k=1}^s k · v(k) · h(s - k)`. -/
noncomputable def expRec (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 =>
    (∑ j ∈ range (s + 1), ((j + 1 : ℕ) : ℝ) * v (j + 1) * expRec v (s - j)) / ((s + 1 : ℕ) : ℝ)

lemma expRec_zero (v : ℕ → ℝ) : expRec v 0 = 1 := by simp [expRec]

lemma expRec_succ (v : ℕ → ℝ) (s : ℕ) :
    ((s + 1 : ℕ) : ℝ) * expRec v (s + 1) =
      ∑ k ∈ Icc 1 (s + 1), (k : ℝ) * v k * expRec v (s + 1 - k) := by
  rw [expRec, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero s))]
  refine sum_bij (fun j _ => j + 1) (fun j hj => mem_Icc.2 (by rw [mem_range] at hj; omega))
    (fun _ _ _ _ h => by omega)
    (fun k hk => ⟨k - 1, mem_range.2 (by rw [mem_Icc] at hk; omega), by rw [mem_Icc] at hk; omega⟩)
    (fun j _ => by rw [show s + 1 - (j + 1) = s - j by omega])

lemma expRec_eq_of_ode {v h : ℕ → ℝ} (h0 : h 0 = 1)
    (hode : ∀ s : ℕ, 1 ≤ s → (s : ℝ) * h s = ∑ k ∈ Icc 1 s, (k : ℝ) * v k * h (s - k)) :
    ∀ s : ℕ, h s = expRec v s := by
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | s'
    · rw [h0, expRec_zero]
    · refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero s')) ?_
      rw [hode (s' + 1) (by omega), expRec_succ]
      refine sum_congr rfl fun k hk => by rw [mem_Icc] at hk; rw [ih (s' + 1 - k) (by omega)]

lemma expRec_nonneg {v : ℕ → ℝ} (hv : ∀ k : ℕ, 1 ≤ k → 0 ≤ v k) : ∀ s, 0 ≤ expRec v s := by
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | s'
    · simp [expRec_zero]
    · rw [expRec]
      exact div_nonneg (sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (by positivity) (hv (j + 1) (by omega))) (ih _ (by omega)))
        (by positivity)

lemma expRec_mono {v w : ℕ → ℝ} (hv : ∀ k : ℕ, 1 ≤ k → 0 ≤ v k)
    (hvw : ∀ k : ℕ, 1 ≤ k → v k ≤ w k) : ∀ s, expRec v s ≤ expRec w s := by
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | s'
    · simp [expRec_zero]
    · rw [expRec, expRec]
      refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hvw (j + 1) (by omega)) (by positivity))
        (ih _ (by omega)) (expRec_nonneg hv _)
        (mul_nonneg (by positivity) (le_trans (hv (j + 1) (by omega)) (hvw (j + 1) (by omega))))

lemma expRec_scale (v : ℕ → ℝ) (r : ℝ) (s : ℕ) :
    expRec (fun k => v k * r ^ k) s = expRec v s * r ^ s := by
  symm
  refine expRec_eq_of_ode (h := fun n => expRec v n * r ^ n) (by simp [expRec_zero]) (fun n hn => ?_) s
  have h := expRec_succ v (n - 1); rw [show n - 1 + 1 = n by omega] at h
  rw [show (n : ℝ) * (expRec v n * r ^ n) = ((n : ℝ) * expRec v n) * r ^ n by ring, h, sum_mul]
  refine sum_congr rfl fun k hk => ?_; rw [mem_Icc] at hk
  rw [show r ^ n = r ^ k * r ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk.2]]; ring

lemma coeff_sum_r {α : Type*} (s : Finset α) (f : α → Polynomial ℝ) (n : ℕ) :
    (∑ a ∈ s, f a).coeff n = ∑ a ∈ s, (f a).coeff n := map_sum (lcoeff ℝ n) f s

lemma eval_sum_r (x : ℝ) {α : Type*} (s : Finset α) (f : α → Polynomial ℝ) :
    (∑ a ∈ s, f a).eval x = ∑ a ∈ s, (f a).eval x := map_sum (evalRingHom x) f s

lemma eval₂_sum_r (x : ℝ) {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) :
    (∑ a ∈ s, f a).eval₂ (Rat.castHom ℝ) x = ∑ a ∈ s, (f a).eval₂ (Rat.castHom ℝ) x :=
  map_sum (eval₂RingHom (Rat.castHom ℝ) x) f s

lemma eval₂_prod_r (x : ℝ) {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) :
    (∏ a ∈ s, f a).eval₂ (Rat.castHom ℝ) x = ∏ a ∈ s, (f a).eval₂ (Rat.castHom ℝ) x :=
  map_prod (eval₂RingHom (Rat.castHom ℝ) x) f s

/-- Partial sums of `expRec v` agree with the truncated exponential polynomial coefficients. -/
lemma expRec_eq_trunc_exp_coeff (v : ℕ → ℝ) (M : ℕ) :
    ∀ s ≤ M, expRec v s =
      (∑ r ∈ range (M + 1), C ((r.factorial : ℝ)⁻¹) *
        (∑ k ∈ Icc 1 M, C (v k) * X ^ k) ^ r).coeff s := by
  let P : Polynomial ℝ := ∑ k ∈ Icc 1 M, C (v k) * X ^ k
  let E : Polynomial ℝ := ∑ r ∈ range (M + 1), C ((r.factorial : ℝ)⁻¹) * P ^ r
  have hPcoeff : ∀ k, P.coeff k = if 1 ≤ k ∧ k ≤ M then v k else 0 := fun k => by
    dsimp only [P]; rw [coeff_sum_r]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : 1 ≤ k ∧ k ≤ M
    · rw [sum_eq_single k]
      · simp [hk]
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hn; exact absurd (mem_Icc.2 hk) hn
    · rw [sum_eq_zero]
      · simp [hk]
      · intro b hb; rw [mem_Icc] at hb; simp [show k ≠ b by intro h; subst h; exact hk hb]
  have hP0 : P.coeff 0 = 0 := by rw [hPcoeff]; simp
  have hE0 : E.coeff 0 = 1 := by
    dsimp only [E]; rw [coeff_sum_r, sum_eq_single 0]
    · simp
    · intro r _ hr; rw [coeff_C_mul, pow_coeff_eq_zero_of_coeff_zero hP0 r 0 (by omega), mul_zero]
    · intro hn; exact absurd (mem_range.2 (Nat.succ_pos M)) hn
  have hderiv : derivative E = derivative P * (E - C ((M.factorial : ℝ)⁻¹) * P ^ M) := by
    have hsplit : E - C ((M.factorial : ℝ)⁻¹) * P ^ M =
        ∑ r ∈ range M, C ((r.factorial : ℝ)⁻¹) * P ^ r := by
      dsimp only [E]; rw [sum_range_succ]; ring
    rw [hsplit]; dsimp only [E]; rw [map_sum, sum_range_succ']
    simp only [pow_zero, mul_one, derivative_C, add_zero, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, Nat.add_sub_cancel]
    have hfac : ((r + 1 : ℕ) : ℝ) * ((r + 1).factorial : ℝ)⁻¹ = (r.factorial : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      field_simp [Nat.cast_ne_zero.2 (Nat.succ_ne_zero r)]
    rw [show C (((r + 1).factorial : ℝ)⁻¹) * (C ((r + 1 : ℕ) : ℝ) * P ^ r * derivative P) =
      derivative P * (C (((r + 1 : ℕ) : ℝ) * ((r + 1).factorial : ℝ)⁻¹) * P ^ r) by
        rw [map_mul]; ring, hfac]
  intro s hs; symm
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | s'
    · rw [hE0, expRec_zero]
    · have hc := congrArg (fun Q => Q.coeff s') hderiv
      rw [coeff_derivative, mul_sub, coeff_sub] at hc
      have htail : (derivative P * (C ((M.factorial : ℝ)⁻¹) * P ^ M)).coeff s' = 0 := by
        rw [coeff_mul]; refine sum_eq_zero fun x hx => ?_; rw [mem_antidiagonal] at hx
        rw [coeff_C_mul, pow_coeff_eq_zero_of_coeff_zero hP0 M x.2 (by omega), mul_zero, mul_zero]
      rw [htail, sub_zero, coeff_mul] at hc
      refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero s')) ?_
      rw [expRec_succ]; change ((s' + 1 : ℕ) : ℝ) * E.coeff (s' + 1) = _
      rw [show ((s' + 1 : ℕ) : ℝ) = (s' : ℝ) + 1 by push_cast; rfl, mul_comm, hc]
      refine sum_bij (fun x _ => x.1 + 1)
        (fun x hx => mem_Icc.2 (by rw [mem_antidiagonal] at hx; omega))
        (fun x₁ h₁ x₂ h₂ he => by rw [mem_antidiagonal] at h₁ h₂; ext <;> omega)
        (fun k hk => ⟨(k - 1, s' + 1 - k), mem_antidiagonal.2 (by rw [mem_Icc] at hk; omega), by rw [mem_Icc] at hk; omega⟩)
        (fun x hx => by
          rw [mem_antidiagonal] at hx
          rw [coeff_derivative, hPcoeff, ite_eq_left (by omega : 1 ≤ x.1 + 1 ∧ x.1 + 1 ≤ M),
              show s' + 1 - (x.1 + 1) = x.2 by omega, ih x.2 (by omega) (by omega)]
          push_cast; ring)

lemma expRec_sum_le_exp {v : ℕ → ℝ} {A : ℝ} (hv : ∀ k : ℕ, 1 ≤ k → 0 ≤ v k) (hA : 0 ≤ A)
    (hsum : ∀ M, ∑ k ∈ Icc 1 M, v k ≤ A) (M : ℕ) :
    ∑ s ∈ range (M + 1), expRec v s ≤ Real.exp A := by
  let P : Polynomial ℝ := ∑ k ∈ Icc 1 M, C (v k) * X ^ k
  let E : Polynomial ℝ := ∑ r ∈ range (M + 1), C ((r.factorial : ℝ)⁻¹) * P ^ r
  have hPnn : ∀ k, 0 ≤ P.coeff k := fun k => by
    dsimp only [P]; rw [coeff_sum_r]
    refine sum_nonneg fun i hi => ?_
    rw [mem_Icc] at hi; rw [coeff_C_mul, coeff_X_pow]
    split_ifs
    · exact mul_nonneg (hv i hi.1) zero_le_one
    · rw [mul_zero]
  have hPpow_nn : ∀ r k, 0 ≤ (P ^ r).coeff k := fun r => by
    induction r with
    | zero => intro k; simp [coeff_one]; split_ifs <;> norm_num
    | succ r ih => intro k; rw [pow_succ, coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (ih x.1) (hPnn x.2)
  have hEnn : ∀ k, 0 ≤ E.coeff k := fun k => by
    dsimp only [E]; rw [coeff_sum_r]
    exact sum_nonneg fun r _ => by rw [coeff_C_mul]; exact mul_nonneg (by positivity) (hPpow_nn r k)
  calc ∑ s ∈ range (M + 1), expRec v s
      = ∑ s ∈ range (M + 1), E.coeff s := sum_congr rfl fun s hs =>
          expRec_eq_trunc_exp_coeff v M s (Nat.lt_succ_iff.1 (mem_range.1 hs))
    _ ≤ ∑ s ∈ range (max (M + 1) (E.natDegree + 1)), E.coeff s :=
        sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) fun k _ _ => hEnn k
    _ = E.eval 1 := by
        rw [Polynomial.eval_eq_sum_range' (n := max (M + 1) (E.natDegree + 1))
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))]; simp
    _ = ∑ r ∈ range (M + 1), (P.eval 1) ^ r / (r.factorial : ℝ) := by
        dsimp only [E]; rw [eval_sum_r]
        exact sum_congr rfl fun r _ => by simp [div_eq_inv_mul]
    _ ≤ ∑ r ∈ range (M + 1), A ^ r / (r.factorial : ℝ) := by
        have hP1 : P.eval 1 = ∑ k ∈ Icc 1 M, v k := by dsimp only [P]; rw [eval_sum_r]; simp
        have hP1_nn : 0 ≤ P.eval 1 := by rw [hP1]; exact sum_nonneg fun k hk => hv k (mem_Icc.1 hk).1
        exact sum_le_sum fun r _ => div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hP1_nn (hP1 ▸ hsum M) r) (by positivity)
    _ ≤ Real.exp A := Real.sum_le_exp_of_nonneg hA (M + 1)

lemma expRec_add_eq_conv (v w : ℕ → ℝ) (s : ℕ) :
    expRec (fun k => v k + w k) s = ∑ t ∈ range (s + 1), expRec v t * expRec w (s - t) := by
  symm
  refine expRec_eq_of_ode (h := fun n => ∑ t ∈ range (n + 1), expRec v t * expRec w (n - t))
    (by simp [expRec_zero]) (fun n hn => ?_) s
  have hsplit : (n : ℝ) * ∑ t ∈ range (n + 1), expRec v t * expRec w (n - t) =
      (∑ t ∈ range (n + 1), ((t : ℝ) * expRec v t) * expRec w (n - t)) +
      (∑ t ∈ range (n + 1), expRec v t * (((n - t : ℕ) : ℝ) * expRec w (n - t))) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_; rw [mem_range] at ht
    have hnt : (t : ℝ) + ((n - t : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show t + (n - t) = n by omega)
    linear_combination -(expRec v t * expRec w (n - t)) * hnt
  rw [hsplit]
  have hL : ∑ t ∈ range (n + 1), ((t : ℝ) * expRec v t) * expRec w (n - t) =
      ∑ k ∈ Icc 1 n, (k : ℝ) * v k * ∑ u ∈ range (n - k + 1), expRec v u * expRec w (n - k - u) := by
    have h0 : ∑ t ∈ range (n + 1), ((t : ℝ) * expRec v t) * expRec w (n - t) =
        ∑ t ∈ Icc 1 n, (∑ k ∈ Icc 1 t, (k : ℝ) * v k * expRec v (t - k)) * expRec w (n - t) := by
      rw [sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
      refine sum_bij (fun i _ => i + 1) (fun i hi => mem_Icc.2 (by rw [mem_range] at hi; omega))
        (fun _ _ _ _ h => by omega)
        (fun t ht => ⟨t - 1, mem_range.2 (by rw [mem_Icc] at ht; omega), by rw [mem_Icc] at ht; omega⟩)
        (fun i _ => by rw [expRec_succ])
    rw [h0]; simp_rw [sum_mul, mul_sum]; rw [sum_sigma', sum_sigma']
    refine sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨t, k⟩ hp; simp only [mem_sigma, mem_Icc, mem_range] at hp ⊢; omega
    · rintro ⟨t₁, k₁⟩ h₁ ⟨t₂, k₂⟩ h₂ he
      simp only [mem_sigma, mem_Icc] at h₁ h₂
      rcases Sigma.mk.inj_iff.1 he with ⟨hk, hu⟩
      have hk' : k₁ = k₂ := hk
      have hu' : t₁ - k₁ = t₂ - k₂ := eq_of_heq hu
      have ht : t₁ = t₂ := by omega
      subst hk'; subst ht; rfl
    · rintro ⟨k, u⟩ hq; simp only [mem_sigma, mem_Icc, mem_range] at hq
      exact ⟨⟨k + u, k⟩, by simp only [mem_sigma, mem_Icc]; omega, by simp⟩
    · rintro ⟨t, k⟩ hp; simp only [mem_sigma, mem_Icc] at hp
      rw [show n - k - (t - k) = n - t by omega]; ring
  have hR : ∑ t ∈ range (n + 1), expRec v t * (((n - t : ℕ) : ℝ) * expRec w (n - t)) =
      ∑ k ∈ Icc 1 n, (k : ℝ) * w k * ∑ u ∈ range (n - k + 1), expRec v u * expRec w (n - k - u) := by
    have h0 : ∑ t ∈ range (n + 1), expRec v t * (((n - t : ℕ) : ℝ) * expRec w (n - t)) =
        ∑ t ∈ range n, expRec v t * ∑ k ∈ Icc 1 (n - t), (k : ℝ) * w k * expRec w (n - t - k) := by
      rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine sum_congr rfl fun t ht => ?_; rw [mem_range] at ht
      have hsucc := expRec_succ w (n - t - 1); rw [show n - t - 1 + 1 = n - t by omega] at hsucc; rw [hsucc]
    rw [h0]; simp_rw [mul_sum]; rw [sum_sigma', sum_sigma']
    refine sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨t, k⟩ hp; simp only [mem_sigma, mem_range, mem_Icc] at hp ⊢; omega
    · rintro ⟨t₁, k₁⟩ _ ⟨t₂, k₂⟩ _ he
      rcases Sigma.mk.inj_iff.1 he with ⟨hk, ht⟩
      have ht' : t₁ = t₂ := eq_of_heq ht
      subst hk; subst ht'; rfl
    · rintro ⟨k, u⟩ hq; simp only [mem_sigma, mem_Icc, mem_range] at hq
      exact ⟨⟨u, k⟩, by simp only [mem_sigma, mem_range, mem_Icc]; omega, rfl⟩
    · rintro ⟨t, k⟩ hp; simp only [mem_sigma, mem_range, mem_Icc] at hp
      rw [show n - k - t = n - t - k by omega]; ring
  rw [hL, hR, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- **Fixed-Point Tail Induction (`rigorous_ch_bound`):**
    If `v k ≥ 0`, `v k · k^{5/2} ≤ mt` for `k ≥ n_ex / 2`, `∑_{k=1}^M v k ≤ A`, and the
    monotone split-tail fixed-point inequality holds, then `expRec v s · s^2 · √s ≤ C_h`
    for all `s ≥ n_ex / 2`. -/
theorem rigorous_ch_bound {v : ℕ → ℝ} {n_ex k1 : ℕ}
    {mt A expA kvs kv_rest hs_sm_lo r25 r15 sq32 sq8 eps C_h : ℝ}
    (hnex : 2 ≤ n_ex) (hk1 : 1 ≤ k1) (hk1_le : k1 ≤ n_ex / 2)
    (hv : ∀ k : ℕ, 1 ≤ k → 0 ≤ v k) (hmt : 0 ≤ mt) (hA : 0 ≤ A) (hC : 0 ≤ C_h)
    (hmt_bd : ∀ k : ℕ, n_ex / 2 ≤ k → v k * ((k : ℝ) ^ 2 * Real.sqrt k) ≤ mt)
    (hsumA : ∀ M, ∑ k ∈ Icc 1 M, v k ≤ A)
    (hexpA : Real.exp A ≤ expA)
    (hkvs : ∑ k ∈ Icc 1 k1, (k : ℝ) * v k ≤ kvs)
    (hkv_rest : ∀ M, ∑ k ∈ Icc (k1 + 1) M, (k : ℝ) * v k ≤ kv_rest)
    (hsm_lo : hs_sm_lo ≤ ∑ t ∈ Icc 1 k1, expRec v t)
    (hr25 : (((n_ex + 1 : ℕ) : ℝ) / ((n_ex + 1 - k1 : ℕ) : ℝ)) ^ 2 *
        Real.sqrt (((n_ex + 1 : ℕ) : ℝ) / ((n_ex + 1 - k1 : ℕ) : ℝ)) ≤ r25)
    (hr15 : (((n_ex + 1 : ℕ) : ℝ) / ((n_ex + 1 - k1 : ℕ) : ℝ)) *
        Real.sqrt (((n_ex + 1 : ℕ) : ℝ) / ((n_ex + 1 - k1 : ℕ) : ℝ)) ≤ r15)
    (hsq32 : 4 * Real.sqrt 2 ≤ sq32) (hsq8 : 2 * Real.sqrt 2 ≤ sq8) (hr15_le : r15 ≤ sq8)
    (heps : (r25 * kvs + sq32 * kv_rest) / ((n_ex + 1 : ℕ) : ℝ) ≤ eps)
    (hcind : mt * (1 + sq8 * (expA - 1) - (sq8 - r15) * hs_sm_lo) ≤ C_h * (1 - eps))
    (hbase : ∀ s : ℕ, n_ex / 2 ≤ s → s ≤ n_ex → expRec v s * ((s : ℝ) ^ 2 * Real.sqrt s) ≤ C_h) :
    ∀ s : ℕ, n_ex / 2 ≤ s → expRec v s * ((s : ℝ) ^ 2 * Real.sqrt s) ≤ C_h := by
  intro s hs
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases hle : s ≤ n_ex
    · exact hbase s hs hle
    · have hs_ge : n_ex + 1 ≤ s := by omega
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      have hsq_s : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 hs_pos
      have hode := expRec_succ v (s - 1); rw [show s - 1 + 1 = s by omega] at hode
      have hrat_mono : ∀ t ≤ k1, (s : ℝ) / ((s - t : ℕ) : ℝ) ≤
          ((n_ex + 1 : ℕ) : ℝ) / ((n_ex + 1 - k1 : ℕ) : ℝ) := fun t ht => by
        rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < s - t by omega))
            (by exact_mod_cast (show 0 < n_ex + 1 - k1 by omega))]
        have : s * (n_ex + 1 - k1) ≤ (n_ex + 1) * (s - t) := by
          zify [show t ≤ s by omega, show k1 ≤ n_ex + 1 by omega]; nlinarith
        exact_mod_cast this
      have hpow25_sm : ∀ t ≤ k1, ((s : ℝ) ^ 2 * Real.sqrt s) /
          (((s - t : ℕ) : ℝ) ^ 2 * Real.sqrt (s - t : ℕ)) ≤ r25 := fun t ht => by
        have hrm := hrat_mono t ht
        rw [show ((s : ℝ) ^ 2 * Real.sqrt s) / (((s - t : ℕ) : ℝ) ^ 2 * Real.sqrt (s - t : ℕ)) =
            ((s : ℝ) / ((s - t : ℕ) : ℝ)) ^ 2 * Real.sqrt ((s : ℝ) / ((s - t : ℕ) : ℝ)) by
              rw [div_pow, Real.sqrt_div (le_of_lt hs_pos)]; ring]
        exact le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hrm 2)
          (Real.sqrt_le_sqrt hrm) (Real.sqrt_nonneg _) (by positivity)) hr25
      have hpow15_sm : ∀ t ≤ k1, ((s : ℝ) * Real.sqrt s) /
          (((s - t : ℕ) : ℝ) * Real.sqrt (s - t : ℕ)) ≤ r15 := fun t ht => by
        have hrm := hrat_mono t ht
        rw [show ((s : ℝ) * Real.sqrt s) / (((s - t : ℕ) : ℝ) * Real.sqrt (s - t : ℕ)) =
            ((s : ℝ) / ((s - t : ℕ) : ℝ)) * Real.sqrt ((s : ℝ) / ((s - t : ℕ) : ℝ)) by
              rw [Real.sqrt_div (le_of_lt hs_pos)]; ring]
        exact le_trans (mul_le_mul hrm (Real.sqrt_le_sqrt hrm) (Real.sqrt_nonneg _) (by positivity)) hr15
      have hpow25_hlf : ∀ r, s ≤ 2 * r → ((s : ℝ) ^ 2 * Real.sqrt s) /
          ((r : ℝ) ^ 2 * Real.sqrt r) ≤ sq32 := fun r hr => by
        have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
        have h2 : (s : ℝ) / (r : ℝ) ≤ 2 := by rw [div_le_iff₀ hrp]; exact_mod_cast hr
        rw [show ((s : ℝ) ^ 2 * Real.sqrt s) / ((r : ℝ) ^ 2 * Real.sqrt r) =
            ((s : ℝ) / (r : ℝ)) ^ 2 * Real.sqrt ((s : ℝ) / (r : ℝ)) by
              rw [div_pow, Real.sqrt_div (le_of_lt hs_pos)]; ring]
        exact le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h2 2)
          (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (by positivity)) (by norm_num; linarith)
      have hpow15_hlf : ∀ r, s ≤ 2 * r → ((s : ℝ) * Real.sqrt s) /
          ((r : ℝ) * Real.sqrt r) ≤ sq8 := fun r hr => by
        have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
        have h2 : (s : ℝ) / (r : ℝ) ≤ 2 := by rw [div_le_iff₀ hrp]; exact_mod_cast hr
        rw [show ((s : ℝ) * Real.sqrt s) / ((r : ℝ) * Real.sqrt r) =
            ((s : ℝ) / (r : ℝ)) * Real.sqrt ((s : ℝ) / (r : ℝ)) by
              rw [Real.sqrt_div (le_of_lt hs_pos)]; ring]
        exact le_trans (mul_le_mul h2 (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (by positivity)) hsq8
      have hpart : ∑ k ∈ Icc 1 s, (k : ℝ) * v k * expRec v (s - k) =
          (∑ k ∈ Icc 1 k1, (k : ℝ) * v k * expRec v (s - k)) +
          (∑ k ∈ Icc (k1 + 1) (s / 2), (k : ℝ) * v k * expRec v (s - k)) +
          (∑ k ∈ Icc (s / 2 + 1) s, (k : ℝ) * v k * expRec v (s - k)) := by
        have h1 : Icc 1 s = Icc 1 (s / 2) ∪ Icc (s / 2 + 1) s := by ext x; simp only [mem_Icc, mem_union]; omega
        have h2 : Icc 1 (s / 2) = Icc 1 k1 ∪ Icc (k1 + 1) (s / 2) := by ext x; simp only [mem_Icc, mem_union]; omega
        rw [h1, sum_union (Finset.disjoint_left.2 fun x h₁ h₂ => by rw [mem_Icc] at h₁ h₂; omega),
            h2, sum_union (Finset.disjoint_left.2 fun x h₁ h₂ => by rw [mem_Icc] at h₁ h₂; omega)]
      have hS1 : (∑ k ∈ Icc 1 k1, (k : ℝ) * v k * expRec v (s - k)) * ((s : ℝ) * Real.sqrt s) ≤
          C_h * (r25 * kvs) / (s : ℝ) := by
        rw [sum_mul]
        calc ∑ k ∈ Icc 1 k1, (k : ℝ) * v k * expRec v (s - k) * ((s : ℝ) * Real.sqrt s)
            ≤ ∑ k ∈ Icc 1 k1, (k : ℝ) * v k * (C_h * r25 / (s : ℝ)) := by
              refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
              have hd : (0 : ℝ) < ((s - k : ℕ) : ℝ) ^ 2 * Real.sqrt (s - k : ℕ) :=
                mul_pos (pow_pos (by exact_mod_cast (show 0 < s - k by omega)) 2)
                  (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < s - k by omega)))
              have h1 : expRec v (s - k) * ((s : ℝ) * Real.sqrt s) ≤ C_h * r25 / (s : ℝ) :=
                calc expRec v (s - k) * ((s : ℝ) * Real.sqrt s)
                    ≤ (C_h / (((s - k : ℕ) : ℝ) ^ 2 * Real.sqrt (s - k : ℕ))) * ((s : ℝ) * Real.sqrt s) :=
                      mul_le_mul_of_nonneg_right ((le_div_iff₀ hd).2 (ih (s - k) (by omega) (by omega))) (by positivity)
                  _ = C_h * (((s : ℝ) ^ 2 * Real.sqrt s) / (((s - k : ℕ) : ℝ) ^ 2 * Real.sqrt (s - k : ℕ))) / (s : ℝ) := by
                      field_simp [ne_of_gt hs_pos, ne_of_gt hd]
                  _ ≤ C_h * r25 / (s : ℝ) := div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hpow25_sm k hk.2) hC) (le_of_lt hs_pos)
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) (hv k hk.1))
          _ = (∑ k ∈ Icc 1 k1, (k : ℝ) * v k) * (C_h * r25 / (s : ℝ)) := (sum_mul _ _ _).symm
          _ ≤ kvs * (C_h * r25 / (s : ℝ)) := mul_le_mul_of_nonneg_right hkvs
                (div_nonneg (mul_nonneg hC (le_trans (by positivity) hr25)) (le_of_lt hs_pos))
          _ = C_h * (r25 * kvs) / (s : ℝ) := by ring
      have hS2 : (∑ k ∈ Icc (k1 + 1) (s / 2), (k : ℝ) * v k * expRec v (s - k)) * ((s : ℝ) * Real.sqrt s) ≤
          C_h * (sq32 * kv_rest) / (s : ℝ) := by
        rw [sum_mul]
        calc ∑ k ∈ Icc (k1 + 1) (s / 2), (k : ℝ) * v k * expRec v (s - k) * ((s : ℝ) * Real.sqrt s)
            ≤ ∑ k ∈ Icc (k1 + 1) (s / 2), (k : ℝ) * v k * (C_h * sq32 / (s : ℝ)) := by
              refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
              have hd : (0 : ℝ) < ((s - k : ℕ) : ℝ) ^ 2 * Real.sqrt (s - k : ℕ) :=
                mul_pos (pow_pos (by exact_mod_cast (show 0 < s - k by omega)) 2)
                  (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < s - k by omega)))
              have h1 : expRec v (s - k) * ((s : ℝ) * Real.sqrt s) ≤ C_h * sq32 / (s : ℝ) :=
                calc expRec v (s - k) * ((s : ℝ) * Real.sqrt s)
                    ≤ (C_h / (((s - k : ℕ) : ℝ) ^ 2 * Real.sqrt (s - k : ℕ))) * ((s : ℝ) * Real.sqrt s) :=
                      mul_le_mul_of_nonneg_right ((le_div_iff₀ hd).2 (ih (s - k) (by omega) (by omega))) (by positivity)
                  _ = C_h * (((s : ℝ) ^ 2 * Real.sqrt s) / (((s - k : ℕ) : ℝ) ^ 2 * Real.sqrt (s - k : ℕ))) / (s : ℝ) := by
                      field_simp [ne_of_gt hs_pos, ne_of_gt hd]
                  _ ≤ C_h * sq32 / (s : ℝ) := div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hpow25_hlf (s - k) (by omega)) hC) (le_of_lt hs_pos)
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) (hv k (by omega)))
          _ = (∑ k ∈ Icc (k1 + 1) (s / 2), (k : ℝ) * v k) * (C_h * sq32 / (s : ℝ)) := (sum_mul _ _ _).symm
          _ ≤ kv_rest * (C_h * sq32 / (s : ℝ)) := mul_le_mul_of_nonneg_right (hkv_rest (s / 2))
                (div_nonneg (mul_nonneg hC (le_trans (by positivity) hsq32)) (le_of_lt hs_pos))
          _ = C_h * (sq32 * kv_rest) / (s : ℝ) := by ring
      have hS3 : (∑ k ∈ Icc (s / 2 + 1) s, (k : ℝ) * v k * expRec v (s - k)) * ((s : ℝ) * Real.sqrt s) ≤
          mt * (1 + sq8 * (expA - 1) - (sq8 - r15) * hs_sm_lo) := by
        have hbij : ∑ k ∈ Icc (s / 2 + 1) s, (k : ℝ) * v k * expRec v (s - k) * ((s : ℝ) * Real.sqrt s) =
            ∑ t ∈ range (s - s / 2), ((s - t : ℕ) : ℝ) * v (s - t) * expRec v t * ((s : ℝ) * Real.sqrt s) :=
          sum_bij (fun k _ => s - k) (fun k hk => mem_range.2 (by rw [mem_Icc] at hk; omega))
            (fun k₁ h₁ k₂ h₂ he => by rw [mem_Icc] at h₁ h₂; omega)
            (fun t ht => ⟨s - t, mem_Icc.2 (by rw [mem_range] at ht; omega), by rw [mem_range] at ht; omega⟩)
            (fun k hk => by rw [mem_Icc] at hk; rw [show s - (s - k) = k by omega])
        rw [sum_mul, hbij]
        have hterm : ∀ t ∈ range (s - s / 2),
            ((s - t : ℕ) : ℝ) * v (s - t) * expRec v t * ((s : ℝ) * Real.sqrt s) ≤
              mt * (expRec v t * (((s : ℝ) * Real.sqrt s) / (((s - t : ℕ) : ℝ) * Real.sqrt (s - t : ℕ)))) := by
          intro t ht; rw [mem_range] at ht
          have hst_p : (0 : ℝ) < ((s - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < s - t by omega)
          have hsq_p : 0 < Real.sqrt ((s - t : ℕ) : ℝ) := Real.sqrt_pos.2 hst_p
          have hkv : ((s - t : ℕ) : ℝ) * v (s - t) ≤ mt / (((s - t : ℕ) : ℝ) * Real.sqrt (s - t : ℕ)) := by
            rw [le_div_iff₀ (mul_pos hst_p hsq_p)]; linarith [hmt_bd (s - t) (by omega), sq ((s - t : ℕ) : ℝ)]
          calc ((s - t : ℕ) : ℝ) * v (s - t) * expRec v t * ((s : ℝ) * Real.sqrt s)
              ≤ (mt / (((s - t : ℕ) : ℝ) * Real.sqrt (s - t : ℕ))) * expRec v t * ((s : ℝ) * Real.sqrt s) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkv (expRec_nonneg hv t)) (by positivity)
            _ = mt * (expRec v t * (((s : ℝ) * Real.sqrt s) / (((s - t : ℕ) : ℝ) * Real.sqrt (s - t : ℕ)))) := by ring
        refine le_trans (sum_le_sum hterm) ?_
        rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hmt
        have hsplit_t : range (s - s / 2) = {0} ∪ Icc 1 k1 ∪ Icc (k1 + 1) (s - s / 2 - 1) := by
          ext t; simp only [mem_range, mem_union, mem_singleton, mem_Icc]; omega
        rw [hsplit_t, sum_union (Finset.disjoint_left.2 fun t h₁ h₂ => by
              simp only [mem_union, mem_singleton, mem_Icc] at h₁ h₂; omega),
            sum_union (Finset.disjoint_left.2 fun t h₁ h₂ => by
              simp only [mem_singleton, mem_Icc] at h₁ h₂; omega),
            sum_singleton, Nat.sub_zero, expRec_zero, one_mul,
            div_self (ne_of_gt (mul_pos hs_pos hsq_s))]
        have hb1 : ∑ t ∈ Icc 1 k1, expRec v t * (((s : ℝ) * Real.sqrt s) / (((s - t : ℕ) : ℝ) * Real.sqrt (s - t : ℕ))) ≤
            r15 * ∑ t ∈ Icc 1 k1, expRec v t := by
          rw [mul_sum]; refine sum_le_sum fun t ht => ?_
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hpow15_sm t (mem_Icc.1 ht).2) (expRec_nonneg hv t)
        have hb2 : ∑ t ∈ Icc (k1 + 1) (s - s / 2 - 1),
              expRec v t * (((s : ℝ) * Real.sqrt s) / (((s - t : ℕ) : ℝ) * Real.sqrt (s - t : ℕ))) ≤
            sq8 * ∑ t ∈ Icc (k1 + 1) (s - s / 2 - 1), expRec v t := by
          rw [mul_sum]; refine sum_le_sum fun t ht => ?_; rw [mem_Icc] at ht; rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hpow15_hlf (s - t) (by omega)) (expRec_nonneg hv t)
        have htot : 1 + (∑ t ∈ Icc 1 k1, expRec v t) + ∑ t ∈ Icc (k1 + 1) (s - s / 2 - 1), expRec v t ≤ expA := by
          have := le_trans (expRec_sum_le_exp hv hA hsumA (s - s / 2 - 1)) hexpA
          have heq : range (s - s / 2 - 1 + 1) = {0} ∪ Icc 1 k1 ∪ Icc (k1 + 1) (s - s / 2 - 1) := by
            ext t; simp only [mem_range, mem_union, mem_singleton, mem_Icc]; omega
          rw [heq, sum_union (Finset.disjoint_left.2 fun t h₁ h₂ => by
                simp only [mem_union, mem_singleton, mem_Icc] at h₁ h₂; omega),
              sum_union (Finset.disjoint_left.2 fun t h₁ h₂ => by
                simp only [mem_singleton, mem_Icc] at h₁ h₂; omega),
              sum_singleton, expRec_zero] at this
          exact this
        have hsq8_nn : 0 ≤ sq8 := le_trans (by positivity) hsq8
        nlinarith
      have hratio_s : (r25 * kvs + sq32 * kv_rest) / (s : ℝ) ≤ eps := by
        refine le_trans (div_le_div_of_nonneg_left ?_ (by positivity) (by exact_mod_cast hs_ge)) heps
        have hr25_nn : 0 ≤ r25 := le_trans (by positivity) hr25
        have hsq32_nn : 0 ≤ sq32 := le_trans (by positivity) hsq32
        have hkvs_nn : 0 ≤ kvs := le_trans (sum_nonneg fun k hk => mul_nonneg (by positivity) (hv k (mem_Icc.1 hk).1)) hkvs
        have hkvr_nn : 0 ≤ kv_rest := le_trans (by rw [Icc_eq_empty (by omega : ¬ k1 + 1 ≤ 0), sum_empty]) (hkv_rest 0)
        positivity
      rw [show expRec v s * ((s : ℝ) ^ 2 * Real.sqrt s) = ((s : ℝ) * expRec v s) * ((s : ℝ) * Real.sqrt s) by ring,
          hode, hpart, add_mul, add_mul]
      have hcomb : C_h * (r25 * kvs) / (s : ℝ) + C_h * (sq32 * kv_rest) / (s : ℝ) =
          C_h * ((r25 * kvs + sq32 * kv_rest) / (s : ℝ)) := by ring
      nlinarith [hS1, hS2, hS3, mul_le_mul_of_nonneg_left hratio_s hC]

/-! ### 2. Tail Identity, Nonnegativity & Real-Variable Chernoff Bound -/

lemma weightedTail_mul_pow {d r : ℕ} (hd : 4 ≤ d) (hr2 : r ≤ d - 2) (c : ℝ) :
    c ^ r * weightedTail d r c =
      (APoly d).eval₂ (Rat.castHom ℝ) c -
      (∑ j ∈ range r, (a_coeff d j : ℝ) * c ^ j) -
      (a_coeff d (d - 1) : ℝ) * c ^ (d - 1) := by
  unfold weightedTail APoly; rw [eval₂_sum_r, mul_sum]
  have hpart : range d = range r ∪ Icc r (d - 2) ∪ {d - 1} := by
    ext j; simp only [mem_range, mem_union, mem_Icc, mem_singleton]; omega
  rw [hpart, sum_union (Finset.disjoint_left.2 fun j h1 h2 => by
        simp only [mem_union, mem_range, mem_Icc, mem_singleton] at h1 h2; omega),
      sum_union (Finset.disjoint_left.2 fun j h1 h2 => by
        simp only [mem_range, mem_Icc] at h1 h2; omega),
      sum_singleton]
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Rat.coe_castHom]
  have hmid : ∑ j ∈ Icc r (d - 2), c ^ r * (c ^ (j - r) * (a_coeff d j : ℝ)) =
      ∑ j ∈ Icc r (d - 2), (a_coeff d j : ℝ) * c ^ j :=
    sum_congr rfl fun j hj => by
      rw [mem_Icc] at hj; rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj.1, mul_comm]
  linarith

lemma binomPoly_eval_eq_prod {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    (binomPoly ((1 + X) * C (m : ℚ) - 1) (m - 1)).eval₂ (Rat.castHom ℝ) y =
      ∏ q ∈ Ico 1 m, (1 + (m : ℝ) * y / (q : ℝ)) := by
  unfold binomPoly; rw [eval₂_mul, eval₂_C, Rat.coe_castHom, eval₂_prod_r]
  have hfac : ((m - 1).factorial : ℝ) = ∏ q ∈ Ico 1 m, (q : ℝ) := by
    have := prod_Ico_one_eq_factorial (m - 1)
    rw [show m - 1 + 1 = m by omega] at this; rw [← this, Nat.cast_prod]
  rw [Rat.cast_inv, Rat.cast_natCast, hfac]
  have hprod : ∏ j ∈ range (m - 1),
      ((1 + X) * C (m : ℚ) - 1 - C (j : ℚ)).eval₂ (Rat.castHom ℝ) y =
      ∏ q ∈ Ico 1 m, ((q : ℝ) * (1 + (m : ℝ) * y / (q : ℝ))) := by
    refine prod_bij (fun j _ => m - 1 - j) (fun j hj => mem_Ico.2 (by rw [mem_range] at hj; omega))
      (fun j₁ h₁ j₂ h₂ he => by rw [mem_range] at h₁ h₂; omega)
      (fun q hq => ⟨m - 1 - q, mem_range.2 (by rw [mem_Ico] at hq; omega), by rw [mem_Ico] at hq; omega⟩)
      (fun j hj => ?_)
    rw [mem_range] at hj
    simp only [eval₂_sub, eval₂_mul, eval₂_add, eval₂_one, eval₂_X, eval₂_C, Rat.coe_castHom, Rat.cast_natCast]
    have hq0 : ((m - 1 - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hcast : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - (j : ℝ) := by
      have : ((m - 1 - j + j + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (show m - 1 - j + j + 1 = m by omega)
      push_cast at this; linarith
    field_simp [hq0]; linarith
  rw [hprod, Finset.prod_mul_distrib, ← mul_assoc,
      inv_mul_cancel₀ (prod_ne_zero_iff.2 fun q hq => Nat.cast_ne_zero.2 (by rw [mem_Ico] at hq; omega)),
      one_mul]

lemma KPoly_coeff_nonneg (k q : ℕ) : 0 ≤ (KPoly k).coeff q := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [KPoly]
  · unfold KPoly; rw [ite_eq_right (by omega), coeff_C_mul, coeff_finset_sum_q]
    refine mul_nonneg (by positivity) (sum_nonneg fun h hh => ?_)
    rw [coeff_C_mul]; refine mul_nonneg (by positivity) ?_
    unfold binomPoly; rw [coeff_C_mul]; refine mul_nonneg (by positivity) ?_
    have hlin : ∀ j ∈ range (k / h - 1), ∀ r,
        0 ≤ ((1 + X) * C ((k / h : ℕ) : ℚ) - 1 - C (j : ℚ)).coeff r := fun j hj r => by
      rw [mem_range] at hj
      have heq : (1 + X) * C ((k / h : ℕ) : ℚ) - 1 - C (j : ℚ) =
          C (((k / h - 1 - j : ℕ) : ℚ)) + C ((k / h : ℕ) : ℚ) * X := by
        apply Polynomial.funext; intro x; simp
        have : ((k / h - 1 - j + j + 1 : ℕ) : ℚ) = ((k / h : ℕ) : ℚ) := by
          exact_mod_cast (show k / h - 1 - j + j + 1 = k / h by omega)
        push_cast at this; linarith
      rw [heq, coeff_add, coeff_C, coeff_C_mul, coeff_X]; split_ifs <;> positivity
    have hprod_nn : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ),
        (∀ i ∈ s, ∀ r, 0 ≤ (f i).coeff r) → ∀ r, 0 ≤ (∏ i ∈ s, f i).coeff r := by
      classical
      intro s f hf; induction s using Finset.induction_on with
      | empty => intro r; simp [coeff_one]; split_ifs <;> norm_num
      | @insert a s ha ih =>
        intro r; rw [Finset.prod_insert ha]
        exact coeff_mul_nonneg_q (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi)) r
    exact hprod_nn _ _ hlin q

lemma C_coeff_nonneg (d q : ℕ) : 0 ≤ C_coeff d q := by
  unfold C_coeff
  induction d using Nat.strong_induction_on generalizing q with
  | _ d ih =>
    rcases d with _ | d'
    · rw [FPoly_zero, coeff_one]; split_ifs <;> norm_num
    · have hc := congrArg (fun P => P.coeff q) (FPoly_ode (show 1 ≤ d' + 1 by omega))
      rw [coeff_C_mul, coeff_finset_sum_q] at hc
      have hsum_nn : 0 ≤ ∑ k ∈ Icc 1 (d' + 1), (C (k : ℚ) * KPoly k * FPoly (d' + 1 - k)).coeff q :=
        sum_nonneg fun k hk => by
          rw [mem_Icc] at hk
          exact coeff_mul_nonneg_q
            (fun r => by rw [coeff_C_mul]; exact mul_nonneg (by positivity) (KPoly_coeff_nonneg k r))
            (fun r => ih (d' + 1 - k) (by omega) r) q
      have hd_pos : (0 : ℚ) < ((d' + 1 : ℕ) : ℚ) := by positivity
      nlinarith

lemma KPoly_eval_nonneg (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ (KPoly k).eval₂ (Rat.castHom ℝ) y := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_nonneg fun q _ => mul_nonneg (by simp; exact_mod_cast KPoly_coeff_nonneg k q) (pow_nonneg hy q)

lemma FPoly_eval_eq_expRec (y : ℝ) (d : ℕ) :
    (FPoly d).eval₂ (Rat.castHom ℝ) y = expRec (fun k => (KPoly k).eval₂ (Rat.castHom ℝ) y) d := by
  refine expRec_eq_of_ode (h := fun n => (FPoly n).eval₂ (Rat.castHom ℝ) y)
    (by rw [FPoly_zero, eval₂_one]) (fun s hs => ?_) d
  have h := congrArg (fun P => P.eval₂ (Rat.castHom ℝ) y) (FPoly_ode hs)
  rw [eval₂_mul, eval₂_C, Rat.coe_castHom, Rat.cast_natCast, eval₂_sum_r] at h
  rw [h]; exact sum_congr rfl fun _ _ => by simp

lemma APoly_eval_real {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : c ≠ 1) :
    (APoly d).eval₂ (Rat.castHom ℝ) c =
      (1 - c) ^ (d - 1) * (FPoly d).eval₂ (Rat.castHom ℝ) (2 * c / (1 - c)) := by
  rw [APoly_eq_homog hd]; unfold homog
  rw [eval₂_sum_r,
      Polynomial.eval₂_eq_sum_range' (f := Rat.castHom ℝ) (p := FPoly d) (n := d)
        (lt_of_le_of_lt (FPoly_natDegree_le hd) (by omega)),
      mul_sum, show d - 1 + 1 = d by omega]
  have h1c : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  refine sum_congr rfl fun q hq => ?_; rw [mem_range] at hq
  simp only [eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, eval₂_sub, eval₂_one, eval₂_ofNat, Rat.coe_castHom]
  rw [div_pow, show (1 - c) ^ (d - 1) = (1 - c) ^ q * (1 - c) ^ (d - 1 - q) by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
  field_simp [h1c]

lemma abs_a_coeff_tail_chernoff {d r : ℕ} (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hrd : r ≤ d)
    {w c : ℝ} (hw : 0 < w) (hwc : w ≤ c) :
    ∑ j ∈ range r, |(a_coeff d j : ℝ)| * c ^ j ≤
      (c / w) ^ (r - 1) * (1 + w) ^ (d - 1) *
        (FPoly d).eval₂ (Rat.castHom ℝ) (2 * w / (1 + w)) := by
  have h1w : 0 < 1 + w := by linarith
  have hcw : 1 ≤ c / w := (one_le_div hw).2 hwc
  have habs : ∀ j < d, |(a_coeff d j : ℝ)| ≤
      ∑ q ∈ range (j + 1), (Nat.choose (d - 1 - q) (j - q) : ℝ) * (2 : ℝ) ^ q * (C_coeff d q : ℝ) := by
    intro j _; unfold a_coeff; rw [Rat.cast_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun q _ => ?_)
    push_cast
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        abs_of_nonneg (by exact_mod_cast C_coeff_nonneg d q)]
  calc ∑ j ∈ range r, |(a_coeff d j : ℝ)| * c ^ j
      ≤ (c / w) ^ (r - 1) * ∑ j ∈ range r, |(a_coeff d j : ℝ)| * w ^ j := by
        rw [mul_sum]; refine sum_le_sum fun j hj => ?_; rw [mem_range] at hj
        rw [show c ^ j = (c / w) ^ j * w ^ j by rw [← mul_pow, div_mul_cancel₀ _ (ne_of_gt hw)]]
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hcw (show j ≤ r - 1 by omega))
          (show 0 ≤ |(a_coeff d j : ℝ)| * w ^ j by positivity)]
    _ ≤ (c / w) ^ (r - 1) * ∑ j ∈ range d,
          (∑ q ∈ range (j + 1), (Nat.choose (d - 1 - q) (j - q) : ℝ) * (2 : ℝ) ^ q * (C_coeff d q : ℝ)) * w ^ j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ j ∈ range r, |(a_coeff d j : ℝ)| * w ^ j
            ≤ ∑ j ∈ range d, |(a_coeff d j : ℝ)| * w ^ j :=
              sum_le_sum_of_subset_of_nonneg (range_mono hrd) fun _ _ _ => by positivity
          _ ≤ _ := sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (habs j (mem_range.1 hj)) (by positivity)
    _ = (c / w) ^ (r - 1) * ((1 + w) ^ (d - 1) * (FPoly d).eval₂ (Rat.castHom ℝ) (2 * w / (1 + w))) := by
        congr 1
        rw [Polynomial.eval₂_eq_sum_range' (f := Rat.castHom ℝ) (p := FPoly d) (n := d)
          (lt_of_le_of_lt (FPoly_natDegree_le hd) (by omega)), mul_sum]
        simp_rw [sum_mul]; rw [sum_sigma']
        have hrhs : ∑ q ∈ range d, (1 + w) ^ (d - 1) * ((C_coeff d q : ℝ) * (2 * w / (1 + w)) ^ q) =
            ∑ q ∈ range d, ∑ t ∈ range (d - q),
              (Nat.choose (d - 1 - q) t : ℝ) * (2 : ℝ) ^ q * (C_coeff d q : ℝ) * w ^ (q + t) := by
          refine sum_congr rfl fun q hq => ?_; rw [mem_range] at hq
          rw [div_pow, show (1 + w) ^ (d - 1) = (1 + w) ^ q * (1 + w) ^ (d - 1 - q) by
                rw [← pow_add, Nat.add_sub_cancel' (by omega)],
              show (1 + w) ^ q * (1 + w) ^ (d - 1 - q) * ((C_coeff d q : ℝ) * ((2 * w) ^ q / (1 + w) ^ q)) =
                (2 : ℝ) ^ q * (C_coeff d q : ℝ) * w ^ q * (1 + w) ^ (d - 1 - q) by field_simp [ne_of_gt h1w]; ring,
              add_comm 1 w, add_pow, show d - 1 - q + 1 = d - q by omega, mul_sum]
          exact sum_congr rfl fun _ _ => by rw [one_pow, mul_one, pow_add]; ring
        unfold C_coeff at hrhs ⊢; simp only [Rat.coe_castHom]; rw [hrhs, sum_sigma']
        refine sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨j, q⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
        · rintro ⟨j₁, q₁⟩ h₁ ⟨j₂, q₂⟩ h₂ he
          simp only [mem_sigma, mem_range] at h₁ h₂
          rcases Sigma.mk.inj_iff.1 he with ⟨hq, ht⟩
          have hq' : q₁ = q₂ := hq
          have ht' : j₁ - q₁ = j₂ - q₂ := eq_of_heq ht
          have hj : j₁ = j₂ := by omega
          subst hq'; subst hj; rfl
        · rintro ⟨q, t⟩ hq; simp only [mem_sigma, mem_range] at hq
          exact ⟨⟨q + t, q⟩, by simp only [mem_sigma, mem_range]; omega, by simp⟩
        · rintro ⟨j, q⟩ hp; simp only [mem_sigma, mem_range] at hp
          dsimp only; rw [Nat.add_sub_cancel' (by omega)]
    _ = _ := by ring

/-! ### 3. Pure-`Nat` Dyadic Recurrence Helpers (`SH_D = 30`, Zero `Nat.sqrt` in `rfl`) -/

def SH_D : ℕ := 30
def ONE_D : ℕ := 2 ^ SH_D
def dyDivCe (a b : ℕ) : ℕ := (a + b - 1) / b
def dyMulCe (a b : ℕ) : ℕ := dyDivCe (a * b) ONE_D
def dyMulFl (a b : ℕ) : ℕ := (a * b) / ONE_D

def dyPowCe (x : ℕ) : ℕ → ℕ
  | 0 => ONE_D
  | e + 1 => dyMulCe (dyPowCe x e) x

def expRecHiStep (vTab : List ℕ) (hRev : List ℕ) (s : ℕ) : ℕ :=
  let rec go (k acc : ℕ) (rem : List ℕ) : ℕ :=
    match rem with
    | [] => acc
    | hVal :: rest => go (k + 1) (acc + k * vTab.getD k 0 * hVal) rest
  dyDivCe (go 1 0 hRev) (s * ONE_D)

def buildExpRecHi (vTab : List ℕ) (N : ℕ) : List ℕ :=
  let rec go (s : ℕ) (hRev : List ℕ) : List ℕ :=
    if s > N then hRev.reverse
    else go (s + 1) (expRecHiStep vTab hRev s :: hRev)
  termination_by N + 1 - s
  go 1 [ONE_D]

def expRecLoStep (vTab : List ℕ) (hRev : List ℕ) (s : ℕ) : ℕ :=
  let rec go (k acc : ℕ) (rem : List ℕ) : ℕ :=
    match rem with
    | [] => acc
    | hVal :: rest => go (k + 1) (acc + k * vTab.getD k 0 * hVal) rest
  (go 1 0 hRev) / (s * ONE_D)

def buildExpRecLo (vTab : List ℕ) (N : ℕ) : List ℕ :=
  let rec go (s : ℕ) (hRev : List ℕ) : List ℕ :=
    if s > N then hRev.reverse
    else go (s + 1) (expRecLoStep vTab hRev s :: hRev)
  termination_by N + 1 - s
  go 1 [ONE_D]

lemma one_d_pos : (0 : ℝ) < (ONE_D : ℝ) := by unfold ONE_D SH_D; positivity

lemma dyDivCe_sound {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (dyDivCe a b : ℝ) := by
  unfold dyDivCe; rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h1 : ((a + b - 1) / b) * b + (a + b - 1) % b = a + b - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod _ _
  have h2 := Nat.mod_lt (a + b - 1) hb
  exact_mod_cast (show a ≤ ((a + b - 1) / b) * b by omega)

lemma dyDivFl_sound {a b : ℕ} (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

lemma dyMulCe_sound {x y : ℝ} {a b : ℕ} (hy : 0 ≤ y)
    (hxa : x ≤ (a : ℝ) / (ONE_D : ℝ)) (hyb : y ≤ (b : ℝ) / (ONE_D : ℝ)) :
    x * y ≤ (dyMulCe a b : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  have h1 : x * y ≤ ((a * b : ℕ) : ℝ) / (ONE_D : ℝ) ^ 2 := by
    rw [Nat.cast_mul, show ((a : ℝ) * (b : ℝ)) / (ONE_D : ℝ) ^ 2 =
      ((a : ℝ) / (ONE_D : ℝ)) * ((b : ℝ) / (ONE_D : ℝ)) by ring]
    exact mul_le_mul hxa hyb hy (by positivity)
  have h2 := dyDivCe_sound (a := a * b) (b := ONE_D) (by decide : 0 < ONE_D)
  calc x * y ≤ ((a * b : ℕ) : ℝ) / (ONE_D : ℝ) / (ONE_D : ℝ) := by rw [div_div, ← sq]; exact h1
    _ ≤ (dyMulCe a b : ℝ) / (ONE_D : ℝ) := div_le_div_of_nonneg_right h2 (le_of_lt hO)

lemma dyMulFl_sound {x y : ℝ} {a b : ℕ}
    (hxa : (a : ℝ) / (ONE_D : ℝ) ≤ x) (hyb : (b : ℝ) / (ONE_D : ℝ) ≤ y) :
    (dyMulFl a b : ℝ) / (ONE_D : ℝ) ≤ x * y := by
  have hO := one_d_pos
  have h1 := dyDivFl_sound (a := a * b) (b := ONE_D) (by decide : 0 < ONE_D)
  calc (dyMulFl a b : ℝ) / (ONE_D : ℝ)
      ≤ ((a * b : ℕ) : ℝ) / (ONE_D : ℝ) / (ONE_D : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hO)
    _ = ((a : ℝ) / (ONE_D : ℝ)) * ((b : ℝ) / (ONE_D : ℝ)) := by rw [Nat.cast_mul]; ring
    _ ≤ x * y := mul_le_mul hxa hyb (by positivity) (le_trans (by positivity) hxa)

lemma dyPowCe_sound {x : ℝ} {a : ℕ} (hx : 0 ≤ x) (hxa : x ≤ (a : ℝ) / (ONE_D : ℝ)) :
    ∀ e, x ^ e ≤ (dyPowCe a e : ℝ) / (ONE_D : ℝ)
  | 0 => by simp [dyPowCe, div_self (ne_of_gt one_d_pos)]
  | e + 1 => by rw [pow_succ, dyPowCe]; exact dyMulCe_sound hx (dyPowCe_sound hx hxa e) hxa

lemma inv_sqrt_le_of_sq_le {n s : ℕ} (hs : 0 < s) (hsq : s * s ≤ n * (ONE_D * ONE_D)) :
    (Real.sqrt (n : ℝ))⁻¹ ≤ (dyDivCe (ONE_D * ONE_D) s : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0; obtain rfl : n = 0 := by omega
    simp at hsq; nlinarith
  have hs_le : (s : ℝ) ≤ Real.sqrt (n : ℝ) * (ONE_D : ℝ) := by
    have hR : (s : ℝ) ^ 2 ≤ (Real.sqrt (n : ℝ) * (ONE_D : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), sq (s : ℝ), sq (ONE_D : ℝ)]; exact_mod_cast hsq
    nlinarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (le_of_lt hO), show (0 : ℝ) ≤ (s : ℝ) by positivity]
  have hd := dyDivCe_sound (a := ONE_D * ONE_D) (b := s) hs
  calc (Real.sqrt (n : ℝ))⁻¹ ≤ (ONE_D : ℝ) / (s : ℝ) := by
        rw [← one_div, div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (by exact_mod_cast hs)]; linarith
    _ = ((ONE_D * ONE_D : ℕ) : ℝ) / (s : ℝ) / (ONE_D : ℝ) := by
        rw [Nat.cast_mul]; field_simp [ne_of_gt hO, show (s : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hs)]
    _ ≤ _ := div_le_div_of_nonneg_right hd (le_of_lt hO)

lemma sqrt_le_of_lt_sq {n s : ℕ} (hsq : n * (ONE_D * ONE_D) ≤ s * s) :
    Real.sqrt (n : ℝ) ≤ (s : ℝ) / (ONE_D : ℝ) := by
  rw [le_div_iff₀ one_d_pos]
  have hR : (Real.sqrt (n : ℝ) * (ONE_D : ℝ)) ^ 2 ≤ (s : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq (ONE_D : ℝ), sq (s : ℝ)]; exact_mod_cast hsq
  nlinarith [Real.sqrt_nonneg (n : ℝ), show (0 : ℝ) ≤ (s : ℝ) by positivity]

private lemma expRecHiStep_go_eq (vTab : List ℕ) : ∀ (rem : List ℕ) (k acc : ℕ),
    expRecHiStep.go vTab k acc rem =
      acc + ∑ j ∈ range rem.length, (k + j) * vTab.getD (k + j) 0 * rem.getD j 0
  | [], _, _ => by simp [expRecHiStep.go]
  | a :: rest, k, acc => by
    simp only [expRecHiStep.go, List.length_cons, sum_range_succ']
    rw [expRecHiStep_go_eq vTab rest (k + 1) (acc + k * vTab.getD k 0 * a)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [show ∑ j ∈ range rest.length, (k + 1 + j) * vTab.getD (k + 1 + j) 0 * rest.getD j 0 =
      ∑ j ∈ range rest.length, (k + (j + 1)) * vTab.getD (k + (j + 1)) 0 * rest.getD j 0 from
      sum_congr rfl fun j _ => by rw [show k + 1 + j = k + (j + 1) by omega]]
    omega

lemma buildExpRecHi_sound {vR : ℕ → ℝ} {vTab : List ℕ} {N : ℕ}
    (hv_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ vR k)
    (hv_le : ∀ k : ℕ, 1 ≤ k → k ≤ N → vR k ≤ (vTab.getD k 0 : ℝ) / (ONE_D : ℝ)) :
    ∀ s ≤ N, expRec vR s ≤ ((buildExpRecHi vTab N).getD s 0 : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  have hgo : ∀ (rem s : ℕ) (hRev : List ℕ),
      s + rem = N + 1 → 1 ≤ s → hRev.length = s →
      (∀ t < s, expRec vR t ≤ (hRev.getD (s - 1 - t) 0 : ℝ) / (ONE_D : ℝ)) →
      ∀ t ≤ N, expRec vR t ≤ ((buildExpRecHi.go vTab N s hRev).getD t 0 : ℝ) / (ONE_D : ℝ) := by
    intro rem; induction rem with
    | zero =>
      intro s hRev hsr _ hlen hinv t ht
      unfold buildExpRecHi.go; rw [ite_eq_left (by omega : s > N)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hlen]; omega), hlen,
          ← List.getD_eq_getElem?_getD]
      exact hinv t (by omega)
    | succ r ih =>
      intro s hRev hsr hs1 hlen hinv
      unfold buildExpRecHi.go; rw [ite_eq_right (by omega : ¬ s > N)]
      refine ih (s + 1) (expRecHiStep vTab hRev s :: hRev) (by omega) (by omega) (by simp [hlen]) fun t ht => ?_
      rcases eq_or_lt_of_le (show t ≤ s by omega) with hts | hlt
      · subst hts; simp only [Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero]
        have hode := expRec_succ vR (t - 1); rw [show t - 1 + 1 = t by omega] at hode
        unfold expRecHiStep; rw [expRecHiStep_go_eq, zero_add, hlen]
        have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
        have hsum : ∑ k ∈ Icc 1 t, (k : ℝ) * vR k * expRec vR (t - k) ≤
            ((∑ j ∈ range t, (1 + j) * vTab.getD (1 + j) 0 * hRev.getD j 0 : ℕ) : ℝ) / (ONE_D : ℝ) ^ 2 := by
          have hbij : ∑ k ∈ Icc 1 t, (k : ℝ) * vR k * expRec vR (t - k) =
              ∑ j ∈ range t, ((1 + j : ℕ) : ℝ) * vR (1 + j) * expRec vR (t - (1 + j)) :=
            sum_bij (fun k _ => k - 1) (fun k hk => mem_range.2 (by rw [mem_Icc] at hk; omega))
              (fun _ h₁ _ h₂ he => by rw [mem_Icc] at h₁ h₂; omega)
              (fun j hj => ⟨j + 1, mem_Icc.2 (by rw [mem_range] at hj; omega), by omega⟩)
              (fun k hk => by rw [mem_Icc] at hk; rw [show 1 + (k - 1) = k by omega])
          rw [hbij, Nat.cast_sum, sum_div]
          refine sum_le_sum fun j hj => ?_; rw [mem_range] at hj
          have hhj := hinv (t - (1 + j)) (by omega); rw [show t - 1 - (t - (1 + j)) = j by omega] at hhj
          push_cast
          rw [show ((1 + (j : ℝ)) * (vTab.getD (1 + j) 0 : ℝ) * (hRev.getD j 0 : ℝ)) / (ONE_D : ℝ) ^ 2 =
            ((1 + (j : ℝ)) * ((vTab.getD (1 + j) 0 : ℝ) / (ONE_D : ℝ))) * ((hRev.getD j 0 : ℝ) / (ONE_D : ℝ)) by ring]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hv_le (1 + j) (by omega) (by omega)) (by positivity))
            hhj (expRec_nonneg hv_nn _) (by positivity)
        have hd := dyDivCe_sound (a := ∑ j ∈ range t, (1 + j) * vTab.getD (1 + j) 0 * hRev.getD j 0)
          (b := t * ONE_D) (Nat.mul_pos (by omega) (by decide : 0 < ONE_D))
        rw [Nat.cast_mul] at hd
        calc expRec vR t = (∑ k ∈ Icc 1 t, (k : ℝ) * vR k * expRec vR (t - k)) / (t : ℝ) := by
              rw [← hode, mul_div_cancel_left₀ _ (ne_of_gt ht0)]
          _ ≤ (((∑ j ∈ range t, (1 + j) * vTab.getD (1 + j) 0 * hRev.getD j 0 : ℕ) : ℝ) / (ONE_D : ℝ) ^ 2) / (t : ℝ) :=
              div_le_div_of_nonneg_right hsum (le_of_lt ht0)
          _ = (((∑ j ∈ range t, (1 + j) * vTab.getD (1 + j) 0 * hRev.getD j 0 : ℕ) : ℝ) / ((t : ℝ) * (ONE_D : ℝ))) / (ONE_D : ℝ) := by
              field_simp [ne_of_gt ht0, ne_of_gt hO]
          _ ≤ _ := div_le_div_of_nonneg_right hd (le_of_lt hO)
      · rw [show s + 1 - 1 - t = (s - 1 - t) + 1 by omega, List.getD_cons_succ]; exact hinv t hlt
  exact hgo N 1 [ONE_D] (by omega) (le_refl 1) rfl fun t ht => by
    obtain rfl : t = 0 := by omega
    rw [expRec_zero, show [ONE_D].getD (1 - 1 - 0) 0 = ONE_D by rfl, div_self (ne_of_gt hO)]

private lemma expRecLoStep_go_eq (vTab : List ℕ) : ∀ (rem : List ℕ) (k acc : ℕ),
    expRecLoStep.go vTab k acc rem =
      acc + ∑ j ∈ range rem.length, (k + j) * vTab.getD (k + j) 0 * rem.getD j 0
  | [], _, _ => by simp [expRecLoStep.go]
  | a :: rest, k, acc => by
    simp only [expRecLoStep.go, List.length_cons, sum_range_succ']
    rw [expRecLoStep_go_eq vTab rest (k + 1) (acc + k * vTab.getD k 0 * a)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [show ∑ j ∈ range rest.length, (k + 1 + j) * vTab.getD (k + 1 + j) 0 * rest.getD j 0 =
      ∑ j ∈ range rest.length, (k + (j + 1)) * vTab.getD (k + (j + 1)) 0 * rest.getD j 0 from
      sum_congr rfl fun j _ => by rw [show k + 1 + j = k + (j + 1) by omega]]
    omega

lemma buildExpRecLo_sound {vR : ℕ → ℝ} {vTab : List ℕ} {N : ℕ}
    (hv_ge : ∀ k : ℕ, 1 ≤ k → k ≤ N → (vTab.getD k 0 : ℝ) / (ONE_D : ℝ) ≤ vR k) :
    ∀ s ≤ N, ((buildExpRecLo vTab N).getD s 0 : ℝ) / (ONE_D : ℝ) ≤ expRec vR s := by
  have hO := one_d_pos
  have hgo : ∀ (rem s : ℕ) (hRev : List ℕ),
      s + rem = N + 1 → 1 ≤ s → hRev.length = s →
      (∀ t < s, (hRev.getD (s - 1 - t) 0 : ℝ) / (ONE_D : ℝ) ≤ expRec vR t) →
      ∀ t ≤ N, ((buildExpRecLo.go vTab N s hRev).getD t 0 : ℝ) / (ONE_D : ℝ) ≤ expRec vR t := by
    intro rem; induction rem with
    | zero =>
      intro s hRev hsr _ hlen hinv t ht
      unfold buildExpRecLo.go; rw [ite_eq_left (by omega : s > N)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hlen]; omega), hlen,
          ← List.getD_eq_getElem?_getD]
      exact hinv t (by omega)
    | succ r ih =>
      intro s hRev hsr hs1 hlen hinv
      unfold buildExpRecLo.go; rw [ite_eq_right (by omega : ¬ s > N)]
      refine ih (s + 1) (expRecLoStep vTab hRev s :: hRev) (by omega) (by omega) (by simp [hlen]) fun t ht => ?_
      rcases eq_or_lt_of_le (show t ≤ s by omega) with hts | hlt
      · subst hts; simp only [Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero]
        have hode := expRec_succ vR (t - 1); rw [show t - 1 + 1 = t by omega] at hode
        unfold expRecLoStep; rw [expRecLoStep_go_eq, zero_add, hlen]
        have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
        have hsum : ((∑ j ∈ range t, (1 + j) * vTab.getD (1 + j) 0 * hRev.getD j 0 : ℕ) : ℝ) / (ONE_D : ℝ) ^ 2 ≤
            ∑ k ∈ Icc 1 t, (k : ℝ) * vR k * expRec vR (t - k) := by
          have hbij : ∑ k ∈ Icc 1 t, (k : ℝ) * vR k * expRec vR (t - k) =
              ∑ j ∈ range t, ((1 + j : ℕ) : ℝ) * vR (1 + j) * expRec vR (t - (1 + j)) :=
            sum_bij (fun k _ => k - 1) (fun k hk => mem_range.2 (by rw [mem_Icc] at hk; omega))
              (fun _ h₁ _ h₂ he => by rw [mem_Icc] at h₁ h₂; omega)
              (fun j hj => ⟨j + 1, mem_Icc.2 (by rw [mem_range] at hj; omega), by omega⟩)
              (fun k hk => by rw [mem_Icc] at hk; rw [show 1 + (k - 1) = k by omega])
          rw [hbij, Nat.cast_sum, sum_div]
          refine sum_le_sum fun j hj => ?_; rw [mem_range] at hj
          have hhj := hinv (t - (1 + j)) (by omega); rw [show t - 1 - (t - (1 + j)) = j by omega] at hhj
          have hvj := hv_ge (1 + j) (by omega) (by omega)
          push_cast
          rw [show ((1 + (j : ℝ)) * (vTab.getD (1 + j) 0 : ℝ) * (hRev.getD j 0 : ℝ)) / (ONE_D : ℝ) ^ 2 =
            ((1 + (j : ℝ)) * ((vTab.getD (1 + j) 0 : ℝ) / (ONE_D : ℝ))) * ((hRev.getD j 0 : ℝ) / (ONE_D : ℝ)) by ring]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hvj (by positivity)) hhj (by positivity)
            (mul_nonneg (by positivity) (le_trans (by positivity) hvj))
        have hd := dyDivFl_sound (a := ∑ j ∈ range t, (1 + j) * vTab.getD (1 + j) 0 * hRev.getD j 0)
          (b := t * ONE_D) (Nat.mul_pos (by omega) (by decide : 0 < ONE_D))
        rw [Nat.cast_mul] at hd
        calc (((∑ j ∈ range t, (1 + j) * vTab.getD (1 + j) 0 * hRev.getD j 0) / (t * ONE_D) : ℕ) : ℝ) / (ONE_D : ℝ)
            ≤ (((∑ j ∈ range t, (1 + j) * vTab.getD (1 + j) 0 * hRev.getD j 0 : ℕ) : ℝ) / ((t : ℝ) * (ONE_D : ℝ))) / (ONE_D : ℝ) :=
              div_le_div_of_nonneg_right hd (le_of_lt hO)
          _ = (((∑ j ∈ range t, (1 + j) * vTab.getD (1 + j) 0 * hRev.getD j 0 : ℕ) : ℝ) / (ONE_D : ℝ) ^ 2) / (t : ℝ) := by
              field_simp [ne_of_gt ht0, ne_of_gt hO]
          _ ≤ (∑ k ∈ Icc 1 t, (k : ℝ) * vR k * expRec vR (t - k)) / (t : ℝ) :=
              div_le_div_of_nonneg_right hsum (le_of_lt ht0)
          _ = expRec vR t := by rw [← hode, mul_div_cancel_left₀ _ (ne_of_gt ht0)]
      · rw [show s + 1 - 1 - t = (s - 1 - t) + 1 by omega, List.getD_cons_succ]; exact hinv t hlt
  exact hgo N 1 [ONE_D] (by omega) (le_refl 1) rfl fun t ht => by
    obtain rfl : t = 0 := by omega
    rw [expRec_zero, show [ONE_D].getD (1 - 1 - 0) 0 = ONE_D by rfl, div_self (ne_of_gt hO)]

lemma list_foldl_add_eq (f : ℕ → ℕ) : ∀ (n init : ℕ),
    (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ range n, f i
  | 0, _ => by simp
  | n + 1, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        list_foldl_add_eq f n init, sum_range_succ]; omega

/-- Right-folded natural sum over `k = 1..t` for shallow kernel reduction. -/
def sumUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => f (k + 1) + sumUpTo f k

lemma sumUpTo_eq (f : ℕ → ℕ) : ∀ n, sumUpTo f n = ∑ k ∈ Icc 1 n, f k
  | 0 => by simp [sumUpTo]
  | n + 1 => by
    rw [sumUpTo, sumUpTo_eq f n,
        show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp)]

/-- Witness-table soundness for upper dyadic `expRec` tables (O(1) thunk depth in `rfl`). -/
lemma expRecHiWitness_sound {vR : ℕ → ℝ} {vTab hTab : List ℕ} {N : ℕ}
    (hv_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ vR k)
    (hv_le : ∀ k : ℕ, 1 ≤ k → k ≤ N → vR k ≤ (vTab.getD k 0 : ℝ) / (ONE_D : ℝ))
    (h0 : ONE_D ≤ hTab.getD 0 0)
    (hstep : ∀ t : ℕ, 1 ≤ t → t ≤ N →
      dyDivCe (sumUpTo (fun k => k * vTab.getD k 0 * hTab.getD (t - k) 0) t) (t * ONE_D) ≤
        hTab.getD t 0) :
    ∀ s ≤ N, expRec vR s ≤ (hTab.getD s 0 : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hsN
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · rw [expRec_zero, le_div_iff₀ hO, one_mul]; exact_mod_cast h0
    · have hode := expRec_succ vR (s - 1); rw [show s - 1 + 1 = s by omega] at hode
      have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
      have hsum : ∑ k ∈ Icc 1 s, (k : ℝ) * vR k * expRec vR (s - k) ≤
          ((∑ k ∈ Icc 1 s, k * vTab.getD k 0 * hTab.getD (s - k) 0 : ℕ) : ℝ) / (ONE_D : ℝ) ^ 2 := by
        rw [Nat.cast_sum, sum_div]
        refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
        push_cast
        rw [show ((k : ℝ) * (vTab.getD k 0 : ℝ) * (hTab.getD (s - k) 0 : ℝ)) / (ONE_D : ℝ) ^ 2 =
            ((k : ℝ) * ((vTab.getD k 0 : ℝ) / (ONE_D : ℝ))) * ((hTab.getD (s - k) 0 : ℝ) / (ONE_D : ℝ)) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hv_le k hk.1 (by omega)) (by positivity))
          (ih (s - k) (by omega) (by omega)) (expRec_nonneg hv_nn _) (by positivity)
      have hst := hstep s hs0 hsN
      rw [sumUpTo_eq] at hst
      have hd := dyDivCe_sound (a := ∑ k ∈ Icc 1 s, k * vTab.getD k 0 * hTab.getD (s - k) 0)
        (b := s * ONE_D) (Nat.mul_pos hs0 (by decide : 0 < ONE_D))
      rw [Nat.cast_mul] at hd
      calc expRec vR s = (∑ k ∈ Icc 1 s, (k : ℝ) * vR k * expRec vR (s - k)) / (s : ℝ) := by
            rw [← hode, mul_div_cancel_left₀ _ (ne_of_gt hsR)]
        _ ≤ (((∑ k ∈ Icc 1 s, k * vTab.getD k 0 * hTab.getD (s - k) 0 : ℕ) : ℝ) / (ONE_D : ℝ) ^ 2) / (s : ℝ) :=
            div_le_div_of_nonneg_right hsum (le_of_lt hsR)
        _ = (((∑ k ∈ Icc 1 s, k * vTab.getD k 0 * hTab.getD (s - k) 0 : ℕ) : ℝ) / ((s : ℝ) * (ONE_D : ℝ))) / (ONE_D : ℝ) := by
            field_simp [ne_of_gt hsR, ne_of_gt hO]
        _ ≤ ((dyDivCe (∑ k ∈ Icc 1 s, k * vTab.getD k 0 * hTab.getD (s - k) 0) (s * ONE_D) : ℕ) : ℝ) / (ONE_D : ℝ) :=
            div_le_div_of_nonneg_right hd (le_of_lt hO)
        _ ≤ (hTab.getD s 0 : ℝ) / (ONE_D : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hst) (le_of_lt hO)

/-- Witness-table soundness for lower dyadic `expRec` tables (O(1) thunk depth in `rfl`). -/
lemma expRecLoWitness_sound {vR : ℕ → ℝ} {vTab hTab : List ℕ} {N : ℕ}
    (hv_ge : ∀ k : ℕ, 1 ≤ k → k ≤ N → (vTab.getD k 0 : ℝ) / (ONE_D : ℝ) ≤ vR k)
    (h0 : hTab.getD 0 0 ≤ ONE_D)
    (hstep : ∀ t : ℕ, 1 ≤ t → t ≤ N →
      hTab.getD t 0 ≤ sumUpTo (fun k => k * vTab.getD k 0 * hTab.getD (t - k) 0) t / (t * ONE_D)) :
    ∀ s ≤ N, (hTab.getD s 0 : ℝ) / (ONE_D : ℝ) ≤ expRec vR s := by
  have hO := one_d_pos
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hsN
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · rw [expRec_zero, div_le_iff₀ hO, one_mul]; exact_mod_cast h0
    · have hode := expRec_succ vR (s - 1); rw [show s - 1 + 1 = s by omega] at hode
      have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
      have hsum : ((∑ k ∈ Icc 1 s, k * vTab.getD k 0 * hTab.getD (s - k) 0 : ℕ) : ℝ) / (ONE_D : ℝ) ^ 2 ≤
          ∑ k ∈ Icc 1 s, (k : ℝ) * vR k * expRec vR (s - k) := by
        rw [Nat.cast_sum, sum_div]
        refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
        push_cast
        rw [show ((k : ℝ) * (vTab.getD k 0 : ℝ) * (hTab.getD (s - k) 0 : ℝ)) / (ONE_D : ℝ) ^ 2 =
            ((k : ℝ) * ((vTab.getD k 0 : ℝ) / (ONE_D : ℝ))) * ((hTab.getD (s - k) 0 : ℝ) / (ONE_D : ℝ)) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hv_ge k hk.1 (by omega)) (by positivity))
          (ih (s - k) (by omega) (by omega)) (by positivity)
          (mul_nonneg (by positivity) (le_trans (by positivity) (hv_ge k hk.1 (by omega))))
      have hst := hstep s hs0 hsN
      rw [sumUpTo_eq] at hst
      have hd := dyDivFl_sound (a := ∑ k ∈ Icc 1 s, k * vTab.getD k 0 * hTab.getD (s - k) 0)
        (b := s * ONE_D) (Nat.mul_pos hs0 (by decide : 0 < ONE_D))
      rw [Nat.cast_mul] at hd
      calc (hTab.getD s 0 : ℝ) / (ONE_D : ℝ)
          ≤ (((∑ k ∈ Icc 1 s, k * vTab.getD k 0 * hTab.getD (s - k) 0) / (s * ONE_D) : ℕ) : ℝ) / (ONE_D : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hst) (le_of_lt hO)
        _ ≤ (((∑ k ∈ Icc 1 s, k * vTab.getD k 0 * hTab.getD (s - k) 0 : ℕ) : ℝ) / ((s : ℝ) * (ONE_D : ℝ))) / (ONE_D : ℝ) :=
            div_le_div_of_nonneg_right hd (le_of_lt hO)
        _ = (((∑ k ∈ Icc 1 s, k * vTab.getD k 0 * hTab.getD (s - k) 0 : ℕ) : ℝ) / (ONE_D : ℝ) ^ 2) / (s : ℝ) := by
            field_simp [ne_of_gt hsR, ne_of_gt hO]
        _ ≤ (∑ k ∈ Icc 1 s, (k : ℝ) * vR k * expRec vR (s - k)) / (s : ℝ) :=
            div_le_div_of_nonneg_right hsum (le_of_lt hsR)
        _ = expRec vR s := by rw [← hode, mul_div_cancel_left₀ _ (ne_of_gt hsR)]

/-- Check `p 1 && p 2 && ... && p n` with shallow linear recursion. -/
def allRange1 (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => p (k + 1) && allRange1 p k

lemma allRange1_eq_true {p : ℕ → Bool} : ∀ {n : ℕ},
    allRange1 p n = true → ∀ k : ℕ, 1 ≤ k → k ≤ n → p k = true
  | 0, _, _, hk1, hk0 => by omega
  | n + 1, h, k, hk1, hkn => by
    rw [allRange1, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact h.1
    · exact allRange1_eq_true h.2 k hk1 (by omega)

/-! ### 4. Witness-Verified Lower-Tail Positivity (`d ≥ 60`, `c = 1/4` and `c = c_*`) -/

private def sqTabLT : List ℕ := [
  0, 1073741824, 1518500249, 1859775393, 2147483648, 2400959708,
  2630119584, 2840853838, 3037000499, 3221225472, 3395469782, 3561198751,
  3719550786, 3871431203, 4017574027, 4158584202, 4294967296, 4427150954,
  4555500749, 4680332102, 4801919417, 4920503185, 5036295573, 5149484887,
  5260239168, 5368709120, 5475030513, 5579326180, 5681707677, 5782276682,
  5881126179, 5978341462, 6074000999, 6168177174, 6260936923, 6352342297,
  6442450944, 6531316534, 6618989135, 6705515541, 6790939565, 6875302297,
  6958642338, 7040996001, 7122397503, 7202879126, 7282471367, 7361203075,
  7439101573, 7516192768, 7592501249, 7668050386, 7742862406, 7816958471,
  7890358752, 7963082490, 8035148054, 8106572997, 8177374105, 8247567445,
  8317168404
]

private def powSqLTTab : List ℕ := [
  1073741824, 913368119, 776947775, 660903126, 562190866, 478222234, 406795128, 346036350,
  294352482, 250388098, 212990219, 181178075, 154117381, 131098463, 111517643, 94861407,
  80692941, 68640672, 58388526, 49667637, 42249297, 35938957, 30571127, 26005035,
  22120933, 18816959, 16006465, 13615745, 11582103, 9852205, 8380684, 7128948,
  6064171, 5158429, 4387968, 3732583, 3175086, 2700857, 2297458, 1954311,
  1662416, 1414119, 1202907, 1023242, 870411, 740407, 629821, 535752,
  455733, 387665, 329764, 280511, 238614, 202975, 172659, 146871,
  124935, 106275, 90402, 76900, 65415
]

private def vLTTab : List ℕ := [
  0, 776947775, 307866427, 156814449, 185510656, 121382736, 84115671, 60532145,
  44742461, 33741946, 25848952, 20056014, 15727490, 12445772, 9927481, 7975206,
  6448401, 5245174, 4290510, 3528455, 2916787, 2423341, 2023391, 1697788,
  1431597, 1213100, 1033053, 884123, 760472, 657427, 571236, 498873,
  437894, 386313, 342514, 305180, 273230, 245780, 222099, 201587,
  183747, 168165, 154500, 142465, 131823, 122373, 113948, 106407,
  99632, 93521, 87988, 82962, 78379, 74189, 70345, 66807,
  63542, 60522, 57720, 55116, 52689
]

private def hLTTab : List ℕ := [
  1073741824, 776947775, 588961860, 447382398, 435977252, 394782006, 347092238, 299935546,
  260572610, 226361588, 196367540, 170045690, 147115644, 127203492, 109943993, 95002362,
  82082004, 70919679, 61282988, 52967834, 45795803, 39611450, 34279684, 29683350,
  25721014, 22304974, 19359492, 16819215, 14627802, 12736707, 11104123, 9694062,
  8475557, 7421966, 6510375, 5721078, 5037128, 4443956, 3929032, 3481582,
  3092341, 2753339, 2457723, 2199594, 1973878, 1776204, 1602812, 1450461,
  1316360, 1198101, 1093609, 1001093, 919006, 846013, 780960, 722847,
  670811, 624102, 582072, 544159, 509872
]

private abbrev sqEyLT : ℕ := 1262274740
private abbrev invEyLT : ℕ := 776947775
private abbrev invSqEyLT : ℕ := 913368119
private abbrev mtLTNat : ℕ := 2815901948
private abbrev invsq60LT : ℕ := 138619474
private abbrev sumVLT : ℕ := 1903740346
private abbrev kvsLT : ℕ := 5469952077
private abbrev kvMidLT : ℕ := 1321160954

private lemma lt_sq_ok : allRange1 (fun n =>
    let s := sqTabLT.getD n 0
    decide (0 < s) && decide (s * s ≤ n * (ONE_D * ONE_D)) &&
      decide (n * (ONE_D * ONE_D) ≤ (s + 1) * (s + 1))) 60 = true := by rfl

private lemma lt_pow_ok : allRange1 (fun k =>
    decide (dyMulCe (powSqLTTab.getD (k - 1) 0) invSqEyLT ≤ powSqLTTab.getD k 0)) 60 = true := by rfl

private lemma lt_v_ok : allRange1 (fun k =>
    if k < 4 then true
    else decide (dyDivCe (134 * dyDivCe (ONE_D * ONE_D) (sqTabLT.getD k 0)) (100 * k * k) +
        dyDivCe (powSqLTTab.getD k 0) k ≤ vLTTab.getD k 0)) 60 = true := by rfl

private lemma lt_h_ok : allRange1 (fun t =>
    decide (dyDivCe (sumUpTo (fun k => k * vLTTab.getD k 0 * hLTTab.getD (t - k) 0) t) (t * ONE_D) ≤
      hLTTab.getD t 0)) 60 = true := by rfl

private lemma lt_base_ok : allRange1 (fun s =>
    if s < 30 then true
    else decide (dyMulCe (hLTTab.getD s 0 * s * s) (sqTabLT.getD s 0 + 1) ≤ 70 * ONE_D)) 60 = true := by rfl

private lemma lt_sumV_ok : sumUpTo (fun k => vLTTab.getD k 0) 60 = sumVLT := by rfl
private lemma lt_kvs_ok : sumUpTo (fun k => k * vLTTab.getD k 0) 12 = kvsLT := by rfl
private lemma lt_kvTot_ok : sumUpTo (fun k => k * vLTTab.getD k 0) 60 = kvsLT + kvMidLT := by rfl

private lemma lt_of_pow_lt_real {a b : ℝ} {q : ℕ} (hb : 0 ≤ b) (hlt : a ^ q < b ^ q) : a < b := by
  by_contra hge; push Not at hge
  exact not_lt_of_ge (pow_le_pow_left₀ hb hge q) hlt

private lemma le_of_pow_le_real {a b : ℝ} {q : ℕ} (hq : q ≠ 0) (hb : 0 ≤ b) (hle : a ^ q ≤ b ^ q) : a ≤ b := by
  by_contra hgt; push Not at hgt
  exact not_lt_of_ge hle (pow_lt_pow_left₀ hgt hb hq)

private lemma ey_bounds_lt :
    (1382 / 1000 : ℝ) < EY (2 / 21) ∧ EY (2 / 21) < (1383 / 1000 : ℝ) ∧
    (307 / 100 : ℝ) < EY (2 / 3) ∧ (324 / 100 : ℝ) < EY (8 / 11) := by
  have h21 := EY_rat_pow (p := 2) (q := 21) (by decide) (by decide)
  have h3 := EY_rat_pow (p := 2) (q := 3) (by decide) (by decide)
  have h11 := EY_rat_pow (p := 8) (q := 11) (by decide) (by decide)
  have h21a : ((1382 : ℝ) / 1000) ^ 21 < ((2 + 21 : ℕ) : ℝ) ^ (2 + 21) / ((2 : ℝ) ^ 2 * (21 : ℝ) ^ 21) := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide : 1382 ^ 21 * (2 ^ 2 * 21 ^ 21) < 23 ^ 23 * 1000 ^ 21)
  have h21b : ((2 + 21 : ℕ) : ℝ) ^ (2 + 21) / ((2 : ℝ) ^ 2 * (21 : ℝ) ^ 21) < ((1383 : ℝ) / 1000) ^ 21 := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide : 23 ^ 23 * 1000 ^ 21 < 1383 ^ 21 * (2 ^ 2 * 21 ^ 21))
  have h3a : ((307 : ℝ) / 100) ^ 3 < ((2 + 3 : ℕ) : ℝ) ^ (2 + 3) / ((2 : ℝ) ^ 2 * (3 : ℝ) ^ 3) := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide : 307 ^ 3 * (2 ^ 2 * 3 ^ 3) < 5 ^ 5 * 100 ^ 3)
  have h11a : ((324 : ℝ) / 100) ^ 11 < ((8 + 11 : ℕ) : ℝ) ^ (8 + 11) / ((8 : ℝ) ^ 8 * (11 : ℝ) ^ 11) := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide : 324 ^ 11 * (8 ^ 8 * 11 ^ 11) < 19 ^ 19 * 100 ^ 11)
  refine ⟨lt_of_pow_lt_real (le_of_lt (EY_pos _)) (by rw [show (2 / 21 : ℝ) = ((2 : ℕ) : ℝ) / ((21 : ℕ) : ℝ) by norm_num, h21]; exact h21a),
          lt_of_pow_lt_real (by norm_num) (by rw [show (2 / 21 : ℝ) = ((2 : ℕ) : ℝ) / ((21 : ℕ) : ℝ) by norm_num, h21]; exact h21b),
          lt_of_pow_lt_real (le_of_lt (EY_pos _)) (by rw [show (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) by norm_num, h3]; exact h3a),
          lt_of_pow_lt_real (le_of_lt (EY_pos _)) (by rw [show (8 / 11 : ℝ) = ((8 : ℕ) : ℝ) / ((11 : ℕ) : ℝ) by norm_num, h11]; exact h11a)⟩

private lemma cStar_bounds : (4 / 15 : ℝ) < cStar ∧ cStar < (27 / 100 : ℝ) := by
  unfold cStar
  constructor
  · linarith [(Real.sqrt_lt' (by norm_num)).2 (by norm_num : (3 : ℝ) < (26 / 15) ^ 2)]
  · linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (173 / 100 : ℝ) ^ 2 < 3)]

private lemma lt_sq_props {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 60) :
    0 < sqTabLT.getD n 0 ∧
    sqTabLT.getD n 0 * sqTabLT.getD n 0 ≤ n * (ONE_D * ONE_D) ∧
    n * (ONE_D * ONE_D) ≤ (sqTabLT.getD n 0 + 1) * (sqTabLT.getD n 0 + 1) := by
  have h := allRange1_eq_true lt_sq_ok n h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma lt_vR_gen {n : ℕ} (hn : 1 ≤ n) :
    (KPoly n).eval₂ (Rat.castHom ℝ) (2 / 21) * (EY (2 / 21))⁻¹ ^ n ≤
      (134 / 100 : ℝ) / ((n : ℝ) ^ 2 * Real.sqrt n) + (Real.sqrt (EY (2 / 21)))⁻¹ ^ n / (n : ℝ) := by
  set yw : ℝ := 2 / 21
  have hyw : 0 < yw := by norm_num [yw]
  have hey_lo : (1382 / 1000 : ℝ) < EY yw := ey_bounds_lt.1
  have hm1_bd : (Real.sqrt (2 * Real.exp 1 * yw * (1 + yw)))⁻¹ ≤ 134 / 100 := by
    rw [← one_div, div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
    have he1 := Real.exp_one_gt_d9
    have hsq : (1 : ℝ) ≤ (134 / 100 * Real.sqrt (2 * Real.exp 1 * yw * (1 + yw))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; dsimp only [yw]; nlinarith only [he1]
    exact le_of_pow_le_real (q := 2) (by decide) (by positivity) (by simpa [one_pow] using hsq)
  unfold KPoly; rw [ite_eq_right (by omega), eval₂_mul, eval₂_C, Rat.coe_castHom, eval₂_sum_r]
  push_cast
  rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.2 (by omega)), mul_add, add_mul]
  refine add_le_add ?_ ?_
  · simp only [eval₂_mul, eval₂_C, Rat.coe_castHom, Nat.totient_one, Nat.cast_one, Rat.cast_one,
      one_mul, Nat.div_one, binomPoly_eval_eq_prod hn]
    have hbe := binom_real_le_E hn hyw
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.exp 1 * yw * (1 + yw)) (n : ℝ)] at hbe
    have hinv : EY yw ^ n * (EY yw)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt (EY_pos _)), one_pow]
    have hsq_p : 0 < Real.sqrt (2 * Real.exp 1 * yw * (1 + yw)) := Real.sqrt_pos.2 (by positivity)
    have hsn_p : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    calc ((n : ℝ) * (n : ℝ))⁻¹ * (∏ q ∈ Ico 1 n, (1 + (n : ℝ) * yw / (q : ℝ))) * (EY yw)⁻¹ ^ n
        ≤ ((n : ℝ) * (n : ℝ))⁻¹ * (EY yw ^ n / (Real.sqrt (2 * Real.exp 1 * yw * (1 + yw)) * Real.sqrt n)) * (EY yw)⁻¹ ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbe (by positivity)) (by positivity)
      _ = (Real.sqrt (2 * Real.exp 1 * yw * (1 + yw)))⁻¹ / ((n : ℝ) ^ 2 * Real.sqrt n) := by
          field_simp [hn0, ne_of_gt hsq_p, ne_of_gt hsn_p]; linear_combination hinv
      _ ≤ _ := div_le_div_of_nonneg_right hm1_bd (by positivity)
  · have hterm : ∀ h ∈ n.divisors.erase 1,
        (C (h.totient : ℚ) * binomPoly ((1 + X) * C ((n / h : ℕ) : ℚ) - 1) (n / h - 1)).eval₂
          (Rat.castHom ℝ) yw ≤ (h.totient : ℝ) * Real.sqrt (EY yw) ^ n := by
      intro h hh
      have hh_ne : h ≠ 1 := (mem_erase.1 hh).1
      have hh_mem : h ∈ n.divisors := (mem_erase.1 hh).2
      have hdvd := Nat.dvd_of_mem_divisors hh_mem
      have hh2 : 2 ≤ h := by have := Nat.pos_of_mem_divisors hh_mem; omega
      have hm1 : 1 ≤ n / h := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have h2m : 2 * (n / h) ≤ n := le_trans (Nat.mul_le_mul_right _ hh2) (Nat.mul_div_cancel' hdvd).le
      rw [eval₂_mul, eval₂_C, Rat.coe_castHom, Rat.cast_natCast, binomPoly_eval_eq_prod hm1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hprod_le : ∏ q ∈ Ico 1 (n / h), (1 + ((n / h : ℕ) : ℝ) * yw / (q : ℝ)) ≤ EY yw ^ (n / h) := by
        rcases eq_or_lt_of_le hm1 with hm_eq | hm2
        · rw [← hm_eq]; simp; linarith
        · refine le_trans (binom_real_le_E hm1 hyw) (div_le_self (by positivity) ?_)
          have he1 := Real.exp_one_gt_d9
          have hmR : (2 : ℝ) ≤ ((n / h : ℕ) : ℝ) := by exact_mod_cast hm2
          exact Real.one_le_sqrt.2 (by dsimp only [yw]; nlinarith)
      refine le_trans hprod_le ?_
      rw [show EY yw ^ (n / h) = Real.sqrt (EY yw) ^ (2 * (n / h)) by
            rw [pow_mul, Real.sq_sqrt (le_of_lt (EY_pos _))]]
      exact pow_le_pow_right₀ (Real.one_le_sqrt.2 (by linarith)) h2m
    have hsum_phi : ∑ h ∈ n.divisors.erase 1, (h.totient : ℝ) ≤ (n : ℝ) :=
      le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity)
        (by exact_mod_cast (Nat.sum_totient n).le)
    have hpow_eq : Real.sqrt (EY yw) ^ n * (EY yw)⁻¹ ^ n = (Real.sqrt (EY yw))⁻¹ ^ n := by
      rw [← mul_pow]; congr 1
      have hs : 0 < Real.sqrt (EY yw) := Real.sqrt_pos.2 (EY_pos _)
      have hsq : Real.sqrt (EY yw) * Real.sqrt (EY yw) = EY yw := Real.mul_self_sqrt (le_of_lt (EY_pos _))
      field_simp [ne_of_gt hs, ne_of_gt (EY_pos _)]; linarith
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    calc ((n : ℝ) * (n : ℝ))⁻¹ * (∑ h ∈ n.divisors.erase 1,
            (C (h.totient : ℚ) * binomPoly ((1 + X) * C ((n / h : ℕ) : ℚ) - 1) (n / h - 1)).eval₂
              (Rat.castHom ℝ) yw) * (EY yw)⁻¹ ^ n
        ≤ ((n : ℝ) * (n : ℝ))⁻¹ * ((n : ℝ) * Real.sqrt (EY yw) ^ n) * (EY yw)⁻¹ ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_trans (sum_le_sum hterm) (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hsum_phi (by positivity)))
            (by positivity)) (by positivity)
      _ = (Real.sqrt (EY yw) ^ n * (EY yw)⁻¹ ^ n) / (n : ℝ) := by field_simp [hn0]
      _ = (Real.sqrt (EY yw))⁻¹ ^ n / (n : ℝ) := by rw [hpow_eq]

private lemma lt_inv_ey_le : (EY (2 / 21))⁻¹ ≤ (invEyLT : ℝ) / (ONE_D : ℝ) := by
  have hey_lo : (1382 / 1000 : ℝ) < EY (2 / 21) := ey_bounds_lt.1
  rw [inv_eq_one_div, div_le_div_iff₀ (EY_pos _) one_d_pos]
  have h1 : (1000 * ONE_D : ℝ) ≤ 1382 * (invEyLT : ℝ) := by
    exact_mod_cast (by decide : 1000 * ONE_D ≤ 1382 * invEyLT)
  have hi : (0 : ℝ) ≤ (invEyLT : ℝ) := by positivity
  have h1' : (1 : ℝ) * (ONE_D : ℝ) ≤ (1382 / 1000 : ℝ) * (invEyLT : ℝ) := by
    have : (1000 : ℝ) * ((1 : ℝ) * (ONE_D : ℝ)) ≤ (1000 : ℝ) * ((1382 / 1000 : ℝ) * (invEyLT : ℝ)) := by
      rw [show (1000 : ℝ) * ((1382 / 1000 : ℝ) * (invEyLT : ℝ)) = 1382 * (invEyLT : ℝ) by ring, one_mul]; exact h1
    linarith only [this]
  rw [mul_comm (invEyLT : ℝ) (EY (2 / 21))]
  exact le_trans h1' (mul_le_mul_of_nonneg_right (le_of_lt hey_lo) hi)

private lemma lt_inv_sq_ey_le : (Real.sqrt (EY (2 / 21)))⁻¹ ≤ (invSqEyLT : ℝ) / (ONE_D : ℝ) := by
  have hey_lo : (1382 / 1000 : ℝ) < EY (2 / 21) := ey_bounds_lt.1
  have hO := one_d_pos
  have hsq : (sqEyLT : ℝ) ^ 2 * 1000 ≤ 1382 * (ONE_D : ℝ) ^ 2 := by
    exact_mod_cast (by decide : sqEyLT ^ 2 * 1000 ≤ 1382 * ONE_D ^ 2)
  have hs_le : (sqEyLT : ℝ) ≤ Real.sqrt (EY (2 / 21)) * (ONE_D : ℝ) := by
    have h1 : (sqEyLT : ℝ) ^ 2 ≤ (Real.sqrt (EY (2 / 21)) * (ONE_D : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt (EY_pos _))]
      have hsq' : (sqEyLT : ℝ) ^ 2 ≤ (1382 / 1000 : ℝ) * (ONE_D : ℝ) ^ 2 := by
        have : (sqEyLT : ℝ) ^ 2 * 1000 ≤ (1382 / 1000 : ℝ) * (ONE_D : ℝ) ^ 2 * 1000 := by
          rw [show (1382 / 1000 : ℝ) * (ONE_D : ℝ) ^ 2 * 1000 = 1382 * (ONE_D : ℝ) ^ 2 by ring]; exact hsq
        linarith only [this]
      exact le_trans hsq' (mul_le_mul_of_nonneg_right (le_of_lt hey_lo) (sq_nonneg _))
    have hnn : 0 ≤ Real.sqrt (EY (2 / 21)) * (ONE_D : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hO)
    have hsnn : (0 : ℝ) ≤ (sqEyLT : ℝ) := by positivity
    nlinarith only [h1, hnn, hsnn]
  have h2 : (ONE_D : ℝ) * (ONE_D : ℝ) ≤ (sqEyLT : ℝ) * (invSqEyLT : ℝ) := by
    exact_mod_cast (by decide : ONE_D * ONE_D ≤ sqEyLT * invSqEyLT)
  rw [← one_div, div_le_div_iff₀ (Real.sqrt_pos.2 (EY_pos _)) hO, one_mul]
  have hm : (ONE_D : ℝ) * (ONE_D : ℝ) ≤ (Real.sqrt (EY (2 / 21)) * (ONE_D : ℝ)) * (invSqEyLT : ℝ) :=
    le_trans h2 (mul_le_mul_of_nonneg_right hs_le (by positivity))
  nlinarith only [hm, hO]

private lemma lt_powSq_le : ∀ k : ℕ, k ≤ 60 →
    (Real.sqrt (EY (2 / 21)))⁻¹ ^ k ≤ (powSqLTTab.getD k 0 : ℝ) / (ONE_D : ℝ) := by
  intro k; induction k with
  | zero => intro _; rw [pow_zero, show powSqLTTab.getD 0 0 = ONE_D by rfl, div_self (ne_of_gt one_d_pos)]
  | succ r ih =>
    intro hr
    have hok := allRange1_eq_true lt_pow_ok (r + 1) (by omega) hr
    rw [decide_eq_true_eq, Nat.add_sub_cancel] at hok
    rw [pow_succ]
    exact le_trans (dyMulCe_sound (by positivity) (ih (by omega)) lt_inv_sq_ey_le)
      (div_le_div_of_nonneg_right (by exact_mod_cast hok) (le_of_lt one_d_pos))

private lemma lt_vTab_le : ∀ k : ℕ, 1 ≤ k → k ≤ 60 →
    (KPoly k).eval₂ (Rat.castHom ℝ) (2 / 21) * (EY (2 / 21))⁻¹ ^ k ≤
      (vLTTab.getD k 0 : ℝ) / (ONE_D : ℝ) := by
  have hO := one_d_pos
  have hie := lt_inv_ey_le
  intro k hk1 hk2
  match k with
  | 1 =>
    have hk : (KPoly 1).eval₂ (Rat.castHom ℝ) (2 / 21) = 1 := by unfold KPoly binomPoly; simp
    rw [hk, one_mul, pow_one, show vLTTab.getD 1 0 = invEyLT by rfl]
    exact hie
  | 2 =>
    have hk : (KPoly 2).eval₂ (Rat.castHom ℝ) (2 / 21) = 23 / 42 := by
      unfold KPoly; rw [ite_eq_right (by decide), show Nat.divisors 2 = {1, 2} by decide,
        eval₂_mul, eval₂_C, Rat.coe_castHom, eval₂_sum_r, sum_pair (by decide)]
      simp only [eval₂_mul, eval₂_C, Rat.coe_castHom, show Nat.totient 1 = 1 by decide,
        show Nat.totient 2 = 1 by decide, binomPoly_eval_eq_prod (by decide : 1 ≤ 2 / 1),
        binomPoly_eval_eq_prod (by decide : 1 ≤ 2 / 2), show Ico 1 2 = {1} by decide,
        show Ico 1 1 = ∅ by decide, prod_singleton, prod_empty]
      norm_num
    rw [hk, show vLTTab.getD 2 0 = 307866427 by rfl]
    have hp : (EY (2 / 21))⁻¹ ^ 2 ≤ ((invEyLT : ℝ) / (ONE_D : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 (le_of_lt (EY_pos _))) hie 2
    have hnum : (23 / 42 : ℝ) * ((invEyLT : ℝ) / (ONE_D : ℝ)) ^ 2 ≤ (307866427 : ℝ) / (ONE_D : ℝ) := by
      rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) hO]
      exact_mod_cast (by decide : 23 * invEyLT ^ 2 * ONE_D ≤ 307866427 * (42 * ONE_D ^ 2))
    linarith
  | 3 =>
    have hk : (KPoly 3).eval₂ (Rat.castHom ℝ) (2 / 21) = 170 / 441 := by
      unfold KPoly; rw [ite_eq_right (by decide), show Nat.divisors 3 = {1, 3} by decide,
        eval₂_mul, eval₂_C, Rat.coe_castHom, eval₂_sum_r, sum_pair (by decide)]
      simp only [eval₂_mul, eval₂_C, Rat.coe_castHom, show Nat.totient 1 = 1 by decide,
        show Nat.totient 3 = 2 by decide, binomPoly_eval_eq_prod (by decide : 1 ≤ 3 / 1),
        binomPoly_eval_eq_prod (by decide : 1 ≤ 3 / 3), show Ico 1 3 = {1, 2} by decide,
        show Ico 1 1 = ∅ by decide, prod_empty]
      rw [Finset.prod_pair (show (1 : ℕ) ≠ 2 by decide)]; norm_num
    rw [hk, show vLTTab.getD 3 0 = 156814449 by rfl]
    have hp : (EY (2 / 21))⁻¹ ^ 3 ≤ ((invEyLT : ℝ) / (ONE_D : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (inv_nonneg.2 (le_of_lt (EY_pos _))) hie 3
    have hnum : (170 / 441 : ℝ) * ((invEyLT : ℝ) / (ONE_D : ℝ)) ^ 3 ≤ (156814449 : ℝ) / (ONE_D : ℝ) := by
      rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) hO]
      exact_mod_cast (by decide : 170 * invEyLT ^ 3 * ONE_D ≤ 156814449 * (441 * ONE_D ^ 3))
    linarith
  | j + 4 =>
    set m := j + 4
    have hok := allRange1_eq_true lt_v_ok m (by omega) hk2
    rw [ite_eq_right (by omega : ¬ m < 4), decide_eq_true_eq] at hok
    have hokR : ((dyDivCe (134 * dyDivCe (ONE_D * ONE_D) (sqTabLT.getD m 0)) (100 * m * m) +
        dyDivCe (powSqLTTab.getD m 0) m : ℕ) : ℝ) ≤ (vLTTab.getD m 0 : ℝ) := by exact_mod_cast hok
    obtain ⟨hsp, hsl, _⟩ := lt_sq_props (by omega : 1 ≤ m) hk2
    refine le_trans (lt_vR_gen (by omega)) (le_trans ?_ (div_le_div_of_nonneg_right hokR (le_of_lt hO)))
    rw [Nat.cast_add (dyDivCe (134 * dyDivCe (ONE_D * ONE_D) (sqTabLT.getD m 0)) (100 * m * m))
        (dyDivCe (powSqLTTab.getD m 0) m), add_div]
    refine add_le_add ?_ ?_
    · have his := inv_sqrt_le_of_sq_le hsp hsl
      have hd' := dyDivCe_sound (a := 134 * dyDivCe (ONE_D * ONE_D) (sqTabLT.getD m 0)) (b := 100 * m * m) (by positivity)
      push_cast at hd'
      calc (134 / 100 : ℝ) / ((m : ℝ) ^ 2 * Real.sqrt m)
          = (134 / (100 * (m : ℝ) * (m : ℝ))) * (Real.sqrt m)⁻¹ := by ring
        _ ≤ (134 / (100 * (m : ℝ) * (m : ℝ))) * ((dyDivCe (ONE_D * ONE_D) (sqTabLT.getD m 0) : ℝ) / (ONE_D : ℝ)) :=
            mul_le_mul_of_nonneg_left his (by positivity)
        _ = (134 * (dyDivCe (ONE_D * ONE_D) (sqTabLT.getD m 0) : ℝ) / (100 * (m : ℝ) * (m : ℝ))) / (ONE_D : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hd' (le_of_lt hO)
    · have hp := lt_powSq_le m hk2
      have hd' := dyDivCe_sound (a := powSqLTTab.getD m 0) (b := m) (by omega)
      calc (Real.sqrt (EY (2 / 21)))⁻¹ ^ m / (m : ℝ)
          ≤ ((powSqLTTab.getD m 0 : ℝ) / (m : ℝ)) / (ONE_D : ℝ) := by
            rw [show ((powSqLTTab.getD m 0 : ℝ) / (m : ℝ)) / (ONE_D : ℝ) = ((powSqLTTab.getD m 0 : ℝ) / (ONE_D : ℝ)) / (m : ℝ) by ring]
            exact div_le_div_of_nonneg_right hp (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_right hd' (le_of_lt hO)

private lemma FPoly_eval_yw_bound {d : ℕ} (hd : 30 ≤ d) :
    (FPoly d).eval₂ (Rat.castHom ℝ) (2 / 21) ≤
      70 * EY (2 / 21) ^ d / ((d : ℝ) ^ 2 * Real.sqrt d) := by
  set yw : ℝ := 2 / 21
  have hey_lo : (1382 / 1000 : ℝ) < EY yw := ey_bounds_lt.1
  have hO := one_d_pos
  let vR : ℕ → ℝ := fun k => (KPoly k).eval₂ (Rat.castHom ℝ) yw * (EY yw)⁻¹ ^ k
  have hv_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ vR k := fun k _ =>
    mul_nonneg (KPoly_eval_nonneg k (by norm_num [yw])) (by positivity)
  have hdec30 : ∀ k : ℕ, 30 ≤ k → (k : ℝ) * Real.sqrt k * (Real.sqrt (EY yw))⁻¹ ^ k ≤
      30 * Real.sqrt 30 * (Real.sqrt (EY yw))⁻¹ ^ 30 := by
    intro k hk; induction k with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hk with he | hlt
      · rw [← he]; norm_num
      · refine le_trans ?_ (ih (by omega))
        rw [pow_succ', ← mul_assoc]
        have hrR : (30 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 30 ≤ r by omega)
        have hstep : ((r + 1 : ℕ) : ℝ) * Real.sqrt (r + 1 : ℕ) * (Real.sqrt (EY yw))⁻¹ ≤ (r : ℝ) * Real.sqrt r := by
          rw [mul_inv_le_iff₀ (Real.sqrt_pos.2 (EY_pos _))]
          have hsq : (((r + 1 : ℕ) : ℝ) * Real.sqrt (r + 1 : ℕ)) ^ 2 ≤ ((r : ℝ) * Real.sqrt r * Real.sqrt (EY yw)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
                Real.sq_sqrt (le_of_lt (EY_pos _))]
            push_cast
            have hr3 : ((r : ℝ) + 1) ^ 3 ≤ (1382 / 1000 : ℝ) * (r : ℝ) ^ 3 := by
              nlinarith only [hrR, sq_nonneg ((r : ℝ) - 30)]
            have hr3_pos : 0 < (r : ℝ) ^ 3 := pow_pos (by linarith) 3
            have hr_eq : (r : ℝ) ^ 2 * (r : ℝ) = (r : ℝ) ^ 3 := by ring
            have hr1_eq : ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) = ((r : ℝ) + 1) ^ 3 := by ring
            rw [hr_eq, hr1_eq]; nlinarith only [hr3, hey_lo, hr3_pos]
          nlinarith only [hsq, mul_nonneg (show (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by positivity) (Real.sqrt_nonneg (r + 1 : ℕ)),
            mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ (r : ℝ) by positivity) (Real.sqrt_nonneg (r : ℝ))) (Real.sqrt_nonneg (EY yw))]
        exact mul_le_mul_of_nonneg_right hstep (pow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) r)
  set mtR : ℝ := (mtLTNat : ℝ) / (ONE_D : ℝ)
  have hmt_bd : ∀ k : ℕ, 30 ≤ k → vR k * ((k : ℝ) ^ 2 * Real.sqrt k) ≤ mtR := fun k hk => by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsk0 : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k by omega)))
    have h1 : vR k * ((k : ℝ) ^ 2 * Real.sqrt k) ≤ 134 / 100 + (k : ℝ) * Real.sqrt k * (Real.sqrt (EY yw))⁻¹ ^ k := by
      refine le_trans (mul_le_mul_of_nonneg_right (lt_vR_gen (by omega)) (by positivity)) ?_
      field_simp [hk0, hsk0]; linarith
    have hsq30 : Real.sqrt 30 ≤ (5881126180 : ℝ) / (ONE_D : ℝ) := by
      simpa using sqrt_le_of_lt_sq (n := 30) (s := 5881126180) (by decide)
    have hp30 : (Real.sqrt (EY yw))⁻¹ ^ 30 ≤ (8380684 : ℝ) / (ONE_D : ℝ) := by
      have h := lt_powSq_le 30 (by decide)
      rw [show powSqLTTab.getD 30 0 = 8380684 by rfl] at h
      exact_mod_cast h
    have hprod30 : 30 * Real.sqrt 30 * (Real.sqrt (EY yw))⁻¹ ^ 30 ≤
        30 * ((5881126180 : ℝ) / (ONE_D : ℝ)) * ((8380684 : ℝ) / (ONE_D : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq30 (by norm_num)) hp30 (by positivity) (by positivity)
    have hnum : (134 / 100 : ℝ) + 30 * ((5881126180 : ℝ) / (ONE_D : ℝ)) * ((8380684 : ℝ) / (ONE_D : ℝ)) ≤ mtR := by
      dsimp only [mtR]
      rw [← mul_le_mul_iff_left₀ (show (0 : ℝ) < 100 * ((ONE_D : ℝ) * (ONE_D : ℝ)) by positivity)]
      have hdec : (134 * (ONE_D * ONE_D) + 100 * (30 * 5881126180 * 8380684) : ℝ) ≤
          100 * (mtLTNat : ℝ) * (ONE_D : ℝ) := by
        exact_mod_cast (by decide : 134 * (ONE_D * ONE_D) + 100 * (30 * 5881126180 * 8380684) ≤
          100 * mtLTNat * ONE_D)
      field_simp [ne_of_gt hO]; linarith only [hdec]
    linarith [hdec30 k hk]
  have his60 : (Real.sqrt (60 : ℝ))⁻¹ ≤ (invsq60LT : ℝ) / (ONE_D : ℝ) := by
    have h1 := inv_sqrt_le_of_sq_le (n := 60) (s := 8317168404) (by decide) (by decide)
    rw [show dyDivCe (ONE_D * ONE_D) 8317168404 = invsq60LT by rfl] at h1
    simpa using h1
  have hA_le : ∀ M : ℕ, ∑ k ∈ Icc 1 M, vR k ≤ 178 / 100 := fun M => by
    have hsplit : ∑ k ∈ Icc 1 M, vR k ≤ (∑ k ∈ Icc 1 60, vR k) + ∑ k ∈ Icc 61 M, vR k := by
      rw [← sum_union (Finset.disjoint_left.2 fun x h₁ h₂ => by rw [mem_Icc] at h₁ h₂; omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ => ?_
      · rw [mem_Icc] at hx; rw [mem_union, mem_Icc, mem_Icc]; omega
      · rw [mem_union, mem_Icc, mem_Icc] at hx; exact hv_nn x (by omega)
    have hhead : ∑ k ∈ Icc 1 60, vR k ≤ (sumVLT : ℝ) / (ONE_D : ℝ) := by
      have hs : ∑ k ∈ Icc 1 60, vLTTab.getD k 0 = sumVLT := by rw [← sumUpTo_eq, lt_sumV_ok]
      rw [← hs, Nat.cast_sum, sum_div]
      exact sum_le_sum fun k hk => lt_vTab_le k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2
    have htail : ∑ k ∈ Icc 61 M, vR k ≤ (2 / 180 : ℝ) * (mtR * ((invsq60LT : ℝ) / (ONE_D : ℝ))) := by
      have h1 : ∑ k ∈ Icc 61 M, vR k ≤ mtR * ∑ k ∈ Icc 61 M, ((k : ℝ) ^ 2 * Real.sqrt k)⁻¹ := by
        rw [mul_sum]; refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
        rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos (pow_pos (by exact_mod_cast (show 0 < k by omega)) 2)
          (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k by omega))))]
        exact hmt_bd k (by omega)
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (sum_inv_sq_mul_sqrt_tail_le (N := 60) (M := M) (by decide)) (by positivity))
      rw [show ((60 : ℕ) : ℝ) = 60 by norm_num,
          show (2 : ℝ) / 3 / (60 * Real.sqrt 60) = (2 / 180 : ℝ) * (Real.sqrt 60)⁻¹ by ring] at h2
      nlinarith only [h2, mul_le_mul_of_nonneg_left his60 (show 0 ≤ mtR by positivity)]
    have hnum : (sumVLT : ℝ) / (ONE_D : ℝ) + (2 / 180 : ℝ) * (mtR * ((invsq60LT : ℝ) / (ONE_D : ℝ))) ≤ 178 / 100 := by
      dsimp only [mtR]
      have : (100 * 180 * sumVLT * ONE_D + 200 * mtLTNat * invsq60LT : ℝ) ≤ 178 * 180 * (ONE_D * ONE_D : ℝ) := by
        exact_mod_cast (by decide : 100 * 180 * sumVLT * ONE_D + 200 * mtLTNat * invsq60LT ≤ 178 * 180 * (ONE_D * ONE_D))
      have hO2 : (0 : ℝ) < (ONE_D : ℝ) * (ONE_D : ℝ) := mul_pos hO hO
      rw [← mul_le_mul_iff_left₀ (show (0 : ℝ) < 100 * 180 * ((ONE_D : ℝ) * (ONE_D : ℝ)) by positivity)]
      field_simp [ne_of_gt hO]; linarith
    linarith
  have hexpA : Real.exp (178 / 100 : ℝ) ≤ 595 / 100 := by
    refine le_of_pow_le_real (q := 50) (by decide) (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((50 : ℕ) : ℝ) * (178 / 100) = ((89 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have he1 : Real.exp 1 ≤ 27183 / 10000 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    refine le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 89) ?_
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide : 27183 ^ 89 * 100 ^ 50 ≤ 595 ^ 50 * 10000 ^ 89)
  have hkvs_bd : ∑ k ∈ Icc (1 : ℕ) 12, (k : ℝ) * vR k ≤ (kvsLT : ℝ) / (ONE_D : ℝ) := by
    have hs : ∑ k ∈ Icc 1 12, k * vLTTab.getD k 0 = kvsLT := by rw [← sumUpTo_eq, lt_kvs_ok]
    rw [← hs, Nat.cast_sum, sum_div]
    refine sum_le_sum fun k hk => ?_; rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (lt_vTab_le k (mem_Icc.1 hk).1 (by have := (mem_Icc.1 hk).2; omega)) (by positivity)
  set kvRestR : ℝ := (kvMidLT : ℝ) / (ONE_D : ℝ) + 2 * (mtR * ((invsq60LT : ℝ) / (ONE_D : ℝ)))
  have hkv_rest_bd : ∀ M : ℕ, ∑ k ∈ Icc (13 : ℕ) M, (k : ℝ) * vR k ≤ kvRestR := fun M => by
    have hsplit : ∑ k ∈ Icc (13 : ℕ) M, (k : ℝ) * vR k ≤ (∑ k ∈ Icc (13 : ℕ) 60, (k : ℝ) * vR k) + ∑ k ∈ Icc (61 : ℕ) M, (k : ℝ) * vR k := by
      rw [← sum_union (Finset.disjoint_left.2 fun x h₁ h₂ => by rw [mem_Icc] at h₁ h₂; omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ => ?_
      · rw [mem_Icc] at hx; rw [mem_union, mem_Icc, mem_Icc]; omega
      · rw [mem_union, mem_Icc, mem_Icc] at hx; exact mul_nonneg (by positivity) (hv_nn x (by omega))
    have hmid : ∑ k ∈ Icc (13 : ℕ) 60, (k : ℝ) * vR k ≤ (kvMidLT : ℝ) / (ONE_D : ℝ) := by
      have htot : ∑ k ∈ Icc 1 60, k * vLTTab.getD k 0 = kvsLT + kvMidLT := by rw [← sumUpTo_eq, lt_kvTot_ok]
      have h12 : ∑ k ∈ Icc 1 12, k * vLTTab.getD k 0 = kvsLT := by rw [← sumUpTo_eq, lt_kvs_ok]
      have hu : Icc 1 60 = Icc 1 12 ∪ Icc 13 60 := by ext x; simp only [mem_Icc, mem_union]; omega
      rw [hu, sum_union (Finset.disjoint_left.2 fun x h₁ h₂ => by rw [mem_Icc] at h₁ h₂; omega), h12] at htot
      have hm_eq : ∑ k ∈ Icc 13 60, k * vLTTab.getD k 0 = kvMidLT := by omega
      rw [← hm_eq, Nat.cast_sum, sum_div]
      refine sum_le_sum fun k hk => ?_; rw [Nat.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (lt_vTab_le k (by have := (mem_Icc.1 hk).1; omega) (mem_Icc.1 hk).2) (by positivity)
    have htl : ∑ k ∈ Icc 61 M, (k : ℝ) * vR k ≤ 2 * (mtR * ((invsq60LT : ℝ) / (ONE_D : ℝ))) := by
      have h1 : ∑ k ∈ Icc 61 M, (k : ℝ) * vR k ≤ mtR * ∑ k ∈ Icc 61 M, ((k : ℝ) * Real.sqrt k)⁻¹ := by
        rw [mul_sum]; refine sum_le_sum fun k hk => ?_; rw [mem_Icc] at hk
        rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos (by exact_mod_cast (show 0 < k by omega))
          (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k by omega))))]
        linarith [hmt_bd k (by omega), sq (k : ℝ)]
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_tail_le (N := 60) (M := M) (by decide)) (by positivity))
      rw [show ((60 : ℕ) : ℝ) = 60 by norm_num, div_eq_mul_inv] at h2
      have hm := mul_le_mul_of_nonneg_left his60 (show 0 ≤ mtR by positivity)
      linarith only [h2, hm]
    dsimp only [kvRestR]; linarith only [hsplit, hmid, htl]
  have hh_bd : ∀ s ≤ 60, expRec vR s ≤ (hLTTab.getD s 0 : ℝ) / (ONE_D : ℝ) :=
    expRecHiWitness_sound hv_nn lt_vTab_le (by decide) fun t ht1 ht2 =>
      of_decide_eq_true (allRange1_eq_true lt_h_ok t ht1 ht2)
  have hrec := rigorous_ch_bound (v := vR) (n_ex := 60) (k1 := 12)
    (mt := mtR) (A := 178 / 100) (expA := 595 / 100)
    (kvs := (kvsLT : ℝ) / (ONE_D : ℝ)) (kv_rest := kvRestR)
    (hs_sm_lo := 0) (r25 := 174 / 100) (r15 := 139 / 100) (sq32 := 566 / 100) (sq8 := 283 / 100)
    (eps := 33 / 100) (C_h := 70)
    (by decide) (by decide) (by decide) hv_nn (by positivity) (by norm_num) (by norm_num)
    hmt_bd hA_le hexpA hkvs_bd hkv_rest_bd (sum_nonneg fun t _ => expRec_nonneg hv_nn t)
    (by
      have hsq : Real.sqrt 61 ≤ 7811 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have h49 : Real.sqrt 49 = 7 := by rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show ((60 + 1 : ℕ) : ℝ) = 61 by norm_num, show ((60 + 1 - 12 : ℕ) : ℝ) = 49 by norm_num,
          Real.sqrt_div (by norm_num), h49]; linarith only [hsq])
    (by
      have hsq : Real.sqrt 61 ≤ 7811 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have h49 : Real.sqrt 49 = 7 := by rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show ((60 + 1 : ℕ) : ℝ) = 61 by norm_num, show ((60 + 1 - 12 : ℕ) : ℝ) = 49 by norm_num,
          Real.sqrt_div (by norm_num), h49]; linarith only [hsq])
    (by linarith [Real.sqrt_le_iff.2 (show 0 ≤ (566 / 400 : ℝ) ∧ (2 : ℝ) ≤ (566 / 400) ^ 2 by norm_num)])
    (by linarith [Real.sqrt_le_iff.2 (show 0 ≤ (283 / 200 : ℝ) ∧ (2 : ℝ) ≤ (283 / 200) ^ 2 by norm_num)])
    (by norm_num)
    (by
      dsimp only [kvRestR, mtR]
      rw [show ((60 + 1 : ℕ) : ℝ) = 61 by norm_num,
          ← mul_le_mul_iff_left₀ (show (0 : ℝ) < 100 * 61 * ((ONE_D : ℝ) * (ONE_D : ℝ)) by positivity)]
      have : (174 * kvsLT * ONE_D + 566 * kvMidLT * ONE_D + 1132 * mtLTNat * invsq60LT : ℝ) ≤
          33 * 61 * (ONE_D * ONE_D : ℝ) := by
        exact_mod_cast (by decide : 174 * kvsLT * ONE_D + 566 * kvMidLT * ONE_D + 1132 * mtLTNat * invsq60LT ≤
          33 * 61 * (ONE_D * ONE_D))
      field_simp [ne_of_gt hO]; linarith)
    (by
      dsimp only [mtR]; simp only [mul_zero, sub_zero]
      have : (mtLTNat * (10000 + 283 * 495) : ℝ) ≤ 70 * 67 * 100 * (ONE_D : ℝ) := by
        exact_mod_cast (by decide : mtLTNat * (10000 + 283 * 495) ≤ 70 * 67 * 100 * ONE_D)
      rw [← mul_le_mul_iff_left₀ (show (0 : ℝ) < 10000 * (ONE_D : ℝ) by positivity)]
      field_simp [ne_of_gt hO]; linarith)
    (fun s hs1 hs2 => by
      have hok := allRange1_eq_true lt_base_ok s (by omega) hs2
      rw [ite_eq_right (by omega : ¬ s < 30), decide_eq_true_eq] at hok
      have hsq_s := sqrt_le_of_lt_sq (lt_sq_props (by omega) hs2).2.2
      have hm := dyMulCe_sound (Real.sqrt_nonneg (s : ℝ))
        (show expRec vR s * (s : ℝ) ^ 2 ≤ ((hLTTab.getD s 0 * s * s : ℕ) : ℝ) / (ONE_D : ℝ) by
          push_cast
          rw [show ((hLTTab.getD s 0 : ℝ) * (s : ℝ) * (s : ℝ)) / (ONE_D : ℝ) =
            ((hLTTab.getD s 0 : ℝ) / (ONE_D : ℝ)) * (s : ℝ) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (hh_bd s hs2) (sq_nonneg _))
        hsq_s
      have h70 : (dyMulCe (hLTTab.getD s 0 * s * s) (sqTabLT.getD s 0 + 1) : ℝ) ≤ 70 * (ONE_D : ℝ) := by
        exact_mod_cast hok
      calc expRec vR s * ((s : ℝ) ^ 2 * Real.sqrt s) = (expRec vR s * (s : ℝ) ^ 2) * Real.sqrt s := by ring
        _ ≤ _ := hm
        _ ≤ 70 := by rw [div_le_iff₀ hO]; exact h70)
    d hd
  rw [FPoly_eval_eq_expRec, le_div_iff₀ (mul_pos (pow_pos (by exact_mod_cast (show 0 < d by omega)) 2)
    (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))))]
  have hsc := expRec_scale (fun k => (KPoly k).eval₂ (Rat.castHom ℝ) yw) (EY yw)⁻¹ d
  have hinv : EY yw ^ d * (EY yw)⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt (EY_pos _)), one_pow]
  have h1 := mul_le_mul_of_nonneg_right
    (show expRec (fun k => (KPoly k).eval₂ (Rat.castHom ℝ) yw) d * (EY yw)⁻¹ ^ d * ((d : ℝ) ^ 2 * Real.sqrt d) ≤ 70 by
      rw [← hsc]; exact hrec)
    (pow_nonneg (le_of_lt (EY_pos yw)) d)
  linear_combination h1 - expRec (fun k => (KPoly k).eval₂ (Rat.castHom ℝ) yw) d * ((d : ℝ) ^ 2 * Real.sqrt d) * hinv

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
      (le_trans (hf a (mem_insert_self a s)) (hfg a (mem_insert_self a s)))

private lemma lt_tail2_small {clo chi eclo c : ℝ} {d : ℕ}
    (hd : 60 ≤ d) (hclo_pos : 1 / 4 ≤ clo) (hc_lo : clo ≤ c) (hc_hi : c ≤ chi)
    (hchi_lt : chi ≤ 27 / 100) (heclo_pos : 3 ≤ eclo) :
    (a_coeff d (d - 1) : ℝ) * c ^ (d - 1) <
      (5 / 100) * ((1 - clo) ^ (d - 1) * eclo ^ d /
        ((d : ℝ) ^ 2 * Real.sqrt d *
          ((2719 / 1000) * (102 / 100) * Real.sqrt ((2 * clo / (1 - clo)) * (1 + 2 * clo / (1 - clo)))))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc_pos : 0 < c := by linarith
  have hchi_pos : 0 < chi := by linarith
  have heclo_p : 0 < eclo := by linarith
  have h1clo_pos : 0 < 1 - clo := by linarith
  set yclo : ℝ := 2 * clo / (1 - clo)
  have hyclo_p : 0 < yclo := div_pos (by linarith) h1clo_pos
  set D_main : ℝ := (1 - clo) ^ (d - 1) * eclo ^ d /
    ((d : ℝ) ^ 2 * Real.sqrt d * ((2719 / 1000) * (102 / 100) * Real.sqrt (yclo * (1 + yclo))))
  have hD_pos : 0 < D_main := by positivity
  have hdec_t2 : ∀ k : ℕ, 60 ≤ k → (k : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k ≤ 1 / 1000000 := by
    intro k hk; induction k with
    | zero => omega
    | succ s ih =>
      rcases eq_or_lt_of_le hk with he | _
      · rw [← he, show (60 : ℕ) = 10 * 6 by rfl, pow_mul]; norm_num
      · refine le_trans ?_ (ih (by omega))
        rw [pow_succ (1 / 2 : ℝ) s]
        have hsR : (60 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 60 ≤ s by omega)
        have hst : ((s + 1 : ℕ) : ℝ) ^ 3 * (1 / 2) ≤ (s : ℝ) ^ 3 := by
          push_cast; nlinarith only [hsR, sq_nonneg (s : ℝ)]
        have hp : 0 ≤ (1 / 2 : ℝ) ^ s := pow_nonneg (by norm_num) s
        calc ((s + 1 : ℕ) : ℝ) ^ 3 * ((1 / 2 : ℝ) ^ s * (1 / 2))
            = (((s + 1 : ℕ) : ℝ) ^ 3 * (1 / 2)) * (1 / 2 : ℝ) ^ s := by ring
          _ ≤ (s : ℝ) ^ 3 * (1 / 2 : ℝ) ^ s := mul_le_mul_of_nonneg_right hst hp
  have hb2 : 4 * chi / ((1 - clo) * eclo) ≤ 1 / 2 := by
    rw [div_le_iff₀ (mul_pos h1clo_pos heclo_p)]
    nlinarith only [hchi_lt, hc_lo, hc_hi, heclo_pos]
  have hy_ub : Real.sqrt (yclo * (1 + yclo)) ≤ 2 := by
    have hyle : yclo ≤ 1 := by dsimp only [yclo]; rw [div_le_one h1clo_pos]; linarith only [hchi_lt, hc_lo, hc_hi]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith only [hyle, hyclo_p]⟩
  have hsq_d : (d : ℝ) ^ 2 * Real.sqrt d ≤ (d : ℝ) ^ 3 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hsd : Real.sqrt (d : ℝ) ≤ (d : ℝ) := Real.sqrt_le_iff.2 ⟨le_of_lt hd_pos, by nlinarith only [hd1]⟩
    nlinarith only [hsd, sq_nonneg (d : ℝ)]
  have h1c_d : (1 - clo) ^ d = (1 - clo) * (1 - clo) ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hchi_d : chi ^ d = chi * chi ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hhe : (4 * chi / ((1 - clo) * eclo)) ^ d = (4 : ℝ) ^ d * chi ^ d / ((1 - clo) ^ d * eclo ^ d) := by
    rw [div_pow, mul_pow, mul_pow]
  have heq : (4 : ℝ) ^ d * chi ^ (d - 1) / D_main =
      ((1 - clo) / chi) * ((2719 / 1000) * (102 / 100) * Real.sqrt (yclo * (1 + yclo))) *
      ((d : ℝ) ^ 2 * Real.sqrt d * (4 * chi / ((1 - clo) * eclo)) ^ d) := by
    rw [hhe, h1c_d, hchi_d]; dsimp only [D_main]
    field_simp [ne_of_gt h1clo_pos, ne_of_gt hchi_pos, show eclo ^ d ≠ 0 by positivity,
      show (1 - clo) ^ (d - 1) ≠ 0 by positivity]
  have hpart1 : ((1 - clo) / chi) * ((2719 / 1000) * (102 / 100) * Real.sqrt (yclo * (1 + yclo))) ≤ 18 := by
    have h1 : (1 - clo) / chi ≤ 3 := by rw [div_le_iff₀ hchi_pos]; linarith only [hclo_pos, hc_lo, hc_hi]
    have h2 : (2719 / 1000 : ℝ) * (102 / 100) * Real.sqrt (yclo * (1 + yclo)) ≤ 6 := by linarith only [hy_ub]
    exact le_trans (mul_le_mul h1 h2 (by positivity) (by norm_num)) (by norm_num)
  have hpart2 : (d : ℝ) ^ 2 * Real.sqrt d * (4 * chi / ((1 - clo) * eclo)) ^ d ≤ 1 / 1000000 :=
    le_trans (mul_le_mul hsq_d (pow_le_pow_left₀ (by positivity) hb2 d) (by positivity) (by positivity)) (hdec_t2 d hd)
  have hrat : (4 : ℝ) ^ d * chi ^ (d - 1) / D_main < 5 / 100 := by
    rw [heq]
    exact lt_of_le_of_lt (mul_le_mul hpart1 hpart2 (by positivity) (by norm_num)) (by norm_num)
  exact lt_of_le_of_lt (mul_le_mul (le_trans (le_abs_self _) (abs_a_coeff_top_le_four_pow (by omega)))
    (pow_le_pow_left₀ (le_of_lt hc_pos) hc_hi _) (pow_nonneg (le_of_lt hc_pos) _) (pow_nonneg (by norm_num) d))
    ((div_lt_iff₀ hD_pos).1 hrat)

private lemma lower_tail_pos_interval (clo chi eclo c : ℝ) {d r : ℕ}
    (hd : 60 ≤ d) (hr1 : 1 ≤ r) (hr : r ≤ d / 4)
    (hclo_pos : 1 / 4 ≤ clo) (hc_lo : clo ≤ c) (hc_hi : c ≤ chi) (hchi_lt : chi ≤ 27 / 100)
    (heclo_pos : 3 ≤ eclo) (heclo : eclo ≤ EY (2 * clo / (1 - clo)))
    (hb4 : (20 * chi) * ((21 / 20) * (1383 / 1000) / ((1 - clo) * eclo)) ^ 4 ≤ 792 / 1000)
    (ht1 : ((1 / (20 * chi)) * ((1 - clo) / (21 / 20)) * 70 * (2719 / 1000) * (102 / 100)) ^ 4 *
        ((2 * clo / (1 - clo)) * (1 + 2 * clo / (1 - clo))) ^ 2 * (792 / 1000 : ℝ) ^ 60 ≤ (95 / 100) ^ 4) :
    0 < weightedTail d r c := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hd_pos
  have hc_pos : 0 < c := by linarith
  have hchi_pos : 0 < chi := by linarith
  have heclo_p : 0 < eclo := by linarith
  have hc_lt1 : c < 1 := by linarith
  have h1c_pos : 0 < 1 - c := by linarith
  have h1clo_pos : 0 < 1 - clo := by linarith
  have h2c_nn : 0 ≤ 2 * c / (1 - c) := by positivity
  set yclo : ℝ := 2 * clo / (1 - clo)
  have hyclo : 2 / 3 ≤ yclo := by dsimp only [yclo]; rw [div_le_div_iff₀ (by norm_num) h1clo_pos]; linarith
  have hyclo_p : 0 < yclo := by linarith
  have hpos_main : (1 - clo) ^ (d - 1) * EY yclo ^ d /
      ((d : ℝ) ^ 2 * Real.sqrt d * (Real.exp (1 + 1 / (2 * (d : ℝ) * yclo)) * Real.sqrt (yclo * (1 + yclo)))) ≤
      (APoly d).eval₂ (Rat.castHom ℝ) c := by
    rw [APoly_eval_real (by omega) (ne_of_lt hc_lt1), FPoly_eval_eq_expRec]
    have hK_le_F : (KPoly d).eval₂ (Rat.castHom ℝ) (2 * c / (1 - c)) ≤
        expRec (fun k => (KPoly k).eval₂ (Rat.castHom ℝ) (2 * c / (1 - c))) d := by
      have hode := expRec_succ (fun k => (KPoly k).eval₂ (Rat.castHom ℝ) (2 * c / (1 - c))) (d - 1)
      rw [show d - 1 + 1 = d by omega] at hode
      have hterm := Finset.single_le_sum
        (f := fun k : ℕ => (k : ℝ) * (KPoly k).eval₂ (Rat.castHom ℝ) (2 * c / (1 - c)) *
          expRec (fun j => (KPoly j).eval₂ (Rat.castHom ℝ) (2 * c / (1 - c))) (d - k))
        (fun k _ => mul_nonneg (mul_nonneg (by positivity) (KPoly_eval_nonneg k h2c_nn))
          (expRec_nonneg (fun j _ => KPoly_eval_nonneg j h2c_nn) _))
        (mem_Icc.2 ⟨show (1 : ℕ) ≤ d by omega, le_refl d⟩)
      rw [Nat.sub_self, expRec_zero, mul_one, ← hode] at hterm; nlinarith
    have h1_le_K : ((d : ℝ) ^ 2)⁻¹ * ∏ q ∈ Ico 1 d, (1 + (d : ℝ) * (2 * c / (1 - c)) / (q : ℝ)) ≤
        (KPoly d).eval₂ (Rat.castHom ℝ) (2 * c / (1 - c)) := by
      unfold KPoly; rw [ite_eq_right (by omega), eval₂_mul, eval₂_C, Rat.coe_castHom, eval₂_sum_r]
      push_cast; rw [← sq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hterm := Finset.single_le_sum
        (f := fun h : ℕ => (C (h.totient : ℚ) * binomPoly ((1 + X) * C ((d / h : ℕ) : ℚ) - 1) (d / h - 1)).eval₂
            (Rat.castHom ℝ) (2 * c / (1 - c)))
        (fun h hh => by
          have hm : 1 ≤ d / h := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hh)) (Nat.pos_of_mem_divisors hh)
          rw [eval₂_mul, eval₂_C, Rat.coe_castHom, Rat.cast_natCast, binomPoly_eval_eq_prod hm]
          exact mul_nonneg (by positivity) (prod_nonneg fun q hq => by rw [mem_Ico] at hq; positivity))
        (Nat.one_mem_divisors.2 (by omega))
      rw [eval₂_mul, eval₂_C, Rat.coe_castHom, Rat.cast_natCast, Nat.totient_one, Nat.cast_one,
          one_mul, Nat.div_one, binomPoly_eval_eq_prod (show 1 ≤ d by omega)] at hterm
      exact hterm
    have hmono_c : (1 - clo) ^ (d - 1) * ∏ q ∈ Ico 1 d, (1 + (d : ℝ) * yclo / (q : ℝ)) ≤
        (1 - c) ^ (d - 1) * ∏ q ∈ Ico 1 d, (1 + (d : ℝ) * (2 * c / (1 - c)) / (q : ℝ)) := by
      have hrew : ∀ x : ℝ, 0 < 1 - x →
          (1 - x) ^ (d - 1) * ∏ q ∈ Ico 1 d, (1 + (d : ℝ) * (2 * x / (1 - x)) / (q : ℝ)) =
            ∏ q ∈ Ico 1 d, (1 + x * (2 * (d : ℝ) / (q : ℝ) - 1)) := fun x hx => by
        rw [show (1 - x) ^ (d - 1) = ∏ _q ∈ Ico 1 d, (1 - x) by simp, ← Finset.prod_mul_distrib]
        refine prod_congr rfl fun q hq => ?_; rw [mem_Ico] at hq
        field_simp [ne_of_gt hx, Nat.cast_ne_zero.2 (show q ≠ 0 by omega)]; ring
      rw [show yclo = 2 * clo / (1 - clo) from rfl, hrew clo h1clo_pos, hrew c h1c_pos]
      refine finset_prod_le_prod_real (Ico 1 d) (fun q hq => ?_) (fun q hq => ?_) <;>
        (rw [mem_Ico] at hq; have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
         have : 1 ≤ 2 * (d : ℝ) / (q : ℝ) := by rw [le_div_iff₀ hqp, one_mul]; exact_mod_cast (show q ≤ 2 * d by omega)
         nlinarith)
    have hbg := binom_real_ge_E (show 1 ≤ d by omega) hyclo_p
    rw [Real.sqrt_mul (by positivity : 0 ≤ yclo * (1 + yclo)) (d : ℝ)] at hbg
    calc _ = ((d : ℝ) ^ 2)⁻¹ * ((1 - clo) ^ (d - 1) *
              (EY yclo ^ d / (Real.exp (1 + 1 / (2 * (d : ℝ) * yclo)) * (Real.sqrt (yclo * (1 + yclo)) * Real.sqrt d)))) := by ring
      _ ≤ ((d : ℝ) ^ 2)⁻¹ * ((1 - clo) ^ (d - 1) * ∏ q ∈ Ico 1 d, (1 + (d : ℝ) * yclo / (q : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbg (by positivity)) (by positivity)
      _ ≤ ((d : ℝ) ^ 2)⁻¹ * ((1 - c) ^ (d - 1) * ∏ q ∈ Ico 1 d, (1 + (d : ℝ) * (2 * c / (1 - c)) / (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hmono_c (by positivity)
      _ = (1 - c) ^ (d - 1) * (((d : ℝ) ^ 2)⁻¹ * ∏ q ∈ Ico 1 d, (1 + (d : ℝ) * (2 * c / (1 - c)) / (q : ℝ))) := by ring
      _ ≤ (1 - c) ^ (d - 1) * (KPoly d).eval₂ (Rat.castHom ℝ) (2 * c / (1 - c)) :=
            mul_le_mul_of_nonneg_left h1_le_K (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hK_le_F (by positivity)
  have hexp_ub : Real.exp (1 + 1 / (2 * (d : ℝ) * yclo)) ≤ (2719 / 1000) * (102 / 100) := by
    rw [Real.exp_add]
    have h2 : Real.exp (1 / (2 * (d : ℝ) * yclo)) ≤ 102 / 100 := by
      refine le_trans (Real.exp_le_exp.2 (show 1 / (2 * (d : ℝ) * yclo) ≤ 1 / 80 by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hdR : (60 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith)) ?_
      refine le_of_pow_le_real (q := 80) (by decide) (by norm_num) ?_
      rw [← Real.exp_nat_mul, show ((80 : ℕ) : ℝ) * (1 / 80) = 1 by norm_num]
      refine le_trans (le_of_lt Real.exp_one_lt_three) ?_
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact_mod_cast (by decide : 3 * 100 ^ 80 ≤ 102 ^ 80)
    exact mul_le_mul (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h2 (le_of_lt (Real.exp_pos _)) (by norm_num)
  set D_main : ℝ := (1 - clo) ^ (d - 1) * eclo ^ d /
      ((d : ℝ) ^ 2 * Real.sqrt d * ((2719 / 1000) * (102 / 100) * Real.sqrt (yclo * (1 + yclo))))
  have hD_pos : 0 < D_main := by positivity
  have hD_le : D_main ≤ (APoly d).eval₂ (Rat.castHom ℝ) c :=
    le_trans (div_le_div₀ (pow_nonneg (le_of_lt (EY_pos _)) d |> mul_nonneg (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt heclo_p) heclo d) (by positivity))
      (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_ub (Real.sqrt_nonneg _)) (by positivity))) hpos_main
  have htail1 : ∑ j ∈ range r, (a_coeff d j : ℝ) * c ^ j ≤ (95 / 100) * D_main := by
    have hch := abs_a_coeff_tail_chernoff (d := d) (r := r) (w := 1 / 20) (c := c)
      (by omega) hr1 (by omega) (by norm_num) (by linarith)
    rw [show 2 * (1 / 20 : ℝ) / (1 + 1 / 20) = 2 / 21 by norm_num, show (1 : ℝ) + 1 / 20 = 21 / 20 by norm_num] at hch
    have hey_hi : EY (2 / 21) < 1383 / 1000 := ey_bounds_lt.2.1
    have hF : (FPoly d).eval₂ (Rat.castHom ℝ) (2 / 21) ≤ 70 * (1383 / 1000) ^ d / ((d : ℝ) ^ 2 * Real.sqrt d) :=
      le_trans (FPoly_eval_yw_bound (by omega : 30 ≤ d))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_of_lt (EY_pos _)) (le_of_lt hey_hi) d) (by norm_num)) (by positivity))
    have hF_nn : 0 ≤ (FPoly d).eval₂ (Rat.castHom ℝ) (2 / 21) := by
      rw [FPoly_eval_eq_expRec]; exact expRec_nonneg (fun k _ => KPoly_eval_nonneg k (by norm_num)) d
    have hT : ∑ j ∈ range r, (a_coeff d j : ℝ) * c ^ j ≤
        (20 * chi) ^ (r - 1) * (21 / 20) ^ (d - 1) * (70 * (1383 / 1000) ^ d / ((d : ℝ) ^ 2 * Real.sqrt d)) :=
      le_trans (le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hch)
        (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith : c / (1 / 20) ≤ 20 * chi) _)
          (by positivity)) hF hF_nn (by positivity))
    refine le_trans hT (le_of_pow_le_real (q := 4) (by decide) (by positivity) ?_)
    rw [mul_pow (95 / 100 : ℝ) D_main 4, ← div_le_iff₀ (pow_pos hD_pos 4), ← div_pow]
    set a : ℝ := 20 * chi
    set b : ℝ := (21 / 20) * (1383 / 1000) / ((1 - clo) * eclo)
    set K : ℝ := ((1 - clo) / (21 / 20)) * 70 * (2719 / 1000) * (102 / 100)
    have ha_ge : 1 ≤ a := by dsimp only [a]; linarith
    have ha_p : 0 < a := by linarith
    have hb_p : 0 < b := by dsimp only [b]; positivity
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    have hratio_eq : (a ^ (r - 1) * (21 / 20) ^ (d - 1) *
        (70 * (1383 / 1000) ^ d / ((d : ℝ) ^ 2 * Real.sqrt d))) / D_main =
        (a ^ (r - 1) * b ^ d) * (K * Real.sqrt (yclo * (1 + yclo))) := by
      have hbp : b ^ d = (21 / 20) ^ d * (1383 / 1000) ^ d / ((1 - clo) ^ d * eclo ^ d) := by
        dsimp only [b]; rw [div_pow, mul_pow, mul_pow]
      have h1c_d : (1 - clo) ^ d = (1 - clo) * (1 - clo) ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h21_d : (21 / 20 : ℝ) ^ d = (21 / 20) * (21 / 20) ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hbp, h1c_d, h21_d]; dsimp only [D_main, K]
      field_simp [show (d : ℝ) ^ 2 * Real.sqrt d ≠ 0 by positivity, show eclo ^ d ≠ 0 by positivity,
        ne_of_gt h1clo_pos, show (1 - clo) ^ (d - 1) ≠ 0 by positivity]
    rw [hratio_eq, mul_pow, mul_pow]
    have h4r : (a ^ (r - 1)) ^ 4 ≤ a ^ d / a ^ 4 := by
      rw [← pow_mul, le_div_iff₀ (pow_pos ha_p 4), ← pow_add]
      exact pow_le_pow_right₀ ha_ge (by omega)
    have hsq4 : (Real.sqrt (yclo * (1 + yclo))) ^ 4 = (yclo * (1 + yclo)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    have hbd4 : (b ^ d) ^ 4 = (b ^ 4) ^ d := by rw [← pow_mul, mul_comm, pow_mul]
    rw [hbd4, mul_pow K (Real.sqrt _), hsq4]
    calc ((a ^ (r - 1)) ^ 4 * (b ^ 4) ^ d) * (K ^ 4 * (yclo * (1 + yclo)) ^ 2)
        ≤ (a ^ d / a ^ 4 * (b ^ 4) ^ d) * (K ^ 4 * (yclo * (1 + yclo)) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4r (pow_nonneg (pow_nonneg (le_of_lt hb_p) 4) d))
            (by positivity)
      _ = ((1 / a) * K) ^ 4 * (yclo * (1 + yclo)) ^ 2 * (a * b ^ 4) ^ d := by
          rw [mul_pow a (b ^ 4) d, mul_pow (1 / a) K 4, one_div, inv_pow]
          field_simp [ne_of_gt ha_p]
      _ ≤ ((1 / a) * K) ^ 4 * (yclo * (1 + yclo)) ^ 2 * (792 / 1000 : ℝ) ^ 60 :=
          mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_left₀ (mul_nonneg (le_of_lt ha_p) (pow_nonneg (le_of_lt hb_p) 4)) hb4 d)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd)) (by positivity)
      _ ≤ (95 / 100) ^ 4 := by
          have hk : (1 / a) * K = 1 / (20 * chi) * ((1 - clo) / (21 / 20)) * 70 * (2719 / 1000) * (102 / 100) := by
            dsimp only [a, K]; ring
          rw [hk]; exact ht1
  have htail2 : (a_coeff d (d - 1) : ℝ) * c ^ (d - 1) < (5 / 100) * D_main :=
    lt_tail2_small hd hclo_pos hc_lo hc_hi hchi_lt heclo_pos
  have hmul := weightedTail_mul_pow (show 4 ≤ d by omega) (show r ≤ d - 2 by omega) c
  nlinarith only [hmul, hD_le, htail1, htail2, pow_pos hc_pos r]

/-- **Cauchy-Free Lower-Tail Positivity (`MainTheorem3Statement` clause 2):**
    Upgrades `v2` Proposition 20 from `d ≥ 2^{12} = 4096` to `d ≥ 60` for both `c = 1/4`
    and `c = c_* = 2 - √3`. -/
theorem lower_tail_pos_d_ge_60 :
    ∀ d : ℕ, 60 ≤ d → ∀ r : ℕ, 1 ≤ r → r ≤ d / 4 →
      0 < weightedTail d r (1 / 4) ∧ 0 < weightedTail d r cStar := by
  intro d hd r hr1 hr
  obtain ⟨_, _, he23, he811⟩ := ey_bounds_lt
  obtain ⟨hcs_lo, hcs_hi⟩ := cStar_bounds
  have h780 : (780000 : ℝ) * ((792 : ℕ) : ℝ) ^ 60 / ((1000 : ℕ) : ℝ) ^ 60 ≤ (95 / 100 : ℝ) ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : (780000 * 792 ^ 60 * 100 ^ 4 : ℝ) ≤ 95 ^ 4 * 1000 ^ 60 := by
      exact_mod_cast (by decide : 780000 * 792 ^ 60 * 100 ^ 4 ≤ 95 ^ 4 * 1000 ^ 60)
    linarith [show (95 / 100 : ℝ) ^ 4 = 95 ^ 4 / 100 ^ 4 by norm_num]
  have h792 : (792 / 1000 : ℝ) ^ 60 = ((792 : ℕ) : ℝ) ^ 60 / ((1000 : ℕ) : ℝ) ^ 60 := by
    rw [div_pow]; norm_num
  refine ⟨?_, ?_⟩
  · refine lower_tail_pos_interval (1 / 4) (1 / 4) (307 / 100) (1 / 4) hd hr1 hr
      (le_refl _) (le_refl _) (le_refl _) (by norm_num) (by norm_num)
      (by rw [show 2 * (1 / 4 : ℝ) / (1 - 1 / 4) = 2 / 3 by norm_num]; exact le_of_lt he23)
      (by norm_num) ?_
    rw [show 2 * (1 / 4 : ℝ) / (1 - 1 / 4) = 2 / 3 by norm_num, h792]
    have hpref : ((1 / (20 * (1 / 4 : ℝ))) * ((1 - 1 / 4) / (21 / 20)) * 70 * (2719 / 1000) * (102 / 100)) ^ 4 *
        ((2 / 3) * (1 + 2 / 3)) ^ 2 ≤ 780000 := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_right hpref (by positivity)) (by rw [← mul_div_assoc]; exact h780)
  · refine lower_tail_pos_interval (4 / 15) (27 / 100) (324 / 100) cStar hd hr1 hr
      (by norm_num) (le_of_lt hcs_lo) (le_of_lt hcs_hi) (le_refl _) (by norm_num)
      (by rw [show 2 * (4 / 15 : ℝ) / (1 - 4 / 15) = 8 / 11 by norm_num]; exact le_of_lt he811)
      (by norm_num) ?_
    rw [show 2 * (4 / 15 : ℝ) / (1 - 4 / 15) = 8 / 11 by norm_num, h792]
    have hpref : ((1 / (20 * (27 / 100 : ℝ))) * ((1 - 4 / 15) / (21 / 20)) * 70 * (2719 / 1000) * (102 / 100)) ^ 4 *
        ((8 / 11) * (1 + 8 / 11)) ^ 2 ≤ 780000 := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_right hpref (by positivity)) (by rw [← mul_div_assoc]; exact h780)

end Permutahedra132213.LowerTailAndBook
