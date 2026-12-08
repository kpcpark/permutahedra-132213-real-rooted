import Permutahedra132213.PermutahedraSingleRepairBase

/-!
# Disproof of the Section 10 Single-Repair Route — Elementary Analytic Tails (`d ≥ 305`, `d ≥ 1820`)

Imports `PermutahedraSingleRepairBase` (harmonic/elementary-symmetric expansion, difference ODE,
general `a_{d,j}` asymptotic, odd-index negativity, and general finite-cone exclusion) and proves
the remaining quantitative clauses of `MainTheorem2Statement` for `arXiv:2609.06096v2` (de Castro,
flat `v2` numbering):
1. Elementary analytic tails `a_{d,1} < 0` for `d ≥ 305` (`d₁ = 305`) and `a_{d,3} < 0` for
   `d ≥ 1820` (`d₃ = 1820`) via exact MVT antiderivative telescoping (`F₁, F₂, F₃`) and 6-prime
   rational logarithm enclosures (`2, 3, 5, 7, 11, 13`).
*(The `SHIFT = 64` finite `rfl` certificate on `1 ≤ d ≤ 1819` and top-level bundle
`mainTheorem2_proved : MainTheorem2Statement` follow in `PermutahedraSingleRepairDisproof.lean`.)*
-/

namespace Permutahedra132213.SingleRepairDisproof

open Finset Polynomial Permutahedra132213.FiniteCert
  Permutahedra132213.RepairCone

/-! ### 3. Elementary Analytic Tails: `d₁ = 305` (`j = 1`) and `d₃ = 1820` (`j = 3`) -/

private lemma hasDerivAt_mono_le {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (f t) t) (hf : MonotoneOn f (Set.Icc a b)) :
    (b - a) * f a ≤ F b - F a ∧ F b - F a ≤ (b - a) * f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn F (Set.Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f hlt hcont
      (fun t ht => hF t (Set.Ioo_subset_Icc_self ht))
    have hEq : F b - F a = (b - a) * f c := by
      rw [eq_div_iff (by linarith : b - a ≠ 0)] at hslope; linarith
    rw [hEq]
    have hci : c ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hc
    exact ⟨mul_le_mul_of_nonneg_left (hf (Set.left_mem_Icc.2 hab) hci hc.1.le) (by linarith),
           mul_le_mul_of_nonneg_left (hf hci (Set.right_mem_Icc.2 hab) hc.2.le) (by linarith)⟩

private lemma sum_le_antideriv {F f : ℝ → ℝ} {a M : ℕ} (ha : a ≤ M)
    (hF : ∀ t : ℝ, (a : ℝ) ≤ t → HasDerivAt F (f t) t)
    (hf : ∀ x y : ℝ, (a : ℝ) ≤ x → x ≤ y → f x ≤ f y) :
    ∑ m ∈ Icc a M, f (m : ℝ) ≤ F (M : ℝ) - F (a : ℝ) + f (M : ℝ) := by
  induction M with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ k ih =>
    rcases eq_or_lt_of_le ha with rfl | hlt
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hstep := (hasDerivAt_mono_le (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
        (by push_cast; linarith)
        (fun t ht => hF t (le_trans (by exact_mod_cast (show a ≤ k by omega)) ht.1))
        (fun x hx y hy hxy => hf x y (le_trans (by exact_mod_cast (show a ≤ k by omega)) hx.1) hxy)).1
      push_cast at hstep ⊢; linarith [ih (by omega)]

private lemma antideriv_le_sum {F f : ℝ → ℝ} {a M : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ M)
    (hF : ∀ t : ℝ, ((a - 1 : ℕ) : ℝ) ≤ t → HasDerivAt F (f t) t)
    (hf : ∀ x y : ℝ, ((a - 1 : ℕ) : ℝ) ≤ x → x ≤ y → f x ≤ f y) :
    F (M : ℝ) - F ((a - 1 : ℕ) : ℝ) ≤ ∑ m ∈ Icc a M, f (m : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top ha]
    have hstep := (hasDerivAt_mono_le (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
      (by push_cast; linarith)
      (fun t ht => hF t (le_trans (by exact_mod_cast (show a - 1 ≤ k by omega)) ht.1))
      (fun x hx y hy hxy => hf x y (le_trans (by exact_mod_cast (show a - 1 ≤ k by omega)) hx.1) hxy)).2
    push_cast at hstep ⊢
    rcases eq_or_lt_of_le ha with rfl | hlt
    · simp only [Nat.add_sub_cancel]
      have hem : Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hem, sum_empty, zero_add]; linarith
    · linarith [ih (by omega)]

private lemma log1p_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  have hd_lo : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun u => Real.log (1 + u) - u + u ^ 2 / 2) (t ^ 2 / (1 + t)) t := by
    intro t ht; have hpos : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log hpos.ne'
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
    have h12 := (h1.sub (hasDerivAt_id t)).add h2
    have heq : (1 / (1 + t) - 1 + t) = t ^ 2 / (1 + t) := by field_simp [hpos.ne']; ring
    rw [heq] at h12; exact h12
  have hd_hi : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun u => u - u ^ 2 / 2 + u ^ 3 / 3 - Real.log (1 + u)) (t ^ 3 / (1 + t)) t := by
    intro t ht; have hpos : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log hpos.ne'
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
    have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).div_const 3) using 1; ring
    have h123 := (((hasDerivAt_id t).sub h2).add h3).sub h1
    have heq : (1 - t + t ^ 2 - 1 / (1 + t)) = t ^ 3 / (1 + t) := by field_simp [hpos.ne']; ring
    rw [heq] at h123; exact h123
  constructor
  · have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hd_lo t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd_lo t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hti := interior_subset ht
        rw [(hd_lo t hti).deriv]
        exact div_nonneg (sq_nonneg t) (by linarith [hti.1]))
    have h0 := hm (Set.left_mem_Icc.2 hx) (Set.right_mem_Icc.2 hx) hx
    simp only [add_zero, Real.log_one] at h0; linarith
  · have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hd_hi t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd_hi t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hti := interior_subset ht
        rw [(hd_hi t hti).deriv]
        exact div_nonneg (pow_nonneg hti.1 3) (by linarith [hti.1]))
    have h0 := hm (Set.left_mem_Icc.2 hx) (Set.right_mem_Icc.2 hx) hx
    simp only [add_zero, Real.log_one] at h0; linarith

private lemma prime_log_bounds :
    ((693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 693148 / 1000000) ∧
    ((10983 / 10000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 109865 / 100000) ∧
    ((16092 / 10000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 160946 / 100000) ∧
    ((19457 / 10000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 19460 / 10000) ∧
    ((23976 / 10000 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 23980 / 10000) ∧
    ((25647 / 10000 : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ 25650 / 10000) := by
  have hl2 : (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 693148 / 1000000 :=
    ⟨lt_trans (by norm_num) Real.log_two_gt_d9, lt_trans Real.log_two_lt_d9 (by norm_num)⟩
  have hsq : ∀ (p q : ℝ), 0 < p → 0 < q →
      2 * Real.log p = Real.log q + Real.log (1 + (p ^ 2 - q) / q) := fun p q hp hq => by
    rw [← Real.log_mul hq.ne' (by
      rw [show 1 + (p ^ 2 - q) / q = p ^ 2 / q by field_simp [hq.ne']; ring]; positivity),
      show q * (1 + (p ^ 2 - q) / q) = p ^ 2 by field_simp [hq.ne']; ring, Real.log_pow]; ring
  have hl3t : (109831 / 100000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 109865 / 100000 := by
    have he := hsq 3 8 (by norm_num) (by norm_num)
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at he
    have hb := log1p_bounds (show (0 : ℝ) ≤ (3 ^ 2 - 8) / 8 by norm_num)
    norm_num at hb he ⊢; constructor <;> linarith
  have hl3 : (10983 / 10000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 109865 / 100000 :=
    ⟨by linarith [hl3t.1], hl3t.2⟩
  have hl5 : (16092 / 10000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 160946 / 100000 := by
    have he := hsq 5 24 (by norm_num) (by norm_num)
    rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow] at he
    have hb := log1p_bounds (show (0 : ℝ) ≤ (5 ^ 2 - 24) / 24 by norm_num)
    norm_num at hb he ⊢; constructor <;> linarith
  have hl7t : (194575 / 100000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 194594 / 100000 := by
    have he := hsq 7 48 (by norm_num) (by norm_num)
    rw [show (48 : ℝ) = 2 ^ 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow] at he
    have hb := log1p_bounds (show (0 : ℝ) ≤ (7 ^ 2 - 48) / 48 by norm_num)
    norm_num at hb he ⊢; constructor <;> linarith
  have hl7 : (19457 / 10000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 19460 / 10000 :=
    ⟨by linarith [hl7t.1], by linarith [hl7t.2]⟩
  have hl11 : (23976 / 10000 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 23980 / 10000 := by
    have he := hsq 11 120 (by norm_num) (by norm_num)
    rw [show (120 : ℝ) = 2 ^ 3 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at he
    have hb := log1p_bounds (show (0 : ℝ) ≤ (11 ^ 2 - 120) / 120 by norm_num)
    norm_num at hb he ⊢; constructor <;> linarith
  have hl13 : (25647 / 10000 : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ 25650 / 10000 := by
    have he := hsq 13 168 (by norm_num) (by norm_num)
    rw [show (168 : ℝ) = 2 ^ 3 * 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at he
    have hb := log1p_bounds (show (0 : ℝ) ≤ (13 ^ 2 - 168) / 168 by norm_num)
    norm_num at hb he ⊢; constructor <;> linarith [hl2.1, hl2.2, hl3t.1, hl3t.2, hl7t.1, hl7t.2]
  exact ⟨hl2, hl3, hl5, hl7, hl11, hl13⟩

lemma a_coeff_one_formula {d : ℕ} (_hd : 1 ≤ d) :
    a_coeff d 1 = 2 * C_coeff d 1 - ((d - 1 : ℕ) : ℚ) := by
  unfold a_coeff
  rw [show (range 2 : Finset ℕ) = {0, 1} by decide, sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp [C_coeff_zero_q]; ring

/-- **Elementary `j = 1` tail (`d₁ = 305`):** `a_{d,1} < 0` for all `d ≥ 305`. -/
theorem a_coeff_one_neg_ge_305 : ∀ d : ℕ, 305 ≤ d → a_coeff d 1 < 0 := by
  intro d hd
  have hlog305 : Real.log 305 ≤ 57206 / 10000 := by
    obtain ⟨hl2, hl3, hl5, _, _, _⟩ := prime_log_bounds
    rw [show (305 : ℝ) = 2 ^ 2 * 3 * 5 ^ 2 * (1 + 1 / 60) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    have h60 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 60 by norm_num)
    push_cast; linarith
  have hlog305_lo : (5 : ℝ) ≤ Real.log 305 := by
    have hl2 := prime_log_bounds.1.1
    have h1 : Real.log (2 ^ 8 : ℝ) ≤ Real.log 305 := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hgt : ∀ t : ℝ, 305 ≤ t → (1 + Real.log t) ^ 3 < t - 1 := by
    intro t ht
    have hder_h : ∀ u ∈ Set.Icc (305 : ℝ) t,
        HasDerivAt (fun x => (1 + Real.log x) ^ 2 / x)
          ((1 + Real.log u) * (1 - Real.log u) / u ^ 2) u := fun u hu => by
      have hup : 0 < u := by linarith [hu.1]
      have h1 : HasDerivAt (fun x => (1 + Real.log x) ^ 2)
          (2 * (1 + Real.log u) * u⁻¹) u := by
        have h := ((Real.hasDerivAt_log hup.ne').const_add 1).pow 2
        have heq : ((2 : ℕ) : ℝ) * (1 + Real.log u) ^ (2 - 1) * u⁻¹ =
            2 * (1 + Real.log u) * u⁻¹ := by push_cast; ring
        rw [heq] at h; exact h
      have hq := h1.div (hasDerivAt_id u) hup.ne'
      have heq : (2 * (1 + Real.log u) * u⁻¹ * u - (1 + Real.log u) ^ 2 * 1) / u ^ 2 =
          (1 + Real.log u) * (1 - Real.log u) / u ^ 2 := by field_simp [hup.ne']; ring
      change HasDerivAt (fun x => (1 + Real.log x) ^ 2 / x)
        ((2 * (1 + Real.log u) * u⁻¹ * u - (1 + Real.log u) ^ 2 * 1) / u ^ 2) u at hq
      rw [heq] at hq; exact hq
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 305 t)
      (fun u hu => (hder_h u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hder_h u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hui := interior_subset hu
        rw [(hder_h u hui).deriv]
        have hlu : 5 ≤ Real.log u := le_trans hlog305_lo (Real.log_le_log (by norm_num) hui.1)
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg u))
    have hder_f : ∀ u ∈ Set.Icc (305 : ℝ) t,
        HasDerivAt (fun x => x - 1 - (1 + Real.log x) ^ 3)
          (1 - 3 * ((1 + Real.log u) ^ 2 / u)) u := fun u hu => by
      have hup : 0 < u := by linarith [hu.1]
      have h1 : HasDerivAt (fun x => (1 + Real.log x) ^ 3)
          (3 * (1 + Real.log u) ^ 2 * u⁻¹) u := by
        have h := ((Real.hasDerivAt_log hup.ne').const_add 1).pow 3
        have heq : ((3 : ℕ) : ℝ) * (1 + Real.log u) ^ (3 - 1) * u⁻¹ =
            3 * (1 + Real.log u) ^ 2 * u⁻¹ := by push_cast; ring
        rw [heq] at h; exact h
      have hf := ((hasDerivAt_id u).sub_const 1).sub h1
      have heq : 1 - 3 * (1 + Real.log u) ^ 2 * u⁻¹ = 1 - 3 * ((1 + Real.log u) ^ 2 / u) := by
        field_simp [hup.ne']
      rw [heq] at hf; exact hf
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 305 t)
      (fun u hu => (hder_f u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hder_f u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hui := interior_subset hu
        rw [(hder_f u hui).deriv]
        have hle := hanti (Set.left_mem_Icc.2 ht) hui hui.1
        have h305 : 3 * ((1 + Real.log 305) ^ 2 / 305) ≤ 1 := by nlinarith
        linarith)
    have hval := hmono (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht) ht
    have hc3 : (1 + Real.log 305) ^ 3 ≤ (1 + 57206 / 10000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h0 : (0 : ℝ) < 305 - 1 - (1 + Real.log 305) ^ 3 := by norm_num at hc3; linarith
    linarith
  have hR : (a_coeff d 1 : ℝ) < 0 := by
    rw [a_coeff_one_formula (by omega), C_coeff_one_eq]; push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hp := Rat.cast_le (K := ℝ).2 (Psum_one_le_half_harm_cube d); push_cast at hp
    have hm : (harm 1 (d / 2 + 1) : ℝ) ≤ (harm 1 (d + 1) : ℝ) := by
      exact_mod_cast harm_mono 1 (Nat.add_le_add_right (Nat.div_le_self d 2) 1)
    have hcube := pow_le_pow_left₀ (by exact_mod_cast harm_nonneg 1 _)
      (harm_one_le_one_add_log (show 1 ≤ d by omega)) 3
    have hlt := hgt (d : ℝ) (by exact_mod_cast hd)
    nlinarith [show (0 : ℝ) ≤ (harm 1 (d + 1) : ℝ) ^ 2 by positivity]
  exact_mod_cast hR

private def sSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sSum f n + f (n + 1)

private lemma sSum_eq (f : ℕ → ℕ) : ∀ n, sSum f n = ∑ r ∈ Icc 1 n, f r
  | 0 => by simp [sSum]
  | n + 1 => by rw [sSum, sSum_eq f n, Finset.sum_Icc_succ_top (by omega)]

private lemma harm_le_of_ceil {p n cap : ℕ}
    (h : sSum (fun r => (1000000 + r ^ p - 1) / r ^ p) n ≤ cap) :
    (harm p (n + 1) : ℝ) ≤ (cap : ℝ) / 1000000 := by
  have hle : ∑ r ∈ Icc 1 n, ((r : ℝ) ^ p)⁻¹ ≤ (cap : ℝ) / 1000000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000), Finset.sum_mul]
    calc ∑ r ∈ Icc 1 n, ((r : ℝ) ^ p)⁻¹ * 1000000
        ≤ ∑ r ∈ Icc 1 n, (((1000000 + r ^ p - 1) / r ^ p : ℕ) : ℝ) := by
          apply sum_le_sum; intro r hr
          have hrp : 0 < r ^ p := pow_pos (mem_Icc.1 hr).1 p
          have hnat : 1000000 ≤ ((1000000 + r ^ p - 1) / r ^ p) * r ^ p := by
            have h1 := Nat.div_add_mod (1000000 + r ^ p - 1) (r ^ p)
            have h2 := Nat.mod_lt (1000000 + r ^ p - 1) hrp
            rw [mul_comm]; omega
          rw [inv_mul_eq_div, div_le_iff₀ (by exact_mod_cast hrp)]; exact_mod_cast hnat
      _ ≤ (cap : ℝ) := by rw [← Nat.cast_sum, ← sSum_eq]; exact_mod_cast h
  simpa [harm, show Ico 1 (n + 1) = Icc 1 n by rfl] using hle

private lemma harm_ge_of_floor {p n lb : ℕ} (h : lb ≤ sSum (fun r => 1000000 / r ^ p) n) :
    (lb : ℝ) / 1000000 ≤ (harm p (n + 1) : ℝ) := by
  have hge : (lb : ℝ) / 1000000 ≤ ∑ r ∈ Icc 1 n, ((r : ℝ) ^ p)⁻¹ := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000), Finset.sum_mul]
    calc (lb : ℝ) ≤ ∑ r ∈ Icc 1 n, ((1000000 / r ^ p : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, ← sSum_eq]; exact_mod_cast h
      _ ≤ ∑ r ∈ Icc 1 n, ((r : ℝ) ^ p)⁻¹ * 1000000 := by
          apply sum_le_sum; intro r hr
          have hrp : 0 < r ^ p := pow_pos (mem_Icc.1 hr).1 p
          rw [inv_mul_eq_div, le_div_iff₀ (by exact_mod_cast hrp)]
          exact_mod_cast Nat.div_mul_le_self 1000000 (r ^ p)
  simpa [harm, show Ico 1 (n + 1) = Icc 1 n by rfl] using hge

private lemma harm_one_univ_ub {m : ℕ} (hm : 1 ≤ m) :
    (harm 1 m : ℝ) ≤ 59 / 100 + Real.log (m : ℝ) := by
  have h64 : (harm 1 65 : ℝ) ≤ 4744000 / 1000000 := harm_le_of_ceil (by decide)
  have hl64 : 6 * (693147 / 1000000 : ℝ) < Real.log (64 : ℝ) := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; push_cast; linarith [prime_log_bounds.1.1]
  by_cases h : m ≤ 64
  · have hm1 := harm_one_sub_log_mono hm h; norm_num at hm1
    have h64' : (harm 1 64 : ℝ) ≤ (harm 1 65 : ℝ) := by exact_mod_cast harm_mono 1 (by omega)
    linarith
  · have hstep := harm_one_sub_le_log_div (a := 64) (b := m) (by omega) (by omega)
    rw [Real.log_div (by positivity) (by norm_num)] at hstep; norm_num at hstep
    have hmm : (harm 1 m : ℝ) ≤ (harm 1 (m + 1) : ℝ) := by exact_mod_cast harm_mono 1 (by omega)
    linarith

private lemma harm_one_succ_ge64_ub {m : ℕ} (hm : 64 ≤ m) :
    (harm 1 (m + 1) : ℝ) ≤ 59 / 100 + Real.log (m : ℝ) := by
  have h64 : (harm 1 65 : ℝ) ≤ 4744000 / 1000000 := harm_le_of_ceil (by decide)
  have hl64 : 6 * (693147 / 1000000 : ℝ) < Real.log (64 : ℝ) := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; push_cast; linarith [prime_log_bounds.1.1]
  have hstep := harm_one_sub_le_log_div (a := 64) (b := m) (by omega) hm
  rw [Real.log_div (by positivity) (by norm_num)] at hstep; norm_num at hstep; linarith

private lemma harm_one_ge32_lb {m : ℕ} (hm : 32 ≤ m) :
    56 / 100 + Real.log (m : ℝ) ≤ (harm 1 m : ℝ) := by
  have h32 : (4027200 / 1000000 : ℝ) ≤ (harm 1 32 : ℝ) := harm_ge_of_floor (by decide)
  have hl32 : Real.log (32 : ℝ) < 5 * (693148 / 1000000 : ℝ) := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; push_cast; linarith [prime_log_bounds.1.2]
  have hmono := harm_one_sub_log_mono (a := 32) (b := m) (by omega) hm; norm_num at hmono
  linarith

private lemma harm_two_three_consts :
    (∀ m, 9 ≤ m → (3 / 2 : ℝ) ≤ (harm 2 m : ℝ)) ∧
    (∀ m, (harm 2 m : ℝ) ≤ 33 / 20) ∧
    (∀ m, (harm 3 m : ℝ) ≤ 5 / 4) := by
  have h2_9 : (1527000 / 1000000 : ℝ) ≤ (harm 2 9 : ℝ) := harm_ge_of_floor (by decide)
  have h2_21 : (harm 2 21 : ℝ) ≤ 1597000 / 1000000 := harm_le_of_ceil (by decide)
  have h3_5 : (harm 3 5 : ℝ) ≤ 1178000 / 1000000 := harm_le_of_ceil (by decide)
  refine ⟨fun m hm => le_trans (by norm_num) (le_trans h2_9 (by exact_mod_cast harm_mono 2 hm)),
    fun m => ?_, fun m => ?_⟩
  · by_cases h : m ≤ 21
    · exact le_trans (by exact_mod_cast harm_mono 2 h) (le_trans h2_21 (by norm_num))
    · have hsp : (harm 2 m : ℝ) = (harm 2 21 : ℝ) + ∑ r ∈ Icc 21 (m - 1), ((r : ℝ) ^ 2)⁻¹ := by
        unfold harm; push_cast
        rw [show Ico 1 m = Ico 1 21 ∪ Icc 21 (m - 1) by ext x; simp; omega,
          sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
      have ht := sum_inv_sq_tail_le 20 (m - 1) (by omega); norm_num at ht; linarith
  · by_cases h : m ≤ 5
    · exact le_trans (by exact_mod_cast harm_mono 3 h) (le_trans h3_5 (by norm_num))
    · have hsp : (harm 3 m : ℝ) = (harm 3 5 : ℝ) + ∑ r ∈ Icc 5 (m - 1), ((r : ℝ) ^ 3)⁻¹ := by
        unfold harm; push_cast
        rw [show Ico 1 m = Ico 1 5 ∪ Icc 5 (m - 1) by ext x; simp; omega,
          sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
      have ht := sum_inv_cube_tail_le 4 (m - 1) (by omega); norm_num at ht; linarith

private lemma totient_two_mul_le (k : ℕ) : (2 * k).totient ≤ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [Nat.totient_eq_card_coprime]
    have hinj : Set.InjOn (fun x => x / 2)
        ((range (2 * k)).filter (fun x => (2 * k).Coprime x) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [mem_coe, mem_filter, mem_range] at hx hy
      have hxodd : x % 2 = 1 := by
        by_contra he
        have hdvd : 2 ∣ Nat.gcd (2 * k) x := Nat.dvd_gcd (dvd_mul_right 2 k) (Nat.dvd_of_mod_eq_zero (by omega))
        rw [hx.2.gcd_eq_one] at hdvd; exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
      have hyodd : y % 2 = 1 := by
        by_contra he
        have hdvd : 2 ∣ Nat.gcd (2 * k) y := Nat.dvd_gcd (dvd_mul_right 2 k) (Nat.dvd_of_mod_eq_zero (by omega))
        rw [hy.2.gcd_eq_one] at hdvd; exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
      dsimp only at hxy; omega
    have hmap : ((range (2 * k)).filter (fun x => (2 * k).Coprime x)).image (fun x => x / 2) ⊆
        range k := by
      intro z hz; simp only [mem_image, mem_filter, mem_range] at hz ⊢
      obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hz; omega
    calc ((range (2 * k)).filter (fun x => (2 * k).Coprime x)).card
        = (((range (2 * k)).filter (fun x => (2 * k).Coprime x)).image (fun x => x / 2)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range k).card := Finset.card_le_card hmap
      _ = k := Finset.card_range k

private lemma sum_totient_div_sq_tail {H : ℕ} (hH : 26 ≤ H) :
    ∑ h ∈ Icc 13 H, (h.totient : ℝ) / (h : ℝ) ^ 2 ≤
      ((harm 1 (H + 1) : ℝ) - (harm 1 13 : ℝ)) -
        (1 / 4 : ℝ) * ((harm 1 (H / 2 + 1) : ℝ) - (harm 1 7 : ℝ)) := by
  have hev_sub : (Icc 7 (H / 2)).image (fun k => 2 * k) ⊆ Icc 13 H := by
    intro x hx; simp only [mem_image, mem_Icc] at hx ⊢; obtain ⟨k, hk, rfl⟩ := hx; omega
  have h1 : ∀ h ∈ Icc 13 H, (h.totient : ℝ) / (h : ℝ) ^ 2 ≤
      (h : ℝ)⁻¹ - if h ∈ (Icc 7 (H / 2)).image (fun k => 2 * k) then (1 / 2 : ℝ) * (h : ℝ)⁻¹ else 0 := by
    intro h hh
    have hhp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by have := (mem_Icc.1 hh).1; omega)
    split_ifs with hev
    · simp only [mem_image, mem_Icc] at hev; obtain ⟨k, hk, rfl⟩ := hev
      have ht : ((2 * k).totient : ℝ) ≤ (k : ℝ) := by exact_mod_cast totient_two_mul_le k
      have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      push_cast; rw [div_le_iff₀ (by positivity)]; field_simp [hkp.ne']; linarith
    · rw [sub_zero, div_le_iff₀ (by positivity)]
      have ht : (h.totient : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.totient_le h
      field_simp [hhp.ne']; linarith
  calc _ ≤ ∑ h ∈ Icc 13 H, ((h : ℝ)⁻¹ -
          if h ∈ (Icc 7 (H / 2)).image (fun k => 2 * k) then (1 / 2 : ℝ) * (h : ℝ)⁻¹ else 0) :=
        sum_le_sum h1
    _ = (∑ h ∈ Icc 13 H, (h : ℝ)⁻¹) -
        ∑ h ∈ (Icc 7 (H / 2)).image (fun k : ℕ => 2 * k), (1 / 2 : ℝ) * (h : ℝ)⁻¹ := by
        rw [sum_sub_distrib, sum_ite_mem, inter_eq_right.2 hev_sub]
    _ = _ := by
        have hA : ∑ h ∈ Icc 13 H, (h : ℝ)⁻¹ = (harm 1 (H + 1) : ℝ) - (harm 1 13 : ℝ) := by
          unfold harm; push_cast
          rw [show Ico 1 (H + 1) = Ico 1 13 ∪ Icc 13 H by ext x; simp; omega,
            sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
          simp only [pow_one]; ring
        have hB : ∑ h ∈ (Icc 7 (H / 2)).image (fun k : ℕ => 2 * k), (1 / 2 : ℝ) * (h : ℝ)⁻¹ =
            (1 / 4 : ℝ) * ((harm 1 (H / 2 + 1) : ℝ) - (harm 1 7 : ℝ)) := by
          rw [sum_image (fun x _ y _ hxy => by dsimp only at hxy; omega : Set.InjOn (fun k : ℕ => 2 * k) _)]
          unfold harm; push_cast
          rw [show Ico 1 (H / 2 + 1) = Ico 1 7 ∪ Icc 7 (H / 2) by ext x; simp; omega,
            sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
          simp only [pow_one, add_sub_cancel_left, mul_sum]
          apply sum_congr rfl; intro k _; rw [mul_inv]; ring
        rw [hA, hB]

private lemma sum_totient_tail_34 (H : ℕ) :
    (∑ h ∈ Icc 11 H, (h.totient : ℝ) / (h : ℝ) ^ 3 ≤ 8 / 100) ∧
    (∑ h ∈ Icc 11 H, (h.totient : ℝ) / (h : ℝ) ^ 4 ≤ 35 / 10000) := by
  have hceil_phi : ∀ (p cap : ℕ),
      (∑ h ∈ Icc (11 : ℕ) 20, (1000000 * h.totient + h ^ p - 1) / h ^ p) ≤ cap →
      ∑ h ∈ Icc (11 : ℕ) 20, (h.totient : ℝ) / (h : ℝ) ^ p ≤ (cap : ℝ) / 1000000 := by
    intro p cap hle
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000), Finset.sum_mul]
    calc ∑ h ∈ Icc (11 : ℕ) 20, (h.totient : ℝ) / (h : ℝ) ^ p * 1000000
        ≤ ∑ h ∈ Icc (11 : ℕ) 20, (((1000000 * h.totient + h ^ p - 1) / h ^ p : ℕ) : ℝ) := by
          apply sum_le_sum; intro h hh
          have hhp : 0 < h ^ p := pow_pos (by have := (mem_Icc.1 hh).1; omega) p
          have hnat : 1000000 * h.totient ≤ ((1000000 * h.totient + h ^ p - 1) / h ^ p) * h ^ p := by
            have h1 := Nat.div_add_mod (1000000 * h.totient + h ^ p - 1) (h ^ p)
            have h2 := Nat.mod_lt (1000000 * h.totient + h ^ p - 1) hhp
            rw [Nat.mul_comm (h ^ p)] at h1; omega
          rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hhp), mul_comm]
          exact_mod_cast hnat
      _ ≤ (cap : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hle
  have h11_20_3 : ∑ h ∈ Icc (11 : ℕ) 20, (h.totient : ℝ) / (h : ℝ) ^ 3 ≤ 3 / 100 := by
    have := hceil_phi 3 30000 (by decide); norm_num at this ⊢; linarith
  have h11_20_4 : ∑ h ∈ Icc (11 : ℕ) 20, (h.totient : ℝ) / (h : ℝ) ^ 4 ≤ 22 / 10000 := by
    have := hceil_phi 4 2200 (by decide); norm_num at this ⊢; linarith
  constructor
  · by_cases hH : H ≤ 20
    · exact le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hH)
        fun _ _ _ => by positivity) (le_trans h11_20_3 (by norm_num))
    · rw [show Icc 11 H = Icc 11 20 ∪ Icc 21 H by ext x; simp; omega,
        sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
      have htl : ∑ h ∈ Icc 21 H, (h.totient : ℝ) / (h : ℝ) ^ 3 ≤ (20 : ℝ)⁻¹ :=
        le_trans (sum_le_sum fun h hh => by
          have hhp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by have := (mem_Icc.1 hh).1; omega)
          have ht : (h.totient : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.totient_le h
          rw [div_le_iff₀ (by positivity)]; field_simp [hhp.ne']; linarith)
          (sum_inv_sq_tail_le 20 H (by omega))
      linarith
  · by_cases hH : H ≤ 20
    · exact le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hH)
        fun _ _ _ => by positivity) (le_trans h11_20_4 (by norm_num))
    · rw [show Icc 11 H = Icc 11 20 ∪ Icc 21 H by ext x; simp; omega,
        sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
      have htl : ∑ h ∈ Icc 21 H, (h.totient : ℝ) / (h : ℝ) ^ 4 ≤ (2 * (20 : ℝ) ^ 2)⁻¹ :=
        le_trans (sum_le_sum fun h hh => by
          have hhp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by have := (mem_Icc.1 hh).1; omega)
          have ht : (h.totient : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.totient_le h
          rw [div_le_iff₀ (by positivity)]; field_simp [hhp.ne']; linarith)
          (sum_inv_cube_tail_le 20 H (by omega))
      norm_num at htl; linarith

private noncomputable def F1 (c t : ℝ) : ℝ := t ^ 2 / 2 * (c + Real.log t - 1 / 2)
private noncomputable def F2 (c t : ℝ) : ℝ := t * ((c + Real.log t) ^ 2 - 2 * (c + Real.log t) + 2)
private noncomputable def F3 (c t : ℝ) : ℝ :=
  t ^ 2 / 2 * ((c + Real.log t) ^ 3 - 3 / 2 * (c + Real.log t) ^ 2 + 3 / 2 * (c + Real.log t) - 3 / 4)

private lemma hasDerivAt_F123 (c t : ℝ) (ht : 0 < t) :
    HasDerivAt (F1 c) (t * (c + Real.log t)) t ∧
    HasDerivAt (F2 c) ((c + Real.log t) ^ 2) t ∧
    HasDerivAt (F3 c) (t * (c + Real.log t) ^ 3) t := by
  have hl := (Real.hasDerivAt_log ht.ne').const_add c
  have ht2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
    have h := (hasDerivAt_pow 2 t).div_const 2
    have heq : (2 : ℝ) * t ^ (2 - 1) / 2 = t := by ring
    simpa only [Nat.cast_ofNat, heq] using h
  refine ⟨?_, ?_, ?_⟩
  · have h := ht2.mul (hl.sub_const (1 / 2))
    have heq : t * (c + Real.log t - 1 / 2) + t ^ 2 / 2 * t⁻¹ = t * (c + Real.log t) := by
      field_simp [ht.ne']; ring
    rw [heq] at h; exact h
  · have hp := hl.pow 2
    have h2 : HasDerivAt (fun x => (c + Real.log x) ^ 2 - 2 * (c + Real.log x) + 2)
        (2 * (c + Real.log t) * t⁻¹ - 2 * t⁻¹) t := by
      have h := (hp.sub (hl.const_mul 2)).add_const 2
      have heq : ((2 : ℕ) : ℝ) * (c + Real.log t) ^ (2 - 1) * t⁻¹ - 2 * t⁻¹ =
          2 * (c + Real.log t) * t⁻¹ - 2 * t⁻¹ := by push_cast; ring
      rw [heq] at h; exact h
    have h := (hasDerivAt_id t).mul h2
    have heq : 1 * ((c + Real.log t) ^ 2 - 2 * (c + Real.log t) + 2) +
        t * (2 * (c + Real.log t) * t⁻¹ - 2 * t⁻¹) = (c + Real.log t) ^ 2 := by
      field_simp [ht.ne']; ring
    change HasDerivAt (F2 c) (1 * ((c + Real.log t) ^ 2 - 2 * (c + Real.log t) + 2) +
        t * (2 * (c + Real.log t) * t⁻¹ - 2 * t⁻¹)) t at h
    rw [heq] at h; exact h
  · have hp3 := hl.pow 3; have hp2 := hl.pow 2
    have h3 : HasDerivAt (fun x => (c + Real.log x) ^ 3 - 3 / 2 * (c + Real.log x) ^ 2 +
        3 / 2 * (c + Real.log x) - 3 / 4)
        (3 * (c + Real.log t) ^ 2 * t⁻¹ - 3 * (c + Real.log t) * t⁻¹ + 3 / 2 * t⁻¹) t := by
      have h := ((hp3.sub (hp2.const_mul (3 / 2))).add (hl.const_mul (3 / 2))).sub_const (3 / 4)
      have heq : ((3 : ℕ) : ℝ) * (c + Real.log t) ^ (3 - 1) * t⁻¹ -
          3 / 2 * (((2 : ℕ) : ℝ) * (c + Real.log t) ^ (2 - 1) * t⁻¹) + 3 / 2 * t⁻¹ =
          3 * (c + Real.log t) ^ 2 * t⁻¹ - 3 * (c + Real.log t) * t⁻¹ + 3 / 2 * t⁻¹ := by
        push_cast; ring
      rw [heq] at h; exact h
    have h := ht2.mul h3
    have heq : t * ((c + Real.log t) ^ 3 - 3 / 2 * (c + Real.log t) ^ 2 +
        3 / 2 * (c + Real.log t) - 3 / 4) +
        t ^ 2 / 2 * (3 * (c + Real.log t) ^ 2 * t⁻¹ - 3 * (c + Real.log t) * t⁻¹ + 3 / 2 * t⁻¹) =
        t * (c + Real.log t) ^ 3 := by field_simp [ht.ne']; ring
    rw [heq] at h; exact h

private def lLoQ : ℕ → ℚ
  | 1 => 0 | 2 => 6931/10000 | 3 => 10983/10000 | 4 => 13862/10000
  | 5 => 16092/10000 | 6 => 17914/10000 | 7 => 19457/10000 | 8 => 20793/10000
  | 9 => 21966/10000 | 10 => 23023/10000 | 11 => 23976/10000 | 12 => 24845/10000
  | 13 => 25647/10000 | _ => 0

private def lHiQ : ℕ → ℚ
  | 1 => 0 | 2 => 6932/10000 | 3 => 10987/10000 | 4 => 13864/10000
  | 5 => 16095/10000 | 6 => 17919/10000 | 7 => 19460/10000 | 8 => 20796/10000
  | 9 => 21974/10000 | 10 => 23027/10000 | 11 => 23980/10000 | 12 => 24851/10000
  | 13 => 25650/10000 | _ => 0

private lemma log_h_iv {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ 13) :
    (lLoQ h : ℝ) ≤ Real.log (h : ℝ) ∧ Real.log (h : ℝ) ≤ (lHiQ h : ℝ) := by
  obtain ⟨hl2, hl3, hl5, hl7, hl11, hl13⟩ := prime_log_bounds
  interval_cases h <;> simp only [lLoQ, lHiQ] <;> push_cast
  · simp
  · constructor <;> linarith
  · constructor <;> linarith
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; constructor <;> linarith
  · constructor <;> linarith
  · rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    constructor <;> linarith
  · constructor <;> linarith
  · rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; constructor <;> linarith
  · rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; constructor <;> linarith
  · rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    constructor <;> linarith
  · constructor <;> linarith
  · rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; constructor <;> linarith
  · constructor <;> linarith

private def phiSmall : ℕ → ℕ
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 2
  | 7 => 6 | 8 => 4 | 9 => 6 | 10 => 4 | 11 => 10 | 12 => 4 | _ => 0

private lemma totient_eq_phiSmall {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ 12) :
    h.totient = phiSmall h := by
  interval_cases h <;> decide

private lemma a3_hI12 : Icc (1 : ℕ) 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
private lemma a3_hI10 : Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide

private lemma a3_cA2 : ∑ h ∈ Icc (1 : ℕ) 12, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 2) ≤ 111112 / 100000 := by
  rw [a3_hI12]; norm_num [phiSmall]
private lemma a3_cA1 : ∑ h ∈ Icc (1 : ℕ) 12, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 2) *
    (2 * (59/100 - (lLoQ h : ℝ))) ≤ -52666 / 100000 := by
  rw [a3_hI12]; norm_num [phiSmall, lLoQ]
private lemma a3_cA0 : ∑ h ∈ Icc (1 : ℕ) 12, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 2) *
    (max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) - 3 / 2) ≤ -77837 / 100000 := by
  rw [a3_hI12]; norm_num [phiSmall, lLoQ, lHiQ]

private lemma a3_cb2 : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) * (1 + (h : ℝ) / 1800) ≤
    6552 / 10000 := by rw [a3_hI10]; norm_num [phiSmall]
private lemma a3_cb1 : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
    (2 * (1 + (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 2) ≤ -8938 / 10000 := by
  rw [a3_hI10]; norm_num [phiSmall, lLoQ]
private lemma a3_cb0 : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
    ((1 + (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
     2 * (59/100 - (lHiQ h : ℝ)) + 2 - 3 / 2 * (1 - 9 * (h : ℝ) / 1800)) ≤ 1791 / 10000 := by
  rw [a3_hI10]; norm_num [phiSmall, lLoQ, lHiQ]

private lemma a3_cc2 : (6539/10000 : ℝ) ≤
    ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) * (1 - (h : ℝ) / 1800) := by
  rw [a3_hI10]; norm_num [phiSmall]
private lemma a3_cc1 : (-9329/10000 : ℝ) ≤
    ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
      (2 * (1 - (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) - 2) := by
  rw [a3_hI10]; norm_num [phiSmall, lHiQ]
private lemma a3_cc0 : (-884/10000 : ℝ) ≤
    ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
      ((1 - (h : ℝ) / 1800) * (if (lHiQ h : ℝ) ≤ 56/100 then (56/100 - (lHiQ h : ℝ)) ^ 2
         else if 56/100 ≤ (lLoQ h : ℝ) then (56/100 - (lLoQ h : ℝ)) ^ 2 else 0) -
       2 * (56/100 - (lLoQ h : ℝ)) + 2 - 33/20 - 320 * (h : ℝ) / 1800) := by
  rw [a3_hI10]; norm_num [phiSmall, lLoQ, lHiQ]

private lemma a3_cp3 : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) * (1 + 2 * (h : ℝ) / 1800) ≤
    9244 / 100000 := by rw [a3_hI10]; norm_num [phiSmall]
private lemma a3_cp2 : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) *
    (3 * (1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 3/2) ≤ -998 / 1000000 := by
  rw [a3_hI10]; norm_num [phiSmall, lLoQ]
private lemma a3_cp1 : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) *
    (3 * (1 + 2 * (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
     3 * (59/100 - (lHiQ h : ℝ)) + 3/2 - 9/2 * (1 - 2 * (h : ℝ) / 1800)) ≤ -31876 / 100000 := by
  rw [a3_hI10]; norm_num [phiSmall, lLoQ, lHiQ]
private lemma a3_cp0 : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) *
    ((1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) ^ 3 -
     3/2 * (if (lHiQ h : ℝ) ≤ 59/100 then (59/100 - (lHiQ h : ℝ)) ^ 2
       else if 59/100 ≤ (lLoQ h : ℝ) then (59/100 - (lLoQ h : ℝ)) ^ 2 else 0) +
     3/2 * (59/100 - (lLoQ h : ℝ)) - 3/4 -
     9/2 * (1 - 2 * (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) + 9/4 +
     9 * (h : ℝ) ^ 2 * 1700 / (1800 * 1800) + 5/2 * (1 + (h : ℝ) / 1800)) ≤
    21255 / 100000 := by rw [a3_hI10]; norm_num [phiSmall, lLoQ, lHiQ]

set_option maxHeartbeats 600000 in
private lemma a3_C1P2_enclosures {d : ℕ} (hd : 1800 ≤ d) :
    let L := Real.log (d : ℝ)
    (C_coeff d 1 : ℝ) ≤ 375/1000 * L ^ 3 - 15367/10000 * L ^ 2 + 55405/10000 * L - 53161/10000 ∧
    (Psum 2 d : ℝ) ≤ (d : ℝ) * (6952/10000 * L ^ 2 - 10384/10000 * L + 3098/10000) ∧
    (d : ℝ) * (6539/10000 * L ^ 2 - 9329/10000 * L - 884/10000) ≤ (Psum 2 d : ℝ) := by
  intro L
  have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdR : (1800 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hL_ge7 : (7 : ℝ) ≤ L := by
    have hl2 := prime_log_bounds.1.1
    have hl3 := prime_log_bounds.2.1.1
    have h3 : Real.log (1536 : ℝ) ≤ L := Real.log_le_log (by norm_num) (by linarith)
    rw [show (1536 : ℝ) = 2 ^ 9 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow] at h3
    push_cast at h3; linarith
  have ⟨hh2_lb, hh2_ub, hh3_ub⟩ := harm_two_three_consts
  have ⟨hs3_r10, hs4_r10⟩ := sum_totient_tail_34 (d / 2)
  have hlog_dh : ∀ h : ℕ, 1 ≤ h → Real.log ((d : ℝ) / (h : ℝ)) = L - Real.log (h : ℝ) := fun h hh =>
    Real.log_div hdp.ne' (by exact_mod_cast (show h ≠ 0 by omega))
  have hM_le : ∀ h : ℕ, ((d / h : ℕ) : ℝ) ≤ (d : ℝ) / (h : ℝ) := fun _ => Nat.cast_div_le
  have hM_ge : ∀ h : ℕ, 1 ≤ h → (d : ℝ) / (h : ℝ) - 1 ≤ ((d / h : ℕ) : ℝ) := fun h hh => by
    have hhp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hnat : d < (d / h + 1) * h := by
      have h1 := Nat.div_add_mod d h; have h2 := Nat.mod_lt d hh; rw [Nat.mul_comm h] at h1; nlinarith
    rw [sub_le_iff_le_add, div_le_iff₀ hhp]; exact_mod_cast hnat.le
  -- (1) C_{d,1} upper bound
  have hC1 : (C_coeff d 1 : ℝ) ≤
      375/1000 * L ^ 3 - 15367/10000 * L ^ 2 + 55405/10000 * L - 53161/10000 := by
    rw [C_coeff_one_eq, Psum_eq_double (by omega : 1 ≤ 1)]; push_cast
    rw [show Icc 1 (d / 2) = Icc 1 12 ∪ Icc 13 (d / 2) by ext x; simp; omega,
      sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
    have hin_eq : ∀ h : ℕ,
        ∑ m ∈ Icc 2 (d / h), ((m : ℝ) ^ 1 / (m : ℝ) ^ 2) * (elemSym 1 m : ℝ) =
        ((harm 1 (d / h + 1) : ℝ) ^ 2 - (harm 2 (d / h + 1) : ℝ)) / 2 := fun h => by
      have hq : ∑ m ∈ Icc 2 (d / h), ((m : ℚ) ^ 1 / (m : ℚ) ^ 2) * elemSym 1 m =
          ((harm 1 (d / h + 1)) ^ 2 - harm 2 (d / h + 1)) / 2 := by
        rw [← sum_harm_div_eq, mul_div_cancel_left₀ _ (by norm_num)]
        apply sum_congr rfl; intro m hm
        rw [elemSym_one]; field_simp [Nat.cast_ne_zero.2 (show m ≠ 0 by have := (mem_Icc.1 hm).1; omega)]
      have hr := congrArg (Rat.cast (K := ℝ)) hq; push_cast at hr; exact hr
    have hhead : ∑ h ∈ Icc (1 : ℕ) 12, (h.totient : ℝ) / (h : ℝ) ^ 2 *
        ∑ m ∈ Icc (2 : ℕ) (d / h), ((m : ℝ) ^ 1 / (m : ℝ) ^ 2) * (elemSym 1 m : ℝ) ≤
        ∑ h ∈ Icc (1 : ℕ) 12, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 2) *
          (L ^ 2 + 2 * (59/100 - (lLoQ h : ℝ)) * L +
            (max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) - 3 / 2)) := by
      apply sum_le_sum; intro h hh; have hh' := mem_Icc.1 hh
      rw [totient_eq_phiSmall hh'.1 hh'.2, hin_eq]
      have hM64 : 64 ≤ d / h := (Nat.le_div_iff_mul_le hh'.1).2 (by nlinarith [hh'.2, hd])
      have hH := harm_one_succ_ge64_ub hM64
      have hlogM : Real.log ((d / h : ℕ) : ℝ) ≤ L - Real.log (h : ℝ) := by
        rw [← hlog_dh h hh'.1]
        exact Real.log_le_log (by exact_mod_cast (show 0 < d / h by omega)) (hM_le h)
      have ⟨hlo, hhi⟩ := log_h_iv hh'.1 (by omega)
      set sh : ℝ := 59 / 100 - Real.log (h : ℝ)
      have hsh_sq : sh ^ 2 ≤ max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) := by
        rcases le_total sh 0 with hsh | hsh
        · exact le_trans (by dsimp [sh] at hsh ⊢; nlinarith only [hsh, hhi]) (le_max_right _ _)
        · exact le_trans (by dsimp [sh] at hsh ⊢; nlinarith only [hsh, hlo]) (le_max_left _ _)
      have hHsq := pow_le_pow_left₀ (by exact_mod_cast harm_nonneg 1 _)
        (show (harm 1 (d / h + 1) : ℝ) ≤ L + sh by dsimp [sh]; linarith) 2
      have hh2 := hh2_lb (d / h + 1) (by omega)
      have hsub : ((harm 1 (d / h + 1) : ℝ) ^ 2 - (harm 2 (d / h + 1) : ℝ)) / 2 ≤
          (L ^ 2 + 2 * (59/100 - (lLoQ h : ℝ)) * L +
            (max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) - 3 / 2)) / 2 := by
        have : sh ≤ 59/100 - (lLoQ h : ℝ) := by dsimp [sh]; linarith
        nlinarith [hL_ge7]
      calc _ ≤ (phiSmall h : ℝ) / (h : ℝ) ^ 2 * _ := mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = _ := by ring
    have htail : ∑ h ∈ Icc 13 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 2 *
        ∑ m ∈ Icc 2 (d / h), ((m : ℝ) ^ 1 / (m : ℝ) ^ 2) * (elemSym 1 m : ℝ) ≤
        ((3 / 4 : ℝ) * L - (3 * 6931/10000 + 10983/10000) +
          (1 / 4 : ℝ) * (2 * 6932/10000 + 19460/10000)) *
          ((L + (59/100 + 13/1800 - 25647/10000)) ^ 2 / 2) := by
      have hs2 : ∑ h ∈ Icc 13 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 2 ≤
          (3 / 4 : ℝ) * L - (3 * 6931/10000 + 10983/10000) +
            (1 / 4 : ℝ) * (2 * 6932/10000 + 19460/10000) := by
        have ht := sum_totient_div_sq_tail (H := d / 2) (by omega)
        have hu := harm_one_sub_le_log_div (a := 12) (b := d / 2) (by omega) (by omega)
        have hl := harm_one_sub_ge_log_div (a := 6) (b := d / 2 / 2) (by omega) (by omega)
        norm_num at hu hl
        have h1 : Real.log (((d / 2 : ℕ) : ℝ) / 12) ≤ L - Real.log 24 := by
          rw [← Real.log_div hdp.ne' (by norm_num)]
          exact Real.log_le_log (div_pos (by exact_mod_cast (show 0 < d / 2 by omega)) (by norm_num))
            (by have := hM_le 2; push_cast at this; linarith)
        have h2 : L - Real.log 28 ≤ Real.log ((((d / 2 / 2) + 1 : ℕ) : ℝ) / 7) := by
          rw [← Real.log_div hdp.ne' (by norm_num)]
          refine Real.log_le_log (by positivity) ?_
          have hR : (d : ℝ) ≤ 4 * ((d / 2 / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (show d ≤ 4 * (d / 2 / 2 + 1) by omega)
          linarith
        obtain ⟨hl2, hl3, _, hl7, _, _⟩ := prime_log_bounds
        have hl24 : 3 * (6931/10000 : ℝ) + 10983/10000 ≤ Real.log 24 := by
          rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]; push_cast; linarith
        have hl28 : Real.log 28 ≤ 2 * (6932/10000 : ℝ) + 19460/10000 := by
          rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]; push_cast; linarith
        push_cast at h2
        linarith
      have hu13 : ∀ h ∈ Icc 13 (d / 2),
          ∑ m ∈ Icc 2 (d / h), ((m : ℝ) ^ 1 / (m : ℝ) ^ 2) * (elemSym 1 m : ℝ) ≤
            (L + (59/100 + 13/1800 - 25647/10000)) ^ 2 / 2 := fun h hh => by
        rw [hin_eq]; have hh' := mem_Icc.1 hh
        have hm1 : 1 ≤ d / h := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        have hH1 : (harm 1 (d / h + 1) : ℝ) = (harm 1 (d / h) : ℝ) + ((d / h : ℕ) : ℝ)⁻¹ := by
          rw [harm_succ 1 hm1]; push_cast; ring
        have hHu := harm_one_univ_ub hm1
        have hmono_lt : Real.log ((d / h : ℕ) : ℝ) + ((d / h : ℕ) : ℝ)⁻¹ ≤
            Real.log ((d : ℝ) / 13) + 13 / (d : ℝ) := by
          have ha : (1 : ℝ) ≤ ((d / h : ℕ) : ℝ) := by exact_mod_cast hm1
          have hab : ((d / h : ℕ) : ℝ) ≤ (d : ℝ) / 13 :=
            le_trans (hM_le h) (div_le_div_of_nonneg_left hdp.le (by norm_num) (by exact_mod_cast hh'.1))
          have hder : ∀ u ∈ Set.Icc (1 : ℝ) ((d : ℝ) / 13),
              HasDerivAt (fun x => Real.log x + x⁻¹) ((u - 1) / u ^ 2) u := fun u hu => by
            have hup : 0 < u := by linarith [hu.1]
            have hdr := (Real.hasDerivAt_log hup.ne').add (hasDerivAt_inv hup.ne')
            have heq : u⁻¹ + -(u ^ 2)⁻¹ = (u - 1) / u ^ 2 := by field_simp [hup.ne']; ring
            rw [heq] at hdr; exact hdr
          have hm := monotoneOn_of_deriv_nonneg (convex_Icc 1 ((d : ℝ) / 13))
            (fun u hu => (hder u hu).continuousAt.continuousWithinAt)
            (fun u hu => (hder u (interior_subset hu)).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              have hui := interior_subset hu; rw [(hder u hui).deriv]
              exact div_nonneg (by linarith [hui.1]) (sq_nonneg u))
          simpa [inv_div] using hm ⟨ha, hab⟩ ⟨by linarith, le_refl _⟩ hab
        have hl13 := (log_h_iv (h := 13) (by decide) (by decide)).1
        simp only [lLoQ] at hl13; push_cast at hl13
        have hinv : 13 / (d : ℝ) ≤ 13 / 1800 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdR
        have hHbd : (harm 1 (d / h + 1) : ℝ) ≤ L + (59/100 + 13/1800 - 25647/10000) := by
          have hl13' := hlog_dh 13 (by decide); norm_num at hl13'; rw [hl13'] at hmono_lt; linarith
        have hsq := pow_le_pow_left₀ (by exact_mod_cast harm_nonneg 1 _) hHbd 2
        linarith [show (0 : ℝ) ≤ (harm 2 (d / h + 1) : ℝ) by exact_mod_cast harm_nonneg 2 _]
      calc _ ≤ ∑ h ∈ Icc 13 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 2 *
            ((L + (59/100 + 13/1800 - 25647/10000)) ^ 2 / 2) :=
            sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hu13 h hh) (by positivity)
        _ = (∑ h ∈ Icc 13 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 2) * _ := by rw [← sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hs2 (by positivity)
    have hA2 := a3_cA2
    have hA1 := a3_cA1
    have hA0 := a3_cA0
    have hhead_exp : ∑ h ∈ Icc (1 : ℕ) 12, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 2) *
        (L ^ 2 + 2 * (59/100 - (lLoQ h : ℝ)) * L +
          (max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) - 3 / 2)) =
        (∑ h ∈ Icc (1 : ℕ) 12, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 2)) * L ^ 2 +
        (∑ h ∈ Icc (1 : ℕ) 12, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 2) * (2 * (59/100 - (lLoQ h : ℝ)))) * L +
        ∑ h ∈ Icc (1 : ℕ) 12, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 2) *
          (max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) - 3 / 2) := by
      simp_rw [sum_mul, ← sum_add_distrib]; apply sum_congr rfl; intro h _; ring
    rw [hhead_exp] at hhead
    have htail_exp : ((3 / 4 : ℝ) * L - (3 * 6931/10000 + 10983/10000) +
        (1 / 4 : ℝ) * (2 * 6932/10000 + 19460/10000)) *
        ((L + (59/100 + 13/1800 - 25647/10000)) ^ 2 / 2) ≤
        375/1000 * L ^ 3 - 264785/100000 * L ^ 2 + 60644/10000 * L - 453774/100000 := by
      have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
      have hL3 : 0 ≤ L ^ 3 := pow_nonneg (by linarith) 3
      have hring : ((3 / 4 : ℝ) * L - (3 * 6931/10000 + 10983/10000) +
          (1 / 4 : ℝ) * (2 * 6932/10000 + 19460/10000)) *
          ((L + (59/100 + 13/1800 - 25647/10000)) ^ 2 / 2) =
          375/1000 * L ^ 3 +
          ((3/4 * (59/100 + 13/1800 - 25647/10000) + (-(3 * 6931/10000 + 10983/10000) +
            1/4 * (2 * 6932/10000 + 19460/10000)) / 2)) * L ^ 2 +
          ((3/8 * (59/100 + 13/1800 - 25647/10000) ^ 2 + (-(3 * 6931/10000 + 10983/10000) +
            1/4 * (2 * 6932/10000 + 19460/10000)) * (59/100 + 13/1800 - 25647/10000))) * L +
          (-(3 * 6931/10000 + 10983/10000) + 1/4 * (2 * 6932/10000 + 19460/10000)) *
            (59/100 + 13/1800 - 25647/10000) ^ 2 / 2 := by ring
      rw [hring]; nlinarith only [hL2, hL_ge7]
    have hA2L := mul_le_mul_of_nonneg_right hA2 (sq_nonneg L)
    have hA1L := mul_le_mul_of_nonneg_right hA1 (by linarith only [hL_ge7] : 0 ≤ L)
    linarith only [hhead, htail, htail_exp, hA2L, hA1L, hA0, hL_ge7, sq_nonneg L]
  -- Helper monotonicity for F1, F2, F3
  have hP2_sum_eq : (Psum 2 d : ℝ) = ∑ h ∈ Icc 1 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 2 *
      ∑ m ∈ Icc 2 (d / h), (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) := by
    rw [Psum_eq_double (by omega : 1 ≤ 2)]; push_cast
    apply sum_congr rfl; intro h _; congr 1; apply sum_congr rfl; intro m hm
    have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (mem_Icc.1 hm).1; omega)
    rw [div_self (pow_ne_zero 2 hmne), one_mul, elemSym_two]; push_cast; ring
  have hF2_mono : ∀ c : ℝ, 0 ≤ c → ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      (c + Real.log x) ^ 2 ≤ (c + Real.log y) ^ 2 := fun c hc x y hx hxy =>
    pow_le_pow_left₀ (add_nonneg hc (Real.log_nonneg hx))
      (add_le_add le_rfl (Real.log_le_log (by linarith) hxy)) 2
  have hF1_mono : ∀ c : ℝ, 0 ≤ c → ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      x * (c + Real.log x) ≤ y * (c + Real.log y) := fun c hc x y hx hxy =>
    mul_le_mul hxy (add_le_add le_rfl (Real.log_le_log (by linarith) hxy))
      (add_nonneg hc (Real.log_nonneg hx)) (by linarith)
  have hF3_mono : ∀ c : ℝ, 0 ≤ c → ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      x * (c + Real.log x) ^ 3 ≤ y * (c + Real.log y) ^ 3 := fun c hc x y hx hxy =>
    mul_le_mul hxy (pow_le_pow_left₀ (add_nonneg hc (Real.log_nonneg hx))
      (add_le_add le_rfl (Real.log_le_log (by linarith) hxy)) 3)
      (pow_nonneg (add_nonneg hc (Real.log_nonneg hx)) 3) (by linarith)
  -- (2) Psum 2 upper bound
  have hP2u : (Psum 2 d : ℝ) ≤ (d : ℝ) * (6952/10000 * L ^ 2 - 10384/10000 * L + 3098/10000) := by
    rw [hP2_sum_eq, show Icc 1 (d / 2) = Icc 1 10 ∪ Icc 11 (d / 2) by ext x; simp; omega,
      sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
    have hhead : ∑ h ∈ Icc (1 : ℕ) 10, (h.totient : ℝ) / (h : ℝ) ^ 2 *
        ∑ m ∈ Icc (2 : ℕ) (d / h), (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) ≤
        (d : ℝ) * ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
          ((1 + (h : ℝ) / 1800) * L ^ 2 +
           (2 * (1 + (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 2) * L +
           ((1 + (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
            2 * (59/100 - (lHiQ h : ℝ)) + 2 - 3 / 2 * (1 - 9 * (h : ℝ) / 1800))) := by
      rw [mul_sum]; apply sum_le_sum; intro h hh; have hh' := mem_Icc.1 hh
      rw [totient_eq_phiSmall hh'.1 (by omega)]
      have hhp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh'.1
      set M := d / h
      have hM9 : 9 ≤ M := (Nat.le_div_iff_mul_le hh'.1).2 (by nlinarith [hh'.2, hd])
      have hsq_sum : ∑ m ∈ Icc 2 M, (harm 1 m : ℝ) ^ 2 ≤
          F2 (59/100) ((d : ℝ) / (h : ℝ)) + (59/100 + L - Real.log (h : ℝ)) ^ 2 := by
        have h1 : ∑ m ∈ Icc 2 M, (harm 1 m : ℝ) ^ 2 ≤
            ∑ m ∈ Icc 2 M, (59/100 + Real.log (m : ℝ)) ^ 2 := sum_le_sum fun m hm =>
          pow_le_pow_left₀ (by exact_mod_cast harm_nonneg 1 m)
            (harm_one_univ_ub (by have := (mem_Icc.1 hm).1; omega)) 2
        have h2 := sum_le_antideriv (F := F2 (59/100)) (f := fun x => (59/100 + Real.log x) ^ 2)
          (a := 2) (M := M) (by omega)
          (fun t ht => (hasDerivAt_F123 (59/100) t (by norm_num at ht; linarith)).2.1)
          (fun x y hx hxy => hF2_mono (59/100) (by norm_num) x y (by norm_num at hx; linarith) hxy)
        have hF2_2 : 0 ≤ F2 (59/100) 2 := by unfold F2; nlinarith [sq_nonneg (59/100 + Real.log 2 - 1)]
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
        have hF2_M := (hasDerivAt_mono_le (a := (M : ℝ)) (b := (d : ℝ) / (h : ℝ)) (hM_le h)
          (fun t ht => (hasDerivAt_F123 (59/100) t (by linarith [ht.1])).2.1)
          (fun x hx y hy hxy => hF2_mono (59/100) (by norm_num) x y (by linarith [hx.1]) hxy)).1
        have htop : (59/100 + Real.log (M : ℝ)) ^ 2 ≤ (59/100 + L - Real.log (h : ℝ)) ^ 2 := by
          rw [show 59/100 + L - Real.log (h : ℝ) = 59/100 + Real.log ((d : ℝ) / (h : ℝ)) by
            rw [hlog_dh h hh'.1]; ring]
          exact hF2_mono (59/100) (by norm_num) (M : ℝ) ((d : ℝ) / (h : ℝ)) hM1 (hM_le h)
        norm_num at h2
        nlinarith [mul_nonneg (sub_nonneg.2 (hM_le h)) (sq_nonneg (59/100 + Real.log (M : ℝ)))]
      have hh2_sum : (3 / 2 : ℝ) * ((d : ℝ) / (h : ℝ) - 9) ≤ ∑ m ∈ Icc 2 M, (harm 2 m : ℝ) := by
        calc (3 / 2 : ℝ) * ((d : ℝ) / (h : ℝ) - 9)
            ≤ (3 / 2 : ℝ) * ((M - 8 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; linarith [hM_ge h hh'.1]
          _ = ∑ _m ∈ Icc 9 M, (3 / 2 : ℝ) := by
              rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show M + 1 - 9 = M - 8 by omega, mul_comm]
          _ ≤ ∑ m ∈ Icc 9 M, (harm 2 m : ℝ) := sum_le_sum fun m hm => hh2_lb m (mem_Icc.1 hm).1
          _ ≤ ∑ m ∈ Icc 2 M, (harm 2 m : ℝ) :=
              sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by decide))
                fun m _ _ => by exact_mod_cast harm_nonneg 2 m
      have ⟨hlo, hhi⟩ := log_h_iv hh'.1 (by omega)
      set sh : ℝ := 59 / 100 - Real.log (h : ℝ)
      have hsh_sq : sh ^ 2 ≤ max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) := by
        rcases le_total sh 0 with hsh | hsh
        · exact le_trans (by dsimp [sh] at hsh ⊢; nlinarith only [hsh, hhi]) (le_max_right _ _)
        · exact le_trans (by dsimp [sh] at hsh ⊢; nlinarith only [hsh, hlo]) (le_max_left _ _)
      have hhd : (1 : ℝ) ≤ (d : ℝ) / (h : ℝ) * ((h : ℝ) / 1800) := by
        rw [show (d : ℝ) / (h : ℝ) * ((h : ℝ) / 1800) = (d : ℝ) / 1800 by field_simp [hhp.ne']]; linarith
      have hF2_eq : F2 (59/100) ((d : ℝ) / (h : ℝ)) =
          (d : ℝ) / (h : ℝ) * ((L + sh) ^ 2 - 2 * (L + sh) + 2) := by
        unfold F2; rw [hlog_dh h hh'.1]; dsimp [sh]; ring
      have hcomb : ∑ m ∈ Icc 2 M, (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) ≤
          (d : ℝ) / (2 * (h : ℝ)) *
            ((1 + (h : ℝ) / 1800) * L ^ 2 +
             (2 * (1 + (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 2) * L +
             ((1 + (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
              2 * (59/100 - (lHiQ h : ℝ)) + 2 - 3 / 2 * (1 - 9 * (h : ℝ) / 1800))) := by
        rw [← sum_div, sum_sub_distrib]
        have hstep1 : (∑ m ∈ Icc 2 M, (harm 1 m : ℝ) ^ 2) - (∑ m ∈ Icc 2 M, (harm 2 m : ℝ)) ≤
            (d : ℝ) / (h : ℝ) * ((1 + (h : ℝ) / 1800) * (L + sh) ^ 2 - 2 * (L + sh) + 2 -
              3 / 2 * (1 - 9 * (h : ℝ) / 1800)) := by
          have h1' := le_mul_of_one_le_left (sq_nonneg (L + sh)) hhd
          have h9' : (9 : ℝ) ≤ (d : ℝ) / (h : ℝ) * (9 * (h : ℝ) / 1800) := by
            rw [show (d : ℝ) / (h : ℝ) * (9 * (h : ℝ) / 1800) = 9 * ((d : ℝ) / 1800) by
              field_simp [hhp.ne']]; linarith only [hdR]
          rw [hF2_eq, show 59/100 + L - Real.log (h : ℝ) = L + sh by dsimp [sh]; ring] at hsq_sum
          linarith only [hsq_sum, hh2_sum, h1', h9']
        have hstep2 : (1 + (h : ℝ) / 1800) * (L + sh) ^ 2 - 2 * (L + sh) + 2 -
              3 / 2 * (1 - 9 * (h : ℝ) / 1800) ≤
            (1 + (h : ℝ) / 1800) * L ^ 2 +
            (2 * (1 + (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 2) * L +
            ((1 + (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
             2 * (59/100 - (lHiQ h : ℝ)) + 2 - 3 / 2 * (1 - 9 * (h : ℝ) / 1800)) := by
          have hfpos : 0 < 1 + (h : ℝ) / 1800 := by positivity
          have hsu : sh ≤ 59/100 - (lLoQ h : ℝ) := by dsimp [sh]; linarith only [hlo]
          have hsl : 59/100 - (lHiQ h : ℝ) ≤ sh := by dsimp [sh]; linarith only [hhi]
          have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsu (by linarith only [hL_ge7] : 0 ≤ 2 * L)) hfpos.le
          have hm2 := mul_le_mul_of_nonneg_left hsh_sq hfpos.le
          linarith only [hm1, hm2, hsl]
        have hmul := mul_le_mul_of_nonneg_left hstep2 (show 0 ≤ (d : ℝ) / (h : ℝ) by positivity)
        have hdiv_eq : (d : ℝ) / (2 * (h : ℝ)) = ((d : ℝ) / (h : ℝ)) / 2 := by ring
        rw [hdiv_eq]; linarith only [hstep1, hmul]
      calc _ ≤ (phiSmall h : ℝ) / (h : ℝ) ^ 2 * ((d : ℝ) / (2 * (h : ℝ)) * _) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = _ := by ring
    have htail : ∑ h ∈ Icc 11 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 2 *
        ∑ m ∈ Icc 2 (d / h), (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) ≤
        (d : ℝ) * ((8 / 100 : ℝ) / 2 * (L + (59/100 - 23976/10000)) ^ 2) := by
      have hl11 := (log_h_iv (h := 11) (by decide) (by decide)).1
      simp only [lLoQ] at hl11; push_cast at hl11
      have hterm : ∀ h ∈ Icc 11 (d / 2),
          ∑ m ∈ Icc 2 (d / h), (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) ≤
            ((d : ℝ) / (h : ℝ)) * ((L + (59/100 - 23976/10000)) ^ 2 / 2) := fun h hh => by
        have hh' := mem_Icc.1 hh
        have h1 : ∑ m ∈ Icc 2 (d / h), (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) ≤
            ∑ _m ∈ Icc 2 (d / h), ((L + (59/100 - 23976/10000)) ^ 2 / 2) := by
          apply sum_le_sum; intro m hm; have hm' := mem_Icc.1 hm
          have hmle : (m : ℝ) ≤ (d : ℝ) / 11 := le_trans (by exact_mod_cast hm'.2)
            (le_trans (hM_le h) (div_le_div_of_nonneg_left hdp.le (by norm_num) (by exact_mod_cast hh'.1)))
          have hlm : Real.log (m : ℝ) ≤ L - Real.log 11 := by
            have hl11' := hlog_dh 11 (by decide); norm_num at hl11'; rw [← hl11']
            exact Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) hmle
          have hsq := pow_le_pow_left₀ (by exact_mod_cast harm_nonneg 1 m)
            (show (harm 1 m : ℝ) ≤ L + (59/100 - 23976/10000) by
              linarith [harm_one_univ_ub (show 1 ≤ m by omega)]) 2
          linarith [show (0 : ℝ) ≤ (harm 2 m : ℝ) by exact_mod_cast harm_nonneg 2 m]
        rw [sum_const, nsmul_eq_mul] at h1
        have hc : ((Icc 2 (d / h)).card : ℝ) ≤ (d : ℝ) / (h : ℝ) :=
          le_trans (by exact_mod_cast (show (Icc 2 (d / h)).card ≤ d / h by
            rw [Nat.card_Icc]; generalize d / h = t; omega)) (hM_le h)
        exact le_trans h1 (mul_le_mul_of_nonneg_right hc (by positivity))
      calc _ ≤ ∑ h ∈ Icc 11 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 2 *
            (((d : ℝ) / (h : ℝ)) * ((L + (59/100 - 23976/10000)) ^ 2 / 2)) :=
            sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hterm h hh) (by positivity)
        _ = (d : ℝ) * ((∑ h ∈ Icc 11 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 3) *
            ((L + (59/100 - 23976/10000)) ^ 2 / 2)) := by
            rw [sum_mul, mul_sum]; apply sum_congr rfl; intro h _; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
            have := mul_le_mul_of_nonneg_right hs3_r10 (show 0 ≤ (L + (59/100 - 23976/10000)) ^ 2 / 2 by positivity)
            linarith) hdp.le
    have hb2 := a3_cb2
    have hb1 := a3_cb1
    have hb0 := a3_cb0
    have hexp : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
        ((1 + (h : ℝ) / 1800) * L ^ 2 +
         (2 * (1 + (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 2) * L +
         ((1 + (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
          2 * (59/100 - (lHiQ h : ℝ)) + 2 - 3 / 2 * (1 - 9 * (h : ℝ) / 1800))) ≤
        6552/10000 * L ^ 2 - 8938/10000 * L + 1791/10000 := by
      have hs : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
          ((1 + (h : ℝ) / 1800) * L ^ 2 +
           (2 * (1 + (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 2) * L +
           ((1 + (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
            2 * (59/100 - (lHiQ h : ℝ)) + 2 - 3 / 2 * (1 - 9 * (h : ℝ) / 1800))) =
          (∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) * (1 + (h : ℝ) / 1800)) * L ^ 2 +
          (∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
            (2 * (1 + (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 2)) * L +
          ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
            ((1 + (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
             2 * (59/100 - (lHiQ h : ℝ)) + 2 - 3 / 2 * (1 - 9 * (h : ℝ) / 1800)) := by
        simp_rw [sum_mul, ← sum_add_distrib]; apply sum_congr rfl; intro h _; ring
      rw [hs]
      have h2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg L)
      have h1 := mul_le_mul_of_nonneg_right hb1 (by linarith only [hL_ge7] : 0 ≤ L)
      linarith only [h2, h1, hb0]
    have hinner : 6552/10000 * L ^ 2 - 8938/10000 * L + 1791/10000 +
        (8 / 100 : ℝ) / 2 * (L + (59/100 - 23976/10000)) ^ 2 ≤
        6952/10000 * L ^ 2 - 10384/10000 * L + 3098/10000 := by nlinarith only [hL_ge7]
    linarith only [hhead, htail, mul_le_mul_of_nonneg_left hexp hdp.le,
      mul_le_mul_of_nonneg_left hinner hdp.le]
  -- (3) Psum 2 lower bound (h = 1..10)
  have hP2l : (d : ℝ) * (6539/10000 * L ^ 2 - 9329/10000 * L - 884/10000) ≤ (Psum 2 d : ℝ) := by
    rw [hP2_sum_eq]
    have hdrop : ∑ h ∈ Icc (1 : ℕ) 10, (h.totient : ℝ) / (h : ℝ) ^ 2 *
        ∑ m ∈ Icc (2 : ℕ) (d / h), (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) ≤
        ∑ h ∈ Icc (1 : ℕ) (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 2 *
        ∑ m ∈ Icc (2 : ℕ) (d / h), (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) fun h _ _ =>
        mul_nonneg (by positivity) (sum_nonneg fun m _ => by
          rw [show (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) = (elemSym 2 m : ℝ) by
            rw [elemSym_two]; push_cast; ring]
          exact_mod_cast elemSym_nonneg 2 m)
    have hf2_31 : F2 (56/100) 31 ≤ 320 := by
      unfold F2; obtain ⟨hl2, hl3, hl5, _, _, _⟩ := prime_log_bounds
      have hhi : Real.log (31 : ℝ) ≤ 5 * (693148 / 1000000 : ℝ) := by
        have h1 := Real.log_le_log (show (0 : ℝ) < 31 by norm_num) (show (31 : ℝ) ≤ 2 ^ 5 by norm_num)
        rw [Real.log_pow] at h1; push_cast at h1; linarith
      have hlo : (34 / 10 : ℝ) ≤ Real.log (31 : ℝ) := by
        have h1 := Real.log_le_log (show (0 : ℝ) < 2 * 3 * 5 by norm_num) (show (2 * 3 * 5 : ℝ) ≤ 31 by norm_num)
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at h1
        linarith
      nlinarith
    have hhead : (d : ℝ) * ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
        ((1 - (h : ℝ) / 1800) * L ^ 2 +
         (2 * (1 - (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) - 2) * L +
         ((1 - (h : ℝ) / 1800) * (if (lHiQ h : ℝ) ≤ 56/100 then (56/100 - (lHiQ h : ℝ)) ^ 2
            else if 56/100 ≤ (lLoQ h : ℝ) then (56/100 - (lLoQ h : ℝ)) ^ 2 else 0) -
          2 * (56/100 - (lLoQ h : ℝ)) + 2 - 33/20 - 320 * (h : ℝ) / 1800)) ≤
        ∑ h ∈ Icc (1 : ℕ) 10, (h.totient : ℝ) / (h : ℝ) ^ 2 *
          ∑ m ∈ Icc (2 : ℕ) (d / h), (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) := by
      rw [mul_sum]; apply sum_le_sum; intro h hh; have hh' := mem_Icc.1 hh
      rw [totient_eq_phiSmall hh'.1 (by omega)]
      have hhp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh'.1
      set M := d / h
      have hM32 : 32 ≤ M := (Nat.le_div_iff_mul_le hh'.1).2 (by nlinarith [hh'.2, hd])
      have hsub_nn : ∑ m ∈ Icc 32 M, (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) ≤
          ∑ m ∈ Icc 2 M, (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by decide)) fun m _ _ => by
          rw [show (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) = (elemSym 2 m : ℝ) by
            rw [elemSym_two]; push_cast; ring]
          exact_mod_cast elemSym_nonneg 2 m
      have hsq_lb : F2 (56/100) ((d : ℝ) / (h : ℝ)) - (56/100 + L - Real.log (h : ℝ)) ^ 2 - 320 ≤
          ∑ m ∈ Icc 32 M, (harm 1 m : ℝ) ^ 2 := by
        have h1 : ∑ m ∈ Icc 32 M, (56/100 + Real.log (m : ℝ)) ^ 2 ≤
            ∑ m ∈ Icc 32 M, (harm 1 m : ℝ) ^ 2 := sum_le_sum fun m hm =>
          pow_le_pow_left₀ (add_nonneg (by norm_num) (Real.log_nonneg (by
            exact_mod_cast (show 1 ≤ m by have := (mem_Icc.1 hm).1; omega))))
            (harm_one_ge32_lb (mem_Icc.1 hm).1) 2
        have h2 := antideriv_le_sum (F := F2 (56/100)) (f := fun x => (56/100 + Real.log x) ^ 2)
          (a := 32) (M := M) (by decide) hM32
          (fun t ht => (hasDerivAt_F123 (56/100) t (by norm_num at ht; linarith)).2.1)
          (fun x y hx hxy => hF2_mono (56/100) (by norm_num) x y (by norm_num at hx; linarith) hxy)
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
        have hgap := (hasDerivAt_mono_le (a := (M : ℝ)) (b := (d : ℝ) / (h : ℝ)) (hM_le h)
          (fun t ht => (hasDerivAt_F123 (56/100) t (by linarith [ht.1])).2.1)
          (fun x hx y hy hxy => hF2_mono (56/100) (by norm_num) x y (by linarith [hx.1]) hxy)).2
        rw [hlog_dh h hh'.1, show 56/100 + (L - Real.log (h : ℝ)) = 56/100 + L - Real.log (h : ℝ) by ring] at hgap
        norm_num at h2
        nlinarith [hM_ge h hh'.1, sq_nonneg (56/100 + L - Real.log (h : ℝ))]
      have hh2_s : ∑ m ∈ Icc 32 M, (harm 2 m : ℝ) ≤ (33 / 20 : ℝ) * ((d : ℝ) / (h : ℝ)) := by
        calc _ ≤ ∑ _m ∈ Icc 32 M, (33 / 20 : ℝ) := sum_le_sum fun m _ => hh2_ub m
          _ = ((Icc 32 M).card : ℝ) * (33 / 20 : ℝ) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ((d : ℝ) / (h : ℝ)) * (33 / 20 : ℝ) :=
              mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast (show (Icc 32 M).card ≤ M by
                rw [Nat.card_Icc]; omega)) (hM_le h)) (by norm_num)
          _ = _ := by ring
      have ⟨hlo, hhi⟩ := log_h_iv hh'.1 (by omega)
      set sh : ℝ := 56 / 100 - Real.log (h : ℝ)
      have hsh_sq : (if (lHiQ h : ℝ) ≤ 56/100 then (56/100 - (lHiQ h : ℝ)) ^ 2
            else if 56/100 ≤ (lLoQ h : ℝ) then (56/100 - (lLoQ h : ℝ)) ^ 2 else 0) ≤ sh ^ 2 := by
        split_ifs with hc1 hc2
        · dsimp [sh]; nlinarith only [hc1, hhi]
        · dsimp [sh]; nlinarith only [hc2, hlo]
        · exact sq_nonneg sh
      have hhd : (1 : ℝ) ≤ (d : ℝ) / (h : ℝ) * ((h : ℝ) / 1800) := by
        rw [show (d : ℝ) / (h : ℝ) * ((h : ℝ) / 1800) = (d : ℝ) / 1800 by field_simp [hhp.ne']]; linarith only [hdR]
      have hfpos : 0 < 1 - (h : ℝ) / 1800 := by
        have hh10 : (h : ℝ) ≤ 10 := by exact_mod_cast hh'.2
        linarith only [hh10]
      set qLo : ℝ :=
        (1 - (h : ℝ) / 1800) * L ^ 2 +
        (2 * (1 - (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) - 2) * L +
        ((1 - (h : ℝ) / 1800) * (if (lHiQ h : ℝ) ≤ 56/100 then (56/100 - (lHiQ h : ℝ)) ^ 2
           else if 56/100 ≤ (lLoQ h : ℝ) then (56/100 - (lLoQ h : ℝ)) ^ 2 else 0) -
         2 * (56/100 - (lLoQ h : ℝ)) + 2 - 33/20 - 320 * (h : ℝ) / 1800)
      have hcomb : (d : ℝ) / (2 * (h : ℝ)) * qLo ≤
          ∑ m ∈ Icc 32 M, (((harm 1 m : ℝ) ^ 2 - (harm 2 m : ℝ)) / 2) := by
        rw [← sum_div, sum_sub_distrib]
        have hF2_eq : F2 (56/100) ((d : ℝ) / (h : ℝ)) =
            (d : ℝ) / (h : ℝ) * ((L + sh) ^ 2 - 2 * (L + sh) + 2) := by
          unfold F2; rw [hlog_dh h hh'.1]; dsimp [sh]; ring
        rw [hF2_eq, show 56/100 + L - Real.log (h : ℝ) = L + sh by dsimp [sh]; ring] at hsq_lb
        have h1' := le_mul_of_one_le_left (sq_nonneg (L + sh)) hhd
        have h320' : (320 : ℝ) ≤ (d : ℝ) / (h : ℝ) * (320 * (h : ℝ) / 1800) := by
          rw [show (d : ℝ) / (h : ℝ) * (320 * (h : ℝ) / 1800) = 320 * ((d : ℝ) / 1800) by
            field_simp [hhp.ne']]; linarith only [hdR]
        have hstep2 : qLo ≤ (1 - (h : ℝ) / 1800) * (L + sh) ^ 2 - 2 * (L + sh) + 2 - 33/20 -
            320 * (h : ℝ) / 1800 := by
          have hsl : 56/100 - (lHiQ h : ℝ) ≤ sh := by dsimp [sh]; linarith only [hhi]
          have hsu : sh ≤ 56/100 - (lLoQ h : ℝ) := by dsimp [sh]; linarith only [hlo]
          have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsl (by linarith only [hL_ge7] : 0 ≤ 2 * L)) hfpos.le
          have hm2 := mul_le_mul_of_nonneg_left hsh_sq hfpos.le
          dsimp only [qLo]; linarith only [hm1, hm2, hsu]
        have hmul := mul_le_mul_of_nonneg_left hstep2 (show 0 ≤ (d : ℝ) / (h : ℝ) by positivity)
        have hdiv_eq : (d : ℝ) / (2 * (h : ℝ)) = ((d : ℝ) / (h : ℝ)) / 2 := by ring
        rw [hdiv_eq]; linarith only [hsq_lb, hh2_s, h1', h320', hmul]
      calc (d : ℝ) * ((phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) * qLo)
          = (phiSmall h : ℝ) / (h : ℝ) ^ 2 * ((d : ℝ) / (2 * (h : ℝ)) * qLo) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans hcomb hsub_nn) (by positivity)
    have hc2 := a3_cc2
    have hc1 := a3_cc1
    have hc0 := a3_cc0
    have hexp : 6539/10000 * L ^ 2 - 9329/10000 * L - 884/10000 ≤
        ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
          ((1 - (h : ℝ) / 1800) * L ^ 2 +
           (2 * (1 - (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) - 2) * L +
           ((1 - (h : ℝ) / 1800) * (if (lHiQ h : ℝ) ≤ 56/100 then (56/100 - (lHiQ h : ℝ)) ^ 2
              else if 56/100 ≤ (lLoQ h : ℝ) then (56/100 - (lLoQ h : ℝ)) ^ 2 else 0) -
            2 * (56/100 - (lLoQ h : ℝ)) + 2 - 33/20 - 320 * (h : ℝ) / 1800)) := by
      have hs : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
          ((1 - (h : ℝ) / 1800) * L ^ 2 +
           (2 * (1 - (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) - 2) * L +
           ((1 - (h : ℝ) / 1800) * (if (lHiQ h : ℝ) ≤ 56/100 then (56/100 - (lHiQ h : ℝ)) ^ 2
              else if 56/100 ≤ (lLoQ h : ℝ) then (56/100 - (lLoQ h : ℝ)) ^ 2 else 0) -
            2 * (56/100 - (lLoQ h : ℝ)) + 2 - 33/20 - 320 * (h : ℝ) / 1800)) =
          (∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) * (1 - (h : ℝ) / 1800)) * L ^ 2 +
          (∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
            (2 * (1 - (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) - 2)) * L +
          ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (2 * (h : ℝ) ^ 3) *
            ((1 - (h : ℝ) / 1800) * (if (lHiQ h : ℝ) ≤ 56/100 then (56/100 - (lHiQ h : ℝ)) ^ 2
               else if 56/100 ≤ (lLoQ h : ℝ) then (56/100 - (lLoQ h : ℝ)) ^ 2 else 0) -
             2 * (56/100 - (lLoQ h : ℝ)) + 2 - 33/20 - 320 * (h : ℝ) / 1800) := by
        simp_rw [sum_mul, ← sum_add_distrib]; apply sum_congr rfl; intro h _; ring
      rw [hs]
      have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg L)
      have h1 := mul_le_mul_of_nonneg_right hc1 (by linarith only [hL_ge7] : 0 ≤ L)
      linarith only [h2, h1, hc0]
    exact le_trans (mul_le_mul_of_nonneg_left hexp hdp.le) (le_trans hhead hdrop)
  exact ⟨hC1, hP2u, hP2l⟩

set_option maxHeartbeats 400000 in
private lemma a3_P3_ub {d : ℕ} (hd : 1800 ≤ d) :
    let L := Real.log (d : ℝ)
    (Psum 3 d : ℝ) ≤ (d : ℝ) ^ 2 *
      (928/10000 * L ^ 3 - 26/10000 * L ^ 2 - 3158/10000 * L + 2109/10000) := by
  intro L
  have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdR : (1800 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hL_ge7 : (7 : ℝ) ≤ L := by
    have hl2 := prime_log_bounds.1.1
    have hl3 := prime_log_bounds.2.1.1
    have h3 : Real.log (1536 : ℝ) ≤ L := Real.log_le_log (by norm_num) (by linarith)
    rw [show (1536 : ℝ) = 2 ^ 9 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow] at h3
    push_cast at h3; linarith
  have ⟨hh2_lb, _, hh3_ub⟩ := harm_two_three_consts
  have ⟨hs3_r10, hs4_r10⟩ := sum_totient_tail_34 (d / 2)
  have hlog_dh : ∀ h : ℕ, 1 ≤ h → Real.log ((d : ℝ) / (h : ℝ)) = L - Real.log (h : ℝ) := fun h hh =>
    Real.log_div hdp.ne' (by exact_mod_cast (show h ≠ 0 by omega))
  have hM_le : ∀ h : ℕ, ((d / h : ℕ) : ℝ) ≤ (d : ℝ) / (h : ℝ) := fun _ => Nat.cast_div_le
  have hM_ge : ∀ h : ℕ, 1 ≤ h → (d : ℝ) / (h : ℝ) - 1 ≤ ((d / h : ℕ) : ℝ) := fun h hh => by
    have hhp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hnat : d < (d / h + 1) * h := by
      have h1 := Nat.div_add_mod d h; have h2 := Nat.mod_lt d hh; rw [Nat.mul_comm h] at h1; nlinarith
    rw [sub_le_iff_le_add, div_le_iff₀ hhp]; exact_mod_cast hnat.le
  have hF1_mono : ∀ c : ℝ, 0 ≤ c → ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      x * (c + Real.log x) ≤ y * (c + Real.log y) := fun c hc x y hx hxy =>
    mul_le_mul hxy (add_le_add le_rfl (Real.log_le_log (by linarith) hxy))
      (add_nonneg hc (Real.log_nonneg hx)) (by linarith)
  have hF3_mono : ∀ c : ℝ, 0 ≤ c → ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      x * (c + Real.log x) ^ 3 ≤ y * (c + Real.log y) ^ 3 := fun c hc x y hx hxy =>
    mul_le_mul hxy (pow_le_pow_left₀ (add_nonneg hc (Real.log_nonneg hx))
      (add_le_add le_rfl (Real.log_le_log (by linarith) hxy)) 3)
      (pow_nonneg (add_nonneg hc (Real.log_nonneg hx)) 3) (by linarith)
  have hP3u : (Psum 3 d : ℝ) ≤ (d : ℝ) ^ 2 *
      (928/10000 * L ^ 3 - 26/10000 * L ^ 2 - 3158/10000 * L + 2109/10000) := by
    rw [Psum_eq_double (by omega : 1 ≤ 3)]; push_cast
    rw [show Icc 1 (d / 2) = Icc 1 10 ∪ Icc 11 (d / 2) by ext x; simp; omega,
      sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
    have h6e3_all : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ^ 3 / (m : ℝ) ^ 2 * (elemSym 3 m : ℝ) ≤
        (m : ℝ) * ((59/100 + Real.log (m : ℝ)) ^ 3 / 6) := fun m hm => by
      have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      rw [show (m : ℝ) ^ 3 / (m : ℝ) ^ 2 = (m : ℝ) by field_simp [hmp.ne'], elemSym_three]; push_cast
      have h1ge : (1 : ℝ) ≤ (harm 1 m : ℝ) := by
        have : (harm 1 2 : ℝ) = 1 := by unfold harm; norm_num
        exact this ▸ (by exact_mod_cast harm_mono 1 hm)
      have h23 : (harm 3 m : ℝ) ≤ (harm 2 m : ℝ) := by
        unfold harm; push_cast; apply sum_le_sum; intro r hr
        have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by have := (mem_Ico.1 hr).1; omega)
        exact inv_anti₀ (pow_pos hrp 2) (pow_le_pow_right₀ (by exact_mod_cast (mem_Ico.1 hr).1) (by decide))
      have hcub := pow_le_pow_left₀ (by exact_mod_cast harm_nonneg 1 m) (harm_one_univ_ub (by omega)) 3
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [show (0 : ℝ) ≤ (harm 3 m : ℝ) by exact_mod_cast harm_nonneg 3 m]) hmp.le
    have h6e3_32 : ∀ m : ℕ, 32 ≤ m → (m : ℝ) ^ 3 / (m : ℝ) ^ 2 * (elemSym 3 m : ℝ) ≤
        (m : ℝ) * (((59/100 + Real.log (m : ℝ)) ^ 3 - 9/2 * (56/100 + Real.log (m : ℝ)) + 5/2) / 6) :=
      fun m hm => by
        have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        rw [show (m : ℝ) ^ 3 / (m : ℝ) ^ 2 = (m : ℝ) by field_simp [hmp.ne'], elemSym_three]; push_cast
        have hcub := pow_le_pow_left₀ (by exact_mod_cast harm_nonneg 1 m) (harm_one_univ_ub (by omega)) 3
        exact mul_le_mul_of_nonneg_left (by
          nlinarith [harm_one_ge32_lb hm, hh2_lb m (by omega), hh3_ub m,
            show (0 : ℝ) ≤ (harm 1 m : ℝ) by exact_mod_cast harm_nonneg 1 m]) hmp.le
    have hf1_31 : F1 (56/100) 31 ≤ 1700 := by
      unfold F1
      have hhi : Real.log (31 : ℝ) ≤ 5 * (693148 / 1000000 : ℝ) := by
        have h1 := Real.log_le_log (show (0 : ℝ) < 31 by norm_num) (show (31 : ℝ) ≤ 2 ^ 5 by norm_num)
        rw [Real.log_pow] at h1; push_cast at h1; linarith [prime_log_bounds.1.2]
      nlinarith
    have hhead : ∑ h ∈ Icc (1 : ℕ) 10, (h.totient : ℝ) / (h : ℝ) ^ 2 *
        ∑ m ∈ Icc (2 : ℕ) (d / h), ((m : ℝ) ^ 3 / (m : ℝ) ^ 2) * (elemSym 3 m : ℝ) ≤
        (d : ℝ) ^ 2 * ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) *
          ((1 + 2 * (h : ℝ) / 1800) * L ^ 3 +
           (3 * (1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 3 / 2) * L ^ 2 +
           (3 * (1 + 2 * (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
            3 * (59/100 - (lHiQ h : ℝ)) + 3 / 2 - 9 / 2 * (1 - 2 * (h : ℝ) / 1800)) * L +
           ((1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) ^ 3 -
            3 / 2 * (if (lHiQ h : ℝ) ≤ 59/100 then (59/100 - (lHiQ h : ℝ)) ^ 2
              else if 59/100 ≤ (lLoQ h : ℝ) then (59/100 - (lLoQ h : ℝ)) ^ 2 else 0) +
            3 / 2 * (59/100 - (lLoQ h : ℝ)) - 3 / 4 -
            9 / 2 * (1 - 2 * (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) + 9 / 4 +
            9 * (h : ℝ) ^ 2 * 1700 / (1800 * 1800) + 5 / 2 * (1 + (h : ℝ) / 1800))) := by
      rw [mul_sum]; apply sum_le_sum; intro h hh; have hh' := mem_Icc.1 hh
      rw [totient_eq_phiSmall hh'.1 (by omega)]
      have hhp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh'.1
      set M := d / h
      have hM32 : 32 ≤ M := (Nat.le_div_iff_mul_le hh'.1).2 (by nlinarith [hh'.2, hd])
      have hsplitM : ∑ m ∈ Icc 2 M, ((m : ℝ) ^ 3 / (m : ℝ) ^ 2) * (elemSym 3 m : ℝ) ≤
          ((∑ m ∈ Icc 2 M, (m : ℝ) * (59/100 + Real.log (m : ℝ)) ^ 3) -
           9 / 2 * (∑ m ∈ Icc 32 M, (m : ℝ) * (56/100 + Real.log (m : ℝ))) +
           5 / 2 * (∑ m ∈ Icc 1 M, (m : ℝ))) / 6 := by
        rw [show Icc 2 M = Icc 2 31 ∪ Icc 32 M by ext x; simp; omega,
          sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
        have ha := sum_le_sum (s := Icc 2 31) fun m hm => h6e3_all m (mem_Icc.1 hm).1
        have hb := sum_le_sum (s := Icc 32 M) fun m hm => h6e3_32 m (mem_Icc.1 hm).1
        have hsub1 : ∑ m ∈ Icc 32 M, (m : ℝ) ≤ ∑ m ∈ Icc 1 M, (m : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by decide)) fun _ _ _ => by positivity
        have hcub_sp : ∑ m ∈ Icc 2 M, (m : ℝ) * (59/100 + Real.log (m : ℝ)) ^ 3 =
            (∑ m ∈ Icc (2 : ℕ) 31, (m : ℝ) * (59/100 + Real.log (m : ℝ)) ^ 3) +
            (∑ m ∈ Icc 32 M, (m : ℝ) * (59/100 + Real.log (m : ℝ)) ^ 3) := by
          rw [show Icc 2 M = Icc (2 : ℕ) 31 ∪ Icc 32 M by ext x; simp; omega,
            sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
        have ha' : ∑ m ∈ Icc (2 : ℕ) 31, (m : ℝ) * ((59/100 + Real.log (m : ℝ)) ^ 3 / 6) =
            (∑ m ∈ Icc (2 : ℕ) 31, (m : ℝ) * (59/100 + Real.log (m : ℝ)) ^ 3) / 6 := by
          rw [sum_div]; apply sum_congr rfl; intro m _; ring
        have hb' : ∑ m ∈ Icc 32 M, (m : ℝ) * (((59/100 + Real.log (m : ℝ)) ^ 3 -
              9/2 * (56/100 + Real.log (m : ℝ)) + 5/2) / 6) =
            ((∑ m ∈ Icc 32 M, (m : ℝ) * (59/100 + Real.log (m : ℝ)) ^ 3) -
             9/2 * (∑ m ∈ Icc 32 M, (m : ℝ) * (56/100 + Real.log (m : ℝ))) +
             5/2 * (∑ m ∈ Icc 32 M, (m : ℝ))) / 6 := by
          rw [add_div, sub_div, sum_div, mul_sum, sum_div, mul_sum, sum_div,
            ← sum_sub_distrib, ← sum_add_distrib]
          apply sum_congr rfl; intro m _; ring
        rw [sum_union (disjoint_left.2 fun x hx1 hx2 => by simp at hx1 hx2; omega)]
        linarith only [ha, hb, ha', hb', hsub1]
      set x : ℝ := (d : ℝ) / (h : ℝ)
      have hxpos : 0 < x := by positivity
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      have hM_le_x : (M : ℝ) ≤ x := hM_le h
      have hcub_ub : ∑ m ∈ Icc 2 M, (m : ℝ) * (59/100 + Real.log (m : ℝ)) ^ 3 ≤
          F3 (59/100) x + x * (59/100 + Real.log x) ^ 3 := by
        have h1 := sum_le_antideriv (F := F3 (59/100)) (f := fun t => t * (59/100 + Real.log t) ^ 3)
          (a := 2) (M := M) (by omega)
          (fun t ht => (hasDerivAt_F123 (59/100) t (by norm_num at ht; linarith)).2.2)
          (fun a b ha hab => hF3_mono (59/100) (by norm_num) a b (by norm_num at ha; linarith) hab)
        have hF3_2 : 0 ≤ F3 (59/100) 2 := by
          unfold F3; have hl2 := prime_log_bounds.1.1; set u := 59/100 + Real.log 2
          have hu : 128/100 ≤ u := by dsimp [u]; linarith only [hl2]
          have hsq3 := mul_nonneg (by linarith only [hu] : 0 ≤ u) (sq_nonneg (u - 3 / 4))
          linarith only [hu, hsq3]
        have hF3_M := (hasDerivAt_mono_le (a := (M : ℝ)) (b := x) hM_le_x
          (fun t ht => (hasDerivAt_F123 (59/100) t (by linarith [ht.1])).2.2)
          (fun a ha b hb hab => hF3_mono (59/100) (by norm_num) a b (by linarith [ha.1]) hab)).1
        have hnn : 0 ≤ (x - (M : ℝ)) * ((M : ℝ) * (59/100 + Real.log (M : ℝ)) ^ 3) :=
          mul_nonneg (sub_nonneg.2 hM_le_x)
            (mul_nonneg (by positivity) (pow_nonneg (add_nonneg (by norm_num) (Real.log_nonneg hM1)) 3))
        have htop := hF3_mono (59/100) (by norm_num) (M : ℝ) x hM1 hM_le_x
        norm_num at h1; linarith
      have hlin_lb : F1 (56/100) x - x * (56/100 + Real.log x) - 1700 ≤
          ∑ m ∈ Icc 32 M, (m : ℝ) * (56/100 + Real.log (m : ℝ)) := by
        have h1 := antideriv_le_sum (F := F1 (56/100)) (f := fun t => t * (56/100 + Real.log t))
          (a := 32) (M := M) (by decide) hM32
          (fun t ht => (hasDerivAt_F123 (56/100) t (by norm_num at ht; linarith)).1)
          (fun a b ha hab => hF1_mono (56/100) (by norm_num) a b (by norm_num at ha; linarith) hab)
        have hgap := (hasDerivAt_mono_le (a := (M : ℝ)) (b := x) hM_le_x
          (fun t ht => (hasDerivAt_F123 (56/100) t (by linarith [ht.1])).1)
          (fun a ha b hb hab => hF1_mono (56/100) (by norm_num) a b (by linarith [ha.1]) hab)).2
        have hnn : 0 ≤ x * (56/100 + Real.log x) :=
          mul_nonneg hxpos.le (add_nonneg (by norm_num) (Real.log_nonneg (le_trans hM1 hM_le_x)))
        norm_num at h1; nlinarith [hM_ge h hh'.1]
      have hcon_ub : ∑ m ∈ Icc 1 M, (m : ℝ) ≤ x ^ 2 / 2 * (1 + (h : ℝ) / 1800) := by
        have hsum_nat : 2 * ∑ m ∈ Icc 1 M, m = M * (M + 1) := by
          have ht := Finset.sum_range_id_mul_two (M + 1)
          rw [show range (M + 1) = insert 0 (Icc (1 : ℕ) M) by
                ext r; simp only [mem_range, mem_insert, mem_Icc]; omega,
              sum_insert (by simp), zero_add, Nat.add_sub_cancel] at ht
          linarith only [ht]
        have hsr : ∑ m ∈ Icc 1 M, (m : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
          have hr := congrArg (Nat.cast (R := ℝ)) hsum_nat; push_cast at hr; linarith only [hr]
        have hx180 : (1 : ℝ) ≤ x * ((h : ℝ) / 1800) := by
          dsimp [x]; rw [show (d : ℝ) / (h : ℝ) * ((h : ℝ) / 1800) = (d : ℝ) / 1800 by field_simp [hhp.ne']]; linarith only [hdR]
        rw [hsr]; nlinarith only [hM_le_x, hM1, hx180]
      have ⟨hlo, hhi⟩ := log_h_iv hh'.1 (by omega)
      set sh : ℝ := 59 / 100 - Real.log (h : ℝ)
      set sl : ℝ := 56 / 100 - Real.log (h : ℝ)
      have hlogx : Real.log x = L - Real.log (h : ℝ) := hlog_dh h hh'.1
      have hep : (1 : ℝ) ≤ x * ((h : ℝ) / 1800) := by
        dsimp [x]; rw [show (d : ℝ) / (h : ℝ) * ((h : ℝ) / 1800) = (d : ℝ) / 1800 by field_simp [hhp.ne']]; linarith only [hdR]
      have h1700 : (1700 : ℝ) ≤ x ^ 2 / 2 * (2 * (h : ℝ) ^ 2 * 1700 / (1800 * 1800)) := by
        rw [show x ^ 2 / 2 * (2 * (h : ℝ) ^ 2 * 1700 / (1800 * 1800)) =
            1700 * ((d : ℝ) / 1800) ^ 2 by dsimp [x]; field_simp [hhp.ne']]
        nlinarith only [hdR]
      have hfpos : 0 < 1 + 2 * (h : ℝ) / 1800 := by positivity
      have hmpos : 0 < 1 - 2 * (h : ℝ) / 1800 := by
        have hh10 : (h : ℝ) ≤ 10 := by exact_mod_cast hh'.2
        linarith only [hh10]
      have hsh_sq_hi : sh ^ 2 ≤ max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) := by
        rcases le_total sh 0 with hsh | hsh
        · exact le_trans (by dsimp [sh] at hsh ⊢; nlinarith only [hsh, hhi]) (le_max_right _ _)
        · exact le_trans (by dsimp [sh] at hsh ⊢; nlinarith only [hsh, hlo]) (le_max_left _ _)
      have hsh_sq_lo : (if (lHiQ h : ℝ) ≤ 59/100 then (59/100 - (lHiQ h : ℝ)) ^ 2
            else if 59/100 ≤ (lLoQ h : ℝ) then (59/100 - (lLoQ h : ℝ)) ^ 2 else 0) ≤ sh ^ 2 := by
        split_ifs with hc1 hc2
        · dsimp [sh]; nlinarith only [hc1, hhi]
        · dsimp [sh]; nlinarith only [hc2, hlo]
        · exact sq_nonneg sh
      have hsh_cu : sh ^ 3 ≤ (59/100 - (lLoQ h : ℝ)) ^ 3 := by
        set b : ℝ := 59/100 - (lLoQ h : ℝ)
        have hd1 : 0 ≤ b - sh := by dsimp [sh, b]; linarith only [hlo]
        have hqnn : 0 ≤ (sh + b / 2) ^ 2 + 3 / 4 * b ^ 2 := by nlinarith only [sq_nonneg (sh + b / 2), sq_nonneg b]
        have hfac := mul_nonneg hd1 hqnn
        linarith only [hfac]
      have hlhi3 : (lHiQ h : ℝ) ≤ 3 := by
        have hh1 := hh'.1; have hh2 := hh'.2; interval_cases h <;> norm_num [lHiQ]
      set qP3 : ℝ :=
        (1 + 2 * (h : ℝ) / 1800) * L ^ 3 +
        (3 * (1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 3/2) * L ^ 2 +
        (3 * (1 + 2 * (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
         3 * (59/100 - (lHiQ h : ℝ)) + 3/2 - 9/2 * (1 - 2 * (h : ℝ) / 1800)) * L +
        ((1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) ^ 3 -
         3/2 * (if (lHiQ h : ℝ) ≤ 59/100 then (59/100 - (lHiQ h : ℝ)) ^ 2
           else if 59/100 ≤ (lLoQ h : ℝ) then (59/100 - (lLoQ h : ℝ)) ^ 2 else 0) +
         3/2 * (59/100 - (lLoQ h : ℝ)) - 3/4 -
         9/2 * (1 - 2 * (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) + 9/4 +
         9 * (h : ℝ) ^ 2 * 1700 / (1800 * 1800) + 5/2 * (1 + (h : ℝ) / 1800))
      have hbig : ∑ m ∈ Icc 2 M, ((m : ℝ) ^ 3 / (m : ℝ) ^ 2) * (elemSym 3 m : ℝ) ≤ x ^ 2 / 12 * qP3 := by
        have hF3_eq : F3 (59/100) x = x ^ 2 / 2 *
            ((L + sh) ^ 3 - 3/2 * (L + sh) ^ 2 + 3/2 * (L + sh) - 3/4) := by
          unfold F3; rw [hlogx]; dsimp [sh]; ring
        have hF1_eq : F1 (56/100) x = x ^ 2 / 2 * (L + sl - 1/2) := by
          unfold F1; rw [hlogx]; dsimp [sl]; ring
        have hxt3 : x * (59/100 + Real.log x) ^ 3 ≤ x ^ 2 / 2 * (2 * (h : ℝ) / 1800) * (L + sh) ^ 3 := by
          rw [hlogx, show 59/100 + (L - Real.log (h : ℝ)) = L + sh by dsimp [sh]; ring]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hep, hxpos])
            (pow_nonneg (by dsimp [sh]; linarith only [hL_ge7, hhi, hlhi3]) 3)
        have hxt1 : x * (56/100 + Real.log x) ≤ x ^ 2 / 2 * (2 * (h : ℝ) / 1800) * (L + sl) := by
          rw [hlogx, show 56/100 + (L - Real.log (h : ℝ)) = L + sl by dsimp [sl]; ring]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hep, hxpos])
            (by dsimp [sl]; linarith only [hL_ge7, hhi, hlhi3])
        have hpoly : (1 + 2 * (h : ℝ) / 1800) * (L + sh) ^ 3 - 3/2 * (L + sh) ^ 2 + 3/2 * (L + sh) - 3/4 -
            9/2 * ((1 - 2 * (h : ℝ) / 1800) * (L + sl) - 1/2) +
            9/2 * (2 * (h : ℝ) ^ 2 * 1700 / (1800 * 1800)) + 5/2 * (1 + (h : ℝ) / 1800) ≤ qP3 := by
          have hsu : sh ≤ 59/100 - (lLoQ h : ℝ) := by dsimp [sh]; linarith only [hlo]
          have hsl : 59/100 - (lHiQ h : ℝ) ≤ sh := by dsimp [sh]; linarith only [hhi]
          have hsll : 56/100 - (lHiQ h : ℝ) ≤ sl := by dsimp [sl]; linarith only [hhi]
          have h1 : (1 + 2 * (h : ℝ) / 1800) * (3 * L ^ 2 * sh) ≤
              (1 + 2 * (h : ℝ) / 1800) * (3 * L ^ 2 * (59/100 - (lLoQ h : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsu (by positivity)) hfpos.le
          have h2 : (1 + 2 * (h : ℝ) / 1800) * (3 * L * sh ^ 2) ≤
              (1 + 2 * (h : ℝ) / 1800) * (3 * L * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsh_sq_hi (by linarith only [hL_ge7])) hfpos.le
          have h3 : (1 + 2 * (h : ℝ) / 1800) * sh ^ 3 ≤
              (1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left hsh_cu hfpos.le
          have h4 : 3 * L * (59/100 - (lHiQ h : ℝ)) ≤ 3 * L * sh :=
            mul_le_mul_of_nonneg_left hsl (by linarith only [hL_ge7])
          have h5 : (1 - 2 * (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) ≤ (1 - 2 * (h : ℝ) / 1800) * sl :=
            mul_le_mul_of_nonneg_left hsll hmpos.le
          dsimp only [qP3]; linarith only [h1, h2, h3, h4, h5, hsh_sq_lo, hsu]
        have hmul := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ x ^ 2 / 2 by positivity)
        rw [hF3_eq] at hcub_ub; rw [hF1_eq] at hlin_lb
        linarith only [hsplitM, hcub_ub, hlin_lb, hcon_ub, hxt3, hxt1, h1700, hmul]
      calc _ ≤ (phiSmall h : ℝ) / (h : ℝ) ^ 2 * (x ^ 2 / 12 * qP3) :=
            mul_le_mul_of_nonneg_left hbig (by positivity)
        _ = (d : ℝ) ^ 2 * ((phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) * qP3) := by dsimp only [x]; ring
    have htail : ∑ h ∈ Icc 11 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 2 *
        ∑ m ∈ Icc 2 (d / h), ((m : ℝ) ^ 3 / (m : ℝ) ^ 2) * (elemSym 3 m : ℝ) ≤
        (d : ℝ) ^ 2 * ((35/10000 + 8/100 / 1800) / 12 * (L + (59/100 - 23976/10000)) ^ 3) := by
      have hl11 := (log_h_iv (h := 11) (by decide) (by decide)).1
      simp only [lLoQ] at hl11; push_cast at hl11
      have hterm : ∀ h ∈ Icc 11 (d / 2),
          ∑ m ∈ Icc 2 (d / h), ((m : ℝ) ^ 3 / (m : ℝ) ^ 2) * (elemSym 3 m : ℝ) ≤
            (((d : ℝ) / (h : ℝ)) ^ 2 + (d : ℝ) / (h : ℝ)) / 2 *
              ((L + (59/100 - 23976/10000)) ^ 3 / 6) := fun h hh => by
        have hh' := mem_Icc.1 hh
        have h1 : ∑ m ∈ Icc 2 (d / h), ((m : ℝ) ^ 3 / (m : ℝ) ^ 2) * (elemSym 3 m : ℝ) ≤
            ∑ m ∈ Icc 2 (d / h), (m : ℝ) * ((L + (59/100 - 23976/10000)) ^ 3 / 6) := by
          apply sum_le_sum; intro m hm; have hm' := mem_Icc.1 hm
          have hmle : (m : ℝ) ≤ (d : ℝ) / 11 := le_trans (by exact_mod_cast hm'.2)
            (le_trans (hM_le h) (div_le_div_of_nonneg_left hdp.le (by norm_num) (by exact_mod_cast hh'.1)))
          have hlm : Real.log (m : ℝ) ≤ L - Real.log 11 := by
            have hl11' := hlog_dh 11 (by decide); norm_num at hl11'; rw [← hl11']
            exact Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) hmle
          have hcub := pow_le_pow_left₀ (add_nonneg (by norm_num)
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))))
            (show (59/100 + Real.log (m : ℝ)) ≤ L + (59/100 - 23976/10000) by linarith only [hlm, hl11]) 3
          exact le_trans (h6e3_all m hm'.1) (mul_le_mul_of_nonneg_left (by linarith only [hcub]) (by positivity))
        rw [← sum_mul] at h1
        have hsm : ∑ m ∈ Icc 2 (d / h), (m : ℝ) ≤ (((d : ℝ) / (h : ℝ)) ^ 2 + (d : ℝ) / (h : ℝ)) / 2 := by
          have hsub : ∑ m ∈ Icc 2 (d / h), (m : ℝ) ≤ ∑ m ∈ Icc 1 (d / h), (m : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by decide)) fun _ _ _ => by positivity
          have hsn : 2 * ∑ m ∈ Icc 1 (d / h), m = (d / h) * (d / h + 1) := by
            have ht := Finset.sum_range_id_mul_two (d / h + 1)
            rw [show range (d / h + 1) = insert 0 (Icc (1 : ℕ) (d / h)) by
                  ext r; simp only [mem_range, mem_insert, mem_Icc]; generalize d / h = t; omega,
                sum_insert (by simp), zero_add, Nat.add_sub_cancel] at ht
            linarith only [ht]
          have hsr : ∑ m ∈ Icc 1 (d / h), (m : ℝ) = ((d / h : ℕ) : ℝ) * (((d / h : ℕ) : ℝ) + 1) / 2 := by
            have hr := congrArg (Nat.cast (R := ℝ)) hsn; push_cast at hr; linarith only [hr]
          have hMnn : (0 : ℝ) ≤ ((d / h : ℕ) : ℝ) := Nat.cast_nonneg _
          have hMle := hM_le h
          nlinarith only [hsub, hsr, hMnn, hMle]
        exact le_trans h1 (mul_le_mul_of_nonneg_right hsm
          (div_nonneg (pow_nonneg (by linarith only [hL_ge7]) 3) (by norm_num)))
      calc _ ≤ ∑ h ∈ Icc 11 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 2 *
            ((((d : ℝ) / (h : ℝ)) ^ 2 + (d : ℝ) / (h : ℝ)) / 2 *
              ((L + (59/100 - 23976/10000)) ^ 3 / 6)) :=
            sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hterm h hh) (by positivity)
        _ = (d : ℝ) ^ 2 * (((∑ h ∈ Icc 11 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 4) +
            (∑ h ∈ Icc 11 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 3) / (d : ℝ)) / 12 *
            (L + (59/100 - 23976/10000)) ^ 3) := by
            rw [add_div, sum_div, sum_div, sum_div, ← sum_add_distrib, sum_mul, mul_sum]
            apply sum_congr rfl; intro h hh
            have hhp : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by have := (mem_Icc.1 hh).1; omega)
            field_simp [hdp.ne', hhp]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
            have hdinv : (∑ h ∈ Icc 11 (d / 2), (h.totient : ℝ) / (h : ℝ) ^ 3) / (d : ℝ) ≤
                (8 / 100 : ℝ) / 1800 :=
              le_trans (div_le_div_of_nonneg_right hs3_r10 hdp.le)
                (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdR)
            linarith) (pow_nonneg (by linarith) 3)) (sq_nonneg _)
    have hp3 := a3_cp3
    have hp2 := a3_cp2
    have hp1 := a3_cp1
    have hp0 := a3_cp0
    have hexp : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) *
        ((1 + 2 * (h : ℝ) / 1800) * L ^ 3 +
         (3 * (1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 3/2) * L ^ 2 +
         (3 * (1 + 2 * (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
          3 * (59/100 - (lHiQ h : ℝ)) + 3/2 - 9/2 * (1 - 2 * (h : ℝ) / 1800)) * L +
         ((1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) ^ 3 -
          3/2 * (if (lHiQ h : ℝ) ≤ 59/100 then (59/100 - (lHiQ h : ℝ)) ^ 2
            else if 59/100 ≤ (lLoQ h : ℝ) then (59/100 - (lLoQ h : ℝ)) ^ 2 else 0) +
          3/2 * (59/100 - (lLoQ h : ℝ)) - 3/4 -
          9/2 * (1 - 2 * (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) + 9/4 +
          9 * (h : ℝ) ^ 2 * 1700 / (1800 * 1800) + 5/2 * (1 + (h : ℝ) / 1800))) ≤
        9244/100000 * L ^ 3 - 998/1000000 * L ^ 2 - 31876/100000 * L + 21255/100000 := by
      have hs : ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) *
          ((1 + 2 * (h : ℝ) / 1800) * L ^ 3 +
           (3 * (1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 3/2) * L ^ 2 +
           (3 * (1 + 2 * (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
            3 * (59/100 - (lHiQ h : ℝ)) + 3/2 - 9/2 * (1 - 2 * (h : ℝ) / 1800)) * L +
           ((1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) ^ 3 -
            3/2 * (if (lHiQ h : ℝ) ≤ 59/100 then (59/100 - (lHiQ h : ℝ)) ^ 2
              else if 59/100 ≤ (lLoQ h : ℝ) then (59/100 - (lLoQ h : ℝ)) ^ 2 else 0) +
            3/2 * (59/100 - (lLoQ h : ℝ)) - 3/4 -
            9/2 * (1 - 2 * (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) + 9/4 +
            9 * (h : ℝ) ^ 2 * 1700 / (1800 * 1800) + 5/2 * (1 + (h : ℝ) / 1800))) =
          (∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) * (1 + 2 * (h : ℝ) / 1800)) * L ^ 3 +
          (∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) *
            (3 * (1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) - 3/2)) * L ^ 2 +
          (∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) *
            (3 * (1 + 2 * (h : ℝ) / 1800) * max ((59/100 - (lLoQ h : ℝ)) ^ 2) ((59/100 - (lHiQ h : ℝ)) ^ 2) -
             3 * (59/100 - (lHiQ h : ℝ)) + 3/2 - 9/2 * (1 - 2 * (h : ℝ) / 1800))) * L +
          ∑ h ∈ Icc (1 : ℕ) 10, (phiSmall h : ℝ) / (12 * (h : ℝ) ^ 4) *
            ((1 + 2 * (h : ℝ) / 1800) * (59/100 - (lLoQ h : ℝ)) ^ 3 -
             3/2 * (if (lHiQ h : ℝ) ≤ 59/100 then (59/100 - (lHiQ h : ℝ)) ^ 2
               else if 59/100 ≤ (lLoQ h : ℝ) then (59/100 - (lLoQ h : ℝ)) ^ 2 else 0) +
             3/2 * (59/100 - (lLoQ h : ℝ)) - 3/4 -
             9/2 * (1 - 2 * (h : ℝ) / 1800) * (56/100 - (lHiQ h : ℝ)) + 9/4 +
             9 * (h : ℝ) ^ 2 * 1700 / (1800 * 1800) + 5/2 * (1 + (h : ℝ) / 1800)) := by
        simp_rw [sum_mul, ← sum_add_distrib]; apply sum_congr rfl; intro h _; ring
      rw [hs]
      have hL3 : 0 ≤ L ^ 3 := pow_nonneg (by linarith only [hL_ge7]) 3
      have h3 := mul_le_mul_of_nonneg_right hp3 hL3
      have h2 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg L)
      have h1 := mul_le_mul_of_nonneg_right hp1 (by linarith only [hL_ge7] : 0 ≤ L)
      linarith only [h3, h2, h1, hp0]
    have hinner : 9244/100000 * L ^ 3 - 998/1000000 * L ^ 2 - 31876/100000 * L + 21255/100000 +
        (35/10000 + 8/100 / 1800) / 12 * (L + (59/100 - 23976/10000)) ^ 3 ≤
        928/10000 * L ^ 3 - 26/10000 * L ^ 2 - 3158/10000 * L + 2109/10000 := by
      have hL32 : 7 * L ^ 2 ≤ L ^ 3 := by nlinarith only [sq_nonneg L, hL_ge7]
      have heq : (L + (59/100 - 23976/10000)) ^ 3 =
          L ^ 3 + 3 * (59/100 - 23976/10000) * L ^ 2 +
          3 * (59/100 - 23976/10000) ^ 2 * L + (59/100 - 23976/10000) ^ 3 := by ring
      rw [heq]; linarith only [hL32, sq_nonneg L, hL_ge7]
    linarith only [hhead, htail, mul_le_mul_of_nonneg_left hexp (sq_nonneg (d : ℝ)),
      mul_le_mul_of_nonneg_left hinner (sq_nonneg (d : ℝ))]
  exact hP3u

private lemma a3_poly_enclosures {d : ℕ} (hd : 1800 ≤ d) :
    let L := Real.log (d : ℝ)
    (C_coeff d 1 : ℝ) ≤ 375/1000 * L ^ 3 - 15367/10000 * L ^ 2 + 55405/10000 * L - 53161/10000 ∧
    (Psum 2 d : ℝ) ≤ (d : ℝ) * (6952/10000 * L ^ 2 - 10384/10000 * L + 3098/10000) ∧
    (d : ℝ) * (6539/10000 * L ^ 2 - 9329/10000 * L - 884/10000) ≤ (Psum 2 d : ℝ) ∧
    (Psum 3 d : ℝ) ≤ (d : ℝ) ^ 2 *
      (928/10000 * L ^ 3 - 26/10000 * L ^ 2 - 3158/10000 * L + 2109/10000) := by
  have ⟨h1, h2, h3⟩ := a3_C1P2_enclosures hd
  exact ⟨h1, h2, h3, a3_P3_ub hd⟩

lemma a_coeff_three_formula {d : ℕ} (hd : 4 ≤ d) :
    a_coeff d 3 = -(Nat.choose (d - 1) 3 : ℚ) + 2 * (Nat.choose (d - 2) 2 : ℚ) * C_coeff d 1 -
      4 * ((d - 3 : ℕ) : ℚ) * C_coeff d 2 + 8 * C_coeff d 3 := by
  unfold a_coeff
  rw [show (range 4 : Finset ℕ) = {0, 1, 2, 3} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide : (2 : ℕ) ≠ 3)]
  rw [C_coeff_zero_q, show d - 1 - 0 = d - 1 by omega, show d - 1 - 1 = d - 2 by omega,
    show d - 1 - 2 = d - 3 by omega, show d - 1 - 3 = d - 4 by omega,
    Nat.choose_one_right, Nat.choose_zero_right]
  push_cast; ring

private lemma cubic_log_div_antitone {a b c e x₀ : ℝ} (hx₀ : 1 ≤ x₀)
    (hderiv : ∀ L : ℝ, Real.log x₀ ≤ L →
      3 * a * L ^ 2 + 2 * b * L + c ≤ a * L ^ 3 + b * L ^ 2 + c * L + e) :
    AntitoneOn (fun t : ℝ => (a * (Real.log t) ^ 3 + b * (Real.log t) ^ 2 +
      c * Real.log t + e) / t) (Set.Ici x₀) := by
  have hd : ∀ t ∈ Set.Ici x₀, HasDerivAt
      (fun u => (a * (Real.log u) ^ 3 + b * (Real.log u) ^ 2 + c * Real.log u + e) / u)
      (((3 * a * (Real.log t) ^ 2 + 2 * b * Real.log t + c) -
        (a * (Real.log t) ^ 3 + b * (Real.log t) ^ 2 + c * Real.log t + e)) / t ^ 2) t := by
    intro t ht; have htp : 0 < t := lt_of_lt_of_le (by linarith) ht
    have hl := Real.hasDerivAt_log htp.ne'
    have hnum : HasDerivAt (fun u => a * (Real.log u) ^ 3 + b * (Real.log u) ^ 2 + c * Real.log u + e)
        ((3 * a * (Real.log t) ^ 2 + 2 * b * Real.log t + c) * t⁻¹) t := by
      have h := (((hl.pow 3).const_mul a).add ((hl.pow 2).const_mul b)).add (hl.const_mul c) |>.add_const e
      have heq : a * (((3 : ℕ) : ℝ) * (Real.log t) ^ (3 - 1) * t⁻¹) +
          b * (((2 : ℕ) : ℝ) * (Real.log t) ^ (2 - 1) * t⁻¹) + c * t⁻¹ =
          (3 * a * (Real.log t) ^ 2 + 2 * b * Real.log t + c) * t⁻¹ := by push_cast; ring
      rw [heq] at h; exact h
    have hq := hnum.div (hasDerivAt_id t) htp.ne'
    have heq : ((3 * a * (Real.log t) ^ 2 + 2 * b * Real.log t + c) * t⁻¹ * t -
        (a * (Real.log t) ^ 3 + b * (Real.log t) ^ 2 + c * Real.log t + e) * 1) / t ^ 2 =
        ((3 * a * (Real.log t) ^ 2 + 2 * b * Real.log t + c) -
         (a * (Real.log t) ^ 3 + b * (Real.log t) ^ 2 + c * Real.log t + e)) / t ^ 2 := by
      field_simp [htp.ne']
    change HasDerivAt (fun u => (a * (Real.log u) ^ 3 + b * (Real.log u) ^ 2 + c * Real.log u + e) / u)
      (((3 * a * (Real.log t) ^ 2 + 2 * b * Real.log t + c) * t⁻¹ * t -
        (a * (Real.log t) ^ 3 + b * (Real.log t) ^ 2 + c * Real.log t + e) * 1) / t ^ 2) t at hq
    rw [heq] at hq; exact hq
  refine antitoneOn_of_deriv_nonpos (convex_Ici x₀)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht; have hti : x₀ ≤ t := interior_subset ht; rw [(hd t hti).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (hderiv (Real.log t) (Real.log_le_log (by linarith) hti))) (sq_nonneg t)

/-- **Elementary `j = 3` tail (`d₃ = 1820`):** `a_{d,3} < 0` for all `d ≥ 1820`. -/
theorem a_coeff_three_neg_ge_1820 : ∀ d : ℕ, 1820 ≤ d → a_coeff d 3 < 0 := by
  intro d hd
  have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdR : (1820 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog1820 : (75058 / 10000 : ℝ) ≤ Real.log 1820 ∧ Real.log 1820 ≤ 75068 / 10000 := by
    obtain ⟨hl2, _, hl5, hl7, _, hl13⟩ := prime_log_bounds
    rw [show (1820 : ℝ) = 2 ^ 2 * 5 * 7 * 13 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; constructor <;> linarith
  set L := Real.log (d : ℝ)
  have hL_ge : (75 / 10 : ℝ) ≤ L :=
    le_trans (by norm_num) (le_trans hlog1820.1 (Real.log_le_log (by norm_num) hdR))
  obtain ⟨hC1, hP2u, hP2l, hP3u⟩ := a3_poly_enclosures (show 1800 ≤ d by omega)
  have hC1_nn : 0 ≤ (C_coeff d 1 : ℝ) := by rw [C_coeff_one_eq]; exact_mod_cast Psum_nonneg 1 d
  have hP2_nn : 0 ≤ (Psum 2 d : ℝ) := by exact_mod_cast Psum_nonneg 2 d
  have hC2_ge : (Psum 2 d : ℝ) ≤ (C_coeff d 2 : ℝ) := by
    rw [C_coeff_two_eq]; push_cast; linarith [show (0 : ℝ) ≤ (S2sum d : ℝ) by exact_mod_cast S2sum_nonneg d]
  have hC3_le : (C_coeff d 3 : ℝ) ≤ (Psum 3 d : ℝ) + (C_coeff d 1 : ℝ) * (Psum 2 d : ℝ) +
      (1 / 6 : ℝ) * (C_coeff d 1 : ℝ) ^ 3 := by
    rw [C_coeff_three_eq]; push_cast
    have h12 : ∑ n ∈ Icc 1 d, (kCoeff 2 n : ℝ) * (C_coeff (d - n) 1 : ℝ) ≤
        (C_coeff d 1 : ℝ) * (Psum 2 d : ℝ) := by
      rw [mul_comm]; unfold Psum; push_cast; rw [sum_mul]
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (by exact_mod_cast C_coeff_mono_d (Nat.sub_le d n) 1) (by exact_mod_cast kCoeff_nonneg 2 n)
    have hS2 : ∀ m ≤ d, (S2sum m : ℝ) ≤ (C_coeff d 1 : ℝ) ^ 2 := fun m hm => by
      unfold S2sum; push_cast
      calc _ ≤ ∑ n ∈ Icc 1 m, (kCoeff 1 n : ℝ) * (C_coeff d 1 : ℝ) :=
            sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
              (by exact_mod_cast C_coeff_mono_d (le_trans (Nat.sub_le m n) hm) 1)
              (by exact_mod_cast kCoeff_nonneg 1 n)
        _ = (Psum 1 m : ℝ) * (C_coeff d 1 : ℝ) := by rw [← sum_mul]; unfold Psum; push_cast; rfl
        _ ≤ (C_coeff d 1 : ℝ) * (C_coeff d 1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by rw [← C_coeff_one_eq]; exact_mod_cast C_coeff_mono_d hm 1) hC1_nn
        _ = (C_coeff d 1 : ℝ) ^ 2 := by ring
    have h13 : ∑ n ∈ Icc 1 d, (kCoeff 1 n : ℝ) * (S2sum (d - n) : ℝ) ≤ (C_coeff d 1 : ℝ) ^ 3 := by
      calc _ ≤ ∑ n ∈ Icc 1 d, (kCoeff 1 n : ℝ) * (C_coeff d 1 : ℝ) ^ 2 :=
            sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hS2 (d - n) (Nat.sub_le d n))
              (by exact_mod_cast kCoeff_nonneg 1 n)
        _ = (C_coeff d 1 : ℝ) * (C_coeff d 1 : ℝ) ^ 2 := by
            rw [← sum_mul, C_coeff_one_eq]; unfold Psum; push_cast; rfl
        _ = (C_coeff d 1 : ℝ) ^ 3 := by ring
    linarith
  let pK : ℝ → ℝ := fun u => 11174/10000 * u ^ 3 - 41687/10000 * u ^ 2 + 67395/10000 * u - 32759/10000
  let pC : ℝ → ℝ := fun u => 375/1000 * u ^ 3 - 15367/10000 * u ^ 2 + 55405/10000 * u - 53161/10000
  let pP : ℝ → ℝ := fun u => 6952/10000 * u ^ 2 - 10384/10000 * u + 3098/10000
  have haK := cubic_log_div_antitone (a := 11174/10000) (b := -41687/10000)
    (c := 67395/10000) (e := -32759/10000) (x₀ := 1820) (by norm_num) (fun u hu => by
      have hu7 : 75 / 10 ≤ u := le_trans (by norm_num) (le_trans hlog1820.1 hu)
      have hu2 : (5625 / 100 : ℝ) ≤ u ^ 2 := by nlinarith only [hu7]
      have hlin : 11174/10000 * (75/10 : ℝ) - 75209/10000 ≤ 11174/10000 * u - 75209/10000 := by
        linarith only [hu7]
      have hsq : 5625/100 * (11174/10000 * (75/10 : ℝ) - 75209/10000) ≤
          u ^ 2 * (11174/10000 * u - 75209/10000) := by nlinarith only [hu2, hlin]
      linarith only [hu7, hsq]) (le_refl (1820 : ℝ)) hdR hdR
  have haC := cubic_log_div_antitone (a := 375/1000) (b := -15367/10000)
    (c := 55405/10000) (e := -53161/10000) (x₀ := 1820) (by norm_num) (fun u hu => by
      have hu7 : 75 / 10 ≤ u := le_trans (by norm_num) (le_trans hlog1820.1 hu)
      have hu2 : (5625 / 100 : ℝ) ≤ u ^ 2 := by nlinarith only [hu7]
      have hlin : 375/1000 * (75/10 : ℝ) - 26617/10000 ≤ 375/1000 * u - 26617/10000 := by
        linarith only [hu7]
      have hsq : 5625/100 * (375/1000 * (75/10 : ℝ) - 26617/10000) ≤
          u ^ 2 * (375/1000 * u - 26617/10000) := by nlinarith only [hu2, hlin]
      linarith only [hu7, hsq]) (le_refl (1820 : ℝ)) hdR hdR
  have haP := cubic_log_div_antitone (a := 0) (b := 6952/10000)
    (c := -10384/10000) (e := 3098/10000) (x₀ := 1820) (by norm_num) (fun u hu => by
      have hu7 : 75 / 10 ≤ u := le_trans (by norm_num) (le_trans hlog1820.1 hu)
      nlinarith only [hu7])
    (le_refl (1820 : ℝ)) hdR hdR
  have hl18_cub : (Real.log 1820) ^ 3 ≤ (75068 / 10000 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith only [hlog1820.1]) hlog1820.2 3
  have hK_bd : pK L / (d : ℝ) ≤ 28515 / 100 / 1820 := by
    have h0 : pK (Real.log 1820) ≤ 28515 / 100 := by
      dsimp only [pK]; norm_num at hl18_cub; nlinarith only [hlog1820.1, hlog1820.2, hl18_cub]
    have h1 : pK L / (d : ℝ) ≤ pK (Real.log 1820) / 1820 := by
      convert haK using 1 <;> dsimp only [pK] <;> ring
    linarith only [h1, div_le_div_of_nonneg_right h0 (by norm_num : (0 : ℝ) ≤ 1820)]
  have hC_bd : 0 ≤ pC L / (d : ℝ) ∧ pC L / (d : ℝ) ≤ 10835 / 100 / 1820 := by
    refine ⟨div_nonneg (le_trans hC1_nn hC1) hdp.le, ?_⟩
    have h0 : pC (Real.log 1820) ≤ 10835 / 100 := by
      dsimp only [pC]; norm_num at hl18_cub; nlinarith only [hlog1820.1, hlog1820.2, hl18_cub]
    have h1 : pC L / (d : ℝ) ≤ pC (Real.log 1820) / 1820 := by
      convert haC using 1 <;> dsimp only [pC] <;> ring
    linarith only [h1, div_le_div_of_nonneg_right h0 (by norm_num : (0 : ℝ) ≤ 1820)]
  have hP_bd : 0 ≤ pP L / (d : ℝ) ∧ pP L / (d : ℝ) ≤ 3170 / 100 / 1820 := by
    refine ⟨div_nonneg (by dsimp only [pP]; nlinarith only [hL_ge]) hdp.le, ?_⟩
    have h0 : pP (Real.log 1820) ≤ 3170 / 100 := by
      dsimp only [pP]; nlinarith only [hlog1820.1, hlog1820.2]
    have h1 : pP L / (d : ℝ) ≤ pP (Real.log 1820) / 1820 := by
      convert haP using 1 <;> dsimp only [pP] <;> ring
    linarith only [h1, div_le_div_of_nonneg_right h0 (by norm_num : (0 : ℝ) ≤ 1820)]
  have hch3 : (d : ℝ) ^ 3 / 6 - (d : ℝ) ^ 2 ≤ (Nat.choose (d - 1) 3 : ℝ) := by
    have h6 : 6 * (d - 1).choose 3 = (d - 1) * (d - 2) * (d - 3) := by
      have := Nat.descFactorial_eq_factorial_mul_choose (d - 1) 3
      simp [Nat.descFactorial_succ, Nat.factorial] at this
      rw [show d - 1 - 1 = d - 2 by omega, show d - 1 - 2 = d - 3 by omega] at this
      linarith only [this]
    have hR : 6 * (Nat.choose (d - 1) 3 : ℝ) = ((d : ℝ) - 1) * ((d : ℝ) - 2) * ((d : ℝ) - 3) := by
      have := congrArg (Nat.cast (R := ℝ)) h6; push_cast at this
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    nlinarith only [hR, hdR]
  have hch2 : 2 * (Nat.choose (d - 2) 2 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h2 : 2 * (d - 2).choose 2 = (d - 2) * (d - 3) := by
      have := Nat.descFactorial_eq_factorial_mul_choose (d - 2) 2
      simp [Nat.descFactorial_succ, Nat.factorial] at this
      rw [show d - 2 - 1 = d - 3 by omega] at this
      linarith only [this]
    have hR : 2 * (Nat.choose (d - 2) 2 : ℝ) = ((d : ℝ) - 2) * ((d : ℝ) - 3) := by
      have := congrArg (Nat.cast (R := ℝ)) h2; push_cast at this
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    nlinarith only [hR, hdR]
  have hd3_ge : (599 / 600 : ℝ) * (d : ℝ) ≤ ((d - 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hdR]
  have hnegR : (a_coeff d 3 : ℝ) < 0 := by
    have hP2l_nn : 0 ≤ (d : ℝ) * (6539/10000 * L ^ 2 - 9329/10000 * L - 884/10000) :=
      mul_nonneg hdp.le (by nlinarith only [hL_ge])
    have hmain : (a_coeff d 3 : ℝ) / (d : ℝ) ^ 3 ≤
        -1/6 + 1/(d : ℝ) + pK L / (d : ℝ) + 8 * (pC L / (d : ℝ)) * (pP L / (d : ℝ)) +
          4/3 * (pC L / (d : ℝ)) ^ 3 := by
      rw [a_coeff_three_formula (by omega)]; push_cast
      rw [div_le_iff₀ (pow_pos hdp 3)]
      have ht1 : 2 * (Nat.choose (d - 2) 2 : ℝ) * (C_coeff d 1 : ℝ) ≤ (d : ℝ) ^ 2 * pC L :=
        le_trans (mul_le_mul_of_nonneg_right hch2 hC1_nn) (mul_le_mul_of_nonneg_left hC1 (sq_nonneg _))
      have ht2 : 4 * (599 / 600 : ℝ) * (d : ℝ) ^ 2 *
          (6539/10000 * L ^ 2 - 9329/10000 * L - 884/10000) ≤
          4 * ((d - 3 : ℕ) : ℝ) * (C_coeff d 2 : ℝ) := by
        have hmul := mul_le_mul hd3_ge (le_trans hP2l hC2_ge) hP2l_nn (by positivity)
        linarith only [hmul]
      have ht3 : (C_coeff d 1 : ℝ) * (Psum 2 d : ℝ) ≤ (d : ℝ) * (pC L * pP L) :=
        le_trans (mul_le_mul hC1 hP2u hP2_nn (le_trans hC1_nn hC1))
          (le_of_eq (by dsimp only [pC, pP, L]; ring))
      have ht4 : (C_coeff d 1 : ℝ) ^ 3 ≤ (pC L) ^ 3 := pow_le_pow_left₀ hC1_nn hC1 3
      have hK_ge : pC L - 4 * (599 / 600 : ℝ) * (6539/10000 * L ^ 2 - 9329/10000 * L - 884/10000) +
          8 * (928/10000 * L ^ 3 - 26/10000 * L ^ 2 - 3158/10000 * L + 2109/10000) ≤ pK L := by
        have hL3 : 0 ≤ L ^ 3 := pow_nonneg (by linarith only [hL_ge]) 3
        dsimp only [pC, pK]; nlinarith only [hL3, sq_nonneg L, hL_ge]
      have hK_mul := mul_le_mul_of_nonneg_left hK_ge (sq_nonneg (d : ℝ))
      have hfield : (-1/6 + 1/(d : ℝ) + pK L / (d : ℝ) +
          8 * (pC L / (d : ℝ)) * (pP L / (d : ℝ)) + 4/3 * (pC L / (d : ℝ)) ^ 3) * (d : ℝ) ^ 3 =
          -(d : ℝ) ^ 3 / 6 + (d : ℝ) ^ 2 + (d : ℝ) ^ 2 * pK L +
          8 * (d : ℝ) * (pC L * pP L) + 4/3 * (pC L) ^ 3 := by field_simp [hdp.ne']
      rw [hfield]; linarith only [hch3, hC3_le, hP3u, ht1, ht2, ht3, ht4, hK_mul]
    have hinv : 1 / (d : ℝ) ≤ 1 / 1820 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdR
    have hcp := mul_le_mul hC_bd.2 hP_bd.2 hP_bd.1 (by norm_num)
    have hc3 := pow_le_pow_left₀ hC_bd.1 hC_bd.2 3
    have hdiv_neg : (a_coeff d 3 : ℝ) / (d : ℝ) ^ 3 < 0 := by
      norm_num at hcp hc3; linarith only [hmain, hinv, hK_bd, hcp, hc3]
    exact ((div_neg_iff.1 hdiv_neg).resolve_left (fun h => not_lt.2 (pow_pos hdp 3).le h.2)).1
  exact_mod_cast hnegR

end Permutahedra132213.SingleRepairDisproof
