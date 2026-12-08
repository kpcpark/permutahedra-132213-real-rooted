import Permutahedra132213.PermutahedraZoneOne
import Permutahedra132213.PermutahedraSingleRepairDisproof
import Permutahedra132213.PermutahedraFiniteCertCDQ
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Permutahedra Zone 2 Analytic Base (`PermutahedraZoneTwoBase.lean`)

Self-contained analytic and probabilistic foundation for Zone 2 upper reversed-coordinate
positivity (`a_{d, j} > 0` for `d ≥ 230`, `⌊d/4⌋ < j ≤ d - 2`, tilting ratio
`x = p_{d, m-1} / p_{d, m} ∈ (3/2, 31/2]`), resolving `MainTheorem3Statement` clause 3
in combination with `PermutahedraZoneOne.zone1_pos_d_ge_165`.
-/

namespace Permutahedra132213.ZoneTwo

open Polynomial Finset BigOperators MeasureTheory
open Permutahedra132213
open Permutahedra132213.LowerTailAndBook
open Permutahedra132213.SingleRepairDisproof

/-! ### 1. Weighted `ℓ¹` Polynomial Norm, `JErr`, and `|a_{s, 1}| ≤ s - 1` -/

/-- Weighted `ℓ¹` norm `‖p‖_x = ∑_k |p.coeff k| x^k` for `p ∈ ℚ[X]` and `x ∈ ℝ`. -/
noncomputable def polyNorm (p : Polynomial ℚ) (x : ℝ) : ℝ :=
  ∑ k ∈ p.support, |(p.coeff k : ℝ)| * x ^ k

lemma polyNorm_eq_sum_range {p : Polynomial ℚ} {N : ℕ} (hN : p.natDegree < N) (x : ℝ) :
    polyNorm p x = ∑ k ∈ range N, |(p.coeff k : ℝ)| * x ^ k := by
  unfold polyNorm
  refine Finset.sum_subset
    (fun k hk => mem_range.2 (lt_of_le_of_lt (le_natDegree_of_mem_supp k hk) hN)) ?_
  intro k _ hnk
  have : p.coeff k = 0 := notMem_support_iff.1 hnk
  simp [this]

lemma polyNorm_nonneg (p : Polynomial ℚ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ polyNorm p x :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hx _)

lemma polyNorm_zero (x : ℝ) : polyNorm 0 x = 0 := by simp [polyNorm]

lemma polyNorm_one (x : ℝ) : polyNorm 1 x = 1 := by
  rw [polyNorm_eq_sum_range (N := 1) (by simp)]; simp

lemma polyNorm_C (c : ℚ) (x : ℝ) : polyNorm (C c) x = |(c : ℝ)| := by
  rw [polyNorm_eq_sum_range (N := 1) (by simp)]; simp

lemma polyNorm_X_sub_one {x : ℝ} (hx : 0 ≤ x) : polyNorm (X - 1) x = 1 + x := by
  have h0 : ((X - 1 : Polynomial ℚ).coeff 0) = -1 := by simp
  have h1 : ((X - 1 : Polynomial ℚ).coeff 1) = 1 := by simp [coeff_one, coeff_X]
  rw [polyNorm_eq_sum_range (N := 2) (by compute_degree!),
      show (range 2 : Finset ℕ) = {0, 1} by decide, sum_pair (by decide : (0 : ℕ) ≠ 1),
      h0, h1]
  have : 0 ≤ x := hx
  simp

lemma abs_coeff_mul_pow_le_polyNorm (p : Polynomial ℚ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    |(p.coeff k : ℝ)| * x ^ k ≤ polyNorm p x := by
  by_cases hk : k ∈ p.support
  · exact single_le_sum (fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg hx _)) hk
  · have : p.coeff k = 0 := notMem_support_iff.1 hk
    simp [this, polyNorm_nonneg p hx]

lemma polyNorm_add_le (p q : Polynomial ℚ) {x : ℝ} (hx : 0 ≤ x) :
    polyNorm (p + q) x ≤ polyNorm p x + polyNorm q x := by
  set N := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < N := by omega
  have hq : q.natDegree < N := by omega
  have hpq : (p + q).natDegree < N := lt_of_le_of_lt (natDegree_add_le p q) (by omega)
  rw [polyNorm_eq_sum_range hpq, polyNorm_eq_sum_range hp, polyNorm_eq_sum_range hq,
      ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [coeff_add, Rat.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hx k)

lemma polyNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) {x : ℝ} (hx : 0 ≤ x) :
    polyNorm (∑ i ∈ s, f i) x ≤ ∑ i ∈ s, polyNorm (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyNorm_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hadd := polyNorm_add_le (f a) (∑ i ∈ s, f i) hx
    linarith

lemma polyNorm_mul_le (p q : Polynomial ℚ) {x : ℝ} (hx : 0 ≤ x) :
    polyNorm (p * q) x ≤ polyNorm p x * polyNorm q x := by
  set N := p.natDegree + q.natDegree + 2
  have hp : p.natDegree < N := by omega
  have hq : q.natDegree < N := by omega
  have hpq : (p * q).natDegree < N := lt_of_le_of_lt natDegree_mul_le (by omega)
  rw [polyNorm_eq_sum_range hpq, polyNorm_eq_sum_range hp, polyNorm_eq_sum_range hq,
      Finset.sum_mul_sum, ← Finset.sum_product']
  let f : ℕ × ℕ → ℝ := fun a =>
    (|(p.coeff a.1 : ℝ)| * x ^ a.1) * (|(q.coeff a.2 : ℝ)| * x ^ a.2)
  have hf_nn : ∀ a, 0 ≤ f a := fun a =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hx _))
      (mul_nonneg (abs_nonneg _) (pow_nonneg hx _))
  calc ∑ k ∈ range N, |((p * q).coeff k : ℝ)| * x ^ k
      ≤ ∑ k ∈ range N, ∑ a ∈ antidiagonal k, f a := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Rat.cast_sum]
        have habs : |∑ a ∈ antidiagonal k, ((p.coeff a.1 * q.coeff a.2 : ℚ) : ℝ)| ≤
            ∑ a ∈ antidiagonal k, |((p.coeff a.1 * q.coeff a.2 : ℚ) : ℝ)| :=
          abs_sum_le_sum_abs _ _
        have hmul := mul_le_mul_of_nonneg_right habs (pow_nonneg hx k)
        refine le_trans hmul (le_of_eq ?_)
        calc (∑ a ∈ antidiagonal k, |((p.coeff a.1 * q.coeff a.2 : ℚ) : ℝ)|) * x ^ k
            = ∑ a ∈ antidiagonal k, |((p.coeff a.1 * q.coeff a.2 : ℚ) : ℝ)| * x ^ k :=
              Finset.sum_mul _ _ _
          _ = ∑ a ∈ antidiagonal k, f a := by
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [mem_antidiagonal] at ha; dsimp only [f]
              rw [Rat.cast_mul, abs_mul, ← ha, pow_add]; ring
    _ = ∑ a ∈ (range N).biUnion antidiagonal, f a := by
        rw [sum_biUnion]
        intro k₁ _ k₂ _ hne
        change Disjoint (antidiagonal k₁) (antidiagonal k₂)
        rw [Finset.disjoint_left]; intro a ha1 ha2
        rw [mem_antidiagonal] at ha1 ha2; exact hne (ha1.symm.trans ha2)
    _ ≤ ∑ a ∈ range N ×ˢ range N, f a := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hf_nn a)
        intro a ha; rw [mem_biUnion] at ha; rcases ha with ⟨k, hk, hka⟩
        rw [mem_range] at hk; rw [mem_antidiagonal] at hka
        rw [mem_product, mem_range, mem_range]; omega

lemma polyNorm_pow_le (p : Polynomial ℚ) {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, polyNorm (p ^ k) x ≤ (polyNorm p x) ^ k
  | 0 => by simp [polyNorm_one]
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact le_trans (polyNorm_mul_le _ _ hx)
      (mul_le_mul_of_nonneg_right (polyNorm_pow_le p hx k) (polyNorm_nonneg p hx))

lemma polyNorm_eq_eval_of_nonneg {p : Polynomial ℚ} (hp : ∀ k, 0 ≤ p.coeff k) (x : ℝ) :
    polyNorm p x = p.eval₂ (Rat.castHom ℝ) x := by
  rw [polyNorm_eq_sum_range (N := p.natDegree + 1) (by omega),
      Polynomial.eval₂_eq_sum_range' (f := Rat.castHom ℝ) (p := p) (n := p.natDegree + 1)
        (Nat.lt_succ_self _)]
  refine sum_congr rfl fun k _ => ?_
  simp only [Rat.coe_castHom,
    abs_of_nonneg (show (0 : ℝ) ≤ (p.coeff k : ℝ) by exact_mod_cast hp k)]

lemma polyNorm_C_mul (c : ℚ) (p : Polynomial ℚ) {x : ℝ} (hx : 0 ≤ x) :
    polyNorm (C c * p) x ≤ |(c : ℝ)| * polyNorm p x := by
  simpa [polyNorm_C] using polyNorm_mul_le (C c) p hx

lemma abs_mul_coeff_mul_pow_le_peak (p q : Polynomial ℚ) {x M : ℝ} (hx : 0 ≤ x)
    (hM : ∀ r, |(p.coeff r : ℝ)| * x ^ r ≤ M) (k : ℕ) :
    |((p * q).coeff k : ℝ)| * x ^ k ≤ M * polyNorm q x := by
  have hMnn : 0 ≤ M := le_trans (mul_nonneg (abs_nonneg _) (pow_nonneg hx 0)) (hM 0)
  rw [coeff_mul, Rat.cast_sum]
  calc |∑ a ∈ antidiagonal k, ((p.coeff a.1 * q.coeff a.2 : ℚ) : ℝ)| * x ^ k
      ≤ (∑ a ∈ antidiagonal k, |((p.coeff a.1 * q.coeff a.2 : ℚ) : ℝ)|) * x ^ k :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hx k)
    _ = ∑ a ∈ antidiagonal k,
          (|(p.coeff a.1 : ℝ)| * x ^ a.1) * (|(q.coeff a.2 : ℝ)| * x ^ a.2) := by
        rw [sum_mul]; refine Finset.sum_congr rfl fun a ha => ?_
        rw [mem_antidiagonal] at ha; rw [Rat.cast_mul, abs_mul, ← ha, pow_add]; ring
    _ ≤ ∑ a ∈ antidiagonal k, M * (|(q.coeff a.2 : ℝ)| * x ^ a.2) :=
        sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (hM a.1) (mul_nonneg (abs_nonneg _) (pow_nonneg hx _))
    _ = M * ∑ j ∈ range (k + 1), |(q.coeff j : ℝ)| * x ^ j := by
        rw [← mul_sum]; congr 1
        refine sum_bij (fun a _ => a.2) ?_ ?_ ?_ ?_
        · intro a ha; rw [mem_antidiagonal] at ha; rw [mem_range]; omega
        · intro a₁ h₁ a₂ h₂ he; rw [mem_antidiagonal] at h₁ h₂
          exact Prod.ext (by omega) he
        · intro j hj; rw [mem_range] at hj
          exact ⟨(k - j, j), mem_antidiagonal.2 (by omega), rfl⟩
        · intro _ _; rfl
    _ ≤ M * polyNorm q x := by
        refine mul_le_mul_of_nonneg_left ?_ hMnn
        set N := max (k + 1) (q.natDegree + 1)
        rw [polyNorm_eq_sum_range (N := N) (by omega)]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          fun _ _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hx _)

/-- Non-primitive (`h ≥ 2`) divisor error part of `J_n(z)`. -/
noncomputable def JErr (n : ℕ) : Polynomial ℚ :=
  if n = 0 then 0
  else
    ∑ h ∈ n.divisors.erase 1,
      C ((h.totient : ℚ) / ((h * h : ℕ) : ℚ)) * (X - 1) ^ (n - n / h) * PKernel (n / h)

lemma JPoly_eq_PKernel_add_JErr {n : ℕ} (hn : 1 ≤ n) :
    JPoly n = PKernel n + JErr n := by
  unfold JPoly JErr
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.2 (by omega)
  rw [← Finset.add_sum_erase _ _ h1]
  simp [Nat.totient_one]

lemma polyNorm_JErr_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    polyNorm (JErr n) x ≤
      ∑ h ∈ n.divisors.erase 1,
        ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) * (1 + x) ^ (n - n / h) *
          (PKernel (n / h)).eval₂ (Rat.castHom ℝ) x := by
  unfold JErr; simp only [show n ≠ 0 by omega, ↓reduceIte]
  refine le_trans (polyNorm_sum_le _ _ hx) (sum_le_sum fun h _ => ?_)
  have h1 := polyNorm_mul_le
    (C ((h.totient : ℚ) / ((h * h : ℕ) : ℚ)) * (X - 1) ^ (n - n / h)) (PKernel (n / h)) hx
  have h2 := polyNorm_C_mul ((h.totient : ℚ) / ((h * h : ℕ) : ℚ)) ((X - 1) ^ (n - n / h)) hx
  have h3 := polyNorm_pow_le (X - 1) hx (n - n / h)
  rw [polyNorm_X_sub_one hx] at h3
  have hP : polyNorm (PKernel (n / h)) x = (PKernel (n / h)).eval₂ (Rat.castHom ℝ) x :=
    polyNorm_eq_eval_of_nonneg (PKernel_coeff_nonneg (n / h)) x
  rw [hP] at h1
  have hPnn : 0 ≤ (PKernel (n / h)).eval₂ (Rat.castHom ℝ) x := by
    rw [← hP]; exact polyNorm_nonneg _ hx
  have hcast : |(((h.totient : ℚ) / ((h * h : ℕ) : ℚ) : ℚ) : ℝ)| =
      (h.totient : ℝ) / ((h * h : ℕ) : ℝ) := by
    rw [abs_of_nonneg (by positivity)]; push_cast; rfl
  rw [hcast] at h2
  exact le_trans h1 (mul_le_mul_of_nonneg_right
    (le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))) hPnn)

lemma polyNorm_JPoly_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    polyNorm (JPoly n) x ≤
      (PKernel n).eval₂ (Rat.castHom ℝ) x + polyNorm (JErr n) x := by
  rw [JPoly_eq_PKernel_add_JErr hn]
  refine le_trans (polyNorm_add_le _ _ hx) ?_
  rw [polyNorm_eq_eval_of_nonneg (PKernel_coeff_nonneg n) x]

/-- Exact elementary bound `|a_{s, 1}| ≤ s - 1` for `s ≥ 1` (`a_{s,1} = 2 C_{s,1} - (s - 1)`). -/
lemma neg_a_coeff_one_le {s : ℕ} (hs : 1 ≤ s) :
    -(a_coeff s 1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by
  have hf := a_coeff_one_formula (d := s) hs
  have hc_nn : (0 : ℚ) ≤ C_coeff s 1 := C_coeff_nonneg s 1
  have hq : -a_coeff s 1 ≤ ((s - 1 : ℕ) : ℚ) := by linarith
  exact_mod_cast hq

lemma PKernel_eval₂_eq_prod {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (PKernel n).eval₂ (Rat.castHom ℝ) x =
      ((n * n * (n - 1).factorial : ℕ) : ℝ)⁻¹ *
        ∏ q ∈ Ico 1 n, (((2 * n - q : ℕ) : ℝ) + (q : ℝ) * x) := by
  unfold PKernel; simp only [show n ≠ 0 by omega, ↓reduceIte]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C,
      show eval₂ (Rat.castHom ℝ) x (∏ q ∈ Ico 1 n, (C ((2 * n - q : ℕ) : ℚ) + C (q : ℚ) * X)) =
        ∏ q ∈ Ico 1 n, eval₂ (Rat.castHom ℝ) x (C ((2 * n - q : ℕ) : ℚ) + C (q : ℚ) * X) from
        map_prod (Polynomial.eval₂RingHom (Rat.castHom ℝ) x) _ _]
  simp only [Rat.coe_castHom, Rat.cast_inv, Rat.cast_natCast]
  congr 1; refine prod_congr rfl fun q _ => ?_
  simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X]

lemma PKernel_eval₂_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    0 < (PKernel n).eval₂ (Rat.castHom ℝ) x := by
  rw [PKernel_eval₂_eq_prod hn]
  have hd_pos : (0 : ℝ) < ((n * n * (n - 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (show 0 < n by omega) (show 0 < n by omega))
      (Nat.factorial_pos (n - 1))
  refine mul_pos (inv_pos.2 hd_pos) (prod_pos fun q hq => ?_)
  rw [mem_Ico] at hq
  have h1 : (0 : ℝ) < ((2 * n - q : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n - q by omega)
  have h2 : (0 : ℝ) ≤ (q : ℝ) * x := mul_nonneg (Nat.cast_nonneg q) hx
  linarith

/-! ### 2. Limiting Functions `lamInf`, `muInf`, `varInf` and Exact Calculus -/

/-- Limiting exponential growth rate `λ(x) = exp(((x+1) log(x+1) - 2 log 2) / (x - 1))` (`x > 1`). -/
noncomputable def lamInf (x : ℝ) : ℝ :=
  Real.exp (((x + 1) * Real.log (x + 1) - 2 * Real.log 2) / (x - 1))

/-- Limiting normalized mean `μ_∞(x) = (x / (x - 1)) (1 - (2 / (x - 1)) log((x + 1) / 2))`. -/
noncomputable def muInf (x : ℝ) : ℝ :=
  (x / (x - 1)) * (1 - (2 / (x - 1)) * Real.log ((x + 1) / 2))

/-- Limiting normalized variance `v_∞(x)`. -/
noncomputable def varInf (x : ℝ) : ℝ :=
  (x / (x - 1) ^ 3) * (2 * (x + 1) * Real.log ((x + 1) / 2) - (x - 1) * (3 * x + 1) / (x + 1))

lemma lamInf_pos (x : ℝ) : 0 < lamInf x := Real.exp_pos _

lemma log_lamInf (x : ℝ) :
    Real.log (lamInf x) = ((x + 1) * Real.log (x + 1) - 2 * Real.log 2) / (x - 1) :=
  Real.log_exp _

lemma integral_theta_eq_muInf {x : ℝ} (hx : 1 < x) :
    ∫ u in (0 : ℝ)..1, (u * x) / (2 + (x - 1) * u) = muInf x := by
  let F : ℝ → ℝ := fun u =>
    (x / (x - 1)) * (u - (2 / (x - 1)) * Real.log (2 + (x - 1) * u))
  have hxm1 : x - 1 ≠ 0 := by linarith
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((u * x) / (2 + (x - 1) * u)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hpos : 0 < 2 + (x - 1) * u := by nlinarith [hu.1, hu.2]
    have hlin : HasDerivAt (fun t : ℝ => 2 + (x - 1) * t) (x - 1) u := by
      have := ((hasDerivAt_id u).const_mul (x - 1)).const_add 2
      rwa [mul_one] at this
    have hlog : HasDerivAt (fun t : ℝ => Real.log (2 + (x - 1) * t))
        ((x - 1) / (2 + (x - 1) * u)) u := hlin.log hpos.ne'
    have hF := ((hasDerivAt_id u).sub (hlog.const_mul (2 / (x - 1)))).const_mul (x / (x - 1))
    have heq : (x / (x - 1)) * (1 - (2 / (x - 1)) * ((x - 1) / (2 + (x - 1) * u))) =
        (u * x) / (2 + (x - 1) * u) := by field_simp [hxm1, hpos.ne']; ring
    exact heq ▸ hF
  have hcont : ContinuousOn (fun u : ℝ => (u * x) / (2 + (x - 1) * u)) (Set.uIcc 0 1) := by
    refine ContinuousOn.div (continuousOn_id.mul continuousOn_const)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hu
    change 2 + (x - 1) * u ≠ 0; nlinarith [hu.1, hu.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]; unfold muInf
  rw [show 2 + (x - 1) * 1 = x + 1 by ring, show 2 + (x - 1) * 0 = 2 by ring,
      Real.log_div (by linarith) (by norm_num)]
  ring

lemma hasDerivAt_log_lamInf {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t => Real.log (lamInf t)) (muInf x / x) x := by
  have hxm1 : x - 1 ≠ 0 := by linarith
  have hxp1 : 0 < x + 1 := by linarith
  have hnum : HasDerivAt (fun t => (t + 1) * Real.log (t + 1) - 2 * Real.log 2)
      (Real.log (x + 1) + 1) x := by
    have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
    have h2 : HasDerivAt (fun t : ℝ => Real.log (t + 1)) (1 / (x + 1)) x := h1.log hxp1.ne'
    have hm := (h1.mul h2).sub_const (2 * Real.log 2)
    have heq : 1 * Real.log (x + 1) + (x + 1) * (1 / (x + 1)) = Real.log (x + 1) + 1 := by
      field_simp [hxp1.ne']
    exact heq ▸ hm
  have hden : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hq := hnum.div hden hxm1
  have heq : ((Real.log (x + 1) + 1) * (x - 1) -
      ((x + 1) * Real.log (x + 1) - 2 * Real.log 2) * 1) / (x - 1) ^ 2 = muInf x / x := by
    unfold muInf; rw [Real.log_div hxp1.ne' (by norm_num)]
    field_simp [hxm1, show x ≠ 0 by linarith]; ring
  have hfn : (fun t => Real.log (lamInf t)) =
      (fun t => ((t + 1) * Real.log (t + 1) - 2 * Real.log 2) / (t - 1)) := by
    ext t; exact log_lamInf t
  rw [hfn]; exact heq ▸ hq

lemma muInf_gt_quarter {x : ℝ} (hx : 1 < x) : (1 / 4 : ℝ) < muInf x := by
  rw [← integral_theta_eq_muInf hx]
  have hq : ∫ u in (0 : ℝ)..1, u / 2 = (1 / 4 : ℝ) := by
    rw [intervalIntegral.integral_div]
    have hid : ∫ u in (0 : ℝ)..1, u = (1 / 2 : ℝ) := by
      have := integral_pow (a := (0 : ℝ)) (b := 1) 1
      simp only [pow_one, one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero, Nat.cast_one] at this
      linarith
    linarith
  rw [← hq]
  have hcont : ContinuousOn (fun u : ℝ => u * x / (2 + (x - 1) * u)) (Set.Icc 0 1) := by
    refine ContinuousOn.div (continuousOn_id.mul continuousOn_const)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun u hu => ?_
    change 2 + (x - 1) * u ≠ 0; nlinarith [hu.1, hu.2]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1) (continuousOn_id.div_const 2) hcont
    (fun u hu => by
      have hd : 0 < 2 + (x - 1) * u := by nlinarith [hu.1, hu.2]
      rw [div_le_div_iff₀ (by norm_num) hd]
      have hfac : u * x * 2 - u * (2 + (x - 1) * u) = u * (x - 1) * (2 - u) := by ring
      have hnn : 0 ≤ u * (x - 1) * (2 - u) :=
        mul_nonneg (mul_nonneg hu.1.le (by linarith)) (by linarith [hu.2])
      linarith)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
      have hd : 0 < 2 + (x - 1) * (1 / 2) := by linarith
      rw [div_lt_div_iff₀ (by norm_num) hd]; nlinarith⟩

lemma muInf_div_x_le_inv_add_one {x : ℝ} (hx : 1 < x) :
    muInf x / x ≤ (x + 1)⁻¹ := by
  have hx0 : 0 < x := by linarith
  rw [← integral_theta_eq_muInf hx, ← intervalIntegral.integral_div]
  have hconst : ∫ _u in (0 : ℝ)..1, (x + 1)⁻¹ = (x + 1)⁻¹ := by simp
  rw [← hconst]
  have hcont : ContinuousOn (fun u : ℝ => u * x / (2 + (x - 1) * u) / x) (Set.uIcc 0 1) := by
    refine ContinuousOn.div (ContinuousOn.div (continuousOn_id.mul continuousOn_const)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun u hu => ?_)
      continuousOn_const (fun _ _ => hx0.ne')
    rw [Set.uIcc_of_le (by norm_num)] at hu
    change 2 + (x - 1) * u ≠ 0; nlinarith [hu.1, hu.2]
  refine intervalIntegral.integral_mono_on (by norm_num) hcont.intervalIntegrable
    continuousOn_const.intervalIntegrable fun u hu => ?_
  have hd : 0 < 2 + (x - 1) * u := by nlinarith [hu.1, hu.2]
  rw [div_div, mul_div_mul_right _ _ hx0.ne', ← one_div, div_le_div_iff₀ hd (by linarith)]
  nlinarith [hu.1, hu.2]

lemma lamInf_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : lamInf x ≤ lamInf y := by
  rw [← Real.exp_log (lamInf_pos x), ← Real.exp_log (lamInf_pos y)]
  apply Real.exp_le_exp.2
  have hm : MonotoneOn (fun t => Real.log (lamInf t)) (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
    · intro t ht; exact (hasDerivAt_log_lamInf (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      exact (hasDerivAt_log_lamInf (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(hasDerivAt_log_lamInf (by linarith [ht.1])).deriv]
      have := muInf_gt_quarter (by linarith [ht.1] : 1 < t)
      exact div_nonneg (by linarith) (by linarith [ht.1])
  exact hm ⟨le_refl x, hxy⟩ ⟨hxy, le_refl y⟩ hxy

lemma rho_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (1 + x) / lamInf x ≤ (1 + y) / lamInf y := by
  have hf : ∀ t : ℝ, 1 < t →
      HasDerivAt (fun s => Real.log (1 + s) - Real.log (lamInf s))
        ((1 + t)⁻¹ - muInf t / t) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log (show 1 + id t ≠ 0 by simp; linarith)
    rw [one_div] at h1
    exact h1.sub (hasDerivAt_log_lamInf ht)
  have hm : MonotoneOn (fun s => Real.log (1 + s) - Real.log (lamInf s)) (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
    · intro t ht; exact (hf t (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht; exact (hf t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(hf t (by linarith [ht.1])).deriv]
      have := muInf_div_x_le_inv_add_one (by linarith [ht.1] : 1 < t)
      rw [add_comm 1 t]; linarith
  have hlog : Real.log (1 + x) - Real.log (lamInf x) ≤ Real.log (1 + y) - Real.log (lamInf y) :=
    hm ⟨le_refl x, hxy⟩ ⟨hxy, le_refl y⟩ hxy
  rw [← Real.log_div (by linarith) (lamInf_pos x).ne',
      ← Real.log_div (by linarith) (lamInf_pos y).ne'] at hlog
  exact (Real.log_le_log_iff (div_pos (by linarith) (lamInf_pos x))
    (div_pos (by linarith) (lamInf_pos y))).1 hlog

lemma x_div_lamInf_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    x / lamInf x ≤ y / lamInf y := by
  have hf : ∀ t : ℝ, 1 < t →
      HasDerivAt (fun s => Real.log s - Real.log (lamInf s)) (t⁻¹ - muInf t / t) t := fun t ht =>
    (Real.hasDerivAt_log (by linarith)).sub (hasDerivAt_log_lamInf ht)
  have hm : MonotoneOn (fun s => Real.log s - Real.log (lamInf s)) (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
    · intro t ht; exact (hf t (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht; exact (hf t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(hf t (by linarith [ht.1])).deriv]
      have h1 := muInf_div_x_le_inv_add_one (by linarith [ht.1] : 1 < t)
      have h2 : (t + 1)⁻¹ ≤ t⁻¹ := inv_anti₀ (by linarith [ht.1]) (by linarith)
      linarith
  have hlog : Real.log x - Real.log (lamInf x) ≤ Real.log y - Real.log (lamInf y) :=
    hm ⟨le_refl x, hxy⟩ ⟨hxy, le_refl y⟩ hxy
  rw [← Real.log_div (by linarith) (lamInf_pos x).ne',
      ← Real.log_div (by linarith) (lamInf_pos y).ne'] at hlog
  exact (Real.log_le_log_iff (div_pos (by linarith) (lamInf_pos x))
    (div_pos (by linarith) (lamInf_pos y))).1 hlog

lemma x_div_lamInf_pow4_anti {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    y / lamInf y ^ 4 ≤ x / lamInf x ^ 4 := by
  have hf : ∀ t : ℝ, 1 < t →
      HasDerivAt (fun s => Real.log s - 4 * Real.log (lamInf s))
        ((1 - 4 * muInf t) / t) t := fun t ht => by
    have hd := (Real.hasDerivAt_log (by linarith)).sub ((hasDerivAt_log_lamInf ht).const_mul 4)
    have heq : t⁻¹ - 4 * (muInf t / t) = (1 - 4 * muInf t) / t := by
      field_simp [show t ≠ 0 by linarith]
    exact heq ▸ hd
  have hm : AntitoneOn (fun s => Real.log s - 4 * Real.log (lamInf s)) (Set.Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x y) ?_ ?_ ?_
    · intro t ht; exact (hf t (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht; exact (hf t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(hf t (by linarith [ht.1])).deriv]
      have := muInf_gt_quarter (by linarith [ht.1] : 1 < t)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [ht.1])
  have hlog : Real.log y - 4 * Real.log (lamInf y) ≤ Real.log x - 4 * Real.log (lamInf x) :=
    hm ⟨le_refl x, hxy⟩ ⟨hxy, le_refl y⟩ hxy
  have hrew : ∀ t : ℝ, 1 < t →
      Real.log (t / lamInf t ^ 4) = Real.log t - 4 * Real.log (lamInf t) := fun t ht => by
    rw [Real.log_div (by linarith) (pow_pos (lamInf_pos t) 4).ne', Real.log_pow]; push_cast; ring
  rw [← hrew y (by linarith), ← hrew x hx] at hlog
  exact (Real.log_le_log_iff (div_pos (by linarith) (pow_pos (lamInf_pos y) 4))
    (div_pos (by linarith) (pow_pos (lamInf_pos x) 4))).1 hlog

lemma integral_psi_eq_varInf {x : ℝ} (hx : 1 < x) :
    ∫ u in (0 : ℝ)..1, (u * x * (2 - u)) / (2 + (x - 1) * u) ^ 2 = varInf x := by
  let F : ℝ → ℝ := fun u =>
    (x / (x - 1) ^ 3) * (-(2 + (x - 1) * u) + 2 * (x + 1) * Real.log (2 + (x - 1) * u) +
      4 * x * (2 + (x - 1) * u)⁻¹)
  have hxm1 : x - 1 ≠ 0 := by linarith
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((u * x * (2 - u)) / (2 + (x - 1) * u) ^ 2) u := by
    intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu
    have hpos : 0 < 2 + (x - 1) * u := by nlinarith [hu.1, hu.2]
    have hlin : HasDerivAt (fun t : ℝ => 2 + (x - 1) * t) (x - 1) u := by
      have := ((hasDerivAt_id u).const_mul (x - 1)).const_add 2; rwa [mul_one] at this
    have hlog : HasDerivAt (fun t : ℝ => Real.log (2 + (x - 1) * t))
        ((x - 1) / (2 + (x - 1) * u)) u := hlin.log hpos.ne'
    have hinv : HasDerivAt (fun t : ℝ => 4 * x * (2 + (x - 1) * t)⁻¹)
        (4 * x * (-(x - 1) / (2 + (x - 1) * u) ^ 2)) u := (hlin.inv hpos.ne').const_mul (4 * x)
    have hF := ((hlin.neg.add (hlog.const_mul (2 * (x + 1)))).add hinv).const_mul (x / (x - 1) ^ 3)
    have heq : (x / (x - 1) ^ 3) * (-(x - 1) + 2 * (x + 1) * ((x - 1) / (2 + (x - 1) * u)) +
        4 * x * (-(x - 1) / (2 + (x - 1) * u) ^ 2)) =
        (u * x * (2 - u)) / (2 + (x - 1) * u) ^ 2 := by
      field_simp [hxm1, hpos.ne']; ring
    exact heq ▸ hF
  have hcont : ContinuousOn (fun u : ℝ => (u * x * (2 - u)) / (2 + (x - 1) * u) ^ 2) (Set.uIcc 0 1) := by
    refine ContinuousOn.div
      ((continuousOn_id.mul continuousOn_const).mul (continuousOn_const.sub continuousOn_id))
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2) fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hu
    change (2 + (x - 1) * u) ^ 2 ≠ 0
    exact (sq_pos_of_pos (by nlinarith [hu.1, hu.2])).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]; unfold varInf
  rw [show 2 + (x - 1) * 1 = x + 1 by ring, show 2 + (x - 1) * 0 = 2 by ring,
      Real.log_div (by linarith) (by norm_num)]
  field_simp [hxm1, show x + 1 ≠ 0 by linarith]; ring

lemma varInf_ratio_sandwich {a b x : ℝ} (ha : 1 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    (a / b) * varInf b ≤ varInf x ∧ varInf x ≤ (b / a) * varInf a := by
  have hx : 1 < x := by linarith
  have hb : 1 < b := by linarith
  have hci : ∀ t : ℝ, 1 < t →
      IntervalIntegrable (fun u : ℝ => (u * t * (2 - u)) / (2 + (t - 1) * u) ^ 2) volume 0 1 := by
    intro t ht
    refine (ContinuousOn.div
      ((continuousOn_id.mul continuousOn_const).mul (continuousOn_const.sub continuousOn_id))
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2) fun u hu => ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)] at hu
    change (2 + (t - 1) * u) ^ 2 ≠ 0
    exact (sq_pos_of_pos (by nlinarith [hu.1, hu.2])).ne'
  rw [← integral_psi_eq_varInf hx, ← integral_psi_eq_varInf ha, ← integral_psi_eq_varInf hb]
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((hci b hb).const_mul _) (hci x hx) fun u hu => ?_
    have hdx : 0 < 2 + (x - 1) * u := by nlinarith [hu.1, hu.2]
    have hnum : 0 ≤ u * (2 - u) := mul_nonneg hu.1 (by linarith [hu.2])
    rw [show (a / b) * (u * b * (2 - u) / (2 + (b - 1) * u) ^ 2) =
        u * a * (2 - u) / (2 + (b - 1) * u) ^ 2 by field_simp [show b ≠ 0 by linarith]]
    exact div_le_div₀ (by nlinarith) (by nlinarith) (sq_pos_of_pos hdx)
      (pow_le_pow_left₀ hdx.le (by nlinarith [hu.1]) 2)
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hci x hx) ((hci a ha).const_mul _) fun u hu => ?_
    have hda : 0 < 2 + (a - 1) * u := by nlinarith [hu.1, hu.2]
    have hnum : 0 ≤ u * (2 - u) := mul_nonneg hu.1 (by linarith [hu.2])
    rw [show (b / a) * (u * a * (2 - u) / (2 + (a - 1) * u) ^ 2) =
        u * b * (2 - u) / (2 + (a - 1) * u) ^ 2 by field_simp [show a ≠ 0 by linarith]]
    exact div_le_div₀ (by nlinarith) (by nlinarith) (sq_pos_of_pos hda)
      (pow_le_pow_left₀ hda.le (by nlinarith [hu.1]) 2)

/-- Auxiliary function `varSign x` whose sign is opposite to `varInf' x`. -/
noncomputable def varSign (x : ℝ) : ℝ :=
  Real.log ((x + 1) / 2) -
    (x - 1) * (5 * x ^ 3 + 9 * x ^ 2 + 9 * x + 1) / (2 * (x + 1) ^ 2 * (x ^ 2 + 4 * x + 1))

lemma hasDerivAt_varInf {x : ℝ} (hx : 1 < x) :
    HasDerivAt varInf (-2 * (x ^ 2 + 4 * x + 1) / (x - 1) ^ 4 * varSign x) x := by
  have hxm1 : x - 1 ≠ 0 := by linarith
  have hxp1 : x + 1 ≠ 0 := by linarith
  have hq : x ^ 2 + 4 * x + 1 ≠ 0 := by nlinarith
  have hL : HasDerivAt (fun t => Real.log ((t + 1) / 2)) ((1 / 2) / ((x + 1) / 2)) x :=
    (((hasDerivAt_id x).add_const 1).div_const 2).log (by linarith : (x + 1) / 2 ≠ 0)
  have hA : HasDerivAt (fun t => t / (t - 1) ^ 3)
      ((1 * (x - 1) ^ 3 - x * (↑3 * (x - 1) ^ (3 - 1) * 1)) / ((x - 1) ^ 3) ^ 2) x :=
    (hasDerivAt_id x).div (((hasDerivAt_id x).sub_const 1).pow 3) (pow_ne_zero 3 hxm1)
  have hB1 := (((hasDerivAt_id x).add_const 1).const_mul 2).mul hL
  have hB2 := (((hasDerivAt_id x).sub_const 1).mul
    (((hasDerivAt_id x).const_mul 3).add_const 1)).div ((hasDerivAt_id x).add_const 1) hxp1
  have hmul := hA.mul (hB1.sub hB2)
  refine hmul.congr_deriv ?_
  dsimp only [id_eq, Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
  unfold varSign; push_cast; field_simp [hxm1, hxp1, hq]; ring

lemma hasDerivAt_varSign {x : ℝ} (hx : 1 < x) :
    HasDerivAt varSign
      ((x - 1) ^ 3 * (x + 2) * (x ^ 2 - 2 * x - 1) /
        ((x + 1) ^ 3 * (x ^ 2 + 4 * x + 1) ^ 2)) x := by
  have hxp1 : x + 1 ≠ 0 := by linarith
  have hq : x ^ 2 + 4 * x + 1 ≠ 0 := by nlinarith
  have hL := (((hasDerivAt_id x).add_const 1).div_const 2).log (by linarith : (x + 1) / 2 ≠ 0)
  have hnum := ((hasDerivAt_id x).sub_const 1).mul
    ((((((hasDerivAt_id x).pow 3).const_mul 5).add (((hasDerivAt_id x).pow 2).const_mul 9)).add
      ((hasDerivAt_id x).const_mul 9)).add_const 1)
  have hden := ((((hasDerivAt_id x).add_const 1).pow 2).const_mul 2).mul
    ((((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul 4)).add_const 1)
  have hden0 : 2 * (x + 1) ^ 2 * (x ^ 2 + 4 * x + 1) ≠ 0 := by
    have : 0 < x + 1 := by linarith
    have : 0 < x ^ 2 + 4 * x + 1 := by nlinarith
    positivity
  have hsub := hL.sub (hnum.div hden hden0)
  refine hsub.congr_deriv ?_
  dsimp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
  push_cast; field_simp [hxp1, hq]; ring

lemma varInf_mono_on_Ioc_three (hlog2 : Real.log 2 ≤ 61 / 88) :
    MonotoneOn varInf (Set.Ioc 1 3) := by
  have hsign : ∀ x ∈ Set.Ioc (1 : ℝ) 3, varSign x ≤ 0 := by
    intro x hx
    have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    set r : ℝ := 1 + Real.sqrt 2
    have hr1 : 1 < r := by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
    have hr3 : r < 3 := by linarith
    have hr_sq : r ^ 2 - 2 * r - 1 = 0 := by
      dsimp only [r]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hanti : AntitoneOn varSign (Set.Icc 1 r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 1 r) ?_ ?_ ?_
      · intro t ht; refine ContinuousAt.continuousWithinAt ?_; unfold varSign
        have htp : 0 < (t + 1) / 2 := by linarith [ht.1]
        have htp1 : 0 < t + 1 := by linarith [ht.1]
        have htq : 0 < t ^ 2 + 4 * t + 1 := by nlinarith [ht.1]
        have hden0 : 2 * (t + 1) ^ 2 * (t ^ 2 + 4 * t + 1) ≠ 0 :=
          (mul_pos (mul_pos two_pos (sq_pos_of_pos htp1)) htq).ne'
        exact (ContinuousAt.log ((continuousAt_id.add continuousAt_const).div_const 2) htp.ne').sub
          (((continuousAt_id.sub continuousAt_const).mul
            (((((continuousAt_id.pow 3).const_mul 5).add ((continuousAt_id.pow 2).const_mul 9)).add
              (continuousAt_id.const_mul 9)).add continuousAt_const)).div
            ((((continuousAt_id.add continuousAt_const).pow 2).const_mul 2).mul
              (((continuousAt_id.pow 2).add (continuousAt_id.const_mul 4)).add continuousAt_const))
            hden0)
      · intro t ht; rw [interior_Icc] at ht
        exact (hasDerivAt_varSign ht.1).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht; rw [(hasDerivAt_varSign ht.1).deriv]
        have hquad : t ^ 2 - 2 * t - 1 ≤ 0 := by nlinarith [ht.1, ht.2, hr_sq]
        have hden_nn : 0 ≤ (t + 1) ^ 3 * (t ^ 2 + 4 * t + 1) ^ 2 :=
          mul_nonneg (pow_nonneg (by linarith [ht.1]) 3) (sq_nonneg _)
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (pow_nonneg (by linarith [ht.1]) 3) (by linarith [ht.1])) hquad)
          hden_nn
    have hmono : MonotoneOn varSign (Set.Icc r 3) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc r 3) ?_ ?_ ?_
      · intro t ht; exact (hasDerivAt_varSign (by linarith [ht.1])).continuousAt.continuousWithinAt
      · intro t ht
        exact (hasDerivAt_varSign (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht; rw [(hasDerivAt_varSign (by linarith [ht.1])).deriv]
        have hquad : 0 ≤ t ^ 2 - 2 * t - 1 := by nlinarith [ht.1, hr_sq, hr1]
        have hden_nn : 0 ≤ (t + 1) ^ 3 * (t ^ 2 + 4 * t + 1) ^ 2 :=
          mul_nonneg (pow_nonneg (by linarith [ht.1]) 3) (sq_nonneg _)
        exact div_nonneg
          (mul_nonneg (mul_nonneg (pow_nonneg (by linarith [ht.1]) 3) (by linarith [ht.1])) hquad)
          hden_nn
    by_cases hxr : x ≤ r
    · have h1 := hanti ⟨le_refl 1, hr1.le⟩ ⟨hx.1.le, hxr⟩ hx.1.le
      have hv1 : varSign 1 = 0 := by unfold varSign; norm_num
      linarith
    · have h3 := hmono ⟨le_of_not_ge hxr, hx.2⟩ ⟨hr3.le, le_refl 3⟩ hx.2
      have hv3 : varSign 3 ≤ 0 := by unfold varSign; norm_num; linarith
      linarith
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 1 3) ?_ ?_ ?_
  · intro t ht; exact (hasDerivAt_varInf ht.1).continuousAt.continuousWithinAt
  · intro t ht; exact (hasDerivAt_varInf (interior_subset ht).1).differentiableAt.differentiableWithinAt
  · intro t ht; have hti := interior_subset ht; rw [(hasDerivAt_varInf hti.1).deriv]
    exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hti.1]) (by positivity)) (hsign t hti)

lemma varInf_anti_on_Ici_25_8 (hvs : 0 ≤ varSign (25 / 8)) :
    AntitoneOn varInf (Set.Ici (25 / 8)) := by
  have hmono : MonotoneOn varSign (Set.Ici (25 / 8)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · intro t ht; exact (hasDerivAt_varSign (by linarith [Set.mem_Ici.1 ht])).continuousAt.continuousWithinAt
    · intro t ht
      exact (hasDerivAt_varSign (by linarith [Set.mem_Ici.1 (interior_subset ht)])).differentiableAt.differentiableWithinAt
    · intro t ht; have hti := Set.mem_Ici.1 (interior_subset ht)
      rw [(hasDerivAt_varSign (by linarith)).deriv]
      have hden_nn : 0 ≤ (t + 1) ^ 3 * (t ^ 2 + 4 * t + 1) ^ 2 :=
        mul_nonneg (pow_nonneg (by linarith) 3) (sq_nonneg _)
      exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (by linarith))
        (by nlinarith)) hden_nn
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
  · intro t ht; exact (hasDerivAt_varInf (by linarith [Set.mem_Ici.1 ht])).continuousAt.continuousWithinAt
  · intro t ht
    exact (hasDerivAt_varInf (by linarith [Set.mem_Ici.1 (interior_subset ht)])).differentiableAt.differentiableWithinAt
  · intro t ht; have hti := Set.mem_Ici.1 (interior_subset ht)
    rw [(hasDerivAt_varInf (by linarith)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      (le_trans hvs (hmono (Set.mem_Ici.2 le_rfl) hti hti))

/-! ### 3. Stirling/Robbins Upper Bound & Euler–Maclaurin Bounds on `𝔓_n(x)` -/

/-- Robbins upper bound on `log (stirlingSeq n)` for all `n ≥ 1`. -/
lemma log_stirlingSeq_le_robbins {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * (n : ℝ)) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Real.log (Stirling.stirlingSeq k) - Real.log (Stirling.stirlingSeq (k + 1)) ≤
        1 / (12 * (k : ℝ)) - 1 / (12 * ((k + 1 : ℕ) : ℝ)) := fun k hk => by
    have h1 := Stirling.log_stirlingSeq_sdiff_le k
    have heq : 1 / (12 * (k : ℝ) * ((k : ℝ) + 1)) =
        1 / (12 * (k : ℝ)) - 1 / (12 * ((k + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp [show (k : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]; ring
    linarith
  have htel : ∀ m : ℕ, n ≤ m →
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq m) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * (m : ℝ)) := fun m hm => by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm with rfl | hlt
      · simp
      · linarith [ih (by omega), hstep k (by omega)]
  have hlim : Filter.Tendsto
      (fun m : ℕ => Real.log (Stirling.stirlingSeq m) +
        (1 / (12 * (n : ℝ)) - 1 / (12 * (m : ℝ))))
      Filter.atTop (nhds (Real.log (Real.sqrt Real.pi) + 1 / (12 * (n : ℝ)))) := by
    have hl : Filter.Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq m)) Filter.atTop
        (nhds (Real.log (Real.sqrt Real.pi))) :=
      (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
        Stirling.tendsto_stirlingSeq_sqrt_pi
    have hinv : Filter.Tendsto (fun m : ℕ => 1 / (12 * (m : ℝ))) Filter.atTop (nhds 0) := by
      have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 12 : ℝ)
      rw [mul_zero] at this
      exact this.congr fun m => by simp [Function.comp_apply]; ring
    simpa [sub_zero] using hl.add (tendsto_const_nhds.sub hinv)
  exact ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨n, fun m hm => by linarith [htel m hm]⟩)

lemma log_factorial_pred_ge {n : ℕ} (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : ℝ) * Real.log n - n + (1 / 2) * Real.log (2 * Real.pi * n) ≤
      Real.log ((n - 1).factorial : ℝ) := by
  have hst := Stirling.le_factorial_stirling n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf_eq : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (show n ≠ 0 by omega)).symm
  have hlog := Real.log_le_log (by positivity) hst
  rw [hf_eq, Real.log_mul hn0.ne' (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
      Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_pow,
      Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  rw [Nat.cast_sub hn, Nat.cast_one]; linarith

lemma log_factorial_pred_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n - 1).factorial : ℝ) ≤
      ((n - 1 : ℕ) : ℝ) * Real.log n - n + (1 / 2) * Real.log (2 * Real.pi * n) +
        1 / (12 * (n : ℝ)) := by
  have hrob := log_stirlingSeq_le_robbins hn
  unfold Stirling.stirlingSeq at hrob
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf_eq : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (show n ≠ 0 by omega)).symm
  rw [hf_eq, Real.log_div (by positivity) (by positivity),
      Real.log_mul hn0.ne' (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
      Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_pow,
      Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_sqrt Real.pi_pos.le] at hrob
  have h2pn : Real.log (2 * Real.pi * n) = Real.log Real.pi + Real.log (2 * n) := by
    rw [show 2 * Real.pi * (n : ℝ) = Real.pi * (2 * n) by ring,
        Real.log_mul Real.pi_pos.ne' (by positivity)]
  rw [h2pn, Nat.cast_sub hn, Nat.cast_one]; linarith

private lemma log_trap_le {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (Real.log a + Real.log b) / 2 ≤ ((b * Real.log b - b) - (a * Real.log a - a)) / (b - a) := by
  let h : ℝ → ℝ := fun s =>
    ((a + s) * Real.log (a + s) - (a + s)) - (a * Real.log a - a) -
      (s / 2) * (Real.log a + Real.log (a + s))
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) (b - a),
      HasDerivAt h ((Real.log (a + s) - Real.log a - s / (a + s)) / 2) s := fun s hs => by
    have has : 0 < a + s := by linarith [hs.1]
    have hlin : HasDerivAt (fun t : ℝ => a + t) 1 s := (hasDerivAt_id s).const_add a
    have hlg : HasDerivAt (fun t : ℝ => Real.log (a + t)) (1 / (a + s)) s := hlin.log has.ne'
    have h1 := ((hlin.mul hlg).sub hlin).sub_const (a * Real.log a - a)
    have h2 := ((hasDerivAt_id s).div_const 2).mul (hlg.const_add (Real.log a))
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [id_eq]; field_simp [has.ne']; ring
  have hmono : MonotoneOn h (Set.Icc 0 (b - a)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hsi := interior_subset hs; rw [(hd s hsi).deriv]
        have has : 0 < a + s := by linarith [hsi.1]
        have := Real.one_sub_inv_le_log_of_pos (div_pos has ha)
        rw [Real.log_div has.ne' ha.ne', inv_div] at this
        have heq : 1 - a / (a + s) = s / (a + s) := by field_simp [has.ne']; ring
        linarith)
  have := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : (0 : ℝ) ≤ b - a)
  dsimp only [h] at this
  rw [show a + (b - a) = b by ring] at this
  simp only [add_zero, sub_self, zero_div, zero_mul] at this
  rw [le_div_iff₀ (by linarith)]; linarith

private lemma log_trap_err_le {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ((b * Real.log b - b) - (a * Real.log a - a)) / (b - a) - (Real.log a + Real.log b) / 2 ≤
      (b - a) ^ 2 / (12 * a ^ 2) := by
  let M : ℝ := 1 / a ^ 2
  let g : ℝ → ℝ := fun s =>
    ((a + s) * Real.log (a + s) - (a + s)) - (a * Real.log a - a) -
      (s / 2) * (Real.log a + Real.log (a + s)) - s ^ 3 * M / 12
  let gp : ℝ → ℝ := fun s =>
    (Real.log (a + s) - Real.log a - s / (a + s)) / 2 - s ^ 2 * M / 4
  have hgd : ∀ s ∈ Set.Icc (0 : ℝ) (b - a), HasDerivAt g (gp s) s := fun s hs => by
    have has : 0 < a + s := by linarith [hs.1]
    have hlin : HasDerivAt (fun t : ℝ => a + t) 1 s := (hasDerivAt_id s).const_add a
    have hlg : HasDerivAt (fun t : ℝ => Real.log (a + t)) (1 / (a + s)) s := hlin.log has.ne'
    have h1 := ((hlin.mul hlg).sub hlin).sub_const (a * Real.log a - a)
    have h2 := ((hasDerivAt_id s).div_const 2).mul (hlg.const_add (Real.log a))
    have h3 := (((hasDerivAt_id s).pow 3).mul_const M).div_const 12
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    dsimp only [gp, id_eq]; push_cast; field_simp [has.ne']; ring
  have hgpd : ∀ s ∈ Set.Icc (0 : ℝ) (b - a),
      HasDerivAt gp ((s / 2) * (1 / (a + s) ^ 2 - M)) s := fun s hs => by
    have has : 0 < a + s := by linarith [hs.1]
    have hlin : HasDerivAt (fun t : ℝ => a + t) 1 s := (hasDerivAt_id s).const_add a
    have hlg : HasDerivAt (fun t : ℝ => Real.log (a + t)) (1 / (a + s)) s := hlin.log has.ne'
    have hq := (hasDerivAt_id s).div hlin has.ne'
    have h3 := (((hasDerivAt_id s).pow 2).mul_const M).div_const 4
    refine ((((hlg.sub_const (Real.log a)).sub hq).div_const 2).sub h3).congr_deriv ?_
    dsimp only [id_eq]; push_cast; field_simp [has.ne']; ring
  have hgp_anti : AntitoneOn gp (Set.Icc 0 (b - a)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (hgpd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hgpd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hsi := interior_subset hs; rw [(hgpd s hsi).deriv]
        have hle : 1 / (a + s) ^ 2 ≤ M :=
          div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ha) (by nlinarith [hsi.1])
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hsi.1]) (by linarith))
  have hg_anti : AntitoneOn g (Set.Icc 0 (b - a)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hsi := interior_subset hs; rw [(hgd s hsi).deriv]
        have := hgp_anti ⟨le_rfl, by linarith⟩ hsi hsi.1
        dsimp only [gp] at this ⊢; simp at this; linarith)
  have := hg_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : (0 : ℝ) ≤ b - a)
  dsimp only [g, M] at this
  rw [show a + (b - a) = b by ring] at this
  simp only [add_zero, sub_self, zero_div, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at this
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  have hrew : ((b - a) ^ 2 / (12 * a ^ 2) + (Real.log a + Real.log b) / 2) * (b - a) =
      (b - a) / 2 * (Real.log a + Real.log b) + (b - a) ^ 3 * (1 / a ^ 2) / 12 := by ring
  linarith

private lemma sum_trap_id (f : ℕ → ℝ) : ∀ {n : ℕ}, 1 ≤ n →
    ∑ q ∈ range n, (f q + f (q + 1)) / 2 = (f 0 + f n) / 2 + ∑ q ∈ Ico 1 n, f q
  | 0, hn => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    rw [sum_range_succ, sum_trap_id f (by omega : 1 ≤ k + 1),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]; ring

/-- **Sharp Upper Bound on `𝔓_n(x)` (`n ≥ 1`, `x > 1`):**
    `𝔓_n(x) ≤ λ(x)^n / (n^2 √(4 π (1 + x) n))`. -/
lemma PKernel_eval_le_lam {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 < x) :
    (PKernel n).eval₂ (Rat.castHom ℝ) x ≤
      lamInf x ^ n / ((n : ℝ) ^ 2 * Real.sqrt (4 * Real.pi * (1 + x) * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hxm1 : 0 < x - 1 := by linarith
  have hxp1 : 0 < 1 + x := by linarith
  have hpos_lhs := PKernel_eval₂_pos hn (by linarith : (0 : ℝ) ≤ x)
  have hpos_rhs : 0 < lamInf x ^ n / ((n : ℝ) ^ 2 * Real.sqrt (4 * Real.pi * (1 + x) * n)) := by
    have := lamInf_pos x; positivity
  have hfac_pos : ∀ q ∈ Ico 1 n, (0 : ℝ) < ((2 * n - q : ℕ) : ℝ) + (q : ℝ) * x := fun q hq => by
    rw [mem_Ico] at hq
    have : (0 : ℝ) < ((2 * n - q : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n - q by omega)
    nlinarith
  have hd_pos : (0 : ℝ) < ((n * n * (n - 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (show 0 < n by omega) (show 0 < n by omega))
      (Nat.factorial_pos (n - 1))
  rw [← Real.log_le_log_iff hpos_lhs hpos_rhs, PKernel_eval₂_eq_prod hn,
      Real.log_mul (inv_pos.2 hd_pos).ne' (prod_pos hfac_pos).ne',
      Real.log_inv, Real.log_prod fun q hq => (hfac_pos q hq).ne']
  let f : ℕ → ℝ := fun q => Real.log (2 * (n : ℝ) + (x - 1) * (q : ℝ))
  let F : ℕ → ℝ := fun q =>
    let y := 2 * (n : ℝ) + (x - 1) * (q : ℝ)
    (y * Real.log y - y) / (x - 1)
  have hsum_eq : ∑ q ∈ Ico 1 n, Real.log (((2 * n - q : ℕ) : ℝ) + (q : ℝ) * x) =
      ∑ q ∈ Ico 1 n, f q := sum_congr rfl fun q hq => by
    rw [mem_Ico] at hq; dsimp only [f]; congr 1
    rw [Nat.cast_sub (show q ≤ 2 * n by omega)]; push_cast; ring
  have htel : (f 0 + f n) / 2 + ∑ q ∈ Ico 1 n, f q ≤ F n - F 0 := by
    rw [← sum_trap_id f hn, ← sum_range_sub F n]
    refine sum_le_sum fun q _ => ?_; dsimp only [f, F]
    have ha : 0 < 2 * (n : ℝ) + (x - 1) * (q : ℝ) := by positivity
    have hba : 2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ) -
        (2 * (n : ℝ) + (x - 1) * (q : ℝ)) = x - 1 := by push_cast; ring
    have ht := log_trap_le (b := 2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ)) ha (by linarith)
    rw [hba, sub_div] at ht; exact ht
  have hFdiff : F n - F 0 = (n : ℝ) * Real.log n - n + n * Real.log (lamInf x) := by
    dsimp only [F]; rw [log_lamInf]
    rw [show 2 * (n : ℝ) + (x - 1) * (n : ℝ) = (x + 1) * n by ring,
        show 2 * (n : ℝ) + (x - 1) * ((0 : ℕ) : ℝ) = 2 * n by simp,
        Real.log_mul (by linarith) hn0.ne', Real.log_mul (by norm_num) hn0.ne']
    field_simp [hxm1.ne']; ring
  have hfend : (f 0 + f n) / 2 = Real.log n + (1 / 2) * Real.log (2 * (1 + x)) := by
    dsimp only [f]
    rw [show 2 * (n : ℝ) + (x - 1) * ((0 : ℕ) : ℝ) = 2 * n by simp,
        show 2 * (n : ℝ) + (x - 1) * (n : ℝ) = (1 + x) * n by ring,
        Real.log_mul (by norm_num) hn0.ne', Real.log_mul hxp1.ne' hn0.ne',
        Real.log_mul (by norm_num) hxp1.ne']; ring
  have hfac := log_factorial_pred_ge hn; rw [Nat.cast_sub hn, Nat.cast_one] at hfac
  have hcast : Real.log ((n * n * (n - 1).factorial : ℕ) : ℝ) =
      2 * Real.log n + Real.log ((n - 1).factorial : ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
        Real.log_mul hn0.ne' hn0.ne']; ring
  have hrhs : Real.log (lamInf x ^ n / ((n : ℝ) ^ 2 * Real.sqrt (4 * Real.pi * (1 + x) * n))) =
      (n : ℝ) * Real.log (lamInf x) - 2 * Real.log n -
        (1 / 2) * (Real.log (2 * (1 + x)) + Real.log (2 * Real.pi * n)) := by
    rw [Real.log_div (pow_pos (lamInf_pos x) n).ne' (by positivity),
        Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_sqrt (by positivity),
        show 4 * Real.pi * (1 + x) * (n : ℝ) = (2 * (1 + x)) * (2 * Real.pi * n) by ring,
        Real.log_mul (by positivity) (by positivity)]
    push_cast; ring
  rw [hsum_eq, hcast, hrhs]; linarith

/-- **Sharp Upper Bound at `x = 1`:** `𝔓_n(1) ≤ (2 e)^n / (n^2 √(8 π n))` (`n ≥ 1`). -/
lemma PKernel_eval_one_le {n : ℕ} (hn : 1 ≤ n) :
    (PKernel n).eval₂ (Rat.castHom ℝ) 1 ≤
      (2 * Real.exp 1) ^ n / ((n : ℝ) ^ 2 * Real.sqrt (8 * Real.pi * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hval : (PKernel n).eval₂ (Rat.castHom ℝ) 1 =
      ((2 * n : ℝ) ^ (n - 1)) / ((n : ℝ) ^ 2 * ((n - 1).factorial : ℝ)) := by
    rw [PKernel_eval₂_eq_prod hn]
    have hprod : ∏ q ∈ Ico 1 n, (((2 * n - q : ℕ) : ℝ) + (q : ℝ) * 1) = (2 * n : ℝ) ^ (n - 1) := by
      have : ∀ q ∈ Ico 1 n, (((2 * n - q : ℕ) : ℝ) + (q : ℝ) * 1) = 2 * (n : ℝ) := fun q hq => by
        rw [mem_Ico] at hq; rw [Nat.cast_sub (show q ≤ 2 * n by omega)]; push_cast; ring
      rw [prod_congr rfl this, prod_const, Nat.card_Ico]
    rw [hprod]; push_cast; rw [div_eq_inv_mul, sq]
  rw [hval, ← Real.log_le_log_iff (by positivity) (by positivity)]
  have hfac := log_factorial_pred_ge hn; rw [Nat.cast_sub hn, Nat.cast_one] at hfac
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) hn0.ne',
      Real.log_mul (by positivity) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), Real.log_pow,
      Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_sqrt (by positivity),
      show 8 * Real.pi * (n : ℝ) = 4 * (2 * Real.pi * n) by ring,
      Real.log_mul (by norm_num) (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
      Nat.cast_sub hn, Nat.cast_one]
  push_cast; linarith

/-- **Sharp Euler–Maclaurin Lower Bound on `𝔓_n(x)` (`n ≥ 1`, `x > 1`).** -/
lemma PKernel_eval_ge_lam {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 < x) :
    Real.exp (-((1 + (x - 1) ^ 2 / (2 * (x + 1)) +
      (x - 1) ^ 2 / (4 * (n : ℝ))) / (12 * (n : ℝ)))) *
      lamInf x ^ n / ((n : ℝ) ^ 2 * Real.sqrt (4 * Real.pi * (1 + x) * n)) ≤
      (PKernel n).eval₂ (Rat.castHom ℝ) x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hxm1 : 0 < x - 1 := by linarith
  have hxp1 : 0 < 1 + x := by linarith
  have hpos_rhs := PKernel_eval₂_pos hn (by linarith : (0 : ℝ) ≤ x)
  have hpos_lhs : 0 < Real.exp (-((1 + (x - 1) ^ 2 / (2 * (x + 1)) +
      (x - 1) ^ 2 / (4 * (n : ℝ))) / (12 * (n : ℝ)))) *
      lamInf x ^ n / ((n : ℝ) ^ 2 * Real.sqrt (4 * Real.pi * (1 + x) * n)) := by
    have := lamInf_pos x; positivity
  have hfac_pos : ∀ q ∈ Ico 1 n, (0 : ℝ) < ((2 * n - q : ℕ) : ℝ) + (q : ℝ) * x := fun q hq => by
    rw [mem_Ico] at hq
    have : (0 : ℝ) < ((2 * n - q : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n - q by omega)
    nlinarith
  have hd_pos : (0 : ℝ) < ((n * n * (n - 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (show 0 < n by omega) (show 0 < n by omega))
      (Nat.factorial_pos (n - 1))
  rw [← Real.log_le_log_iff hpos_lhs hpos_rhs, PKernel_eval₂_eq_prod hn,
      Real.log_mul (inv_pos.2 hd_pos).ne' (prod_pos hfac_pos).ne',
      Real.log_inv, Real.log_prod fun q hq => (hfac_pos q hq).ne']
  let f : ℕ → ℝ := fun q => Real.log (2 * (n : ℝ) + (x - 1) * (q : ℝ))
  let F : ℕ → ℝ := fun q =>
    let y := 2 * (n : ℝ) + (x - 1) * (q : ℝ)
    (y * Real.log y - y) / (x - 1)
  let err : ℕ → ℝ := fun q => (x - 1) ^ 2 / (12 * (2 * (n : ℝ) + (x - 1) * (q : ℝ)) ^ 2)
  have herr_sum : ∑ q ∈ range n, err q ≤
      ((x - 1) ^ 2 / (2 * (x + 1)) + (x - 1) ^ 2 / (4 * (n : ℝ))) / (12 * (n : ℝ)) := by
    have hsplit : ∑ q ∈ range n, err q = (∑ q ∈ range (n - 1), err (q + 1)) + err 0 := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, sum_range_succ']
    rw [hsplit]
    have h0 : err 0 = (x - 1) ^ 2 / (4 * (n : ℝ)) / (12 * (n : ℝ)) := by
      dsimp only [err]; simp; field_simp [hn0.ne']; ring
    have htel_e : ∀ q : ℕ, err (q + 1) ≤
        ((x - 1) / 12) * (1 / (2 * (n : ℝ) + (x - 1) * (q : ℝ)) -
          1 / (2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ))) := fun q => by
      dsimp only [err]
      have ha : 0 < 2 * (n : ℝ) + (x - 1) * (q : ℝ) := by positivity
      have hb : 0 < 2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ) := by positivity
      have hdiff : ((x - 1) / 12) * (1 / (2 * (n : ℝ) + (x - 1) * (q : ℝ)) -
            1 / (2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ))) =
          (x - 1) ^ 2 / (12 * ((2 * (n : ℝ) + (x - 1) * (q : ℝ)) *
            (2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ)))) := by
        field_simp [ha.ne', hb.ne']; push_cast; ring
      rw [hdiff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by nlinarith [show 2 * (n : ℝ) + (x - 1) * (q : ℝ) ≤
          2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ) by push_cast; linarith])
    have hrest : ∑ q ∈ range (n - 1), err (q + 1) ≤
        (x - 1) ^ 2 / (2 * (x + 1)) / (12 * (n : ℝ)) := by
      calc ∑ q ∈ range (n - 1), err (q + 1)
          ≤ ∑ q ∈ range n, err (q + 1) :=
            sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n 1))
              (fun _ _ _ => by dsimp only [err]; positivity)
        _ ≤ ∑ q ∈ range n, ((x - 1) / 12) * (1 / (2 * (n : ℝ) + (x - 1) * (q : ℝ)) -
              1 / (2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ))) :=
            sum_le_sum fun q _ => htel_e q
        _ = ((x - 1) / 12) * (1 / (2 * (n : ℝ)) - 1 / ((x + 1) * (n : ℝ))) := by
            rw [← mul_sum]; congr 1
            have hneg := sum_range_sub (fun q => 1 / (2 * (n : ℝ) + (x - 1) * (q : ℝ))) n
            have hflip : ∑ q ∈ range n, (1 / (2 * (n : ℝ) + (x - 1) * (q : ℝ)) -
                  1 / (2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ))) =
                -(∑ q ∈ range n, (1 / (2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ)) -
                  1 / (2 * (n : ℝ) + (x - 1) * (q : ℝ)))) := by
              rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
            rw [hflip, hneg]; simp only [Nat.cast_zero, mul_zero, add_zero]
            rw [show 2 * (n : ℝ) + (x - 1) * (n : ℝ) = (x + 1) * (n : ℝ) by ring]; ring
        _ = _ := by field_simp [hn0.ne', show x + 1 ≠ 0 by linarith]; ring
    rw [add_div]; linarith
  have htel : F n - F 0 - ((f 0 + f n) / 2 + ∑ q ∈ Ico 1 n, f q) ≤ ∑ q ∈ range n, err q := by
    rw [← sum_trap_id f hn, ← sum_range_sub F n, ← sum_sub_distrib]
    refine sum_le_sum fun q _ => ?_; dsimp only [f, F, err]
    have ha : 0 < 2 * (n : ℝ) + (x - 1) * (q : ℝ) := by positivity
    have hba : 2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ) -
        (2 * (n : ℝ) + (x - 1) * (q : ℝ)) = x - 1 := by push_cast; ring
    have ht := log_trap_err_le (b := 2 * (n : ℝ) + (x - 1) * ((q + 1 : ℕ) : ℝ)) ha (by linarith)
    rw [hba, sub_div] at ht; exact ht
  have hsum_eq : ∑ q ∈ Ico 1 n, Real.log (((2 * n - q : ℕ) : ℝ) + (q : ℝ) * x) =
      ∑ q ∈ Ico 1 n, f q := sum_congr rfl fun q hq => by
    rw [mem_Ico] at hq; dsimp only [f]; congr 1
    rw [Nat.cast_sub (show q ≤ 2 * n by omega)]; push_cast; ring
  have hFdiff : F n - F 0 = (n : ℝ) * Real.log n - n + n * Real.log (lamInf x) := by
    dsimp only [F]; rw [log_lamInf]
    rw [show 2 * (n : ℝ) + (x - 1) * (n : ℝ) = (x + 1) * n by ring,
        show 2 * (n : ℝ) + (x - 1) * ((0 : ℕ) : ℝ) = 2 * n by simp,
        Real.log_mul (by linarith) hn0.ne', Real.log_mul (by norm_num) hn0.ne']
    field_simp [hxm1.ne']; ring
  have hfend : (f 0 + f n) / 2 = Real.log n + (1 / 2) * Real.log (2 * (1 + x)) := by
    dsimp only [f]
    rw [show 2 * (n : ℝ) + (x - 1) * ((0 : ℕ) : ℝ) = 2 * n by simp,
        show 2 * (n : ℝ) + (x - 1) * (n : ℝ) = (1 + x) * n by ring,
        Real.log_mul (by norm_num) hn0.ne', Real.log_mul hxp1.ne' hn0.ne',
        Real.log_mul (by norm_num) hxp1.ne']; ring
  have hfac := log_factorial_pred_le hn; rw [Nat.cast_sub hn, Nat.cast_one] at hfac
  have hcast : Real.log ((n * n * (n - 1).factorial : ℕ) : ℝ) =
      2 * Real.log n + Real.log ((n - 1).factorial : ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
        Real.log_mul hn0.ne' hn0.ne']; ring
  have hnum_pos : 0 < Real.exp (-((1 + (x - 1) ^ 2 / (2 * (x + 1)) +
      (x - 1) ^ 2 / (4 * (n : ℝ))) / (12 * (n : ℝ)))) * lamInf x ^ n :=
    mul_pos (Real.exp_pos _) (pow_pos (lamInf_pos x) n)
  rw [Real.log_div hnum_pos.ne' (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (pow_pos (lamInf_pos x) n).ne',
      Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_sqrt (by positivity),
      show 4 * Real.pi * (1 + x) * (n : ℝ) = (2 * (1 + x)) * (2 * Real.pi * n) by ring,
      Real.log_mul (by positivity) (by positivity),
      hsum_eq, hcast]
  push_cast
  have hsplit_div : (1 + (x - 1) ^ 2 / (2 * (x + 1)) +
      (x - 1) ^ 2 / (4 * (n : ℝ))) / (12 * (n : ℝ)) =
      1 / (12 * (n : ℝ)) + ((x - 1) ^ 2 / (2 * (x + 1)) +
      (x - 1) ^ 2 / (4 * (n : ℝ))) / (12 * (n : ℝ)) := by ring
  linarith

/-! ### 4. Poisson–Binomial Distribution, Mean & Variance Riemann Bounds -/

/-- Probability generating function `∏_{i} ((1 - p_i) + p_i X)` of a Poisson–binomial sum. -/
noncomputable def pbPoly {r : ℕ} (p : Fin r → ℝ) : Polynomial ℝ :=
  ∏ i : Fin r, (C (1 - p i) + C (p i) * X)

/-- Point mass `P(∑ B_i = k) = [X^k] pbPoly p`. -/
noncomputable def pbPmf {r : ℕ} (p : Fin r → ℝ) (k : ℕ) : ℝ :=
  (pbPoly p).coeff k

lemma pbPoly_zero (p : Fin 0 → ℝ) : pbPoly p = 1 := by simp [pbPoly]

lemma pbPoly_succ {r : ℕ} (p : Fin (r + 1) → ℝ) :
    pbPoly p = pbPoly (fun i : Fin r => p i.castSucc) *
      (C (1 - p (Fin.last r)) + C (p (Fin.last r)) * X) := by
  unfold pbPoly; rw [Fin.prod_univ_castSucc]

lemma pbPmf_succ {r : ℕ} (p : Fin (r + 1) → ℝ) (k : ℕ) :
    pbPmf p k = (1 - p (Fin.last r)) * pbPmf (fun i : Fin r => p i.castSucc) k +
      p (Fin.last r) * (if k = 0 then 0 else pbPmf (fun i : Fin r => p i.castSucc) (k - 1)) := by
  unfold pbPmf; rw [pbPoly_succ, mul_add, coeff_add, mul_comm _ (C _), coeff_C_mul,
    show pbPoly (fun i : Fin r => p i.castSucc) * (C (p (Fin.last r)) * X) =
      C (p (Fin.last r)) * (pbPoly (fun i : Fin r => p i.castSucc) * X) by ring,
    coeff_C_mul]
  rcases k with _ | k' <;> simp [coeff_mul_X]

lemma pbPmf_continuous {r : ℕ} (k : ℕ) : Continuous (fun p : Fin r → ℝ => pbPmf p k) := by
  induction r generalizing k with
  | zero =>
    have : (fun p : Fin 0 → ℝ => pbPmf p k) = fun _ => (1 : Polynomial ℝ).coeff k := by
      ext p; simp [pbPmf, pbPoly_zero]
    rw [this]; exact continuous_const
  | succ r ih =>
    have hfun : (fun p : Fin (r + 1) → ℝ => pbPmf p k) = fun p =>
        (1 - p (Fin.last r)) * pbPmf (fun i : Fin r => p i.castSucc) k +
          p (Fin.last r) * (if k = 0 then 0 else pbPmf (fun i : Fin r => p i.castSucc) (k - 1)) :=
      funext fun p => pbPmf_succ p k
    rw [hfun]
    have hproj : Continuous (fun p : Fin (r + 1) → ℝ => fun i : Fin r => p i.castSucc) :=
      continuous_pi fun i => continuous_apply i.castSucc
    have hlast : Continuous (fun p : Fin (r + 1) → ℝ => p (Fin.last r)) := continuous_apply _
    refine ((continuous_const.sub hlast).mul ((ih k).comp hproj)).add (hlast.mul ?_)
    split_ifs
    · exact continuous_const
    · exact (ih (k - 1)).comp hproj

lemma pbPmf_nonneg {r : ℕ} {p : Fin r → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∀ k, 0 ≤ pbPmf p k := by
  induction r with
  | zero => intro k; unfold pbPmf; rw [pbPoly_zero, coeff_one]; split_ifs <;> norm_num
  | succ r ih =>
    intro k; rw [pbPmf_succ]
    have hq := ih (p := fun i : Fin r => p i.castSucc) fun i => hp i.castSucc
    have hl := hp (Fin.last r)
    refine add_nonneg (mul_nonneg (by linarith) (hq k)) (mul_nonneg hl.1 ?_)
    split_ifs <;> [exact le_rfl; exact hq (k - 1)]

lemma pbPmf_eq_zero_of_gt {r : ℕ} (p : Fin r → ℝ) : ∀ k, r < k → pbPmf p k = 0 := by
  induction r with
  | zero => intro k hk; unfold pbPmf; rw [pbPoly_zero, coeff_one, ite_eq_right (by omega)]
  | succ r ih =>
    intro k hk; rw [pbPmf_succ, ih _ k (by omega), ite_eq_right (by omega), ih _ (k - 1) (by omega)]
    ring

lemma pbPmf_sum_one {r : ℕ} (p : Fin r → ℝ) :
    ∑ k ∈ range (r + 1), pbPmf p k = 1 := by
  induction r with
  | zero => simp [pbPmf, pbPoly_zero]
  | succ r ih =>
    set q : Fin r → ℝ := fun i => p i.castSucc
    set c := p (Fin.last r)
    simp_rw [pbPmf_succ, sum_add_distrib, ← mul_sum]
    have h1 : ∑ k ∈ range (r + 2), pbPmf q k = 1 := by
      rw [sum_range_succ, pbPmf_eq_zero_of_gt q (r + 1) (by omega), add_zero]; exact ih q
    have h2 : ∑ k ∈ range (r + 2), (if k = 0 then (0 : ℝ) else pbPmf q (k - 1)) = 1 := by
      rw [sum_range_succ']; simp [ih q]
    change (1 - c) * ∑ k ∈ range (r + 2), pbPmf q k +
      c * ∑ k ∈ range (r + 2), (if k = 0 then (0 : ℝ) else pbPmf q (k - 1)) = 1
    rw [h1, h2]; ring

lemma pbPmf_mean {r : ℕ} (p : Fin r → ℝ) :
    ∑ k ∈ range (r + 1), (k : ℝ) * pbPmf p k = ∑ i : Fin r, p i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    set q : Fin r → ℝ := fun i => p i.castSucc
    set c := p (Fin.last r)
    have hrew : ∑ k ∈ range (r + 2), (k : ℝ) * pbPmf p k =
        (1 - c) * ∑ k ∈ range (r + 2), (k : ℝ) * pbPmf q k +
        c * ∑ k ∈ range (r + 2), (k : ℝ) * (if k = 0 then 0 else pbPmf q (k - 1)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_; rw [pbPmf_succ]; ring
    rw [hrew]
    have h1 : ∑ k ∈ range (r + 2), (k : ℝ) * pbPmf q k = ∑ i : Fin r, q i := by
      rw [sum_range_succ, pbPmf_eq_zero_of_gt q (r + 1) (by omega), mul_zero, add_zero]; exact ih q
    have h2 : ∑ k ∈ range (r + 2), (k : ℝ) * (if k = 0 then 0 else pbPmf q (k - 1)) =
        (∑ i : Fin r, q i) + 1 := by
      rw [sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have : ∑ k ∈ range (r + 1), ((k : ℝ) + 1) * pbPmf q k =
          (∑ k ∈ range (r + 1), (k : ℝ) * pbPmf q k) + ∑ k ∈ range (r + 1), pbPmf q k := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [this, ih q, pbPmf_sum_one q]
    rw [h1, h2]; ring

lemma pbPmf_var {r : ℕ} (p : Fin r → ℝ) :
    ∑ k ∈ range (r + 1), ((k : ℝ) - ∑ i : Fin r, p i) ^ 2 * pbPmf p k =
      ∑ i : Fin r, p i * (1 - p i) := by
  induction r with
  | zero => simp [pbPmf, pbPoly_zero]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    set q : Fin r → ℝ := fun i => p i.castSucc
    set μ := ∑ i : Fin r, q i
    set c := p (Fin.last r)
    have hrew : ∑ k ∈ range (r + 2), ((k : ℝ) - (μ + c)) ^ 2 * pbPmf p k =
        (1 - c) * ∑ k ∈ range (r + 2), ((k : ℝ) - (μ + c)) ^ 2 * pbPmf q k +
        c * ∑ k ∈ range (r + 2), ((k : ℝ) - (μ + c)) ^ 2 *
          (if k = 0 then 0 else pbPmf q (k - 1)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_; rw [pbPmf_succ]; ring
    rw [hrew]
    have h1 : ∑ k ∈ range (r + 2), ((k : ℝ) - (μ + c)) ^ 2 * pbPmf q k =
        (∑ i : Fin r, q i * (1 - q i)) + c ^ 2 := by
      rw [sum_range_succ, pbPmf_eq_zero_of_gt q (r + 1) (by omega), mul_zero, add_zero]
      have hexp : ∑ k ∈ range (r + 1), ((k : ℝ) - (μ + c)) ^ 2 * pbPmf q k =
          (∑ k ∈ range (r + 1), ((k : ℝ) - μ) ^ 2 * pbPmf q k) -
          2 * c * ((∑ k ∈ range (r + 1), (k : ℝ) * pbPmf q k) - μ * ∑ k ∈ range (r + 1), pbPmf q k) +
          c ^ 2 * ∑ k ∈ range (r + 1), pbPmf q k := by
        rw [mul_sum, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [hexp, ih q, pbPmf_mean q, pbPmf_sum_one q]; ring
    have h2 : ∑ k ∈ range (r + 2), ((k : ℝ) - (μ + c)) ^ 2 *
          (if k = 0 then 0 else pbPmf q (k - 1)) =
        (∑ i : Fin r, q i * (1 - q i)) + (1 - c) ^ 2 := by
      rw [sum_range_succ']; simp only [mul_zero, add_zero, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hexp : ∑ k ∈ range (r + 1), (((k : ℝ) + 1) - (μ + c)) ^ 2 * pbPmf q k =
          (∑ k ∈ range (r + 1), ((k : ℝ) - μ) ^ 2 * pbPmf q k) +
          2 * (1 - c) * ((∑ k ∈ range (r + 1), (k : ℝ) * pbPmf q k) - μ * ∑ k ∈ range (r + 1), pbPmf q k) +
          (1 - c) ^ 2 * ∑ k ∈ range (r + 1), pbPmf q k := by
        rw [mul_sum, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [hexp, ih q, pbPmf_mean q, pbPmf_sum_one q]; ring
    rw [h1, h2]; ring

lemma pbPmf_reverse {r : ℕ} (p : Fin r → ℝ) :
    ∀ k ≤ r, pbPmf (fun i => 1 - p i) (r - k) = pbPmf p k := by
  induction r with
  | zero => intro k hk; obtain rfl : k = 0 := by omega
            simp [pbPmf, pbPoly_zero]
  | succ r ih =>
    intro k hk
    rw [pbPmf_succ (fun i => 1 - p i), pbPmf_succ p]
    simp only [sub_sub_cancel]
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
    · simp only [Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [pbPmf_eq_zero_of_gt _ (r + 1) (by omega),
          show pbPmf (fun i : Fin r => 1 - p i.castSucc) r =
            pbPmf (fun i : Fin r => 1 - p i.castSucc) (r - 0) by simp,
          ih _ 0 (by omega)]; ring
    · rcases eq_or_lt_of_le hk with rfl | hkr
      · simp only [Nat.sub_self, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        rw [pbPmf_eq_zero_of_gt _ (r + 1) (by omega),
            show (0 : ℕ) = r - r by omega, ih _ r (by omega)]; ring
      · rw [ite_eq_right (by omega : r + 1 - k ≠ 0), ite_eq_right (by omega : k ≠ 0),
            show r + 1 - k - 1 = r - k by omega, show r + 1 - k = r - (k - 1) by omega,
            ih _ k (by omega), ih _ (k - 1) (by omega)]
        ring

/-- Bernoulli parameter vector `θ_q = q x / (2n - q + q x)` (`1 ≤ q < n`) for `𝔓_n(x)`. -/
noncomputable def pkProb (n : ℕ) (x : ℝ) (i : Fin (n - 1)) : ℝ :=
  ((i.val + 1 : ℕ) : ℝ) * x /
    (((2 * n - (i.val + 1) : ℕ) : ℝ) + ((i.val + 1 : ℕ) : ℝ) * x)

lemma pkProb_mem_Icc {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (i : Fin (n - 1)) :
    0 ≤ pkProb n x i ∧ pkProb n x i ≤ 1 := by
  unfold pkProb
  have ha : (0 : ℝ) < ((2 * n - (i.val + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * n - (i.val + 1) by omega)
  have hb : (0 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx
  exact ⟨div_nonneg hb (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

lemma pbPmf_pkProb_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    pbPmf (pkProb n x) k =
      ((PKernel n).coeff k : ℝ) * x ^ k / (PKernel n).eval₂ (Rat.castHom ℝ) x := by
  have hPpos := PKernel_eval₂_pos hn hx
  rw [eq_div_iff hPpos.ne']
  have hpoly : C ((PKernel n).eval₂ (Rat.castHom ℝ) x) * pbPoly (pkProb n x) =
      ((PKernel n).map (Rat.castHom ℝ)).comp (C x * X) := by
    rw [PKernel_eval₂_eq_prod hn, pbPoly]
    have hprod_fin : (∏ q ∈ Ico 1 n, (((2 * n - q : ℕ) : ℝ) + (q : ℝ) * x)) =
        ∏ i : Fin (n - 1), (((2 * n - (i.val + 1) : ℕ) : ℝ) + ((i.val + 1 : ℕ) : ℝ) * x) :=
      prod_bij (fun q hq => ⟨q - 1, by rw [mem_Ico] at hq; omega⟩)
        (fun _ _ => mem_univ _)
        (fun q₁ h₁ q₂ h₂ he => by rw [mem_Ico] at h₁ h₂; have := congrArg Fin.val he; dsimp at this; omega)
        (fun i _ => ⟨i.val + 1, mem_Ico.2 (by omega), by ext; simp⟩)
        (fun q hq => by rw [mem_Ico] at hq; simp [show q - 1 + 1 = q by omega])
    rw [hprod_fin, map_mul, map_prod, mul_assoc, ← prod_mul_distrib]
    have hfactor : ∀ i : Fin (n - 1),
        C (((2 * n - (i.val + 1) : ℕ) : ℝ) + ((i.val + 1 : ℕ) : ℝ) * x) *
          (C (1 - pkProb n x i) + C (pkProb n x i) * X) =
        C (((2 * n - (i.val + 1) : ℕ) : ℝ)) + C (((i.val + 1 : ℕ) : ℝ)) * (C x * X) := fun i => by
      unfold pkProb
      have hd : (0 : ℝ) < ((2 * n - (i.val + 1) : ℕ) : ℝ) + ((i.val + 1 : ℕ) : ℝ) * x := by
        have h1 : (0 : ℝ) < ((2 * n - (i.val + 1) : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < 2 * n - (i.val + 1) by omega)
        have h2 : (0 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx
        linarith
      set D : ℝ := ((2 * n - (i.val + 1) : ℕ) : ℝ) + ((i.val + 1 : ℕ) : ℝ) * x
      set θ : ℝ := ((i.val + 1 : ℕ) : ℝ) * x / D
      have h1 : D * (1 - θ) = ((2 * n - (i.val + 1) : ℕ) : ℝ) := by
        dsimp only [θ, D] at hd ⊢; field_simp [hd.ne']; ring
      have h2 : D * θ = ((i.val + 1 : ℕ) : ℝ) * x := by
        dsimp only [θ, D] at hd ⊢; field_simp [hd.ne']
      change C D * (C (1 - θ) + C θ * X) = _
      rw [mul_add, ← C_mul, ← mul_assoc, ← C_mul, h1, h2, C_mul, mul_assoc]
    simp_rw [hfactor]
    unfold PKernel; simp only [show n ≠ 0 by omega, ↓reduceIte]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
    simp only [Rat.coe_castHom, Rat.cast_inv, Rat.cast_natCast]
    congr 1
    refine (prod_bij (fun q hq => (⟨q - 1, by rw [mem_Ico] at hq; omega⟩ : Fin (n - 1)))
      (fun _ _ => mem_univ _)
      (fun q₁ h₁ q₂ h₂ he => by
        rw [mem_Ico] at h₁ h₂; have hval : q₁ - 1 = q₂ - 1 := congrArg Fin.val he; omega)
      (fun i _ => ⟨i.val + 1, mem_Ico.2 (by omega), Fin.ext (by simp)⟩)
      (fun q hq => by
        rw [mem_Ico] at hq
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          Rat.coe_castHom, Rat.cast_natCast, show q - 1 + 1 = q by omega])).symm
  have hc := congrArg (fun P => P.coeff k) hpoly
  rw [coeff_C_mul] at hc
  have hcomp : (((PKernel n).map (Rat.castHom ℝ)).comp (C x * X)).coeff k =
      ((PKernel n).coeff k : ℝ) * x ^ k := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    change (Polynomial.lcoeff ℝ k) _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hsupp : ∀ j ∈ ((PKernel n).map (Rat.castHom ℝ)).support,
        (C (((PKernel n).map (Rat.castHom ℝ)).coeff j) * (C x * X) ^ j).coeff k =
          if j = k then ((PKernel n).coeff k : ℝ) * x ^ k else 0 := fun j _ => by
      rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
      by_cases hjk : j = k
      · subst hjk; simp [Polynomial.coeff_map]
      · simp [hjk, Ne.symm hjk]
    rw [sum_congr rfl hsupp]
    by_cases hk : k ∈ ((PKernel n).map (Rat.castHom ℝ)).support
    · simp [hk]
    · simp only [sum_ite_eq', hk, ↓reduceIte]
      have : ((PKernel n).map (Rat.castHom ℝ)).coeff k = 0 := notMem_support_iff.1 hk
      simp only [Polynomial.coeff_map, Rat.coe_castHom] at this
      rw [this, zero_mul]
  rw [hcomp] at hc; unfold pbPmf; linarith

/-- Exact mean at `x = 1`: `∑ θ_q = (n - 1) / 4`. -/
lemma sum_pkProb_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin (n - 1), pkProb n 1 i = ((n - 1 : ℕ) : ℝ) / 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hterm : ∀ i : Fin (n - 1), pkProb n 1 i = ((i.val + 1 : ℕ) : ℝ) / (2 * n) := fun i => by
    unfold pkProb; rw [mul_one, Nat.cast_sub (show i.val + 1 ≤ 2 * n by omega)]; push_cast; ring
  simp_rw [hterm, ← sum_div]
  have hsum : ∀ m : ℕ, ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; push_cast; ring
  rw [hsum (n - 1), Nat.cast_sub hn, Nat.cast_one]; field_simp [hn0.ne']; ring

/-- Exact variance at `x = 1`: `Var(X_{n, 1}) = (n - 1)(4 n + 1) / (24 n)`. -/
lemma var_pkProb_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin (n - 1), pkProb n 1 i * (1 - pkProb n 1 i) =
      ((n - 1 : ℕ) : ℝ) * (4 * (n : ℝ) + 1) / (24 * (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hterm : ∀ i : Fin (n - 1), pkProb n 1 i * (1 - pkProb n 1 i) =
      (2 * (n : ℝ) * ((i.val + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) ^ 2) / (4 * (n : ℝ) ^ 2) := fun i => by
    have hq : pkProb n 1 i = ((i.val + 1 : ℕ) : ℝ) / (2 * n) := by
      unfold pkProb; rw [mul_one, Nat.cast_sub (show i.val + 1 ≤ 2 * n by omega)]; push_cast; ring
    rw [hq]; field_simp [hn0.ne']; ring
  simp_rw [hterm, ← sum_div, sum_sub_distrib, ← mul_sum]
  have hs1 : ∀ m : ℕ, ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; push_cast; ring
  have hs2 : ∀ m : ℕ, ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; push_cast; ring
  rw [hs1 (n - 1), hs2 (n - 1), Nat.cast_sub hn, Nat.cast_one]
  field_simp [hn0.ne']; ring

/-- Riemann sum lower bound on the tilted mean: `∑ θ_q ≥ n μ_∞(x) - x / (x + 1)`. -/
lemma sum_pkProb_ge_muInf {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 < x) :
    (n : ℝ) * muInf x - x / (x + 1) ≤ ∑ i : Fin (n - 1), pkProb n x i := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let φ : ℝ → ℝ := fun u => (u * x) / (2 + (x - 1) * u)
  have hmono : MonotoneOn φ (Set.Icc 0 1) := fun a ha b hb hab => by
    dsimp only [φ]
    have hda : 0 < 2 + (x - 1) * a := by nlinarith [ha.1, ha.2]
    have hdb : 0 < 2 + (x - 1) * b := by nlinarith [hb.1, hb.2]
    rw [div_le_div_iff₀ hda hdb]; nlinarith [ha.1, hb.2]
  have hci : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable φ volume a b := fun a b ha hb => by
    refine (ContinuousOn.div (continuousOn_id.mul continuousOn_const)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun u hu => ?_).intervalIntegrable
    have h0 : 0 ≤ u := by rcases Set.mem_uIcc.1 hu with h | h <;> linarith
    change 2 + (x - 1) * u ≠ 0; nlinarith
  have hpart : ∫ u in (0 : ℝ)..1, φ u =
      ∑ q ∈ range n, ∫ u in ((q : ℝ) / n)..(((q + 1 : ℕ) : ℝ) / n), φ u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun q : ℕ => (q : ℝ) / n)
      (f := φ) (μ := volume) (n := n) fun k _ => hci _ _ (by positivity) (by positivity)
    simp only [Nat.cast_zero, zero_div, div_self hn0.ne'] at h; exact h.symm
  have hle : ∫ u in (0 : ℝ)..1, φ u ≤ (1 / (n : ℝ)) * ∑ q ∈ range n, φ (((q + 1 : ℕ) : ℝ) / n) := by
    rw [hpart, mul_sum]
    refine sum_le_sum fun q hq => ?_; rw [mem_range] at hq
    have hab : (q : ℝ) / n ≤ ((q + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ q) hn0.le
    have h1 : ((q + 1 : ℕ) : ℝ) / n ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast show q + 1 ≤ n by omega) hn0.le
    calc ∫ u in ((q : ℝ) / n)..(((q + 1 : ℕ) : ℝ) / n), φ u
        ≤ ∫ _u in ((q : ℝ) / n)..(((q + 1 : ℕ) : ℝ) / n), φ (((q + 1 : ℕ) : ℝ) / n) :=
          intervalIntegral.integral_mono_on hab (hci _ _ (by positivity) (by positivity))
            continuousOn_const.intervalIntegrable fun u hu =>
              hmono ⟨le_trans (by positivity) hu.1, le_trans hu.2 h1⟩ ⟨by positivity, h1⟩ hu.2
      _ = (1 / (n : ℝ)) * φ (((q + 1 : ℕ) : ℝ) / n) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1
          push_cast; field_simp [hn0.ne']; ring
  have hsum_eq : ∑ q ∈ range n, φ (((q + 1 : ℕ) : ℝ) / n) =
      (∑ i : Fin (n - 1), pkProb n x i) + x / (x + 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, sum_range_succ]
    congr 1
    · refine sum_bij (fun q hq => (⟨q, mem_range.1 hq⟩ : Fin (n - 1)))
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ he => congrArg Fin.val he)
        (fun i _ => ⟨i.val, mem_range.2 i.isLt, Fin.ext rfl⟩)
        fun q hq => ?_
      rw [mem_range] at hq; dsimp only [φ]; unfold pkProb
      rw [Nat.sub_add_cancel hn, Nat.cast_sub (show q + 1 ≤ 2 * n by omega)]
      have hd1 : 0 < 2 + (x - 1) * (((q + 1 : ℕ) : ℝ) / (n : ℝ)) := by positivity
      have hd2 : 0 < (2 * (n : ℝ) - ((q + 1 : ℕ) : ℝ)) + ((q + 1 : ℕ) : ℝ) * x := by
        have : ((q + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show q + 1 ≤ n by omega)
        nlinarith
      push_cast at hd1 hd2 ⊢
      rw [div_eq_div_iff hd1.ne' hd2.ne']; field_simp [hn0.ne']; ring
    · dsimp only [φ]; rw [Nat.sub_add_cancel hn, div_self hn0.ne']; ring
  rw [integral_theta_eq_muInf hx, hsum_eq] at hle
  have hm := mul_le_mul_of_nonneg_left hle hn0.le
  rw [← mul_assoc, mul_one_div_cancel hn0.ne', one_mul] at hm; linarith

/-- Total-variation Riemann sandwich for `Var(X_{n, x})` (`n ≥ 1, x > 1`):
    `n v_∞(x) - 1/4 ≤ Var(X_{n, x}) ≤ n v_∞(x) + 1/2`. -/
lemma var_pkProb_sandwich {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 < x) :
    (n : ℝ) * varInf x - 1 / 4 ≤
      ∑ i : Fin (n - 1), pkProb n x i * (1 - pkProb n x i) ∧
    ∑ i : Fin (n - 1), pkProb n x i * (1 - pkProb n x i) ≤
      (n : ℝ) * varInf x + 1 / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let φ : ℝ → ℝ := fun u => (u * x) / (2 + (x - 1) * u)
  let ψ : ℝ → ℝ := fun u => (u * x * (2 - u)) / (2 + (x - 1) * u) ^ 2
  have hψ_eq : ∀ u, 0 ≤ u → ψ u = φ u * (1 - φ u) := fun u hu => by
    dsimp only [ψ, φ]; have hd : 0 < 2 + (x - 1) * u := by nlinarith
    field_simp [hd.ne']; ring
  have hψ_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ u ∧ ψ u ≤ 1 / 4 := fun u hu => by
    rw [hψ_eq u hu.1]
    have hd : 0 < 2 + (x - 1) * u := by nlinarith [hu.1]
    have h0 : 0 ≤ φ u := div_nonneg (mul_nonneg hu.1 (by linarith)) hd.le
    have h1 : φ u ≤ 1 := (div_le_one hd).2 (by nlinarith [hu.2])
    exact ⟨mul_nonneg h0 (by linarith), by nlinarith [sq_nonneg (φ u - 1 / 2)]⟩
  set u0 : ℝ := 2 / (x + 1)
  have hu0_pos : 0 < u0 := by positivity
  have hu0_lt : u0 < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := fun a ha b hb hab => by
    dsimp only [φ]
    rw [div_le_div_iff₀ (by nlinarith [ha.1] : 0 < 2 + (x - 1) * a)
      (by nlinarith [hb.1] : 0 < 2 + (x - 1) * b)]; nlinarith [ha.1, hb.2]
  have hφ_u0 : φ u0 = 1 / 2 := by
    dsimp only [φ, u0]; field_simp [show x + 1 ≠ 0 by linarith]; ring
  have hψ_inc : MonotoneOn ψ (Set.Icc 0 u0) := fun a ha b hb hab => by
    rw [hψ_eq a ha.1, hψ_eq b hb.1]
    have ha1 : φ a ≤ 1 / 2 := hφ_u0 ▸ hφ_mono ⟨ha.1, le_trans ha.2 hu0_lt.le⟩ ⟨hu0_pos.le, hu0_lt.le⟩ ha.2
    have hb1 : φ b ≤ 1 / 2 := hφ_u0 ▸ hφ_mono ⟨hb.1, le_trans hb.2 hu0_lt.le⟩ ⟨hu0_pos.le, hu0_lt.le⟩ hb.2
    have hfm := hφ_mono ⟨ha.1, le_trans ha.2 hu0_lt.le⟩ ⟨hb.1, le_trans hb.2 hu0_lt.le⟩ hab
    nlinarith
  have hψ_dec : AntitoneOn ψ (Set.Icc u0 1) := fun a ha b hb hab => by
    rw [hψ_eq a (le_trans hu0_pos.le ha.1), hψ_eq b (le_trans hu0_pos.le hb.1)]
    have ha1 : 1 / 2 ≤ φ a := hφ_u0 ▸ hφ_mono ⟨hu0_pos.le, hu0_lt.le⟩ ⟨le_trans hu0_pos.le ha.1, ha.2⟩ ha.1
    have hb1 : 1 / 2 ≤ φ b := hφ_u0 ▸ hφ_mono ⟨hu0_pos.le, hu0_lt.le⟩ ⟨le_trans hu0_pos.le hb.1, hb.2⟩ hb.1
    have hfm := hφ_mono ⟨le_trans hu0_pos.le ha.1, ha.2⟩ ⟨le_trans hu0_pos.le hb.1, hb.2⟩ hab
    nlinarith
  have hsumV : ∑ i : Fin (n - 1), pkProb n x i * (1 - pkProb n x i) =
      ∑ q ∈ Ico 1 n, ψ ((q : ℝ) / n) := by
    refine sum_bij (fun i _ => i.val + 1) (fun i _ => mem_Ico.2 (by omega))
      (fun _ _ _ _ he => Fin.ext (by omega))
      (fun q hq => ⟨⟨q - 1, by rw [mem_Ico] at hq; omega⟩, mem_univ _,
        by dsimp only; rw [mem_Ico] at hq; omega⟩)
      fun i _ => ?_
    rw [hψ_eq _ (by positivity)]
    have hq : pkProb n x i = φ (((i.val + 1 : ℕ) : ℝ) / n) := by
      unfold pkProb; dsimp only [φ]
      rw [Nat.cast_sub (show i.val + 1 ≤ 2 * n by omega)]
      have hd1 : 0 < 2 + (x - 1) * (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by positivity
      have hd2 : 0 < (2 * (n : ℝ) - ((i.val + 1 : ℕ) : ℝ)) + ((i.val + 1 : ℕ) : ℝ) * x := by
        have : ((i.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i.val + 1 ≤ n by omega)
        nlinarith
      push_cast at hd1 hd2 ⊢
      rw [div_eq_div_iff hd2.ne' hd1.ne']; field_simp [hn0.ne']; ring
    rw [hq]
  have hci : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable ψ volume a b := fun a b ha hb => by
    refine (ContinuousOn.div
      ((continuousOn_id.mul continuousOn_const).mul (continuousOn_const.sub continuousOn_id))
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2) fun u hu => ?_).intervalIntegrable
    have h0 : 0 ≤ u := by rcases Set.mem_uIcc.1 hu with h | h <;> linarith
    change (2 + (x - 1) * u) ^ 2 ≠ 0
    exact (sq_pos_of_pos (by nlinarith)).ne'
  have hpart : (n : ℝ) * varInf x =
      ∑ q ∈ range n, (n : ℝ) * ∫ u in ((q : ℝ) / n)..(((q + 1 : ℕ) : ℝ) / n), ψ u := by
    rw [← mul_sum, ← integral_psi_eq_varInf hx]; congr 1
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun q : ℕ => (q : ℝ) / n)
      (f := ψ) (μ := volume) (n := n) fun k _ => hci _ _ (by positivity) (by positivity)
    simp only [Nat.cast_zero, zero_div, div_self hn0.ne'] at h; exact h.symm
  let I : ℕ → ℝ := fun q => (n : ℝ) * ∫ u in ((q : ℝ) / n)..(((q + 1 : ℕ) : ℝ) / n), ψ u
  set qs : ℕ := Nat.floor ((n : ℝ) * u0)
  have hqs_le : (qs : ℝ) ≤ (n : ℝ) * u0 := Nat.floor_le (by positivity)
  have hqs_lt : (n : ℝ) * u0 < (qs : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqs_lt_n : qs < n := by
    have : (qs : ℝ) < (n : ℝ) := lt_of_le_of_lt hqs_le (by nlinarith)
    exact_mod_cast this
  have hI_bd : ∀ q ∈ range n, 0 ≤ I q ∧ I q ≤ 1 / 4 := fun q hq => by
    rw [mem_range] at hq; dsimp only [I]
    have hab : (q : ℝ) / n ≤ ((q + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ q) hn0.le
    have h1 : ((q + 1 : ℕ) : ℝ) / n ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast show q + 1 ≤ n by omega) hn0.le
    have hlen : ((q + 1 : ℕ) : ℝ) / n - (q : ℝ) / n = 1 / (n : ℝ) := by
      push_cast; field_simp [hn0.ne']; ring
    constructor
    · refine mul_nonneg hn0.le (intervalIntegral.integral_nonneg hab fun u hu =>
        (hψ_bd u ⟨le_trans (by positivity) hu.1, le_trans hu.2 h1⟩).1)
    · have := intervalIntegral.integral_mono_on hab (hci _ _ (by positivity) (by positivity))
        continuousOn_const.intervalIntegrable fun u hu =>
          (hψ_bd u ⟨le_trans (by positivity) hu.1, le_trans hu.2 h1⟩).2
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
      have hm := mul_le_mul_of_nonneg_left this hn0.le
      rw [← mul_assoc, mul_one_div_cancel hn0.ne', one_mul] at hm; exact hm
  have hI_inc : ∀ q < qs, ψ ((q : ℝ) / n) ≤ I q ∧ I q ≤ ψ (((q + 1 : ℕ) : ℝ) / n) := fun q hq => by
    dsimp only [I]
    have hab : (q : ℝ) / n ≤ ((q + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ q) hn0.le
    have hq1_le_qs : ((q + 1 : ℕ) : ℝ) ≤ (qs : ℝ) := by exact_mod_cast (show q + 1 ≤ qs by omega)
    have hq1 : ((q + 1 : ℕ) : ℝ) / n ≤ u0 := by rw [div_le_iff₀ hn0]; linarith
    have hlen : ((q + 1 : ℕ) : ℝ) / n - (q : ℝ) / n = 1 / (n : ℝ) := by
      push_cast; field_simp [hn0.ne']; ring
    constructor
    · have := intervalIntegral.integral_mono_on hab continuousOn_const.intervalIntegrable
        (hci _ _ (by positivity) (by positivity)) fun u hu =>
          hψ_inc ⟨by positivity, le_trans hab hq1⟩ ⟨le_trans (by positivity) hu.1, le_trans hu.2 hq1⟩ hu.1
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
      have hm := mul_le_mul_of_nonneg_left this hn0.le
      rw [← mul_assoc, mul_one_div_cancel hn0.ne', one_mul] at hm; exact hm
    · have := intervalIntegral.integral_mono_on hab
        (hci _ _ (by positivity) (by positivity)) continuousOn_const.intervalIntegrable fun u hu =>
          hψ_inc ⟨le_trans (by positivity) hu.1, le_trans hu.2 hq1⟩ ⟨by positivity, hq1⟩ hu.2
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
      have hm := mul_le_mul_of_nonneg_left this hn0.le
      rw [← mul_assoc, mul_one_div_cancel hn0.ne', one_mul] at hm; exact hm
  have hI_dec : ∀ q, qs < q → q < n →
      ψ (((q + 1 : ℕ) : ℝ) / n) ≤ I q ∧ I q ≤ ψ ((q : ℝ) / n) := fun q hq1 hqn => by
    dsimp only [I]
    have hab : (q : ℝ) / n ≤ ((q + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ q) hn0.le
    have hlo : u0 ≤ (q : ℝ) / n := by
      rw [le_div_iff₀ hn0]
      have : ((qs : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast (show qs + 1 ≤ q by omega)
      linarith
    have hhi : ((q + 1 : ℕ) : ℝ) / n ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast show q + 1 ≤ n by omega) hn0.le
    have hlen : ((q + 1 : ℕ) : ℝ) / n - (q : ℝ) / n = 1 / (n : ℝ) := by
      push_cast; field_simp [hn0.ne']; ring
    constructor
    · have := intervalIntegral.integral_mono_on hab continuousOn_const.intervalIntegrable
        (hci _ _ (by positivity) (by positivity)) fun u hu =>
          hψ_dec ⟨le_trans hlo hu.1, le_trans hu.2 hhi⟩ ⟨le_trans hlo hab, hhi⟩ hu.2
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
      have hm := mul_le_mul_of_nonneg_left this hn0.le
      rw [← mul_assoc, mul_one_div_cancel hn0.ne', one_mul] at hm; exact hm
    · have := intervalIntegral.integral_mono_on hab (hci _ _ (by positivity) (by positivity))
        continuousOn_const.intervalIntegrable fun u hu =>
          hψ_dec ⟨hlo, le_trans hab hhi⟩ ⟨le_trans hlo hu.1, le_trans hu.2 hhi⟩ hu.1
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
      have hm := mul_le_mul_of_nonneg_left this hn0.le
      rw [← mul_assoc, mul_one_div_cancel hn0.ne', one_mul] at hm; exact hm
  have hsplit_I : ∑ q ∈ range n, I q =
      (∑ q ∈ range qs, I q) + I qs + ∑ q ∈ Ico (qs + 1) n, I q := by
    have h1 : range n = range (qs + 1) ∪ Ico (qs + 1) n := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    rw [h1, sum_union (Finset.disjoint_left.2 fun k h1 h2 => by rw [mem_range] at h1; rw [mem_Ico] at h2; omega),
        sum_range_succ]
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; simp
  rw [hsumV, hpart]; change _ ≤ _ ∧ _ ≤ _; constructor
  · -- Upper bound on ∑ I q
    have ha : ∑ q ∈ range qs, I q ≤ ∑ q ∈ Ico 1 (qs + 1), ψ ((q : ℝ) / n) := by
      calc ∑ q ∈ range qs, I q
          ≤ ∑ q ∈ range qs, ψ (((q + 1 : ℕ) : ℝ) / n) :=
            sum_le_sum fun q hq => (hI_inc q (mem_range.1 hq)).2
        _ = ∑ q ∈ Ico 1 (qs + 1), ψ ((q : ℝ) / n) :=
            sum_bij (fun q _ => q + 1) (fun q hq => mem_Ico.2 (by rw [mem_range] at hq; omega))
              (fun _ _ _ _ h => by omega)
              (fun q hq => ⟨q - 1, mem_range.2 (by rw [mem_Ico] at hq; omega), by rw [mem_Ico] at hq; omega⟩)
              (fun _ _ => rfl)
    have hb : ∑ q ∈ Ico (qs + 1) n, I q ≤ ∑ q ∈ Ico (qs + 1) n, ψ ((q : ℝ) / n) :=
      sum_le_sum fun q hq => by rw [mem_Ico] at hq; exact (hI_dec q (by omega) hq.2).2
    have hjoin : (∑ q ∈ Ico 1 (qs + 1), ψ ((q : ℝ) / n)) +
        ∑ q ∈ Ico (qs + 1) n, ψ ((q : ℝ) / n) = ∑ q ∈ Ico 1 n, ψ ((q : ℝ) / n) := by
      rw [← sum_union (Finset.disjoint_left.2 fun k h1 h2 => by rw [mem_Ico] at h1 h2; omega)]
      congr 1; ext k; simp only [mem_union, mem_Ico]; omega
    have hqs_bd := (hI_bd qs (mem_range.2 hqs_lt_n)).2
    linarith [hsplit_I, ha, hb, hjoin, hqs_bd]
  · -- Lower bound on ∑ I q
    have ha : ∑ q ∈ Ico 1 qs, ψ ((q : ℝ) / n) ≤ ∑ q ∈ range qs, I q := by
      calc ∑ q ∈ Ico 1 qs, ψ ((q : ℝ) / n)
          ≤ ∑ q ∈ range qs, ψ ((q : ℝ) / n) :=
            sum_le_sum_of_subset_of_nonneg
              (fun k hk => mem_range.2 (by rw [mem_Ico] at hk; omega))
              fun k hk _ => (hψ_bd _ ⟨by positivity, div_le_one_of_le₀
                (by exact_mod_cast (show k ≤ n by rw [mem_range] at hk; omega)) hn0.le⟩).1
        _ ≤ ∑ q ∈ range qs, I q := sum_le_sum fun q hq => (hI_inc q (mem_range.1 hq)).1
    have hb : ∑ q ∈ Ico (qs + 2) n, ψ ((q : ℝ) / n) ≤ ∑ q ∈ Ico (qs + 1) n, I q := by
      calc ∑ q ∈ Ico (qs + 2) n, ψ ((q : ℝ) / n)
          = ∑ q ∈ Ico (qs + 1) (n - 1), ψ (((q + 1 : ℕ) : ℝ) / n) :=
            sum_bij (fun q _ => q - 1) (fun q hq => mem_Ico.2 (by rw [mem_Ico] at hq; omega))
              (fun _ h1 _ h2 h => by rw [mem_Ico] at h1 h2; omega)
              (fun q hq => ⟨q + 1, mem_Ico.2 (by rw [mem_Ico] at hq; omega), by omega⟩)
              (fun q hq => by rw [mem_Ico] at hq; rw [show q - 1 + 1 = q by omega])
        _ ≤ ∑ q ∈ Ico (qs + 1) n, ψ (((q + 1 : ℕ) : ℝ) / n) :=
            sum_le_sum_of_subset_of_nonneg
              (fun k hk => mem_Ico.2 (by rw [mem_Ico] at hk; omega))
              fun k hk _ => (hψ_bd _ ⟨by positivity, div_le_one_of_le₀
                (by exact_mod_cast (show k + 1 ≤ n by rw [mem_Ico] at hk; omega)) hn0.le⟩).1
        _ ≤ ∑ q ∈ Ico (qs + 1) n, I q :=
            sum_le_sum fun q hq => by rw [mem_Ico] at hq; exact (hI_dec q (by omega) hq.2).1
    have hV_le : ∑ q ∈ Ico 1 n, ψ ((q : ℝ) / n) ≤
        (∑ q ∈ Ico 1 qs, ψ ((q : ℝ) / n)) + (∑ q ∈ Ico (qs + 2) n, ψ ((q : ℝ) / n)) + 1 / 2 := by
      have hsub : Ico 1 n ⊆ (Ico 1 qs ∪ Ico (qs + 2) n) ∪ {qs, qs + 1} := by
        intro k hk; simp only [mem_Ico, mem_union, mem_insert, mem_singleton] at hk ⊢; omega
      have h1 : ∑ q ∈ Ico 1 n, ψ ((q : ℝ) / n) ≤
          ∑ q ∈ (Ico 1 qs ∪ Ico (qs + 2) n) ∪ ({qs, qs + 1} ∩ Ico 1 n), ψ ((q : ℝ) / n) :=
        sum_le_sum_of_subset_of_nonneg (fun k hk => by
          rcases mem_union.1 (hsub hk) with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_inter.2 ⟨h, hk⟩))
          fun k hk _ => by
            have hkn : k ≤ n := by
              simp only [mem_union, mem_Ico, mem_inter] at hk
              rcases hk with (h | h) | ⟨_, h⟩ <;> omega
            exact (hψ_bd _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hkn) hn0.le⟩).1
      have h2 : ∑ q ∈ (Ico 1 qs ∪ Ico (qs + 2) n) ∪ ({qs, qs + 1} ∩ Ico 1 n), ψ ((q : ℝ) / n) =
          (∑ q ∈ Ico 1 qs, ψ ((q : ℝ) / n)) + (∑ q ∈ Ico (qs + 2) n, ψ ((q : ℝ) / n)) +
          ∑ q ∈ ({qs, qs + 1} ∩ Ico 1 n), ψ ((q : ℝ) / n) := by
        rw [sum_union (Finset.disjoint_left.2 fun k h1 h2 => by
              simp only [mem_union, mem_Ico, mem_inter, mem_insert, mem_singleton] at h1 h2; omega),
            sum_union (Finset.disjoint_left.2 fun k h1 h2 => by rw [mem_Ico] at h1 h2; omega)]
      have h3 : ∑ q ∈ ({qs, qs + 1} ∩ Ico 1 n), ψ ((q : ℝ) / n) ≤ 1 / 2 := by
        have hle4 : ∑ q ∈ ({qs, qs + 1} ∩ Ico 1 n), ψ ((q : ℝ) / n) ≤
            ∑ _q ∈ ({qs, qs + 1} ∩ Ico 1 n), (1 / 4 : ℝ) :=
          sum_le_sum fun k hk => by
            have hkn : k ≤ n := by rw [mem_inter, mem_Ico] at hk; omega
            exact (hψ_bd _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hkn) hn0.le⟩).2
        rw [sum_const, nsmul_eq_mul] at hle4
        have hcard : ({qs, qs + 1} ∩ Ico 1 n).card ≤ 2 :=
          le_trans (card_le_card inter_subset_left) (card_le_two)
        have hcardR : (({qs, qs + 1} ∩ Ico 1 n).card : ℝ) ≤ 2 := by exact_mod_cast hcard
        linarith
      linarith
    have hqs_nn := (hI_bd qs (mem_range.2 hqs_lt_n)).1
    linarith [hsplit_I, ha, hb, hV_le, hqs_nn]

end Permutahedra132213.ZoneTwo
