import Permutahedra132213.PermutahedraZoneTwoBase

/-!
# Permutahedra Zone 2 Probability & Peak Bounds (`PermutahedraZoneTwoBounds.lean`)

Builds on `PermutahedraZoneTwoBase` to prove:
- **§5. Two-sided Darroch (1964) mode inequalities** via two-variable affine perturbation
  (Hoeffding 1956), `𝔓_n[r] ≤ 𝔓_n[r - 1]` for `4 r ≥ n + 3`, upper tilting ratio bound,
  and global tilted peak maximality via log-concavity.
- **§6. Discrete bathtub peak lower bound** and **split characteristic-function peak upper
  bound (`u_split = π / 4`)** via classical Fourier inversion on `[-π, π]` and
  Mathlib's `integral_gaussian_Ioi`.
- **§7. Machin `log` bounds, `exp` Taylor bounds, `dyPowSqCe`, and `darroch_x_le_31_2`.**
*(The dyadic verifier `checkZ2Cert` follows in `PermutahedraZoneTwoEngine.lean`, and
interval soundness `zone2_interval_sound` follows in `PermutahedraZoneTwoSound.lean`.)*
-/

namespace Permutahedra132213.ZoneTwo

open Polynomial Finset BigOperators MeasureTheory
open Permutahedra132213
open Permutahedra132213.LowerTailAndBook
open Permutahedra132213.SingleRepairDisproof

/-! ### 5. Two-Sided Darroch (1964) Mode Inequalities (Hoeffding 1956 Perturbation) -/

private lemma pbPoly_factor_two {r : ℕ} (p : Fin r → ℝ) {i j : Fin r} (hij : i ≠ j) :
    pbPoly p =
      (C ((1 - p i) * (1 - p j)) + C (p i + p j - 2 * (p i * p j)) * X +
        C (p i * p j) * X ^ 2) *
      ∏ l ∈ (univ.erase i).erase j, (C (1 - p l) + C (p l) * X) := by
  unfold pbPoly
  have hi : i ∈ (univ : Finset (Fin r)) := mem_univ i
  have hj : j ∈ (univ : Finset (Fin r)).erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj, ← mul_assoc]
  congr 1; simp only [map_mul, map_sub, map_add, map_one, map_ofNat]; ring

private lemma pbPmf_diff_affine {r : ℕ} (p : Fin r → ℝ) {i j : Fin r} (hij : i ≠ j) (k : ℕ) :
    let Q := ∏ l ∈ (univ.erase i).erase j, (C (1 - p l) + C (p l) * X)
    let c0 := Q.coeff k - (if k = 0 then 0 else Q.coeff (k - 1))
    let c1 := (if k = 0 then 0 else Q.coeff (k - 1)) - (if k ≤ 1 then 0 else Q.coeff (k - 2))
    let c2 := (if k ≤ 1 then 0 else Q.coeff (k - 2)) - (if k ≤ 2 then 0 else Q.coeff (k - 3))
    let s := p i + p j
    let t := p i * p j
    pbPmf p k - (if k = 0 then 0 else pbPmf p (k - 1)) =
      ((1 - s) * c0 + s * c1) + (c0 - 2 * c1 + c2) * t := by
  intro Q c0 c1 c2 s t
  have hcf : ∀ m : ℕ, pbPmf p m =
      (1 - s + t) * Q.coeff m + (s - 2 * t) * (if m = 0 then 0 else Q.coeff (m - 1)) +
        t * (if m ≤ 1 then 0 else Q.coeff (m - 2)) := fun m => by
    unfold pbPmf; rw [pbPoly_factor_two p hij]
    have hlin : (1 - p i) * (1 - p j) = 1 - s + t := by dsimp only [s, t]; ring
    have hQ : ∏ l ∈ (univ.erase i).erase j, (C (1 - p l) + C (p l) * X) = Q := rfl
    rw [hQ, hlin, show p i + p j - 2 * (p i * p j) = s - 2 * t from rfl,
        add_mul, add_mul, coeff_add, coeff_add, coeff_C_mul,
        show C (s - 2 * t) * X * Q = C (s - 2 * t) * (Q * X) by ring, coeff_C_mul,
        show C t * X ^ 2 * Q = C t * (Q * X ^ 2) by ring, coeff_C_mul]
    rcases m with _ | _ | m'
    · simp only [↓reduceIte, mul_zero, add_zero, show (0 : ℕ) ≤ 1 by omega, coeff_mul_X_zero,
        sq, ← mul_assoc]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, show (1 : ℕ) ≤ 1 by omega, mul_zero, add_zero,
        coeff_mul_X, sq, ← mul_assoc, coeff_mul_X_zero]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show ¬ (m' + 1 + 1 ≤ 1) by omega, Nat.add_sub_cancel,
        show m' + 1 + 1 - 2 = m' by omega]
      rw [coeff_mul_X, show Q * X ^ 2 = Q * X * X by ring, coeff_mul_X, coeff_mul_X]
  rcases k with _ | _ | _ | k'
  · simp [hcf, c0, c1, c2]; ring
  · simp [hcf, c0, c1, c2]; ring
  · simp [hcf, c0, c1, c2]; ring
  · simp only [show ¬ (k' + 3 = 0) by omega, show ¬ (k' + 3 ≤ 1) by omega,
      show ¬ (k' + 3 ≤ 2) by omega, show ¬ (k' + 2 = 0) by omega, show ¬ (k' + 2 ≤ 1) by omega,
      ↓reduceIte, show k' + 3 - 1 = k' + 2 by omega, show k' + 3 - 2 = k' + 1 by omega,
      show k' + 3 - 3 = k' by omega, show k' + 2 - 1 = k' + 1 by omega,
      show k' + 2 - 2 = k' by omega, hcf, c0, c1, c2]
    ring

private lemma pbPmf_const {r : ℕ} (c : ℝ) (k : ℕ) :
    pbPmf (fun _ : Fin r => c) k =
      if k ≤ r then (Nat.choose r k : ℝ) * c ^ k * (1 - c) ^ (r - k) else 0 := by
  unfold pbPmf pbPoly
  rw [prod_const, card_univ, Fintype.card_fin, add_comm, add_pow]
  change (Polynomial.lcoeff ℝ k) _ = _
  rw [map_sum]; simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ j ∈ range (r + 1),
      ((C c * X) ^ j * C (1 - c) ^ (r - j) * (r.choose j : Polynomial ℝ)).coeff k =
        if j = k then (r.choose k : ℝ) * c ^ k * (1 - c) ^ (r - k) else 0 := fun j _ => by
    rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast,
        show C (c ^ j) * X ^ j * C ((1 - c) ^ (r - j)) * C (r.choose j : ℝ) =
          C ((r.choose j : ℝ) * c ^ j * (1 - c) ^ (r - j)) * X ^ j by
          simp only [map_mul]; ring,
        coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [sum_congr rfl hterm]
  by_cases hkr : k ≤ r
  · simp [mem_range, show k < r + 1 by omega, hkr]
  · simp [mem_range, show ¬ k < r + 1 by omega, hkr]

private lemma darroch_const {r k : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hk1 : 1 ≤ k) (hmean : (r : ℝ) * c + 1 ≤ (k : ℝ)) :
    pbPmf (fun _ : Fin r => c) k ≤ pbPmf (fun _ : Fin r => c) (k - 1) := by
  rw [pbPmf_const, pbPmf_const]
  by_cases hkr : k ≤ r
  · rw [ite_eq_left hkr, ite_eq_left (by omega : k - 1 ≤ r)]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [← mul_le_mul_iff_right₀ hk0]
    have hch : (k : ℝ) * (r.choose k : ℝ) = ((r - k + 1 : ℕ) : ℝ) * (r.choose (k - 1) : ℝ) := by
      have h2 := Nat.choose_succ_right_eq r (k - 1)
      rw [show k - 1 + 1 = k by omega, show r - (k - 1) = r - k + 1 by omega] at h2
      exact_mod_cast (show k * r.choose k = (r - k + 1) * r.choose (k - 1) by linarith)
    have hpowc : c ^ k = c ^ (k - 1) * c := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hpow1 : (1 - c) ^ (r - (k - 1)) = (1 - c) ^ (r - k) * (1 - c) := by
      rw [show r - (k - 1) = (r - k) + 1 by omega, pow_succ]
    rw [hpowc, hpow1,
        show (k : ℝ) * ((r.choose k : ℝ) * (c ^ (k - 1) * c) * (1 - c) ^ (r - k)) =
          ((k : ℝ) * (r.choose k : ℝ)) * c * (c ^ (k - 1) * (1 - c) ^ (r - k)) by ring,
        hch,
        show (k : ℝ) * ((r.choose (k - 1) : ℝ) * c ^ (k - 1) * ((1 - c) ^ (r - k) * (1 - c))) =
          (r.choose (k - 1) : ℝ) * ((k : ℝ) * (1 - c)) * (c ^ (k - 1) * (1 - c) ^ (r - k)) by ring,
        show ((r - k + 1 : ℕ) : ℝ) * (r.choose (k - 1) : ℝ) * c =
          (r.choose (k - 1) : ℝ) * (((r - k + 1 : ℕ) : ℝ) * c) by ring]
    have hnn : 0 ≤ (r.choose (k - 1) : ℝ) * (c ^ (k - 1) * (1 - c) ^ (r - k)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hc0 _) (pow_nonneg (by linarith) _))
    have hlin : ((r - k + 1 : ℕ) : ℝ) * c ≤ (k : ℝ) * (1 - c) := by
      rw [Nat.cast_add, Nat.cast_sub hkr, Nat.cast_one]; nlinarith
    nlinarith
  · rw [ite_eq_right hkr]; split_ifs
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hc0 _)) (pow_nonneg (by linarith) _)
    · exact le_rfl

private lemma pbPmf_drop_zero {r : ℕ} (p : Fin (r + 1) → ℝ) (i : Fin (r + 1)) (h0 : p i = 0) (m : ℕ) :
    pbPmf p m = pbPmf (p ∘ i.succAbove) m := by
  unfold pbPmf pbPoly; rw [Fin.prod_univ_succAbove _ i, h0]; simp [Function.comp_apply]

private lemma pbPmf_drop_one {r : ℕ} (p : Fin (r + 1) → ℝ) (i : Fin (r + 1)) (h1 : p i = 1) (m : ℕ) :
    pbPmf p m = if m = 0 then 0 else pbPmf (p ∘ i.succAbove) (m - 1) := by
  unfold pbPmf pbPoly; rw [Fin.prod_univ_succAbove _ i, h1]
  simp only [sub_self, map_zero, map_one, one_mul, zero_add, Function.comp_apply]
  rcases m with _ | m' <;> simp [coeff_X_mul]

/-- **Darroch (1964) Upper Mode Inequality (via Hoeffding 1956 two-variable perturbation):**
    For any `p : Fin r → [0, 1]` and `k ≥ 1`, if `(∑ i, p i) + 1 ≤ k`, then
    `P(S = k) ≤ P(S = k - 1)`. -/
theorem darroch_upper : ∀ {r : ℕ} {p : Fin r → ℝ} {k : ℕ},
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) → 1 ≤ k → (∑ i : Fin r, p i) + 1 ≤ (k : ℝ) →
    pbPmf p k ≤ pbPmf p (k - 1) := by
  intro r
  induction r with
  | zero =>
    intro p k _ hk1 _
    rw [pbPmf_eq_zero_of_gt p k (by omega)]
    exact pbPmf_nonneg (fun i => i.elim0) (k - 1)
  | succ r ih =>
    intro p k hp hk1 hmean
    set μ : ℝ := ∑ i : Fin (r + 1), p i
    let S : Set (Fin (r + 1) → ℝ) :=
      Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) ∩ {q | ∑ i : Fin (r + 1), q i = μ}
    let f : (Fin (r + 1) → ℝ) → ℝ := fun q => pbPmf q k - pbPmf q (k - 1)
    have hS_comp : IsCompact S :=
      (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
        (isClosed_eq (by fun_prop) continuous_const)
    have hpS : p ∈ S := ⟨fun i _ => hp i, rfl⟩
    have hf_cont : Continuous f := (pbPmf_continuous k).sub (pbPmf_continuous (k - 1))
    obtain ⟨q₀, hq₀S, hq₀max⟩ := hS_comp.exists_isMaxOn ⟨p, hpS⟩ hf_cont.continuousOn
    suffices hle : f q₀ ≤ 0 by
      have hpm : f p ≤ f q₀ := hq₀max hpS
      dsimp only [f] at hpm hle; linarith
    by_cases hbd : ∃ q ∈ S, f q = f q₀ ∧ ∃ i : Fin (r + 1), q i = 0 ∨ q i = 1
    · rcases hbd with ⟨q, hqS, hfq, i, hi0 | hi1⟩
      · rw [← hfq]; dsimp only [f]
        rw [pbPmf_drop_zero q i hi0 k, pbPmf_drop_zero q i hi0 (k - 1)]
        have hqsum : ∑ l : Fin (r + 1), q l = μ := hqS.2
        have hsum : ∑ l : Fin r, (q ∘ i.succAbove) l = μ := by
          have := Fin.sum_univ_succAbove q i; rw [hi0, zero_add] at this
          simpa only [Function.comp_apply] using this.symm.trans hqsum
        have hih := ih (p := q ∘ i.succAbove) (fun l => hqS.1 (i.succAbove l) trivial) hk1 (by linarith)
        linarith
      · rw [← hfq]; dsimp only [f]
        have hqsum : ∑ l : Fin (r + 1), q l = μ := hqS.2
        have hsum : ∑ l : Fin r, (q ∘ i.succAbove) l = μ - 1 := by
          have := Fin.sum_univ_succAbove q i; rw [hi1] at this
          simp only [Function.comp_apply]; linarith
        have hsum_nn : 0 ≤ ∑ l : Fin r, (q ∘ i.succAbove) l :=
          sum_nonneg fun l _ => (hqS.1 (i.succAbove l) trivial).1
        have hk2 : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ (k : ℝ) by linarith)
        rw [pbPmf_drop_one q i hi1 k, pbPmf_drop_one q i hi1 (k - 1),
            ite_eq_right (by omega), ite_eq_right (by omega)]
        have hmean' : (∑ l : Fin r, (q ∘ i.succAbove) l) + 1 ≤ ((k - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]; linarith
        have hih := ih (p := q ∘ i.succAbove) (fun l => hqS.1 (i.succAbove l) trivial)
          (by omega : 1 ≤ k - 1) hmean'
        linarith
    · push Not at hbd
      have hq₀_int : ∀ i, 0 < q₀ i ∧ q₀ i < 1 := fun i => by
        have hne := hbd q₀ hq₀S rfl i; have hmem := hq₀S.1 i trivial
        exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne.1), lt_of_le_of_ne hmem.2 hne.2⟩
      have hconst : ∀ i j : Fin (r + 1), q₀ i = q₀ j := by
        intro i j; by_contra hne
        have hij : i ≠ j := fun h => hne (h ▸ rfl)
        set s : ℝ := q₀ i + q₀ j
        let upd : ℝ → ℝ → Fin (r + 1) → ℝ := fun a b l =>
          if l = i then a else if l = j then b else q₀ l
        have hupd_sum : ∀ a b, a + b = s → ∑ l : Fin (r + 1), upd a b l = μ := fun a b hab => by
          have h1 : i ∈ (univ : Finset (Fin (r + 1))) := mem_univ i
          have h2 : j ∈ (univ : Finset (Fin (r + 1))).erase i :=
            mem_erase.2 ⟨hij.symm, mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
          have hq : ∑ l : Fin (r + 1), q₀ l = μ := hq₀S.2
          rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2] at hq
          have hrest : ∑ l ∈ (univ.erase i).erase j, upd a b l =
              ∑ l ∈ (univ.erase i).erase j, q₀ l :=
            sum_congr rfl fun l hl => by
              simp only [mem_erase] at hl; dsimp only [upd]
              rw [ite_eq_right hl.2.1, ite_eq_right hl.1]
          rw [show upd a b i = a by simp [upd], show upd a b j = b by simp [upd, hij.symm], hrest]
          linarith
        let a_b : ℝ := if s ≤ 1 then 0 else s - 1
        let b_b : ℝ := if s ≤ 1 then s else 1
        have hsb : a_b + b_b = s := by dsimp only [a_b, b_b]; split_ifs <;> ring
        have hqbd_S : upd a_b b_b ∈ S := by
          refine ⟨fun l _ => ?_, hupd_sum a_b b_b hsb⟩
          dsimp only [upd, a_b, b_b]; have hi := hq₀_int i; have hj := hq₀_int j
          by_cases hli : l = i
          · subst hli; simp only [ite_true]; split_ifs <;> constructor <;> linarith
          · rw [ite_eq_right hli]; by_cases hlj : l = j
            · subst hlj; simp only [ite_true]; split_ifs <;> constructor <;> linarith
            · rw [ite_eq_right hlj]; exact hq₀S.1 l trivial
        have hqmid_S : upd (s / 2) (s / 2) ∈ S := by
          refine ⟨fun l _ => ?_, hupd_sum (s / 2) (s / 2) (by ring)⟩
          dsimp only [upd]; have hi := hq₀_int i; have hj := hq₀_int j
          by_cases hli : l = i
          · subst hli; simp only [ite_true]; constructor <;> linarith
          · rw [ite_eq_right hli]; by_cases hlj : l = j
            · subst hlj; simp only [ite_true]; constructor <;> linarith
            · rw [ite_eq_right hlj]; exact hq₀S.1 l trivial
        have hbd_ne : f (upd a_b b_b) ≠ f q₀ := fun heq => by
          have := hbd (upd a_b b_b) hqbd_S heq
          by_cases hs1 : s ≤ 1
          · exact (this i).1 (by simp [upd, a_b, hs1])
          · exact (this j).2 (by simp [upd, b_b, hs1, hij.symm])
        have hbd_lt : f (upd a_b b_b) < f q₀ := lt_of_le_of_ne (hq₀max hqbd_S) hbd_ne
        have hmid_le : f (upd (s / 2) (s / 2)) ≤ f q₀ := hq₀max hqmid_S
        have ht_bd : a_b * b_b < q₀ i * q₀ j := by
          dsimp only [a_b, b_b]; have hi := hq₀_int i; have hj := hq₀_int j
          split_ifs <;> nlinarith
        have ht_mid : q₀ i * q₀ j < (s / 2) * (s / 2) := by
          have : 0 < (q₀ i - q₀ j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
          dsimp only [s]; nlinarith
        have hQ_eq : ∀ a b,
            ∏ l ∈ (univ.erase i).erase j, (C (1 - upd a b l) + C (upd a b l) * X) =
            ∏ l ∈ (univ.erase i).erase j, (C (1 - q₀ l) + C (q₀ l) * X) := fun a b =>
          prod_congr rfl fun l hl => by
            simp only [mem_erase] at hl; dsimp only [upd]
            rw [ite_eq_right hl.2.1, ite_eq_right hl.1]
        have ha1 := pbPmf_diff_affine q₀ hij k
        have hab := pbPmf_diff_affine (upd a_b b_b) hij k
        have ham := pbPmf_diff_affine (upd (s / 2) (s / 2)) hij k
        rw [ite_eq_right (by omega : k ≠ 0)] at ha1 hab ham
        simp only [hQ_eq, show upd a_b b_b i = a_b by simp [upd],
          show upd a_b b_b j = b_b by simp [upd, hij.symm], hsb] at hab
        simp only [hQ_eq, show upd (s / 2) (s / 2) i = s / 2 by simp [upd],
          show upd (s / 2) (s / 2) j = s / 2 by simp [upd, hij.symm],
          show s / 2 + s / 2 = s by ring] at ham
        change f q₀ = _ at ha1; change f (upd a_b b_b) = _ at hab
        change f (upd (s / 2) (s / 2)) = _ at ham
        nlinarith
      set c₀ : ℝ := q₀ 0
      have hq_eq : q₀ = fun _ => c₀ := funext fun i => hconst i 0
      have hsum_c : ((r + 1 : ℕ) : ℝ) * c₀ = μ := by
        have hq : ∑ l : Fin (r + 1), q₀ l = μ := hq₀S.2
        rw [hq_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hq; exact hq
      have hc_mem := hq₀S.1 0 trivial
      dsimp only [f]; rw [hq_eq]
      linarith [darroch_const (r := r + 1) hc_mem.1 hc_mem.2 hk1 (by linarith)]

/-- **Darroch (1964) Lower Mode Inequality:**
    For `p : Fin r → [0, 1]` and `1 ≤ k ≤ r`, if `k ≤ ∑ i, p i`, then
    `P(S = k - 1) ≤ P(S = k)`. -/
theorem darroch_lower {r : ℕ} {p : Fin r → ℝ} {k : ℕ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (hmean : (k : ℝ) ≤ ∑ i : Fin r, p i) :
    pbPmf p (k - 1) ≤ pbPmf p k := by
  have h1 : ∀ i, 0 ≤ 1 - p i ∧ 1 - p i ≤ 1 := fun i => by
    constructor <;> linarith [(hp i).1, (hp i).2]
  have hsum : (∑ i : Fin r, (1 - p i)) + 1 ≤ ((r + 1 - k : ℕ) : ℝ) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  have hup := darroch_upper (r := r) (p := fun i => 1 - p i) (k := r + 1 - k) h1 (by omega) hsum
  rw [show r + 1 - k = r - (k - 1) by omega, pbPmf_reverse p (k - 1) (by omega),
      show r - (k - 1) - 1 = r - k by omega, pbPmf_reverse p k hkr] at hup
  exact hup

/-- **Sign-Flip Corollary at `x = 1`:** `𝔓_n[r] ≤ 𝔓_n[r - 1]` for all `n ≥ 1` and `4 r ≥ n + 3`. -/
lemma PKernel_coeff_anti_darroch {n r : ℕ} (hn : 1 ≤ n) (hr : n + 3 ≤ 4 * r) :
    (PKernel n).coeff r ≤ (PKernel n).coeff (r - 1) := by
  have hmean : (∑ i : Fin (n - 1), pkProb n 1 i) + 1 ≤ (r : ℝ) := by
    rw [sum_pkProb_one hn, Nat.cast_sub hn, Nat.cast_one]
    have : (n : ℝ) + 3 ≤ 4 * (r : ℝ) := by exact_mod_cast hr
    linarith
  have hd := darroch_upper (pkProb_mem_Icc zero_le_one) (by omega) hmean
  rw [pbPmf_pkProb_eq hn zero_le_one r, pbPmf_pkProb_eq hn zero_le_one (r - 1),
      one_pow, one_pow, mul_one, mul_one] at hd
  exact_mod_cast (div_le_div_iff_of_pos_right (PKernel_eval₂_pos hn zero_le_one)).1 hd

/-- **Tilting Ratio Upper Bound from Mean:** if `m ≤ d μ_∞(y) - y / (y + 1)` (`y > 1`, `1 ≤ m < d`),
    then `𝔓_d[m - 1] ≤ y · 𝔓_d[m]`. -/
lemma PKernel_ratio_le_of_mean {d m : ℕ} {y : ℝ} (hd : 1 ≤ d) (hm1 : 1 ≤ m) (hmd : m < d)
    (hy : 1 < y) (hmean : (m : ℝ) ≤ (d : ℝ) * muInf y - y / (y + 1)) :
    ((PKernel d).coeff (m - 1) : ℝ) ≤ y * ((PKernel d).coeff m : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hdl := darroch_lower (pkProb_mem_Icc hy0.le) hm1 (by omega : m ≤ d - 1)
    (by linarith [sum_pkProb_ge_muInf hd hy])
  rw [pbPmf_pkProb_eq hd hy0.le (m - 1), pbPmf_pkProb_eq hd hy0.le m] at hdl
  have hR := (div_le_div_iff_of_pos_right (PKernel_eval₂_pos hd hy0.le)).1 hdl
  have hpow : y ^ m = y * y ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  rw [hpow, ← mul_assoc, mul_comm ((PKernel d).coeff m : ℝ) y] at hR
  exact le_of_mul_le_mul_right hR (pow_pos hy0 (m - 1))

/-- **Global Tilted Mode at `x = p_{d, m-1} / p_{d, m}`** via log-concavity of `𝔓_d`. -/
lemma PKernel_tilt_peak {d m : ℕ} (hd : 1 ≤ d) (hm1 : 1 ≤ m) (hmd : m < d) (k : ℕ) :
    let x : ℝ := ((PKernel d).coeff (m - 1) : ℝ) / ((PKernel d).coeff m : ℝ)
    ((PKernel d).coeff k : ℝ) * x ^ k ≤ ((PKernel d).coeff m : ℝ) * x ^ m := by
  intro x
  have hpm : (0 : ℝ) < ((PKernel d).coeff m : ℝ) := by exact_mod_cast PKernel_coeff_pos hd hmd
  have hpm1 : (0 : ℝ) < ((PKernel d).coeff (m - 1) : ℝ) := by
    exact_mod_cast PKernel_coeff_pos hd (by omega)
  have hxpos : 0 < x := div_pos hpm1 hpm
  have hlc : ∀ j : ℕ, 1 ≤ j →
      ((PKernel d).coeff (j - 1) : ℝ) * ((PKernel d).coeff (j + 1) : ℝ) ≤
        ((PKernel d).coeff j : ℝ) ^ 2 := fun j hj => by exact_mod_cast PKernel_logConcave d j hj
  have hstep_r : ∀ j : ℕ, m ≤ j → j < d →
      ((PKernel d).coeff (j + 1) : ℝ) * x ≤ ((PKernel d).coeff j : ℝ) := by
    intro j hmj; induction j with
    | zero => omega
    | succ t ih =>
      intro htd
      rcases eq_or_lt_of_le hmj with he | hlt
      · rw [← he]; dsimp only [x]; rw [mul_div_assoc', div_le_iff₀ hpm]; nlinarith [hlc m hm1]
      · have hpt : (0 : ℝ) < ((PKernel d).coeff t : ℝ) := by
          exact_mod_cast PKernel_coeff_pos hd (by omega)
        have hprev := ih (by omega) (by omega)
        have hlc' := hlc (t + 1) (by omega); simp only [Nat.add_sub_cancel] at hlc'
        have hpt1 : (0 : ℝ) ≤ ((PKernel d).coeff (t + 1) : ℝ) := by
          exact_mod_cast PKernel_coeff_nonneg d (t + 1)
        have h1 : ((PKernel d).coeff t : ℝ) * (((PKernel d).coeff (t + 2) : ℝ) * x) ≤
            ((PKernel d).coeff (t + 1) : ℝ) ^ 2 * x := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlc' hxpos.le
        have h2 : ((PKernel d).coeff (t + 1) : ℝ) ^ 2 * x ≤
            ((PKernel d).coeff (t + 1) : ℝ) * ((PKernel d).coeff t : ℝ) := by
          rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hprev hpt1
        nlinarith
  have hstep_l : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ((PKernel d).coeff (j - 1) : ℝ) ≤ ((PKernel d).coeff j : ℝ) * x := by
    intro j hj1 hjm
    obtain ⟨t, rfl⟩ : ∃ t, j = m - t := ⟨m - j, by omega⟩
    induction t with
    | zero => simp only [Nat.sub_zero]; dsimp only [x]; rw [mul_div_cancel₀ _ hpm.ne']
    | succ t ih =>
      have hprev := ih (by omega) (by omega)
      have hpt : (0 : ℝ) < ((PKernel d).coeff (m - t) : ℝ) := by
        exact_mod_cast PKernel_coeff_pos hd (by omega)
      have hlc' := hlc (m - (t + 1)) (by omega)
      rw [show m - (t + 1) + 1 = m - t by omega] at hlc'
      rw [show m - t - 1 = m - (t + 1) by omega] at hprev
      have hpmt : (0 : ℝ) ≤ ((PKernel d).coeff (m - (t + 1)) : ℝ) := by
        exact_mod_cast PKernel_coeff_nonneg d (m - (t + 1))
      have h2 : ((PKernel d).coeff (m - (t + 1)) : ℝ) ^ 2 ≤
          ((PKernel d).coeff (m - (t + 1)) : ℝ) * (((PKernel d).coeff (m - t) : ℝ) * x) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hprev hpmt
      nlinarith
  rcases le_total m k with hmk | hkm
  · by_cases hkd : k < d
    · obtain ⟨t, rfl⟩ : ∃ t, k = m + t := ⟨k - m, by omega⟩
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show m + (t + 1) = (m + t) + 1 by omega, pow_succ',
            show ((PKernel d).coeff (m + t + 1) : ℝ) * (x * x ^ (m + t)) =
              (((PKernel d).coeff (m + t + 1) : ℝ) * x) * x ^ (m + t) by ring]
        exact le_trans (mul_le_mul_of_nonneg_right (hstep_r (m + t) (by omega) (by omega))
          (pow_nonneg hxpos.le _)) (ih (by omega) (by omega))
    · rw [PKernel_coeff_eq_zero_of_ge hd (by omega), Rat.cast_zero, zero_mul]
      exact mul_nonneg hpm.le (pow_nonneg hxpos.le _)
  · obtain ⟨t, rfl⟩ : ∃ t, k = m - t := ⟨m - k, by omega⟩
    induction t with
    | zero => simp
    | succ t ih =>
      by_cases htm : t + 1 ≤ m
      · rw [show m - (t + 1) = (m - t) - 1 by omega]
        calc ((PKernel d).coeff (m - t - 1) : ℝ) * x ^ (m - t - 1)
            ≤ (((PKernel d).coeff (m - t) : ℝ) * x) * x ^ (m - t - 1) :=
              mul_le_mul_of_nonneg_right (hstep_l (m - t) (by omega) (by omega))
                (pow_nonneg hxpos.le _)
          _ = ((PKernel d).coeff (m - t) : ℝ) * x ^ (m - t) := by
              rw [mul_assoc, ← pow_succ', show m - t - 1 + 1 = m - t by omega]
          _ ≤ ((PKernel d).coeff m : ℝ) * x ^ m := ih (by omega)
      · rw [show m - (t + 1) = m - t by omega]; exact ih (by omega)

/-! ### 6. Discrete Bathtub Lower Bound & Split-CF Peak Upper Bound (`u_split = π / 4`) -/

/-- **Discrete Bathtub Lower Bound:** `1 / (12 M^2) ≤ V + 1 / 12`. -/
theorem discrete_bathtub_lower {n : ℕ} {p : ℕ → ℝ} {M : ℝ} (hM : 0 < M)
    (hp0 : ∀ k < n, 0 ≤ p k) (hpM : ∀ k < n, p k ≤ M)
    (hsum : ∑ k ∈ range n, p k = 1) :
    let μ := ∑ k ∈ range n, (k : ℝ) * p k
    let V := ∑ k ∈ range n, ((k : ℝ) - μ) ^ 2 * p k
    1 / (12 * M ^ 2) ≤ V + 1 / 12 := by
  intro μ V
  set L : ℝ := 1 / (2 * M)
  have hL : 0 < L := by positivity
  let f : ℝ → ℝ := fun t =>
    ∑ k ∈ range n, (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (fun _ => p k) t
  let g : ℝ → ℝ := (Set.Ioc (μ - L) (μ + L)).indicator (fun _ => M)
  let w : ℝ → ℝ := fun t => (t - μ) ^ 2 - L ^ 2
  have hdisj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
      Disjoint (Set.Ioc ((k₁ : ℝ) - 1 / 2) ((k₁ : ℝ) + 1 / 2))
        (Set.Ioc ((k₂ : ℝ) - 1 / 2) ((k₂ : ℝ) + 1 / 2)) := fun k₁ k₂ hne => by
    rw [Set.disjoint_left]; intro t h1 h2
    rcases lt_or_gt_of_ne hne with h | h
    · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
      linarith [h1.2, h2.1]
    · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
      linarith [h2.2, h1.1]
  have hf_bd : ∀ t, 0 ≤ f t ∧ f t ≤ M := fun t => by
    dsimp only [f]
    by_cases hex : ∃ k ∈ range n, t ∈ Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
    · rcases hex with ⟨k, hk, htk⟩
      have heq : ∑ j ∈ range n,
          (Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)).indicator (fun _ => p j) t = p k := by
        rw [Finset.sum_eq_single k]
        · exact Set.indicator_of_mem htk _
        · intro j _ hjk
          exact Set.indicator_of_notMem
            (fun htj => Set.disjoint_left.1 (hdisj j k hjk) htj htk) _
        · intro hkn; exact absurd hk hkn
      rw [heq]; exact ⟨hp0 k (mem_range.1 hk), hpM k (mem_range.1 hk)⟩
    · push Not at hex
      rw [Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hex j hj) _]
      exact ⟨le_rfl, hM.le⟩
  have hpt : ∀ t, 0 ≤ w t * (f t - g t) := fun t => by
    dsimp only [w, g]
    by_cases ht : t ∈ Set.Ioc (μ - L) (μ + L)
    · rw [Set.indicator_of_mem ht]
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [ht.1, ht.2]) (by linarith [(hf_bd t).2])
    · rw [Set.indicator_of_notMem ht, sub_zero]
      have hge : 0 ≤ (t - μ) ^ 2 - L ^ 2 := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h <;> nlinarith
      exact mul_nonneg hge (hf_bd t).1
  have hint_ind : ∀ (a b : ℝ) (h : ℝ → ℝ), Continuous h →
      Integrable ((Set.Ioc a b).indicator h) volume := fun a b h hc =>
    (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc
  have hwf_eq : (fun t => w t * f t) = fun t =>
      ∑ k ∈ range n, (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (fun s => w s * p k) t := by
    ext t; dsimp only [f]; rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases ht : t ∈ Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]
  have hwg_eq : (fun t => w t * g t) =
      (Set.Ioc (μ - L) (μ + L)).indicator (fun s => w s * M) := by
    ext t; dsimp only [g]
    by_cases ht : t ∈ Set.Ioc (μ - L) (μ + L)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]
  have hw_cont : Continuous w := ((continuous_id.sub continuous_const).pow 2).sub continuous_const
  have hint_sum_aux : ∀ (s : Finset ℕ) (h : ℕ → ℝ → ℝ),
      (∀ k ∈ s, Integrable (h k) volume) →
      Integrable (fun t => ∑ k ∈ s, h k t) volume ∧
      ∫ t, (∑ k ∈ s, h k t) = ∑ k ∈ s, ∫ t, h k t := by
    intro s h hs; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h_a := hs a (mem_insert_self a s)
      obtain ⟨hi_s, heq_s⟩ := ih fun k hk => hs k (mem_insert_of_mem hk)
      have hfn : (fun t => ∑ k ∈ insert a s, h k t) = fun t => h a t + ∑ k ∈ s, h k t := by
        ext t; exact sum_insert ha
      rw [hfn, sum_insert ha]
      exact ⟨h_a.add hi_s, by rw [integral_add h_a hi_s, heq_s]⟩
  obtain ⟨hint_wf', hsum_wf'⟩ := hint_sum_aux (range n)
    (fun k => (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (fun s => w s * p k))
    fun k _ => hint_ind _ _ _ (hw_cont.mul continuous_const)
  have hint_wf : Integrable (fun t => w t * f t) volume := by rw [hwf_eq]; exact hint_wf'
  have hint_wg : Integrable (fun t => w t * g t) volume := by
    rw [hwg_eq]; exact hint_ind _ _ _ (hw_cont.mul continuous_const)
  have hnonneg : 0 ≤ ∫ t, (w t * f t - w t * g t) :=
    integral_nonneg fun t => show (0 : ℝ) ≤ w t * f t - w t * g t by have := hpt t; linarith
  rw [integral_sub hint_wf hint_wg] at hnonneg
  have hint_w_ab : ∀ a b : ℝ, a ≤ b →
      ∫ t in Set.Ioc a b, w t = ((b - μ) ^ 3 - (a - μ) ^ 3) / 3 - L ^ 2 * (b - a) := fun a b hab => by
    rw [← intervalIntegral.integral_of_le hab]
    let F : ℝ → ℝ := fun t => (t - μ) ^ 3 / 3 - L ^ 2 * t
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt F (w t) t := fun t _ => by
      have h1 := (((hasDerivAt_id t).sub_const μ).pow 3).div_const 3
      have h2 := (hasDerivAt_id t).const_mul (L ^ 2)
      refine (h1.sub h2).congr_deriv ?_; dsimp only [w, id_eq]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hw_cont.continuousOn.intervalIntegrable]
    dsimp only [F]; ring
  have hIw_f : ∫ t, w t * f t = V + 1 / 12 - L ^ 2 := by
    rw [hwf_eq, hsum_wf']
    have hterm : ∀ k ∈ range n,
        ∫ t, (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (fun s => w s * p k) t =
          (((k : ℝ) - μ) ^ 2 + 1 / 12 - L ^ 2) * p k := fun k _ => by
      rw [integral_indicator measurableSet_Ioc, integral_mul_const,
          hint_w_ab _ _ (by linarith)]; ring
    rw [sum_congr rfl hterm]
    have hsplit : ∑ k ∈ range n, (((k : ℝ) - μ) ^ 2 + 1 / 12 - L ^ 2) * p k =
        (∑ k ∈ range n, ((k : ℝ) - μ) ^ 2 * p k) + (1 / 12 - L ^ 2) * ∑ k ∈ range n, p k := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [hsplit, hsum]; dsimp only [V]; ring
  have hIw_g : ∫ t, w t * g t = 1 / (12 * M ^ 2) - L ^ 2 := by
    rw [hwg_eq, integral_indicator measurableSet_Ioc, integral_mul_const,
        hint_w_ab _ _ (by linarith)]
    dsimp only [L]; field_simp [hM.ne']; ring
  linarith

private lemma sin_ge_sub_cube {v : ℝ} (hv : 0 ≤ v) : v - v ^ 3 / 6 ≤ Real.sin v := by
  have hd2 : ∀ s : ℝ, HasDerivAt (fun x => Real.cos x - 1 + x ^ 2 / 2) (-Real.sin s + s) s := fun s => by
    refine (((Real.hasDerivAt_cos s).sub_const 1).add (((hasDerivAt_id s).pow 2).div_const 2)).congr_deriv ?_
    dsimp only [id_eq]; push_cast; ring
  have h2 : ∀ t, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht => by
    have hm : MonotoneOn (fun s => Real.cos s - 1 + s ^ 2 / 2) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (by fun_prop)
        (fun s _ => (hd2 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hd2 s).deriv]; linarith [Real.sin_le (interior_subset hs).1])
    have := hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht; simp at this; linarith
  have hd3 : ∀ s : ℝ, HasDerivAt (fun x => Real.sin x - x + x ^ 3 / 6) (Real.cos s - 1 + s ^ 2 / 2) s := fun s => by
    refine (((Real.hasDerivAt_sin s).sub (hasDerivAt_id s)).add (((hasDerivAt_id s).pow 3).div_const 6)).congr_deriv ?_
    dsimp only [id_eq]; push_cast; ring
  have hm : MonotoneOn (fun s => Real.sin s - s + s ^ 3 / 6) (Set.Icc 0 v) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 v) (by fun_prop)
      (fun s _ => (hd3 s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd3 s).deriv]; linarith [h2 s (interior_subset hs).1])
  have := hm ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩ hv; simp at this; linarith

private lemma two_mul_sin_sq_pi_div_eight :
    2 * Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 2 := by
  have h := Real.cos_two_mul' (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h
  linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]

private lemma fourier_ortho_int (j : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (j : ℂ) * (u : ℂ)) =
      if j = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hj : j = 0
  · subst hj; simp [intervalIntegral.integral_const]; ring
  · rw [ite_eq_right hj]
    have hIj : Complex.I * (j : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hj)
    let F : ℝ → ℂ := fun u => Complex.exp (Complex.I * (j : ℂ) * (u : ℂ)) / (Complex.I * (j : ℂ))
    have hd : ∀ u ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (j : ℂ) * (u : ℂ))) u := fun u _ => by
      have hlin := Complex.ofRealCLM.hasDerivAt (x := u) |>.const_mul (Complex.I * (j : ℂ))
      refine (hlin.cexp.div_const (Complex.I * (j : ℂ))).congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
      field_simp [hIj]
    have hcont : Continuous (fun u : ℝ => Complex.exp (Complex.I * (j : ℂ) * (u : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.continuousOn.intervalIntegrable]
    dsimp only [F]
    have hper : Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (j : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (j : ℂ) * (Real.pi : ℂ) =
          Complex.I * (j : ℂ) * ((-Real.pi : ℝ) : ℂ) + (j : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

private lemma norm_bernoulli_cf_le (q u : ℝ) :
    ‖((1 - q : ℝ) : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ ≤
      Real.exp (-2 * (q * (1 - q)) * Real.sin (u / 2) ^ 2) := by
  have hsq : ‖((1 - q : ℝ) : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ ^ 2 =
      1 - 4 * (q * (1 - q)) * Real.sin (u / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply,
        show Complex.exp (Complex.I * (u : ℂ)) = (Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I by
          rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.add_im, Complex.mul_im,
      zero_mul, add_zero, zero_add]
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (u / 2); rw [show 2 * (u / 2) = u by ring] at h1
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    have hsc := Real.sin_sq_add_cos_sq u
    linear_combination q ^ 2 * hsc + 2 * q * (1 - q) * hcos
  have hle : 1 - 4 * (q * (1 - q)) * Real.sin (u / 2) ^ 2 ≤
      (Real.exp (-2 * (q * (1 - q)) * Real.sin (u / 2) ^ 2)) ^ 2 := by
    rw [show (Real.exp (-2 * (q * (1 - q)) * Real.sin (u / 2) ^ 2)) ^ 2 =
        Real.exp (-4 * (q * (1 - q)) * Real.sin (u / 2) ^ 2) by
      rw [sq, ← Real.exp_add]; congr 1; ring]
    linarith [Real.add_one_le_exp (-4 * (q * (1 - q)) * Real.sin (u / 2) ^ 2)]
  nlinarith [hsq, norm_nonneg (((1 - q : ℝ) : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (u : ℂ))),
    Real.exp_pos (-2 * (q * (1 - q)) * Real.sin (u / 2) ^ 2)]

/-- **Split Characteristic-Function Peak Upper Bound (`u_split = π / 4`):**
    Via Fourier inversion on `[-π, π]` and Mathlib's `integral_gaussian_Ioi`, for any
    `p : Fin r → [0, 1]` with `V = ∑ p_i (1 - p_i) > 0`,
    `P(S = k) ≤ 1 / (c_s √(2 π V)) + (3 / 4) exp(-((2 - √2) / 2) V)`
    where `c_s = 1 - (π / 8)^2 / 6`. -/
theorem split_cf_peak_upper {r : ℕ} {p : Fin r → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hV : 0 < ∑ i : Fin r, p i * (1 - p i)) (k : ℕ) :
    let V := ∑ i : Fin r, p i * (1 - p i)
    let cs := 1 - (Real.pi / 8) ^ 2 / 6
    pbPmf p k ≤ 1 / (cs * Real.sqrt (2 * Real.pi * V)) +
      (3 / 4) * Real.exp (-((2 - Real.sqrt 2) / 2) * V) := by
  intro V cs
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcs : 0 < cs := by dsimp only [cs]; have := Real.pi_lt_d2; nlinarith
  let φ : ℝ → ℂ := fun u =>
    ∏ i : Fin r, (((1 - p i : ℝ) : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * (u : ℂ)))
  have hφ_sum : ∀ u : ℝ, φ u =
      ∑ m ∈ range (r + 1), (pbPmf p m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) := fun u => by
    have hdeg : (pbPoly p).natDegree < r + 1 := by
      have hle : (pbPoly p).natDegree ≤ r := by
        unfold pbPoly
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        have h1 : ∀ i : Fin r, (C (1 - p i) + C (p i) * X).natDegree ≤ 1 := fun i =>
          le_trans (natDegree_add_le _ _) (max_le (by simp) (by
            exact le_trans (natDegree_mul_le) (by simp)))
        exact (sum_le_sum fun i _ => h1 i).trans (by simp)
      omega
    have heval := Polynomial.eval₂_eq_sum_range' (f := Complex.ofRealHom) (p := pbPoly p)
      (n := r + 1) hdeg (Complex.exp (Complex.I * (u : ℂ)))
    have hprod : (pbPoly p).eval₂ Complex.ofRealHom (Complex.exp (Complex.I * (u : ℂ))) = φ u := by
      unfold pbPoly φ
      change (Polynomial.eval₂RingHom Complex.ofRealHom _) _ = _
      rw [map_prod]; refine prod_congr rfl fun i _ => ?_
      simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X]
    rw [← hprod, heval]; refine sum_congr rfl fun m _ => ?_
    change (pbPmf p m : ℂ) * Complex.exp (Complex.I * (u : ℂ)) ^ m = _
    rw [← Complex.exp_nat_mul]; congr 2; ring
  have hinv : (pbPmf p k : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ u in (-Real.pi)..Real.pi, Complex.exp (-(Complex.I * (k : ℂ) * (u : ℂ))) * φ u := by
    have hrew : (fun u : ℝ => Complex.exp (-(Complex.I * (k : ℂ) * (u : ℂ))) * φ u) =
        fun (u : ℝ) => ∑ m ∈ range (r + 1),
          (pbPmf p m : ℂ) * Complex.exp (Complex.I * (((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ)) := by
      ext u; rw [hφ_sum u, mul_sum]; refine sum_congr rfl fun m _ => ?_
      rw [show Complex.exp (-(Complex.I * (k : ℂ) * (u : ℂ))) *
            ((pbPmf p m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))) =
          (pbPmf p m : ℂ) * (Complex.exp (-(Complex.I * (k : ℂ) * (u : ℂ))) *
            Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))) by ring,
          ← Complex.exp_add]
      congr 2; push_cast; ring
    have hint_fsum : ∀ (s : Finset ℕ) (h : ℕ → ℝ → ℂ),
        (∀ m ∈ s, IntervalIntegrable (h m) volume (-Real.pi) Real.pi) →
        IntervalIntegrable (fun u => ∑ m ∈ s, h m u) volume (-Real.pi) Real.pi ∧
        ∫ u in (-Real.pi)..Real.pi, (∑ m ∈ s, h m u) =
          ∑ m ∈ s, ∫ u in (-Real.pi)..Real.pi, h m u := by
      intro s h hs; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hfa := hs a (mem_insert_self a s)
        obtain ⟨hfs, heq_s⟩ := ih fun m hm => hs m (mem_insert_of_mem hm)
        have hfn : (fun u => ∑ m ∈ insert a s, h m u) = fun u => h a u + ∑ m ∈ s, h m u := by
          ext u; exact sum_insert ha
        rw [hfn, sum_insert ha]
        exact ⟨hfa.add hfs, by rw [intervalIntegral.integral_add hfa hfs, heq_s]⟩
    rw [hrew, (hint_fsum _ _ fun m _ =>
      (by fun_prop : Continuous fun u : ℝ =>
        (pbPmf p m : ℂ) * Complex.exp (Complex.I * (((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ))).continuousOn.intervalIntegrable).2]
    simp_rw [intervalIntegral.integral_const_mul, fourier_ortho_int]
    have hterm : ∀ m ∈ range (r + 1),
        (pbPmf p m : ℂ) * (if (m : ℤ) - (k : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
          if m = k then (pbPmf p k : ℂ) * (2 * Real.pi : ℂ) else 0 := fun m _ => by
      by_cases hmk : m = k
      · subst hmk; simp
      · simp [show (m : ℤ) - (k : ℤ) ≠ 0 by omega, hmk]
    rw [sum_congr rfl hterm]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hpi.ne')
    by_cases hkr : k ≤ r
    · simp only [sum_ite_eq', mem_range, show k < r + 1 by omega, ↓reduceIte]; field_simp [h2pi]
    · simp only [sum_ite_eq', mem_range, show ¬ k < r + 1 by omega, ↓reduceIte, mul_zero]
      rw [pbPmf_eq_zero_of_gt p k (by omega), Complex.ofReal_zero]
  have hnorm_φ : ∀ u : ℝ,
      ‖Complex.exp (-(Complex.I * (k : ℂ) * (u : ℂ))) * φ u‖ ≤
        Real.exp (-2 * V * Real.sin (u / 2) ^ 2) := fun u => by
    rw [norm_mul, show -(Complex.I * (k : ℂ) * (u : ℂ)) = ((-((k : ℝ) * u) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    dsimp only [φ]; rw [norm_prod]
    have hprod_le : ∀ (s : Finset (Fin r)),
        ∏ i ∈ s, ‖((1 - p i : ℝ) : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ ≤
        ∏ i ∈ s, Real.exp (-2 * (p i * (1 - p i)) * Real.sin (u / 2) ^ 2) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [prod_insert ha, prod_insert ha]
        exact mul_le_mul (norm_bernoulli_cf_le (p a) u) ih
          (prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
    calc ∏ i : Fin r, ‖((1 - p i : ℝ) : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖
        ≤ ∏ i : Fin r, Real.exp (-2 * (p i * (1 - p i)) * Real.sin (u / 2) ^ 2) := hprod_le univ
      _ = Real.exp (∑ i : Fin r, (-2 * (p i * (1 - p i)) * Real.sin (u / 2) ^ 2)) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (-2 * V * Real.sin (u / 2) ^ 2) := by
          congr 1; dsimp only [V]; rw [mul_sum, sum_mul]
  let g : ℝ → ℝ := fun u => Real.exp (-2 * V * Real.sin (u / 2) ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hφ_cont : Continuous (fun u : ℝ => Complex.exp (-(Complex.I * (k : ℂ) * (u : ℂ))) * φ u) := by
    dsimp only [φ]; fun_prop
  have hstep1 : pbPmf p k ≤ (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, g u := by
    have hn := congrArg norm hinv
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pbPmf_nonneg hp k),
        norm_mul, norm_div, norm_one,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hn
    rw [hn]
    refine mul_le_mul_of_nonneg_left (le_trans
      (intervalIntegral.norm_integral_le_integral_norm (by linarith))
      (intervalIntegral.integral_mono_on (by linarith)
        hφ_cont.norm.continuousOn.intervalIntegrable hg_cont.continuousOn.intervalIntegrable
        fun u _ => hnorm_φ u)) (by positivity)
  have heven : ∫ u in (-Real.pi)..Real.pi, g u = 2 * ∫ u in (0 : ℝ)..Real.pi, g u := by
    have hsp : ∫ u in (-Real.pi)..Real.pi, g u =
        (∫ u in (-Real.pi)..0, g u) + ∫ u in (0 : ℝ)..Real.pi, g u :=
      (intervalIntegral.integral_add_adjacent_intervals
        hg_cont.continuousOn.intervalIntegrable hg_cont.continuousOn.intervalIntegrable).symm
    have hneg : ∫ u in (-Real.pi)..0, g u = ∫ u in (0 : ℝ)..Real.pi, g u := by
      have hcomp := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := Real.pi)
      simp only [neg_zero] at hcomp
      rw [show (fun u => g (-u)) = g by ext u; dsimp only [g]; rw [neg_div, Real.sin_neg, neg_sq]] at hcomp
      exact hcomp.symm
    linarith
  have hsplit : ∫ u in (0 : ℝ)..Real.pi, g u =
      (∫ u in (0 : ℝ)..(Real.pi / 4), g u) + ∫ u in (Real.pi / 4)..Real.pi, g u :=
    (intervalIntegral.integral_add_adjacent_intervals
      hg_cont.continuousOn.intervalIntegrable hg_cont.continuousOn.intervalIntegrable).symm
  set b : ℝ := cs ^ 2 * V / 2
  have hb : 0 < b := by positivity
  have hpart1 : ∫ u in (0 : ℝ)..(Real.pi / 4), g u ≤ Real.sqrt (Real.pi / b) / 2 := calc
    ∫ u in (0 : ℝ)..(Real.pi / 4), g u
        ≤ ∫ u in (0 : ℝ)..(Real.pi / 4), Real.exp (-b * u ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            hg_cont.continuousOn.intervalIntegrable
            (by fun_prop : Continuous fun u : ℝ => Real.exp (-b * u ^ 2)).continuousOn.intervalIntegrable
            fun u hu => Real.exp_le_exp.2 ?_
          have hv0 : 0 ≤ u / 2 := by linarith [hu.1]
          have hcs_u : cs * (u / 2) ≤ Real.sin (u / 2) := by
            dsimp only [cs]; have hsq : (u / 2) ^ 2 ≤ (Real.pi / 8) ^ 2 := by nlinarith [hu.1, hu.2]
            nlinarith [sin_ge_sub_cube hv0]
          have hsq_sin : (cs * (u / 2)) ^ 2 ≤ Real.sin (u / 2) ^ 2 := by
            nlinarith [mul_nonneg hcs.le hv0]
          dsimp only [b]; nlinarith
      _ = ∫ u in Set.Ioc (0 : ℝ) (Real.pi / 4), Real.exp (-b * u ^ 2) :=
          intervalIntegral.integral_of_le (by linarith)
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u ^ 2) :=
          setIntegral_mono_set (integrableOn_Ioi_exp_neg_mul_sq_iff.2 hb)
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      _ = Real.sqrt (Real.pi / b) / 2 := integral_gaussian_Ioi b
  have hpart2 : ∫ u in (Real.pi / 4)..Real.pi, g u ≤
      (3 * Real.pi / 4) * Real.exp (-((2 - Real.sqrt 2) / 2) * V) := by
    calc ∫ u in (Real.pi / 4)..Real.pi, g u
        ≤ ∫ _u in (Real.pi / 4)..Real.pi, Real.exp (-((2 - Real.sqrt 2) / 2) * V) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            hg_cont.continuousOn.intervalIntegrable continuousOn_const.intervalIntegrable
            fun u hu => Real.exp_le_exp.2 ?_
          have hs_le : Real.sin (Real.pi / 8) ≤ Real.sin (u / 2) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hu.2]) (by linarith [hu.1])
          have hs0 : 0 ≤ Real.sin (Real.pi / 8) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          have hsq : Real.sin (Real.pi / 8) ^ 2 ≤ Real.sin (u / 2) ^ 2 := by nlinarith
          have h2s : (2 - Real.sqrt 2) / 2 ≤ 2 * Real.sin (u / 2) ^ 2 := by
            linarith [two_mul_sin_sq_pi_div_eight]
          nlinarith [hV]
      _ = (3 * Real.pi / 4) * Real.exp (-((2 - Real.sqrt 2) / 2) * V) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hgauss_simp : (1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) =
      1 / (cs * Real.sqrt (2 * Real.pi * V)) := by
    have hrat : Real.pi / b = 2 * Real.pi / (cs ^ 2 * V) := by
      dsimp only [b]; field_simp [hcs.ne', hV.ne']
    rw [hrat, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg cs), Real.sqrt_sq hcs.le,
        Real.sqrt_mul (by positivity) V]
    field_simp [hpi.ne', hcs.ne', (Real.sqrt_pos.2 hV).ne',
      (Real.sqrt_pos.2 (show 0 < 2 * Real.pi by positivity)).ne']
    rw [Real.sq_sqrt (by positivity)]
  have htail_simp : (1 / Real.pi) * ((3 * Real.pi / 4) * Real.exp (-((2 - Real.sqrt 2) / 2) * V)) =
      (3 / 4) * Real.exp (-((2 - Real.sqrt 2) / 2) * V) := by field_simp [hpi.ne']
  calc pbPmf p k
      ≤ (1 / Real.pi) * ((∫ u in (0 : ℝ)..(Real.pi / 4), g u) +
          ∫ u in (Real.pi / 4)..Real.pi, g u) := by
        rw [heven, hsplit] at hstep1
        have heq : (1 / (2 * Real.pi)) * (2 * ((∫ u in (0 : ℝ)..(Real.pi / 4), g u) +
            ∫ u in (Real.pi / 4)..Real.pi, g u)) =
            (1 / Real.pi) * ((∫ u in (0 : ℝ)..(Real.pi / 4), g u) +
            ∫ u in (Real.pi / 4)..Real.pi, g u) := by field_simp [hpi.ne']
        linarith
    _ ≤ (1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2 +
          (3 * Real.pi / 4) * Real.exp (-((2 - Real.sqrt 2) / 2) * V)) :=
        mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)
    _ = _ := by rw [mul_add, hgauss_simp, htail_simp]

/-- `y ↦ √y · exp(-α y)` is decreasing on `[y₁, ∞)` whenever `1 ≤ 2 α y₁` (`y₁ > 0`). -/
lemma sqrt_mul_exp_neg_anti {α y₁ y₂ : ℝ} (hy1 : 0 < y₁) (h12 : y₁ ≤ y₂) (hα : 1 ≤ 2 * α * y₁) :
    Real.sqrt y₂ * Real.exp (-α * y₂) ≤ Real.sqrt y₁ * Real.exp (-α * y₁) := by
  have hd : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => Real.sqrt s * Real.exp (-α * s))
        ((1 - 2 * α * t) / (2 * Real.sqrt t) * Real.exp (-α * t)) t := fun t ht => by
    refine ((Real.hasDerivAt_sqrt ht.ne').mul (((hasDerivAt_id t).const_mul (-α)).exp)).congr_deriv ?_
    dsimp only [id_eq]
    have hsq := Real.sq_sqrt ht.le
    field_simp [(Real.sqrt_pos.2 ht).ne']; nlinarith
  have hm : AntitoneOn (fun s => Real.sqrt s * Real.exp (-α * s)) (Set.Icc y₁ y₂) :=
    antitoneOn_of_deriv_nonpos (convex_Icc y₁ y₂)
      (fun t ht => (hd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hti := interior_subset ht; have ht0 : 0 < t := by linarith [hti.1]
        rw [(hd t ht0).deriv]
        have hα_pos : 0 < α := by nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hti.1]) (by positivity))
          (Real.exp_pos _).le)
  exact hm ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12

/-! ### 7. High-Precision `log`/`exp` Bounds, `dyPowSqCe`, Tail Lemmas & `darroch_x_le_31_2` -/

/-- `atanh` bracket for `log((1 + u) / (1 - u))` on `[0, 1)`. -/
lemma log_atanh_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u + 2 * u ^ 3 / 3 ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 * u ^ 3 / 3 + 2 * u ^ 5 / (5 * (1 - u ^ 2)) := by
  have hd_log : ∀ t : ℝ, 0 ≤ t → t < 1 →
      HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := fun t ht0 ht1 => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      have := (hasDerivAt_id t).const_sub 1; simpa using this
    have hq := h1.div h2 (by linarith)
    have hq_ne : ((1 + t) / (1 - t)) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    refine (hq.log hq_ne).congr_deriv ?_
    dsimp only [Pi.div_apply]
    field_simp [show 1 - t ≠ 0 by linarith, show 1 + t ≠ 0 by linarith,
      show 1 - t ^ 2 ≠ 0 by nlinarith]; ring
  constructor
  · have hd : ∀ t : ℝ, 0 ≤ t → t < 1 →
        HasDerivAt (fun s => Real.log ((1 + s) / (1 - s)) - (2 * s + 2 * s ^ 3 / 3))
          (2 * t ^ 4 / (1 - t ^ 2)) t := fun t ht0 ht1 => by
      have hp := ((hasDerivAt_id t).const_mul 2).add ((((hasDerivAt_id t).pow 3).const_mul 2).div_const 3)
      refine ((hd_log t ht0 ht1).sub hp).congr_deriv ?_
      dsimp only [id_eq]; push_cast; field_simp [show 1 - t ^ 2 ≠ 0 by nlinarith]; ring
    have hm : MonotoneOn (fun s => Real.log ((1 + s) / (1 - s)) - (2 * s + 2 * s ^ 3 / 3))
        (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun t ht => (hd t ht.1 (lt_of_le_of_lt ht.2 hu1)).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht).1
          (lt_of_le_of_lt (interior_subset ht).2 hu1)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hti := interior_subset ht
          rw [(hd t hti.1 (lt_of_le_of_lt hti.2 hu1)).deriv]
          exact div_nonneg (by positivity) (by nlinarith [hti.1, lt_of_le_of_lt hti.2 hu1]))
    have := hm ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0; simp at this; linarith
  · set K : ℝ := 1 / (1 - u ^ 2)
    have hK_pos : 0 < 1 - u ^ 2 := by nlinarith
    have hd : ∀ t : ℝ, 0 ≤ t → t < 1 →
        HasDerivAt (fun s => 2 * s + 2 * s ^ 3 / 3 + 2 * K * s ^ 5 / 5 -
            Real.log ((1 + s) / (1 - s)))
          (2 * t ^ 4 * (K - 1 / (1 - t ^ 2))) t := fun t ht0 ht1 => by
      have hp := (((hasDerivAt_id t).const_mul 2).add
          ((((hasDerivAt_id t).pow 3).const_mul 2).div_const 3)).add
        ((((hasDerivAt_id t).pow 5).const_mul (2 * K)).div_const 5)
      refine (hp.sub (hd_log t ht0 ht1)).congr_deriv ?_
      dsimp only [id_eq]; push_cast; field_simp [show 1 - t ^ 2 ≠ 0 by nlinarith]; ring
    have hm : MonotoneOn (fun s => 2 * s + 2 * s ^ 3 / 3 + 2 * K * s ^ 5 / 5 -
        Real.log ((1 + s) / (1 - s))) (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun t ht => (hd t ht.1 (lt_of_le_of_lt ht.2 hu1)).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht).1
          (lt_of_le_of_lt (interior_subset ht).2 hu1)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hti := interior_subset ht
          have ht1 : t < 1 := lt_of_le_of_lt hti.2 hu1
          rw [(hd t hti.1 ht1).deriv]
          have hle : 1 / (1 - t ^ 2) ≤ K :=
            div_le_div_of_nonneg_left zero_le_one hK_pos (by nlinarith [hti.1, hti.2])
          exact mul_nonneg (by positivity) (by linarith))
    have := hm ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0; simp at this
    have heq : 2 * K * u ^ 5 / 5 = 2 * u ^ 5 / (5 * (1 - u ^ 2)) := by
      dsimp only [K]; field_simp [hK_pos.ne']
    linarith

/-- Seven-digit Machin logarithm enclosures for the primes `2, 3, 5, 7, 11, 17, 29`. -/
theorem prime_log_bounds_7 :
    ((6931469 / 10000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 6931474 / 10000000) ∧
    ((10986120 / 10000000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 10986125 / 10000000) ∧
    ((16094376 / 10000000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 16094383 / 10000000) ∧
    ((19459098 / 10000000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 19459105 / 10000000) ∧
    ((23978949 / 10000000 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 23978956 / 10000000) ∧
    ((28332125 / 10000000 : ℝ) ≤ Real.log 17 ∧ Real.log 17 ≤ 28332142 / 10000000) ∧
    ((33672945 / 10000000 : ℝ) ≤ Real.log 29 ∧ Real.log 29 ≤ 33672972 / 10000000) := by
  have ha := log_atanh_bounds (u := (1 / 31 : ℝ)) (by norm_num) (by norm_num)
  have hb := log_atanh_bounds (u := (1 / 49 : ℝ)) (by norm_num) (by norm_num)
  have hc := log_atanh_bounds (u := (1 / 161 : ℝ)) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 31) / (1 - 1 / 31) = 16 / 15 by norm_num] at ha
  rw [show ((1 : ℝ) + 1 / 49) / (1 - 1 / 49) = 25 / 24 by norm_num] at hb
  rw [show ((1 : ℝ) + 1 / 161) / (1 - 1 / 161) = 81 / 80 by norm_num] at hc
  norm_num at ha hb hc
  have hlog_a : Real.log (16 / 15 : ℝ) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow,
        show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    push_cast; ring
  have hlog_b : Real.log (25 / 24 : ℝ) = 2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow,
        show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have hlog_c : Real.log (81 / 80 : ℝ) = 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow,
        show (80 : ℝ) = 2 ^ 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have hl2 : (6931469 / 10000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 6931474 / 10000000 := by
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hlog_a, hlog_b, hlog_c]
  have hl3 : (10986120 / 10000000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 10986125 / 10000000 := by
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hlog_a, hlog_b, hlog_c]
  have hl5 : (16094376 / 10000000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 16094383 / 10000000 := by
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hlog_a, hlog_b, hlog_c]
  have h7 := log_atanh_bounds (u := (1 / 99 : ℝ)) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 99) / (1 - 1 / 99) = 50 / 49 by norm_num] at h7; norm_num at h7
  have hlog_7 : Real.log (50 / 49 : ℝ) = Real.log 2 + 2 * Real.log 5 - 2 * Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
        show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hl7 : (19459098 / 10000000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 19459105 / 10000000 := by
    constructor <;> linarith [hl2.1, hl2.2, hl5.1, hl5.2, h7.1, h7.2, hlog_7]
  have h11 := log_atanh_bounds (u := (1 / 241 : ℝ)) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 241) / (1 - 1 / 241) = 121 / 120 by norm_num] at h11; norm_num at h11
  have hlog_11 : Real.log (121 / 120 : ℝ) =
      2 * Real.log 11 - (3 * Real.log 2 + Real.log 3 + Real.log 5) := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (121 : ℝ) = 11 ^ 2 by norm_num, Real.log_pow,
        show (120 : ℝ) = 2 ^ 3 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; push_cast; ring
  have hl11 : (23978949 / 10000000 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 23978956 / 10000000 := by
    constructor <;> linarith [hl2.1, hl2.2, hl3.1, hl3.2, hl5.1, hl5.2, h11.1, h11.2, hlog_11]
  have h17 := log_atanh_bounds (u := (1 / 577 : ℝ)) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 577) / (1 - 1 / 577) = 289 / 288 by norm_num] at h17; norm_num at h17
  have hlog_17 : Real.log (289 / 288 : ℝ) = 2 * Real.log 17 - (5 * Real.log 2 + 2 * Real.log 3) := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (289 : ℝ) = 17 ^ 2 by norm_num, Real.log_pow,
        show (288 : ℝ) = 2 ^ 5 * 3 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have hl17 : (28332125 / 10000000 : ℝ) ≤ Real.log 17 ∧ Real.log 17 ≤ 28332142 / 10000000 := by
    constructor <;> linarith [hl2.1, hl2.2, hl3.1, hl3.2, h17.1, h17.2, hlog_17]
  have h29 := log_atanh_bounds (u := (1 / 1681 : ℝ)) (by norm_num) (by norm_num)
  rw [show ((1 : ℝ) + 1 / 1681) / (1 - 1 / 1681) = 841 / 840 by norm_num] at h29; norm_num at h29
  have hlog_29 : Real.log (841 / 840 : ℝ) =
      2 * Real.log 29 - (3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7) := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (841 : ℝ) = 29 ^ 2 by norm_num, Real.log_pow,
        show (840 : ℝ) = 2 ^ 3 * 3 * 5 * 7 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have hl29 : (33672945 / 10000000 : ℝ) ≤ Real.log 29 ∧ Real.log 29 ≤ 33672972 / 10000000 := by
    constructor <;> linarith [hl2.1, hl2.2, hl3.1, hl3.2, hl5.1, hl5.2, hl7.1, hl7.2, h29.1, h29.2, hlog_29]
  exact ⟨hl2, hl3, hl5, hl7, hl11, hl17, hl29⟩

/-- Elementary degree-6 Taylor lower & upper bounds for `exp t` on `[0, 1/2]`. -/
lemma exp_taylor6_ge {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 7
  rw [show (range 7 : Finset ℕ) = {0, 1, 2, 3, 4, 5, 6} by decide] at h
  simp only [sum_insert, mem_insert, mem_singleton, zero_ne_one,
    Nat.reduceEqDiff, or_self, not_false_eq_true, sum_singleton, Nat.factorial,
    pow_zero, Nat.cast_one, div_one, pow_one] at h
  linarith

lemma exp_taylor6_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
      t ^ 6 / 720 + t ^ 7 / 2520 := by
  have hb := Real.exp_bound (x := t) (n := 7) (by rw [abs_of_nonneg ht0]; linarith) (by omega)
  have hsum : ∑ m ∈ range 7, t ^ m / (m.factorial : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 := by
    rw [show (range 7 : Finset ℕ) = {0, 1, 2, 3, 4, 5, 6} by decide]
    simp only [sum_insert, mem_insert, mem_singleton, zero_ne_one,
      Nat.reduceEqDiff, or_self, not_false_eq_true, sum_singleton, Nat.factorial,
      pow_zero, Nat.cast_one, div_one, pow_one]; ring
  rw [hsum, abs_of_nonneg ht0] at hb
  have hle := (abs_le.1 hb).2
  norm_num [Nat.factorial] at hle
  linarith [pow_nonneg ht0 7]

lemma exp_ge_via_div8 {t L : ℝ} (ht : 0 ≤ t)
    (h1 : L ≤ (1 + (t / 8) + (t / 8) ^ 2 / 2 + (t / 8) ^ 3 / 6 + (t / 8) ^ 4 / 24 +
      (t / 8) ^ 5 / 120 + (t / 8) ^ 6 / 720) ^ 8) :
    L ≤ Real.exp t := by
  have h2 := exp_taylor6_ge (t := t / 8) (by linarith)
  have he : Real.exp (t / 8) ^ 8 = Real.exp t := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [← he]
  exact le_trans h1 (pow_le_pow_left₀ (by positivity) h2 8)

lemma exp_le_via_div8 {t U : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 4)
    (h1 : (1 + (t / 8) + (t / 8) ^ 2 / 2 + (t / 8) ^ 3 / 6 + (t / 8) ^ 4 / 24 +
      (t / 8) ^ 5 / 120 + (t / 8) ^ 6 / 720 + (t / 8) ^ 7 / 2520) ^ 8 ≤ U) :
    Real.exp t ≤ U := by
  have h2 := exp_taylor6_le (t := t / 8) (by linarith) (by linarith)
  have he : Real.exp (t / 8) ^ 8 = Real.exp t := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [← he]
  exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le h2 8) h1

lemma exp_neg_le_of_ge {t L : ℝ} (hL : 0 < L) (h : L ≤ Real.exp t) :
    Real.exp (-t) ≤ L⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ hL h

/-- **Unconditional `varInf` Unimodality:** increasing on `(1, 3]`, decreasing on `[25/8, ∞)`. -/
lemma varInf_mono_Ioc_3 : MonotoneOn varInf (Set.Ioc 1 3) :=
  varInf_mono_on_Ioc_three (by linarith [prime_log_bounds_7.1.2])

lemma varInf_anti_Ici_25_8 : AntitoneOn varInf (Set.Ici (25 / 8)) := by
  refine varInf_anti_on_Ici_25_8 ?_
  unfold varSign
  have hlog : Real.log ((25 / 8 + 1) / 2 : ℝ) = Real.log 3 + Real.log 11 - 4 * Real.log 2 := by
    rw [show ((25 / 8 + 1) / 2 : ℝ) = 3 * 11 / 2 ^ 4 by norm_num,
        Real.log_div (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  rw [hlog]
  obtain ⟨hl2, hl3, _, _, hl11, _, _⟩ := prime_log_bounds_7
  norm_num; linarith

/-- **Finite-`d` Darroch Upper Ratio Bound (`x ≤ 31 / 2`):**
    For all `d ≥ 230` and `1 ≤ m ≤ d - 2 - d / 4`, `𝔓_d[m - 1] ≤ (31 / 2) · 𝔓_d[m]`. -/
theorem darroch_x_le_31_2 {d m : ℕ} (hd : 230 ≤ d) (hm1 : 1 ≤ m) (hmd : m ≤ d - 2 - d / 4) :
    ((PKernel d).coeff (m - 1) : ℝ) ≤ (31 / 2 : ℝ) * ((PKernel d).coeff m : ℝ) := by
  refine PKernel_ratio_le_of_mean (by omega) hm1 (by omega) (by norm_num) ?_
  have hmu : (3 / 4 : ℝ) ≤ muInf (31 / 2) := by
    unfold muInf
    have hlog : Real.log ((31 / 2 + 1) / 2 : ℝ) = Real.log 3 + Real.log 11 - 2 * Real.log 2 := by
      rw [show ((31 / 2 + 1) / 2 : ℝ) = 3 * 11 / 2 ^ 2 by norm_num,
          Real.log_div (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast; ring
    rw [hlog]
    obtain ⟨hl2, hl3, _, _, hl11, _, _⟩ := prime_log_bounds_7
    norm_num; linarith
  have hm_le : 4 * (m : ℝ) + 5 ≤ 3 * (d : ℝ) := by
    exact_mod_cast (show 4 * m + 5 ≤ 3 * d by omega)
  nlinarith

/-- Repeated-squaring dyadic ceiling power (`O(log e)` reductions inside `rfl`). -/
def dyPowSqCe (a : ℕ) : ℕ → ℕ
  | 0 => ONE_D
  | e + 1 =>
    if (e + 1) % 2 = 0 then
      let h := dyPowSqCe a ((e + 1) / 2)
      dyMulCe h h
    else dyMulCe (dyPowSqCe a e) a

lemma dyPowSqCe_sound {x : ℝ} {a : ℕ} (hx : 0 ≤ x) (hxa : x ≤ (a : ℝ) / (ONE_D : ℝ)) :
    ∀ e : ℕ, x ^ e ≤ (dyPowSqCe a e : ℝ) / (ONE_D : ℝ) := by
  intro e; induction e using Nat.strongRecOn with
  | ind e ih =>
    rcases e with _ | e'
    · simp [dyPowSqCe, div_self one_d_pos.ne']
    · unfold dyPowSqCe; split_ifs with hev
      · have hhalf := ih ((e' + 1) / 2) (by omega)
        have hpow : x ^ (e' + 1) = x ^ ((e' + 1) / 2) * x ^ ((e' + 1) / 2) := by
          rw [← pow_add, show (e' + 1) / 2 + (e' + 1) / 2 = e' + 1 by omega]
        rw [hpow]; exact dyMulCe_sound (pow_nonneg hx _) hhalf hhalf
      · rw [pow_succ]; exact dyMulCe_sound hx (ih e' (by omega)) hxa

/-- Geometric-ratio finite tail upper bound: if `0 ≤ f` and `f (k + 1) ≤ q * f k` for `k ≥ N`
    with `0 ≤ q < 1`, then `∑_{k = N}^M f k ≤ f N / (1 - q)`. -/
lemma sum_le_of_ratio {f : ℕ → ℝ} {q : ℝ} {N M : ℕ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hf0 : ∀ k, N ≤ k → 0 ≤ f k) (hstep : ∀ k, N ≤ k → f (k + 1) ≤ q * f k) :
    ∑ k ∈ Icc N M, f k ≤ f N / (1 - q) := by
  have hpow : ∀ t : ℕ, f (N + t) ≤ f N * q ^ t := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, pow_succ]
      calc f (N + t + 1) ≤ q * f (N + t) := hstep (N + t) (by omega)
        _ ≤ q * (f N * q ^ t) := mul_le_mul_of_nonneg_left ih hq0
        _ = f N * (q ^ t * q) := by ring
  by_cases hNM : N ≤ M
  · calc ∑ k ∈ Icc N M, f k
        = ∑ t ∈ range (M - N + 1), f (N + t) :=
          sum_bij (fun k _ => k - N) (fun k hk => mem_range.2 (by rw [mem_Icc] at hk; omega))
            (fun _ h1 _ h2 h => by rw [mem_Icc] at h1 h2; omega)
            (fun t ht => ⟨N + t, mem_Icc.2 (by rw [mem_range] at ht; omega), by omega⟩)
            (fun k hk => by rw [mem_Icc] at hk; rw [Nat.add_sub_cancel' hk.1])
      _ ≤ ∑ t ∈ range (M - N + 1), f N * q ^ t := sum_le_sum fun t _ => hpow t
      _ = f N * ∑ t ∈ range (M - N + 1), q ^ t := (mul_sum _ _ _).symm
      _ = f N * ((1 - q ^ (M - N + 1)) / (1 - q)) := by
          have hg : (q ^ (M - N + 1) - 1) / (q - 1) = (1 - q ^ (M - N + 1)) / (1 - q) := by
            field_simp [show q - 1 ≠ 0 by linarith, show 1 - q ≠ 0 by linarith]; ring
          rw [geom_sum_eq hq1.ne, hg]
      _ ≤ f N / (1 - q) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]
          nlinarith [hf0 N le_rfl, pow_nonneg hq0 (M - N + 1)]
  · rw [Icc_eq_empty hNM, sum_empty]; exact div_nonneg (hf0 N le_rfl) (by linarith)

/-- Elementary harmonic bound `∑_{h ∣ n, h ≥ 4} φ(h) / h^2 ≤ log n` for all `n ≥ 4`. -/
lemma sum_divisors_ge4_totient_le_log {n : ℕ} (hn : 4 ≤ n) :
    ∑ h ∈ n.divisors.filter (fun h => 4 ≤ h), ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) ≤
      Real.log (n : ℝ) := by
  have h1 : ∑ h ∈ n.divisors.filter (fun h => 4 ≤ h), ((h.totient : ℝ) / ((h * h : ℕ) : ℝ)) ≤
      ∑ h ∈ Icc 4 n, ((h : ℝ))⁻¹ := calc
    _ ≤ ∑ h ∈ n.divisors.filter (fun h => 4 ≤ h), ((h : ℝ))⁻¹ :=
        sum_le_sum fun h hh => by
          have hh4 : 4 ≤ h := (mem_filter.1 hh).2
          have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
          have hφ : (h.totient : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.totient_le h
          push_cast; rw [← one_div, div_le_div_iff₀ (by positivity) hh0]; nlinarith
    _ ≤ ∑ h ∈ Icc 4 n, ((h : ℝ))⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (fun h hh => by
          rw [mem_filter] at hh; rw [mem_Icc]
          exact ⟨hh.2, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hh.1)⟩)
          fun _ _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  have htel : ∀ m : ℕ, 3 ≤ m → ∑ h ∈ Icc 4 m, ((h : ℝ))⁻¹ ≤ Real.log (m : ℝ) - Real.log 3 := by
    intro m hm; induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm with he | hlt
      · obtain rfl : k = 2 := by omega
        simp
      · rw [show Icc 4 (k + 1) = insert (k + 1) (Icc 4 k) by
              ext x; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp)]
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          have := Real.one_sub_inv_le_log_of_pos (show 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) by positivity)
          rw [Real.log_div (by positivity) hk0.ne', inv_div] at this
          have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (((k + 1 : ℕ) : ℝ))⁻¹ := by
            push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by linarith]; ring
          linarith
        linarith [ih (by omega)]
  have hlog3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  linarith [h1, htel n (by omega)]

/-- Uniform normalized peak upper bound for `𝔓_n(x)` from `Var(X_{n,x}) ≥ n · vmin`. -/
lemma pk_peak_upper_of_vmin {n : ℕ} (hn : 1 ≤ n) {x vmin cg α cup : ℝ}
    (hx : 0 ≤ x) (hvm : 0 < vmin) (hcg : 1 / ((1 - (Real.pi / 8) ^ 2 / 6) * Real.sqrt (2 * Real.pi)) ≤ cg)
    (hα : α ≤ (2 - Real.sqrt 2) / 2) {s2 : ℝ} (hs2_pos : 0 < s2) (hαs : 1 ≤ 2 * α * s2)
    (hvar : (n : ℝ) * vmin ≤ ∑ i : Fin (n - 1), pkProb n x i * (1 - pkProb n x i))
    (hns : s2 ≤ (n : ℝ) * vmin)
    (hcup : (cg + (3 / 4) * Real.sqrt s2 * Real.exp (-α * s2)) / Real.sqrt vmin ≤ cup)
    (k : ℕ) :
    ((PKernel n).coeff k : ℝ) * x ^ k ≤
      (cup / Real.sqrt (n : ℝ)) * (PKernel n).eval₂ (Rat.castHom ℝ) x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set V := ∑ i : Fin (n - 1), pkProb n x i * (1 - pkProb n x i)
  have hV_pos : 0 < V := lt_of_lt_of_le (mul_pos hn0 hvm) hvar
  have hcf := split_cf_peak_upper (pkProb_mem_Icc hx) hV_pos k
  rw [pbPmf_pkProb_eq hn hx k, div_le_iff₀ (PKernel_eval₂_pos hn hx)] at hcf
  refine le_trans hcf (mul_le_mul_of_nonneg_right ?_ (PKernel_eval₂_pos hn hx).le)
  have hcs_pos : 0 < 1 - (Real.pi / 8) ^ 2 / 6 := by
    have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
  have h1 : 1 / ((1 - (Real.pi / 8) ^ 2 / 6) * Real.sqrt (2 * Real.pi * V)) ≤
      cg / (Real.sqrt (n : ℝ) * Real.sqrt vmin) := by
    rw [Real.sqrt_mul (by positivity) V,
        show 1 / ((1 - (Real.pi / 8) ^ 2 / 6) * (Real.sqrt (2 * Real.pi) * Real.sqrt V)) =
          (1 / ((1 - (Real.pi / 8) ^ 2 / 6) * Real.sqrt (2 * Real.pi))) / Real.sqrt V by
          field_simp [hcs_pos.ne', (Real.sqrt_pos.2 (show 0 < 2 * Real.pi by positivity)).ne',
            (Real.sqrt_pos.2 hV_pos).ne']]
    exact div_le_div₀ (le_trans (by positivity) hcg) hcg
      (mul_pos (Real.sqrt_pos.2 hn0) (Real.sqrt_pos.2 hvm))
      (by rw [← Real.sqrt_mul hn0.le]; exact Real.sqrt_le_sqrt hvar)
  have h2 : Real.exp (-((2 - Real.sqrt 2) / 2) * V) ≤
      Real.sqrt s2 * Real.exp (-α * s2) / (Real.sqrt (n : ℝ) * Real.sqrt vmin) := by
    have he1 : Real.exp (-((2 - Real.sqrt 2) / 2) * V) ≤ Real.exp (-α * V) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hanti := sqrt_mul_exp_neg_anti hs2_pos (le_trans hns hvar) hαs
    have hsq_le : Real.sqrt (n : ℝ) * Real.sqrt vmin ≤ Real.sqrt V := by
      rw [← Real.sqrt_mul hn0.le]; exact Real.sqrt_le_sqrt hvar
    rw [le_div_iff₀ (mul_pos (Real.sqrt_pos.2 hn0) (Real.sqrt_pos.2 hvm))]
    exact le_trans (mul_le_mul_of_nonneg_right he1 (by positivity))
      (le_trans (mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le) (by linarith))
  have hcomb : cg / (Real.sqrt (n : ℝ) * Real.sqrt vmin) +
      (3 / 4) * (Real.sqrt s2 * Real.exp (-α * s2) / (Real.sqrt (n : ℝ) * Real.sqrt vmin)) =
      ((cg + (3 / 4) * Real.sqrt s2 * Real.exp (-α * s2)) / Real.sqrt vmin) / Real.sqrt (n : ℝ) := by
    field_simp [(Real.sqrt_pos.2 hn0).ne', (Real.sqrt_pos.2 hvm).ne']
  calc _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = _ := hcomb
    _ ≤ cup / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right hcup (Real.sqrt_nonneg _)

/-- Uniform normalized peak lower bound at `x = p_{d, m-1} / p_{d, m}` via discrete bathtub. -/
lemma pk_peak_lower_of_vmax {d m : ℕ} (hd : 1 ≤ d) (hm1 : 1 ≤ m) (hmd : m < d) {vmax cLo : ℝ}
    (hvar : ∑ i : Fin (d - 1),
      pkProb d (((PKernel d).coeff (m - 1) : ℝ) / ((PKernel d).coeff m : ℝ)) i *
      (1 - pkProb d (((PKernel d).coeff (m - 1) : ℝ) / ((PKernel d).coeff m : ℝ)) i) ≤
      (d : ℝ) * vmax)
    (hclo_sq : 12 * cLo ^ 2 * (vmax + 1 / (12 * (d : ℝ))) ≤ 1) :
    let x : ℝ := ((PKernel d).coeff (m - 1) : ℝ) / ((PKernel d).coeff m : ℝ)
    (cLo / Real.sqrt (d : ℝ)) * (PKernel d).eval₂ (Rat.castHom ℝ) x ≤
      ((PKernel d).coeff m : ℝ) * x ^ m := by
  intro x
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hpm : (0 : ℝ) < ((PKernel d).coeff m : ℝ) := by exact_mod_cast PKernel_coeff_pos hd hmd
  have hpm1 : (0 : ℝ) < ((PKernel d).coeff (m - 1) : ℝ) := by
    exact_mod_cast PKernel_coeff_pos hd (by omega)
  have hx : 0 < x := div_pos hpm1 hpm
  have hPpos := PKernel_eval₂_pos hd hx.le
  set M : ℝ := pbPmf (pkProb d x) m
  have hM : 0 < M := by dsimp only [M]; rw [pbPmf_pkProb_eq hd hx.le m]; positivity
  have hbt := discrete_bathtub_lower (n := d) (p := pbPmf (pkProb d x)) (M := M) hM
    (fun k _ => pbPmf_nonneg (pkProb_mem_Icc hx.le) k)
    (fun k _ => by
      dsimp only [M]; rw [pbPmf_pkProb_eq hd hx.le k, pbPmf_pkProb_eq hd hx.le m]
      exact div_le_div_of_nonneg_right (PKernel_tilt_peak hd hm1 hmd k) hPpos.le)
    (by have := pbPmf_sum_one (pkProb d x); rwa [Nat.sub_add_cancel hd] at this)
  have hmean := pbPmf_mean (pkProb d x); rw [Nat.sub_add_cancel hd] at hmean
  have hvar_eq := pbPmf_var (pkProb d x); rw [Nat.sub_add_cancel hd] at hvar_eq
  dsimp only at hbt; rw [hmean, hvar_eq] at hbt
  have hM_ge : cLo / Real.sqrt (d : ℝ) ≤ M := by
    have h1 : 1 ≤ 12 * M ^ 2 * ((d : ℝ) * (vmax + 1 / (12 * (d : ℝ)))) := by
      have hsub : (d : ℝ) * vmax + 1 / 12 = (d : ℝ) * (vmax + 1 / (12 * (d : ℝ))) := by
        field_simp [hd0.ne']
      rw [div_le_iff₀ (by positivity)] at hbt; nlinarith [hvar, hsub]
    have hvp : 0 < vmax + 1 / (12 * (d : ℝ)) := by
      have hv_nn : 0 ≤ ∑ i : Fin (d - 1), pkProb d x i * (1 - pkProb d x i) :=
        sum_nonneg fun i _ => mul_nonneg (pkProb_mem_Icc hx.le i).1 (by linarith [(pkProb_mem_Icc hx.le i).2])
      have : 0 ≤ vmax := by nlinarith
      positivity
    have hsq : (cLo / Real.sqrt (d : ℝ)) ^ 2 ≤ M ^ 2 := by
      rw [div_pow, Real.sq_sqrt hd0.le, div_le_iff₀ hd0]
      nlinarith
    nlinarith [hM]
  dsimp only [M] at hM_ge; rw [pbPmf_pkProb_eq hd hx.le m, le_div_iff₀ hPpos] at hM_ge
  exact hM_ge

end Permutahedra132213.ZoneTwo
