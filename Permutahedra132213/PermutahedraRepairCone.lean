import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import Permutahedra132213.Permutahedra132213Statement
import Permutahedra132213.PermutahedraFiniteCert
import Permutahedra132213.PermutahedraASVMBridge

/-!
# Refined Eulerian Basis, Worpitzky, Repair Cone, Interlacing & ULC

Formalizes `v2` §5–6 of `arXiv:2609.06096v2` (de Castro) together with our strict interlacing,
simplicity, strict ultra-log-concavity, unimodality (Davis–Sagan 2018 Q3.13), cone exclusion,
and non-vacuity helpers (Theorem 3 / Table 1 evaluation follows in `Master.lean`):
1. Refined Eulerian recurrence `A_{d+1,i} = ∑_{k<i} t A_{d,k} + ∑_{k≥i} A_{d,k}`,
   `A_{d,i+1} - A_{d,i} = (t - 1) A_{d-1,i}`, `A_{d,d} = t A_{d,1}`, degrees, and constant terms.
2. **Lemma 13 (`refined_worpitzky`):** Exact binomial sum identity, `EhrhartNumeratorMatches`
   uniqueness, conditional `asvm_ehrhart_wrapper`, linear independence of `{A_{d,1}, …, A_{d,d}}`,
   and finite-repair cone exclusion criterion `not_in_finiteRepairFamily_of_neg`.
3. **Corollary 16 (`corollary16_cone_decomp`):** Exact telescoping decomposition `eq. (25)`,
   plus the differential insertion operators `L_d` and `R_d`.
4. **Lemmas 14 & 15 (`lemma15_repair_compatible`, `lemma15_cStar_sharp`):** Algebraic partial-
   fraction residue criterion (no limit arguments), compatibility of `Γ_{d,c}` for `d ≥ 4` and
   `0 ≤ c ≤ c_* = 2 - √3`, and uniform sharpness at `d = 4`.
5. **Simplicity, Strict Interlacing & ULC:** `tail_pos_implies_simple_interlacing`, strict Newton
   inequalities via Rolle's theorem (`IsStrictlyULC → IsStrictlyLogConcave → IsUnimodal`),
   and complex-root deduction (`NonVacuityStatement` Theorem 3 `H_1 = H_2 = 1` and Table 1 `H_3..H_6` evaluation follow in `Master.lean`).
-/

namespace Permutahedra132213.RepairCone

open Finset Polynomial
open Permutahedra132213.FiniteCert
open Permutahedra132213.ASVMBridge

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-! ### 1. Refined Eulerian Polynomials `A_{d, i}(t)` & Recurrences -/

lemma refinedEulerian_zero_right (d : ℕ) : refinedEulerian d 0 = 0 := by
  unfold refinedEulerian
  apply Finset.sum_eq_zero; intro π hπ
  rcases Finset.mem_filter.1 hπ with ⟨_, h2⟩
  split_ifs at h2 with h

lemma refinedEulerian_of_gt {d i : ℕ} (hi : d < i) : refinedEulerian d i = 0 := by
  unfold refinedEulerian
  apply Finset.sum_eq_zero; intro π hπ
  rw [Finset.mem_filter] at hπ
  split_ifs at hπ with h
  · have := (π ⟨0, h⟩).isLt; omega
  · exact hπ.2.elim

lemma refinedEulerian_one_one : refinedEulerian 1 1 = 1 := by
  unfold refinedEulerian
  have hf : Finset.univ.filter (fun π : Equiv.Perm (Fin 1) =>
      if h : 0 < 1 then (π ⟨0, h⟩).val + 1 = 1 else False) = {1} := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Nat.zero_lt_one, ↓reduceDIte]
    exact ⟨fun _ => Equiv.ext fun x => by fin_cases x; simp [Fin.eq_zero], fun h => by subst h; simp⟩
  rw [hf, Finset.sum_singleton]; simp [des]

/-- Lift `τ ∈ S_d` to `π ∈ S_{d+1}` with `π(0) = i₀` and `π(j + 1) = i₀.succAbove (τ j)`. -/
noncomputable def liftPerm {d : ℕ} (i₀ : Fin (d + 1)) (τ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin (d + 1)) :=
  Equiv.ofBijective
    (Fin.cases i₀ (fun j => i₀.succAbove (τ j)))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
      intro a b
      refine Fin.cases ?_ (fun j => ?_) a <;> refine Fin.cases ?_ (fun k => ?_) b <;> intro hab
      · rfl
      · exact absurd hab.symm (Fin.succAbove_ne i₀ (τ k))
      · exact absurd hab (Fin.succAbove_ne i₀ (τ j))
      · exact congrArg Fin.succ (τ.injective (Fin.succAbove_right_injective hab)), rfl⟩)

lemma liftPerm_zero {d : ℕ} (i₀ : Fin (d + 1)) (τ : Equiv.Perm (Fin d)) :
    liftPerm i₀ τ 0 = i₀ := rfl

lemma liftPerm_succ {d : ℕ} (i₀ : Fin (d + 1)) (τ : Equiv.Perm (Fin d)) (j : Fin d) :
    liftPerm i₀ τ j.succ = i₀.succAbove (τ j) := rfl

lemma des_liftPerm {d : ℕ} (hd : 1 ≤ d) (i₀ : Fin (d + 1)) (τ : Equiv.Perm (Fin d)) :
    des (liftPerm i₀ τ) = des τ + if (τ ⟨0, hd⟩).val < i₀.val then 1 else 0 := by
  cases d with
  | zero => omega
  | succ m =>
    unfold des
    let S := Finset.univ.filter fun k : Fin (m + 1) =>
      (liftPerm i₀ τ k.succ).val < (liftPerm i₀ τ k.castSucc).val
    let S_tail := S.filter (· ≠ 0)
    have hsplit : S.card = S_tail.card + if (0 : Fin (m + 1)) ∈ S then 1 else 0 := by
      by_cases h0 : (0 : Fin (m + 1)) ∈ S
      · rw [ite_eq_left h0, show S_tail = S.erase 0 by ext k; simp [S_tail, Finset.mem_erase, and_comm],
            Finset.card_erase_add_one h0]
      · rw [ite_eq_right h0, add_zero, show S_tail = S by
          ext k; simp only [S_tail, Finset.mem_filter, and_iff_left_iff_imp]; rintro hk rfl; exact h0 hk]
    have h0_iff : (0 : Fin (m + 1)) ∈ S ↔ (τ ⟨0, hd⟩).val < i₀.val := by
      dsimp only [S]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Fin.castSucc_zero, liftPerm_zero, liftPerm_succ]
      show (i₀.succAbove (τ 0)).val < i₀.val ↔ (τ 0).val < i₀.val
      unfold Fin.succAbove
      split_ifs with hlt
      · rfl
      · rw [Fin.lt_def, Fin.val_castSucc] at hlt
        simp only [Fin.val_succ]
        exact iff_of_false (by omega) hlt
    have htail_eq : S_tail.card =
        (Finset.univ.filter fun k : Fin m => (τ k.succ).val < (τ k.castSucc).val).card :=
      Finset.card_bij (fun k hk => k.pred (Finset.mem_filter.1 hk).2)
        (fun k hk => by
          obtain ⟨hkS, hkne⟩ := Finset.mem_filter.1 hk
          have hlt := (Finset.mem_filter.1 hkS).2
          have hkr : k = (k.pred hkne).succ := (Fin.succ_pred k hkne).symm
          rw [hkr, Fin.castSucc_succ, liftPerm_succ, liftPerm_succ] at hlt
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (Fin.succAbove_lt_succAbove_iff (p := i₀)).1 hlt⟩)
        (fun k₁ h₁ k₂ h₂ heq => by
          rw [← Fin.succ_pred k₁ (Finset.mem_filter.1 h₁).2,
              ← Fin.succ_pred k₂ (Finset.mem_filter.1 h₂).2, heq])
        (fun r hr => by
          have hlt := (Finset.mem_filter.1 hr).2
          refine ⟨r.succ, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            Fin.succ_ne_zero r⟩, Fin.pred_succ r⟩
          rw [Fin.castSucc_succ, liftPerm_succ, liftPerm_succ]
          exact (Fin.succAbove_lt_succAbove_iff (p := i₀)).2 hlt)
    change S.card =
      (Finset.univ.filter fun k : Fin m => (τ k.succ).val < (τ k.castSucc).val).card +
        if (τ ⟨0, hd⟩).val < i₀.val then 1 else 0
    rw [hsplit, htail_eq]; congr 1; exact if_congr h0_iff rfl rfl

/-- **Column Recurrence (`d ≥ 1, 1 ≤ i ≤ d + 1`):**
    `A_{d+1, i}(t) = ∑_{k=1}^{i-1} t A_{d, k}(t) + ∑_{k=i}^d A_{d, k}(t)`. -/
theorem refinedEulerian_recurrence {d i : ℕ} (hd : 1 ≤ d) (hi1 : 1 ≤ i) (hid : i ≤ d + 1) :
    refinedEulerian (d + 1) i =
      (∑ k ∈ Finset.Ico 1 i, Polynomial.X * refinedEulerian d k) +
      (∑ k ∈ Finset.Icc i d, refinedEulerian d k) := by
  let i₀ : Fin (d + 1) := ⟨i - 1, by omega⟩
  have hbij : refinedEulerian (d + 1) i =
      ∑ τ : Equiv.Perm (Fin d), Polynomial.X ^ des (liftPerm i₀ τ) := by
    unfold refinedEulerian; symm
    refine Finset.sum_bij (fun τ _ => liftPerm i₀ τ)
      (fun τ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simp only [Nat.succ_pos, ↓reduceDIte]
        change (liftPerm i₀ τ 0).val + 1 = i; rw [liftPerm_zero]; dsimp [i₀]; omega⟩)
      (fun τ₁ _ τ₂ _ heq => Equiv.ext fun j =>
        Fin.succAbove_right_injective (p := i₀) (by
          have := Equiv.congr_fun heq j.succ; simpa [liftPerm_succ] using this))
      (fun π hπ => by
        have hp0 : π 0 = i₀ := by
          have h := (Finset.mem_filter.1 hπ).2; simp only [Nat.succ_pos, ↓reduceDIte] at h
          have h' : (π 0).val + 1 = i := h
          exact Fin.ext (by dsimp [i₀]; omega)
        have hne : ∀ j : Fin d, π j.succ ≠ i₀ := fun j heq =>
          Fin.succ_ne_zero j (π.injective (heq.trans hp0.symm))
        have hex : ∀ j : Fin d, ∃ r : Fin d, i₀.succAbove r = π j.succ := fun j =>
          Fin.exists_succAbove_eq (hne j)
        let f : Fin d → Fin d := fun j => (hex j).choose
        have hf_succ : ∀ j : Fin d, i₀.succAbove (f j) = π j.succ := fun j =>
          (hex j).choose_spec
        have hfinj : Function.Injective f := fun j₁ j₂ h =>
          Fin.succ_injective _ (π.injective (by rw [← hf_succ j₁, ← hf_succ j₂, h]))
        let τ : Equiv.Perm (Fin d) :=
          Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, rfl⟩)
        refine ⟨τ, Finset.mem_univ _, Equiv.ext fun x => Fin.cases ?_ (fun j => ?_) x⟩
        · rw [liftPerm_zero, hp0]
        · rw [liftPerm_succ]; exact hf_succ j)
      (fun _ _ => rfl)
  rw [hbij, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 d)
    (g := fun τ : Equiv.Perm (Fin d) => (τ ⟨0, hd⟩).val + 1)
    (fun τ _ => Finset.mem_Icc.2 ⟨by omega, (τ ⟨0, hd⟩).isLt⟩)]
  have hun : Finset.Icc 1 d = Finset.Ico 1 i ∪ Finset.Icc i d := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdj : Disjoint (Finset.Ico 1 i) (Finset.Icc i d) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
  have hd0 : 0 < d := hd
  rw [hun, Finset.sum_union hdj]; congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ico.1 hk
    unfold refinedEulerian; rw [Finset.mul_sum]
    refine Finset.sum_congr (by ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd0, ↓reduceDIte]) fun τ hτ => ?_
    have htv : (τ ⟨0, hd⟩).val + 1 = k := by
      have h := (Finset.mem_filter.1 hτ).2; simp only [hd0, ↓reduceDIte] at h; exact h
    rw [des_liftPerm hd i₀ τ, ite_eq_left (by dsimp [i₀]; omega), pow_succ']
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.1 hk
    unfold refinedEulerian
    refine Finset.sum_congr (by ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd0, ↓reduceDIte]) fun τ hτ => ?_
    have htv : (τ ⟨0, hd⟩).val + 1 = k := by
      have h := (Finset.mem_filter.1 hτ).2; simp only [hd0, ↓reduceDIte] at h; exact h
    rw [des_liftPerm hd i₀ τ, ite_eq_right (by dsimp [i₀]; omega), add_zero]

/-- Adjacent difference `A_{d+1, i+1}(t) - A_{d+1, i}(t) = (t - 1) A_{d, i}(t)`. -/
theorem refinedEulerian_adj_diff {d i : ℕ} (hd : 1 ≤ d) (hi1 : 1 ≤ i) (hid : i ≤ d) :
    refinedEulerian (d + 1) (i + 1) - refinedEulerian (d + 1) i =
      (Polynomial.X - 1) * refinedEulerian d i := by
  rw [refinedEulerian_recurrence hd (by omega) (by omega),
      refinedEulerian_recurrence hd hi1 (by omega)]
  have h1 : Finset.Ico 1 (i + 1) = insert i (Finset.Ico 1 i) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h2 : Finset.Icc i d = insert i (Finset.Icc (i + 1) d) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]; ring

/-- End-shift identity `A_{d, d}(t) = t · A_{d, 1}(t)` for all `d ≥ 2`. -/
theorem refinedEulerian_top_eq {d : ℕ} (hd : 2 ≤ d) :
    refinedEulerian d d = Polynomial.X * refinedEulerian d 1 := by
  rcases d with _ | m; · omega
  rw [refinedEulerian_recurrence (by omega) (by omega) (le_refl _),
      refinedEulerian_recurrence (by omega) (le_refl 1) (by omega)]
  have he1 : Finset.Icc (m + 1) m = ∅ := by ext k; simp
  have he2 : Finset.Ico 1 1 = ∅ := by simp
  have heq : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by ext k; simp
  rw [he1, he2, heq, Finset.sum_empty, Finset.sum_empty, add_zero, zero_add, Finset.mul_sum]

lemma refinedEulerian_coeff_nonneg (d i k : ℕ) : 0 ≤ (refinedEulerian d i).coeff k := by
  unfold refinedEulerian; rw [coeff_finset_sum]
  exact Finset.sum_nonneg fun π _ => by rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num

private lemma des_pos_of_first_pos {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (h0 : 0 < (π 0).val) :
    0 < des π := by
  by_contra h; push Not at h
  have h0' : des π = 0 := Nat.eq_zero_of_le_zero h
  have hmono : ∀ t : ℕ, (ht : t < m + 1) → (π 0).val ≤ (π ⟨t, ht⟩).val := by
    intro t; induction t with
    | zero => intro _; exact le_refl _
    | succ s ihs =>
      intro ht
      have hns : ¬ (π ⟨s + 1, ht⟩).val < (π ⟨s, by omega⟩).val := fun hlt => by
        unfold des at h0'
        have hm : (⟨s, by omega⟩ : Fin m) ∈ Finset.univ.filter fun j : Fin m =>
            (π j.succ).val < (π j.castSucc).val := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
        exact (Finset.card_pos.2 ⟨_, hm⟩).ne' h0'
      exact le_trans (ihs (by omega)) (by omega)
  have hinv := hmono (π.symm 0).val (π.symm 0).isLt
  have heq : π ⟨(π.symm 0).val, (π.symm 0).isLt⟩ = 0 := π.apply_symm_apply 0
  rw [heq, Fin.val_zero] at hinv; omega

lemma refinedEulerian_eval_zero_of_ge_two {d i : ℕ} (hi : 2 ≤ i) :
    (refinedEulerian d i).eval 0 = 0 := by
  unfold refinedEulerian
  rw [eval_finset_sum]
  refine Finset.sum_eq_zero fun π hπ => ?_
  rcases d with _ | m
  · have := (Finset.mem_filter.1 hπ).2; simp at this
  · have hp0 : (π 0).val + 1 = i := by have := (Finset.mem_filter.1 hπ).2; simpa using this
    have hdp := des_pos_of_first_pos π (by omega)
    simp [zero_pow (ne_of_gt hdp)]

lemma refinedEulerian_eval_zero_one {d : ℕ} (hd : 1 ≤ d) :
    (refinedEulerian d 1).eval 0 = 1 := by
  induction d with
  | zero => omega
  | succ m ih =>
    rcases m with _ | r
    · rw [refinedEulerian_one_one, Polynomial.eval_one]
    · rw [refinedEulerian_recurrence (by omega) (le_refl 1) (by omega),
          show Finset.Ico 1 1 = ∅ by simp, Finset.sum_empty, zero_add,
          eval_finset_sum,
          show Finset.Icc 1 (r + 1) = insert 1 (Finset.Icc 2 (r + 1)) by ext k; simp; omega,
          Finset.sum_insert (by simp)]
      have h1 : (refinedEulerian (r + 1) 1).eval 0 = 1 := ih (by omega)
      have h2 : ∑ k ∈ Finset.Icc 2 (r + 1), (refinedEulerian (r + 1) k).eval 0 = 0 :=
        Finset.sum_eq_zero fun k hk => refinedEulerian_eval_zero_of_ge_two (Finset.mem_Icc.1 hk).1
      rw [h1, h2, add_zero]

theorem HPoly_eval_zero {d : ℕ} (hd : 1 ≤ d) : (HPoly d).eval 0 = 1 := by
  unfold HPoly; rw [eval_finset_sum]
  rw [Finset.sum_eq_single 0]
  · simp [a_coeff_zero d, refinedEulerian_eval_zero_one hd]
  · intro j _ hj
    simp [refinedEulerian_eval_zero_of_ge_two (by omega : 2 ≤ j + 1)]
  · intro hn; exact absurd (Finset.mem_range.2 hd) hn

lemma refinedEulerian_natDegree_le {d i : ℕ} (hd : 1 ≤ d) :
    (refinedEulerian d i).natDegree ≤ d - 1 := by
  unfold refinedEulerian
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun π _ => ?_)
  dsimp only [Function.comp_apply]; rw [Polynomial.natDegree_X_pow]
  cases d with
  | zero => omega
  | succ m => unfold des; exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma refinedEulerian_natDegree_lt_of_lt {d i : ℕ} (hd : 2 ≤ d) (hi : i < d) :
    (refinedEulerian d i).natDegree ≤ d - 2 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [refinedEulerian_zero_right]; simp
  · rcases d with _ | m; · omega
    rw [refinedEulerian_recurrence (by omega) (by omega) (by omega)]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
      have hk' := Finset.mem_Ico.1 hk
      dsimp only [Function.comp_apply]
      refine le_trans Polynomial.natDegree_mul_le ?_; rw [Polynomial.natDegree_X]
      rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2
      · omega
      · have := refinedEulerian_natDegree_lt_of_lt hm2 (by omega : k < m); omega
    · refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun k _ => ?_)
      dsimp only [Function.comp_apply]
      have := refinedEulerian_natDegree_le (d := m) (i := k) (by omega); omega

lemma refinedEulerian_top_coeff {d : ℕ} (hd : 1 ≤ d) :
    (refinedEulerian d d).coeff (d - 1) = 1 ∧ (refinedEulerian d d).natDegree = d - 1 := by
  induction d with
  | zero => omega
  | succ m ih =>
    rcases m with _ | r
    · simp [refinedEulerian_one_one]
    · have hc : (refinedEulerian (r + 2) (r + 2)).coeff (r + 1) = 1 := by
        rw [refinedEulerian_top_eq (by omega), Polynomial.coeff_X_mul,
            refinedEulerian_recurrence (by omega) (le_refl 1) (by omega),
            show Finset.Ico 1 1 = ∅ by simp, Finset.sum_empty, zero_add, coeff_finset_sum]
        rw [Finset.sum_eq_single (r + 1)]
        · exact (ih (by omega)).1
        · intro k hk hne; have hk' := Finset.mem_Icc.1 hk
          rcases r with _ | r'
          · omega
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (refinedEulerian_natDegree_lt_of_lt (by omega) (by omega)) (by omega))
        · intro hn; exact absurd (Finset.mem_Icc.2 ⟨by omega, le_refl _⟩) hn
      refine ⟨hc, le_antisymm (refinedEulerian_natDegree_le (by omega))
        (Polynomial.le_natDegree_of_ne_zero (by
          change (refinedEulerian (r + 2) (r + 2)).coeff (r + 1) ≠ 0; rw [hc]; norm_num))⟩

lemma HPoly_natDegree_lt {d : ℕ} (hd : 1 ≤ d) : (HPoly d).natDegree < d := by
  unfold HPoly; refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  have hle : (Finset.range d).sup
      (natDegree ∘ fun j => Polynomial.C (a_coeff d j : ℝ) * refinedEulerian d (j + 1)) ≤ d - 1 :=
    Finset.sup_le fun j _ => by
      dsimp only [Function.comp_apply]
      exact le_trans Polynomial.natDegree_mul_le
        (by rw [Polynomial.natDegree_C, zero_add]; exact refinedEulerian_natDegree_le hd)
  exact lt_of_le_of_lt hle (by omega)

lemma HPoly_top_coeff {d : ℕ} (hd : 1 ≤ d) :
    (HPoly d).coeff (d - 1) = (a_coeff d (d - 1) : ℝ) := by
  unfold HPoly; rw [coeff_finset_sum, Finset.sum_eq_single (d - 1)]
  · rw [Polynomial.coeff_C_mul, show d - 1 + 1 = d by omega, (refinedEulerian_top_coeff hd).1, mul_one]
  · intro j hj hne; rw [Finset.mem_range] at hj; rw [Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (refinedEulerian_natDegree_lt_of_lt (by omega) (by omega)) (by omega)), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn

/-! ### 2. Lemma 13 (Refined Worpitzky), Uniqueness & Linear Independence -/

private lemma hockey_stick {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    Nat.choose (r + d) d = ∑ s ∈ Finset.range (r + 1), Nat.choose (s + d - 1) (d - 1) := by
  rcases d with _ | d'
  · omega
  · induction r with
    | zero => simp
    | succ r' ih =>
      rw [Finset.sum_range_succ, ← ih, Nat.add_sub_cancel,
          show r' + 1 + (d' + 1) - 1 = r' + (d' + 1) by omega,
          show r' + 1 + (d' + 1) = (r' + (d' + 1)) + 1 by omega, Nat.choose_succ_succ]
      ring

/-- **Lemma 13 (`v2` `lem:refined-worpitzky`, eq. `(20)`):**
    `∑_{k < min d (m+1)} A_{d,i}[k] · binom(m - k + d - 1, d - 1) = m^{i-1} (m + 1)^{d - i}`. -/
theorem refined_worpitzky :
    ∀ (d i m : ℕ), 1 ≤ d → 1 ≤ i → i ≤ d →
      ∑ k ∈ Finset.range (min d (m + 1)),
        (refinedEulerian d i).coeff k * (Nat.choose (m - k + d - 1) (d - 1) : ℝ) =
      (m : ℝ) ^ (i - 1) * ((m : ℝ) + 1) ^ (d - i) := by
  intro d; induction d with
  | zero => intro _ _ h; omega
  | succ d ih =>
    rcases d with _ | d'
    · intro i m _ hi1 hid
      obtain rfl : i = 1 := by omega
      simp [refinedEulerian_one_one]
    · set D := d' + 1; have hD : 1 ≤ D := Nat.succ_pos d'
      intro i m _ hi1 hid
      have hhs_step : ∀ (j n : ℕ), 1 ≤ j → j ≤ D →
          ∑ k ∈ Finset.range (min D (n + 1)),
            (refinedEulerian D j).coeff k * (Nat.choose (n - k + D) D : ℝ) =
          ∑ s ∈ Finset.range (n + 1), (s : ℝ) ^ (j - 1) * ((s : ℝ) + 1) ^ (D - j) := by
        intro j n hj1 hjD
        have hhs : ∀ k ∈ Finset.range (min D (n + 1)),
            (Nat.choose (n - k + D) D : ℝ) =
              ∑ s ∈ Finset.range (n + 1),
                if k ≤ s then (Nat.choose (s - k + D - 1) (D - 1) : ℝ) else 0 := fun k hk => by
          rw [Finset.mem_range] at hk
          rw [hockey_stick hD (n - k), Nat.cast_sum, ← Finset.sum_filter]
          exact Finset.sum_bij (fun t _ => t + k)
            (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_range.2 (by rw [Finset.mem_range] at ht; omega), by omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun s hs => ⟨s - k, Finset.mem_range.2 (by
              have := Finset.mem_filter.1 hs; rw [Finset.mem_range] at this; omega),
              Nat.sub_add_cancel (Finset.mem_filter.1 hs).2⟩)
            (fun t _ => by simp)
        calc _ = ∑ k ∈ Finset.range (min D (n + 1)), ∑ s ∈ Finset.range (n + 1),
                  if k ≤ s then (refinedEulerian D j).coeff k * (Nat.choose (s - k + D - 1) (D - 1) : ℝ)
                  else 0 := Finset.sum_congr rfl fun k hk => by
                    rw [hhs k hk, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
          _ = ∑ s ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (min D (n + 1)),
                  if k ≤ s then (refinedEulerian D j).coeff k * (Nat.choose (s - k + D - 1) (D - 1) : ℝ)
                  else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun s hs => by
                rw [Finset.mem_range] at hs
                rw [← Finset.sum_filter, show (Finset.range (min D (n + 1))).filter (· ≤ s) =
                    Finset.range (min D (s + 1)) by ext k; simp; omega]
                exact ih j s hD hj1 hjD
      rw [refinedEulerian_recurrence hD hi1 hid]
      have hsc : ∀ k : ℕ,
          ((∑ j ∈ Finset.Ico 1 i, Polynomial.X * refinedEulerian D j) +
           (∑ j ∈ Finset.Icc i D, refinedEulerian D j)).coeff k =
          (∑ j ∈ Finset.Ico 1 i, if k = 0 then 0 else (refinedEulerian D j).coeff (k - 1)) +
          (∑ j ∈ Finset.Icc i D, (refinedEulerian D j).coeff k) := fun k => by
        rw [Polynomial.coeff_add, coeff_finset_sum, coeff_finset_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by cases k <;> simp [Polynomial.coeff_X_mul]
      simp_rw [Nat.add_sub_cancel, hsc, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.range (min (D + 1) (m + 1))) (t := Finset.Ico 1 i),
          Finset.sum_comm (s := Finset.range (min (D + 1) (m + 1))) (t := Finset.Icc i D)]
      have hhi : ∑ j ∈ Finset.Icc i D, ∑ k ∈ Finset.range (min (D + 1) (m + 1)),
            (refinedEulerian D j).coeff k * (Nat.choose (m - k + D) D : ℝ) =
          ∑ j ∈ Finset.Icc i D, ∑ s ∈ Finset.range (m + 1),
            (s : ℝ) ^ (j - 1) * ((s : ℝ) + 1) ^ (D - j) :=
        Finset.sum_congr rfl fun j hj => by
          have hj' := Finset.mem_Icc.1 hj
          have hd' : ∑ k ∈ Finset.range (min (D + 1) (m + 1)),
                (refinedEulerian D j).coeff k * (Nat.choose (m - k + D) D : ℝ) =
              ∑ k ∈ Finset.range (min D (m + 1)),
                (refinedEulerian D j).coeff k * (Nat.choose (m - k + D) D : ℝ) :=
            (Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hn => by
              simp only [Finset.mem_range] at hk hn
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt
                (lt_of_le_of_lt (refinedEulerian_natDegree_le hD) (by omega)), zero_mul]).symm
          rw [hd', hhs_step j m (by omega) hj'.2]
      have hlo : ∑ j ∈ Finset.Ico 1 i, ∑ k ∈ Finset.range (min (D + 1) (m + 1)),
            (if k = 0 then (0 : ℝ) else (refinedEulerian D j).coeff (k - 1)) *
              (Nat.choose (m - k + D) D : ℝ) =
          ∑ j ∈ Finset.Ico 1 i, ∑ s ∈ Finset.range m,
            (s : ℝ) ^ (j - 1) * ((s : ℝ) + 1) ^ (D - j) :=
        Finset.sum_congr rfl fun j hj => by
          have hj' := Finset.mem_Ico.1 hj
          rcases m with _ | m'
          · simp
          · rw [show min (D + 1) (m' + 2) = min D (m' + 1) + 1 by omega, Finset.sum_range_succ']
            simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
            rw [Finset.sum_congr rfl fun k' _ => by rw [show m' + 1 - (k' + 1) = m' - k' by omega]]
            exact hhs_step j m' hj'.1 (by omega)
      simp_rw [show ∀ x : ℕ, m - x + (D + 1) - 1 = m - x + D from fun x => by omega]
      rw [hlo, hhi]
      have hsm : ∑ j ∈ Finset.Icc i D, ∑ s ∈ Finset.range (m + 1),
            (s : ℝ) ^ (j - 1) * ((s : ℝ) + 1) ^ (D - j) =
          (∑ j ∈ Finset.Icc i D, ∑ s ∈ Finset.range m, (s : ℝ) ^ (j - 1) * ((s : ℝ) + 1) ^ (D - j)) +
          (∑ j ∈ Finset.Icc i D, (m : ℝ) ^ (j - 1) * ((m : ℝ) + 1) ^ (D - j)) := by
        simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
      have hun : Finset.Ico 1 i ∪ Finset.Icc i D = Finset.Icc 1 D := by ext k; simp; omega
      have hdj : Disjoint (Finset.Ico 1 i) (Finset.Icc i D) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
      rw [hsm, ← add_assoc, ← Finset.sum_union hdj, hun, Finset.sum_comm]
      have hgeom : ∀ (x : ℝ) (a b : ℕ), a ≤ b →
          ∑ j ∈ Finset.Icc (a + 1) b, x ^ (j - 1) * (x + 1) ^ (b - j) =
            x ^ a * (x + 1) ^ (b - a) - x ^ b := fun x a b hab => by
        have hb : ∑ j ∈ Finset.Icc (a + 1) b, x ^ (j - 1) * (x + 1) ^ (b - j) =
            x ^ a * ∑ r ∈ Finset.range (b - a), (x + 1) ^ r * x ^ (b - a - 1 - r) := by
          rw [Finset.mul_sum]
          exact Finset.sum_bij (fun j _ => b - j)
            (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Icc.1 hj; omega))
            (fun j₁ h₁ j₂ h₂ h => by have := Finset.mem_Icc.1 h₁; have := Finset.mem_Icc.1 h₂; omega)
            (fun r hr => ⟨b - r, Finset.mem_Icc.2 (by rw [Finset.mem_range] at hr; omega),
              by rw [Finset.mem_range] at hr; omega⟩)
            (fun j hj => by
              have hj' := Finset.mem_Icc.1 hj
              rw [show b - a - 1 - (b - j) = j - 1 - a by omega, mul_comm ((x + 1) ^ (b - j)),
                  ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)])
        have hg := geom_sum₂_mul (x + 1) x (b - a)
        simp only [add_sub_cancel_left, mul_one] at hg
        rw [hb, hg, mul_sub, ← pow_add, Nat.add_sub_cancel' hab]
      have htele : ∑ s ∈ Finset.range m,
            ∑ j ∈ Finset.Icc 1 D, (s : ℝ) ^ (j - 1) * ((s : ℝ) + 1) ^ (D - j) = (m : ℝ) ^ D := by
        simp_rw [show ∀ s : ℕ, ∑ j ∈ Finset.Icc 1 D, (s : ℝ) ^ (j - 1) * ((s : ℝ) + 1) ^ (D - j) =
          ((s + 1 : ℕ) : ℝ) ^ D - (s : ℝ) ^ D from fun s => by
            simpa [Nat.cast_succ] using hgeom (s : ℝ) 0 D (Nat.zero_le D)]
        rw [Finset.sum_range_sub (fun s : ℕ => (s : ℝ) ^ D)]
        simp [zero_pow (by omega : D ≠ 0)]
      have htop := hgeom (m : ℝ) (i - 1) D (by omega)
      rw [show i - 1 + 1 = i by omega, show D - (i - 1) = D + 1 - i by omega] at htop
      rw [htele, htop]; ring

/-- Uniqueness of the polynomial numerator `Q` of degree `< d` in Worpitzky's expansion. -/
theorem worpitzky_unique {d : ℕ} {Q₁ Q₂ : Polynomial ℝ}
    (h1 : Q₁.natDegree < d) (h2 : Q₂.natDegree < d)
    (heq : ∀ m : ℕ,
      ∑ k ∈ Finset.range (min d (m + 1)),
        Q₁.coeff k * (Nat.choose (m - k + d - 1) (d - 1) : ℝ) =
      ∑ k ∈ Finset.range (min d (m + 1)),
        Q₂.coeff k * (Nat.choose (m - k + d - 1) (d - 1) : ℝ)) : Q₁ = Q₂ := by
  have hcoef : ∀ m : ℕ, m < d → Q₁.coeff m = Q₂.coeff m := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro hm
      have h := heq m
      rw [show min d (m + 1) = m + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ] at h
      have hpre : ∑ k ∈ Finset.range m, Q₁.coeff k * (Nat.choose (m - k + d - 1) (d - 1) : ℝ) =
          ∑ k ∈ Finset.range m, Q₂.coeff k * (Nat.choose (m - k + d - 1) (d - 1) : ℝ) :=
        Finset.sum_congr rfl fun k hk => by
          rw [ihm k (Finset.mem_range.1 hk) (lt_trans (Finset.mem_range.1 hk) hm)]
      rw [hpre, Nat.sub_self, zero_add, Nat.choose_self] at h
      push_cast at h; linarith
  ext k
  by_cases hk : k < d
  · exact hcoef k hk
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Worpitzky evaluation of `HPoly d` equals `∑_{q < d} 2^q C_{d,q} m^q` (`v2` eq. `(16)`/`(21)`). -/
theorem worpitzky_HPoly {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∑ k ∈ Finset.range (min d (m + 1)),
      (HPoly d).coeff k * (Nat.choose (m - k + d - 1) (d - 1) : ℝ) =
    ∑ q ∈ Finset.range d, ((2 : ℚ) ^ q * C_coeff d q : ℝ) * (m : ℝ) ^ q := by
  have h1 : ∑ k ∈ Finset.range (min d (m + 1)),
        (HPoly d).coeff k * (Nat.choose (m - k + d - 1) (d - 1) : ℝ) =
      ∑ j ∈ Finset.range d, (a_coeff d j : ℝ) * (m : ℝ) ^ j * ((m : ℝ) + 1) ^ (d - 1 - j) := by
    unfold HPoly
    simp_rw [coeff_finset_sum, Polynomial.coeff_C_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd := Finset.mem_range.1 hj
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hw := refined_worpitzky d (j + 1) m hd (by omega) (by omega)
    rw [show j + 1 - 1 = j by omega, show d - (j + 1) = d - 1 - j by omega] at hw
    rw [hw]
  rw [h1]
  have ha : ∀ j ∈ Finset.range d,
      (a_coeff d j : ℝ) * (m : ℝ) ^ j * ((m : ℝ) + 1) ^ (d - 1 - j) =
      ∑ q ∈ Finset.range d, if q ≤ j then
        ((2 : ℚ) ^ q * C_coeff d q : ℝ) * (m : ℝ) ^ q *
          ((-(m : ℝ)) ^ (j - q) * ((m : ℝ) + 1) ^ (d - 1 - j) *
            (Nat.choose (d - 1 - q) (j - q) : ℝ)) else 0 := fun j hj => by
    have hjd := Finset.mem_range.1 hj
    rw [← Finset.sum_filter, show (Finset.range d).filter (· ≤ j) = Finset.range (j + 1) by
      ext q; simp; omega]
    unfold a_coeff; push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqj : q ≤ j := by have := Finset.mem_range.1 hq; omega
    have hneg : (-(m : ℝ)) ^ (j - q) = (-1 : ℝ) ^ (j - q) * (m : ℝ) ^ (j - q) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hmp : (m : ℝ) ^ q * (m : ℝ) ^ (j - q) = (m : ℝ) ^ j := by
      rw [← pow_add, Nat.add_sub_cancel' hqj]
    rw [hneg]; linear_combination
      ((2 : ℝ) ^ q * (C_coeff d q : ℝ) * (-1 : ℝ) ^ (j - q) *
        (Nat.choose (d - 1 - q) (j - q) : ℝ) * ((m : ℝ) + 1) ^ (d - 1 - j)) * hmp.symm
  rw [Finset.sum_congr rfl ha, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqd := Finset.mem_range.1 hq
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hbin : ∑ j ∈ (Finset.range d).filter (q ≤ ·),
      (-(m : ℝ)) ^ (j - q) * ((m : ℝ) + 1) ^ (d - 1 - j) *
        (Nat.choose (d - 1 - q) (j - q) : ℝ) = 1 := by
    have hbij : ∑ j ∈ (Finset.range d).filter (q ≤ ·),
          (-(m : ℝ)) ^ (j - q) * ((m : ℝ) + 1) ^ (d - 1 - j) *
            (Nat.choose (d - 1 - q) (j - q) : ℝ) =
        ∑ r ∈ Finset.range (d - 1 - q + 1),
          (-(m : ℝ)) ^ r * ((m : ℝ) + 1) ^ (d - 1 - q - r) *
            (Nat.choose (d - 1 - q) r : ℝ) :=
      Finset.sum_bij (fun j _ => j - q)
        (fun j hj => Finset.mem_range.2 (by
          have := Finset.mem_filter.1 hj; rw [Finset.mem_range] at this; omega))
        (fun j₁ h₁ j₂ h₂ h => by
          have := (Finset.mem_filter.1 h₁).2; have := (Finset.mem_filter.1 h₂).2; omega)
        (fun r hr => ⟨r + q, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
          rw [Finset.mem_range] at hr; omega), by omega⟩, by omega⟩)
        (fun j hj => by
          have := (Finset.mem_filter.1 hj).2
          rw [show d - 1 - q - (j - q) = d - 1 - j by omega])
    rw [hbij, ← add_pow (-(m : ℝ)) ((m : ℝ) + 1) (d - 1 - q)]
    simp
  rw [hbin, mul_one]

/-- **Conditional ASVM Ehrhart Wrapper (`MainTheorem4Statement` clause 7):** -/
theorem asvm_ehrhart_wrapper :
    ASVMTheorem11Hypothesis →
    ∀ d : ℕ, 1 ≤ d →
      (∀ m : ℕ, ((permLatticePts d m).card : ℚ) =
        ∑ q ∈ Finset.range d, (2 : ℚ) ^ q * C_coeff d q * (m : ℚ) ^ q) ∧
      EhrhartNumeratorMatches d (HPoly d) (fun m => (permLatticePts d m).card) ∧
      (∀ Q : Polynomial ℝ,
        EhrhartNumeratorMatches d Q (fun m => (permLatticePts d m).card) → Q = HPoly d) := by
  intro h_asvm d hd
  have hpoly := asvm_ehrhart_poly h_asvm d hd
  have hmatch : EhrhartNumeratorMatches d (HPoly d) (fun m => (permLatticePts d m).card) := by
    refine ⟨HPoly_natDegree_lt hd, fun m => ?_⟩
    have hm : ((permLatticePts d m).card : ℝ) =
        ∑ q ∈ Finset.range d, ((2 : ℚ) ^ q * C_coeff d q : ℝ) * (m : ℝ) ^ q := by
      have hq := congrArg (Rat.cast (K := ℝ)) (hpoly m)
      simpa [Rat.cast_sum] using hq
    rw [hm, worpitzky_HPoly hd m]
  exact ⟨hpoly, hmatch, fun Q hQ => worpitzky_unique hQ.1 hmatch.1 fun m =>
    (hQ.2 m).symm.trans (hmatch.2 m)⟩

/-- Linear independence of the refined Eulerian basis `{A_{d,1}, …, A_{d,d}}` over `ℝ`. -/
theorem refinedEulerian_linear_indep {d : ℕ} (hd : 1 ≤ d) (v : ℕ → ℝ)
    (hsum : ∑ j ∈ Finset.range d, Polynomial.C (v j) * refinedEulerian d (j + 1) = 0) :
    ∀ j < d, v j = 0 := by
  let p : Polynomial ℝ := ∑ j ∈ Finset.range d, Polynomial.C (v j) * Polynomial.X ^ j
  have hdeg : p.natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    have hle : (Finset.range d).sup
        (natDegree ∘ fun j => Polynomial.C (v j) * Polynomial.X ^ j) ≤ d - 1 :=
      Finset.sup_le fun j hj => by
        dsimp only [Function.comp_apply]
        have := Finset.mem_range.1 hj
        exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega)
    exact lt_of_le_of_lt hle (by omega)
  have hroot : ∀ m : ℕ, p.eval ((m : ℝ) / ((m : ℝ) + 1)) = 0 := fun m => by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hw0 : ∑ j ∈ Finset.range d, v j * (m : ℝ) ^ j * ((m : ℝ) + 1) ^ (d - 1 - j) = 0 := by
      have h0 : ∑ k ∈ Finset.range (min d (m + 1)),
          (∑ j ∈ Finset.range d, Polynomial.C (v j) * refinedEulerian d (j + 1)).coeff k *
            (Nat.choose (m - k + d - 1) (d - 1) : ℝ) = 0 := by rw [hsum]; simp
      rw [← h0]
      simp_rw [coeff_finset_sum, Polynomial.coeff_C_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have hw := refined_worpitzky d (j + 1) m hd (by omega) (by omega)
      rw [show j + 1 - 1 = j by omega, show d - (j + 1) = d - 1 - j by omega] at hw
      rw [hw]
    have hmul : p.eval ((m : ℝ) / ((m : ℝ) + 1)) * ((m : ℝ) + 1) ^ (d - 1) = 0 := by
      dsimp only [p]; rw [eval_finset_sum, Finset.sum_mul, ← hw0]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd := Finset.mem_range.1 hj
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [div_pow,
          show ((m : ℝ) + 1) ^ (d - 1) = ((m : ℝ) + 1) ^ j * ((m : ℝ) + 1) ^ (d - 1 - j) by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      field_simp [ne_of_gt hm1]
    exact (mul_eq_zero.1 hmul).resolve_right (pow_ne_zero _ (ne_of_gt hm1))
  have hp0 : p = 0 := by
    by_contra hne
    let pts := (Finset.range d).image (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1))
    have hinj : Function.Injective (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) := fun a b hab => by
      have ha : (a : ℝ) + 1 ≠ 0 := by positivity
      have hb : (b : ℝ) + 1 ≠ 0 := by positivity
      rw [div_eq_div_iff ha hb] at hab
      exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
    have hcard : pts.card = d := by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hsub : pts ⊆ p.roots.toFinset := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨m, _, rfl⟩
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hne).2 (hroot m))
    have hle := le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p))
    omega
  intro j hj
  have hc := congrArg (fun q : Polynomial ℝ => q.coeff j) hp0
  dsimp only [p] at hc
  rw [coeff_finset_sum, Polynomial.coeff_zero, Finset.sum_eq_single j] at hc
  · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
  · intro k _ hk; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk.symm]
  · intro hn; exact absurd (Finset.mem_range.2 hj) hn

/-- **Finite-Repair Cone Exclusion Criterion (for `MainTheorem2Statement`):**
    If `R ≤ j < d` and `a_{d,j} < 0`, then `H_d(t)` does not lie in the nonnegative cone
    generated by `finiteRepairFamily d R c` (for any `c : ℝ`). -/
theorem not_in_finiteRepairFamily_of_neg {d R j : ℕ} {c : ℝ}
    (hd : 1 ≤ d) (hRj : R ≤ j) (hjd : j < d) (hneg : a_coeff d j < 0) :
    ¬ InNonnegCone (finiteRepairFamily d R c) (HPoly d) := by
  classical
  rintro ⟨s, w, hsub, hw, hP⟩
  have hexp : ∀ f ∈ s, ∃ u : ℕ → ℝ,
      f = ∑ k ∈ Finset.range d, Polynomial.C (u k) * refinedEulerian d (k + 1) ∧ 0 ≤ u j := by
    intro f hf
    rcases hsub hf with ⟨i, hi1, hid, rfl⟩ | ⟨r, hr2, hrmin, rfl⟩
    · refine ⟨fun k => if k + 1 = i then 1 else 0, ?_, by dsimp; split_ifs <;> norm_num⟩
      rw [Finset.sum_eq_single (i - 1)]
      · simp [show i - 1 + 1 = i by omega]
      · intro k _ hk; dsimp; rw [ite_eq_right (by omega), map_zero, zero_mul]
      · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
    · have hrR : r ≤ R := le_trans hrmin (min_le_left _ _)
      have hrd : r ≤ d - 2 := le_trans hrmin (min_le_right _ _)
      refine ⟨fun k => (if k = r then 1 else 0) - (if k + 1 = r then c else 0), ?_, ?_⟩
      · unfold adjDiff
        have hsum_sub :
            ∑ k ∈ Finset.range d,
              Polynomial.C ((if k = r then (1 : ℝ) else 0) - (if k + 1 = r then c else 0)) *
                refinedEulerian d (k + 1) =
            (∑ k ∈ Finset.range d, Polynomial.C (if k = r then (1 : ℝ) else 0) * refinedEulerian d (k + 1)) -
            (∑ k ∈ Finset.range d, Polynomial.C (if k + 1 = r then c else 0) * refinedEulerian d (k + 1)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by rw [map_sub, sub_mul]
        rw [hsum_sub, Finset.sum_eq_single r, Finset.sum_eq_single (r - 1)]
        · simp [show r - 1 + 1 = r by omega]
        · intro k _ hk; rw [ite_eq_right (by omega), map_zero, zero_mul]
        · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
        · intro k _ hk; rw [ite_eq_right hk, map_zero, zero_mul]
        · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
      · dsimp; rw [ite_eq_right (by omega : ¬ j + 1 = r), sub_zero]; split_ifs <;> norm_num
  let u : Polynomial ℝ → ℕ → ℝ := fun f => if h : f ∈ s then (hexp f h).choose else 0
  have hdiff : ∑ k ∈ Finset.range d,
      Polynomial.C ((a_coeff d k : ℝ) - ∑ f ∈ s, w f * u f k) * refinedEulerian d (k + 1) = 0 := by
    have hrhs : ∑ k ∈ Finset.range d,
        Polynomial.C (∑ f ∈ s, w f * u f k) * refinedEulerian d (k + 1) = HPoly d := by
      simp_rw [map_sum, Finset.sum_mul]
      rw [Finset.sum_comm, hP]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hfu := (hexp f hf).choose_spec.1
      rw [show Polynomial.C (w f) * f = Polynomial.C (w f) *
            ∑ k ∈ Finset.range d, Polynomial.C ((hexp f hf).choose k) * refinedEulerian d (k + 1)
          from congrArg (Polynomial.C (w f) * ·) hfu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        dsimp only [u]; rw [dite_eq_left hf, map_mul, mul_assoc]
    have hsplit : ∑ k ∈ Finset.range d,
        Polynomial.C ((a_coeff d k : ℝ) - ∑ f ∈ s, w f * u f k) * refinedEulerian d (k + 1) =
        HPoly d - ∑ k ∈ Finset.range d,
          Polynomial.C (∑ f ∈ s, w f * u f k) * refinedEulerian d (k + 1) := by
      unfold HPoly; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [map_sub, sub_mul]
    rw [hsplit, hrhs, sub_self]
  have hcj := refinedEulerian_linear_indep hd _ hdiff j hjd
  have hnn : 0 ≤ ∑ f ∈ s, w f * u f j := Finset.sum_nonneg fun f hf =>
    mul_nonneg (hw f hf) (by dsimp only [u]; rw [dite_eq_left hf]; exact (hexp f hf).choose_spec.2)
  have hnegR : (a_coeff d j : ℝ) < 0 := by exact_mod_cast hneg
  linarith

/-! ### 3. Corollary 16 Cone Decomposition & Differential Insertion Operators `L_d, R_d` -/

lemma weightedTail_rec {d r : ℕ} (hr : r + 1 ≤ d - 2) (c : ℝ) :
    weightedTail d r c - c * weightedTail d (r + 1) c = (a_coeff d r : ℝ) := by
  unfold weightedTail
  rw [show Finset.Icc r (d - 2) = insert r (Finset.Icc (r + 1) (d - 2)) by ext j; simp; omega,
      Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  have heq : ∑ j ∈ Finset.Icc (r + 1) (d - 2), c ^ (j - r) * (a_coeff d j : ℝ) =
      ∑ j ∈ Finset.Icc (r + 1) (d - 2), c * (c ^ (j - (r + 1)) * (a_coeff d j : ℝ)) :=
    Finset.sum_congr rfl fun j hj => by
      have := (Finset.mem_Icc.1 hj).1
      rw [← mul_assoc, ← pow_succ', show j - (r + 1) + 1 = j - r by omega]
  rw [heq]; ring

lemma weightedTail_top (d : ℕ) (c : ℝ) :
    weightedTail d (d - 2) c = (a_coeff d (d - 2) : ℝ) := by
  unfold weightedTail; simp

/-- **Corollary 16 (`v2` eq. `(25)`, `MainTheorem4Statement` clause 3):**
    Exact telescoping expansion of `H_d(t)` in the repair family `Γ_{d, c}`. -/
theorem corollary16_cone_decomp (d : ℕ) (hd : 4 ≤ d) (c : ℝ) :
    HPoly d =
      Polynomial.C (a_coeff d 0 : ℝ) * refinedEulerian d 1 +
      Polynomial.C (weightedTail d 1 c) * refinedEulerian d 2 +
      (∑ r ∈ Finset.Icc 2 (d - 2), Polynomial.C (weightedTail d r c) * adjDiff d r c) +
      Polynomial.C (a_coeff d (d - 1) : ℝ) * refinedEulerian d d := by
  have hexp : ∑ r ∈ Finset.Icc 2 (d - 2), Polynomial.C (weightedTail d r c) * adjDiff d r c =
      (∑ r ∈ Finset.Icc 2 (d - 2), Polynomial.C (weightedTail d r c) * refinedEulerian d (r + 1)) -
      (∑ r ∈ Finset.Icc 2 (d - 2), Polynomial.C (c * weightedTail d r c) * refinedEulerian d r) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
    unfold adjDiff; rw [mul_sub, map_mul]; ring
  have hshift : ∑ r ∈ Finset.Icc 2 (d - 2), Polynomial.C (c * weightedTail d r c) * refinedEulerian d r =
      ∑ r ∈ Finset.Icc 1 (d - 3), Polynomial.C (c * weightedTail d (r + 1) c) * refinedEulerian d (r + 1) :=
    Finset.sum_bij (fun r _ => r - 1)
      (fun r hr => Finset.mem_Icc.2 (by have := Finset.mem_Icc.1 hr; omega))
      (fun r₁ h₁ r₂ h₂ h => by have := Finset.mem_Icc.1 h₁; have := Finset.mem_Icc.1 h₂; omega)
      (fun r hr => ⟨r + 1, Finset.mem_Icc.2 (by have := Finset.mem_Icc.1 hr; omega), by omega⟩)
      (fun r hr => by have := (Finset.mem_Icc.1 hr).1; rw [show r - 1 + 1 = r by omega])
  have hmid : Polynomial.C (weightedTail d 1 c) * refinedEulerian d 2 +
        (∑ r ∈ Finset.Icc 2 (d - 2), Polynomial.C (weightedTail d r c) * adjDiff d r c) =
      ∑ r ∈ Finset.Icc 1 (d - 2), Polynomial.C (a_coeff d r : ℝ) * refinedEulerian d (r + 1) := by
    rw [hexp, hshift,
        show Polynomial.C (weightedTail d 1 c) * refinedEulerian d 2 +
            ((∑ r ∈ Finset.Icc 2 (d - 2), Polynomial.C (weightedTail d r c) * refinedEulerian d (r + 1)) -
             (∑ r ∈ Finset.Icc 1 (d - 3), Polynomial.C (c * weightedTail d (r + 1) c) * refinedEulerian d (r + 1))) =
          (∑ r ∈ Finset.Icc 1 (d - 2), Polynomial.C (weightedTail d r c) * refinedEulerian d (r + 1)) -
          (∑ r ∈ Finset.Icc 1 (d - 3), Polynomial.C (c * weightedTail d (r + 1) c) * refinedEulerian d (r + 1)) by
            rw [show Finset.Icc 1 (d - 2) = insert 1 (Finset.Icc 2 (d - 2)) by ext r; simp; omega,
                Finset.sum_insert (by simp)]; ring]
    rw [show Finset.Icc 1 (d - 2) = insert (d - 2) (Finset.Icc 1 (d - 3)) by ext r; simp; omega,
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        weightedTail_top d c, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun r hr => ?_
    rw [← sub_mul, ← map_sub, weightedTail_rec (by have := (Finset.mem_Icc.1 hr).2; omega) c]
  rw [add_assoc (Polynomial.C (a_coeff d 0 : ℝ) * refinedEulerian d 1), hmid]
  unfold HPoly
  rw [show Finset.range d = insert 0 (insert (d - 1) (Finset.Icc 1 (d - 2))) by ext j; simp; omega,
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      show d - 1 + 1 = d by omega]
  ring

/-- Right differential insertion operator `R_d f(t) = t(1 - t) f'(t) + d t f(t)` (`v2` Lemma 15). -/
noncomputable def opR (d : ℕ) (f : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative f +
    Polynomial.C (d : ℝ) * Polynomial.X * f

/-- Left differential insertion operator `L_d f(t) = R_d f(t) + (1 - t) f(t)` (`v2` Lemma 15). -/
noncomputable def opL (d : ℕ) (f : Polynomial ℝ) : Polynomial ℝ :=
  opR d f + (1 - Polynomial.X) * f

lemma opR_sub (d : ℕ) (f g : Polynomial ℝ) : opR d (f - g) = opR d f - opR d g := by
  unfold opR; rw [map_sub]; ring

lemma opR_C_mul (d : ℕ) (c : ℝ) (f : Polynomial ℝ) :
    opR d (Polynomial.C c * f) = Polynomial.C c * opR d f := by
  unfold opR; rw [Polynomial.derivative_C_mul]; ring

lemma opL_sub (d : ℕ) (f g : Polynomial ℝ) : opL d (f - g) = opL d f - opL d g := by
  unfold opL; rw [opR_sub]; ring

lemma opL_C_mul (d : ℕ) (c : ℝ) (f : Polynomial ℝ) :
    opL d (Polynomial.C c * f) = Polynomial.C c * opL d f := by
  unfold opL; rw [opR_C_mul]; ring

lemma opR_coeff_zero (d : ℕ) (f : Polynomial ℝ) : (opR d f).coeff 0 = 0 := by
  unfold opR
  rw [show Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative f +
        Polynomial.C (d : ℝ) * Polynomial.X * f =
      Polynomial.X * ((1 - Polynomial.X) * Polynomial.derivative f + Polynomial.C (d : ℝ) * f) by ring,
      Polynomial.coeff_X_mul_zero]

lemma opR_coeff_succ (d : ℕ) (f : Polynomial ℝ) (k : ℕ) :
    (opR d f).coeff (k + 1) =
      ((k + 1 : ℕ) : ℝ) * f.coeff (k + 1) + ((d : ℝ) - (k : ℝ)) * f.coeff k := by
  unfold opR
  rw [show Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative f +
        Polynomial.C (d : ℝ) * Polynomial.X * f =
      Polynomial.X * Polynomial.derivative f - Polynomial.X ^ 2 * Polynomial.derivative f +
        Polynomial.C (d : ℝ) * (Polynomial.X * f) by ring]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
  have hsq : (Polynomial.X ^ 2 * Polynomial.derivative f).coeff (k + 1) = (k : ℝ) * f.coeff k := by
    rw [pow_two, mul_assoc, Polynomial.coeff_X_mul]
    rcases k with _ | r
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  rw [hsq]; push_cast; ring

lemma opR_natDegree_le {d : ℕ} {f : Polynomial ℝ} (hd : 1 ≤ d) (hf : f.natDegree ≤ d - 1) :
    (opR d f).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
  rcases k with _ | k'; · omega
  rw [opR_coeff_succ,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k' + 1),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k')]
  ring

lemma opR_coeff_top {d : ℕ} {f : Polynomial ℝ} (hd : 1 ≤ d) (hf : f.natDegree ≤ d - 1) :
    (opR d f).coeff d = f.coeff (d - 1) := by
  rcases d with _ | r; · omega
  rw [opR_coeff_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < r + 1)]
  push_cast; ring

lemma opL_natDegree_le {d : ℕ} {f : Polynomial ℝ} (hd : 1 ≤ d) (hf : f.natDegree ≤ d - 1) :
    (opL d f).natDegree ≤ d - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
  unfold opL
  rw [show (1 - Polynomial.X) * f = f - Polynomial.X * f by ring,
      Polynomial.coeff_add, Polynomial.coeff_sub]
  rcases eq_or_lt_of_le (show d ≤ k by omega) with rfl | hgt
  · rcases d with _ | r; · omega
    rw [opR_coeff_top (by omega) hf, Polynomial.coeff_X_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < r + 1)]
    simp
  · rcases k with _ | k'; · omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (opR_natDegree_le hd hf) hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k' + 1),
        Polynomial.coeff_X_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k')]
    ring

private lemma choose_weighted_sum (d n j : ℕ) (hd : 1 ≤ d) :
    (j : ℝ) * (Nat.choose (n + d) d : ℝ) + ((d : ℝ) - (j : ℝ)) * (Nat.choose (n + d - 1) d : ℝ) =
      ((j + n : ℕ) : ℝ) * (Nat.choose (n + d - 1) (d - 1) : ℝ) := by
  rcases d with _ | d'; · omega
  have h1 : ((d' + 1 : ℕ) : ℝ) * (Nat.choose (n + (d' + 1)) (d' + 1) : ℝ) =
      ((n + (d' + 1) : ℕ) : ℝ) * (Nat.choose (n + d') d' : ℝ) := by
    have hnat : (d' + 1) * Nat.choose (n + (d' + 1)) (d' + 1) =
        (n + (d' + 1)) * Nat.choose (n + d') d' := by
      rw [← add_assoc, mul_comm (d' + 1), ← Nat.add_one_mul_choose_eq]
    exact_mod_cast hnat
  have h2 : ((d' + 1 : ℕ) : ℝ) * (Nat.choose (n + d') (d' + 1) : ℝ) =
      (n : ℝ) * (Nat.choose (n + d') d' : ℝ) := by
    have hnat : (d' + 1) * Nat.choose (n + d') (d' + 1) = n * Nat.choose (n + d') d' := by
      have h := Nat.choose_succ_right_eq (n + d') d'
      rw [show n + d' - d' = n by omega] at h; linarith
    exact_mod_cast hnat
  have hd_ne : ((d' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, show n + (d' + 1) - 1 = n + d' by omega]
  apply mul_left_cancel₀ hd_ne
  push_cast at h1 h2 ⊢
  linear_combination (j : ℝ) * h1 + ((d' : ℝ) + 1 - (j : ℝ)) * h2

/-- `A_{d+1, i+1}(t) = R_d A_{d, i}(t)` (`v2` Lemma 15), proved via Lemma 13 (`refined_worpitzky`). -/
theorem opR_refinedEulerian {d i : ℕ} (hd : 1 ≤ d) (hi1 : 1 ≤ i) (hid : i ≤ d) :
    refinedEulerian (d + 1) (i + 1) = opR d (refinedEulerian d i) := by
  let f := refinedEulerian d i
  have hf_deg : f.natDegree ≤ d - 1 := refinedEulerian_natDegree_le hd
  apply worpitzky_unique (d := d + 1)
    (lt_of_le_of_lt (refinedEulerian_natDegree_le (by omega)) (by omega))
    (lt_of_le_of_lt (opR_natDegree_le hd hf_deg) (by omega))
  intro m
  have hlhs := refined_worpitzky (d + 1) (i + 1) m (by omega) (by omega) (by omega)
  rw [show i + 1 - 1 = i by omega, show d + 1 - (i + 1) = d - i by omega] at hlhs
  rw [hlhs]; simp_rw [Nat.add_sub_cancel]
  rcases m with _ | m'
  · simp [opR_coeff_zero, zero_pow (by omega : i ≠ 0)]
  · rw [show min (d + 1) (m' + 1 + 1) = min d (m' + 1) + 1 by omega, Finset.sum_range_succ',
        opR_coeff_zero, zero_mul, add_zero]
    simp_rw [opR_coeff_succ, show ∀ k : ℕ, m' + 1 - (k + 1) + (d + 1) - 1 = m' - k + d from
      fun k => by omega, add_mul, Finset.sum_add_distrib]
    have hs1 : ∑ k ∈ Finset.range (min d (m' + 1)),
          ((k + 1 : ℕ) : ℝ) * f.coeff (k + 1) * (Nat.choose (m' - k + d) d : ℝ) =
        ∑ j ∈ Finset.range (min d (m' + 2)),
          f.coeff j * ((j : ℝ) * (Nat.choose (m' + 1 - j + d) d : ℝ)) := by
      have hsub : ∑ j ∈ Finset.range (min d (m' + 1) + 1),
            f.coeff j * ((j : ℝ) * (Nat.choose (m' + 1 - j + d) d : ℝ)) =
          ∑ j ∈ Finset.range (min d (m' + 2)),
            f.coeff j * ((j : ℝ) * (Nat.choose (m' + 1 - j + d) d : ℝ)) :=
        (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hn => by
          simp only [Finset.mem_range] at hj hn
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j), zero_mul]).symm
      rw [← hsub, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => by
        rw [show m' + 1 - (k + 1) = m' - k by omega]; ring
    have hs2 : ∑ k ∈ Finset.range (min d (m' + 1)),
          ((d : ℝ) - (k : ℝ)) * f.coeff k * (Nat.choose (m' - k + d) d : ℝ) =
        ∑ j ∈ Finset.range (min d (m' + 2)),
          f.coeff j * (((d : ℝ) - (j : ℝ)) * (Nat.choose (m' + 1 - j + d - 1) d : ℝ)) := by
      calc _ = ∑ j ∈ Finset.range (min d (m' + 1)),
              f.coeff j * (((d : ℝ) - (j : ℝ)) * (Nat.choose (m' + 1 - j + d - 1) d : ℝ)) :=
            Finset.sum_congr rfl fun k hk => by
              have := Finset.mem_range.1 hk
              rw [show m' + 1 - k + d - 1 = m' - k + d by omega]; ring
        _ = _ := Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hn => by
              simp only [Finset.mem_range] at hj hn
              have hjm : j = m' + 1 := by omega
              subst hjm; rw [Nat.sub_self, zero_add, Nat.choose_eq_zero_of_lt (by omega)]
              simp
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    have hcomb : ∑ j ∈ Finset.range (min d (m' + 2)),
        (f.coeff j * ((j : ℝ) * (Nat.choose (m' + 1 - j + d) d : ℝ)) +
         f.coeff j * (((d : ℝ) - (j : ℝ)) * (Nat.choose (m' + 1 - j + d - 1) d : ℝ))) =
      ((m' + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (min d (m' + 2)),
        f.coeff j * (Nat.choose (m' + 1 - j + d - 1) (d - 1) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m' + 1 := by have := Finset.mem_range.1 hj; omega
      rw [← mul_add, choose_weighted_sum d (m' + 1 - j) j hd, Nat.add_sub_cancel' hjm]; ring
    rw [hcomb, refined_worpitzky d i (m' + 1) hd hi1 hid, ← mul_assoc, ← pow_succ',
        show i - 1 + 1 = i by omega]

/-- `A_{d+1, i}(t) = L_d A_{d, i}(t)` (`v2` Lemma 15). -/
theorem opL_refinedEulerian {d i : ℕ} (hd : 1 ≤ d) (hi1 : 1 ≤ i) (hid : i ≤ d) :
    refinedEulerian (d + 1) i = opL d (refinedEulerian d i) := by
  unfold opL; rw [← opR_refinedEulerian hd hi1 hid]
  have h := refinedEulerian_adj_diff hd hi1 hid
  linear_combination -h

lemma opR_adjDiff {d r : ℕ} (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hrd : r + 1 ≤ d) (c : ℝ) :
    adjDiff (d + 1) (r + 1) c = opR d (adjDiff d r c) := by
  unfold adjDiff
  rw [opR_sub, opR_C_mul, ← opR_refinedEulerian hd (by omega) hrd,
      ← opR_refinedEulerian hd hr1 (by omega)]

lemma opL_adjDiff {d r : ℕ} (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hrd : r + 1 ≤ d) (c : ℝ) :
    adjDiff (d + 1) r c = opL d (adjDiff d r c) := by
  unfold adjDiff
  rw [opL_sub, opL_C_mul, ← opL_refinedEulerian hd (by omega) hrd,
      ← opL_refinedEulerian hd hr1 (by omega)]

/-! ### 4. Lemmas 14 & 15: Algebraic Partial-Fraction Criterion, Compatibility & Sharpness -/

private noncomputable def nodalPoly {N : ℕ} (γ : Fin N → ℝ) : Polynomial ℝ :=
  ∏ j : Fin N, (Polynomial.X - Polynomial.C (γ j))

private noncomputable def nodalDrop {N : ℕ} (γ : Fin N → ℝ) (i : Fin N) : Polynomial ℝ :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (γ j))

private lemma nodalPoly_monic {N : ℕ} (γ : Fin N → ℝ) : (nodalPoly γ).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (γ j)

private lemma nodalPoly_natDegree {N : ℕ} (γ : Fin N → ℝ) : (nodalPoly γ).natDegree = N := by
  unfold nodalPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (γ j)]
  simp

private lemma nodalPoly_coeff_top {N : ℕ} (γ : Fin N → ℝ) : (nodalPoly γ).coeff N = 1 := by
  simpa [Polynomial.leadingCoeff, nodalPoly_natDegree γ] using (nodalPoly_monic γ).leadingCoeff

private lemma nodalDrop_monic {N : ℕ} (γ : Fin N → ℝ) (i : Fin N) : (nodalDrop γ i).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (γ j)

private lemma nodalDrop_natDegree {N : ℕ} (γ : Fin N → ℝ) (i : Fin N) :
    (nodalDrop γ i).natDegree = N - 1 := by
  unfold nodalDrop
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (γ j)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

private lemma nodalPoly_eq_mul_drop {N : ℕ} (γ : Fin N → ℝ) (i : Fin N) :
    nodalPoly γ = (Polynomial.X - Polynomial.C (γ i)) * nodalDrop γ i :=
  (Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (γ j))
    (Finset.mem_univ i)).symm

private lemma eval_nodalPoly {N : ℕ} (γ : Fin N → ℝ) (x : ℝ) :
    (nodalPoly γ).eval x = ∏ j : Fin N, (x - γ j) := by
  unfold nodalPoly; rw [Polynomial.eval_prod]; simp

private lemma eval_nodalDrop {N : ℕ} (γ : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    (nodalDrop γ i).eval x = ∏ j ∈ Finset.univ.erase i, (x - γ j) := by
  unfold nodalDrop; rw [Polynomial.eval_prod]; simp

private lemma eval_nodalDrop_of_ne {N : ℕ} (γ : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    (nodalDrop γ j).eval (γ i) = 0 := by
  rw [eval_nodalDrop]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) (sub_self _)

private lemma derivative_nodalPoly {N : ℕ} (γ : Fin N → ℝ) :
    Polynomial.derivative (nodalPoly γ) = ∑ i : Fin N, nodalDrop γ i := by
  have hgen : ∀ s : Finset (Fin N),
      Polynomial.derivative (∏ j ∈ s, (Polynomial.X - Polynomial.C (γ j))) =
        ∑ i ∈ s, ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (γ j)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.prod_insert hat, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
          one_mul, ih, Finset.sum_insert hat, Finset.erase_insert hat, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      have hia : a ≠ i := fun h => hat (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia, Finset.prod_insert (by simp [hat])]
  exact hgen Finset.univ

private lemma eval_deriv_nodalPoly {N : ℕ} (γ : Fin N → ℝ) (i : Fin N) :
    (Polynomial.derivative (nodalPoly γ)).eval (γ i) = (nodalDrop γ i).eval (γ i) := by
  rw [derivative_nodalPoly, eval_finset_sum, Finset.sum_eq_single i]
  · intro j _ hji; exact eval_nodalDrop_of_ne γ hji.symm
  · intro hn; exact absurd (Finset.mem_univ i) hn

private lemma eval_nodalDrop_sign {N : ℕ} {γ : Fin N → ℝ} (hγ : StrictMono γ) (i : Fin N) :
    0 < (-1 : ℝ) ^ (N - 1 - i.val) * (nodalDrop γ i).eval (γ i) := by
  rw [eval_nodalDrop]
  let slt := Finset.univ.filter (fun j : Fin N => j < i)
  let sgt := Finset.univ.filter (fun j : Fin N => i < j)
  have hun : Finset.univ.erase i = slt ∪ sgt := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, slt, sgt]
    exact ne_iff_lt_or_gt
  have hdj : Disjoint slt sgt := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hcard_lt : slt.card = i.val := by
    refine (Finset.card_bij (fun j _ => j.val)
      (fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.1 hk) i.isLt⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hk⟩, rfl⟩)).trans (Finset.card_range _)
  have hcard_gt : sgt.card = N - 1 - i.val := by
    have ht : slt.card + sgt.card = N - 1 := by
      rw [← Finset.card_union_of_disjoint hdj, ← hun, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin]
    omega
  rw [hun, Finset.prod_union hdj]
  have hneg : ∏ j ∈ sgt, (γ i - γ j) = (-1 : ℝ) ^ sgt.card * ∏ j ∈ sgt, (γ j - γ i) := by
    calc ∏ j ∈ sgt, (γ i - γ j) = ∏ j ∈ sgt, -(γ j - γ i) :=
          Finset.prod_congr rfl fun _ _ => by ring
      _ = (-1 : ℝ) ^ sgt.card * ∏ j ∈ sgt, (γ j - γ i) := Finset.prod_neg (f := fun j => γ j - γ i)
  have hsq1 : ((-1 : ℝ) ^ (N - 1 - i.val)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hneg, hcard_gt,
      show (-1 : ℝ) ^ (N - 1 - i.val) *
          ((∏ x ∈ slt, (γ i - γ x)) * ((-1 : ℝ) ^ (N - 1 - i.val) * ∏ j ∈ sgt, (γ j - γ i))) =
        ((-1 : ℝ) ^ (N - 1 - i.val)) ^ 2 *
          ((∏ x ∈ slt, (γ i - γ x)) * ∏ j ∈ sgt, (γ j - γ i)) by ring,
      hsq1, one_mul]
  exact mul_pos
    (Finset.prod_pos fun j hj => sub_pos.2 (hγ (Finset.mem_filter.1 hj).2))
    (Finset.prod_pos fun j hj => sub_pos.2 (hγ (Finset.mem_filter.1 hj).2))

private lemma eval_nodalDrop_ne_zero {N : ℕ} {γ : Fin N → ℝ} (hγ : StrictMono γ) (i : Fin N) :
    (nodalDrop γ i).eval (γ i) ≠ 0 := by
  intro h; have hp := eval_nodalDrop_sign hγ i; rw [h, mul_zero] at hp; exact lt_irrefl 0 hp

private lemma prod_X_sub_C_dvd_of_roots {α : Type*} [DecidableEq α] (s : Finset α)
    (r : α → ℝ) (hinj : Set.InjOn r ↑s) {f : Polynomial ℝ}
    (hroot : ∀ i ∈ s, f.eval (r i) = 0) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) ∣ f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert a t hat ih =>
    have hdvd : (Polynomial.X - Polynomial.C (r a)) ∣ f :=
      Polynomial.dvd_iff_isRoot.2 (hroot a (Finset.mem_insert_self a t))
    rcases hdvd with ⟨q, rfl⟩
    rw [Finset.prod_insert hat]
    refine mul_dvd_mul_left _ (ih (hinj.mono (Finset.subset_insert a t)) fun i hi => ?_)
    have h0 := hroot i (Finset.mem_insert_of_mem hi)
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    have hne : r i - r a ≠ 0 := sub_ne_zero.2 fun heq =>
      hat (hinj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a t) heq ▸ hi)
    exact (mul_eq_zero.1 h0).resolve_left hne

private lemma eq_C_mul_nodalPoly_of_roots {f : Polynomial ℝ} {N : ℕ} {r : Fin N → ℝ}
    (hf_deg : f.natDegree ≤ N) (hrm : StrictMono r) (hroot : ∀ i, f.eval (r i) = 0) :
    f = Polynomial.C (f.coeff N) * nodalPoly r := by
  rcases prod_X_sub_C_dvd_of_roots Finset.univ r (fun _ _ _ _ h => hrm.injective h)
      (fun i _ => hroot i) with ⟨q, hq⟩
  change f = nodalPoly r * q at hq
  let c0 := q.coeff 0
  have hqC : q = Polynomial.C c0 := by
    by_cases hq0 : q = 0
    · simp [c0, hq0]
    · apply Polynomial.eq_C_of_natDegree_eq_zero
      have hd : f.natDegree = N + q.natDegree := by
        rw [hq, (nodalPoly_monic r).natDegree_mul' hq0, nodalPoly_natDegree]
      omega
  have hc : f.coeff N = c0 := calc
    f.coeff N = (Polynomial.C c0 * nodalPoly r).coeff N := by rw [hq, hqC, mul_comm]
    _ = c0 := by rw [Polynomial.coeff_C_mul, nodalPoly_coeff_top, mul_one]
  calc f = nodalPoly r * q := hq
    _ = Polynomial.C c0 * nodalPoly r := by rw [hqC, mul_comm]
    _ = Polynomial.C (f.coeff N) * nodalPoly r := by rw [← hc]

private lemma splits_of_nodalPoly {N : ℕ} (r : Fin N → ℝ) : (nodalPoly r).Splits := by
  unfold nodalPoly
  exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C (r i)

private lemma splits_of_distinct_roots {f : Polynomial ℝ} {N : ℕ} {r : Fin N → ℝ}
    (hf_deg : f.natDegree ≤ N) (hrm : StrictMono r) (hroot : ∀ i, f.eval (r i) = 0) :
    f.Splits := by
  rw [eq_C_mul_nodalPoly_of_roots hf_deg hrm hroot]
  exact (Polynomial.Splits.C _).mul (splits_of_nodalPoly r)

/-- **Lagrange / Partial-Fraction Decomposition** over `nodalPoly γ`. -/
private lemma lagrange_decomp {N : ℕ} {γ : Fin N → ℝ} (hγ : StrictMono γ)
    {f : Polynomial ℝ} (hf : f.natDegree ≤ N) :
    f = Polynomial.C (f.coeff N) * nodalPoly γ +
        ∑ j : Fin N, Polynomial.C (f.eval (γ j) / (nodalDrop γ j).eval (γ j)) * nodalDrop γ j := by
  let rhs := Polynomial.C (f.coeff N) * nodalPoly γ +
      ∑ j : Fin N, Polynomial.C (f.eval (γ j) / (nodalDrop γ j).eval (γ j)) * nodalDrop γ j
  have hsum_lt : (∑ j : Fin N, Polynomial.C (f.eval (γ j) / (nodalDrop γ j).eval (γ j)) *
      nodalDrop γ j).natDegree < N ∨ N = 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN; · exact Or.inr rfl
    left; refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    have hle : Finset.univ.sup (natDegree ∘ fun j : Fin N =>
        Polynomial.C (f.eval (γ j) / (nodalDrop γ j).eval (γ j)) * nodalDrop γ j) ≤ N - 1 :=
      Finset.sup_le fun j _ => by
        dsimp only [Function.comp_apply]
        exact le_trans Polynomial.natDegree_mul_le
          (by rw [Polynomial.natDegree_C, zero_add, nodalDrop_natDegree])
    exact lt_of_le_of_lt hle (by omega)
  have hdeg_r : rhs.natDegree ≤ N := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le
        (by rw [Polynomial.natDegree_C, zero_add, nodalPoly_natDegree])
    · rcases hsum_lt with hlt | rfl; · omega
      · simp
  have hcoef : (f - rhs).coeff N = 0 := by
    rw [Polynomial.coeff_sub, show rhs.coeff N = f.coeff N by
      dsimp only [rhs]; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_finset_sum]
      have hs : ∑ j : Fin N, (Polynomial.C (f.eval (γ j) / (nodalDrop γ j).eval (γ j)) *
          nodalDrop γ j).coeff N = 0 := Finset.sum_eq_zero fun j _ => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [nodalDrop_natDegree]; have := j.isLt; omega), mul_zero]
      rw [nodalPoly_coeff_top, mul_one, hs, add_zero]]
    ring
  have hroot : ∀ i : Fin N, (f - rhs).eval (γ i) = 0 := fun i => by
    rw [Polynomial.eval_sub]; dsimp only [rhs]
    rw [Polynomial.eval_add, Polynomial.eval_mul, eval_nodalPoly,
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero, zero_add,
        eval_finset_sum, Finset.sum_eq_single i]
    · rw [Polynomial.eval_mul, Polynomial.eval_C,
          div_mul_cancel₀ _ (eval_nodalDrop_ne_zero hγ i), sub_self]
    · intro j _ hji; rw [Polynomial.eval_mul, eval_nodalDrop_of_ne γ hji.symm, mul_zero]
    · intro hn; exact absurd (Finset.mem_univ i) hn
  have h0 := eq_C_mul_nodalPoly_of_roots
    (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hf hdeg_r)) hγ hroot
  rw [hcoef, map_zero, zero_mul] at h0
  exact sub_eq_zero.1 h0

private lemma exists_root_of_mul_neg {f : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hmul : f.eval a * f.eval b < 0) : ∃ r ∈ Set.Ioo a b, f.eval r = 0 := by
  have hc : ContinuousOn (fun x => f.eval x) (Set.Icc a b) := f.continuous.continuousOn
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hmul)) with ha | ha
  · have hb : 0 < f.eval b := pos_of_mul_neg_right hmul (le_of_lt ha)
    exact intermediate_value_Ioo (le_of_lt hab) hc ⟨ha, hb⟩
  · have hb : f.eval b < 0 := neg_of_mul_neg_right hmul (le_of_lt ha)
    exact intermediate_value_Ioo' (le_of_lt hab) hc ⟨hb, ha⟩

private lemma pos_res_between_roots {k : ℕ} {α : Fin k → ℝ} (hα : StrictMono α)
    {b : ℝ} {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) :
    let q := Polynomial.C b * nodalPoly α + ∑ i : Fin k, Polynomial.C (μ i) * nodalDrop α i
    (∀ i : Fin k, 0 < (-1 : ℝ) ^ (k - 1 - i.val) * q.eval (α i)) ∧
    (∀ (i : Fin (k - 1)), ∃ r ∈ Set.Ioo (α ⟨i.val, by omega⟩) (α ⟨i.val + 1, by omega⟩),
      q.eval r = 0) := by
  intro q
  have hsign : ∀ i : Fin k, 0 < (-1 : ℝ) ^ (k - 1 - i.val) * q.eval (α i) := fun i => by
    have hev : q.eval (α i) = μ i * (nodalDrop α i).eval (α i) := by
      dsimp only [q]
      rw [Polynomial.eval_add, Polynomial.eval_mul, eval_nodalPoly,
          Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero, zero_add,
          eval_finset_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [Polynomial.eval_mul, eval_nodalDrop_of_ne α hji.symm, mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rw [hev, mul_left_comm]; exact mul_pos (hμ i) (eval_nodalDrop_sign hα i)
  refine ⟨hsign, fun i => ?_⟩
  let i₁ : Fin k := ⟨i.val, by omega⟩
  let i₂ : Fin k := ⟨i.val + 1, by omega⟩
  apply exists_root_of_mul_neg (hα (show i₁ < i₂ by change i.val < i.val + 1; omega))
  have hp := mul_pos (hsign i₁) (hsign i₂)
  have hpow : (-1 : ℝ) ^ (k - 1 - i₁.val) * (-1 : ℝ) ^ (k - 1 - i₂.val) = -1 := by
    rw [← pow_add, show (k - 1 - i₁.val) + (k - 1 - i₂.val) = 2 * (k - 1 - i₂.val) + 1 by
      dsimp [i₁, i₂]; omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hmul : (-1 : ℝ) * (q.eval (α i₁) * q.eval (α i₂)) =
      ((-1 : ℝ) ^ (k - 1 - i₁.val) * q.eval (α i₁)) *
      ((-1 : ℝ) ^ (k - 1 - i₂.val) * q.eval (α i₂)) := by
    linear_combination (q.eval (α i₁) * q.eval (α i₂)) * hpow.symm
  linarith

private lemma pos_res_left_root {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ} (hα : StrictMono α)
    {b : ℝ} (hb : 0 < b) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) :
    let q := Polynomial.C b * nodalPoly α + ∑ i : Fin k, Polynomial.C (μ i) * nodalDrop α i
    ∃ r < α ⟨0, hk⟩, q.eval r = 0 := by
  intro q
  let S := ∑ j : Fin k, μ j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => le_of_lt (hμ j)
  let M := α ⟨0, hk⟩ - 1 - S / b
  have hgap : ∀ j : Fin k, 1 + S / b ≤ α j - M := fun j => by
    have := hα.monotone (show (⟨0, hk⟩ : Fin k) ≤ j by exact Nat.zero_le j.val)
    dsimp [M]; linarith
  have hpos_gap : ∀ j : Fin k, 0 < α j - M := fun j => by
    have := hgap j; have : 0 ≤ S / b := div_nonneg hS (le_of_lt hb); linarith
  have hM_lt : M < α ⟨0, hk⟩ := by have := hpos_gap ⟨0, hk⟩; linarith
  have hqM : (-1 : ℝ) ^ k * q.eval M =
      (∏ j : Fin k, (α j - M)) * (b - ∑ j : Fin k, μ j / (α j - M)) := by
    dsimp only [q]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_nodalPoly,
        eval_finset_sum]
    have hp1 : ∏ j : Fin k, (M - α j) = (-1 : ℝ) ^ k * ∏ j : Fin k, (α j - M) := by
      calc ∏ j : Fin k, (M - α j) = ∏ j : Fin k, -(α j - M) := Finset.prod_congr rfl fun _ _ => by ring
        _ = (-1 : ℝ) ^ k * ∏ j : Fin k, (α j - M) := by rw [Finset.prod_neg, Finset.card_fin]
    have hp2 : ∀ j : Fin k, (Polynomial.C (μ j) * nodalDrop α j).eval M =
        (-1 : ℝ) ^ (k - 1) * ((∏ l : Fin k, (α l - M)) * (μ j / (α j - M))) := fun j => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_nodalDrop]
      have hpr : ∏ l ∈ Finset.univ.erase j, (M - α l) =
          (-1 : ℝ) ^ (k - 1) * ∏ l ∈ Finset.univ.erase j, (α l - M) := by
        calc _ = ∏ l ∈ Finset.univ.erase j, -(α l - M) := Finset.prod_congr rfl fun _ _ => by ring
          _ = _ := by rw [Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      rw [hpr, ← Finset.mul_prod_erase Finset.univ (fun l => α l - M) (Finset.mem_univ j)]
      field_simp [ne_of_gt (hpos_gap j)]
    simp_rw [hp2, ← Finset.mul_sum, hp1, mul_add]
    have he1 : (-1 : ℝ) ^ k * (b * ((-1 : ℝ) ^ k * ∏ j : Fin k, (α j - M))) =
        (∏ j : Fin k, (α j - M)) * b := by
      rw [show (-1 : ℝ) ^ k * (b * ((-1 : ℝ) ^ k * ∏ j : Fin k, (α j - M))) =
        ((-1 : ℝ) ^ (2 * k)) * ((∏ j : Fin k, (α j - M)) * b) by rw [two_mul, pow_add]; ring,
        pow_mul, neg_one_sq, one_pow, one_mul]
    have he2 : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (k - 1) *
        ((∏ l : Fin k, (α l - M)) * ∑ j : Fin k, μ j / (α j - M))) =
        -((∏ l : Fin k, (α l - M)) * ∑ j : Fin k, μ j / (α j - M)) := by
      rw [← mul_assoc, ← pow_add, show k + (k - 1) = 2 * (k - 1) + 1 by omega,
          pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]; ring
    rw [he1, he2]; ring
  have hsum_lt_b : ∑ j : Fin k, μ j / (α j - M) < b := by
    have hden_pos : 0 < 1 + S / b := by have : 0 ≤ S / b := div_nonneg hS (le_of_lt hb); linarith
    have hle : ∑ j : Fin k, μ j / (α j - M) ≤ ∑ j : Fin k, μ j / (1 + S / b) :=
      Finset.sum_le_sum fun j _ =>
        div_le_div_of_nonneg_left (le_of_lt (hμ j)) hden_pos (hgap j)
    rw [← Finset.sum_div] at hle
    have hlt : S / (1 + S / b) < b := by
      rw [div_lt_iff₀ hden_pos]; field_simp [ne_of_gt hb]; linarith
    exact lt_of_le_of_lt hle hlt
  have hsM : 0 < (-1 : ℝ) ^ k * q.eval M := by
    rw [hqM]; exact mul_pos (Finset.prod_pos fun j _ => hpos_gap j) (sub_pos.2 hsum_lt_b)
  have hs0 := (pos_res_between_roots (b := b) hα hμ).1 ⟨0, hk⟩
  have hprod := mul_pos hsM hs0
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - 1 - 0) = -1 := by
    rw [← pow_add, show k + (k - 1 - 0) = 2 * (k - 1) + 1 by omega,
        pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hmul : (-1 : ℝ) * (q.eval M * q.eval (α ⟨0, hk⟩)) =
      ((-1 : ℝ) ^ k * q.eval M) * ((-1 : ℝ) ^ (k - 1 - 0) * q.eval (α ⟨0, hk⟩)) := by
    linear_combination (q.eval M * q.eval (α ⟨0, hk⟩)) * hpow.symm
  rcases exists_root_of_mul_neg hM_lt (by linarith) with ⟨r, hr, hzr⟩
  exact ⟨r, hr.2, hzr⟩

/-- Nonnegative partial-fraction residue certificate relative to `nodalPoly γ`. -/
private def HasNonnegRes {N : ℕ} (γ : Fin N → ℝ) (f : Polynomial ℝ) : Prop :=
  f.natDegree ≤ N ∧ 0 ≤ f.coeff N ∧
    ∀ j : Fin N, 0 ≤ f.eval (γ j) / (nodalDrop γ j).eval (γ j)

private lemma hasNonnegRes_sum {N : ℕ} {γ : Fin N → ℝ} (s : Finset (Polynomial ℝ))
    (w : Polynomial ℝ → ℝ) (hw : ∀ f ∈ s, 0 ≤ w f) (hr : ∀ f ∈ s, HasNonnegRes γ f) :
    HasNonnegRes γ (∑ f ∈ s, Polynomial.C (w f) * f) := by
  refine ⟨le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun f hf => by
      dsimp only [Function.comp_apply]
      exact le_trans Polynomial.natDegree_mul_le
        (by rw [Polynomial.natDegree_C, zero_add]; exact (hr f hf).1)),
    by rw [coeff_finset_sum]
       exact Finset.sum_nonneg fun f hf => by
         rw [Polynomial.coeff_C_mul]; exact mul_nonneg (hw f hf) (hr f hf).2.1,
    fun j => by
      rw [eval_finset_sum, Finset.sum_div]
      exact Finset.sum_nonneg fun f hf => by
        rw [Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]
        exact mul_nonneg (hw f hf) ((hr f hf).2.2 j)⟩

/-- **Lemma 14 (Algebraic Partial-Fraction Criterion, `v2` Lemma 14):**
    Every polynomial with `HasNonnegRes γ f` is zero or splits over `ℝ`. -/
private lemma lemma14_splits_of_nonneg_res {N : ℕ} {γ : Fin N → ℝ} (hγ : StrictMono γ)
    {f : Polynomial ℝ} (hf : HasNonnegRes γ f) : f = 0 ∨ f.Splits := by
  let lam : Fin N → ℝ := fun j => f.eval (γ j) / (nodalDrop γ j).eval (γ j)
  let S : Finset (Fin N) := Finset.univ.filter (fun j => 0 < lam j)
  let k := S.card
  let e : Fin k ≃o S := S.orderIsoOfFin rfl
  let α : Fin k → ℝ := fun i => γ (e i).val
  have hα : StrictMono α := fun a b hab => hγ (e.strictMono hab)
  let μ : Fin k → ℝ := fun i => lam (e i).val
  have hμ : ∀ i : Fin k, 0 < μ i := fun i => (Finset.mem_filter.1 (e i).2).2
  let p₀ : Polynomial ℝ := ∏ j ∈ Sᶜ, (Polynomial.X - Polynomial.C (γ j))
  have hp₀_spl : p₀.Splits := Polynomial.Splits.prod fun j _ => Polynomial.Splits.X_sub_C (γ j)
  have hnod : nodalPoly γ = p₀ * nodalPoly α := by
    have hprod_S : ∏ j ∈ S, (Polynomial.X - Polynomial.C (γ j)) = nodalPoly α := by
      unfold nodalPoly; symm
      exact Finset.prod_bij (fun i _ => (e i).val) (fun i _ => (e i).2)
        (fun a _ b _ h => e.injective (Subtype.ext h))
        (fun j hj => ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    calc nodalPoly γ = ∏ j ∈ Sᶜ ∪ S, (Polynomial.X - Polynomial.C (γ j)) := by
          unfold nodalPoly
          rw [show Sᶜ ∪ S = Finset.univ by ext j; simp]
      _ = p₀ * ∏ j ∈ S, (Polynomial.X - Polynomial.C (γ j)) :=
          Finset.prod_union disjoint_compl_left
      _ = p₀ * nodalPoly α := congrArg (p₀ * ·) hprod_S
  have hdrop : ∀ i : Fin k, nodalDrop γ (e i).val = p₀ * nodalDrop α i := fun i => by
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (α i))
    rw [← mul_left_comm p₀, ← nodalPoly_eq_mul_drop α i, ← hnod]
    exact (nodalPoly_eq_mul_drop γ (e i).val).symm
  let b := f.coeff N
  let q := Polynomial.C b * nodalPoly α + ∑ i : Fin k, Polynomial.C (μ i) * nodalDrop α i
  have hfac : f = p₀ * q := by
    rw [lagrange_decomp hγ hf.1, mul_add, mul_left_comm p₀, ← hnod, Finset.mul_sum]
    congr 1
    have hsub : ∑ j : Fin N, Polynomial.C (lam j) * nodalDrop γ j =
        ∑ j ∈ S, Polynomial.C (lam j) * nodalDrop γ j :=
      (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
        have hle : lam j ≤ 0 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
        rw [le_antisymm hle (hf.2.2 j), map_zero, zero_mul]).symm
    rw [hsub]
    symm
    exact Finset.sum_bij (fun i _ => (e i).val) (fun i _ => (e i).2)
      (fun a _ b _ h => e.injective (Subtype.ext h))
      (fun j hj => ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
      (fun i _ => by rw [mul_left_comm p₀, ← hdrop i])
  rw [hfac]
  rcases lt_or_eq_of_le hf.2.1 with hb | hb
  · right; refine hp₀_spl.mul ?_
    have hq_deg : q.natDegree ≤ k := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le
        (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add, nodalPoly_natDegree]))
        (le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i _ => by
          dsimp only [Function.comp_apply]
          exact le_trans Polynomial.natDegree_mul_le
            (by rw [Polynomial.natDegree_C, zero_add, nodalDrop_natDegree]; omega))))
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero (by omega)
      rw [this]; exact Polynomial.Splits.C _
    · have hl := pos_res_left_root hk hα hb hμ
      have hm := (pos_res_between_roots (b := b) hα hμ).2
      let r : Fin k → ℝ := fun i =>
        if h : i.val = 0 then hl.choose else (hm ⟨i.val - 1, by omega⟩).choose
      have hrm : StrictMono r := fun a b hab => by
        change a.val < b.val at hab
        have hba : b.val ≠ 0 := by omega
        have hbm := (hm ⟨b.val - 1, by omega⟩).choose_spec.1
        dsimp only [r]; rw [dite_eq_right hba]
        by_cases ha : a.val = 0
        · rw [dite_eq_left ha]
          exact lt_trans (lt_of_lt_of_le hl.choose_spec.1
            (hα.monotone (show (⟨0, hk⟩ : Fin k) ≤ ⟨b.val - 1, by omega⟩ by exact Nat.zero_le _))) hbm.1
        · rw [dite_eq_right ha]
          have ham := (hm ⟨a.val - 1, by omega⟩).choose_spec.1
          exact lt_trans (lt_of_lt_of_le ham.2
            (hα.monotone (show (⟨a.val - 1 + 1, by omega⟩ : Fin k) ≤ ⟨b.val - 1, by omega⟩ by
              change a.val - 1 + 1 ≤ b.val - 1; omega))) hbm.1
      have hzr : ∀ i : Fin k, q.eval (r i) = 0 := fun i => by
        dsimp only [r]; split_ifs with h
        · exact hl.choose_spec.2
        · exact (hm ⟨i.val - 1, by omega⟩).choose_spec.2
      exact splits_of_distinct_roots hq_deg hrm hzr
  · have hq_eq : q = ∑ i : Fin k, Polynomial.C (μ i) * nodalDrop α i := by
      dsimp only [q, b]; rw [← hb, map_zero, zero_mul, zero_add]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · left; rw [hq_eq, Finset.sum_eq_zero (fun i => Fin.elim0 (hk ▸ i)), mul_zero]
    · right; refine hp₀_spl.mul ?_
      have hq_deg : q.natDegree ≤ k - 1 := by
        rw [hq_eq]; refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i _ => by
          dsimp only [Function.comp_apply]
          exact le_trans Polynomial.natDegree_mul_le
            (by rw [Polynomial.natDegree_C, zero_add, nodalDrop_natDegree]))
      have hm := (pos_res_between_roots (b := b) hα hμ).2
      let r : Fin (k - 1) → ℝ := fun i => (hm i).choose
      have hrm : StrictMono r := fun a b hab =>
        lt_trans (lt_of_lt_of_le (hm a).choose_spec.1.2
          (hα.monotone (show (⟨a.val + 1, by omega⟩ : Fin k) ≤ ⟨b.val, by omega⟩ by
            change a.val + 1 ≤ b.val; exact hab))) (hm b).choose_spec.1.1
      exact splits_of_distinct_roots hq_deg hrm fun i => (hm i).choose_spec.2

/-- Strict residue positivity yields exact degree `N`, simple negative roots, and strict
    equal-degree interlacing `f ≺_strict nodalPoly γ` when `γ ≤ 0`. -/
private lemma lemma14_strict_interlacing {N : ℕ} (hN : 1 ≤ N) {γ : Fin N → ℝ}
    (hγ : StrictMono γ) (hγ_le : ∀ j, γ j ≤ 0) {f : Polynomial ℝ}
    (hf_deg : f.natDegree ≤ N) (hb : 0 < f.coeff N)
    (hres : ∀ j : Fin N, 0 < f.eval (γ j) / (nodalDrop γ j).eval (γ j)) :
    f.natDegree = N ∧ HasSimpleNegativeRoots f ∧ StrictInterlacesEqualDeg f (nodalPoly γ) := by
  have hf_eq := lagrange_decomp hγ hf_deg
  have hdeg : f.natDegree = N := le_antisymm hf_deg (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hb))
  have hlc : 0 < f.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg]; exact hb
  have hl := pos_res_left_root hN hγ hb hres
  have hm := (pos_res_between_roots (b := f.coeff N) hγ hres).2
  let rf : Fin N → ℝ := fun i =>
    if h : i.val = 0 then hl.choose else (hm ⟨i.val - 1, by omega⟩).choose
  have hlt_r : ∀ i : Fin N, rf i < γ i := fun i => by
    dsimp only [rf]; split_ifs with h
    · convert hl.choose_spec.1 using 2; exact Fin.ext h
    · convert (hm ⟨i.val - 1, by omega⟩).choose_spec.1.2 using 2; exact Fin.ext (by dsimp only; omega)
  have hgt_r : ∀ (i j : Fin N), i.val + 1 = j.val → γ i < rf j := fun i j hij => by
    dsimp only [rf]; rw [dite_eq_right (by omega : j.val ≠ 0)]
    convert (hm ⟨j.val - 1, by omega⟩).choose_spec.1.1 using 2; exact Fin.ext (by dsimp only; omega)
  have hrm : StrictMono rf := fun a b hab => by
    have ha := hlt_r a
    have hb' := hgt_r ⟨b.val - 1, by omega⟩ b (by dsimp; omega)
    exact lt_trans (lt_of_lt_of_le ha (hγ.monotone (show a ≤ ⟨b.val - 1, by omega⟩ by
      change a.val ≤ b.val - 1; change a.val < b.val at hab; omega))) hb'
  have hzf : ∀ i : Fin N, f.eval (rf i) = 0 := fun i => by
    rw [hf_eq]; dsimp only [rf]; split_ifs with h
    · exact hl.choose_spec.2
    · exact (hm ⟨i.val - 1, by omega⟩).choose_spec.2
  have hglc : 0 < (nodalPoly γ).leadingCoeff := by rw [(nodalPoly_monic γ).leadingCoeff]; norm_num
  have hgd : (nodalPoly γ).natDegree = N := nodalPoly_natDegree γ
  refine ⟨hdeg, ⟨hlc, fun i => rf (i.cast hdeg), fun a b hab => hrm hab,
      fun i => ⟨lt_of_lt_of_le (hlt_r _) (hγ_le _), hzf _⟩⟩,
    hlc, hglc, fun i => rf (i.cast hdeg), fun j => γ (j.cast hgd),
    fun a b hab => hrm hab, fun a b hab => hγ hab,
    fun i => hzf _, fun j => by rw [eval_nodalPoly]; exact Finset.prod_eq_zero (Finset.mem_univ _) (sub_self _),
    hgd.trans hdeg.symm, fun i => hlt_r _, fun i j hij => hgt_r _ _ hij⟩

/-- Inductive step for `g_d = A_{d,d}` and the differential insertion operators `L_d, R_d`. -/
private lemma opLR_step {d : ℕ} (hd : 2 ≤ d) {γ : Fin (d - 1) → ℝ}
    (hγ : StrictMono γ) (hγ_top : γ ⟨d - 2, by omega⟩ = 0) :
    ∃ ρ : Fin d → ℝ,
      StrictMono ρ ∧ ρ ⟨d - 1, by omega⟩ = 0 ∧
      opR d (nodalPoly γ) = nodalPoly ρ ∧
      (∀ f, HasNonnegRes γ f → HasNonnegRes ρ (opR d f) ∧ HasNonnegRes ρ (opL d f)) ∧
      (∀ f, HasNonnegRes γ f →
        (∃ j₀ : Fin (d - 1), γ j₀ < 0 ∧ 0 < f.eval (γ j₀) / (nodalDrop γ j₀).eval (γ j₀)) →
        ∀ i : Fin d, i.val < d - 1 →
          0 < (opL d f).eval (ρ i) / (nodalDrop ρ i).eval (ρ i)) := by
  let N := d - 1
  have hN : 1 ≤ N := by omega
  have hγ_le : ∀ j : Fin N, γ j ≤ 0 := fun j => by
    rw [← hγ_top]; exact hγ.monotone (show j ≤ ⟨d - 2, by omega⟩ by change j.val ≤ d - 2; have := j.isLt; omega)
  let g := nodalPoly γ
  let P : Polynomial ℝ := (1 - Polynomial.X) * Polynomial.derivative g + Polynomial.C (d : ℝ) * g
  have hG_eq : opR d g = Polynomial.X * P := by unfold opR; dsimp only [P]; ring
  have hg_deg : g.natDegree = N := nodalPoly_natDegree γ
  have hg_top : g.coeff N = 1 := by rw [← hg_deg]; exact (nodalPoly_monic γ).leadingCoeff
  have hP_deg : P.natDegree ≤ N := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
    have hc : (opR d g).coeff (k + 1) = P.coeff k := by rw [hG_eq, Polynomial.coeff_X_mul]
    rw [← hc, Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (opR_natDegree_le (by omega) (by rw [hg_deg])) (by omega))]
  have hP_top : P.coeff N = 1 := by
    have hc : (opR d g).coeff (N + 1) = P.coeff N := by rw [hG_eq, Polynomial.coeff_X_mul]
    rw [← hc, show N + 1 = d by omega, opR_coeff_top (by omega) (by rw [hg_deg]), hg_top]
  have hP_res : ∀ j : Fin N, 0 < P.eval (γ j) / (nodalDrop γ j).eval (γ j) := fun j => by
    dsimp only [P]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_mul, eval_nodalPoly,
        Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero, add_zero,
        eval_deriv_nodalPoly, mul_div_cancel_right₀ _ (eval_nodalDrop_ne_zero hγ j)]
    linarith [hγ_le j]
  obtain ⟨hP_nd, ⟨_, rP, hrPm, hrPp⟩, _⟩ :=
    lemma14_strict_interlacing hN hγ hγ_le hP_deg (by rw [hP_top]; norm_num) hP_res
  let r₀ : Fin N → ℝ := fun i => rP (i.cast hP_nd.symm)
  have hr₀m : StrictMono r₀ := fun a b hab => hrPm hab
  have hr₀_neg : ∀ i : Fin N, r₀ i < 0 := fun i => (hrPp _).1
  have hr₀z : ∀ i : Fin N, P.eval (r₀ i) = 0 := fun i => (hrPp _).2
  have hr₀_ne_γ : ∀ (i : Fin N) (j : Fin N), r₀ i ≠ γ j := fun i j heq => by
    have hz := hr₀z i; rw [heq] at hz
    have hp := hP_res j; rw [hz, zero_div] at hp; exact lt_irrefl 0 hp
  let ρ : Fin d → ℝ := fun i => if h : i.val < N then r₀ ⟨i.val, h⟩ else 0
  have hρm : StrictMono ρ := fun a b hab => by
    change a.val < b.val at hab; dsimp only [ρ]
    by_cases hb : b.val < N
    · rw [dite_eq_left (by omega : a.val < N), dite_eq_left hb]; exact hr₀m hab
    · rw [dite_eq_left (by omega : a.val < N), dite_eq_right hb]; exact hr₀_neg _
  have hρ_top : ρ ⟨d - 1, by omega⟩ = 0 := by dsimp only [ρ]; rw [dite_eq_right (by omega)]
  have hG_nod : opR d g = nodalPoly ρ := by
    have hdegG : (opR d g).natDegree ≤ d := opR_natDegree_le (by omega) (by rw [hg_deg])
    have htopG : (opR d g).coeff d = 1 := by rw [opR_coeff_top (by omega) (by rw [hg_deg]), hg_top]
    have h := eq_C_mul_nodalPoly_of_roots hdegG hρm fun i => by
      rw [hG_eq, Polynomial.eval_mul, Polynomial.eval_X]; dsimp only [ρ]
      split_ifs with hi
      · rw [hr₀z, mul_zero]
      · rw [zero_mul]
    rw [htopG, map_one, one_mul] at h; exact h
  have hdr_fn : ∀ (t : ℝ), (∀ j : Fin N, t - γ j ≠ 0) → ∀ j : Fin N,
      (nodalDrop γ j).eval t / g.eval t = (t - γ j)⁻¹ := fun t hne j => by
    dsimp only [g]
    rw [nodalPoly_eq_mul_drop γ j, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
    have hdj : (nodalDrop γ j).eval t ≠ 0 := by
      rw [eval_nodalDrop]; exact Finset.prod_ne_zero_iff.2 fun l _ => hne l
    field_simp [hne j, hdj]
  have hdd_fn : ∀ (t : ℝ), (∀ j : Fin N, t - γ j ≠ 0) → ∀ j : Fin N,
      (Polynomial.derivative (nodalDrop γ j)).eval t / g.eval t =
        (t - γ j)⁻¹ * ((Polynomial.derivative g).eval t / g.eval t) - ((t - γ j)⁻¹) ^ 2 :=
    fun t hne j => by
      have hg0 : g.eval t ≠ 0 := by
        dsimp only [g]; rw [eval_nodalPoly]; exact Finset.prod_ne_zero_iff.2 fun l _ => hne l
      have hd_id : (Polynomial.derivative g).eval t =
          (nodalDrop γ j).eval t + (t - γ j) * (Polynomial.derivative (nodalDrop γ j)).eval t := by
        have h := congrArg (fun p => (Polynomial.derivative p).eval t) (nodalPoly_eq_mul_drop γ j)
        rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at h
        exact h
      have hdr := hdr_fn t hne j
      field_simp [hne j, hg0] at hdr ⊢
      linear_combination (t - γ j) * hd_id.symm - hdr
  -- Key denominator sign: at every negative root `t = r₀ i`, `G'(t) / g(t) > 0` by Cauchy-Schwarz.
  have hden_pos : ∀ (i : Fin N),
      0 < (Polynomial.derivative (opR d g)).eval (r₀ i) / g.eval (r₀ i) := fun i => by
    let t := r₀ i
    have hne : ∀ j : Fin N, t - γ j ≠ 0 := fun j => sub_ne_zero.2 (hr₀_ne_γ i j)
    have hg0 : g.eval t ≠ 0 := by rw [eval_nodalPoly]; exact Finset.prod_ne_zero_iff.2 fun j _ => hne j
    have h1t : 0 < 1 - t := by linarith [hr₀_neg i]
    have hq_eq : (Polynomial.derivative g).eval t / g.eval t = ∑ j : Fin N, (t - γ j)⁻¹ := by
      rw [derivative_nodalPoly, eval_finset_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => hdr_fn t hne j
    have hP0 : (1 - t) * (Polynomial.derivative g).eval t + (d : ℝ) * g.eval t = 0 := by
      have := hr₀z i; dsimp only [P] at this; simpa using this
    have hq_val : ∑ j : Fin N, (t - γ j)⁻¹ = -(d : ℝ) / (1 - t) := by
      rw [← hq_eq]; field_simp [hg0, ne_of_gt h1t]; linarith
    have hg2 : (Polynomial.derivative (Polynomial.derivative g)).eval t / g.eval t =
        (∑ j : Fin N, (t - γ j)⁻¹) ^ 2 - ∑ j : Fin N, ((t - γ j)⁻¹) ^ 2 := by
      rw [derivative_nodalPoly, map_sum, eval_finset_sum, Finset.sum_div]
      simp_rw [hdd_fn t hne, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_eq, pow_two]
      rfl
    have hGd : (Polynomial.derivative (opR d g)).eval t =
        t * (((d : ℝ) - 1) * (Polynomial.derivative g).eval t +
          (1 - t) * (Polynomial.derivative (Polynomial.derivative g)).eval t) := by
      rw [hG_eq, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
          Polynomial.eval_add, hr₀z i, zero_add, Polynomial.eval_mul, Polynomial.eval_X]
      congr 1; dsimp only [P]
      rw [map_add, Polynomial.derivative_mul, map_sub, Polynomial.derivative_one,
          Polynomial.derivative_X, zero_sub, Polynomial.derivative_C_mul]
      simp; ring
    have hP'_div : ((Polynomial.derivative (opR d g)).eval t / g.eval t) =
        t * ((d : ℝ) / (1 - t) - (1 - t) * ∑ j : Fin N, ((t - γ j)⁻¹) ^ 2) := by
      rw [hGd, mul_div_assoc]; congr 1
      have h1 : (((d : ℝ) - 1) * (Polynomial.derivative g).eval t +
          (1 - t) * (Polynomial.derivative (Polynomial.derivative g)).eval t) / g.eval t =
          ((d : ℝ) - 1) * ((Polynomial.derivative g).eval t / g.eval t) +
          (1 - t) * ((Polynomial.derivative (Polynomial.derivative g)).eval t / g.eval t) := by
        field_simp [hg0]
      rw [h1, hq_eq, hg2, hq_val]; field_simp [ne_of_gt h1t]; ring
    have hcs : (∑ j : Fin N, (t - γ j)⁻¹) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, ((t - γ j)⁻¹) ^ 2 := by
      let u : Fin N → ℝ := fun j => (t - γ j)⁻¹
      have hnn : 0 ≤ ∑ j : Fin N, ∑ k : Fin N, (u j - u k) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hid : ∑ j : Fin N, ∑ k : Fin N, (u j - u k) ^ 2 =
          2 * ((N : ℝ) * ∑ j : Fin N, u j ^ 2 - (∑ j : Fin N, u j) ^ 2) := by
        have h1 : ∀ j : Fin N, ∑ k : Fin N, (u j - u k) ^ 2 =
            (N : ℝ) * u j ^ 2 - 2 * u j * (∑ k : Fin N, u k) + ∑ k : Fin N, u k ^ 2 := fun j => by
          calc ∑ k : Fin N, (u j - u k) ^ 2
              = ∑ k : Fin N, (u j ^ 2 - 2 * u j * u k + u k ^ 2) :=
                Finset.sum_congr rfl fun _ _ => by ring
            _ = (∑ _k : Fin N, u j ^ 2) - (∑ k : Fin N, 2 * u j * u k) + ∑ k : Fin N, u k ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [show ∑ x : Fin N, 2 * u x = 2 * ∑ x : Fin N, u x from (Finset.mul_sum _ _ _).symm]
        ring
      change (∑ j : Fin N, u j) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, u j ^ 2; linarith
    rw [hq_val] at hcs
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_eq : (N : ℝ) = (d : ℝ) - 1 := by
      dsimp only [N]; rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num
    have hP'_neg : (d : ℝ) / (1 - t) - (1 - t) * ∑ j : Fin N, ((t - γ j)⁻¹) ^ 2 < 0 := by
      have hS2 : (d : ℝ) ^ 2 / ((N : ℝ) * (1 - t) ^ 2) ≤ ∑ j : Fin N, ((t - γ j)⁻¹) ^ 2 := by
        rw [div_le_iff₀ (mul_pos hN_pos (sq_pos_of_pos h1t))]
        rw [div_pow, neg_sq, div_le_iff₀ (sq_pos_of_pos h1t)] at hcs; linarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hS2 (le_of_lt h1t)
      have hdiff : (d : ℝ) / (1 - t) - (1 - t) * ((d : ℝ) ^ 2 / ((N : ℝ) * (1 - t) ^ 2)) =
          -(d : ℝ) / ((N : ℝ) * (1 - t)) := by
        rw [hN_eq]; field_simp [ne_of_gt h1t, show (d : ℝ) - 1 ≠ 0 by linarith]; ring
      have hneg : -(d : ℝ) / ((N : ℝ) * (1 - t)) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (mul_pos hN_pos h1t)
      linarith
    rw [hP'_div]; exact mul_pos_of_neg_of_neg (hr₀_neg i) hP'_neg
  -- Pointwise algebraic formulas for `(opR d f)(r₀ i) / g(r₀ i)` and `(opL d f)(r₀ i) / g(r₀ i)`.
  have hnum_eq : ∀ (f : Polynomial ℝ), f.natDegree ≤ N → ∀ (i : Fin N),
      let t := r₀ i
      let lam := fun j => f.eval (γ j) / (nodalDrop γ j).eval (γ j)
      (opR d f).eval t / g.eval t = (-t) * (1 - t) * ∑ j : Fin N, lam j / (t - γ j) ^ 2 ∧
      (opL d f).eval t / g.eval t =
        (1 - t) * (f.coeff N + ∑ j : Fin N, (-γ j) * lam j / (t - γ j) ^ 2) := by
    intro f hfd i t lam
    have hne : ∀ j : Fin N, t - γ j ≠ 0 := fun j => sub_ne_zero.2 (hr₀_ne_γ i j)
    have hg0 : g.eval t ≠ 0 := by rw [eval_nodalPoly]; exact Finset.prod_ne_zero_iff.2 fun j _ => hne j
    have hP0 : (1 - t) * ((Polynomial.derivative g).eval t / g.eval t) + (d : ℝ) = 0 := by
      have h := hr₀z i; dsimp only [P] at h
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_C] at h
      field_simp [hg0]; linarith
    have hf_dec := lagrange_decomp hγ hfd
    have hf_div : f.eval t / g.eval t = f.coeff N + ∑ j : Fin N, lam j / (t - γ j) := by
      conv_lhs => rw [hf_dec]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum,
          add_div, mul_div_cancel_right₀ _ hg0, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc, hdr_fn t hne j]
      dsimp only [lam]; rw [div_eq_mul_inv (f.eval (γ j) / (nodalDrop γ j).eval (γ j))]
    have hfp_div : (Polynomial.derivative f).eval t / g.eval t =
        (f.eval t / g.eval t) * ((Polynomial.derivative g).eval t / g.eval t) -
          ∑ j : Fin N, lam j / (t - γ j) ^ 2 := by
      conv_lhs => rw [hf_dec]
      rw [map_add, Polynomial.derivative_C_mul, map_sum, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, eval_finset_sum, add_div, mul_div_assoc, Finset.sum_div]
      have hterm : ∀ j : Fin N,
          (Polynomial.derivative (Polynomial.C (f.eval (γ j) / (nodalDrop γ j).eval (γ j)) *
            nodalDrop γ j)).eval t / g.eval t =
            lam j / (t - γ j) * ((Polynomial.derivative g).eval t / g.eval t) -
              lam j / (t - γ j) ^ 2 := fun j => by
        rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc,
            hdd_fn t hne j]
        dsimp only [lam]; field_simp [hne j]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hf_div]; ring
    have hR : (opR d f).eval t / g.eval t = (-t) * (1 - t) * ∑ j : Fin N, lam j / (t - γ j) ^ 2 := by
      unfold opR
      have hexp : (t * (1 - t) * (Polynomial.derivative f).eval t + (d : ℝ) * t * f.eval t) / g.eval t =
          t * ((1 - t) * ((Polynomial.derivative f).eval t / g.eval t) + (d : ℝ) * (f.eval t / g.eval t)) := by
        field_simp [hg0]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [hexp, hfp_div]
      linear_combination t * (f.eval t / g.eval t) * hP0
    have hL : (opL d f).eval t / g.eval t =
        (1 - t) * (f.coeff N + ∑ j : Fin N, (-γ j) * lam j / (t - γ j) ^ 2) := by
      unfold opL
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X]
      rw [add_div, hR, mul_div_assoc, hf_div]
      have hcomb : (∑ j : Fin N, lam j / (t - γ j)) - t * ∑ j : Fin N, lam j / (t - γ j) ^ 2 =
          ∑ j : Fin N, (-γ j) * lam j / (t - γ j) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by field_simp [hne j]; ring
      linear_combination (1 - t) * hcomb
    exact ⟨hR, hL⟩
  have hG'_zero : (nodalDrop ρ ⟨d - 1, by omega⟩).eval 0 =
      (nodalDrop γ ⟨d - 2, by omega⟩).eval 0 := by
    rw [← hρ_top, ← eval_deriv_nodalPoly ρ, ← hG_nod, hG_eq, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, hρ_top, zero_mul, add_zero]
    dsimp only [P]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, sub_zero, one_mul, Polynomial.eval_mul, eval_nodalPoly,
        Finset.prod_eq_zero (Finset.mem_univ (⟨d - 2, by omega⟩ : Fin N)) (by rw [hγ_top, sub_self]),
        mul_zero, add_zero, ← hγ_top, eval_deriv_nodalPoly]
  have hres_div : ∀ (p : Polynomial ℝ) (i : Fin d) (hi : i.val < N),
      p.eval (ρ i) / (nodalDrop ρ i).eval (ρ i) =
        (p.eval (r₀ ⟨i.val, hi⟩) / g.eval (r₀ ⟨i.val, hi⟩)) /
        ((Polynomial.derivative (opR d g)).eval (r₀ ⟨i.val, hi⟩) / g.eval (r₀ ⟨i.val, hi⟩)) := by
    intro p i hi
    have hρi : ρ i = r₀ ⟨i.val, hi⟩ := by dsimp only [ρ]; rw [dite_eq_left hi]
    rw [← eval_deriv_nodalPoly ρ, ← hG_nod, hρi]
    have hg0 : g.eval (r₀ ⟨i.val, hi⟩) ≠ 0 := by
      rw [eval_nodalPoly]; exact Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hr₀_ne_γ _ j)
    rw [div_div_div_cancel_right₀ hg0]
  refine ⟨ρ, hρm, hρ_top, hG_nod, fun f hf => ⟨?_, ?_⟩, fun f hf ⟨j₀, hj₀, hlam₀⟩ i hi => ?_⟩
  · refine ⟨opR_natDegree_le (by omega) hf.1, by rw [opR_coeff_top (by omega) hf.1]; exact hf.2.1, fun i => ?_⟩
    by_cases hi : i.val < N
    · rw [hres_div _ i hi, (hnum_eq f hf.1 ⟨i.val, hi⟩).1]
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith [hr₀_neg ⟨i.val, hi⟩])
        (by linarith [hr₀_neg ⟨i.val, hi⟩]))
        (Finset.sum_nonneg fun j _ => div_nonneg (hf.2.2 j) (sq_nonneg _)))
        (le_of_lt (hden_pos ⟨i.val, hi⟩))
    · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      rw [hi_eq, hρ_top, show (opR d f).eval 0 = 0 by unfold opR; simp, zero_div]
  · refine ⟨le_trans (opL_natDegree_le (by omega) hf.1) (by omega),
      by rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (opL_natDegree_le (by omega) hf.1) (by omega))], fun i => ?_⟩
    by_cases hi : i.val < N
    · rw [hres_div _ i hi, (hnum_eq f hf.1 ⟨i.val, hi⟩).2]
      exact div_nonneg (mul_nonneg (by linarith [hr₀_neg ⟨i.val, hi⟩])
        (add_nonneg hf.2.1 (Finset.sum_nonneg fun j _ =>
          div_nonneg (mul_nonneg (by linarith [hγ_le j]) (hf.2.2 j)) (sq_nonneg _))))
        (le_of_lt (hden_pos ⟨i.val, hi⟩))
    · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      rw [hi_eq, hρ_top, hG'_zero, show (opL d f).eval 0 = f.eval 0 by unfold opL opR; simp]
      simpa [hγ_top] using hf.2.2 ⟨d - 2, by omega⟩
  · rw [hres_div _ i hi, (hnum_eq f hf.1 ⟨i.val, hi⟩).2]
    refine div_pos (mul_pos (by linarith [hr₀_neg ⟨i.val, hi⟩])
      (add_pos_of_nonneg_of_pos hf.2.1 (Finset.sum_pos' (fun j _ =>
        div_nonneg (mul_nonneg (by linarith [hγ_le j]) (hf.2.2 j)) (sq_nonneg _))
        ⟨j₀, Finset.mem_univ _, div_pos (mul_pos (by linarith) hlam₀)
          (sq_pos_of_ne_zero (sub_ne_zero.2 (hr₀_ne_γ _ j₀)))⟩))) (hden_pos ⟨i.val, hi⟩)

/-- Explicit small refined Eulerian polynomials `A_{2..4, i}` (derived from `L_d, R_d`). -/
lemma refinedEulerian_small_234 :
    refinedEulerian 2 1 = 1 ∧ refinedEulerian 2 2 = Polynomial.X ∧
    refinedEulerian 3 1 = 1 + Polynomial.X ∧ refinedEulerian 3 2 = 2 * Polynomial.X ∧
    refinedEulerian 3 3 = Polynomial.X + Polynomial.X ^ 2 ∧
    refinedEulerian 4 1 = 1 + 4 * Polynomial.X + Polynomial.X ^ 2 ∧
    refinedEulerian 4 2 = 4 * Polynomial.X + 2 * Polynomial.X ^ 2 ∧
    refinedEulerian 4 3 = 2 * Polynomial.X + 4 * Polynomial.X ^ 2 ∧
    refinedEulerian 4 4 = Polynomial.X + 4 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  have h11 := refinedEulerian_one_one
  have h21 : refinedEulerian 2 1 = 1 := by
    rw [opL_refinedEulerian (d := 1) (by decide) (by decide) (by decide), h11]; unfold opL opR; simp
  have h22 : refinedEulerian 2 2 = Polynomial.X := by
    rw [opR_refinedEulerian (d := 1) (by decide) (by decide) (by decide), h11]; unfold opR; simp
  have h31 : refinedEulerian 3 1 = 1 + Polynomial.X := by
    rw [opL_refinedEulerian (d := 2) (by decide) (by decide) (by decide), h21]
    unfold opL opR; simp only [Nat.cast_ofNat, map_ofNat, Polynomial.derivative_one, mul_zero,
      zero_add, mul_one]; ring
  have h32 : refinedEulerian 3 2 = 2 * Polynomial.X := by
    rw [opR_refinedEulerian (d := 2) (by decide) (by decide) (by decide), h21]
    unfold opR; simp only [Nat.cast_ofNat, map_ofNat, Polynomial.derivative_one, mul_zero,
      zero_add, mul_one]
  have h33 : refinedEulerian 3 3 = Polynomial.X + Polynomial.X ^ 2 := by
    rw [opR_refinedEulerian (d := 2) (by decide) (by decide) (by decide), h22]
    unfold opR; simp only [Nat.cast_ofNat, map_ofNat, Polynomial.derivative_X, mul_one]; ring
  have h41 : refinedEulerian 4 1 = 1 + 4 * Polynomial.X + Polynomial.X ^ 2 := by
    rw [opL_refinedEulerian (d := 3) (by decide) (by decide) (by decide), h31]
    unfold opL opR; simp only [Nat.cast_ofNat, map_ofNat, map_add, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_add, mul_one]; ring
  have h42 : refinedEulerian 4 2 = 4 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
    rw [opR_refinedEulerian (d := 3) (by decide) (by decide) (by decide), h31]
    unfold opR; simp only [Nat.cast_ofNat, map_ofNat, map_add, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_add, mul_one]; ring
  have h43 : refinedEulerian 4 3 = 2 * Polynomial.X + 4 * Polynomial.X ^ 2 := by
    rw [opR_refinedEulerian (d := 3) (by decide) (by decide) (by decide), h32]
    unfold opR; simp only [Nat.cast_ofNat, map_ofNat, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, zero_mul, Polynomial.derivative_X, mul_one, zero_add]; ring
  have h44 : refinedEulerian 4 4 = Polynomial.X + 4 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    rw [refinedEulerian_top_eq (by decide), h41]; ring
  exact ⟨h21, h22, h31, h32, h33, h41, h42, h43, h44⟩

/-- Inductive root-and-residue certificate for `g_d = A_{d,d}` and `Γ_{d,c}` (`d ≥ 4`),
    including strict residue positivity of `A_{d, 2}` at all negative roots of `A_{d, d}`. -/
private theorem repairFamily_res_cert (d : ℕ) (hd : 4 ≤ d) :
    ∃ γ : Fin (d - 1) → ℝ,
      StrictMono γ ∧ γ ⟨d - 2, by omega⟩ = 0 ∧
      refinedEulerian d d = nodalPoly γ ∧
      (∀ c : ℝ, 0 ≤ c → c ≤ cStar → ∀ f ∈ repairFamily d c, HasNonnegRes γ f) ∧
      (∀ j : Fin (d - 1), j.val < d - 2 →
        0 < (refinedEulerian d 2).eval (γ j) / (nodalDrop γ j).eval (γ j)) := by
  induction d with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hd with heq | hlt
    · obtain rfl : m = 3 := by omega
      obtain ⟨_, _, _, _, _, h41, h42, h43, h44⟩ := refinedEulerian_small_234
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs_lo : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
      have hs_hi : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
      let α : ℝ := -2 - Real.sqrt 3
      let β : ℝ := -2 + Real.sqrt 3
      let γ : Fin 3 → ℝ := ![α, β, 0]
      have hγm : StrictMono γ := fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp [γ, α, β] at hab ⊢ <;> linarith
      have hnod : refinedEulerian 4 4 = nodalPoly γ := by
        rw [h44]; unfold nodalPoly; rw [Fin.prod_univ_three]
        simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, sub_zero]
        apply Polynomial.funext; intro x
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, α, β]
        linear_combination x * hsq
      have hd0 : (nodalDrop γ 0).eval α = 6 + 4 * Real.sqrt 3 := by
        rw [eval_nodalDrop, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
            Finset.prod_pair (by decide)]; dsimp [γ, α, β]; nlinarith [hsq]
      have hd1 : (nodalDrop γ 1).eval β = 6 - 4 * Real.sqrt 3 := by
        rw [eval_nodalDrop, show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
            Finset.prod_pair (by decide)]; dsimp [γ, α, β]; nlinarith [hsq]
      have hd2 : (nodalDrop γ 2).eval 0 = 1 := by
        rw [eval_nodalDrop, show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
            Finset.prod_pair (by decide)]; dsimp [γ, α, β]; nlinarith [hsq]
      have h41_r : HasNonnegRes γ (refinedEulerian 4 1) :=
        ⟨refinedEulerian_natDegree_le (by decide),
         by rw [Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (refinedEulerian_natDegree_lt_of_lt (by decide) (by decide)) (by decide))],
         fun j => by
           fin_cases j <;> simp [γ, h41, hd0, hd1, hd2, α, β]
           · rw [show 1 + 4 * (-2 - Real.sqrt 3) + (-2 - Real.sqrt 3) ^ 2 = 0 by nlinarith [hsq], zero_div]
           · rw [show 1 + 4 * (-2 + Real.sqrt 3) + (-2 + Real.sqrt 3) ^ 2 = 0 by nlinarith [hsq], zero_div]⟩
      have h42_ev0 : (refinedEulerian 4 2).eval α / (nodalDrop γ 0).eval α = 1 := by
        rw [h42, hd0]; simp [α]
        rw [show 4 * (-2 - Real.sqrt 3) + 2 * (-2 - Real.sqrt 3) ^ 2 = 6 + 4 * Real.sqrt 3 by nlinarith [hsq]]
        exact div_self (by linarith)
      have h42_ev1 : (refinedEulerian 4 2).eval β / (nodalDrop γ 1).eval β = 1 := by
        rw [h42, hd1]; simp [β]
        rw [show 4 * (-2 + Real.sqrt 3) + 2 * (-2 + Real.sqrt 3) ^ 2 = 6 - 4 * Real.sqrt 3 by nlinarith [hsq]]
        exact div_self (by nlinarith [hsq, hs_lo])
      have h43_ev0 : (refinedEulerian 4 3).eval α / (nodalDrop γ 0).eval α = 2 + Real.sqrt 3 := by
        rw [h43, hd0]; simp [α]
        rw [div_eq_iff (by linarith : (6 : ℝ) + 4 * Real.sqrt 3 ≠ 0)]; nlinarith [hsq]
      have h43_ev1 : (refinedEulerian 4 3).eval β / (nodalDrop γ 1).eval β = 2 - Real.sqrt 3 := by
        rw [h43, hd1]; simp [β]
        rw [div_eq_iff (by nlinarith [hsq, hs_lo] : (6 : ℝ) - 4 * Real.sqrt 3 ≠ 0)]; nlinarith [hsq]
      refine ⟨γ, hγm, rfl, hnod, fun c hc0 hcstar f hf => ?_, fun j hj => ?_⟩
      · rcases hf with ⟨i, hi1, hi4, rfl⟩ | ⟨r, hr2, hrmin, rfl⟩
        · have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · exact h41_r
          · refine ⟨refinedEulerian_natDegree_le (by decide),
              by rw [Polynomial.coeff_eq_zero_of_natDegree_lt
                   (lt_of_le_of_lt (refinedEulerian_natDegree_lt_of_lt (by decide) (by decide)) (by decide))],
              fun j => by fin_cases j <;> dsimp [γ]
                          · rw [h42_ev0]; norm_num
                          · rw [h42_ev1]; norm_num
                          · rw [h42]; simp⟩
          · refine ⟨refinedEulerian_natDegree_le (by decide),
              by rw [Polynomial.coeff_eq_zero_of_natDegree_lt
                   (lt_of_le_of_lt (refinedEulerian_natDegree_lt_of_lt (by decide) (by decide)) (by decide))],
              fun j => by fin_cases j <;> dsimp [γ]
                          · rw [h43_ev0]; linarith
                          · rw [h43_ev1]; linarith
                          · rw [h43]; simp⟩
          · refine ⟨refinedEulerian_natDegree_le (by decide),
              by rw [(refinedEulerian_top_coeff (by decide)).1]; norm_num,
              fun j => by rw [hnod, eval_nodalPoly,
                Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), zero_div]⟩
        · have hr : r = 2 := by have := le_trans hrmin (min_le_left _ _); omega
          subst hr; unfold adjDiff
          have hdeg : (refinedEulerian 4 3 - Polynomial.C c * refinedEulerian 4 2).natDegree ≤ 2 :=
            le_trans (Polynomial.natDegree_sub_le _ _) (max_le
              (refinedEulerian_natDegree_lt_of_lt (by decide) (by decide))
              (le_trans Polynomial.natDegree_mul_le
                (by rw [Polynomial.natDegree_C, zero_add]; exact refinedEulerian_natDegree_lt_of_lt (by decide) (by decide))))
          refine ⟨le_trans hdeg (by decide),
            by rw [show (refinedEulerian (3 + 1) (2 + 1) - Polynomial.C c * refinedEulerian (3 + 1) 2).coeff
                (3 + 1 - 1) = (refinedEulerian 4 3 - Polynomial.C c * refinedEulerian 4 2).coeff 3 from rfl,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)], fun j => ?_⟩
          rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_div, mul_div_assoc]
          unfold cStar at hcstar
          fin_cases j <;> dsimp [γ]
          · rw [h43_ev0, h42_ev0]; linarith
          · rw [h43_ev1, h42_ev1]; linarith
          · rw [h43, h42]; simp
      · fin_cases j
        · change 0 < (refinedEulerian 4 2).eval α / (nodalDrop γ 0).eval α; rw [h42_ev0]; norm_num
        · change 0 < (refinedEulerian 4 2).eval β / (nodalDrop γ 1).eval β; rw [h42_ev1]; norm_num
        · exfalso; exact lt_irrefl 2 hj
    · obtain ⟨γ, hγm, hγtop, hgnod, hres, h2pos⟩ := ih (by omega)
      obtain ⟨ρ, hρm, hρtop, hGnod, hLR, hLpos⟩ := opLR_step (d := m) (by omega) hγm hγtop
      have hgnod' : refinedEulerian (m + 1) (m + 1) = nodalPoly ρ := by
        rw [opR_refinedEulerian (by omega) (by omega) (le_refl m), hgnod, hGnod]
      refine ⟨ρ, hρm, hρtop, hgnod', fun c hc0 hcstar f hf => ?_, fun j hj => ?_⟩
      · rcases hf with ⟨i, hi1, him, rfl⟩ | ⟨r, hr2, hrmin, rfl⟩
        · by_cases hi : i ≤ m
          · rw [opL_refinedEulerian (by omega) hi1 hi]
            exact (hLR _ (hres c hc0 hcstar _ (Or.inl ⟨i, hi1, hi, rfl⟩))).2
          · rw [show i = (i - 1) + 1 by omega, opR_refinedEulerian (by omega) (by omega) (by omega)]
            exact (hLR _ (hres c hc0 hcstar _ (Or.inl ⟨i - 1, by omega, by omega, rfl⟩))).1
        · have hrm : r ≤ m - 1 := by have := le_trans hrmin (min_le_left _ _); omega
          by_cases hr : r ≤ m - 2
          · rw [opL_adjDiff (by omega) (by omega) (by omega)]
            exact (hLR _ (hres c hc0 hcstar _ (Or.inr ⟨r, hr2, by simp [hr], rfl⟩))).2
          · rw [show r = (r - 1) + 1 by omega, opR_adjDiff (by omega) (by omega) (by omega)]
            exact (hLR _ (hres c hc0 hcstar _ (Or.inr ⟨r - 1, by omega, by simp; omega, rfl⟩))).1
      · rw [opL_refinedEulerian (by omega) (by decide) (by omega)]
        have hc0_le : 0 ≤ cStar := by
          unfold cStar
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
        have h2nn : HasNonnegRes γ (refinedEulerian m 2) :=
          hres 0 (le_refl 0) hc0_le _ (Or.inl ⟨2, by decide, by omega, rfl⟩)
        have hj₀_neg : γ ⟨0, by omega⟩ < 0 := by
          rw [← hγtop]; exact hγm (show (⟨0, by omega⟩ : Fin (m - 1)) < ⟨m - 2, by omega⟩ by
            change 0 < m - 2; omega)
        exact hLpos _ h2nn ⟨⟨0, by omega⟩, hj₀_neg, h2pos ⟨0, by omega⟩ (by dsimp; omega)⟩ j hj

/-- **Lemma 15 Compatibility (`v2` Lemma 15, `MainTheorem4Statement` clause 1):**
    For all `d ≥ 4` and `0 ≤ c ≤ c_* = 2 - √3`, `Γ_{d, c}` is compatible. -/
theorem lemma15_repair_compatible (d : ℕ) (hd : 4 ≤ d) (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ cStar) :
    IsCompatibleFamily (repairFamily d c) := by
  obtain ⟨γ, hγm, _, _, hres, _⟩ := repairFamily_res_cert d hd
  rintro P ⟨s, w, hsub, hw, rfl⟩
  exact lemma14_splits_of_nonneg_res hγm (hasNonnegRes_sum s w hw fun f hf => hres c hc0 hc f (hsub hf))

private lemma inNonnegCone_single {Γ : Set (Polynomial ℝ)} {f : Polynomial ℝ} (hf : f ∈ Γ)
    {w : ℝ} (hw : 0 ≤ w) : InNonnegCone Γ (Polynomial.C w * f) :=
  ⟨{f}, fun _ => w, by simpa using hf, fun _ _ => hw, by simp⟩

private lemma inNonnegCone_add {Γ : Set (Polynomial ℝ)} {P Q : Polynomial ℝ}
    (hP : InNonnegCone Γ P) (hQ : InNonnegCone Γ Q) : InNonnegCone Γ (P + Q) := by
  classical
  rcases hP with ⟨s₁, w₁, hs₁, hw₁, rfl⟩
  rcases hQ with ⟨s₂, w₂, hs₂, hw₂, rfl⟩
  refine ⟨s₁ ∪ s₂, fun f => (if f ∈ s₁ then w₁ f else 0) + (if f ∈ s₂ then w₂ f else 0),
    by rw [Finset.coe_union]; exact Set.union_subset hs₁ hs₂,
    fun f _ => add_nonneg (by split_ifs with h; exact hw₁ f h; rfl)
      (by split_ifs with h; exact hw₂ f h; rfl), ?_⟩
  simp_rw [map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left (fun f _ hf => by simp [hf])]
    exact Finset.sum_congr rfl fun f hf => by simp [hf]
  · rw [← Finset.sum_subset Finset.subset_union_right (fun f _ hf => by simp [hf])]
    exact Finset.sum_congr rfl fun f hf => by simp [hf]

/-- **Lemma 15 Uniform Sharpness (`v2` Lemma 15, `MainTheorem4Statement` clause 2):**
    For every `c > c_* = 2 - √3`, `Γ_{4, c}` is NOT compatible. -/
theorem lemma15_cStar_sharp (c : ℝ) (hc : cStar < c) :
    ¬ IsCompatibleFamily (repairFamily 4 c) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs_lt : cStar < 1 / 2 := by unfold cStar; nlinarith [Real.sqrt_nonneg 3]
  have hcs_pos : 0 < cStar := by unfold cStar; nlinarith [Real.sqrt_nonneg 3]
  let δ : ℝ := (cStar + min c (1 / 2)) / 2
  have hδ_gt : cStar < δ := by dsimp [δ]; linarith [lt_min hc hcs_lt]
  have hδ_lt_c : δ < c := by dsimp [δ]; linarith [min_le_left c (1 / 2 : ℝ), lt_min hc hcs_lt]
  have hδ_lt_h : δ < 1 / 2 := by dsimp [δ]; linarith [min_le_right c (1 / 2 : ℝ), lt_min hc hcs_lt]
  let P := Polynomial.C δ * refinedEulerian 4 1 +
    (Polynomial.C 1 * adjDiff 4 2 c + Polynomial.C (c - δ) * refinedEulerian 4 2)
  have hmem : InNonnegCone (repairFamily 4 c) P :=
    inNonnegCone_add
      (inNonnegCone_single (Or.inl ⟨1, by decide, by decide, rfl⟩) (by linarith))
      (inNonnegCone_add
        (inNonnegCone_single (Or.inr ⟨2, by decide, by decide, rfl⟩) (by norm_num))
        (inNonnegCone_single (Or.inl ⟨2, by decide, by decide, rfl⟩) (by linarith)))
  obtain ⟨_, _, _, _, _, h41, h42, h43, _⟩ := refinedEulerian_small_234
  have hP_eq : P = Polynomial.C δ + 2 * Polynomial.X + Polynomial.C (4 - δ) * Polynomial.X ^ 2 := by
    dsimp only [P]; unfold adjDiff; rw [h41, h42, h43]; simp only [map_sub, map_one, map_ofNat]; ring
  have hpos : ∀ t : ℝ, 0 < P.eval t := fun t => by
    rw [hP_eq]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
    have hdisc : (2 - δ) ^ 2 < 3 := by unfold cStar at hδ_gt; nlinarith [hsq, Real.sqrt_nonneg 3]
    have hmul : (4 - δ) * (δ + 2 * t + (4 - δ) * t ^ 2) =
        ((4 - δ) * t + 1) ^ 2 + (3 - (2 - δ) ^ 2) := by ring
    nlinarith [sq_nonneg ((4 - δ) * t + 1)]
  intro hcomp
  rcases hcomp P hmem with h0 | hspl
  · have := hpos 0; rw [h0, Polynomial.eval_zero] at this; exact lt_irrefl 0 this
  · have hdeg2 : 0 < P.natDegree := by
      have hc2 : P.coeff 2 = 4 - δ := by
        rw [hP_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have : (2 * Polynomial.X : Polynomial ℝ).coeff 2 = 0 := by
          rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul,
              Polynomial.coeff_X]; simp
        simp [this]
      exact lt_of_lt_of_le (by decide : 0 < 2) (Polynomial.le_natDegree_of_ne_zero (by rw [hc2]; linarith))
    have hcard := hspl.natDegree_eq_card_roots
    have hne : P.roots ≠ 0 := fun h => by rw [h, Multiset.card_zero] at hcard; omega
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨r, hr⟩
    have hz : P.eval r = 0 := (Polynomial.mem_roots (fun h0 => by
      have := hpos 0; rw [h0, Polynomial.eval_zero] at this; exact lt_irrefl 0 this)).1 hr
    exact ne_of_gt (hpos r) hz

/-! ### 5. Simplicity, Strict Interlacing, Complex Roots, Strict ULC & Unimodality -/

/-- Simple strictly negative roots imply `HasAllRealNegativeZeros` (`NonVacuityStatement` §1). -/
theorem hasSimpleNegativeRoots_implies_allRealNeg (P : Polynomial ℝ)
    (h : HasSimpleNegativeRoots P) : HasAllRealNegativeZeros P := by
  rcases h with ⟨hlc, r, hrm, hr⟩
  have hne : P ≠ 0 := by intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; exact lt_irrefl 0 hlc
  have hfac : P = Polynomial.C P.leadingCoeff * nodalPoly r :=
    eq_C_mul_nodalPoly_of_roots (le_refl _) hrm fun i => (hr i).2
  refine ⟨hne, by rw [hfac]; exact (Polynomial.Splits.C _).mul (splits_of_nodalPoly r), fun x hx => ?_⟩
  rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, eval_nodalPoly] at hx
  rcases Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 hx).resolve_left (ne_of_gt hlc)) with ⟨i, _, hi⟩
  rw [sub_eq_zero.1 hi]; exact (hr i).1

/-- Every complex root of a polynomial with `HasSimpleNegativeRoots` is real and strictly negative. -/
theorem simpleNegativeRoots_complex_roots (P : Polynomial ℝ)
    (h : HasSimpleNegativeRoots P) (w : ℂ) (hw : Polynomial.aeval w P = 0) :
    w.im = 0 ∧ w.re < 0 := by
  rcases h with ⟨hlc, r, hrm, hr⟩
  have hfac : P = Polynomial.C P.leadingCoeff * nodalPoly r :=
    eq_C_mul_nodalPoly_of_roots (le_refl _) hrm fun i => (hr i).2
  rw [hfac] at hw; unfold nodalPoly at hw
  simp only [map_mul, map_prod, map_sub, Polynomial.aeval_C, Polynomial.aeval_X] at hw
  have halg : ∀ x : ℝ, algebraMap ℝ ℂ x = (x : ℂ) := fun _ => rfl
  simp_rw [halg] at hw
  have hne : (P.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hlc)
  rcases Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 hw).resolve_left hne) with ⟨i, _, hi⟩
  have hwe : w = (r i : ℂ) := sub_eq_zero.1 hi
  rw [hwe]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact (hr i).1⟩

/-- **Main Analytic-to-Interlacing Bridge (`d ≥ 4`, `0 ≤ c ≤ c_*`):**
    Positive top coordinate `a_{d, d-1} > 0`, strict first tail `S_{d,1}(c) > 0`, and
    nonnegative tails `S_{d,r}(c) ≥ 0` (`2 ≤ r ≤ d - 2`) imply exact degree `d - 1`,
    simple negative roots, strict interlacing `H_d ≺_strict A_{d,d}`, and all-real-negative zeros. -/
theorem tail_pos_implies_simple_interlacing {d : ℕ} (hd : 4 ≤ d) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ cStar)
    (htop : 0 < a_coeff d (d - 1)) (hS1 : 0 < weightedTail d 1 c)
    (hSr : ∀ r ∈ Finset.Icc 2 (d - 2), 0 ≤ weightedTail d r c) :
    (HPoly d).natDegree = d - 1 ∧
    HasSimpleNegativeRoots (HPoly d) ∧
    StrictInterlacesEqualDeg (HPoly d) (refinedEulerian d d) ∧
    HasAllRealNegativeZeros (HPoly d) := by
  obtain ⟨γ, hγm, hγtop, hgnod, hres, h2pos⟩ := repairFamily_res_cert d hd
  have hγ_le : ∀ j : Fin (d - 1), γ j ≤ 0 := fun j => by
    rw [← hγtop]
    exact hγm.monotone (show j ≤ ⟨d - 2, by omega⟩ by change j.val ≤ d - 2; have := j.isLt; omega)
  have hdeg_le : (HPoly d).natDegree ≤ d - 1 := by have := HPoly_natDegree_lt (by omega : 1 ≤ d); omega
  have hb : 0 < (HPoly d).coeff (d - 1) := by
    rw [HPoly_top_coeff (by omega)]; exact_mod_cast htop
  have hpos_res : ∀ j : Fin (d - 1), 0 < (HPoly d).eval (γ j) / (nodalDrop γ j).eval (γ j) := by
    intro j
    by_cases hj : j.val < d - 2
    · rw [corollary16_cone_decomp d hd c]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum,
        add_div, Finset.sum_div, mul_div_assoc]
      have h0 : 0 ≤ (a_coeff d 0 : ℝ) *
          ((refinedEulerian d 1).eval (γ j) / (nodalDrop γ j).eval (γ j)) :=
        mul_nonneg (by rw [a_coeff_zero]; norm_num)
          ((hres c hc0 hc _ (Or.inl ⟨1, by decide, by omega, rfl⟩)).2.2 j)
      have h1 : 0 < weightedTail d 1 c *
          ((refinedEulerian d 2).eval (γ j) / (nodalDrop γ j).eval (γ j)) :=
        mul_pos hS1 (h2pos j hj)
      have h2 : 0 ≤ ∑ r ∈ Finset.Icc 2 (d - 2), weightedTail d r c *
          ((adjDiff d r c).eval (γ j) / (nodalDrop γ j).eval (γ j)) :=
        Finset.sum_nonneg fun r hr =>
          mul_nonneg (hSr r hr)
            ((hres c hc0 hc _ (Or.inr ⟨r, (Finset.mem_Icc.1 hr).1,
              by simp [(Finset.mem_Icc.1 hr).2], rfl⟩)).2.2 j)
      have h3 : 0 ≤ (a_coeff d (d - 1) : ℝ) *
          ((refinedEulerian d d).eval (γ j) / (nodalDrop γ j).eval (γ j)) :=
        mul_nonneg (by exact_mod_cast le_of_lt htop)
          ((hres c hc0 hc _ (Or.inl ⟨d, by omega, le_refl d, rfl⟩)).2.2 j)
      linarith
    · have hjeq : j = ⟨d - 2, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
      rw [hjeq, hγtop, HPoly_eval_zero (by omega)]
      have hs := eval_nodalDrop_sign hγm ⟨d - 2, by omega⟩
      rw [show d - 1 - 1 - (d - 2) = 0 by omega, pow_zero, one_mul, hγtop] at hs
      exact div_pos one_pos hs
  obtain ⟨hnd, hsim, hint⟩ := lemma14_strict_interlacing (by omega) hγm hγ_le hdeg_le hb hpos_res
  exact ⟨hnd, hsim, hgnod.symm ▸ hint, hasSimpleNegativeRoots_implies_allRealNeg _ hsim⟩

private lemma simple_neg_coeff_pos {P : Polynomial ℝ} (h : HasSimpleNegativeRoots P) :
    ∀ k ≤ P.natDegree, 0 < P.coeff k := by
  rcases h with ⟨hlc, r, hrm, hr⟩
  have hfac : P = Polynomial.C P.leadingCoeff *
      ∏ i : Fin P.natDegree, (Polynomial.X + Polynomial.C (-r i)) := by
    have hf := eq_C_mul_nodalPoly_of_roots (le_refl _) hrm fun i => (hr i).2
    refine hf.trans (congrArg (Polynomial.C P.leadingCoeff * ·) ?_)
    unfold nodalPoly
    exact Finset.prod_congr rfl fun i _ => by rw [map_neg, sub_eq_add_neg]
  have hprod : ∀ s : Finset (Fin P.natDegree),
      (∏ i ∈ s, (Polynomial.X + Polynomial.C (-r i))).natDegree = s.card ∧
      ∀ k ≤ s.card, 0 < (∏ i ∈ s, (Polynomial.X + Polynomial.C (-r i))).coeff k := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, fun k hk => by
        obtain rfl : k = 0 := by simp at hk; exact hk
        simp⟩
    | insert a t hat ih =>
      let Q := ∏ i ∈ t, (Polynomial.X + Polynomial.C (-r i))
      have hpa : 0 < -r a := by linarith [(hr a).1]
      have hmon : (Polynomial.X + Polynomial.C (-r a)).Monic := by
        rw [show Polynomial.X + Polynomial.C (-r a) = Polynomial.X - Polynomial.C (r a) by
          rw [map_neg, sub_eq_add_neg]]
        exact Polynomial.monic_X_sub_C _
      have hQne : Q ≠ 0 := by
        intro h0; dsimp only [Q] at h0
        have := ih.2 0 (Nat.zero_le _); rw [h0, Polynomial.coeff_zero] at this
        exact lt_irrefl 0 this
      have hdeg : ((Polynomial.X + Polynomial.C (-r a)) * Q).natDegree = t.card + 1 := by
        rw [hmon.natDegree_mul' hQne, ih.1,
            show Polynomial.X + Polynomial.C (-r a) = Polynomial.X - Polynomial.C (r a) by
              rw [map_neg, sub_eq_add_neg],
            Polynomial.natDegree_X_sub_C]; omega
      rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
      refine ⟨hdeg, fun k hk => ?_⟩
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      rcases k with _ | k'
      · rw [Polynomial.coeff_X_mul_zero, zero_add]; exact mul_pos hpa (ih.2 0 (Nat.zero_le _))
      · rw [Polynomial.coeff_X_mul]
        rcases eq_or_lt_of_le (show k' ≤ t.card by omega) with rfl | hlt
        · have hcz : (∏ i ∈ t, (Polynomial.X + Polynomial.C (-r i))).coeff (t.card + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [ih.1]; omega)
          rw [hcz, mul_zero, add_zero]
          exact ih.2 t.card (le_refl _)
        · exact add_pos (ih.2 k' (le_of_lt hlt)) (mul_pos hpa (ih.2 (k' + 1) (by omega)))
  intro k hk; rw [hfac, Polynomial.coeff_C_mul]
  exact mul_pos hlc ((hprod Finset.univ).2 k (by simpa using hk))

private lemma simple_neg_deriv {P : Polynomial ℝ} (h : HasSimpleNegativeRoots P)
    (hd : 2 ≤ P.natDegree) :
    (Polynomial.derivative P).natDegree = P.natDegree - 1 ∧
    HasSimpleNegativeRoots (Polynomial.derivative P) := by
  rcases h with ⟨hlc, r, hrm, hr⟩
  let N := P.natDegree
  have htop : (Polynomial.derivative P).coeff (N - 1) = (N : ℝ) * P.leadingCoeff := by
    rw [Polynomial.coeff_derivative, show N - 1 + 1 = N by omega,
        show ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) by exact_mod_cast (show N - 1 + 1 = N by omega)]
    exact mul_comm _ _
  have htop_pos : 0 < (Polynomial.derivative P).coeff (N - 1) := by
    rw [htop]; exact mul_pos (by positivity) hlc
  have hnd : (Polynomial.derivative P).natDegree = N - 1 :=
    le_antisymm (Polynomial.natDegree_derivative_le P)
      (Polynomial.le_natDegree_of_ne_zero (ne_of_gt htop_pos))
  have hdlc : 0 < (Polynomial.derivative P).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hnd]; exact htop_pos
  have hrolle : ∀ i : Fin (N - 1),
      ∃ c ∈ Set.Ioo (r ⟨i.val, by omega⟩) (r ⟨i.val + 1, by omega⟩),
        (Polynomial.derivative P).eval c = 0 := fun i =>
    exists_hasDerivAt_eq_zero
      (hrm (show (⟨i.val, by omega⟩ : Fin N) < ⟨i.val + 1, by omega⟩ by
        change i.val < i.val + 1; omega))
      P.continuous.continuousOn
      (by rw [(hr _).2, (hr _).2])
      (fun x _ => P.hasDerivAt x)
  let rc : Fin (N - 1) → ℝ := fun i => (hrolle i).choose
  have hrcm : StrictMono rc := fun a b hab =>
    lt_trans (lt_of_lt_of_le (hrolle a).choose_spec.1.2
      (hrm.monotone (show (⟨a.val + 1, by omega⟩ : Fin N) ≤ ⟨b.val, by omega⟩ by
        change a.val + 1 ≤ b.val; exact hab))) (hrolle b).choose_spec.1.1
  exact ⟨hnd, hdlc, fun i => rc (i.cast hnd), fun a b hab => hrcm hab, fun i =>
    ⟨lt_trans (hrolle _).choose_spec.1.2 (hr _).1, (hrolle _).choose_spec.2⟩⟩

private noncomputable def revPoly (P : Polynomial ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (P.coeff (N - k)) * Polynomial.X ^ k

private lemma revPoly_coeff (P : Polynomial ℝ) (N k : ℕ) (hk : k ≤ N) :
    (revPoly P N).coeff k = P.coeff (N - k) := by
  unfold revPoly; rw [coeff_finset_sum, Finset.sum_eq_single k]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hj; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hj.symm]
  · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn

private lemma simple_neg_revPoly {P : Polynomial ℝ} (h : HasSimpleNegativeRoots P) :
    (revPoly P P.natDegree).natDegree = P.natDegree ∧
    HasSimpleNegativeRoots (revPoly P P.natDegree) := by
  set N := P.natDegree
  have hc0_pos : 0 < P.coeff 0 := simple_neg_coeff_pos h 0 (Nat.zero_le _)
  have hdeg_le : (revPoly P N).natDegree ≤ N :=
    le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun k hk => by
      dsimp only [Function.comp_apply]
      have := Finset.mem_range.1 hk
      exact le_trans Polynomial.natDegree_mul_le
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega))
  have htop : (revPoly P N).coeff N = P.coeff 0 := by rw [revPoly_coeff P N N (le_refl N), Nat.sub_self]
  have hnd : (revPoly P N).natDegree = N :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact ne_of_gt hc0_pos))
  have hlc : 0 < (revPoly P N).leadingCoeff := by rw [Polynomial.leadingCoeff, hnd, htop]; exact hc0_pos
  rcases h with ⟨_, r, hrm, hr⟩
  let r' : Fin N → ℝ := fun i => (r ⟨N - 1 - i.val, by omega⟩)⁻¹
  have hr'm : StrictMono r' := fun a b hab => by
    change a.val < b.val at hab; dsimp only [r']
    have hlt : r ⟨N - 1 - b.val, by omega⟩ < r ⟨N - 1 - a.val, by omega⟩ :=
      hrm (show (⟨N - 1 - b.val, by omega⟩ : Fin N) < ⟨N - 1 - a.val, by omega⟩ by
        change N - 1 - b.val < N - 1 - a.val; omega)
    have ha_neg : r ⟨N - 1 - a.val, by omega⟩ < 0 := (hr _).1
    have hb_neg : r ⟨N - 1 - b.val, by omega⟩ < 0 := (hr _).1
    have hsub : (r ⟨N - 1 - a.val, by omega⟩)⁻¹ - (r ⟨N - 1 - b.val, by omega⟩)⁻¹ =
        (r ⟨N - 1 - b.val, by omega⟩ - r ⟨N - 1 - a.val, by omega⟩) /
        (r ⟨N - 1 - a.val, by omega⟩ * r ⟨N - 1 - b.val, by omega⟩) := by
      field_simp [ne_of_lt ha_neg, ne_of_lt hb_neg]
    have hneg := div_neg_of_neg_of_pos (sub_neg.2 hlt) (mul_pos_of_neg_of_neg ha_neg hb_neg)
    linarith
  have hev : ∀ x : ℝ, x ≠ 0 → (revPoly P N).eval x = x ^ N * P.eval x⁻¹ := fun x hx => by
    unfold revPoly; rw [eval_finset_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_self N),
      Finset.mul_sum]
    exact Finset.sum_bij (fun k _ => N - k)
      (fun k hk => Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega))
      (fun k₁ h₁ k₂ h₂ h => by
        have := Finset.mem_range.1 h₁; have := Finset.mem_range.1 h₂; omega)
      (fun j hj => ⟨N - j, Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega),
        by have := Finset.mem_range.1 hj; omega⟩)
      (fun k hk => by
        have hkN : k ≤ N := by have := Finset.mem_range.1 hk; omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          inv_pow]
        rw [show x ^ N = x ^ k * x ^ (N - k) by rw [← pow_add, Nat.add_sub_cancel' hkN]]
        field_simp [hx])
  exact ⟨hnd, hlc, fun i => r' (i.cast hnd), fun a b hab => hr'm hab, fun i =>
    ⟨inv_neg''.2 (hr _).1, by
      dsimp only [r']
      rw [hev _ (inv_ne_zero (ne_of_lt (hr _).1)), inv_inv, (hr _).2, mul_zero]⟩⟩

private lemma deriv_ulc_step {P : Polynomial ℝ} {N k : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) (hkN : k + 1 ≤ N)
    (hQ : ((Polynomial.derivative P).coeff (k - 2) / (Nat.choose (N - 1) (k - 2) : ℝ)) *
          ((Polynomial.derivative P).coeff k / (Nat.choose (N - 1) k : ℝ)) <
          ((Polynomial.derivative P).coeff (k - 1) / (Nat.choose (N - 1) (k - 1) : ℝ)) ^ 2) :
    (P.coeff (k - 1) / (Nat.choose N (k - 1) : ℝ)) *
      (P.coeff (k + 1) / (Nat.choose N (k + 1) : ℝ)) <
    (P.coeff k / (Nat.choose N k : ℝ)) ^ 2 := by
  have hratio : ∀ j : ℕ, j + 1 ≤ N →
      (Polynomial.derivative P).coeff j / (Nat.choose (N - 1) j : ℝ) =
        (N : ℝ) * (P.coeff (j + 1) / (Nat.choose N (j + 1) : ℝ)) := fun j hj => by
    rw [Polynomial.coeff_derivative]
    have hnat : N * Nat.choose (N - 1) j = Nat.choose N (j + 1) * (j + 1) := by
      rcases N with _ | N'; · omega
      exact Nat.add_one_mul_choose_eq N' j
    have hR : (N : ℝ) * (Nat.choose (N - 1) j : ℝ) = (Nat.choose N (j + 1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast hnat
    have hc1 : (Nat.choose (N - 1) j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (ne_of_gt (Nat.choose_pos (by omega)))
    have hc2 : (Nat.choose N (j + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (ne_of_gt (Nat.choose_pos (by omega)))
    field_simp [hc1, hc2]; linear_combination P.coeff (j + 1) * hR.symm
  rw [hratio (k - 2) (by omega), hratio k (by omega), hratio (k - 1) (by omega),
      show k - 2 + 1 = k - 1 by omega, show k - 1 + 1 = k by omega] at hQ
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Strict Newton Inequalities (Rolle's Theorem):**
    Every polynomial `P` with simple strictly negative roots is strictly ultra-log-concave
    of order `P.natDegree`. -/
theorem simple_neg_implies_strictly_ULC :
    ∀ (N : ℕ) (P : Polynomial ℝ), P.natDegree = N → HasSimpleNegativeRoots P →
      IsStrictlyULC P N := by
  intro N; induction N with
  | zero => intro P hN h; exact ⟨fun k hk => simple_neg_coeff_pos h k (by omega), fun k h1 h2 => by omega⟩
  | succ m ih =>
    intro P hN h
    refine ⟨fun k hk => simple_neg_coeff_pos h k (by omega), fun k hk1 hkN => ?_⟩
    rcases m with _ | m'
    · omega
    · rcases m' with _ | m''
      · obtain rfl : k = 1 := by omega
        rcases h with ⟨hlc, r, hrm, hr⟩
        have hfac : P = Polynomial.C P.leadingCoeff * nodalPoly r :=
          eq_C_mul_nodalPoly_of_roots (le_refl _) hrm fun i => (hr i).2
        let lc := P.leadingCoeff
        let r0 := r ⟨0, by omega⟩; let r1 := r ⟨1, by omega⟩
        have hlt : r0 < r1 := hrm (show (⟨0, by omega⟩ : Fin P.natDegree) < ⟨1, by omega⟩ by
          change 0 < 1; decide)
        have hP2 : P = Polynomial.C (lc * r0 * r1) +
            Polynomial.C (-lc * (r0 + r1)) * Polynomial.X +
            Polynomial.C lc * Polynomial.X ^ 2 := by
          refine hfac.trans ?_; unfold nodalPoly
          have hfin : ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (r i)) =
              (Polynomial.X - Polynomial.C r0) * (Polynomial.X - Polynomial.C r1) := by
            have hu : (Finset.univ : Finset (Fin P.natDegree)) =
                {⟨0, by omega⟩, ⟨1, by omega⟩} := by
              ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
              rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1
              · left; exact Fin.ext h0
              · right; exact Fin.ext h1
            rw [hu, Finset.prod_pair (by intro heq; have h := congrArg Fin.val heq; simp at h)]
          rw [hfin]; apply Polynomial.funext; intro x; simp [lc]; ring
        have hc0 : P.coeff 0 = lc * r0 * r1 := by
          rw [hP2]; simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        have hc1 : P.coeff 1 = -lc * (r0 + r1) := by
          rw [hP2]; simp [Polynomial.coeff_C, Polynomial.coeff_X_pow]
        have hc2 : P.coeff 2 = lc := by
          rw [hP2]; simp [Polynomial.coeff_X_pow]
        rw [show 1 - 1 = 0 by rfl, show 1 + 1 = 2 by rfl, hc0, hc1, hc2]
        norm_num [Nat.choose]
        have hsq : 0 < (lc * (r1 - r0)) ^ 2 := sq_pos_of_pos (mul_pos hlc (by linarith))
        linarith [show (-lc * (r0 + r1) / 2) ^ 2 - lc * r0 * r1 * lc =
            (lc * (r1 - r0)) ^ 2 / 4 by ring]
      · by_cases hk2 : 2 ≤ k
        · obtain ⟨hnd, hds⟩ := simple_neg_deriv h (by omega)
          have hQ := (ih _ (by omega) hds).2 (k - 1) (by omega) (by omega)
          rw [show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega] at hQ
          exact deriv_ulc_step (by omega) hk2 hkN hQ
        · obtain rfl : k = 1 := by omega
          let R := revPoly P P.natDegree
          obtain ⟨hRnd, hRs⟩ := simple_neg_revPoly h
          obtain ⟨hdnd, hds⟩ := simple_neg_deriv hRs (by omega)
          have hQ := (ih _ (by omega) hds).2 (m'' + 1) (by omega) (by omega)
          have hQ' : ((Polynomial.derivative R).coeff (m'' + 2 - 2) /
                (Nat.choose (m'' + 3 - 1) (m'' + 2 - 2) : ℝ)) *
              ((Polynomial.derivative R).coeff (m'' + 2) /
                (Nat.choose (m'' + 3 - 1) (m'' + 2) : ℝ)) <
              ((Polynomial.derivative R).coeff (m'' + 2 - 1) /
                (Nat.choose (m'' + 3 - 1) (m'' + 2 - 1) : ℝ)) ^ 2 := by
            simpa [R, show m'' + 2 - 2 = m'' by omega, show m'' + 2 - 1 = m'' + 1 by omega] using hQ
          have hRulc := deriv_ulc_step (P := R) (N := m'' + 3) (k := m'' + 2)
            (by omega) (by omega) (by omega) hQ'
          have hrc : ∀ j ≤ m'' + 3, R.coeff (m'' + 3 - j) = P.coeff j := fun j hj => by
            dsimp only [R]; rw [hN, revPoly_coeff P (m'' + 3) _ (by omega),
              show m'' + 3 - (m'' + 3 - j) = j by omega]
          have hch : ∀ j ≤ m'' + 3, Nat.choose (m'' + 3) (m'' + 3 - j) = Nat.choose (m'' + 3) j :=
            fun j hj => Nat.choose_symm hj
          have hr0 : R.coeff (m'' + 3) = P.coeff 0 := by simpa using hrc 0 (by omega)
          have hr1 : R.coeff (m'' + 2) = P.coeff 1 := by
            simpa [show m'' + 3 - 1 = m'' + 2 by omega] using hrc 1 (by omega)
          have hr2 : R.coeff (m'' + 1) = P.coeff 2 := by
            simpa [show m'' + 3 - 2 = m'' + 1 by omega] using hrc 2 (by omega)
          have hc0' : Nat.choose (m'' + 3) (m'' + 3) = Nat.choose (m'' + 3) 0 := by simp
          have hc1' : Nat.choose (m'' + 3) (m'' + 2) = Nat.choose (m'' + 3) 1 := by
            have := hch 1 (by omega); rwa [show m'' + 3 - 1 = m'' + 2 by omega] at this
          have hc2' : Nat.choose (m'' + 3) (m'' + 1) = Nat.choose (m'' + 3) 2 := by
            simpa [show m'' + 3 - 2 = m'' + 1 by omega] using hch 2 (by omega)
          rw [show m'' + 2 - 1 = m'' + 1 by omega, show m'' + 2 + 1 = m'' + 3 by omega,
              hr2, hr0, hr1, hc2', hc0', hc1'] at hRulc
          rw [show m'' + 1 + 1 + 1 = m'' + 3 by omega, show 1 - 1 = 0 by rfl,
              show 1 + 1 = 2 by rfl]
          rwa [mul_comm] at hRulc

/-- Strict ULC implies strict log-concavity (`MainTheorem1Statement`). -/
theorem strictly_ULC_implies_logConcave {P : Polynomial ℝ} {N : ℕ}
    (h : IsStrictlyULC P N) : IsStrictlyLogConcave P N := by
  refine ⟨h.1, fun k hk1 hkN => ?_⟩
  have hu := h.2 k hk1 hkN
  have hc0 : (0 : ℝ) < (Nat.choose N (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ N)
  have hc1 : (0 : ℝ) < (Nat.choose N k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ N)
  have hc2 : (0 : ℝ) < (Nat.choose N (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ N)
  have hbn : (Nat.choose N (k - 1) : ℝ) * (Nat.choose N (k + 1) : ℝ) ≤
      (Nat.choose N k : ℝ) ^ 2 := by
    have h1 : k * Nat.choose N k = (N - k + 1) * Nat.choose N (k - 1) := by
      have := Nat.choose_succ_right_eq N (k - 1)
      rw [show k - 1 + 1 = k by omega, show N - (k - 1) = N - k + 1 by omega] at this; linarith
    have h2 : (k + 1) * Nat.choose N (k + 1) = (N - k) * Nat.choose N k := by
      have := Nat.choose_succ_right_eq N k; linarith
    have h1R : (k : ℝ) * (Nat.choose N k : ℝ) = ((N - k + 1 : ℕ) : ℝ) * (Nat.choose N (k - 1) : ℝ) := by
      exact_mod_cast h1
    have h2R : ((k + 1 : ℕ) : ℝ) * (Nat.choose N (k + 1) : ℝ) = ((N - k : ℕ) : ℝ) * (Nat.choose N k : ℝ) := by
      exact_mod_cast h2
    have hmul : ((k : ℝ) * ((N - k : ℕ) : ℝ)) * (Nat.choose N k : ℝ) ^ 2 =
        (((N - k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
          ((Nat.choose N (k - 1) : ℝ) * (Nat.choose N (k + 1) : ℝ)) := by
      linear_combination ((N - k : ℕ) : ℝ) * (Nat.choose N k : ℝ) * h1R -
        ((N - k + 1 : ℕ) : ℝ) * (Nat.choose N (k - 1) : ℝ) * h2R
    have hkl : (k : ℝ) * ((N - k : ℕ) : ℝ) ≤ ((N - k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have : k * (N - k) ≤ (N - k + 1) * (k + 1) := by nlinarith
      exact_mod_cast this
    have hpos : (0 : ℝ) < ((N - k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith [sq_nonneg (Nat.choose N k : ℝ)]
  have hmul_u : P.coeff (k - 1) * P.coeff (k + 1) * (Nat.choose N k : ℝ) ^ 2 <
      (P.coeff k) ^ 2 * ((Nat.choose N (k - 1) : ℝ) * (Nat.choose N (k + 1) : ℝ)) := by
    field_simp [ne_of_gt hc0, ne_of_gt hc1, ne_of_gt hc2] at hu; linarith
  have hle_rhs : (P.coeff k) ^ 2 * ((Nat.choose N (k - 1) : ℝ) * (Nat.choose N (k + 1) : ℝ)) ≤
      (P.coeff k) ^ 2 * (Nat.choose N k : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hbn (sq_nonneg _)
  nlinarith [sq_pos_of_pos hc1]

/-- Strict log-concavity implies unimodality (Davis–Sagan 2018 Q3.13). -/
theorem strictly_logConcave_implies_unimodal {P : Polynomial ℝ} {N : ℕ}
    (h : IsStrictlyLogConcave P N) : IsUnimodal P N := by
  obtain ⟨peak, hpm, hpmax⟩ :=
    Finset.exists_max_image (Finset.range (N + 1)) (fun k => P.coeff k)
      ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  have hpN : peak ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hpm)
  have hdec_step : ∀ m, 1 ≤ m → m + 1 ≤ N → P.coeff m < P.coeff (m - 1) →
      P.coeff (m + 1) < P.coeff m := fun m h1 h2 hlt => by
    nlinarith [h.2 m h1 h2, h.1 m (by omega), h.1 (m + 1) (by omega)]
  have hdec_all : ∀ a, a + 1 ≤ N → P.coeff (a + 1) < P.coeff a →
      ∀ b, a < b → b ≤ N → P.coeff b < P.coeff a := fun a ha hlt b hab hbN => by
    induction b with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le (show a ≤ r by omega) with rfl | hlt'
      · exact hlt
      · have hr_prev := ih hlt' (by omega)
        have hstep : ∀ t, a + t + 1 ≤ N → P.coeff (a + t + 1) < P.coeff (a + t) := fun t => by
          induction t with
          | zero => intro _; simpa using hlt
          | succ s ihs =>
            intro hs
            exact hdec_step (a + s + 1) (by omega) (by omega) (by simpa using ihs (by omega))
        have hrr := hstep (r - a) (by omega)
        rw [show a + (r - a) = r by omega] at hrr
        exact lt_trans hrr hr_prev
  have hinc_step : ∀ m, 1 ≤ m → m + 1 ≤ N → P.coeff m < P.coeff (m + 1) →
      P.coeff (m - 1) < P.coeff m := fun m h1 h2 hlt => by
    nlinarith [h.2 m h1 h2, h.1 m (by omega), h.1 (m - 1) (by omega)]
  have hinc_all : ∀ a, a + 1 ≤ N → P.coeff a < P.coeff (a + 1) →
      ∀ b, b ≤ a → P.coeff b < P.coeff (a + 1) := fun a ha hlt b hba => by
    have hstep : ∀ t, t ≤ a → P.coeff (a - t) < P.coeff (a - t + 1) := fun t => by
      induction t with
      | zero => intro _; simpa using hlt
      | succ s ihs =>
        intro hs
        have hprev := ihs (by omega)
        have hs' := hinc_step (a - s) (by omega) (by omega) hprev
        rw [show a - s - 1 = a - (s + 1) by omega] at hs'
        rwa [show a - (s + 1) + 1 = a - s by omega]
    have hchain : ∀ t, t ≤ a → P.coeff (a - t) < P.coeff (a + 1) := fun t => by
      induction t with
      | zero => intro _; simpa using hlt
      | succ s ihs =>
        intro hs
        have := hstep (s + 1) hs
        rw [show a - (s + 1) + 1 = a - s by omega] at this
        exact lt_trans this (ihs (by omega))
    have := hchain (a - b) (by omega); rwa [show a - (a - b) = b by omega] at this
  refine ⟨peak, hpN, ?_, ?_⟩
  · intro i j hij hjp
    by_contra hgt; push Not at hgt
    have hex : ∃ m, i ≤ m ∧ m < j ∧ P.coeff (m + 1) < P.coeff m := by
      by_contra hall; push Not at hall
      have hmono : ∀ t, i + t ≤ j → P.coeff i ≤ P.coeff (i + t) := fun t => by
        induction t with
        | zero => intro _; simp
        | succ s ihs =>
          intro hs; exact le_trans (ihs (by omega)) (hall (i + s) (by omega) (by omega))
      have := hmono (j - i) (by omega); rw [Nat.add_sub_cancel' hij] at this; linarith
    rcases hex with ⟨m, _, hmj, hdrop⟩
    have hlt_pk := hdec_all m (by omega) hdrop peak (by omega) hpN
    exact not_lt_of_ge (hpmax m (Finset.mem_range.2 (by omega))) hlt_pk
  · intro i j hpi hij hjN
    by_contra hgt; push Not at hgt
    have hex : ∃ m, i ≤ m ∧ m < j ∧ P.coeff m < P.coeff (m + 1) := by
      by_contra hall; push Not at hall
      have hmono : ∀ t, i + t ≤ j → P.coeff (i + t) ≤ P.coeff i := fun t => by
        induction t with
        | zero => intro _; simp
        | succ s ihs =>
          intro hs; exact le_trans (hall (i + s) (by omega) (by omega)) (ihs (by omega))
      have := hmono (j - i) (by omega); rw [Nat.add_sub_cancel' hij] at this; linarith
    rcases hex with ⟨m, him, _, hrise⟩
    have hlt_pk := hinc_all m (by omega) hrise peak (by omega)
    exact not_lt_of_ge (hpmax (m + 1) (Finset.mem_range.2 (by omega))) hlt_pk

end Permutahedra132213.RepairCone
