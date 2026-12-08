import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic
import Permutahedra132213.Permutahedra132213Statement
import Permutahedra132213.PermutahedraFiniteCert

/-!
# Geometry Bridge & Connected Cycle-Index Identity

Formalizes the combinatorial-geometric foundations of `arXiv:2609.06096v2` (de Castro):
1. **Lemma 5 (`av132213_card`):** Reverse-layered block characterization of `Av_d(132, 213)`
   and exact cardinality `|Av_d(132, 213)| = 2^{d-1}` for all `d ≥ 1`.
2. **Theorem 8 (`theorem8_lattice_equiv`):** Full dilated affine lattice equivalence
   `Ψ_{d,m} : m P_d ≅_ℤ 2m R_d` via deficit coordinates `u_k = ∑_{i<k} a_i - k(k-1)` and
   discrete concavity induction, plus exact bounding-box completeness and lattice-point equality.
3. **Lemma 12 (`lemma12_connected_cycle_index`):** Connected cycle-index closed form
   `d!⁻¹ · connectedPermSum d = KPoly d` via Möbius inversion and the telescoping recurrence
   `h m H_m = (T + h(m - 1)) H_{m-1}`.
*(The conditional ASVM wrapper `asvm_ehrhart_poly` and unconditional small lattice counts
`small_lattice_counts` follow in `PermutahedraASVMBridge.lean`.)*
-/

namespace Permutahedra132213.GeometryBridge

open Finset Polynomial
open Permutahedra132213.FiniteCert

/-! ### 1. Reverse-Layered Permutations & Lemma 5 (`|Av_d(132, 213)| = 2^{d-1}`) -/

/-- Pattern avoidance `132` unfolded as a triple inequality on `Fin d`. -/
lemma avoids_pat132_iff {d : ℕ} (π : Equiv.Perm (Fin d)) :
    AvoidsPat pat132 π ↔
      ∀ i j k : Fin d, i < j → j < k → ¬ (π i < π k ∧ π k < π j) := by
  constructor
  · intro hav i j k hij hjk ⟨hik, hkj⟩
    apply hav
    refine ⟨![i, j, k], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact lt_trans hij hjk
    · intro a b
      fin_cases a <;> fin_cases b <;>
        simp [pat132, Equiv.swap_apply_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact lt_trans hik hkj
      · exact hik
      · exact le_of_lt (lt_trans hik hkj)
      · exact le_of_lt hkj
      · exact le_of_lt hik
      · exact hkj
  · intro h ⟨f, hf, hord⟩
    have h01 : f 0 < f 1 := hf (by decide)
    have h12 : f 1 < f 2 := hf (by decide)
    have h02 : π (f 0) < π (f 2) := (hord 0 2).1 (by decide)
    have h21 : π (f 2) < π (f 1) := (hord 2 1).1 (by decide)
    exact h (f 0) (f 1) (f 2) h01 h12 ⟨h02, h21⟩

/-- Pattern avoidance `213` unfolded as a triple inequality on `Fin d`. -/
lemma avoids_pat213_iff {d : ℕ} (π : Equiv.Perm (Fin d)) :
    AvoidsPat pat213 π ↔
      ∀ i j k : Fin d, i < j → j < k → ¬ (π j < π i ∧ π i < π k) := by
  constructor
  · intro hav i j k hij hjk ⟨hji, hik⟩
    apply hav
    refine ⟨![i, j, k], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact lt_trans hij hjk
    · intro a b
      fin_cases a <;> fin_cases b <;>
        simp [pat213, Equiv.swap_apply_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact le_of_lt hji
      · exact hik
      · exact hji
      · exact lt_trans hji hik
      · exact le_of_lt hik
      · exact le_of_lt (lt_trans hji hik)
  · intro h ⟨f, hf, hord⟩
    have h01 : f 0 < f 1 := hf (by decide)
    have h12 : f 1 < f 2 := hf (by decide)
    have h10 : π (f 1) < π (f 0) := (hord 1 0).1 (by decide)
    have h02 : π (f 0) < π (f 2) := (hord 0 2).1 (by decide)
    exact h (f 0) (f 1) (f 2) h01 h12 ⟨h10, h02⟩

/-- Left endpoint (inclusive) of the block containing `i` induced by split set `S ⊆ (0, d)`. -/
def blockLeft (S : Finset ℕ) (i : ℕ) : ℕ :=
  ((insert 0 S).filter (· ≤ i)).max' ⟨0, by simp⟩

/-- Right endpoint (exclusive) of the block containing `i < d` induced by split set `S ⊆ (0, d)`. -/
def blockRight (d : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < d then
    ((insert d S).filter (i < ·)).min' ⟨d, by simp [h]⟩
  else d

lemma blockLeft_mem (S : Finset ℕ) (i : ℕ) : blockLeft S i ∈ insert 0 S :=
  (Finset.mem_filter.1 (Finset.max'_mem _ _)).1

lemma blockLeft_le (S : Finset ℕ) (i : ℕ) : blockLeft S i ≤ i :=
  (Finset.mem_filter.1 (Finset.max'_mem ((insert 0 S).filter (· ≤ i)) ⟨0, by simp⟩)).2

lemma le_blockLeft {S : Finset ℕ} {s i : ℕ} (hs : s ∈ insert 0 S) (hsi : s ≤ i) :
    s ≤ blockLeft S i :=
  Finset.le_max' _ s (Finset.mem_filter.2 ⟨hs, hsi⟩)

lemma blockRight_mem {d i : ℕ} (S : Finset ℕ) (hi : i < d) :
    blockRight d S i ∈ insert d S := by
  simp only [blockRight, hi, ↓reduceDIte]
  exact (Finset.mem_filter.1 (Finset.min'_mem _ _)).1

lemma lt_blockRight {d i : ℕ} (S : Finset ℕ) (hi : i < d) :
    i < blockRight d S i := by
  simp only [blockRight, hi, ↓reduceDIte]
  exact (Finset.mem_filter.1 (Finset.min'_mem _ _)).2

lemma blockRight_le {d s i : ℕ} {S : Finset ℕ} (hi : i < d) (hs : s ∈ insert d S) (his : i < s) :
    blockRight d S i ≤ s := by
  simp only [blockRight, hi, ↓reduceDIte]
  exact Finset.min'_le _ s (Finset.mem_filter.2 ⟨hs, his⟩)

lemma blockRight_le_d {d i : ℕ} (S : Finset ℕ) (hi : i < d) : blockRight d S i ≤ d :=
  blockRight_le hi (Finset.mem_insert_self d S) hi

lemma no_split_in_block {d i s : ℕ} {S : Finset ℕ} (hi : i < d) (hs : s ∈ S) :
    ¬ (blockLeft S i < s ∧ s < blockRight d S i) := by
  rintro ⟨h1, h2⟩
  by_cases hsi : s ≤ i
  · have := le_blockLeft (Finset.mem_insert_of_mem hs) hsi; omega
  · have := blockRight_le hi (Finset.mem_insert_of_mem hs) (by omega); omega

lemma block_eq_of_mem {d i j : ℕ} {S : Finset ℕ}
    (hi : i < d) (hj : j < d) (hlo : blockLeft S i ≤ j) (hhi : j < blockRight d S i) :
    blockLeft S j = blockLeft S i ∧ blockRight d S j = blockRight d S i := by
  constructor
  · apply le_antisymm
    · have hm := blockLeft_mem S j
      have hle := blockLeft_le S j
      rcases Finset.mem_insert.1 hm with h0 | hs
      · omega
      · by_contra hgt; push Not at hgt
        exact no_split_in_block hi hs ⟨hgt, lt_of_le_of_lt hle hhi⟩
    · exact le_blockLeft (blockLeft_mem S i) hlo
  · apply le_antisymm
    · exact blockRight_le hj (blockRight_mem S hi) hhi
    · have hm := blockRight_mem S hj
      have hlt := lt_blockRight S hj
      rcases Finset.mem_insert.1 hm with hd | hs
      · rw [hd]; exact blockRight_le_d S hi
      · by_contra hlt2; push Not at hlt2
        exact no_split_in_block hi hs ⟨lt_of_le_of_lt hlo hlt, hlt2⟩

lemma block_sep_of_lt {d i j : ℕ} {S : Finset ℕ} (hi : i < d) (hj : j < d)
    (hsep : blockRight d S i ≤ j) : blockRight d S i ≤ blockLeft S j := by
  have hm := blockRight_mem S hi
  rcases Finset.mem_insert.1 hm with hd | hs
  · omega
  · exact le_blockLeft (Finset.mem_insert_of_mem hs) hsep

lemma blockLeft_step_not_mem {S : Finset ℕ} {k : ℕ} (hk : 1 ≤ k) (hnot : k ∉ S) :
    blockLeft S k = blockLeft S (k - 1) := by
  apply le_antisymm
  · have hm := blockLeft_mem S k
    have hle := blockLeft_le S k
    have hne : blockLeft S k ≠ k := by
      intro heq; rw [heq] at hm
      rcases Finset.mem_insert.1 hm with h0 | hs
      · omega
      · exact hnot hs
    exact le_blockLeft hm (by omega)
  · exact le_blockLeft (blockLeft_mem S (k - 1)) (le_trans (blockLeft_le S (k - 1)) (by omega))

lemma blockRight_step_not_mem {d k : ℕ} {S : Finset ℕ} (hk1 : 1 ≤ k) (hkd : k < d) (hnot : k ∉ S) :
    blockRight d S (k - 1) = blockRight d S k := by
  apply le_antisymm
  · exact blockRight_le (by omega) (blockRight_mem S hkd)
      (lt_of_lt_of_le (by omega) (le_of_lt (lt_blockRight S hkd)))
  · have hkm : k - 1 < d := by omega
    have hm := blockRight_mem S hkm
    have hlt := lt_blockRight S hkm
    have hne : blockRight d S (k - 1) ≠ k := by
      intro heq; rw [heq] at hm
      rcases Finset.mem_insert.1 hm with hd | hs
      · omega
      · exact hnot hs
    exact blockRight_le hkd hm (by omega)

lemma blockLeft_of_mem {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) : blockLeft S k = k :=
  le_antisymm (blockLeft_le S k) (le_blockLeft (Finset.mem_insert_of_mem hk) (le_refl k))

lemma blockRight_pred_of_mem {d k : ℕ} {S : Finset ℕ} (hk1 : 1 ≤ k) (hkd : k < d) (hk : k ∈ S) :
    blockRight d S (k - 1) = k :=
  le_antisymm (blockRight_le (by omega) (Finset.mem_insert_of_mem hk) (by omega))
    (by have : k - 1 < blockRight d S (k - 1) := lt_blockRight S (i := k - 1) (by omega); omega)

/-- Reverse-layered coordinate value `(d - r) + (i - l)` on block `[l, r)`. -/
def revLayeredVal (d : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  (d - blockRight d S i) + (i - blockLeft S i)

lemma revLayeredVal_lt {d i : ℕ} (S : Finset ℕ) (hi : i < d) : revLayeredVal d S i < d := by
  unfold revLayeredVal
  have h1 := blockLeft_le S i
  have h2 := lt_blockRight S hi
  have h3 := blockRight_le_d S hi
  omega

lemma revLayeredVal_lt_same_block {d i j : ℕ} {S : Finset ℕ}
    (hi : i < d) (hj : j < d) (hij : i < j) (hsame : j < blockRight d S i) :
    revLayeredVal d S i < revLayeredVal d S j := by
  have hlo : blockLeft S i ≤ j := le_trans (blockLeft_le S i) (le_of_lt hij)
  have ⟨hl, hr⟩ := block_eq_of_mem hi hj hlo hsame
  unfold revLayeredVal; rw [hl, hr]
  have := blockLeft_le S i; omega

lemma revLayeredVal_gt_diff_block {d i j : ℕ} {S : Finset ℕ}
    (hi : i < d) (hj : j < d) (hsep : blockRight d S i ≤ j) :
    revLayeredVal d S j < revLayeredVal d S i := by
  have hrl := block_sep_of_lt hi hj hsep
  have hli := blockLeft_le S i
  have hlj := blockLeft_le S j
  have hri := lt_blockRight S hi
  have hrj := lt_blockRight S hj
  have hrid := blockRight_le_d S hi
  have hrjd := blockRight_le_d S hj
  unfold revLayeredVal; omega

/-- Reverse-layered permutation `π_S ∈ Av_d(132, 213)` associated to split set `S ⊆ (0, d)`. -/
noncomputable def revLayeredPerm (d : ℕ) (S : Finset ℕ) : Equiv.Perm (Fin d) :=
  Equiv.ofBijective
    (fun i : Fin d => ⟨revLayeredVal d S i.val, revLayeredVal_lt S i.isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
      intro i j hij
      have hval : revLayeredVal d S i.val = revLayeredVal d S j.val := congrArg Fin.val hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exfalso
        by_cases hs : j.val < blockRight d S i.val
        · exact ne_of_lt (revLayeredVal_lt_same_block i.isLt j.isLt hlt hs) hval
        · exact ne_of_gt (revLayeredVal_gt_diff_block i.isLt j.isLt (by omega)) hval
      · exact Fin.ext heq
      · exfalso
        by_cases hs : i.val < blockRight d S j.val
        · exact ne_of_gt (revLayeredVal_lt_same_block j.isLt i.isLt hgt hs) hval
        · exact ne_of_lt (revLayeredVal_gt_diff_block j.isLt i.isLt (by omega)) hval, rfl⟩)

lemma revLayeredPerm_val {d : ℕ} (S : Finset ℕ) (i : Fin d) :
    (revLayeredPerm d S i).val = revLayeredVal d S i.val := rfl

lemma revLayeredPerm_mem_av {d : ℕ} (S : Finset ℕ) :
    revLayeredPerm d S ∈ av132213 d := by
  classical
  unfold av132213
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [avoids_pat132_iff]
    intro i j k hij hjk ⟨hik, hkj⟩
    change revLayeredVal d S i.val < revLayeredVal d S k.val at hik
    change revLayeredVal d S k.val < revLayeredVal d S j.val at hkj
    by_cases h1 : j.val < blockRight d S i.val
    · have ⟨_, hr⟩ := block_eq_of_mem i.isLt j.isLt
        (le_trans (blockLeft_le S i.val) (le_of_lt hij)) h1
      by_cases h2 : k.val < blockRight d S j.val
      · exact not_lt_of_gt (revLayeredVal_lt_same_block j.isLt k.isLt hjk h2) hkj
      · rw [hr] at h2
        exact not_lt_of_gt (revLayeredVal_gt_diff_block i.isLt k.isLt (by omega)) hik
    · have hksep : blockRight d S i.val ≤ k.val := le_trans (by omega) (le_of_lt hjk)
      exact not_lt_of_gt (revLayeredVal_gt_diff_block i.isLt k.isLt hksep) hik
  · rw [avoids_pat213_iff]
    intro i j k hij hjk ⟨hji, hik⟩
    change revLayeredVal d S j.val < revLayeredVal d S i.val at hji
    change revLayeredVal d S i.val < revLayeredVal d S k.val at hik
    by_cases h1 : j.val < blockRight d S i.val
    · exact not_lt_of_gt (revLayeredVal_lt_same_block i.isLt j.isLt hij h1) hji
    · have hksep : blockRight d S i.val ≤ k.val := le_trans (by omega) (le_of_lt hjk)
      exact not_lt_of_gt (revLayeredVal_gt_diff_block i.isLt k.isLt hksep) hik

/-- Split set `S(π) = { k ∈ (0, d) : π(k) < π(k - 1) }` extracted from `π ∈ S_d`. -/
def splitSetOf {d : ℕ} (π : Equiv.Perm (Fin d)) : Finset ℕ :=
  (Finset.Ioo 0 d).filter fun k =>
    if h : 1 ≤ k ∧ k < d then π ⟨k, h.2⟩ < π ⟨k - 1, by omega⟩ else False

lemma splitSetOf_subset {d : ℕ} (π : Equiv.Perm (Fin d)) :
    splitSetOf π ⊆ Finset.Ioo 0 d :=
  Finset.filter_subset _ _

lemma splitSetOf_revLayeredPerm {d : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Ioo 0 d) :
    splitSetOf (revLayeredPerm d S) = S := by
  ext k; unfold splitSetOf; rw [Finset.mem_filter]
  constructor
  · rintro ⟨hk, hlt⟩
    rw [Finset.mem_Ioo] at hk
    have hcond : 1 ≤ k ∧ k < d := by omega
    simp only [hcond, and_self, ↓reduceDIte] at hlt
    change revLayeredVal d S k < revLayeredVal d S (k - 1) at hlt
    by_contra hnot
    have hr := blockRight_step_not_mem hcond.1 hcond.2 hnot
    have hklt : k < blockRight d S (k - 1) := by rw [hr]; exact lt_blockRight S hcond.2
    exact not_lt_of_gt (revLayeredVal_lt_same_block (by omega) hcond.2 (by omega) hklt) hlt
  · intro hk
    have hmem := hS hk
    rw [Finset.mem_Ioo] at hmem
    have hcond : 1 ≤ k ∧ k < d := by omega
    refine ⟨Finset.mem_Ioo.2 hmem, ?_⟩
    simp only [hcond, and_self, ↓reduceDIte]
    change revLayeredVal d S k < revLayeredVal d S (k - 1)
    have hr := blockRight_pred_of_mem hcond.1 hcond.2 hk
    exact revLayeredVal_gt_diff_block (by omega) hcond.2 (by omega)

/-- Two permutations of `Fin d` with identical pairwise strict order are equal. -/
lemma perm_eq_of_order_iff {d : ℕ} {π σ : Equiv.Perm (Fin d)}
    (h : ∀ i j : Fin d, π i < π j ↔ σ i < σ j) : π = σ := by
  ext i
  have hcard : ∀ (τ : Equiv.Perm (Fin d)) (i : Fin d),
      (Finset.univ.filter fun j : Fin d => τ j < τ i).card = (τ i).val := fun τ i => by
    have : (Finset.univ.filter fun j : Fin d => τ j < τ i).image τ =
        Finset.univ.filter (fun y : Fin d => y < τ i) := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj, hy⟩ => hy ▸ hj, fun hy => ⟨τ.symm y, by simpa using hy, by simp⟩⟩
    rw [← Finset.card_image_of_injective _ τ.injective, this]
    have hbij : (Finset.univ.filter fun y : Fin d => y < τ i).card = (Finset.range (τ i).val).card := by
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy; rw [Finset.mem_filter] at hy; exact Finset.mem_range.2 hy.2
      · intro y₁ _ y₂ _ heq; exact Fin.ext heq
      · intro n hn; rw [Finset.mem_range] at hn
        exact ⟨⟨n, lt_trans hn (τ i).isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rw [← hcard π i, ← hcard σ i]
  congr 1; ext j; simp [h j i]

/-- Every `(132, 213)`-avoiding permutation equals `revLayeredPerm d (splitSetOf π)`. -/
lemma eq_revLayeredPerm_of_mem_av {d : ℕ} {π : Equiv.Perm (Fin d)} (hπ : π ∈ av132213 d) :
    π = revLayeredPerm d (splitSetOf π) := by
  classical
  unfold av132213 at hπ
  rw [Finset.mem_filter] at hπ
  have h132 := (avoids_pat132_iff π).1 hπ.2.1
  have h213 := (avoids_pat213_iff π).1 hπ.2.2
  set S := splitSetOf π
  have hsame_lt : ∀ i j : Fin d, i.val < j.val → j.val < blockRight d S i.val → π i < π j := by
    intro i j hij hbr
    have : ∀ t : ℕ, (hd' : i.val + t < d) → i.val + t < blockRight d S i.val →
        π i ≤ π ⟨i.val + t, hd'⟩ := by
      intro t; induction t with
      | zero => intro _ _; exact le_refl _
      | succ r ih =>
        intro hd' hr'
        have hstep : ¬ (i.val + r + 1 ∈ S) := fun hmem =>
          no_split_in_block i.isLt hmem ⟨lt_of_le_of_lt (blockLeft_le S i.val) (by omega), hr'⟩
        have hle_step : π ⟨i.val + r, by omega⟩ ≤ π ⟨i.val + r + 1, hd'⟩ := by
          by_contra hgt; push Not at hgt
          apply hstep; unfold S splitSetOf; rw [Finset.mem_filter, Finset.mem_Ioo]
          refine ⟨⟨by omega, hd'⟩, ?_⟩
          have hc : 1 ≤ i.val + r + 1 ∧ i.val + r + 1 < d := by omega
          simp only [hc, and_self, ↓reduceDIte]
          simpa using hgt
        exact le_trans (ih (by omega) (by omega)) hle_step
    have hle := this (j.val - i.val) (by omega) (by omega)
    have hfj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
    rw [hfj] at hle
    exact lt_of_le_of_ne hle (fun he => by have := π.injective he; omega)
  have hdiff_gt : ∀ i j : Fin d, blockRight d S i.val ≤ j.val → π j < π i := by
    intro i j hsep
    set k := blockRight d S i.val
    have hk_lt : k < d := lt_of_le_of_lt hsep j.isLt
    have hk_gt : i.val < k := lt_blockRight S i.isLt
    have hk_mem : k ∈ S := by
      rcases Finset.mem_insert.1 (blockRight_mem S i.isLt) with hd | hs
      · omega
      · exact hs
    have hdesc : π ⟨k, hk_lt⟩ < π ⟨k - 1, by omega⟩ := by
      unfold S splitSetOf at hk_mem
      rw [Finset.mem_filter] at hk_mem
      have hc : 1 ≤ k ∧ k < d := by omega
      have h2 := hk_mem.2; simp only [hc, and_self, ↓reduceDIte] at h2; exact h2
    have hki : π ⟨k, hk_lt⟩ < π i := by
      rcases eq_or_lt_of_le (show i.val ≤ k - 1 by omega) with heq | hlt
      · have : (⟨k - 1, by omega⟩ : Fin d) = i := Fin.ext heq.symm
        rwa [this] at hdesc
      · have hik1 : π i < π ⟨k - 1, by omega⟩ := hsame_lt i ⟨k - 1, by omega⟩ hlt (by dsimp; omega)
        rcases lt_trichotomy (π ⟨k, hk_lt⟩) (π i) with h | he | h
        · exact h
        · exfalso; have := π.injective he; have : k = i.val := congrArg Fin.val this; omega
        · exfalso
          exact h132 i ⟨k - 1, by omega⟩ ⟨k, hk_lt⟩ hlt
            (Fin.mk_lt_mk.2 (by omega)) ⟨h, hdesc⟩
    rcases eq_or_lt_of_le hsep with heq | hlt
    · have : (⟨k, hk_lt⟩ : Fin d) = j := Fin.ext heq
      rwa [this] at hki
    · rcases lt_trichotomy (π j) (π i) with h | he | h
      · exact h
      · exfalso; have := π.injective he; omega
      · exfalso; exact h213 i ⟨k, hk_lt⟩ j hk_gt hlt ⟨hki, h⟩
  apply perm_eq_of_order_iff
  intro i j
  rcases lt_trichotomy i.val j.val with hij | heq | hji
  · by_cases hs : j.val < blockRight d S i.val
    · have h1 : π i < π j := hsame_lt i j hij hs
      have h2 : revLayeredPerm d S i < revLayeredPerm d S j :=
        revLayeredVal_lt_same_block i.isLt j.isLt hij hs
      simp [h1, h2]
    · have hsep : blockRight d S i.val ≤ j.val := by omega
      have h1 : ¬ π i < π j := not_lt_of_gt (hdiff_gt i j hsep)
      have h2 : ¬ revLayeredPerm d S i < revLayeredPerm d S j := by
        change ¬ revLayeredVal d S i.val < revLayeredVal d S j.val
        exact not_lt_of_gt (revLayeredVal_gt_diff_block i.isLt j.isLt hsep)
      simp [h1, h2]
  · have : i = j := Fin.ext heq; subst this; simp
  · by_cases hs : i.val < blockRight d S j.val
    · have h1 : ¬ π i < π j := not_lt_of_gt (hsame_lt j i hji hs)
      have h2 : ¬ revLayeredPerm d S i < revLayeredPerm d S j := by
        change ¬ revLayeredVal d S i.val < revLayeredVal d S j.val
        exact not_lt_of_gt (revLayeredVal_lt_same_block j.isLt i.isLt hji hs)
      simp [h1, h2]
    · have hsep : blockRight d S j.val ≤ i.val := by omega
      have h1 : π i < π j := hdiff_gt j i hsep
      have h2 : revLayeredPerm d S i < revLayeredPerm d S j :=
        revLayeredVal_gt_diff_block j.isLt i.isLt hsep
      simp [h1, h2]

/-- **Lemma 5 (`v2` `lem:reverse-layered`):** `|Av_d(132, 213)| = 2^{d-1}` for all `d ≥ 1`. -/
theorem av132213_card (d : ℕ) (_hd : 1 ≤ d) : (av132213 d).card = 2 ^ (d - 1) := by
  have hbij : (av132213 d).card = ((Finset.Ioo 0 d).powerset).card := by
    refine Finset.card_bij (fun π _ => splitSetOf π) ?_ ?_ ?_
    · intro π _; exact Finset.mem_powerset.2 (splitSetOf_subset π)
    · intro π₁ h₁ π₂ h₂ heq
      rw [eq_revLayeredPerm_of_mem_av h₁, eq_revLayeredPerm_of_mem_av h₂, heq]
    · intro S hS
      have hsub := Finset.mem_powerset.1 hS
      exact ⟨revLayeredPerm d S, revLayeredPerm_mem_av S, splitSetOf_revLayeredPerm hsub⟩
  rw [hbij, Finset.card_powerset, Nat.card_Ioo, Nat.sub_zero]

/-! ### 2. Deficit Coordinates, Block Vertices & Theorem 8 (`m P_d ≅_ℤ 2m R_d`) -/

/-- Image vertex `Ψ_d(permVec π_S)(i) = l + r - 1` on block `[l, r)`. -/
def blockVert (d : ℕ) (S : Finset ℕ) (i : Fin d) : ℝ :=
  ((blockLeft S i.val + blockRight d S i.val - 1 : ℕ) : ℝ)

lemma latticeEquivMap_revLayered {d : ℕ} (S : Finset ℕ) :
    latticeEquivMap d (permVec (revLayeredPerm d S)) = blockVert d S := by
  ext i
  unfold latticeEquivMap permVec blockVert
  rw [revLayeredPerm_val]
  unfold revLayeredVal
  have h1 := blockLeft_le S i.val
  have h2 := lt_blockRight S i.isLt
  have h3 := blockRight_le_d S i.isLt
  have hnat : blockLeft S i.val + blockRight d S i.val - 1 +
      ((d - blockRight d S i.val) + (i.val - blockLeft S i.val) + 1) = d + i.val := by omega
  have hreal : (((blockLeft S i.val + blockRight d S i.val - 1 : ℕ) : ℝ)) +
      (((d - blockRight d S i.val) + (i.val - blockLeft S i.val) : ℕ) : ℝ) + 1 =
      ((d + i.val : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Prefix deficit coordinate `u_k(a) = ∑_{i<k} a_i - k(k - 1)` for `a : Fin d → ℝ`. -/
def deficit {d : ℕ} (a : Fin d → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), a i) - ((k * (k - 1) : ℕ) : ℝ)

lemma deficit_zero {d : ℕ} (a : Fin d → ℝ) : deficit a 0 = 0 := by
  simp [deficit]

lemma deficit_succ {d : ℕ} (a : Fin d → ℝ) {k : ℕ} (hk : k < d) :
    deficit a (k + 1) - deficit a k = a ⟨k, hk⟩ - 2 * (k : ℝ) := by
  unfold deficit
  have hfil : Finset.univ.filter (fun i : Fin d => i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin d => i.val < k)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfil, Finset.sum_insert (by simp)]
  have hnat : (k + 1) * k = k * (k - 1) + 2 * k := by
    cases k with
    | zero => simp
    | succ r => simp only [Nat.add_sub_cancel]; ring
  have hreal : (((k + 1) * k : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) + 2 * (k : ℝ) := by
    exact_mod_cast hnat
  simp only [Nat.add_sub_cancel]
  linarith

lemma deficit_second_diff {d : ℕ} (a : Fin d → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    deficit a (k + 1) - 2 * deficit a k + deficit a (k - 1) =
      a ⟨k, hkd⟩ - a ⟨k - 1, by omega⟩ - 2 := by
  have h1 := deficit_succ a hkd
  have h2 := deficit_succ a (k := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at h2
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1]; simp
  rw [hcast] at h2
  linarith

lemma deficit_linear_comb {d : ℕ} (c₁ c₂ : ℝ) (hc : c₁ + c₂ = 1) (a b : Fin d → ℝ) (k : ℕ) :
    deficit (fun i => c₁ * a i + c₂ * b i) k = c₁ * deficit a k + c₂ * deficit b k := by
  unfold deficit
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination ((k * (k - 1) : ℕ) : ℝ) * hc

lemma deficit_blockVert {d : ℕ} (S : Finset ℕ) :
    ∀ k ≤ d,
      deficit (blockVert d S) k =
        if k < d then
          ((k - blockLeft S k : ℕ) : ℝ) * ((blockRight d S k - k : ℕ) : ℝ)
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro _; rw [deficit_zero]
    split_ifs with h
    · have : blockLeft S 0 = 0 := Nat.eq_zero_of_le_zero (blockLeft_le S 0)
      simp [this]
    · rfl
  | succ r ih =>
    intro hrd
    have hr : r < d := by omega
    have hstep := deficit_succ (blockVert d S) hr
    have hih := ih (by omega)
    simp only [hr, ↓reduceIte] at hih
    set l := blockLeft S r
    set u := blockRight d S r
    have hlr : l ≤ r := blockLeft_le S r
    have hru : r < u := lt_blockRight S hr
    have hud : u ≤ d := blockRight_le_d S hr
    have hbv : blockVert d S ⟨r, hr⟩ = (l : ℝ) + (u : ℝ) - 1 := by
      unfold blockVert
      have : 1 ≤ l + u := by omega
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
    have hcalc : deficit (blockVert d S) (r + 1) =
        ((r + 1 - l : ℕ) : ℝ) * ((u - (r + 1) : ℕ) : ℝ) := by
      have h1 : ((r - l : ℕ) : ℝ) = (r : ℝ) - (l : ℝ) := Nat.cast_sub hlr
      have h2 : ((u - r : ℕ) : ℝ) = (u : ℝ) - (r : ℝ) := Nat.cast_sub (le_of_lt hru)
      have h3 : ((r + 1 - l : ℕ) : ℝ) = (r : ℝ) + 1 - (l : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have h4 : ((u - (r + 1) : ℕ) : ℝ) = (u : ℝ) - (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
      rw [h3, h4]; rw [h1, h2] at hih; linarith
    rw [hcalc]
    split_ifs with hr1
    · by_cases hmem : r + 1 ∈ S
      · have hu : u = r + 1 := blockRight_pred_of_mem (by omega) hr1 hmem
        have hl : blockLeft S (r + 1) = r + 1 := blockLeft_of_mem hmem
        simp [hu, hl]
      · have hl : blockLeft S (r + 1) = l := blockLeft_step_not_mem (by omega) hmem
        have hu : blockRight d S (r + 1) = u := (blockRight_step_not_mem (by omega) hr1 hmem).symm
        rw [hl, hu]
    · have hu : u = d := by omega
      have : r + 1 = d := by omega
      simp [hu, this]

lemma blockVert_mem_chainPolytope {d : ℕ} (S : Finset ℕ) :
    blockVert d S ∈ chainPolytopeDilate d 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    unfold blockVert
    norm_cast
    by_cases hs : j.val < blockRight d S i.val
    · have ⟨hl, hr⟩ := block_eq_of_mem i.isLt j.isLt
        (le_trans (blockLeft_le S i.val) hij) hs
      rw [hl, hr]
    · have hrl := block_sep_of_lt i.isLt j.isLt (show blockRight d S i.val ≤ j.val by omega)
      have := blockLeft_le S i.val
      have := lt_blockRight S i.isLt
      have := blockLeft_le S j.val
      have := lt_blockRight S j.isLt
      omega
  · have hd := deficit_blockVert (d := d) S d (le_refl d)
    simp only [lt_irrefl, ↓reduceIte, deficit] at hd
    have hfil : Finset.univ.filter (fun i : Fin d => i.val < d) = Finset.univ := by
      ext i; simp
    rw [hfil] at hd
    simp only [one_mul]; linarith
  · intro k hk1 hkd
    have hk := deficit_blockVert (d := d) S k (le_of_lt hkd)
    simp only [hkd, ↓reduceIte, deficit] at hk
    have hnn : (0 : ℝ) ≤ ((k - blockLeft S k : ℕ) : ℝ) * ((blockRight d S k - k : ℕ) : ℝ) := by
      positivity
    simp only [one_mul]; linarith

lemma chainPolytope_convex (d m : ℕ) : Convex ℝ (chainPolytopeDilate d m) := by
  intro a ha b hb x y hx hy hxy
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left (ha.1 hij) hx)
      (mul_le_mul_of_nonneg_left (hb.1 hij) hy)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ha.2.1, hb.2.1]
    rw [← add_mul, hxy, one_mul]
  · intro k hk1 hkd
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc ((m * k * (k - 1) : ℕ) : ℝ)
        = (x + y) * ((m * k * (k - 1) : ℕ) : ℝ) := by rw [hxy, one_mul]
      _ = x * ((m * k * (k - 1) : ℕ) : ℝ) + y * ((m * k * (k - 1) : ℕ) : ℝ) := add_mul _ _ _
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ha.2.2 k hk1 hkd) hx)
          (mul_le_mul_of_nonneg_left (hb.2.2 k hk1 hkd) hy)

/-- Discrete minimum principle: a discretely concave sequence on `[l, r]` vanishing at the
    endpoints is everywhere nonnegative. -/
lemma discrete_concave_nonneg (g : ℕ → ℝ) {l r : ℕ} (_hlr : l ≤ r)
    (hgl : g l = 0) (hgr : g r = 0)
    (hconc : ∀ k, l < k → k < r → g (k - 1) + g (k + 1) ≤ 2 * g k) :
    ∀ k, l ≤ k → k ≤ r → 0 ≤ g k := by
  classical
  by_contra h
  push Not at h
  obtain ⟨k₀, hk₀l, hk₀r, hk₀neg⟩ := h
  have hne : (Finset.Icc l r).Nonempty := ⟨k₀, Finset.mem_Icc.2 ⟨hk₀l, hk₀r⟩⟩
  set m := (Finset.Icc l r).inf' hne g
  have hm_neg : m < 0 := lt_of_le_of_lt (Finset.inf'_le g (Finset.mem_Icc.2 ⟨hk₀l, hk₀r⟩)) hk₀neg
  have hmin_ne : ((Finset.Icc l r).filter (fun k => g k = m)).Nonempty := by
    obtain ⟨k₁, hk₁, hgk₁⟩ := Finset.exists_mem_eq_inf' hne g
    exact ⟨k₁, Finset.mem_filter.2 ⟨hk₁, hgk₁.symm⟩⟩
  set k := ((Finset.Icc l r).filter (fun k => g k = m)).min' hmin_ne
  have hk_mem := Finset.mem_filter.1 (Finset.min'_mem _ hmin_ne)
  have hk_icc := Finset.mem_Icc.1 hk_mem.1
  have hgk : g k = m := hk_mem.2
  have hkl : l < k := by
    rcases eq_or_lt_of_le (show l ≤ k from hk_icc.1) with heq | hlt
    · exfalso; rw [← heq, hgl] at hgk; linarith
    · exact hlt
  have hkr : k < r := by
    rcases eq_or_lt_of_le (show k ≤ r from hk_icc.2) with heq | hlt
    · exfalso; rw [heq, hgr] at hgk; linarith
    · exact hlt
  have hprev_ge : m ≤ g (k - 1) := Finset.inf'_le g (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hprev_ne : g (k - 1) ≠ m := by
    intro heq
    have hmem' : k - 1 ∈ (Finset.Icc l r).filter (fun t => g t = m) :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, heq⟩
    have : k ≤ k - 1 := Finset.min'_le _ (k - 1) hmem'
    omega
  have hprev_gt : m < g (k - 1) := lt_of_le_of_ne hprev_ge (Ne.symm hprev_ne)
  have hnext_ge : m ≤ g (k + 1) := Finset.inf'_le g (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hc := hconc k hkl hkr
  linarith

/-- Every point of `2 R_d` lies in the convex hull of the reverse-layered vertices `blockVert d S`. -/
lemma chainPolytope_subset_convexHull_blockVert (d : ℕ) :
    chainPolytopeDilate d 1 ⊆
      convexHull ℝ {v : Fin d → ℝ | ∃ S ⊆ Finset.Ioo 0 d, v = blockVert d S} := by
  classical
  set V : Set (Fin d → ℝ) := {v | ∃ S ⊆ Finset.Ioo 0 d, v = blockVert d S}
  have haux : ∀ n : ℕ, 1 ≤ d → ∀ a ∈ chainPolytopeDilate d 1,
      d - ((Finset.Ioo 0 d).filter fun k => deficit a k = 0).card ≤ n →
      a ∈ convexHull ℝ V := by
    intro n hd1
    induction n with
    | zero =>
      intro a ha hle
      exfalso
      have hsc := Finset.card_le_card
        (Finset.filter_subset (fun k => deficit a k = 0) (Finset.Ioo 0 d))
      rw [Nat.card_Ioo] at hsc; omega
    | succ n ih =>
      intro a ha hle
      set S := (Finset.Ioo 0 d).filter fun k => deficit a k = 0
      have hS : S ⊆ Finset.Ioo 0 d := Finset.filter_subset _ _
      set v := blockVert d S
      have hv_mem : v ∈ convexHull ℝ V := subset_convexHull ℝ V ⟨S, hS, rfl⟩
      have ha_d0 : deficit a d = 0 := by
        unfold deficit
        have hfil : Finset.univ.filter (fun i : Fin d => i.val < d) = Finset.univ := by
          ext i; simp
        rw [hfil, ha.2.1]; simp
      have ha_nn : ∀ k ≤ d, 0 ≤ deficit a k := by
        intro k hk
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [deficit_zero]
        · rcases eq_or_lt_of_le hk with rfl | hkd
          · rw [ha_d0]
          · unfold deficit; have := ha.2.2 k (by omega) hkd; simp only [one_mul] at this; linarith
      have hv_zero_S : ∀ k ∈ S, deficit v k = 0 := by
        intro k hk
        have hkd : k < d := (Finset.mem_Ioo.1 (hS hk)).2
        rw [deficit_blockVert S k (le_of_lt hkd)]
        simp [hkd, blockLeft_of_mem hk]
      have hdom : ∀ k ≤ d, deficit a k ≤ deficit v k := by
        intro k hk
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [deficit_zero, deficit_zero]
        · rcases eq_or_lt_of_le hk with rfl | hkd
          · rw [ha_d0, deficit_blockVert S k (le_refl k)]; simp
          · set l := blockLeft S k
            set r := blockRight d S k
            have hgl : deficit v l - deficit a l = 0 := by
              rcases Finset.mem_insert.1 (blockLeft_mem S k) with h0 | hs
              · have hl0 : l = 0 := h0; rw [hl0, deficit_zero, deficit_zero, sub_zero]
              · rw [hv_zero_S l hs, (Finset.mem_filter.1 hs).2, sub_zero]
            have hgr : deficit v r - deficit a r = 0 := by
              rcases Finset.mem_insert.1 (blockRight_mem S hkd) with hd | hs
              · have hrd : r = d := hd; rw [hrd, ha_d0, deficit_blockVert S d (le_refl d)]; simp
              · rw [hv_zero_S r hs, (Finset.mem_filter.1 hs).2, sub_zero]
            have hres := discrete_concave_nonneg (fun t => deficit v t - deficit a t)
              (le_of_lt (lt_of_le_of_lt (blockLeft_le S k) (lt_blockRight S hkd))) hgl hgr
              (fun t htl htr => by
                have htd : t < d := lt_of_lt_of_le htr (blockRight_le_d S hkd)
                have htnot : t ∉ S := fun hs => no_split_in_block hkd hs ⟨htl, htr⟩
                have hdv := deficit_second_diff v (by omega) htd
                have hda := deficit_second_diff a (by omega) htd
                have hveq : v ⟨t, htd⟩ = v ⟨t - 1, by omega⟩ := by
                  show blockVert d S ⟨t, htd⟩ = blockVert d S ⟨t - 1, by omega⟩
                  unfold blockVert
                  rw [blockLeft_step_not_mem (by omega) htnot,
                      blockRight_step_not_mem (by omega) htd htnot]
                have ham : a ⟨t - 1, by omega⟩ ≤ a ⟨t, htd⟩ := ha.1 (Fin.mk_le_mk.2 (by omega))
                linarith) k (blockLeft_le S k) (le_of_lt (lt_blockRight S hkd))
            linarith
      by_cases heq : a = v
      · rwa [heq]
      · set T := (Finset.Ioo 0 d).filter fun k => deficit a k < deficit v k
        have hT_ne : T.Nonempty := by
          by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
          apply heq; ext i
          have hdeq : ∀ k ≤ d, deficit a k = deficit v k := by
            intro k hk
            rcases eq_or_ne k 0 with rfl | hk0
            · rw [deficit_zero, deficit_zero]
            · rcases eq_or_lt_of_le hk with rfl | hkd
              · rw [ha_d0, deficit_blockVert S k (le_refl k)]; simp
              · have hnot : k ∉ T := by rw [hne]; simp
                have hle' := hdom k hk
                by_contra hne'
                exact hnot (Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨by omega, hkd⟩,
                  lt_of_le_of_ne hle' hne'⟩)
          have h1 := deficit_succ a i.isLt
          have h2 := deficit_succ v i.isLt
          rw [hdeq (i.val + 1) i.isLt, hdeq i.val (le_of_lt i.isLt)] at h1
          linarith
        have hT_pos : ∀ k ∈ T, 0 < deficit a k ∧ 0 < deficit v k - deficit a k := by
          intro k hk
          have hm := Finset.mem_filter.1 hk
          have hnotS : k ∉ S := by
            intro hs; rw [hv_zero_S k hs, (Finset.mem_filter.1 hs).2] at hm
            exact lt_irrefl _ hm.2
          have hne0 : deficit a k ≠ 0 := fun h0 => hnotS (Finset.mem_filter.2 ⟨hm.1, h0⟩)
          have hkd : k < d := (Finset.mem_Ioo.1 hm.1).2
          exact ⟨lt_of_le_of_ne (ha_nn k (le_of_lt hkd)) (Ne.symm hne0), sub_pos.2 hm.2⟩
        let ratio : ℕ → ℝ := fun k => deficit a k / (deficit v k - deficit a k)
        obtain ⟨kstar, hkstar, hkstar_min⟩ := Finset.exists_min_image T ratio hT_ne
        set θ := ratio kstar
        have hθ_pos : 0 < θ := div_pos (hT_pos kstar hkstar).1 (hT_pos kstar hkstar).2
        set a' : Fin d → ℝ := fun i => (1 + θ) * a i + (-θ) * v i
        have hdef_a' : ∀ k, deficit a' k = deficit a k - θ * (deficit v k - deficit a k) := fun k => by
          rw [deficit_linear_comb (1 + θ) (-θ) (by ring)]; ring
        have ha'_def_nn : ∀ k ≤ d, 0 ≤ deficit a' k := by
          intro k hk; rw [hdef_a' k]
          rcases eq_or_lt_of_le (hdom k hk) with he | hlt
          · have hnn := ha_nn k hk; rw [he]; ring_nf; rwa [← he]
          · have hkT : k ∈ T := by
              refine Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨?_, ?_⟩, hlt⟩
              · by_contra h0; push Not at h0
                have hk0 : k = 0 := by omega
                rw [hk0, deficit_zero, deficit_zero] at hlt; exact lt_irrefl _ hlt
              · by_contra hd'; push Not at hd'
                have hkd : k = d := by omega
                rw [hkd, ha_d0, deficit_blockVert S d (le_refl d)] at hlt
                simp at hlt
            have hle_r : θ ≤ ratio k := hkstar_min k hkT
            have hsub_pos := (hT_pos k hkT).2
            have := (le_div_iff₀ hsub_pos).1 hle_r
            linarith
        have ha'_def_S : ∀ k ∈ S, deficit a' k = 0 := by
          intro k hk; rw [hdef_a' k, hv_zero_S k hk, (Finset.mem_filter.1 hk).2]; ring
        have ha'_def_kstar : deficit a' kstar = 0 := by
          rw [hdef_a' kstar]; dsimp only [θ, ratio]
          have hne0 := ne_of_gt (hT_pos kstar hkstar).2
          field_simp [hne0]; ring
        have ha'_mem : a' ∈ chainPolytopeDilate d 1 := by
          have hv_ch := blockVert_mem_chainPolytope (d := d) S
          refine ⟨?_, ?_, ?_⟩
          · intro i j hij
            have hstep : ∀ t : ℕ, (ht : t + 1 < d) → a' ⟨t, by omega⟩ ≤ a' ⟨t + 1, ht⟩ := by
              intro t ht
              by_cases hmem : t + 1 ∈ S
              · have hsd := deficit_second_diff a' (k := t + 1) (by omega) ht
                rw [ha'_def_S (t + 1) hmem] at hsd
                have hnn1 := ha'_def_nn (t + 2) (by omega)
                have hnn2 := ha'_def_nn t (by omega)
                simp only [Nat.add_sub_cancel] at hsd; linarith
              · have hveq : v ⟨t + 1, ht⟩ = v ⟨t, by omega⟩ := by
                  show blockVert d S ⟨t + 1, ht⟩ = blockVert d S ⟨t, by omega⟩
                  unfold blockVert
                  have hl := blockLeft_step_not_mem (k := t + 1) (by omega) hmem
                  have hr := blockRight_step_not_mem (k := t + 1) (by omega) ht hmem
                  simp only [Nat.add_sub_cancel] at hl hr; rw [hl, hr]
                have ham : a ⟨t, by omega⟩ ≤ a ⟨t + 1, ht⟩ := ha.1 (Fin.mk_le_mk.2 (by omega))
                dsimp only [a']; rw [hveq]
                have : 0 ≤ (1 + θ) * (a ⟨t + 1, ht⟩ - a ⟨t, by omega⟩) :=
                  mul_nonneg (by linarith) (sub_nonneg.2 ham)
                linarith
            have hrec : ∀ s : ℕ, (hs : i.val + s < d) → a' i ≤ a' ⟨i.val + s, hs⟩ := by
              intro s; induction s with
              | zero => intro _; exact le_refl _
              | succ r ihr => intro hs; exact le_trans (ihr (by omega)) (hstep (i.val + r) hs)
            have := hrec (j.val - i.val) (by omega)
            have hfj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
            rwa [hfj] at this
          · dsimp only [a']
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha.2.1, hv_ch.2.1]
            ring
          · intro k hk1 hkd
            have := ha'_def_nn k (le_of_lt hkd)
            unfold deficit at this; simp only [one_mul]; linarith
        set S' := (Finset.Ioo 0 d).filter fun k => deficit a' k = 0
        have hS_ssub : S ⊂ S' := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun k hk => Finset.mem_filter.2 ⟨hS hk, ha'_def_S k hk⟩, fun heq => ?_⟩
          have hkS' : kstar ∈ S' :=
            Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hkstar).1, ha'_def_kstar⟩
          rw [← heq] at hkS'
          exact ne_of_gt (hT_pos kstar hkstar).1 (Finset.mem_filter.1 hkS').2
        have hcard_lt : S.card < S'.card := Finset.card_lt_card hS_ssub
        have ha'_hull : a' ∈ convexHull ℝ V := ih a' ha'_mem (show d - S'.card ≤ n by omega)
        have hcomb : a = (θ / (1 + θ)) • v + (1 / (1 + θ)) • a' := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a']
          have hne0 : 1 + θ ≠ 0 := by linarith
          field_simp [hne0]; ring
        rw [hcomb]
        exact (convex_convexHull ℝ V) hv_mem ha'_hull (by positivity) (by positivity)
          (by have hne0 : 1 + θ ≠ 0 := by linarith
              rw [← add_div, add_comm, div_self hne0])
  intro a ha
  rcases eq_or_ne d 0 with rfl | hd0
  · refine subset_convexHull ℝ V ⟨∅, by simp, ?_⟩; ext i; exact Fin.elim0 i
  · exact haux d (Nat.pos_of_ne_zero hd0) a ha (Nat.sub_le _ _)

/-- **Theorem 8 (`v2` `thm:lattice-map`):** For all `d ≥ 1` and `m ≥ 0`, `Ψ_{d,m}` is a bijection
    between `m P_d` and `2m R_d`, preserving `ℤ^d` with complete bounding boxes. -/
theorem theorem8_lattice_equiv (d : ℕ) (hd : 1 ≤ d) (m : ℕ) :
    Set.BijOn (latticeEquivMapDilate d m) (dilatedPermutahedron d m) (chainPolytopeDilate d m) ∧
    (∀ a : Fin d → ℤ,
      a ∈ permLatticePts d m ↔ (fun i => (a i : ℝ)) ∈ dilatedPermutahedron d m) ∧
    (∀ a : Fin d → ℤ,
      a ∈ chainLatticePts d m ↔ (fun i => (a i : ℝ)) ∈ chainPolytopeDilate d m) ∧
    (permLatticePts d m).card = (chainLatticePts d m).card := by
  classical
  have hbase_eq : latticeEquivMap d '' permutahedron132213 d = chainPolytopeDilate d 1 := by
    let ψ : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
      { toFun := latticeEquivMap d
        linear := -LinearMap.id
        map_vadd' := fun p v => by ext i; simp [latticeEquivMap]; ring }
    have hψ_img : latticeEquivMap d '' permutahedron132213 d =
        convexHull ℝ (latticeEquivMap d '' (permVec '' (av132213 d : Set (Equiv.Perm (Fin d))))) := by
      change ψ '' convexHull ℝ _ = _
      exact ψ.image_convexHull _
    have hverts : latticeEquivMap d '' (permVec '' (av132213 d : Set (Equiv.Perm (Fin d)))) =
        {v : Fin d → ℝ | ∃ S ⊆ Finset.Ioo 0 d, v = blockVert d S} := by
      ext v; constructor
      · rintro ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
        have hmem : π ∈ av132213 d := hπ
        refine ⟨splitSetOf π, splitSetOf_subset π, ?_⟩
        conv_lhs => rw [eq_revLayeredPerm_of_mem_av hmem]
        exact latticeEquivMap_revLayered (splitSetOf π)
      · rintro ⟨S, _, rfl⟩
        exact ⟨permVec (revLayeredPerm d S),
          ⟨revLayeredPerm d S, revLayeredPerm_mem_av S, rfl⟩,
          latticeEquivMap_revLayered S⟩
    rw [hψ_img, hverts]
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (chainPolytope_convex d 1)
      rintro v ⟨S, _, rfl⟩; exact blockVert_mem_chainPolytope S
    · exact chainPolytope_subset_convexHull_blockVert d
  have hinv_m : ∀ x : Fin d → ℝ,
      latticeEquivMapDilate d m (latticeEquivMapDilate d m x) = x := fun x => by
    ext i; simp [latticeEquivMapDilate]
  have himg_m : latticeEquivMapDilate d m '' dilatedPermutahedron d m = chainPolytopeDilate d m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · ext y; constructor
      · rintro ⟨_, ⟨x, _, rfl⟩, rfl⟩
        have hy : latticeEquivMapDilate d 0 ((fun z => ((0 : ℕ) : ℝ) • z) x) = 0 := by
          ext i; simp [latticeEquivMapDilate]
        rw [hy]; refine ⟨fun _ _ _ => le_refl 0, by simp, fun _ _ _ => by simp⟩
      · intro hy
        have h0 : y = 0 := by
          ext i
          have hnn : 0 ≤ y ⟨0, hd⟩ := by
            rcases eq_or_lt_of_le hd with rfl | hd2
            · have := hy.2.1; simp only [zero_mul, Nat.cast_zero] at this
              rw [show (∑ j : Fin 1, y j) = y ⟨0, hd⟩ from by simp] at this; linarith
            · have := hy.2.2 1 (le_refl 1) hd2
              have hfil : Finset.univ.filter (fun j : Fin d => j.val < 1) = {⟨0, hd⟩} := by
                ext j; simp [Fin.ext_iff]
              rw [hfil, Finset.sum_singleton] at this; simpa using this
          have hsum := hy.2.1; simp only [zero_mul, Nat.cast_zero] at hsum
          have hall : ∀ j : Fin d, 0 ≤ y j := fun j => le_trans hnn (hy.1 (Nat.zero_le j.val))
          exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hall j).1 hsum i (Finset.mem_univ i)
        refine ⟨0, ⟨permVec (revLayeredPerm d ∅),
          subset_convexHull ℝ _ ⟨revLayeredPerm d ∅, revLayeredPerm_mem_av ∅, rfl⟩, by simp⟩, ?_⟩
        rw [h0]; ext i; simp [latticeEquivMapDilate]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
      have hscale_comm : ∀ x : Fin d → ℝ,
          latticeEquivMapDilate d m ((m : ℝ) • x) = (m : ℝ) • latticeEquivMap d x := fun x => by
        ext i; simp [latticeEquivMapDilate, latticeEquivMap]; ring
      have hchain_scale : ((m : ℝ) • ·) '' chainPolytopeDilate d 1 = chainPolytopeDilate d m := by
        ext y; constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨fun i j hij => mul_le_mul_of_nonneg_left (ha.1 hij) (le_of_lt hm_pos), ?_, ?_⟩
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha.2.1]
            push_cast; ring
          · intro k hk1 hkd
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            have := mul_le_mul_of_nonneg_left (ha.2.2 k hk1 hkd) (le_of_lt hm_pos)
            push_cast at this ⊢; linarith
        · intro hy
          refine ⟨(m : ℝ)⁻¹ • y, ⟨?_, ?_, ?_⟩, by ext i; simp [ne_of_gt hm_pos]⟩
          · intro i j hij; exact mul_le_mul_of_nonneg_left (hy.1 hij) (inv_nonneg.2 (le_of_lt hm_pos))
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hy.2.1]
            have hne := ne_of_gt hm_pos; push_cast; field_simp [hne]
          · intro k hk1 hkd
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            have hbase := hy.2.2 k hk1 hkd
            push_cast at hbase ⊢
            rw [inv_mul_eq_div, le_div_iff₀' hm_pos]
            linarith
      rw [← hchain_scale, ← hbase_eq]
      ext y; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨latticeEquivMap d x, ⟨x, hx, rfl⟩, (hscale_comm x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨(m : ℝ) • x, ⟨x, hx, rfl⟩, hscale_comm x⟩
  have hbij : Set.BijOn (latticeEquivMapDilate d m) (dilatedPermutahedron d m)
      (chainPolytopeDilate d m) :=
    ⟨fun x hx => himg_m ▸ Set.mem_image_of_mem _ hx,
     fun x₁ _ x₂ _ h => by have := congrArg (latticeEquivMapDilate d m) h; rwa [hinv_m, hinv_m] at this,
     himg_m.superset⟩
  have hbox_perm : ∀ a : Fin d → ℤ,
      a ∈ permLatticePts d m ↔ (fun i => (a i : ℝ)) ∈ dilatedPermutahedron d m := by
    intro a; unfold permLatticePts; rw [Finset.mem_filter]
    refine ⟨And.right, fun ha => ⟨?_, ha⟩⟩
    rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
    obtain ⟨x, hx, hxa⟩ := ha
    have hxbox : ∀ j : Fin d, (1 : ℝ) ≤ x j ∧ x j ≤ (d : ℝ) := by
      have hsub : permutahedron132213 d ⊆ {z : Fin d → ℝ | ∀ j, (1 : ℝ) ≤ z j ∧ z j ≤ (d : ℝ)} := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨π, _, rfl⟩ j; unfold permVec
          exact ⟨by have : (0 : ℝ) ≤ ((π j).val : ℝ) := Nat.cast_nonneg _; linarith,
                 by exact_mod_cast Nat.succ_le_of_lt (π j).isLt⟩
        · intro z₁ hz₁ z₂ hz₂ u v hu hv huv j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact ⟨by nlinarith [(hz₁ j).1, (hz₂ j).1], by nlinarith [(hz₁ j).2, (hz₂ j).2]⟩
      exact hsub hx
    have hval : (a i : ℝ) = (m : ℝ) * x i := (congrFun hxa i).symm
    constructor
    · exact_mod_cast (show (m : ℝ) ≤ (a i : ℝ) by rw [hval]; nlinarith [(hxbox i).1])
    · exact_mod_cast (show (a i : ℝ) ≤ ((m * d : ℕ) : ℝ) by
        rw [hval, Nat.cast_mul]; nlinarith [(hxbox i).2])
  have hbox_chain : ∀ a : Fin d → ℤ,
      a ∈ chainLatticePts d m ↔ (fun i => (a i : ℝ)) ∈ chainPolytopeDilate d m := by
    intro a; unfold chainLatticePts; rw [Finset.mem_filter]
    refine ⟨And.right, fun ha => ⟨?_, ha⟩⟩
    rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
    have h0 : (0 : ℝ) ≤ (a ⟨0, hd⟩ : ℝ) := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · have := ha.2.1; simp at this
        change (0 : ℝ) ≤ (a 0 : ℝ); rw [this]; simp
      · have := ha.2.2 1 (le_refl 1) hd2
        have hfil : Finset.univ.filter (fun j : Fin d => j.val < 1) = {⟨0, hd⟩} := by
          ext j; simp [Fin.ext_iff]
        rw [hfil, Finset.sum_singleton] at this; simpa using this
    have hhi : (a ⟨d - 1, by omega⟩ : ℝ) ≤ ((2 * m * (d - 1) : ℕ) : ℝ) := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · have := ha.2.1; simp at this
        change (a 0 : ℝ) ≤ ((2 * m * 0 : ℕ) : ℝ); rw [this]; simp
      · have htot := ha.2.1
        have hprev := ha.2.2 (d - 1) (by omega) (by omega)
        have hspl : Finset.univ = insert (⟨d - 1, by omega⟩ : Fin d)
            (Finset.univ.filter (fun j : Fin d => j.val < d - 1)) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            Fin.ext_iff]
          exact iff_of_true trivial (by have := j.isLt; omega)
        rw [hspl, Finset.sum_insert (by simp)] at htot
        have hnat : m * d * (d - 1) = m * (d - 1) * (d - 1 - 1) + 2 * m * (d - 1) := by
          rcases d with _ | _ | r
          · omega
          · omega
          · simp only [Nat.add_sub_cancel]; ring
        have hreal : ((m * d * (d - 1) : ℕ) : ℝ) =
            ((m * (d - 1) * (d - 1 - 1) : ℕ) : ℝ) + ((2 * m * (d - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
    have hle1 : (0 : ℝ) ≤ (a i : ℝ) := le_trans h0 (ha.1 (Nat.zero_le i.val))
    have hle2 : (a i : ℝ) ≤ ((2 * m * (d - 1) : ℕ) : ℝ) :=
      le_trans (ha.1 (Nat.le_sub_one_of_lt i.isLt)) hhi
    exact ⟨by exact_mod_cast hle1, by exact_mod_cast hle2⟩
  refine ⟨hbij, hbox_perm, hbox_chain, ?_⟩
  let fZ : (Fin d → ℤ) → (Fin d → ℤ) := fun a i => (m : ℤ) * ((d + i.val : ℕ) : ℤ) - a i
  have hfZ_cast : ∀ a : Fin d → ℤ,
      (fun i => (fZ a i : ℝ)) = latticeEquivMapDilate d m (fun i => (a i : ℝ)) := fun a => by
    ext i; simp [fZ, latticeEquivMapDilate]
  have hfZ_inv : ∀ a : Fin d → ℤ, fZ (fZ a) = a := fun a => by ext i; simp [fZ]
  refine Finset.card_bij (fun a _ => fZ a) ?_ ?_ ?_
  · intro a ha
    rw [hbox_chain, hfZ_cast]
    exact hbij.mapsTo ((hbox_perm a).1 ha)
  · intro a₁ _ a₂ _ h; have := congrArg fZ h; rwa [hfZ_inv, hfZ_inv] at this
  · intro b hb
    refine ⟨fZ b, ?_, hfZ_inv b⟩
    rw [hbox_perm]
    obtain ⟨x, hx, hxb⟩ := hbij.surjOn ((hbox_chain b).1 hb)
    have hxeq : (fun i => (fZ b i : ℝ)) = x := by
      rw [hfZ_cast, ← hxb, hinv_m]
    rwa [hxeq]

/-! ### 3. Cycle Decomposition & Lemma 12 (`d!⁻¹ · connectedPermSum d = KPoly d`) -/

/-- Generic full cycle orbit (including 1-cycles) of `x : α` under `σ : Equiv.Perm α`. -/
noncomputable def cycleSupport {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) : Finset α :=
  open Classical in
  Finset.univ.filter fun y => σ.SameCycle x y

/-- Generic set of all cycles of `σ : Equiv.Perm α`. -/
noncomputable def allCycles {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : Finset (Finset α) :=
  Finset.univ.image (cycleSupport σ)

lemma allCycles_eq_permCycles {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    allCycles σ = permCycles σ := by
  classical
  ext c; simp only [allCycles, permCycles, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ => ⟨i, ?_⟩, fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩
  · rw [← hi]; ext j; simp [cycleSupport, permCycleOf]
  · rw [← hi]; ext j; simp [cycleSupport, permCycleOf]

lemma mem_cycleSupport_self {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) : x ∈ cycleSupport σ x := by
  classical simp [cycleSupport, Equiv.Perm.SameCycle.refl]

lemma cycleSupport_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {x y : α} (hy : y ∈ cycleSupport σ x) :
    cycleSupport σ y = cycleSupport σ x := by
  classical
  simp only [cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  ext z; simp only [cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hz => hy.trans hz, fun hz => hy.symm.trans hz⟩

lemma allCycles_nonempty_mem {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {c : Finset α} (hc : c ∈ allCycles σ) : c.Nonempty := by
  rcases Finset.mem_image.1 hc with ⟨x, _, rfl⟩
  exact ⟨x, mem_cycleSupport_self σ x⟩

lemma allCycles_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {c₁ c₂ : Finset α}
    (h₁ : c₁ ∈ allCycles σ) (h₂ : c₂ ∈ allCycles σ) (hne : c₁ ≠ c₂) : Disjoint c₁ c₂ := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases Finset.mem_image.1 h₁ with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.1 h₂ with ⟨x₂, _, rfl⟩
  exact hne ((cycleSupport_eq_of_mem hz₁).symm.trans (cycleSupport_eq_of_mem hz₂))

lemma allCycles_biUnion {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (allCycles σ).biUnion id = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨cycleSupport σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x), mem_cycleSupport_self σ x⟩

lemma allCycles_sum_card {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    ∑ c ∈ allCycles σ, c.card = Fintype.card α := by
  have h := Finset.card_biUnion (s := allCycles σ) (t := id)
    (fun c₁ h₁ c₂ h₂ hne => allCycles_disjoint h₁ h₂ hne)
  rw [allCycles_biUnion, Finset.card_univ] at h
  exact h.symm

lemma allCycles_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    allCycles (Equiv.permCongr e σ) = (allCycles σ).image (Finset.image e) := by
  classical
  let me : Equiv.Perm α ≃* Equiv.Perm β :=
    { toEquiv := Equiv.permCongr e
      map_mul' := fun a b => by ext y; simp [Equiv.permCongr_apply] }
  have hsup : ∀ x : α, cycleSupport (Equiv.permCongr e σ) (e x) = (cycleSupport σ x).image e := by
    intro x; ext y
    simp only [cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨e.symm y, ⟨k, ?_⟩, e.apply_symm_apply y⟩
      have hpow : (Equiv.permCongr e σ) ^ k = Equiv.permCongr e (σ ^ k) := (map_zpow me σ k).symm
      rw [hpow] at hk
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hk
      rw [← hk, Equiv.symm_apply_apply]
    · rintro ⟨z, ⟨k, hk⟩, rfl⟩
      refine ⟨k, ?_⟩
      have hpow : (Equiv.permCongr e σ) ^ k = Equiv.permCongr e (σ ^ k) := (map_zpow me σ k).symm
      rw [hpow]; simp [Equiv.permCongr_apply, hk]
  ext c; simp only [allCycles, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨cycleSupport σ (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
    rw [← hsup (e.symm y), e.apply_symm_apply]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, hsup x⟩

lemma sameCycle_iff_exists_iterate {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) (x y : α) :
    σ.SameCycle x y ↔ ∃ k : ℕ, σ^[k] x = y := by
  constructor
  · rintro ⟨k, rfl⟩
    have ho : 0 < orderOf σ := orderOf_pos σ
    have hoz : (0 : ℤ) < (orderOf σ : ℤ) := Nat.cast_pos.2 ho
    set r : ℤ := k % (orderOf σ : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg k (ne_of_gt hoz)
    refine ⟨r.toNat, ?_⟩
    rw [← Equiv.Perm.coe_pow]
    have hpow : (σ ^ r.toNat : Equiv.Perm α) = σ ^ k := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hr_nn]
      have hdiv := Int.emod_add_mul_ediv k (orderOf σ : ℤ)
      calc σ ^ r = σ ^ r * ((σ ^ (orderOf σ : ℕ)) ^ (k / (orderOf σ : ℤ))) := by
              rw [pow_orderOf_eq_one, one_zpow, mul_one]
        _ = σ ^ (r + (orderOf σ : ℤ) * (k / (orderOf σ : ℤ))) := by
              rw [zpow_add, ← zpow_natCast, zpow_mul]
        _ = σ ^ k := by rw [hdiv]
    rw [hpow]
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

lemma cycleSupport_eq_image_minimalPeriod {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    cycleSupport σ x =
      (Finset.range (Function.minimalPeriod σ x)).image (fun t => σ^[t] x) := by
  classical
  have hper : x ∈ Function.periodicPts σ :=
    ⟨orderOf σ, orderOf_pos σ, by
      show σ^[orderOf σ] x = x
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]⟩
  have hs_pos : 0 < Function.minimalPeriod σ x := Function.minimalPeriod_pos_of_mem_periodicPts hper
  ext y
  simp only [cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, sameCycle_iff_exists_iterate]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k % Function.minimalPeriod σ x, Nat.mod_lt k hs_pos,
      Function.iterate_mod_minimalPeriod_eq⟩
  · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩

lemma iterate_injOn_range_minimalPeriod {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) (x : α) :
    Set.InjOn (fun t : ℕ => σ^[t] x) (Finset.range (Function.minimalPeriod σ x)) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exfalso
    have hdiff : σ^[a] (σ^[b - a] x) = σ^[a] x := by
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hab.symm
    have hpt : Function.IsPeriodicPt σ (b - a) x := σ.injective.iterate a hdiff
    have := hpt.minimalPeriod_le (by omega); omega
  · exact heq
  · exfalso
    have hdiff : σ^[b] (σ^[a - b] x) = σ^[b] x := by
      rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hab
    have hpt : Function.IsPeriodicPt σ (a - b) x := σ.injective.iterate b hdiff
    have := hpt.minimalPeriod_le (by omega); omega

lemma card_cycleSupport_eq_minimalPeriod {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    (cycleSupport σ x).card = Function.minimalPeriod σ x := by
  rw [cycleSupport_eq_image_minimalPeriod,
      Finset.card_image_of_injOn (iterate_injOn_range_minimalPeriod σ x), Finset.card_range]

/-- Assemble a permutation from a cyclic `s`-embedding `e` and a permutation `τ` on its complement. -/
noncomputable def mkCyclePerm {α : Type*} {s : ℕ} (hs : 0 < s) (e : Fin s ↪ α)
    (τ : Equiv.Perm {y : α // y ∉ Set.range e}) : Equiv.Perm α :=
  open Classical in
  { toFun := fun y =>
      if h : ∃ i : Fin s, e i = y then
        e ⟨((Classical.choose h).val + 1) % s, Nat.mod_lt _ hs⟩
      else (τ ⟨y, by simpa [Set.mem_range] using h⟩).val
    invFun := fun y =>
      if h : ∃ i : Fin s, e i = y then
        e ⟨((Classical.choose h).val + s - 1) % s, Nat.mod_lt _ hs⟩
      else (τ.symm ⟨y, by simpa [Set.mem_range] using h⟩).val
    left_inv := fun y => by
      dsimp only
      by_cases h : ∃ i : Fin s, e i = y
      · rw [dite_eq_left h]
        set i := Classical.choose h
        have hi : e i = y := Classical.choose_spec h
        have h' : ∃ j : Fin s, e j = e ⟨(i.val + 1) % s, Nat.mod_lt _ hs⟩ := ⟨_, rfl⟩
        rw [dite_eq_left h']
        have hj : (Classical.choose h').val = (i.val + 1) % s :=
          congrArg Fin.val (e.injective (Classical.choose_spec h'))
        rw [← hi]; congr 1; apply Fin.ext; dsimp only; rw [hj]
        have hilt : i.val < s := i.isLt
        rcases eq_or_lt_of_le (show i.val + 1 ≤ s by omega) with heq | hlt
        · rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + s - 1 = i.val + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
      · rw [dite_eq_right h]
        have hnot : ¬ ∃ i : Fin s, e i = (τ ⟨y, by simpa [Set.mem_range] using h⟩).val :=
          by simpa [Set.mem_range] using (τ ⟨y, by simpa [Set.mem_range] using h⟩).property
        rw [dite_eq_right hnot]
        exact congrArg Subtype.val (τ.symm_apply_apply _)
    right_inv := fun y => by
      dsimp only
      by_cases h : ∃ i : Fin s, e i = y
      · rw [dite_eq_left h]
        set i := Classical.choose h
        have hi : e i = y := Classical.choose_spec h
        have h' : ∃ j : Fin s, e j = e ⟨(i.val + s - 1) % s, Nat.mod_lt _ hs⟩ := ⟨_, rfl⟩
        rw [dite_eq_left h']
        have hj : (Classical.choose h').val = (i.val + s - 1) % s :=
          congrArg Fin.val (e.injective (Classical.choose_spec h'))
        rw [← hi]; congr 1; apply Fin.ext; dsimp only; rw [hj]
        have hilt : i.val < s := i.isLt
        rcases eq_or_ne i.val 0 with h0 | hne0
        · rw [h0, zero_add, show (s - 1) % s = s - 1 from Nat.mod_eq_of_lt (by omega),
              show s - 1 + 1 = s by omega, Nat.mod_self]
        · rw [show i.val + s - 1 = (i.val - 1) + s by omega, Nat.add_mod_right,
              show (i.val - 1) % s = i.val - 1 from Nat.mod_eq_of_lt (by omega),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hilt]
      · rw [dite_eq_right h]
        have hnot : ¬ ∃ i : Fin s, e i = (τ.symm ⟨y, by simpa [Set.mem_range] using h⟩).val :=
          by simpa [Set.mem_range] using (τ.symm ⟨y, by simpa [Set.mem_range] using h⟩).property
        rw [dite_eq_right hnot]
        exact congrArg Subtype.val (τ.apply_symm_apply _) }

lemma mkCyclePerm_apply_emb {α : Type*} {s : ℕ} (hs : 0 < s) (e : Fin s ↪ α)
    (τ : Equiv.Perm {y : α // y ∉ Set.range e}) (i : Fin s) :
    mkCyclePerm hs e τ (e i) = e ⟨(i.val + 1) % s, Nat.mod_lt _ hs⟩ := by
  classical
  change (if h : ∃ j : Fin s, e j = e i then _ else _) = _
  have h : ∃ j : Fin s, e j = e i := ⟨i, rfl⟩
  rw [dite_eq_left h]
  congr 1; apply Fin.ext; dsimp only
  rw [congrArg Fin.val (e.injective (Classical.choose_spec h))]

lemma mkCyclePerm_apply_compl {α : Type*} {s : ℕ} (hs : 0 < s) (e : Fin s ↪ α)
    (τ : Equiv.Perm {y : α // y ∉ Set.range e}) {y : α} (hy : y ∉ Set.range e) :
    mkCyclePerm hs e τ y = (τ ⟨y, hy⟩).val := by
  classical
  change (if h : ∃ j : Fin s, e j = y then _ else _) = _
  have h : ¬ ∃ j : Fin s, e j = y := by simpa [Set.mem_range] using hy
  simp only [h, ↓reduceDIte]

lemma mkCyclePerm_iterate_emb {α : Type*} {s : ℕ} (hs : 0 < s) (e : Fin s ↪ α)
    (τ : Equiv.Perm {y : α // y ∉ Set.range e}) (t : ℕ) :
    (mkCyclePerm hs e τ)^[t] (e ⟨0, hs⟩) = e ⟨t % s, Nat.mod_lt _ hs⟩ := by
  induction t with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, mkCyclePerm_apply_emb]
    congr 1; apply Fin.ext; dsimp
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma mkCyclePerm_iterate_compl {α : Type*} {s : ℕ} (hs : 0 < s) (e : Fin s ↪ α)
    (τ : Equiv.Perm {y : α // y ∉ Set.range e}) (t : ℕ) (y : {y : α // y ∉ Set.range e}) :
    (mkCyclePerm hs e τ)^[t] y.val = ((τ^[t]) y).val := by
  induction t with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, mkCyclePerm_apply_compl hs e τ ((τ^[r]) y).property,
        Subtype.eta, Function.iterate_succ_apply' (f := τ) r y]

lemma mkCyclePerm_allCycles {α : Type*} [Fintype α] [DecidableEq α] {s : ℕ} (hs : 0 < s)
    (e : Fin s ↪ α) (τ : Equiv.Perm {y : α // y ∉ Set.range e}) :
    allCycles (mkCyclePerm hs e τ) =
      insert (Finset.univ.image e) ((allCycles τ).image (Finset.image Subtype.val)) ∧
    Finset.univ.image e ∉ (allCycles τ).image (Finset.image Subtype.val) := by
  classical
  have hc0 : cycleSupport (mkCyclePerm hs e τ) (e ⟨0, hs⟩) = Finset.univ.image e := by
    ext y; simp only [cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, sameCycle_iff_exists_iterate, mkCyclePerm_iterate_emb]
    exact ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩, fun ⟨i, hi⟩ => ⟨i.val, by simpa [Nat.mod_eq_of_lt i.isLt] using hi⟩⟩
  have hce : ∀ i : Fin s, cycleSupport (mkCyclePerm hs e τ) (e i) = Finset.univ.image e := fun i =>
    (cycleSupport_eq_of_mem (by rw [hc0]; exact Finset.mem_image_of_mem e (Finset.mem_univ i))).trans hc0
  have hcc : ∀ y : {y : α // y ∉ Set.range e},
      cycleSupport (mkCyclePerm hs e τ) y.val = (cycleSupport τ y).image Subtype.val := by
    intro y; ext z
    simp only [cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      sameCycle_iff_exists_iterate, mkCyclePerm_iterate_compl]
    exact ⟨fun ⟨t, ht⟩ => ⟨τ^[t] y, ⟨t, rfl⟩, ht⟩, fun ⟨w, ⟨t, ht⟩, hw⟩ => ⟨t, by rw [ht, hw]⟩⟩
  constructor
  · ext c; simp only [allCycles, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hz : z ∈ Set.range e
      · rcases hz with ⟨i, rfl⟩; exact Or.inl (hce i)
      · exact Or.inr ⟨cycleSupport τ ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, (hcc ⟨z, hz⟩).symm⟩
    · rintro (rfl | ⟨_, ⟨y, rfl⟩, rfl⟩)
      · exact ⟨e ⟨0, hs⟩, hc0⟩
      · exact ⟨y.val, hcc y⟩
  · intro hmem
    rcases Finset.mem_image.1 hmem with ⟨c, _, hc⟩
    have h0 : e ⟨0, hs⟩ ∈ c.image Subtype.val := by rw [hc]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases Finset.mem_image.1 h0 with ⟨y, _, hy⟩
    exact y.property ⟨⟨0, hs⟩, hy.symm⟩

/-- Polynomial `G_{h,m}(T) = ∑_{σ ∈ S_{hm}, h ∣ all cycle lengths} T^{r(σ)} ∈ ℚ[T]`. -/
noncomputable def hDivCyclePoly (h m : ℕ) : Polynomial ℚ :=
  open Classical in
  ∑ σ : Equiv.Perm (Fin (h * m)),
    if ∀ c ∈ allCycles σ, h ∣ c.card then Polynomial.X ^ (allCycles σ).card else 0

/-- Normalized cycle polynomial `H_{h,m}(T) = G_{h,m}(T) / (h m)! ∈ ℚ[T]`. -/
noncomputable def HDivNorm (h m : ℕ) : Polynomial ℚ :=
  Polynomial.C (((h * m).factorial : ℚ)⁻¹) * hDivCyclePoly h m

lemma hDivCyclePoly_zero (h : ℕ) : hDivCyclePoly h 0 = 1 := by
  classical
  unfold hDivCyclePoly
  have hempty : ∀ σ : Equiv.Perm (Fin (h * 0)), allCycles σ = ∅ := fun σ => by
    ext c; simp only [allCycles, Finset.mem_image, Finset.notMem_empty, iff_false, not_exists]
    intro x; exact Fin.elim0 (x.cast (mul_zero h))
  rw [Finset.sum_eq_single 1]
  · simp [hempty 1]
  · intro σ _ hne; exfalso; apply hne; ext x; exact Fin.elim0 (x.cast (mul_zero h))
  · intro hnot; exact absurd (Finset.mem_univ 1) hnot

lemma HDivNorm_zero (h : ℕ) : HDivNorm h 0 = 1 := by
  simp [HDivNorm, hDivCyclePoly_zero]

private lemma hDivCyclePoly_decomp {h m : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m) :
    hDivCyclePoly h m =
      ∑ k ∈ (Finset.Icc 1 m).attach,
        ∑ e : {e : Fin (h * k.val) ↪ Fin (h * m) //
            e ⟨0, by have := (Finset.mem_Icc.1 k.prop).1; positivity⟩ = ⟨0, by positivity⟩},
          ∑ τ : Equiv.Perm {y : Fin (h * m) // y ∉ Set.range e.val},
            if ∀ c ∈ allCycles τ, h ∣ c.card then
              (Polynomial.X : Polynomial ℚ) ^ ((allCycles τ).card + 1)
            else 0 := by
  classical
  set n := h * m
  have hn_pos : 0 < n := by positivity
  let x₀ : Fin n := ⟨0, hn_pos⟩
  let P_good : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ∀ c ∈ allCycles σ, h ∣ c.card
  let fiberK : Finset.Icc 1 m → Finset (Equiv.Perm (Fin n)) := fun k =>
    P_good.filter fun σ => (cycleSupport σ x₀).card = h * k.val
  have hpartK : P_good = (Finset.Icc 1 m).attach.biUnion fiberK := by
    ext σ; simp only [fiberK, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_filter]
    constructor
    · intro hσ
      have hcs_mem : cycleSupport σ x₀ ∈ allCycles σ :=
        Finset.mem_image_of_mem _ (Finset.mem_univ x₀)
      have hdvd : h ∣ (cycleSupport σ x₀).card := (Finset.mem_filter.1 hσ).2 _ hcs_mem
      have hpos : 0 < (cycleSupport σ x₀).card := Finset.card_pos.2 ⟨x₀, mem_cycleSupport_self σ x₀⟩
      have hle : (cycleSupport σ x₀).card ≤ n :=
        le_trans (Finset.card_le_univ _) (by simp)
      let k := (cycleSupport σ x₀).card / h
      have hsk : h * k = (cycleSupport σ x₀).card := Nat.mul_div_cancel' hdvd
      have hk_mem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := Nat.lt_one_iff.1 h0
        rw [hk0, mul_zero] at hsk; omega,
        Nat.le_of_mul_le_mul_left (by omega : h * k ≤ h * m) (by omega)⟩
      exact ⟨⟨k, hk_mem⟩, hσ, hsk.symm⟩
    · rintro ⟨_, hσ, _⟩; exact hσ
  have hdisjK : Set.PairwiseDisjoint (↑(Finset.Icc 1 m).attach : Set (Finset.Icc 1 m)) fiberK := by
    intro k₁ _ k₂ _ hne
    change Disjoint (fiberK k₁) (fiberK k₂)
    rw [Finset.disjoint_left]; intro σ h₁ h₂
    have e1 := (Finset.mem_filter.1 h₁).2
    have e2 := (Finset.mem_filter.1 h₂).2
    exact hne (Subtype.ext (Nat.eq_of_mul_eq_mul_left (by omega) (e1.symm.trans e2)))
  unfold hDivCyclePoly
  rw [← Finset.sum_filter, show (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      ∀ c ∈ allCycles σ, h ∣ c.card) = P_good from rfl, hpartK, Finset.sum_biUnion hdisjK]
  refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
  have hhk_pos : 0 < h * k := by positivity
  let fiberE : {e : Fin (h * k) ↪ Fin n // e ⟨0, hhk_pos⟩ = x₀} → Finset (Equiv.Perm (Fin n)) :=
    fun e => (Finset.univ.filter fun τ : Equiv.Perm {y : Fin n // y ∉ Set.range e.val} =>
      ∀ c ∈ allCycles τ, h ∣ c.card).image (mkCyclePerm hhk_pos e.val)
  have hpartE : fiberK ⟨k, hk⟩ = Finset.univ.biUnion fiberE := by
    ext σ; simp only [fiberK, fiberE, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_filter, P_good]
    constructor
    · rintro ⟨hσ, hcard⟩
      have hmin : Function.minimalPeriod σ x₀ = h * k :=
        (card_cycleSupport_eq_minimalPeriod σ x₀).symm.trans hcard
      let e : Fin (h * k) ↪ Fin n :=
        ⟨fun i => σ^[i.val] x₀, fun i j hij => Fin.ext (iterate_injOn_range_minimalPeriod σ x₀
          (Finset.mem_range.2 (hmin.symm ▸ i.isLt)) (Finset.mem_range.2 (hmin.symm ▸ j.isLt)) hij)⟩
      have hrange_e : ∀ y : Fin n, y ∈ Set.range e ↔ y ∈ cycleSupport σ x₀ := by
        intro y; rw [cycleSupport_eq_image_minimalPeriod, hmin]
        simp only [Set.mem_range, Finset.mem_image, Finset.mem_range, e]
        exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨t, ht, hy⟩ => ⟨⟨t, ht⟩, hy⟩⟩
      have hinv1 : ∀ y : Fin n, y ∉ Set.range e → σ y ∉ Set.range e := fun y hy hsy =>
        hy ((hrange_e y).2 (by
          have hsc := (hrange_e (σ y)).1 hsy
          simp only [cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hsc ⊢
          exact hsc.trans ⟨-1, by simp⟩))
      have hinv2 : ∀ y : Fin n, y ∉ Set.range e → σ.symm y ∉ Set.range e := fun y hy hsy =>
        hy ((hrange_e y).2 (by
          have hsc := (hrange_e (σ.symm y)).1 hsy
          simp only [cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hsc ⊢
          exact hsc.trans ⟨1, by simp⟩))
      let τ : Equiv.Perm {y : Fin n // y ∉ Set.range e} :=
        { toFun := fun y => ⟨σ y.val, hinv1 y.val y.property⟩
          invFun := fun y => ⟨σ.symm y.val, hinv2 y.val y.property⟩
          left_inv := fun y => Subtype.ext (σ.symm_apply_apply y.val)
          right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.val) }
      have heq_σ : mkCyclePerm hhk_pos e τ = σ := Equiv.ext fun y => by
        by_cases hy : y ∈ Set.range e
        · rcases hy with ⟨i, rfl⟩
          rw [mkCyclePerm_apply_emb]
          show σ^[(i.val + 1) % (h * k)] x₀ = σ (σ^[i.val] x₀)
          have hm' : (i.val + 1) % (h * k) = (i.val + 1) % Function.minimalPeriod σ x₀ :=
            congrArg ((i.val + 1) % ·) hmin.symm
          rw [hm', Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
        · rw [mkCyclePerm_apply_compl hhk_pos e τ hy]; rfl
      refine ⟨⟨e, rfl⟩, τ, fun c hc => ?_, heq_σ⟩
      have hmem_im : c.image Subtype.val ∈ allCycles σ := by
        rw [← heq_σ, (mkCyclePerm_allCycles hhk_pos e τ).1]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc)
      rw [← Finset.card_image_of_injective c Subtype.val_injective]
      exact hσ _ hmem_im
    · rintro ⟨⟨e, he0⟩, τ, hτ, rfl⟩
      have hcyc := (mkCyclePerm_allCycles hhk_pos e τ).1
      refine ⟨fun c hc => ?_, ?_⟩
      · rw [hcyc, Finset.mem_insert] at hc
        rcases hc with rfl | hmem
        · rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
          exact dvd_mul_right h k
        · rcases Finset.mem_image.1 hmem with ⟨c', hc', rfl⟩
          rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hτ c' hc'
      · have hcs : cycleSupport (mkCyclePerm hhk_pos e τ) x₀ = Finset.univ.image e := by
          rw [← he0]; ext y
          simp only [cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, sameCycle_iff_exists_iterate, mkCyclePerm_iterate_emb]
          exact ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩,
            fun ⟨i, hi⟩ => ⟨i.val, (congrArg e (Fin.ext (Nat.mod_eq_of_lt i.isLt))).trans hi⟩⟩
        rw [hcs, Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  have hdisjE : Set.PairwiseDisjoint (↑(Finset.univ : Finset
      {e : Fin (h * k) ↪ Fin n // e ⟨0, hhk_pos⟩ = x₀})) fiberE := by
    intro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ hne
    change Disjoint (fiberE ⟨e₁, he₁⟩) (fiberE ⟨e₂, he₂⟩)
    rw [Finset.disjoint_left]; intro σ h₁ h₂
    rcases Finset.mem_image.1 h₁ with ⟨τ₁, _, rfl⟩
    rcases Finset.mem_image.1 h₂ with ⟨τ₂, _, heq⟩
    apply hne; apply Subtype.ext; apply Function.Embedding.ext; intro i
    have hi1 : (mkCyclePerm hhk_pos e₁ τ₁)^[i.val] x₀ = e₁ i := by
      rw [← he₁, mkCyclePerm_iterate_emb]; exact congrArg e₁ (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    have hi2 : (mkCyclePerm hhk_pos e₂ τ₂)^[i.val] x₀ = e₂ i := by
      rw [← he₂, mkCyclePerm_iterate_emb]; exact congrArg e₂ (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    exact hi1.symm.trans (congrFun (congrArg (fun (π : Equiv.Perm (Fin n)) =>
      (π : Fin n → Fin n)^[i.val]) heq.symm) x₀) |>.trans hi2
  rw [hpartE, Finset.sum_biUnion hdisjE]
  refine Finset.sum_congr rfl fun ⟨e, _⟩ _ => ?_
  have hinj : Function.Injective (mkCyclePerm hhk_pos e) := fun τ₁ τ₂ heq =>
    Equiv.ext fun y => Subtype.ext (by
      have h1 := mkCyclePerm_apply_compl hhk_pos e τ₁ y.property
      have h2 := mkCyclePerm_apply_compl hhk_pos e τ₂ y.property
      rw [Subtype.eta] at h1 h2
      exact h1.symm.trans (congrFun (congrArg DFunLike.coe heq) y.val) |>.trans h2)
  rw [Finset.sum_image (fun _ _ _ _ h' => hinj h'), Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  obtain ⟨hset, hnot⟩ := mkCyclePerm_allCycles hhk_pos e τ
  rw [hset, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Finset.image_injective Subtype.val_injective)]

/-- Sum recurrence `h m H_{h,m}(T) = T ∑_{j=0}^{m-1} H_{h,j}(T)` (`h ≥ 1, m ≥ 1`). -/
lemma HDivNorm_sum_rec {h m : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m) :
    Polynomial.C ((h * m : ℕ) : ℚ) * HDivNorm h m =
      Polynomial.X * ∑ j ∈ Finset.range m, HDivNorm h j := by
  classical
  set n := h * m
  have hn_pos : 0 < n := by positivity
  let x₀ : Fin n := ⟨0, hn_pos⟩
  have hsum_k := hDivCyclePoly_decomp hh hm
  have hinner : ∀ (k : ℕ) (hk : k ∈ Finset.Icc 1 m),
      ∀ e : {e : Fin (h * k) ↪ Fin n // e ⟨0, by have := (Finset.mem_Icc.1 hk).1; positivity⟩ = x₀},
        (∑ τ : Equiv.Perm {y : Fin n // y ∉ Set.range e.val},
          if ∀ c ∈ allCycles τ, h ∣ c.card then Polynomial.X ^ ((allCycles τ).card + 1) else 0) =
        Polynomial.X * hDivCyclePoly h (m - k) := by
    intro k hk e
    have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
    have hcard_u : Fintype.card {y : Fin n // y ∉ Set.range e.val} = h * (m - k) := by
      have hcomp : Fintype.card {y : Fin n // y ∉ Set.range e.val} +
          (Finset.univ.image e.val).card = n := by
        have h1 : Fintype.card {y : Fin n // y ∉ Set.range e.val} =
            (Finset.univ.filter (fun y : Fin n => y ∉ Finset.univ.image e.val)).card := by
          rw [Fintype.card_subtype]; congr 1; ext y; simp
        rw [h1, Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_image_of_injective _ e.val.injective, Finset.card_fin] at hcomp
      rw [Nat.mul_sub]; omega
    let eqv : {y : Fin n // y ∉ Set.range e.val} ≃ Fin (h * (m - k)) :=
      Fintype.equivFinOfCardEq hcard_u
    unfold hDivCyclePoly; rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.permCongr eqv) _ _ fun τ => ?_
    have hac := allCycles_permCongr eqv τ
    have hcard_eq : (allCycles (Equiv.permCongr eqv τ)).card = (allCycles τ).card := by
      rw [hac, Finset.card_image_of_injective _ (Finset.image_injective eqv.injective)]
    have hiff : (∀ c ∈ allCycles τ, h ∣ c.card) ↔
        (∀ c ∈ allCycles (Equiv.permCongr eqv τ), h ∣ c.card) := by
      rw [hac]; constructor
      · intro h' c hc; rcases Finset.mem_image.1 hc with ⟨c', hc', rfl⟩
        rw [Finset.card_image_of_injective _ eqv.injective]; exact h' c' hc'
      · intro h' c hc
        rw [← Finset.card_image_of_injective c eqv.injective]
        exact h' _ (Finset.mem_image_of_mem _ hc)
    by_cases h1 : ∀ c ∈ allCycles τ, h ∣ c.card
    · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1), hcard_eq, pow_succ']
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.2 h1), mul_zero]
  have hcard_emb : ∀ (k : ℕ) (hk : k ∈ Finset.Icc 1 m),
      Fintype.card {e : Fin (h * k) ↪ Fin n // e ⟨0, by have := (Finset.mem_Icc.1 hk).1; positivity⟩ = x₀} =
        (n - 1).descFactorial (h * k - 1) := by
    intro k hk
    have hhk_pos : 0 < h * k := by have := (Finset.mem_Icc.1 hk).1; positivity
    let φ : {e : Fin (h * k) ↪ Fin n // e ⟨0, hhk_pos⟩ = x₀} ≃
        (Fin (h * k - 1) ↪ {y : Fin n // y ≠ x₀}) :=
      { toFun := fun ⟨e, he0⟩ =>
          ⟨fun t => ⟨e ⟨t.val + 1, by omega⟩, fun heq => by
            have := e.injective (heq.trans he0.symm)
            have : t.val + 1 = 0 := congrArg Fin.val this; omega⟩,
           fun t₁ t₂ ht => Fin.ext (by
            have := e.injective (congrArg Subtype.val ht)
            have : t₁.val + 1 = t₂.val + 1 := congrArg Fin.val this; omega)⟩
        invFun := fun f =>
          ⟨⟨fun i => if hi : i.val = 0 then x₀ else (f ⟨i.val - 1, by omega⟩).val,
            fun i j hij => by
              by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
              · exact Fin.ext (by omega)
              · simp only [hi, hj, ↓reduceDIte] at hij
                exact absurd hij.symm (f ⟨j.val - 1, by omega⟩).property
              · simp only [hi, hj, ↓reduceDIte] at hij
                exact absurd hij (f ⟨i.val - 1, by omega⟩).property
              · simp only [hi, hj, ↓reduceDIte] at hij
                have := f.injective (Subtype.ext hij)
                exact Fin.ext (by have : i.val - 1 = j.val - 1 := congrArg Fin.val this; omega)⟩,
           by simp⟩
        left_inv := fun ⟨e, he0⟩ => Subtype.ext (Function.Embedding.ext fun i => by
          simp only [Function.Embedding.coeFn_mk]
          split_ifs with hi
          · rw [← he0]; congr 1; exact Fin.ext hi.symm
          · exact congrArg e (Fin.ext (by dsimp only; omega)))
        right_inv := fun f => by ext t; simp }
    rw [Fintype.card_congr φ, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  unfold HDivNorm
  rw [← mul_assoc, ← map_mul, hsum_k]
  have hfac_n : (n : ℚ) * (n.factorial : ℚ)⁻¹ = ((n - 1).factorial : ℚ)⁻¹ := by
    have hn1 : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (ne_of_gt hn_pos)).symm
    have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hnf : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hcast : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by exact_mod_cast hn1
    rw [hcast]; field_simp [hne, hnf]
  rw [hfac_n, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => m - k.val) ?_ ?_ ?_ ?_
  · intro k _; have hk := Finset.mem_Icc.1 k.prop; rw [Finset.mem_range]; omega
  · intro k₁ _ k₂ _ heq
    have hk₁ := Finset.mem_Icc.1 k₁.prop; have hk₂ := Finset.mem_Icc.1 k₂.prop
    exact Subtype.ext (by omega)
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨⟨m - j, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, Finset.mem_attach _ _, by dsimp; omega⟩
  · intro ⟨k, hk⟩ _
    have hk' := Finset.mem_Icc.1 hk
    have hhk_pos : 0 < h * k := by have := hk'.1; positivity
    dsimp only
    calc Polynomial.C (((n - 1).factorial : ℚ)⁻¹) *
            ∑ e : {e : Fin (h * k) ↪ Fin n // e ⟨0, hhk_pos⟩ = x₀},
              ∑ τ : Equiv.Perm {y : Fin n // y ∉ Set.range e.val}, _
        = Polynomial.C (((n - 1).factorial : ℚ)⁻¹) *
            ∑ _e : {e : Fin (h * k) ↪ Fin n // e ⟨0, hhk_pos⟩ = x₀},
              (Polynomial.X * hDivCyclePoly h (m - k)) := by
            congr 1; exact Finset.sum_congr rfl fun e _ => hinner k hk e
      _ = Polynomial.C (((n - 1).factorial : ℚ)⁻¹ *
            ((n - 1).descFactorial (h * k - 1) : ℚ)) *
            (Polynomial.X * hDivCyclePoly h (m - k)) := by
            rw [Finset.sum_const, Finset.card_univ, hcard_emb k hk, nsmul_eq_mul,
                show ((n - 1).descFactorial (h * k - 1) : Polynomial ℚ) =
                  Polynomial.C ((n - 1).descFactorial (h * k - 1) : ℚ) by simp,
                ← mul_assoc, ← map_mul]
      _ = Polynomial.X * (Polynomial.C (((h * (m - k)).factorial : ℚ)⁻¹) *
            hDivCyclePoly h (m - k)) := by
            have hdf : (n - 1).descFactorial (h * k - 1) * (h * (m - k)).factorial =
                (n - 1).factorial := by
              have hle : h * k - 1 ≤ n - 1 := by
                have : h * k ≤ h * m := Nat.mul_le_mul_left h hk'.2; omega
              have hsub : n - 1 - (h * k - 1) = h * (m - k) := by
                rw [Nat.mul_sub]
                have : h * k ≤ h * m := Nat.mul_le_mul_left h hk'.2; omega
              rw [← hsub, mul_comm]
              exact Nat.factorial_mul_descFactorial hle
            have hq : ((n - 1).factorial : ℚ)⁻¹ * ((n - 1).descFactorial (h * k - 1) : ℚ) =
                ((h * (m - k)).factorial : ℚ)⁻¹ := by
              have hne1 : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
              have hne2 : ((h * (m - k)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
              have hcast : ((n - 1).descFactorial (h * k - 1) : ℚ) * ((h * (m - k)).factorial : ℚ) =
                  ((n - 1).factorial : ℚ) := by exact_mod_cast hdf
              field_simp [hne1, hne2]; linarith
            rw [hq]; ring

/-- Closed form `H_{h,m}(T) = (h^m m!)⁻¹ ∏_{r=0}^{m-1} (T + h r)` via `hm H_m = (T + h(m-1)) H_{m-1}`. -/
lemma HDivNorm_closed_form {h : ℕ} (hh : 1 ≤ h) (m : ℕ) :
    HDivNorm h m =
      Polynomial.C (((h ^ m * m.factorial : ℕ) : ℚ)⁻¹) *
        ∏ r ∈ Finset.range m, (Polynomial.X + Polynomial.C ((h * r : ℕ) : ℚ)) := by
  induction m with
  | zero => simp [HDivNorm_zero]
  | succ r ih =>
    have hstep : Polynomial.C ((h * (r + 1) : ℕ) : ℚ) * HDivNorm h (r + 1) =
        (Polynomial.X + Polynomial.C ((h * r : ℕ) : ℚ)) * HDivNorm h r := by
      rw [HDivNorm_sum_rec hh (Nat.succ_pos r), Finset.sum_range_succ, mul_add]
      rcases r with _ | r'
      · simp
      · rw [← HDivNorm_sum_rec hh (Nat.succ_pos r')]; ring
    have hne : ((h * (r + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    calc HDivNorm h (r + 1)
        = Polynomial.C (((h * (r + 1) : ℕ) : ℚ)⁻¹) *
            (Polynomial.C ((h * (r + 1) : ℕ) : ℚ) * HDivNorm h (r + 1)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
      _ = Polynomial.C (((h * (r + 1) : ℕ) : ℚ)⁻¹ * ((h ^ r * r.factorial : ℕ) : ℚ)⁻¹) *
            ((Polynomial.X + Polynomial.C ((h * r : ℕ) : ℚ)) *
              ∏ j ∈ Finset.range r, (Polynomial.X + Polynomial.C ((h * j : ℕ) : ℚ))) := by
          rw [hstep, ih, map_mul]; ring
      _ = _ := by
          rw [Finset.prod_range_succ, mul_comm (∏ j ∈ Finset.range r, _)]
          congr 1; congr 1
          rw [← mul_inv]; congr 1
          push_cast [pow_succ, Nat.factorial_succ]; ring

/-- **Lemma 12 (`v2` `lem:connected-cycle-index`, eq. `(13) = eq. (15)`):**
    For all `d ≥ 1`, `d!⁻¹ · connectedPermSum d = KPoly d`. -/
theorem lemma12_connected_cycle_index (d : ℕ) (hd : 1 ≤ d) :
    Polynomial.C ((Nat.factorial d : ℚ)⁻¹) * connectedPermSum d = KPoly d := by
  classical
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hfac_ne : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
  let scale : Polynomial ℚ := Polynomial.C ((d * d * d.factorial : ℕ) : ℚ) * Polynomial.X
  have hscale_ne : scale ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.2 (by push_cast; positivity))
    Polynomial.X_ne_zero
  apply mul_left_cancel₀ hscale_ne
  have hlhs : scale * (Polynomial.C ((d.factorial : ℚ)⁻¹) * connectedPermSum d) =
      ∑ h ∈ d.divisors, Polynomial.C (h.totient : ℚ) *
        (hDivCyclePoly h (d / h)).comp (Polynomial.C (d : ℚ) * Polynomial.X) := by
    rw [show scale * (Polynomial.C ((d.factorial : ℚ)⁻¹) * connectedPermSum d) =
        Polynomial.C ((d * d : ℕ) : ℚ) * Polynomial.X * connectedPermSum d by
          dsimp only [scale]; rw [← mul_assoc]; congr 1
          rw [mul_right_comm, ← map_mul, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hfac_ne,
              mul_one]]
    unfold connectedPermSum
    rw [Finset.mul_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin d),
        Polynomial.C ((d * d : ℕ) : ℚ) * Polynomial.X *
          (Polynomial.C ((((permCycles σ).gcd Finset.card : ℕ) : ℚ) *
            (d : ℚ) ^ (((permCycles σ).card : ℤ) - 2)) *
            Polynomial.X ^ ((permCycles σ).card - 1)) =
        ∑ h ∈ d.divisors, if ∀ c ∈ allCycles σ, h ∣ c.card then
          Polynomial.C (h.totient : ℚ) * (Polynomial.C (d : ℚ) * Polynomial.X) ^ (allCycles σ).card
        else 0 := by
      intro σ
      rw [← allCycles_eq_permCycles σ]
      set r := (allCycles σ).card
      have hr : 1 ≤ r := Finset.card_pos.2
        ⟨cycleSupport σ ⟨0, hd⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      set g := (allCycles σ).gcd Finset.card
      have hgd : g ∣ d := by
        have := allCycles_sum_card σ; rw [Fintype.card_fin] at this
        rw [← this]; exact Finset.dvd_sum fun c hc => Finset.gcd_dvd hc
      have htot : (g : ℚ) = ∑ h ∈ d.divisors, if ∀ c ∈ allCycles σ, h ∣ c.card then (h.totient : ℚ) else 0 := by
        have hsub : g.divisors = d.divisors.filter (fun h => ∀ c ∈ allCycles σ, h ∣ c.card) := by
          ext h; simp only [Nat.mem_divisors, Finset.mem_filter]
          constructor
          · rintro ⟨hhg, _⟩; exact ⟨⟨dvd_trans hhg hgd, by omega⟩, fun c hc => dvd_trans hhg (Finset.gcd_dvd hc)⟩
          · rintro ⟨_, hall⟩
            have hgpos : g ≠ 0 := by
              intro hg0
              have hc0 := Finset.mem_image_of_mem (cycleSupport σ) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
              have h0d : g ∣ (cycleSupport σ ⟨0, hd⟩).card :=
                Finset.gcd_dvd (s := allCycles σ) (f := Finset.card) hc0
              rw [hg0, zero_dvd_iff] at h0d
              exact (Finset.card_pos.2 (allCycles_nonempty_mem hc0)).ne' h0d
            exact ⟨Finset.dvd_gcd (s := allCycles σ) (f := Finset.card) hall, hgpos⟩
        rw [← Finset.sum_filter, ← hsub]; exact_mod_cast (Nat.sum_totient g).symm
      have hd_pow : ((d * d : ℕ) : ℚ) * (d : ℚ) ^ ((r : ℤ) - 2) = (d : ℚ) ^ r := by
        rw [Nat.cast_mul, ← sq, ← zpow_natCast (d : ℚ) 2, ← zpow_add₀ hd_ne,
            show ((2 : ℕ) : ℤ) + ((r : ℤ) - 2) = (r : ℤ) by omega, zpow_natCast]
      have hx_pow : Polynomial.X * Polynomial.X ^ (r - 1) = (Polynomial.X : Polynomial ℚ) ^ r := by
        rw [← pow_succ', Nat.sub_add_cancel hr]
      calc _ = Polynomial.C ((g : ℚ) * (((d * d : ℕ) : ℚ) * (d : ℚ) ^ ((r : ℤ) - 2))) *
                (Polynomial.X * Polynomial.X ^ (r - 1)) := by simp only [map_mul]; ring
        _ = Polynomial.C (g : ℚ) * (Polynomial.C (d : ℚ) * Polynomial.X) ^ r := by
              rw [hd_pow, hx_pow, mul_pow, ← map_pow, map_mul]; ring
        _ = _ := by
              rw [htot, map_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro h _; split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro h hh
    have hmul : h * (d / h) = d := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hh)
    unfold hDivCyclePoly
    rw [Polynomial.sum_comp, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.permCongr (finCongr hmul.symm)) _ _ fun σ => ?_
    have hac := allCycles_permCongr (finCongr hmul.symm) σ
    have hcard_eq : (allCycles (Equiv.permCongr (finCongr hmul.symm) σ)).card = (allCycles σ).card := by
      rw [hac, Finset.card_image_of_injective _ (Finset.image_injective (finCongr hmul.symm).injective)]
    have hiff : (∀ c ∈ allCycles σ, h ∣ c.card) ↔
        (∀ c ∈ allCycles (Equiv.permCongr (finCongr hmul.symm) σ), h ∣ c.card) := by
      rw [hac]; constructor
      · intro h' c hc; rcases Finset.mem_image.1 hc with ⟨c', hc', rfl⟩
        rw [Finset.card_image_of_injective _ (finCongr hmul.symm).injective]; exact h' c' hc'
      · intro h' c hc
        rw [← Finset.card_image_of_injective c (finCongr hmul.symm).injective]
        exact h' _ (Finset.mem_image_of_mem _ hc)
    by_cases h1 : ∀ c ∈ allCycles σ, h ∣ c.card
    · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1), hcard_eq, Polynomial.pow_comp, Polynomial.X_comp]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.2 h1), Polynomial.zero_comp, mul_zero]
  rw [hlhs]
  unfold KPoly; simp only [show d ≠ 0 by omega, ↓reduceIte]
  rw [show scale * (Polynomial.C (((d * d : ℕ) : ℚ)⁻¹) *
        ∑ h ∈ d.divisors, Polynomial.C (h.totient : ℚ) *
          binomPoly ((1 + Polynomial.X) * Polynomial.C ((d / h : ℕ) : ℚ) - 1) (d / h - 1)) =
      Polynomial.C (d.factorial : ℚ) * Polynomial.X *
        ∑ h ∈ d.divisors, Polynomial.C (h.totient : ℚ) *
          binomPoly ((1 + Polynomial.X) * Polynomial.C ((d / h : ℕ) : ℚ) - 1) (d / h - 1) by
        dsimp only [scale]
        have hdd : ((d * d : ℕ) : ℚ) ≠ 0 := by push_cast; positivity
        rw [← mul_assoc]; congr 1
        rw [mul_right_comm, ← map_mul, Nat.cast_mul, mul_right_comm,
            mul_inv_cancel₀ hdd, one_mul],
      Finset.mul_sum]
  apply Finset.sum_congr rfl; intro h hh
  have hh_pos : 1 ≤ h := Nat.pos_of_mem_divisors hh
  have hdvd : h ∣ d := Nat.dvd_of_mem_divisors hh
  set m := d / h
  have hhm : h * m = d := Nat.mul_div_cancel' hdvd
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hh_pos
  have hG : hDivCyclePoly h m =
      Polynomial.C ((d.factorial : ℚ) * ((h ^ m * m.factorial : ℕ) : ℚ)⁻¹) *
        ∏ r ∈ Finset.range m, (Polynomial.X + Polynomial.C ((h * r : ℕ) : ℚ)) := by
    have h1 := congrArg (Polynomial.C ((h * m).factorial : ℚ) * ·) (HDivNorm_closed_form hh_pos m)
    unfold HDivNorm at h1
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
        map_one, one_mul, hhm] at h1
    rw [h1, ← mul_assoc, ← map_mul]
  rw [hG, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
  have hprod : (∏ r ∈ Finset.range m,
      (Polynomial.X + Polynomial.C ((h * r : ℕ) : ℚ)).comp (Polynomial.C (d : ℚ) * Polynomial.X)) =
      Polynomial.C ((h ^ m * m : ℕ) : ℚ) * Polynomial.X *
        ∏ j ∈ Finset.range (m - 1),
          ((1 + Polynomial.X) * Polynomial.C (m : ℚ) - 1 - Polynomial.C (j : ℚ)) := by
    have hfactor : ∀ r : ℕ,
        (Polynomial.X + Polynomial.C ((h * r : ℕ) : ℚ)).comp (Polynomial.C (d : ℚ) * Polynomial.X) =
        Polynomial.C (h : ℚ) * (Polynomial.C (m : ℚ) * Polynomial.X + Polynomial.C (r : ℚ)) := by
      intro r
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_mul, map_mul,
          ← hhm, Nat.cast_mul, map_mul]; ring
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← map_pow]
    have hsplit : ∏ r ∈ Finset.range m, (Polynomial.C (m : ℚ) * Polynomial.X + Polynomial.C (r : ℚ)) =
        (Polynomial.C (m : ℚ) * Polynomial.X) *
          ∏ j ∈ Finset.range (m - 1),
            ((1 + Polynomial.X) * Polynomial.C (m : ℚ) - 1 - Polynomial.C (j : ℚ)) := by
      rcases m with _ | m'
      · exact absurd hm_pos (by decide)
      · rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, map_zero, add_zero, Nat.add_sub_cancel]
        rw [mul_comm]; congr 1
        refine Finset.prod_bij (fun k _ => m' - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨m' - 1 - j, Finset.mem_range.2 (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_range] at hk
          have hcast : ((m' - 1 - k : ℕ) : ℚ) = (m' : ℚ) - 1 - (k : ℚ) := by
            have : m' - 1 - k + (k + 1) = m' := by omega
            have h' : ((m' - 1 - k + (k + 1) : ℕ) : ℚ) = (m' : ℚ) := by exact_mod_cast this
            push_cast at h'; linarith
          rw [hcast, Nat.cast_succ, Nat.cast_succ, map_sub, map_sub, map_add, map_add, map_one]
          ring
    rw [hsplit, Nat.cast_mul, Nat.cast_pow, map_mul]; ring
  rw [hprod]; unfold binomPoly
  have hconst : (d.factorial : ℚ) * ((h ^ m * m.factorial : ℕ) : ℚ)⁻¹ * ((h ^ m * m : ℕ) : ℚ) =
      (d.factorial : ℚ) * ((m - 1).factorial : ℚ)⁻¹ := by
    have hmf : m.factorial = m * (m - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.1 hm_pos)).symm
    have hhne : (h : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.2 (by omega))
    have hmne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hm_pos)
    have hmfne : ((m - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hmf]; push_cast; field_simp [hhne, hmne, hmfne]
  set P := ∏ j ∈ Finset.range (m - 1),
    ((1 + Polynomial.X) * Polynomial.C (m : ℚ) - 1 - Polynomial.C (j : ℚ))
  calc Polynomial.C (h.totient : ℚ) *
        (Polynomial.C ((d.factorial : ℚ) * ((h ^ m * m.factorial : ℕ) : ℚ)⁻¹) *
          (Polynomial.C ((h ^ m * m : ℕ) : ℚ) * Polynomial.X * P))
      = Polynomial.C (h.totient : ℚ) *
          Polynomial.C ((d.factorial : ℚ) * ((h ^ m * m.factorial : ℕ) : ℚ)⁻¹ *
            ((h ^ m * m : ℕ) : ℚ)) * Polynomial.X * P := by
          simp only [map_mul]; ring
    _ = Polynomial.C (d.factorial : ℚ) * Polynomial.X *
          (Polynomial.C (h.totient : ℚ) * (Polynomial.C (((m - 1).factorial : ℚ)⁻¹) * P)) := by
          rw [hconst, map_mul]; ring

end Permutahedra132213.GeometryBridge
