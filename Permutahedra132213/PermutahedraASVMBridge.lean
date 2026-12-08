import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic
import Permutahedra132213.Permutahedra132213Statement
import Permutahedra132213.PermutahedraFiniteCert
import Permutahedra132213.PermutahedraGeometryBridge

/-!
# Conditional ASVM Ehrhart Wrapper & Unconditional Small Lattice Counts

Continues `PermutahedraGeometryBridge.lean` to complete the geometric Ehrhart bridge of
`arXiv:2609.06096v2` (de Castro):
1. **Rado Block Average (`fullPermutahedron_monotone_iff`):** Two-permutation block-reversing
   involution proving `2m R_d = { a ∈ 2m Π_d^{full} : Monotone a }`.
2. **Burnside Orbit Count (`burnside_chain_eq_sum_fixed`):** Direct double-counting identity
   `d! · |2m R_d ∩ ℤ^d| = ∑_{σ ∈ S_d} |(2m Π_d^{full})^σ ∩ ℤ^d|`.
3. **Exponential Formula (`asvmNormPoly_eq_FPoly`):** ODE match against `FPoly_ode` via
   `lemma12_connected_cycle_index`, yielding the conditional `v2` eq. `(16)` wrapper
   `asvm_ehrhart_poly` under `ASVMTheorem11Hypothesis`.
4. **Unconditional Small Lattice Counts (`small_lattice_counts`):** Exact direct verification on
   `(d, m) ∈ {1, 2, 3, 4} × {0, 1, 2} ∪ {(3, 3)}` independent of `ASVMTheorem11Hypothesis`.
-/

namespace Permutahedra132213.ASVMBridge

open Finset Polynomial
open Permutahedra132213.FiniteCert
open Permutahedra132213.GeometryBridge

/-! ### 1. Rado Two-Permutation Block Average -/

/-- Block-reversing coordinate map `i ↦ l + r - 1 - i` on each block `[l, r)`. -/
def blockRevVal (d : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  blockLeft S i + blockRight d S i - 1 - i

lemma blockRevVal_mem_block {d i : ℕ} (S : Finset ℕ) (hi : i < d) :
    blockLeft S i ≤ blockRevVal d S i ∧ blockRevVal d S i < blockRight d S i := by
  have := blockLeft_le S i; have := lt_blockRight S hi; unfold blockRevVal; omega

/-- Involution `σ_S ∈ S_d` reversing every block `[l, r)` so `i + σ_S(i) = l + r - 1`. -/
def blockRevPerm (d : ℕ) (S : Finset ℕ) : Equiv.Perm (Fin d) :=
  { toFun := fun i => ⟨blockRevVal d S i.val,
      lt_of_lt_of_le (blockRevVal_mem_block S i.isLt).2 (blockRight_le_d S i.isLt)⟩
    invFun := fun i => ⟨blockRevVal d S i.val,
      lt_of_lt_of_le (blockRevVal_mem_block S i.isLt).2 (blockRight_le_d S i.isLt)⟩
    left_inv := fun i => Fin.ext (by
      have ⟨hlo, hhi⟩ := blockRevVal_mem_block S i.isLt
      have hlt : blockRevVal d S i.val < d := lt_of_lt_of_le hhi (blockRight_le_d S i.isLt)
      have ⟨hl, hr⟩ := block_eq_of_mem i.isLt hlt hlo hhi
      show blockRevVal d S (blockRevVal d S i.val) = i.val
      unfold blockRevVal at *; rw [hl, hr]
      have := blockLeft_le S i.val; have := lt_blockRight S i.isLt; omega)
    right_inv := fun i => Fin.ext (by
      have ⟨hlo, hhi⟩ := blockRevVal_mem_block S i.isLt
      have hlt : blockRevVal d S i.val < d := lt_of_lt_of_le hhi (blockRight_le_d S i.isLt)
      have ⟨hl, hr⟩ := block_eq_of_mem i.isLt hlt hlo hhi
      show blockRevVal d S (blockRevVal d S i.val) = i.val
      unfold blockRevVal at *; rw [hl, hr]
      have := blockLeft_le S i.val; have := lt_blockRight S i.isLt; omega) }

lemma finset_nat_sum_ge (T : Finset ℕ) : T.card * (T.card - 1) ≤ 2 * ∑ x ∈ T, x := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    · let M := T.max' hne
      have hM : M ∈ T := Finset.max'_mem T hne
      have hsub : T ⊆ Finset.range (M + 1) := fun x hx =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' T x hx))
      have hcard_le : T.card ≤ M + 1 := by
        simpa [Finset.card_range] using Finset.card_le_card hsub
      have hih := ih (T.erase M) (Finset.erase_ssubset hM)
      have hsum : ∑ x ∈ T, x = M + ∑ x ∈ T.erase M, x := (Finset.add_sum_erase T id hM).symm
      have hc : (T.erase M).card = T.card - 1 := Finset.card_erase_of_mem hM
      rw [hc] at hih; rw [hsum]
      rcases htc : T.card with _ | c
      · simp
      · rcases c with _ | c'
        · simp
        · rw [htc] at hih hcard_le; simp only [Nat.add_sub_cancel] at hih ⊢; nlinarith

lemma fullPermutahedron_monotone_iff (d m : ℕ) (a : Fin d → ℝ) (hmon : Monotone a) :
    a ∈ dilatedFullPermutahedron d m ↔ a ∈ chainPolytopeDilate d m := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hprops : fullPermutahedron d ⊆ {z : Fin d → ℝ |
        (∑ i : Fin d, z i) = ((d * (d - 1) : ℕ) : ℝ) / 2 ∧
        ∀ k : ℕ, 1 ≤ k → k < d →
          ((k * (k - 1) : ℕ) : ℝ) / 2 ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), z i} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨σ, rfl⟩; constructor
        · have hs : ∑ i : Fin d, (σ i).val = ∑ i : Fin d, i.val :=
            Fintype.sum_equiv σ _ _ fun _ => rfl
          have hs2 : 2 * ∑ i : Fin d, i.val = d * (d - 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun n => n) d, mul_comm, Finset.sum_range_id_mul_two]
          have : (2 : ℝ) * (∑ i : Fin d, ((σ i).val : ℝ)) = ((d * (d - 1) : ℕ) : ℝ) := by
            exact_mod_cast (by rw [hs, hs2])
          linarith
        · intro k _ hkd
          let S := Finset.univ.filter (fun i : Fin d => i.val < k)
          have hSc : S.card = k := by
            have : S.card = (Finset.range k).card :=
              Finset.card_bij (fun i _ => i.val)
                (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun t ht => ⟨⟨t, lt_trans (Finset.mem_range.1 ht) hkd⟩,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ht⟩, rfl⟩)
            rwa [Finset.card_range] at this
          have hinj : Function.Injective (fun i : Fin d => (σ i).val) :=
            Fin.val_injective.comp σ.injective
          have hge := finset_nat_sum_ge (S.image (fun i : Fin d => (σ i).val))
          rw [Finset.card_image_of_injective _ hinj, hSc,
              Finset.sum_image (fun _ _ _ _ h => hinj h)] at hge
          have : ((k * (k - 1) : ℕ) : ℝ) ≤ 2 * ∑ i ∈ S, ((σ i).val : ℝ) := by exact_mod_cast hge
          linarith
      · intro z₁ hz₁ z₂ hz₂ u v hu hv huv; constructor
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hz₁.1, hz₂.1]
          linear_combination ((d * (d - 1) : ℕ) : ℝ) / 2 * huv
        · intro k hk1 hkd
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          have h1 := mul_le_mul_of_nonneg_left (hz₁.2 k hk1 hkd) hu
          have h2 := mul_le_mul_of_nonneg_left (hz₂.2 k hk1 hkd) hv
          linarith [show (u + v) * (((k * (k - 1) : ℕ) : ℝ) / 2) = ((k * (k - 1) : ℕ) : ℝ) / 2 by
            rw [huv, one_mul]]
    have ⟨htot, hpref⟩ := hprops hx
    refine ⟨hmon, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, htot]; push_cast; ring
    · intro k hk1 hkd
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left (hpref k hk1 hkd) (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
      push_cast at this ⊢; linarith
  · intro ha
    have hbv_in : ∀ S : Finset ℕ, blockVert d S ∈ dilatedFullPermutahedron d 1 := by
      intro S
      let v₁ : Fin d → ℝ := fun i => ((Equiv.refl (Fin d) i).val : ℝ)
      let v₂ : Fin d → ℝ := fun i => ((blockRevPerm d S i).val : ℝ)
      have hv₁ : v₁ ∈ fullPermutahedron d := subset_convexHull ℝ _ ⟨Equiv.refl _, rfl⟩
      have hv₂ : v₂ ∈ fullPermutahedron d := subset_convexHull ℝ _ ⟨blockRevPerm d S, rfl⟩
      refine ⟨(1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂,
        (convex_convexHull ℝ _) hv₁ hv₂ (by norm_num) (by norm_num) (by norm_num), ?_⟩
      ext i
      simp only [Nat.cast_one, mul_one, Pi.smul_apply, Pi.add_apply, smul_eq_mul, v₁, v₂,
        Equiv.refl_apply, blockRevPerm, Equiv.coe_fn_mk, blockVert, blockRevVal]
      have h1 := blockLeft_le S i.val; have h2 := lt_blockRight S i.isLt
      have hnat : i.val + (blockLeft S i.val + blockRight d S i.val - 1 - i.val) =
          blockLeft S i.val + blockRight d S i.val - 1 := by omega
      have hreal : (i.val : ℝ) + ((blockLeft S i.val + blockRight d S i.val - 1 - i.val : ℕ) : ℝ) =
          ((blockLeft S i.val + blockRight d S i.val - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rcases eq_or_ne m 0 with rfl | hm0
    · have ha0 : a = 0 := by
        ext i; rcases Nat.eq_zero_or_pos d with rfl | hd
        · exact Fin.elim0 i
        · have h0 : 0 ≤ a ⟨0, hd⟩ := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd2
            · have := ha.2.1; simp at this; change 0 ≤ a 0; linarith
            · have := ha.2.2 1 (le_refl 1) hd2
              have hf : Finset.univ.filter (fun j : Fin d => j.val < 1) = {⟨0, hd⟩} := by
                ext j; simp [Fin.ext_iff]
              rw [hf, Finset.sum_singleton] at this; simpa using this
          have hall : ∀ j : Fin d, 0 ≤ a j := fun j => le_trans h0 (hmon (Nat.zero_le j.val))
          exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hall j).1
            (by simpa using ha.2.1) i (Finset.mem_univ i)
      refine ⟨fun i => (i.val : ℝ), subset_convexHull ℝ _ ⟨Equiv.refl _, rfl⟩, ?_⟩
      rw [ha0]; ext i; simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
      have hscaled : (m : ℝ)⁻¹ • a ∈ chainPolytopeDilate d 1 := by
        refine ⟨fun i j hij => mul_le_mul_of_nonneg_left (hmon hij) (inv_nonneg.2 (le_of_lt hm_pos)),
          ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha.2.1]
          have hne := ne_of_gt hm_pos; push_cast; field_simp [hne]
        · intro k hk1 hkd
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          have hbase := ha.2.2 k hk1 hkd; push_cast at hbase ⊢
          rw [inv_mul_eq_div, le_div_iff₀' hm_pos]; linarith
      have hconv1 : Convex ℝ (dilatedFullPermutahedron d 1) := by
        rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ u v hu hv huv
        exact ⟨u • x₁ + v • x₂, (convex_convexHull ℝ _) hx₁ hx₂ hu hv huv, by
          ext i; simp; ring⟩
      have hsub1 : chainPolytopeDilate d 1 ⊆ dilatedFullPermutahedron d 1 :=
        (chainPolytope_subset_convexHull_blockVert d).trans
          (convexHull_min (by rintro _ ⟨S, _, rfl⟩; exact hbv_in S) hconv1)
      obtain ⟨x, hx, hxe⟩ := hsub1 hscaled
      refine ⟨x, hx, ?_⟩
      ext i
      have hi := congrFun hxe i
      simp only [Nat.cast_one, mul_one, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hne := ne_of_gt hm_pos
      calc 2 * (m : ℝ) * x i = (m : ℝ) * (2 * x i) := by ring
        _ = (m : ℝ) * ((m : ℝ)⁻¹ * a i) := by rw [hi]
        _ = a i := by field_simp [hne]

/-! ### 2. Double-Counting Burnside Identity -/

lemma monotone_eq_of_comp_perm {d : ℕ} {a b : Fin d → ℤ} (ha : Monotone a) (hb : Monotone b)
    (σ : Equiv.Perm (Fin d)) (h : b = a ∘ σ) : a = b := by
  have hcnt : ∀ x : ℤ,
      (Finset.univ.filter fun i : Fin d => a i ≤ x).card =
      (Finset.univ.filter fun i : Fin d => b i ≤ x).card := fun x =>
    Finset.card_bij (fun i _ => σ.symm i)
      (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [h]; simpa using (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ _ _ he => σ.symm.injective he)
      (fun j hj => ⟨σ j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [h] at hj; exact (Finset.mem_filter.1 hj).2⟩, by simp⟩)
  ext i; by_contra hne
  have hlt_absurd : ∀ {u v : Fin d → ℤ}, Monotone u → Monotone v →
      (∀ x, (Finset.univ.filter (u · ≤ x)).card = (Finset.univ.filter (v · ≤ x)).card) →
      u i < v i → False := by
    intro u v hu hv hc huv
    have h1 : (Finset.univ.filter (fun j : Fin d => j.val ≤ i.val)).card ≤
        (Finset.univ.filter (u · ≤ u i)).card :=
      Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hu (Finset.mem_filter.1 hj).2⟩
    have h2 : (Finset.univ.filter (v · ≤ u i)).card ≤
        (Finset.univ.filter (fun j : Fin d => j.val < i.val)).card :=
      Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (Finset.mem_filter.1 hj).2 (lt_of_lt_of_le huv (hv hge))⟩
    have hc1 : (Finset.univ.filter (fun j : Fin d => j.val ≤ i.val)).card = i.val + 1 := by
      rw [show (Finset.univ.filter (fun j : Fin d => j.val ≤ i.val)).card =
          (Finset.range (i.val + 1)).card from
        Finset.card_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hj).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, by have := Finset.mem_range.1 ht; omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.1 ht; omega⟩, rfl⟩),
        Finset.card_range]
    have hc2 : (Finset.univ.filter (fun j : Fin d => j.val < i.val)).card = i.val := by
      rw [show (Finset.univ.filter (fun j : Fin d => j.val < i.val)).card =
          (Finset.range i.val).card from
        Finset.card_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, lt_trans (Finset.mem_range.1 ht) i.isLt⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ht⟩, rfl⟩),
        Finset.card_range]
    rw [hc (u i)] at h1; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_absurd ha hb hcnt hlt
  · exact hlt_absurd hb ha (fun x => (hcnt x).symm) hgt

/-- Double-counting Burnside identity `d! · |2m R_d ∩ ℤ^d| = ∑_{σ ∈ S_d} |(2m Π_d^{full})^σ ∩ ℤ^d|`. -/
lemma burnside_chain_eq_sum_fixed (d m : ℕ) :
    d.factorial * (chainLatticePts d m).card =
      ∑ σ : Equiv.Perm (Fin d), (fixedFullPermLatticePts d m σ).card := by
  classical
  let A := fullPermutahedronLatticePts d m
  let M := chainLatticePts d m
  have hM_eq : M = A.filter Monotone := by
    ext a; simp only [M, A, chainLatticePts, fullPermutahedronLatticePts, Finset.mem_filter]
    constructor
    · rintro ⟨hbox, ha⟩
      have hmon : Monotone a := fun i j hij => Int.cast_le.1 (show (a i : ℝ) ≤ (a j : ℝ) from ha.1 hij)
      exact ⟨⟨hbox, (fullPermutahedron_monotone_iff d m _ (fun i j hij => by exact_mod_cast hmon hij)).2 ha⟩, hmon⟩
    · rintro ⟨⟨hbox, ha⟩, hmon⟩
      exact ⟨hbox, (fullPermutahedron_monotone_iff d m _ (fun i j hij => by exact_mod_cast hmon hij)).1 ha⟩
  have hinv : ∀ (σ : Equiv.Perm (Fin d)) (a : Fin d → ℤ), a ∈ A → a ∘ σ ∈ A := by
    intro σ a ha
    simp only [A, fullPermutahedronLatticePts, Finset.mem_filter, Fintype.mem_piFinset] at ha ⊢
    refine ⟨fun i => ha.1 (σ i), ?_⟩
    obtain ⟨x, hx, hxa⟩ := ha.2
    let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun z => z ∘ σ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hxσ : x ∘ σ ∈ fullPermutahedron d := by
      have him : L '' fullPermutahedron d ⊆ fullPermutahedron d := by
        rw [show L '' fullPermutahedron d = L.toAffineMap '' convexHull ℝ _ from rfl,
            AffineMap.image_convexHull]
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
        exact subset_convexHull ℝ _ ⟨τ * σ, by ext i; simp [L]⟩
      exact him ⟨x, hx, rfl⟩
    exact ⟨x ∘ σ, hxσ, by ext i; exact congrFun hxa (σ i)⟩
  let orb : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun b =>
    Finset.univ.image (fun τ : Equiv.Perm (Fin d) => b ∘ τ)
  let stab : (Fin d → ℤ) → Finset (Equiv.Perm (Fin d)) := fun a =>
    Finset.univ.filter fun σ => a ∘ σ = a
  have hpart : A = M.biUnion orb := by
    ext a; simp only [orb, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      let τ := Tuple.sort a
      refine ⟨a ∘ τ, ?_, τ.symm, by ext i; simp⟩
      rw [hM_eq, Finset.mem_filter]
      exact ⟨hinv τ a ha, Tuple.monotone_sort a⟩
    · rintro ⟨b, hb, τ, rfl⟩
      rw [hM_eq, Finset.mem_filter] at hb
      exact hinv τ b hb.1
  have hdisj : Set.PairwiseDisjoint (↑M : Set (Fin d → ℤ)) orb := by
    intro b₁ hb₁ b₂ hb₂ hne
    change Disjoint (orb b₁) (orb b₂)
    rw [Finset.disjoint_left]; intro a h₁ h₂
    rcases Finset.mem_image.1 h₁ with ⟨τ₁, _, rfl⟩
    rcases Finset.mem_image.1 h₂ with ⟨τ₂, _, heq⟩
    rw [Finset.mem_coe, hM_eq, Finset.mem_filter] at hb₁ hb₂
    apply hne
    exact monotone_eq_of_comp_perm hb₁.2 hb₂.2 (τ₁ * τ₂.symm) (by
      ext i; have := congrFun heq (τ₂.symm i); simpa using this)
  have hstab_eq : ∀ (b : Fin d → ℤ) (τ : Equiv.Perm (Fin d)), (stab (b ∘ τ)).card = (stab b).card := by
    intro b τ
    refine Finset.card_bij (fun σ _ => τ * σ * τ⁻¹)
      (fun σ hσ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        ext i; have := congrFun (Finset.mem_filter.1 hσ).2 (τ⁻¹ i); simpa using this⟩)
      (fun σ₁ _ σ₂ _ heq => mul_left_cancel (mul_right_cancel heq))
      (fun ρ hρ => ⟨τ⁻¹ * ρ * τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        ext i; have := congrFun (Finset.mem_filter.1 hρ).2 (τ i); simpa using this⟩, by group⟩)
  have horb_stab : ∀ b : Fin d → ℤ, (orb b).card * (stab b).card = d.factorial := by
    intro b
    have hfp : (Finset.univ : Finset (Equiv.Perm (Fin d))) =
        (orb b).biUnion (fun a => Finset.univ.filter fun σ : Equiv.Perm (Fin d) => b ∘ σ = a) := by
      ext σ; simp [orb]
    have hfd : Set.PairwiseDisjoint (↑(orb b) : Set (Fin d → ℤ))
        (fun a => Finset.univ.filter fun σ : Equiv.Perm (Fin d) => b ∘ σ = a) := by
      intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro σ h₁ h₂; exact hne ((Finset.mem_filter.1 h₁).2.symm.trans (Finset.mem_filter.1 h₂).2)
    have hcard_f : ∀ a ∈ orb b, (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => b ∘ σ = a).card =
        (stab b).card := by
      intro a ha; rcases Finset.mem_image.1 ha with ⟨τ, _, rfl⟩
      refine Finset.card_bij (fun σ _ => σ * τ⁻¹)
        (fun σ hσ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          ext i; have := congrFun (Finset.mem_filter.1 hσ).2 (τ⁻¹ i); simpa using this⟩)
        (fun _ _ _ _ heq => mul_right_cancel heq)
        (fun ρ hρ => ⟨ρ * τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          ext i; have := congrFun (Finset.mem_filter.1 hρ).2 (τ i); simpa using this⟩, by group⟩)
    calc (orb b).card * (stab b).card
        = ∑ _a ∈ orb b, (stab b).card := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ a ∈ orb b, (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => b ∘ σ = a).card :=
          Finset.sum_congr rfl fun a ha => (hcard_f a ha).symm
      _ = (Finset.univ : Finset (Equiv.Perm (Fin d))).card := by rw [← Finset.card_biUnion hfd, ← hfp]
      _ = d.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hswap : ∑ σ : Equiv.Perm (Fin d), (fixedFullPermLatticePts d m σ).card =
      ∑ a ∈ A, (stab a).card := by
    simp_rw [Finset.card_eq_sum_ones, fixedFullPermLatticePts, stab, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ => ?_
    have : (∀ i : Fin d, a (σ i) = a i) ↔ a ∘ σ = a := ⟨fun h => funext h, fun h i => congrFun h i⟩
    simp [this]
  rw [hswap, hpart, Finset.sum_biUnion hdisj]
  calc d.factorial * M.card = ∑ _b ∈ M, d.factorial := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ b ∈ M, ∑ a ∈ orb b, (stab a).card := Finset.sum_congr rfl fun b _ => by
        rw [← horb_stab b, show (orb b).card * (stab b).card = ∑ _a ∈ orb b, (stab b).card by
          rw [Finset.sum_const, smul_eq_mul]]
        refine Finset.sum_congr rfl fun a ha => ?_
        rcases Finset.mem_image.1 ha with ⟨τ, _, rfl⟩
        exact (hstab_eq b τ).symm

/-! ### 3. Exponential Formula via `FPoly_ode` & Conditional ASVM Wrapper -/

/-- Generic block weight `gcd(|c|) · (∑ |c|)^{|B|-2}` matching `asvmBlockWeight` on `Fin d`. -/
def asvmWeightGen {α : Type*} (B : Finset (Finset α)) : ℚ :=
  ((B.gcd Finset.card : ℕ) : ℚ) * ((∑ c ∈ B, c.card : ℕ) : ℚ) ^ ((B.card : ℤ) - 2)

/-- Unnormalized cycle-partition polynomial on a finite type `α`. -/
noncomputable def asvmRawPoly (α : Type*) [Fintype α] [DecidableEq α] : Polynomial ℚ :=
  ∑ σ : Equiv.Perm α, ∑ π ∈ setPartitions (allCycles σ),
    Polynomial.C (∏ B ∈ π, asvmWeightGen B) * Polynomial.X ^ ((allCycles σ).card - π.card)

lemma asvmWeightGen_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (B : Finset (Finset α)) :
    asvmWeightGen (B.image (Finset.image f)) = asvmWeightGen B := by
  unfold asvmWeightGen
  have hi : Function.Injective (Finset.image f) := Finset.image_injective hf
  rw [Finset.card_image_of_injective _ hi,
      Finset.sum_image (fun _ _ _ _ h => hi h), Finset.gcd_image]
  congr 1
  · congr 1; apply Finset.gcd_congr rfl; intro c _; exact Finset.card_image_of_injective c hf
  · congr 1; congr 1; apply Finset.sum_congr rfl; intro c _; exact Finset.card_image_of_injective c hf

private lemma mem_filter_any {β : Type*} {s : Finset β} {p : β → Prop} {inst : DecidablePred p}
    {x : β} : x ∈ @Finset.filter β p inst s ↔ x ∈ s ∧ p x := by
  let _ := inst; exact Finset.mem_filter

lemma mem_setPartitions {α : Type*} [DecidableEq α] {S : Finset α} {π : Finset (Finset α)} :
    π ∈ setPartitions S ↔
      (∀ B ∈ π, B ⊆ S) ∧ (∀ B ∈ π, B.Nonempty) ∧
      (∀ B₁ ∈ π, ∀ B₂ ∈ π, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      π.biUnion id = S := by
  unfold setPartitions
  rw [mem_filter_any, Finset.mem_powerset]
  have hbi : @Finset.biUnion _ _ (fun a b => Classical.propDecidable (a = b)) π id = π.biUnion id := by
    ext x; simp only [Finset.mem_biUnion, id_eq]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨fun B hB => Finset.mem_powerset.1 (h1 hB), h2, h3, hbi.symm.trans h4⟩,
         fun ⟨h1, h2, h3, h4⟩ => ⟨fun B hB => Finset.mem_powerset.2 (h1 B hB), h2, h3, hbi.trans h4⟩⟩

lemma setPartitions_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (S : Finset α) :
    setPartitions (S.image f) = (setPartitions S).image (Finset.image (Finset.image f)) := by
  ext π; rw [mem_setPartitions, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hne, hdisj, hun⟩
    let pre : Finset β → Finset α := fun B => S.filter (fun x => f x ∈ B)
    have hpre_im : ∀ B ∈ π, (pre B).image f = B := fun B hB => by
      ext y; simp only [pre, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
      · intro hy
        rcases Finset.mem_image.1 (hsub B hB hy) with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    refine ⟨π.image pre, mem_setPartitions.2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro A hA; rcases Finset.mem_image.1 hA with ⟨B, _, rfl⟩
      exact Finset.filter_subset _ _
    · intro A hA; rcases Finset.mem_image.1 hA with ⟨B, hB, rfl⟩
      obtain ⟨y, hy⟩ := hne B hB
      rcases Finset.mem_image.1 (hpre_im B hB ▸ hy) with ⟨x, hx, _⟩; exact ⟨x, hx⟩
    · intro A₁ hA₁ A₂ hA₂ hneA
      rcases Finset.mem_image.1 hA₁ with ⟨B₁, hB₁, rfl⟩
      rcases Finset.mem_image.1 hA₂ with ⟨B₂, hB₂, rfl⟩
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      exact Finset.disjoint_left.1 (hdisj B₁ hB₁ B₂ hB₂ (fun h => hneA (by rw [h])))
        (Finset.mem_filter.1 hx₁).2 (Finset.mem_filter.1 hx₂).2
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨_, ⟨B, _, rfl⟩, hx⟩; exact (Finset.mem_filter.1 hx).1
      · intro hx
        rcases Finset.mem_biUnion.1 (hun.symm ▸ Finset.mem_image_of_mem f hx) with ⟨B, hB, hfxB⟩
        exact ⟨pre B, ⟨B, hB, rfl⟩, Finset.mem_filter.2 ⟨hx, hfxB⟩⟩
    · ext B; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨B', hB', rfl⟩, h⟩ => by rw [← h, hpre_im B' hB']; exact hB',
        fun hB => ⟨pre B, ⟨B, hB, rfl⟩, hpre_im B hB⟩⟩
  · rintro ⟨π₀, hπ₀, rfl⟩
    obtain ⟨hsub, hne, hdisj, hun⟩ := mem_setPartitions.1 hπ₀
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B hB; rcases Finset.mem_image.1 hB with ⟨A, hA, rfl⟩
      exact Finset.image_subset_image (hsub A hA)
    · intro B hB; rcases Finset.mem_image.1 hB with ⟨A, hA, rfl⟩
      exact (hne A hA).image f
    · intro B₁ hB₁ B₂ hB₂ hneB
      rcases Finset.mem_image.1 hB₁ with ⟨A₁, hA₁, rfl⟩
      rcases Finset.mem_image.1 hB₂ with ⟨A₂, hA₂, rfl⟩
      rw [Finset.disjoint_left]; intro y hy₁ hy₂
      rcases Finset.mem_image.1 hy₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.1 hy₂ with ⟨x₂, hx₂, heq⟩
      exact Finset.disjoint_left.1 (hdisj A₁ hA₁ A₂ hA₂ (fun h => hneB (by rw [h])))
        hx₁ (hf heq ▸ hx₂)
    · ext y; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hy⟩
        rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
        exact ⟨x, hun ▸ Finset.mem_biUnion.2 ⟨A, hA, hx⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rcases Finset.mem_biUnion.1 (hun.symm ▸ hx) with ⟨A, hA, hxA⟩
        exact ⟨A.image f, ⟨A, hA, rfl⟩, Finset.mem_image_of_mem f hxA⟩

lemma asvmRawPoly_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    asvmRawPoly α = asvmRawPoly β := by
  unfold asvmRawPoly
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  have hi := Finset.image_injective e.injective
  have hii := Finset.image_injective hi
  rw [allCycles_permCongr e σ, setPartitions_image hi,
      Finset.sum_image (fun _ _ _ _ h => Finset.image_injective hii h),
      Finset.card_image_of_injective _ hi]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.card_image_of_injective _ hii, Finset.prod_image (fun _ _ _ _ h => hii h)]
  congr 2; exact Finset.prod_congr rfl fun B _ => (asvmWeightGen_image e.injective B).symm

/-- Direct-sum permutation acting as `σ₁` on `U` and `σ₂` on `Uᶜ`. -/
def mkSplitPerm {α : Type*} [DecidableEq α] (U : Finset α)
    (σ₁ : Equiv.Perm {x : α // x ∈ U}) (σ₂ : Equiv.Perm {x : α // x ∉ U}) : Equiv.Perm α :=
  { toFun := fun x => if hx : x ∈ U then (σ₁ ⟨x, hx⟩).val else (σ₂ ⟨x, hx⟩).val
    invFun := fun x => if hx : x ∈ U then (σ₁.symm ⟨x, hx⟩).val else (σ₂.symm ⟨x, hx⟩).val
    left_inv := fun x => by
      dsimp only; by_cases hx : x ∈ U
      · rw [dite_eq_left hx, dite_eq_left (σ₁ ⟨x, hx⟩).prop]
        exact congrArg Subtype.val (σ₁.symm_apply_apply _)
      · rw [dite_eq_right hx, dite_eq_right (σ₂ ⟨x, hx⟩).prop]
        exact congrArg Subtype.val (σ₂.symm_apply_apply _)
    right_inv := fun x => by
      dsimp only; by_cases hx : x ∈ U
      · rw [dite_eq_left hx, dite_eq_left (σ₁.symm ⟨x, hx⟩).prop]
        exact congrArg Subtype.val (σ₁.apply_symm_apply _)
      · rw [dite_eq_right hx, dite_eq_right (σ₂.symm ⟨x, hx⟩).prop]
        exact congrArg Subtype.val (σ₂.apply_symm_apply _) }

lemma mkSplitPerm_allCycles {α : Type*} [Fintype α] [DecidableEq α] (U : Finset α)
    (σ₁ : Equiv.Perm {x : α // x ∈ U}) (σ₂ : Equiv.Perm {x : α // x ∉ U}) :
    allCycles (mkSplitPerm U σ₁ σ₂) =
      (allCycles σ₁).image (Finset.image Subtype.val) ∪
      (allCycles σ₂).image (Finset.image Subtype.val) ∧
    Disjoint ((allCycles σ₁).image (Finset.image Subtype.val))
      ((allCycles σ₂).image (Finset.image Subtype.val)) := by
  classical
  have hit1 : ∀ t (x : {x : α // x ∈ U}), (mkSplitPerm U σ₁ σ₂)^[t] x.val = ((σ₁^[t]) x).val := by
    intro t x; induction t with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]; change (if h : _ then _ else _) = _
      rw [dite_eq_left ((σ₁^[r]) x).prop, Subtype.eta, Function.iterate_succ_apply' (f := σ₁) r x]
  have hit2 : ∀ t (x : {x : α // x ∉ U}), (mkSplitPerm U σ₁ σ₂)^[t] x.val = ((σ₂^[t]) x).val := by
    intro t x; induction t with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]; change (if h : _ then _ else _) = _
      rw [dite_eq_right ((σ₂^[r]) x).prop, Subtype.eta, Function.iterate_succ_apply' (f := σ₂) r x]
  have hc1 : ∀ x : {x : α // x ∈ U},
      cycleSupport (mkSplitPerm U σ₁ σ₂) x.val = (cycleSupport σ₁ x).image Subtype.val := fun x => by
    ext y; simp only [cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      sameCycle_iff_exists_iterate, hit1]
    exact ⟨fun ⟨t, ht⟩ => ⟨σ₁^[t] x, ⟨t, rfl⟩, ht⟩, fun ⟨w, ⟨t, ht⟩, hw⟩ => ⟨t, by rw [ht, hw]⟩⟩
  have hc2 : ∀ x : {x : α // x ∉ U},
      cycleSupport (mkSplitPerm U σ₁ σ₂) x.val = (cycleSupport σ₂ x).image Subtype.val := fun x => by
    ext y; simp only [cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      sameCycle_iff_exists_iterate, hit2]
    exact ⟨fun ⟨t, ht⟩ => ⟨σ₂^[t] x, ⟨t, rfl⟩, ht⟩, fun ⟨w, ⟨t, ht⟩, hw⟩ => ⟨t, by rw [ht, hw]⟩⟩
  constructor
  · ext c; simp only [allCycles, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ U
      · exact Or.inl ⟨cycleSupport σ₁ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (hc1 ⟨x, hx⟩).symm⟩
      · exact Or.inr ⟨cycleSupport σ₂ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (hc2 ⟨x, hx⟩).symm⟩
    · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · exact ⟨x.val, hc1 x⟩
      · exact ⟨x.val, hc2 x⟩
  · rw [Finset.disjoint_left]; intro c h₁ h₂
    rcases Finset.mem_image.1 h₁ with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.1 h₂ with ⟨c₂, _, heq⟩
    obtain ⟨x, hx⟩ := allCycles_nonempty_mem hc₁
    rcases Finset.mem_image.1 (heq ▸ Finset.mem_image_of_mem _ hx) with ⟨y, _, hy⟩
    exact y.prop (hy ▸ x.prop)

lemma setPartitions_card_le {α : Type*} [DecidableEq α] {S : Finset α}
    {π : Finset (Finset α)} (hπ : π ∈ setPartitions S) : π.card ≤ S.card := by
  obtain ⟨_, hne, hdisj, hun⟩ := mem_setPartitions.1 hπ
  calc π.card = ∑ _B ∈ π, 1 := by simp
    _ ≤ ∑ B ∈ π, B.card := Finset.sum_le_sum fun B hB => Finset.card_pos.2 (hne B hB)
    _ = (π.biUnion id).card := (Finset.card_biUnion (fun B₁ h₁ B₂ h₂ h => hdisj B₁ h₁ B₂ h₂ h)).symm
    _ = S.card := by rw [hun]

private lemma asvmRawPoly_step {d : ℕ} (hd : 1 ≤ d) :
    asvmRawPoly (Fin d) =
      ∑ k ∈ Finset.Icc 1 d,
        Polynomial.C (((d - 1).choose (k - 1) : ℕ) : ℚ) *
          (connectedPermSum k * asvmRawPoly (Fin (d - k))) := by
  classical
  let x₀ : Fin d := ⟨0, hd⟩
  let pairs : Finset (Equiv.Perm (Fin d) × Finset (Finset (Finset (Fin d)))) :=
    Finset.univ.biUnion fun σ => (setPartitions (allCycles σ)).image (σ, ·)
  let wt : Equiv.Perm (Fin d) × Finset (Finset (Finset (Fin d))) → Polynomial ℚ := fun p =>
    Polynomial.C (∏ B ∈ p.2, asvmWeightGen B) * Polynomial.X ^ ((allCycles p.1).card - p.2.card)
  have hraw_eq : asvmRawPoly (Fin d) = ∑ p ∈ pairs, wt p := by
    unfold asvmRawPoly; rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun σ _ =>
        (Finset.sum_image (f := wt) (fun _ _ _ _ h => (Prod.mk.inj h).2)).symm
    · intro σ₁ _ σ₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro p h₁ h₂
      rcases Finset.mem_image.1 h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 h₂ with ⟨_, _, he⟩
      exact hne (Prod.mk.inj he).1.symm
  let embedU (U : Finset (Fin d))
      (σ₁ : Equiv.Perm {x : Fin d // x ∈ U}) (σ₂ : Equiv.Perm {x : Fin d // x ∉ U})
      (π₂ : Finset (Finset (Finset {x : Fin d // x ∉ U}))) :=
    (mkSplitPerm U σ₁ σ₂,
     insert ((allCycles σ₁).image (Finset.image Subtype.val))
       (π₂.image (Finset.image (Finset.image Subtype.val))))
  let fiberU (U : Finset (Fin d)) :=
    (Finset.univ : Finset (Equiv.Perm {x : Fin d // x ∈ U})).biUnion fun σ₁ =>
      (Finset.univ : Finset (Equiv.Perm {x : Fin d // x ∉ U})).biUnion fun σ₂ =>
        (setPartitions (allCycles σ₂)).image (embedU U σ₁ σ₂)
  let Us := (Finset.univ : Finset (Fin d)).powerset.filter (x₀ ∈ ·)
  have hpartU : pairs = Us.biUnion fiberU := by
    ext ⟨σ, π⟩
    simp only [pairs, Us, fiberU, embedU, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      Prod.mk.injEq]
    constructor
    · rintro ⟨σ, π, hπ', rfl, rfl⟩
      obtain ⟨hsub_all, hne_b, hdisj_b, hun_b⟩ := mem_setPartitions.1 hπ'
      have hc0 : cycleSupport σ x₀ ∈ allCycles σ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases Finset.mem_biUnion.1 (hun_b.symm ▸ hc0) with ⟨B₀, hB₀, hc0B₀⟩
      let U : Finset (Fin d) := B₀.biUnion id
      have hx₀U : x₀ ∈ U := Finset.mem_biUnion.2 ⟨_, hc0B₀, mem_cycleSupport_self σ x₀⟩
      have hU_inv : ∀ x : Fin d, x ∈ U ↔ σ x ∈ U := fun x => ⟨fun hx => by
        rcases Finset.mem_biUnion.1 hx with ⟨c, hcB, hxc⟩
        rcases Finset.mem_image.1 (hsub_all B₀ hB₀ hcB) with ⟨z, _, rfl⟩
        have hsc : σ.SameCycle z x := (Finset.mem_filter.1 hxc).2
        exact Finset.mem_biUnion.2 ⟨cycleSupport σ z, hcB,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hsc.trans ⟨1, by simp⟩⟩⟩,
        fun hx => by
        rcases Finset.mem_biUnion.1 hx with ⟨c, hcB, hxc⟩
        rcases Finset.mem_image.1 (hsub_all B₀ hB₀ hcB) with ⟨z, _, rfl⟩
        have hsc : σ.SameCycle z (σ x) := (Finset.mem_filter.1 hxc).2
        exact Finset.mem_biUnion.2 ⟨cycleSupport σ z, hcB,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hsc.trans ⟨-1, by simp⟩⟩⟩⟩
      let σ₁ : Equiv.Perm {x : Fin d // x ∈ U} :=
        ⟨fun x => ⟨σ x.val, (hU_inv x.val).1 x.prop⟩,
         fun x => ⟨σ.symm x.val, (hU_inv _).2 (by simp [x.prop])⟩,
         fun x => Subtype.ext (σ.symm_apply_apply _), fun x => Subtype.ext (σ.apply_symm_apply _)⟩
      let σ₂ : Equiv.Perm {x : Fin d // x ∉ U} :=
        ⟨fun x => ⟨σ x.val, mt (hU_inv x.val).2 x.prop⟩,
         fun x => ⟨σ.symm x.val, fun hm => x.prop (by have := (hU_inv _).1 hm; simpa using this)⟩,
         fun x => Subtype.ext (σ.symm_apply_apply _), fun x => Subtype.ext (σ.apply_symm_apply _)⟩
      have hσ_eq : mkSplitPerm U σ₁ σ₂ = σ := Equiv.ext fun x => by
        change (if hx : x ∈ U then σ x else σ x) = σ x; split_ifs <;> rfl
      have hC1_eq : (allCycles σ₁).image (Finset.image Subtype.val) = B₀ := by
        obtain ⟨hu, _⟩ := mkSplitPerm_allCycles U σ₁ σ₂; rw [hσ_eq] at hu
        ext c; constructor
        · intro hc
          have hca : c ∈ allCycles σ := hu ▸ Finset.mem_union_left _ hc
          rcases Finset.mem_image.1 hc with ⟨c₁, hc₁, rfl⟩
          obtain ⟨y, hy⟩ := allCycles_nonempty_mem hc₁
          rcases Finset.mem_biUnion.1 y.prop with ⟨c', hc'B, hyc'⟩
          have heq : c₁.image Subtype.val = c' := by
            by_contra hne
            exact Finset.disjoint_left.1 (allCycles_disjoint hca (hsub_all B₀ hB₀ hc'B) hne)
              (Finset.mem_image_of_mem _ hy) hyc'
          rwa [heq]
        · intro hcB
          rcases Finset.mem_union.1 (hu ▸ hsub_all B₀ hB₀ hcB) with h1 | h2
          · exact h1
          · exfalso; rcases Finset.mem_image.1 h2 with ⟨c₂, hc₂, rfl⟩
            obtain ⟨y, hy⟩ := allCycles_nonempty_mem hc₂
            exact y.prop (Finset.mem_biUnion.2 ⟨c₂.image Subtype.val, hcB, Finset.mem_image_of_mem _ hy⟩)
      have her_mem : π.erase B₀ ∈ setPartitions ((allCycles σ₂).image (Finset.image Subtype.val)) := by
        obtain ⟨hu, hdj⟩ := mkSplitPerm_allCycles U σ₁ σ₂
        rw [hσ_eq, hC1_eq] at hu; rw [hC1_eq] at hdj
        have hbi : (π.erase B₀).biUnion id = (allCycles σ₂).image (Finset.image Subtype.val) := by
          ext c; simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq]
          constructor
          · rintro ⟨B, ⟨hne, hB⟩, hcB⟩
            rcases Finset.mem_union.1 (hu ▸ hsub_all B hB hcB) with h1 | h2
            · exact absurd h1 (Finset.disjoint_left.1 (hdisj_b B hB B₀ hB₀ hne) hcB)
            · exact h2
          · intro hc2
            rcases Finset.mem_biUnion.1 (hun_b.symm ▸ (hu ▸ Finset.mem_union_right _ hc2)) with ⟨B, hB, hcB⟩
            exact ⟨B, ⟨fun he => Finset.disjoint_right.1 hdj hc2 (he ▸ hcB), hB⟩, hcB⟩
        exact mem_setPartitions.2 ⟨fun B hB c hc => hbi ▸ Finset.mem_biUnion.2 ⟨B, hB, hc⟩,
          fun B hB => hne_b B (Finset.mem_of_mem_erase hB),
          fun B₁ h₁ B₂ h₂ => hdisj_b B₁ (Finset.mem_of_mem_erase h₁) B₂ (Finset.mem_of_mem_erase h₂), hbi⟩
      rw [setPartitions_image (Finset.image_injective Subtype.val_injective)] at her_mem
      rcases Finset.mem_image.1 her_mem with ⟨π₂, hπ₂, hπ₂eq⟩
      exact ⟨U, hx₀U, σ₁, σ₂, π₂, hπ₂, hσ_eq, by rw [hC1_eq, hπ₂eq, Finset.insert_erase hB₀]⟩
    · rintro ⟨U, hx₀U, σ₁, σ₂, π₂, hπ₂, rfl, rfl⟩
      refine ⟨mkSplitPerm U σ₁ σ₂, _, ?_, rfl, rfl⟩
      obtain ⟨hu, hdj⟩ := mkSplitPerm_allCycles U σ₁ σ₂
      have hπ₂' : π₂.image (Finset.image (Finset.image Subtype.val)) ∈
          setPartitions ((allCycles σ₂).image (Finset.image Subtype.val)) := by
        rw [setPartitions_image (Finset.image_injective Subtype.val_injective)]
        exact Finset.mem_image_of_mem _ hπ₂
      obtain ⟨hsub₂, hne₂, hdisj₂, hun₂⟩ := mem_setPartitions.1 hπ₂'
      refine mem_setPartitions.2 ⟨fun B hB => ?_, ?_, ?_, ?_⟩
      · rw [Finset.mem_insert] at hB; rw [hu]
        rcases hB with rfl | hB'
        · exact Finset.subset_union_left
        · exact (hsub₂ B hB').trans Finset.subset_union_right
      · intro B hB; rw [Finset.mem_insert] at hB
        rcases hB with rfl | hB'
        · exact ⟨(cycleSupport σ₁ ⟨x₀, hx₀U⟩).image Subtype.val,
            Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
        · exact hne₂ B hB'
      · intro B₁ h₁ B₂ h₂ hne; rw [Finset.mem_insert] at h₁ h₂
        rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
        · exact absurd rfl hne
        · exact hdj.mono_right (hsub₂ B₂ h₂)
        · exact hdj.symm.mono_left (hsub₂ B₁ h₁)
        · exact hdisj₂ B₁ h₁ B₂ h₂ hne
      · rw [Finset.biUnion_insert, id_eq, hun₂, hu]
  have hU_rec : ∀ (U : Finset (Fin d)) (hx₀U : x₀ ∈ U) σ₁ σ₂ π₂ p,
      p = embedU U σ₁ σ₂ π₂ → ∀ B ∈ p.2, cycleSupport p.1 x₀ ∈ B → B.biUnion id = U := by
    intro U hx₀U σ₁ σ₂ π₂ _ rfl B hB hc0
    rw [Finset.mem_insert] at hB
    rcases hB with rfl | hB'
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨_, ⟨_, _, rfl⟩, hx⟩
        rcases Finset.mem_image.1 hx with ⟨y, _, rfl⟩; exact y.prop
      · intro hx
        exact ⟨(cycleSupport σ₁ ⟨x, hx⟩).image Subtype.val,
          ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩,
          Finset.mem_image_of_mem Subtype.val (mem_cycleSupport_self σ₁ ⟨x, hx⟩)⟩
    · exfalso; rcases Finset.mem_image.1 hB' with ⟨A, _, rfl⟩
      rcases Finset.mem_image.1 hc0 with ⟨c₂, _, heq⟩
      rcases Finset.mem_image.1 (heq ▸ mem_cycleSupport_self _ x₀) with ⟨y, _, hy⟩
      exact y.prop (hy ▸ hx₀U)
  have hdisjU : Set.PairwiseDisjoint (↑Us : Set (Finset (Fin d))) fiberU := by
    intro U₁ hU₁ U₂ hU₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro p h₁ h₂
    simp only [fiberU, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at h₁ h₂
    rcases h₁ with ⟨σ₁, σ₂, π₂, _, rfl⟩; rcases h₂ with ⟨σ₁', σ₂', π₂', _, heq⟩
    have hx1 := (Finset.mem_filter.1 hU₁).2; have hx2 := (Finset.mem_filter.1 hU₂).2
    have hB1 : (allCycles σ₁).image (Finset.image Subtype.val) ∈ (embedU U₁ σ₁ σ₂ π₂).2 :=
      Finset.mem_insert_self _ _
    have hc0 : cycleSupport (embedU U₁ σ₁ σ₂ π₂).1 x₀ ∈
        (allCycles σ₁).image (Finset.image Subtype.val) := by
      obtain ⟨hu, _⟩ := mkSplitPerm_allCycles U₁ σ₁ σ₂
      have hm : (cycleSupport σ₁ ⟨x₀, hx1⟩).image Subtype.val ∈ allCycles (mkSplitPerm U₁ σ₁ σ₂) :=
        hu ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      rcases Finset.mem_image.1 hm with ⟨z, _, hz⟩
      have hxin : x₀ ∈ cycleSupport (mkSplitPerm U₁ σ₁ σ₂) z :=
        hz ▸ Finset.mem_image_of_mem _ (mem_cycleSupport_self σ₁ ⟨x₀, hx1⟩)
      change cycleSupport (mkSplitPerm U₁ σ₁ σ₂) x₀ ∈ _
      rw [cycleSupport_eq_of_mem hxin, hz]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact hne ((hU_rec U₁ hx1 σ₁ σ₂ π₂ _ rfl _ hB1 hc0).symm.trans
      (hU_rec U₂ hx2 σ₁' σ₂' π₂' _ heq.symm _ hB1 hc0))
  have hfiber_sum : ∀ U ∈ Us,
      ∑ p ∈ fiberU U, wt p = connectedPermSum U.card * asvmRawPoly (Fin (d - U.card)) := by
    intro U hU; have hx₀U : x₀ ∈ U := (Finset.mem_filter.1 hU).2
    have hmk_inj : ∀ σ₁ σ₂ σ₁' σ₂', mkSplitPerm U σ₁ σ₂ = mkSplitPerm U σ₁' σ₂' →
        σ₁ = σ₁' ∧ σ₂ = σ₂' := fun σ₁ σ₂ σ₁' σ₂' h =>
      ⟨Equiv.ext fun x => Subtype.ext (by
        have := congrFun (congrArg DFunLike.coe h) x.val
        change (if hx : x.val ∈ U then _ else _) = (if hx : x.val ∈ U then _ else _) at this
        simpa [dite_eq_left x.prop] using this),
       Equiv.ext fun x => Subtype.ext (by
        have := congrFun (congrArg DFunLike.coe h) x.val
        change (if hx : x.val ∈ U then _ else _) = (if hx : x.val ∈ U then _ else _) at this
        simpa [dite_eq_right x.prop] using this)⟩
    have hnot_in : ∀ σ₁ (π₂ : Finset (Finset (Finset {x : Fin d // x ∉ U}))),
        (allCycles σ₁).image (Finset.image Subtype.val) ∉
          π₂.image (Finset.image (Finset.image Subtype.val)) := fun σ₁ π₂ hm => by
      rcases Finset.mem_image.1 hm with ⟨A, _, hA⟩
      have hc : (cycleSupport σ₁ ⟨x₀, hx₀U⟩).image Subtype.val ∈ A.image (Finset.image Subtype.val) :=
        hA ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rcases Finset.mem_image.1 hc with ⟨c₂, _, hc₂⟩
      rcases Finset.mem_image.1 (hc₂ ▸ Finset.mem_image_of_mem _ (mem_cycleSupport_self σ₁ ⟨x₀, hx₀U⟩)) with ⟨y, _, hy⟩
      exact y.prop (hy ▸ hx₀U)
    have hd1 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm {x // x ∈ U})))
        (fun σ₁ => Finset.univ.biUnion fun σ₂ => (setPartitions (allCycles σ₂)).image (embedU U σ₁ σ₂)) := by
      intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h₁ h₂
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at h₁ h₂
      rcases h₁ with ⟨_, _, _, rfl⟩; rcases h₂ with ⟨_, _, _, he⟩
      exact hne (hmk_inj _ _ _ _ (Prod.mk.inj he).1).1.symm
    have hd2 : ∀ σ₁, Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm {x // x ∉ U})))
        (fun σ₂ => (setPartitions (allCycles σ₂)).image (embedU U σ₁ σ₂)) := by
      intro σ₁ a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h₁ h₂
      rcases Finset.mem_image.1 h₁ with ⟨_, _, rfl⟩; rcases Finset.mem_image.1 h₂ with ⟨_, _, he⟩
      exact hne (hmk_inj _ _ _ _ (Prod.mk.inj he).1).2.symm
    have hemb_inj : ∀ σ₁ σ₂, Function.Injective (embedU U σ₁ σ₂) := fun σ₁ σ₂ π₁ π₂ he => by
      have hi1 : Function.Injective (Finset.image (Subtype.val : {x : Fin d // x ∉ U} → Fin d)) :=
        Finset.image_injective Subtype.val_injective
      have hi2 := Finset.image_injective hi1
      have hi3 := Finset.image_injective hi2
      apply hi3
      have h1 := congrArg (fun S => S.erase ((allCycles σ₁).image (Finset.image Subtype.val))) (Prod.mk.inj he).2
      rwa [Finset.erase_insert (hnot_in σ₁ π₁), Finset.erase_insert (hnot_in σ₁ π₂)] at h1
    have hstep : ∑ p ∈ fiberU U, wt p =
        (∑ σ₁ : Equiv.Perm {x : Fin d // x ∈ U},
          Polynomial.C (asvmWeightGen (allCycles σ₁)) * Polynomial.X ^ ((allCycles σ₁).card - 1)) *
        asvmRawPoly {x : Fin d // x ∉ U} := by
      dsimp only [fiberU]; unfold asvmRawPoly
      rw [Finset.sum_biUnion hd1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.sum_biUnion (hd2 σ₁), Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj σ₁ σ₂ h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun π₂ hπ₂ => ?_
      dsimp only [wt, embedU]
      obtain ⟨hu, hdj⟩ := mkSplitPerm_allCycles U σ₁ σ₂
      have hi1 := Finset.image_injective (Subtype.val_injective (p := (· ∈ U)))
      have hi2 := Finset.image_injective (Subtype.val_injective (p := (· ∉ U)))
      have hii2 := Finset.image_injective hi2
      rw [hu, Finset.card_union_of_disjoint hdj, Finset.card_image_of_injective _ hi1,
          Finset.card_image_of_injective _ hi2, Finset.card_insert_of_notMem (hnot_in σ₁ π₂),
          Finset.card_image_of_injective _ hii2, Finset.prod_insert (hnot_in σ₁ π₂),
          Finset.prod_image (fun _ _ _ _ h => hii2 h), asvmWeightGen_image Subtype.val_injective]
      have hpr : ∏ B ∈ π₂, asvmWeightGen (B.image (Finset.image Subtype.val)) =
          ∏ B ∈ π₂, asvmWeightGen B :=
        Finset.prod_congr rfl fun B _ => asvmWeightGen_image Subtype.val_injective B
      have hc1_pos : 1 ≤ (allCycles σ₁).card := Finset.card_pos.2
        ⟨cycleSupport σ₁ ⟨x₀, hx₀U⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hc2_ge : π₂.card ≤ (allCycles σ₂).card := setPartitions_card_le hπ₂
      rw [hpr, map_mul, show (allCycles σ₁).card + (allCycles σ₂).card - (π₂.card + 1) =
          ((allCycles σ₁).card - 1) + ((allCycles σ₂).card - π₂.card) by omega, pow_add]; ring
    rw [hstep]
    let eq1 := Fintype.equivFinOfCardEq (Fintype.card_coe U)
    let eq2 := Fintype.equivFinOfCardEq (show Fintype.card {x : Fin d // x ∉ U} = d - U.card by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])
    congr 1
    · unfold connectedPermSum
      refine Fintype.sum_equiv (Equiv.permCongr eq1) _ _ fun σ₁ => ?_
      dsimp only
      rw [← allCycles_eq_permCycles, allCycles_permCongr eq1 σ₁,
          Finset.card_image_of_injective _ (Finset.image_injective eq1.injective),
          ← asvmWeightGen_image eq1.injective (allCycles σ₁)]
      unfold asvmWeightGen
      have hsum := allCycles_sum_card (Equiv.permCongr eq1 σ₁)
      rw [allCycles_permCongr eq1 σ₁, Fintype.card_fin] at hsum
      rw [hsum, Finset.card_image_of_injective _ (Finset.image_injective eq1.injective)]
    · exact asvmRawPoly_congr eq2
  have hcard_Us : ∀ k ∈ Finset.Icc 1 d,
      (Us.filter fun U => U.card = k).card = (d - 1).choose (k - 1) := by
    intro k hk; have hk' := Finset.mem_Icc.1 hk
    have : (Us.filter fun U => U.card = k).card = ((Finset.univ.erase x₀).powersetCard (k - 1)).card :=
      Finset.card_bij (fun U _ => U.erase x₀)
        (fun U hU => by
          have ⟨hUm, hUc⟩ := Finset.mem_filter.1 hU
          exact Finset.mem_powersetCard.2 ⟨Finset.erase_subset_erase x₀ (Finset.subset_univ _),
            by rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hUm).2, hUc]⟩)
        (fun U₁ h₁ U₂ h₂ heq => by
          rw [← Finset.insert_erase (Finset.mem_filter.1 (Finset.mem_filter.1 h₁).1).2,
              ← Finset.insert_erase (Finset.mem_filter.1 (Finset.mem_filter.1 h₂).1).2, heq])
        (fun V hV => by
          have ⟨hVs, hVc⟩ := Finset.mem_powersetCard.1 hV
          have hnot : x₀ ∉ V := fun h => (Finset.mem_erase.1 (hVs h)).1 rfl
          exact ⟨insert x₀ V, Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.mem_insert_self _ _⟩,
            by rw [Finset.card_insert_of_notMem hnot, hVc]; omega⟩, Finset.erase_insert hnot⟩)
    rw [this, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
  rw [hraw_eq, hpartU, Finset.sum_biUnion hdisjU, Finset.sum_congr rfl hfiber_sum,
      ← Finset.sum_fiberwise_of_maps_to (s := Us) (t := Finset.Icc 1 d) (g := Finset.card)
        (fun U hU => Finset.mem_Icc.2 ⟨Finset.card_pos.2 ⟨x₀, (Finset.mem_filter.1 hU).2⟩,
          le_trans (Finset.card_le_univ _) (by simp)⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_congr rfl fun U hU => by rw [(Finset.mem_filter.1 hU).2],
      Finset.sum_const, hcard_Us k hk, nsmul_eq_mul, map_natCast]

/-- Exponential formula via `FPoly_ode`: `d!⁻¹ · asvmRawPoly (Fin d) = FPoly d`. -/
theorem asvmNormPoly_eq_FPoly (d : ℕ) :
    Polynomial.C ((d.factorial : ℚ)⁻¹) * asvmRawPoly (Fin d) = FPoly d := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · rw [FPoly_zero]; unfold asvmRawPoly
      have h0 : ∀ σ : Equiv.Perm (Fin 0), allCycles σ = ∅ := fun σ => by
        ext c; simp only [allCycles, Finset.mem_image, Finset.notMem_empty, iff_false, not_exists]
        intro x; exact Fin.elim0 x
      rw [Finset.sum_eq_single 1]
      · have hsp : setPartitions (∅ : Finset (Finset (Fin 0))) = {∅} := by
          ext π; rw [mem_setPartitions, Finset.mem_singleton]
          constructor
          · rintro ⟨hsub, hne, _, _⟩
            ext B; simp only [Finset.notMem_empty, iff_false]; intro hB
            obtain ⟨x, hx⟩ := hne B hB; exact Finset.notMem_empty x (hsub B hB hx)
          · rintro rfl; simp
        simp [h0 1, hsp]
      · intro σ _ hne; exfalso; apply hne; ext x; exact Fin.elim0 x
      · intro hn; exact absurd (Finset.mem_univ 1) hn
    · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hode : Polynomial.C (d : ℚ) * (Polynomial.C ((d.factorial : ℚ)⁻¹) * asvmRawPoly (Fin d)) =
          ∑ k ∈ Finset.Icc 1 d, Polynomial.C (k : ℚ) * KPoly k * FPoly (d - k) := by
        rw [asvmRawPoly_step hd, ← mul_assoc, ← map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_Icc.1 hk
        have hL12 : connectedPermSum k = Polynomial.C (k.factorial : ℚ) * KPoly k := by
          rw [← lemma12_connected_cycle_index k hk'.1, ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), map_one, one_mul]
        have hih : asvmRawPoly (Fin (d - k)) = Polynomial.C ((d - k).factorial : ℚ) * FPoly (d - k) := by
          rw [← ih (d - k) (by omega), ← mul_assoc, ← map_mul,
              mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), map_one, one_mul]
        have hch : (d - 1).choose (k - 1) * (k - 1).factorial * (d - k).factorial = (d - 1).factorial := by
          rw [show d - k = (d - 1) - (k - 1) by omega]
          exact Nat.choose_mul_factorial_mul_factorial (by omega)
        have hcoeff_eq : (d : ℚ) * (d.factorial : ℚ)⁻¹ * ((d - 1).choose (k - 1) : ℚ) *
            (k.factorial : ℚ) * ((d - k).factorial : ℚ) = (k : ℚ) := by
          have hdf : (d.factorial : ℚ) = (d : ℚ) * ((d - 1).factorial : ℚ) := by
            exact_mod_cast (Nat.mul_factorial_pred (by omega : d ≠ 0)).symm
          have hkf : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
            exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
          have hchq : ((d - 1).choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ) *
              ((d - k).factorial : ℚ) = ((d - 1).factorial : ℚ) := by exact_mod_cast hch
          have hdne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          have hdmne : ((d - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
          rw [hdf, hkf]; field_simp [hdne, hdmne]; linear_combination (k : ℚ) * hchq
        rw [hL12, hih]
        calc Polynomial.C ((d : ℚ) * (d.factorial : ℚ)⁻¹) *
              (Polynomial.C ((d - 1).choose (k - 1) : ℚ) *
                (Polynomial.C (k.factorial : ℚ) * KPoly k *
                  (Polynomial.C ((d - k).factorial : ℚ) * FPoly (d - k))))
            = Polynomial.C ((d : ℚ) * (d.factorial : ℚ)⁻¹ * ((d - 1).choose (k - 1) : ℚ) *
                (k.factorial : ℚ) * ((d - k).factorial : ℚ)) * KPoly k * FPoly (d - k) := by
                simp only [map_mul]; ring
          _ = _ := by rw [hcoeff_eq]
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.2 (Nat.cast_ne_zero.2 (by omega)))
        (hode.trans (FPoly_ode hd).symm)

/-- **Conditional Ehrhart Polynomial Wrapper (`v2` eq. `(16)` under `ASVMTheorem11Hypothesis`):** -/
theorem asvm_ehrhart_poly (h_asvm : ASVMTheorem11Hypothesis) (d : ℕ) (hd : 1 ≤ d) (m : ℕ) :
    ((permLatticePts d m).card : ℚ) =
      ∑ q ∈ Finset.range d, (2 : ℚ) ^ q * C_coeff d q * (m : ℚ) ^ q := by
  have ht8 := (theorem8_lattice_equiv d hd m).2.2.2
  have hburn : (d.factorial : ℚ) * ((chainLatticePts d m).card : ℚ) =
      ∑ σ : Equiv.Perm (Fin d), ((fixedFullPermLatticePts d m σ).card : ℚ) := by
    exact_mod_cast burnside_chain_eq_sum_fixed d m
  have hev : (Polynomial.C ((d.factorial : ℚ)⁻¹) * asvmRawPoly (Fin d)).eval ((2 * m : ℕ) : ℚ) =
      ((d.factorial : ℚ)⁻¹) * ∑ σ : Equiv.Perm (Fin d), asvmCycleSum d m σ := by
    unfold asvmRawPoly asvmCycleSum
    have hev1 : (∑ σ : Equiv.Perm (Fin d), ∑ π ∈ setPartitions (allCycles σ),
          Polynomial.C (∏ B ∈ π, asvmWeightGen B) * Polynomial.X ^ ((allCycles σ).card - π.card)).eval
          ((2 * m : ℕ) : ℚ) =
        ∑ σ : Equiv.Perm (Fin d), (∑ π ∈ setPartitions (allCycles σ),
          Polynomial.C (∏ B ∈ π, asvmWeightGen B) * Polynomial.X ^ ((allCycles σ).card - π.card)).eval
          ((2 * m : ℕ) : ℚ) := map_sum (Polynomial.evalRingHom ((2 * m : ℕ) : ℚ)) _ _
    rw [Polynomial.eval_mul, Polynomial.eval_C, hev1]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    have hev2 : (∑ π ∈ setPartitions (allCycles σ),
          Polynomial.C (∏ B ∈ π, asvmWeightGen B) * Polynomial.X ^ ((allCycles σ).card - π.card)).eval
          ((2 * m : ℕ) : ℚ) =
        ∑ π ∈ setPartitions (allCycles σ),
          (Polynomial.C (∏ B ∈ π, asvmWeightGen B) * Polynomial.X ^ ((allCycles σ).card - π.card)).eval
          ((2 * m : ℕ) : ℚ) := map_sum (Polynomial.evalRingHom ((2 * m : ℕ) : ℚ)) _ _
    rw [hev2, allCycles_eq_permCycles σ]
    dsimp only
    refine Finset.sum_congr rfl fun π _ => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        asvmWeightGen, asvmBlockWeight]
  have hfac_ne : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
  have hcard_eq : ((permLatticePts d m).card : ℚ) = (FPoly d).eval ((2 * m : ℕ) : ℚ) := by
    rw [ht8, ← asvmNormPoly_eq_FPoly d, hev]
    simp_rw [← h_asvm d hd m]
    rw [← hburn, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
  have hdeg : (FPoly d).natDegree < d := lt_of_le_of_lt (FPoly_natDegree_le hd) (Nat.sub_lt hd Nat.zero_lt_one)
  rw [hcard_eq, Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun q _ => by unfold C_coeff; push_cast; ring

/-! ### 4. Unconditional Small Lattice-Point Counts (`{1,2,3,4} × {0,1,2} ∪ {(3,3)}`) -/

private lemma KPoly_small :
    KPoly 1 = 1 ∧
    KPoly 2 = Polynomial.C (1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ) * Polynomial.X ∧
    KPoly 3 = Polynomial.C (1 / 3 : ℚ) + Polynomial.C (1 / 2 : ℚ) * Polynomial.X +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 ∧
    KPoly 4 = Polynomial.C (1 / 4 : ℚ) + Polynomial.C (7 / 12 : ℚ) * Polynomial.X +
      Polynomial.X ^ 2 + Polynomial.C (2 / 3 : ℚ) * Polynomial.X ^ 3 := by
  have hd1 : Nat.divisors 1 = {1} := by decide
  have hd2 : Nat.divisors 2 = {1, 2} := by decide
  have hd3 : Nat.divisors 3 = {1, 3} := by decide
  have hd4 : Nat.divisors 4 = {1, 2, 4} := by decide
  have hp1 : Nat.totient 1 = 1 := by decide
  have hp2 : Nat.totient 2 = 1 := by decide
  have hp3 : Nat.totient 3 = 2 := by decide
  have hp4 : Nat.totient 4 = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply poly_eq_of_eval_ne 0; intro x _; unfold KPoly binomPoly
    simp [hd1, hp1]
  · apply poly_eq_of_eval_ne 0; intro x _; unfold KPoly binomPoly
    simp [hd2, hp1, hp2]; ring
  · apply poly_eq_of_eval_ne 0; intro x _; unfold KPoly binomPoly
    simp [hd3, hp1, hp3, Finset.prod_range_succ]; ring
  · apply poly_eq_of_eval_ne 0; intro x _; unfold KPoly binomPoly
    simp [hd4, hp1, hp2, hp4, Finset.prod_range_succ, Nat.factorial]; ring

lemma FPoly_small :
    FPoly 1 = 1 ∧
    FPoly 2 = 1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X ∧
    FPoly 3 = 1 + Polynomial.X + Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 ∧
    FPoly 4 = 1 + Polynomial.C (19 / 12 : ℚ) * Polynomial.X +
      Polynomial.C (13 / 8 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (2 / 3 : ℚ) * Polynomial.X ^ 3 := by
  obtain ⟨hk1, hk2, hk3, hk4⟩ := KPoly_small
  have h1 : FPoly 1 = 1 := by
    have := FPoly_ode (d := 1) (by decide)
    simp [hk1, FPoly_zero] at this; exact this
  have h2 : FPoly 2 = 1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X := by
    apply poly_eq_of_eval_ne 0; intro x _
    have h := congrArg (Polynomial.eval x) (FPoly_ode (d := 2) (by decide))
    rw [show Finset.Icc 1 2 = {1, 2} by decide] at h
    simp [hk1, hk2, h1, FPoly_zero] at h ⊢; linarith
  have h3 : FPoly 3 = 1 + Polynomial.X + Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 := by
    apply poly_eq_of_eval_ne 0; intro x _
    have h := congrArg (Polynomial.eval x) (FPoly_ode (d := 3) (by decide))
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
    simp [hk1, hk2, hk3, h1, h2, FPoly_zero] at h ⊢; linarith
  have h4 : FPoly 4 = 1 + Polynomial.C (19 / 12 : ℚ) * Polynomial.X +
      Polynomial.C (13 / 8 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (2 / 3 : ℚ) * Polynomial.X ^ 3 := by
    apply poly_eq_of_eval_ne 0; intro x _
    have h := congrArg (Polynomial.eval x) (FPoly_ode (d := 4) (by decide))
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide] at h
    simp [hk1, hk2, hk3, hk4, h1, h2, h3, FPoly_zero] at h ⊢; linarith
  exact ⟨h1, h2, h3, h4⟩

private def countRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countRange f n + f n

private lemma countRange_eq_sum (f : ℕ → ℕ) (n : ℕ) :
    countRange f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ r ih => rw [countRange, ih, Finset.sum_range_succ]

private def countChain3Fast (m : ℕ) : ℕ :=
  countRange (fun a => countRange (fun b =>
    if a ≤ b ∧ 2 * m ≤ a + b ∧ a + 2 * b ≤ 6 * m then 1 else 0) (3 * m + 1)) (2 * m + 1)

private def countChain4Fast (m : ℕ) : ℕ :=
  countRange (fun a => countRange (fun b => countRange (fun c =>
    if a ≤ b ∧ b ≤ c ∧ 2 * m ≤ a + b ∧ 6 * m ≤ a + b + c ∧ a + b + 2 * c ≤ 12 * m
    then 1 else 0) (6 * m + 1)) (4 * m + 1)) (3 * m + 1)

private lemma card_chain1 (m : ℕ) : (chainLatticePts 1 m).card = 1 := by
  have heq : chainLatticePts 1 m = {0} := by
    ext a; rw [(theorem8_lattice_equiv 1 (by decide) m).2.2.1, Finset.mem_singleton]
    exact ⟨fun ha => funext fun i => by fin_cases i; have h := ha.2.1; simp at h; exact h,
      fun h => by subst h; exact ⟨fun _ _ _ => le_refl 0, by simp, fun k h1 h2 => by omega⟩⟩
  rw [heq, Finset.card_singleton]

private lemma card_chain2 (m : ℕ) : (chainLatticePts 2 m).card = m + 1 := by
  have hf1 : Finset.univ.filter (fun i : Fin 2 => i.val < 1) = {0} := by decide
  have hmem : ∀ a : Fin 2 → ℤ, a ∈ chainLatticePts 2 m ↔
      0 ≤ a 0 ∧ a 0 ≤ a 1 ∧ a 0 + a 1 = 2 * (m : ℤ) := fun a => by
    rw [(theorem8_lattice_equiv 2 (by decide) m).2.2.1]; constructor
    · intro ⟨hm, hs, hp⟩
      refine ⟨?_, Int.cast_le.1 (show (a 0 : ℝ) ≤ a 1 from hm (by decide)), ?_⟩
      · have := hp 1 (by decide) (by decide); rw [hf1, Finset.sum_singleton] at this
        exact Int.cast_le (R := ℝ).1 (by simpa using this)
      · rw [Fin.sum_univ_two] at hs
        exact Int.cast_injective (α := ℝ) (by push_cast at hs ⊢; linarith)
    · rintro ⟨h0, h01, hs⟩
      refine ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all,
        by rw [Fin.sum_univ_two]; exact_mod_cast (by omega : a 0 + a 1 = ((m * 2 * 1 : ℕ) : ℤ)),
        fun k h1 h2 => ?_⟩
      have hk : k = 1 := by omega
      subst hk; rw [hf1, Finset.sum_singleton]; simpa using (Int.cast_nonneg h0 : (0 : ℝ) ≤ a 0)
  have hbij : (chainLatticePts 2 m).card = (Finset.Icc 0 m).card :=
    Finset.card_bij (fun a _ => (a 0).toNat)
      (fun a ha => by obtain ⟨h0, h01, hs⟩ := (hmem a).1 ha; exact Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩)
      (fun a₁ h₁ a₂ h₂ heq => by
        obtain ⟨h0, _, s1⟩ := (hmem a₁).1 h₁; obtain ⟨h0', _, s2⟩ := (hmem a₂).1 h₂
        have ha0 : a₁ 0 = a₂ 0 := by omega
        ext i; fin_cases i <;> dsimp <;> omega)
      (fun t ht => by
        have htm := (Finset.mem_Icc.1 ht).2
        refine ⟨![(t : ℤ), ((2 * m - t : ℕ) : ℤ)], (hmem _).2 ?_, by simp⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
  rw [hbij, Nat.card_Icc]; omega

private lemma card_chain3 (m : ℕ) : (chainLatticePts 3 m).card = countChain3Fast m := by
  have hf1 : Finset.univ.filter (fun i : Fin 3 => i.val < 1) = {0} := by decide
  have hf2 : Finset.univ.filter (fun i : Fin 3 => i.val < 2) = {0, 1} := by decide
  have hmem : ∀ a : Fin 3 → ℤ, a ∈ chainLatticePts 3 m ↔
      0 ≤ a 0 ∧ a 0 ≤ a 1 ∧ a 1 ≤ a 2 ∧ a 0 + a 1 + a 2 = 6 * (m : ℤ) ∧
      2 * (m : ℤ) ≤ a 0 + a 1 := fun a => by
    rw [(theorem8_lattice_equiv 3 (by decide) m).2.2.1]; constructor
    · intro ⟨hm, hs, hp⟩
      refine ⟨?_, Int.cast_le.1 (show (a 0 : ℝ) ≤ a 1 from hm (by decide)),
        Int.cast_le.1 (show (a 1 : ℝ) ≤ a 2 from hm (by decide)), ?_, ?_⟩
      · have := hp 1 (by decide) (by decide); rw [hf1, Finset.sum_singleton] at this
        exact Int.cast_le (R := ℝ).1 (by simpa using this)
      · rw [Fin.sum_univ_three] at hs
        exact Int.cast_injective (α := ℝ) (by push_cast at hs ⊢; linarith)
      · have := hp 2 (by decide) (by decide); rw [hf2, Finset.sum_pair (by decide)] at this
        exact Int.cast_le (R := ℝ).1 (by push_cast at this ⊢; linarith)
    · rintro ⟨h0, h01, h12, hs, hp2⟩
      refine ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all; exact_mod_cast (by omega : a 0 ≤ a 2),
        by rw [Fin.sum_univ_three]; exact_mod_cast (by omega : a 0 + a 1 + a 2 = ((m * 3 * 2 : ℕ) : ℤ)),
        fun k h1 h2 => ?_⟩
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · rw [hf1, Finset.sum_singleton]; simpa using (Int.cast_nonneg h0 : (0 : ℝ) ≤ a 0)
      · rw [hf2, Finset.sum_pair (by decide)]
        exact_mod_cast (by omega : ((m * 2 * 1 : ℕ) : ℤ) ≤ a 0 + a 1)
  have hsum_eq : countChain3Fast m =
      ((Finset.range (2 * m + 1) ×ˢ Finset.range (3 * m + 1)).filter fun p =>
        p.1 ≤ p.2 ∧ 2 * m ≤ p.1 + p.2 ∧ p.1 + 2 * p.2 ≤ 6 * m).card := by
    unfold countChain3Fast
    simp_rw [countRange_eq_sum]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [hsum_eq]
  refine Finset.card_bij (fun a _ => ((a 0).toNat, (a 1).toNat))
    (fun a ha => by
      obtain ⟨h0, h01, h12, hs, hp2⟩ := (hmem a).1 ha
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
    (fun a₁ h₁ a₂ h₂ heq => by
      obtain ⟨p0, p1, _, s1, _⟩ := (hmem a₁).1 h₁
      obtain ⟨q0, q1, _, s2, _⟩ := (hmem a₂).1 h₂
      have ⟨e1, e2⟩ := Prod.mk.inj heq
      ext i; fin_cases i <;> dsimp <;> omega)
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨![(p.1 : ℤ), (p.2 : ℤ), ((6 * m - p.1 - p.2 : ℕ) : ℤ)], (hmem _).2 ?_, by ext <;> simp⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)

private lemma card_chain4 (m : ℕ) : (chainLatticePts 4 m).card = countChain4Fast m := by
  have hf1 : Finset.univ.filter (fun i : Fin 4 => i.val < 1) = {0} := by decide
  have hf2 : Finset.univ.filter (fun i : Fin 4 => i.val < 2) = {0, 1} := by decide
  have hf3 : Finset.univ.filter (fun i : Fin 4 => i.val < 3) = {0, 1, 2} := by decide
  have hmem : ∀ a : Fin 4 → ℤ, a ∈ chainLatticePts 4 m ↔
      0 ≤ a 0 ∧ a 0 ≤ a 1 ∧ a 1 ≤ a 2 ∧ a 2 ≤ a 3 ∧
      a 0 + a 1 + a 2 + a 3 = 12 * (m : ℤ) ∧
      2 * (m : ℤ) ≤ a 0 + a 1 ∧ 6 * (m : ℤ) ≤ a 0 + a 1 + a 2 := fun a => by
    rw [(theorem8_lattice_equiv 4 (by decide) m).2.2.1]; constructor
    · intro ⟨hm, hs, hp⟩
      refine ⟨?_, Int.cast_le.1 (show (a 0 : ℝ) ≤ a 1 from hm (by decide)),
        Int.cast_le.1 (show (a 1 : ℝ) ≤ a 2 from hm (by decide)),
        Int.cast_le.1 (show (a 2 : ℝ) ≤ a 3 from hm (by decide)), ?_, ?_, ?_⟩
      · have := hp 1 (by decide) (by decide); rw [hf1, Finset.sum_singleton] at this
        exact Int.cast_le (R := ℝ).1 (by simpa using this)
      · rw [Fin.sum_univ_four] at hs
        exact Int.cast_injective (α := ℝ) (by push_cast at hs ⊢; linarith)
      · have := hp 2 (by decide) (by decide); rw [hf2, Finset.sum_pair (by decide)] at this
        exact Int.cast_le (R := ℝ).1 (by push_cast at this ⊢; linarith)
      · have := hp 3 (by decide) (by decide); rw [hf3] at this
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true] at this
        exact Int.cast_le (R := ℝ).1 (by push_cast at this ⊢; linarith)
    · rintro ⟨h0, h01, h12, h23, hs, hp2, hp3⟩
      refine ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all <;> exact_mod_cast (by omega : a _ ≤ a _),
        by rw [Fin.sum_univ_four]; exact_mod_cast (by omega : a 0 + a 1 + a 2 + a 3 = ((m * 4 * 3 : ℕ) : ℤ)),
        fun k h1 h2 => ?_⟩
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
      · rw [hf1, Finset.sum_singleton]; simpa using (Int.cast_nonneg h0 : (0 : ℝ) ≤ a 0)
      · rw [hf2, Finset.sum_pair (by decide)]
        exact_mod_cast (by omega : ((m * 2 * 1 : ℕ) : ℤ) ≤ a 0 + a 1)
      · rw [hf3]
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true]
        exact_mod_cast (by omega : ((m * 3 * (3 - 1) : ℕ) : ℤ) ≤ a 0 + (a 1 + a 2))
  have hsum_eq : countChain4Fast m =
      (((Finset.range (3 * m + 1) ×ˢ Finset.range (4 * m + 1)) ×ˢ Finset.range (6 * m + 1)).filter fun p =>
        p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ p.2 ∧ 2 * m ≤ p.1.1 + p.1.2 ∧
        6 * m ≤ p.1.1 + p.1.2 + p.2 ∧ p.1.1 + p.1.2 + 2 * p.2 ≤ 12 * m).card := by
    unfold countChain4Fast
    simp_rw [countRange_eq_sum]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  rw [hsum_eq]
  refine Finset.card_bij (fun a _ => (((a 0).toNat, (a 1).toNat), (a 2).toNat))
    (fun a ha => by
      obtain ⟨h0, h01, h12, h23, hs, hp2, hp3⟩ := (hmem a).1 ha
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
    (fun a₁ h₁ a₂ h₂ heq => by
      obtain ⟨_, _, _, _, _, _, _⟩ := (hmem a₁).1 h₁
      obtain ⟨_, _, _, _, _, _, _⟩ := (hmem a₂).1 h₂
      have ⟨e12, e3⟩ := Prod.mk.inj heq; have ⟨e1, e2⟩ := Prod.mk.inj e12
      ext i; fin_cases i <;> dsimp <;> omega)
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨![(p.1.1 : ℤ), (p.1.2 : ℤ), (p.2 : ℤ), ((12 * m - p.1.1 - p.1.2 - p.2 : ℕ) : ℤ)],
        (hmem _).2 ?_, by simp⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)

/-- **Unconditional Small Lattice-Point Counts (no external hypothesis):**
    Matches `|m P_d ∩ ℤ^d| = ∑_{q<d} 2^q C_{d,q} m^q` on `{1,2,3,4} × {0,1,2} ∪ {(3,3)}`. -/
theorem small_lattice_counts :
    (∀ d ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ m ∈ ({0, 1, 2} : Finset ℕ),
      ((permLatticePts d m).card : ℚ) =
        ∑ q ∈ Finset.range d, (2 : ℚ) ^ q * C_coeff d q * (m : ℚ) ^ q) ∧
    (((permLatticePts 3 3).card : ℚ) =
      ∑ q ∈ Finset.range 3, (2 : ℚ) ^ q * C_coeff 3 q * (3 : ℚ) ^ q) := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := FPoly_small
  have hc3 : countChain3Fast 0 = 1 ∧ countChain3Fast 1 = 5 ∧
      countChain3Fast 2 = 13 ∧ countChain3Fast 3 = 25 := by decide
  have hc4 : countChain4Fast 0 = 1 ∧ countChain4Fast 1 = 16 ∧ countChain4Fast 2 = 76 := by decide
  have hsum : ∀ d (hd : 1 ≤ d) (m : ℕ),
      ∑ q ∈ Finset.range d, (2 : ℚ) ^ q * C_coeff d q * (m : ℚ) ^ q =
        (FPoly d).eval ((2 * m : ℕ) : ℚ) := fun d hd m => by
    have hdeg := lt_of_le_of_lt (FPoly_natDegree_le hd) (Nat.sub_lt hd Nat.zero_lt_one)
    rw [Polynomial.eval_eq_sum_range' hdeg]
    refine Finset.sum_congr rfl fun q _ => by unfold C_coeff; push_cast; ring
  constructor
  · intro d hd m hm
    have hd1 : 1 ≤ d := by fin_cases hd <;> decide
    rw [(theorem8_lattice_equiv d hd1 m).2.2.2, hsum d hd1 m]
    fin_cases hd <;> fin_cases hm <;>
      simp [card_chain1, card_chain2, card_chain3, card_chain4, hc3, hc4, hf1, hf2, hf3, hf4] <;>
      norm_num
  · have h33 := hsum 3 (by decide) 3
    simp only [Nat.cast_ofNat] at h33
    rw [(theorem8_lattice_equiv 3 (by decide) 3).2.2.2, h33, card_chain3, hc3.2.2.2, hf3]
    norm_num

end Permutahedra132213.ASVMBridge
