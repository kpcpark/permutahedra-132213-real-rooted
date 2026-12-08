import Permutahedra132213

/-!
# Standalone Specification Sanity & Edge-Case Checks (`scripts/specification_checks.lean`)

Machine-checked companion to `REVIEW_GUIDE.md` ("Specification Sanity Checks & Implicit Conventions"),
verifying:
1. Bounding-box completeness for `fullPermutahedronLatticePts` (`a ∈ fullPermutahedronLatticePts d m
   ↔ (fun i => (a i : ℝ)) ∈ dilatedFullPermutahedron d m`), complementing the analogous clauses
   for `permLatticePts` and `chainLatticePts` already inside `MainTheorem4Statement`.
2. Positive examples and negative trap counterexamples matching `arXiv:2609.06096v2` §1, §6, §10.
3. Dual-definition / boundary equivalences (`latticeEquivMap` vs `latticeEquivMapDilate d 1`,
   `weightedTail d r 0`, singleton `asvmBlockWeight`, `cCentral n = (PKernel n).eval 0`).
4. Primary-source small-dimension reproductions (Lemma 5, Table 1 normalized volumes `H_d(1)`).
-/

namespace Permutahedra132213.SpecChecks

open Polynomial Finset

/-! ### 1. Bounding-Box Completeness for `fullPermutahedronLatticePts` -/

theorem fullPermutahedron_subset_box (d : ℕ) :
    fullPermutahedron d ⊆
      Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) ((d - 1 : ℕ) : ℝ) := by
  apply convexHull_min
  · rintro _ ⟨σ, rfl⟩ i _
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact Nat.cast_le.2 (Nat.le_sub_one_of_lt (σ i).isLt)
  · exact convex_pi fun _ _ => convex_Icc _ _

theorem fullPermutahedronLatticePts_mem_iff (d m : ℕ) (a : Fin d → ℤ) :
    a ∈ fullPermutahedronLatticePts d m ↔
      (fun i => (a i : ℝ)) ∈ dilatedFullPermutahedron d m := by
  classical
  unfold fullPermutahedronLatticePts
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun ha => ⟨?_, ha⟩⟩
  rcases ha with ⟨x, hx, hxa⟩
  have hbox := fullPermutahedron_subset_box d hx
  intro i
  have hxi := hbox i (Set.mem_univ i)
  have heq : (a i : ℝ) = (2 * m : ℝ) * x i := (congrFun hxa i).symm
  have hm0 : (0 : ℝ) ≤ (2 * m : ℝ) := by positivity
  constructor
  · have : (0 : ℝ) ≤ (a i : ℝ) := by rw [heq]; exact mul_nonneg hm0 hxi.1
    exact_mod_cast this
  · have hle : (a i : ℝ) ≤ ((2 * m * (d - 1) : ℕ) : ℝ) := by
      rw [heq]; push_cast
      have := mul_le_mul_of_nonneg_left hxi.2 hm0
      linarith
    exact_mod_cast hle

/-! ### 2. Positive Examples & Negative Trap Counterexamples -/

/-- `123` (identity permutation on `Fin 3`) avoids both `132` and `213`. -/
theorem id3_in_av132213 : (1 : Equiv.Perm (Fin 3)) ∈ av132213 3 := by
  unfold av132213
  rw [@Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rintro ⟨f, hf, hord⟩
    have h12 : pat132 2 < pat132 1 := by decide
    have hlt := (hord 2 1).1 h12
    have hmono : f 1 < f 2 := hf (by decide)
    simp at hlt
    exact lt_asymm hmono hlt
  · rintro ⟨f, hf, hord⟩
    have h01 : pat213 1 < pat213 0 := by decide
    have hlt := (hord 1 0).1 h01
    have hmono : f 0 < f 1 := hf (by decide)
    simp at hlt
    exact lt_asymm hmono hlt

/-- Trap counterexample from `arXiv:2609.06096v2` §1: `2413` contains `132` via subsequence `(2, 4, 3)`. -/
def perm2413 : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

theorem perm2413_not_avoids_132 : ¬ AvoidsPat pat132 perm2413 := by
  unfold AvoidsPat ContainsPat
  intro h; apply h
  refine ⟨![0, 1, 3], ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i j; fin_cases i <;> fin_cases j <;> decide

theorem pat132_not_in_av132213 : pat132 ∉ av132213 3 := by
  unfold av132213
  rw [@Finset.mem_filter]
  rintro ⟨_, h, _⟩
  exact h ⟨id, strictMono_id, fun _ _ => Iff.rfl⟩

theorem pat213_not_in_av132213 : pat213 ∉ av132213 3 := by
  unfold av132213
  rw [@Finset.mem_filter]
  rintro ⟨_, _, h⟩
  exact h ⟨id, strictMono_id, fun _ _ => Iff.rfl⟩

/-- Trap counterexample (`v2` Lemma 15 sharpness): `c = 1/3 > 2 - √3` breaks compatibility at `d = 4`. -/
theorem repair_incompatible_at_one_third :
    ¬ IsCompatibleFamily (repairFamily 4 (1 / 3 : ℝ)) := by
  apply mainTheorem4_proved.2.1
  unfold cStar
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

/-- Trap counterexample (`v2` §10 single-repair `R = 2` at `d = 1215`, `c = c_*`): excluded from cone. -/
theorem single_repair_d1215_excluded :
    ¬ InNonnegCone (finiteRepairFamily 1215 2 cStar) (HPoly 1215) := by
  intro hmem
  have hcs0 : 0 ≤ cStar := by
    unfold cStar
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  apply mainTheorem2_proved.2.2.2.2.1 cStar hcs0
  rcases hmem with ⟨s, w, hsub, hw, heq⟩
  refine ⟨s, w, ?_, hw, heq⟩
  intro f hf
  rcases hsub hf with hA | ⟨r, hr2, hrm, rfl⟩
  · exact Or.inl hA
  · exact Or.inr ⟨r, hr2, by omega, rfl⟩

/-- Trap counterexample (unique repeated root at `d = 3`): `H_3(t) = (t + 1)^2` is NOT simple. -/
theorem HPoly_three_not_simple : ¬ HasSimpleNegativeRoots (HPoly 3) := by
  have hH3 : HPoly 3 = (X + 1) ^ 2 := mainTheorem1_proved.2.2.1
  rw [hH3]
  rintro ⟨_, r, hmono, hr⟩
  have hdeg : ((X + 1 : Polynomial ℝ) ^ 2).natDegree = 2 := by compute_degree!
  have h0 := (hr ⟨0, by omega⟩).2
  have h1 := (hr ⟨1, by omega⟩).2
  simp only [eval_pow, eval_add, eval_X, eval_one, sq_eq_zero_iff] at h0 h1
  have hlt : r ⟨0, by omega⟩ < r ⟨1, by omega⟩ := hmono (Fin.mk_lt_mk.2 (by omega))
  linarith

/-! ### 3. Dual-Definition & Edge-Case Equivalences -/

theorem latticeEquivMap_eq_dilate_one (d : ℕ) (x : Fin d → ℝ) :
    latticeEquivMap d x = latticeEquivMapDilate d 1 x := by
  funext i; unfold latticeEquivMap latticeEquivMapDilate; simp

theorem weightedTail_at_zero (d r : ℕ) (hr : r ≤ d - 2) :
    weightedTail d r 0 = (a_coeff d r : ℝ) := by
  unfold weightedTail
  rw [Finset.sum_eq_single r]
  · simp
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    have hpos : 0 < j - r := by omega
    simp [zero_pow hpos.ne']
  · intro h; exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hr⟩) h

theorem asvmBlockWeight_singleton {d : ℕ} {c : Finset (Fin d)} (hc : c.Nonempty) :
    asvmBlockWeight ({c} : Finset (Finset (Fin d))) = 1 := by
  unfold asvmBlockWeight
  have hpos : (0 : ℚ) < (c.card : ℚ) := Nat.cast_pos.2 hc.card_pos
  simp [Finset.gcd_singleton]
  exact mul_inv_cancel₀ hpos.ne'

theorem PKernel_eval_zero_eq_cCentral {n : ℕ} (hn : 1 ≤ n) :
    (PKernel n).eval 0 = cCentral n := by
  unfold PKernel cCentral
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte, eval_mul, eval_C, eval_prod, eval_add, eval_X, mul_zero, add_zero]
  have hprod : (∏ q ∈ Finset.Ico 1 n, (2 * n - q : ℕ)) * Nat.factorial n = Nat.factorial (2 * n - 1) := by
    have h := Finset.prod_Ico_id_eq_factorial (2 * n - 1)
    have hsplit : Finset.Ico 1 (2 * n) = Finset.Ico 1 (n + 1) ∪ Finset.Ico (n + 1) (2 * n) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Ico 1 (n + 1)) (Finset.Ico (n + 1) (2 * n)) :=
      Finset.disjoint_left.2 fun k h1 h2 => by simp only [Finset.mem_Ico] at h1 h2; omega
    have hbij : ∏ q ∈ Finset.Ico 1 n, (2 * n - q) = ∏ k ∈ Finset.Ico (n + 1) (2 * n), k := by
      refine Finset.prod_bij (fun q _ => 2 * n - q) ?_ ?_ ?_ ?_
      · intro q hq; rw [Finset.mem_Ico] at hq ⊢; omega
      · intro q1 hq1 q2 hq2 heq; rw [Finset.mem_Ico] at hq1 hq2; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨2 * n - k, Finset.mem_Ico.2 (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij, mul_comm, ← Finset.prod_Ico_id_eq_factorial n, ← Finset.prod_union hdj, ← hsplit]
    rw [show 2 * n = (2 * n - 1) + 1 by omega]
    exact Finset.prod_Ico_id_eq_factorial (2 * n - 1)
  have hcast : (∏ q ∈ Finset.Ico 1 n, ((2 * n - q : ℕ) : ℚ)) =
      ((∏ q ∈ Finset.Ico 1 n, (2 * n - q : ℕ) : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast]
  have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have h2n : 2 * n - n = n := by omega
  rw [h2n] at hch
  have hfac_n : n * Nat.factorial (n - 1) = Nat.factorial n := Nat.mul_factorial_pred hn0
  have hfac_2n : 2 * n * Nat.factorial (2 * n - 1) = Nat.factorial (2 * n) :=
    Nat.mul_factorial_pred (by omega)
  have hnat_eq : 2 * (∏ q ∈ Finset.Ico 1 n, (2 * n - q)) =
      Nat.choose (2 * n) n * Nat.factorial (n - 1) := by
    have hmul : (2 * (∏ q ∈ Finset.Ico 1 n, (2 * n - q))) * (n * Nat.factorial n) =
        (Nat.choose (2 * n) n * Nat.factorial (n - 1)) * (n * Nat.factorial n) := by
      calc (2 * (∏ q ∈ Finset.Ico 1 n, (2 * n - q))) * (n * Nat.factorial n)
          = 2 * n * ((∏ q ∈ Finset.Ico 1 n, (2 * n - q)) * Nat.factorial n) := by ring
        _ = 2 * n * Nat.factorial (2 * n - 1) := by rw [hprod]
        _ = Nat.factorial (2 * n) := hfac_2n
        _ = Nat.choose (2 * n) n * Nat.factorial n * Nat.factorial n := hch.symm
        _ = Nat.choose (2 * n) n * (n * Nat.factorial (n - 1)) * Nat.factorial n := by rw [← hfac_n]
        _ = (Nat.choose (2 * n) n * Nat.factorial (n - 1)) * (n * Nat.factorial n) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) (Nat.factorial_pos n)) hmul
  have hq_eq : (2 : ℚ) * ((∏ q ∈ Finset.Ico 1 n, (2 * n - q : ℕ) : ℕ) : ℚ) =
      (Nat.choose (2 * n) n : ℚ) * (Nat.factorial (n - 1) : ℚ) := by exact_mod_cast hnat_eq
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hf_ne : (Nat.factorial (n - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hn_ne, hf_ne]
  linarith

/-! ### 4. Foundational Primary-Source Reproductions (`v2` Table 1 Normalized Volumes) -/

theorem table1_volumes_and_m0 :
    (HPoly 3).eval 1 = 4 ∧
    (HPoly 4).eval 1 = 32 ∧
    (HPoly 5).eval 1 = 400 ∧
    (HPoly 6).eval 1 = 6912 ∧
    (av132213 3).card = 4 ∧
    (av132213 4).card = 8 := by
  have ⟨_, _, _, _, _, h3, h4, h5, h6, _, _⟩ := nonVacuity_proved
  have hcard := mainTheorem4_proved.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, by simpa using hcard 3 (by decide), by simpa using hcard 4 (by decide)⟩ <;>
    simp [h3, h4, h5, h6] <;> norm_num

#eval IO.println "SPEC_SANITY_CHECKS_PASS: all 13 bounding-box, trap, dual-definition, and Table 1 checks verified by kernel."

end Permutahedra132213.SpecChecks
