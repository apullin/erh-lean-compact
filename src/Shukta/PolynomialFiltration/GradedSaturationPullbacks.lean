module

public import Shukta.ShuktaDegree.ShiftedLatticeDegrees

/-! Graded saturations of polynomial filtrations and their pullbacks along multiplication maps. -/

section
@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace GradedMatrixCalculus
open SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι : Type}

def componentwiseSubmodule (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j ↦ (f j).coeff i

open HomogeneousPolynomialMatrices

theorem polynomial_mul_matrix_mul_coeff_columns (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) n' :
    polynomialMulMatrix p n n' * componentwiseSubmodule f n = componentwiseSubmodule (fun j ↦ p * f j) n' := by
  ext r j
  exact congrFun (polynomial_mul_matrix_mul_vec_coeff p
    (degree_le_natDegree.trans_lt (by exact_mod_cast hf j)) n') r

/-- Composition of coefficient multiplication matrices agrees with multiplication of polynomials when the intermediate coefficient range suffices. -/
theorem polynomial_mul_matrix_mul (p' : K[X]) {p : K[X]} {e e'} (hp : p.natDegree + e ≤ e') e'' :
    polynomialMulMatrix p' e' e'' * polynomialMulMatrix p e e' = polynomialMulMatrix (p' * p) e e'' := by
  refine (polynomial_mul_matrix_mul_coeff_columns p' (f := fun i : Fin e ↦ p * X ^ i.val)
    (fun i ↦ natDegree_mul_le.trans_lt (by simp; omega)) e'').trans ?_
  ext; simp [componentwiseSubmodule, polynomialMulMatrix, mul_assoc]

theorem trunc_eq_polynomial_mul_one q e : trunc K q e = polynomialMulMatrix 1 e q := by
  ext; simp [trunc, polynomialMulMatrix, coeff_X_pow]

theorem polynomial_mul_one_square e : polynomialMulMatrix (1 : K[X]) e e = 1 := by
  rw [← trunc_eq_polynomial_mul_one]
  ext; simp [trunc, Matrix.one_apply, Fin.ext_iff]

theorem trunc_mul_polynomial_mul_matrix {p : K[X]} {e e'} (hp : p.natDegree + e ≤ e') q :
    trunc K q e' * polynomialMulMatrix p e e' = polynomialMulMatrix p e q := by
  rw [trunc_eq_polynomial_mul_one, polynomial_mul_matrix_mul _ hp, one_mul]

theorem polynomial_mul_X_pow_matrix_mul_trunc (r : K[X]) {i q n} (hn : n ≤ q + i) e :
    polynomialMulMatrix (r * X ^ i) q n * trunc K q e = polynomialMulMatrix (r * X ^ i) e n := by
  ext a j
  simp [Matrix.mul_apply, polynomialMulMatrix, trunc, mul_ite]
  refine (Fin.sum_univ_eq_sum_range (fun k ↦ if k = j.val then (r * X ^ i * X ^ k).coeff a else 0) q).trans ?_
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split
  · rfl
  · rw [mul_assoc, ← pow_add, coeff_mul_X_pow', ite_eq_right (by omega)]

theorem trunc_mul_trunc_of_le {q q' : ℕ} (h : q ≤ q') e : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← trunc_eq_polynomial_mul_one] using polynomial_mul_X_pow_matrix_mul_trunc (1 : K[X]) (i := 0) h e

theorem trunc_kernel_eq_X_pow_image (i q : ℕ) :
    pullbackTensorValuation (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polynomialMulMatrix (X ^ i) q (q + i)) := by
  apply pullback_bot_eq_map_top_of_exact
  · rw [trunc_mul_polynomial_mul_matrix (by simp [add_comm])]
    ext
    simp [polynomialMulMatrix, ← pow_add, coeff_X_pow]
    omega
  · intro x hx
    refine ⟨fun j ↦ x (j.addNat i), funext fun r ↦ ?_⟩
    simp [Matrix.mulVec, dotProduct, polynomialMulMatrix, ← pow_add, coeff_X_pow, ite_mul]
    by_cases hr : i ≤ r.val
    · obtain ⟨j, rfl⟩ : ∃ j : Fin q, j.addNat i = r :=
        ⟨⟨r - i, by omega⟩, Fin.ext (by simp; omega)⟩
      simp [add_comm i, Fin.val_inj]
    · rw [Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)]
      exact (trunc_mul_vec_eq_zero_iff.1 hx r (by omega)).symm

theorem pullback_bot_X_pow_matrix (i q : ℕ) : pullbackTensorValuation (polynomialMulMatrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ :=
  pullback_bot_polynomial_mul_matrix (by simp) q i (by simp)

theorem nat_degree_linear_form_le_one (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem nat_degree_row_basis_lt (g : Matrix (Fin 2) (Fin 2) K) {e} (j : Fin e) :
    (rowLinearPolynomial g 0 ^ (j : ℕ) * rowLinearPolynomial g 1 ^ (e - 1 - j)).natDegree < e := by
  grw [natDegree_mul_le, row_linear_polynomial_pow_degree_le,
    row_linear_polynomial_pow_degree_le]
  omega

theorem trunc_mul_substitution_matrix (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * homogeneousSubstitutionMatrix g e =
    componentwiseSubmodule (fun j : Fin e ↦ rowLinearPolynomial g 0 ^ (j : ℕ) * rowLinearPolynomial g 1 ^ (e - 1 - j)) n := by
  simpa only [trunc_eq_polynomial_mul_one, one_mul] using!
    polynomial_mul_matrix_mul_coeff_columns 1 (nat_degree_row_basis_lt g) n

variable {a : GradedSubspaceFamily M}

theorem linear_mul_stable_of_saturated (h : a.IsSaturated) : a.IsLinearMulStable := by
  intro α β e
  by_cases hab : (α, β) = 0
  · simp_all [show linearPolynomialMulMatrix (0 : K) 0 e = 0 by ext; simp [linearPolynomialMulMatrix]]
  · exact subspace_map_le_iff_le_pullback.2 (h α β e hab).ge

theorem map_X_pow_le_of_linear_mul_stable (h : a.IsLinearMulStable) (e d : ℕ) : ∀ k ≤ d, (a e).map (polynomialMulMatrix (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero => intro k hk; simp_all [polynomial_mul_one_square]
  | succ d ih =>
    intro k hk
    rw [← add_assoc]
    have step (α β : K) l (hl : l ≤ d) := (subspace_map_mono _ (ih l hl)).trans (h α β (e + d))
    simp +contextual (disch := rw [natDegree_X_pow]; omega) only
      [linear_mul_matrix_eq_polynomial_mul, subspace_map_map_eq_mul, polynomial_mul_matrix_mul] at step
    rcases hk.eq_or_lt with rfl | hk
    · simpa [pow_succ'] using step 1 0 d le_rfl
    · simpa using step 0 1 k (Nat.le_of_lt_succ hk)

theorem map_polynomial_le_of_linear_mul_stable (h : a.IsLinearMulStable) {p : K[X]} {e e'} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (polynomialMulMatrix p e e') ≤ a e' := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [subspace_eq_of_isEmpty_index (a 0) ⊥]
  have := hp (e - 1) (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ e' by omega)
  convert matrix_map_sum_le_of_forall p.support (fun k ↦ p.coeff k • polynomialMulMatrix (X ^ k) e (e + d))
    (fun k hk ↦ (matrix_map_smul_le _ _ _).trans (map_X_pow_le_of_linear_mul_stable h e d k
      ((le_natDegree_of_mem_supp k hk).trans (by omega)))) using 2
  ext
  conv_lhs => rw [← p.sum_C_mul_X_pow_eq]
  simp [Matrix.sum_apply, polynomialMulMatrix, Polynomial.sum, Finset.sum_mul, mul_assoc]

/-- A polynomial of bounded degree has this property when its multiplication map pulls back every extended level to the original level. -/
structure HasPolynomialPullback (a : GradedSubspaceFamily M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').pullbackTensorValuation (polynomialMulMatrix p e e') = a e

/-- The linear form determined by the given chart row or coefficient pair. -/
theorem HasPolynomialPullback.windowLogLinearForm (h : a.IsSaturated) {α β} (h₀ : (α, β) ≠ 0) : HasPolynomialPullback a (C α * X + C β) 1 :=
  ⟨nat_degree_linear_form_le_one α β, fun e _ he ↦ he ▸ linear_mul_matrix_eq_polynomial_mul α β e ▸ h α β e h₀⟩

/-- Combines the pullback identities for finitely many polynomial factors into the corresponding identity for their product. -/
theorem HasPolynomialPullback.finiteProduct {J : Type} s {p : J → K[X]} {d : J → ℕ} (h : ∀ j, HasPolynomialPullback a (p j) (d j)) :
    HasPolynomialPullback a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact ⟨natDegree_one.le, by rintro e _ rfl; simp [polynomial_mul_one_square]⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add (h j).deg ih.deg), fun e e' he ↦ ?_⟩
    rw [← polynomial_mul_matrix_mul _ (Nat.add_le_add_right ih.deg e),
      ← subspace_pullback_pullback_eq_mul, (h j).comap_eq _ _ (by omega), ih.comap_eq _ _ (by omega)]

theorem HasPolynomialPullback.pow {p : K[X]} (h : HasPolynomialPullback a p 1) n : HasPolynomialPullback a (p ^ n) n := by
  simpa using finiteProduct (Finset.range n) fun _ ↦ h

theorem HasPolynomialPullback.polynomial_pullback_X_pow (h : a.IsSaturated) n : HasPolynomialPullback a (X ^ n) n := by
  simpa using (windowLogLinearForm h (α := 1) (β := 0) (by simp)).pow n

end GradedMatrixCalculus
end PolynomialFiltrations
end Shukta
end
end
section
@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace GradedMatrixCalculus
open SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι : Type} {q : ℕ}

abbrev presentationRank (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

private theorem mul_add_residue_eq_iff {j j' r r' : ℕ} (hr : r < q) (hr' : r' < q) :
    q * j + r = q * j' + r' ↔ j = j' ∧ r = r' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h1 := congrArg (· / q) h
  have h2 := congrArg (· % q) h
  simp only [Nat.mul_add_div (by omega : 0 < q), Nat.mul_add_mod, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, hr, hr', add_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem lt_residue_class_size_iff {r : ℕ} (hr : r < q) {e j : ℕ} : j < presentationRank q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, presentationRank, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul, mul_comm j]
  generalize q * j = m
  omega

theorem add_eq_of_ordered_indices {r : ℕ} (hr : r < q) (e : ℕ) : presentationRank q r (e + q) = presentationRank q r e + 1 := by
  rw [presentationRank, presentationRank, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem residue_class_size_mul {r : ℕ} (hr : r < q) (m : ℕ) : presentationRank q r (q * m) = m := by
  rw [presentationRank, show q * m + q - 1 - r =
      (q - 1 - r) + q * m by omega, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add]

def signedRelRank (e : ℕ) (r : Fin q) (j : Fin (presentationRank q r e)) : Fin e := ⟨q * j + r, (lt_residue_class_size_iff r.2).1 j.2⟩

theorem residue_class_reindex_bijective (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (presentationRank q r e) => signedRelRank e p.1 p.2 := by
  refine ⟨fun ⟨r, j⟩ ⟨r', j'⟩ h => ?_, fun i => ?_⟩
  · obtain ⟨hj, hr⟩ := (mul_add_residue_eq_iff r.2 r'.2).1 (congrArg Fin.val h)
    cases Fin.ext hr
    cases Fin.ext hj
    rfl
  · exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (lt_residue_class_size_iff (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
        Fin.ext (Nat.div_add_mod _ _)⟩

theorem sum_residue_class_sizes (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, presentationRank q r e = e := by
  simpa using Fintype.card_congr (Equiv.ofBijective _ (residue_class_reindex_bijective hq e))

private theorem subspace_rank_eq_of_presentation {r n : ℕ} (hr : r < q) (e : ℕ) (h : ∀ j, j < n ↔ q * j + r < e) : presentationRank
    q r e = n :=
  le_antisymm (not_lt.1 fun hc => lt_irrefl n ((h n).2 ((lt_residue_class_size_iff hr).1 hc)))
    (not_lt.1 fun hc => lt_irrefl _ ((lt_residue_class_size_iff hr).2 ((h _).1 hc)))

/-- The successor of the coefficient length adds exactly one coordinate to the residue class of the old length. -/
theorem residue_class_size_succ (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → presentationRank q r e = e / q ∧ presentationRank q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → presentationRank q r (e + 1) = presentationRank q r e) := by
  have hd := Nat.div_add_mod e q
  have hm := Nat.mod_lt e hq
  refine ⟨fun h => ?_, fun h => subspace_rank_eq_of_presentation r.2 _ fun j => ?_⟩
  · subst h
    refine ⟨subspace_rank_eq_of_presentation hm e fun j => ?_, subspace_rank_eq_of_presentation hm (e + 1) fun j => ?_⟩ <;>
      constructor <;> intro hj <;> nlinarith
  · rw [lt_residue_class_size_iff r.2]
    refine ⟨fun hj => by omega, fun hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact hj
    · have hr : (r : ℕ) = e % q := by rw [← hj, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      exact absurd (Fin.ext hr) h

theorem pull_eq_residue_block_product (a : GradedSubspaceFamily M) (e : ℕ) : a.pull q e = blockSubspaceProduct (signedRelRank e) fun r : Fin q =>
    a (presentationRank q r e) := by
  unfold GradedSubspaceFamily.pull blockSubspaceProduct
  congr 1
  funext r
  congr 1
  ext j i
  simp only [residueCoordinateMatrix, reindexMatrix, signedRelRank]
  by_cases h : (i : ℕ) = q * j + r <;> simp [h, Fin.ext_iff]

theorem rank_pull_eq_sum_residue_ranks (hq : 0 < q) (a : GradedSubspaceFamily M) (e : ℕ) : subspaceRank (a.pull q e) = ∑ r : Fin q,
    subspaceRank (a (presentationRank q r e)) := by
  rw [pull_eq_residue_block_product, rank_block_product_eq_sum (residue_class_reindex_bijective hq e)]

theorem coeff_columns_expand_residue_block {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q)
    (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (componentwiseSubmodule f n).submatrix (signedRelRank n r) id = P.coeff r • componentwiseSubmodule u (presentationRank q r n) := by
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, componentwiseSubmodule, signedRelRank, id, h]
  have hq : 0 < q := by omega
  rw [coeff_mul, Finset.sum_eq_single ((r : ℕ), q * j)]
  · rw [mul_comm q, coeff_expand_mul hq]
  · rintro ⟨b, c⟩ hbc hSideCondition
    replace hbc : b + c = q * j + r := by simpa using hbc
    by_cases hb : b < q
    · rw [coeff_expand hq]
      split_ifs with hd
      · obtain ⟨d, rfl⟩ := hd
        obtain ⟨h1, h2⟩ := (mul_add_residue_eq_iff (j := d) (j' := j) hb r.2).1 (by omega)
        exact absurd (by rw [h1, h2]) hSideCondition
      · exact mul_zero _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro h
    simp [add_comm] at h

theorem X_pow_mul_matrix_residue_block (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (polynomialMulMatrix (X ^ k : K[X]) e e').submatrix (signedRelRank e' r') (signedRelRank e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • polynomialMulMatrix (X ^ ((k + r) / q)) (presentationRank q r e)
          (presentationRank q r' e') :=
  coeff_columns_expand_residue_block (by rw [natDegree_X_pow]; exact Nat.mod_lt _ hq) (fun j : Fin (presentationRank q r e) =>
    show (X ^ k * X ^ (q * (j : ℕ) + r) : K[X]) = X ^ ((k + r) % q) * expand K q (X ^ ((k + r) / q) * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, _root_.map_pow, expand_X, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, ← pow_add]
    have hd := Nat.div_add_mod (k + r) q
    congr 1; omega) e' r'

theorem expand_mul_matrix_residue_block (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (polynomialMulMatrix (expand K q u) e e').submatrix (signedRelRank e' r') (signedRelRank e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • polynomialMulMatrix u (presentationRank q r e) (presentationRank q r' e') :=
  coeff_columns_expand_residue_block (by rw [natDegree_X_pow]; exact r.2) (fun j : Fin (presentationRank q r e) =>
    show expand K q u * X ^ (q * (j : ℕ) + r) = X ^ (r : ℕ) * expand K q (u * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]; ring) e' r'

variable {a : GradedSubspaceFamily M}

theorem pull_map_X_pow_le (hq : 0 < q) (h : a.IsLinearMulStable) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (polynomialMulMatrix (X ^ k) e e') ≤ a.pull q e' := by
  rw [pull_eq_residue_block_product, pull_eq_residue_block_product]
  refine matrix_map_le_block_product _ fun r' => block_product_map_le (residue_class_reindex_bijective hq e) fun r => ?_
  rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, X_pow_mul_matrix_residue_block hq, coeff_X_pow]
  split_ifs with ht
  · rw [one_smul]
    refine map_polynomial_le_of_linear_mul_stable h fun j hj => ?_
    rw [natDegree_X_pow]
    refine (lt_residue_class_size_iff r'.2).2 ?_
    have h1 := (lt_residue_class_size_iff r.2).1 hj
    have hd := Nat.div_add_mod (k + r) q
    rw [ht, mul_add]
    omega
  · rw [zero_smul]
    rintro _ ⟨y, -, rfl⟩
    rw [generated_subspace_action_zero_apply]
    exact zero_mem _

theorem pull_comap_expand_le (hq : 0 < q) {u : K[X]} (h : HasPolynomialPullback a u 1) (e : ℕ) :
    (a.pull q (e + q)).pullbackTensorValuation (polynomialMulMatrix (expand K q u) e (e + q)) ≤ a.pull q e := by
  rw [pull_eq_residue_block_product, pull_eq_residue_block_product]
  refine subspace_le_iff_mem_imp.2 fun x hx => (mem_block_subspace_product_iff _).2 fun r => ?_
  have hx' := (mem_block_subspace_product_iff _).1 (mem_subspace_pullback.1 hx) r
  rw [← h.comap_eq _ _ (add_eq_of_ordered_indices r.2 e), mem_subspace_pullback]
  convert hx' using 1
  rw [show generated_subspace_action M.W (polynomialMulMatrix (expand K q u) e (e + q)) x ∘ signedRelRank (e + q) r =
      generated_subspace_action M.W ((polynomialMulMatrix (expand K q u) e (e + q)).submatrix (signedRelRank (e + q) r) id) x from rfl,
    matrix_action_eq_sum_block_actions (residue_class_reindex_bijective hq e), Finset.sum_eq_single r]
  · simp [expand_mul_matrix_residue_block]
  · intro r'' _ hr
    simp [expand_mul_matrix_residue_block, Fin.val_inj, hr, hr.symm]
  · simp

theorem linear_form_frobenius_pow_eq_expand (Λ : IsAdmissibleReindexing K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.field_equiv_apply_eq_pow, Λ.q_pos.ne']
  have h1 : α * (-β / α) = -β := by field_simp
  rw [show C α * X + C β = C α * (X - C (-β / α)) by rw [mul_sub, ← C_mul, h1, C_neg, sub_neg_eq_add],
    mul_pow, Λ.poly, ← C_pow, ← Λ.field_equiv_apply_eq_pow α, mul_sub, ← C_mul, ← map_mul, h1]
  simp

theorem _root_.Shukta.PolynomialFiltrations.GradedSubspaceFamily.IsSaturated.pull (Λ : IsAdmissibleReindexing K) (h : a.IsSaturated) : (a.pull Λ.q).IsSaturated := by
  intro α β e hαβ
  have hq := Λ.q_pos
  have hm : (a.pull Λ.q).IsLinearMulStable := fun α β e => by
    have hs : linearPolynomialMulMatrix α β e = α • polynomialMulMatrix (X ^ 1) e (e + 1) + β • polynomialMulMatrix (X ^ 0) e (e + 1) := by
      rw [linear_mul_matrix_eq_polynomial_mul]; ext; simp [polynomialMulMatrix, add_mul, mul_assoc]
    rw [hs]
    refine (matrix_map_add_le_sup _ _ _).trans (sup_le ?_ ?_) <;>
      exact (matrix_map_smul_le _ _ _).trans (pull_map_X_pow_le hq (linear_mul_stable_of_saturated h) (by omega))
  refine le_antisymm ?_ (matrix_map_le_iff_le_comap.1 (hm α β e))
  have hl := nat_degree_linear_form_le_one α β
  refine le_trans ?_ (pull_comap_expand_le hq (HasPolynomialPullback.windowLogLinearForm (α := Λ.φ α) (β := Λ.φ β) h (by simpa using hαβ)) e)
  rw [← linear_form_frobenius_pow_eq_expand, ← pow_sub_one_mul hq.ne', ← polynomial_mul_matrix_mul (p := C α * X + C β) (e' := e + 1) _ (by omega),
    ← linear_mul_matrix_eq_polynomial_mul, ← subspace_pullback_pullback_eq_mul]
  refine subspace_pullback_mono _ (matrix_map_le_iff_le_comap.1 (map_polynomial_le_of_linear_mul_stable hm fun j hj => ?_))
  have := natDegree_pow_le_of_le (Λ.q - 1) hl
  omega

end GradedMatrixCalculus
end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

namespace Shukta.PolynomialFiltrations
variable {A : Type} [CommRing A]

theorem mul_linear_polynomial_matrix_apply {κ : Type} (α β : A) {e : ℕ} (t : Matrix κ (Fin (e + 1)) A) (j : κ)
    (i : Fin e) :
    (t * linearPolynomialMulMatrix α β e) j i = t j i.succ * α + t j i.castSucc * β := by
  have (k : Fin (e + 1)) : (k : ℕ) = i ↔ k = i.castSucc := by simp [Fin.ext_iff]
  simp [Matrix.mul_apply, linearPolynomialMulMatrix, mul_add, Finset.sum_add_distrib, ← Fin.val_succ, Fin.val_inj,
    this]

/-- A matrix whose product with linear polynomial multiplication is the identity scaled by a power of the leading coefficient. -/
def alphaScaledLeftInverse (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (j : ℕ) < m then (-β) ^ (m - j - 1 : ℕ) * α ^ (e - (m - j) : ℕ) else 0

/-- A matrix whose product with linear polynomial multiplication is the identity scaled by a power of the constant coefficient. -/
def betaScaledLeftInverse (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (m : ℕ) ≤ j then (-α) ^ (j - m : ℕ) * β ^ (e - 1 - (j - m) : ℕ) else 0

theorem linear_mul_alpha_left_inverse_mul (α β : A) (e : ℕ) : alphaScaledLeftInverse α β e * linearPolynomialMulMatrix α β e = α ^ e • 1 := by
  ext j i
  simp only [mul_linear_polynomial_matrix_apply, Matrix.smul_apply, Matrix.one_apply, alphaScaledLeftInverse, Fin.val_succ,
    Fin.val_castSucc, smul_eq_mul, Fin.ext_iff]
  have := i.2
  generalize (j : ℕ) = a, (i : ℕ) = b at *
  rcases lt_trichotomy a b with h | rfl | h
  · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right h.ne,
      show b + 1 - a - 1 = b - a - 1 + 1 by omega,
      show e - (b - a) = e - (b + 1 - a) + 1 by omega]
    ring
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt this
    simp [pow_succ]
  · simp [show ¬a < b + 1 by omega, h.ne', h.le.not_gt]

theorem linear_mul_beta_left_inverse_mul (α β : A) (e : ℕ) : betaScaledLeftInverse α β e * linearPolynomialMulMatrix α β e = β ^ e • 1 := by
  ext j i
  simp only [mul_linear_polynomial_matrix_apply, Matrix.smul_apply, Matrix.one_apply, betaScaledLeftInverse, Fin.val_succ,
    Fin.val_castSucc, smul_eq_mul, Fin.ext_iff]
  have := j.2
  generalize (j : ℕ) = a, (i : ℕ) = b at *
  rcases lt_trichotomy a b with h | rfl | h
  · simp [show ¬b + 1 ≤ a by omega, h.ne, h.not_ge]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt this
    simp [pow_succ]
  · rw [ite_eq_left (show b + 1 ≤ a from h), ite_eq_left h.le, ite_eq_right h.ne',
      show a - b = a - (b + 1) + 1 by omega,
      show e - 1 - (a - (b + 1)) = e - 1 - (a - (b + 1) + 1) + 1 by omega]
    ring

end Shukta.PolynomialFiltrations
end
end

section
@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace GradedSaturation
open SubspaceSystem.Sub RankedSubspaceSystem GradedMatrixCalculus
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem pullback_iSup_of_directed (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    pullbackTensorValuation t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).pullbackTensorValuation t : M.Sub ι) := by
  refine NormalizedCompleteValuedLattice.map_iSup_of_val_increment_bound (f := fun B : M.Sub κ => B.pullbackTensorValuation t)
    (fun _ _ hxy => subspace_pullback_mono t hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ENNReal.toReal_mono (relative_rank_ne_top x y) (M.rel_matrix_comap_le t x y)
  rw [rel_toReal_eq_lattice_rel, rel_toReal_eq_lattice_rel] at h₁
  simp only [ContinuousValuedLattice.rel, inf_eq_right.2 hxy, inf_eq_right.2 (subspace_pullback_mono t hxy)] at h₁
  linarith

theorem rank_iSup_le_of_directed {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, subspaceRank (A j) ≤ c) :
    subspaceRank (⨆ j, A j : M.Sub ι) ≤ c :=
  (NormalizedCompleteValuedLattice.isLUB_val_iSup_of_directed h).2 (Set.forall_mem_range.2 hc)
end Directed

/-- Records that a polynomial is a product of a specified number of nonzero linear forms, with nonzero constant factors allowed. -/
inductive IsLinearFormProduct : K[X] → ℕ → Prop
  | one : IsLinearFormProduct 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : IsLinearFormProduct q m → IsLinearFormProduct ((C α * X + C β) * q) (m + 1)

theorem IsLinearFormProduct.linear_form_product_nat_degree_le {q : K[X]} {m : ℕ} (h : IsLinearFormProduct q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | @cons α β _ q m _ ih => exact natDegree_mul_le.trans (by have := nat_degree_linear_form_le_one α β; omega)

theorem IsLinearFormProduct.mul {q q' : K[X]} {m m' : ℕ} (h : IsLinearFormProduct q m) (h' : IsLinearFormProduct q' m') : IsLinearFormProduct (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => rw [mul_assoc, ← Nat.add_assoc]; exact ih.cons h₀

theorem is_linear_form_product_finset {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    IsLinearFormProduct (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using IsLinearFormProduct.one (K := K)
  | succ m ih => rw [Fin.prod_univ_succ]; exact .cons (hl 0) (ih _ fun i => hl i.succ)

theorem IsLinearFormProduct.exists_linear_form_product_repr {q : K[X]} {m : ℕ} (h : IsLinearFormProduct q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ q m _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩

section GradedConstraintSystems
variable {a : GradedSubspaceFamily M}

/-- A polynomial paired with the number of nonzero linear forms in a product representation. -/
abbrev LinearFormProductData (K : Type) [Field K] := {x : K[X] × ℕ // IsLinearFormProduct x.1 x.2}

instance instNonemptyLinearFormProductData : Nonempty (LinearFormProductData K) := ⟨⟨(1, 0), IsLinearFormProduct.one⟩⟩

/-- Pulls an extended level back along multiplication by a specified product of linear forms. -/
def linearProductPullback (a : GradedSubspaceFamily M) (e : ℕ) (x : LinearFormProductData K) : M.Sub (Fin e) := (a (e + x.1.2)).pullbackTensorValuation (polynomialMulMatrix x.1.1 e (e + x.1.2))

theorem saturation_eq_iSup_linear_products (a : GradedSubspaceFamily M) (e : ℕ) : a.saturateGradedFamily e = ⨆ x, linearProductPullback a e x := by
  dsimp only [GradedSubspaceFamily.saturateGradedFamily]
  refine le_antisymm (iSup_le fun m => iSup_le fun l => iSup_le fun hl => ?_) (iSup_le ?_)
  · exact le_iSup (linearProductPullback a e) ⟨(_, m), is_linear_form_product_finset l hl⟩
  · rintro ⟨⟨q, m⟩, hq⟩
    obtain ⟨l, hl, rfl⟩ := IsLinearFormProduct.exists_linear_form_product_repr (q := q) (m := m) hq
    exact le_iSup_of_le m (le_iSup_of_le l (le_iSup_of_le hl le_rfl))

theorem linear_product_pullback_le_saturation {q : K[X]} {m e e' : ℕ} (h : IsLinearFormProduct q m) (he : e' = e + m) :
    (a e').pullbackTensorValuation (polynomialMulMatrix q e e') ≤ a.saturateGradedFamily e := by
  subst he
  rw [saturation_eq_iSup_linear_products]
  exact le_iSup (linearProductPullback a e) ⟨(q, m), h⟩

theorem graded_family_le_saturation (a : GradedSubspaceFamily M) (e : ℕ) : a e ≤ a.saturateGradedFamily e := by
  simpa [polynomial_mul_one_square, subspace_pullback_one] using linear_product_pullback_le_saturation (a := a) .one (Nat.add_zero e).symm

theorem comap_polynomial_le_comap_mul (h : a.IsLinearMulStable) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').pullbackTensorValuation (polynomialMulMatrix q e e') ≤ (a e'').pullbackTensorValuation (polynomialMulMatrix (q' * q) e e'') := by
  rw [← polynomial_mul_matrix_mul q' hq e'', ← subspace_pullback_pullback_eq_mul]
  exact subspace_pullback_mono _ (subspace_map_le_iff_le_pullback.1 (map_polynomial_le_of_linear_mul_stable h fun j hj => by omega))

theorem linear_product_pullbacks_directed (h : a.IsLinearMulStable) (e : ℕ) : Directed (· ≤ ·) (linearProductPullback a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have : q.natDegree ≤ m := hq.linear_form_product_nat_degree_le
  have : q'.natDegree ≤ m' := hq'.linear_form_product_nat_degree_le
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, ?_, ?_⟩ <;> dsimp only [linearProductPullback]
  · exact comap_polynomial_le_comap_mul h (by omega) (by omega)
  · simp only [mul_comm q' q]
    exact comap_polynomial_le_comap_mul h (by omega) (by omega)

/-- The saturation of a family stable under multiplication by linear forms is saturated. -/
theorem _root_.Shukta.PolynomialFiltrations.GradedSubspaceFamily.IsLinearMulStable.saturation_is_saturated (h : a.IsLinearMulStable) : a.saturateGradedFamily.IsSaturated := by
  intro α β e h₀
  have hle : (C α * X + C β).natDegree + e ≤ e + 1 := by have := nat_degree_linear_form_le_one α β; omega
  refine le_antisymm ?_ ?_
  · rw [saturation_eq_iSup_linear_products a (e + 1), pullback_iSup_of_directed _ (linear_product_pullbacks_directed h (e + 1))]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    dsimp only [linearProductPullback]
    rw [subspace_pullback_pullback_eq_mul, linear_mul_matrix_eq_polynomial_mul, polynomial_mul_matrix_mul q hle, mul_comm q]
    exact linear_product_pullback_le_saturation (hq.cons h₀) (by omega)
  · rw [saturation_eq_iSup_linear_products a e]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    have := hq.linear_form_product_nat_degree_le
    dsimp only [linearProductPullback] at *
    refine le_trans ?_ (subspace_pullback_mono (linearPolynomialMulMatrix α β e) (linear_product_pullback_le_saturation hq rfl))
    rw [subspace_pullback_pullback_eq_mul, linear_mul_matrix_eq_polynomial_mul, polynomial_mul_matrix_mul q hle, mul_comm q]
    exact comap_polynomial_le_comap_mul h (e' := e + m) (by omega) (by omega)

end GradedConstraintSystems

theorem coordinate_product_const_eq_pow {J : Type} [Fintype J] (S : M.Sub Unit) : (coordinateProduct fun _ : J => S) = S.pow J :=
  SubspaceSystem.Sub.ext fun x => (mem_coordinate_product_iff _ x).trans mem_subspace_coordinate_power.symm

theorem const_graded_family_saturated (S : M.Sub Unit) : GradedSubspaceFamily.IsSaturated fun e => coordinateProduct fun _ : Fin e => S := by
  intro α β e h₀
  simp only [coordinate_product_const_eq_pow]
  obtain ⟨s, hs⟩ : ∃ s : Matrix (Fin e) (Fin (e + 1)) K, s * linearPolynomialMulMatrix α β e = 1 := by
    by_cases hα : α = 0
    · exact ⟨(β ^ e)⁻¹ • betaScaledLeftInverse α β e, by rw [Matrix.smul_mul, linear_mul_beta_left_inverse_mul, inv_smul_smul₀ (pow_ne_zero e fun hβ => h₀ (by simp [hα, hβ]))]⟩
    · exact ⟨(α ^ e)⁻¹ • alphaScaledLeftInverse α β e, by rw [Matrix.smul_mul, linear_mul_alpha_left_inverse_mul, inv_smul_smul₀ (pow_ne_zero e hα)]⟩
  refine le_antisymm (fun x hx => ?_) (subspace_map_le_iff_le_pullback.1 (matrix_map_pow_le _ S))
  rw [← matrix_map_pow_of_right_inverse hs S]
  exact ⟨_, hx, by rw [← generated_subspace_action_mul, hs, generated_subspace_action_one_apply]⟩

theorem substitution_mul_linear_matrix (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    homogeneousSubstitutionMatrix g (e + 1) * linearPolynomialMulMatrix α β e =
      linearPolynomialMulMatrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * homogeneousSubstitutionMatrix g e := by
  ext r i
  rw [mul_linear_polynomial_matrix_apply, linear_mul_matrix_eq_polynomial_mul]
  erw [polynomial_mul_matrix_mul_coeff_columns _ (nat_degree_row_basis_lt g) (e + 1)]
  simp only [homogeneousSubstitutionMatrix, componentwiseSubmodule, Fin.val_succ, Fin.val_castSucc]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add]
  congr 2
  have hi := i.isLt
  rw [show e + 1 - 1 - ((i : ℕ) + 1) = e - 1 - i by omega, show e + 1 - 1 - (i : ℕ) = e - 1 - i + 1 by omega]
  simp only [rowLinearPolynomial, C_add, C_mul]
  ring

theorem subst_map_eq_inverse_comap (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (homogeneousSubstitutionMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) = A.pullbackTensorValuation (homogeneousSubstitutionMatrix (γ⁻¹ : GL (Fin 2) K) e) :=
  subspace_map_eq_pullback_inverse (by rw [← homogeneous_substitution_matrix_mul, Units.inv_mul, homogeneous_substitution_matrix_one])
    (by rw [← homogeneous_substitution_matrix_mul, Units.mul_inv, homogeneous_substitution_matrix_one]) A

private theorem substituted_linear_coeffs_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hd : g.det ≠ 0) {α β : K} (h : (α, β) ≠ 0) :
    (α * g 0 0 + β * g 1 0, α * g 0 1 + β * g 1 1) ≠ 0 := by
  rw [Matrix.det_fin_two] at hd
  rw [Ne, Prod.mk_eq_zero] at h ⊢
  rintro ⟨h₁, h₂⟩
  refine h ⟨(mul_eq_zero.1 ?_).resolve_right hd, (mul_eq_zero.1 ?_).resolve_right hd⟩
  · linear_combination g 1 1 * h₁ - g 1 0 * h₂
  · linear_combination g 0 0 * h₂ - g 0 1 * h₁

theorem _root_.Shukta.PolynomialFiltrations.GradedSubspaceFamily.IsSaturated.changeProjectiveCoordinates (γ : GL (Fin 2) K) {a : GradedSubspaceFamily M} (h : a.IsSaturated) :
    GradedSubspaceFamily.IsSaturated fun e => (a e).map (homogeneousSubstitutionMatrix (γ : Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  simp only [subst_map_eq_inverse_comap]
  rw [subspace_pullback_pullback_eq_mul, substitution_mul_linear_matrix, ← subspace_pullback_pullback_eq_mul,
    h _ _ _ (substituted_linear_coeffs_ne_zero (Matrix.isUnits_det_units γ⁻¹).ne_zero h₀)]

end GradedSaturation
end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem GradedSubspaceFamily.IsSaturated.mul {a : GradedSubspaceFamily M} (h : a.IsSaturated) : a.IsLinearMulStable := GradedMatrixCalculus.linear_mul_stable_of_saturated h
theorem GradedSubspaceFamily.IsLinearMulStable.join_closed {a a' : GradedSubspaceFamily M} (h : a.IsLinearMulStable) (h' : a'.IsLinearMulStable) : GradedSubspaceFamily.IsLinearMulStable fun e => a e ⊔ a' e :=
  fun α β e => (SubspaceSystem.Sub.subspace_map_sup _ _ _).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem GradedSubspaceFamily.IsSaturated.meet_closed {a a' : GradedSubspaceFamily M} (h : a.IsSaturated) (h' : a'.IsSaturated) : GradedSubspaceFamily.IsSaturated fun e => a e ⊓ a' e :=
  fun α β e hSideCondition => by
    rw [SubspaceSystem.Sub.subspace_pullback_inf, h α β e hSideCondition, h' α β e hSideCondition]
theorem GradedSubspaceFamily.const_graded_family_saturated (S : M.Sub Unit) : GradedSubspaceFamily.IsSaturated fun e => coordinateProduct fun _ : Fin e => S :=
  GradedSaturation.const_graded_family_saturated S
theorem GradedSubspaceFamily.IsLinearMulStable.inducedRankedMorphism {N : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) {a : GradedSubspaceFamily M} (h : a.IsLinearMulStable) :
    GradedSubspaceFamily.IsLinearMulStable fun e => d.gradedTarget (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.gradedTarget _).mono (h α β e))
theorem GradedSubspaceFamily.IsSaturated.hom {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) {a : GradedSubspaceFamily M} (h : a.IsSaturated) :
    GradedSubspaceFamily.IsSaturated (M := N) fun e => φ.app (Fin e) (a e) := fun α β e hSideCondition =>
  (φ.app_pullback_eq _ _).symm.trans (congrArg _ (h α β e hSideCondition))

/-- A graded subspace family saturated with respect to multiplication by every nonzero linear form. -/
@[ext] structure SaturatedGradedFamily (M : RankedSubspaceSystem.{0} K) where
  b : GradedSubspaceFamily M
  sat : b.IsSaturated

namespace SaturatedGradedFamily
instance instPartialOrder : PartialOrder (SaturatedGradedFamily M) := PartialOrder.lift SaturatedGradedFamily.b fun _ _ => SaturatedGradedFamily.ext
theorem subspace_le_iff_coe_le {𝔟 upperGradedFamily : SaturatedGradedFamily M} : 𝔟 ≤ upperGradedFamily ↔ ∀ e, 𝔟.b e ≤ upperGradedFamily.b e := Iff.rfl
def const (S : M.Sub Unit) : SaturatedGradedFamily M := ⟨_, GradedSubspaceFamily.const_graded_family_saturated S⟩
def meet_closed (𝔟 upperGradedFamily : SaturatedGradedFamily M) : SaturatedGradedFamily M := ⟨_, 𝔟.sat.meet_closed upperGradedFamily.sat⟩
def gen (a : GradedSubspaceFamily M) (h : a.IsLinearMulStable) : SaturatedGradedFamily M := ⟨_, h.saturation_is_saturated⟩
def ofWeightedSteps (𝔟 upperGradedFamily : SaturatedGradedFamily M) : SaturatedGradedFamily M := gen _ (𝔟.sat.mul.join_closed upperGradedFamily.sat.mul)
def pull (Λ : IsAdmissibleReindexing K) (𝔟 : SaturatedGradedFamily M) : SaturatedGradedFamily M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) (𝔟 : SaturatedGradedFamily M) : SaturatedGradedFamily N := ⟨_, 𝔟.sat.hom φ⟩
def changeProjectiveCoordinates (γ : GL (Fin 2) K) (𝔟 : SaturatedGradedFamily M) : SaturatedGradedFamily M := ⟨_, 𝔟.sat.changeProjectiveCoordinates γ⟩
def inducedRankedMorphism {N : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (𝔟 : SaturatedGradedFamily M) : SaturatedGradedFamily N := gen _ (𝔟.sat.mul.inducedRankedMorphism d)

variable (𝔟 upperGradedFamily : SaturatedGradedFamily M)
/-- Evaluates the family at a homogeneous coordinate pair, or evaluates the levels of a filtration pointwise. -/
def evaluationFiber (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (homogeneousEvaluationMatrix p e)
def endomorphismRank : ℝ := ⨆ e, (RankedSubspaceSystem.subspaceRank (𝔟.b (e + 1)) - RankedSubspaceSystem.subspaceRank (𝔟.b e))
/-- The rank deficits of the saturated family relative to its asymptotic linear growth are bounded above. -/
def HasBoundedDegreeDefect : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.endomorphismRank - RankedSubspaceSystem.subspaceRank (𝔟.b e))
/-- The supremum of the rank deficits from linear growth for a graded family, integrated levelwise for a filtration. -/
def degreeDefect : ℝ := ⨆ e : ℕ, (e * 𝔟.endomorphismRank - RankedSubspaceSystem.subspaceRank (𝔟.b e))
/-- The subspace of initial coefficients in a chosen chart, or the associated filtration obtained by taking those subspaces levelwise. -/
def jetFiber (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).pullbackTensorValuation (homogeneousSubstitutionMatrix g e)).map (trunc K q e)

end SaturatedGradedFamily
end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace GradedSaturation
open SubspaceSystem.Sub RankedSubspaceSystem GradedMatrixCalculus
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem evaluation_matrix_mul_linear_matrix (p : K × K) (α β : K) (e : ℕ) :
    homogeneousEvaluationMatrix p (e + 1) * linearPolynomialMulMatrix α β e = (α * p.1 + β * p.2) • homogeneousEvaluationMatrix p e := by
  ext _ ⟨j, hj⟩
  simp only [mul_linear_polynomial_matrix_apply, homogeneousEvaluationMatrix, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, smul_eq_mul]
  rw [show e + 1 - 1 - (j + 1) = e - 1 - j by omega, show e + 1 - 1 - j = e - 1 - j + 1 by omega]
  ring

private theorem eval_map_le {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} {B : M.Sub (Fin e)} {A : M.Sub (Fin (e + 1))}
    (hBA : B.map (linearPolynomialMulMatrix α β e) ≤ A) : B.map (homogeneousEvaluationMatrix p e) ≤ A.map (homogeneousEvaluationMatrix p (e + 1)) := by
  rw [← inv_smul_smul₀ h (homogeneousEvaluationMatrix p e), ← evaluation_matrix_mul_linear_matrix]
  exact (matrix_map_smul_le _ _ _).trans ((subspace_map_map_eq_mul _ _ _).symm.trans_le (subspace_map_mono _ hBA))

theorem homogeneous_eval_matrix_smul_pair (c : K) (p : K × K) (e : ℕ) : homogeneousEvaluationMatrix (c • p) e = c ^ (e - 1) • homogeneousEvaluationMatrix p e := by
  ext _ ⟨i, hi⟩
  simp only [homogeneousEvaluationMatrix, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, Matrix.smul_apply]
  rw [← pow_sub_mul_pow c (show i ≤ e - 1 by omega)]
  ring

theorem pullback_bot_linear_polynomial_matrix {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : pullbackTensorValuation (linearPolynomialMulMatrix α β e) (⊥ : M.Sub _) = ⊥ := by
  refine linear_mul_matrix_eq_polynomial_mul α β e ▸ pullback_bot_polynomial_mul_matrix (fun hq => h ?_) e 1 (nat_degree_linear_form_le_one α β)
  exact Prod.ext (by simpa using congrArg (coeff · 1) hq) (by simpa using congrArg (coeff · 0) hq)

theorem rotated_pair_ne_zero {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := by
  simpa [Prod.ext_iff, and_comm] using hp

theorem rank_eq_evaluation_add_linear_kernel {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    subspaceRank A = subspaceRank (M := M) (A.map (homogeneousEvaluationMatrix p (e + 1))) + subspaceRank (M := M) (A.pullbackTensorValuation (linearPolynomialMulMatrix p.2 (-p.1) e)) := by
  have hL := rank_eq_matrix_image_add_kernel (linearPolynomialMulMatrix p.2 (-p.1) e) (A.pullbackTensorValuation (linearPolynomialMulMatrix p.2 (-p.1) e))
  rw [pullback_bot_linear_polynomial_matrix (rotated_pair_ne_zero hp), inf_bot_eq, subspace_rank_bot, add_zero, map_pullback_eq_range_inf, inf_comm,
    ← pullback_bot_homogeneous_evaluation hp] at hL
  rw [hL, ← rank_eq_matrix_image_add_kernel]

theorem evaluation_images_monotone {a : GradedSubspaceFamily M} (h : a.IsLinearMulStable) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (homogeneousEvaluationMatrix p e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
    by_contra! H
    exact hp (Prod.ext (by simpa using H 1 0) (by simpa using H 0 1))
  exact eval_map_le hαβ (h α β e)

theorem cross_pair_ne_zero_of_point_ne {s s' : OnePoint K} (h : s' ≠ s) : (toRealCoordinates s).2 * (toRealCoordinates s').1 + -(toRealCoordinates s).1 * (toRealCoordinates s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [toRealCoordinates, ← sub_eq_add_neg, sub_eq_zero]

theorem eventually_linear_form_eval_ne_zero {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (toRealCoordinates s).1 + β * (toRealCoordinates s).2 ≠ 0 := by
  refine eventually_cofinite.2 (Set.Subsingleton.finite fun s hs s' hs' => by_contra fun hSideCondition => h ?_)
  simp only [Set.mem_ofPred_eq, not_not] at hs hs'
  have hD := cross_pair_ne_zero_of_point_ne hSideCondition
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hD) ((mul_eq_zero.1 ?_).resolve_right hD)
  · linear_combination (toRealCoordinates s').2 * hs - (toRealCoordinates s).2 * hs'
  · linear_combination (toRealCoordinates s).1 * hs' - (toRealCoordinates s').1 * hs

private theorem polynomial_mul_matrix_linear_factor {α β : K} {q : K[X]} {m : ℕ} (hq : IsLinearFormProduct q m) {e : ℕ} :
    polynomialMulMatrix ((C α * X + C β) * q) e (e + (m + 1)) = linearPolynomialMulMatrix α β (e + m) * polynomialMulMatrix q e (e + m) := by
  rw [linear_mul_matrix_eq_polynomial_mul, polynomial_mul_matrix_mul (e' := e + m) _ (by have := hq.linear_form_product_nat_degree_le; omega)]
  rfl

theorem IsLinearFormProduct.eventually_eval_product_comap_le {q : K[X]} {m : ℕ} (h : IsLinearFormProduct q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.pullbackTensorValuation (polynomialMulMatrix q e (e + m))).map (homogeneousEvaluationMatrix (toRealCoordinates s) e) ≤ A.map (homogeneousEvaluationMatrix (toRealCoordinates s) (e + m)) := by
  induction h generalizing e with
  | one => simp [polynomial_mul_one_square]
  | @cons α β h₀ q m hq ih =>
    refine ((ih e).and (eventually_linear_form_eval_ne_zero h₀)).mono fun s ⟨hs, hl⟩ A => ?_
    rw [polynomial_mul_matrix_linear_factor hq, ← subspace_pullback_pullback_eq_mul]
    exact (hs _).trans (eval_map_le hl (matrix_map_comap_le _ A))

/-- A finite set of projective points gives a product of linear forms and a rank bound in terms of evaluations and a polynomial preimage. -/
theorem exists_vanishing_product_rank_bound (T : Finset (OnePoint K)) : ∃ q, IsLinearFormProduct q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), subspaceRank A ≤ ∑ s ∈ T, subspaceRank (M := M) (A.map (homogeneousEvaluationMatrix (toRealCoordinates s) e')) +
      subspaceRank (M := M) (A.pullbackTensorValuation (polynomialMulMatrix q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, fun e e' he A => by subst he; simp [polynomial_mul_one_square]⟩
  | @insert s T hs ih =>
    obtain ⟨q, hq, H⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (rotated_pair_ne_zero (projective_coordinates_ne_zero s)), fun e e' he A => ?_⟩
    subst he
    rw [Finset.sum_insert hs, rank_eq_evaluation_add_linear_kernel (projective_coordinates_ne_zero s) (e := e + T.card) A, add_assoc (G := ℝ)]
    refine add_le_add le_rfl ((H e _ rfl _).trans (add_le_add (Finset.sum_le_sum fun t ht => ?_) ?_))
    · exact strictMono_subspace_rank.monotone (eval_map_le (cross_pair_ne_zero_of_point_ne (ne_of_mem_of_not_mem ht hs)) (matrix_map_comap_le _ A))
    · rw [subspace_pullback_pullback_eq_mul, ← polynomial_mul_matrix_linear_factor hq]

theorem rank_fin_zero_subspace (A : M.Sub (Fin 0)) : subspaceRank A = 0 :=
  le_antisymm ((strictMono_subspace_rank.monotone le_top).trans (by simp [rank_top_eq_card_mul_system_rank])) ENNReal.toReal_nonneg

/-- For as many distinct projective points as coefficients, the rank of a subspace is at most the sum of its evaluation ranks. -/
theorem rank_le_sum_evaluation_ranks (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    subspaceRank A ≤ ∑ s ∈ T, subspaceRank (M := M) (A.map (homogeneousEvaluationMatrix (toRealCoordinates s) T.card)) := by
  obtain ⟨q, -, H⟩ := exists_vanishing_product_rank_bound (M := M) T
  simpa [rank_fin_zero_subspace] using H 0 _ (zero_add _).symm A

/-- A uniform bound on the ranks of cofinally many point evaluations bounds the rank of the coefficient subspace by that bound times its length. -/
theorem rank_le_of_cofinite_eval_rank_le [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, subspaceRank (M := M) (A.map (homogeneousEvaluationMatrix (toRealCoordinates s) e)) ≤ ρ) : subspaceRank A ≤ e * ρ := by
  obtain ⟨T, hT, rfl⟩ := (frequently_cofinite_iff_infinite.1 h.frequently).exists_subset_card_eq e
  exact (rank_le_sum_evaluation_ranks T A).trans ((Finset.sum_le_sum fun s hs => hT hs).trans (by simp))

end GradedSaturation
end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

namespace SaturatedGradedFamily
open RankedSubspaceSystem SubspaceSystem.Sub GradedSaturation
variable (𝔟 upperGradedFamily : SaturatedGradedFamily M)
private theorem evaluation_step_le_fiber (p : K × K) (e : ℕ) : (𝔟.b e).map (homogeneousEvaluationMatrix p e) ≤ 𝔟.evaluationFiber p :=
  le_iSup_of_le e le_rfl
theorem rank_evaluation_step_eq_rank_increment {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    RankedSubspaceSystem.subspaceRank (M := M) ((𝔟.b (e + 1)).map (homogeneousEvaluationMatrix p (e + 1))) = RankedSubspaceSystem.subspaceRank (𝔟.b (e + 1)) - RankedSubspaceSystem.subspaceRank (𝔟.b e) := by
  rw [rank_eq_evaluation_add_linear_kernel hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (rotated_pair_ne_zero hp)]
  ring
theorem evaluation_images_monotone {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (homogeneousEvaluationMatrix p e) :=
  GradedSaturation.evaluation_images_monotone 𝔟.sat.mul hp
private theorem one_zero_pair_ne_zero : ((1 : K), (0 : K)) ≠ 0 := by simp

private theorem rank_increment_monotone : Monotone fun e => subspaceRank (𝔟.b (e + 1)) - subspaceRank (𝔟.b e) := fun i j hij => by
  simp only [← 𝔟.rank_evaluation_step_eq_rank_increment one_zero_pair_ne_zero]
  exact strictMono_subspace_rank.monotone (𝔟.evaluation_images_monotone one_zero_pair_ne_zero (by omega))
private theorem bdd_above_rank_increments : BddAbove (Set.range fun e => subspaceRank (𝔟.b (e + 1)) - subspaceRank (𝔟.b e)) :=
  ⟨subspaceRank (⊤ : M.Sub Unit), by rintro _ ⟨e, rfl⟩; exact (𝔟.rank_evaluation_step_eq_rank_increment one_zero_pair_ne_zero e).ge.trans (strictMono_subspace_rank.monotone le_top)⟩
theorem tendsto_rank_increment_to_asymptotic : Tendsto (fun e => RankedSubspaceSystem.subspaceRank (𝔟.b (e + 1)) - RankedSubspaceSystem.subspaceRank (𝔟.b e)) atTop (𝓝 𝔟.endomorphismRank) :=
  tendsto_atTop_ciSup 𝔟.rank_increment_monotone 𝔟.bdd_above_rank_increments
theorem rank_evaluation_fiber_eq_asymptotic {p : K × K} (hp : p ≠ 0) : RankedSubspaceSystem.subspaceRank (𝔟.evaluationFiber p) = 𝔟.endomorphismRank :=
  tendsto_nhds_unique (((NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone (𝔟.evaluation_images_monotone hp)).comp
      (tendsto_add_atTop_nat 1)).congr (𝔟.rank_evaluation_step_eq_rank_increment hp)) 𝔟.tendsto_rank_increment_to_asymptotic
theorem evaluation_fiber_smul_of_ne_zero (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.evaluationFiber (c • p) = 𝔟.evaluationFiber p := by
  have h (p : K × K) (c : K) : 𝔟.evaluationFiber (c • p) ≤ 𝔟.evaluationFiber p :=
    iSup_mono fun e => by rw [homogeneous_eval_matrix_smul_pair]; exact matrix_map_smul_le _ _ _
  exact le_antisymm (h p c) (by simpa [smul_smul, hc] using h (c • p) c⁻¹)
theorem evaluation_fiber_mono {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟 ≤ upperGradedFamily) (p : K × K) : 𝔟.evaluationFiber p ≤ upperGradedFamily.evaluationFiber p :=
  iSup_mono fun e => subspace_map_mono _ (h e)
theorem level_deficit_monotone : Monotone fun e : ℕ => e * 𝔟.endomorphismRank - RankedSubspaceSystem.subspaceRank (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by have : _ ≤ 𝔟.endomorphismRank := le_ciSup 𝔟.bdd_above_rank_increments e; push_cast; linarith
private theorem level_rank_le_mul_asymptotic_rank (e : ℕ) : subspaceRank (𝔟.b e) ≤ e * 𝔟.endomorphismRank := by
  have h := 𝔟.level_deficit_monotone (Nat.zero_le e)
  simp at h
  linarith [rank_fin_zero_subspace (𝔟.b 0)]
theorem degree_defect_nonneg : 0 ≤ 𝔟.degreeDefect := Real.iSup_nonneg fun e => by linarith [𝔟.level_rank_le_mul_asymptotic_rank e]
theorem HasBoundedDegreeDefect.tendsto_defect_sequence {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) :
    Tendsto (fun e : ℕ => e * 𝔟.endomorphismRank - RankedSubspaceSystem.subspaceRank (𝔟.b e)) atTop (𝓝 𝔟.degreeDefect) := tendsto_atTop_ciSup 𝔟.level_deficit_monotone h
private theorem HasBoundedDegreeDefect.level_deficit_le_degree_defect {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) (e : ℕ) : e * 𝔟.endomorphismRank - subspaceRank (𝔟.b e) ≤ 𝔟.degreeDefect :=
  le_ciSup h e
theorem evaluation_fiber_const (S : M.Sub Unit) (p : K × K) : (const S).evaluationFiber p = S := by
  refine le_antisymm (iSup_le fun e => (subspace_pow_unit_eq S).le.trans' ?_) (le_iSup_of_le 1 fun y hy => ?_)
  · dsimp only [const]
    rw [coordinate_product_const_eq_pow]
    exact matrix_map_pow_le _ S
  · refine mem_subspace_map.2 ⟨fun _ => y (), (mem_coordinate_product_iff _ _).2 fun _ => hy, funext fun k => ?_⟩
    simp [generated_subspace_action_apply, homogeneousEvaluationMatrix]
private theorem rank_const_family_level (S : M.Sub Unit) (e : ℕ) : subspaceRank ((const S).b e) = e * subspaceRank S := by
  simp [const, rank_coordinate_product_eq_sum]
theorem asymptotic_rank_const_family (S : M.Sub Unit) : (const S).endomorphismRank = RankedSubspaceSystem.subspaceRank S := by
  simp [endomorphismRank, rank_const_family_level, add_mul]
theorem const_family_bounded_zero_defect (S : M.Sub Unit) : (const S).HasBoundedDegreeDefect ∧ (const S).degreeDefect = 0 := by
  simp [HasBoundedDegreeDefect, degreeDefect, asymptotic_rank_const_family, rank_const_family_level]
theorem const_top_family_apply (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := coordinate_product_top
theorem const_bot_family_apply (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := coordinate_product_bot
private theorem slope_maximizer_compatibility {x C : ℝ} (h : ∀ k : ℕ, k * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := exists_nat_gt (C / x)
  linarith [h k, (div_lt_iff₀ (not_le.1 hx)).1 hk]

/-- Two-sided linear bounds with bounded error identify the asymptotic rank with their common slope. -/
private theorem asymptotic_rank_eq_of_linear_bounds {𝔟 : SaturatedGradedFamily M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ subspaceRank (𝔟.b e))
    (high : ∀ e : ℕ, subspaceRank (𝔟.b e) ≤ e * ρ) : 𝔟.endomorphismRank = ρ := by
  refine le_antisymm (ciSup_le fun n => sub_nonpos.1 (slope_maximizer_compatibility (C := C) fun k => ?_))
    (sub_nonpos.1 (slope_maximizer_compatibility (C := C) fun k => by linarith [low k, 𝔟.level_rank_le_mul_asymptotic_rank k]))
  have sum (k : ℕ) : k * (subspaceRank (𝔟.b (n + 1)) - subspaceRank (𝔟.b n)) ≤ subspaceRank (𝔟.b (n + k)) - subspaceRank (𝔟.b n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := 𝔟.rank_increment_monotone (Nat.le_add_right n k)
      rw [← add_assoc]
      push_cast
      simp only at this
      linarith
  have := sum k
  have := low n
  have := high (n + k)
  push_cast at *
  linarith

section
variable [Infinite K] {𝔟 upperGradedFamily}
set_option linter.unusedSectionVars false
theorem asymptotic_inf_rank_le_fiber_rank (𝔟 upperGradedFamily : SaturatedGradedFamily M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.meet_closed upperGradedFamily).endomorphismRank ≤ RankedSubspaceSystem.subspaceRank (M := M) (𝔟.evaluationFiber p ⊓ upperGradedFamily.evaluationFiber p) := by
  rw [← rank_evaluation_fiber_eq_asymptotic _ hp]
  exact strictMono_subspace_rank.monotone (le_inf (evaluation_fiber_mono (fun _ => inf_le_left) p) (evaluation_fiber_mono (fun _ => inf_le_right) p))
private theorem level_inf_rank_bound (𝔟 upperGradedFamily : SaturatedGradedFamily M) (e : ℕ) : subspaceRank (M := M) (𝔟.b e ⊔ upperGradedFamily.b e) =
    subspaceRank (𝔟.b e) + subspaceRank (upperGradedFamily.b e) - subspaceRank ((𝔟.meet_closed upperGradedFamily).b e) :=
  eq_sub_of_add_eq (subspace_rank_modular _ _)

private theorem rank_eval_sup_le_sat_join_fiber (𝔟 upperGradedFamily : SaturatedGradedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    subspaceRank (M := M) ((𝔟.b e ⊔ upperGradedFamily.b e).map (homogeneousEvaluationMatrix p e)) ≤ 𝔟.endomorphismRank + upperGradedFamily.endomorphismRank - subspaceRank (M := M) (𝔟.evaluationFiber p ⊓ upperGradedFamily.evaluationFiber p) := by
  have := subspace_rank_modular (𝔟.evaluationFiber p) (upperGradedFamily.evaluationFiber p)
  have := strictMono_subspace_rank.monotone (sup_le_sup (𝔟.evaluation_step_le_fiber p e) (upperGradedFamily.evaluation_step_le_fiber p e))
  rw [subspace_map_sup, rank_evaluation_fiber_eq_asymptotic _ hp, rank_evaluation_fiber_eq_asymptotic _ hp] at *
  linarith
private theorem fiber_inf_rank_comparison (𝔟 upperGradedFamily : SaturatedGradedFamily M) (s : OnePoint K) (e : ℕ) :
    subspaceRank (M := M) ((𝔟.b e ⊔ upperGradedFamily.b e).map (homogeneousEvaluationMatrix (toRealCoordinates s) e)) ≤ 𝔟.endomorphismRank + upperGradedFamily.endomorphismRank - (𝔟.meet_closed upperGradedFamily).endomorphismRank :=
  (rank_eval_sup_le_sat_join_fiber 𝔟 upperGradedFamily (projective_coordinates_ne_zero s) e).trans (by linarith [asymptotic_inf_rank_le_fiber_rank 𝔟 upperGradedFamily (projective_coordinates_ne_zero s)])
theorem HasBoundedDegreeDefect.meet_closed (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) : (𝔟.meet_closed upperGradedFamily).HasBoundedDegreeDefect := by
  refine ⟨𝔟.degreeDefect + upperGradedFamily.degreeDefect, ?_⟩
  rintro _ ⟨e, rfl⟩
  dsimp only
  linarith [rank_le_of_cofinite_eval_rank_le (Eventually.of_forall fun s => fiber_inf_rank_comparison 𝔟 upperGradedFamily s e),
    level_inf_rank_bound 𝔟 upperGradedFamily e, h.level_deficit_le_degree_defect e, h'.level_deficit_le_degree_defect e]

/-- Pointwise evaluation bounds and level rank estimates control the asymptotic rank and degree defect of the saturated family. -/
theorem saturation_rank_and_defect_bounds {a : GradedSubspaceFamily M} (h : a.IsLinearMulStable) (ρ C : ℝ) (hEventuallyLocal : ∀ s e, RankedSubspaceSystem.subspaceRank (M := M) ((a e).map (homogeneousEvaluationMatrix (toRealCoordinates s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ RankedSubspaceSystem.subspaceRank (a e)) :
    (gen a h).HasBoundedDegreeDefect ∧ (gen a h).endomorphismRank = ρ ∧ (gen a h).degreeDefect ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => RankedSubspaceSystem.subspaceRank (M := M) (⨆ e, (a e).map (homogeneousEvaluationMatrix (toRealCoordinates s) e))) cofinite (𝓝 ρ) := by
  have hle := graded_family_le_saturation a
  have low (e : ℕ) : e * ρ - C ≤ subspaceRank ((gen a h).b e) := (hlg e).trans (strictMono_subspace_rank.monotone (hle e))
  have hrk := asymptotic_rank_eq_of_linear_bounds low fun e => by
    show subspaceRank (a.saturateGradedFamily e) ≤ _
    rw [saturation_eq_iSup_linear_products]
    exact rank_iSup_le_of_directed (linear_product_pullbacks_directed h e) fun x => rank_le_of_cofinite_eval_rank_le
      ((x.2.eventually_eval_product_comap_le e).mono fun s hs => (strictMono_subspace_rank.monotone (hs _)).trans (hEventuallyLocal s _))
  have H (e : ℕ) : e * (gen a h).endomorphismRank - subspaceRank ((gen a h).b e) ≤ C := by rw [hrk]; linarith [low e]
  refine ⟨⟨C, by rintro _ ⟨e, rfl⟩; exact H e⟩, hrk, ciSup_le H, hle, ?_⟩
  simpa using (summable_of_sum_le (c := C) (fun s => sub_nonneg.2 (rank_iSup_le_of_directed (M := M)
    (GradedSaturation.evaluation_images_monotone h (projective_coordinates_ne_zero s)).directed_le (hEventuallyLocal s))) fun T => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith [hlg T.card, (rank_le_sum_evaluation_ranks T (a T.card)).trans (Finset.sum_le_sum fun s _ =>
      strictMono_subspace_rank.monotone (le_iSup (fun e => (a e).map (homogeneousEvaluationMatrix (toRealCoordinates s) e)) T.card))]).tendsto_cofinite_zero.const_sub ρ

/-- The saturated join has bounded degree defect, and its asymptotic rank is the sum of the ranks minus the intersection rank. -/
private theorem saturated_join_bounded_defect_and_rank (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    (𝔟.ofWeightedSteps upperGradedFamily).HasBoundedDegreeDefect ∧ (𝔟.ofWeightedSteps upperGradedFamily).endomorphismRank = 𝔟.endomorphismRank + upperGradedFamily.endomorphismRank - (𝔟.meet_closed upperGradedFamily).endomorphismRank :=
  (saturation_rank_and_defect_bounds (𝔟.sat.mul.join_closed upperGradedFamily.sat.mul) _ (𝔟.degreeDefect + upperGradedFamily.degreeDefect)
      (fiber_inf_rank_comparison 𝔟 upperGradedFamily) fun e => by
    linarith [level_inf_rank_bound 𝔟 upperGradedFamily e, h.level_deficit_le_degree_defect e, h'.level_deficit_le_degree_defect e,
      (𝔟.meet_closed upperGradedFamily).level_rank_le_mul_asymptotic_rank e]).imp_right (·.1)
theorem HasBoundedDegreeDefect.ofWeightedSteps (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) : (𝔟.ofWeightedSteps upperGradedFamily).HasBoundedDegreeDefect := (saturated_join_bounded_defect_and_rank h h').1
/-- For families with bounded degree defect, asymptotic rank is modular with respect to saturated join and intersection. -/
theorem asymptotic_rank_join_add_inf (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) : (𝔟.ofWeightedSteps upperGradedFamily).endomorphismRank + (𝔟.meet_closed upperGradedFamily).endomorphismRank = 𝔟.endomorphismRank + upperGradedFamily.endomorphismRank := by
  linarith [(saturated_join_bounded_defect_and_rank h h').2]
theorem le_saturated_join_left : 𝔟 ≤ 𝔟.ofWeightedSteps upperGradedFamily :=
  fun e => le_sup_left.trans (graded_family_le_saturation (fun e => 𝔟.b e ⊔ upperGradedFamily.b e) e)
theorem le_saturated_join_right : upperGradedFamily ≤ 𝔟.ofWeightedSteps upperGradedFamily :=
  fun e => le_sup_right.trans (graded_family_le_saturation (fun e => 𝔟.b e ⊔ upperGradedFamily.b e) e)

theorem drop (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) (T : Finset (OnePoint K)) :
    (𝔟.ofWeightedSteps upperGradedFamily).degreeDefect + (𝔟.meet_closed upperGradedFamily).degreeDefect + ∑ s ∈ T, (RankedSubspaceSystem.subspaceRank (M := M) (𝔟.evaluationFiber (toRealCoordinates s) ⊓ upperGradedFamily.evaluationFiber (toRealCoordinates s)) - (𝔟.meet_closed upperGradedFamily).endomorphismRank)
      ≤ 𝔟.degreeDefect + upperGradedFamily.degreeDefect := by
  obtain ⟨q, hq, hL⟩ := exists_vanishing_product_rank_bound (M := M) T
  have shift_scale_tendsto_atTop := saturated_join_bounded_defect_and_rank h h'
  refine le_of_tendsto' ((shift_scale_tendsto_atTop.1.tendsto_defect_sequence.add ((h.meet_closed h').tendsto_defect_sequence.comp
      (tendsto_add_atTop_nat T.card))).add_const _)
    fun e => ?_
  have h1 := hL e _ rfl (𝔟.b (e + T.card) ⊔ upperGradedFamily.b (e + T.card))
  have h2 : _ ≤ subspaceRank ((𝔟.ofWeightedSteps upperGradedFamily).b e) :=
    strictMono_subspace_rank.monotone (linear_product_pullback_le_saturation (a := fun e => 𝔟.b e ⊔ upperGradedFamily.b e) hq rfl)
  have h3 := Finset.sum_le_sum fun s (_ : s ∈ T) => rank_eval_sup_le_sat_join_fiber 𝔟 upperGradedFamily (projective_coordinates_ne_zero s) (e + T.card)
  have := level_inf_rank_bound 𝔟 upperGradedFamily (e + T.card)
  have := h.level_deficit_le_degree_defect (e + T.card)
  have := h'.level_deficit_le_degree_defect (e + T.card)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply] at h3 ⊢
  rw [shift_scale_tendsto_atTop.2]
  push_cast at *
  linarith
theorem tendsto_subspace_inf (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    Tendsto (fun s : OnePoint K => RankedSubspaceSystem.subspaceRank (M := M) (𝔟.evaluationFiber (toRealCoordinates s) ⊓ upperGradedFamily.evaluationFiber (toRealCoordinates s))) cofinite (𝓝 (𝔟.meet_closed upperGradedFamily).endomorphismRank) := by
  simpa using (summable_of_sum_le (c := 𝔟.degreeDefect + upperGradedFamily.degreeDefect)
      (fun s => sub_nonneg.2 (asymptotic_inf_rank_le_fiber_rank 𝔟 upperGradedFamily (projective_coordinates_ne_zero s)))
    fun T => by linarith [drop h h' T, (𝔟.ofWeightedSteps upperGradedFamily).degree_defect_nonneg, (𝔟.meet_closed upperGradedFamily).degree_defect_nonneg]).tendsto_cofinite_zero.add_const (𝔟.meet_closed upperGradedFamily).endomorphismRank
end

/-- A rank-preserving subspace morphism preserves asymptotic rank, decreases degree defect, and asymptotically commutes with point evaluations along the cofinite filter. -/
theorem induced_family_rank_defect_and_fibers [Infinite K] {N : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (h : 𝔟.HasBoundedDegreeDefect) :
    (𝔟.inducedRankedMorphism d).HasBoundedDegreeDefect ∧ (𝔟.inducedRankedMorphism d).endomorphismRank = 𝔟.endomorphismRank ∧ (𝔟.inducedRankedMorphism d).degreeDefect ≤ 𝔟.degreeDefect ∧
      Tendsto (fun s => ContinuousValuedLattice.valuationDistance ((𝔟.inducedRankedMorphism d).evaluationFiber (toRealCoordinates s)) (d.gradedTarget Unit (𝔟.evaluationFiber (toRealCoordinates s)))) cofinite (𝓝 0) := by
  have g s e : _ ≤ d.gradedTarget Unit (𝔟.evaluationFiber (toRealCoordinates s)) :=
    (d.map_le _ _).trans ((d.gradedTarget Unit).mono (𝔟.evaluation_step_le_fiber _ e))
  obtain ⟨hf, hr, hd, hle, ht⟩ := saturation_rank_and_defect_bounds (𝔟.sat.mul.inducedRankedMorphism d) 𝔟.endomorphismRank 𝔟.degreeDefect
    (fun s e => (strictMono_subspace_rank.monotone (g s e)).trans_eq (by rw [d.preserves_subspace_rank, rank_evaluation_fiber_eq_asymptotic _ (projective_coordinates_ne_zero s)]))
    fun e => by linarith [h.level_deficit_le_degree_defect e, d.preserves_subspace_rank (Fin e) (𝔟.b e)]
  refine ⟨hf, hr, hd, squeeze_zero (fun s => ContinuousValuedLattice.valuation_distance_nonneg _ _) (fun s => ?_)
    (by simpa using (ht.const_sub 𝔟.endomorphismRank).const_mul 2)⟩
  have := subspace_rank_modular ((𝔟.inducedRankedMorphism d).evaluationFiber (toRealCoordinates s)) (d.gradedTarget Unit (𝔟.evaluationFiber (toRealCoordinates s)))
  have := strictMono_subspace_rank.monotone (le_inf (iSup_mono fun e => subspace_map_mono _ (hle e)) (iSup_le (g s)) : _ ≤ (𝔟.inducedRankedMorphism d).evaluationFiber (toRealCoordinates s) ⊓ _)
  have := ((𝔟.inducedRankedMorphism d).rank_evaluation_fiber_eq_asymptotic (projective_coordinates_ne_zero s)).trans hr
  have := (d.preserves_subspace_rank Unit _).trans (𝔟.rank_evaluation_fiber_eq_asymptotic (projective_coordinates_ne_zero s))
  simp only [ContinuousValuedLattice.valuationDistance, lattice_val_eq_subspace_rank]
  linarith
end SaturatedGradedFamily
end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace GradedMatrixCalculus
open SubspaceSystem.Sub RankedSubspaceSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (𝔟 : SaturatedGradedFamily M)

/-- Pointwise equality of level ranks determines the asymptotic rank, boundedness of the degree defect, and the degree defect itself. -/
theorem asymptotic_invariants_of_level_rank_eq {N : RankedSubspaceSystem.{0} K} {𝔞 : SaturatedGradedFamily N} {𝔟 : SaturatedGradedFamily M} (h : ∀ e, subspaceRank (𝔞.b e) = subspaceRank (𝔟.b e)) :
    𝔞.endomorphismRank = 𝔟.endomorphismRank ∧ (𝔞.HasBoundedDegreeDefect ↔ 𝔟.HasBoundedDegreeDefect) ∧ 𝔞.degreeDefect = 𝔟.degreeDefect := by
  simp [SaturatedGradedFamily.HasBoundedDegreeDefect, SaturatedGradedFamily.degreeDefect, SaturatedGradedFamily.endomorphismRank, h]

/-- The rank difference over a fixed length increment converges to that increment times the asymptotic rank. -/
theorem tendsto_rank_gap_eq_mul_asymptotic (q : ℕ) : Tendsto (fun e => subspaceRank (𝔟.b (e + q)) - subspaceRank (𝔟.b e)) atTop (𝓝 (q * 𝔟.endomorphismRank)) := by
  have h := tendsto_finsetSum (Finset.range q) fun i _ => 𝔟.tendsto_rank_increment_to_asymptotic.comp (Filter.tendsto_add_atTop_nat i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h.congr fun e => Finset.sum_range_sub (fun i => subspaceRank (𝔟.b (e + i))) q

/-- The supremum of the images of the graded levels under truncation to a specified number of initial coefficients. -/
def initialJet (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)
theorem polynomial_image_le_initial_jet {p : K[X]} {e e' : ℕ} (h : p.natDegree + e ≤ e') (q : ℕ) :
    (𝔟.b e).map (polynomialMulMatrix p e q) ≤ (𝔟.b e').map (trunc K q e') := by
  rw [← trunc_mul_polynomial_mul_matrix h, ← subspace_map_map_eq_mul]
  exact subspace_map_mono _ (map_polynomial_le_of_linear_mul_stable 𝔟.sat.mul fun j hj => by omega)
theorem initial_coefficient_images_monotone (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) := fun e e' h => by
  simpa [trunc_eq_polynomial_mul_one] using polynomial_image_le_initial_jet 𝔟 (p := 1) (by simpa using h) q

theorem rank_initial_jet (q : ℕ) : subspaceRank (initialJet 𝔟 q) = q * 𝔟.endomorphismRank := by
  refine tendsto_nhds_unique ((NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone (initial_coefficient_images_monotone 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)) ((tendsto_rank_gap_eq_mul_asymptotic 𝔟 q).congr fun e => ?_)
  rw [rank_eq_kernel_part_add_image_rank (pullback_bot_X_pow_matrix q e) (trunc_kernel_eq_X_pow_image q e) (𝔟.b (e + q)),
    (HasPolynomialPullback.polynomial_pullback_X_pow 𝔟.sat q).comap_eq e _ rfl]
  exact add_sub_cancel_right _ _
theorem initial_jet_map_mul_X_pow_le (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (initialJet 𝔟 q).map (polynomialMulMatrix (r * X ^ i) q n) ≤ initialJet 𝔟 n := by
  simp only [initialJet, matrix_map_iSup, subspace_map_map_eq_mul, polynomial_mul_X_pow_matrix_mul_trunc r hn]
  exact iSup_le fun e => (polynomial_image_le_initial_jet 𝔟 le_rfl n).trans (le_iSup_of_le _ le_rfl)

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem homogeneous_substitution_matrix_inv (e : ℕ) : (homogeneousSubstitutionMatrix g e)⁻¹ = homogeneousSubstitutionMatrix g⁻¹ e :=
  Matrix.inv_eq_left_inv <| by
    rw [← homogeneous_substitution_matrix_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), homogeneous_substitution_matrix_one]
theorem substitution_comap_eq_inverse_map {e : ℕ} (A : M.Sub (Fin e)) : A.pullbackTensorValuation (homogeneousSubstitutionMatrix g e) = A.map (homogeneousSubstitutionMatrix g⁻¹ e) := by
  rw [pullback_eq_map_inv_of_det_ne (homogeneous_substitution_det_ne_zero hg e), homogeneous_substitution_matrix_inv hg]
theorem saturated_substitution_comap : GradedSubspaceFamily.IsSaturated fun e => (𝔟.b e).pullbackTensorValuation (homogeneousSubstitutionMatrix g e) := by
  simp only [substitution_comap_eq_inverse_map hg]
  exact 𝔟.sat.changeProjectiveCoordinates (Matrix.GeneralLinearGroup.mkOfDetNeZero g⁻¹ (by simpa using hg))

/-- The saturated family obtained by pulling each level back along an invertible homogeneous substitution matrix. -/
def substitutionPullback : SaturatedGradedFamily M := ⟨_, saturated_substitution_comap 𝔟 hg⟩
theorem jet_fiber_eq_initial_jet_pullback (q : ℕ) : 𝔟.jetFiber g q = initialJet (substitutionPullback 𝔟 hg) q := rfl
theorem jet_extract_map_eq_trunc_comap (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (jetExtractionMatrix g q e) = (A.pullbackTensorValuation (homogeneousSubstitutionMatrix g e)).map (trunc K q e) := by
  rw [substitution_comap_eq_inverse_map hg, subspace_map_map_eq_mul, ← homogeneous_substitution_matrix_inv hg]
  rfl
omit hg in
private theorem kernel_vector_eval_mul_substitution (c : K) (e : ℕ) :
    homogeneousEvaluationMatrix (c • firstRowKernelVector g) e * homogeneousSubstitutionMatrix g e = (c * g.det) ^ (e - 1) • (tensorFunctional K 1 0 * trunc K 1 e) := by
  rw [evaluation_matrix_mul_substitution]
  ext _ i
  rcases i with ⟨_ | i, hi⟩ <;> simp [homogeneousEvaluationMatrix, tensorFunctional, trunc, Matrix.mul_apply, firstRowKernelVector, Matrix.det_fin_two]
  · ring
  · left
    ring

end GradedMatrixCalculus
end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace GradedMatrixCalculus
open SubspaceSystem.Sub RankedSubspaceSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (𝔟 : SaturatedGradedFamily M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

/-- Stacks the jet extraction matrices of all specified charts into one matrix. -/
def simultaneousJetMatrix (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => jetExtractionMatrix (g i.1) (q i.1) e i.2 j

/-- The product subspace in the disjoint union of the coordinate ranges for the prescribed jets. -/
abbrev jetBlockProduct (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := blockSubspaceProduct (fun v => Sigma.mk v) Λ

theorem rank_jet_block_product (Λ : ∀ v, M.Sub (Fin (q v))) : subspaceRank (jetBlockProduct q Λ) = ∑ v, subspaceRank (Λ v) :=
  rank_block_product_eq_sum (f := fun v => Sigma.mk v) ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ Λ

theorem jet_block_product_comap_eq_iInf (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (jetBlockProduct q Λ).pullbackTensorValuation (simultaneousJetMatrix g q e) = ⨅ v, (Λ v).pullbackTensorValuation (jetExtractionMatrix (g v) (q v) e) := by
  rw [jetBlockProduct, blockSubspaceProduct, matrix_comap_iInf]
  refine iInf_congr fun v => ?_
  rw [subspace_pullback_pullback_eq_mul]
  congr 1
  ext i j
  simp [reindexMatrix, simultaneousJetMatrix, Matrix.mul_apply]

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem simultaneous_jet_image_le_product (e : ℕ) : (𝔟.b e).map (simultaneousJetMatrix g q e) ≤ jetBlockProduct q fun v => 𝔟.jetFiber (g v) (q v) :=
  matrix_map_le_block_product _ fun v => (jet_extract_map_eq_trunc_comap (hg v) _ _).trans_le (le_iSup_of_le e le_rfl)

private theorem first_row_pair_ne_zero (v : Fin k) : (g v 0 0, g v 0 1) ≠ 0 :=
  fun h => hg v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

theorem has_polynomial_pullback_row_pow_prod : HasPolynomialPullback 𝔟.b (∏ v, rowLinearPolynomial (g v) 0 ^ q v) (∑ v, q v) :=
  HasPolynomialPullback.finiteProduct _ fun v => (HasPolynomialPullback.windowLogLinearForm 𝔟.sat (first_row_pair_ne_zero hg v)).pow (q v)

theorem row_polynomial_pow_product_ne_zero : ∏ v, rowLinearPolynomial (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => first_row_pair_ne_zero hg v <| by
    simpa [rowLinearPolynomial, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)

variable (pairwise_distinct_directions : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include pairwise_distinct_directions

/-- Relates the rank of a graded level under simultaneous jet extraction to the rank of its preimage against a test subspace. -/
theorem simultaneous_jet_rank_comparison (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    subspaceRank (𝔟.b (e + ∑ v, q v) ⊓ T.pullbackTensorValuation (simultaneousJetMatrix g q _)) - subspaceRank (𝔟.b e) =
      subspaceRank ((𝔟.b (e + ∑ v, q v)).map (simultaneousJetMatrix g q _) ⊓ T) := by
  have hP := has_polynomial_pullback_row_pow_prod 𝔟 q hg
  have hKernelCondition : SubspaceSystem.Sub.pullbackTensorValuation (M := M.toSubspaceSystem) (simultaneousJetMatrix g q (e + ∑ v, q v)) ⊥ =
      SubspaceSystem.Sub.map (polynomialMulMatrix (∏ v, rowLinearPolynomial (g v) 0 ^ q v) e _) ⊤ := (simultaneous_jet_matrix_exact g hg pairwise_distinct_directions q e).2
  have hlen := rank_eq_kernel_part_add_image_rank (pullback_bot_polynomial_mul_matrix (row_polynomial_pow_product_ne_zero q hg) e _ hP.deg) hKernelCondition
    (𝔟.b (e + ∑ v, q v) ⊓ T.pullbackTensorValuation (simultaneousJetMatrix g q _))
  have htop : (T.pullbackTensorValuation (simultaneousJetMatrix g q (e + ∑ v, q v))).pullbackTensorValuation (polynomialMulMatrix (∏ v, rowLinearPolynomial (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (subspace_map_le_iff_le_pullback.1 (hKernelCondition ▸ subspace_pullback_mono _ bot_le))
  rw [subspace_inf_pullback_map, subspace_pullback_inf, htop, inf_top_eq, hP.comap_eq e _ rfl] at hlen
  linarith

end GradedMatrixCalculus
end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace GradedMatrixCalculus
open SubspaceSystem.Sub RankedSubspaceSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (𝔟 : SaturatedGradedFamily M) (Λ : IsAdmissibleReindexing K)

theorem rank_frobenius_pull_level_eq_sum (e : ℕ) : subspaceRank ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, subspaceRank (𝔟.b (presentationRank Λ.q r e)) :=
  rank_pull_eq_sum_residue_ranks Λ.q_pos 𝔟.b e

theorem frobenius_pull_rank_increment (e : ℕ) :
    subspaceRank ((𝔟.pull Λ).b (e + 1)) - subspaceRank ((𝔟.pull Λ).b e) = subspaceRank (𝔟.b (e / Λ.q + 1)) - subspaceRank (𝔟.b (e / Λ.q)) := by
  rw [rank_frobenius_pull_level_eq_sum, rank_frobenius_pull_level_eq_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (Finset.mem_univ _)]
  · obtain ⟨h₁, h₂⟩ := (residue_class_size_succ Λ.q_pos ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ e).1 rfl
    rw [h₁, h₂]
  · intro r _ hr
    rw [(residue_class_size_succ Λ.q_pos r e).2 hr, sub_self]

theorem frobenius_pull_asymptotic_rank : (𝔟.pull Λ).endomorphismRank = 𝔟.endomorphismRank := by
  have hs : Function.Surjective (· / Λ.q) := fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩
  unfold SaturatedGradedFamily.endomorphismRank
  simp only [frobenius_pull_rank_increment]
  exact hs.iSup_comp fun m => subspaceRank (𝔟.b (m + 1)) - subspaceRank (𝔟.b m)

theorem frobenius_pull_deficit_at_mul (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).endomorphismRank - subspaceRank ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.endomorphismRank - subspaceRank (𝔟.b m)) := by
  rw [frobenius_pull_asymptotic_rank, rank_frobenius_pull_level_eq_sum, Finset.sum_congr rfl fun r _ => by rw [residue_class_size_mul r.2 m]]
  simp
  ring

theorem frobenius_pull_bounded_defect_iff : (𝔟.pull Λ).HasBoundedDegreeDefect ↔ 𝔟.HasBoundedDegreeDefect := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  refine ⟨fun ⟨C, hC⟩ => ⟨C / Λ.q, ?_⟩, fun ⟨C, hC⟩ => ⟨Λ.q * C, ?_⟩⟩ <;> rintro _ ⟨e, rfl⟩
  · rw [le_div_iff₀ hq, mul_comm, ← frobenius_pull_deficit_at_mul]
    exact hC ⟨_, rfl⟩
  · exact ((𝔟.pull Λ).level_deficit_monotone (Nat.le_mul_of_pos_left e Λ.q_pos)).trans <|
      (frobenius_pull_deficit_at_mul 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hC ⟨e, rfl⟩) hq.le)

/-- The evaluation row restricted to a residue class is a scalar multiple of evaluation at the Frobenius-transformed coordinates. -/
theorem evaluation_matrix_residue_block (p : K × K) (e : ℕ) (r : Fin Λ.q) : (homogeneousEvaluationMatrix p e).submatrix id (signedRelRank e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (presentationRank Λ.q r e - 1))) • homogeneousEvaluationMatrix (Λ.φ p.1, Λ.φ p.2) (presentationRank Λ.q r e) := by
  ext u j
  have := j.2
  have : Λ.q * (presentationRank Λ.q r e - 1) + r < e := (lt_residue_class_size_iff r.2).1 (by omega)
  have : Λ.q * (j : ℕ) ≤ Λ.q * (presentationRank Λ.q r e - 1) := Nat.mul_le_mul_left _ (by omega)
  simp only [Matrix.submatrix_apply, homogeneousEvaluationMatrix, signedRelRank, Matrix.smul_apply, smul_eq_mul, Λ.field_equiv_apply_eq_pow]
  rw [show e - 1 - (Λ.q * (j : ℕ) + r) = e - 1 - r - Λ.q * (presentationRank Λ.q r e - 1) + Λ.q * (presentationRank Λ.q r e - 1 - j) by rw [Nat.mul_sub_left_distrib _ _ (j : ℕ)]; omega, pow_add, pow_add, pow_mul, pow_mul]
  ring


/-- A residue block of truncated substitution factors into a scalar coefficient and truncated substitution by the Frobenius-transformed matrix. -/
theorem trunc_substitution_frobenius_block (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * homogeneousSubstitutionMatrix g (Λ.q * m)).submatrix (signedRelRank n r') (signedRelRank _ r) =
      (rowLinearPolynomial g 0 ^ (r : ℕ) * rowLinearPolynomial g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (presentationRank Λ.q r' n) (presentationRank Λ.q r (Λ.q * m)) * homogeneousSubstitutionMatrix (g.map Λ.φ) (presentationRank Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  have hL : presentationRank Λ.q r (Λ.q * m) = m := residue_class_size_mul r.2 m
  have hf : ∀ j : Fin (presentationRank Λ.q r (Λ.q * m)),
      rowLinearPolynomial g 0 ^ (Λ.q * (j : ℕ) + r) * rowLinearPolynomial g 1 ^ (Λ.q * m - 1 - (Λ.q * j + r)) =
        (rowLinearPolynomial g 0 ^ (r : ℕ) * rowLinearPolynomial g 1 ^ (Λ.q - 1 - r)) * expand K Λ.q
          (rowLinearPolynomial (g.map Λ.φ) 0 ^ (j : ℕ) * rowLinearPolynomial (g.map Λ.φ) 1 ^ (presentationRank Λ.q r (Λ.q * m) - 1 - j)) := by
    intro j
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (j.2.trans_eq hL)
    have hm := congrArg (Λ.q * ·) hk
    have := r.2
    simp only [Nat.mul_add, Nat.mul_one] at hm
    simp only [_root_.map_mul, _root_.map_pow, rowLinearPolynomial, Matrix.map_apply, ← linear_form_frobenius_pow_eq_expand]
    rw [show Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * k by omega, show presentationRank Λ.q r (Λ.q * m) - 1 - j = k by omega, pow_add, pow_add, ← pow_mul, ← pow_mul]
    ring
  rw [trunc_mul_substitution_matrix, trunc_mul_substitution_matrix]
  exact coeff_columns_expand_residue_block (nat_degree_row_basis_lt g r) hf n r'

end GradedMatrixCalculus
end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

namespace SaturatedGradedFamily
open GradedMatrixCalculus SubspaceSystem.Sub RankedSubspaceSystem
variable (𝔟 upperGradedFamily : SaturatedGradedFamily M)
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem chart_trunc_images_monotone (q : ℕ) : Monotone fun e => ((𝔟.b e).pullbackTensorValuation (homogeneousSubstitutionMatrix g e)).map (trunc K q e) :=
  initial_coefficient_images_monotone (substitutionPullback 𝔟 hg) q
theorem rank_jet_fiber (q : ℕ) : RankedSubspaceSystem.subspaceRank (𝔟.jetFiber g q) = q * 𝔟.endomorphismRank := by
  have h := asymptotic_invariants_of_level_rank_eq (𝔞 := substitutionPullback 𝔟 hg) (𝔟 := 𝔟) fun e => by
    rw [show (substitutionPullback 𝔟 hg).b e = _ from substitution_comap_eq_inverse_map hg (𝔟.b e)]
    exact GradedMatrixCalculus.rank_matrix_map_of_trivial_kernel (pullback_bot_of_det_ne (homogeneous_substitution_det_ne_zero (by simpa using hg) e)) _
  rw [← h.1]
  exact rank_initial_jet (substitutionPullback 𝔟 hg) q
theorem jet_one_coordinate_eq_evaluation : (𝔟.jetFiber g 1).map (tensorFunctional K 1 0) = 𝔟.evaluationFiber (firstRowKernelVector g) := by
  rw [← 𝔟.evaluation_fiber_smul_of_ne_zero _ (inv_ne_zero hg)]
  simp only [jetFiber, evaluationFiber, matrix_map_iSup, subspace_map_map_eq_mul, substitution_comap_eq_inverse_map hg]
  refine iSup_congr fun e => congrArg (fun t => (𝔟.b e).map t) ?_
  have h := kernel_vector_eval_mul_substitution (g := g) g.det⁻¹ e
  rw [inv_mul_cancel₀ hg, one_pow, one_smul] at h
  rw [← homogeneous_substitution_matrix_inv hg, ← Matrix.mul_assoc, ← h,
    Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero hg e))]
theorem trunc_map_jet_fiber_eq {q q' : ℕ} (h : q ≤ q') : (𝔟.jetFiber g q').map (trunc K q q') = 𝔟.jetFiber g q := by
  simp only [jetFiber, matrix_map_iSup, subspace_map_map_eq_mul, trunc_mul_trunc_of_le h]
theorem jet_fiber_comap_X_pow (q i : ℕ) : (𝔟.jetFiber g (q + i)).pullbackTensorValuation (polynomialMulMatrix (X ^ i) q (q + i)) = 𝔟.jetFiber g q := by
  refine (subspace_eq_of_le_of_rank_ge (subspace_map_le_iff_le_pullback.1 (by simpa [jet_fiber_eq_initial_jet_pullback 𝔟 hg] using initial_jet_map_mul_X_pow_le (substitutionPullback 𝔟 hg) 1 (i := i) (q := q) le_rfl)) ?_).symm
  have h := rank_eq_kernel_part_add_image_rank (pullback_bot_X_pow_matrix i q) (trunc_kernel_eq_X_pow_image i q) (𝔟.jetFiber g (q + i))
  rw [trunc_map_jet_fiber_eq 𝔟 hg (Nat.le_add_left i q)] at h
  push_cast [rank_jet_fiber 𝔟 hg] at h ⊢
  linarith
theorem jet_fiber_polynomial_map_le (r : K[X]) (q : ℕ) : (𝔟.jetFiber g q).map (polynomialMulMatrix r q q) ≤ 𝔟.jetFiber g q := by
  simpa [jet_fiber_eq_initial_jet_pullback 𝔟 hg] using initial_jet_map_mul_X_pow_le (substitutionPullback 𝔟 hg) r (i := 0) (q := q) (n := q) le_rfl
end
theorem jet_fiber_const (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const S).jetFiber g q = coordinateProduct fun _ => S := by
  refine subspace_eq_of_le_of_rank_ge (iSup_le fun e => ?_) ?_
  · rw [substitution_comap_eq_inverse_map hg, subspace_map_map_eq_mul]
    simpa only [const, GradedSaturation.coordinate_product_const_eq_pow] using matrix_map_pow_le _ S
  · simp [rank_jet_fiber _ hg, rank_coordinate_product_eq_sum, asymptotic_rank_const_family]
theorem jet_fiber_mono {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟 ≤ upperGradedFamily) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    𝔟.jetFiber g q ≤ upperGradedFamily.jetFiber g q :=
  iSup_mono fun e => subspace_map_mono _ (subspace_pullback_mono _ (h e))
theorem tendsto_simultaneous_jet_rank {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (pairwise_distinct_directions : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => RankedSubspaceSystem.subspaceRank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).pullbackTensorValuation (jetExtractionMatrix (g v) (q v) _)) -
      RankedSubspaceSystem.subspaceRank (𝔟.b e)) atTop (𝓝 (∑ v, RankedSubspaceSystem.subspaceRank (M := M) (𝔟.jetFiber (g v) (q v) ⊓ Λ v))) := by
  set S := jetBlockProduct q fun v => 𝔟.jetFiber (g v) (q v)
  set A := fun e => (𝔟.b (e + ∑ v, q v)).map (simultaneousJetMatrix g q _)
  have hA : ∀ e, subspaceRank (A e) = subspaceRank (𝔟.b (e + ∑ v, q v)) - subspaceRank (𝔟.b e) := fun e => by
    simpa [A] using (simultaneous_jet_rank_comparison 𝔟 q hg pairwise_distinct_directions e ⊤).symm
  have hS : subspaceRank S = ((∑ v, q v : ℕ) : ℝ) * 𝔟.endomorphismRank := by simp [S, rank_jet_block_product, rank_jet_fiber 𝔟 (hg _), Finset.sum_mul]
  have h1 : Tendsto (fun e => subspaceRank S - subspaceRank (A e)) atTop (𝓝 0) := by
    simpa [hA, hS] using (tendsto_rank_gap_eq_mul_asymptotic 𝔟 (∑ v, q v)).const_sub (((∑ v, q v : ℕ) : ℝ) * 𝔟.endomorphismRank)
  have hlim : ∑ v, subspaceRank (𝔟.jetFiber (g v) (q v) ⊓ Λ v) = subspaceRank (S ⊓ jetBlockProduct q Λ) := by
    rw [← rank_jet_block_product]
    exact (congrArg subspaceRank (block_subspace_product_inf _ _ _)).symm
  simp_rw [← jet_block_product_comap_eq_iInf, simultaneous_jet_rank_comparison 𝔟 q hg pairwise_distinct_directions, hlim]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun e => subspaceRank (S ⊓ jetBlockProduct q Λ) - (subspaceRank S - subspaceRank (A e)))
    (by simpa using tendsto_const_nhds.sub h1) tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have : subspaceRank (S ⊓ jetBlockProduct q Λ) - subspaceRank (A e ⊓ jetBlockProduct q Λ) ≤ subspaceRank S - subspaceRank (A e) := by
      simpa only [lattice_val_eq_subspace_rank, inf_comm (jetBlockProduct q Λ)] using
        ContinuousValuedLattice.val_inf_increment_le (jetBlockProduct q Λ) (simultaneous_jet_image_le_product 𝔟 q hg (e + ∑ v, q v))
    linarith
  · exact strictMono_subspace_rank.monotone (inf_le_inf_right _ (simultaneous_jet_image_le_product 𝔟 q hg (e + ∑ v, q v)))
section
variable {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
  (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
include hφ
theorem _root_.Shukta.PolynomialFiltrations.hom_preserves_all_subspace_ranks (ι : Type) [Fintype ι] (A : M.Sub ι) : RankedSubspaceSystem.subspaceRank (M := N) (φ.app ι A) = RankedSubspaceSystem.subspaceRank A :=
  GradedMatrixCalculus.hom_preserves_all_subspace_ranks φ hφ A
theorem hom_evaluation_fiber (p : K × K) : (𝔟.hom φ).evaluationFiber p = φ.app Unit (𝔟.evaluationFiber p) :=
  (iSup_congr fun _ => (φ.app_map_eq _ _).symm).trans (GradedMatrixCalculus.rank_preserving_hom_app_iSup φ hφ _).symm
theorem hom_jet_fiber (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).jetFiber g q = φ.app (Fin q) (𝔟.jetFiber g q) :=
  (iSup_congr fun e => by rw [φ.app_map_eq, φ.app_pullback_eq]; rfl).trans (GradedMatrixCalculus.rank_preserving_hom_app_iSup φ hφ _).symm
/-- A rank-preserving homomorphism preserves the asymptotic rank, bounded defect property, and degree defect of the graded family. -/
theorem hom_preserves_graded_invariants : (𝔟.hom φ).endomorphismRank = 𝔟.endomorphismRank ∧ ((𝔟.hom φ).HasBoundedDegreeDefect ↔ 𝔟.HasBoundedDegreeDefect) ∧ (𝔟.hom φ).degreeDefect = 𝔟.degreeDefect :=
  asymptotic_invariants_of_level_rank_eq fun e => hom_preserves_all_subspace_ranks φ hφ _ (𝔟.b e)
end
theorem change_coordinates_evaluation_fiber (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.changeProjectiveCoordinates γ).evaluationFiber p = 𝔟.evaluationFiber (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => by simp only [changeProjectiveCoordinates, subspace_map_map_eq_mul, evaluation_matrix_mul_substitution]
theorem change_coordinates_jet_fiber (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.changeProjectiveCoordinates γ).jetFiber (g * γ) q = 𝔟.jetFiber g q :=
  iSup_congr fun e => by
    dsimp only [changeProjectiveCoordinates]
    rw [homogeneous_substitution_matrix_mul, ← subspace_pullback_pullback_eq_mul, pullback_map_eq_of_det_ne (homogeneous_substitution_det_ne_zero γ.det_ne_zero e)]
/-- An invertible change of projective coordinates preserves the asymptotic rank, bounded defect property, and degree defect. -/
theorem change_coordinates_preserves_invariants (γ : GL (Fin 2) K) :
    (𝔟.changeProjectiveCoordinates γ).endomorphismRank = 𝔟.endomorphismRank ∧ ((𝔟.changeProjectiveCoordinates γ).HasBoundedDegreeDefect ↔ 𝔟.HasBoundedDegreeDefect) ∧ (𝔟.changeProjectiveCoordinates γ).degreeDefect = 𝔟.degreeDefect :=
  asymptotic_invariants_of_level_rank_eq fun e =>
    GradedMatrixCalculus.rank_matrix_map_of_trivial_kernel (pullback_bot_of_det_ne (homogeneous_substitution_det_ne_zero γ.det_ne_zero e)) _
theorem frobenius_pull_evaluation_fiber (Λ : IsAdmissibleReindexing K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).evaluationFiber p = 𝔟.evaluationFiber (Λ.φ p.1, Λ.φ p.2) := by
  refine subspace_eq_of_le_of_rank_ge (iSup_le fun e => ?_) (le_of_eq (by rw [rank_evaluation_fiber_eq_asymptotic _ hp, rank_evaluation_fiber_eq_asymptotic _ (show (Λ.φ p.1, Λ.φ p.2) ≠ 0 by simpa [Prod.ext_iff] using hp), frobenius_pull_asymptotic_rank]))
  rw [show (𝔟.pull Λ).b e = _ from pull_eq_residue_block_product 𝔟.b e]
  refine block_product_map_le (residue_class_reindex_bijective Λ.q_pos e) fun r => ?_
  rw [evaluation_matrix_residue_block]
  exact (matrix_map_smul_le _ _ _).trans (le_iSup_of_le _ le_rfl)
theorem frobenius_pull_degree_defect (Λ : IsAdmissibleReindexing K) :
    (𝔟.pull Λ).endomorphismRank = 𝔟.endomorphismRank ∧ ((𝔟.pull Λ).HasBoundedDegreeDefect ↔ 𝔟.HasBoundedDegreeDefect) ∧ (𝔟.pull Λ).degreeDefect = Λ.q * 𝔟.degreeDefect := by
  refine ⟨frobenius_pull_asymptotic_rank 𝔟 Λ, frobenius_pull_bounded_defect_iff 𝔟 Λ, ?_⟩
  by_cases h : 𝔟.HasBoundedDegreeDefect
  · exact tendsto_nhds_unique ((((frobenius_pull_bounded_defect_iff 𝔟 Λ).2 h).tendsto_defect_sequence.comp
      (tendsto_id.const_mul_atTop' Λ.q_pos)).congr (frobenius_pull_deficit_at_mul 𝔟 Λ))
      (h.tendsto_defect_sequence.const_mul _)
  · unfold degreeDefect
    rw [Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (frobenius_pull_bounded_defect_iff 𝔟 Λ).1 h), mul_zero]
theorem frobenius_pull_jet_fiber (Λ : IsAdmissibleReindexing K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).jetFiber (projectiveChartMatrix s) n = GradedSubspaceFamily.pull Λ.q (𝔟.jetFiber (projectiveChartMatrix (Λ.up 1 s))) n := by
  rw [show projectiveChartMatrix (Λ.up 1 s) = (projectiveChartMatrix s).map Λ.φ by
    induction s using OnePoint.rec <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [projectiveChartMatrix, IsAdmissibleReindexing.up]]
  have hg : (projectiveChartMatrix s).det ≠ 0 := by simp [projective_chart_det_eq_one]
  generalize projectiveChartMatrix s = g at hg ⊢
  have hTransformedMapProperty : (g.map Λ.φ).det ≠ 0 := (RingEquiv.map_det Λ.φ g).symm.trans_ne ((_root_.map_ne_zero _).2 hg)
  have hinv : (g.map Λ.φ)⁻¹ = g⁻¹.map Λ.φ := Matrix.inv_eq_left_inv <| by
    simp [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg)]
  refine subspace_eq_of_le_of_rank_ge ?_ (le_of_eq ?_)
  · rw [pull_eq_residue_block_product]
    refine iSup_le fun e => (chart_trunc_images_monotone (𝔟.pull Λ) hg n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    simp only [substitution_comap_eq_inverse_map hg, subspace_map_map_eq_mul]
    rw [show (𝔟.pull Λ).b (Λ.q * e) = _ from pull_eq_residue_block_product 𝔟.b _]
    refine block_product_map_le (residue_class_reindex_bijective Λ.q_pos _) fun r => matrix_map_le_block_product (signedRelRank n) fun r' => ?_
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, trunc_substitution_frobenius_block]
    refine (matrix_map_smul_le _ _ _).trans (le_iSup_of_le (presentationRank Λ.q r (Λ.q * e)) (le_of_eq ?_))
    rw [substitution_comap_eq_inverse_map hTransformedMapProperty, subspace_map_map_eq_mul, hinv]
  · rw [rank_pull_eq_sum_residue_ranks Λ.q_pos, rank_jet_fiber _ hg, frobenius_pull_asymptotic_rank]
    simp only [rank_jet_fiber 𝔟 hTransformedMapProperty, ← Finset.sum_mul, ← Nat.cast_sum, sum_residue_class_sizes Λ.q_pos]
end SaturatedGradedFamily
end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u

namespace SubspaceSystem
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.endomorphism_image_mono (f : M.admissibleEndomorphismAlgebra) {A B : M.Sub ι} (h : A ≤ B) : A.endomorphismImage f ≤ B.endomorphismImage f :=
  (endomorphism_image_preimage_gc f).monotone_l h

/-- A subspace is stable when applying the endomorphism coordinatewise keeps each vector in the subspace. -/
def Sub.IsEndomorphismStable (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem endomorphism_commutes_matrix_action (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    generated_subspace_action M.W t (fun i => f (x i)) = fun k => f (generated_subspace_action M.W t x k) := by
  ext
  simp [generated_subspace_action_apply]

theorem IsGeneratedSubspace.stable_of_generated_subspace {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.IsEndomorphismStable f)
    {S : M.Sub ι} (hS : IsGeneratedSubspace 𝒰 ι S) : S.IsEndomorphismStable f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => simp_all [Sub.IsEndomorphismStable, funext_iff]
  | inf _ _ hA hB => exact fun x hx => ⟨hA x hx.1, hB x hx.2⟩
  | sup _ _ hA hB =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    simpa [Pi.add_def] using Submodule.add_mem_sup (hA a ha) (hB b hb)
  | map t _ hA => exact fun _ ⟨y, hy, e⟩ => e ▸ ⟨_, hA y hy, endomorphism_commutes_matrix_action f t y⟩
  | comap t _ hB => exact fun x hx => by simpa [endomorphism_commutes_matrix_action] using hB _ hx
end SubspaceSystem

namespace RankedSubspaceSystem
open MetricCone SubspaceSystem ContinuousValuedLattice CompleteCAT0Space
variable {R : Type} [CommRing R] {M N : RankedSubspaceSystem.{u} R} {ι : Type} [Fintype ι]

private theorem hom_app_eq_self_of_generated {𝒰 : Set (M.Sub Unit)} {φ : M.toSubspaceSystem.Hom M.toSubspaceSystem}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : IsGeneratedSubspace 𝒰 ι S) : φ.app ι S = S := by
  induction hS <;> simp_all [φ.app_map_eq, φ.app_pullback_eq]

section generatedSubspaceClosure
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem generated_subspace_mem_closure {S : M.Sub ι} (h : IsGeneratedSubspace 𝒰 ι S) : S ∈ M.generatedSubspaceClosure 𝒰 ι := generated_mem_generated_closure h

theorem mem_generated_closure_of_approx {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.generatedSubspaceClosure 𝒰 ι, ContinuousValuedLattice.valuationDistance S T < ε) : S ∈ M.generatedSubspaceClosure 𝒰 ι :=
  generatedSubspaceClosure.closeGeneratedSubspaces h

theorem generated_subspace_closure_mono (h : 𝒰 ⊆ 𝒰') : M.generatedSubspaceClosure 𝒰 ι ⊆ M.generatedSubspaceClosure 𝒰' ι :=
  generatedSubspaceClosure.mono fun _ hU => generated_mem_generated_closure (IsGeneratedSubspace.gen (h hU))

variable {φ : M.toSubspaceSystem.Hom N.toSubspaceSystem}

private theorem hom_app_is_generated (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : IsGeneratedSubspace 𝒰 ι S) : IsGeneratedSubspace 𝒱 ι (φ.app ι S) := by
  induction hS <;> (try simp_all [φ.app_map_eq, φ.app_pullback_eq]) <;> constructor <;> simp_all

variable (hφ : ∀ S : M.Sub ι, subspaceRank (M := N) (φ.app ι S) = subspaceRank S)
include hφ

theorem hom_app_mem_generated_closure (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.generatedSubspaceClosure 𝒰 ι) :
    φ.app ι S ∈ N.generatedSubspaceClosure 𝒱 ι := by
  intro ε hε
  obtain ⟨B, hB, hd⟩ := hS ε hε
  exact ⟨_, hom_app_is_generated h hB, (valuation_distance_image_le (OrderHomClass.mono (φ.app ι)) hφ S B).trans_lt hd⟩
end generatedSubspaceClosure

theorem hom_app_eq_self_on_generated_closure {𝒰 : Set (M.Sub Unit)} {φ : M.toSubspaceSystem.Hom M.toSubspaceSystem}
    (hφ : ∀ S : M.Sub ι, subspaceRank (φ.app ι S) = subspaceRank S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.generatedSubspaceClosure 𝒰 ι) : φ.app ι S = S := by
  refine eq_of_valuation_distance_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (valuation_distance_nonneg _ _))
  obtain ⟨B, hB, hd⟩ := hS (ε / 2) (by positivity)
  linarith [hom_app_eq_self_of_generated h hB ▸ valuation_distance_image_le (OrderHomClass.mono (φ.app ι)) hφ S B,
    valuation_distance_triangle (φ.app ι S) B S, valuation_distance_comm B S]

section IsSplitAlongFiltration
variable {x x' : M.F} (h : ValuedFiltration.IsOppositeFiltration x x') (hm : x.slopeMoment = 0)
include h hm

/-- Compatibility with a normalized opposite pair extends from the generators to every subspace in their generated closure. -/
theorem compatible_of_mem_generated_closure {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, ValuedFiltration.IsSplitElement x x' U)
    {S : M.Sub Unit} (hS : S ∈ M.generatedSubspaceClosure 𝒰 Unit) : ValuedFiltration.IsSplitElement x x' S :=
  h.split_elements_form_closed_sublattice.2.2.2.2 fun ε hε => let ⟨B, hB, hd⟩ := hS ε hε
    ⟨B, replicate_filtration_unit x ▸ replicate_filtration_unit x' ▸ replicated_compatibility_of_generated h h𝒰 hB, hd⟩
end IsSplitAlongFiltration

/-- Projection onto the flat locus of an opposite pair preserves compatibility with a second normalized opposite pair when both endpoints are compatible. -/
theorem proj_flat_locus_preserves_compat {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1)
    {n n' m m' y : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') (hn : n.slopeMoment = 0) (hm : ValuedFiltration.IsOppositeFiltration m m')
    (km : ValuedFiltration.IsSplitAlongFiltration n n' m) (hSecondEndpointCompatible : ValuedFiltration.IsSplitAlongFiltration n n' m')
    (hFiltrationCompatibility : ValuedFiltration.IsSplitAlongFiltration n n' y) : ValuedFiltration.IsSplitAlongFiltration n n' (CompleteCAT0Space.proj {z | FlatLocus m m' z} y) := by
  refine fun b => (is_split_along_iff_pairing_sum_zero h hn _).2 fun a ha => ?_
  obtain ⟨e, he, h1, h2⟩ := exists_idempotent_of_opposite_steps h a ha
  have H (c d : K) (h : c + d + c * d = 0) : (1 + c • e) * (1 + d • e) = 1 := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul, he]
    linear_combination (norm := module) h • e
  obtain ⟨φ, hφ, happ⟩ := RankedSubspaceSystem.exists_hom_of_endomorphism_unit ⟨_, _, H (α - 1) (α⁻¹ - 1) (by field_simp; ring), H _ _ (by field_simp; ring)⟩
  have key (S : M.Sub Unit) : φ.app Unit S = S ↔ S = S ⊓ n.step a ⊔ S ⊓ n'.step (-a) := by
    rw [← h1, ← h2, ← endomorphism_stable_iff_idempotent_split he, happ]
    exact ⟨fun hS _ ⟨x, hx, hy⟩ => hy ▸ ((S.1.add_mem_iff_right hx).trans (S.1.smul_mem_iff (sub_ne_zero.2 h₁))).1 (hS ▸ ⟨x, hx, rfl⟩),
      fun hS => eq_of_le_of_val_le (fun _ ⟨x, hx, hy⟩ => hy ▸ ((S.1.add_mem_iff_right hx).trans (S.1.smul_mem_iff (sub_ne_zero.2 h₁))).2
        (hS ⟨x, hx, rfl⟩)) (happ Unit S ▸ hφ Unit S).ge⟩
  have fix (z : M.F) (hz : ValuedFiltration.IsSplitAlongFiltration n n' z) : mapFiltration φ (hφ Unit) z = z :=
    ValuedFiltration.eq_of_step_eq_on_dense dense_univ fun c _ => (key _).2 ((is_split_along_iff_pairing_sum_zero h hn _).1 (hz c) a ha)
  refine (key _).1 (congrArg (·.step b) (eq_proj_of_dist_le (closed_geodesic_convex_flat_locus hm) ?_ (fix y hFiltrationCompatibility ▸
    (isometry_map_filtration φ (hφ Unit)).dist_eq y (proj {z | FlatLocus m m' z} y)).le))
  show conePairing _ m + conePairing _ m' = 0
  rw [← fix m km, ← fix m' hSecondEndpointCompatible, map_filtration_pairing, map_filtration_pairing, fix m km, fix m' hSecondEndpointCompatible]
  exact proj_mem_closed_geodesic_convex (closed_geodesic_convex_flat_locus hm) y
end RankedSubspaceSystem

end Shukta
end
end
end

section
@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace Shukta
universe u

namespace SubspaceSystem
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub

theorem endomorphism_image_le_iff {f : M.admissibleEndomorphismAlgebra} {A B : M.Sub ι} :
    A.endomorphismImage f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  (endomorphism_image_preimage_gc f).le_iff_le

theorem endomorphism_image_sup (f : M.admissibleEndomorphismAlgebra) (A B : M.Sub ι) : (A ⊔ B).endomorphismImage f = A.endomorphismImage f ⊔ B.endomorphismImage f :=
  (endomorphism_image_preimage_gc f).l_sup

theorem endomorphism_image_bot (f : M.admissibleEndomorphismAlgebra) : (⊥ : M.Sub ι).endomorphismImage f = ⊥ :=
  (endomorphism_image_preimage_gc f).l_bot

theorem endomorphism_image_smul_le (c : R) (f : M.admissibleEndomorphismAlgebra) (A : M.Sub ι) : A.endomorphismImage (c • f) ≤ A.endomorphismImage f :=
  endomorphism_image_le_iff.2 fun x hx => (A.endomorphismImage f).1.smul_mem c ⟨x, hx, rfl⟩

theorem endomorphism_image_sub_le_sup (f g : M.admissibleEndomorphismAlgebra) (A : M.Sub ι) :
    A.endomorphismImage (f - g) ≤ A.endomorphismImage f ⊔ A.endomorphismImage g := by
  rw [sub_eq_add_neg]
  exact (endomorphism_image_add_le_sup _ _ _).trans (sup_le_sup_left (by simpa using endomorphism_image_smul_le (-1) g A) _)

theorem endomorphism_image_sum_le_of_forall {J : Type*} {s : Finset J} {f : J → M.admissibleEndomorphismAlgebra} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.endomorphismImage (f j) ≤ B) : A.endomorphismImage (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (A.endomorphismImage · ≤ B) (fun a b ha hb => (endomorphism_image_add_le_sup _ _ _).trans (sup_le ha hb))
    (by simp [endomorphism_image_zero]) h

theorem endomorphism_image_top_mul_le (f g : M.admissibleEndomorphismAlgebra) :
    (⊤ : M.Sub ι).endomorphismImage (f * g) ≤ (⊤ : M.Sub ι).endomorphismImage f := by
  rw [endomorphism_image_mul]
  exact endomorphism_image_mono f le_top

theorem endomorphism_image_top_eq_bot_iff {f : M.admissibleEndomorphismAlgebra} : (⊤ : M.Sub Unit).endomorphismImage f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ endomorphism_image_zero _⟩
  have hw : (fun _ : Unit => f.1 w) ∈ ((⊤ : M.Sub Unit).endomorphismImage f).1 := ⟨fun _ => w, by simp, rfl⟩
  simpa [h, funext_iff] using hw

theorem mem_idempotent_image_iff_fixed {e : M.admissibleEndomorphismAlgebra} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).endomorphismImage e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, by simp, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem endomorphism_image_le_idempotent_iff {e f : M.admissibleEndomorphismAlgebra} (he : e * e = e) :
    (⊤ : M.Sub Unit).endomorphismImage f ≤ (⊤ : M.Sub Unit).endomorphismImage e ↔ e * f = f :=
  ⟨fun h => Subtype.ext (LinearMap.ext fun w => (mem_idempotent_image_iff_fixed he).1 (h ⟨fun _ => w, by simp, rfl⟩) ()),
    fun h => h ▸ endomorphism_image_top_mul_le e f⟩

theorem endomorphism_image_inf_of_commute {e e' : M.admissibleEndomorphismAlgebra} (he : e * e = e) (hBasisEmbeddingOrPos : e' * e' = e')
    (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).endomorphismImage e ⊓ (⊤ : M.Sub ι).endomorphismImage e' = (⊤ : M.Sub ι).endomorphismImage (e * e') :=
  le_antisymm (fun x hx => ⟨x, by simp, funext fun i =>
    (congrArg e.1 ((mem_idempotent_image_iff_fixed hBasisEmbeddingOrPos).1 hx.2 i)).trans ((mem_idempotent_image_iff_fixed he).1 hx.1 i)⟩)
    (le_inf (endomorphism_image_top_mul_le e e') (h ▸ endomorphism_image_top_mul_le e' e))

theorem is_compl_idempotent_image {e : M.admissibleEndomorphismAlgebra} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).endomorphismImage e) ((⊤ : M.Sub ι).endomorphismImage (1 - e)) := by
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (by simpa using ((endomorphism_stable_iff_idempotent_split he ⊤).1 le_top).symm)⟩
  rw [endomorphism_image_inf_of_commute he (IsIdempotentElem.one_sub he) (by simp [mul_sub, sub_mul, he]), mul_sub, mul_one, he, sub_self,
    endomorphism_image_zero]

end Sub
end SubspaceSystem

namespace RankedSubspaceSystem
open SubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι : Type} [Fintype ι]

theorem rank_endomorphism_image_le (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (S : M.Sub ι) : subspaceRank (M := M) (S.endomorphismImage f) ≤ subspaceRank S := by
  linarith [rank_eq_endomorphism_image_add_kernel f S, subspace_rank_nonneg (S ⊓ Sub.endomorphismPreimage f ⊥)]

theorem rank_endomorphism_image_rel_le (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) {S T : M.Sub ι} (h : T ≤ S) :
    subspaceRank (M := M) (S.endomorphismImage f) - subspaceRank (M := M) (T.endomorphismImage f) ≤ subspaceRank S - subspaceRank T := by
  linarith [rank_eq_endomorphism_image_add_kernel f S, rank_eq_endomorphism_image_add_kernel f T,
    strictMono_subspace_rank.monotone (inf_le_inf_right (Sub.endomorphismPreimage f ⊥) h)]

theorem endomorphism_image_iSup {J : Sort*} (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).endomorphismImage f = ⨆ j, (A j).endomorphismImage f :=
  (Sub.endomorphism_image_preimage_gc f).l_iSup

theorem subspace_rank_sup_le_add (A B : M.Sub ι) : subspaceRank (A ⊔ B) ≤ subspaceRank A + subspaceRank B := by
  linarith [subspace_rank_modular A B, subspace_rank_nonneg (A ⊓ B)]

theorem rank_add_rank_of_is_compl {A B : M.Sub Unit} (h : IsCompl A B) : subspaceRank A + subspaceRank B = M.totalValuation := by
  have := subspace_rank_modular A B
  rw [h.sup_eq_top, h.inf_eq_bot, subspace_rank_bot, add_zero] at this
  exact this.symm

/-- If a subspace is eventually contained in a fixed target joined with a vanishing-rank error, it is contained in the target. -/
theorem le_of_eventually_le_sup_rank_zero {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => subspaceRank (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B :=
  sup_eq_right.1 (le_sup_right.eq_of_not_lt fun hlt => (strictMono_subspace_rank hlt).not_ge (ge_of_tendsto (by simpa using hT.const_add (subspaceRank B))
    (h.mono fun n hn => (strictMono_subspace_rank.monotone (sup_le hn le_sup_left)).trans (subspace_rank_sup_le_add B (T n))))).symm
end RankedSubspaceSystem

end Shukta
end
end
end
end
