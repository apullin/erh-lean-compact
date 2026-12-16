module

public import ShuktaDegree.LatticeDegrees

/-! Represents polynomial multiplication by coefficient matrices and proves filtration pullback formulas for products of linear forms. -/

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

theorem polynomial_mul_matrix_mul_coeff_columns (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) n' :
    polynomialMulMatrix p n n' * componentwiseSubmodule f n = componentwiseSubmodule (fun j ↦ p * f j) n' := by
  ext r j
  simp only [Matrix.mul_apply, polynomialMulMatrix, componentwiseSubmodule]
  conv_rhs => rw [(f j).as_sum_range' n (hf j), Finset.mul_sum, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  congr! 1 with i
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, mul_comm]

theorem nat_degree_mul_X_pow_le (p : K[X]) j : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

/-- Composition of coefficient multiplication matrices agrees with multiplication of polynomials when the intermediate coefficient range suffices. -/
theorem polynomial_mul_matrix_mul (p' : K[X]) {p : K[X]} {e e'} (hp : p.natDegree + e ≤ e') e'' :
    polynomialMulMatrix p' e' e'' * polynomialMulMatrix p e e' = polynomialMulMatrix (p' * p) e e'' := by
  refine (polynomial_mul_matrix_mul_coeff_columns p' (f := fun i : Fin e ↦ p * X ^ (i : ℕ)) (n := e')
    (fun i ↦ (nat_degree_mul_X_pow_le p i).trans_lt (by omega)) e'').trans (by ext r i; simp [componentwiseSubmodule, polynomialMulMatrix, mul_assoc])

theorem trunc_eq_polynomial_mul_one q e : trunc K q e = polynomialMulMatrix 1 e q := by
  ext i j; simp [trunc, polynomialMulMatrix, coeff_X_pow]

theorem polynomial_mul_one_square e : polynomialMulMatrix (1 : K[X]) e e = 1 := by
  ext i j; simp [polynomialMulMatrix, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem trunc_mul_polynomial_coeff_columns {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * componentwiseSubmodule f n = componentwiseSubmodule f q := by
  simpa [trunc_eq_polynomial_mul_one] using polynomial_mul_matrix_mul_coeff_columns 1 hf q

theorem trunc_mul_polynomial_mul_matrix {p : K[X]} {e e'} (hp : p.natDegree + e ≤ e') q :
    trunc K q e' * polynomialMulMatrix p e e' = polynomialMulMatrix p e q := by
  rw [trunc_eq_polynomial_mul_one, polynomial_mul_matrix_mul _ hp, one_mul]

theorem polynomial_mul_X_pow_matrix_mul_trunc (r : K[X]) {i q n} (hn : n ≤ q + i) e :
    polynomialMulMatrix (r * X ^ i) q n * trunc K q e = polynomialMulMatrix (r * X ^ i) e n := by
  ext a j
  simp only [Matrix.mul_apply, polynomialMulMatrix, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩] <;> simp_all [Fin.ext_iff]
  · rw [Finset.sum_eq_zero fun k _ ↦ if_neg (by omega)]
    simp [mul_assoc, ← pow_add, coeff_mul_X_pow']
    omega

theorem trunc_mul_trunc_of_le {q q' : ℕ} (h : q ≤ q') e : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← trunc_eq_polynomial_mul_one] using polynomial_mul_X_pow_matrix_mul_trunc (1 : K[X]) (i := 0) (show q ≤ q' + 0 by omega) e

private theorem matrix_action_trunc_apply q e x k :
    generated_subspace_action M.W (trunc K q e) x k = if h : (k : ℕ) < e then x ⟨k, h⟩ else 0 := by
  simp only [generated_subspace_action_apply, trunc, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩] <;> simp_all [Fin.ext_iff, eq_comm]
  · exact Finset.sum_eq_zero fun j _ ↦ if_neg (by omega)

private theorem matrix_action_X_pow_apply (i q n : ℕ) y r :
    generated_subspace_action M.W (polynomialMulMatrix (X ^ i : K[X]) q n) y r = if h : i ≤ r ∧ (r : ℕ) - i < q then y ⟨r - i, h.2⟩ else 0 := by
  simp only [generated_subspace_action_apply, polynomialMulMatrix, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r - i, h.2⟩] <;> simp_all [Fin.ext_iff]
    omega
  · exact Finset.sum_eq_zero fun j _ ↦ if_neg (by omega)

theorem trunc_kernel_eq_X_pow_image (i q : ℕ) :
    pullbackTensorValuation (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polynomialMulMatrix (X ^ i) q (q + i)) := by
  ext x
  rw [mem_subspace_pullback, mem_subspace_bot_iff, mem_subspace_map]
  refine ⟨fun hx ↦ ⟨fun j ↦ x ⟨j + i, by omega⟩, mem_subspace_top _, funext fun r ↦ ?_⟩, ?_⟩
  · rw [matrix_action_X_pow_apply]
    split_ifs with h
    · congr 1; ext; simp; omega
    · simpa [matrix_action_trunc_apply] using (congrFun hx ⟨r, by omega⟩).symm
  · rintro ⟨y, -, rfl⟩
    funext k
    simp [matrix_action_trunc_apply, matrix_action_X_pow_apply]

theorem pullback_bot_X_pow_matrix (i q : ℕ) : pullbackTensorValuation (polynomialMulMatrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ := by
  refine bot_unique fun y hy ↦ mem_subspace_bot_iff.2 (funext fun j ↦ ?_)
  simpa [matrix_action_X_pow_apply] using congrFun ((mem_subspace_pullback.trans mem_subspace_bot_iff).1 hy) ⟨j + i, by omega⟩

theorem nat_degree_linear_form_le_one (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem nat_degree_row_basis_lt (g : Matrix (Fin 2) (Fin 2) K) {e} (j : Fin e) :
    (rowLinearPolynomial g 0 ^ (j : ℕ) * rowLinearPolynomial g 1 ^ (e - 1 - j)).natDegree < e := by
  have := j.2
  grw [natDegree_mul_le, rowLinearPolynomial, rowLinearPolynomial, natDegree_pow_le_of_le _ natDegree_linear_le,
    natDegree_pow_le_of_le _ natDegree_linear_le]
  omega

theorem trunc_mul_substitution_matrix (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * homogeneousSubstitutionMatrix g e =
    componentwiseSubmodule (fun j : Fin e ↦ rowLinearPolynomial g 0 ^ (j : ℕ) * rowLinearPolynomial g 1 ^ (e - 1 - j)) n :=
  trunc_mul_polynomial_coeff_columns (nat_degree_row_basis_lt g) n

variable {a : GradedSubspaceFamily M}

private theorem linear_mul_matrix_eq_polynomial_mul (α β : K) e : linearPolynomialMulMatrix α β e = polynomialMulMatrix (C α * X + C β) e (e + 1) := by
  ext i j
  simp only [linearPolynomialMulMatrix, polynomialMulMatrix, add_mul, coeff_add, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all

theorem linear_mul_stable_of_saturated (h : a.IsSaturated) : a.IsLinearMulStable := by
  intro α β e
  by_cases hab : (α, β) = 0
  · simp_all [show linearPolynomialMulMatrix (0 : K) 0 e = 0 by ext; simp [linearPolynomialMulMatrix]]
  · exact subspace_map_le_iff_le_pullback.2 (h α β e hab).ge

theorem map_X_pow_le_of_linear_mul_stable (h : a.IsLinearMulStable) (e d : ℕ) : ∀ k ≤ d, (a e).map (polynomialMulMatrix (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    simp [Nat.le_zero.1 hk, polynomial_mul_one_square]
  | succ d ih =>
    intro k hk
    obtain ⟨α, β, k', hk', hX⟩ : ∃ α β : K, ∃ k' ≤ d, (C α * X + C β) * X ^ k' = X ^ k := by
      rcases Nat.lt_or_ge d k with h' | h'
      · exact ⟨1, 0, d, le_rfl, by simp [show k = d + 1 by omega, pow_succ']⟩
      · exact ⟨0, 1, k, h', by simp⟩
    have hm := subspace_map_map_eq_mul (polynomialMulMatrix (C α * X + C β) (e + d) (e + d + 1)) (polynomialMulMatrix (X ^ k') e (e + d)) (a e)
    rw [polynomial_mul_matrix_mul _ (by simp; omega), hX, ← linear_mul_matrix_eq_polynomial_mul] at hm
    rw [← add_assoc, ← hm]
    exact (subspace_map_mono _ (ih k' hk')).trans (h α β _)

private theorem polynomial_mul_matrix_eq_sum_monomials (p : K[X]) e e' :
    polynomialMulMatrix p e e' = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • polynomialMulMatrix (X ^ k) e e' := by
  ext r i
  conv_lhs => rw [polynomialMulMatrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
  simp [Matrix.sum_apply, polynomialMulMatrix, mul_assoc]

theorem map_polynomial_le_of_linear_mul_stable (h : a.IsLinearMulStable) {p : K[X]} {e e'} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (polynomialMulMatrix p e e') ≤ a e' := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [show a 0 = ⊥ from bot_unique fun x _ ↦ mem_subspace_bot_iff.2 (funext fun i ↦ i.elim0)]
  have := hp (e - 1) (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by omega⟩
  rw [polynomial_mul_matrix_eq_sum_monomials]
  exact matrix_map_sum_le_of_forall _ _ fun k hk ↦
    (matrix_map_smul_le _ _ _).trans (map_X_pow_le_of_linear_mul_stable h e d k (by simp at hk; omega))

/-- A polynomial of bounded degree has this property when its multiplication map pulls back every extended level to the original level. -/
structure HasPolynomialPullback (a : GradedSubspaceFamily M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').pullbackTensorValuation (polynomialMulMatrix p e e') = a e

theorem HasPolynomialPullback.trivialObject : HasPolynomialPullback a 1 0 :=
  ⟨by simp, fun e _ he ↦ by rw [he, add_zero, polynomial_mul_one_square, subspace_pullback_one]⟩

/-- The linear form determined by the given chart row or coefficient pair. -/
theorem HasPolynomialPullback.windowLogLinearForm (h : a.IsSaturated) {α β} (h₀ : (α, β) ≠ 0) : HasPolynomialPullback a (C α * X + C β) 1 :=
  ⟨nat_degree_linear_form_le_one α β, fun e _ he ↦ he ▸ linear_mul_matrix_eq_polynomial_mul α β e ▸ h α β e h₀⟩

theorem HasPolynomialPullback.mul {p p' : K[X]} {d d' : ℕ} (h : HasPolynomialPullback a p d) (h' : HasPolynomialPullback a p' d') : HasPolynomialPullback a (p * p') (d + d') := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg h'.deg), fun e e' he ↦ ?_⟩
  rw [← polynomial_mul_matrix_mul p (e' := e + d') (by have := h'.deg; omega), ← subspace_pullback_pullback_eq_mul,
    h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

/-- Combines the pullback identities for finitely many polynomial factors into the corresponding identity for their product. -/
theorem HasPolynomialPullback.finiteProduct {J : Type} s {p : J → K[X]} {d : J → ℕ} (h : ∀ j, HasPolynomialPullback a (p j) (d j)) :
    HasPolynomialPullback a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact HasPolynomialPullback.trivialObject
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj]; exact (h j).mul ih

theorem HasPolynomialPullback.pow {p : K[X]} (h : HasPolynomialPullback a p 1) n : HasPolynomialPullback a (p ^ n) n := by
  simpa using HasPolynomialPullback.finiteProduct (Finset.range n) fun _ ↦ h

theorem HasPolynomialPullback.polynomial_pullback_X_pow (h : a.IsSaturated) n : HasPolynomialPullback a (X ^ n) n := by
  simpa using (HasPolynomialPullback.windowLogLinearForm h (α := 1) (β := 0) (by simp)).pow n

end GradedMatrixCalculus
end PolynomialFiltrations
end Shukta
