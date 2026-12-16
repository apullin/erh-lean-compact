module

public import Shukta.ShuktaDegree.LatticeDegrees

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
