module

public import ShuktaDegree.Elimination.LocalMatrixDefects
public import ShuktaDegree.Nodes.FiniteJetProfiles

/-! Bounds local evaluations by finite jet profiles, telescopes origin evaluation defects, and computes ranks of sections subject to node constraints. -/

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace Shukta.FiniteJetPairings
open SubspaceSystem SubspaceSystem.Sub ClosedSubspaceSystem PolynomialFiltrations ArithmeticShukta

abbrev ev (u : ℤ) e := homogeneousEvaluationMatrix (u, 1) e
abbrev shift n : Matrix (Fin n) (Fin n) ℤ := polynomialMulMatrix X n n

theorem eval_eq_linear_combination u {e} k i : ev u e k i = u ^ (i : ℕ) := by
  simp [homogeneousEvaluationMatrix]
theorem cast_int_affine_eval_matrix u e : castIntMatrix ℚ (ev u e) = homogeneousEvaluationMatrix ((u : ℚ), 1) e := by
  simpa using homogeneous_evaluation_matrix_map (Int.castRingHom ℚ) (u, 1) e
theorem cast_int_jet_shift (n : ℕ) : castIntMatrix ℚ (shift n) = polynomialMulMatrix X n n := by
  simpa using polynomial_mul_matrix_map (Int.castRingHom ℚ) X n n
theorem cast_int_truncation_matrix n e : castIntMatrix ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext
  simp [castIntMatrix, trunc, apply_ite]
theorem shift_matrix_maps_step_product_le {K} [Field K] {M : RankedSubspaceSystem.{0} K} (U : ℕ → M.Sub Unit) n i :
    (coordinateProduct fun j : Fin n ↦ U (j + (i + 1))).map (polynomialMulMatrix X n n) ≤
      coordinateProduct fun j : Fin n ↦ U (j + i) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun j ↦ ?_
  have h := matrix_action_X_pow_one_eq_cons (M := M) n x
  rw [pow_one] at h
  change (fun _ : Unit ↦ generated_subspace_action M.W (polynomialMulMatrix X n (n + 1)) x j.castSucc) ∈ _
  rw [h]
  rcases n with _ | n
  · exact j.elim0
  refine Fin.cases (zero_mem _) (fun k ↦ ?_) j
  rw [Fin.castSucc_succ, Fin.cons_succ]
  simpa [Nat.add_right_comm (k : ℕ) 1 i, Nat.add_assoc] using
    (mem_coordinate_product_iff _ _).1 hx k.castSucc

variable {A : ArithmeticShukta} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

include hu
variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (hLocalSupportConstraint : ∀ i : ℕ, (A.pl ℓ).T.approx_tensor_pow (i * padicValInt ℓ u) (A.localSubspaceOrderHom ℓ (U i)) ≤ 𝔫)
include mono top hLocalSupportConstraint
open RankedSubspaceSystem RelativeRankSubspaceSystem in
/-- The origin defect and the rank increment of a shift-stable truncation bound the relative rank of the localized evaluation. -/
theorem local_eval_rel_le_of_jet_truncation {Γ : A.M.Sub (Fin e)}
    (hlg : subspaceRank (integerMatrixSubspaceImage (ev u e) Γ) = subspaceRank (integerMatrixSubspaceImage (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (shift_scale_tendsto_atTop : integerMatrixSubspaceImage (trunc ℤ n e) Γ ≤ H) (hN : integerMatrixSubspaceImage (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (integerMatrixSubspaceImage (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * subspaceRank (M := A.M) (H ⊓ coordinateProduct fun j : Fin n ↦ U j)) ≤
      n * A.localMatrixDefectENNReal ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * subspaceRank H) := by
  have hval (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
    simp [padicValInt, Int.natAbs_pow, @padicValNat.pow _ ⟨ℓ.2⟩]
  have gap (m : ℕ) :
      u ^ n ∣ u ^ m - ∑ r : Fin n, if (r : ℕ) = m then u ^ (r : ℕ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r = m then u ^ r else 0), Finset.sum_ite_eq']
    split <;> simp_all [pow_dvd_pow]
  let E := ev u
  let L := @A.localSubspaceOrderHom ℓ
  let localPure := @A.local_image_pure_and_rank_eq ℓ
  let image_le := @A.local_matrix_image_le ℓ
  let padicScaling := @A.has_prime_shift_action ℓ
  let I := integerMatrixSubspaceImage (E e) Γ
  have hI := localPure I
  have hΓ := (localPure Γ).1
  have h0 := localPure (integerMatrixSubspaceImage (ev 0 e) Γ)
  have hq : 0 ≤ (padicValInt ℓ u : ℝ) := Nat.cast_nonneg _
  have htop := hLocalSupportConstraint n
  rw [top, local_subspace_map_top] at htop
  let middle := (L Γ).map (E e) ⊔
    (A.pl ℓ).T.approx_tensor_pow (n * padicValInt ℓ u) (L I)
  refine (add_le_add (rel_triangle_bound _ _ middle _) le_rfl).trans ?_
  rw [add_assoc]
  refine add_le_add ?_ ?_
  · -- Compare the truncation loss to the defect at the origin.
    refine (rel_shift_mul_nat_le_mul_rel hI.1.1 ((A.pl ℓ).T.map_mem_closed (E e) _ hΓ.1) hq n).trans ?_
    have hd (k : Unit) (i : Fin e) : u ∣ E e k i - ev 0 e k i := by
      simpa only [E, eval_eq_linear_combination, sub_zero] using sub_dvd_pow_sub_pow u 0 (i : ℕ)
    rw [rel_truncation_eq_of_same_reduction hI.1 h0.1 (by rw [hI.2, h0.2, hlg])
      (image_le _ _) (image_le _ _) hq
      (by
        apply le_antisymm <;>
          refine sup_le (map_le_sup_shift_of_entry_congr padicScaling hu ?_ hΓ.2.1) le_sup_right
        · exact hd
        · exact fun k i ↦ dvd_sub_comm.1 (hd k i))]
    gcongr
    exact rel_le_rel_of_right_ge _ _ le_sup_left
  · -- Pass to the truncated evaluation and apply the coefficient chain bound.
    have he := map_le_sup_shift_of_entry_congr padicScaling (pow_ne_zero n hu)
      (t := E e) (t' := E n * trunc ℤ n e) (fun k i ↦ by
        simpa [E, eval_eq_linear_combination, Matrix.mul_apply, trunc] using gap i) hΓ.2.1
    rw [hval, ← subspace_map_map_eq_mul] at he
    have hh := subspace_map_mono (E n)
      ((image_le _ _).trans (L.monotone shift_scale_tendsto_atTop))
    refine (add_le_add (rel_le_rel_of_left_le _ (sup_le (he.trans (sup_le_sup_right hh _))
      (le_sup_of_le_right ((shift_le_shift_iff_closed _ hI.1.1 base_pow_mem_closed).2 hI.1.2.1))) _) le_rfl).trans ?_
    rw [sup_comm, rel_sup_eq_of_le _ htop, rel_matrix_map_eq_comap]
    let F (i : ℕ) := H ⊓ coordinateProduct fun j : Fin n ↦ U (j + i)
    have hFn : F n = H := by
      have (j : Fin n) : U (j + n) = ⊤ := top_unique (top ▸ mono (by omega))
      simp [F, this, coordinate_product_top]
    have key := rel_chain_add_initial_rank_le (H := fun i ↦ L (F i))
      (fun i ↦ (localPure _).1)
      (fun i ↦ L.monotone (inf_le_inf_left H (coordinate_product_mono fun j ↦ mono (by omega))))
      (Z := 𝔫.pullbackTensorValuation (E n)) ?_ hq ?_ n
    · simp only [hFn, L, (localPure _).2] at key
      exact key
    · rw [← matrix_map_le_iff_le_comap]
      refine (subspace_map_mono _ (L.monotone inf_le_right)).trans ?_
      rw [loc_box_subspace_eq_inf_comap]
      have hscaled (j : Fin n) :=
        (A.local_scalar_map_eq_valuation_shift ℓ (L (U j)) (localPure _).1.1 _ (pow_ne_zero (j : ℕ) hu)).symm ▸
          (hval j).symm ▸ hLocalSupportConstraint j
      rintro _ ⟨x, hx, rfl⟩
      convert 𝔫.1.sum_mem (t := .univ) (fun j _ ↦ hscaled j (mem_subspace_map.2
        ⟨_, mem_selector_comap_iff.1 (mem_subspace_finset_inf_iff.1 hx j (Finset.mem_univ _)), rfl⟩)) using 1
      funext
      simp only [Finset.sum_apply, generated_subspace_action_smul_apply, generated_subspace_action_one_apply,
        Pi.smul_apply, generated_subspace_action_apply, E, eval_eq_linear_combination]
    · intro i
      rw [← A.local_scalar_map_eq_valuation_shift ℓ _ (localPure _).1.1 _ hu,
        show u • (1 : Matrix (Fin n) (Fin n) ℤ) = shift n + (u • 1 - shift n) by abel]
      refine (matrix_map_add_le_sup _ _ _).trans (sup_le_sup ?_ ?_)
      · refine (image_le _ _).trans (L.monotone ?_)
        simp only [integerMatrixSubspaceImage, cast_int_jet_shift] at hN ⊢
        exact (matrix_map_inf_le _ _ _).trans (inf_le_inf hN (shift_matrix_maps_step_product_le U n i))
      · rw [← matrix_map_le_iff_le_comap, subspace_map_map_eq_mul]
        refine (map_le_sup_shift_of_entry_congr padicScaling (pow_ne_zero n hu) (t' := 0)
          (fun k j ↦ by
            simpa [E, eval_eq_linear_combination, Matrix.mul_apply, shift, polynomialMulMatrix,
              ← pow_succ', coeff_X_pow, mul_sub, pow_succ u, Matrix.intCast_apply] using gap (j + 1))
          (localPure _).1.2.1).trans ?_
        simpa only [subspace_map_zero, bot_sup_eq, hval] using htop

end Shukta.FiniteJetPairings
