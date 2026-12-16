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
theorem mul_X_matrix_apply {R} [CommRing R] {n} r i :
    polynomialMulMatrix (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  simp [polynomialMulMatrix, ← pow_succ', coeff_X_pow]
theorem cast_int_affine_eval_matrix u e : castIntMatrix ℚ (ev u e) = homogeneousEvaluationMatrix ((u : ℚ), 1) e := by
  ext k i
  simp [castIntMatrix, homogeneousEvaluationMatrix]
theorem cast_int_jet_shift (n : ℕ) : castIntMatrix ℚ (shift n) = polynomialMulMatrix X n n := by
  ext r i
  simp [castIntMatrix, mul_X_matrix_apply, apply_ite]
theorem cast_int_truncation_matrix n e : castIntMatrix ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [castIntMatrix, trunc, apply_ite]
private theorem pow_dvd_monomial_truncation_gap (u : ℤ) n m :
    u ^ n ∣ u ^ m - ∑ r : Fin n, if (r : ℕ) = m then u ^ (r : ℕ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r = m then u ^ r else 0), Finset.sum_ite_eq']
  by_cases h : m < n
  · simp [h]
  · simpa [h] using pow_dvd_pow u (not_lt.1 h)
theorem dvd_eval_sub_origin_eval u {e} k i : u ∣ ev u e k i - ev 0 e k i := by
  simpa [homogeneousEvaluationMatrix] using sub_dvd_pow_sub_pow u 0 (i : ℕ)
theorem pow_dvd_eval_sub_truncated_eval u {e} n k i :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  convert pow_dvd_monomial_truncation_gap u n i using 2
  · simp [homogeneousEvaluationMatrix]
  · simp [homogeneousEvaluationMatrix, Matrix.mul_apply, trunc]
theorem pow_dvd_eval_mul_scalar_sub_shift (u : ℤ) {n} k i :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i -
      (0 : Matrix Unit (Fin n) ℤ) k i := by
  convert pow_dvd_monomial_truncation_gap u n (i + 1) using 1
  simp [homogeneousEvaluationMatrix, Matrix.mul_apply, mul_X_matrix_apply, mul_sub, pow_succ, Matrix.intCast_apply]
/-- A row maps the coordinatewise intersection below any subspace containing all the corresponding scalar images. -/
theorem map_coordinate_inf_le_of_smul_le {R} [CommRing R] {M : SubspaceSystem.{0} R} {ι : Type} [Fintype ι]
    (V : ι → M.Sub Unit) (c : Matrix Unit ι R) {Z : M.Sub Unit}
    (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j ↦ (V j).pullbackTensorValuation (coordinateSelectorMatrix R fun _ : Unit ↦ j)).map c ≤ Z := by
  refine subspace_le_iff_coe_le.2 fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  have hsum : generated_subspace_action M.W c x = ∑ j, generated_subspace_action M.W (c () j • (1 : Matrix Unit Unit R)) (fun _ ↦ x j) := by
    funext k
    simp [generated_subspace_action_apply, Finset.sum_apply]
  exact hsum ▸ Submodule.sum_mem _ fun j _ ↦ subspace_le_iff_coe_le.1 (h j) (mem_subspace_map.2
    ⟨_, mem_selector_comap_iff.1 (mem_subspace_finset_inf_iff.1 hx j (Finset.mem_univ j)), rfl⟩)
theorem shift_matrix_maps_step_product_le {K} [Field K] {M : RankedSubspaceSystem.{0} K} (U : ℕ → M.Sub Unit) n i :
    (coordinateProduct fun j : Fin n ↦ U (j + (i + 1))).map (polynomialMulMatrix X n n) ≤
      coordinateProduct fun j : Fin n ↦ U (j + i) := by
  rw [subspace_le_iff_mem_imp]
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun j ↦ ?_
  simp only [generated_subspace_action_apply, mul_X_matrix_apply, ite_smul, one_smul, zero_smul]
  rcases j with ⟨_ | r, hr⟩
  · simp
    exact zero_mem _
  · rw [Finset.sum_eq_single ⟨r, by omega⟩ (fun b _ hb ↦ ite_eq_right fun h ↦ hb (Fin.ext (by
      simp at h ⊢; omega))) (by simp)]
    simpa [show r + 1 + i = r + (i + 1) by omega] using (mem_coordinate_product_iff _ x).1 hx ⟨r, by omega⟩

variable {A : ArithmeticShukta} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padic_val_int_pow_toReal u (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  simp [padicValInt, Int.natAbs_pow, @padicValNat.pow _ ⟨ℓ.2⟩]

include hu
theorem evaluation_reduction_distance_le Γ
    (hlg : RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage (ev u e) Γ) = RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (integerMatrixSubspaceImage (ev u e) Γ)) ((A.localSubspaceOrderHom ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.approx_tensor_pow (n * padicValInt ℓ u) (A.localSubspaceOrderHom ℓ (integerMatrixSubspaceImage (ev u e) Γ))) ≤
      n * A.localMatrixDefectENNReal ℓ (ev 0 e) Γ := by
  have hΓ := (A.local_image_pure_and_rank_eq ℓ Γ).1
  have hI := A.local_image_pure_and_rank_eq ℓ (integerMatrixSubspaceImage (ev u e) Γ)
  have h0 := A.local_image_pure_and_rank_eq ℓ (integerMatrixSubspaceImage (ev 0 e) Γ)
  refine (rel_shift_mul_nat_le_mul_rel hI.1.1 ((A.pl ℓ).T.map_mem_closed _ _ hΓ.1) (Nat.cast_nonneg _) n).trans ?_
  rw [rel_truncation_eq_of_same_reduction hI.1 h0.1 (by rw [hI.2, h0.2, hlg]) (A.local_matrix_image_le ℓ _ _) (A.local_matrix_image_le ℓ _ _)
    (Nat.cast_nonneg _) (le_antisymm
      (sup_le (map_le_sup_shift_of_entry_congr (A.has_prime_shift_action ℓ) hu (dvd_eval_sub_origin_eval u) hΓ.2.1) le_sup_right)
      (sup_le (map_le_sup_shift_of_entry_congr (A.has_prime_shift_action ℓ) hu (fun k i ↦ dvd_sub_comm.1 (dvd_eval_sub_origin_eval u k i))
        hΓ.2.1) le_sup_right))]
  gcongr
  exact RelativeRankSubspaceSystem.rel_le_rel_of_right_ge _ _ le_sup_left
/-- The local evaluation image lies below the truncated evaluation image joined with the ambient shift at the truncation depth. -/
theorem local_eval_le_truncated_eval_sup {Γ} {H} (shift_scale_tendsto_atTop : integerMatrixSubspaceImage (trunc ℤ n e) Γ ≤ H) :
    (A.localSubspaceOrderHom ℓ Γ).map (ev u e) ≤ (A.localSubspaceOrderHom ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.approx_tensor_pow (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  have h := map_le_sup_shift_of_entry_congr (A.has_prime_shift_action ℓ) (pow_ne_zero n hu) (pow_dvd_eval_sub_truncated_eval u n)
    (A.local_image_pure_and_rank_eq ℓ Γ).1.2.1
  rw [padic_val_int_pow_toReal, ← subspace_map_map_eq_mul] at h
  exact h.trans (sup_le_sup_right (subspace_map_mono _
    ((A.local_matrix_image_le ℓ _ _).trans ((A.localSubspaceOrderHom ℓ).monotone shift_scale_tendsto_atTop))) _)

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (hLocalSupportConstraint : ∀ i : ℕ, (A.pl ℓ).T.approx_tensor_pow (i * padicValInt ℓ u) (A.localSubspaceOrderHom ℓ (U i)) ≤ 𝔫)
include mono top hLocalSupportConstraint
/-- For a shift-stable jet subspace, the relative rank of its evaluation obeys the chain estimate from the initial coefficient rank. -/
theorem rel_eval_add_initial_rank_le {H : A.M.Sub (Fin n)} (hN : integerMatrixSubspaceImage (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.localSubspaceOrderHom ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * RankedSubspaceSystem.subspaceRank (M := A.M) (H ⊓ coordinateProduct fun j : Fin n ↦ U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * RankedSubspaceSystem.subspaceRank H) := by
  let F : ℕ → A.M.Sub (Fin n) := fun i ↦ H ⊓ coordinateProduct fun j : Fin n ↦ U (j + i)
  have hFn : F n = H := by
    have (j : Fin n) : U (j + n) = ⊤ := top_unique (top ▸ mono (by omega))
    simp [F, this, coordinate_product_top]
  have h₀ : A.localSubspaceOrderHom ℓ (F 0) ≤ 𝔫.pullbackTensorValuation (ev u n) := by
    rw [← matrix_map_le_iff_le_comap]
    refine (subspace_map_mono _ ((A.localSubspaceOrderHom ℓ).monotone inf_le_right)).trans ?_
    rw [loc_box_subspace_eq_inf_comap]
    refine map_coordinate_inf_le_of_smul_le _ _ fun j ↦ ?_
    rw [eval_eq_linear_combination, A.local_scalar_map_eq_valuation_shift ℓ _ (A.local_image_pure_and_rank_eq ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_int_pow_toReal]
    exact hLocalSupportConstraint j
  have hPrimaryStepRepresentation (i : ℕ) : (A.pl ℓ).T.approx_tensor_pow (padicValInt ℓ u) (A.localSubspaceOrderHom ℓ (F (i + 1))) ≤
      A.localSubspaceOrderHom ℓ (F i) ⊔ 𝔫.pullbackTensorValuation (ev u n) := by
    rw [← A.local_scalar_map_eq_valuation_shift ℓ _ (A.local_image_pure_and_rank_eq ℓ _).1.1 _ hu,
      show u • (1 : Matrix (Fin n) (Fin n) ℤ) = shift n + (u • 1 - shift n) by abel]
    refine (matrix_map_add_le_sup _ _ _).trans (sup_le_sup ?_ ?_)
    ·
      refine (A.local_matrix_image_le ℓ _ _).trans ((A.localSubspaceOrderHom ℓ).monotone ?_)
      rw [cast_int_jet_shift]
      refine (matrix_map_inf_le _ _ _).trans (inf_le_inf ?_ (shift_matrix_maps_step_product_le U n i))
      simpa only [integerMatrixSubspaceImage, cast_int_jet_shift] using hN
    ·
      rw [← matrix_map_le_iff_le_comap, subspace_map_map_eq_mul]
      refine (map_le_sup_shift_of_entry_congr (A.has_prime_shift_action ℓ) (pow_ne_zero n hu) (t' := 0)
        (pow_dvd_eval_mul_scalar_sub_shift u) (A.local_image_pure_and_rank_eq ℓ _).1.2.1).trans ?_
      rw [subspace_map_zero, bot_sup_eq, padic_val_int_pow_toReal]
      simpa only [top, local_subspace_map_top] using hLocalSupportConstraint n
  have key := rel_chain_add_initial_rank_le (H := fun i ↦ A.localSubspaceOrderHom ℓ (F i)) (fun i ↦ (A.local_image_pure_and_rank_eq ℓ _).1)
    (fun i ↦ (A.localSubspaceOrderHom ℓ).monotone (inf_le_inf_left H (coordinate_product_mono fun j ↦ mono (by omega))))
    h₀ (Nat.cast_nonneg _) hPrimaryStepRepresentation n
  simp only [hFn, (A.local_image_pure_and_rank_eq ℓ _).2] at key
  rwa [RelativeRankSubspaceSystem.rel_matrix_map_eq_comap]
open RankedSubspaceSystem RelativeRankSubspaceSystem in
/-- The origin defect and the rank increment of a shift-stable truncation bound the relative rank of the localized evaluation. -/
theorem local_eval_rel_le_of_jet_truncation {Γ : A.M.Sub (Fin e)}
    (hlg : subspaceRank (integerMatrixSubspaceImage (ev u e) Γ) = subspaceRank (integerMatrixSubspaceImage (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (shift_scale_tendsto_atTop : integerMatrixSubspaceImage (trunc ℤ n e) Γ ≤ H) (hN : integerMatrixSubspaceImage (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (integerMatrixSubspaceImage (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * subspaceRank (M := A.M) (H ⊓ coordinateProduct fun j : Fin n ↦ U j)) ≤
      n * A.localMatrixDefectENNReal ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * subspaceRank H) := by
  have hI := A.local_image_pure_and_rank_eq ℓ (integerMatrixSubspaceImage (ev u e) Γ)
  have hrel : (A.pl ℓ).T.rel ((A.localSubspaceOrderHom ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.approx_tensor_pow (n * padicValInt ℓ u) (A.localSubspaceOrderHom ℓ (integerMatrixSubspaceImage (ev u e) Γ))) 𝔫 ≤
      (A.pl ℓ).T.rel ((A.localSubspaceOrderHom ℓ H).map (ev u n)) 𝔫 := by
    refine (rel_le_rel_of_left_le _ (sup_le ((local_eval_le_truncated_eval_sup ℓ hu shift_scale_tendsto_atTop).trans (sup_le_sup_left le_rfl _))
      (le_sup_of_le_right ((shift_le_shift_iff_closed _ hI.1.1 base_pow_mem_closed).2 hI.1.2.1))) _).trans_eq ?_
    rw [sup_comm, rel_sup_eq_of_le _ (by simpa only [top, local_subspace_map_top] using hLocalSupportConstraint n)]
  refine le_trans ?_ (add_le_add (evaluation_reduction_distance_le ℓ hu Γ hlg n) (rel_eval_add_initial_rank_le ℓ hu mono top hLocalSupportConstraint hN))
  rw [← add_assoc]
  gcongr
  exact (rel_triangle_bound _ _ _ _).trans (add_le_add le_rfl hrel)

end Shukta.FiniteJetPairings
