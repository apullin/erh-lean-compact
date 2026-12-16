module

public import Shukta.DigitFiltration.PrimePowerProjectiveGeometry
public import Shukta.DigitFiltration.ProjectiveKernelConvolutions
public import Shukta.DigitFiltration.OrthogonalDigitDecompositions

/-! Proves second-moment bounds for projective pencils, constructs split models and exact functionals by direct limits and extensions, and expands weighted fiber convolutions and partition complements. -/

section
section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
namespace FiltrationRankBounds
open PolynomialFiltrations PolynomialFiltrations.FiltrationRankBounds SubspaceSystem.Sub RankedSubspaceSystem TernaryPolynomial
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem card_prime_field_projective_points : (primeFieldProjectivePoints p K).card = p + 1 := by
  simp [primeFieldProjectivePoints]
  exact (Fintype.card_option (α := ZMod p)).trans (by simp)
theorem grid_data_total_radius (z : OnePoint K → M.F) R : (nodeDivisorData (primeFieldProjectivePoints p K) z R).totalWindowRadius = (p + 1) * R := by
  simp [DivisorFiltrationData.totalWindowRadius, nodeDivisorData, card_prime_field_projective_points]

theorem exists_projective_point_plane_pair {y : OnePoint (ZMod p) → M.F} {R} (hy : ∀ t, IsBoundedIntegralFiltration (y t) R) v :
    ∃ t, (nodeDivisorData (primeFieldProjectivePoints p K) (extendPrimeFieldTests p y) R).g v = projectiveChartMatrix (primePointEmbedding p t) ∧
      (nodeDivisorData (primeFieldProjectivePoints p K) (extendPrimeFieldTests p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((primeFieldProjectivePoints p K).equivFin.symm v).2
  refine ⟨t, by aesop, ?_⟩
  show truncateToIntegralFiltration R (y (Function.invFun (primePointEmbedding p) _)) = y t
  rw [← ht, Function.leftInverse_invFun (primePointEmbedding p).injective t, (hy t).truncateToIntegralFiltration]

variable (K) in
/-- Returns the two by two matrix for a pencil direction using a shear at finite directions and a swap at infinity. -/
def pencilDirectionMatrix (j : OnePoint (ZMod p)) :=
  j.elim !![0, 1; 1, 0] fun s ↦ !![1, algebraMap _ K s; 0, 1]
/-- Builds the coordinate shear that adds a multiple of the second coordinate to the first. -/
def shearTransform (a : K) := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem det_pencil_direction_ne_zero (j : OnePoint (ZMod p)) : (pencilDirectionMatrix K j).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [pencilDirectionMatrix, Matrix.det_fin_two]
theorem point_matrix_row_formula j a : (planeIncidenceMatrix (K := K) p j a).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [planeIncidenceMatrix, Matrix.det_fin_three]
theorem point_matrix_rewrite j a : planeIncidenceMatrix (K := K) p j a 1 = Pi.single 0 1 := by
  induction j using OnePoint.rec <;> funext i <;> fin_cases i <;> simp [planeIncidenceMatrix]
theorem point_matrix_coordinate_identity j a :
    planeIncidenceMatrix (K := K) p j a = shearTransform (algebraMap _ K a) * planeIncidenceMatrix p j 0 := by
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [planeIncidenceMatrix, shearTransform, Matrix.mul_apply, Fin.sum_univ_three]
theorem point_matrix_is_permuted_block (j : OnePoint (ZMod p)) :
    IsPermutedBlockMatrix (planeIncidenceMatrix (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (pencilDirectionMatrix K j) := by
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [planeIncidenceMatrix, pencilDirectionMatrix, finRotate_apply, Equiv.swap_apply_of_ne_of_ne]
theorem shear_is_permuted_block_matrix (a : K) : IsPermutedBlockMatrix (shearTransform a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [shearTransform, Equiv.swap_apply_of_ne_of_ne]
theorem sym_power_inv_action_cancel {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n} y :
    generated_subspace_action M.W (ternarySymPowerMatrix g⁻¹ n) (generated_subspace_action M.W (ternarySymPowerMatrix g n) y) = y := by
  rw [generated_action_apply_apply_eq_mul, ← ternary_sym_power_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), ternary_sym_power_one,
      generated_subspace_action_one_apply]
private theorem sum_smul_mem_unit_subspace {S : M.Sub Unit} {e : ℕ} (c : Fin e → K) {w : Fin e → M.W}
    (h : ∀ r, (fun _ ↦ w r) ∈ S.1) : (fun _ ↦ ∑ r, c r • w r) ∈ S.1 := by
  convert S.1.sum_mem (t := Finset.univ) fun r _ ↦ S.1.smul_mem (c r) (h r) using 1
  aesop
private theorem sign_action_mem_subspace_product {e} {X} {w} (hw : w ∈ (_root_.Shukta.PolynomialFiltrations.coordinateProduct X).1) :
    generated_subspace_action M.W (homogeneousSubstitutionMatrix !![-1, 0; 0, (1 : K)] e) w ∈ (_root_.Shukta.PolynomialFiltrations.coordinateProduct X).1 := by
  rw [mem_coordinate_product_iff] at hw ⊢
  intro i
  rw [generated_subspace_action_apply, Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp)]
  · exact (X i).1.smul_mem _ (hw i)
  · have h0 : rowLinearPolynomial !![-1, 0; 0, (1 : K)] 0 = Polynomial.C (-1) * Polynomial.X := by simp [rowLinearPolynomial]
    have h1 : rowLinearPolynomial !![-1, 0; 0, (1 : K)] 1 = 1 := by simp [rowLinearPolynomial]
    rw [show homogeneousSubstitutionMatrix !![-1, 0; 0, (1 : K)] e i k = 0 by
      simp only [homogeneousSubstitutionMatrix, h0, h1, one_pow, mul_one, mul_pow, ← Polynomial.C_pow]
      grind, zero_smul]

variable (P : ProjectivePlaneFiltrationData p M) {n : ℕ}
theorem mem_iff_coordinate_constraints {x : TernaryDegreeIndices n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : TernaryDegreeIndices n, (fun _ ↦ x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (ternaryFilteredSubspace (planeIncidenceMatrix p j a) (P.z j a) P.c.R n).1 := by
  simp only [ProjectivePlaneFiltrationData.E, coe_subspace_inf, Submodule.mem_inf, GradedMatrixCalculus.mem_iInf_subspace_iff]
  rw [ternaryFilteredSubspace, ternary_sym_power_one, subspace_map_one, mem_coordinate_product_iff]
def monotoneMajorant n i :=
  P.E n ⊓ PolynomialFiltrations.coordinateProduct fun m : TernaryDegreeIndices n ↦ P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)
theorem slice_mem_pencil_constraint {i : ℕ} {j : OnePoint (ZMod p)} {y : TernaryDegreeIndices n → M.W}
    (hy : generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0) n) y ∈ (monotoneMajorant P n i).1) (m : TernaryDegreeIndices n) :
    (fun _ ↦ y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using ternary_exponent_sum_eq_degree m
  obtain ⟨d, hd, hFirstIndexLtFrame⟩ : ∃ d, d ≤ n ∧ m.1 1 = n - d := ⟨n - m.1 1, Nat.sub_le _ _, by omega⟩
  obtain ⟨r, rfl⟩ := exists_measure_of_slice_difference (Equiv.swap 1 2) hd (m := m) (by simp_all)
  have e2 : y ∘ slice (Equiv.swap 1 2) hd = generated_subspace_action M.W (homogeneousSubstitutionMatrix (pencilDirectionMatrix K j)⁻¹ (d + 1))
      (generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0) n) y ∘ slice (finRotate 3) hd) := by
    rw [(point_matrix_is_permuted_block j).sym_power_action_comp_slice hd y, generated_action_apply_apply_eq_mul, ← homogeneous_substitution_matrix_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_pencil_direction_ne_zero j)), homogeneous_substitution_matrix_one,
      generated_subspace_action_one_apply]
  have hx := (mem_coordinate_product_iff _ _).1 (Submodule.mem_inf.1 hy).2
  rw [show y (slice _ hd r) = _ from congrFun e2 r, generated_subspace_action_apply, hFirstIndexLtFrame]
  refine sum_smul_mem_unit_subspace _ fun r' ↦ ?_
  simpa [(by
    simpa [finRotate_apply] using slice_exponent_third (finRotate 3) hd r')] using hx (slice (finRotate 3) hd r')
abbrev star j := nodeDivisorData (primeFieldProjectivePoints p K) (directionLineTests P.c.z P.z j) P.c.R
open Equiv in
theorem pencil_constraint_of_point_action {j : OnePoint (ZMod p)} {y : TernaryDegreeIndices n → M.W}
    (hy : generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} hd :
    generated_subspace_action M.W (homogeneousSubstitutionMatrix (projectiveChartMatrix (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (swap 0 1) hd) ∈
      ((star P j).divisorConstrainedLevel (d + 1)).1 := by
  refine GradedMatrixCalculus.mem_iInf_subspace_iff.2 fun v ↦ ?_
  obtain ⟨t, hg, hz⟩ : ∃ t, (star P j).g v = projectiveChartMatrix (primePointEmbedding p t) ∧ (star P j).z v = t.elim P.c.z (P.z j) :=
    exists_projective_point_plane_pair (fun t ↦ by induction t using OnePoint.rec
                                                   exacts [P.c.int, P.int j _]) v
  change _ ∈ ((PolynomialFiltrations.coordinateProduct fun i : Fin (d + 1) ↦ ((star P j).z v).step (P.c.R - (i : ℕ))).map
    (homogeneousSubstitutionMatrix ((star P j).g v) (d + 1))).1
  rw [hg, hz]
  induction t using OnePoint.rec
  · refine ⟨_, (mem_coordinate_product_iff _ _).2 fun r ↦ ?_, rfl⟩
    have hc : generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0) n) y ∈ (monotoneMajorant P n 0).1 :=
      Submodule.mem_inf.2 ⟨hy, (mem_coordinate_product_iff _ _).2 fun m ↦ by simpa using ((mem_iff_coordinate_constraints P).1 hy).1 m⟩
    simpa [(by
      simpa using slice_exponent_first (swap (0 : Fin 3) 1) hd r)] using slice_mem_pencil_constraint P hc (slice (swap 0 1) hd r)
  · rename_i s
    obtain ⟨w, hw, hwy⟩ := ((mem_iff_coordinate_constraints P).1 hy).2 j s
    rw [point_matrix_coordinate_identity, ternary_sym_power_mul, generated_subspace_action_mul] at hwy
    have hy' : generated_subspace_action M.W (ternarySymPowerMatrix (shearTransform (algebraMap _ K s)) n) w = y := by
      simpa [sym_power_inv_action_cancel (point_matrix_row_formula j 0)] using congrArg (generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0)⁻¹ n)) hwy
    have hB : !![algebraMap (ZMod p) K s, 1; 1, 0] * projectiveChartMatrix OnePoint.infty =
        !![-1, 0; 0, 1] * projectiveChartMatrix (primePointEmbedding p (s : OnePoint (ZMod p))) := by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [projectiveChartMatrix, primePointEmbedding, Algebra.algebraMap_eq_smul_one]
    rw [← hy', (shear_is_permuted_block_matrix _).sym_power_action_comp_slice hd w, generated_action_apply_apply_eq_mul, ← homogeneous_substitution_matrix_mul, hB, homogeneous_substitution_matrix_mul, ← generated_action_apply_apply_eq_mul]
    refine ⟨_, sign_action_mem_subspace_product ((mem_coordinate_product_iff _ _).2 fun r ↦ ?_), rfl⟩
    have h0 : (slice (1 : Perm (Fin 3)) hd r).1 0 = r := rfl
    simpa [h0] using (mem_coordinate_product_iff _ _).1 hw (slice 1 hd r)

variable [Infinite K]
theorem pencil_step_eq_line_eval j a :
    (P.H j).step a = ((star P j).saturatedDivisorFamily ((star P j).signedRelRank a)).gradedJetEvaluation (projectiveChartMatrix OnePoint.infty) P.c :=
  rfl
open SaturatedGradedFamily DivisorFiltrationData OnePoint Int in
theorem pencil_eval_is_bounded (j : OnePoint (ZMod p)) : IsBoundedIntegralFiltration (P.H j) ((p + 1) * P.c.R) := by
  have hR := grid_data_total_radius (K := K) (p := p) (directionLineTests P.c.z P.z j) P.c.R
  have hinf : (projectiveChartMatrix (K := K) infty).det ≠ 0 := by simp [projective_chart_det_eq_one]
  generalize (p + 1) * P.c.R = N at hR ⊢
  refine ⟨fun a ↦ by simp [pencil_step_eq_line_eval, signedRelRank], ?_, ?_⟩ <;> rw [pencil_step_eq_line_eval]
  · refine top_unique ?_
    calc ⊤ = (const ⊤).gradedJetEvaluation (projectiveChartMatrix infty) P.c := by rw [cell_specialization_const hinf,
        IntegralOppositePair.associated_graded_top]
      _ ≤ _ := cell_specialization_mono (c := P.c) (subspace_le_iff_coe_le.2 fun e ↦ le_top.trans_eq (divisor_generated_eq_top_of_radius_lt _ ?_ e).symm)
    simp [signedRelRank, hR, ceil_neg]
    omega
  · refine bot_unique ?_
    calc _ ≤ (const ⊥).gradedJetEvaluation (projectiveChartMatrix infty) P.c := cell_specialization_mono (c := P.c) (subspace_le_iff_coe_le.2 fun e ↦ ?_)
      _ = ⊥ := by rw [cell_specialization_const hinf, IntegralOppositePair.associated_graded_bot]
    have h0 : (star P j).signedRelRank (N + 1) = 0 := by
      simp_all [signedRelRank]
    rw [h0]
    exact (divisor_generated_zero_eq_bot _ e).trans_le bot_le
open Equiv in
theorem coeff_mem_of_point_matrix_action {j : OnePoint (ZMod p)} {y : TernaryDegreeIndices n → M.W} {m : TernaryDegreeIndices n}
    (hy : generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0) n) y ∈ (monotoneMajorant P n (m.1 1)).1) {π}
    (hπ : IsFiltrationSliceProjection P.c (P.c.R - m.1 1) π) :
    (fun _ ↦ π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using ternary_exponent_sum_eq_degree m
  have hm : m.1 0 + m.1 1 ≤ n := by omega
  obtain ⟨r, hr⟩ := exists_measure_of_slice_difference (swap 0 1) hm (m := m) (by aesop)
  have hz := fun i' ↦ by
    simpa using slice_exponent_first (swap (0 : Fin 3) 1) hm i'
  have hr1 : (r : ℕ) = m.1 1 := by grind
  have hidx : (star P j).signedRelRank (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 0 + m.1 1 + 1 := by
    simp only [DivisorFiltrationData.signedRelRank, (grid_data_total_radius (K := K) (p := p) (directionLineTests P.c.z P.z j) P.c.R), Int.ceil_sub_natCast, Int.ceil_natCast]
    omega
  have key := IsFiltrationSliceProjection.project_slice_mem_line_evaluation P.c (𝔟 := (star P j).saturatedDivisorFamily (m.1 0 + m.1 1 + 1))
    (by simp [projective_chart_det_eq_one]) (κ := y ∘ slice (swap 0 1) hm) (i := r)
    (DivisorFiltrationData.divisor_level_le_generated_of_le _ le_rfl (pencil_constraint_of_point_action P (Submodule.mem_inf.1 hy).1 hm))
    (fun i' ↦ by simpa [hz,
        hr1] using slice_mem_pencil_constraint P hy (slice (swap 0 1) hm i')) (by aesop)
  rw [pencil_step_eq_line_eval, hidx]
  simp_all

end FiltrationRankBounds
end Shukta.DigitFiltrations
end
open scoped BigOperators NNReal
noncomputable section
namespace Shukta.DigitFiltrations
namespace FiltrationRankBounds
open PolynomialFiltrations PolynomialFiltrations.FiltrationRankBounds SubspaceSystem.Sub RankedSubspaceSystem TernaryPolynomial MetricCone
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : ProjectivePlaneFiltrationData p M) {n : ℕ}
private theorem exponent_le_total_degree (m : TernaryDegreeIndices n) k : m.1 k ≤ n := by
  have h := ternary_exponent_sum_eq_degree m
  rw [Fin.sum_univ_three] at h
  fin_cases k <;> simp <;> omega
private theorem mem_tightened_plane_iff {i : ℕ} {x : TernaryDegreeIndices n → M.W} : x ∈ (monotoneMajorant P n i).1 ↔ x ∈ (P.E n).1 ∧
    ∀ m : TernaryDegreeIndices n, (fun _ ↦ x m) ∈ (P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)).1 := by
  rw [monotoneMajorant, SubspaceSystem.Sub.coe_subspace_inf, Submodule.mem_inf, mem_coordinate_product_iff]

theorem plane_constraint_le_tightened_zero : P.E n ≤ monotoneMajorant P n 0 := fun x hx ↦
  (mem_tightened_plane_iff P).2 ⟨hx, fun m ↦ by simpa using ((mem_iff_coordinate_constraints P).1 hx).1 m⟩
theorem coeff_eq_zero_of_mem_final_constraint {x} (hx : x ∈ (monotoneMajorant P n (n + 1)).1) {m} (hm : m.1 0 = 0) :
    x m = 0 := by
  simpa [hm, P.c.int.2.2, funext_iff] using ((mem_tightened_plane_iff P).1 hx).2 m
theorem tightened_degree_zero_eq_bot : monotoneMajorant P 0 1 = ⊥ := eq_bot_iff.2 fun _ hx ↦ (Submodule.mem_bot K).2 <| funext fun m ↦
    coeff_eq_zero_of_mem_final_constraint P hx (Nat.le_zero.1 (exponent_le_total_degree m 0))
open Matrix in
/-- Dropping the initial exponent coordinate preserves the point constraint when the matrix has the designated unit row and the missing coefficients vanish. -/
theorem comp_up_mem_point_constraint {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : TernaryDegreeIndices (n + 1) → M.W} (hx : x ∈ (ternaryFilteredSubspace g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ TernaryPolynomial.up 0 ∈ (ternaryFilteredSubspace g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := mem_subspace_map.1 hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun k ↦ by
    simpa [mul_apply, h₁, Pi.single_apply, one_apply, eq_comm] using
      congrFun (congrFun (mul_nonsing_inv g hg.isUnit) 1) k
  have hq := action_comp_up_of_row_singleton hinv h₀
  rw [sym_power_inv_action_cancel hg] at hq
  refine ⟨y ∘ TernaryPolynomial.up 1, (mem_coordinate_product_iff _ _).2 fun m ↦ ?_, ?_⟩
  · simpa [up_exponent_apply] using (mem_coordinate_product_iff _ _).1 hy (TernaryPolynomial.up 1 m)
  · rw [hq, generated_action_apply_apply_eq_mul, ← ternary_sym_power_mul, nonsing_inv_mul g hg.isUnit, ternary_sym_power_one, generated_subspace_action_one_apply]
open Submodule in
theorem rank_tightened_final_le_previous : subspaceRank (monotoneMajorant P (n + 1) (n + 2)) ≤ subspaceRank (P.E n) := by
  have hKernelCondition : monotoneMajorant P (n + 1) (n + 2) ⊓ SubspaceSystem.Sub.pullbackTensorValuation (reindexMatrix K (TernaryPolynomial.up (n := n) 0)) ⊥ = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ (mem_bot K).2 (funext fun m ↦ ?_)
    obtain ⟨hA, h0⟩ := mem_inf.1 hx
    by_cases hm : m.1 0 = 0
    · exact coeff_eq_zero_of_mem_final_constraint P hA hm
    · obtain ⟨m', rfl⟩ := exists_up_eq_of_exponent_ne_zero hm
      exact congrFun ((reindex_matrix_action_apply _ x).symm.trans ((mem_bot K).1 h0)) m'
  rw [rank_eq_matrix_image_add_kernel (reindexMatrix K (TernaryPolynomial.up (n := n) 0)) _, hKernelCondition, subspace_rank_bot, add_zero]
  exact strictMono_subspace_rank.monotone (by
    rintro _ ⟨x, hx, rfl⟩
    rw [reindex_matrix_action_apply]
    obtain ⟨hE, hc⟩ := (mem_tightened_plane_iff P).1 hx
    refine (mem_iff_coordinate_constraints P).2 ⟨fun m ↦ ?_, fun j a ↦ comp_up_mem_point_constraint (point_matrix_row_formula j a) (point_matrix_rewrite j a)
      (((mem_iff_coordinate_constraints P).1 hE).2 j a) fun _ ↦ coeff_eq_zero_of_mem_final_constraint P hx⟩
    have := exponent_le_total_degree m 0
    simpa [up_exponent_apply, show m.1 0 + 1 < n + 2 by omega, sub_add_eq_sub_sub] using hc (TernaryPolynomial.up 0 m))

open Matrix in
def transpose_of_mirror {k} (D : DivisorFiltrationData M k) : DivisorFiltrationData M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa using D.det v
  pairwise_distinct_directions v w h := by simpa [mul_apply] using D.pairwise_distinct_directions h
  z := D.z
  R := D.R
  int := D.int
variable [Infinite K]
def projectiveLineSubspace : DivisorFiltrationData M (primeFieldProjectivePoints p K).card := transpose_of_mirror (nodeDivisorData (primeFieldProjectivePoints p K) (extendPrimeFieldTests p P.H) ((p + 1) * P.c.R))
theorem reflected_pencil_eval_eq_total : (projectiveLineSubspace P).divisorFiltration.evaluationFiber (1, 0) = roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  rw [projectiveLineSubspace, roundedConv, generated_fiber_change_coordinates _ (transpose_of_mirror _) !![1, 0; 0, -1] (by simp) (fun _ ↦ rfl) rfl]
  aesop
theorem reflected_pencil_total_radius : (projectiveLineSubspace P).totalWindowRadius = (p + 1) * ((p + 1) * P.c.R) := grid_data_total_radius (extendPrimeFieldTests p P.H) _
/-- Each reflected pencil entry has a matching pencil direction with a proportional first row and the same evaluated filtration. -/
theorem exists_pencil_row_smul_and_eq (v : Fin (primeFieldProjectivePoints p K).card) :
    ∃ j, ∃ c : K, pencilDirectionMatrix K j 0 = c • (projectiveLineSubspace P).g v 0 ∧ (projectiveLineSubspace P).z v = P.H j := by
  obtain ⟨t, hg, hz⟩ := exists_projective_point_plane_pair (K := K) (pencil_eval_is_bounded P) v
  have hg' : (projectiveLineSubspace P).g v = projectiveChartMatrix (primePointEmbedding p t) * !![1, 0; 0, -1] := by rw [← hg]
                                                                                                                      rfl
  refine ⟨t, ?_⟩
  induction t using OnePoint.rec with
  | infty => exact ⟨-1, by rw [hg']
                           ext k
                           fin_cases k <;> simp [pencilDirectionMatrix, projectiveChartMatrix, primePointEmbedding], hz⟩
  | coe s => exact ⟨1, by rw [hg']
                          ext k
                          fin_cases k <;> simp [pencilDirectionMatrix, projectiveChartMatrix, primePointEmbedding, Algebra.algebraMap_eq_smul_one], hz⟩
open Equiv in
/-- Projects a coefficient slice of the tightened plane constraint into the polynomial preimage for reflected pencil data. -/
theorem projected_plane_slice_mem_preimage {i} (hi : i ≤ n) {x} (hx : x ∈ (monotoneMajorant P n i).1) {π}
    (hπ : IsFiltrationSliceProjection P.c (P.c.R - i) π) : (fun r ↦ π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (rowPolynomialPreimage (projectiveLineSubspace P) (commonFiltrationSlice P.c (P.c.R - i)) i (n - i + 1)).1 := by
  have hd := Nat.sub_le n i
  refine mem_row_preimage_of_mem_steps (projectiveLineSubspace P) ((mem_coordinate_product_iff _ _).2 fun r ↦ hπ.mem _) fun v ↦ ?_
  obtain ⟨j, a, ha, hz⟩ := exists_pencil_row_smul_and_eq P v
  rw [hz, show (projectiveLineSubspace P).R v = (p + 1) * P.c.R from rfl]
  refine row_filtration_le_of_row_smul ((projectiveLineSubspace P).det v) ha (fun _ _ hab ↦ (P.H j).anti (by gcongr)) (n - i + 1) ?_
  set y := generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0)⁻¹ n) x
  have hxy : generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0) n) y = x := by
    rw [generated_action_apply_apply_eq_mul, ← ternary_sym_power_mul, Matrix.nonsing_inv_mul _ (point_matrix_row_formula j 0).isUnit, ternary_sym_power_one, generated_subspace_action_one_apply]
  have hs := (point_matrix_is_permuted_block (K := K) j).sym_power_action_comp_slice hd y
  rw [hxy] at hs
  refine ⟨fun r ↦ π (y (slice (swap 1 2) hd r)), (mem_coordinate_product_iff _ _).2 fun r ↦ ?_, ?_⟩
  · have h2 := slice_exponent_third (σ := swap 1 2) (hd := hd) (r := r)
    have h0 := slice_exponent_first (σ := swap 1 2) (hd := hd) (r := r)
    rw [swap_apply_right, Nat.sub_sub_self hi] at h2
    rw [show (swap (1 : Fin 3) 2) 0 = 0 from rfl] at h0
    have h := coeff_mem_of_point_matrix_action P (j := j) (y := y) (m := slice (swap 1 2) hd r) (by simp_all) (by aesop)
    simp_all
  · funext k
    rw [← Function.comp_apply (f := x), hs]
    simp [generated_subspace_action_apply]
/-- The rank lost by tightening one coefficient condition is bounded by the rank of the corresponding polynomial preimage. -/
theorem rank_tightened_le_next_add_slice {i : ℕ} (hi : i ≤ n) : subspaceRank (monotoneMajorant P n i) ≤ subspaceRank (monotoneMajorant P n (i + 1)) +
    subspaceRank (rowPolynomialPreimage (projectiveLineSubspace P) (commonFiltrationSlice P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := exists_projection_pythagorean P.c (P.c.R - i)
  have hd := Nat.sub_le n i
  have integerNodeProjectiveConv : monotoneMajorant P n i ⊓ (PolynomialFiltrations.coordinateProduct fun _ ↦
      P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1)).pullbackTensorValuation (reindexMatrix K (slice (finRotate 3) hd)) ≤ monotoneMajorant P n (i + 1) := by
    intro x hx
    obtain ⟨hc, hz⟩ := Submodule.mem_inf.1 hx
    rw [mem_subspace_pullback, reindex_matrix_action_apply, mem_coordinate_product_iff] at hz
    obtain ⟨hE, hm⟩ := (mem_tightened_plane_iff P).1 hc
    refine (mem_tightened_plane_iff P).2 ⟨hE, fun m ↦ ?_⟩
    by_cases h : m.1 0 = i
    · obtain ⟨r, rfl⟩ := exists_measure_of_slice_difference (finRotate 3) hd (m := m) (by rw [show (finRotate 3) 2 = 0 from rfl]
                                                                                          omega)
      simp_all
    grind
  exact (rank_le_of_map_le_sup _ (by
    rintro _ ⟨x, hx, rfl⟩
    rw [reindex_matrix_action_apply]
    refine Submodule.mem_sup.2 ⟨_, projected_plane_slice_mem_preimage P hi hx hπ, _, (mem_coordinate_product_iff _ _).2 fun r ↦ ?_,
      funext fun r ↦ add_sub_cancel _ _⟩
    exact_mod_cast hπ.sub _ (by simpa [(by
      simpa [show (finRotate 3) 2 = 0 from rfl, Nat.sub_sub_self hi] using slice_exponent_third (finRotate 3) hd r)] using ((mem_tightened_plane_iff P).1 hx).2 (slice (finRotate 3) hd r)))).trans (add_le_add_left (strictMono_subspace_rank.monotone integerNodeProjectiveConv) _)
theorem convolution_fiber_has_integral_cutoff :
    IsBoundedIntegralFiltration (roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  have h := (nodeDivisorData (primeFieldProjectivePoints p K) (extendPrimeFieldTests p P.H) ((p + 1) * P.c.R)).convolution_fiber_has_integral_cutoff (p := toRealCoordinates OnePoint.infty) (by simp [toRealCoordinates])
  rwa [grid_data_total_radius] at h
/-- Intersects a common slice with a reflected pencil step to obtain a subspace contained in the specified total filtration step. -/
theorem common_slice_inf_le_total_step (i r : ℕ) :
    commonFiltrationSlice P.c (P.c.R - i) ⊓ ((projectiveLineSubspace P).divisorFiltration.evaluationFiber (1, 0)).step ((projectiveLineSubspace P).totalWindowRadius - ((primeFieldProjectivePoints p K).card * i + r : ℕ)) ≤
      P.assembledFiltration.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  rw [reflected_pencil_eval_eq_total, reflected_pencil_total_radius, card_prime_field_projective_points, ProjectivePlaneFiltrationData.assembledFiltration]
  convert (common_slice_inf_le_conv_step P.c (convolution_fiber_has_integral_cutoff P) (Fact.out : p.Prime).ne_zero
    (P.c.R - i) ((((p + 1) * ((p + 1) * P.c.R) : ℕ) : ℤ) - ((p + 1) * i + r : ℕ))) using 3 <;> push_cast <;> ring
open Finset in
private theorem sum_triangle_eq_sum_diagonals n (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (n + 1), ∑ r ∈ range (n - i + 1), f i r =
      ∑ d ∈ range (n + 1), ∑ i ∈ range (d + 1), f i (d - i) := by
  rw [sum_range_diag_flip]
  refine sum_congr rfl fun i hi ↦ ?_
  grind
open Finset in
/-- Bounds the plane constraint rank by the final tightened rank plus a sum of total filtration step ranks. -/
theorem rank_plane_le_final_add_sum_steps (n : ℕ) : subspaceRank (P.E n) ≤ subspaceRank (monotoneMajorant P n (n + 1)) +
    ∑ d ∈ range (n + 1), subspaceRank (P.assembledFiltration.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  have hAccumulatedBound : ∀ k ≤ n + 1, subspaceRank (P.E n) ≤ subspaceRank (monotoneMajorant P n k) +
      ∑ i ∈ range k, subspaceRank (rowPolynomialPreimage (projectiveLineSubspace P) (commonFiltrationSlice P.c (P.c.R - i)) i (n - i + 1)) := fun k hk ↦ by
    induction k with
    | zero => simpa using strictMono_subspace_rank.monotone (plane_constraint_le_tightened_zero P)
    | succ k ih =>
      rw [sum_range_succ]
      linarith [ih (by omega), rank_tightened_le_next_add_slice P (n := n) (i := k) (by omega)]
  refine (hAccumulatedBound (n + 1) le_rfl).trans (add_le_add le_rfl <|
    (sum_le_sum fun i _ ↦ rank_row_preimage_le_sum_steps (projectiveLineSubspace P) _ i (p := (1, 0)) (by simp) _).trans ?_)
  rw [sum_triangle_eq_sum_diagonals]
  refine sum_le_sum fun d _ ↦ sum_rank_le_of_le_common_slices P.c (d + 1) (fun i hi ↦ ?_) fun _ ↦ inf_le_left
  simpa [show i + (d - i) = d by omega] using common_slice_inf_le_total_step P i (d - i)
end FiltrationRankBounds
end Shukta.DigitFiltrations
end
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ}
  [Fact p.Prime] [Algebra (ZMod p) K]

theorem ProjectivePlaneFiltrationData.total_plane_filtration_is_bounded (P : ProjectivePlaneFiltrationData p M) : IsBoundedIntegralFiltration P.assembledFiltration ((p ^ 2 + 3 * p + 1) * P.c.R) := by
  rw [show (p ^ 2 + 3 * p + 1) * P.c.R = (p + 1) * ((p + 1) * P.c.R) + p * P.c.R by ring]
  exact (FiltrationRankBounds.convolution_fiber_has_integral_cutoff P).box (P.c.second_filtration_is_integral.smul p)
open RankedSubspaceSystem in
/-- Bounds growth of the plane constraint rank by a sum of total filtration step ranks. -/
theorem ProjectivePlaneFiltrationData.rank_plane_succ_le_rank_add_sum (P : ProjectivePlaneFiltrationData p M) n : subspaceRank (P.E (n + 1)) ≤ subspaceRank (P.E n) +
    ∑ i ∈ Finset.range (n + 2), subspaceRank (P.assembledFiltration.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (FiltrationRankBounds.rank_plane_le_final_add_sum_steps P (n + 1)).trans (add_le_add (FiltrationRankBounds.rank_tightened_final_le_previous P) le_rfl)
theorem ProjectivePlaneFiltrationData.isSplitSurjective_fromRows_left (P : ProjectivePlaneFiltrationData p M) : ∀ᶠ n : ℕ in atTop, RankedSubspaceSystem.subspaceRank (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.totalValuation - (n + 1) * totalRankDeficit P.assembledFiltration ((p ^ 2 + p + 1) * P.c.R) +
      weightedRankDeficit P.assembledFiltration ((p ^ 2 + p + 1) * P.c.R) := by
  refine eventually_atTop.2 ⟨_, fun n hn ↦ le_trans ?_
    (PolynomialFiltrations.FiltrationRankBounds.sum_step_ranks_le_moment_bound P.total_plane_filtration_is_bounded (s := 2 * p * P.c.R) ?_ hn)⟩
  · clear hn
    induction n with
    | zero => simpa [FiltrationRankBounds.tightened_degree_zero_eq_bot, RankedSubspaceSystem.subspace_rank_bot] using FiltrationRankBounds.rank_plane_le_final_add_sum_steps P 0
    | succ n ih =>
      rw [Finset.sum_range_succ _ (n + 1)]
      exact (P.rank_plane_succ_le_rank_add_sum n).trans (add_le_add ih le_rfl)
  grind
/-- States that the total mean of a projective plane configuration equals the sum of its point means. -/
theorem ProjectivePlaneFiltrationData.mean_proj_plane_eq_sum (P : ProjectivePlaneFiltrationData p M) :
    P.assembledFiltration.slopeMoment = P.c.z.slopeMoment + ∑ j, ∑ a, (P.z j a).slopeMoment := PlaneNormEstimates.mean_proj_plane_eq_sum P (fun j ↦ FiltrationRankBounds.pencil_eval_is_bounded P j)
/-- States that the sum of line means in a projective plane configuration equals (p + 1) times the sum of point means. -/
theorem ProjectivePlaneFiltrationData.sum_line_means_eq_mul_point_means (P : ProjectivePlaneFiltrationData p M) : ∑ j, (P.directionSectionAtInfinity j).slopeMoment + ∑ a, ∑ b, (P.affineIncidenceSection a b).slopeMoment =
    (p + 1) * (P.c.z.slopeMoment + ∑ j, ∑ a, (P.z j a).slopeMoment) := PlaneNormEstimates.sum_line_means_eq_mul_point_means P
open Finset in
/-- Proves the second-moment inequality relating line norms, point norms, and total norm in a projective plane configuration. -/
theorem ProjectivePlaneFiltrationData.proj_plane_norm_sq_ineq (P : ProjectivePlaneFiltrationData p M) : ∑ j, radialNorm (P.directionSectionAtInfinity j) ^ 2 + ∑ a, ∑ b, radialNorm (P.affineIncidenceSection a b) ^ 2 -
    p * (radialNorm P.c.z ^ 2 + ∑ j, ∑ a, radialNorm (P.z j a) ^ 2) ≤ radialNorm P.assembledFiltration ^ 2 := by
  obtain ⟨n, hl, hu⟩ := (P.eventually_le_rank_bound.and P.isSplitSurjective_fromRows_left).exists
  have key := hl.trans hu
  simp only [totalRankDeficit, weightedRankDeficit, sum_add_distrib, sum_sub_distrib, ← sum_div,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ZMod.card, (by
    simpa using PlaneNormEstimates.sum_const_onePoint_real (p := p) (1 : ℝ))] at key
  linear_combination 2 * key + (2 * n + 3 - 2 * (p ^ 2 + p + 1) * P.c.R : ℝ) * P.mean_proj_plane_eq_sum +
    (2 * (p + 1) * P.c.R - 1 : ℝ) * P.sum_line_means_eq_mul_point_means
variable [CharP K p] [PerfectRing K p]
/-- Applies the projective-plane L² inequality directly to rational-map convolutions of a point family. -/
theorem proj_plane_conv_norm_sq_le f c z s :
    let z₀ : M.F := ((IsAdmissibleReindexing.frobeniusAction K p).Q f)⁻¹ • c.z
    let scaledOppositeFiltration : M.F := ((IsAdmissibleReindexing.frobeniusAction K p).Q f)⁻¹ • c.z'
    ∑ j, radialNorm (complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (directionLineTests z₀ z j)) ^ 2 +
        ∑ a, ∑ b, radialNorm (complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (affineIncidenceTests z a b)) ^ 2 -
        p * (radialNorm z₀ ^ 2 + ∑ j, ∑ a, radialNorm (z j a) ^ 2) ≤
      radialNorm (projectiveConv p (primeFieldProjectivePoints p K)
              (extendPrimeFieldTests p fun j ↦ (complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (directionLineTests z₀ z j)).gradedJetEvaluation f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • scaledOppositeFiltration) ^ 2 := PlaneNormEstimates.plane_convolution_bound_of_discrete ProjectivePlaneFiltrationData.proj_plane_norm_sq_ineq (fun P j ↦ FiltrationRankBounds.pencil_eval_is_bounded P j) f c z s
end Shukta.DigitFiltrations
end
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
open ProjectiveDigitRealization
namespace ProjectivePlaneEnergy
variable (X : ProjectiveDigitRealization a)
/-- Evaluates X.F at the affine plane point associated to direction i and coordinate r. -/
def affinePlanePoint (i : OnePoint (ZMod p)) (r : ZMod p) := X.F (embedDigitVector succIndexEmbedding (projectiveDigitVector i) + r • e p 0)
/-- Defines the projective pencil line sending ∞ to y and finite points to affinePlanePoint X i. -/
def pencilLine (y : M.F) (i t : OnePoint (ZMod p)) :=
  t.elim y (affinePlanePoint X i)
/-- Defines the projective secant line parametrized by slope r and intercept r' in the affine plane of X. -/
def secantLine (r r' : ZMod p) (t : OnePoint (ZMod p)) :=
  t.elim (affinePlanePoint X OnePoint.infty r') fun s ↦ affinePlanePoint X s (r + s * r')
section IsFrameOrthogonal
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
/-- Shows that every affine plane point has the same norm as X.f 0. -/
theorem norm_affinePlanePoint (i r) : radialNorm (affinePlanePoint X i r) = radialNorm (X.f 0) := by
  refine X.vector_realization_norm_eq fun h0 ↦ ?_
  obtain rfl : r = 0 := by simpa [first_coord_shift_vector_eq_zero] using congrArg (coordinateCovector p 0) h0
  rw [zero_smul, add_zero, ← map_zero (embedDigitVector (p := p) succIndexEmbedding)] at h0
  exact projective_vector_ne_zero i (embed_digit_vector_injective succIndexEmbedding h0)
/-- Produces a Möbius transformation reparametrizing the base pencil line into a standard projective line of X. -/
theorem exists_mobius_pencilLine_eq : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, pencilLine X (X.f 0) i = fun t ↦ X.F (shiftedLineRepresentative (projectiveDigitVector i) (γ • t)) := by
  obtain ⟨γ, hinf, h0, hs⟩ := exists_gl_projective_inversion (p := p)
  refine ⟨γ, hinf, fun i ↦ funext fun t ↦ ?_⟩
  induction t using OnePoint.rec with
  | infty => simp [pencilLine, hinf, shiftedLineRepresentative]
  | coe s =>
    by_cases hs0 : s = 0
    · subst hs0
      simp [pencilLine, affinePlanePoint, h0, shiftedLineRepresentative]
    · rw [hs s hs0]
      simp [pencilLine, affinePlanePoint, shiftedLineRepresentative]
      conv_rhs => rw [← X.vector_smul_invariant s _ hs0]
      rw [smul_add, _root_.smul_smul, mul_inv_cancel₀ hs0, one_smul, add_comm]
/-- Identifies secantLine X r r' with the projective line spanned by e p 1 + r • e p 0 and e p 2 + r' • e p 0. -/
theorem secantLine_eq_proj_line (r r' : ZMod p) :
    secantLine X r r' = fun t ↦ X.F (projectiveLineRepresentative (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  induction t using OnePoint.rec with
  | infty => simp [secantLine, affinePlanePoint, projectiveLineRepresentative, projectiveDigitVector]
  | coe s =>
    simp [secantLine, affinePlanePoint, projectiveLineRepresentative, projectiveDigitVector, map_add, map_smul, embed_digit_vector_basis, succ_index_embedding_apply]
    congr 1
    module
/-- Shows that the summed pointwise distance between two pencil lines differing only at ∞ equals dist y y'. -/
theorem sum_dist_pencilLine_eq (y y' : M.F) (i) :
    ∑ t, dist (pencilLine X y i t) (pencilLine X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty (fun t _ ht ↦ ?_) (by simp)]
  · rfl
  · induction t using OnePoint.rec with
    | infty => simp_all
    | coe s => aesop
end IsFrameOrthogonal
/-- Shows that acting by g on the base line preserves the line norm ‖X.vectorLineSection‖. -/
private theorem lineNorm_act_base_eq g : primeFieldSectionNorm (fun s ↦ a.actOnFiltration2 g (X.F (projectiveDigitVector s))) = radialNorm X.vectorLineSection :=
  prime_field_section_norm_map (fun s ↦ X.F (projectiveDigitVector s)) (a.hom g) (a.subspaceRank g Unit)
/-- Shows that the line norm of the image of the base line under any group element g equals ‖X.vectorLineSection‖. -/
theorem lineNorm_group_image_eq (g : finitaryDigitAutomorphisms p) :
    primeFieldSectionNorm (fun s ↦ X.F (projectiveLineRepresentative (g.1 (e p 0)) (g.1 (e p 1)) s)) = radialNorm X.vectorLineSection := by
  rw [← lineNorm_act_base_eq X g]
  congr 1 with s
  rw [X.vector_equivariant g _ (projective_vector_ne_zero s), projective_vector_eq_include_rep, act_line_representative]
/-- Shows that the line norm of every secant line equals ‖X.vectorLineSection‖. -/
theorem lineNorm_secantLine_eq (r r' : ZMod p) : primeFieldSectionNorm (secantLine X r r') = radialNorm X.vectorLineSection := by
  obtain ⟨g, hg0, hg1⟩ := exists_act_basis_pair_of_coordinates (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0)
    (i := 1) (k := 2) (by simp) (by simp) (by simp) (by simp)
  rw [secantLine_eq_proj_line, ← hg0, ← hg1]
  exact lineNorm_group_image_eq X g
/-- Shows that the line norm of every base pencil line equals the reference norm of X.vectorLineSection. -/
private theorem lineNorm_pencil_base_eq i :
    primeFieldSectionNorm (fun s ↦ X.F (shiftedLineRepresentative (projectiveDigitVector i) s)) = radialNorm X.vectorLineSection := by
  obtain ⟨g, hg⟩ := exists_act_first_basis_eq_point (p := p) i
  rw [← lineNorm_act_base_eq X (reindexFinitaryAutomorphism p succIndexEmbedding g)]
  congr 1 with s
  rw [X.vector_equivariant _ _ (projective_vector_ne_zero s), ← hg, ← act_shifted_line_representative, shifted_line_first_basis_eq_standard]
open IsAdmissibleReindexing OnePoint in
/-- Specializes the projective-plane L² norm inequality to the pencil and secant lines of X. -/
private theorem proj_plane_pencil_secant_ineq j (c : IntegralOppositePair M) :
    ∑ i, primeFieldSectionNorm (pencilLine X (((frobeniusAction K p).Q j)⁻¹ • c.z) i) ^ 2 + ∑ r, ∑ r', primeFieldSectionNorm (secantLine X r r') ^ 2 -
        p * (radialNorm (((frobeniusAction K p).Q j)⁻¹ • c.z) ^ 2 + ∑ i, ∑ r, radialNorm (affinePlanePoint X i r) ^ 2) ≤
      radialNorm (primeFieldSection (fun i ↦ (primeFieldFiltrationSupport (pencilLine X (((frobeniusAction K p).Q j)⁻¹ • c.z) i)).gradedJetEvaluation j
        infty c) infty ⊞₂ (p : ℝ≥0) • ((frobeniusAction K p).Q j)⁻¹ • c.z') ^ 2 := by
  simp only [← norm_prime_field_support_eq_section]
  exact _root_.Shukta.DigitFiltrations.proj_plane_conv_norm_sq_le j c (affinePlanePoint X) infty
omit [Fact p.Prime] in
/-- Elementary identity ((p / (p + 1) : ℝ≥0) : ℝ) * (p + 1) = p. -/
private theorem coe_div_add_one_mul_add_one : (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * (p + 1) = p := by
  push_cast
  field_simp
namespace HasApproximateProjectivePair
variable {X} {j : ℕ} {c : IntegralOppositePair M} {η : ℝ} (h : HasApproximateProjectivePair X j c η)
include h
/-- Shows that the pushed pencil line preserves the reference norm of X.vectorLineSection. -/
theorem norm_pushed_line_eq (i) : radialNorm (specializedLineFiltration X j c (projectiveDigitVector i)) = radialNorm X.vectorLineSection := by
  rw [specializedLineFiltration, norm_specialized_prime_field_support, lineNorm_pencil_base_eq]
/-- Lower-bounds the line norm of the perturbed pencil line by ‖X.vectorLineSection‖ - η. -/
theorem norm_sub_eta_le_lineNorm_pencil (i) : radialNorm X.vectorLineSection - η ≤ primeFieldSectionNorm (pencilLine X (((IsAdmissibleReindexing.frobeniusAction K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, hγ⟩ := exists_mobius_pencilLine_eq X
  have h1 := section_norm_le_add_sum_test_dist (pencilLine X (X.f 0) i) (pencilLine X (((IsAdmissibleReindexing.frobeniusAction K p).Q j)⁻¹ • c.z) i)
  rw [sum_dist_pencilLine_eq, dist_comm, hγ i, projective_line_norm_gl (fun t ↦ X.F (shiftedLineRepresentative (projectiveDigitVector i) t)) γ,
    lineNorm_pencil_base_eq] at h1
  linarith [h.tendsto_of_approximation]
/-- Bounds the distance between the evaluated pencil line and the pushed line specializedLineFiltration by η. -/
theorem dist_eval_pencil_pushed_le (i) :
    dist ((primeFieldFiltrationSupport (pencilLine X (((IsAdmissibleReindexing.frobeniusAction K p).Q j)⁻¹ • c.z) i)).gradedJetEvaluation j OnePoint.infty c)
      (specializedLineFiltration X j c (projectiveDigitVector i)) ≤ η := by
  obtain ⟨γ, hinf, hγ⟩ := exists_mobius_pencilLine_eq X
  have e := specialize_prime_field_support_gl (K := K) (fun t ↦ X.F (shiftedLineRepresentative (projectiveDigitVector i) t)) j c γ OnePoint.infty
  rw [prime_point_infty, hinf, prime_point_zero, ← hγ i] at e
  rw [specializedLineFiltration, ← e]
  refine (CompletedFamilyFiltration.dist_cell_specialization_le _ _ j _ c).trans ((dist_prime_field_support_le_sum_dist _ _).trans ?_)
  exact (sum_dist_pencilLine_eq X _ _ i).trans_le h.tendsto_of_approximation
open OnePoint IsAdmissibleReindexing in
/-- Bounds the norm of the convolved pencil lines plus p • q • c.z' by the pushed box-line norm plus (2 * p + 1) * η. -/
theorem norm_conv_pencil_le_lineNorm_add :
    radialNorm (primeFieldSection (fun i ↦ (primeFieldFiltrationSupport (pencilLine X (((frobeniusAction K p).Q j)⁻¹ • c.z) i)).gradedJetEvaluation j infty c)
      infty ⊞₂ (p : ℝ≥0) • ((frobeniusAction K p).Q j)⁻¹ • c.z') ≤
    primeFieldSectionNorm (fun s ↦ specializedLineFiltration X j c (projectiveDigitVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set q := ((frobeniusAction K p).Q j)⁻¹
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  set G := fun i ↦ (primeFieldFiltrationSupport (pencilLine X (q • c.z) i)).gradedJetEvaluation j infty c
  have hStructureIdentity : (t : ℝ) * (p + 1) = p := coe_div_add_one_mul_add_one
  have hk := prime_field_section_box_common_shift G (c.opposite_pairs.symm.smul q)
    (fun s ↦ ValuedFiltration.IsOppositeFiltration.is_split_along_scale_pair c.opposite_pairs.symm (CompletedFamilyFiltration.cell_specialization_compatible _ j _ c).symm q) t infty
  rw [show ((p : ℝ≥0) + 1) * t = p from mul_div_cancel₀ _ (by positivity)] at hk
  rw [← hk]
  have hd : ∀ s, dist (G s ⊞₂ t • (q • c.z')) (specializedLineFiltration X j c (projectiveDigitVector s) ⊞₂ t • X.h 0) ≤
      η + t * η := fun s ↦ by
    refine (dist_box_le_sum_dist _ _ _ _).trans (add_le_add (dist_eval_pencil_pushed_le h s) ?_)
    rw [dist_scale_cone_points]
    exact mul_le_mul_of_nonneg_left h.opposite_approx_dist_le t.2
  have hsum := Finset.sum_le_sum (s := .univ) fun s _ ↦ hd s
  rw [sum_const_prime_field_projective_line] at hsum
  have hle := section_norm_le_add_sum_test_dist (fun s ↦ G s ⊞₂ t • (q • c.z'))
    fun s ↦ specializedLineFiltration X j c (projectiveDigitVector s) ⊞₂ t • X.h 0
  change primeFieldSectionNorm _ ≤ _
  nlinarith [h.entropyProfile_nonneg]
/-- Bounds the line norm of the pushed line box-summed with (p / (p + 1)) • X.h 0. -/
theorem lineNorm_pushed_box_le : primeFieldSectionNorm (fun s ↦ specializedLineFiltration X j c (projectiveDigitVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * radialNorm X.vectorLineSection + p * radialNorm (X.f 0) := by
  have hs := Finset.sum_le_sum (s := .univ) fun s _ ↦ by
    have hb := dist_box_le_sum_dist (specializedLineFiltration X j c (projectiveDigitVector s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [box_zero_right] at hb
    change radialNorm _ ≤ radialNorm _ + radialNorm _ at hb
    rwa [norm_pushed_line_eq h, radial_norm_smul, X.covector_realization_norm_eq (coordinate_covector_is_finite 0)] at hb
  rw [sum_const_prime_field_projective_line] at hs
  refine (projective_line_norm_le_sum_norm _).trans (hs.trans (le_of_eq ?_))
  linear_combination (radialNorm (X.f 0)) * coe_div_add_one_mul_add_one (p := p)
open Finset in
theorem proj_plane_conv_norm_sq_le : (p ^ 2 + p + 1) * (X.thetaSeries - p * radialNorm (X.f 0) ^ 2) ≤
    primeFieldSectionNorm (fun s ↦ specializedLineFiltration X j c (projectiveDigitVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * radialNorm X.vectorLineSection) + p * (2 * η * radialNorm (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * radialNorm X.vectorLineSection + p * radialNorm (X.f 0)) +
        ((2 * p + 1) * η) ^ 2) := by
  set z₀ := ((IsAdmissibleReindexing.frobeniusAction K p).Q j)⁻¹ • c.z
  have hConfigurationEstimate := proj_plane_pencil_secant_ineq X j c
  have hs := sum_le_sum (s := .univ) fun i _ ↦ (by
    nlinarith [sq_nonneg (primeFieldSectionNorm (pencilLine X z₀ i) - radialNorm X.vectorLineSection),
      mul_nonneg (radial_norm_nonneg X.vectorLineSection) (sub_nonneg.2 (norm_sub_eta_le_lineNorm_pencil h i))] :
    radialNorm X.vectorLineSection ^ 2 - 2 * η * radialNorm X.vectorLineSection ≤ primeFieldSectionNorm (pencilLine X z₀ i) ^ 2)
  have hz : radialNorm z₀ ≤ radialNorm (X.f 0) + η := by unfold radialNorm
                                                         linarith [dist_triangle z₀ (X.f 0) 0, h.tendsto_of_approximation]
  simp [lineNorm_secantLine_eq, norm_affinePlanePoint, sum_const, card_univ, nsmul_eq_mul, standard_triple_card] at hConfigurationEstimate hs
  have hz2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radial_norm_nonneg _) hz 2) p.cast_nonneg
  have hN2 := pow_le_pow_left₀ (radial_norm_nonneg _) (norm_conv_pencil_le_lineNorm_add h) 2
  have hE := mul_le_mul_of_nonneg_left (lineNorm_pushed_box_le h)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * p + 1) h.entropyProfile_nonneg)
  change _ * (radialNorm X.vectorLineSection ^ 2 - _) ≤ _
  grind
end HasApproximateProjectivePair
end ProjectivePlaneEnergy
end Shukta.DigitFiltrations
end
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization ProjectivePlaneEnergy
variable [IsAlgClosed K] (hM : M.totalValuation = 1) (X : ProjectiveDigitRealization a)
include hM
/-- Constructs an ε-approximate projective functional from X.specializedShiftedLineSupport for all sufficiently large parameters j and ϱ. -/
theorem exists_approx_proj_functional {ε} (hε : 0 < ε) : ∃ j₀ cutoffThreshold, ∀ j ≥ j₀, ∀ ϱ ≥ cutoffThreshold, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : ApproximateProjectiveFiltration X ε, Φ.H = X.specializedShiftedLineSupport j θ ϱ ∧ (∀ Z, Φ.HasApproximatePairingLowerBound 0 Z) ∧ (∀ Y, Φ.ConstraintTerm ε Y) ∧ Φ.IsEndomorphismStable 0 := by
  obtain ⟨δ, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_le_of_continuous_vanishes (by fun_prop : Continuous fun η ↦ max (2 * η * radialNorm X.vectorLineSection)
    (max (4 * (p + 1) * η * radialNorm X.vectorLineSection) ((p + 1) * η * (4 * ((p + 1) * radialNorm X.vectorLineSection + p * radialNorm (X.f 0) + p * η) + η)))) (by simp) hε)
  obtain ⟨N, hN⟩ := (((ScoreAsymptotics.tendsto_const_div_prime_pow (p := p) 2).eventually_lt_const (half_pos hd)).and
    ((ValuedFiltration.tendsto_dist_truncate_nat (X.f 0)).eventually_lt_const (half_pos hd))).exists_forall_of_atTop
  simp only [max_le_iff] at hsub
  exact ⟨N, N, fun j hj r hr t ht ↦ have hF := has_approx_projective_pair_prime_grid hM X j ht r
    have ⟨b1, b2, b3⟩ := hsub ⟨add_pos_of_nonneg_of_pos dist_nonneg (div_pos two_pos (SplitFiltrationApproximation.prime_pow_real_pos p j)), by linarith [(hN j hj).1, (hN r hr).2]⟩
    ⟨⟨specializedLineFiltration X j _, fun g _ ↦ hF.specialized_line_equivariant g,
    fun _ v hr ↦ specialized_line_smul_eq_of_ne_zero X j _ hr v, (truncation_dist_specialized_line_eq X j _ · |>.trans_le (by linarith)),
    by simp [norm_specialized_line_eq_vector_line]; positivity, by simp [mean_specialized_line_eq_zero]; positivity, (hF.pairCompatibility · · |>.trans b1),
    hF.abs_basis_pairing_sum_sub_le.trans b1, hF.proj_plane_conv_norm_sq_le.trans (by linarith)⟩, rfl, fun Z h ↦ by simpa using hF.sum_pairing_le_pairing h, fun Y hY ↦
    (hF.quadraticEnergyBound hY).trans (add_le_add le_rfl (b2.trans (le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (radial_norm_nonneg _)))))),
    fun _ φ _ _ _ hn hk ↦ by simpa using grid_specialized_line_hom X j t r φ _ hn hk⟩⟩

/-- Identifies X.specializedShiftedLineSupport j θ ϱ (e p 0) ⊞₂ ((p + 1) / 2) • X.V' with a direct evaluation of X.projectivePointFiltration. -/
theorem proj_functional_box_V_eq (j θ ϱ) : X.specializedShiftedLineSupport j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (primeFieldFiltrationSupport X.projectivePointFiltration).gradedJetEvaluation j (0 : K) (primePowerGridCell p X.opposite_pairs j θ ϱ) := by
  rw [← specialized_support_shift_cancel _ _ X.plane_filtrations_are_opposite (X.realizations_compatible_self.plane_parallel_set_contains_point_data · |>.1),
    funext (X.point_box_half_plane_eq_components · |>.1), mul_one_div, ← shifted_line_first_basis_eq_standard]
  exacts [rfl, compatible_with_prime_grid_of_pair _ _ _ _ (first_basis_direction_compatible X), compatible_with_prime_grid_of_pair _ _ _ _ (first_basis_opposite_direction_compat X)]

/-- Expresses the swap-action image of the dual projective functional box-summed with V' as a single evaluation. -/
theorem act_swap_proj_functional_box_eq (h : ValuedFiltration.IsOppositeFiltration (X.h 1) (X.f 1)) (j θ ϱ) :
    a.actOnFiltration2 (finitaryBasisSwap p 0 1) (X.dual_isDominated.specializedShiftedLineSupport j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.dual_isDominated.V') =
      (primeFieldFiltrationSupport X.projectivePointFiltration).gradedJetEvaluation j (0 : K) (primePowerGridCell p h j θ ϱ) := by
  obtain ⟨γ, hinf, hg⟩ := exists_gl_projective_scaling (p := p) (neg_ne_zero.2 one_ne_zero)
  have h' := (opposite_map_filtration _ (a.subspaceRank (finitaryBasisSwap p 0 1) Unit)).2 X.dual_isDominated.opposite_pairs
  obtain ⟨h1, h2⟩ := prime_power_grid_cell_hom (p := p) X.dual_isDominated.opposite_pairs j θ ϱ _ _ h'
  rw [prime_grid_cell_congr_opposite_pair h h', proj_functional_box_V_eq hM, SubspaceSystemAction.actOnFiltration2,
    specialized_prime_field_support_hom (p := p) _ _ _ _ _ _ _ h1 h2]
  erw [funext (swap_dual_midpoint_eq_neg_point X hinf hg)]
  rw [← prime_point_zero (p := p), specialize_prime_field_support_gl, hg, mul_zero]
  all_goals simp [← SubspaceSystemAction.actOnFiltration2.eq_1, act_swap_dual_filtration, act_swap_vector_filtration]

open ValuedFiltration in
/-- Pushes an η-approximate projective functional forward along c.inducedRankedMorphism to an ε-approximate one preserving stability. -/
theorem ApproximateProjectiveFiltration.exists_pushforward_proj_functional {ε} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : ApproximateProjectiveFiltration X η) (c : IntegralOppositePair M),
    (∀ g, a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) c.z = c.z ∧ a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) c.z' = c.z') →
    (∀ i ≤ 1, IsSplitAlongFiltration c.z c.z' (X.f i) ∧ IsSplitAlongFiltration c.z c.z' (X.h i)) →
    ∃ Φ' : ApproximateProjectiveFiltration X ε, (∀ v, Φ'.H v = c.inducedRankedMorphism.actOnFiltration2 (Φ.H v)) ∧ ∀ δ, Φ.IsEndomorphismStable δ → Φ'.IsEndomorphismStable δ := by
  obtain ⟨η, b, h0, b1⟩ := ((eventually_le_of_continuous_vanishes (by fun_prop : Continuous fun η ↦ η + 2 * (p + 1) ^ 2 * √(2 * η) *
    (radialNorm X.vectorLineSection + η + radialNorm (X.f 0))) (by simp) hε).and (Ioo_mem_nhdsGT (div_pos hε three_pos))).exists
  exact ⟨η, h0, fun Φ c i s ↦ have hc := IsInvariantCompatiblePair.mk i s; ⟨⟨(c.inducedRankedMorphism.actOnFiltration2 <| Φ.H ·), fun g v h ↦ Φ.covector_equivariant g v h ▸ hc.act_commutes_with_pair_projection g _,
    fun r v hr ↦ Φ.covector_smul_invariant r v hr ▸ rfl,
    fun A ↦ (SplitFiltrationApproximation.dist_truncate_eq_of_same_rank_profile (rank_morphism_filtration_distribution _ _) A).trans_le (by linarith [Φ.tail A]),
    by rw [rank_morphism_filtration_norm]; linarith [Φ.norm], by rw [rank_morphism_filtration_mean]; linarith [Φ.mean],
    (hc.pairCompatibility Φ · · |>.trans (by linarith)), (hc.abs_basis_pairing_sum_sub_le Φ).trans (by linarith),
    (hc.proj_plane_conv_norm_sq_le Φ hM).trans (by linarith)⟩, fun _ ↦ rfl,
    fun _ hs _ φ _ _ _ hn hk ↦ (hs _ φ _ _ _ hn hk).trans (project_filtration_along_rank_map c φ _ hn hk _)⟩⟩

end Shukta.DigitFiltrations
end
end
end

section
section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ApproximationReductions
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization ProjectivePlaneEnergy EquivariantFiltrationGeometry

section CoordinatePairs
variable {X G : ProjectiveDigitRealization a}
theorem first_two_pairs_compatible (X : ProjectiveDigitRealization a) : AreCompatibleOppositePairs (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.opposite_pairs, is_opposite_basis_filtrations X 1, first_basis_vector_compatible X 1, first_basis_dual_compatible X 1⟩
theorem all_coords_compatible_of_configuration (h : AreCompatibleRealizations G X) i : X.IsParallelToDigitBasis 0 (G.f i) ∧ X.IsParallelToDigitBasis 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  exact ⟨h.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite 0) (by simp) (digit_basis_vector_ne_zero i) (.inl (by simp; omega)),
    h.dual_parallel_of_kernel_or_line (coordinate_covector_is_finite 0) (by simp) (coordinate_covector_is_finite i) (.inl (by simp; omega))⟩
theorem span_pair_compatible_of_configuration (h : AreCompatibleRealizations G X) : X.IsParallelToDigitBasis 0 G.V ∧ X.IsParallelToDigitBasis 0 G.V' :=
  ⟨X.opposite_pairs.is_split_along_box (all_coords_compatible_of_configuration h 0).1 (all_coords_compatible_of_configuration h 1).1,
    X.opposite_pairs.is_split_along_box (all_coords_compatible_of_configuration h 0).2 (all_coords_compatible_of_configuration h 1).2⟩
theorem second_pair_defect_le_first_add_span (G : ProjectiveDigitRealization a) y :
    integratedDegreeDefect (G.f 1) (G.h 1) y ≤ integratedDegreeDefect (G.f 0) (G.h 0) y + integratedDegreeDefect G.V G.V' y := by
  rw [integratedDegreeDefect, integratedDegreeDefect, integratedDegreeDefect, second_basis_eq_first_dual_box_direction, second_dual_eq_first_box_opp_direction]
  linarith [pairing_sum_le_pairing_box y (G.h 0) G.V, pairing_sum_le_pairing_box y (G.f 0) G.V']

end CoordinatePairs

theorem projective_line_compatible_span_pair (X : ProjectiveDigitRealization a) t :
    ValuedFiltration.IsSplitAlongFiltration X.V X.V' ((primeFieldFiltrationSupport X.projectivePointFiltration).evaluationFiber t) := by
  rw [eval_prime_field_support_eq_section]
  exact compatible_projective_conv p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p X.projectivePointFiltration) t X.plane_filtrations_are_opposite
    (forall_prime_field_projective_points (P := fun v ↦ ValuedFiltration.IsSplitAlongFiltration X.V X.V' (extendPrimeFieldTests p X.projectivePointFiltration v)) fun s ↦ by
      rw [extend_prime_field_tests_apply]; exact (X.realizations_compatible_self.plane_parallel_set_contains_point_data s).1)

section
variable {X G : ProjectiveDigitRealization a} {ε : ℝ} {Φ : ApproximateProjectiveFiltration X ε}
theorem norm_reference_line_le_add_error (Φ : ApproximateProjectiveFiltration X ε) : radialNorm Φ.H₀ ≤ radialNorm X.vectorLineSection + ε := by
  linarith [(abs_le.1 Φ.norm).2]
theorem norm_residual_le_reference_add_error (Φ : ApproximateProjectiveFiltration X ε) : radialNorm Φ.adjustedBasisAverage ≤ radialNorm X.vectorLineSection + ε + (p + 1) / 2 * radialNorm (X.f 0) := by
  have upperTriangularBound : radialNorm Φ.adjustedBasisAverage ≤ radialNorm Φ.b + radialNorm ((((p : ℝ≥0) + 1) / 2) • X.h 0) := by
    simpa [radialNorm, ApproximateProjectiveFiltration.adjustedBasisAverage] using dist_box_le_sum_dist Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  have hb : radialNorm Φ.b ≤ radialNorm Φ.H₀ := Φ.is_convergent_basis_average.sequence_center_norm_le
  rw [radial_norm_smul, X.opposite_pairs.realization_norm_eq] at upperTriangularBound
  push_cast at upperTriangularBound
  linarith [norm_reference_line_le_add_error Φ]

section Pos
variable (hΦ : ∀ Z, Φ.HasApproximatePairingLowerBound 0 Z)
include hΦ
theorem pair_defect_nonpos_of_line_compatible {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (h : X.IsParallelToDigitBasis 0 n ∧ X.IsParallelToDigitBasis 0 n')
    (star : ∀ s, ValuedFiltration.IsSplitAlongFiltration n n' (X.F (projectiveDigitVector s))) : integratedDegreeDefect n n' Φ.H₀ ≤ 0 := by
  have h₀ : ∑ s, (conePairing (X.F (projectiveDigitVector s)) n + conePairing (X.F (projectiveDigitVector s)) n') = 0 :=
    Finset.sum_eq_zero fun s _ ↦ (hn.is_split_along_iff_pairing_sum_zero _).1 (star s)
  rw [Finset.sum_add_distrib] at h₀
  rw [integratedDegreeDefect]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem pairing_defect_third_nonpos (hc : AreCompatibleRealizations X G) : integratedDegreeDefect (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  pair_defect_nonpos_of_line_compatible hΦ (is_opposite_basis_filtrations G 2) (all_coords_compatible_of_configuration hc.symm 2) fun s ↦
    hc.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite 2) (by simp) (projective_vector_ne_zero s) (.inl (by cases s <;> simp [projectiveDigitVector]))
theorem span_pair_defect_nonpos (hc : AreCompatibleRealizations X G) : integratedDegreeDefect G.V G.V' Φ.H₀ ≤ 0 :=
  pair_defect_nonpos_of_line_compatible hΦ G.plane_filtrations_are_opposite (span_pair_compatible_of_configuration hc.symm) fun s ↦ (hc.plane_parallel_set_contains_point_data s).2.1

end Pos

theorem swapped_dual_residual_compatible {Ψ : ApproximateProjectiveFiltration X.dual_isDominated ε} (hΨ : ∀ Z, Ψ.HasApproximatePairingLowerBound 0 Z) (hc : AreCompatibleRealizations X G) :
    G.IsParallelToDigitBasis 0 (a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.adjustedBasisAverage) := by
  have k := (Ψ.base_and_residual_compatible_succ hc.dual_isDominated (pairing_defect_third_nonpos hΨ hc.dual_isDominated) 0).2
  simp only [IsParallelToDigitBasis, zero_add, dual_realization_vector_basis, dual_realization_dual_basis] at k
  have k' := group_act_preserves_compatibility a (finitaryBasisSwap p 0 1) k
  rw [act_swap_dual_filtration, act_swap_vector_filtration, Equiv.swap_apply_right] at k'
  exact k'.symm
end
variable {ι : Type} (𝒢 : ι → ProjectiveDigitRealization a) {X : ProjectiveDigitRealization a}
structure OppositeStepProjectors {η ε : ℝ} (Φ : ApproximateProjectiveFiltration X η) (Φ' : ApproximateProjectiveFiltration X ε) (D : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M) : Prop where
  H₀ : Φ'.H₀ = D.actOnFiltration2 Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).IsParallelToDigitBasis 0 x) → D.actOnFiltration2 x = x
  stable_of_generated_subspace : ∀ δ, Φ.IsEndomorphismStable δ → Φ'.IsEndomorphismStable δ
variable {𝒢}
namespace OppositeStepProjectors
variable {η η' ε : ℝ} {Φ : ApproximateProjectiveFiltration X η} {Φ₁ : ApproximateProjectiveFiltration X η'} {Φ' : ApproximateProjectiveFiltration X ε} {D D' : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M}
theorem trans (h : OppositeStepProjectors 𝒢 Φ Φ₁ D) (h' : OppositeStepProjectors 𝒢 Φ₁ Φ' D') : OppositeStepProjectors 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀]; rfl
  fix x hx := by rw [RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_comp, h.fix x hx, h'.fix x hx]
  stable_of_generated_subspace δ hs := h'.stable_of_generated_subspace δ (h.stable_of_generated_subspace δ hs)
variable (h : OppositeStepProjectors 𝒢 Φ Φ' D)
include h
theorem pairing_opposite_add_nonpos {x} (hx : ∀ i, (𝒢 i).IsParallelToDigitBasis 0 x) y : conePairing y x ≤ conePairing (D.actOnFiltration2 y) x := by
  simpa only [h.fix x hx] using pairing_le_rank_morphism_pairing D y x
theorem pairing_defect_le_of_cell_compatible {x x'} (hx : ∀ i, (𝒢 i).IsParallelToDigitBasis 0 x ∧ (𝒢 i).IsParallelToDigitBasis 0 x') :
    integratedDegreeDefect x x' Φ'.H₀ ≤ integratedDegreeDefect x x' Φ.H₀ := by
  rw [integratedDegreeDefect, integratedDegreeDefect, h.H₀]
  linarith [h.pairing_opposite_add_nonpos (fun i ↦ (hx i).1) Φ.H₀, h.pairing_opposite_add_nonpos (fun i ↦ (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, AreCompatibleRealizations X (𝒢 i)) (hV : integratedDegreeDefect X.V X.V' Φ.H₀ ≤ 0) :
    Φ'.sig = D.actOnFiltration2 Φ.sig := by
  have hFixedDualSpan := h.fix _ fun i ↦ (span_pair_compatible_of_configuration (hc i)).2
  have h₁ := h.pairing_opposite_add_nonpos (fun i ↦ (span_pair_compatible_of_configuration (hc i)).1) Φ.H₀
  have h₂ := X.plane_filtrations_are_opposite.pairing_opposite_add_nonpos (D.actOnFiltration2 Φ.H₀)
  rw [ApproximateProjectiveFiltration.sig, ApproximateProjectiveFiltration.sig, h.H₀, map_box_eq_of_pairing_le D, rank_morphism_map_smul, hFixedDualSpan]
  rw [rank_morphism_map_smul, hFixedDualSpan, cone_pairing_smul_right, cone_pairing_smul_right]
  rw [integratedDegreeDefect] at hV
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end OppositeStepProjectors
end Shukta.DigitFiltrations.ApproximationReductions
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ProjectiveDigitRealization
section
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectivePlaneEnergy EquivariantFiltrationGeometry ApproximationReductions
open ApproximateProjectiveFiltration in
/-- Constructs primal and dual approximate projective filtrations with simultaneous compatibility and a comparison of their residual pairings. -/
theorem exists_primal_dual_approx_of_family (hM : M.totalValuation = 1) {ι : Type} [Fintype ι] (𝒢 : ι → ProjectiveDigitRealization a)
    (h : ∀ i k, AreCompatibleRealizations (𝒢 i) (𝒢 k)) i₀ {ε} (hε : 0 < ε) :
    ∃ (Φ : ApproximateProjectiveFiltration (𝒢 i₀) ε) (Ψ : ApproximateProjectiveFiltration (𝒢 i₀).dual_isDominated ε), Φ.IsEndomorphismStable ε ∧ (∀ i, Φ.IsParallelCompatible (𝒢 i) ε) ∧
      conePairing Ψ.sig Ψ.adjustedBasisAverage - ε ≤ conePairing Φ.sig (a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.adjustedBasisAverage) := by
  set X := 𝒢 i₀
  have hc := h i₀
  have hβ := (is_opposite_basis_filtrations X 1).symm
  have key (s : Finset ι) {ε'} (hε' : 0 < ε') : ∃ η > 0, ∀ Φ : ApproximateProjectiveFiltration X η, ∃ (Φ' : ApproximateProjectiveFiltration X ε')
      (D : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M), OppositeStepProjectors 𝒢 Φ Φ' D ∧ ∀ i ∈ s, integratedDegreeDefect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ ε := by
    classical
    induction s using Finset.induction_on generalizing ε' with
    | empty => exact ⟨ε', hε', fun Φ ↦ ⟨Φ, (EquivariantRankEmbedding.reductionChain_refl a).inducedRankedMorphism.toRankPreservingSubspaceMorphism, ⟨rfl, fun _ _ ↦ rfl, fun _ ↦ id⟩, by simp⟩⟩
    | @insert i s _ ih =>
      obtain ⟨η₁, hη₁, cut⟩ := ApproximateProjectiveFiltration.exists_pushforward_proj_functional hM X hε'
      obtain ⟨η, hη, red⟩ := ih hη₁
      have hB : 0 < radialNorm X.vectorLineSection + η₁ + 1 := by linarith [radial_norm_nonneg X.vectorLineSection]
      have lim := (ValuedFiltration.tendsto_dist_truncate_nat ((𝒢 i).f 0)).add ((tendsto_pow_atTop_atTop_of_one_lt
        (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop (2 : ℝ))
      rw [add_zero] at lim
      obtain ⟨n, hn⟩ := (lim.eventually (eventually_le_nhds (div_pos (half_pos hε) hB))).exists
      have coordPartition := has_approx_projective_pair_prime_grid hM (𝒢 i) n (θ := 0) (by simp) n
      generalize primePowerGridCell p (𝒢 i).opposite_pairs n 0 n = c at coordPartition
      refine ⟨η, hη, fun Φ ↦ ?_⟩
      obtain ⟨Φ₁, D, hD, hs⟩ := red Φ
      obtain ⟨Φ', hH, hs'⟩ := cut Φ₁ _ coordPartition.inv fun k hk ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
        exacts [⟨coordPartition.pairwise_split _ (hc i).1, coordPartition.pairwise_split _ (hc i).2.1⟩,
          ⟨coordPartition.pairwise_split _ (hc i).2.2.1, coordPartition.pairwise_split _ (hc i).2.2.2⟩]
      have e₀ : Φ'.H₀ = _ := hH (e p 0)
      have hD' : OppositeStepProjectors 𝒢 Φ₁ Φ' _ := ⟨e₀, fun x hx ↦ cell_retract_compatible_eq_self _ (coordPartition.pairwise_split x (hx i)), hs'⟩
      refine ⟨Φ', _, hD.trans hD', (Finset.forall_mem_insert _ _ _).2 ⟨?_, fun k hk ↦ (hD'.pairing_defect_le_of_cell_compatible fun m ↦ ⟨(h k m).1, (h k m).2.1⟩).trans (hs k hk)⟩⟩
      have key := mul_le_mul hn (show radialNorm Φ₁.H₀ ≤ radialNorm X.vectorLineSection + η₁ + 1 by linarith [norm_reference_line_le_add_error Φ₁])
        (radial_norm_nonneg _) (div_pos (half_pos hε) hB).le
      rw [div_mul_cancel₀ _ hB.ne'] at key
      rw [e₀]
      refine (coordPartition.pairing_defect_le_of_cell_compatible (y := c.inducedRankedMorphism.actOnFiltration2 Φ₁.H₀) fun _ ↦ c.associated_graded_compatible _).trans ?_
      rw [rank_morphism_filtration_norm]
      linarith
  obtain ⟨η, hη, nonneg_of_cut_nonneg_of_similarity⟩ := key Finset.univ hε
  obtain ⟨j₁, truncationThreshold, integrable_point_from_shifted_base⟩ := exists_approx_proj_functional hM X hη
  obtain ⟨j₂, dualRadiusThreshold, integrable_shifted_point_from_base⟩ := exists_approx_proj_functional hM X.dual_isDominated hε
  obtain ⟨B, hB, hUniformEstimate⟩ : ∃ B > 0, radialNorm X.dual_isDominated.vectorLineSection + ε + (p + 1) / 2 * radialNorm (X.dual_isDominated.f 0) ≤ B :=
    ⟨max 1 _, lt_max_of_lt_left one_pos, le_max_right _ _⟩
  obtain ⟨ϱ, hShiftNonneg, j, hj, j', hj', θ', hShiftUpper, tendsto_of_approximation⟩ := exists_shifted_digit_eval_dist_le hM (primeFieldProjectivePoints p K) (extendPrimeFieldTests p X.projectivePointFiltration) (first_two_pairs_compatible X)
    hβ (forall_prime_field_projective_points fun s ↦ by rw [extend_prime_field_tests_apply]; exact (X.realizations_compatible_self.plane_parallel_set_contains_point_data s).1)
    (div_pos hε hB) (max j₁ j₂) (max truncationThreshold dualRadiusThreshold)
  obtain ⟨Φ₀, hReferenceEvaluation, hPrimalPositivity, -, hInitialStability⟩ := integrable_point_from_shifted_base j' (le_of_max_le_left hj') ϱ (le_of_max_le_left hShiftNonneg) 0
    ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hΨ, hDualPositivity, -⟩ := integrable_shifted_point_from_base j (le_of_max_le_right hj) ϱ (le_of_max_le_right hShiftNonneg) θ' hShiftUpper
  obtain ⟨Φ, D, cut, small⟩ := nonneg_of_cut_nonneg_of_similarity Φ₀
  refine ⟨Φ, Ψ, fun N φ hφ n n' hn hk ↦ (sub_le_sub_left (mul_le_mul_of_nonneg_right hε.le (radial_norm_nonneg n)) _).trans
    (cut.stable_of_generated_subspace 0 hInitialStability N φ hφ n n' hn hk), fun i n hn ↦ ?_, ?_⟩
  · interval_cases n <;> linarith [second_pair_defect_le_first_add_span (𝒢 i) Φ.H₀, small i (Finset.mem_univ i),
      cut.pairing_defect_le_of_cell_compatible fun k ↦ span_pair_compatible_of_configuration (h i k), span_pair_defect_nonpos hPrimalPositivity (hc i),
      cut.pairing_defect_le_of_cell_compatible fun k ↦ all_coords_compatible_of_configuration (h i k) 2, pairing_defect_third_nonpos hPrimalPositivity (hc i)]
  set c := primePowerGridCell p X.opposite_pairs j' 0 ϱ
  have hd : dist (c.inducedRankedMorphism.actOnFiltration2 (a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.sig)) Φ₀.sig ≤ ε / B := by
    rw [dist_comm, sig, H₀, hReferenceEvaluation, proj_functional_box_V_eq hM X, sig, H₀, hΨ, act_swap_proj_functional_box_eq hM X hβ]
    exact tendsto_of_approximation
  set u := a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.adjustedBasisAverage
  set w := a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.sig
  have hn : radialNorm u * (ε / B) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hB, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_group_act_eq a (finitaryBasisSwap p 0 1) Ψ.adjustedBasisAverage, norm_residual_le_reference_add_error Ψ]) hε.le
  rw [← inner_group_act_eq a (finitaryBasisSwap p 0 1), cut.sig hc (span_pair_defect_nonpos hPrimalPositivity X.realizations_compatible_self)]
  linarith [inner_prod_le_inner_prod_project c (compatible_with_prime_grid_of_pair X.opposite_pairs j' 0 ϱ (swapped_dual_residual_compatible hDualPositivity (hc i₀))) w, cone_pairing_comm u Φ₀.sig,
    cone_pairing_sub_le_norm_mul_dist u (c.inducedRankedMorphism.actOnFiltration2 w) Φ₀.sig, cone_pairing_comm u (c.inducedRankedMorphism.actOnFiltration2 w), mul_le_mul_of_nonneg_left hd
    (radial_norm_nonneg u), cut.pairing_opposite_add_nonpos (fun i ↦ swapped_dual_residual_compatible hDualPositivity (hc i)) Φ₀.sig]

end
private theorem tendsto_inv_succ_hyperfilter : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
private theorem prod_coord_sq_add_le_two_norm_sq {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ u w : X}
    (hu : radialNorm u ^ 2 ≤ conePairing σ u) (hw : radialNorm w ^ 2 ≤ conePairing σ w) (h : conePairing u w ≤ 0) :
    radialNorm u ^ 2 + radialNorm w ^ 2 ≤ radialNorm σ ^ 2 := by
  nlinarith [pairing_sum_le_pairing_box σ u w, radial_norm_sq_box u w, (le_abs_self _).trans (abs_cone_pairing_le_mul_norm σ (u ⊞₂ w)),
    sq_nonneg (radialNorm σ - radialNorm (u ⊞₂ w)), radial_norm_nonneg σ, radial_norm_nonneg (u ⊞₂ w)]

open EquivariantEmbeddingLemmas ApproximateProjectiveFiltration EquivariantFiltrationGeometry EquivariantRankMorphism in
/-- Constructs an extension carrying a projective step for the designated member of a compatible family. -/
theorem projectiveExtension (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) {ι : Type} [Fintype ι] (𝒢 : ι → ProjectiveDigitRealization O.a)
    (h : ∀ i k, AreCompatibleRealizations (𝒢 i) (𝒢 k)) i₀ :
    ∃ (O' : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (d : EquivariantRankMorphism O.a O'.a) (𝒢' : ι → ProjectiveDigitRealization O'.a) (P : ProjectiveDigitRealization O'.a),
      (∀ i, d.RelatesRealizations (𝒢 i) (𝒢' i)) ∧ (∀ i, AreCompatibleRealizations (𝒢' i) P) ∧ HasSharpStarComparison (𝒢' i₀) P := by
  obtain ⟨O₁, generatedSystem, d, j, generatedFamily, hc, hd⟩ := exists_central_generated_extension O 𝒢 h
  obtain ⟨T₀, ⟨E⟩⟩ := exists_ultralimit_extension (hyperfilter ℕ) O₁.identityRankArrow
  choose Φ Ψ hst hApproximationCompatible hDecompositionEq using fun n : ℕ ↦
    exists_primal_dual_approx_of_family generatedSystem.one generatedFamily
      (fun i k ↦ (map_embedding_compatible_iff j).1 ((hd i).compat_of_isDominated (hd k) (h i k)).1) i₀ (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨Φ', ⟨hResidualLimitControl, hu⟩, ⟨hTightFamilySmul, hs⟩, hk, -⟩ :=
    exists_limit_of_valuation_cauchy E tendsto_inv_succ_hyperfilter fun n ↦ (Φ n).map generatedSystem.one j
  obtain ⟨auxiliaryApproximation, ⟨measureTotalVariation, statusFlagWeight⟩, ⟨rowPolynomialPreimage, hw⟩, -⟩ :=
    exists_limit_of_valuation_cauchy (E.transportData (matrixDefectLogSum p)) tendsto_inv_succ_hyperfilter fun n ↦ (Ψ n).map generatedSystem.one (j.transportData (matrixDefectLogSum p))
  set g := finitaryBasisSwap p 0 1
  have tg : CAT0SegmentEquality (hyperfilter ℕ) fun n ↦ O₁.a.actOnFiltration2 g ((Ψ n).map generatedSystem.one (j.transportData (matrixDefectLogSum p))).adjustedBasisAverage :=
    CAT0SegmentEquality.tight_of_eventually_eq_slope_measure measureTotalVariation fun n ↦ RankedSubspaceSystem.map_filtration_slope_measure _ _ _
  have hActResidualLimit := statusFlagWeight ▸ E.action_ultraproduct_filtration g measureTotalVariation
  have pr : ∀ n, conePairing ((Φ n).map generatedSystem.one j).adjustedBasisAverage (O₁.a.actOnFiltration2 g ((Ψ n).map generatedSystem.one (j.transportData (matrixDefectLogSum p))).adjustedBasisAverage) =
      conePairing (Φ n).adjustedBasisAverage (generatedSystem.a.actOnFiltration2 g (Ψ n).adjustedBasisAverage) := fun n ↦ by
    rw [adjusted_basis_average_map, adjusted_basis_average_map]
    exact (congrArg _ (j.filtration_map_commutes_with_action g _).symm).trans (inner_embedding_eq j _ _)
  have hip : conePairing Φ'.adjustedBasisAverage (T₀.src.a.actOnFiltration2 g auxiliaryApproximation.adjustedBasisAverage) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (hu ▸ hActResidualLimit ▸ E.U.ultralimit_extensionality (fun _ ↦ O₁.one) hResidualLimitControl tg)
      (by have := tendsto_inv_succ_hyperfilter.mul (E.U.ultralimit_operation_compat (fun _ ↦ O₁.one) measureTotalVariation); rwa [zero_mul] at this) fun n ↦ ?_
    rw [pr, adjusted_basis_average_map, radial_norm_act_on_filtration_eq]
    exact (Φ n).residual_inner_prod_swapped_dual_le generatedSystem.one hc (hst n) (Ψ n)
  have hNormSqLePairing : radialNorm (T₀.src.a.actOnFiltration2 g auxiliaryApproximation.adjustedBasisAverage) ^ 2 ≤ conePairing Φ'.sig (T₀.src.a.actOnFiltration2 g auxiliaryApproximation.adjustedBasisAverage) := by
    rw [norm_group_act_eq, ← auxiliaryApproximation.sigma_inner_prod_residual_eq_norm_sq]
    refine le_of_tendsto_of_tendsto'
      (by have := (hw ▸ statusFlagWeight ▸ E.U.ultralimit_extensionality (fun _ ↦ O₁.one) rowPolynomialPreimage measureTotalVariation).sub tendsto_inv_succ_hyperfilter; rwa [sub_zero] at this)
      (hs ▸ hActResidualLimit ▸ E.U.ultralimit_extensionality (fun _ ↦ O₁.one) hTightFamilySmul tg) fun n ↦ ?_
    simp only [approx_projective_signature_map, adjusted_basis_average_map]
    change conePairing (j.actOnFiltration2 _) (j.actOnFiltration2 _) - _ ≤ conePairing (j.actOnFiltration2 _) (O₁.a.actOnFiltration2 g (j.actOnFiltration2 _))
    rw [← j.filtration_map_commutes_with_action, inner_embedding_eq, inner_embedding_eq]
    exact hDecompositionEq n
  have hb : radialNorm Φ'.adjustedBasisAverage ^ 2 ≤ (((generatedFamily i₀).mapAlongEmbedding j).mapAlongEmbedding E.i).S ^ 2 / 2 := by
    have key := prod_coord_sq_add_le_two_norm_sq (le_of_eq (Φ'.sigma_inner_prod_residual_eq_norm_sq).symm) hNormSqLePairing hip
    have hΨ := auxiliaryApproximation.half_energy_le_residual_norm_sq T₀.src.one
    simp only [Φ'.sigma_norm_sq_eq_reference_energy T₀.src.one, norm_group_act_eq, star_norm_embedding_eq O₁.one, star_norm_embedding_eq generatedSystem.one,
      star_norm_dual_eq generatedSystem.one] at hΨ key ⊢
    linarith
  obtain ⟨T, ⟨σ⟩⟩ := exists_reindexing_extension succIndexEmbedding T₀.src.identityRankArrow
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ₁, Φ₁ = Φ'.map T₀.src.one σ.E.i := ⟨_, rfl⟩
  obtain ⟨shiftExtensionSystem, c, b', hg, hb'⟩ := exists_equivariant_opposite_extension (T.src.transportData (reindexFinitaryAutomorphism p succIndexEmbedding)) Φ₁.b Φ₁.shifted_action_fixes_basis_average
  obtain ⟨Q, hQ, eventually_preserved_condition, hs, hdist, hLiftedFamilyCompatibility⟩ :=
    Φ₁.exists_ext_lifted_lines T.src.one
      (by rwa [hΦ₁, adjusted_basis_average_map, radial_norm_act_on_filtration_eq, star_norm_embedding_eq T₀.src.one]) c hg hb'
  obtain ⟨O', d', P, hP, hExtensionCompatibility⟩ := PrimalDigitRealization.exists_extend_lines_to_projective_pair shiftExtensionSystem Q eventually_preserved_condition
  have step : ∀ k, ∃ G : ProjectiveDigitRealization O'.a,
      ((((d.trans E.i.inducedRankedMorphism).trans σ.E'.i.inducedRankedMorphism).trans c).trans d').RelatesRealizations (𝒢 k) G ∧ AreCompatibleRealizations G P ∧
      G.f 0 = d'.actOnFiltration2 (c.actOnFiltration2 (((((generatedFamily k).mapAlongEmbedding j).mapAlongEmbedding E.i).mapAlongEmbedding σ.E.i).f 1)) ∧
      ((((generatedFamily k).mapAlongEmbedding j).mapAlongEmbedding E.i).mapAlongEmbedding σ.E.i).S ≤ G.S := fun k ↦ by
    obtain ⟨G', hc', hQ'⟩ := hLiftedFamilyCompatibility _ (hΦ₁ ▸ Φ'.approx_projective_pairing_bound_map T₀.src.one σ.E.i
      (hk _ fun n ↦ (Φ n).approx_projective_pairing_bound_map generatedSystem.one j (hApproximationCompatible n k)))
    obtain ⟨G, hd', hP'⟩ := hExtensionCompatibility G' hQ'
    have hTransportedIdentity := ((((hd k).trans (embedding_relates_mapped_realization E.i _)).trans ((embedding_relates_mapped_realization σ.E'.i _).congr ⟨rfl, rfl⟩
      (σ.eqv_box_of_is_box _))).trans hc').trans hd'
    exact ⟨G, hTransportedIdentity, hP', by rw [hd'.1, hc'.1, reindex_realization_vector_basis, succ_index_embedding_apply],
      ((star_norm_reindex_eq T.src.one _ succIndexEmbedding).symm.le.trans (star_norm_le_of_reduction T.src.one hc')).trans
        (star_norm_le_of_reduction shiftExtensionSystem.one hd')⟩
  choose 𝒢' hConfigurationTransport hcomp hi₀ using step
  have hP0 : P.f 0 = d'.actOnFiltration2 (Q.F (e p 0)) := hP _ (digit_basis_vector_ne_zero 0)
  refine ⟨O', _, 𝒢', P, hConfigurationTransport, hcomp, is_projective_step_of_norm_and_dist O'.one (hcomp i₀)
    (x := ((((generatedFamily i₀).mapAlongEmbedding j).mapAlongEmbedding E.i).mapAlongEmbedding σ.E.i).S ^ 2)
    (pow_le_pow_left₀ (radial_norm_nonneg _) (hi₀ i₀).2 2) ?_ ?_⟩
  · have hLineImageFormula := fun s ↦ hP _ (projective_vector_ne_zero s)
    have hR := projective_line_norm_le_reduction shiftExtensionSystem.one d'.toRankPreservingSubspaceMorphism fun s ↦ Q.F (projectiveDigitVector s)
    change _ ≤ primeFieldSectionNorm (fun s ↦ P.F (projectiveDigitVector s)) ^ 2
    rw [funext hLineImageFormula, hP0, actOnFiltration2,
      rank_morphism_filtration_norm]
    exact hs.trans (pow_le_pow_left₀ (radial_norm_nonneg _) hR 2)
  · rw [(hi₀ i₀).1, hP0, actOnFiltration2,
      actOnFiltration2, ← rank_morphism_map_smul, ← hdist]
    exact pow_le_pow_left₀ dist_nonneg (by simpa using (lipschitz_rank_morphism_filtration_map d'.toRankPreservingSubspaceMorphism).dist_le_mul _ _) 2

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.GradedConstraintSystems
open MetricCone CompleteCAT0Space ProjectiveDigitRealization

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
theorem comb_of_push_compat {d : EquivariantRankMorphism a b} {X Y Z : ProjectiveDigitRealization a} {X' Y' Z'} (h : IsRealizationBox X Y Z)
    (hX : d.RelatesRealizations X X') (hY : d.RelatesRealizations Y Y') (integerNodeProjectiveConv : d.RelatesRealizations Z Z') : IsRealizationBox X' Y' Z' := by
  have hc := (hX.compat_of_isDominated hY h.1).1
  have hs := hX.joinVal hY h (is_box_of_box_realization hc)
  exact ⟨hc, integerNodeProjectiveConv.1.trans hs.1.symm, integerNodeProjectiveConv.2.trans hs.2.symm⟩
open EquivariantRankMorphism in
theorem push_preserves_pair_of_neg_inner (d : EquivariantRankMorphism a b) X
    (h : conePairing (d.actOnFiltration2 (X.f 0)) (d.actOnFiltration2 (X.h 0)) = -radialNorm (X.f 0) ^ 2) : d.IsSplitAlongFiltration X :=
  box_eq_zero_of_eq_norm_pairing_le (by rw [actOnFiltration2, actOnFiltration2, rank_morphism_filtration_norm, rank_morphism_filtration_norm, (opposite_box_norm_pairing_dist X.opposite_pairs).1])
    (by rw [h, actOnFiltration2, rank_morphism_filtration_norm])
end Images

inductive ConstraintNode : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance instNonemptyConstraintNode : Nonempty ConstraintNode := ⟨.adj 0⟩
/-- Finite stage of pairwise compatible projective filtration families over an equivariant system. -/
structure CompatStage (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)
  G : ℕ → ProjectiveDigitRealization O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, AreCompatibleRealizations (G i) (G j)
section Snoc
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {G : ℕ → ProjectiveDigitRealization a} {n : ℕ} {W : ProjectiveDigitRealization a}
/-- Extends an indexed sequence of projective families by setting entries above n to W. -/
def snocFamily (G : ℕ → ProjectiveDigitRealization a) (n : ℕ) W i := if i ≤ n then G i else W
theorem snocFamily_of_le {i} (h : i ≤ n) : snocFamily G n W i = G i := ite_eq_left h
theorem snocFamily_succ : snocFamily G n W (n + 1) = W := ite_eq_right (Nat.not_succ_le_self n)
private theorem compat_smul_left {X Y : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X Y) (s : ℝ≥0) : AreCompatibleRealizations (s • X) Y := by
  simpa only [digit_realization_one_smul] using h.smul s 1
end Snoc
theorem exists_from_compatible_truncations (S : ∀ n, CompatStage K p n) (d : ∀ n, EquivariantRankMorphism (S n).O.a (S (n + 1)).O.a)
    (modelTransfer : ∀ n, ∀ i ≤ n, (d n).RelatesRealizations ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (l : ∀ n, EquivariantRankMorphism (S n).O.a Ω.a) (Y : ℕ → ProjectiveDigitRealization Ω.a),
      ∀ n, ∀ i ≤ n, (l n).RelatesRealizations ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, hl, hip⟩ := degree_comparison_of_maximality (fun n ↦ (S n).O) d
  have up : ∀ i n, i ≤ n → radialNorm (((S n).G i).f 0) = radialNorm (((S i).G i).f 0) ∧
      (l n).actOnFiltration2 (((S n).G i).f 0) = (l i).actOnFiltration2 (((S i).G i).f 0) ∧
      (l n).actOnFiltration2 (((S n).G i).h 0) = (l i).actOnFiltration2 (((S i).G i).h 0) := fun i n h ↦ by
    induction n, h using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl⟩
    | succ n h ih => rwa [(modelTransfer n i h).1, (modelTransfer n i h).2, hl, hl, EquivariantRankMorphism.actOnFiltration2, rank_morphism_filtration_norm]
  have keep := fun i ↦ push_preserves_pair_of_neg_inner _ _ <|
    hip i (fun m ↦ ((S m).G i).f 0) (fun m ↦ ((S m).G i).h 0) _ fun m hm ↦ ⟨(modelTransfer m i hm).1,
      (modelTransfer m i hm).2, (opposite_box_norm_pairing_dist ((S m).G i).opposite_pairs).2.1.trans (by rw [(up i m hm).1])⟩
  exact ⟨Ω, l, fun i ↦ ((S i).G i).map (l i) (keep i),
    fun n i h ↦ ⟨(up i n h).2.1.symm, (up i n h).2.2.symm⟩⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
/-- Predicate asserting that step n+1 of a sequence fulfills a combination or adjoint task. -/
def SatisfiesTask {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} (G : ℕ → ProjectiveDigitRealization a) (n : ℕ) : ConstraintNode → Prop
  | .comb i j s t => i ≤ n → j ≤ n → IsRealizationBox ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → HasSharpStarComparison (G i) (G (n + 1))
private theorem exists_next_stage_of_compat_witness {n} (S : CompatStage K p n) W (hW : ∀ i ≤ n, AreCompatibleRealizations (S.G i) W)
    t (h : SatisfiesTask (snocFamily S.G n W) n t) : ∃ (T : CompatStage K p (n + 1)) (d : EquivariantRankMorphism S.O.a T.O.a),
      (∀ i ≤ n, d.RelatesRealizations (S.G i) (T.G i)) ∧ SatisfiesTask T.G n t :=
  ⟨⟨S.O, snocFamily S.G n W, fun i _ j _ ↦ by
    unfold snocFamily
    split_ifs with hi hj hj
    exacts [S.compat i hi j hj, hW i hi, (hW j hj).symm, W.realizations_compatible_self]⟩, (EquivariantRankEmbedding.reductionChain_refl _).inducedRankedMorphism,
    fun i hi ↦ by dsimp only; rw [snocFamily_of_le hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
open Nat in
theorem CompatStage.add_degree_step {n} (S : CompatStage K p n) t : ∃ (T : CompatStage K p (n + 1)) (d : EquivariantRankMorphism S.O.a T.O.a),
    (∀ i ≤ n, d.RelatesRealizations (S.G i) (T.G i)) ∧ SatisfiesTask T.G n t := by
  have triv := exists_next_stage_of_compat_witness S (S.G 0) (fun k hk ↦ S.compat k hk 0 n.zero_le) t
  cases t with
  | comb i j s t =>
    by_cases hij : i ≤ n ∧ j ≤ n
    · have hc := (S.compat i hij.1 j hij.2).smul (s : ℝ≥0) (t : ℝ≥0)
      refine exists_next_stage_of_compat_witness S (box _ _ hc) (fun k hk ↦ ?_) _ fun _ _ ↦ ?_
      · exact ((is_box_of_box_realization hc).compat_of_isDominated (compat_smul_left (S.compat i hij.1 k hk) _)
          (compat_smul_left (S.compat j hij.2 k hk) _)).symm
      · rw [snocFamily_succ, snocFamily_of_le hij.1, snocFamily_of_le hij.2]
        exact is_box_of_box_realization hc
    · exact triv fun hi hj ↦ (hij ⟨hi, hj⟩).elim
  | adj i =>
    by_cases hi : i ≤ n
    · obtain ⟨O', d, G', P, hd, hP, hStageCompat⟩ := projectiveExtension S.O (fun k : Fin (n + 1) ↦ S.G k) (fun k l ↦
        S.compat k (le_of_lt_succ k.2) l (le_of_lt_succ l.2)) ⟨i, lt_succ_of_le hi⟩
      refine ⟨⟨O', fun k ↦ if hk : k < n + 1 then G' ⟨k, hk⟩ else P, fun k _ l _ ↦ ?_⟩, d,
        fun k hk ↦ ?_, fun _ ↦ ?_⟩
      · split_ifs with hk hl hl
        exacts [((hd ⟨k, hk⟩).compat_of_isDominated (hd ⟨l, hl⟩)
          (S.compat k (le_of_lt_succ hk) l (le_of_lt_succ hl))).1, hP ⟨k, hk⟩,
          (hP ⟨l, hl⟩).symm, P.realizations_compatible_self]
      · dsimp only
        rw [dite_eq_left (lt_succ_of_le hk)]
        exact hd ⟨k, lt_succ_of_le hk⟩
      · dsimp only
        rw [dite_eq_left (lt_succ_of_le hi), dite_eq_right (lt_irrefl _)]
        exact hStageCompat
    · exact triv fun h ↦ (hi h).elim

theorem SatisfiesTask.preserves_extremality {n} {S : CompatStage K p (n + 1)} {t} (h : SatisfiesTask S.G n t)
    {Ω : EquivariantRankedObject K (finitaryDigitAutomorphisms p)} {l : EquivariantRankMorphism S.O.a Ω.a} {Y : ℕ → ProjectiveDigitRealization Ω.a}
    (hl : ∀ i ≤ n + 1, l.RelatesRealizations (S.G i) (Y i)) : SatisfiesTask Y n t := by
  cases t
  exacts [fun a b ↦ comb_of_push_compat (h a b) ((hl _ a.step).smul _) ((hl _ b.step).smul _)
    (hl _ le_rfl), fun a ↦ (h a).preserves_extremality S.O.one (hl _ a.step) (hl _ le_rfl)]

end Shukta.DigitFiltrations.GradedConstraintSystems
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ProjectiveDigitRealization
private theorem dense_range_nnrat_cast : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab ↦ ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast a.2.trans haq.le
  refine ⟨_, ⟨⟨q, hq⟩, rfl⟩, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe] <;>
    simpa using by assumption
section Mono
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} (hM : M.totalValuation = 1) {X Y P P' : ProjectiveDigitRealization a}
include hM
private theorem le_smul_of_adjoint_scale_eq {l l' c c' : ℝ≥0} (h : HasSharpStarComparison (l • X) P) (h' : HasSharpStarComparison (l' • X) P')
    (hc : AreCompatibleRealizations P P') (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have up := (h.le hM).2.smul c
  have down := (h'.le hM).1.smul c'
  rw [digit_realization_smul_smul, digit_realization_smul_smul, mul_assoc c, e, ← digit_realization_smul_smul] at up
  exact up.trans down (hc.smul c c')
/-- Sandwiches adjoint projective families under a scale ratio bounded by the prime p. -/
private theorem adjoint_scale_order_sandwich {l l' : ℝ≥0} (h : HasSharpStarComparison (l • X) P) (h' : HasSharpStarComparison (l' • X) P')
    (hc : AreCompatibleRealizations P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : ProjectiveDigitRealization a, IsRealizationBox ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧
      HasSharpStarComparison Y Q ∧ AreCompatibleRealizations P Q ∧ AreCompatibleRealizations P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hl' := (h0.trans h₁).ne'
  have hPrimeScaledLevelCondition := mul_ne_zero hp h0.ne'
  have lift : ∀ {Q : ProjectiveDigitRealization a}, AreCompatibleRealizations P Q → AreCompatibleRealizations ((p : ℝ≥0) • P) Q := fun hQ ↦ by
    simpa only [digit_realization_one_smul] using hQ.smul p 1
  refine ⟨le_of_scaled_le_of_one_lt_prime_mul hM h'.conv_triple_eq_self h.conv_triple_eq_self hc sat (θ := l' / (p * l)) ?_ ?_, ?_⟩
  · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
  · simpa only [digit_realization_one_smul] using le_smul_of_adjoint_scale_eq hM h h' hc (c := l' / (p * l)) (c' := 1)
      (by rw [one_mul, div_mul_cancel₀ _ hPrimeScaledLevelCondition])
  refine le_of_scaled_le_of_one_lt_prime_mul hM ((is_sharp_star_prime_smul_iff hM).2 h.conv_triple_eq_self) h'.conv_triple_eq_self (lift hc).symm (θ := l / l') ?_ ?_ ?_
  · intro s t
    obtain ⟨Y, Q, hY, hQ, hPQ, hP'Q⟩ := sat (t * p) s
    refine ⟨Y, Q, ?_, hQ, hP'Q, lift hPQ⟩
    rw [digit_realization_smul_smul]
    simpa using hY.symm
  · rwa [← mul_div_assoc, one_lt_div (h0.trans h₁)]
  · exact le_smul_of_adjoint_scale_eq hM h' h hc.symm (by field_simp)
end Mono
open GradedConstraintSystems
/-- Constructs an extension carrying a complete valuation table over the pushed projective family. -/
theorem exists_extension_valuation_table (O : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (X : ProjectiveDigitRealization O.a) :
    ∃ (O' : EquivariantRankedObject K (finitaryDigitAutomorphisms p)) (d : EquivariantRankMorphism O.a O'.a) (X' : ProjectiveDigitRealization O'.a),
      d.RelatesRealizations X X' ∧ Nonempty (ProfileRepresentation X') := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ConstraintNode
  choose T e modelTransfer done using fun n (S : CompatStage K p n) ↦ S.add_degree_step (f n.unpair.1)
  let S : ∀ n, CompatStage K p n := fun n ↦ Nat.rec ⟨O, fun _ ↦ X, fun _ _ _ _ ↦ X.realizations_compatible_self⟩ T n
  obtain ⟨Ω, l, Y, h⟩ := exists_from_compatible_truncations S (fun n ↦ e n (S n)) fun n ↦ modelTransfer n (S n)
  have hY i j : AreCompatibleRealizations (Y i) (Y j) := by
    have a : i ≤ i + j := le_self_add
    exact ((h _ i a).compat_of_isDominated (h _ j le_add_self) ((S _).compat i a j le_add_self)).1
  have hE t m : ∃ n ≥ m, SatisfiesTask Y n t := by
    obtain ⟨k, rfl⟩ := hf t
    exact ⟨_, Nat.right_le_pair k m, by simpa using (done (k.pair m) _).preserves_extremality (h (k.pair m + 1))⟩
  have hs i j (s t : ℚ≥0) : ∃ k, IsRealizationBox ((s : ℝ≥0) • Y i) ((t : ℝ≥0) • Y j) (Y k) := by
    obtain ⟨n, hn, h⟩ := hE (.comb i j s t) (i + j)
    exact ⟨n + 1, h (by omega) (by omega)⟩
  have hP i : ∃ k, HasSharpStarComparison (Y i) (Y k) := by
    obtain ⟨n, hn, h⟩ := hE (.adj i) i
    exact ⟨n + 1, h hn⟩
  have pick l : ∃ k, ∀ q : ℚ≥0, (q : ℝ≥0) = l → HasSharpStarComparison (l • Y 0) (Y k) := by
    by_cases hl : ∃ q : ℚ≥0, (q : ℝ≥0) = l
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hsum⟩ := hs 0 0 q 0
      obtain ⟨P, hW⟩ := hP W
      have e := is_box_of_scaled_copies (Y 0) q 0
      rw [add_zero] at e
      simp only [NNRat.cast_zero] at hsum
      have e' : ProjectiveDigitRealization.Eqv (Y W) _ := ⟨hsum.2.1.trans e.2.1.symm, hsum.2.2.trans e.2.2.symm⟩
      exact ⟨P, fun _ _ ↦ ⟨hW.compat.congr e' ⟨rfl, rfl⟩, hW.conv_triple_eq_self, by
        rw [← e'.S Ω.one, hW.eq, scaledMidpointDistance, scaledMidpointDistance, e'.projectivePointFiltration]⟩⟩
    · exact ⟨0, fun q hq ↦ (hl ⟨q, hq⟩).elim⟩
  choose P hP' using pick
  have hstep : ∀ l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0), HasSharpStarComparison (l • Y 0) (Y (P l)) := by
    rintro _ ⟨q, rfl⟩
    exact hP' _ q rfl
  refine ⟨Ω, l 0, Y 0, h 0 0 le_rfl, (⟨_, dense_range_nnrat_cast, fun l ↦ Y (P l), hstep, fun _ _ ↦ hY _ _, fun _ _ _ _ ↦ hY _ _,
    fun l hl l' hl' ↦ adjoint_scale_order_sandwich Ω.one (hstep l hl) (hstep l' hl') (hY _ _) fun s t ↦ ?_⟩ : DenseProjectiveStepFamily (Y 0)).profile_representation Ω.one⟩
  obtain ⟨W, hsum⟩ := hs (P l) (P l') s t
  obtain ⟨Q, hQ⟩ := hP W
  exact ⟨_, _, hsum, hQ, hY _ _, hY _ _⟩
open ProjectiveFiltrationSplitting EquivariantFiltrationGeometry
open ApproximationReductions ApproximateProjectiveFiltration ProjectivePlaneEnergy in
/-- Constructs an extension carrying primal and dual zero-error filtrations satisfying a pairing inequality. -/
theorem exists_ext_dual_sig_comparison (S : EquivariantRankArrow K (finitaryDigitAutomorphisms p)) {X X'}
    (hX : S.d.RelatesRealizations X X')
    (z : S.tgt.M.F) (hz : ValuedFiltration.IsSplitAlongFiltration X'.V X'.V' z) :
    ∃ (T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)) (E : Ext S T) (Φ : ApproximateProjectiveFiltration (X.mapAlongEmbedding E.i) 0) (Ψ : ApproximateProjectiveFiltration (X.mapAlongEmbedding E.i).dual_isDominated 0),
      Φ.IsDiscriminantCoprimePrime E.i ∧ conePairing (T.d.actOnFiltration2 (T.src.a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.sig)) (E.i'.actOnFiltration2 z) ≤
        conePairing (T.d.actOnFiltration2 Φ.sig) (E.i'.actOnFiltration2 z) := by
  have key (ε : ℝ) (hε : 0 < ε) : ∃ (Φ : ApproximateProjectiveFiltration X ε) (Ψ : ApproximateProjectiveFiltration X.dual_isDominated ε), (∀ Z, Φ.HasApproximatePairingLowerBound ε Z) ∧
      (∀ Y, Φ.ConstraintTerm ε Y) ∧ conePairing (S.d.actOnFiltration2 (S.src.a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.sig)) z - ε ≤ conePairing (S.d.actOnFiltration2 Φ.sig) z := by
    have hf i : S.d.toRankPreservingSubspaceMorphism.actOnFiltration2 (X.f i) = X'.f i := (hX.F (digit_basis_vector_ne_zero i)).symm
    have hh i : S.d.toRankPreservingSubspaceMorphism.actOnFiltration2 (X.h i) = X'.h i := (hX.H (coordinate_covector_is_finite i)).symm
    obtain ⟨h₁, h₂⟩ : S.d.actOnFiltration2 X.V = X'.V ∧ S.d.actOnFiltration2 X.V' = X'.V' := by
      refine ⟨(map_box_eq_of_pairing_le _ ?_).trans ?_, (map_box_eq_of_pairing_le _ ?_).trans ?_⟩ <;>
        simp only [hf, hh, X.basis_vector_pairing_zero, X'.basis_vector_pairing_zero, X.basis_dual_pairing_zero, X'.basis_dual_pairing_zero, le_refl] <;> rfl
    have ho := X'.plane_filtrations_are_opposite
    rw [← h₁, ← h₂] at hz ho
    obtain ⟨cutoffThreshold, off⟩ := exists_shifts_pairing_comparison S.src.one (first_two_pairs_compatible X) (is_opposite_basis_filtrations X 1).symm _ (projective_line_compatible_span_pair X) (0 : K)
      S.d.toRankPreservingSubspaceMorphism ho z hz hε
    obtain ⟨j₁, truncationThreshold, integrable_point_from_shifted_base⟩ := exists_approx_proj_functional S.src.one X hε
    obtain ⟨j₂, dualRadiusThreshold, integrable_shifted_point_from_base⟩ := exists_approx_proj_functional S.src.one X.dual_isDominated hε
    obtain ⟨θ, hθ, θ', hShiftUpper, hle⟩ := off (max cutoffThreshold (max truncationThreshold dualRadiusThreshold)) (le_max_left ..) (max j₁ j₂)
    obtain ⟨Φ, hΦ, pos, var, -⟩ := integrable_point_from_shifted_base _ (le_max_left ..) _ (le_max_of_le_right (le_max_left ..)) θ
      hθ
    obtain ⟨Ψ, hΨ, -⟩ := integrable_shifted_point_from_base _ (le_max_right ..) _ (le_max_of_le_right (le_max_right ..)) θ' hShiftUpper
    refine ⟨Φ, Ψ, fun Z w ↦ (sub_le_sub_left (mul_le_mul_of_nonneg_right hε.le (radial_norm_nonneg Z)) _).trans (pos Z w), var, ?_⟩
    rw [sig, sig, H₀, H₀, hΦ, hΨ, proj_functional_box_V_eq S.src.one X, act_swap_proj_functional_box_eq S.src.one X (is_opposite_basis_filtrations X 1).symm]
    exact hle
  choose Φ Ψ pos var le using fun n : ℕ ↦ key _ (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_ultralimit_extension (hyperfilter ℕ) S
  obtain ⟨Φ', -, ⟨hLimitFilt, hΦ⟩, -, hpos, hVarBound⟩ := exists_limit_of_valuation_cauchy E tendsto_inv_succ_hyperfilter Φ
  obtain ⟨auxiliaryApproximation, -, ⟨hDualLimitFilt, hΨ⟩, -⟩ := exists_limit_of_valuation_cauchy (E.transportData (matrixDefectLogSum p)) tendsto_inv_succ_hyperfilter Ψ
  refine ⟨T, E.toExt, Φ', ?_⟩
  rw [← map_embedding_dual_realization]
  refine ⟨auxiliaryApproximation, ⟨fun Z ↦ hpos Z (pos · Z), fun Y ↦ hVarBound Y (var · Y)⟩, ?_⟩
  have rowPolynomialPreimage : CAT0SegmentEquality (hyperfilter ℕ) fun n ↦ S.src.a.actOnFiltration2 (finitaryBasisSwap p 0 1) (Ψ n).sig :=
    hDualLimitFilt.tight_of_eventually_eq_slope_measure fun n ↦ RankedSubspaceSystem.map_filtration_slope_measure _ _ _
  have lim : ∀ {x : ℕ → S.src.M.F}, CAT0SegmentEquality (hyperfilter ℕ) x →
      Tendsto (fun n ↦ conePairing (S.d.actOnFiltration2 (x n)) z) (hyperfilter ℕ)
        (𝓝 (conePairing (T.d.actOnFiltration2 (E.U.lim x)) (E.i'.actOnFiltration2 z))) :=
    fun hx ↦ by
      rw [E.reduction_comm_ultralimit hx, E.target_embedding_eq_ultralimit]
      exact E.U'.ultralimit_extensionality (fun _ ↦ S.tgt.one) (hx.tight_of_eventually_eq_slope_measure fun n ↦ rank_morphism_filtration_distribution _ _) (CAT0SegmentEquality.const z)
  have L := (lim rowPolynomialPreimage).sub tendsto_inv_succ_hyperfilter
  rw [sub_zero, ← E.action_ultraproduct_filtration _ hDualLimitFilt] at L
  erw [hΦ, hΨ]
  exact le_of_tendsto_of_tendsto' L (lim hLimitFilt) le
namespace ProjectiveFiltrationModel
variable (σ : ProjectiveFiltrationModel K p)
/-- The squared energy of any valuation table entry equals its weight functional on the table measure. -/
theorem valuation_table_energy_sq_eq {Y γ} (h : σ.HasValuationTableEntry Y γ) : Y.S ^ 2 = γ.profileRoundingEnergy σ.B.m := by
  choose Φ _ _ pairCompatibility _ using fun n : ℕ ↦ exists_primal_dual_approx_of_family σ.S.src.one ![Y, σ.X]
    (by simp [Fin.forall_fin_two, h.compat, h.compat.symm, realizations_compatible_self]) 0 (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_ultralimit_extension (hyperfilter ℕ) σ.S
  obtain ⟨Φ', -, -, hK, -⟩ := ApproximateProjectiveFiltration.exists_limit_of_valuation_cauchy E tendsto_inv_succ_hyperfilter Φ
  have sq := (σ.push E.toExt).energy_sq_eq_weight_integral (h.push E.toExt) Φ' (hK σ.X (pairCompatibility · 1) 2 le_rfl)
  rwa [star_norm_embedding_eq σ.S.src.one, ProfileRepresentation.mapped_profile_measure] at sq
open BoundedMeasurableProfile ProfileRepresentation in
/-- Forces the pushed split component to equal the table pair element from a dual pairing inequality. -/
private theorem push_split_eq_table_pair_of_dual_le {l} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : ApproximateProjectiveFiltration (l • σ.X) 0)
    (Ψ : ApproximateProjectiveFiltration (l • σ.dual_isDominated.X) 0)
    (h : conePairing (σ.S.d.actOnFiltration2 (σ.S.src.a.actOnFiltration2 (finitaryBasisSwap p 0 1) Ψ.sig))
        (σ.B.realizeFiltration (const l).roundingShortfall (const l).roundingExcess 0) ≤
      conePairing (σ.S.d.actOnFiltration2 Φ.sig) (σ.B.realizeFiltration (const l).roundingShortfall (const l).roundingExcess 0)) :
    σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage = σ.B.realizeFiltration (const l).roundingShortfall (const l).roundingExcess 0 := by
  obtain ⟨n1, -, -, hSigSplitEq, hSplitOrth⟩ := σ.exact_split_of_norm_sq_eq hl Φ
  obtain ⟨-, -, -, hDualSigSplitEq, hDualSplitOrth⟩ := σ.dual_isDominated.exact_split_of_norm_sq_eq (by simpa using hl) Ψ
  set γ := const (p := p) l
  have approx_tensor_pow := isTableOrthogonal_table_pair_of_ne σ.B γ.roundingShortfall γ.roundingExcess zero_ne_one
  have hDualPairEq : σ.dual_isDominated.B.realizeFiltration γ.roundingExcess γ.roundingShortfall 1 = σ.B.realizeFiltration γ.roundingShortfall γ.roundingExcess 1 := by
    simp only [ProfileRepresentation.realizeFiltration, dual_profile_apply, dual_realization_vector_basis, dual_realization_dual_basis]
    exact cone_box_comm _ _
  have e1 := (σ.B.mixed_profile_coords_are_opposite γ.roundingExcess γ.roundingShortfall 1).pairing_sum_le_pairing_box (IsTableOrthogonal.realizeFiltration (fun δ ↦ hSplitOrth δ 1 le_rfl) _ _).1
    (approx_tensor_pow.realizeFiltration _ _).1
  rw [← hSigSplitEq, (approx_tensor_pow.realizeFiltration _ _).2, add_zero] at e1
  rw [EquivariantRankMorphism.filtration_map_commutes_with_action] at h
  change conePairing (σ.S.tgt.a.actOnFiltration2 _ (σ.dual_isDominated.S.d.actOnFiltration2 Ψ.sig)) _ ≤ _ at h
  rw [hDualSigSplitEq, hDualPairEq, group_act_box, act_shift_table_pair_one_eq_zero] at h
  refine eq_of_norm_sq_sum_le_pairing (le_of_eq ?_) ?_
  · rw [EquivariantRankMorphism.actOnFiltration2, rank_morphism_filtration_norm, n1, σ.valuation_table_energy_sq_eq (σ.hasValuationTableEntry_const_smul l), ← σ.B.norm_sq_mixed_rounding_coords σ.S.tgt.one γ 0,
      norm_sq_mixed_coords_eq_integral, norm_sq_mixed_coords_eq_integral]
    congr 1
    ext
    ring
  · rw [cone_pairing_comm, ← e1, cone_pairing_comm]
    refine le_trans ?_ h
    rw [cone_pairing_comm]
    refine le_trans (le_of_eq ?_) (pairing_sum_le_pairing_box _ _ _)
    rw [cone_pairing_self, ← sub_eq_iff_eq_add, sub_self, eq_comm, ← act_shift_table_pair_one_eq_zero, inner_group_act_eq, cone_pairing_comm, ← hDualPairEq]
    exact (IsTableOrthogonal.realizeFiltration (B := σ.dual_isDominated.B) (fun δ ↦ hDualSplitOrth δ 1 le_rfl) _ _).2
open ProfileRepresentation BoundedMeasurableProfile in
/-- Constructs an extension with a zero-error filtration whose pushed split equals the table pair element. -/
theorem exists_ext_exact_split_witness {l} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)) (E : Ext σ.S T) (Φ : ApproximateProjectiveFiltration ((l • σ.X).mapAlongEmbedding E.i) 0), Φ.IsDiscriminantCoprimePrime E.i ∧
      T.d.actOnFiltration2 Φ.adjustedBasisAverage = (σ.push E).B.realizeFiltration (const l).roundingShortfall (const l).roundingExcess 0 := by
  set γ := const (p := p) l
  have hc := fun δ ↦ (σ.B.compat_of_isDominated δ γ).congr ⟨rfl, rfl⟩ (σ.B.profile_image_const_eqv_smul l)
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := exists_ext_dual_sig_comparison σ.S (σ.modelTransfer.smul l) (σ.B.realizeFiltration γ.roundingShortfall γ.roundingExcess 0)
    ((l • σ.X').plane_filtrations_are_opposite.is_split_along_box
      (by simpa [projectiveDigitVector, f] using ((hc γ.roundingShortfall).plane_parallel_set_contains_point_data (0 : ZMod p)).2.1)
      ((hc γ.roundingExcess).plane_parallel_set_contains_point_data OnePoint.infty).2.2)
  obtain ⟨Φ₁, s₁, b₁⟩ := exists_approx_filt_eq_sig_of_eq (map_embedding_smul E.i l σ.X) Φ
  obtain ⟨Ψ₁, s₂, -⟩ :=
    exists_approx_filt_eq_sig_of_eq ((congrArg ProjectiveDigitRealization.dual_isDominated (map_embedding_smul E.i l σ.X)).trans (dual_realization_smul l _)) Ψ
  have realizeFiltration : (σ.push E).B.realizeFiltration γ.roundingShortfall γ.roundingExcess 0 = E.i'.actOnFiltration2 (σ.B.realizeFiltration γ.roundingShortfall γ.roundingExcess 0) := by
    rw [ProfileRepresentation.realizeFiltration, ProfileRepresentation.realizeFiltration, profile_map_apply, profile_map_apply]
    exact (map_filtration_convolution _ _ _ _).symm
  refine ⟨T, E, Φ, good, ?_⟩
  rw [← b₁]
  exact (σ.push E).push_split_eq_table_pair_of_dual_le (by simpa using hl) Φ₁ Ψ₁ (by rwa [s₁, s₂, realizeFiltration])
/-- Every dominated projective family is compatible with an admissible zero-error projective filtration. -/
theorem dominated_compat_of_zero_proj_filt {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) {G γ} (h : σ.HasValuationTableEntry G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) {N : RankedSubspaceSystem.{0} K} {a' : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} (i : EquivariantRankEmbedding σ.S.src.a a')
    (Φ : ApproximateProjectiveFiltration ((l • σ.X).mapAlongEmbedding i) 0) (hΦ : Φ.IsDiscriminantCoprimePrime i) :
    Φ.IsParallelCompatible (G.mapAlongEmbedding i) 0 := by
  have hN := (ambient_rank_eq_of_rank_morphism i.inducedRankedMorphism.toRankPreservingSubspaceMorphism).trans σ.S.src.one
  have hc :=
    (map_embedding_compatible_iff i).2 (by simpa only [digit_realization_one_smul] using h.compat.symm.smul 1 l)
  have := σ.B.fin
  have c0 : 2 * ((p : ℝ) + 1) * integratedDegreeDefect ((G.mapAlongEmbedding i).f 0) ((G.mapAlongEmbedding i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_sublinear_upper_bound (D := 4 * ((p + 1) * radialNorm ((G.mapAlongEmbedding i).f 0)) ^ 2)
      (tendsto_integral_rounding_second_diff σ.B.m σ.B.supp hl γ) ?_
    obtain ⟨R, hR⟩ := ProfilePairingBounds.profileQuantile_bounded_on_Ioc γ
    filter_upwards [nhdsWithin_le_nhds
      (((show Continuous fun ε : ℝ≥0 ↦ ε * (C + R) by fun_prop).tendsto' 0 0 (zero_mul _)).eventually
        (gt_mem_nhds hl.1))] with ε hε
    have v := σ.hasValuationTableEntry_const_smul l
    have hX := v.compat.symm
    have hG' : AreCompatibleRealizations (ε • G) σ.X := by simpa only [digit_realization_one_smul] using h.compat.symm.smul ε 1
    have hc' := h.compat.smul l ε
    have cG : σ.S.d.RelatesRealizations (ε • G) (σ.B.filtrationEntropyProfile (γ.smul ε)) := by
      have e := σ.B.smul ε γ (γ.smul ε) fun _ ↦ rfl
      exact (h.modelTransfer.smul ε).congr ⟨rfl, rfl⟩ ⟨e.1.symm, e.2.symm⟩
    have hEpsScaleLe := (mul_le_mul_of_nonneg_left le_self_add zero_le').trans hε.le
    obtain ⟨Y₂, s₂⟩ := (hG.smul ε).trans (by rw [digit_realization_smul_smul]; exact scaled_realization_le_of_le σ.X hEpsScaleLe) hc'.symm
    have s₁ := is_box_of_box_realization hc'
    have h₁ : σ.HasValuationTableEntry _ ((BoundedMeasurableProfile.const l).add (γ.smul ε)) :=
      ⟨(s₁.compat_of_isDominated hX hG').symm, v.modelTransfer.joinVal cG s₁ (σ.B.add _ _ _ fun _ ↦ rfl)⟩
    have h₂ : σ.HasValuationTableEntry Y₂ ((BoundedMeasurableProfile.const l).subNonnegativeProfile (γ.smul ε)) :=
      ⟨(s₂.compatible_complement_of_box hG' hX).symm, cG.box_complement_eq v.modelTransfer s₂
        (σ.B.is_profile_sum_of_eq_add_on fun μ hμ ↦ (add_tsub_cancel_of_le ((mul_le_mul_of_nonneg_left ((hR μ hμ).trans le_add_self) zero_le').trans hε.le)).symm)⟩
    have b := second_diff_energy_le_defect hN (push_comb_relation s₁ i) (push_comb_relation s₂ i) (hΦ.2 _) (hΦ.2 Y₂)
    rw [star_norm_embedding_eq σ.S.src.one, star_norm_embedding_eq σ.S.src.one, star_norm_embedding_eq σ.S.src.one, σ.valuation_table_energy_sq_eq h₁, σ.valuation_table_energy_sq_eq h₂,
      σ.valuation_table_energy_sq_eq v, map_embedding_smul i ε G, integratedDegreeDefect, f, ProjectiveDigitRealization.h, smul_realization_vector_apply, smul_realization_covector_apply,
      cone_pairing_smul_right, cone_pairing_smul_right, radial_norm_smul] at b
    rw [integratedDegreeDefect, f, ProjectiveDigitRealization.h]
    nlinarith [b]
  have zero := nonpos_of_mul_nonpos_right c0 (by positivity)
  have h2 := orth_level_two_H0_of_compat hc (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2))
  have hV := span_pair_compatible_of_two_coords hc (by rw [(push_proj_family_V_V_prime G i).1]; exact hΦ.1 G.V)
    (by rw [(push_proj_family_V_V_prime G i).2]; exact hΦ.1 G.V')
  have o := is_opposite_basis_filtrations (G.mapAlongEmbedding i) 0
  have h1 :=
    orth_level_one_of_zero_and_V ((o.is_split_along_iff_pairing_sum_zero _).2 (le_antisymm (o.pairing_opposite_add_nonpos _) (by rw [integratedDegreeDefect] at zero; linarith))) hV
  intro j hj
  interval_cases j
  · exact zero
  · exact pairing_defect_nonpos_of_orth h1
  · exact pairing_defect_nonpos_of_orth h2
end ProjectiveFiltrationModel

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.LiftedLineExtension
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open ProjectiveDigitRealization
theorem equivariant_hom_ext_app {G : Type} [Group G] {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction G M} {b : SubspaceSystemAction G N}
    {i j : EquivariantRankEmbedding a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨⟨f, _, _⟩, _, _⟩ := i
  obtain ⟨⟨g, _, _⟩, _, _⟩ := j
  obtain rfl : @f = @g := by
    funext ι _
    exact BoundedLatticeHom.ext (h ι)
  rfl
/-- Produces a dense sequence of nonnegative scales admissible for a finite measure. -/
theorem exists_dense_admissible_scales (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, IsRegularRoundingLevel p m (l n) := by
  obtain ⟨t, scalarExtensionGaloisAction, htc, htd⟩ := (dense_biInter_of_isOpen (fun _ _ ↦ isOpen_compl_singleton)
    (countable_nonregular_rounding_levels (p := p) m) fun x _ ↦ dense_compl_singleton x).exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := htc.exists_eq_range htd.nonempty
  exact ⟨l, htd, fun n ↦ not_not.1 fun h ↦ Set.mem_iInter₂.1 (scalarExtensionGaloisAction ⟨n, rfl⟩) _ h rfl⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
/-- Lifts the adjoint relation from valuation table entries back to compatible projective families. -/
theorem adjoint_of_table_adjoint {σ : ProjectiveFiltrationModel K p} {Y P γ δ} (hY : σ.HasValuationTableEntry Y γ) (hP : σ.HasValuationTableEntry P δ) (hc : AreCompatibleRealizations Y P)
    (hu : P.IsSharpStar) (h : HasSharpStarComparison (σ.B.filtrationEntropyProfile γ) (σ.B.filtrationEntropyProfile δ)) : HasSharpStarComparison Y P := by
  have e := hY.modelTransfer.compat_of_isDominated hP.modelTransfer hc
  have n : ∀ {Z γ}, σ.HasValuationTableEntry Z γ → radialNorm ((σ.B.filtrationEntropyProfile γ).f 0) ^ 2 = radialNorm (Z.f 0) ^ 2 := fun h ↦
    (cone_pairing_self _).symm.trans ((h.modelTransfer.compat_of_isDominated h.modelTransfer (realizations_compatible_self _)).2.trans (cone_pairing_self _))
  have hS := (pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1
    ((σ.valuation_table_energy_sq_eq hY).trans (σ.B.energy_sq_eq_profile_rounding_energy σ.S.tgt.one γ).symm)
  refine ⟨hc, hu, hS.trans (h.eq.trans ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_))⟩
  rw [← scaledMidpointDistance, ← scaledMidpointDistance, scaled_midpoint_dist_sq_eq hc, scaled_midpoint_dist_sq_eq e.1, e.2, n hY, n hP]
structure Over (σ τ : ProjectiveFiltrationModel K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.mapAlongEmbedding E.i
  filtrationEntropyProfile : ∀ γ, τ.B.filtrationEntropyProfile γ = (σ.B.filtrationEntropyProfile γ).mapAlongEmbedding E.i'
theorem over_push_model (σ : ProjectiveFiltrationModel K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.profile_map_apply σ.S.tgt.one E.i'⟩
omit [IsAlgClosed K] in
theorem Over.hasValuationTableEntry_of_over {σ τ : ProjectiveFiltrationModel K p} {E} (h : Over σ τ E) {Y γ} (hY : σ.HasValuationTableEntry Y γ) :
    τ.HasValuationTableEntry (Y.mapAlongEmbedding E.i) γ :=
  ⟨by rw [h.X]; exact (map_embedding_compatible_iff E.i).2 hY.compat, by rw [h.filtrationEntropyProfile]; exact E.preserves_extremality hY.modelTransfer⟩
/-- Constructs a direct limit of a countable tower of projective filtration models. -/
theorem exists_direct_limit_model_chain (s : ℕ → ProjectiveFiltrationModel K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : ProjectiveFiltrationModel K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : ProjectiveDigitRealization (s n).S.src.a), (Y.mapAlongEmbedding (E n).i).mapAlongEmbedding (L (n + 1)).i = Y.mapAlongEmbedding (L n).i := by
  obtain ⟨T, L, hL⟩ := exists_compatible_extension_limit (fun n ↦ (s n).S) E
  have k n : (E n).i.trans (L (n + 1)).i = (L n).i ∧ (E n).i'.trans (L (n + 1)).i' = (L n).i' :=
    ⟨equivariant_hom_ext_app (hL n).1, equivariant_hom_ext_app (hL n).2⟩
  have hX n : (s n).X.mapAlongEmbedding (L n).i = (s 0).X.mapAlongEmbedding (L 0).i ∧
      ∀ γ, ((s n).B.filtrationEntropyProfile γ).mapAlongEmbedding (L n).i' = ((s 0).B.filtrationEntropyProfile γ).mapAlongEmbedding (L 0).i' := by
    induction n with
    | zero => exact ⟨rfl, fun _ ↦ rfl⟩
    | succ n ih =>
      exact ⟨by rw [(h n).X, ← ih.1, ← (k n).1]; rfl,
        fun γ ↦ by rw [(h n).filtrationEntropyProfile, ← ih.2, ← (k n).2]; rfl⟩
  exact ⟨(s 0).push (L 0), L, fun n ↦ ⟨(hX n).1.symm, fun γ ↦
    ((s 0).B.profile_map_apply (s 0).S.tgt.one (L 0).i' γ).trans ((hX n).2 γ).symm⟩,
    fun n Y ↦ congrArg Y.mapAlongEmbedding (k n).1⟩

end Shukta.DigitFiltrations.LiftedLineExtension
end
end
end
end

section
@[expose] public section
open scoped NNReal
namespace Shukta.DigitFiltrations
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
namespace ProjectiveFiltrationModel
variable [IsAlgClosed K] (σ : ProjectiveFiltrationModel K p)
open BoundedMeasurableProfile ConfigurationSpectrum EquivariantEmbeddingLemmas ProjectiveDigitRealization EquivariantFiltrationGeometry LiftedLineExtension ProfileRepresentation EquivariantRankEmbedding
def IsDominatedProjectiveFamily G :=
  ∃ γ, ∃ C : ℝ≥0, σ.HasValuationTableEntry G γ ∧ Le G (C • σ.X)
/-- Shows that the base projective system σ.X satisfies the dominated-system predicate σ.IsDominatedProjectiveFamily. -/
theorem isDominated_self : σ.IsDominatedProjectiveFamily σ.X :=
  have h := digit_realization_one_smul σ.X
  ⟨_, 1, h ▸ σ.hasValuationTableEntry_const_smul 1, h.symm ▸ .reductionChain_refl _⟩
variable {σ} in
theorem IsDominatedProjectiveFamily.push {G} (h : σ.IsDominatedProjectiveFamily G) {T} (E : Ext σ.S T) :
    (σ.push E).IsDominatedProjectiveFamily (G.mapAlongEmbedding E.i) :=
  let ⟨_, _, hG, hC⟩ := h
  ⟨_, _, hG.push E, map_embedding_smul E.i _ _ ▸ hC.mapAlongEmbedding E.i⟩
variable {σ} in
theorem IsDominatedProjectiveFamily.dual_isDominated {G} (h : σ.IsDominatedProjectiveFamily G) : σ.dual_isDominated.IsDominatedProjectiveFamily G.dual_isDominated :=
  let ⟨_, C, hG, hC⟩ := h
  ⟨_, C, hG.dual_isDominated, dual_realization_smul C σ.X ▸ hC.dual_isDominated⟩
/-- Produces an extension carrying a group-invariant element u orthogonal to all dominated systems. -/
theorem exists_ext_invariant_element {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : _) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.actOnFiltration2 u = (σ.push E).B.realizeFiltration (const l).roundingExcess (const l).roundingShortfall 0 ∧
      (∀ g, T.src.a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) u = u) ∧ (σ.X.mapAlongEmbedding E.i).IsParallelToDigitBasis 0 u ∧
      (∀ G, σ.IsDominatedProjectiveFamily G → (G.mapAlongEmbedding E.i).IsParallelToDigitBasis 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordinateCovector p 2 v = 0 → IsFiniteNonzeroCovector p ψ → ψ v ≠ 0 → ValuedFiltration.IsSplitElement (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ conePairing (ValuedFiltration.unitStep (E.i.hom.app Unit A)) u := by
  rcases σ.dual_isDominated.exists_ext_exact_split_witness (by simpa using hl) with ⟨T, E, Φ, good, hreal⟩
  have key G (hG : σ.IsDominatedProjectiveFamily G) :=
    let ⟨_, _, hG, hC⟩ := hG.dual_isDominated
    have hc := (map_embedding_compatible_iff E.i).2 (compatible_smul_left hG.compat l)
    have hk := σ.dual_isDominated.dominated_compat_of_zero_proj_filt (by simpa using hl) hG hC E.i Φ good
    And.intro
      (show IsParallelToDigitBasis _ 0 Φ.adjustedBasisAverage from
        (is_opposite_basis_filtrations _ 0).is_split_along_box
          (hk.base_compatible_and_orthogonal_of_exact Φ).1
          ((is_opposite_basis_filtrations _ 0).is_split_along_smul hc.2.1 _))
      (Φ.base_and_residual_compatible_succ hc (hk 2 le_rfl) 0).2
  refine ⟨_, E.transferActionTwist, Φ.adjustedBasisAverage, ?_, fun g ↦ ?_,
    ?_, fun G hG ↦ ?_, fun A hA ↦ ?_⟩
  · simpa [ProfileRepresentation.realizeFiltration, dual_realization_vector_apply, cone_box_comm,
      dual_realization_covector_apply _ (coordinate_covector_is_finite 0)] using! hreal
  · simpa [transpose_reindex_finitary] using
      Φ.shifted_action_fixes_adjusted_average (matrixDefectLogSum p g)
  · convert (key _ σ.isDominated_self).1.symm using 1 <;> exact congrArg E.i.actOnFiltration2 (by simp)
  · convert (key G hG).2.symm using 1 <;> exact congrArg E.i.actOnFiltration2 (by simp)
  · erw [← rank_hom_map_const_filtration E.i.hom (E.i.subspaceRank Unit)]
    apply nonneg_inner_split_part_of_orth Φ good <;> intros <;>
      simp (disch := first | assumption | simp [digit_basis_vector_ne_zero]) [inner_embedding_eq,
        cone_pairing_smul_right, dual_realization_vector_apply,
        dual_realization_covector_apply _ (coordinate_covector_is_finite 0), step_orth_F_and_H_of_coord_zero σ.X hA]
/-- Builds an extension carrying a lifted line configuration satisfying the (p ^ 2 + 1) norm-squared inequality and positivity. -/
theorem exists_ext_lifted_lines {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : _) (E : Ext σ.S T) (Q : PrimalDigitRealization T.src.a),
      (∀ v ≠ 0, T.d.actOnFiltration2 (Q.F v) = ((σ.push E).B.filtrationEntropyProfile (const l).roundProfileUp).F v) ∧
      (p ^ 2 + 1) * radialNorm (Q.F (e p 0)) ^ 2 ≤ primeFieldSectionNorm (fun s ↦ Q.F (projectiveDigitVector s)) ^ 2 ∧
      (∀ G, σ.IsDominatedProjectiveFamily G → Q.IsParallelCompatible (G.mapAlongEmbedding E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordinateCovector p 1 v = 0 → IsFiniteNonzeroCovector p ψ → ψ v ≠ 0 → ValuedFiltration.IsSplitElement (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ conePairing (ValuedFiltration.unitStep (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  rcases exists_reindexing_extension succIndexEmbedding σ.S with ⟨_, ⟨S⟩⟩
  rcases (σ.push S.E).exists_ext_invariant_element (by simpa using hl) with ⟨_, E1, u, hbq, hfix, hku, hDomOrthOne, hpu⟩
  let τ := (σ.push S.E).push E1
  rcases τ.exists_ext_exact_split_witness (by simpa [τ] using hl) with ⟨_, E2, Φ, good, hbl⟩
  have hDomFiltCompat G (hG : τ.IsDominatedProjectiveFamily G) :=
    let ⟨_, _, hG, hC⟩ := hG
    And.intro (hG.push E2).compat
      (τ.dominated_compat_of_zero_proj_filt (by simpa [τ] using hl) hG hC E2.i Φ good)
  revert Φ
  rw [map_embedding_smul]
  intro Φ good hbl hDomFiltCompat
  rcases (⟨by simpa [τ] using hl, hbl, by
      simpa [τ, hbq, ProfileRepresentation.realizeFiltration, h, ← embedding_filtration_box] using E2.comm u,
      fun g ↦ by rw [← filtration_map_commutes_with_action, hfix],
      (isometric_hom_preserves_convolution _ _).2 hku⟩ : InvariantSplitWitness (τ.push E2) l Φ (E2.i.actOnFiltration2 u)).exists_ext_lifted_lines with ⟨T, E, Q, hF, hLiftedNormSq, hK, hpos⟩
  let tail := (E1.transportData _).trans ((E2.transportData _).trans E)
  refine ⟨T, S.E'.trans tail, Q, ?_, hLiftedNormSq, ?_, ?_⟩
  · intro v hv
    simpa only [τ, hF v hv, profile_map_apply] using!
      congrArg tail.i'.actOnFiltration2 ((S.target_reindexed_family_equivalent _).F hv).symm
  · intro G hG
    have hg := hG.push S.E
    have eqv := S.eqv_box_of_is_box G
    have h := (hDomFiltCompat _ (hg.push E1)).elim (hK _) ((isometric_hom_preserves_convolution _ _).2 (hDomOrthOne _ hg))
    simp only [PrimalDigitRealization.IsParallelCompatible, IsParallelToDigitBasis] at h ⊢
    convert h using 2 <;> first | exact congrArg tail.i.actOnFiltration2 eqv.1 | exact congrArg tail.i.actOnFiltration2 eqv.2
  · intro A hA
    have hA0 := S.preserves_compatible_subspaces σ.X 1 A hA
    let z := ValuedFiltration.unitStep (S.E'.i.hom.app Unit A)
    let f := fun x ↦ E2.i.actOnFiltration2 (E1.i.actOnFiltration2 x)
    have h v hv h2 := step_orth_F_and_H_of_coord_zero _ hA0 (v := v) hv h2
    have map_zero {x} (hx : conePairing z x = 0) : conePairing (f z) (l • f x) = 0 := by
      simp [f, cone_pairing_smul_right, inner_embedding_eq, hx]
    have h0 := map_zero (h _ (digit_basis_vector_ne_zero 0) (by simp)).2
    rw [coordinate_dual_basis] at h0
    have hz v hv h2 := map_zero (h v hv h2).1
    simpa only [f, z, actOnFiltration2, rank_hom_map_const_filtration] using! hpos _
      (hz _ (digit_basis_vector_ne_zero 0) (by simp)) h0
      (nonneg_inner_H_basis_of_orth Φ good h0 hz zero_ne_one)
      (nonneg_inner_split_part_of_orth Φ good h0 hz)
      (by rw [inner_embedding_eq]; simpa only [z, actOnFiltration2, rank_hom_map_const_filtration] using hpu _ hA0)
/-- Constructs a single-scale extension containing a compatible projective system realizing the constant weight l. -/
theorem exists_ext_scaled_system {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : _) (E : Ext σ.S T) (P : ProjectiveDigitRealization T.src.a),
      (σ.push E).HasValuationTableEntry P (const l).roundProfileUp ∧
      HasSharpStarComparison (l • σ.X.mapAlongEmbedding E.i) P ∧ ∀ G, σ.IsDominatedProjectiveFamily G → AreCompatibleRealizations (G.mapAlongEmbedding E.i) P := by
  rcases σ.dual_isDominated.exists_ext_lifted_lines (by simpa using hl) with ⟨_, E1, Q', hF', -, hK', -⟩
  rcases (σ.push E1.transferActionTwist).exists_ext_lifted_lines (by simpa using hl) with ⟨T2, E2, Q, hF, hLiftedNormSq, hK, hpos⟩
  rcases exists_push_line_config Q' E2.i.transferActionTwist with ⟨Q'', hPushedLineEq⟩
  let X := σ.B.filtrationEntropyProfile (const l).roundProfileUp
  let E := E1.transferActionTwist.trans E2
  let d := T2.d.toRankPreservingSubspaceMorphism
  have down i : d.actOnFiltration2 (Q''.F (e p i)) = E.i'.actOnFiltration2 (X.h i) := by
    rw [hPushedLineEq]
    refine (E2.comm _).trans ?_
    erw [hF' _ (digit_basis_vector_ne_zero i)]
    simp
    rfl
  have up : d.actOnFiltration2 (Q.F (e p 0)) = E.i'.actOnFiltration2 (X.f 0) := by
    simpa using! hF _ (digit_basis_vector_ne_zero 0)
  rcases exists_realization_of_primal_and_dual Q Q'' (by
    apply is_opposite_of_map_is_opposite d
    rw [up, down]
    exact (opposite_map_filtration _ _).2 (is_opposite_basis_filtrations X 0)) (by
    refine le_antisymm ((pairing_le_rank_morphism_pairing d _ _).trans_eq ?_) ?_
    · rw [up, down, inner_embedding_eq]
      exact X.basis_vector_dual_pairing_zero
    · rw [cone_pairing_comm]
      refine nonneg_inner_of_step_nonneg Q.mean fun t ↦ ?_
      rw [hPushedLineEq, actOnFiltration2, RankedSubspaceSystem.map_filtration_step]
      refine hpos _ fun v ψ hv hψ h' ↦ orth_pair_F_H_of_stabilizer_fixed _
        (dual_stabilizer_fixes_line_one Q') ?_ hv hψ h' t
      convert (hK' _ σ.dual_isDominated.isDominated_self).2.symm using 1 <;>
        exact congrArg E1.i.actOnFiltration2 (by simp)) with ⟨P, hPairLineF, hPairLineH⟩
  have compat G (hG : σ.IsDominatedProjectiveFamily G) : AreCompatibleRealizations (G.mapAlongEmbedding E.i) P := by
    refine (compatible_of_primal_and_dual_parallel (Q' := Q'') (fun _ ↦ hPairLineF _) ?_ (hK _ (hG.push E1.transferActionTwist)) ?_).symm
    · intro i
      simp [h, hPairLineH, coordinate_covector_is_finite]
    · have lift {x y z} := (@isometric_hom_preserves_convolution _ _ _ _ E2.i.hom (E2.i.subspaceRank Unit) x y z).2
      simpa [PrimalDigitRealization.IsParallelCompatible, IsParallelToDigitBasis, hPushedLineEq, f, h,
        dual_realization_vector_apply, dual_realization_covector_apply _ (coordinate_covector_is_finite 0)] using!
        And.imp lift lift (hK' _ hG.dual_isDominated)
  have X0 := compat σ.X σ.isDominated_self
  refine ⟨T2, E, P, ?e, adjoint_of_table_adjoint ((σ.push E).hasValuationTableEntry_const_smul l) ?e
    (compatible_smul_left X0 l)
    (is_sharp_star_of_line_norm_sq_ge T2.src.one (by
      simpa [thetaSeries, vectorLineSection, hPairLineF] using! hLiftedNormSq))
    ((σ.push E).B.rounded_profile_is_projective_step T2.tgt.one _), compat⟩
  exact ⟨X0, by
      simpa [EquivariantRankMorphism.RelatesRealizations, f, h, hPairLineF, hPairLineH,
        coordinate_covector_is_finite] using! And.intro up.symm (down 0).symm⟩
open Function in
/-- Constructs an extension via sequential direct limit carrying a dense compatible family of scaled projective systems. -/
theorem exists_ext_dense_family :
    Nonempty (ProfileRepresentation σ.X) := by
  rcases @exists_dense_admissible_scales p _ _ σ.B.fin with ⟨l, hd, hl⟩
  let Model := {τ : ProjectiveFiltrationModel K p // τ.B.m = σ.B.m}
  choose T E P hP using fun (τ : Model) n ↦ τ.1.exists_ext_scaled_system (τ.2 ▸ hl n)
  let s : ℕ → Model := Nat.rec ⟨σ, rfl⟩ fun n τ ↦ ⟨τ.1.push (E τ n), by simpa using τ.2⟩
  rcases exists_direct_limit_model_chain (Subtype.val ∘ s) (fun n ↦ E (s n) n)
    (fun _ ↦ over_push_model _ _) with ⟨Ω, L, hL, hActionCompatibility⟩
  let Q n := (P (s n) n).mapAlongEmbedding (L (n + 1)).i
  have all m n : AreCompatibleRealizations (Q m) (Q n) := by
    wlog h : m < n generalizing m n
    · rcases eq_or_gt_of_not_lt h with rfl | h
      exacts [realizations_compatible_self _, (this _ _ h).symm]
    obtain ⟨Y, hY, e⟩ : ∃ Y, (s n).1.IsDominatedProjectiveFamily Y ∧ Y.mapAlongEmbedding (L n).i = Q m :=
      Nat.le_induction (have h := hP (s m) m; ⟨_, ⟨_, _, h.1, by simpa [digit_realization_smul_smul] using (h.2.1.le (T _ _).src.one).2⟩, rfl⟩)
        (fun n _ ⟨Y, hY, e⟩ ↦ ⟨_, hY.push _, (hActionCompatibility n Y).trans e⟩) n h
    rw [← e, ← hActionCompatibility, map_embedding_compatible_iff]
    exact (hP (s n) n).2.2 _ hY
  have pick t (ht : t ∈ Set.range l) : Ω.HasValuationTableEntry (Q (invFun l t)) (const t).roundProfileUp ∧
      HasSharpStarComparison (t • Ω.X) (Q (invFun l t)) := by
    have e := invFun_eq ht
    generalize invFun l t = k at e ⊢
    subst e
    have hk := hP (s k) k
    have r := embedding_relates_mapped_realization (L (k + 1)).i
    rw [(hL _).X, ← map_embedding_smul]
    exact ⟨(hL _).hasValuationTableEntry_of_over hk.1, hk.2.1.preserves_extremality (T _ _).src.one (r _) (r _)⟩
  choose pick1 pick2 using pick
  exact (DenseProjectiveStepFamily.profile_representation Ω.S.src.one ⟨Set.range l, hd, Q ∘ invFun l, pick2,
    fun t ht ↦ (pick1 t ht).compat, fun _ _ _ _ ↦ all _ _,
    fun t ht t' ht' h0 h1 h2 ↦ (adjoint_of_table_adjoint (pick1 t ht) (pick1 t' ht') (all _ _)
      (pick2 t' ht').conv_triple_eq_self (Ω.B.rounded_const_projective_step_of_nearby Ω.S.tgt.one h0 h1 h2)).le Ω.S.src.one⟩).elim ((hL 0).X ▸ hom_preserves_generated_subspace σ.S.src.one (L 0).i σ.X)
end ProjectiveFiltrationModel
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
/-- Proves existence of a decomposition object for any projective system X over an algebraically closed field with M.totalValuation = 1. -/
theorem nonempty_projective_system_decomp [IsAlgClosed K] (hM : M.totalValuation = 1) (X : ProjectiveDigitRealization a) :
    Nonempty (ProfileRepresentation X) :=
  let ⟨O', d, X', modelTransfer, ⟨B⟩⟩ := exists_extension_valuation_table ⟨M, a, hM⟩ X
  ProjectiveFiltrationModel.exists_ext_dense_family ⟨⟨_, O', d⟩, X, X', modelTransfer, B⟩
end Shukta.DigitFiltrations
end
end

section
section
@[expose] public section

open Filter MeasureTheory

open scoped NNReal

set_option linter.dupNamespace false

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone

variable (p : ℕ) [Fact p.Prime]

/-- This is the algebraic closure of the field of residues modulo the given prime. -/
abbrev PrimeFieldClosure : Type := AlgebraicClosure (ZMod p)

/-- A digit weight is a measurable nonnegative function bounded on the interval from one inclusive to the prime exclusive. -/
def IsDigitWeight (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)

/-- This measure has density one over the coordinate on the interval from one inclusive to the prime exclusive. -/
def logDigitMeasure : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ =>
    ENNReal.ofReal μ⁻¹

def realPlaceFourierKernel {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  projectiveConv p (N.map (primePointEmbedding p)) (fun v => z (Function.invFun (primePointEmbedding p) v)) (primePointEmbedding p s)

/-- A vector has initial digit support when its support lies strictly below the specified index. -/
def HasInitialDigitSupport (i : ℕ) (d : DigitVector p) : Prop := d.support ⊆ Finset.range i

/-- The functional vanishes on all coordinate vectors whose indices are below the cutoff. -/
def AnnihilatesInitialDigits (i : ℕ) (φ : DigitCovector p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0

/-- This sends a finite projective coordinate to the corresponding affine combination and infinity to the second vector. -/
def projectiveLineVector (d d' : DigitVector p) : OnePoint (ZMod p) → DigitVector p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

/-- A digit filtration model transports a weighted projective decomposition through a rank-preserving morphism from a mass-one system. -/
structure DigitFiltrationModel (M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) where
  M₀ : RankedSubspaceSystem.{0} (PrimeFieldClosure p)
  mass : M₀.totalValuation = 1
  a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M₀
  X : ProjectiveDigitRealization a
  B : ProfileRepresentation X
  φ : M₀.toSubspaceSystem.Hom M.toSubspaceSystem
  subspaceRank : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), RankedSubspaceSystem.subspaceRank (M := M) (φ.app ι S) = RankedSubspaceSystem.subspaceRank S

variable {p} {M M' : RankedSubspaceSystem.{0} (PrimeFieldClosure p)}

/-- A fiber cone is a closed filtration cone stable under the projective fiber operation. -/
structure IsFiberCone (𝒦 : Set M.F) : Prop where
  cone : IsBoxCone 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → realPlaceFourierKernel p N z s ∈ 𝒦

/-- A pair fiber cone is closed and stable under zero, common scaling, coordinatewise convolution, and coordinatewise fiber operations. -/
structure IsPairFiberCone (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (realPlaceFourierKernel p N z s, realPlaceFourierKernel p N z' s) ∈ 𝒦

set_option linter.unusedVariables false in
/-- The filtrations pairing nonnegatively with a fixed filtration in a mass-one system form a closed fiber cone. -/
theorem is_fiber_cone_pairing_nonneg (hM : M.totalValuation = 1) (u : M.F) : IsFiberCone {x | 0 ≤ conePairing u x} := by
  obtain ⟨a, b⟩ := pairing_nonneg_is_closed_cone u
  refine ⟨a, b, fun N z s h => ?_⟩
  change 0 ≤ conePairing u (projectiveConv p _ _ _)
  rw [cone_pairing_comm]
  refine (Finset.sum_nonneg (Finset.forall_mem_map.2 fun w hw => ?_)).trans (sum_pairing_le_projective_conv p _ _ _ u)
  simpa [cone_pairing_comm, Function.leftInverse_invFun (primePointEmbedding p).injective w] using h w hw

set_option linter.unusedVariables false in
/-- The compatibility set of an opposite pair in a mass-one system is a closed cone stable under fiber operations. -/
theorem is_fiber_cone_of_opposite_pair (hM : M.totalValuation = 1) {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') :
    IsFiberCone {x | ValuedFiltration.IsSplitAlongFiltration n n' x} :=
  ⟨⟨h.is_split_along_iff_flat_locus.2 (zero_mem_flat_locus n n'),
    fun c _ hx => h.is_split_along_smul hx c, fun _ hx _ hy => h.is_split_along_box hx hy⟩,
    h.isNonemptyClosedGeodesicConvex_split.closed, fun N z s hz =>
      compatible_projective_conv p _ _ _ h fun v hv => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
        simpa [Function.leftInverse_invFun (primePointEmbedding p).injective w] using hz w hw⟩

private theorem isDigitWeight_of_measurable_le {γ δ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hδ : Measurable δ)
    (hle : ∀ x, δ x ≤ γ x) :
    IsDigitWeight p δ :=
  ⟨hδ, hγ.2.imp fun _ hb => Set.forall_mem_image.2 fun x hx => (hle x).trans (hb ⟨x, hx, rfl⟩)⟩

section

set_option linter.unusedSectionVars false

theorem IsDigitWeight.const (c : ℝ≥0) : IsDigitWeight p fun _ => c :=
  (BoundedMeasurableProfile.const c).2

theorem IsDigitWeight.add {γ γ' : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') : IsDigitWeight p (γ + γ') :=
  BoundedMeasurableProfile.measurable_bdd_add_profile ⟨γ, h⟩ ⟨γ', h'⟩

theorem IsDigitWeight.mul {γ γ' : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') : IsDigitWeight p (γ * γ') :=
  let ⟨b, hb⟩ := h.2
  let ⟨c, hc⟩ := h'.2
  ⟨h.1.mul h'.1, b*c, Set.forall_mem_image.2 fun x hx => mul_le_mul' (hb ⟨x, hx, rfl⟩) (hc ⟨x, hx, rfl⟩)⟩

theorem IsDigitWeight.smul {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (c : ℝ≥0) : IsDigitWeight p (c • γ) :=
  (BoundedMeasurableProfile.smul c ⟨γ, h⟩).2

theorem IsDigitWeight.subtractProfiles {γ γ' : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (h' : Measurable γ') : IsDigitWeight p (γ - γ') :=
  isDigitWeight_of_measurable_le h (h.1.sub h') fun _ => tsub_le_self

theorem IsDigitWeight.min {γ γ' : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (h' : Measurable γ') : IsDigitWeight p (γ ⊓ γ') :=
  isDigitWeight_of_measurable_le h (h.1.inf h') fun _ => inf_le_left

theorem IsDigitWeight.nonneg_memLp_indicator {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    IsDigitWeight p (I.indicator γ) :=
  isDigitWeight_of_measurable_le h (h.1.indicator hI) fun x => Set.indicator_le_self _ _ x

theorem IsDigitWeight.identityHom : IsDigitWeight p Real.toNNReal :=
  ⟨measurable_real_toNNReal, Real.toNNReal_monotone.map_bddAbove bddAbove_Ico⟩

/-- This packages a function with its measurability and boundedness certificate as a digit weight. -/
private def IsDigitWeight.toDigitWeight {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) : BoundedMeasurableProfile (p := p) := ⟨γ, h⟩

end

namespace DigitFiltrationModel

variable (B : DigitFiltrationModel p M)

open Classical in
def F (γ : ℝ → ℝ≥0) (d : DigitVector p) : M.F :=
  if h : IsDigitWeight p γ then RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile ⟨γ, h⟩).F d) else 0

open Classical in
def H (γ : ℝ → ℝ≥0) (φ : DigitCovector p) : M.F :=
  if h : IsDigitWeight p γ then RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile ⟨γ, h⟩).H φ) else 0

def m : Measure ℝ := B.B.m

instance instIsFiniteMeasureRealM : IsFiniteMeasure B.m := B.B.fin

private theorem F_eq_weighted_image (B : DigitFiltrationModel p M) {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (d : DigitVector p) :
    B.F γ d = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile hγ.toDigitWeight).F d) := dite_eq_left hγ

private theorem H_eq_weighted_image (B : DigitFiltrationModel p M) {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (φ : DigitCovector p) :
    B.H γ φ = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile hγ.toDigitWeight).H φ) := dite_eq_left hγ

private theorem isDigitWeight_one : IsDigitWeight p (1 : ℝ → ℝ≥0) := IsDigitWeight.const 1

/-- This views the decomposition as one based on its unit-weight constituent. -/
private abbrev unitWeightDecomposition {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {X : ProjectiveDigitRealization a}
    (B : ProfileRepresentation X) : ProfileRepresentation (B.filtrationEntropyProfile (BoundedMeasurableProfile.const 1)) :=
  { B with one := ⟨rfl, rfl⟩ }

theorem measure_compl_digit_interval : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp

include B in
theorem total_valuation_eq_total_mass : M.totalValuation = 1 := by
  simpa [RankedSubspaceSystem.totalValuation] using (B.subspaceRank Unit ⊤).trans B.mass

theorem F_one_eq_base_image {d} (hd : d ≠ 0) : B.F 1 d = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) (B.X.F d) := by
  rw [F_eq_weighted_image _ isDigitWeight_one]
  congr 1
  exact B.B.one.F hd

theorem H_one_eq_base_image {φ} (hφ : IsFiniteNonzeroCovector p φ) : B.H 1 φ = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) (B.X.H φ) := by
  rw [H_eq_weighted_image _ isDigitWeight_one]
  congr 1
  exact B.B.one.H hφ

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ')

include hγ

theorem F_smul_vector_of_ne_zero {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  simp [F_eq_weighted_image _ hγ, ProjectiveDigitRealization.vector_smul_invariant _ c d hc]

theorem vector_smul_invariant (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  simp [F_eq_weighted_image, hγ, hγ.smul c, ← map_filtration_smul]
  congr 1
  exact (B.B.smul c _ _ (by aesop)).F hd


theorem opposite_pairs {d φ} (hφ : IsFiniteNonzeroCovector p φ) (h : φ d ≠ 0) : ValuedFiltration.IsOppositeFiltration (B.F γ d) (B.H γ φ) := by
  rw [F_eq_weighted_image _ hγ, H_eq_weighted_image _ hγ, opposite_map_filtration]
  exact ProjectiveDigitRealization.reversed_directions_are_opposite _ hφ h

theorem vector_basis_shear_box {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  simp only [F_eq_weighted_image _ hγ, ← map_filtration_convolution,
    (B.B.filtrationEntropyProfile _).vector_box_eq_of_span_eq h
      (by simpa using ProjectivePlanePairs.span_pair_eq_span_add_smul d d' (1 : ZMod p))]

include hγ'

theorem F_add_weight_eq_box {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  simp [F_eq_weighted_image, hγ, hγ', hγ.add hγ', ← map_filtration_convolution]
  congr 1
  exact (B.B.add _ _ _ (by aesop)).F hd

theorem H_add_weight_eq_box {φ} (hφ : IsFiniteNonzeroCovector p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  simp [H_eq_weighted_image, hγ, hγ', hγ.add hγ', ← map_filtration_convolution]
  congr 1
  exact (B.B.add _ _ _ (by aesop)).H hφ

theorem vector_pairing_eq_basis_pairing {d} (hd : d ≠ 0) : conePairing (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  simp [F_eq_weighted_image, hγ, hγ', isometric_hom_map_innerProd_eq,
  (B.B.compat_of_isDominated _ _).vector_pairing_eq_basis_pairing hd, B.B.cone_pairing_eq_joint_moment]
  rfl

/-- Weighted line filtrations for linearly independent vectors have zero pairing. -/
theorem pairing_F_F_eq_zero_of_independent {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : conePairing (B.F γ d) (B.F γ' d') = 0 := by
  simp [F_eq_weighted_image, hγ, hγ', isometric_hom_map_innerProd_eq, (B.B.compat_of_isDominated _ _).vector_pairing_eq_zero_of_independent h]

open Classical in
private theorem mixed_pairing {d φ} (hd : d ≠ 0) (hφ : IsFiniteNonzeroCovector p φ) :
    conePairing (B.F γ d) (B.H γ' φ) = if φ d = 0 then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [F_eq_weighted_image _ hγ, H_eq_weighted_image _ hγ', isometric_hom_map_innerProd_eq,
    (B.B.compat_of_isDominated _ _).vector_dual_pairing_eq_if hφ hd, B.B.cone_pairing_eq_joint_moment]
  rfl

theorem vector_dual_pairing_eq_if {d φ} (hφ : IsFiniteNonzeroCovector p φ) (h : φ d ≠ 0) :
    conePairing (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  simpa [h] using B.mixed_pairing hγ hγ' (show d ≠ 0 by rintro rfl; exact h (map_zero φ)) hφ

theorem pairing_F_H_eq_zero_of_annihilates {d φ} (hφ : IsFiniteNonzeroCovector p φ) (hd : d ≠ 0) (h : φ d = 0) :
    conePairing (B.F γ d) (B.H γ' φ) = 0 := by
  simpa [h] using B.mixed_pairing hγ hγ' hd hφ

theorem F_congr_on_measure_support (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  simp [F_eq_weighted_image, hγ, hγ']
  congr 1
  exact (B.B.profile_image_eqv_of_ae_eq (by simpa)).F hd

omit hγ hγ'

theorem flat_reindex_sumSumSumComm {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → DigitVector p) (φ : σ → DigitCovector p)
    (hφ : ∀ α, IsFiniteNonzeroCovector p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) :
    ∃ 𝒦 : Set M.F, IsFlatSubcone 𝒦 ∧
      (∀ γ α, IsDigitWeight p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, IsDigitWeight p γ → ∀ x ∈ 𝒦, ValuedFiltration.IsSplitAlongFiltration (B.F γ (d α)) (B.H γ (φ α)) x := by
  have one α : φ α (d α) ≠ 0 := by simp_all
  have hc : ValuedFiltration.IsCompatibleOppositeFamily (J := {γ // IsDigitWeight p γ} × σ)
      (fun j => B.F j.1.1 (d j.2)) (fun j => B.H j.1.1 (φ j.2)) := by
    refine ⟨fun j => B.opposite_pairs j.1.2 (hφ _) (one _), fun i j => ?_⟩
    simp [F_eq_weighted_image, H_eq_weighted_image, i.1.2, j.1.2, isometric_hom_preserves_convolution]
    have c := B.B.compat_of_isDominated j.1.2.toDigitWeight i.1.2.toDigitWeight
    refine ⟨c.vector_parallel_of_kernel_or_line (hφ _) (one _) (fun e => one j.2 (by simp_all)) ?_,
      c.dual_parallel_of_kernel_or_line (hφ _) (one _) (hφ _) ?_⟩
    all_goals
      by_cases e : i.2 = j.2
      · exact .inr ⟨1, by simp [e]⟩
      · exact .inl (by simp [h, e, Ne.symm e])
  obtain ⟨K, hK, hm, hs⟩ := hc.exists_compatible_cone_of_split_family
  aesop

theorem profile_pair_mem_closed_conv_cone (B' : DigitFiltrationModel p M') {𝒦 : Set (M.F × M'.F)} (hCone : IsPairFiberCone 𝒦) (g : finitaryDigitAutomorphisms p) (i : ℕ)
    (hF : ∀ d, ¬ HasInitialDigitSupport p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, IsFiniteNonzeroCovector p φ → AnnihilatesInitialDigits p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ}
        (hγ : IsDigitWeight p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, IsFiniteNonzeroCovector p φ → AnnihilatesInitialDigits p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 := by
  have s : IsFiberwiseFiltrationCone p 𝒦 :=
    ⟨hCone.closed, fun c => Prod.rec (hCone.smul c), fun x hx y => hCone.box x.1 x.2 y.1 y.2 hx,
      fun z z' s hz => hCone.fib .univ z z' s fun v _ => hz v⟩
  have s := (s.pullbackTensorValuation B.φ (B.subspaceRank Unit) B'.φ
    (B'.subspaceRank Unit)).generated_subspace_action (a := B.a) (b := B'.a) 1 g
  simp [SubspaceSystemAction.filtration_action_one2] at s
  simp [F_eq_weighted_image, H_eq_weighted_image, isDigitWeight_one] at hF hH
  simpa +contextual (disch := assumption) only [F_eq_weighted_image _ hγ, H_eq_weighted_image _ hγ,
    Set.mem_ofPred_eq, ProjectiveDigitRealization.vector_equivariant, ProjectiveDigitRealization.covector_equivariant]
    using! (s.all B.mass B'.mass (unitWeightDecomposition B.B) (unitWeightDecomposition B'.B)
    (by simpa +contextual only [Set.mem_ofPred_eq, ProjectiveDigitRealization.covector_equivariant] using! hH)
    (fun d hd => by simpa only [Set.mem_ofPred_eq, ProjectiveDigitRealization.vector_equivariant _ g d (fun e => hd (by simp_all))] using! hF d hd)
    hγ.toDigitWeight)

theorem specialFiberDigitFiltration {𝒦 : Set M.F} (hCone : IsFiberCone 𝒦) (i : ℕ) (hF : ∀ d, ¬ HasInitialDigitSupport p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, IsFiniteNonzeroCovector p φ → AnnihilatesInitialDigits p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : IsDigitWeight p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, IsFiniteNonzeroCovector p φ → AnnihilatesInitialDigits p i φ → B.H γ φ ∈ 𝒦 := by
  let C : IsPairFiberCone {x : M.F × M.F | x.1 ∈ 𝒦} :=
    ⟨hCone.cone.zero, fun c x _ => hCone.cone.smul c x, fun x _ y _ hx => hCone.cone.box x hx y,
      hCone.closed.preimage continuous_fst, fun N z _ s hz => hCone.fib N z s hz⟩
  exact B.profile_pair_mem_closed_conv_cone B C 1 i hF hH hγ

/-- An initial-support vector has its weighted line in the cone when the indicated tail lines and annihilating hyperplanes belong at unit weight. -/
theorem F_mem_of_initial_support {𝒦 : Set M.F} (hCone : IsFiberCone 𝒦) (i : ℕ) (d₀ : DigitVector p) (h₀ : d₀ ≠ 0)
    (hi : HasInitialDigitSupport p i d₀)
    (hF : ∀ (c : ZMod p) (d : DigitVector p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, IsFiniteNonzeroCovector p φ → AnnihilatesInitialDigits p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : IsDigitWeight p γ) : B.F γ d₀ ∈ 𝒦 := by
  simp only [F_eq_weighted_image, H_eq_weighted_image, isDigitWeight_one] at hF hH
  rw [F_eq_weighted_image _ hγ]
  let C : IsFiberwiseFiltrationCone p {x : M.F × M.F | x.1 ∈ 𝒦} :=
    ⟨hCone.closed.preimage continuous_fst, fun c _ => hCone.cone.smul c _,
      fun _ hx _ => hCone.cone.box _ hx _, fun z _ s hz => hCone.fib .univ z s fun v _ => hz v⟩
  let U := unitWeightDecomposition B.B
  exact (C.pullbackTensorValuation B.φ (B.subspaceRank Unit) B.φ (B.subspaceRank Unit)).projectiveLineSubspace
    B.mass B.mass U U hH h₀ hi hF hγ.toDigitWeight

/-- A filtration satisfies this predicate when it is compatible with every opposite pair of unit-weight digit filtrations. -/
def IsDigitOrthogonal (y : M.F) : Prop := ∀ d φ, IsFiniteNonzeroCovector p φ → φ d ≠ 0 → ValuedFiltration.IsSplitAlongFiltration (B.F 1 d) (B.H 1 φ) y

/-- Nonnegative pairings with both members of an opposite pair vanish and imply compatibility with the pair. -/
private theorem pairings_zero_of_opposite_nonneg {n n' y : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') (hn : 0 ≤ conePairing y n)
    (hn' : 0 ≤ conePairing y n') : conePairing y n = 0 ∧ conePairing y n' = 0 ∧ ValuedFiltration.IsSplitAlongFiltration n n' y := by
  rw [h.is_split_along_iff_pairing_sum_zero]
  grind [h.pairing_opposite_add_nonpos y]

theorem IsDigitOrthogonal.filtrationEntropyProfile {B : DigitFiltrationModel p M} {y : M.F} (h : B.IsDigitOrthogonal y) {γ} (hγ : IsDigitWeight p γ) :
    (∀ d, d ≠ 0 → conePairing y (B.F γ d) = 0) ∧ (∀ φ, IsFiniteNonzeroCovector p φ → conePairing y (B.H γ φ) = 0) ∧
      ∀ d φ, IsFiniteNonzeroCovector p φ → φ d ≠ 0 → ValuedFiltration.IsSplitAlongFiltration (B.F γ d) (B.H γ φ) y := by
  -- Transport the source realization's basis norm formula along the rank map.
  let f := RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit)
  have mapPartial (u : ℕ → B.M₀.F) (n : ℕ) :
      partialConvolution (f ∘ u) n = f (partialConvolution u n) := by
    induction n <;> simp [partialConvolution, f, map_filtration_convolution, map_filtration_zero, *]
  have op := @opposite_pairs _ _ _ B 1 isDigitWeight_one
  have s d φ hp hd := ((op hp hd).is_split_along_iff_pairing_sum_zero y).1 (h d φ hp hd)
  let x n := B.F 1 (e p n)
  let z n := B.H 1 (coordinateCovector p n)
  have hf n : conePairing y (x n) = conePairing y (x 0) := by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    let φ := coordinateCovector p 0 + coordinateCovector p n
    have a : φ (e p 0) ≠ 0 := by aesop
    have hp : IsFiniteNonzeroCovector p φ :=
      ⟨fun h => a (by simp_all), (eventually_gt_atTop n).mono fun m hm => by
        simp [φ, hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    exact add_right_cancel ((s (e p n) φ hp (by simp [φ, Ne.symm hn])).trans (s _ φ hp a).symm)
  have hh n : conePairing y (z n) = -conePairing y (x 0) := by
    simpa [x, z, hf n, eq_neg_iff_add_eq_zero, add_comm] using s (e p n) _ (coordinate_covector_is_finite n) (by simp)
  have hX : x = f ∘ B.X.f := funext fun i => B.F_one_eq_base_image (digit_basis_vector_ne_zero i)
  have hZ : z = f ∘ B.X.h := funext fun i => B.H_one_eq_base_image (coordinate_covector_is_finite i)
  have growth n := B.X.reindexed_basis_sum_norm_sq (Function.Embedding.refl ℕ) n
  have nonpos {u : ℕ → B.M₀.F} {t C : ℝ} (hg : ∀ n, radialNorm (partialConvolution u n) ^ 2 ≤ C * n)
      (he : ∀ i, conePairing y (f (u i)) = t) : t ≤ 0 :=
    pairing_lower_bound_nonpos_of_growth (x := f ∘ u) (C := C) (fun n => by rw [mapPartial, show radialNorm (f _) = radialNorm _ from rank_hom_filtration_norm _ _ _]; exact hg n)
      (fun i => (he i).ge.trans_eq (cone_pairing_comm _ _))
  have ht : conePairing y (x 0) ≤ 0 :=
    nonpos (fun n => (growth n).1.le) fun i => (congrArg (conePairing y) (congrFun hX i)).symm.trans (hf i)
  have ht' : -conePairing y (x 0) ≤ 0 :=
    nonpos (fun n => (growth n).2.le) fun i => (congrArg (conePairing y) (congrFun hZ i)).symm.trans (hh i)
  dsimp [x, z] at hf hh
  obtain ⟨hF, hH⟩ := B.specialFiberDigitFiltration (is_fiber_cone_pairing_nonneg B.total_valuation_eq_total_mass y) 0
    (fun d hd => by
      obtain ⟨i, hi⟩ := DigitRealizationLemmas.exists_coord_ne_zero_of_vector_ne_zero (v := d)
        (fun e => hd (by grind [HasInitialDigitSupport]))
      show 0 ≤ _
      linarith [s d _ (coordinate_covector_is_finite i) hi, hh i])
    (fun φ hp _ => by
      obtain ⟨i, hi⟩ := hp.finite_norm_of_nonzero_representation
      grind) hγ
  have hs {d φ} hp (hd : φ d ≠ 0) := pairings_zero_of_opposite_nonneg (B.opposite_pairs hγ hp hd)
    (hF d fun e => hd (by simp [e])) (hH φ hp (by simp [AnnihilatesInitialDigits]))
  exact ⟨fun d hd => (hs (coordinate_covector_is_finite _) (DigitRealizationLemmas.exists_coord_ne_zero_of_vector_ne_zero hd).choose_spec).1,
    fun φ hp => (hs hp (DigitRealizationLemmas.exists_apply_ne_zero_of_finite_covector hp).choose_spec).2.1, fun d φ hp hd => (hs hp hd).2.2⟩

/-- Nonnegative pairings against all unit-weight lines and hyperplanes imply compatibility with every unit-weight opposite pair. -/
theorem digit_orthogonal_of_pairing_nonneg {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ conePairing y (B.F 1 d))
    (hH : ∀ φ, IsFiniteNonzeroCovector p φ → 0 ≤ conePairing y (B.H 1 φ)) :
    B.IsDigitOrthogonal y := fun d φ hp hd =>
  (pairings_zero_of_opposite_nonneg (B.opposite_pairs isDigitWeight_one hp hd)
    (hF d fun e => hd (e.symm ▸ map_zero φ)) (hH φ hp)).2.2

/-- The filtrations compatible with all unit-weight opposite digit pairs form a closed fiber cone. -/
theorem is_fiber_cone_digit_orthogonal : IsFiberCone {y | B.IsDigitOrthogonal y} := by
  have k {d φ} hφ hd := is_fiber_cone_of_opposite_pair B.total_valuation_eq_total_mass
    (B.opposite_pairs isDigitWeight_one (d := d) (φ := φ) hφ hd)
  refine ⟨⟨fun _ _ hp hd => (k hp hd).cone.zero,
    fun c x hx d φ hp hd => (k hp hd).cone.smul c x (hx d φ hp hd),
    fun x hx y hy d φ hp hd => (k hp hd).cone.box x (hx d φ hp hd) y (hy d φ hp hd)⟩,
    ?_, fun N z s hz d φ hp hd => (k hp hd).fib N z s fun v hv => hz v hv d φ hp hd⟩
  simp [IsDigitOrthogonal, Set.ofPred_forall]
  repeat' (apply isClosed_iInter
           intro)
  exact (k (by assumption) (by assumption)).closed

/-- This is the squared norm of the fiber at infinity formed from a uniformly scaled standard projective line. -/
def fiberNormSq (l : ℝ≥0) : ℝ :=
  radialNorm (realPlaceFourierKernel p Finset.univ (fun v => l • B.F 1 (projectiveLineVector p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
          OnePoint.infty) ^ 2

/-- The squared fiber norm at a positive scale is a mass term plus an integral involving the rounded logarithmic scale. -/
theorem fiber_norm_sq_eq_log_integral {l : ℝ≥0} (hl : 0 < l) : B.fiberNormSq l =
    (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  have hFiber : B.fiberNormSq l = (l • B.X).thetaSeries := by
    change radialNorm (primeFieldSection (fun v => l • B.F 1 (projectiveDigitVector v))
      OnePoint.infty) ^ 2 = _
    simp [B.F_one_eq_base_image (projective_vector_ne_zero _), ← map_filtration_smul,
      map_filtration_cone_compatibility, rank_hom_filtration_norm]
    rfl
  rw [hFiber, ProjectiveDigitRealization.vector_line_norm_sq_eq_star_add B.mass,
    ← ProjectiveDigitRealization.norm_star_eq_star_norm_smul B.mass B.X l OnePoint.infty,
    B.B.star_const_norm_sq_eq_integral B.mass l hl]
  change _ * radialNorm (l • B.X.f 0) ^ 2 / 2 + _ = _
  have h := B.B.cone_pairing_eq_joint_moment (.const 1) (.const 1)
  rw [ProjectiveDigitRealization.basisVectorPairing, B.B.one.1, cone_pairing_self] at h
  simp [BoundedMeasurableProfile.const] at h
  rw [radial_norm_smul, mul_pow, h]
  unfold m
  ring

/-- Equal total masses and pointwise domination of the fiber norm squares force equality of the digit measures. -/
theorem measure_eq_of_fiber_norm_sq_le (B' : DigitFiltrationModel p M') (hm : B.m Set.univ = B'.m Set.univ)
    (h : ∀ l, B.fiberNormSq l ≤ B'.fiberNormSq l) :
    B.m = B'.m := by
  refine measure_eq_of_rounded_power_integral_le B.B.supp B'.B.supp hm fun l hl => ?_
  simpa only [fiber_norm_sq_eq_log_integral _ hl, measureReal_def, hm, add_le_add_iff_left] using h l

end DigitFiltrationModel

namespace ProjectiveDigit

open Topology CompleteCAT0Space
open DigitFiltrationModel (F_eq_weighted_image H_eq_weighted_image)

section

variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

@[simp] theorem invFun_prime_field_point_apply (v : OnePoint (ZMod p)) :
    Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) (primePointEmbedding p v) = v :=
  Function.leftInverse_invFun (primePointEmbedding (K := PrimeFieldClosure p) p).injective v

theorem fiber_congr_on_finset (h : ∀ v ∈ N, z v = z' v) : realPlaceFourierKernel p N z s = realPlaceFourierKernel p N z' s :=
  projective_conv_congr_nodes p _ _ _ _ (Finset.forall_mem_map.2 fun v hv => by simpa using h v hv)

/-- The distance between two fiber outputs is bounded by the sum of input distances over the indexing set. -/
theorem dist_fiber_le_sum_dist : dist (realPlaceFourierKernel p N z s) (realPlaceFourierKernel p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  refine (dist_projective_conv_le p _ _ _ _).trans_eq ?_
  simp

theorem fiber_zero_family : realPlaceFourierKernel p N (fun _ => (0 : M.F)) s = 0 := projective_conv_zero p _ _

theorem norm_fiber_eq_of_coordinate (s') : radialNorm (realPlaceFourierKernel p N z s) = radialNorm (realPlaceFourierKernel p N z s') := norm_projective_conv_eq p _ _ _ _

variable {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ v ∈ N, FlatLocus n n' (z v))

include hn hk

theorem fiber_compatible_of_entries : FlatLocus n n' (realPlaceFourierKernel p N z s) := by
  refine hn.is_split_along_iff_flat_locus.1 (compatible_projective_conv p _ _ _ hn (Finset.forall_mem_map.2 fun v hv => ?_))
  simpa using hn.is_split_along_iff_flat_locus.2 (hk v hv)

end

section

variable {s t : OnePoint (ZMod p)}

theorem projective_hyp_apply_ne_zero (h : s ≠ t) : projectiveDigitCovector s (projectiveDigitVector t) ≠ 0 := mt projective_covector_eval_eq_zero_iff.mp h

theorem linearIndependent_projective_lines (h : s ≠ t) : LinearIndependent (ZMod p) ![projectiveDigitVector s, projectiveDigitVector t] := (ProjectivePlanePairs.is_biorthogonal_pair_projective h).indep_generated_of_disjoint_supports

end

section
variable (B : DigitFiltrationModel p M)

abbrev windowLogLinearForm (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (projectiveDigitVector s)

abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (projectiveDigitCovector s)

def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)

def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (coordinateCovector p 0) ⊞₂ B.H γ (coordinateCovector p 1)

def projectivePointFiltration (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (windowLogLinearForm B γ s ⊞₂ hyp B γ s)

/-- This is the map on filtrations induced by the model's rank-preserving morphism. -/
abbrev mapDigitModel (x : B.M₀.F) : M.F := RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) x

include B in
theorem total_valuation_eq_one : M.totalValuation = 1 := B.total_valuation_eq_total_mass

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') {s t : OnePoint (ZMod p)}

include hγ

theorem span_eq_projective_frame_conv : V B γ = mapDigitModel B (B.B.filtrationEntropyProfile ⟨γ, hγ⟩).V := by
  rw [V, F_eq_weighted_image B hγ, F_eq_weighted_image B hγ, ← map_filtration_convolution]
  rfl

theorem dual_plane_eq_mapDigitModel : V' B γ = mapDigitModel B (B.B.filtrationEntropyProfile ⟨γ, hγ⟩).V' := by
  rw [V', H_eq_weighted_image B hγ, H_eq_weighted_image B hγ, ← map_filtration_convolution]
  rfl

theorem midpoint_eq_mapDigitModel (s) : projectivePointFiltration B γ s = mapDigitModel B ((B.B.filtrationEntropyProfile ⟨γ, hγ⟩).projectivePointFiltration s) := by
  simp only [projectivePointFiltration, ProjectiveDigitRealization.projectivePointFiltration,
    windowLogLinearForm, hyp, F_eq_weighted_image B hγ, H_eq_weighted_image B hγ,
    mapDigitModel, map_filtration_smul, map_filtration_convolution]
  all_goals rfl

theorem plane_filtrations_are_opposite : ValuedFiltration.IsOppositeFiltration (V B γ) (V' B γ) := by
  rw [span_eq_projective_frame_conv B hγ, dual_plane_eq_mapDigitModel B hγ]
  exact RankedSubspaceSystem.opposite_map_filtration _ _ (ProjectiveDigitRealization.plane_filtrations_are_opposite _)

theorem midpoints_opposite_of_ne (h : s ≠ t) : ValuedFiltration.IsOppositeFiltration (projectivePointFiltration B γ s) (projectivePointFiltration B γ t) := by
  rw [midpoint_eq_mapDigitModel B hγ, midpoint_eq_mapDigitModel B hγ]
  exact RankedSubspaceSystem.opposite_map_filtration _ _ (ProjectiveDigitRealization.projective_point_filtrations_opposite _ h)

theorem point_box_half_plane_eq_components (s) : projectivePointFiltration B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = windowLogLinearForm B γ s ∧
    projectivePointFiltration B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  simp only [midpoint_eq_mapDigitModel B hγ, span_eq_projective_frame_conv B hγ, dual_plane_eq_mapDigitModel B hγ, F_eq_weighted_image B hγ, H_eq_weighted_image B hγ, ← map_filtration_smul, ← map_filtration_convolution, ProjectiveDigitRealization.point_box_half_plane_eq_components]
  exact ⟨rfl, rfl⟩

include hγ' in
theorem compatible_plane_pair (s) : FlatLocus (V B γ) (V' B γ) (projectivePointFiltration B γ' s) ∧ FlatLocus (V B γ) (V' B γ) (windowLogLinearForm B γ' s) ∧
    FlatLocus (V B γ) (V' B γ) (hyp B γ' s) := by
  have h := (B.B.compat_of_isDominated ⟨γ', hγ'⟩ ⟨γ, hγ⟩).plane_parallel_set_contains_point_data s
  simp only [(ProjectiveDigitRealization.plane_filtrations_are_opposite _).is_split_along_iff_pairing_sum_zero] at h
  simp only [midpoint_eq_mapDigitModel B hγ', windowLogLinearForm, hyp, F_eq_weighted_image B hγ',
    H_eq_weighted_image B hγ', span_eq_projective_frame_conv B hγ, dual_plane_eq_mapDigitModel B hγ,
    mapDigitModel, FlatLocus, isometric_hom_map_innerProd_eq]
  exact h

/-- Any two distinct projective coordinates decompose the plane into their line filtrations and the dual plane into their hyperplane filtrations. -/
theorem plane_pair_eq_box_of_ne (h : s ≠ t) :
    V B γ = windowLogLinearForm B γ s ⊞₂ windowLogLinearForm B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have pr := fun u => (compatible_plane_pair B hγ hγ u).1
  have hz := midpoints_opposite_of_ne B hγ h
  constructor
  · rw [← (point_box_half_plane_eq_components B hγ s).1, ← (point_box_half_plane_eq_components B hγ t).1, box_ray_shifts_of_pairing_additive (V B γ) _ _
      (FlatLocus.pairing_box_eq_add_of_flat_locus (plane_filtrations_are_opposite B hγ) (pr s) (pr t)), hz, box_zero_left, add_halves, one_smul]
  · rw [← (point_box_half_plane_eq_components B hγ s).2, ← (point_box_half_plane_eq_components B hγ t).2, box_ray_shifts_of_pairing_additive (V' B γ) _ _
      (FlatLocus.pairing_box_eq_add_of_flat_locus ((cone_box_comm _ _).trans (plane_filtrations_are_opposite B hγ)) (pr s).symm (pr t).symm), hz,
      box_zero_left, add_halves, one_smul]

section

open Classical

include hγ'

/-- Two projective line filtrations pair by the weight product integral at equal coordinates and by zero at distinct coordinates. -/
theorem pairing_line_line_eq_integral_ite (s t) :
    conePairing (windowLogLinearForm B γ s) (windowLogLinearForm B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst
    exact B.vector_pairing_eq_basis_pairing hγ hγ' (projective_vector_ne_zero s)
  · exact B.pairing_F_F_eq_zero_of_independent hγ hγ' (linearIndependent_projective_lines hst)

/-- A projective line and hyperplane pair by zero at equal coordinates and by the negative weight product integral at distinct coordinates. -/
theorem pairing_line_hyp_eq_integral_ite (s t) :
    conePairing (windowLogLinearForm B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have e : (projectiveDigitCovector t (projectiveDigitVector s) = 0) ↔ s = t :=
    projective_covector_eval_eq_zero_iff.trans eq_comm
  simpa only [e] using B.mixed_pairing hγ hγ' (projective_vector_ne_zero s) (projective_covector_is_finite t)

/-- Two projective hyperplane filtrations pair by the weight product integral at equal coordinates and by zero at distinct coordinates. -/
theorem pairing_hyp_hyp_eq_integral_ite (s t) :
    conePairing (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  rw [hyp, hyp, H_eq_weighted_image B hγ, H_eq_weighted_image B hγ', isometric_hom_map_innerProd_eq]
  have compat := B.B.compat_of_isDominated hγ.toDigitWeight hγ'.toDigitWeight
  split_ifs with h
  · subst t
    rw [compat.dual_pairing_eq_basis_pairing (projective_covector_is_finite s), B.B.cone_pairing_eq_joint_moment]
    rfl
  · exact compat.dual_pairing_eq_zero_of_independent (projective_covector_is_finite s)
      (projective_covector_is_finite t) (ProjectivePlanePairs.is_biorthogonal_pair_projective (Ne.symm h)).indep' 

end

def HasApproximatePairingLowerBound (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ conePairing y (windowLogLinearForm B γ s) ∧ 0 ≤ conePairing y (hyp B γ s)

variable {B} {y y' : M.F}

theorem projective_nonneg_of_digit_orthogonal (h : B.IsDigitOrthogonal y) : HasApproximatePairingLowerBound B γ y := by
  obtain ⟨hf, hh, _⟩ := h.filtrationEntropyProfile hγ
  exact fun s => ⟨(hf _ (projective_vector_ne_zero s)).ge, (hh _ (projective_covector_is_finite s)).ge⟩

include hγ' in
theorem projective_nonneg_of_disjoint_weights (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : HasApproximatePairingLowerBound B γ' (windowLogLinearForm B γ s) := fun t => by
  simp [pairing_line_line_eq_integral_ite B hγ hγ', pairing_line_hyp_eq_integral_ite B hγ hγ', ← NNReal.coe_mul, h0]

omit hγ in
theorem HasApproximatePairingLowerBound.box (h : HasApproximatePairingLowerBound B γ y) (h' : HasApproximatePairingLowerBound B γ y') : HasApproximatePairingLowerBound B γ (y ⊞₂ y') := fun s => by
  simp [HasApproximatePairingLowerBound, cone_pairing_comm y, cone_pairing_comm y', cone_pairing_comm (y ⊞₂ y')] at *
  exact ⟨pairing_box_nonneg (h s).1 (h' s).1, pairing_box_nonneg (h s).2 (h' s).2⟩

theorem HasApproximatePairingLowerBound.compatible_plane_pair (h : HasApproximatePairingLowerBound B γ y) : FlatLocus (V B γ) (V' B γ) y := by
  obtain ⟨hV, hV'⟩ := plane_pair_eq_box_of_ne B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  exact MetricCone.compatible_of_opposite_nonneg (plane_filtrations_are_opposite B hγ) (hV ▸ pairing_box_nonneg (h _).1 (h _).1) (hV' ▸ pairing_box_nonneg (h _).2 (h _).2)

theorem HasApproximatePairingLowerBound.compatible_line_hyp_of_ne (h : HasApproximatePairingLowerBound B γ y) (hst : t ≠ s) : FlatLocus (windowLogLinearForm B γ s) (hyp B γ t) y :=
  MetricCone.compatible_of_opposite_nonneg (B.opposite_pairs hγ (projective_covector_is_finite t) (projective_hyp_apply_ne_zero hst)) (h s).1 (h t).2

open Classical in
theorem is_projective_family {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    IsProjectiveFiltrationFamily p fun v => projectivePointFiltration B γ (Function.invFun (primePointEmbedding p) v) := by
  refine ⟨fun s s' h => by simpa only [invFun_prime_field_point_apply] using midpoints_opposite_of_ne B hγ h, fun s => ?_⟩
  have h3 := ProjectiveDigitRealization.IsSharpStar.recoverAtThreePoints B.mass (B.B.indicator_profile_is_flat I ⟨γ, hγ⟩ fun μ => congrFun hI μ) _
    (Finset.card_eq_three.2 ⟨_, _, _, by simp, OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 1,
      rfl⟩) s
  simp only [Finset.map_insert, Finset.map_singleton, AtomlessApproximation.prime_point_zero] at h3
  rw [invFun_prime_field_point_apply, midpoint_eq_mapDigitModel B hγ, ← h3]
  simp [midpoint_eq_mapDigitModel B hγ]
  exact projective_conv_map_hom p _ _ _ B.φ (B.subspaceRank Unit)

theorem HasApproximatePairingLowerBound.midpoint_family_compatible (h : HasApproximatePairingLowerBound B γ y) : IsTripleCompatible (fun v => projectivePointFiltration B γ (Function.invFun (primePointEmbedding p) v)) y := by
  have hn v : 0 ≤ conePairing y (projectivePointFiltration B γ v) := by
    rw [projectivePointFiltration, cone_pairing_smul_right]
    exact mul_nonneg (by positivity) (pairing_box_nonneg (h v).1 (h v).2)
  have split {s t} (hst : s ≠ t) :=
    (DigitFiltrationModel.pairings_zero_of_opposite_nonneg (midpoints_opposite_of_ne B hγ hst) (hn s) (hn t)).2.2
  rw [IsTripleCompatible, ← AtomlessApproximation.prime_point_zero p, ← AtomlessApproximation.prime_point_one p,
    ← AtomlessApproximation.prime_point_infty p]
  simpa only [invFun_prime_field_point_apply] using
    And.intro (split fun e => zero_ne_one (OnePoint.coe_injective e))
      ⟨split (OnePoint.coe_ne_infty 0), split (OnePoint.coe_ne_infty 1)⟩

omit hγ in
theorem box_smul_opposite_right_comm {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hy : FlatLocus n n' y) (hy' : FlatLocus n n' y')
    (c : ℝ≥0) : y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [cone_box_comm y y', FlatLocus.box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero hn c) (hy'.flat_locus_smul_directions c) (hy.flat_locus_smul_directions c), cone_box_comm y']


end
variable (B : DigitFiltrationModel p M)

section

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') {d : DigitVector p} (hd : d ≠ 0)

omit [Fact p.Prime] in
theorem ae_mem_fundamental_interval {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) :=
  by bound

include hγ


include hγ' in
theorem integrable_slope_product {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := (hγ.mul hγ').2
  exact RoundingMeasureAnalysis.integrable_of_bdd_on_fundamental h (hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real) C fun μ hμ => by
    simpa [← NNReal.coe_mul] using hC ⟨μ, hμ, rfl⟩

include hd

include hγ' in
theorem F_congr_on_measure_support (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  B.F_congr_on_measure_support hγ hγ' ((ae_mem_fundamental_interval B.measure_compl_digit_interval).mono h) hd

theorem F_eq_zero_of_eq_zero_on_interval (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [F_congr_on_measure_support B hγ (hγ.smul 0) hd fun μ hμ => by simp_all, B.vector_smul_invariant hγ 0 hd,
    MetricCone.zero_smul_cone_point]

include hγ' in
theorem realization_dist_le_inf_stat {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  rw [F_eq_weighted_image _ hγ, F_eq_weighted_image _ hγ', (isometry_rank_hom_filtration_map _ _).dist_eq]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self]
  simp only [(B.B.compat_of_isDominated _ _).vector_pairing_eq_basis_pairing hd,
    ← B.B.quantile_linear_comb_normSq, mul_pow, Real.sq_sqrt measureReal_nonneg]
  change (∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂B.m) ≤ ε ^ 2 * B.m.real Set.univ
  simpa [integral_const, mul_comm] using
    (integral_mono_of_nonneg (μ := B.m) (.of_forall fun _ => sq_nonneg _) (integrable_const (ε ^ 2))
      ((ae_mem_fundamental_interval B.measure_compl_digit_interval).mono fun μ hμ => by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2))

end

section

variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ')

/-- Two distinct projective coordinates have all their admissibly weighted line filtrations in a common flat cone. -/
theorem exists_flat_cone_two_lines (h : s ≠ t) :
    ∃ 𝒦 : Set M.F, IsFlatSubcone 𝒦 ∧ ∀ γ, IsDigitWeight p γ → windowLogLinearForm B γ s ∈ 𝒦 ∧ windowLogLinearForm B γ t ∈ 𝒦 := by
  have f := ProjectivePlanePairs.is_biorthogonal_pair_projective h
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_reindex_sumSumSumComm ![projectiveDigitVector s, projectiveDigitVector t]
    ![(projectiveDigitCovector t (projectiveDigitVector s))⁻¹ • projectiveDigitCovector t, (projectiveDigitCovector s (projectiveDigitVector t))⁻¹ • projectiveDigitCovector s]
    (Fin.forall_fin_two.2 ⟨f.integrable_point_from_shifted_base.smul (inv_ne_zero f.first_diagonal_eval_ne_zero),
      f.integrable_shifted_point_from_base.smul (inv_ne_zero f.second_diagonal_eval_ne_zero)⟩)
    (by simp [f.eq₁, f.eq₂, inv_mul_cancel₀ f.first_diagonal_eval_ne_zero, inv_mul_cancel₀ f.second_diagonal_eval_ne_zero])
  exact ⟨𝒦, flat, fun γ hg => ⟨(mem γ 0 hg).1, (mem γ 1 hg).1⟩⟩

/-- This chooses infinity at a finite point and the zero coordinate at infinity. -/
def otherProjectivePoint (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty

theorem otherProjectivePoint_ne (t : OnePoint (ZMod p)) : otherProjectivePoint t ≠ t := by
  cases t <;> simp [otherProjectivePoint]

include hγ

theorem span_configuration_smul (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  simp [V, B.vector_smul_invariant hγ c (digit_basis_vector_ne_zero _), smul_box_distrib]

include hγ'

/-- Two convolution expressions supported on the same two distinct directions combine by adding weights separately in each direction. -/
theorem box_four_lines_eq_box_add_weights {β β'} (hβ : IsDigitWeight p β) (hβ' : IsDigitWeight p β') (h : s ≠ t) :
    windowLogLinearForm B γ s ⊞₂ windowLogLinearForm B γ' t ⊞₂ (windowLogLinearForm B β s ⊞₂ windowLogLinearForm B β' t) =
      windowLogLinearForm B (γ + β) s ⊞₂ windowLogLinearForm B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := exists_flat_cone_two_lines B h
  simp [B.F_add_weight_eq_box hγ hβ (projective_vector_ne_zero _), B.F_add_weight_eq_box hγ' hβ' (projective_vector_ne_zero _)]
  exact flat.box_translate_swap_middle (mem γ hγ).1 (mem γ' hγ').2 (mem β hβ).1 (mem β' hβ').2

theorem plane_add_weight_eq_box : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  have sp {w} (hw : IsDigitWeight p w) := (plane_pair_eq_box_of_ne B hw (OnePoint.coe_ne_infty 0)).1
  rw [sp (hγ.add hγ'), sp hγ, sp hγ', box_four_lines_eq_box_add_weights B hγ hγ hγ' hγ' (OnePoint.coe_ne_infty 0)]

theorem pairing_line_plane_eq_integral (t) : conePairing (windowLogLinearForm B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have h := (otherProjectivePoint_ne t).symm
  obtain ⟨𝒦, flat, mem⟩ := exists_flat_cone_two_lines B h
  rw [(plane_pair_eq_box_of_ne B hγ' h).1, flat.add _ (mem γ' hγ').1 _ (mem γ' hγ').2 _ (mem γ hγ).1]
  simp [pairing_line_line_eq_integral_ite B hγ hγ', h]

theorem dist_spans_le_twice_dist_first {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  rw [V, V, two_mul]
  refine (MetricCone.dist_box_le_sum_dist _ _ _ _).trans ?_
  gcongr <;> exact realization_dist_le_inf_stat B hγ hγ' (digit_basis_vector_ne_zero _) hε h

end

private theorem line_hyp_flat (B : DigitFiltrationModel p M) {a b : ℝ → ℝ≥0} (ha : IsDigitWeight p a) (hb : IsDigitWeight p b) {s t : OnePoint (ZMod p)}
    (h : s = t ∨ s = otherProjectivePoint t ∨ ∫ μ, (a μ * b μ : ℝ) ∂B.m = 0) :
    FlatLocus (windowLogLinearForm B b t) (hyp B b (otherProjectivePoint t)) (windowLogLinearForm B a s) ∧
      FlatLocus (windowLogLinearForm B b t) (hyp B b (otherProjectivePoint t)) (hyp B a s) := by
  unfold FlatLocus
  simp [cone_pairing_comm (hyp B a s) (windowLogLinearForm B b t), pairing_line_line_eq_integral_ite B ha hb, pairing_line_hyp_eq_integral_ite B ha hb,
  pairing_line_hyp_eq_integral_ite B hb ha, pairing_hyp_hyp_eq_integral_ite B ha hb, mul_comm (b _ : ℝ)]
  rcases h with rfl | rfl | h <;> simp [*, otherProjectivePoint_ne, (otherProjectivePoint_ne _).symm]

/-- This set collects the plane pairs and the line-hyperplane pairs arising from weights supported on fibers of the direction function. -/
def fieldOppositePairs (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, IsDigitWeight p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, IsDigitWeight p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (windowLogLinearForm B b t, hyp B b (otherProjectivePoint t))}

/-- The pairs formed from the base weights and supported directional weights constitute a mutually compatible family of opposite pairs. -/
theorem field_pairs_are_opposite (σ : ℝ → OnePoint (ZMod p)) : RelationProjectionData (fieldOppositePairs B σ) where
  opposite_pairs := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    · exact plane_filtrations_are_opposite B ha
    · exact B.opposite_pairs hb (projective_covector_is_finite _) (projective_hyp_apply_ne_zero (otherProjectivePoint_ne t))
  pairwise_split q hq := by
    -- Each pair of field components uses the same compatibility cases.
    have split : ∀ r ∈ fieldOppositePairs B σ, FlatLocus r.1 r.2 q.1 ∧ FlatLocus r.1 r.2 q.2 := by
      rcases hq with (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩) <;>
        rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
      · obtain ⟨hV, hV'⟩ := plane_pair_eq_box_of_ne B ha (OnePoint.coe_ne_infty 0)
        have k := compatible_plane_pair B ha' ha
        have box {x y} := FlatLocus.box (x := x) (y := y) (plane_filtrations_are_opposite B ha')
        exact ⟨hV ▸ box (k _).2.1 (k _).2.1, hV' ▸ box (k _).2.2 (k _).2.2⟩
      · obtain ⟨hV, hV'⟩ := plane_pair_eq_box_of_ne B ha (otherProjectivePoint_ne t').symm
        have box {x y} := FlatLocus.box (x := x) (y := y) (B.opposite_pairs hb' (projective_covector_is_finite _) (projective_hyp_apply_ne_zero (otherProjectivePoint_ne t')))
        have h := line_hyp_flat B ha hb' (t := t') (.inl rfl)
        have h' := line_hyp_flat B ha hb' (t := t') (.inr (.inl rfl))
        exact ⟨hV ▸ box h.1 h'.1, hV' ▸ box h.2 h'.2⟩
      · exact ⟨(compatible_plane_pair B ha' hb t).2.1, (compatible_plane_pair B ha' hb _).2.2⟩
      · by_cases ht : t = t'
        · subst t'
          exact ⟨(line_hyp_flat B hb hb' (.inl rfl)).1, (line_hyp_flat B hb hb' (.inr (.inl rfl))).2⟩
        have hz μ : b μ * b' μ = 0 := by grind [mul_eq_zero]
        have hz' : ∫ μ, (b μ * b' μ : ℝ) ∂B.m = 0 := by simp [← NNReal.coe_mul, hz]
        exact ⟨(line_hyp_flat B hb hb' (.inr (.inr hz'))).1, (line_hyp_flat B hb hb' (.inr (.inr hz'))).2⟩
    exact ⟨fun r hr => (split r hr).1, fun r hr => (split r hr).2⟩

theorem field_pairs_compatible_of_orthogonal {B : DigitFiltrationModel p M} {y : M.F} (h : B.IsDigitOrthogonal y) (σ) :
    IsParallelCompatible (fieldOppositePairs B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  · exact (projective_nonneg_of_digit_orthogonal ha h).compatible_plane_pair ha
  · exact (projective_nonneg_of_digit_orthogonal hb h).compatible_line_hyp_of_ne hb (otherProjectivePoint_ne t)

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ finsetBoxFold Finset.univ fun t => windowLogLinearForm B (b t) t

/-- This quadratic expression gives the pointwise contribution of the base and directional weights to the squared norm. -/
def fieldNormDensity (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)

/-- A field description is admissible when all weights are digit weights and each directional weight is supported on its assigned fiber. -/
structure IsAdmissiblePartitionPair (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    Prop where
  base : IsDigitWeight p a
  scaledMidpointDistance : ∀ t, IsDigitWeight p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

namespace IsAdmissiblePartitionPair

variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0}
  (h : IsAdmissiblePartitionPair σ a b)
  {s t : OnePoint (ZMod p)}

include h

theorem profile_span_pair_mem_preserved_pairs : V B a ∈ oppositeFamilyFlat (fieldOppositePairs B σ) :=
  (field_pairs_are_opposite B σ).stepBoxUnion_mem_sublattice (Or.inl ⟨a, h.base, rfl⟩)

theorem direction_mem_field_flat (t) : windowLogLinearForm B (b t) t ∈ oppositeFamilyFlat (fieldOppositePairs B σ) :=
  (field_pairs_are_opposite B σ).stepBoxUnion_mem_sublattice (Or.inr ⟨b t, t, h.scaledMidpointDistance t, h.supp t, rfl⟩)

theorem stepBoxUnion_mem_sublattice : field B a b ∈ oppositeFamilyFlat (fieldOppositePairs B σ) :=
  have flat := (field_pairs_are_opposite B σ).is_flat_cone_of_opposite_family
  flat.box _ (profile_span_pair_mem_preserved_pairs B h) _ (flat.finset_box_fold_mem_cone fun t _ => direction_mem_field_flat B h t)

/-- Admissible fields with the same direction function combine by pointwise addition of their base and directional weights. -/
theorem field_add_weights_eq_box (h' : IsAdmissiblePartitionPair σ a' b') :
    field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (field_pairs_are_opposite B σ).is_flat_cone_of_opposite_family
  have hL := direction_mem_field_flat B h
  have hL' := direction_mem_field_flat B h'
  simp [field, plane_add_weight_eq_box B h.base h'.base, B.F_add_weight_eq_box (h.scaledMidpointDistance _) (h'.scaledMidpointDistance _) (projective_vector_ne_zero _), flat.finset_box_fold_pointwise_box (fun t _ => hL t) fun t _ => hL' t]
  exact flat.box_translate_swap_middle (profile_span_pair_mem_preserved_pairs B h) (profile_span_pair_mem_preserved_pairs B h')
    (flat.finset_box_fold_mem_cone fun t _ => hL t) (flat.finset_box_fold_mem_cone fun t _ => hL' t)

theorem pairing_field_eq_zero_of_orthogonal {y : M.F} (hy : B.IsDigitOrthogonal y) : conePairing y (field B a b) = 0 := by
  have comm := field_pairs_are_opposite B σ
  have flat := comm.is_flat_cone_of_opposite_family.additive_cone_of_box_cone_subset (comm.is_cone_flat_pairing_eq_zero (field_pairs_compatible_of_orthogonal hy σ)) fun _ hx => hx.1
  have hV : conePairing y (V B a) = 0 := by
    have k := projective_nonneg_of_digit_orthogonal h.base hy
    obtain ⟨hv, hv'⟩ := plane_pair_eq_box_of_ne B h.base (OnePoint.coe_ne_infty 0)
    exact (DigitFiltrationModel.pairings_zero_of_opposite_nonneg (plane_filtrations_are_opposite B h.base)
      (hv ▸ pairing_box_nonneg (k _).1 (k _).1) (hv' ▸ pairing_box_nonneg (k _).2 (k _).2)).1
  exact (flat.box _ ⟨profile_span_pair_mem_preserved_pairs B h, hV⟩ _ (flat.finset_box_fold_mem_cone fun t _ =>
    ⟨direction_mem_field_flat B h t, (hy.filtrationEntropyProfile (h.scaledMidpointDistance t)).1 _ (projective_vector_ne_zero t)⟩)).2

theorem field_eq_two_lines_of_support (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = windowLogLinearForm B (a + b s) s ⊞₂ windowLogLinearForm B (a + b t) t := by
  classical
  have hz : finsetBoxFold ((Finset.univ.erase s).erase t) (fun u => windowLogLinearForm B (b u) u) = 0 :=
    finset_box_fold_eq_zero fun u hu => F_eq_zero_of_eq_zero_on_interval B (h.scaledMidpointDistance u)
      (projective_vector_ne_zero u) (h0 u (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1 (Finset.mem_erase.1 hu).1)
  have flat := (field_pairs_are_opposite B σ).is_flat_cone_of_opposite_family
  rw [field, flat.finset_box_fold_split_two hst (direction_mem_field_flat B h), hz, box_zero_right,
    (plane_pair_eq_box_of_ne B h.base hst).1,
    box_four_lines_eq_box_add_weights B h.base h.base (h.scaledMidpointDistance s) (h.scaledMidpointDistance t) hst]

theorem field_eq_plane_box_line_of_support (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ windowLogLinearForm B (b s) s := by
  have flat := (field_pairs_are_opposite B σ).is_flat_cone_of_opposite_family
  rw [field, flat.finset_box_fold_eq_of_unique_nonzero (u := fun u => windowLogLinearForm B (b u) u) (Finset.mem_univ s) (direction_mem_field_flat B h s)
    fun u _ hu => F_eq_zero_of_eq_zero_on_interval B (h.scaledMidpointDistance u) (projective_vector_ne_zero u) (h0 u hu)]

/-- Uniform errors in the base and directional weights bound the distance between admissible fields by the stated cardinality and measure factors. -/
theorem dist_field_le_uniform_weight_error {σ'} (h' : IsAdmissiblePartitionPair σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) :
    dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  rw [field, field, add_mul]
  refine (MetricCone.dist_box_le_sum_dist _ _ _ _).trans (add_le_add (dist_spans_le_twice_dist_first B h.base h'.base hε ha) ?_)
  refine (dist_finset_box_fold_le_sum _ _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun t _ =>
    realization_dist_le_inf_stat B (h.scaledMidpointDistance t) (h'.scaledMidpointDistance t) (projective_vector_ne_zero t) hε (hb t)

theorem integrable_field_norm_density {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => fieldNormDensity (a μ) fun t => b t μ) m :=
  ((integrable_slope_product h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((integrable_slope_product (h.scaledMidpointDistance t) h.base hm).const_mul 2).add (integrable_slope_product (h.scaledMidpointDistance t) (h.scaledMidpointDistance t) hm))

/-- An admissible field has squared norm given by the integral of its pointwise quadratic norm density. -/
theorem norm_sq_field_eq_integral : radialNorm (field B a b) ^ 2 = ∫ μ, fieldNormDensity (a μ) (fun t => b t μ) ∂B.m := by
  have flat := (field_pairs_are_opposite B σ).is_flat_cone_of_opposite_family
  have hL := direction_mem_field_flat B h
  have hb := h.scaledMidpointDistance
  have I {γ γ'} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') := integrable_slope_product hγ hγ' B.measure_compl_digit_interval
  have hab t : Integrable (fun μ => 2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ) B.m := ((I (hb t) h.base).const_mul 2).add (I (hb t) (hb t))
  have hVV : radialNorm (V B a) ^ 2 = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m := by
    rw [(plane_pair_eq_box_of_ne B h.base (OnePoint.coe_ne_infty 0)).1, radial_norm_sq_box, ← cone_pairing_self, ← cone_pairing_self]
    simp [pairing_line_line_eq_integral_ite B h.base h.base, two_mul]
  have hSS t : conePairing (finsetBoxFold Finset.univ fun t => windowLogLinearForm B (b t) t) (windowLogLinearForm B (b t) t) = ∫ μ, (b t μ : ℝ) * b t μ ∂B.m := by
    classical
    rw [cone_pairing_comm, flat.pairing_finset_box_fold (hL t) fun u _ => hL u]
    simp [pairing_line_line_eq_integral_ite B (hb t) (hb _)]
  rw [field, radial_norm_sq_box, hVV, ← cone_pairing_self, flat.pairing_finset_box_fold (flat.finset_box_fold_mem_cone fun t _ => hL t) fun t _ => hL t,
    flat.pairing_finset_box_fold (profile_span_pair_mem_preserved_pairs B h) fun t _ => hL t]
  simp [fieldNormDensity, hSS, cone_pairing_comm (V B a), pairing_line_plane_eq_integral B (hb _) h.base]
  rw [integral_add ((I h.base h.base).const_mul 2) (integrable_finsetSum _ fun t _ => hab t), integral_const_mul,
    integral_finsetSum _ fun t _ => hab t]
  simp [integral_add ((I (hb _) h.base).const_mul 2) (I (hb _) (hb _)), integral_const_mul, Finset.sum_add_distrib, Finset.mul_sum]
  ring

end IsAdmissiblePartitionPair


def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)

/-- The nonnegative function vanishes at zero and satisfies the stated Lipschitz bound. -/
structure IsZeroLipschitz (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  nonexpansive : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}

theorem coe_hom_of_nonneg (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  simp [hom, Real.coe_toNNReal _ hμ]

theorem coe_div_toNNReal_of_nonneg (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  simp_all

theorem hom_smul_indicator_coordinate (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I <;> rcases eq_or_ne μ.toNNReal 0 with h | h <;>
    simp [hom, hI, h, h0, mul_comm]

namespace IsZeroLipschitz

variable (h : IsZeroLipschitz k f)

include h

theorem abs_sub_hom_le (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  simp only [coe_hom_of_nonneg hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  have h' := h.nonexpansive (γ μ / μ.toNNReal) (γ' μ / μ.toNNReal)
  simp only [coe_div_toNNReal_of_nonneg hμ.le, ← sub_div, abs_div, abs_of_pos hμ] at h'
  exact (mul_le_mul_of_nonneg_left h' hμ.le).trans_eq (by field_simp)

omit [Fact p.Prime] in
theorem isDigitWeight_hom (hγ : IsDigitWeight p γ) : IsDigitWeight p (hom f γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨measurable_real_toNNReal.mul
    ((LipschitzWith.of_dist_le_mul fun ω ω' => by simpa only [NNReal.dist_eq] using h.nonexpansive ω ω').continuous.measurable.comp (hγ.1.div measurable_real_toNNReal)), k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (by simpa [hom, h.zero, abs_of_nonneg, ← NNReal.coe_le_coe] using h.abs_sub_hom_le (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1) : hom f γ μ ≤ k * γ μ).trans
    (by gcongr
        aesop)

theorem hom_add_of_pointwise_disjoint (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.mp (h0 μ) with h0 | h0 <;> simp [hom, h0, h.zero]

theorem hom_indicator_eq_indicator_hom (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases μ ∈ S <;> simp [hom, *, h.zero]

end IsZeroLipschitz

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))

def baseTower (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - uniformLimitScore N ω) / 2

open Classical in
def scaledMidpointDistance (ω : ℝ≥0) : ℝ≥0 := if uniformLimitMap N ω s = t then uniformLimitScore N ω else 0

theorem residual_le_card_mul_weight (ω : ℝ≥0) : uniformLimitScore N ω ≤ N.card * ω := by
  simpa using limit_score_le_sum_weights N (fun _ => ω)

theorem residual_zero_weight : uniformLimitScore N 0 = 0 := by
  simpa using residual_le_card_mul_weight N 0

theorem abs_sub_residual_le (ω ω' : ℝ≥0) : |(uniformLimitScore N ω : ℝ) - uniformLimitScore N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using abs_limit_score_sub_le N (fun _ => ω) (fun _ => ω')

theorem coe_base_coefficient (ω : ℝ≥0) : (baseTower N ω : ℝ) = (N.card * ω - uniformLimitScore N ω) / 2 := by
  simp [baseTower, NNReal.coe_sub (residual_le_card_mul_weight N ω)]

theorem zero_lipschitz_base_coefficient : IsZeroLipschitz N.card (baseTower N) := by
  refine ⟨by simp [baseTower], fun ω ω' => ?_⟩
  rw [coe_base_coefficient, coe_base_coefficient, NNReal.coe_natCast, abs_le]
  have hl := abs_le.mp (abs_sub_residual_le N ω ω')
  constructor <;> nlinarith [hl.1, hl.2, mul_le_mul_of_nonneg_left (le_abs_self ((ω : ℝ) - ω')) (Nat.cast_nonneg N.card),
    mul_le_mul_of_nonneg_left (neg_abs_le ((ω : ℝ) - ω')) (Nat.cast_nonneg N.card)]

/-- A change in the selected direction bounds the residual by the weight difference times the input cardinality. -/
theorem residual_le_of_direction_ne {ω ω' : ℝ≥0} (h : uniformLimitMap N ω s ≠ uniformLimitMap N ω' s) :
    (uniformLimitScore N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have hL := abs_le.mp (abs_sub_residual_le N ω ω')
  rcases limit_scores_sum_le_of_maps_ne N _ _ (fun e => h (congrFun e s)) with hm | hsum
  · rw [min_eq_iff] at hm
    rcases hm with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp_all <;> linarith
  · simp at hsum
    linarith

theorem zero_lipschitz_direction_coefficient : IsZeroLipschitz N.card (scaledMidpointDistance N s t) := by
  refine ⟨by simp [scaledMidpointDistance, residual_zero_weight], fun ω ω' => ?_⟩
  rw [NNReal.coe_natCast]
  unfold scaledMidpointDistance
  split_ifs with h h' h'
  · exact abs_sub_residual_le N ω ω'
  · simpa using residual_le_of_direction_ne N s (h ▸ Ne.symm h')
  · simpa [abs_sub_comm] using residual_le_of_direction_ne N s (ω := ω') (ω' := ω) (h' ▸ Ne.symm h)
  · simp
    positivity

theorem direction_of_hom_residual_ne_zero (h : hom (scaledMidpointDistance N s t) γ μ ≠ 0) :
    γ μ ≠ 0 ∧ uniformLimitMap N (γ μ / μ.toNNReal) s = t := by
  unfold hom scaledMidpointDistance at h
  exact ⟨fun h0 => h (by simp [h0, residual_zero_weight]), by_contra fun ht => h (by simp_all)⟩

theorem direction_coeff_eq_residual_or_zero {ω : ℝ≥0} (h : 0 < uniformLimitScore N ω → uniformLimitMap N ω s = t) :
    scaledMidpointDistance N s t ω = uniformLimitScore N ω ∧ ∀ u, u ≠ t → scaledMidpointDistance N s u ω = 0 := by
  classical
  by_cases h0 : uniformLimitScore N ω = 0
  · simp [scaledMidpointDistance, h0]
  simp [scaledMidpointDistance, h (pos_iff_ne_zero.2 h0)]
  grind

section

variable (hp : 7 ≤ p)

include hp

theorem natCast_ne_of_lt_seven {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := by
  rwa [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem three_point_card : (projectiveTestNodes p).card = 3 := by
  have h (a b : ℕ) (hab : a ≠ b := by decide) (ha : a < 7 := by decide) (hb : b < 7 := by decide) := natCast_ne_of_lt_seven hp hab ha hb
  rw [projectiveTestNodes, Finset.card_map]
  exact Finset.card_eq_three.mpr
    ⟨0, 2, 3, by simpa using h 0 2, by simpa using h 0 3, by aesop, rfl⟩

theorem six_ne_two_projective : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := OnePoint.coe_injective.ne (by
  simpa using natCast_ne_of_lt_seven hp (a := 6) (b := 2) (by decide) (by decide) (by decide))

/-- The three-point residual based at six is distributed between directions six and two, with zero coefficients at every other direction. -/
theorem three_point_split_directions (ω : ℝ≥0) :
    scaledMidpointDistance (projectiveTestNodes p) (6 : ZMod p) (6 : ZMod p) ω + scaledMidpointDistance (projectiveTestNodes p) (6 : ZMod p) (2 : ZMod p) ω =
            uniformLimitScore (projectiveTestNodes p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) →
        scaledMidpointDistance (projectiveTestNodes p) (6 : ZMod p) u ω = 0 := by
  classical
  by_cases hz : uniformLimitScore (projectiveTestNodes p) ω = 0
  · simp [scaledMidpointDistance, hz]
  rcases uniform_limit_map_six_cases ω hp (pos_iff_ne_zero.2 hz) with h | h <;>
    simp [scaledMidpointDistance, h, six_ne_two_projective hp, (six_ne_two_projective hp).symm] <;> grind

/-- Within the middle regime the three-point residual is the minimum of two affine functions and the selected direction stays fixed. -/
theorem middle_regime_residual {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (uniformLimitScore (projectiveTestNodes p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ uniformLimitMap (projectiveTestNodes p) ω s = s := by
  have hc := three_point_card hp
  rcases le_total ω 1 with hω | hω
  · obtain ⟨hd, hφ⟩ := uniform_limit_lower_and_map (projectiveTestNodes p) ω (by simpa [hc] using h₁.le) hω
    norm_num [hc] at hd
    exact ⟨by rw [hd, min_eq_left (by linarith)],
      congrFun (hφ (by linarith)) s⟩
  · obtain ⟨hd, hφ⟩ := three_limit_upper_and_map (projectiveTestNodes p) ω hc hω
      (by linarith)
    exact ⟨by rw [hd, min_eq_right (by linarith)],
      congrFun (hφ (by linarith)) s⟩

/-- Outside the middle regime and within the given prime-scaled range, five times the three-point residual is at most three times the weight. -/
theorem five_residual_le_of_outside_middle {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p)
    (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) : 5 * (uniformLimitScore (projectiveTestNodes p) ω : ℝ) ≤ 3 * ω := by
  have hLowerEndpoint : (1 : ℝ) ≤ p := by nlinarith
  have key := five_mul_three_limit_le_three_mul (projectiveTestNodes p) ω (three_point_card hp) fun i ⟨hi1, hSecondIndexCondition⟩ => by
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have hle : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hLowerEndpoint (by omega)
      rw [zpow_neg_one] at hle
      have := inv_mul_cancel_left₀ (by positivity : (p : ℝ) ≠ 0) (ω : ℝ)
      nlinarith
    · exact h (by simp_all)
    · have hle : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ hLowerEndpoint (by omega)
      rw [zpow_one] at hle
      linarith
  simpa

end

end ProjectiveDigit
end Shukta.DigitFiltrations
end
end
end
end

section
section
@[expose] public section
noncomputable section

open scoped NNReal

namespace Shukta.DigitFiltrations.ProjectiveDigit

open Filter MetricCone

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ g2 : ℝ → ℝ≥0}

/-- This constructs the fiber output from its normalized base and directional coefficients. -/
def fiberField (γ : ℝ → ℝ≥0) : M.F := field B (hom (baseTower N) γ) fun t => hom (scaledMidpointDistance N s t) γ

/-- This selects the projective output direction at each coordinate using the normalized weight there. -/
def fiberDirection (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := uniformLimitMap N (γ μ / μ.toNNReal) s

theorem admissible_field_of_agree_on_support (hg : IsDigitWeight p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = g2 μ) :
    IsAdmissiblePartitionPair (fiberDirection N s g2) (hom (baseTower N) γ) fun t => hom (scaledMidpointDistance N s t) γ := by
  refine ⟨(zero_lipschitz_base_coefficient N).isDigitWeight_hom hg,
    fun t ↦ (zero_lipschitz_direction_coefficient N s t).isDigitWeight_hom hg, fun t μ hm ↦ ?_⟩
  obtain ⟨h0, ht⟩ := direction_of_hom_residual_ne_zero N s t hm
  simpa only [fiberDirection, ← h μ h0] using ht

theorem admissible_fiber_field (hγ : IsDigitWeight p γ) : IsAdmissiblePartitionPair (fiberDirection N s γ) (hom (baseTower N) γ) fun t => hom (scaledMidpointDistance N s t) γ := admissible_field_of_agree_on_support N s hγ fun _ _ ↦ rfl

/-- Disjoint weights split the fiber field even in the presence of an orthogonal perturbation. -/
theorem fiber_field_add_of_disjoint (hg : IsDigitWeight p γ) (hg2 : IsDigitWeight p g2) (h0 : ∀ μ, γ μ * g2 μ = 0)
    {y : M.F} (hy : B.IsDigitOrthogonal y) :
    fiberField B N s (γ + g2) ⊞₂ y = fiberField B N s γ ⊞₂ (fiberField B N s g2 ⊞₂ y) := by
  have h1 := admissible_field_of_agree_on_support N s hg (g2 := γ + g2) fun μ hm ↦
    by simp [(mul_eq_zero.mp (h0 μ)).resolve_left hm]
  have h2 := admissible_field_of_agree_on_support N s hg2 (g2 := γ + g2) fun μ hm ↦
    by simp [(mul_eq_zero.mp (h0 μ)).resolve_right hm]
  have e : fiberField B N s (γ + g2) = fiberField B N s γ ⊞₂ fiberField B N s g2 := by
    simp only [fiberField, ← h1.field_add_weights_eq_box B h2, (zero_lipschitz_base_coefficient N).hom_add_of_pointwise_disjoint h0]
    congr 1
    exact funext fun t ↦ (zero_lipschitz_direction_coefficient N s t).hom_add_of_pointwise_disjoint h0
  rw [e]
  exact oppositeFamilyFlat.box_assoc_on_compatible_points (h1.stepBoxUnion_mem_sublattice B)
    (oppositeFamilyFlat.pairCompatibility (h2.stepBoxUnion_mem_sublattice B))
    (field_pairs_compatible_of_orthogonal hy _)

/-- A weight proportional to a coordinate indicator yields an explicit fiber field with one plane term and one residual line term. -/
theorem fiber_field_smul_coordinate_indicator {I : Set ℝ} (hg : IsDigitWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    fiberField B N s (ω • γ) = baseTower N ω • V B γ ⊞₂ uniformLimitScore N ω • windowLogLinearForm B γ (uniformLimitMap N ω s) := by
  subst hI
  have hd t := hom_smul_indicator_coordinate _ (zero_lipschitz_direction_coefficient N s t).zero ω I
  rw [fiberField, (admissible_fiber_field N s (hg.smul ω)).field_eq_plane_box_line_of_support B (s := uniformLimitMap N ω s) ?_]
  · simp [hom_smul_indicator_coordinate _ (zero_lipschitz_base_coefficient N).zero, hd,
      scaledMidpointDistance, span_configuration_smul B hg, windowLogLinearForm, B.vector_smul_invariant hg, projective_vector_ne_zero]
  · intro u hu μ _
    simp [hd, scaledMidpointDistance, hu.symm]

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.IsDigitOrthogonal (y v))

/-- The fiber of the perturbed projective lines equals the convolution of the coefficient field with the fiber of the perturbations. -/
def HasFiberFieldExpansion (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  realPlaceFourierKernel p N (fun v => windowLogLinearForm B γ v ⊞₂ y v) s = fiberField B N s γ ⊞₂ realPlaceFourierKernel p N y s

include hy

/-- The fiber field expansion extends across addition of a scaled coordinate indicator disjoint from a weight with an existing expansion. -/
theorem HasFiberFieldExpansion.fiber_expansion_add_disjoint_indicator {I : Set ℝ} (hg : IsDigitWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hg2 : IsDigitWeight p g2) (h0 : ∀ μ, g2 μ * γ μ = 0) (h : HasFiberFieldExpansion B N s y g2) : HasFiberFieldExpansion B N s y (ω • γ + g2) := by
  have hw := hg.smul ω
  have hd μ : (ω • γ) μ * g2 μ = 0 := by simp [mul_assoc, mul_comm (γ μ), h0 μ]
  let u v := windowLogLinearForm B g2 v ⊞₂ y v
  let z v := ω • projectivePointFiltration B γ v ⊞₂ u v
  let f w := realPlaceFourierKernel (M := M) p N w s
  have hn := plane_filtrations_are_opposite B hg
  have hp c v := (compatible_plane_pair B hg hg v).1.smul c
  have hu v hv :=
    (projective_nonneg_of_disjoint_weights hg2 hg h0 v).box (projective_nonneg_of_digit_orthogonal hg (hy v hv))
  have hc v hv := (hu v hv).compatible_plane_pair hg
  have hs (c : NNReal) v := congrArg (c • ·) (point_box_half_plane_eq_components B hg v).1
  simp only [smul_box_distrib, smul_smul, mul_one_div] at hs
  have hf v (hv : v ∈ N) : windowLogLinearForm B (ω • γ + g2) v ⊞₂ y v = z v ⊞₂ (ω / 2) • V B γ := by
    have hl {w} (h : IsDigitWeight p w) :=
      (field_pairs_are_opposite B (fun _ ↦ v)).stepBoxUnion_mem_sublattice
        (Or.inr ⟨w, v, h, fun _ _ ↦ rfl, rfl⟩)
    rw [← box_smul_opposite_right_comm hn (hp ω v) (hc v hv), hs]
    simp only [windowLogLinearForm, B.F_add_weight_eq_box hw hg2 (projective_vector_ne_zero v),
      ← B.vector_smul_invariant hg ω (projective_vector_ne_zero v)]
    exact oppositeFamilyFlat.box_assoc_on_compatible_points (hl hw) (oppositeFamilyFlat.pairCompatibility (hl hg2))
      (field_pairs_compatible_of_orthogonal (hy v hv) _)
  let E := primePointEmbedding (K := PrimeFieldClosure p) p
  have hshift := projective_conv_box_smul_common p (N.map E) (z ∘ Function.invFun E) (E s) hn
    (Finset.forall_mem_map.2 fun a ha ↦ by
      simpa [E] using hn.is_split_along_iff_flat_locus.mpr ((hp ω a).box hn (hc a ha))) (fun _ ↦ ω / 2)
  simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul] at hshift
  change f (fun v ↦ z v ⊞₂ (ω / 2) • V B γ) = f z ⊞₂ _ at hshift
  have hm := conv_smul_line_box_eq p (total_valuation_eq_one B) (is_projective_family hg hI) N
    (u ∘ Function.invFun E) (fun v hv ↦ by simpa [E] using (hu v hv).midpoint_family_compatible hg)
    (fun _ ↦ ω) (fun _ ↦ ω) (fun _ _ ↦ rfl) s
  simp only [Function.comp_apply, E, invFun_prime_field_point_apply] at hm
  change f z = _ ⊞₂ f u at hm
  change f u = _ ⊞₂ f y at h
  change f _ = _
  rw [show f _ = f _ from fiber_congr_on_finset N s hf, hshift, hm,
    fiber_field_add_of_disjoint B N s hw hg2 hd (B.is_fiber_cone_digit_orthogonal.fib N y s hy),
    ← h, fiber_field_smul_coordinate_indicator B N s hg hI ω, ← hs,
    cone_box_comm (baseTower N ω • V B γ), (FlatLocus.box_smul_opposite_cancel hn (hp _ _) _ _).1,
    ← box_smul_opposite_right_comm hn (hp _ _) (fiber_compatible_of_entries N s hn hc),
    baseTower, tsub_div, add_tsub_cancel_of_le (div_le_div_of_nonneg_right (residual_le_card_mul_weight N ω) (by positivity)), mul_div_assoc]

omit hy [Fact p.Prime] in
/-- A digit weight on the prime interval admits a finite measurable integer quantization after division by the coordinate, with uniform error bounded by mesh times prime. -/
theorem exists_quantized_digit_weight (hγ : IsDigitWeight p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have := hγ.1.coe_nnreal_real
  refine ⟨fun μ ↦ ⌊(γ μ : ℝ) / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    by fun_prop, fun μ hm ↦ ?_⟩
  have hp : 0 < (δ : ℝ) * μ := mul_pos hδ (zero_lt_one.trans_le hm.1)
  refine ⟨Nat.lt_succ_of_le (Nat.floor_le_floor ?_), ?_⟩
  · gcongr
    · exact NNReal.coe_le_coe.mpr (hC ⟨μ, hm, rfl⟩)
    · exact le_mul_of_one_le_right (by positivity) hm.1
  · rw [mul_assoc, natCast_floor_eq_intCast_floor (by positivity), abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ hp)]
    exact (Int.sub_floor_div_mul_lt _ hp).le.trans (mul_le_mul_of_nonneg_left hm.2.le (by positivity))

/-- Every digit weight has the fiber field expansion when all perturbations are digit orthogonal. -/
theorem has_fiber_field_expansion (hg : IsDigitWeight p γ) : HasFiberFieldExpansion B N s y γ := by
  let F w := realPlaceFourierKernel p N (fun v ↦ windowLogLinearForm B w v ⊞₂ y v) s
  let G w := fiberField B N s w ⊞₂ realPlaceFourierKernel p N y s
  change F γ = G γ
  refine eq_of_forall_dist_le fun ε he ↦ ?_
  let R := √(B.m.real Set.univ)
  obtain ⟨d, hd, hb⟩ := exists_pos_mul_lt he (((3 : ℝ) + Fintype.card (OnePoint (ZMod p))) * N.card * p * R)
  let δ := d.toNNReal
  obtain ⟨κ, n, hκ, hk⟩ := exists_quantized_digit_weight hg (δ := δ) (Real.toNNReal_pos.mpr hd)
  let w n μ := if κ μ < n then (κ μ : NNReal) * δ * μ.toNNReal else 0
  have simple n : IsDigitWeight p (w n) ∧ F (w n) = G (w n) := by
    induction n with
    | zero =>
      have hw : w 0 = 0 := by funext μ; simp [w]
      have hz v := F_eq_zero_of_eq_zero_on_interval B (show IsDigitWeight p 0 from .const 0)
        (projective_vector_ne_zero v) fun _ _ ↦ rfl
      have e : fiberField B N s 0 = 0 := by
        simpa [(zero_lipschitz_base_coefficient N).zero, residual_zero_weight, zero_smul_cone_point, box_zero_right] using
          fiber_field_smul_coordinate_indicator B N s (IsDigitWeight.const 0) (Set.indicator_empty _).symm 0
      exact hw ▸ ⟨.const 0, by simp [F, G, windowLogLinearForm, hz, e]⟩
    | succ n ih =>
      let I := κ ⁻¹' {n}
      have e : w (n + 1) = ((n : NNReal) * δ) • I.indicator Real.toNNReal + w n := by
        funext μ
        simp only [w, Nat.lt_succ_iff_lt_or_eq]
        by_cases hm : κ μ = n <;> simp [I, hm]
      have hi := IsDigitWeight.identityHom.nonneg_memLp_indicator (p := p) (hκ (measurableSet_singleton n))
      rw [e]
      exact ⟨(hi.smul _).add ih.1,
        HasFiberFieldExpansion.fiber_expansion_add_disjoint_indicator B N s hy hi rfl _ ih.1
          (fun μ ↦ by by_cases hm : κ μ = n <;> simp [w, hm]) ih.2⟩
  obtain ⟨hw, hf⟩ := simple n
  have h μ (hm : μ ∈ Set.Ico 1 (p : ℝ)) : |(γ μ : ℝ) - w n μ| ≤ δ * p := by
    obtain ⟨hl, hb⟩ := hk μ hm
    simpa [w, hl, Real.coe_toNNReal _ (zero_le_one.trans hm.1)] using hb
  have db (a b c : M.F) : dist (a ⊞₂ c) (b ⊞₂ c) ≤ dist a b := by
    simpa using dist_box_le_sum_dist a c b c
  have hl : dist (F γ) (F (w n)) ≤ N.card * (δ * p * R) :=
    (dist_fiber_le_sum_dist N s).trans (by
      simpa only [nsmul_eq_mul] using N.sum_le_card_nsmul _ _ fun v _ ↦
        (db _ _ _).trans (realization_dist_le_inf_stat B hg hw (projective_vector_ne_zero v) (by positivity) h))
  have key f (hf : IsZeroLipschitz N.card f) μ (hm : μ ∈ Set.Ico 1 (p : ℝ)) :
      |(hom f γ μ : ℝ) - hom f (w n) μ| ≤ N.card * (δ * p) :=
    (hf.abs_sub_hom_le (zero_lt_one.trans_le hm.1)).trans
      (by simpa using mul_le_mul_of_nonneg_left (h μ hm) (Nat.cast_nonneg _))
  have hr : dist (G γ) (G (w n)) ≤ _ :=
    (db _ _ _).trans ((admissible_fiber_field N s hg).dist_field_le_uniform_weight_error B
      (admissible_fiber_field N s hw) (by positivity) (key _ (zero_lipschitz_base_coefficient N))
      fun t ↦ key _ (zero_lipschitz_direction_coefficient N s t))
  rw [← hf] at hr
  refine (dist_triangle_right ..).trans ((add_le_add hl hr).trans_eq ?_ |>.trans hb.le)
  dsimp only [δ]
  rw [Real.coe_toNNReal _ hd.le]
  ring

omit hy in
theorem fiber_projective_lines_eq_field (hγ : IsDigitWeight p γ) : realPlaceFourierKernel p N (windowLogLinearForm B γ) s = fiberField B N s γ := by
  simpa only [HasFiberFieldExpansion, box_zero_right, fiber_zero_family] using
    has_fiber_field_expansion B N s (y := fun _ ↦ 0) (fun _ _ ↦ B.is_fiber_cone_digit_orthogonal.cone.zero) hγ

omit hy in
theorem exists_measure_of_antitone_slices {d d' : DigitVector p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : DigitFiltrationModel p M, B'.m = B.m ∧
    (∀ y, B.IsDigitOrthogonal y → B'.IsDigitOrthogonal y) ∧ ∀ γ, IsDigitWeight p γ → ∀ v, B.F γ (projectiveLineVector p d d' v) = windowLogLinearForm B' γ v := by
  obtain ⟨φ, hf, hφ⟩ := exists_finite_biorthogonal_covectors ![d, d'] hd
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame _ φ hf hφ
  let C : DigitFiltrationModel p M :=
    { B with
      φ := B.φ.comp (B.a.hom g)
      subspaceRank := fun ι _ S => (B.subspaceRank ι _).trans (B.a.subspaceRank g ι S) }
  have hF γ {v} (hv : v ≠ 0) : C.F γ v = B.F γ (g.1 v) := by
    unfold DigitFiltrationModel.F
    split_ifs with h
    · exact congrArg (mapDigitModel B) ((B.B.filtrationEntropyProfile ⟨γ, h⟩).vector_equivariant g v hv)
    · rfl
  refine ⟨C, rfl, fun y hy v ψ hψ hv ↦ ?_, fun γ _ v ↦ ?_⟩
  · have hH : C.H 1 ψ = B.H 1 (contragredientAction g ψ) := by
      unfold DigitFiltrationModel.H
      split_ifs with h
      · exact congrArg (mapDigitModel B) ((B.B.filtrationEntropyProfile ⟨1, h⟩).covector_equivariant g ψ hψ)
      · rfl
    rw [hF 1 (fun h ↦ hv (by rw [h, map_zero])), hH]
    exact hy _ _ (hψ.contragredientAction g) (by simpa using hv)
  · have h0 : g.1 (e p 0) = d := (hg 0).1
    have h1 : g.1 (e p 1) = d' := (hg 1).1
    change _ = C.F γ (projectiveDigitVector v)
    rw [hF γ (projective_vector_ne_zero v)]
    congr 1
    cases v <;> simp [projectiveDigitVector, projectiveLineVector, h0, h1]

end Shukta.DigitFiltrations.ProjectiveDigit

namespace Shukta.DigitFiltrations

set_option linter.unusedSectionVars false

open MeasureTheory MetricCone Real Set NNReal
open intervalIntegral hiding integral_indicator

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)

/-- This gives the upper endpoint of the digit window at the specified width and scale. -/
def windowUpperEndpoint (η l : ℝ) : ℝ := l * (1 + η / 2)

/-- This is the logarithm of the ratio of the window's upper and lower scaling factors. -/
def windowLogWidth (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))

def truncateAtLevel (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (windowUpperEndpoint η l)

def thetaSeries (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal

/-- This is the upper endpoint of the digit window viewed as a nonnegative real. -/
def windowUpperNNReal (η l : ℝ) : ℝ≥0 := (windowUpperEndpoint η l).toNNReal

/-- This nonnegative tent function is the positive part of the minimum of two affine distances from the window endpoints. -/
def windowBump (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (windowUpperEndpoint η l - μ) (2 * μ - 2 * lo η l)).toNNReal

/-- This is the nonnegative indicator of the open digit window. -/
def windowIndicator (η l : ℝ) : ℝ → ℝ≥0 := (truncateAtLevel η l).indicator 1

structure FlatLocus (p : ℕ) (η l : ℝ) : Prop where
  seven_le_prime : 7 ≤ p
  width_pos : 0 < η
  width_lt_one_quarter : η < 1 / 4
  one_le_window_lower : 1 ≤ lo η l
  hip : windowUpperEndpoint η l ≤ p

/-- The digit window constraints imply that its central scale is at least one. -/
theorem FlatLocus.scale_at_least_one {p : ℕ} {η l : ℝ} (h : FlatLocus p η l) : 1 ≤ l := by
  cases h
  unfold lo at *
  nlinarith


variable {p : ℕ} [Fact p.Prime]

private theorem FlatLocus.lower_endpoint_pos_and_le_upper {η l : ℝ} (h : FlatLocus p η l) : 0 < lo η l ∧ lo η l ≤ windowUpperEndpoint η l := by
  cases h
  unfold lo windowUpperEndpoint at *
  constructor <;> nlinarith

theorem isDigitWeight_windowIndicator (η l : ℝ) : IsDigitWeight p (windowIndicator η l) := (IsDigitWeight.const 1).nonneg_memLp_indicator measurableSet_Ioo

theorem isDigitWeight_windowBump (η l : ℝ) : IsDigitWeight p (windowBump η l) := by
  have h : Continuous (windowBump η l) := by fun_prop [windowBump]
  exact ⟨h.measurable, (isCompact_Icc.bddAbove_image h.continuousOn).mono
    (image_mono Ico_subset_Icc_self)⟩

private theorem integral_window_log_measure_eq {η l : ℝ} (h : FlatLocus p η l) (f : ℝ → ℝ) :
    ∫ μ, (truncateAtLevel η l).indicator f μ ∂logDigitMeasure p = ∫ μ in lo η l..windowUpperEndpoint η l, μ⁻¹ * f μ := by
  rcases h.lower_endpoint_pos_and_le_upper with ⟨ha, hab⟩
  erw [truncateAtLevel, integral_indicator measurableSet_Ioo,
    logDigitMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (by simp) _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (show Ioo _ _ ⊆ Ico 1 (p : ℝ) from
      fun _ hx ↦ ⟨h.one_le_window_lower.trans hx.1.le, hx.2.trans_le h.hip⟩),
    integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    simp [ENNReal.toReal_ofReal (inv_nonneg.mpr (ha.trans hx.1).le)]

/-- The zeroth, first, and second window moments under the logarithmic measure have explicit endpoint formulas. -/
theorem FlatLocus.integrals_window_indicator_moments {η l : ℝ} (h : FlatLocus p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂logDigitMeasure p = windowLogWidth η ∧
    ∫ μ, μ * (windowIndicator η l μ : ℝ) ∂logDigitMeasure p = windowUpperEndpoint η l - lo η l ∧
    ∫ μ, μ ^ 2 * (windowIndicator η l μ : ℝ) ∂logDigitMeasure p = (windowUpperEndpoint η l ^ 2 - lo η l ^ 2) / 2 := by
  rcases h.lower_endpoint_pos_and_le_upper with ⟨ha, hab⟩
  have hw (f : ℝ → ℝ) : (fun x ↦ f x * windowIndicator η l x) =
      (truncateAtLevel η l).indicator f := by
    ext
    simp [windowIndicator, indicator, apply_ite toReal]
  refine ⟨?_, ?_, ?_⟩
  · have e := integral_window_log_measure_eq h 1
    simp [← hw, integral_inv_of_pos ha (ha.trans_le hab)] at e
    rw [e, lo, windowUpperEndpoint, mul_div_mul_left _ _ (by linarith [h.scale_at_least_one])]
    rfl
  erw [hw id, integral_window_log_measure_eq h, ← integral_one]
  swap
  rw [hw (· ^ 2), integral_window_log_measure_eq h, ← integral_id]
  all_goals
    apply integral_congr
    intro x hx
    have := ha.trans_le (uIcc_of_le hab ▸ hx).1
    dsimp
    field_simp

/-- The bump is at most half the width times the scale and is positive exactly inside the open window. -/
theorem FlatLocus.bump_le_and_pos_iff_mem {η l : ℝ} (h : FlatLocus p η l) (μ : ℝ) :
    (windowBump η l μ : ℝ) ≤ η * l / 2 ∧ (0 < windowBump η l μ ↔ μ ∈ truncateAtLevel η l) := by
  have := mul_pos h.width_pos (zero_lt_one.trans_le h.scale_at_least_one)
  simp [windowBump, truncateAtLevel, toNNReal_pos, lo, windowUpperEndpoint]
  grind

/-- The logarithmic width lies between half the width parameter and the parameter itself, and its exponential is at most one plus that parameter. -/
theorem FlatLocus.window_log_width_bounds {η l : ℝ} (h : FlatLocus p η l) : η / 2 ≤ windowLogWidth η ∧ windowLogWidth η ≤ η ∧ Real.exp
    (windowLogWidth η) ≤ 1 + η := by
  cases h
  have hd : 0 < 1 - η / 4 := by linarith
  have hx := div_pos (show 0 < 1 + η / 2 by positivity) hd
  have hu := (div_le_iff₀ hd).2 (show 1 + η / 2 ≤ (1 + η) * _ by nlinarith)
  refine ⟨le_trans ?_ (one_sub_inv_le_log_of_pos hx),
    (log_le_sub_one_of_pos hx).trans (by linarith), (exp_log hx).le.trans hu⟩
  field_simp
  nlinarith

/-- The squared positive shortfall from the scaled window bump has logarithmic integral at most the squared scale divided by the multiplier. -/
theorem FlatLocus.integral_bump_shortfall_sq_le {η l : ℝ} (h : FlatLocus p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in truncateAtLevel η l, (max (l - ρ * windowBump η l μ) 0) ^ 2 ∂logDigitMeasure p ≤ l ^ 2 / ρ := by
  have hl := h.scale_at_least_one
  rcases h.lower_endpoint_pos_and_le_upper with ⟨ha, hab⟩
  set a := lo η l
  set b := windowUpperEndpoint η l
  let c := 2 * ρ / l
  erw [← integral_indicator measurableSet_Ioo, integral_window_log_measure_eq h]
  -- Bound the squared shortfall by one exponential from each endpoint.
  trans ∫ x in a..b, a⁻¹ * l ^ 2 * (exp (2 * c * a - 2 * c * x) + exp (c * x - c * b))
  · apply integral_mono_on hab
    · exact ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop (disch := grind) [windowBump])
    · exact Continuous.intervalIntegrable (by fun_prop) ..
    rintro x ⟨hx, -⟩
    rw [mul_assoc]
    gcongr
    set t := (windowBump η l x).toReal
    trans (l * exp (-(c * t) / 2)) ^ 2
    · gcongr
      apply max_le _ (by positivity)
      have := add_one_le_exp (-(c * t) / 2)
      unfold c at this ⊢
      field_simp at this ⊢
      linarith
    rw [mul_pow, ← exp_nat_mul]
    gcongr
    apply le_trans _ (max_le_add_of_nonneg (by positivity) (by positivity))
    rw [← exp_monotone.map_max, exp_le_exp]
    simp (disch := positivity) [t, windowBump, mul_max_of_nonneg, mul_min_of_nonneg]
    grind
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
    · simp (disch := positivity)
      trans a⁻¹ * l ^ 2 * (c⁻¹ * 2⁻¹ * 1 + c⁻¹ * 1)
      · gcongr <;> (simp; positivity)
      unfold c
      field_simp
      unfold a lo
      nlinarith [h.width_lt_one_quarter]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) ..

open ProjectiveDigit
open ProjectiveDigit.IsAdmissiblePartitionPair hiding scaledMidpointDistance

namespace DigitFiltrationModel

variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) {d d' : DigitVector p}
    (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ)

include hd hγ

/-- Compatible perturbations pass through the weighted projective fiber as convolution with their own fiber. -/
theorem fiber_line_box_eq_box_fibers (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F)
    (hy : ∀ v ∈ N, B.IsDigitOrthogonal (y v)) (s) :
    realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v) ⊞₂ y v) s = realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s
        ⊞₂ realPlaceFourierKernel p N y s ∧
    conePairing (realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s) (realPlaceFourierKernel p N y s) = 0 := by
  rcases exists_measure_of_antitone_slices B hd with ⟨B', -, horth, hF⟩
  have hy' v hv := horth _ (hy v hv)
  simp [*]
  rw [fiber_projective_lines_eq_field B' N s hγ, cone_pairing_comm]
  exact ⟨has_fiber_field_expansion B' N s hy' hγ,
    pairing_field_eq_zero_of_orthogonal B' (admissible_fiber_field _ _ hγ)
      (B'.is_fiber_cone_digit_orthogonal.fib N y s hy')⟩

/-- The projective fiber of a sum of disjoint digit weights is the convolution of the two corresponding fibers. -/
theorem fiber_projective_add_of_disjoint {γ' : ℝ → ℝ≥0} (hγ' : IsDigitWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0)
    (N : Finset (OnePoint (ZMod p))) (s) :
    realPlaceFourierKernel p N (fun v => B.F (γ + γ') (projectiveLineVector p d d' v)) s =
      realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s ⊞₂ realPlaceFourierKernel p N
          (fun v => B.F γ' (projectiveLineVector p d d' v)) s := by
  rcases exists_measure_of_antitone_slices B hd with ⟨B', -, -, hF⟩
  have := hγ.add hγ'
  simp [fiber_projective_lines_eq_field, *]
  simpa only [box_zero_right] using
    fiber_field_add_of_disjoint B' N s hγ hγ' h0 B'.is_fiber_cone_digit_orthogonal.cone.zero

/-- In the specified pointwise range the fiber splits into a residual line at its coordinate and a support-weighted line at any other coordinate. -/
theorem fiber_eq_two_lines_of_weight_range (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t}
        (hst : s ≠ t) :
    realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (projectiveLineVector p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (projectiveLineVector p d d' t) := by
  rcases exists_measure_of_antitone_slices B hd with ⟨B', -, -, hF⟩
  have ha := admissible_fiber_field N s hγ
  have hk := (hγ.smul N.card).subtractProfiles measurable_real_toNNReal
  have hi := IsDigitWeight.identityHom.nonneg_memLp_indicator (p := p) (measurableSet_support hγ.1)
  simp [*]
  erw [fiber_projective_lines_eq_field B' N s hγ, fiberField,
    field_eq_two_lines_of_support B' ha hst, hF _ hk s, hF _ hi t]
  congr 1
  all_goals
    first
    | refine ProjectiveDigit.F_congr_on_measure_support B'
        (ha.base.add (ha.scaledMidpointDistance _)) (by assumption) (projective_vector_ne_zero _) ?_
    | intro v hv _
    intro x hx
    by_cases hz : γ x = 0
    · simp [hom, hz, baseTower, scaledMidpointDistance, residual_zero_weight]
    rcases (h x hx).resolve_left hz with ⟨a, b⟩
    have u := zero_lt_one.trans_le hx.1
    simp [hom]
    set w := γ x / x.toNNReal
    have hw : x * ↑w = γ x := by simp (disch := positivity) [w, mul_div_cancel₀]
    obtain ⟨hd, hf⟩ := uniform_limit_lower_and_map N w
      (by apply le_of_mul_le_mul_left _ u; rwa [mul_left_comm, hw, mul_comm])
      (by rw [← coe_le_coe]; norm_num; nlinarith)
    rcases direction_coeff_eq_residual_or_zero N s s fun h ↦ congrFun (hf h) s with ⟨hs, ht⟩
    rw [← coe_inj]
    simp [hst.symm, *, coe_base_coefficient, coe_sub_def, max_eq_left u.le]
  grind

end DigitFiltrationModel

/-- There is an integrable pointwise kernel computing the squared norm of every weighted projective fiber, independently of its coordinate and model. -/
theorem exists_fiber_norm_density (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, IsDigitWeight p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (B : DigitFiltrationModel p M) (d d' : DigitVector p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, IsDigitWeight p γ → ∀ s, radialNorm (realPlaceFourierKernel p N (fun v => B.F γ (projectiveLineVector p d d' v)) s) ^ 2 = ∫ μ, Q μ
          (γ μ) ∂B.m := by
  refine ⟨fun μ τ ↦ fieldNormDensity (hom (baseTower N) (fun _ ↦ τ) μ)
    (fun t ↦ hom (scaledMidpointDistance N .infty t) (fun _ ↦ τ) μ), ?_,
    fun _ hg _ _ ↦ integrable_field_norm_density (admissible_fiber_field N _ hg), ?_⟩
  · simp [fieldNormDensity, hom, baseTower, scaledMidpointDistance, residual_zero_weight]
  · intro M B d d' hd γ g s
    rcases exists_measure_of_antitone_slices B hd with ⟨B', hm, -, hF⟩
    simp [*]
    erw [fiber_projective_lines_eq_field B' N s g,
      norm_sq_field_eq_integral B' (admissible_fiber_field N s g), hm]
    classical
    simp [fieldNormDensity, hom, scaledMidpointDistance, apply_ite toReal, Finset.sum_add_distrib]

/-- Two admissible weights with the prescribed sum and bump relations realize the localized three-point fiber as a convolution of two lines. -/
theorem exists_three_point_window_weights {η l : ℝ} (h : FlatLocus p η l) : ∃ mainLineWeight otherLineWeight : ℝ → ℝ≥0, IsDigitWeight p mainLineWeight
    ∧ IsDigitWeight p otherLineWeight ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, otherLineWeight μ ≤ thetaSeries η l ∧ mainLineWeight μ - thetaSeries η l = windowBump η l μ ∧
        (mainLineWeight μ + otherLineWeight μ : ℝ) = 3 * l) ∧
    ∀ (M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (B : DigitFiltrationModel p M) (d d' : DigitVector p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        realPlaceFourierKernel p (projectiveTestNodes p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (projectiveLineVector p d d' v))
            (6 : ZMod p) =
          B.F (S.indicator mainLineWeight) (projectiveLineVector p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator otherLineWeight)
              (projectiveLineVector p d d' (2 : ZMod p)) := by
  have hl := h.scale_at_least_one
  rcases h with ⟨hp, hu, ht, hj, hk⟩
  let N := projectiveTestNodes p
  have hb := zero_lipschitz_base_coefficient N
  have hg := zero_lipschitz_direction_coefficient N (.some 6)
  have hc := @IsDigitWeight.const p _ l.toNNReal
  have hw u := (hb.isDigitWeight_hom hc).add ((hg u).isDigitWeight_hom hc)
  refine ⟨_, _, hw (.some 6), hw (.some 2), ?_, ?_⟩
  · rintro x ⟨a, b⟩
    have hm := zero_lt_one.trans_le a
    have he : η * l ≤ l := by nlinarith
    simp only [N, Pi.add_apply, ← coe_le_coe, ← coe_inj, coe_sub_def,
      NNReal.coe_add, coe_hom_of_nonneg hm.le, coe_base_coefficient, three_point_card hp,
      Nat.cast_ofNat, thetaSeries, windowBump, coe_toNNReal', windowUpperEndpoint, lo]
    rw [max_eq_left (by linarith)]
    set w := l.toNNReal / x.toNNReal
    have hw : x * ↑w = l := by
      simp (disch := positivity) [w, mul_div_cancel₀]
    have hs' := congrArg (fun z ↦ x * toReal z) (three_point_split_directions hp w).1
    rw [NNReal.coe_add, mul_add] at hs'
    refine and_assoc.mp ⟨?_, by linarith⟩
    have hn u := mul_nonneg hm.le (scaledMidpointDistance N (.some 6) u w).coe_nonneg
    have h6 := hn (.some 6)
    have h2 := hn (.some 2)
    by_cases m : 2 < 3 * w.toReal ∧ 3 * w.toReal < 4
    · rcases middle_regime_residual hp m.1 m.2 (.some 6) with ⟨hr, hd⟩
      erw [(direction_coeff_eq_residual_or_zero _ _ _ fun _ ↦ hd).1] at h6 hs' ⊢
      apply_fun (x * ·) at hr
      rw [mul_min_of_nonneg _ _ hm.le] at hr
      grind
    · let S (v : NNReal) := (uniformLimitScore N v).toReal ≤ v * (1 - η)
      suffices S w by
        have hr := mul_le_mul_of_nonneg_left this hm.le
        rw [← mul_assoc, hw] at hr
        have := mt (And.imp (lt_of_mul_lt_mul_left · hm.le) (lt_of_mul_lt_mul_left · hm.le)) m
        grind
      have H : (7 : ℝ) ≤ p := by exact_mod_cast hp
      -- Multiplication by p preserves the bound in both directions.
      have scale (v : NNReal) : S (p * v) ↔ S v := by
        unfold S uniformLimitScore
        rw [(limit_score_and_map_prime_mul _ (fun _ ↦ v)).1]
        push_cast
        rw [mul_assoc, mul_le_mul_iff_right₀ (by positivity)]
      have bound (v : NNReal) (i : 2 < p * v.toReal) (j : 2 * v.toReal ≤ p)
          (z : v = w ∨ v * (1 + η / 2) ≤ 1 ∨ 1 ≤ v * (1 - η / 4)) : S v := by
        unfold S N
        by_cases n : 2 < 3 * v.toReal ∧ 3 * v.toReal < 4
        · rw [(middle_regime_residual hp n.1 n.2 .infty).1]
          clear * - z n m
          grind
        nlinarith only [ht, five_residual_le_of_outside_middle hp i j n, v.coe_nonneg]
      have ⟨u, r⟩ : ↑w ≤ l ∧ l ≤ p * w.toReal := by
        constructor <;> nlinarith only [a, b, hw, w.coe_nonneg]
      by_cases i : 2 < p * w.toReal
      · by_cases j : 2 * w.toReal ≤ p
        · exact bound w i j (.inl rfl)
        unfold windowUpperEndpoint at hk
        rw [← mul_div_cancel₀ w (by positivity : (p : NNReal) ≠ 0), scale]
        apply bound <;> push_cast
        rotate_left 2
        right; left
        all_goals field_simp; nlinarith only [H, hl, hu, hk, u, j]
      rw [← scale]
      apply bound <;> push_cast
      rotate_left 2
      right; right
      all_goals unfold lo at hj; nlinarith only [r, ht, hj, hl, H, i]
  · intro M B d d' hd S hS
    rcases exists_measure_of_antitone_slices B hd with ⟨B', -, -, hF⟩
    have hi := hc.nonneg_memLp_indicator hS
    simp [*, hF _ ((hw _).nonneg_memLp_indicator hS)]
    rw [fiber_projective_lines_eq_field B' _ _ hi, fiberField, field_eq_two_lines_of_support B'
      (admissible_fiber_field _ _ hi) (six_ne_two_projective hp) fun u ha hb μ _ ↦ by
        simp [hom, (three_point_split_directions hp _).2 u ha hb]]
    unfold N at *
    simp [hb.hom_indicator_eq_indicator_hom, (hg _).hom_indicator_eq_indicator_hom, indicator_add']

end Shukta.DigitFiltrations

namespace Shukta.DigitFiltrations

open Filter Topology MeasureTheory MetricCone CompleteCAT0Space HasSpliceSupportBounds Finset
open scoped BigOperators

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ : Type}

theorem ker_le_of_factors_through {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z' Z) :
    Setoid.ker Z ≤ Setoid.ker Z' := h

theorem ker_joint_eq_inf (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) :
    Setoid.ker (commonRefinement Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff

theorem entropy_kernel_eq_of_support {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z) I) :
    partitionEntropy I (Setoid.ker Z) = H Z := (entropy_eq_kernel_partition_entropy (depends_on_iff_kernel_support.mpr h)).symm

theorem smul_realization_eq_realization_move (g : DigitRenamingGroup) {x : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) : g • W.F x = W.F (x.move g.1) :=
  FilteredSubspaceSystem.act_on_realized_test_function _ g h

theorem kernel_partition_admissible_of_local {Z : DigitSampleSpace → Γ} (h : Loc Z) : (IndexedPartitionFiltration.F (Setoid.ker Z)).HasFiniteFiltrationSupport :=
  h.imp fun _ hI => IndexedPartitionFiltration.isSupported_stepFiltration (depends_on_iff_kernel_support.mp hI)

theorem smul_partitionFiltration (g : DigitRenamingGroup) {Z : DigitSampleSpace → Γ} (h : Loc Z) : g • kernelPartitionFiltration W Z = kernelPartitionFiltration W (renameDigits g Z) := by
  simp only [kernelPartitionFiltration, smul_realization_eq_realization_move g (kernel_partition_admissible_of_local h),
    IndexedPartitionFiltration.stepFiltration_move_eq, ker_rename_digits]

theorem partitionFiltration_eq_of_mutual_factor {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z) :
    kernelPartitionFiltration W Z = kernelPartitionFiltration W Z' := by
  simp only [kernelPartitionFiltration, le_antisymm (ker_le_of_factors_through h') (ker_le_of_factors_through h)]

theorem partitionFiltration_fixed_by_stabilizer {Z : DigitSampleSpace → Γ} (h : Loc Z) : IsFixedOverVariable Z (kernelPartitionFiltration W Z) := fun g hg => by rw [smul_partitionFiltration g h, hg]

theorem partitionFiltration_equivariant [Fintype Γ] : Eqv (kernelPartitionFiltration W : (DigitSampleSpace → Γ) → W.M.F) := fun g _ hE => smul_partitionFiltration g hE.1

theorem partitionFiltration_const (c : Γ) : kernelPartitionFiltration W (fun _ => c) = 0 := by
  rw [kernelPartitionFiltration, show Setoid.ker (fun _ : DigitSampleSpace => c) = ⊤ from eq_top_iff.2 fun _ _ _ => rfl]; exact W.realization_zero_test_function

/-- When a second variable factors through a local variable, their partition filtrations pair to the entropy of the second variable. -/
theorem pairing_partition_of_factors_through {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) :
    conePairing (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') = H Z' := by
  obtain ⟨I, hI⟩ := h
  have hs := depends_on_iff_kernel_support.mp hI
  have hk := ker_le_of_factors_through h'
  obtain ⟨hc, hi⟩ := IndexedPartitionFiltration.chainCompatible_and_innerProd_step hs hk
  simp only [kernelPartitionFiltration, W.realization_inner_eq_support_pairing hc, hi, entropy_kernel_eq_of_support (hs.trans hk)]

theorem norm_sq_partitionFiltration {Z : DigitSampleSpace → Γ} (h : Loc Z) : radialNorm (kernelPartitionFiltration W Z) ^ 2 = H Z :=
  (MetricCone.cone_pairing_self _).symm.trans (pairing_partition_of_factors_through h fun _ _ e => e)

private theorem pair_input_supp {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I, ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z) I ∧ ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z') I ∧
      ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker (commonRefinement Z Z')) I :=
  (h.commonRefinement h').imp fun _ hs =>
    have hI := depends_on_iff_kernel_support.mp hs
    have hk := ker_joint_eq_inf Z Z'
    ⟨hI.trans (hk ▸ inf_le_left), hI.trans (hk ▸ inf_le_right), hI⟩

/-- The slope law of a local partition filtration is centered Gaussian with variance equal to its entropy. -/
theorem law_partitionFiltration_gaussian {Z : DigitSampleSpace → Γ} (h : Loc Z) :
    (kernelPartitionFiltration W Z).slopeMeasure = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  obtain ⟨I, hI⟩ := kernel_partition_admissible_of_local h
  have hn := (W.realization_mean_zero_and_norm ⟨I, hI⟩).2
  change radialNorm (kernelPartitionFiltration W Z) = _ at hn
  rw [kernelPartitionFiltration, GaussianRealization.realization_law_eq_gaussian W.chain ⟨I, hI⟩ hI,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one, ← hn]
  congr 1
  apply NNReal.eq
  rw [← norm_sq_partitionFiltration (W := W) h, Real.coe_toNNReal _ (sq_nonneg _)]
  rfl

/-- The distance between two local partition filtrations is bounded by the sum of square roots of their two conditional entropies. -/
theorem dist_partition_le_joint_entropy {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') ≤ √(H (commonRefinement Z Z') - H Z') + √(H (commonRefinement Z Z') - H Z) := by
  obtain ⟨I, h1, h2, h3⟩ := pair_input_supp h h'
  have e := W.realization_dist_le_inf_stat h1 h2
  rwa [← ker_joint_eq_inf, entropy_kernel_eq_of_support h1, entropy_kernel_eq_of_support h2, entropy_kernel_eq_of_support h3] at e

/-- Independent variables have orthogonal partition filtrations whose convolution is the joint partition filtration. -/
theorem partition_joint_eq_box_of_indep {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') :
    kernelPartitionFiltration W (commonRefinement Z Z') = kernelPartitionFiltration W Z ⊞₂ kernelPartitionFiltration W Z' ∧ conePairing (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') = 0 := by
  have hp := h.1.commonRefinement h.2.1
  obtain ⟨I, h1, h2, h3⟩ := pair_input_supp h.1 h.2.1
  have hs := W.realization_dist_sq_eq_inf_stat h1 h2
  rw [← ker_joint_eq_inf, entropy_kernel_eq_of_support h1, entropy_kernel_eq_of_support h2, entropy_kernel_eq_of_support h3, h.H] at hs
  let x := kernelPartitionFiltration W Z
  let y := kernelPartitionFiltration W Z'
  have e : conePairing x y = 0 := by
    have hd : dist x y ^ 2 = _ := hs (.inr (.inr rfl))
    rw [dist_sq_eq_norm_sq_sub_pairing, norm_sq_partitionFiltration h.1, norm_sq_partitionFiltration h.2.1] at hd
    linarith
  have hb := radial_norm_sq_box x y
  rw [e, norm_sq_partitionFiltration h.1, norm_sq_partitionFiltration h.2.1, mul_zero, add_zero] at hb
  refine ⟨eq_box_of_norm_and_pairing_bounds ((sq_le_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1 ?_) ?_, e⟩
  · rw [norm_sq_partitionFiltration hp, h.H, hb]
  · rw [hb, pairing_partition_of_factors_through hp (DigitProbabilityLemmas.determined_by_pair_left Z Z'),
      pairing_partition_of_factors_through hp (DigitProbabilityLemmas.determined_by_pair_right Z Z')]

theorem law_mean_invariant_under_action (g : DigitRenamingGroup) (y : W.M.F) : (g • y).slopeMeasure = y.slopeMeasure ∧ (g • y).slopeMoment = y.slopeMoment :=
  ⟨RankedSubspaceSystem.map_filtration_slope_measure _ (W.subspace_action_preserves_rank g Unit) y, W.filtration_action_preserves_mean g y⟩

theorem opposite_compatible_smul_action (g : DigitRenamingGroup) {n n' y : W.M.F} (h : ValuedFiltration.IsSplitAlongFiltration n n' y) :
    ValuedFiltration.IsSplitAlongFiltration (g • n) (g • n') (g • y) :=
  (isometric_hom_preserves_convolution _ (W.subspace_action_preserves_rank g Unit)).2 h

theorem opposite_smul_action (g : DigitRenamingGroup) {n n' : W.M.F} (h : ValuedFiltration.IsOppositeFiltration n n') : ValuedFiltration.IsOppositeFiltration (g • n) (g • n') :=
  RankedSubspaceSystem.opposite_map_filtration _ (W.subspace_action_preserves_rank g Unit) h

theorem agreeOn_sdiff_eq_sup (A I : Finset RichIndex) : coordPartition (A \ I) = coordPartition A ⊔ complCoordPartition I := by
  refine le_antisymm (fun ω v h => ?_)
    (sup_le (coordPartition_anti sdiff_subset) complCoordPartition_le_diff)
  simp only [coordPartition_iff, mem_sdiff] at h
  rw [Setoid.sup_eq_eqvGen]
  refine .trans _ (PartitionSupport.spliceConfig I v ω) _ (.rel _ _ (.inl ?_)) (.rel _ _ (.inr ?_))
  · exact coordPartition_iff.2 fun _ _ => by simp [PartitionSupport.spliceConfig]; grind
  · exact complCoordPartition_iff.2 fun n hn => ite_eq_right hn

theorem off_block_sdiff_setoid_eq_inf (A I : Finset RichIndex) : complCoordPartition (A \ I) = coordPartition I ⊓ complCoordPartition A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, coordPartition_iff, complCoordPartition_iff, mem_sdiff]; grind

theorem coordinate_setoid_union_eq_inf (I J : Finset RichIndex) : coordPartition (I ∪ J) = coordPartition I ⊓ coordPartition J :=
  DigitProbabilityLemmas.coordinate_setoid_union_eq_inf I J

theorem agreeOutside_union_eq_sup (I J : Finset RichIndex) : complCoordPartition (I ∪ J) = complCoordPartition I ⊔ complCoordPartition J := by
  refine le_antisymm (fun ω v h => ?_)
    (sup_le (complCoordPartition_mono subset_union_left) (complCoordPartition_mono subset_union_right))
  simp only [complCoordPartition_iff, mem_union, not_or] at h
  rw [Setoid.sup_eq_eqvGen]
  refine .trans _ _ _ (.rel _ _ (.inl (PartitionSupport.complCoord_spliceConfig ω v))) (.rel _ _ (.inr ?_))
  exact complCoordPartition_iff.2 fun n hn => by
    by_cases hi : n ∈ I
    · exact ite_eq_left hi
    · exact (ite_eq_right hi).trans (h n ⟨hi, hn⟩)

theorem step_smul_action (g : DigitRenamingGroup) (y : W.M.F) (t : ℝ) :
    (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

/-- An action that transports both support relations sends the corresponding generating steps into the transported support family. -/
theorem map_generated_steps_of_move {g : DigitRenamingGroup} {J J' : Finset RichIndex} (h₁ : (coordPartition J).move g.1 = coordPartition J')
    (h₂ : (complCoordPartition J).move g.1 = complCoordPartition J') {U : W.M.Sub Unit} (hU : U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J) :
    (W.act.hom g).app Unit U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J' := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  have h := hx.move h₁ h₂
  exact ⟨_, a, ⟨_, h⟩, h, W.realization_step_equivariant g x a ⟨_, hx⟩⟩

theorem generating_steps_mono_support {I J : Finset RichIndex} (h : I ⊆ J) :
    supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I ⊆ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J :=
  fun _ ⟨x, a, hp, hx, e⟩ => ⟨x, a, hp, isSupportedFiltration_mono hx h, e⟩

theorem action_fixes_steps_of_disjoint_support {g : DigitRenamingGroup} {I J : Finset RichIndex} (hg : Renaming g.1 I)
    (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, hxJ, rfl⟩ := hU
  rw [W.realization_step_equivariant g x a hx, hxJ.move_eq_self_of_disjoint hg hd]

theorem IsGeneratedAwayFiltration.move {g : DigitRenamingGroup} {I I' : Finset RichIndex} (h₁ : (coordPartition I').move g.1 = coordPartition I)
    (h₂ : (complCoordPartition I').move g.1 = complCoordPartition I) {y : W.M.F} (h : IsGeneratedAwayFiltration W I' y) :
    IsGeneratedAwayFiltration W I (g • y) := fun t => by
  rw [step_smul_action]
  refine RankedSubspaceSystem.hom_app_mem_generated_closure (W.subspace_action_preserves_rank g Unit) (fun U hU => ?_) (h t)
  obtain ⟨J, hd, hU⟩ := hU
  obtain ⟨A, hA⟩ := g.2
  have ⟨ha, hb⟩ := (hA.mono (subset_union_right (s₁ := J ∪ I'))).renaming_fixes_coord_and_compl
  have hJ : J ⊆ (J ∪ I' ∪ A) \ I' := subset_sdiff.2
    ⟨subset_union_left.trans subset_union_left, hd.symm⟩
  refine ⟨(J ∪ I' ∪ A) \ I, disjoint_sdiff, map_generated_steps_of_move ?_ ?_ (generating_steps_mono_support hJ hU)⟩
  · rw [agreeOn_sdiff_eq_sup, ConstraintTerm.partition_move_sup, ha, h₂, ← agreeOn_sdiff_eq_sup]
  · rw [off_block_sdiff_setoid_eq_inf, ConstraintTerm.partition_move_inf, h₁, hb, ← off_block_sdiff_setoid_eq_inf]

theorem is_closed_lattice_generated_unit (𝒰 : Set (W.M.Sub Unit)) : IsClosedValuedSublattice (W.M.generatedSubspaceClosure 𝒰 Unit) where
  top := by
    rw [← SubspaceSystem.Sub.subspace_pullback_zero (ι := Unit) (⊥ : W.M.Sub Unit)]
    exact RankedSubspaceSystem.generated_mem_generated_closure (SubspaceSystem.IsGeneratedSubspace.comap 0 (SubspaceSystem.IsGeneratedSubspace.bot Unit))
  bot := RankedSubspaceSystem.generated_mem_generated_closure (SubspaceSystem.IsGeneratedSubspace.bot Unit)
  sup := (RankedSubspaceSystem.isClosedFamily_generatedClosure 𝒰).sup
  inf := (RankedSubspaceSystem.isClosedFamily_generatedClosure 𝒰).inf
  lim := fun _ => RankedSubspaceSystem.mem_generated_closure_of_approx

/-- The filtrations generated away from a finite support form a closed cone. -/
theorem is_closed_cone_generated_away (I : Finset RichIndex) :
    IsBoxCone {y | IsGeneratedAwayFiltration W I y} ∧ IsClosed {y | IsGeneratedAwayFiltration W I y} :=
  have h := is_closed_lattice_generated_unit (W := W) (generatorsAwayFrom W I)
  ⟨⟨h.zero_filtration_step, fun c _ => h.smul_filtration_step c, fun _ hx _ => h.filtration_box_step hx⟩, h.isClosed_step_range_in_sublattice⟩

theorem IsGeneratedAwayFiltration.mono {I J : Finset RichIndex} {y : W.M.F} (h : IsGeneratedAwayFiltration W I y)
    (shift_scale_tendsto_atTop : J ⊆ I) : IsGeneratedAwayFiltration W J y :=
  fun t => RankedSubspaceSystem.generated_subspace_closure_mono
    (fun _ hU => by
      rcases hU with ⟨I', hd, hU⟩
      exact ⟨I', hd.mono_left shift_scale_tendsto_atTop, hU⟩) (h t)

theorem IsGeneratedAwayFiltration.g {I I' : Finset RichIndex} {y : W.M.F} (h : IsGeneratedAwayFiltration W I y) {g : DigitRenamingGroup}
    (hg : Renaming g.1 I') (hd : Disjoint I I') : IsGeneratedAwayFiltration W I (g • y) := by
  refine h.move ?_ (PartitionSupport.complCoord_move_disjoint hg hd.symm)
  rw [← union_sdiff_cancel_right hd, agreeOn_sdiff_eq_sup, ConstraintTerm.partition_move_sup,
    (hg.mono subset_union_right).renaming_fixes_coord_and_compl.1, hg.renaming_fixes_coord_and_compl.2]

/-- A filtration is supported on a finite coordinate set if each step lies in the closure of the system generated from that set. -/
theorem supported_filtration_of_steps {I : Finset RichIndex} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.generatedSubspaceClosure (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I) Unit) : IsFixedOffCoordinates I y :=
  fun g _ hg hd => ValuedFiltration.ext (funext fun t => by
    rw [step_smul_action]
    exact RankedSubspaceSystem.hom_app_eq_self_on_generated_closure (W.subspace_action_preserves_rank g Unit)
        (fun _ => action_fixes_steps_of_disjoint_support hg hd.symm) (h t))

theorem realization_supported_of_input_support {I : Finset RichIndex} {x : IndexedPartitionFiltration RichIndex} (h : x.IsSupportedFiltration I) : IsFixedOffCoordinates I (W.F x) :=
  supported_filtration_of_steps fun t => RankedSubspaceSystem.generated_mem_generated_closure (.gen ⟨x, t, ⟨I, h⟩, h, rfl⟩)

/-- Every subspace generated by filtration steps is already generated by steps from some finite coordinate set. -/
theorem exists_finite_support_of_generated {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : SubspaceSystem.IsGeneratedSubspace W.generatingFiltrationSteps ι S) :
    ∃ I, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I) ι S := by
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, rfl⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, rfl⟩⟩
  | bot ι => exact ⟨∅, .bot ι⟩
  | inf _ _ hA hB | sup _ _ hA hB =>
    obtain ⟨⟨I, hI⟩, J, hJ⟩ := And.intro hA hB
    refine ⟨I ∪ J, ?_⟩ <;> constructor
    all_goals
      first
      | exact hI.mono fun _ hU => .gen (generating_steps_mono_support subset_union_left hU)
      | exact hJ.mono fun _ hU => .gen (generating_steps_mono_support subset_union_right hU)
  | map t _ hA => exact hA.imp fun _ => .map t
  | comap t _ hB => exact hB.imp fun _ => .comap t

variable [W.IsDense]

/-- Every filtration in a dense system admits an approximation with finitely many distinct steps generated from a single finite support. -/
theorem exists_finite_step_support_approx (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset RichIndex) (y' : W.M.F),
    dist y y' ≤ ε ∧ (Set.range y'.step).Finite ∧
    ∀ t, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I) Unit (y'.step t) := by
  obtain ⟨z, hz, fin, supportSubspaceClass⟩ := Metric.dense_iff.1
    (ValuedFiltration.dense_finite_range_steps_in_dense_set (𝒟 := {S | SubspaceSystem.IsGeneratedSubspace W.generatingFiltrationSteps Unit S}) (.gen W.top_mem_generating_filtration_steps) (.bot Unit)
      (fun _ ha _ => .sup ha) fun a => by
        change a ∈ W.M.generatedSubspaceClosure W.generatingFiltrationSteps Unit
        rw [FilteredSubspaceSystem.IsDense.dense]
        trivial) y ε hε
  have := fin.fintype
  choose I hI using fun S : Set.range z.step => exists_finite_support_of_generated (S.2.choose_spec ▸ supportSubspaceClass _)
  refine ⟨univ.sup I, z, (Metric.mem_ball'.1 hz).le, fin, fun t => ?_⟩
  let S : Set.range z.step := ⟨_, t, rfl⟩
  exact (hI S).mono fun _ hU =>
    .gen (generating_steps_mono_support (le_sup (mem_univ S)) hU)

/-- An involutive coordinate permutation transports the agreement and complement agreement relations back from the image support. -/
private theorem move_support_relations_involutive {τ : ℕ → Equiv.Perm ℕ} (inv : Function.Involutive (permuteDigitIndex τ))
    (A : Finset RichIndex) : ConstraintTerm.move (digitCoordinatePermutation τ) (coordPartition (A.image (permuteDigitIndex τ))) = coordPartition A ∧
      ConstraintTerm.move (digitCoordinatePermutation τ) (complCoordPartition (A.image (permuteDigitIndex τ))) = complCoordPartition A := by
  let σ : Equiv.Perm RichIndex := ⟨permuteDigitIndex τ, permuteDigitIndex τ, inv, inv⟩
  have e : RenamingPerm.coordPermAction σ (fun _ => rfl) = digitCoordinatePermutation τ :=
    Equiv.symm_bijective.injective (Equiv.ext fun _ => rfl)
  have hA : (A.image (permuteDigitIndex τ)).image σ = A := by
    rw [image_image, show σ ∘ permuteDigitIndex τ = id from funext inv, image_id]
  rw [← e]
  exact ⟨(RenamingPerm.coordPartition_move_coordPerm (σ := σ) (fun _ => rfl) _).trans (congrArg coordPartition hA),
    (RenamingPerm.complCoord_move_coordPerm (σ := σ) (fun _ => rfl) _).trans (congrArg complCoordPartition hA)⟩

theorem IsFixedOffCoordinates.complCoordPartition {I I' : Finset RichIndex} {y : W.M.F} (h : IsFixedOffCoordinates I y) (hd : Disjoint I' I) :
    IsGeneratedAwayFiltration W I' y := by
  refine (is_closed_cone_generated_away I').2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, hs⟩ := exists_finite_step_support_approx y (half_pos hε)
  obtain ⟨g, I'', hdisj, ex⟩ := exists_fresh_digit_block_swap I' (I ∪ J)
  simp only [disjoint_union_right] at hdisj
  have fix := h g _ (IsDigitBlockSwap.renaming ex).1 (disjoint_union_right.2 ⟨hd.symm, hdisj.2.1.symm⟩)
  obtain ⟨τ, hg, inv, hi, -⟩ := ex
  obtain ⟨h1, h2⟩ := move_support_relations_involutive inv I'
  rw [← hg, hi] at h1 h2
  refine ⟨g • z, IsGeneratedAwayFiltration.move h1 h2 fun t => RankedSubspaceSystem.generated_mem_generated_closure
    ((hs t).mono (𝒱 := generatorsAwayFrom W I'') fun _ hU => .gen ⟨J, hdisj.2.2, hU⟩), ?_⟩
  rw [← fix, _root_.dist_smul]
  linarith

end Shukta.DigitFiltrations
end
end
end
end

section
@[expose] public section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space IndexedPartitionFiltration RankedSubspaceSystem DigitProbabilityLemmas

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type} {I J : Finset RichIndex}

private theorem realization_compatible_disjoint_pair {x} (hx : x.IsSupportedFiltration I) (h : Disjoint I J) :
    MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates J)) (digitSupportComplement W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.realizations_orthogonal_of_disjoint hx (isSupported_stepFiltration le_rfl) h) (W.realizations_orthogonal_of_disjoint hx (isSupported_negUnitStep le_top) h)).trans (add_zero 0)

theorem partition_union_eq_box_of_disjoint (hd : Disjoint I J) : kernelPartitionFiltration W (restrictDigitCoordinates (I ∪ J)) = kernelPartitionFiltration W (restrictDigitCoordinates I) ⊞₂ kernelPartitionFiltration W (restrictDigitCoordinates J) := by
  simpa [kernelPartitionFiltration, ker_joint_eq_inf, ker_restrict_digit_coordinates, coordinate_setoid_union_eq_inf] using (partition_joint_eq_box_of_indep
    (indep_of_disjoint_coordinate_support (depends_on_restrict_digit_coordinates I) (depends_on_restrict_digit_coordinates J) hd)).1

theorem complement_union_eq_box_of_disjoint (hd : Disjoint I J) : digitSupportComplement W (I ∪ J) = digitSupportComplement W I ⊞₂ digitSupportComplement W J := by
  refine (congrArg W.F ?_).trans <| W.add I J _ _ (isSupported_negUnitStep le_top) (isSupported_negUnitStep le_top) hd
  funext; simp [negUnitStepFiltration, add, agreeOutside_union_eq_sup]; split_ifs <;> simp

theorem partition_and_support_complement_opposite I : ValuedFiltration.IsOppositeFiltration (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) :=
  W.box_complement_of_support_pair I

theorem complement_eq_partition_box_union (hd : Disjoint I J) : digitSupportComplement W I = kernelPartitionFiltration W (restrictDigitCoordinates J) ⊞₂ digitSupportComplement W (I ∪ J) := by
  rw [complement_union_eq_box_of_disjoint hd, cone_box_comm]
  exact (FlatLocus.box_cancel_opposite_translation ((cone_box_comm _ _).trans (partition_and_support_complement_opposite J))
    (realization_compatible_disjoint_pair (isSupported_negUnitStep le_top) hd).symm).symm

/-- A partition filtration is recovered by pairing the extended partition with the complement of the added coordinates. -/
theorem partition_filtration_eq_box_complement (hd : Disjoint I J) : kernelPartitionFiltration W (restrictDigitCoordinates I) = kernelPartitionFiltration W (restrictDigitCoordinates (I ∪ J)) ⊞₂ digitSupportComplement W J := by
  rw [partition_union_eq_box_of_disjoint hd]; exact (FlatLocus.box_cancel_opposite_translation (partition_and_support_complement_opposite J) (realization_compatible_disjoint_pair (isSupported_stepFiltration le_rfl) hd)).symm

theorem generated_step_compatible_support_pair {S} (h : S ∈ W.M.generatedSubspaceClosure (supportedStepSet HasFiniteFiltrationSupport W.F I) Unit) :
    ValuedFiltration.IsSplitElement (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) S := by
  refine compatible_of_mem_generated_closure (partition_and_support_complement_opposite I) (W.realization_mean_zero_and_norm ⟨I, isSupported_stepFiltration le_rfl⟩).1 ?_ h
  rintro _ ⟨x, a, -, hx, rfl⟩
  exact add_zeroFiltration_right x ▸ W.disjoint_sum_balanced_on_support hx isSupported_zeroFiltration disjoint_bot_right a

theorem away_subspace_compatible_support_pair {S} (h : IsGeneratedAwaySubspace W I S) :
    ValuedFiltration.IsSplitElement (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) S := by
  refine compatible_of_mem_generated_closure (partition_and_support_complement_opposite I) (W.realization_mean_zero_and_norm ⟨I, isSupported_stepFiltration le_rfl⟩).1 ?_ h
  rintro _ ⟨_, hd, x, a, -, hx, rfl⟩
  exact (partition_and_support_complement_opposite I).is_split_along_iff_flat_locus.2 (realization_compatible_disjoint_pair hx hd.symm) a

theorem IsFixedOffCoordinates.pairwise_split [W.IsDense] {y : W.M.F} (h : IsFixedOffCoordinates I y) :
    ValuedFiltration.IsSplitAlongFiltration (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) y := by
  obtain ⟨α, α₀, α₁⟩ := FilteredSubspaceSystem.IsDense.has_nontrivial_field_element W
  rw [(partition_and_support_complement_opposite I).is_split_along_iff_flat_locus]
  refine (isClosed_flat_locus _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨J, z, hz, -, hJ⟩ := exists_finite_step_support_approx y (half_pos hε)
  have hd : Disjoint I (J \ I) := disjoint_sdiff_self_right
  have o := partition_and_support_complement_opposite (W := W) (J \ I)
  have o' := (cone_box_comm _ _).trans o
  have u := partition_and_support_complement_opposite (W := W) (I ∪ J \ I)
  have pm := partition_union_eq_box_of_disjoint (W := W) hd ▸ FlatLocus.box o (realization_compatible_disjoint_pair (isSupported_stepFiltration le_rfl) hd) (mem_flat_locus_of_box_eq_zero o)
  have pm' := complement_union_eq_box_of_disjoint (W := W) hd ▸ FlatLocus.box o (realization_compatible_disjoint_pair (isSupported_negUnitStep le_top) hd) (mem_flat_locus_of_box_eq_zero o').symm
  have := (box_opposite_pairs_in_common_flat o' u pm.symm pm'.symm).2 _ (o.is_split_along_iff_flat_locus.1 (proj_flat_locus_preserves_compat α₀ α₁ o (W.realization_mean_zero_and_norm ⟨_, isSupported_stepFiltration le_rfl⟩).1 u
    (o.is_split_along_iff_flat_locus.2 pm) (o.is_split_along_iff_flat_locus.2 pm') (away_subspace_compatible_support_pair <| h.complCoordPartition hd.symm ·))).symm (proj_mem_closed_geodesic_convex (closed_geodesic_convex_flat_locus u) y)
  rw [← partition_filtration_eq_box_complement hd, cone_box_comm, ← complement_eq_partition_box_union hd] at this
  exact ⟨_, this, (dist_proj_le_dist_of_mem (closed_geodesic_convex_flat_locus u) y (u.is_split_along_iff_flat_locus.1 fun t ↦ generated_step_compatible_support_pair
    (generated_subspace_closure_mono (generating_steps_mono_support (by simp)) (generated_subspace_mem_closure (hJ t))))).trans_lt (hz.trans_lt (half_lt_self hε))⟩

namespace DigitBlock

theorem Is.top {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) : B.top W = kernelPartitionFiltration W Z :=
  (congrArg (W.F ∘ F) h).symm

theorem partition_filtration_eq_box_complement (B : DigitBlock) : B.top W = B.g • kernelPartitionFiltration W (restrictDigitCoordinates B.I) :=
  (smul_partitionFiltration B.g (local_restrict_digit_coordinates B.I)).symm

theorem opposite_pairs (B : DigitBlock) : ValuedFiltration.IsOppositeFiltration (B.top W) (B.negateInput W) :=
  by simpa [partition_filtration_eq_box_complement, negateInput] using opposite_smul_action B.g (partition_and_support_complement_opposite B.I)

theorem move_block_filtration_pair g (B : DigitBlock) :
    (B.move g).top W = g • B.top W ∧ (B.move g).negateInput W = g • B.negateInput W := by
  simp [partition_filtration_eq_box_complement, negateInput, move, mul_smul]

theorem block_complement_eq_of_support_eq {B B' : DigitBlock} (h : B.offBlockSetoid = B'.offBlockSetoid) : B.negateInput W = B'.negateInput W := by
  simp [negateInput, digitSupportComplement, smul_realization_eq_realization_move _ ⟨_, isSupported_negUnitStep le_top⟩]
  congr 1; funext; simp [IndexedPartitionFiltration.move, negUnitStepFiltration]
  split_ifs <;> simp_all [offBlockSetoid, PartitionSupport.partition_move_bot, PartitionSupport.partition_move_top]

theorem generated_away_iff_of_block_eq {B B'} (h : quadraticEnergyBound B' = quadraticEnergyBound B) (h' : offBlockSetoid B' = offBlockSetoid B) {y}
    (hy : B.IsOffDivisor W y) : B'.IsOffDivisor W y := by
  have back {V U} (e : ConstraintTerm.move B'.g.1 U = ConstraintTerm.move B.g.1 V) : ConstraintTerm.move (B'.g⁻¹ * B.g).1 V = U :=
    (congrArg _ e).symm.trans (HasSpliceSupportBounds.partition_move_symm_move _ U)
  simpa [IsOffDivisor, smul_smul] using hy.move (back h) (back h')

theorem finitely_supported_top (B : DigitBlock) : B.IsFinitelySupportedSubspace (B.top W) ∧ B.IsFinitelySupportedSubspace (B.negateInput W) := by
  simp [IsFinitelySupportedSubspace, partition_filtration_eq_box_complement, negateInput]
  exact ⟨realization_supported_of_input_support (isSupported_stepFiltration le_rfl), realization_supported_of_input_support (isSupported_negUnitStep le_top)⟩

theorem IsSplitCodimOne.symm {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) : B.IsSplitCodimOne B₂ B₁ :=
  let ⟨g, I, J, hd, h⟩ := h
  ⟨g, J, I, hd.symm, by simp_all [Finset.union_comm]⟩

theorem IsSplitCodimOne.endpointBounds {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.negateInput W = B₁.negateInput W ⊞₂ B₂.negateInput W ∧ B₁.negateInput W = B₂.top W ⊞₂ B.negateInput W := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  simp [top, *, block_complement_eq_of_support_eq h', block_complement_eq_of_support_eq h₁', block_complement_eq_of_support_eq h₂']
  simp [← top.eq_1, partition_filtration_eq_box_complement, negateInput, ← smul_box_eq, ← partition_union_eq_box_of_disjoint hd,
    ← complement_union_eq_box_of_disjoint hd, ← complement_eq_partition_box_union hd]

theorem IsSplitCodimOne.complCoordPartition {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) {y : W.M.F} (hy : B.IsOffDivisor W y) :
    B₁.IsOffDivisor W y :=
  let ⟨_, _, _, _, h₁, h₁', _, _, h, h'⟩ := h
  generated_away_iff_of_block_eq h₁ h₁' ((generated_away_iff_of_block_eq h.symm h'.symm hy).mono le_sup_left)

theorem is_closed_cone_away_from_block (B : DigitBlock) : IsBoxCone {y | B.IsOffDivisor W y} ∧ IsClosed {y | B.IsOffDivisor W y} := by
  obtain ⟨⟨⟩, h⟩ := is_closed_cone_generated_away (W := W) B.I
  exact ⟨by constructor <;> simp_all [IsOffDivisor, digit_smul_zero, smul_comm, smul_box_eq], h.preimage (continuous_const_smul _)⟩

theorem compatible_of_generated_away_block {B : DigitBlock} {y} (h : B.IsOffDivisor W y) : ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y :=
  by simpa [partition_filtration_eq_box_complement, negateInput] using opposite_compatible_smul_action B.g fun a ↦ away_subspace_compatible_support_pair (h a)

end DigitBlock

variable [W.IsDense]

theorem DigitBlock.IsSplitCodimOne.generated_away_of_split_other_block {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) {y : W.M.F} (hy : B₂.IsFinitelySupportedSubspace y) :
    B₁.IsOffDivisor W y :=
  let ⟨_, _, _, hd, h₁, h₁', h₂, h₂', _⟩ := h
  generated_away_iff_of_block_eq h₁ h₁' (((partition_iff_of_coordPartition h₂ h₂' y).1 hy).complCoordPartition hd)

theorem IsFixedOverVariable.complCoordPartition {Z : DigitSampleSpace → Γ} {y} (h : IsFixedOverVariable Z y) {B : DigitBlock} (integerNodeProjectiveConv : B.IsLocalOffBlock Z) : B.IsOffDivisor W y :=
  let ⟨⟨_, hJ⟩, hle⟩ := move_block_inv_eq_base B ▸ local_off_moved_block integerNodeProjectiveConv B.g⁻¹
  ((h.smul B.g⁻¹).fixed_off_of_depends_on (depends_on_iff_kernel_support.2 (agreeOn_sdiff_eq_sup _ _ ▸ sup_le (depends_on_iff_kernel_support.1 hJ) hle))).complCoordPartition disjoint_sdiff_self_right

theorem DigitBlock.compatible_of_block_supported {B : DigitBlock} {y : W.M.F} (h : B.IsFinitelySupportedSubspace y) : ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y :=
  by simpa [partition_filtration_eq_box_complement, negateInput] using opposite_compatible_smul_action B.g h.pairwise_split

/-- Pairing with the partition filtration distributes over convolution for filtrations fixed by the indicated partition. -/
theorem DigitBlock.pairing_partition_box_eq_add {B : DigitBlock} {x y} (hx : B.IsFinitelySupportedSubspace x) (hy : B.IsFinitelySupportedSubspace y) :
    conePairing (B.top W) (x ⊞₂ y) = conePairing (B.top W) x + conePairing (B.top W) y :=
  (opposite_pairs B).pairing_box_eq_add_of_flat_locus (compatible_of_block_supported hx) (compatible_of_block_supported hy)

theorem pairing_partition_box_eq_add [Fintype Γ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) {x y : W.M.F} (hx : IsFixedOverVariable E x)
    (hy : IsFixedOverVariable E y) :
    conePairing (kernelPartitionFiltration W E) (x ⊞₂ y) = conePairing (kernelPartitionFiltration W E) x + conePairing (kernelPartitionFiltration W E) y := by
  obtain ⟨B, hB, -⟩ := hE.exists_lift_of_slice_tuple_mem_up (exists_uniform_indep_of_local Unit hE.1).choose_spec.2.symm
  rw [← hB.top]
  exact DigitBlock.pairing_partition_box_eq_add (hx.on hB.ge) (hy.on hB.ge)

end Shukta.DigitFiltrations
end
end
