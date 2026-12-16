module

public import DigitFiltration.Projective.SlicesAndFlats
public import DigitFiltration.Projective.TernaryJetEstimates
public import DigitFiltration.Projective.StarNormBounds
public import PolynomialFiltration.CellSpecialization
public import DigitFiltration.Projective.RationalSupportLimits
import DigitFiltration.Projective.PlaneNormLimits

/-! Derives a projective-plane second-moment inequality from coefficient rank bounds and identifies the norms of pencil and secant line evaluations. -/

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
  exact (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem grid_data_total_radius (z : OnePoint K → M.F) R : (nodeDivisorData (primeFieldProjectivePoints p K) z R).totalWindowRadius = (p + 1) * R := by
  simp [DivisorFiltrationData.totalWindowRadius, nodeDivisorData, card_prime_field_projective_points]

theorem exists_projective_point_plane_pair {y : OnePoint (ZMod p) → M.F} {R} (hy : ∀ t, IsBoundedIntegralFiltration (y t) R) v :
    ∃ t, (nodeDivisorData (primeFieldProjectivePoints p K) (extendPrimeFieldTests p y) R).g v = projectiveChartMatrix (primePointEmbedding p t) ∧
      (nodeDivisorData (primeFieldProjectivePoints p K) (extendPrimeFieldTests p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((primeFieldProjectivePoints p K).equivFin.symm v).2
  refine ⟨t, by rw [ht]; rfl, ?_⟩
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
  unfold IsPermutedBlockMatrix
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [planeIncidenceMatrix, pencilDirectionMatrix, finRotate_apply, Equiv.swap_apply_of_ne_of_ne]
theorem shear_is_permuted_block_matrix (a : K) : IsPermutedBlockMatrix (shearTransform a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  unfold IsPermutedBlockMatrix
  ext i k; fin_cases i <;> fin_cases k <;> simp [shearTransform, Equiv.swap_apply_of_ne_of_ne]
theorem sym_power_inv_action_cancel {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n} y :
    generated_subspace_action M.W (ternarySymPowerMatrix g⁻¹ n) (generated_subspace_action M.W (ternarySymPowerMatrix g n) y) = y := by
  rw [generated_action_apply_apply_eq_mul, ← ternary_sym_power_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), ternary_sym_power_one,
      generated_subspace_action_one_apply]
private theorem sum_smul_mem_unit_subspace {S : M.Sub Unit} {e : ℕ} (c : Fin e → K) {w : Fin e → M.W}
    (h : ∀ r, (fun _ ↦ w r) ∈ S.1) : (fun _ ↦ ∑ r, c r • w r) ∈ S.1 := by
  convert S.1.sum_mem (t := Finset.univ) fun r _ ↦ S.1.smul_mem (c r) (h r) using 1
  funext; simp [Finset.sum_apply]
section
local notation "coordinateProduct" => _root_.Shukta.PolynomialFiltrations.coordinateProduct
private theorem sign_action_mem_subspace_product {e} {X} {w} (hw : w ∈ (coordinateProduct X).1) :
    generated_subspace_action M.W (homogeneousSubstitutionMatrix !![-1, 0; 0, (1 : K)] e) w ∈ (coordinateProduct X).1 := by
  rw [mem_coordinate_product_iff] at hw ⊢
  intro i
  rw [generated_subspace_action_apply, Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp)]
  · exact (X i).1.smul_mem _ (hw i)
  · have h0 : rowLinearPolynomial !![-1, 0; 0, (1 : K)] 0 = Polynomial.C (-1) * Polynomial.X := by simp [rowLinearPolynomial]
    have h1 : rowLinearPolynomial !![-1, 0; 0, (1 : K)] 1 = 1 := by simp [rowLinearPolynomial]
    rw [show homogeneousSubstitutionMatrix !![-1, 0; 0, (1 : K)] e i k = 0 by
      simp only [homogeneousSubstitutionMatrix, h0, h1, one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
          Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.2 fun h ↦ absurd (Fin.ext h).symm hk, zero_smul]
end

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
  obtain ⟨r, rfl⟩ := exists_measure_of_slice_difference (Equiv.swap 1 2) hd (m := m) (by simpa using hFirstIndexLtFrame)
  have e2 : y ∘ slice (Equiv.swap 1 2) hd = generated_subspace_action M.W (homogeneousSubstitutionMatrix (pencilDirectionMatrix K j)⁻¹ (d + 1))
      (generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0) n) y ∘ slice (finRotate 3) hd) := by
    rw [(point_matrix_is_permuted_block j).sym_power_action_comp_slice hd y, generated_action_apply_apply_eq_mul, ← homogeneous_substitution_matrix_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_pencil_direction_ne_zero j)), homogeneous_substitution_matrix_one,
      generated_subspace_action_one_apply]
  have hx := (mem_coordinate_product_iff _ _).1 (Submodule.mem_inf.1 hy).2
  rw [show y (slice _ hd r) = _ from congrFun e2 r, generated_subspace_action_apply, hFirstIndexLtFrame]
  refine sum_smul_mem_unit_subspace _ fun r' ↦ ?_
  have h0 : (slice (finRotate 3) hd r').1 0 = n - d := by
    simpa [finRotate_apply] using slice_exponent_third (finRotate 3) hd r'
  simpa [h0] using hx (slice (finRotate 3) hd r')
abbrev star j := nodeDivisorData (primeFieldProjectivePoints p K) (directionLineTests P.c.z P.z j) P.c.R
open Equiv in
theorem pencil_constraint_of_point_action {j : OnePoint (ZMod p)} {y : TernaryDegreeIndices n → M.W}
    (hy : generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} hd :
    generated_subspace_action M.W (homogeneousSubstitutionMatrix (projectiveChartMatrix (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (swap 0 1) hd) ∈
      ((star P j).divisorConstrainedLevel (d + 1)).1 := by
  refine GradedMatrixCalculus.mem_iInf_subspace_iff.2 fun v ↦ ?_
  obtain ⟨t, hg, hz⟩ : ∃ t, (star P j).g v = projectiveChartMatrix (primePointEmbedding p t) ∧ (star P j).z v = t.elim P.c.z (P.z j) :=
    exists_projective_point_plane_pair (fun t ↦ by induction t using OnePoint.rec; exacts [P.c.int, P.int j _]) v
  change _ ∈ ((PolynomialFiltrations.coordinateProduct fun i : Fin (d + 1) ↦ ((star P j).z v).step (P.c.R - (i : ℕ))).map
    (homogeneousSubstitutionMatrix ((star P j).g v) (d + 1))).1
  rw [hg, hz]
  induction t using OnePoint.rec
  · refine ⟨_, (mem_coordinate_product_iff _ _).2 fun r ↦ ?_, rfl⟩
    have h1 : (slice (swap (0 : Fin 3) 1) hd r).1 1 = r := by
      simpa using slice_exponent_first (swap (0 : Fin 3) 1) hd r
    have hc : generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0) n) y ∈ (monotoneMajorant P n 0).1 :=
      Submodule.mem_inf.2 ⟨hy, (mem_coordinate_product_iff _ _).2 fun m ↦ by simpa using ((mem_iff_coordinate_constraints P).1 hy).1 m⟩
    simpa [h1] using slice_mem_pencil_constraint P hc (slice (swap 0 1) hd r)
  · rename_i s
    obtain ⟨w, hw, hwy⟩ := ((mem_iff_coordinate_constraints P).1 hy).2 j s
    rw [point_matrix_coordinate_identity, ternary_sym_power_mul, generated_subspace_action_mul] at hwy
    have hy' : generated_subspace_action M.W (ternarySymPowerMatrix (shearTransform (algebraMap _ K s)) n) w = y := by
      simpa [sym_power_inv_action_cancel (point_matrix_row_formula j 0)] using congrArg (generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0)⁻¹ n)) hwy
    have hB : !![algebraMap (ZMod p) K s, 1; 1, 0] * projectiveChartMatrix OnePoint.infty =
        !![-1, 0; 0, 1] * projectiveChartMatrix (primePointEmbedding p (s : OnePoint (ZMod p))) := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [projectiveChartMatrix, primePointEmbedding, Algebra.algebraMap_eq_smul_one]
    rw [← hy', (shear_is_permuted_block_matrix _).sym_power_action_comp_slice hd w, generated_action_apply_apply_eq_mul, ← homogeneous_substitution_matrix_mul, hB, homogeneous_substitution_matrix_mul, ← generated_action_apply_apply_eq_mul]
    refine ⟨_, sign_action_mem_subspace_product ((mem_coordinate_product_iff _ _).2 fun r ↦ ?_), rfl⟩
    have h0 : (slice (1 : Perm (Fin 3)) hd r).1 0 = r := by
      simpa using slice_exponent_first (1 : Perm (Fin 3)) hd r
    simpa [h0] using (mem_coordinate_product_iff _ _).1 hw (slice 1 hd r)

variable [Infinite K]
theorem pencil_step_eq_line_eval j a :
    (P.H j).step a = ((star P j).saturatedDivisorFamily ((star P j).signedRelRank a)).gradedJetEvaluation (projectiveChartMatrix OnePoint.infty) P.c :=
  IsValuedFiltration.filtration_action_step2 (FiniteGradedFamilyFiltration.is_filtration_cell_specialization _ (by simp [projective_chart_det_eq_one]) _) a
open SaturatedGradedFamily DivisorFiltrationData OnePoint Int in
theorem pencil_eval_is_bounded (j : OnePoint (ZMod p)) : IsBoundedIntegralFiltration (P.H j) ((p + 1) * P.c.R) := by
  have hR := grid_data_total_radius (K := K) (p := p) (directionLineTests P.c.z P.z j) P.c.R
  have hinf : (projectiveChartMatrix (K := K) infty).det ≠ 0 := by simp [projective_chart_det_eq_one]
  generalize (p + 1) * P.c.R = N at hR ⊢
  refine ⟨fun a ↦ by simp only [pencil_step_eq_line_eval, signedRelRank, ceil_intCast], ?_, ?_⟩ <;> rw [pencil_step_eq_line_eval]
  · refine top_unique ?_
    calc ⊤ = (const ⊤).gradedJetEvaluation (projectiveChartMatrix infty) P.c := by rw [cell_specialization_const hinf,
        IntegralOppositePair.associated_graded_top]
      _ ≤ _ := cell_specialization_mono (c := P.c) (subspace_le_iff_coe_le.2 fun e ↦ le_top.trans_eq (divisor_generated_eq_top_of_radius_lt _ ?_ e).symm)
    simp only [signedRelRank, hR, ceil_neg, floor_natCast]
    omega
  · refine bot_unique ?_
    calc _ ≤ (const ⊥).gradedJetEvaluation (projectiveChartMatrix infty) P.c := cell_specialization_mono (c := P.c) (subspace_le_iff_coe_le.2 fun e ↦ ?_)
      _ = ⊥ := by rw [cell_specialization_const hinf, IntegralOppositePair.associated_graded_bot]
    have h0 : (star P j).signedRelRank (N + 1) = 0 := by
      simp [signedRelRank, hR]
    rw [h0]
    exact (divisor_generated_zero_eq_bot _ e).trans_le bot_le
open Equiv in
theorem coeff_mem_of_point_matrix_action {j : OnePoint (ZMod p)} {y : TernaryDegreeIndices n → M.W} {m : TernaryDegreeIndices n}
    (hy : generated_subspace_action M.W (ternarySymPowerMatrix (planeIncidenceMatrix (K := K) p j 0) n) y ∈ (monotoneMajorant P n (m.1 1)).1) {π}
    (hπ : IsFiltrationSliceProjection P.c (P.c.R - m.1 1) π) :
    (fun _ ↦ π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using ternary_exponent_sum_eq_degree m
  have hm : m.1 0 + m.1 1 ≤ n := by omega
  obtain ⟨r, hr⟩ := exists_measure_of_slice_difference (swap 0 1) hm (m := m) (by simp [swap_apply_of_ne_of_ne]; omega)
  have hz : ∀ i', (slice (swap (0 : Fin 3) 1) hm i').1 1 = i' := fun i' ↦ by
    simpa using slice_exponent_first (swap (0 : Fin 3) 1) hm i'
  have hr1 : (r : ℕ) = m.1 1 := by rw [← hz r, hr]
  have hR := grid_data_total_radius (K := K) (p := p) (directionLineTests P.c.z P.z j) P.c.R
  have hidx : (star P j).signedRelRank (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 0 + m.1 1 + 1 := by
    generalize (p + 1) * P.c.R = N at hR ⊢
    simp only [DivisorFiltrationData.signedRelRank, hR, Int.ceil_sub_natCast, Int.ceil_natCast]
    omega
  have key := IsFiltrationSliceProjection.project_slice_mem_line_evaluation P.c (𝔟 := (star P j).saturatedDivisorFamily (m.1 0 + m.1 1 + 1))
    (by simp [projective_chart_det_eq_one]) (κ := y ∘ slice (swap 0 1) hm) (i := r)
    (DivisorFiltrationData.divisor_level_le_generated_of_le _ le_rfl (pencil_constraint_of_point_action P (Submodule.mem_inf.1 hy).1 hm))
    (fun i' ↦ by simpa [hz,
        hr1] using slice_mem_pencil_constraint P hy (slice (swap 0 1) hm i')) (by rwa [hr1])
  rw [pencil_step_eq_line_eval, hidx]
  simpa [hr] using key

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
    x ∘ up 0 ∈ (ternaryFilteredSubspace g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := mem_subspace_map.1 hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun k ↦ by
    simpa [mul_apply, h₁, Pi.single_apply, one_apply, eq_comm] using
      congrFun (congrFun (mul_nonsing_inv g hg.isUnit) 1) k
  have hq := action_comp_up_of_row_singleton hinv h₀
  rw [sym_power_inv_action_cancel hg] at hq
  refine ⟨y ∘ up 1, (mem_coordinate_product_iff _ _).2 fun m ↦ ?_, ?_⟩
  · simpa [up_exponent_apply] using (mem_coordinate_product_iff _ _).1 hy (up 1 m)
  · rw [hq, generated_action_apply_apply_eq_mul, ← ternary_sym_power_mul, nonsing_inv_mul g hg.isUnit, ternary_sym_power_one, generated_subspace_action_one_apply]
open Submodule in
theorem rank_tightened_final_le_previous : subspaceRank (monotoneMajorant P (n + 1) (n + 2)) ≤ subspaceRank (P.E n) := by
  have hKernelCondition : monotoneMajorant P (n + 1) (n + 2) ⊓ SubspaceSystem.Sub.pullbackTensorValuation (reindexMatrix K (up (n := n) 0)) ⊥ = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ (mem_bot K).2 (funext fun m ↦ ?_)
    obtain ⟨hA, h0⟩ := mem_inf.1 hx
    by_cases hm : m.1 0 = 0
    · exact coeff_eq_zero_of_mem_final_constraint P hA hm
    · obtain ⟨m', rfl⟩ := exists_up_eq_of_exponent_ne_zero hm
      exact congrFun ((reindex_matrix_action_apply _ x).symm.trans ((mem_bot K).1 h0)) m'
  have hle : (monotoneMajorant P (n + 1) (n + 2)).map (reindexMatrix K (up (n := n) 0)) ≤ P.E n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [reindex_matrix_action_apply]
    obtain ⟨hE, hc⟩ := (mem_tightened_plane_iff P).1 hx
    refine (mem_iff_coordinate_constraints P).2 ⟨fun m ↦ ?_, fun j a ↦ comp_up_mem_point_constraint (point_matrix_row_formula j a) (point_matrix_rewrite j a)
      (((mem_iff_coordinate_constraints P).1 hE).2 j a) fun _ ↦ coeff_eq_zero_of_mem_final_constraint P hx⟩
    have := exponent_le_total_degree m 0
    simpa [up_exponent_apply, show m.1 0 + 1 < n + 2 by omega, sub_add_eq_sub_sub] using hc (up 0 m)
  rw [rank_eq_matrix_image_add_kernel (reindexMatrix K (up (n := n) 0)) _, hKernelCondition, subspace_rank_bot, add_zero]
  exact strictMono_subspace_rank.monotone hle

open Matrix in
def transpose_of_mirror {k} (D : DivisorFiltrationData M k) : DivisorFiltrationData M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa [det_mul, det_fin_two_of] using D.det v
  pairwise_distinct_directions v w h := by simpa [mul_apply, Fin.sum_univ_two] using D.pairwise_distinct_directions h
  z := D.z
  R := D.R
  int := D.int
variable [Infinite K]
def projectiveLineSubspace : DivisorFiltrationData M (primeFieldProjectivePoints p K).card := transpose_of_mirror (nodeDivisorData (primeFieldProjectivePoints p K) (extendPrimeFieldTests p P.H) ((p + 1) * P.c.R))
theorem reflected_pencil_eval_eq_total : (projectiveLineSubspace P).divisorFiltration.evaluationFiber (1, 0) = roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  rw [projectiveLineSubspace, roundedConv, generated_fiber_change_coordinates _ (transpose_of_mirror _) !![1, 0; 0, -1] (by simp [Matrix.det_fin_two_of]) (fun _ ↦ rfl) rfl]
  simp [toRealCoordinates]
theorem reflected_pencil_total_radius : (projectiveLineSubspace P).totalWindowRadius = (p + 1) * ((p + 1) * P.c.R) := grid_data_total_radius (M := M) (extendPrimeFieldTests p P.H) _
/-- Each reflected pencil entry has a matching pencil direction with a proportional first row and the same evaluated filtration. -/
theorem exists_pencil_row_smul_and_eq (v : Fin (primeFieldProjectivePoints p K).card) :
    ∃ j, ∃ c : K, pencilDirectionMatrix K j 0 = c • (projectiveLineSubspace P).g v 0 ∧ (projectiveLineSubspace P).z v = P.H j := by
  obtain ⟨t, hg, hz⟩ := exists_projective_point_plane_pair (K := K) (pencil_eval_is_bounded P) v
  have hg' : (projectiveLineSubspace P).g v = projectiveChartMatrix (primePointEmbedding p t) * !![1, 0; 0, -1] := by rw [← hg]; rfl
  refine ⟨t, ?_⟩
  induction t using OnePoint.rec with
  | infty => exact ⟨-1, by rw [hg']; ext k; fin_cases k <;> simp [pencilDirectionMatrix, projectiveChartMatrix, primePointEmbedding], hz⟩
  | coe s => exact ⟨1, by rw [hg']; ext k; fin_cases k <;> simp [pencilDirectionMatrix, projectiveChartMatrix, primePointEmbedding, Algebra.algebraMap_eq_smul_one], hz⟩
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
    have h := coeff_mem_of_point_matrix_action P (j := j) (y := y) (m := slice (swap 1 2) hd r) (by rwa [h2, hxy]) (by rwa [h2])
    rwa [h2, h0] at h
  · funext k
    rw [← Function.comp_apply (f := x), hs]
    simp [generated_subspace_action_apply, map_sum]
/-- The rank lost by tightening one coefficient condition is bounded by the rank of the corresponding polynomial preimage. -/
theorem rank_tightened_le_next_add_slice {i : ℕ} (hi : i ≤ n) : subspaceRank (monotoneMajorant P n i) ≤ subspaceRank (monotoneMajorant P n (i + 1)) +
    subspaceRank (rowPolynomialPreimage (projectiveLineSubspace P) (commonFiltrationSlice P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := exists_projection_pythagorean P.c (P.c.R - i)
  have hd := Nat.sub_le n i
  have integerNodeProjectiveConv : monotoneMajorant P n i ⊓ (PolynomialFiltrations.coordinateProduct fun _ : Fin (n - i + 1) ↦
      P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1)).pullbackTensorValuation (reindexMatrix K (slice (finRotate 3) hd)) ≤ monotoneMajorant P n (i + 1) := by
    intro x hx
    obtain ⟨hc, hz⟩ := Submodule.mem_inf.1 hx
    rw [mem_subspace_pullback, reindex_matrix_action_apply, mem_coordinate_product_iff] at hz
    obtain ⟨hE, hm⟩ := (mem_tightened_plane_iff P).1 hc
    refine (mem_tightened_plane_iff P).2 ⟨hE, fun m ↦ ?_⟩
    by_cases h : m.1 0 = i
    · have := exponent_le_total_degree m 0
      obtain ⟨r, rfl⟩ := exists_measure_of_slice_difference (finRotate 3) hd (m := m) (by rw [show (finRotate 3) 2 = 0 from rfl]; omega)
      simpa [h] using hz r
    · simpa [show m.1 0 < i + 1 ↔ m.1 0 < i by omega] using hm m
  have hle : (monotoneMajorant P n i).map (reindexMatrix K (slice (finRotate 3) hd)) ≤ rowPolynomialPreimage (projectiveLineSubspace P) (commonFiltrationSlice P.c (P.c.R - i)) i (n - i + 1) ⊔
        PolynomialFiltrations.coordinateProduct fun _ : Fin (n - i + 1) ↦ P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [reindex_matrix_action_apply]
    refine Submodule.mem_sup.2 ⟨_, projected_plane_slice_mem_preimage P hi hx hπ, _, (mem_coordinate_product_iff _ _).2 fun r ↦ ?_,
      funext fun r ↦ add_sub_cancel _ _⟩
    have h2 : (slice (finRotate 3) hd r).1 0 = i := by
      simpa [show (finRotate 3) 2 = 0 from rfl, Nat.sub_sub_self hi] using slice_exponent_third (finRotate 3) hd r
    exact_mod_cast hπ.sub _ (by simpa [h2] using ((mem_tightened_plane_iff P).1 hx).2 (slice (finRotate 3) hd r))
  exact (rank_le_of_map_le_sup _ hle).trans (add_le_add_left (strictMono_subspace_rank.monotone integerNodeProjectiveConv) _)
theorem convolution_fiber_has_integral_cutoff :
    IsBoundedIntegralFiltration (roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  have h := (nodeDivisorData (primeFieldProjectivePoints p K) (extendPrimeFieldTests p P.H) ((p + 1) * P.c.R)).convolution_fiber_has_integral_cutoff (p := toRealCoordinates OnePoint.infty) (by simp [toRealCoordinates])
  rwa [grid_data_total_radius] at h
/-- Intersects a common slice with a reflected pencil step to obtain a subspace contained in the specified total filtration step. -/
theorem common_slice_inf_le_total_step (i r : ℕ) :
    commonFiltrationSlice P.c (P.c.R - i) ⊓ ((projectiveLineSubspace P).divisorFiltration.evaluationFiber (1, 0)).step ((projectiveLineSubspace P).totalWindowRadius - ((primeFieldProjectivePoints p K).card * i + r : ℕ)) ≤
      P.assembledFiltration.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  have h := common_slice_inf_le_conv_step P.c (convolution_fiber_has_integral_cutoff P) (Fact.out : p.Prime).ne_zero
    (P.c.R - i) ((((p + 1) * ((p + 1) * P.c.R) : ℕ) : ℤ) - ((p + 1) * i + r : ℕ))
  rw [reflected_pencil_eval_eq_total, reflected_pencil_total_radius, card_prime_field_projective_points, ProjectivePlaneFiltrationData.assembledFiltration]
  convert h using 3 <;> push_cast <;> ring
open Finset in
omit [Fact p.Prime] [Algebra (ZMod p) K] [Infinite K] in
private theorem sum_triangle_eq_sum_diagonals n (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (n + 1), ∑ r ∈ range (n - i + 1), f i r =
      ∑ d ∈ range (n + 1), ∑ i ∈ range (d + 1), f i (d - i) := by
  rw [sum_range_diag_flip]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [show n + 1 - i = n - i + 1 by simp at hi; omega]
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

theorem ProjectivePlaneFiltrationData.pencil_eval_is_bounded (P : ProjectivePlaneFiltrationData p M) j :
    IsBoundedIntegralFiltration (P.H j) ((p + 1) * P.c.R) :=
  FiltrationRankBounds.pencil_eval_is_bounded P j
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
  · push_cast
    ring
/-- States that the total mean of a projective plane configuration equals the sum of its point means. -/
theorem ProjectivePlaneFiltrationData.mean_proj_plane_eq_sum (P : ProjectivePlaneFiltrationData p M) :
    P.assembledFiltration.slopeMoment = P.c.z.slopeMoment + ∑ j, ∑ a, (P.z j a).slopeMoment := PlaneNormEstimates.mean_proj_plane_eq_sum P P.pencil_eval_is_bounded
/-- States that the sum of line means in a projective plane configuration equals (p + 1) times the sum of point means. -/
theorem ProjectivePlaneFiltrationData.sum_line_means_eq_mul_point_means (P : ProjectivePlaneFiltrationData p M) : ∑ j, (P.directionSectionAtInfinity j).slopeMoment + ∑ a, ∑ b, (P.affineIncidenceSection a b).slopeMoment =
    (p + 1) * (P.c.z.slopeMoment + ∑ j, ∑ a, (P.z j a).slopeMoment) := PlaneNormEstimates.sum_line_means_eq_mul_point_means P
open Finset in
/-- Proves the second-moment inequality relating line norms, point norms, and total norm in a projective plane configuration. -/
theorem ProjectivePlaneFiltrationData.proj_plane_norm_sq_ineq (P : ProjectivePlaneFiltrationData p M) : ∑ j, radialNorm (P.directionSectionAtInfinity j) ^ 2 + ∑ a, ∑ b, radialNorm (P.affineIncidenceSection a b) ^ 2 -
    p * (radialNorm P.c.z ^ 2 + ∑ j, ∑ a, radialNorm (P.z j a) ^ 2) ≤ radialNorm P.assembledFiltration ^ 2 := by
  obtain ⟨n, hl, hu⟩ := (P.eventually_le_rank_bound.and P.isSplitSurjective_fromRows_left).exists
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    simpa using PlaneNormEstimates.sum_const_onePoint_real (p := p) (1 : ℝ)
  have key := hl.trans hu
  simp only [totalRankDeficit, weightedRankDeficit, sum_add_distrib, sum_sub_distrib, ← sum_div,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ZMod.card, hc] at key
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
        (p : ℝ≥0) • scaledOppositeFiltration) ^ 2 := PlaneNormEstimates.plane_convolution_bound_of_discrete ProjectivePlaneFiltrationData.proj_plane_norm_sq_ineq ProjectivePlaneFiltrationData.pencil_eval_is_bounded f c z s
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
    · subst hs0; simp [pencilLine, affinePlanePoint, h0, shiftedLineRepresentative]
    · rw [hs s hs0]
      simp only [pencilLine, affinePlanePoint, OnePoint.elim_some, shiftedLineRepresentative]
      conv_rhs => rw [← X.vector_smul_invariant s _ hs0]
      rw [smul_add, _root_.smul_smul, mul_inv_cancel₀ hs0, one_smul, add_comm]
/-- Identifies secantLine X r r' with the projective line spanned by e p 1 + r • e p 0 and e p 2 + r' • e p 0. -/
theorem secantLine_eq_proj_line (r r' : ZMod p) :
    secantLine X r r' = fun t ↦ X.F (projectiveLineRepresentative (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  induction t using OnePoint.rec with
  | infty => simp [secantLine, affinePlanePoint, projectiveLineRepresentative, projectiveDigitVector]
  | coe s =>
    simp only [secantLine, affinePlanePoint, projectiveLineRepresentative, projectiveDigitVector, OnePoint.elim_some, map_add, map_smul, embed_digit_vector_basis,
      succ_index_embedding_apply]
    congr 1
    module
/-- Shows that the summed pointwise distance between two pencil lines differing only at ∞ equals dist y y'. -/
theorem sum_dist_pencilLine_eq (y y' : M.F) (i) :
    ∑ t, dist (pencilLine X y i t) (pencilLine X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty (fun t _ ht ↦ ?_) (by simp)]
  · rfl
  · induction t using OnePoint.rec with
    | infty => exact absurd rfl ht
    | coe s => simp [pencilLine]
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
  simp only [← norm_prime_field_support_eq_section, prime_field_support_eq_projective]
  exact _root_.Shukta.DigitFiltrations.proj_plane_conv_norm_sq_le j c (affinePlanePoint X) infty
omit [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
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
  have hz : radialNorm z₀ ≤ radialNorm (X.f 0) + η := by unfold radialNorm; linarith [dist_triangle z₀ (X.f 0) 0, h.tendsto_of_approximation]
  simp only [lineNorm_secantLine_eq, norm_affinePlanePoint, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    standard_triple_card] at hConfigurationEstimate hs
  have hz2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radial_norm_nonneg _) hz 2) p.cast_nonneg
  have hN2 := pow_le_pow_left₀ (radial_norm_nonneg _) (norm_conv_pencil_le_lineNorm_add h) 2
  have hE := mul_le_mul_of_nonneg_left (lineNorm_pushed_box_le h)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * p + 1) h.entropyProfile_nonneg)
  change _ * (radialNorm X.vectorLineSection ^ 2 - _) ≤ _
  push_cast at hConfigurationEstimate hs
  nlinarith
end HasApproximateProjectivePair
end ProjectivePlaneEnergy
end Shukta.DigitFiltrations
end
end
end
