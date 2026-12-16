module

public import ShuktaDegree.Nodes.RationalMatrixBounds
public import ShuktaDegree.Nodes.FiniteJetProfilesPart5
public import ShuktaDegree.Nodes.AbcConfiguration
import ShuktaDegree.Elimination.PivotDerivations
public import ShuktaDegree.Nodes.LocalJetTransport
public import ShuktaDegree.AdelicConstruction
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import Filtration.Partition.GaussianPairLaws
public import RankedSubspace.IndependentSublattices
public import Ultraproduct.RankedSystems
public import PolynomialFiltration.GeneratedPairings
import Valuation.Local.PrimePlaceData
import Valuation.Local.PrimeFieldReduction
public import Filtration.Valued.StepComparisons
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients
public import Filtration.Partition.EntropyInputs
public import ShuktaDegree.LatticeDegrees

/-! Combines blockwise degree bounds for four-node sections with grid midpoint inequalities and quantitative near-maximizers. -/

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta
namespace AbcNodePairings
open ArithmeticShukta SubspaceSystem.Sub Matrix
variable {A} (d : ShuktaDegree A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype J] [DecidableEq J]


open Fintype in
private theorem block_diagonal_defect_sum_aux : ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.IsGeneratedSubspace (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.rationalMatrixDegreeDefect (indexedSubspaceProduct S) (blockDiagonal t) = ∑ j, d.rationalMatrixDegreeDefect (S j) (t j) := by
  intro I _
  refine induction_empty_option (P := fun I _ ↦ ∀ [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.IsGeneratedSubspace (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.rationalMatrixDegreeDefect (indexedSubspaceProduct S) (blockDiagonal t) = ∑ j, d.rationalMatrixDegreeDefect (S j) (t j)) ?_ ?_ ?_ I
  · intro I I' _ e ih _ S hS t
    let := ofEquiv I' e.symm
    classical
    rw [← e.sum_comp, ← ih (fun j ↦ S (e j)) (fun j ↦ hS (e j)) (fun j ↦ t (e j)),
      ← d.rat_degree_defect_reindex ((Equiv.refl ι).prodCongr e) ((Equiv.refl κ).prodCongr e)
        (isGeneratedSubspace_pi_subspace fun j ↦ hS (e j))]
    congr 1
    · exact SubspaceAlgebra.subspace_ext_mem fun x ↦ by
        rw [SubspaceAlgebra.mem_reindexShuktaSubspace_iff, mem_indexed_subspace_product, mem_indexed_subspace_product]; exact e.forall_congr_right.symm
    · ext ⟨k, j⟩ ⟨i, j'⟩
      by_cases h : j = j' <;> simp [blockDiagonal_apply, h]
  · intro _ S hS t
    simp [d.rat_degree_defect_zero_of_image_bot (isGeneratedSubspace_pi_subspace hS) (SubspaceAlgebra.subspace_eq_of_isEmpty_index _ _)]
  · intro I _ ih _ S hS t
    classical
    let e (X : Type) : X ⊕ X × I ≃ X × Option I :=
      ⟨Sum.elim (·, none) fun p ↦ (p.1, some p.2),
        fun p ↦ p.2.elim (.inl p.1) fun j ↦ .inr (p.1, j),
        by rintro (_ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    have hS' j : A.IsGeneratedSubspace (S (some j)) := hS _
    rw [sum_option, ← ih _ hS' fun j ↦ t (some j), ← d.rat_degree_defect_block_diagonal (hS none) (isGeneratedSubspace_pi_subspace hS'),
      ← d.rat_degree_defect_reindex (e ι) (e κ) (isGeneratedSubspace_direct_sum (hS none) (isGeneratedSubspace_pi_subspace hS'))]
    congr 1
    · exact SubspaceAlgebra.subspace_ext_mem fun x ↦ by rw [SubspaceAlgebra.mem_reindexShuktaSubspace_iff, mem_subspace_direct_sum, mem_indexed_subspace_product, mem_indexed_subspace_product, Option.forall]; rfl
    · ext ⟨k, _ | j⟩ ⟨i, _ | j'⟩ <;> simp [e, blockDiagonal_apply, fromBlocks]

theorem block_diagonal_degree_defect_eq_sum {S : J → A.M.Sub ι} (hS : ∀ j, A.IsGeneratedSubspace (S j)) (t : J → Matrix κ ι ℚ) :
    d.rationalMatrixDegreeDefect (indexedSubspaceProduct S) (blockDiagonal t) = ∑ j, d.rationalMatrixDegreeDefect (S j) (t j) :=
  block_diagonal_defect_sum_aux d J S hS t
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

open Rat RankedSubspaceSystem Real in
/-- A scaled block row has degree defect bounded by the input row defect minus a restricted defect, with logarithmic scale and dimension terms. -/
theorem scaled_row_defect_le_restricted (h₀ : A.IsGeneratedSubspace S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U}
    (hU : A.IsGeneratedSubspace U) {c q} (hc : 0 < c) (hq : 0 < q) (hn : HasBoundedRatMatrixEntries t (q / c : ℚ)) :
    d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - subspaceRank U) * log c +
      subspaceRank U * log q + d.rationalMatrixDegreeDefect S₀ t - d.rationalRowRestrictedDefect S₀ t U + 3 * mulLogTwiceNat (2 * Fintype.card ι + 1) := by
  have e1 : fromCols (c • t) (q • 1) = c • fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ)) := by
    ext k (i | u) <;> simp [mul_div_cancel₀ q hc.ne']
  have key := (abs_le.1 (d.row_restricted_defect_approx_from_cols h₀ ht hU (div_pos hq hc) hn)).2
  rw [cast_div, log_div (cast_ne_zero.2 hq.ne') (cast_ne_zero.2 hc.ne')] at key
  rw [e1, d.rat_degree_defect_smul (isGeneratedSubspace_direct_sum h₀ hU) _ hc.ne', matrix_map_direct_sum_fromCols, ht, top_sup_eq, rank_top_eq_card_mul_system_rank, A.mass,
    abs_of_pos (cast_pos.2 hc), Fintype.card_unit, Nat.cast_one, mul_one, one_mul]
  linear_combination key
open Fintype in
/-- A surjective block row with factored rows has degree defect bounded by the sum of the factored row defects plus a dimension error. -/
theorem rowwise_defect_le_sum_of_factors {Γ : A.M.Sub ι'} (hΓ : A.IsGeneratedSubspace Γ) (h₀ : A.IsGeneratedSubspace S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : J → A.M.Sub Unit} (hU : ∀ j, A.IsGeneratedSubspace (U j))
    {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ} (hc : ∀ j, c j ≠ 0)
    (hg : ∀ j, HasBoundedRatMatrixEntries (g j) 1) (hActionCompatibility : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((shuktaSubspaceDirectSum Γ (PolynomialFiltrations.coordinateProduct U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum Γ (PolynomialFiltrations.coordinateProduct U)) (fromCols r (q • 1)) ≤
      ∑ j, d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * mulLogTwiceNat ((card ι + 1) * card J + (card ι' + card J)) := by
  let T : Matrix J ((ι ⊕ Unit) × J) ℚ := fun j ↦
    blockDiagonal (fun j ↦ fromCols (c j • t) (q • 1)) ((), j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := fun p a ↦
    Sum.elim (fun i ↦ fromCols (g p.2) 0 i a) (fun _ ↦ fromCols 0 1 p.2 a) p.1
  have hw j : A.IsGeneratedSubspace (shuktaSubspaceDirectSum S₀ (U j)) := isGeneratedSubspace_direct_sum h₀ (hU j)
  have hT : fromCols r (q • 1) = T * G := by
    ext j (i' | j') <;> simp only [mul_apply] <;> simp [T, G, mul_apply,
      sum_prod_type, sum_sum_type, blockDiagonal_apply, hr, Finset.mul_sum,
      mul_assoc, ite_mul]
  have hG : HasBoundedRatMatrixEntries G 1 := by
    rintro ⟨i | u, j⟩ (i' | j') <;> simp [G]
    · exact hg j i i'
    · rw [one_apply]; split_ifs <;> simp
  have h₁ : ((shuktaSubspaceDirectSum Γ (PolynomialFiltrations.coordinateProduct U)).map G : A.M.Sub _) ≤ indexedSubspaceProduct fun j ↦ shuktaSubspaceDirectSum S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_indexed_subspace_product.2 fun j ↦ mem_subspace_direct_sum.2 ⟨?_, ?_⟩
    · convert hActionCompatibility j ⟨_, (mem_subspace_direct_sum.1 hx).1, rfl⟩ using 1
      funext i; rw [generated_subspace_action_apply, generated_subspace_action_apply]; simp [G, sum_sum_type]
    · convert SubspaceAlgebra.mem_coordinate_product_iff.1 (mem_subspace_direct_sum.1 hx).2 j using 1
      funext u; rw [generated_subspace_action_apply]; simp [G, sum_sum_type, one_apply]
  have le := subspace_map_mono T h₁
  rw [subspace_map_map_eq_mul, ← hT, top] at le
  have key := d.coordinateMonomial (isGeneratedSubspace_pi_subspace hw) (isGeneratedSubspace_direct_sum hΓ (is_generated_coordinate_product hU)) one_pos hG h₁ (by simp [hT])
    (top.trans (top_unique le).symm)
  have statusFlagWeight := block_diagonal_degree_defect_eq_sum d hw fun j ↦ fromCols (c j • t) (q • 1)
  rw [← d.rat_degree_defect_reindex (Equiv.refl _) (Equiv.punitProd J) (isGeneratedSubspace_pi_subspace hw), SubspaceAlgebra.reindexShuktaSubspace_refl] at statusFlagWeight
  erw [statusFlagWeight] at key
  simpa using key
open Filter in
omit [DecidableEq J] in
theorem exists_endomorphism_with_blocks (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, HasBoundedRatMatrixEntries t (q / c j : ℚ) := by
  obtain ⟨q, hq, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j ↦
    eventually_all.2 fun k ↦ eventually_all.2 fun i ↦
      eventually_ge_atTop (|t k i| * c j))).exists
  exact ⟨q, hq, fun j k i ↦ by exact_mod_cast (le_div_iff₀ (hc j)).2 (h j k i)⟩
open ArithmeticShukta SubspaceSystem.Sub Matrix
variable {A : ArithmeticShukta} {y z : A.M.F} {R₀ R₁ e : ℕ}

def graphComparison (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i ↦
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def scaleFiltration (c x : ℚ) (R₀ e j : ℕ) := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem normalized_jet_row_entries_le_one {x} (hx : 1 ≤ x) (j : ℕ) : HasBoundedRatMatrixEntries (graphComparison x R₀ e j) 1 := by
  intro k i
  simp only [graphComparison, of_apply]
  split_ifs
  · have h : |(i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) : ℚ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_one₀ ((div_le_one (by positivity)).2 <| by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le))
        (by positivity)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx))
    exact_mod_cast h
  · simp
theorem normalized_jet_row_maps_into_step_sum (hy : PolynomialFiltrations.IsBoundedIntegralFiltration y R₀) x (j : ℕ) :
    (jetCoefficientProduct y R₀ e).map (graphComparison x R₀ e j) ≤ integerStepDirectSum y R₀ := by
  refine matrix_map_const_product_le fun k i hk ↦ ?_
  have hk' : k.1 = 2 * R₀ - i.1 := by
    by_contra h
    exact hk (by simp [graphComparison, h])
  rcases le_or_gt i.1 (2 * R₀) with h | h
  · refine le_of_eq (congrArg _ ?_)
    rw [hk', Nat.cast_sub h]
    push_cast
    ring
  · rw [show ((k.1 : ℕ) : ℝ) - R₀ = -R₀ by rw [hk', Nat.sub_eq_zero_of_le h.le]; simp, hy.2.1]
    exact le_top
/-- A row of the truncated triangular basis matrix factors as a scalar times a rational power row applied to normalized coefficients. -/
theorem triangular_row_eq_scaled_power_row {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q} (h : q ≤ e) j i :
    truncatedTriangularBasisMatrix a c q e j i =
      scaleFiltration c (c / a) R₀ e j * (rationalPowerRowMatrix (c / a) R₀ * graphComparison (c / a) R₀ e j) () i := by
  have hx := div_ne_zero hc ha
  rw [truncated_triangular_basis_apply h, mul_apply,
    Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩ (fun k _ hk ↦ by
      simp only [graphComparison, of_apply]
      rw [if_neg fun h' ↦ hk (Fin.ext h'), mul_zero]) (by simp)]
  simp only [rationalPowerRowMatrix, graphComparison, of_apply, if_true]
  rcases lt_or_ge i.1 j with hij | hij
  · rw [Nat.choose_eq_zero_of_lt hij]
    simp
  rw [mul_left_comm ((c / a) ^ (_ : ℤ)), inv_pow, ← zpow_natCast (c / a) (i.1 - 2 * R₀),
    ← _root_.zpow_neg, ← zpow_add₀ hx, scaleFiltration, mul_mul_mul_comm, ← zpow_add₀ hx,
    show (e : ℤ) - 1 - j = ((e - 1 - i.1 + (i.1 - j) : ℕ) : ℤ) by omega,
    show ((j : ℕ) : ℤ) - R₀ + (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀ + -((i.1 - 2 * R₀ : ℕ) : ℤ)) =
      -((i.1 - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, zpow_natCast, div_pow]
  field_simp
  ring
open Real in
theorem log_jet_row_scalar_eq {a c : ℕ} (ha : 0 < a) (hc : 0 < c) j : log (scaleFiltration c (c / a) R₀ e j) =
    e * log 2 + (e - 1 - j) * log c + (j - R₀) * log (c / a) := by
  rw [scaleFiltration]
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_zpow, log_zpow]
  push_cast
  ring
variable (d : ShuktaDegree A) {Γ : A.M.Sub (Fin e)}

open Real Finset PolynomialFiltrations RankedSubspaceSystem in
/-- A positive scaling of the identity block gives the archimedean row defect bound with a restricted filtration correction. -/
theorem exists_scaled_abc_row_defect_le {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.IsGeneratedSubspace Γ)
    (hLeftFiltrationGenerated : A.IsFinitelyGeneratedFiltration y) (hy : IsBoundedIntegralFiltration y R₀) (hRightFiltrationGenerated : A.IsFinitelyGeneratedFiltration z) (le : Γ ≤ jetCoefficientProduct y R₀ e)
    (top : Γ.map (truncatedTriangularBasisMatrix (a : ℚ) c (2 * R₁) e) ⊔ integralStepWindow z R₁ = ⊤) {m : ℝ}
    (hPowerRowDegreeBound : d.rationalMatrixDegreeDefect (integerStepDirectSum y R₀) (rationalPowerRowMatrix (c / a) R₀) ≤ y.slopeMoment * log (c / a) + m) :
    ∃ q : ℚ, 0 < q ∧
    d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁)) (fromCols (truncatedTriangularBasisMatrix (a : ℚ) c (2 * R₁) e) (q • 1)) -
        subspaceRank (integralStepWindow z R₁) * log q ≤
      ∑ j, subspaceCodimension z R₁ j *
          (e * log 2 + (e - 1 - j) * log c - (R₀ - j - y.slopeMoment) * log (c / a)) -
        d.powerRowFiltrationDefect z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * mulLogTwiceNat (4 * R₀ + 3)) +
        3 * mulLogTwiceNat ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc := ha.trans_le hac
  have hx1 : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have hCardinalityPos (j : Fin (2 * R₁)) : 0 < scaleFiltration c (c / a) R₀ e j := by
    unfold scaleFiltration
    positivity
  obtain ⟨q, hq, hn⟩ := exists_endomorphism_with_blocks (rationalPowerRowMatrix (c / a) R₀) hCardinalityPos
  refine ⟨q, hq, ?_⟩
  have hAuxiliaryCardBound := integer_step_direct_sum_generated hLeftFiltrationGenerated R₀
  have ht := power_row_image_integer_steps_eq_top hy (zero_lt_one.trans_le hx1).ne'
  have hU (j : Fin (2 * R₁)) : A.IsGeneratedSubspace (z.step (R₁ - j)) := hRightFiltrationGenerated.2 _
  have replicateSubspace := rowwise_defect_le_sum_of_factors d hΓ hAuxiliaryCardBound ht hU (q := q) (ne_of_gt <| hCardinalityPos ·) (normalized_jet_row_entries_le_one hx1 ·)
    (fun _ ↦ (subspace_map_mono _ le).trans (normalized_jet_row_maps_into_step_sum hy _ _))
    (triangular_row_eq_scaled_power_row (by positivity) (by positivity) he)
    (by rw [matrix_map_direct_sum_fromCols, matrix_map_unit_smul hq.ne'.isUnit, subspace_map_one]; exact top)
  simp only [Fintype.card_fin] at replicateSubspace
  rw [show 2 * R₀ + 1 + 1 = 2 * R₀ + 2 by omega] at replicateSubspace
  rw [ShuktaDegree.powerRowFiltrationDefect]
  set S₀ := integerStepDirectSum y R₀
  set t := rationalPowerRowMatrix (c / a) R₀
  have hRowDefectBound : ∀ j : Fin (2 * R₁),
      d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S₀ (z.step (R₁ - j))) (fromCols (scaleFiltration c (c / a) R₀ e j • t) (q • 1)) ≤
      subspaceCodimension z R₁ j *
          (e * log 2 + (e - 1 - j) * log c - (R₀ - j - y.slopeMoment) * log (c / a)) -
        (d.rationalRowRestrictedDefect S₀ t (z.step (R₁ - j)) - subspaceRank (z.step (R₁ - j)) * (y.slopeMoment * log (c / a))) +
        subspaceRank (z.step (R₁ - j)) * log q + (m + 3 * mulLogTwiceNat (4 * R₀ + 3)) := fun j ↦ by
    have h := scaled_row_defect_le_restricted d hAuxiliaryCardBound ht (hU j) (hCardinalityPos j) hq (hn j)
    rw [Fintype.card_fin, show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring, log_jet_row_scalar_eq ha hc] at h
    rw [subspaceCodimension]
    linear_combination h + hPowerRowDegreeBound
  have key := sum_le_sum fun j (_ : j ∈ univ) ↦ hRowDefectBound j
  rw [sum_ioc_eq_reverse_range R₁ fun s : ℝ ↦
    d.rationalRowRestrictedDefect S₀ t (z.step s) - subspaceRank (z.step s) * (y.slopeMoment * log |((c / a : ℚ) : ℝ)|)]
  simp only [integralStepWindow, rank_coordinate_product_eq_sum, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul] at key ⊢
  push_cast [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / a)] at key ⊢
  linarith
end AbcNodePairings
namespace AbcNodePairings
open MetricCone ArithmeticShukta Matrix SubspaceSystem.Sub
variable {A : ArithmeticShukta}

def standardTriple : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem triple_matrix_det_ne_zero (v : Fin 3) : (standardTriple v).det = 1 := by
  fin_cases v <;> simp [standardTriple, det_fin_two]
theorem standard_triple_cast_det_ne_zero (v : Fin 3) : (castIntMatrix ℚ (standardTriple v)).det ≠ 0 := by
  rw [castIntMatrix, ← Int.cast_det, triple_matrix_det_ne_zero]
  simp
theorem standard_triple_max_abs_le_one (v : Fin 3) : intMatrixMaxAbs (standardTriple v) ≤ 1 := by
  fin_cases v <;> decide
namespace AbcNodeConfiguration
variable {a b c : ℕ} {E : PolynomialFiltrations.DivisorFiltrationData A.M 4} {R₀ R₁ : ℕ} {ν : PrimeLocalPointFamily A} (h : AbcNodeConfiguration a b c E R₀ R₁ ν)
include h

theorem standard_triple_rows_eq_node_rows (v : Fin 3) : castIntMatrix ℚ (standardTriple v) 0 = E.g v.castSucc 0 := by
  rw [show E.g v.castSucc 0 = _ from congrFun h.replicateSubspace v.castSucc]
  fin_cases v <;> ext i <;> fin_cases i <;> simp [standardTriple]
theorem pairwise_distinct_directions : Pairwise fun v w : Fin 3 ↦ castIntMatrix ℚ (standardTriple v) 0 0 * castIntMatrix ℚ (standardTriple w) 0 1 ≠
    castIntMatrix ℚ (standardTriple v) 0 1 * castIntMatrix ℚ (standardTriple w) 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [standardTriple] at hvw ⊢
def recoverAtThreePoints : IntegralNodeFamily A 3 :=
  ⟨⟨fun v ↦ castIntMatrix ℚ (standardTriple v), standard_triple_cast_det_ne_zero, h.pairwise_distinct_directions, fun v ↦ E.z v.castSucc, fun _ ↦ R₀, h.int⟩,
    standardTriple, fun _ ↦ rfl, triple_matrix_det_ne_zero, fun _ ↦ h.fin _, 1, standard_triple_max_abs_le_one⟩

theorem triple_total_radius_eq : h.recoverAtThreePoints.totalWindowRadius = 3 * R₀ := by
  simp [recoverAtThreePoints, PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius]
theorem sections_le_node_constraints e v :
    h.recoverAtThreePoints.divisorConstrainedLevel e ≤ chartTransformedFamily (castIntMatrix ℚ (standardTriple v)) (E.z v.castSucc) R₀ e :=
  iInf_le _ v
/-- The four-node section space is the standard triple section space intersected with the pullback of the fourth node step space. -/
theorem abc_sections_eq_triple_inf_comap {e} (he : 2 * R₁ ≤ e) :
    E.divisorConstrainedLevel e =
      h.recoverAtThreePoints.divisorConstrainedLevel e ⊓ (PolynomialFiltrations.integralStepWindow (E.z 3) R₁).pullbackTensorValuation (castIntMatrix ℚ (truncatedTriangularBasisMatrix (a : ℤ) c (2 * R₁) e)) := by
  have hR : E.R (Fin.last 3) = R₁ := by rw [h.range]; rfl
  rw [sections_succ_eq_inf_last E h.recoverAtThreePoints.toDivisorFiltrationData h.standard_triple_rows_eq_node_rows (fun _ ↦ rfl)
      (fun v ↦ by fin_cases v <;> simp [recoverAtThreePoints, h.range]) e, cast_int_truncated_triangular_basis he, hR,
    node_jet_eq_triangular_comap (Nat.cast_ne_zero.2 h.abc_sum_ne_zero) (E.det _) (congrFun h.replicateSubspace (Fin.last 3))
      (hR ▸ h.fourth_node_has_integral_cutoff) he]
  rfl
theorem two_le_residue_prime : 2 * R₁ ≤ 2 * E.totalWindowRadius := by
  rw [h.totalWindowRadius]
  omega
theorem exists_output_row_eq_input :
    integerMatrixSubspaceImage (fromCols (truncatedTriangularBasisMatrix (a : ℤ) c (2 * R₁) (2 * E.totalWindowRadius))
      (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (shuktaSubspaceDirectSum (h.recoverAtThreePoints.divisorConstrainedLevel (2 * E.totalWindowRadius)) (PolynomialFiltrations.integralStepWindow (E.z 3) R₁)) = ⊤ := by
  refine graph_row_image_top_of_rank_eq _ ?_
  rw [← h.abc_sections_eq_triple_inf_comap h.two_le_residue_prime, rank_sections_of_total_radius_le _ le_rfl, rank_sections_of_total_radius_le _ (by rw [h.triple_total_radius_eq, h.totalWindowRadius]; omega),
    rank_integral_jet_eq_mean_add_radius h.fourth_node_has_integral_cutoff, h.triple_total_radius_eq]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, recoverAtThreePoints, h.range, h.totalWindowRadius, A.mass]
  ring
variable (d : ShuktaDegree A)

open Real Finset in
include d in
/-- The three valuation pairings and their deficit corrections are bounded by the weighted graph defects at primes dividing the inputs. -/
theorem abc_valuation_terms_le_local_defects :
    A.valuationFiltrationPairingSum a (E.z 3) (E.z 0) + A.valuationFiltrationPairingSum b (E.z 3) (E.z 1) + A.valuationFiltrationPairingSum c (E.z 3) (E.z 2) +
      (log a * ((R₀ - (E.z 0).slopeMoment) * (R₁ - (E.z 3).slopeMoment) - jetDeficitMoment (E.z 3) R₁) +
        log b * ((R₀ - (E.z 1).slopeMoment) * (R₁ - (E.z 3).slopeMoment) - jetDeficitMoment (E.z 3) R₁) +
        log c * ((R₀ - (E.z 2).slopeMoment) * (R₁ - (E.z 3).slopeMoment) - jetDeficitMoment (E.z 3) R₁)) ≤
    ∑ ℓ ∈ natPrimeFactorSet a ∪ natPrimeFactorSet b ∪ natPrimeFactorSet c, log ℓ * A.localMatrixDefectReal ℓ
      (fromCols (truncatedTriangularBasisMatrix (a : ℤ) c (2 * R₁) (2 * E.totalWindowRadius)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (shuktaSubspaceDirectSum (h.recoverAtThreePoints.divisorConstrainedLevel (2 * E.totalWindowRadius)) (PolynomialFiltrations.integralStepWindow (E.z 3) R₁)) := by
  have key (v : Fin 3) (u : ℕ) (hu : u ≠ 0) (statusFlagWeight : standardTriple v 0 0 * a + standardTriple v 0 1 * c = (u : ℤ)) := by
    have := valuation_pairing_le_graph_defect d (node_subspace_is_generated _ h.recoverAtThreePoints.fin _) (h.fin _) (h.fin 3) h.fourth_node_has_integral_cutoff (triple_matrix_det_ne_zero v)
      (h.sections_le_node_constraints _ v) h.exists_output_row_eq_input hu fun j i ↦ by rw [← statusFlagWeight]; exact node_linear_eval_pow_dvd_basis_entry h.two_le_residue_prime _ _ j i
    rwa [sum_deficit_mul_affine_eq h.fourth_node_has_integral_cutoff (R₀ - (E.z v.castSucc).slopeMoment) 1
      (f := fun j ↦ (R₀ : ℝ) - j - (E.z v.castSucc).slopeMoment) fun j ↦ by ring, one_mul] at this
  have ha := key 0 a h.abc_left_ne_zero (by simp [standardTriple])
  have hb := key 1 b h.abc_right_ne_zero (by simp [standardTriple]; have := h.add; omega)
  have hc := key 2 c h.abc_sum_ne_zero (by simp [standardTriple])
  simp only [Fin.reduceCastSucc] at ha hb hc
  rw [sum_union (disjoint_union_left.2 ⟨disjoint_prime_factors_of_coprime h.abc_left_ne_zero h.abc_sum_ne_zero h.abc_left_coprime_sum,
    disjoint_prime_factors_of_coprime h.abc_right_ne_zero h.abc_sum_ne_zero h.abc_right_coprime_sum⟩),
    sum_union (disjoint_prime_factors_of_coprime h.abc_left_ne_zero h.abc_right_ne_zero h.localMatrixComap)]
  linarith
open Nat PolynomialFiltrations in
theorem filteredCoefficientSubmodule {m} (hPowerRowDegreeBound : d.rationalMatrixDegreeDefect (integerStepDirectSum (E.z 0) R₀) (rationalPowerRowMatrix (c / a) R₀) ≤
      (E.z 0).slopeMoment * Real.log (c / a) + m) :
    d.localPointAdjustedDegree ν (h.recoverAtThreePoints.divisorConstrainedLevel (2 * E.totalWindowRadius)) - d.localPointAdjustedFiltrationDegree ν (E.z 3) + A.valuationFiltrationPairingSum a (E.z 3) (E.z 0) +
        A.valuationFiltrationPairingSum b (E.z 3) (E.z 1) + A.valuationFiltrationPairingSum c (E.z 3) (E.z 2) + d.powerRowFiltrationDefect (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.totalWindowRadius + ∑ v, (E.z v).slopeMoment) * (R₁ - (E.z 3).slopeMoment) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.totalWindowRadius + R₀)) + mulLogTwiceNat (2 * E.totalWindowRadius + 2 * R₁) +
          2 * R₁ * (m + 3 * mulLogTwiceNat (4 * R₀ + 3)) +
          3 * mulLogTwiceNat ((2 * R₀ + 2) * (2 * R₁) + (2 * E.totalWindowRadius + 2 * R₁))) ≤
      d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) := by
  have hΓ := node_subspace_is_generated _ h.recoverAtThreePoints.fin (2 * E.totalWindowRadius)
  have hS : A.IsGeneratedSubspace (integralStepWindow (E.z 3) R₁) := is_generated_coordinate_product fun j ↦ (h.fin 3).2 _
  have hs := Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨h.prime_divisors_disjoint_local_support (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) c) _) h.abc_left_ne_zero,
      h.prime_divisors_disjoint_local_support (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) c) _) h.abc_right_ne_zero⟩,
      h.prime_divisors_disjoint_local_support (dvd_mul_of_dvd_left (dvd_mul_left c _) _) h.abc_sum_ne_zero⟩
  have hSectionsLeFirstNodeConstraint := h.sections_le_node_constraints (2 * E.totalWindowRadius) 0
  rw [show castIntMatrix ℚ (standardTriple 0) = 1 by simp [standardTriple], adapted_jet_one_eq_coefficient_product] at hSectionsLeFirstNodeConstraint
  have top := h.exists_output_row_eq_input
  rw [integerMatrixSubspaceImage, cast_int_fromCols_append_identity, matrix_map_direct_sum_fromCols, subspace_map_one, cast_int_truncated_triangular_basis h.two_le_residue_prime] at top
  obtain ⟨q, hq, statusFlagWeight⟩ := exists_scaled_abc_row_defect_le d h.a_pos (by have := h.add; omega) h.two_le_residue_prime hΓ (h.fin 0) (h.int 0)
    (h.fin 3) hSectionsLeFirstNodeConstraint top hPowerRowDegreeBound
  have hGraphAdjustedDegreeBound := adjusted_degree_inf_comap_ge d _ ν hΓ hS h.exists_output_row_eq_input _ hs hq
  rw [← h.abc_sections_eq_triple_inf_comap h.two_le_residue_prime, cast_int_truncated_triangular_basis h.two_le_residue_prime] at hGraphAdjustedDegreeBound
  have hFourthStepSumDegreeEq : d.localPointAdjustedDegree ν (integralStepWindow (E.z 3) R₁) = -d.localPointAdjustedFiltrationDegree ν (E.z 3) := by
    rw [integralStepWindow, d.adjusted_degree_unit_direct_sum ν fun j ↦ (h.fin 3).2 _, d.adjusted_filtration_degree_eq_neg_sum ν (h.fin 3) h.fourth_node_has_integral_cutoff, neg_neg,
      sum_ioc_eq_reverse_range R₁ fun x ↦ d.localPointAdjustedDegree ν ((E.z 3).step x)]
  have loc := h.abc_valuation_terms_le_local_defects d
  have hWitnessSecondCondition : (0 : ℝ) < b := by exact_mod_cast pos_of_ne_zero h.abc_right_ne_zero
  have hc0 : (0 : ℝ) < c := by exact_mod_cast pos_of_ne_zero h.abc_sum_ne_zero
  rw [Real.log_div hc0.ne' (cast_ne_zero.2 h.abc_left_ne_zero)] at statusFlagWeight
  have hsum : ∑ j, subspaceCodimension (E.z 3) R₁ j * ((2 * E.totalWindowRadius : ℕ) * Real.log 2 +
      ((2 * E.totalWindowRadius : ℕ) - 1 - j) * Real.log c -
        (R₀ - j - (E.z 0).slopeMoment) * (Real.log c - Real.log a)) = _ :=
    sum_deficit_mul_affine_eq h.fourth_node_has_integral_cutoff ((2 * E.totalWindowRadius : ℕ) * Real.log 2 + ((2 * E.totalWindowRadius : ℕ) - 1) * Real.log c -
      (R₀ - (E.z 0).slopeMoment) * (Real.log c - Real.log a)) (Real.log a) fun j ↦ by ring
  rw [hsum] at statusFlagWeight
  have hLogRightLeLogSum : Real.log b ≤ Real.log c :=
    Real.log_le_log hWitnessSecondCondition (cast_le.2 (by have := h.add; omega))
  have hLogSumLeLogTwoAddLogRight : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hWitnessSecondCondition.ne']
    exact Real.log_le_log hc0
      (by exact_mod_cast (by have := h.le; have := h.add; omega : c ≤ 2 * b))
  have L2 := Real.log_nonneg one_le_two
  have radiusWitness : (0 : ℝ) ≤ R₀ := cast_nonneg _
  have hRadiusBoundOrEq : (0 : ℝ) ≤ R₁ := cast_nonneg _
  have embeddedTransferKernel := Real.log_natCast_nonneg c
  have μ1 := abs_le.1 (abs_mean_le_of_integral_cutoff (h.int 1) : |(E.z 1).slopeMoment| ≤ R₀)
  have hUnmatchedFiberBound := abs_le.1 (abs_mean_le_of_integral_cutoff h.fourth_node_has_integral_cutoff)
  have M0 := jet_deficit_moment_nonneg (z := E.z 3) (R := R₁)
  have hFourthDeficitMomentLe := jet_deficit_moment_le_two_mul_sq (z := E.z 3) (R := R₁)
  have first_value_bound_pos := sub_nonneg.2 hUnmatchedFiberBound.2
  have D1 : (R₁ : ℝ) - (E.z 3).slopeMoment ≤ 2 * R₁ := by linarith
  have initialBudget := sub_nonneg.2 μ1.2
  have tagInvariantSpliceProduct := mul_le_mul_of_nonneg_right (by linarith : Real.log c - Real.log 2 ≤ Real.log b)
    (mul_nonneg initialBudget first_value_bound_pos)
  have BinaryResidueField := mul_le_mul_of_nonneg_right hLogRightLeLogSum M0
  have hWeightedComparison := mul_le_mul_of_nonneg_left hFourthDeficitMomentLe embeddedTransferKernel
  have hMainEstimateComparison :=
    mul_le_mul_of_nonneg_left (by nlinarith : ((R₁ : ℝ) - (E.z 3).slopeMoment) ^ 2 ≤ 4 * R₁ ^ 2) embeddedTransferKernel
  have hWeightedTermComparison := mul_nonneg embeddedTransferKernel first_value_bound_pos
  have hSummationIdentity := mul_le_mul_of_nonneg_left (mul_le_mul D1
    (by linarith : 7 * (R₀ : ℝ) + 2 * R₁ - (E.z 1).slopeMoment ≤ 8 * R₀ + 2 * R₁) (by linarith)
    (by positivity)) L2
  push_cast [h.totalWindowRadius, Fintype.card_fin, Fin.sum_univ_four] at statusFlagWeight hGraphAdjustedDegreeBound ⊢
  linarith
end AbcNodeConfiguration
end AbcNodePairings
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace BlockwiseDegreeEstimates

section Lattice
variable {L : Type} [NormalizedCompleteValuedLattice L] {δ : ℝ}

/-- Scales a filtration by one half and discretizes it so that its steps read the even grid indices of the original. -/
def evenGridHalf (hδ : 0 < δ) (w : ValuedFiltration L) := ((1 / 2 : ℝ≥0) • w).discretizeLevels δ 0 hδ
/-- Scales, translates, and discretizes a filtration so that its steps read the odd grid indices of the original. -/
def oddGridHalf (hδ : 0 < δ) (w : ValuedFiltration L) :=
  (((1 / 2 : ℝ≥0) • w).translateLevels (δ / 2)).discretizeLevels δ 0 hδ

theorem even_grid_half_step (hδ : 0 < δ) (w : ValuedFiltration L) a :
    (evenGridHalf hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [evenGridHalf, ValuedFiltration.step_discretize_levels, ValuedFiltration.smul_filtration_step (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
open ValuedFiltration in
theorem odd_grid_half_step (hδ : 0 < δ) (w : ValuedFiltration L) a :
    (oddGridHalf hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [oddGridHalf, step_discretize_levels, step_translate_levels, smul_filtration_step (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem ceil_int_mul_grid_div_eq (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
open Int in
/-- A filtration described by either parity of a double-radius grid step formula is bounded on the grid of half that radius. -/
theorem bounded_grid_half_of_step_formula (hδ : 0 < δ) {r : ℕ} {w y : ValuedFiltration L} (hw : IsBoundedGridFiltration w δ (r * δ + r * δ))
    {j : ℤ} (h₀ : 0 ≤ j) (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) :
    IsBoundedGridFiltration y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a ↦ ?_, ?_, fun a ha ↦ ?_⟩
  · rw [hy, hy, mul_div_cancel_left₀ _ hδ.ne', ceil_intCast]
  · rw [hy, neg_div, mul_div_cancel_right₀ _ hδ.ne', ceil_neg, floor_natCast]
    refine top_le_iff.1 (hw.2.1.ge.trans (w.anti ?_))
    push_cast
    nlinarith
  · rw [hy]
    have hc := lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have hc' : (r : ℝ) + 1 ≤ (⌈a / δ⌉ : ℝ) := by exact_mod_cast hc
    refine hw.2.2 _ ?_
    push_cast
    nlinarith
theorem bounded_grid_even_half (hδ : 0 < δ) {r : ℕ} {w : ValuedFiltration L} (hw : IsBoundedGridFiltration w δ (r * δ + r * δ)) :
    IsBoundedGridFiltration (evenGridHalf hδ w) δ (r * δ) :=
  bounded_grid_half_of_step_formula hδ hw (j := 0) le_rfl zero_le_one fun a ↦ by rw [even_grid_half_step, sub_zero]
theorem bounded_grid_odd_half (hδ : 0 < δ) {r : ℕ} {w : ValuedFiltration L} (hw : IsBoundedGridFiltration w δ (r * δ + r * δ)) :
    IsBoundedGridFiltration (oddGridHalf hδ w) δ (r * δ) :=
  bounded_grid_half_of_step_formula hδ hw (j := 1) zero_le_one le_rfl (odd_grid_half_step hδ w)
open Finset in
theorem sum_even_odd_eq_doubled_interval (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← sum_filter_add_sum_filter_not _ (fun i : ℤ ↦ Even i) f]
  congr 1
  · refine sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
  · refine sum_nbij' (2 * · - 1) ((· + 1) / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
/-- The integrals of a function vanishing at both lattice extremes over the two parity halves sum to its integral over the original grid. -/
theorem integral_even_add_odd_grid (hδ : 0 < δ) {r : ℕ} {w : ValuedFiltration L} (hw : IsBoundedGridFiltration w δ (r * δ + r * δ))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((evenGridHalf hδ w).step a)) + ∫ a, χ ((oddGridHalf hδ w).step a) = ∫ a, χ (w.step a) := by
  have e := sum_even_odd_eq_doubled_interval (fun i : ℤ ↦ χ (w.step (i * δ))) r
  rw [(bounded_grid_even_half hδ hw).intervalIntegral_ite_neg_eq hδ χ h₀ h₁ le_rfl,
    (bounded_grid_odd_half hδ hw).intervalIntegral_ite_neg_eq hδ χ h₀ h₁ le_rfl,
    hw.intervalIntegral_ite_neg_eq hδ χ h₀ h₁ (r := 2 * r) (le_of_eq (by push_cast; ring)), ← e, mul_add]
  congr 2 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [even_grid_half_step, ceil_int_mul_grid_div_eq hδ]
  · rw [odd_grid_half_step, ceil_int_mul_grid_div_eq hδ]
theorem half_smul_convolution_eq_mid (y z : ValuedFiltration L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul]
  norm_num
variable (hm : totalValuation L = 1)
include hm

theorem centered_grid_norm_le_add_mesh hδ (x : ValuedFiltration L) : radialNorm (x.discretizeLevels δ 0 hδ).centerBySlopeMoment ≤ radialNorm x.centerBySlopeMoment + δ := by
  have h₁ := ValuedFiltration.centered_dist_le_dist hm (x.discretizeLevels δ 0 hδ) x
  have h₂ := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val hδ x (θ := 0)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at h₂
  have h₃ := dist_triangle (x.discretizeLevels δ 0 hδ).centerBySlopeMoment x.centerBySlopeMoment 0
  simp only [radialNorm]
  linarith
theorem centered_norm_le_grid_radius {y : ValuedFiltration L} {R} (hR : 0 ≤ R) (hy : IsBoundedGridFiltration y δ R) : radialNorm y.centerBySlopeMoment ≤ R :=
  (ValuedFiltration.centered_norm_le_norm hm y).trans <| (sq_le_sq₀ (radial_norm_nonneg y) hR).1 <| by
    simpa [hm] using ValuedFiltration.radial_norm_sq_le_of_bounded_steps hy.2.1 hy.2.2
/-- CAT(0) midpoint convexity bounds the squared centered norm of a mesh approximation by the midpoint estimate plus a grid error. -/
theorem centered_norm_sq_le_midpoint_bound {y z u : ValuedFiltration L} {R} (hδ : 0 < δ) (hR : δ ≤ R)
    (hy : IsBoundedGridFiltration y δ R) (hz : IsBoundedGridFiltration z δ R) (hu : radialNorm u.centerBySlopeMoment ≤ radialNorm (mid y z).centerBySlopeMoment + δ) :
    radialNorm u.centerBySlopeMoment ^ 2 ≤ (radialNorm y.centerBySlopeMoment ^ 2 + radialNorm z.centerBySlopeMoment ^ 2) / 2 - dist y.centerBySlopeMoment z.centerBySlopeMoment ^ 2 / 4 + 3 * R * δ := by
  have hc := ValuedFiltration.centered_midpoint_variance_le hm y z
  have ny := centered_norm_le_grid_radius hm (hδ.le.trans hR) hy
  have nz := centered_norm_le_grid_radius hm (hδ.le.trans hR) hz
  have u₀ := radial_norm_nonneg u.centerBySlopeMoment
  have hCenteredMidpointNormLe := (sq_le_sq₀ (radial_norm_nonneg _) (hδ.le.trans hR)).1 (by
    nlinarith [sq_nonneg (dist y.centerBySlopeMoment z.centerBySlopeMoment), radial_norm_nonneg y.centerBySlopeMoment, radial_norm_nonneg z.centerBySlopeMoment])
  nlinarith [mul_le_mul hu hu u₀ (u₀.trans hu), mul_le_mul_of_nonneg_right hCenteredMidpointNormLe hδ.le,
    mul_le_mul_of_nonneg_right hR hδ.le]
theorem centered_even_half_conv_norm_le (hδ : 0 < δ) (y z : ValuedFiltration L) :
    radialNorm (evenGridHalf hδ (y ⊞₂ z)).centerBySlopeMoment ≤ radialNorm (mid y z).centerBySlopeMoment + δ := by
  rw [evenGridHalf, half_smul_convolution_eq_mid]
  exact centered_grid_norm_le_add_mesh hm hδ _
theorem centered_odd_half_conv_norm_le (hδ : 0 < δ) (y z : ValuedFiltration L) :
    radialNorm (oddGridHalf hδ (y ⊞₂ z)).centerBySlopeMoment ≤ radialNorm (mid y z).centerBySlopeMoment + δ := by
  rw [oddGridHalf, half_smul_convolution_eq_mid]
  simpa only [ValuedFiltration.centered_shift_eq hm] using centered_grid_norm_le_add_mesh hm hδ ((mid y z).translateLevels (δ / 2))
end Lattice

variable {A} (d : ShuktaDegree A) (ν : A.PrimeLocalPointFamily)

def IsScaledIntegral (A : ArithmeticShukta) δ R := {y | A.IsFinitelyGeneratedFiltration y ∧ IsBoundedGridFiltration y δ R}

def windowBump (Λ : ℝ) (y : A.M.F) := -d.localPointAdjustedFiltrationDegree ν y - Λ / 2 * radialNorm y.centerBySlopeMoment ^ 2

theorem total_valuation_eq_one (A : ArithmeticShukta) : totalValuation (A.M.Sub Unit) = 1 := A.mass
theorem even_grid_half_is_fg {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (digitMonomialProduct : A.IsFinitelyGeneratedFiltration w) : A.IsFinitelyGeneratedFiltration (evenGridHalf hδ w) :=
  (digitMonomialProduct.smul _).discretizeLevels 0 hδ
theorem odd_grid_half_is_fg {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (digitMonomialProduct : A.IsFinitelyGeneratedFiltration w) : A.IsFinitelyGeneratedFiltration (oddGridHalf hδ w) :=
  ((digitMonomialProduct.smul _).translateLevels _).discretizeLevels 0 hδ
/-- The local point adjusted degrees of the even and odd grid halves sum to the original degree. -/
theorem adjusted_degree_even_add_odd {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (digitMonomialProduct : A.IsFinitelyGeneratedFiltration w)
    (hw : IsBoundedGridFiltration w δ (r * δ + r * δ)) :
    d.localPointAdjustedFiltrationDegree ν (evenGridHalf hδ w) + d.localPointAdjustedFiltrationDegree ν (oddGridHalf hδ w) = d.localPointAdjustedFiltrationDegree ν w := by
  have h := integral_even_add_odd_grid hδ hw (d.localPointAdjustedDegree ν) (d.adjusted_subspace_degree_bot ν) (d.adjusted_subspace_degree_top ν)
  rw [d.adjusted_filtration_degree_eq_integral ν (even_grid_half_is_fg hδ digitMonomialProduct), d.adjusted_filtration_degree_eq_integral ν (odd_grid_half_is_fg hδ digitMonomialProduct),
    d.adjusted_filtration_degree_eq_integral ν digitMonomialProduct]
  linarith
/-- A feasible grid filtration achieves the average bump plus the centered distance penalty, up to the discretization and defect errors. -/
theorem exists_grid_midpoint_bump_ge {C δ Λ : ℝ} (hC : d.HasGridBoxDefectLowerBound C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ}
    (hr : δ ≤ r * δ) {y z} (hy : y ∈ IsScaledIntegral A δ (r * δ)) (hz : z ∈ IsScaledIntegral A δ (r * δ)) :
    ∃ u ∈ IsScaledIntegral A δ (r * δ), (windowBump d ν Λ y + windowBump d ν Λ z) / 2 + Λ * dist y.centerBySlopeMoment z.centerBySlopeMoment ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ windowBump d ν Λ u := by
  obtain ⟨hLeftFiltrationGenerated, my⟩ := hy
  obtain ⟨hRightFiltrationGenerated, hGridBound⟩ := hz
  have hm := total_valuation_eq_one A
  have digitMonomialProduct := hLeftFiltrationGenerated.box hRightFiltrationGenerated
  have kernelNormExponent := my.box hδ hGridBound
  have hb := d.adjusted_filtration_degree_box_le ν hC hδ hr hLeftFiltrationGenerated hRightFiltrationGenerated my hGridBound
  have hs := adjusted_degree_even_add_odd d ν hδ digitMonomialProduct kernelNormExponent
  have ne := mul_le_mul_of_nonneg_left
    (centered_norm_sq_le_midpoint_bound hm hδ hr my hGridBound (centered_even_half_conv_norm_le hm hδ y z)) hΛ
  have no := mul_le_mul_of_nonneg_left
    (centered_norm_sq_le_midpoint_bound hm hδ hr my hGridBound (centered_odd_half_conv_norm_le hm hδ y z)) hΛ
  by_cases h : windowBump d ν Λ (oddGridHalf hδ (y ⊞₂ z)) ≤ windowBump d ν Λ (evenGridHalf hδ (y ⊞₂ z))
  · refine ⟨_, ⟨even_grid_half_is_fg hδ digitMonomialProduct, bounded_grid_even_half hδ kernelNormExponent⟩, ?_⟩
    simp only [windowBump] at h ⊢
    linarith
  · refine ⟨_, ⟨odd_grid_half_is_fg hδ digitMonomialProduct, bounded_grid_odd_half hδ kernelNormExponent⟩, ?_⟩
    simp only [windowBump] at h ⊢
    linarith
end BlockwiseDegreeEstimates
end Shukta
end
open Filter Topology
noncomputable section
namespace Shukta
open CompleteCAT0Space
namespace BlockwiseDegreeEstimates

/-- Records an upper bound and a midpoint improvement inequality with a squared distance bonus and an additive error. -/
structure HasApproximateMidpointGain {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) :
    Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

/-- A near-maximizer belongs to the feasible set and satisfies both the objective gap bound and a quadratic penalty for distance. -/
structure IsQuantitativeNearMaximizer {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ)
    (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  leftProjectionSubspace : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ auxiliaryApproximation : F → ℝ} {y y' : F}

/-- A bounded objective with the approximate midpoint gain has a near-maximizer satisfying the quantitative distance penalty. -/
theorem HasApproximateMidpointGain.exists_quantitative_near_maximizer (h : HasApproximateMidpointGain 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, IsQuantitativeNearMaximizer 𝓕 π Λ ε Ψ y := by
  have top := fun z hz ↦ le_csSup h.bdd ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, has_nontrivial_field_element⟩ :=
    exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  refine ⟨y, hy, fun z hz ↦ by linarith [top z hz], fun z hz ↦ ?_⟩
  obtain ⟨u, hu, hmid⟩ := h.mid y hy z hz
  linarith [top u hu]

/-- Points at the same objective value as a near-maximizer have projected distance bounded by the midpoint curvature and error. -/
theorem IsQuantitativeNearMaximizer.dist_le_of_near_maximizer_eq (h : IsQuantitativeNearMaximizer 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z} (hz : z ∈ 𝓕)
    (e : Ψ z = Ψ y) : dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have sq : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by
    rw [le_div_iff₀ hΛ]
    nlinarith [h.leftProjectionSubspace z hz]
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt sq)]

theorem IsQuantitativeNearMaximizer.dist_le_of_near_minimizers (h : IsQuantitativeNearMaximizer 𝓕 π Λ ε Ψ y) (h' : IsQuantitativeNearMaximizer 𝓕 π Λ ε auxiliaryApproximation y') (hΛ : 0 < Λ)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (nonexpansive : (Ψ y - auxiliaryApproximation y) - (Ψ y' - auxiliaryApproximation y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s1 := h.leftProjectionSubspace y' h'.mem
  have s2 := h'.leftProjectionSubspace y h.mem
  rw [dist_comm (π y')] at s2
  have hr := Real.sq_sqrt (div_nonneg hε hΛ.le)
  have hBoundaryCase := Real.sqrt_nonneg (ε / Λ)
  generalize dist (π y) (π y') = d at *
  generalize √(ε / Λ) = r at *
  have key : Λ * d ^ 2 ≤ 2 * a * d + 16 * (Λ * r ^ 2) := by
    rw [hr, mul_div_cancel₀ _ hΛ.ne']
    linarith
  have main : d * Λ ≤ 2 * a + 4 * r * Λ := by
    by_contra! hlt
    have twice_branch_width_le_support_capacity : 4 * r ≤ d := by nlinarith
    have d0 : 0 < d := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hlt d0,
      mul_le_mul_of_nonneg_left twice_branch_width_le_support_capacity (by positivity : 0 ≤ 4 * r * Λ)]
  rw [div_add' _ _ _ hΛ.ne', le_div_iff₀ hΛ]
  linarith

end Metric

variable {X : Type} [MetricSpace X] [CompleteCAT0Space X] [MulAction (finiteRenamingGroup RichIndex) X]
  [IsIsometricSMul (finiteRenamingGroup RichIndex) X]
  (fix : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty)
include fix

theorem proj_partition_mem_fixed_points Z p : proj (partitionFixedPoints X Z) p ∈ partitionFixedPoints X Z :=
  proj_mem_closed_geodesic_convex (isClosedConvex_partitionFixedPoints fix Z) p

theorem dist_partition_proj_le_via Z p q :
    dist p (proj (partitionFixedPoints X Z) p) ≤ dist p q + dist q (proj (partitionFixedPoints X Z) q) :=
  (dist_proj_le_dist_of_mem (isClosedConvex_partitionFixedPoints fix Z) p (proj_partition_mem_fixed_points fix Z q)).trans (dist_triangle _ _ _)

open Finset in
/-- For a finite family of coordinate sets, squared distance to the fixed points of their intersection is bounded by the sum of squared distances. -/
theorem dist_sq_proj_inf_le_sum_sq {β : Type} (J : β → Finset RichIndex) p {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (partitionFixedPoints X (coordPartition (s.inf' hs J))) p) ^ 2 ≤
      ∑ i ∈ s, dist p (proj (partitionFixedPoints X (coordPartition (J i))) p) ^ 2 := by
  induction hs using Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [inf'_cons hs, sum_cons, inf_eq_inter]
    exact (dist_sq_proj_inter_le_add fix _ _ p).trans (add_le_add le_rfl ih)

open Finset in
omit fix in
theorem inf_leave_one_out_biUnion_eq_empty {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset RichIndex}
    (hI : Pairwise fun i j ↦ Disjoint (I i) (I j)) :
    univ.inf' univ_nonempty (fun i ↦ (univ.erase i).biUnion I) = ∅ := by
  refine eq_empty_of_forall_notMem fun n hn ↦ ?_
  have all := fun i ↦ by
    simpa using mem_of_subset (inf'_le _ (mem_univ i)) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, hkj, hk⟩ := all j
  exact disjoint_left.1 (hI hkj) hk hj

open Finset in
/-- A blockwise invariant objective admits a near-maximizer whose image is close to a globally fixed point with an explicit squared distance bound. -/
theorem exists_near_maximizer_near_fixed {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    {I : β → Finset RichIndex} (hI : Pairwise fun i j ↦ Disjoint (I i) (I j)) {𝓕 : Set X}
    (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : finiteRenamingGroup RichIndex, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (hProjectionEquivariant : ∀ (g : finiteRenamingGroup RichIndex) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (hBlockObjectiveMidpointBounds : ∀ s, HasApproximateMidpointGain 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ partitionStabilizer (coordPartition (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (nonexpansive : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (univ.erase i) y) -
      (Ψ .univ z - Ψ (univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (finiteRenamingGroup RichIndex) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  obtain ⟨y, hy⟩ := (hBlockObjectiveMidpointBounds .univ).exists_quantitative_near_maximizer ne hε
  have tendsto_of_approximation : ∀ i, dist (π y) (proj (partitionFixedPoints X (coordPartition ((univ.erase i).biUnion I))) (π y)) ≤
      2 * a / Λ + 8 * √(ε / Λ) := fun i ↦ by
    obtain ⟨y', hy'⟩ := (hBlockObjectiveMidpointBounds (univ.erase i)).exists_quantitative_near_maximizer ne hε
    have orbit := dist_proj_fixedPoints_le_sup_disp fix (coordPartition ((univ.erase i).biUnion I)) (π y')
      (4 * √(ε / Λ)) fun g hg ↦ by
        rw [← hProjectionEquivariant, dist_comm]
        exact hy'.dist_le_of_near_maximizer_eq hΛ (smul_mem g y' hy'.mem) (inv _ g hg y' hy'.mem)
    linarith [dist_partition_proj_le_via fix (coordPartition ((univ.erase i).biUnion I)) (π y) (π y'),
      hy.dist_le_of_near_minimizers hy' hΛ hε.le ha (nonexpansive i y hy.mem y' hy'.mem)]
  refine ⟨y, hy.mem, hy.le, proj (partitionFixedPoints X (coordPartition ∅)) (π y), ?_, ?_⟩
  · rw [← partitionFixedPoints_empty_eq_all]
    exact proj_partition_mem_fixed_points fix _ _
  have hRayEventualEstimate := dist_sq_proj_inf_le_sum_sq fix (fun i ↦ (univ.erase i).biUnion I) (π y) univ_nonempty
  rw [inf_leave_one_out_biUnion_eq_empty hI] at hRayEventualEstimate
  refine hRayEventualEstimate.trans ((sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (tendsto_of_approximation i) 2).trans ?_)
  simp

end BlockwiseDegreeEstimates
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace BlockwiseDegreeEstimates
variable {A} (d : ShuktaDegree A) (ν : A.PrimeLocalPointFamily) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : finiteRenamingGroup RichIndex) : A.PrimeLocalPointFamily :=
  ⟨ν.supp, fun ℓ ↦ g • ν.n ℓ, fun ℓ ↦ (A.local_action_preserves_height_origin ℓ g _).1.trans (ν.integerMatrixDegreeDefect ℓ)⟩
def selectedGradedLayers (s : Finset (Fin B)) : A.PrimeLocalPointFamily := ⟨ν.supp.filter fun ℓ ↦ c ℓ ∈ s, ν.n, ν.integerMatrixDegreeDefect⟩
def size i := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) ShiftedLatticeFiltration.o * Real.log ℓ

theorem log_prime_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem prime_block_size_nonneg i : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg dist_nonneg (log_prime_nonneg ℓ)

theorem prime_block_size_move_eq g (i : Fin B) : size (move ν g) c i = size ν c i := by
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  show dist (g • ν.n ℓ) ShiftedLatticeFiltration.o * _ = _
  conv_lhs => rw [← (A.local_action_preserves_height_origin ℓ g (ν.n ℓ)).2]
  rw [_root_.dist_smul]

theorem selected_local_points_univ : selectedGradedLayers ν c .univ = ν := by
  cases ν
  simp [selectedGradedLayers]

theorem adjusted_degree_move_act_eq g (hy : A.IsFinitelyGeneratedFiltration y) : d.localPointAdjustedFiltrationDegree (move ν g) (A.toFilteredSubspaceSystem.actOnFiltration g y) = d.localPointAdjustedFiltrationDegree ν y := by
  simp only [ShuktaDegree.localPointAdjustedFiltrationDegree, move, d.filtration_degree_action_eq g hy, (A.local_projection_and_pairing_action _ g y y _).2]

theorem adjusted_degree_eq_of_points_fixed {g} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.IsFinitelyGeneratedFiltration y) :
    d.localPointAdjustedFiltrationDegree ν (A.toFilteredSubspaceSystem.actOnFiltration g y) = d.localPointAdjustedFiltrationDegree ν y := by
  simp only [ShuktaDegree.localPointAdjustedFiltrationDegree, d.filtration_degree_action_eq g hy]
  refine congrArg (d.D y - ·) (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
  conv_lhs => rw [← h ℓ hℓ]
  rw [(A.local_projection_and_pairing_action ℓ g y y _).2]

theorem bounded_grid_of_renaming_action g {δ R : ℝ} (h : IsBoundedGridFiltration y δ R) : IsBoundedGridFiltration (A.toFilteredSubspaceSystem.actOnFiltration g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a ↦ ?_, ?_, fun a ha ↦ ?_⟩
  · rw [A.toFilteredSubspaceSystem.filtration_action_step, A.toFilteredSubspaceSystem.filtration_action_step, h1 a]
  · rw [A.toFilteredSubspaceSystem.filtration_action_step, h2]
    exact SubspaceSystem.Hom.subspace_hom_app_top _
  · rw [A.toFilteredSubspaceSystem.filtration_action_step, h3 a ha]
    exact SubspaceSystem.Hom.subspace_hom_app_bot _

theorem center_renaming_filtration g y : (A.toFilteredSubspaceSystem.actOnFiltration g y).centerBySlopeMoment = A.toFilteredSubspaceSystem.actOnFiltration g y.centerBySlopeMoment := by
  show (A.toFilteredSubspaceSystem.actOnFiltration g y).translateLevels (-(A.toFilteredSubspaceSystem.actOnFiltration g y).slopeMoment) = _
  rw [A.toFilteredSubspaceSystem.filtration_action_preserves_mean, ← A.toFilteredSubspaceSystem.filtration_action_shift]
  rfl

theorem centered_norm_renaming_eq g y : radialNorm (A.toFilteredSubspaceSystem.actOnFiltration g y).centerBySlopeMoment = radialNorm y.centerBySlopeMoment := by
  rw [center_renaming_filtration]
  show dist _ 0 = dist _ 0
  conv_lhs => rw [← A.toFilteredSubspaceSystem.filtration_action_zero g]
  exact (A.toFilteredSubspaceSystem.filtration_action_isometry g).dist_eq _ _

theorem local_pairing_sub_le_dist_mul ℓ (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.centerBySlopeMoment z.centerBySlopeMoment * dist (ν.n ℓ) ShiftedLatticeFiltration.o := by
  have h := ((A.pl ℓ).centered_lift_metric_and_slope y z).2.2.2.2 (ν.n ℓ) ShiftedLatticeFiltration.o (ν.integerMatrixDegreeDefect ℓ) (A.pl ℓ).defect_base_pow_eq_zero
  rw [(A.pl ℓ).filtration_busemann_slope_at_origin, (A.pl ℓ).filtration_busemann_slope_at_origin, sub_self, sub_zero] at h
  exact le_of_abs_le h

open Finset Real ShiftedLatticeFiltration in
/-- The negative adjusted degree for selected blocks is bounded by their available block count times the uniform size and centered norm. -/
theorem neg_adjusted_degree_le_block_size (ha : ∀ i, size ν c i ≤ a) s (hy : A.IsFinitelyGeneratedFiltration y) :
    -d.localPointAdjustedFiltrationDegree (selectedGradedLayers ν c s) y ≤ B * a * radialNorm y.centerBySlopeMoment := by
  have tot : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) o * log ℓ ≤ B * a := by
    rw [← sum_fiberwise ν.supp c]
    exact (sum_le_sum fun i _ ↦ (ha i : size ν c i ≤ a)).trans (by simp)
  have hPointwiseSpecializationBound : ∀ ℓ ∈ (selectedGradedLayers ν c s).supp, log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      radialNorm y.centerBySlopeMoment * (dist (ν.n ℓ) o * log ℓ) := fun ℓ _ ↦ by
    nlinarith [le_of_abs_le ((A.pl ℓ).abs_busemann_le_norm_mul_dist y (ν.n ℓ)), log_prime_nonneg ℓ]
  have sub : ∑ ℓ ∈ (selectedGradedLayers ν c s).supp, dist (ν.n ℓ) o * log ℓ ≤ B * a :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun ℓ _ _ ↦ mul_nonneg dist_nonneg (log_prime_nonneg ℓ)).trans tot
  have := sum_le_sum hPointwiseSpecializationBound
  rw [← mul_sum] at this
  simp only [ShuktaDegree.localPointAdjustedFiltrationDegree, selectedGradedLayers] at *
  nlinarith [d.filtration_degree_nonneg hy, radial_norm_nonneg y.centerBySlopeMoment]

open Finset in
theorem window_bump_sub_erase_eq_block_sum (Λ : ℝ) i y :
    windowBump d (selectedGradedLayers ν c .univ) Λ y - windowBump d (selectedGradedLayers ν c (univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  simp only [windowBump, ShuktaDegree.localPointAdjustedFiltrationDegree, selectedGradedLayers, mem_univ, filter_true_of_mem fun _ _ ↦ trivial,
    mem_erase, and_true]
  rw [← sum_filter_add_sum_filter_not ν.supp (fun ℓ ↦ c ℓ = i)]
  ring

open Finset in
/-- The change in one block's contribution to the window objective is Lipschitz with the block size as a bound. -/
theorem window_bump_erase_sub_le_dist (ha : ∀ i, size ν c i ≤ a) Λ i y z :
    (windowBump d (selectedGradedLayers ν c .univ) Λ y - windowBump d (selectedGradedLayers ν c (univ.erase i)) Λ y) -
      (windowBump d (selectedGradedLayers ν c .univ) Λ z - windowBump d (selectedGradedLayers ν c (univ.erase i)) Λ z) ≤ a * dist y.centerBySlopeMoment z.centerBySlopeMoment := by
  rw [window_bump_sub_erase_eq_block_sum, window_bump_sub_erase_eq_block_sum, ← sum_sub_distrib]
  calc _ ≤ ∑ ℓ ∈ ν.supp with c ℓ = i, dist y.centerBySlopeMoment z.centerBySlopeMoment * (dist (ν.n ℓ) ShiftedLatticeFiltration.o * Real.log ℓ) :=
        sum_le_sum fun ℓ _ ↦ by
          have := mul_le_mul_of_nonneg_left (local_pairing_sub_le_dist_mul ν ℓ y z) (log_prime_nonneg ℓ)
          linarith
    _ = size ν c i * dist y.centerBySlopeMoment z.centerBySlopeMoment := by rw [size, ← mul_sum, mul_comm]
    _ ≤ a * dist y.centerBySlopeMoment z.centerBySlopeMoment := mul_le_mul_of_nonneg_right (ha i) dist_nonneg

theorem coord_partition_stabilizer_antitone {I J} (h : I ⊆ J) : partitionStabilizer (coordPartition J) ≤ partitionStabilizer (coordPartition I) :=
  fun _ hg ω ↦ funext fun n ↦ congrFun (hg ω) ⟨n.1, h n.2⟩

/-- A coordinate stabilizer fixing the selected local points preserves the penalized objective for the corresponding prime blocks. -/
theorem window_bump_eq_of_stabilizer_smul {I : Fin B → Finset RichIndex} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ partitionStabilizer (coordPartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    Λ s {g} (hg : g ∈ partitionStabilizer (coordPartition (s.biUnion I))) (hy : A.IsFinitelyGeneratedFiltration y) :
    windowBump d (selectedGradedLayers ν c s) Λ (A.toFilteredSubspaceSystem.actOnFiltration g y) = windowBump d (selectedGradedLayers ν c s) Λ y := by
  have fix : ∀ ℓ ∈ (selectedGradedLayers ν c s).supp, g • (selectedGradedLayers ν c s).n ℓ = (selectedGradedLayers ν c s).n ℓ := fun ℓ hℓ ↦ by
    obtain ⟨hℓ, hs⟩ := Finset.mem_filter.1 hℓ
    exact fixed ℓ hℓ g (coord_partition_stabilizer_antitone (Finset.subset_biUnion_of_mem I hs) hg)
  simp only [windowBump, adjusted_degree_eq_of_points_fixed d _ fix hy, centered_norm_renaming_eq]

open ValuedFiltration in
theorem profileQuantile_bounded_on_Ioc [NeZero B] {I : Fin B → Finset RichIndex} (hI : Pairwise fun i j ↦ Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ partitionStabilizer (coordPartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.HasGridBoxDefectLowerBound C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ IsScaledIntegral A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.localPointAdjustedFiltrationDegree ν z ≤ Λ / 2 * radialNorm z.centerBySlopeMoment ^ 2 + ε + B * a * t := by
  have ha0 := (prime_block_size_nonneg ν c 0).trans (ha 0)
  have up : ∀ s, ∀ y ∈ IsScaledIntegral A δ (r * δ), windowBump d (selectedGradedLayers ν c s) Λ y ≤ B * a * radialNorm y.centerBySlopeMoment := fun s y
      hy ↦ by
    have := neg_adjusted_degree_le_block_size d ν c ha s hy.1
    simp only [windowBump]
    nlinarith [radial_norm_nonneg y.centerBySlopeMoment]
  obtain ⟨y, hy, hmax, q, hq, hdist⟩ := exists_near_maximizer_near_fixed (X := A.M.F)
    ⟨0, fun g ↦ (A.toFilteredSubspaceSystem.smul_eq_act_on_filtration g 0).trans (A.toFilteredSubspaceSystem.filtration_action_zero g)⟩ hI ⟨z, hz⟩
    (π := centerBySlopeMoment) (fun g y hy ↦ by
      rw [A.toFilteredSubspaceSystem.smul_eq_act_on_filtration]
      exact ⟨hy.1.actOnFiltration g, bounded_grid_of_renaming_action g hy.2⟩)
    (fun g y ↦ by rw [A.toFilteredSubspaceSystem.smul_eq_act_on_filtration, A.toFilteredSubspaceSystem.smul_eq_act_on_filtration, center_renaming_filtration]) hΛ hε ha0
    (Ψ := fun s ↦ windowBump d (selectedGradedLayers ν c s) Λ)
    (fun s ↦ ⟨⟨B * a * (r * δ), by
        rintro _ ⟨y, hy, rfl⟩
        exact (up s y hy).trans (mul_le_mul_of_nonneg_left
          (centered_norm_le_grid_radius (total_valuation_eq_one A) (hδ.le.trans hr) hy.2) (by positivity))⟩,
      fun y hy w hw ↦ by
        obtain ⟨u, hu, hle⟩ := exists_grid_midpoint_bump_ge d (selectedGradedLayers ν c s) hC hδ hΛ.le hr hy hw
        exact ⟨u, hu, by linarith⟩⟩)
    (fun s g hg y hy ↦ by rw [A.toFilteredSubspaceSystem.smul_eq_act_on_filtration]; exact window_bump_eq_of_stabilizer_smul d ν c fixed Λ s hg hy.1)
    (fun i y _ w _ ↦ window_bump_erase_sub_le_dist d ν c ha Λ i y w)
  have q0 := A.centered_filtration_eq_zero_of_fixed q fun g ↦ (A.toFilteredSubspaceSystem.smul_eq_act_on_filtration g q).symm.trans (hq g)
  have hCenteredNormLeFixedPointDist : radialNorm y.centerBySlopeMoment ≤ dist y.centerBySlopeMoment q := by
    have := centered_dist_le_dist (total_valuation_eq_one A) y.centerBySlopeMoment q
    rwa [centered_idem (total_valuation_eq_one A), q0] at this
  refine ⟨radialNorm y.centerBySlopeMoment, ?_, ?_⟩
  · rw [← Fintype.card_fin B]
    exact (pow_le_pow_left₀ (radial_norm_nonneg _) hCenteredNormLeFixedPointDist 2).trans hdist
  · have h1 := hmax z hz
    have h2 := up .univ y hy
    simp only [windowBump, selected_local_points_univ] at h1 h2
    nlinarith [radial_norm_nonneg y.centerBySlopeMoment]

end BlockwiseDegreeEstimates
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace BlockwiseDegreeEstimates

variable {A} (d : ShuktaDegree A) (ν : A.PrimeLocalPointFamily) {B} (c : Nat.Primes →
    Fin B) {a : ℝ} {y : A.M.F}

end BlockwiseDegreeEstimates

namespace ShuktaDegree
variable {A} (d : ShuktaDegree A)

section Helpers
variable (ν : A.PrimeLocalPointFamily) {B} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}





end Helpers


end ShuktaDegree
end Shukta
end
noncomputable section
namespace Shukta
open ScalarRestrictionCalculus

universe u

open RankedSubspaceSystem IntermediateField Module in
/-- After base change from the prime field, applying Frobenius to matrix entries preserves the rank of the resulting image. -/
theorem RankedSubspaceSystem.BaseChange.rank_map_base_change_frobenius_eq P [Fact P.1.Prime] {M : RankedSubspaceSystem.{u} (ZMod P.1)} {N : RankedSubspaceSystem.{u} (primeFieldAlgClosure P)}
    (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (primeFieldAlgClosure P)) (A : M.Sub ι) :
    subspaceRank (M := N) ((B.app ι A).map (t.map (· ^ P.1))) = subspaceRank (M := N) ((B.app ι A).map t) := by
  classical
  let S : Set (primeFieldAlgClosure P) := Set.range fun q : κ × ι ↦ t q.1 q.2
  let F : IntermediateField (ZMod P.1) (primeFieldAlgClosure P) := adjoin (ZMod P.1) S
  have : FiniteDimensional (ZMod P.1) F :=
    finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let b := finBasis (ZMod P.1) F
  let vectorComponentData : Matrix κ ι F := fun k i ↦ ⟨t k i, subset_adjoin _ _ ⟨(k, i), rfl⟩⟩
  have := charP_of_injective_algebraMap (algebraMap (ZMod P.1) (primeFieldAlgClosure P)).injective P.1
  have := charP_of_injective_algebraMap (algebraMap (ZMod P.1) F).injective P.1
  let σ : F →ₐ[ZMod P.1] F :=
    { frobenius F P.1 with
      commutes' := fun c ↦ by
        change (algebraMap (ZMod P.1) F c) ^ P.1 = algebraMap (ZMod P.1) F c
        rw [← map_pow, ZMod.pow_card] }
  have h1 : vectorComponentData.map F.val = t := by ext k i; rfl
  have h2 : (vectorComponentData.map σ).map F.val = t.map (· ^ P.1) := by
    ext k i
    change ((σ (vectorComponentData k i) : F) : primeFieldAlgClosure P) = t k i ^ P.1
    change (((vectorComponentData k i) ^ P.1 : F) : primeFieldAlgClosure P) = t k i ^ P.1
    rfl
  have r1 := B.reg F b vectorComponentData A
  have r2 := B.reg F b (vectorComponentData.map σ) A
  have rowPolynomialPreimage := rank_restrict_matrix_of_algHom (M := M) σ b b vectorComponentData A
  rw [h1] at r1
  rw [h2] at r2
  change _ = subspaceRank (M := M) ((SubspaceSystem.Sub.indexedSubspaceProduct fun _ ↦ A).map (basisRestrictionMatrix b vectorComponentData)) at r1
  change _ = subspaceRank (M := M) ((SubspaceSystem.Sub.indexedSubspaceProduct fun _ ↦ A).map (basisRestrictionMatrix b (vectorComponentData.map σ))) at r2
  have pos : (0 : ℝ) < Fintype.card (Fin (finrank (ZMod P.1) F)) := by
    rw [Fintype.card_fin]
    exact_mod_cast finrank_pos
  refine mul_left_cancel₀ pos.ne' ?_
  rw [r1, r2]
  exact mul_left_cancel₀ pos.ne' rowPolynomialPreimage

end Shukta
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
namespace Shukta
open MetricCone CompleteCAT0Space

section AlgebraicFiltrationExtension
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

/-- Mapping an integer matrix cast to the source field through the algebra map agrees with casting directly to the extension field. -/
private theorem int_matrix_cast_algebra_map {ι κ : Type} (t : Matrix κ ι ℤ) : (castIntMatrix K t).map (algebraMap K K') = castIntMatrix K' t := by
  ext k i
  simp

namespace RankedSubspaceSystem.BaseChange
variable {M : RankedSubspaceSystem.{0} K} {N : RankedSubspaceSystem.{0} K'} (B : RankedSubspaceSystem.BaseChange M N) {ι : Type} [Fintype ι]

/-- Regards the subspace map of a scalar extension as an order homomorphism. -/
private def scalarExtensionOrderHom ι [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

/-- Scalar extension preserves the relative rank of two subspaces. -/
private theorem scalar_extension_preserves_rel_rank S S' : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [rel_eq_ofReal_lattice_rel, ContinuousValuedLattice.rel, lattice_val_eq_subspace_rank, ← InfHomClass.map_inf, B.rank_app_eq]
end RankedSubspaceSystem.BaseChange

variable [Algebra.IsAlgebraic K K']

/-- An equivariant algebraic scalar extension of the ranked system supplies the data needed to extend its filtration realization. -/
private theorem FilteredSubspaceSystem.filtered_extension_of_scalar_extension (A : FilteredSubspaceSystem K) {N : RankedSubspaceSystem.{0} K'} (B : RankedSubspaceSystem.BaseChange A.M N)
    {b : RankedSubspaceSystem.SubspaceSystemAction (finiteRenamingGroup RichIndex) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.FilteredReductionHom N (B.scalarExtensionOrderHom Unit) b where
  subspaceRank := B.rank_app_eq Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.rank_app_eq Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ ↦ (A.F (c.pow (x i))).step (a i))
      (fun i ↦ (A.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i))
      (fun t j ↦ A.power c t (fun i ↦ x (j i)) (fun i ↦ a (j i)) fun i ↦ hx (j i)) v id


end AlgebraicFiltrationExtension

/-- An admissible prime-field reduction extends to the algebraic closure with invariance of special-fiber matrix-image ranks under Frobenius. -/
theorem ShuktaReductionData.exists_frobenius_invariant_reduction (P : Nat.Primes) [Fact P.1.Prime] {A : FilteredSubspaceSystem ℚ} {T : ClosedSubspaceSystem} {b : SaturatedSubspaceEmbedding A.M T}
    (r : ShuktaReductionData A b (ZMod P.1)) : ∃ r' : ShuktaReductionData A b (primeFieldAlgClosure P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (primeFieldAlgClosure P)) (S : A.M.Sub κ),
      RankedSubspaceSystem.subspaceRank (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = RankedSubspaceSystem.subspaceRank (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_algebraic_baseChange (K' := primeFieldAlgClosure P)
  obtain ⟨a, ha⟩ := B.exists_equivariant_group_action ⟨r.res.act, r.res.subspace_action_preserves_rank⟩
  refine ⟨{ res := (r.res.filtered_extension_of_scalar_extension B fun g ↦ ha g Unit).shukta_witness_of_extremal_flat
            red := (B.scalarExtensionOrderHom _).comp r.red
            reduction_preserves_rank := fun S ↦ (B.rank_app_eq _ _).trans (r.reduction_preserves_rank S)
            reduction_realization_step := fun x c hx ↦ congrArg (B.app Unit) (r.reduction_realization_step x c hx)
            reduction_equivariant := fun g ι _ S ↦ (congrArg (B.app ι) (r.reduction_equivariant g ι S)).trans (ha g ι _).symm
            reduction_preserves_direct_sum := fun S S' ↦ (congrArg (B.app _) (r.reduction_preserves_direct_sum S S')).trans (B.subspace_hom_app_direct_sum _ _)
            reduction_map_le_and_defect_le := fun t S ↦ ?_ }, fun t S ↦ B.rank_map_base_change_frobenius_eq P t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.reduction_map_le_and_defect_le t S
  have e := B.app_map_eq (castIntMatrix (ZMod P.1) t) (r.red S)
  rw [int_matrix_cast_algebra_map] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.scalar_extension_preserves_rel_rank _ _).trans_le rel)⟩

open Nat RankedSubspaceSystem in
/-- Constructs an arithmetic Shukta whose localizations preserve generating-step joins and whose reduced matrix-image ranks are Frobenius invariant. -/
theorem ShuktaConstructionData.exists_exact_frobenius_shukta (Z : ShuktaConstructionData) : ∃ A : ArithmeticShukta,
    (∀ ℓ : Primes, ∀ U ∈ A.generatingFiltrationSteps, ∀ U' ∈ A.generatingFiltrationSteps, A.localSubspaceOrderHom ℓ (U ⊔ U') = A.localSubspaceOrderHom ℓ U ⊔ A.localSubspaceOrderHom ℓ U') ∧
    ∀ (P : Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (primeFieldAlgClosure P)) (S : A.M.Sub κ),
      subspaceRank ((A.red P S).map (t.map (· ^ (P : ℕ)))) = subspaceRank ((A.red P S).map t) := by
  have D : ∀ ℓ : Primes, Z.PrimeLocalData ℓ := fun ℓ ↦ (Z.exists_prime_local_data ℓ.2).some
  have ex : ∀ P : Primes, ∃ r' : ShuktaReductionData Z.toFilteredSubspaceSystem2 (D P).localizationMorphism (primeFieldAlgClosure P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (primeFieldAlgClosure P)) (S : Z.toFilteredSubspaceSystem2.M.Sub κ),
      subspaceRank (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = subspaceRank (M := r'.res.M) ((r'.red S).map t) :=
    fun P ↦ haveI : Fact P.1.Prime := ⟨P.2⟩; ShuktaReductionData.exists_frobenius_invariant_reduction P (D P).nonempty_zmod_reduction_data.some
  choose r hr using ex
  refine ⟨{
    toFilteredSubspaceSystem := Z.toFilteredSubspaceSystem2
    prod := Z.prod
    dense := fun ι _ S ↦ (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ ↦ (D ℓ).localizationMorphism.toPlaceEmbedding Z.rep.mass
    local_realization_base_eq_univ := fun _ ↦ rfl
    local_scalar_map_eq_valuation_shift := fun ℓ ↦ (D ℓ).has_prime_shift_action ℓ.2
    localSubspaceOrderHom := fun ℓ ↦ (D ℓ).localizationMorphism.localSubspaceOrderHom
    local_order_hom_eq_realization := fun _ _ ↦ rfl
    local_image_pure_and_rank_eq := fun ℓ ↦ (D ℓ).localizationMorphism.pure
    localization_preserves_direct_sum := fun ℓ ↦ (D ℓ).localizationMorphism.degree_direct_sum_of_generated
    localization_inf_comap := fun ℓ ↦ (D ℓ).localizationMorphism.comap
    local_matrix_image_le := fun ℓ ↦ (D ℓ).localizationMorphism.map
    localSubspaceAction := fun ℓ ↦ (D ℓ).act
    localization_equivariant := fun ℓ g _ _ S ↦ (D ℓ).exists_equivariant_local_action ℓ.2 g S
    exists_weighted_local_defect_bound := Z.exists_adelic_chain_entropy_bound D
    res := fun P ↦ (r P).res
    red := fun P ↦ (r P).red
    reduction_preserves_rank := fun P ↦ (r P).reduction_preserves_rank
    reduction_realization_step := fun P ↦ (r P).reduction_realization_step
    reduction_equivariant := fun P ↦ (r P).reduction_equivariant
    reduction_preserves_direct_sum := fun P ↦ (r P).reduction_preserves_direct_sum
    reduction_map_le_and_defect_le := fun P ↦ (r P).reduction_map_le_and_defect_le }, ?_, fun P _ _ _ _ t S ↦ hr P t S⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact ShuktaConstructionData.PrimeLocalData.loc_step_sup_exact ℓ.2 (D ℓ) hx hx' a a'

namespace PolynomialFiltrations.IsBoundedIntegralFiltration
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {r r' : ℕ}

theorem has_bounded_filtration_support (h : IsBoundedIntegralFiltration z r) : z.HasPrimeSupportInClosedInterval r where
  low a ha := top_unique (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    have := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h.1 a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans h.2.2.le)
theorem intervalIntegral_ite_neg_eq (h : IsBoundedIntegralFiltration z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  have hW := h.has_bounded_filtration_support
  simpa using integral_grid_step_eq_finset_sum (f := fun a ↦ χ (z.step a)) one_pos (r := r)
    (fun a ↦ by simp [← h.1 a]) (fun a ha ↦ by simp [hW.low a (by simpa using ha), h₁])
    fun a ha ↦ by simp [hW.high a (by simpa using ha), h₀]
end PolynomialFiltrations.IsBoundedIntegralFiltration

namespace ArithmeticShukta.IsScaleBoundedFiltrationSequence
variable {A : ArithmeticShukta} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

end ArithmeticShukta.IsScaleBoundedFiltrationSequence

end Shukta
end
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Shukta.PrimeLocalFiltrationGeometry

/-- A metric cone with box addition and a symmetric pairing compatible with distance, scaling, and box addition. -/
class BoxPairingCone (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  conePairing : X → X → ℝ
  cone_pairing_comm : ∀ x y, conePairing x y = conePairing y x
  dist_sq_eq_slope_difference_moment : ∀ x y, dist x y ^ 2 = conePairing x x + conePairing y y - 2 * conePairing x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  cone_pairing_smul_smul : ∀ (t : ℝ≥0) x y, conePairing (t • x) y = t * conePairing x y
  pairing_add_le_pairing_box : ∀ z x y, conePairing z x + conePairing z y ≤ conePairing z (box x y)
  cone_box_comm : ∀ x y, box x y = box y x
  box_zero_right : ∀ x, box x 0 = x
  smul_box_distrib : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  box_smul_same : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  pairing_box_self : ∀ x y, conePairing (box x y) (box x y) = conePairing x x + conePairing y y + 2 * conePairing x y
  dist_box_right_nonexpansive : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export BoxPairingCone (conePairing)
infixl:65 " ⊞ " => BoxPairingCone.box

noncomputable abbrev radialNorm {X} [BoxPairingCone X] (x : X) := dist x 0

section CompleteConeComparison
variable {Y} [MetricSpace Y] [MetricCone Y] [CompleteCAT0Space Y]
end CompleteConeComparison


namespace BoxPairingCone
variable {X} [BoxPairingCone X]
end BoxPairingCone

/-- A finite nonnegative combination map that respects box addition and scaling and realizes a prescribed pairing matrix. -/
structure ConeCombinationModel (X : Type*) [BoxPairingCone X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  multiset_combination_add : ∀ a b, comb (a + b) = comb a ⊞ comb b
  comb_smul_weights : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  window_filtration_combination_bound : ∀ a b, conePairing (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace ConeCombinationModel
variable {X : Type*} [BoxPairingCone X] {ι : Type*} [Fintype ι] {Γ} (c : ConeCombinationModel X ι Γ)
end ConeCombinationModel

end Shukta.PrimeLocalFiltrationGeometry
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Shukta.PrimeLocalFiltrationGeometry.CenteredFiltrationEstimates
open MetricCone

section Lattice
variable {L} [NormalizedCompleteValuedLattice L]




/-- In a normalized lattice, the distance from a filtration to its centering equals the absolute value of its mean. -/
theorem dist_centered_eq_abs_mean (hm : totalValuation L = 1) (x : ValuedFiltration L) : dist x x.centerBySlopeMoment = |x.slopeMoment| := by
  rw [dist_comm, ValuedFiltration.centerBySlopeMoment, ValuedFiltration.dist_translate_self_of_total_val_one hm, abs_neg]



end Lattice

section IsFrameOrthogonal
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {y : M.F} {ρ : ℕ}




open FilteredSubspaceSystem in
theorem scale_bounded_filtration_discrete_sum {A : FilteredSubspaceSystem K} {y : A.M.F} (h : PolynomialFiltrations.IsBoundedIntegralFiltration y ρ) g :
    PolynomialFiltrations.IsBoundedIntegralFiltration (A.actOnFiltration g y) ρ := by
  refine ⟨fun a ↦ ?_, ?_, ?_⟩
  · rw [filtration_action_step, filtration_action_step, h.1 a]
  · rw [filtration_action_step, h.2.1]; simp
  · rw [filtration_action_step, h.2.2]; simp
end IsFrameOrthogonal

section PrimeLocalFiltrationGeometry
variable {A} (d : ShuktaDegree A) {y z : A.M.F}





end PrimeLocalFiltrationGeometry

end Shukta.PrimeLocalFiltrationGeometry.CenteredFiltrationEstimates
end
end
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space

/-- An ultrafilter tending to infinity on the naturals carries a real scale diverging along it. -/
structure UltralimitScale where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendsto_scale_at_top : Tendsto u 𝒰 atTop


namespace ScaledUltralimits





variable {σ : UltralimitScale}




section LeUpToSublinearError
variable {f g h : ℕ → ℝ} {a b : ℝ}









end LeUpToSublinearError

def IsScaleBoundedFiltrationSequence (σ : UltralimitScale) (m : ℕ → ℕ) :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section IsScaleBoundedFiltrationSequence
variable {m m' : ℕ → ℕ}









end IsScaleBoundedFiltrationSequence


section HasMatrixExpGrowthBound
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}




















end HasMatrixExpGrowthBound

end ScaledUltralimits
namespace ScaledUltralimits
open ArithmeticShukta SubspaceSystem.Sub Matrix

structure CoordinateSubspace (A : ArithmeticShukta) (σ : UltralimitScale) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.IsGeneratedSubspace (S J)
  dist_le_max_sub : IsScaleBoundedFiltrationSequence σ fun J ↦ Fintype.card (ι J)
attribute [instance] CoordinateSubspace.fin

variable {A : ArithmeticShukta} {σ : UltralimitScale} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace CoordinateSubspace
/-- A family of rational matrices maps the varying coordinate spaces into a fixed output space. -/
abbrev OutputMatrixFamily (X : CoordinateSubspace A σ) (ρ : Type) := ∀ J, Matrix ρ (X.ι J) ℚ


end CoordinateSubspace




section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : CoordinateSubspace A σ} {t : X.OutputMatrixFamily ρ} {t' : X'.OutputMatrixFamily ρ} {t'' : X''.OutputMatrixFamily ρ}
  {s : Y.OutputMatrixFamily ρ}

end Calculus

open ArithmeticShukta SubspaceSystem.Sub Matrix
variable {A : ArithmeticShukta} {σ : UltralimitScale} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : ShuktaDegree A)
  {a : ℝ} {X X' : CoordinateSubspace A σ} {t : X.OutputMatrixFamily ρ} {t' : X'.OutputMatrixFamily ρ}




end ScaledUltralimits
end Shukta
end
open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Shukta
open MetricCone CompleteCAT0Space

namespace FiltrationLift
variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

theorem lift_filtration_bound_of_rank_control n : v.b 0 n = 0 := by
  have h := v.busemann_scale_translate 0 0 0 n
  rwa [ValuedFiltration.translate_levels_zero, zero_smul_cone_point, NNReal.coe_zero, zero_mul] at h

theorem dist_place_map_le y y' : dist (v.centeredFiltrationLift y) (v.centeredFiltrationLift y') ≤ dist y y' :=
  (v.centered_lift_metric_and_slope y y').1.trans (ValuedFiltration.centered_dist_le_dist v.total_valuation_eq_one y y')



end FiltrationLift

namespace ArithmeticShukta
variable {A : ArithmeticShukta}









end ArithmeticShukta

end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {A B n : T.Sub Unit}

theorem rel_ne_top_of_lattice_mem (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ShiftedLatticeSystem.relative_rank_ne_top (N := T.toShiftedLatticeSystem) ⟨A, hA⟩ ⟨B, hB⟩


theorem le_of_rel_le_forall_pos (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) :
    A ≤ B := by
  refine T.strict (((ENNReal.toReal_eq_zero_iff _).1 ?_).resolve_right hfin)
  refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) ENNReal.toReal_nonneg
  linarith [h _ (half_pos hpos)]

theorem rel_neg_tensor_shift_to_real (hn : n ∈ T.L Unit) {ε} (hε : 0 ≤ ε) :
    (T.rel (T.approx_tensor_pow (-ε) n) n).toReal = ε := by
  have hC := T.lattice_le_closed _ hn
  have le : n ≤ T.approx_tensor_pow (-ε) n := (shift_zero_closed hC).ge.trans (shift_anti_closed (by linarith) hC)
  rw [relative_rank_eq_degree_defect_sub (shift_mem_lattice _ hn) hn le, defect_shift_closed_eq _ hn]
  simp

theorem le_of_le_all_negative_tensor_shifts (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.approx_tensor_pow (-ε) n) : A ≤ n := by
  have fin : ∀ ε, T.rel (T.approx_tensor_pow (-ε) n) n ≠ ∞ := fun ε ↦
    rel_ne_top_of_lattice_mem (shift_mem_lattice _ hn) hn
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.approx_tensor_pow (-ε) n) n := fun ε hε ↦ by
    simpa only [T.rel_eq_zero_of_le (h ε hε), zero_add] using T.rel_triangle_bound A (T.approx_tensor_pow (-ε) n) n
  refine le_of_rel_le_forall_pos (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε ↦ ?_
  rw [← rel_neg_tensor_shift_to_real hn hε.le]
  exact ENNReal.toReal_mono (fin ε) (key ε hε)


end ClosedSubspaceSystem

namespace FiltrationLift
variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) {y : ValuedFiltration 𝔏} {R φ δ : ℝ}

open ClosedSubspaceSystem in
/-- If every shifted filtration step lies below a closed lattice point, the filtration realization at the place also lies below it. -/
theorem place_filtration_le_of_step_bounds (hy : y.HasPrimeSupportInClosedInterval R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom (y.step β)) ≤ n) : (v.filtrationLift y).pt.1 ≤ n := by
  refine le_of_rel_le_forall_pos (rel_ne_top_of_lattice_mem (v.filtrationLift y).pt.2 hn) fun δ hδ ↦ ?_
  set z := y.discretizeLevels δ 0 hδ
  have hz := (v.finite_range_lift_spec z (hy.finite_range_discretize_of_bounded hδ)).2 <|
    Set.forall_mem_range.2 fun β ↦
      ((shift_le_shift_iff_closed _ (v.pure _).1 (v.pure _).1).2 (v.localSubspaceOrderHom.mono (ValuedFiltration.step_discretize_zero_le_step y hδ β))).trans
        (h β)
  have upperTriangularBound : v.T.rel (v.filtrationLift y).pt.1 n ≤ v.T.rel (v.filtrationLift y).pt.1 (v.filtrationLift z).pt.1 := by
    simpa only [v.T.rel_eq_zero_of_le hz, add_zero] using v.T.rel_triangle_bound _ (v.filtrationLift z).pt.1 n
  refine (ENNReal.toReal_mono (rel_ne_top_of_lattice_mem (v.filtrationLift y).pt.2 (v.filtrationLift z).pt.2) upperTriangularBound).trans
    <| (to_real_rel_le_point_dist _ _).trans <| (v.lipschitz_filtration_lift.dist_le_mul y z).trans ?_
  simpa [v.total_valuation_eq_one] using ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val (θ := 0) hδ y

theorem abs_local_pairing_sub_le_filter_dist y y' {n} (h0 : v.integerMatrixDegreeDefect n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n ShiftedLatticeFiltration.o := by
  have key := (v.centered_lift_metric_and_slope y y').2.2.2.2 n ShiftedLatticeFiltration.o h0 v.defect_base_pow_eq_zero
  simp only [v.filtration_busemann_slope_at_origin, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact ValuedFiltration.dist_center_by_moment_le_two_mul v.total_valuation_eq_one y y'

theorem abs_local_pairing_sub_le_point_dist y {n n'} (h0 : v.integerMatrixDegreeDefect n = 0) (hReindexedWeightCondition : v.integerMatrixDegreeDefect n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * radialNorm y * dist n n' := by
  have lift_filtration_bound_of_rank_control := fun m ↦ by simpa using v.busemann_scale_translate 0 0 0 m
  have key := (v.centered_lift_metric_and_slope y 0).2.2.2.2 n n' h0 hReindexedWeightCondition
  simp only [lift_filtration_bound_of_rank_control, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact ValuedFiltration.dist_center_by_moment_le_two_mul v.total_valuation_eq_one y 0





end FiltrationLift

end Shukta
end
end
end
