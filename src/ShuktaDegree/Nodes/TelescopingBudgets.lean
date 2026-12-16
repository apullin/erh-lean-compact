module

public import ShuktaDegree.Nodes.LocalEvaluationPairings
public import ShuktaDegree.Nodes.HeightCorrections
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import ShuktaDegree.Nodes.RationalMatrixBounds
import Filtration.Partition.GaussianPairLaws
import RankedSubspace.ConstraintRealization
import Filtration.Valued.SlopeMeasures
import ShuktaDegree.AdelicConstruction
import Filtration.Valued.OppositePairings

/-! Combines integral node degree estimates and prime-local reduction errors into common adelic budgets for sections and fiber steps. -/

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone
namespace NodeDegreeTelescoping
open ArithmeticShukta PolynomialFiltrations
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k} (E : IntegralNodeFamily A k) {p : ℤ × ℤ} (ν : PrimeLocalPointFamily A) {𝔓 : Fin k → Finset Nat.Primes}

open Finset Real RankedSubspaceSystem in
theorem successor_step_le_bound (hc : IsCoprime p.1 p.2) (hp : E.IsOffDivisor (intPairToRatPair p)) (hd : Pairwise fun v w ↦ Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) j :
    d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (j + 1)) - d.localPointAdjustedDegree ν (E.divisorConstrainedLevel j) + subspaceRank (E.divisorConstrainedLevel j) * ht p - 2 * mulLogTwiceNat (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).slopeMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * log ℓ) *
        subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, log ℓ * A.localSubspacePointValue ℓ ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))
        ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.integerMatrixDegreeDefect (E.divisorConstrainedLevel (j + 1)) (homogeneousEvaluationMatrix p (j + 1)) ≤ d.localPointAdjustedDegree ν ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) := by
  have hw := node_subspace_is_generated E.toDivisorFiltrationData E.fin
  have hvol := d.adjusted_degree_split_with_local_defect ν (homogeneousEvaluationMatrix p (j + 1)) (hw (j + 1)) _
    ((disjoint_biUnion_left univ _ _).2 fun v _ ↦ hν v)
  rw [node_eval_kernel_eq_linear_mul_image E hp j, node_eval_image_eq_fiber_step E hp j, sum_biUnion fun v _ w _ hvw ↦ hd hvw] at hvol
  have hτ : (∑ v, (E.R v - (E.z v).slopeMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * log ℓ) *
      subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) - ∑ v, ∑ ℓ ∈ 𝔓 v, log ℓ * A.localSubspacePointValue ℓ ((E.evaluationFiber (intPairToRatPair p)).step
        (E.totalWindowRadius - j)) ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, log ℓ * A.localMatrixDefectReal ℓ (homogeneousEvaluationMatrix p (j + 1)) (E.divisorConstrainedLevel (j + 1)) := by
    simp only [sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun v _ ↦ sum_le_sum fun ℓ _ ↦ ?_
    have h := node_eval_image_eq_fiber_step E hp j ▸ node_point_value_le_local_defect ℓ E d hp v (j + 1)
    nlinarith [log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)]
  linarith [linear_mul_adjusted_degree_le d ν hc (hw j)]

open Finset RankedSubspaceSystem Real in
theorem comparison_bound_of_compatibility (hc : IsCoprime p.1 p.2) (hp : E.IsOffDivisor (intPairToRatPair p)) (hd : Pairwise fun v w ↦ Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.totalWindowRadius, d.integerMatrixDegreeDefect (E.divisorConstrainedLevel (j + 1)) (homogeneousEvaluationMatrix p (j + 1)) ≤
      j * ht p * subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) + V j + 3 * mulLogTwiceNat (4 * E.totalWindowRadius + 1)) :
    d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) + ht p * (radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 - E.totalWindowRadius ^ 2) +
      (E.totalWindowRadius + (E.evaluationFiber (intPairToRatPair p)).slopeMoment) * ∑ v, (E.R v - (E.z v).slopeMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * log ℓ -
      200 * E.totalWindowRadius ^ 2 * log (2 * E.totalWindowRadius) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) + ∑ j ∈ range (2 * E.totalWindowRadius), V j -
      d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (intPairToRatPair p)) := by
  set G := ∑ v, (E.R v - (E.z v).slopeMoment) * ∑ ℓ ∈ 𝔓 v, (padicValInt ℓ (E.u v p) : ℝ) * log ℓ
  set B : ℕ → ℝ := fun j ↦ ∑ v, ∑ ℓ ∈ 𝔓 v, log ℓ * A.localSubspacePointValue ℓ ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))
    ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v))
  have hsum := sum_le_sum fun j (hj : j ∈ range (2 * E.totalWindowRadius)) ↦ show d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (j + 1)) -
      d.localPointAdjustedDegree ν (E.divisorConstrainedLevel j) + ht p * (subspaceRank (E.divisorConstrainedLevel j) - j * subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))) +
      G * subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) - B j - V j - 5 * mulLogTwiceNat (4 * E.totalWindowRadius + 1) ≤
        d.localPointAdjustedDegree ν ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) by
    have hj := mem_range.1 hj
    linarith [successor_step_le_bound d E ν hc hp hd hν j, hV j hj, monotone_log_size_bound (show 2 * j + 1 ≤ 4 * E.totalWindowRadius + 1 by omega)]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  rw [← sum_sub_distrib, sum_range_sub (fun j ↦ d.localPointAdjustedDegree ν (E.divisorConstrainedLevel j)), ← sum_sub_distrib,
    sum_jet_rank_diff_eq_norm_sq E hp, sum_integer_step_ranks_eq (convolution_fiber_has_integral_cutoff E hp), sum_const, card_range, nsmul_eq_mul] at hsum
  have hD := d.adjusted_filtration_degree_eq_neg_sum ν (output_filtration_is_generated E.toDivisorFiltrationData E.fin (intPairToRatPair p)) (convolution_fiber_has_integral_cutoff E hp)
  rw [sum_signed_interval_eq_reverse_range E.totalWindowRadius (fun a ↦ d.localPointAdjustedDegree ν ((E.evaluationFiber (intPairToRatPair p)).step a))] at hD
  have h0 := (congrArg _ (SubspaceSystem.Sub.subspace_eq_of_isEmpty_index (E.divisorConstrainedLevel 0) ⊥)).trans (d.adjusted_subspace_degree_bot ν)
  have hB : ∑ j ∈ range (2 * E.totalWindowRadius), B j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ ↦ (sum_comm).trans (sum_congr rfl fun ℓ _ ↦ ?_)
    rw [← mul_sum, primeValuationFiltrationPairing, local_filtration_value_eq_integer_sum ℓ (convolution_fiber_has_integral_cutoff E hp) _ ((A.pl ℓ).centered_lift_metric_and_slope _ (E.z v)).2.1,
      sum_signed_interval_eq_reverse_range E.totalWindowRadius (fun a ↦ A.localSubspacePointValue ℓ ((E.evaluationFiber (intPairToRatPair p)).step a) _)]
  have hm := dimension_error_le_log_bound E.totalWindowRadius
  push_cast at hm hsum
  linarith

/-- The ordinary jet evaluation defect is bounded by its height term and a dimension error. -/
theorem node_eval_defect_le_height_term (hc : IsCoprime p.1 p.2) (hp : E.IsOffDivisor (intPairToRatPair p)) {j} (hj : j < 2 * E.totalWindowRadius) :
    d.integerMatrixDegreeDefect (E.divisorConstrainedLevel (j + 1)) (homogeneousEvaluationMatrix p (j + 1)) ≤
      j * ht p * RankedSubspaceSystem.subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) + 0 + 3 * mulLogTwiceNat (4 * E.totalWindowRadius + 1) := by
  have h := binary_eval_degree_defect_le d hc (node_subspace_is_generated E.toDivisorFiltrationData E.fin (j + 1))
  rw [node_eval_image_eq_fiber_step E hp j] at h
  linarith [monotone_log_size_bound (show j + 2 ≤ 4 * E.totalWindowRadius + 1 by omega), mul_log_twice_nat_nonneg (j + 2)]

/-- At an identity node with a dominant second coordinate, the restricted power-row defect refines the evaluation defect estimate. -/
theorem node_eval_defect_le_with_row_term (hp : E.IsOffDivisor (intPairToRatPair p)) {v} (statusFlagWeight : E.integralNodeMatrices v = 1) (h : p.1.natAbs < p.2.natAbs) {j}
    (hj : j < 2 * E.totalWindowRadius) :
    d.integerMatrixDegreeDefect (E.divisorConstrainedLevel (j + 1)) (homogeneousEvaluationMatrix p (j + 1)) ≤ j * ht p * RankedSubspaceSystem.subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) +
      (d.rationalRowRestrictedDefect (integerStepDirectSum (E.z v) (E.R v)) (rationalPowerRowMatrix (p.2 / p.1) (E.R v)) ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) -
        RankedSubspaceSystem.subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * mulLogTwiceNat (4 * E.totalWindowRadius + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [IntegralNodeFamily.u, statusFlagWeight] using node_int_eval_ne_zero_of_off_nodes E hp v
  have hle := eval_degree_defect_le_row_correction d h₀ h (E.fin v) (E.int v)
    (node_subspace_is_generated E.toDivisorFiltrationData E.fin (j + 1)) (generated_space_le_jet_coeff_product E statusFlagWeight (j + 1))
  rw [node_eval_image_eq_fiber_step E hp j] at hle
  have hR : E.R v ≤ E.totalWindowRadius := Finset.single_le_sum (fun w _ ↦ Nat.zero_le (E.R w)) (Finset.mem_univ v)
  linarith [monotone_log_size_bound (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.totalWindowRadius + 1 by omega)]

open Finset Real in
/-- Summing the normalized row defects over the grid gives the filtration row defect with the explicit mean correction. -/
theorem sum_row_defect_eq_filtration_defect {y : A.M.F} {R'} (hy : IsBoundedIntegralFiltration y R') z R x :
    ∑ j ∈ range (2 * R'), (d.rationalRowRestrictedDefect (integerStepDirectSum z R) (rationalPowerRowMatrix x R) (y.step (R' - j)) -
      RankedSubspaceSystem.subspaceRank (y.step (R' - j)) * (R * log |(x : ℝ)|)) =
    d.powerRowFiltrationDefect y z R' R x - (R' + y.slopeMoment) * ((R - z.slopeMoment) * log |(x : ℝ)|) := by
  rw [ShuktaDegree.powerRowFiltrationDefect, sum_signed_interval_eq_reverse_range R' (fun a ↦ d.rationalRowRestrictedDefect (integerStepDirectSum z R) (rationalPowerRowMatrix x R) (y.step a) -
      RankedSubspaceSystem.subspaceRank (y.step a) * (z.slopeMoment * log |(x : ℝ)|)), ← sum_integer_step_ranks_eq hy, sum_mul,
    eq_sub_iff_add_eq, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

end NodeDegreeTelescoping
end Shukta
end
open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeDegreeTelescoping

open Real in
theorem sum_log_edge_sizes_le (s : Finset Nat.Primes) u :
    ∑ ℓ ∈ s, padicValInt ℓ u * log ℓ ≤ log |(u : ℝ)| :=
  sum_le_hasSum s (fun ℓ _ ↦ by positivity)
    (by simpa only [mul_comm (log _)] using hasSum_log_mul_padicValInt u)

open Real in
theorem sum_prime_val_log_eq_log_abs {s : Finset Nat.Primes} {u}
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) :
    ∑ ℓ ∈ s, padicValInt ℓ u * log ℓ = log |(u : ℝ)| :=
  (hasSum_sum_of_ne_finset_zero fun ℓ hℓ ↦ by
    simp [padicValInt.eq_zero_of_not_dvd fun hd ↦ hℓ (hs ℓ hd)]).unique
    (by simpa only [mul_comm (log _)] using hasSum_log_mul_padicValInt u)

theorem finite_prime_divisors_of_ne_zero {u} (hu : u ≠ 0) : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
  ((Set.finite_le_nat u.natAbs).preimage Subtype.val_injective.injOn).subset fun _ hℓ ↦
    Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)

theorem padic_val_le_of_common_dvd (ℓ : Nat.Primes) {u u' D : ℤ} (hD : D ≠ 0)
    (h : ∀ m, m ∣ u → m ∣ u' → m ∣ D)
    (le : padicValInt ℓ u ≤ padicValInt ℓ u') : padicValInt ℓ u ≤ padicValInt ℓ D := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  exact ((padicValInt_dvd_iff _ _).1
    (h _ (padicValInt_dvd _) ((padicValInt_dvd_iff _ _).2 (.inr le)))).resolve_left hD

open Finset Nat in
theorem exists_transport_subgradient {k} {u : Fin k → ℤ} (hu : ∀ v, u v ≠ 0) {B} (hB : 0 ≤ B)
    (h : Pairwise fun v w ↦ ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ B ∧
      ∀ m, m ∣ u v → m ∣ u w → m ∣ D) :
    ∃ 𝔓 𝔔 : Fin k → Finset Primes, (Pairwise fun v w ↦ Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Disjoint (𝔓 v) (𝔔 v) ∧ (∀ ℓ : Primes, ((ℓ : ℕ) : ℤ) ∣ u v ↔ ℓ ∈ 𝔓 v ∨ ℓ ∈ 𝔔 v) ∧
      ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (u v) * Real.log ℓ ≤ k * B := by
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · exact ⟨fun _ ↦ ∅, fun _ ↦ ∅, fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v⟩
  choose a ha using fun ℓ : Primes ↦ Finite.exists_max fun v ↦ padicValInt ℓ (u v)
  let P : Fin k → Finset Primes := fun v ↦ (finite_prime_divisors_of_ne_zero (hu v)).toFinset
  refine ⟨fun v ↦ (P v).filter (a · = v), fun v ↦ (P v).filter (a · ≠ v),
    fun v w hvw ↦ disjoint_left.2 fun ℓ statusFlagWeight hw ↦ hvw ((mem_filter.1 statusFlagWeight).2.symm.trans
      (mem_filter.1 hw).2), fun v ↦ ⟨disjoint_filter.2 fun _ _ h₁ h₂ ↦ h₂ h₁,
    fun ℓ ↦ by
      simp only [P, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      tauto, ?_⟩⟩
  rw [← sum_fiberwise (s := (P v).filter (a · ≠ v)) (g := a)]
  refine (sum_le_sum fun w _ ↦ ?_).trans (b := ∑ _w : Fin k, B) (by simp)
  rcases eq_or_ne w v with rfl | hwv
  · simpa [filter_filter] using hB
  obtain ⟨D, hD, hAggregateUpperBound, hContinuity⟩ := h hwv.symm
  refine (sum_le_sum fun ℓ hℓ ↦ ?_).trans ((sum_log_edge_sizes_le _ D).trans hAggregateUpperBound)
  gcongr
  exact padic_val_le_of_common_dvd ℓ hD hContinuity ((mem_filter.1 hℓ).2 ▸ ha ℓ v)

theorem dvd_node_cross_det_of_dvd_evals {a b a' b' m} {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) (h : m ∣ a * p.1 + b * p.2)
    (h' : m ∣ a' * p.1 + b' * p.2) : m ∣ a * b' - b * a' := by
  obtain ⟨x, y, hxy⟩ := hp
  rw [show a * b' - b * a' =
      (a * p.1 + b * p.2) * (x * b' - y * a') + (a' * p.1 + b' * p.2) * (y * a - x * b) by
    linear_combination (-(a * b' - b * a')) * hxy]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left h' _)

end NodeDegreeTelescoping
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace ShuktaDegree
open ArithmeticShukta
variable {A} (d : ShuktaDegree A) (C : ℝ)

/-- Sums the integer valuations of an input over a finite set of primes, weighted by their logarithms. -/
def _root_.Shukta.primeValuationLogSum (s : Finset Nat.Primes) u := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

open Real in
/-- Asserts uniform telescoped degree estimates along integral node sections, including an estimate with a distinguished power-row correction. -/
def HasNodeTelescopingDegreeBound : Prop :=
  ∀ {k} (E : IntegralNodeFamily A k) (p : ℤ × ℤ) (ν : PrimeLocalPointFamily A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.IsOffDivisor (intPairToRatPair p) → (Pairwise fun v w ↦ Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) + ht p * (radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 - E.totalWindowRadius ^ 2) +
        (E.totalWindowRadius + (E.evaluationFiber (intPairToRatPair p)).slopeMoment) * ∑ v, (E.R v - (E.z v).slopeMoment) * primeValuationLogSum (𝔓 v) (E.u v p) -
        C * E.totalWindowRadius ^ 2 * log (2 * E.totalWindowRadius) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) - d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (intPairToRatPair p))) ∧
    ∀ v₀, E.integralNodeMatrices v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) + ht p * (radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 - E.totalWindowRadius ^ 2) +
        (E.totalWindowRadius + (E.evaluationFiber (intPairToRatPair p)).slopeMoment) * (∑ v, (E.R v - (E.z v).slopeMoment) * primeValuationLogSum (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).slopeMoment) * log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.totalWindowRadius ^ 2 * log (2 * E.totalWindowRadius) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) +
        d.powerRowFiltrationDefect (E.evaluationFiber (intPairToRatPair p)) (E.z v₀) E.totalWindowRadius (E.R v₀) (p.2 / p.1) - d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (intPairToRatPair p))



section NodeProfiles
variable {k} (E : IntegralNodeFamily A k) {p : ℤ × ℤ}






end NodeProfiles







end ShuktaDegree
end Shukta
end
open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeReductionEstimates
open ArithmeticShukta SubspaceSystem.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

open ContinuousValuedLattice in
theorem valuation_distance_copies_eq_card_mul (S T : M.Sub ι) :
    valuationDistance (indexedSubspaceProduct fun _ : J ↦ S : M.Sub (ι × J)) (indexedSubspaceProduct fun _ : J ↦ T) =
      Fintype.card J * valuationDistance S T := by
  simp only [valuationDistance, ← indexed_subspace_product_sup, ← indexed_subspace_product_inf, RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.subspace_rank_product_eq_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring
open ContinuousValuedLattice in
theorem valuation_distance_top_direct_sum (S T : M.Sub κ) :
    valuationDistance ((⊤ : M.Sub ι).degree_direct_sum_of_generated S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).degree_direct_sum_of_generated T) = valuationDistance S T := by
  simp only [valuationDistance, ← generated_direct_sum_sup, generated_direct_sum_inf, RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.subspace_rank_direct_sum, sup_idem, inf_idem]
  ring
end Sums

/-- Bounds the degree error arising from input and output dimensions and a uniform bound on matrix entries. -/
def matrixDegreeError m n N := n * Real.log N + 2 * mulLogTwiceNat (m + n)

variable {A} (d : ShuktaDegree A) {I : Nat.Primes → Type}

/-- Records a generated subspace, nonnegative local errors, a degree-adjusted aggregate budget, and distance bounds for the target reductions. -/
structure HasAdelicReductionBudget (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) :
    Prop where
  word : A.IsGeneratedSubspace S
  nonneg : ∀ P, 0 ≤ ε P
  cube_weight_sum_le_presentation : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  tendsto_of_approximation : ∀ P i, ContinuousValuedLattice.valuationDistance (A.red P S) (X P i) ≤ 2 * ε P

open Fintype RankedSubspaceSystem in
/-- The degree plus the weighted local matrix defects is bounded by the degrees of the image and kernel plus a matrix error. -/
theorem deg_add_local_defects_le_image_kernel {S} (hS : A.IsGeneratedSubspace S) (t : Matrix κ ι ℤ) {N} (hN : 1 ≤ N)
    (ht : HasBoundedRatMatrixEntries (castIntMatrix ℚ t) N) s :
    d.deg S + ∑ P ∈ s, A.localMatrixDefectReal P t S * Real.log P - matrixDegreeError (card ι) (card κ) N ≤
      d.deg (integerMatrixSubspaceImage t S) + d.deg (integerMatrixKernelPart t S) := by
  have integerMatrixDegreeDefect := d.adjusted_degree_split_with_local_defect (PrimeLocalPointFamily.triv A) t hS s (Finset.disjoint_empty_right _)
  simp only [d.adjusted_subspace_degree_trivial] at integerMatrixDegreeDefect
  have law := d.rat_degree_defect_le_of_entry_bound hS (zero_lt_one.trans_le hN) ht
  rw [d.rat_degree_defect_int_cast hS] at law
  have rank : subspaceRank (integerMatrixSubspaceImage t S) ≤ card κ :=
    (subspace_rank_mono le_top).trans_eq (by rw [rank_top_eq_card_mul_system_rank, A.mass, mul_one])
  simp only [matrixDegreeError, mul_comm (A.localMatrixDefectReal _ _ _)]
  linarith [mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)]
namespace HasAdelicReductionBudget
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : HasAdelicReductionBudget d S X ε β) (le : β ≤ β') : HasAdelicReductionBudget d S X ε β' := by
  exact ⟨h.word, h.nonneg, fun s ↦ (h.cube_weight_sum_le_presentation s).trans le, h.tendsto_of_approximation⟩
theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : HasAdelicReductionBudget d S X ε β)
    (eq : ∀ P i, X' P i = X P i) :
    HasAdelicReductionBudget d S X' ε β := ⟨h.word, h.nonneg, h.cube_weight_sum_le_presentation, fun P i ↦ by rw [eq]; exact h.tendsto_of_approximation P i⟩
theorem neg_deg_le_reduction_budget (h : HasAdelicReductionBudget d S X ε β) : -d.deg S ≤ β := by
  simpa using h.cube_weight_sum_le_presentation ∅
theorem comparison_bound_of_compatibility (h : HasAdelicReductionBudget d S X ε β) s : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.cube_weight_sum_le_presentation s, d.nonpos S h.word]
open Fintype Finset in
theorem repeatShuktaSubspace (h : HasAdelicReductionBudget d S X ε β) J [Fintype J] :
    HasAdelicReductionBudget d (indexedSubspaceProduct fun _ : J ↦ S : A.M.Sub (ι × J)) (fun P i ↦ indexedSubspaceProduct fun _ : J ↦ X P i)
      (fun P ↦ card J * ε P) (card J * β) := by
  have c0 : (0 : ℝ) ≤ card J := Nat.cast_nonneg _
  refine ⟨isGeneratedSubspace_pi_subspace fun _ ↦ h.word, fun P ↦ mul_nonneg c0 (h.nonneg P), fun s ↦ ?_,
    fun P i ↦ ?_⟩
  · simp only [d.degree_indexed_direct_sum fun _ ↦ h.word, sum_const, card_univ, nsmul_eq_mul,
      mul_assoc, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (h.cube_weight_sum_le_presentation s) c0]
  · rw [red_pi_subspace_eq, valuation_distance_copies_eq_card_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h.tendsto_of_approximation P i) c0]
theorem adelic_budget_top_direct_sum (h : HasAdelicReductionBudget d S X ε β) κ [Fintype κ] :
    HasAdelicReductionBudget d (shuktaSubspaceDirectSum (⊤ : A.M.Sub κ) S) (fun P i ↦ (⊤ : (A.res P).M.Sub κ).degree_direct_sum_of_generated (X P i)) ε β := by
  refine ⟨isGeneratedSubspace_direct_sum isGeneratedSubspace_top h.word, h.nonneg, fun s ↦ ?_, fun P i ↦ ?_⟩
  · rw [d.degree_direct_sum_of_generated _ _ isGeneratedSubspace_top h.word, d.shukta_degree_top, zero_add]
    exact h.cube_weight_sum_le_presentation s
  · simp only [shuktaSubspaceDirectSum, A.reduction_preserves_direct_sum, red_top_eq_top, valuation_distance_top_direct_sum]
    exact h.tendsto_of_approximation P i
variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem integerMatrixSubspaceImage (h : HasAdelicReductionBudget d S X ε β) (hN : 1 ≤ N) (ht : HasBoundedRatMatrixEntries (castIntMatrix ℚ t) N) :
    HasAdelicReductionBudget d (integerMatrixSubspaceImage t S) (fun P i ↦ (X P i).map (castIntMatrix _ t)) (fun P ↦ ε P + A.localMatrixDefectReal P t S)
      (β + matrixDegreeError (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨isGeneratedSubspace_map _ h.word, fun P ↦ add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s ↦ ?_, fun P i ↦ ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.cube_weight_sum_le_presentation s, deg_add_local_defects_le_image_kernel d h.word t hN ht s, d.nonpos _ (isGeneratedSubspace_int_kernel_part t h.word)]
  · refine (le_add_of_nonneg_right (ContinuousValuedLattice.valuation_distance_nonneg _ _)).trans ((red_image_ker_metric_le_defect P t S (X P i)
      (localMatrixDefect_ne_top_of_logSum P (d.summable t S h.word))).trans ?_)
    linarith [h.tendsto_of_approximation P i]
theorem integerMatrixKernelPart (h : HasAdelicReductionBudget d S X ε β) (hN : 1 ≤ N) (ht : HasBoundedRatMatrixEntries (castIntMatrix ℚ t) N) :
    HasAdelicReductionBudget d (integerMatrixKernelPart t S) (fun P i ↦ X P i ⊓ pullbackTensorValuation (castIntMatrix _ t) ⊥) (fun P ↦ ε P + A.localMatrixDefectReal P t S)
      (β + matrixDegreeError (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨isGeneratedSubspace_int_kernel_part t h.word, fun P ↦ add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s ↦ ?_, fun P i ↦ ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.cube_weight_sum_le_presentation s, deg_add_local_defects_le_image_kernel d h.word t hN ht s, d.nonpos _ (isGeneratedSubspace_map (castIntMatrix ℚ t) h.word)]
  · refine (le_add_of_nonneg_left (ContinuousValuedLattice.valuation_distance_nonneg _ _)).trans ((red_image_ker_metric_le_defect P t S (X P i)
      (localMatrixDefect_ne_top_of_logSum P (d.summable t S h.word))).trans ?_)
    linarith [h.tendsto_of_approximation P i]
private theorem cast_int_fromCols_one_zero R [CommRing R] [DecidableEq κ] :
    castIntMatrix R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := by
  ext k (j | j) <;> simp [one_apply]
open Fintype IntegralNodeDegreeEstimates in
theorem pullbackTensorValuation t (h : HasAdelicReductionBudget d S X ε β) (hN : 1 ≤ N) (ht : HasBoundedRatMatrixEntries (castIntMatrix ℚ t) N) :
    ∃ ε', HasAdelicReductionBudget d (S.pullbackTensorValuation (castIntMatrix ℚ t) : A.M.Sub κ) (fun P i ↦ (X P i).pullbackTensorValuation (castIntMatrix _ t)) ε'
      (β + matrixDegreeError (card κ + card ι) (card ι) N +
        matrixDegreeError (card κ + card ι) (card κ) 1) := by
  classical
  have h2 := ((h.adelic_budget_top_direct_sum κ).integerMatrixKernelPart (graphComparison t) hN (by
    rintro k (i | j)
    · simpa [graphComparison] using ht k i
    · simp [graphComparison, one_apply]
      split_ifs <;> simp [hN, zero_le_one.trans hN])).integerMatrixSubspaceImage (fromCols (1 : Matrix κ κ ℤ) 0) le_rfl (by
    rintro k (j | j) <;> simp [one_apply]
    split_ifs <;> simp)
  rw [int_graph_kernel_eq_restricted_graph, ArithmeticShukta.integerMatrixSubspaceImage, cast_int_fromCols_one_zero, endomorphism_graph_map_inl_top,
    card_sum] at h2
  refine ⟨_, h2.congr fun P i ↦ ?_⟩
  rw [cast_int_graph_matrix, cast_int_fromCols_one_zero]
  exact (endomorphism_graph_map_inl_top _ _).symm
end HasAdelicReductionBudget
end NodeReductionEstimates
end Shukta
end
open Polynomial
open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeReductionEstimates
open PolynomialFiltrations SubspaceSystem.Sub
variable {k : ℕ}

def scalar_shift_compat e e' : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p ↦ polynomialMulMatrix (X ^ (p.2 : ℕ)) e e' r p.1

/-- Multiplies the integral node linear forms raised to twice their respective radii. -/
def integralNodeProductPolynomial (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] :=
  ∏ v, rowLinearPolynomial (integralNodeMatrices v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

open Matrix in
/-- The image under a block row of maps is the supremum of the images of its individual factors. -/
theorem map_product_block_eq_iSup {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((indexedSubspaceProduct S).map (of fun r p ↦ t p.2 r p.1) : M.Sub κ) =
      ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  classical
  have h : ∀ j, (of fun r p ↦ t p.2 r p.1 : Matrix κ (ι × J) K) *
      (coordinateSelectorMatrix K fun i : ι ↦ (i, j)).transpose = t j :=
    fun j ↦ ext fun r i ↦ by simp [mul_apply, coordinateSelectorMatrix]
  refine le_antisymm (subspace_map_le_iff_le_pullback.2 ?_) (iSup_le fun j ↦ ?_)
  · rw [product_subspace_eq_inf_selector_comap]
    refine inf_comap_le_of_sum_matrix_products _ _ (sum_slice_selector_gram K ι J) fun j ↦ subspace_map_le_iff_le_pullback.1 ?_
    rw [subspace_map_map_eq_mul, h]
    exact le_iSup_of_le j le_rfl
  · rw [← h, ← subspace_map_map_eq_mul]
    exact subspace_map_mono _ (component_transpose_map_le_product S j)
variable (D : DivisorFiltrationData M k) {integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

/-- The section extension is the image of repeated section spaces under the matrix of monomial shifts. -/
theorem section_extension_eq_monomial_image (e e' : ℕ) :
    D.monomialGeneratedLevel e e' = (indexedSubspaceProduct fun _ : Fin (e' - e + 1) ↦ D.divisorConstrainedLevel e).map (castIntMatrix K (scalar_shift_compat e e')) := by
  rw [DivisorFiltrationData.monomialGeneratedLevel, ← map_product_block_eq_iSup]
  congr 1
  ext
  simp [scalar_shift_compat, polynomialMulMatrix, ← pow_add, coeff_X_pow, apply_ite]
theorem cast_node_product_mul_matrix (hg : ∀ v, D.g v = castIntMatrix K (integralNodeMatrices v)) (e e' : ℕ) :
    castIntMatrix K (polynomialMulMatrix (integralNodeProductPolynomial integralNodeMatrices D.R) e e') = polynomialMulMatrix D.divisorVanishingPolynomial e e' := by
  have h : (integralNodeProductPolynomial integralNodeMatrices D.R).map (Int.castRingHom K) = D.divisorVanishingPolynomial := by
    simp [integralNodeProductPolynomial, DivisorFiltrationData.divisorVanishingPolynomial, rowLinearPolynomial, Polynomial.map_prod, hg]
  ext r i
  simp only [castIntMatrix, Matrix.map_apply, polynomialMulMatrix, ← h, coeff_mul_X_pow', coeff_map]
  split_ifs <;> simp
/-- A fiber step is obtained by extending a section space, pulling back along the node product, and applying evaluation. -/
theorem fiber_step_eq_section_pullback_eval [Infinite K] (hg : ∀ v, D.g v = castIntMatrix K (integralNodeMatrices v)) {p : ℤ × ℤ}
    (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.totalWindowRadius) :
    (D.divisorFiltration.evaluationFiber (p.1, p.2)).step (D.totalWindowRadius - j) =
      (((indexedSubspaceProduct fun _ ↦ D.divisorConstrainedLevel (j + 1)).map (castIntMatrix K (scalar_shift_compat (j + 1) (j + 1 + 2 * D.totalWindowRadius)))).pullbackTensorValuation
        (castIntMatrix K (polynomialMulMatrix (integralNodeProductPolynomial integralNodeMatrices D.R) (j + 1) (j + 1 + 2 * D.totalWindowRadius)))).map
          (castIntMatrix K (homogeneousEvaluationMatrix p (j + 1))) := by
  have he : homogeneousEvaluationMatrix ((p.1 : K), (p.2 : K)) (j + 1) = castIntMatrix K (homogeneousEvaluationMatrix p (j + 1)) := by
    ext; simp [homogeneousEvaluationMatrix]
  have hi : D.signedRelRank (D.totalWindowRadius - j) = j + 1 := by
    rw [DivisorFiltrationData.signedRelRank, Int.ceil_sub_natCast, Int.ceil_natCast]; omega
  rw [D.generated_fiber_step_eq, hi, D.divisor_generated_eval_eq_diagonal _ hp, DivisorFiltrationData.divisorGeneratedFamily,
    min_eq_left (by omega), section_extension_eq_monomial_image, cast_node_product_mul_matrix D hg, he]
end Field

theorem monomial_block_entries_le_one (e e' : ℕ) : HasBoundedRatMatrixEntries (castIntMatrix ℚ (scalar_shift_compat e e')) 1 := by
  intro r c
  simp only [castIntMatrix, Matrix.map_apply, scalar_shift_compat, polynomialMulMatrix, ← pow_add, coeff_X_pow]
  split_ifs <;> simp
theorem binary_eval_entries_le_height_pow p j :
    HasBoundedRatMatrixEntries (castIntMatrix ℚ (homogeneousEvaluationMatrix p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro r i
  have hi := i.2
  have h : p.1.natAbs ^ (i : ℕ) * p.2.natAbs ^ (j + 1 - 1 - i) ≤ max p.1.natAbs p.2.natAbs ^ j :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)).trans_eq (by rw [← pow_add]; congr 1; omega)
  simp only [castIntMatrix, Matrix.map_apply, homogeneousEvaluationMatrix]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
    ← Nat.cast_natAbs]
  exact_mod_cast h
variable {A : ArithmeticShukta} (E : ArithmeticShukta.IntegralNodeFamily A k)

theorem node_product_coeff_abs_le (i : ℕ) :
    |(integralNodeProductPolynomial E.integralNodeMatrices E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.totalWindowRadius) := by
  have hH : ∀ v a b, |E.integralNodeMatrices v a b| ≤ E.H := fun v a b ↦ by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 ↦ (E.integralNodeMatrices v q.1 q.2).natAbs)
      (Finset.mem_univ (a, b))).trans (E.bound v)
  have key : ∀ s : Finset (Fin k), ∀ i, |(∏ v ∈ s, rowLinearPolynomial (E.integralNodeMatrices v) 0 ^ (2 * E.R v)).coeff i| ≤
      (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro i; simp [coeff_one]; split_ifs <;> simp
    | insert a s ha ih =>
      intro i
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, mul_add, pow_add,
        mul_comm ((2 * _) ^ _)]
      exact IntegralNodeDegreeEstimates.abs_coeff_mul_linear_pow_le ih (hH a 0 0) (hH a 0 1) _ i
  exact key _ i
theorem node_product_mul_matrix_entries_le (e e' : ℕ) :
    HasBoundedRatMatrixEntries (castIntMatrix ℚ (polynomialMulMatrix (integralNodeProductPolynomial E.integralNodeMatrices E.R) e e')) ((2 * E.H) ^ (2 * E.totalWindowRadius)) := by
  intro r c
  simp only [castIntMatrix, Matrix.map_apply, polynomialMulMatrix, coeff_mul_X_pow']
  split_ifs
  · exact_mod_cast node_product_coeff_abs_le E _
  · simp
end NodeReductionEstimates
end Shukta
end
open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeReductionEstimates
open ArithmeticShukta PolynomialFiltrations

open Real in
theorem mul_log_twice_nat_le_quadratic {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    mulLogTwiceNat n ≤ 12 * m ^ 2 * log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : log (2 * (4 * m ^ 2 : ℕ)) ≤ log ((2 * m) ^ 3) :=
    log_le_log (by positivity) (by push_cast; nlinarith)
  have h2 : log (2 * m) ≤ log (2 * H * m) :=
    log_le_log (by positivity) (by nlinarith [(by exact_mod_cast hH : (1 : ℝ) ≤ H)])
  rw [log_pow] at h1
  refine (monotone_log_size_bound hn).trans ?_
  unfold mulLogTwiceNat
  push_cast at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (m : ℝ))]
theorem projective_height_nonneg p : 0 ≤ ht p := by
  exact Real.log_natCast_nonneg _
open Real in
/-- The four matrix errors in the fiber step presentation fit within the quadratic logarithmic and projective height budget. -/
theorem sum_matrix_errors_le_step_budget {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) p :
    matrixDegreeError ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        matrixDegreeError (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        matrixDegreeError (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 +
        matrixDegreeError (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have key := fun n (hn : n ≤ 4 * (R + 1) ^ 2) ↦ mul_log_twice_nat_le_quadratic hn (by omega) hH
  have e1 := key ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R))
    (by rw [Nat.add_sub_cancel_left]; nlinarith)
  have e2 := key (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by nlinarith)
  have hFirstDerivedBound := key (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by nlinarith)
  have hSecondDerivedBound := key (j + 1 + 1) (by nlinarith)
  have hProjectiveHeightEstimate := projective_height_nonneg p
  have hParameterLowerBound : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hPositiveLimitOrScale : 0 ≤ log (2 * H) := log_nonneg (by linarith)
  have hLogCardSupportLe : log (2 * H) ≤ log (2 * H * ((R : ℝ) + 1)) :=
    log_le_log (by positivity) (by nlinarith)
  have hc : ((j + 1 + 2 * R : ℕ) : ℝ) * (2 * R) ≤ 8 * ((R : ℝ) + 1) ^ 2 := by
    exact_mod_cast (by nlinarith : (j + 1 + 2 * R) * (2 * R) ≤ 8 * (R + 1) ^ 2)
  have t2 := mul_le_mul hc hLogCardSupportLe hPositiveLimitOrScale (by positivity)
  have hFirstTriangleEstimate := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 2 * (R + 1)) :
    (j : ℝ) ≤ 2 * ((R : ℝ) + 1)) hProjectiveHeightEstimate
  simp only [matrixDegreeError, log_one, mul_zero, zero_add, log_pow, Nat.cast_one, one_mul]
  unfold ht at hProjectiveHeightEstimate hFirstTriangleEstimate ⊢
  push_cast at e1 e2 hFirstDerivedBound hSecondDerivedBound hc t2 hFirstTriangleEstimate hProjectiveHeightEstimate ⊢
  nlinarith
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k : ℕ} (E : IntegralNodeFamily A k)

/-- An admissible reduction is a residue-field node family equipped with compatibility with the given integral family. -/
abbrev NodeFamilyReduction P := {E' : DivisorFiltrationData (A.res P).M k // E.IsNodeFamilyReduction P E'}

def baseTower C := ∑ v, d.D (E.z v) + C * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)

/-- The node matrix defect bound supplies a common adelic reduction budget for sections at every prime. -/
theorem exists_section_reduction_budget {C} (hC : d.HasNodeDegreeAndReductionBounds C) {e} (he : e ≤ 2 * E.totalWindowRadius + 1) (hR : 1 ≤ E.totalWindowRadius) :
    ∃ ε, HasAdelicReductionBudget d (E.divisorConstrainedLevel e) (fun P (E' : NodeFamilyReduction E P) ↦ E'.1.divisorConstrainedLevel e) ε (2 * baseTower d E C) := by
  obtain ⟨hWitnessQuantitativeBound, δ, total_error_nonneg, hApproximantValueBound, hδ⟩ := hC E e he hR
  refine ⟨δ, node_subspace_is_generated E.toDivisorFiltrationData E.fin e, total_error_nonneg, fun s ↦ ?_, fun P E' ↦ ?_⟩
  · have := hApproximantValueBound s
    rw [Finset.sum_neg_distrib] at hWitnessQuantitativeBound
    unfold baseTower
    linarith
  · have le := reduce_node_subspace_le_reduced_node E P E'.1 E'.2 e
    simp only [ContinuousValuedLattice.valuationDistance, RankedSubspaceSystem.lattice_val_eq_subspace_rank, sup_eq_right.2 le, inf_eq_left.2 le, A.reduction_preserves_rank]
    linarith [hδ P E'.1 E'.2, total_error_nonneg P]
theorem cast_coprime_pair_ne_zero (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨a, b, hab⟩ := hp
  simpa [h] using congrArg (Int.cast : ℤ → K) hab
theorem total_radius_eq_of_node_reduction {P} (E' : NodeFamilyReduction E P) : E'.1.totalWindowRadius = E.totalWindowRadius := by
  simp only [DivisorFiltrationData.totalWindowRadius, E'.2.2.2]
def exists_level_extension_gadget C p := (2 * E.totalWindowRadius + 1) * (2 * baseTower d E C) +
  (104 * (E.totalWindowRadius + 1) ^ 2 * Real.log (2 * E.H * (E.totalWindowRadius + 1)) + 2 * (E.totalWindowRadius + 1) * ht p)

open Fintype in
/-- Every relevant fiber step admits a common adelic budget for its distances to the corresponding reduced steps. -/
theorem exists_fiber_step_reduction_budget {C : ℝ} (hC : d.HasNodeDegreeAndReductionBounds C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j}
    (hj : j < 2 * E.totalWindowRadius) :
    ∃ ε, HasAdelicReductionBudget d ((E.divisorFiltration.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))
      (fun P (E' : NodeFamilyReduction E P) ↦ (E'.1.divisorFiltration.evaluationFiber (p.1, p.2)).step (E.totalWindowRadius - j)) ε (exists_level_extension_gadget d E C p) := by
  have hR : 1 ≤ E.totalWindowRadius := by omega
  have hH := IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E hR
  have hM : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h ↦ by
      simp_all [not_isCoprime_zero_zero]))
  obtain ⟨ε, h0⟩ := exists_section_reduction_budget d E hC (e := j + 1) (by omega) hR
  obtain ⟨ε', h2⟩ := ((h0.repeatShuktaSubspace _).integerMatrixSubspaceImage (scalar_shift_compat (j + 1) (j + 1 + 2 * E.totalWindowRadius)) le_rfl
    (monomial_block_entries_le_one _ _)).pullbackTensorValuation (polynomialMulMatrix (integralNodeProductPolynomial E.integralNodeMatrices E.R) (j + 1) (j + 1 + 2 * E.totalWindowRadius))
    (one_le_pow₀ (by norm_cast; omega)) (node_product_mul_matrix_entries_le E _ _)
  have L := sum_matrix_errors_le_step_budget hj hH p
  rw [show intPairToRatPair p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl,
    fiber_step_eq_section_pullback_eval E.toDivisorFiltrationData E.cast (cast_coprime_pair_ne_zero ℚ hp) hj]
  refine ⟨_, ((h2.integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) hM (binary_eval_entries_le_height_pow p j)).mono ?_).congr fun P E' ↦ ?_⟩
  · simp only [exists_level_extension_gadget, card_prod, card_fin, card_unit,
      Nat.add_sub_cancel_left] at L ⊢
    push_cast at L ⊢
    linarith
  · have hAggregateEquality := total_radius_eq_of_node_reduction E E'
    have := fiber_step_eq_section_pullback_eval E'.1 E'.2.1 (cast_coprime_pair_ne_zero _ hp) (hAggregateEquality ▸ hj)
    rw [E'.2.2.2, hAggregateEquality] at this
    exact this
end NodeReductionEstimates
end Shukta
end
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeReductionEstimates
open MetricCone ArithmeticShukta PolynomialFiltrations
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k} (E : IntegralNodeFamily A k) {p : ℤ × ℤ}

theorem fiber_degree_eq_sum_step_degrees (hp : IsCoprime p.1 p.2) : d.D (E.divisorFiltration.evaluationFiber (intPairToRatPair p)) =
    ∑ j ∈ Finset.range (2 * E.totalWindowRadius), -d.deg ((E.divisorFiltration.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) := by
  have h0 := cast_coprime_pair_ne_zero ℚ hp
  rw [← d.adjusted_filtration_degree_trivial, d.adjusted_filtration_degree_eq_neg_sum (y := E.divisorFiltration.evaluationFiber (intPairToRatPair p)) _ (generated_output_of_nonzero_parameter _ E.fin h0) (E.convolution_fiber_has_integral_cutoff h0),
    IntegralNodeDegreeEstimates.sum_ioc_eq_reverse_range E.totalWindowRadius fun a ↦ d.localPointAdjustedDegree (PrimeLocalPointFamily.triv A) ((E.divisorFiltration.evaluationFiber (intPairToRatPair p)).step a),
    ← Finset.sum_neg_distrib]
  simp only [d.adjusted_subspace_degree_trivial]

open ContinuousValuedLattice in
theorem truncation_error_le (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : NodeFamilyReduction E P) :
    dist (A.reduceFiltration P (E.divisorFiltration.evaluationFiber (intPairToRatPair p))) (E'.1.divisorFiltration.evaluationFiber (p.1, p.2)) ^ 2 ≤
      4 * E.totalWindowRadius * ∑ j ∈ Finset.range (2 * E.totalWindowRadius),
        valuationDistance (A.red P ((E.divisorFiltration.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)))
          ((E'.1.divisorFiltration.evaluationFiber (p.1, p.2)).step (E.totalWindowRadius - j)) := by
  set x := A.reduceFiltration P (E.divisorFiltration.evaluationFiber (intPairToRatPair p))
  set y := E'.1.divisorFiltration.evaluationFiber (p.1, p.2)
  have hx : IsBoundedGridFiltration x 1 E.totalWindowRadius := reduce_bounded_grid_filtration P (grid_filtration_one_iff_integer_steps.2 (E.convolution_fiber_has_integral_cutoff (cast_coprime_pair_ne_zero ℚ hp)))
  have hy : IsBoundedGridFiltration y 1 E.totalWindowRadius := total_radius_eq_of_node_reduction E E' ▸ grid_filtration_one_iff_integer_steps.2 (E'.1.convolution_fiber_has_integral_cutoff (cast_coprime_pair_ne_zero _ hp))
  have mean : x.slopeMoment = y.slopeMoment := by
    rw [reduceFiltration_mean_eq, E.generated_fiber_mean_eq_sum (p := intPairToRatPair p) (cast_coprime_pair_ne_zero ℚ hp),
      E'.1.generated_fiber_mean_eq_sum (cast_coprime_pair_ne_zero _ hp)]
    simp only [E'.2.2.1, reduceFiltration_mean_eq]
  have int := integral_grid_step_eq_finset_sum one_pos (r := E.totalWindowRadius) (f := fun a ↦ rel (x.step a) (y.step a))
    (fun a ↦ by rw [hx.1 a, hy.1 a]) (fun a ha ↦ by
      simp [hx.has_bounded_filtration_support.low a (by linarith), hy.has_bounded_filtration_support.low a (by linarith), rel])
    (fun a ha ↦ by
      simp [hx.has_bounded_filtration_support.high a (by linarith), hy.has_bounded_filtration_support.high a (by linarith), rel])
  have key := (ValuedFiltration.dist_sq_and_norm_sq_sub_le_of_bounded hx.has_bounded_filtration_support hy.has_bounded_filtration_support).1
  simp only [ValuedFiltration.integral_abs_slope_sub_eq_twice_rel mean, int, one_mul, mul_one] at key
  rw [IntegralNodeDegreeEstimates.sum_ioc_eq_reverse_range E.totalWindowRadius fun a ↦ rel (x.step a) (y.step a), ← mul_assoc,
    show (2 : ℝ) * E.totalWindowRadius * 2 = 4 * E.totalWindowRadius by ring] at key
  exact key.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ rel_le_valuation_distance _ _) (by positivity))

open Real in
theorem fiber_step_budget_le_node_budget {C₀ C} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) p :
    2 * (2 * E.totalWindowRadius * exists_level_extension_gadget d E C₀ p) ≤ d.nodeDegreeReductionBudget C E p := by
  have hS : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ ↦ d.filtration_degree_nonneg (E.fin v)
  have hh := projective_height_nonneg p
  have hR : 0 ≤ (E.totalWindowRadius : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ log (2 * E.H * (E.totalWindowRadius + 1)) := by exact_mod_cast log_natCast_nonneg _
  have hLargeIndexEstimate : log (2 * E.H * E.totalWindowRadius) ≤ log (2 * E.H * (E.totalWindowRadius + 1)) := by
    rcases (Nat.zero_le (2 * E.H * E.totalWindowRadius)).eq_or_lt with h | h
    · rw [show (2 * E.H * E.totalWindowRadius : ℝ) = 0 by exact_mod_cast h.symm, log_zero]; exact hL
    · exact log_le_log (by exact_mod_cast h) (by gcongr; linarith)
  simp only [exists_level_extension_gadget, baseTower, ShuktaDegree.nodeDegreeReductionBudget]
  nlinarith [mul_le_mul_of_nonneg_left hLargeIndexEstimate (by positivity : 0 ≤ C₀ * E.totalWindowRadius ^ 3 * (2 * E.totalWindowRadius + 1)),
    mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 2)) hL, mul_nonneg (pow_nonneg hR 3) hL,
    mul_nonneg hR hS, mul_nonneg (pow_nonneg hR 4) hh, mul_nonneg (pow_nonneg hR 3) hh,
    mul_nonneg (pow_nonneg hR 2) hS, mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 4)) hL,
    mul_nonneg (pow_nonneg hR 4) hL, mul_nonneg hR hh, mul_nonneg (pow_nonneg hR 2) hh,
    mul_nonneg (pow_nonneg hR 2) hL, mul_nonneg hR hL, mul_nonneg h₀ hL]

open Finset in
/-- The fiber degree and aggregate reduction errors obey the same budget, with the local errors controlling squared filtration distances. -/
theorem node_degree_and_reduction_le_budget {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (restrictedIdentityWeight : d.HasNodeDegreeAndReductionBounds C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.divisorFiltration.evaluationFiber (intPairToRatPair p)) ≤ d.nodeDegreeReductionBudget C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.nodeDegreeReductionBudget C E p) ∧
      ∀ P (E' : DivisorFiltrationData (A.res P).M k), E.IsNodeFamilyReduction P E' →
        dist (A.reduceFiltration P (E.divisorFiltration.evaluationFiber (intPairToRatPair p))) (E'.divisorFiltration.evaluationFiber (p.1, p.2)) ^ 2 ≤ 4 * E.totalWindowRadius * err P := by
  let ε (j : ℕ) := if h : j < 2 * E.totalWindowRadius then (exists_fiber_step_reduction_budget d E restrictedIdentityWeight hp h).choose else 0
  have tr : ∀ j ∈ range (2 * E.totalWindowRadius), HasAdelicReductionBudget d ((E.divisorFiltration.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j))
      (fun P (E' : NodeFamilyReduction E P) ↦ (E'.1.divisorFiltration.evaluationFiber (p.1, p.2)).step (E.totalWindowRadius - j)) (ε j) (exists_level_extension_gadget d E C₀ p) :=
    fun j hj ↦ by
      rw [mem_range] at hj; simpa [ε, hj] using (exists_fiber_step_reduction_budget d E restrictedIdentityWeight hp hj).choose_spec
  have total := fiber_step_budget_le_node_budget d E h₀ hC p
  have count : ∑ _j ∈ range (2 * E.totalWindowRadius), exists_level_extension_gadget d E C₀ p = 2 * E.totalWindowRadius * exists_level_extension_gadget d E C₀ p := by simp
  have hD :=
    fiber_degree_eq_sum_step_degrees d E hp ▸ count ▸ sum_le_sum fun j hj ↦ (tr j hj).neg_deg_le_reduction_budget
  have hReducedDegreeNeZero : 0 ≤ d.D (E.divisorFiltration.evaluationFiber (intPairToRatPair p)) := d.filtration_degree_nonneg (generated_output_of_nonzero_parameter _ E.fin (cast_coprime_pair_ne_zero ℚ hp))
  refine ⟨by linarith, fun P ↦ 2 * ∑ j ∈ range (2 * E.totalWindowRadius), ε j P,
    fun P ↦ mul_nonneg zero_le_two (sum_nonneg fun j hj ↦ (tr j hj).nonneg P), fun s ↦ ?_,
    fun P E' hPointwiseCompatibility ↦ (truncation_error_le E hp ⟨E', hPointwiseCompatibility⟩).trans ?_⟩
  · calc _ = 2 * ∑ j ∈ range (2 * E.totalWindowRadius), ∑ P ∈ s, ε j P * Real.log P := by
          simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
      _ ≤ _ := by linarith [(sum_le_sum fun j hj ↦ (tr j hj).comparison_bound_of_compatibility s).trans_eq count]
  · simp only [mul_sum]
    exact sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left ((tr j hj).tendsto_of_approximation P ⟨E', hPointwiseCompatibility⟩) (by positivity)

end NodeReductionEstimates
end Shukta
end
end
end
