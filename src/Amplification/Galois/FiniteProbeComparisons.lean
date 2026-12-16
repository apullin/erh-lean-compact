module

public import Amplification.Galois.ThetaWitnesses
public import NumberFieldTransfer.Filtrations.RationalBoxApproximation
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Lifts.ShiftedStepProfiles
public import Amplification.Galois.StepTruncationTransfer
public import Amplification.Galois.ProjectivePairLowerBound
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import Amplification.Lifts.CenteredComparisons
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Profiles.FiberFieldExpansion
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import ShuktaDegree.AdelicConstruction
public import Amplification.Windows.InterpolationScales
public import Shukta.AnalyticPrerequisites

/-! Uses finite probes and projective scale bounds to control local point families and transfer prime-weighted convolution errors to global distance bounds. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field
open DigitProbabilityLemmas DigitProbability

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L) {sc : DigitApproximationScales}

theorem ShuktaAnalyticData.HasApproximateProjectivePair.projective_comparison_error_le {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a}
    (J : w.HasApproximateProjectivePair sc β q a) {X} (hX : IsLocallyUniform X) (B : DigitBlock) :
    sc.ω.HasSmallExceptionalPrimeWeight sc.e fun P ↦ dist (w.reducedSubspaceHom P (J.Y X)) (w.reducedSubspaceHom P (B.negateInput w.W)) ≤
      sc.e + √((radialNorm (J.Y X) + sc.e) ^ 2 + radialNorm (B.negateInput w.W) ^ 2 + 2 * logTotalValuation sc.n a) := by
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ (J.names X hX) le_rfl fun P hP hQ ↦ ?_
  have hSp := J.prime_support_in_coordinates hP
  obtain ⟨E, hE⟩ := J.exists_approx_residue_pattern w hX P hP
  let c : (w.A.res P).M.F := w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E
  have hd : dist (w.reducedSubspaceHom P (J.Y X)) c ≤ sc.e := hQ E (hE.mono (by linarith [sc.mismatch_tolerance_pos]))
  have hc : radialNorm c ≤ radialNorm (J.Y X) + sc.e :=
    ((dist_triangle_left c 0 _).trans (add_le_add hd (w.reduced_subspace_hom_mean_norm hSp (J.Y X)).2.le)).trans_eq (add_comm _ _)
  have hr : w.reducedSubspaceHom P (B.negateInput w.W) = B.negateInput (w.A.res P) := by
    unfold DigitBlock.negateInput
    rw [w.reduced_subspace_hom_renaming hSp, w.reduced_subspace_hom_support_compl hSp]
  have hn := (w.reduced_subspace_hom_mean_norm hSp (B.negateInput w.W)).2
  rw [hr] at hn ⊢
  have hp : -logTotalValuation sc.n a ≤ conePairing c (B.negateInput (w.A.res P)) := by
    rw [← log_modulus_bound_of_projective_cutoff w.explicit_digit_interval_criteria P J.prefixAggregate.1 J.supp (sc.has_bounded_filtration_support P hP).1]
    exact w.toRationalShuktaData.exists_projective_comparison_of_profile P (sc.ω.seven_le_supported_prime P hP) J.prefixAggregate hE.unitIntervalMeasure B
  refine (dist_triangle _ c _).trans (add_le_add hd (Real.le_sqrt_of_sq_le ?_))
  rw [dist_sq_eq_norm_sq_sub_pairing, hn]
  nlinarith only [hp, pow_le_pow_left₀ (radial_norm_nonneg c) hc 2]

open Real in
/-- Transfer the reduced distance bound with the same cutoff for both comparisons. -/
private theorem projective_pairing_of_reduced_dist {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) {X} (hX : IsLocallyUniform X)
    {z : w.W.M.F} {V r : ℝ} (hV : 0 ≤ V)
    (hz : w.HasNearbyRationalFiltration z (10 * sc.T ^ 2 / sc.e) (w.fieldConstant * (sc.T + 1)) sc.e)
    (hm : sc.ω.HasSmallExceptionalPrimeWeight sc.e fun P ↦
      dist (w.reducedSubspaceHom P (J.Y X)) (w.reducedSubspaceHom P z) ≤
        sc.e + √((radialNorm (J.Y X) + sc.e) ^ 2 + radialNorm z ^ 2 + 2 * V))
    (hr : (radialNorm (J.Y X) + sc.e) ^ 2 + radialNorm z ^ 2 + 2 * V ≤ r ^ 2) (hr0 : 0 ≤ r) :
    -V - (radialNorm (J.Y X) + 14 * r + 99 * sc.e) * sc.e ≤ conePairing (J.Y X) z := by
  have he := sc.entropy_drop_pos
  have he1 := sc.errorParam_le_one_div_hundred
  have ht := sc.hundred_le_scale
  have hg := sc.scale_le_size_bound
  have ht0 : 0 < sc.T := by linarith
  have hg0 : 0 < sc.G := by linarith
  let R := 10 * sc.T ^ 2 / sc.e
  let S := sc.G + R + 2
  let K := sc.e ^ 2 / (8 * S)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hS : 0 < S := by dsimp [S]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
  have hdc := w.card_basis_index_le_field_constant
  have hbudget := ProjectivePairScaleBounds.projective_budget_le_of_cutoff_bounds (S := S) (K := K)
    ht hg he sc.error_le_scale_bound sc.weight_normalizer_ge_error_ratio hR le_rfl ht0.le le_rfl
    (hd.trans hdc) hc hd (hdc.trans hc) rfl rfl
  let s := √((radialNorm (J.Y X) + sc.e) ^ 2 + radialNorm z ^ 2 + 2 * V)
  have hs : s ≤ r := (sqrt_le_left hr0).2 hr
  have hs2 : s ^ 2 = (radialNorm (J.Y X) + sc.e) ^ 2 + radialNorm z ^ 2 + 2 * V :=
    sq_sqrt (by positivity)
  have key := w.exists_approximate_projective_pair (J.approx X hX) hz he
    (by dsimp [S]; linarith) (show R + 2 * sc.e ≤ S by dsimp [S]; linarith)
    hK sc.ω J.prime_support_in_coordinates hm (by linarith)
  have hcancel : √(8 * S * K) = sc.e := by
    rw [show 8 * S * K = sc.e ^ 2 by dsimp [K]; field_simp, sqrt_sq he.le]
  rw [hcancel] at key
  change (_ - (sc.e + s + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2) / 2 ≤ _ at key
  nlinarith only [key, hs2, mul_le_mul_of_nonneg_right hs he.le, sq_nonneg sc.e]

/-- The approximate projective pair controls the distance for the convolved partition filtration. -/
theorem ShuktaAnalyticData.HasApproximateProjectivePair.projective_dist_le_for_partition_box {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) {X} (hX : IsLocallyUniform X) :
    |conePairing (J.Y X) (kernelPartitionFiltration w.W X) - logTotalValuation sc.n a| ≤ 100 * sc.e * sc.T := J.pairing_lower_bound_of_projective_pair w hc hX

open Real in
/-- The comparison with the partition convolution transfers the pairing estimate to the approximate projective pair. -/
theorem ShuktaAnalyticData.HasApproximateProjectivePair.pairing_bound_for_projective_box {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) {X} (hX : IsLocallyUniform X) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ conePairing (J.Y X) (kernelPartitionFiltration w.W Z) := by
  have ht := sc.hundred_le_scale
  have ht0 : 0 < sc.T := by linarith
  have he := sc.entropy_drop_pos
  have he1 := sc.errorParam_le_one_div_hundred
  have hs := sq_sqrt ht0.le
  have hs0 := sqrt_nonneg sc.T
  have hst : √sc.T ≤ sc.T := by nlinarith
  have hn := norm_sq_partitionFiltration (W := w.W) integerNodeProjectiveConv
  have hA := J.radial_norm_le_support_radius w hX
  have ha := radial_norm_nonneg (J.Y X)
  have hsq : (radialNorm (J.Y X) + sc.e) ^ 2 ≤ (3 * √sc.T) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hz := scaled_comparison_norm_le w integerNodeProjectiveConv (N := sc.T)
    (by linarith) he (by linarith) (by nlinarith)
  have hm := J.radial_norm_le_of_projective_pair w hX integerNodeProjectiveConv
  rw [← hn] at hm
  refine le_trans ?_ (projective_pairing_of_reduced_dist w J hc hX (V := 0) (r := 4 * √sc.T)
    le_rfl hz (by simpa only [mul_zero, add_zero] using hm) (by rw [hn]; nlinarith) (by positivity))
  have hloss : radialNorm (J.Y X) + 14 * (4 * √sc.T) + 99 * sc.e ≤ 100 * sc.T := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hloss he.le]

/-- The input norm and the entropy of the additional partition bound the squared comparison radius. -/
theorem ShuktaAnalyticData.HasApproximateProjectivePair.projective_radius_sq_le_of_entropy {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) (B : DigitBlock)
    (hB : radialNorm (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -logTotalValuation sc.n a - 100 * sc.e * sc.T ^ 2 ≤ conePairing (J.Y X) (B.negateInput w.W) := by
  have ht := sc.hundred_le_scale
  have ht0 : 0 < sc.T := by linarith
  have he := sc.entropy_drop_pos
  have he1 := sc.errorParam_le_one_div_hundred
  have hs := Real.sq_sqrt ht0.le
  have hs0 := Real.sqrt_nonneg sc.T
  have hst : √sc.T ≤ sc.T := by nlinarith
  have hB' : radialNorm (B.negateInput w.W) ^ 2 ≤ sc.T ^ 2 := by
    rwa [(opposite_box_norm_pairing_dist (DigitBlock.opposite_pairs (W := w.W) B)).1]
  have hz := dist_scaled_comparison_le_of_error w B (by linarith : 1 ≤ sc.T) he (by linarith)
    (le_of_sq_le_sq hB' ht0.le)
  have hA := J.radial_norm_le_support_radius w hX
  have ha := radial_norm_nonneg (J.Y X)
  have hsquare : (radialNorm (J.Y X) + sc.e) ^ 2 ≤ (3 * sc.T) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hV : 0 ≤ logTotalValuation sc.n a :=
    Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ hμ ↦
      div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  by_cases hV' : logTotalValuation sc.n a ≤ 2 * sc.T ^ 2
  · refine le_trans ?_ (projective_pairing_of_reduced_dist w J hc hX hV hz
      (J.projective_comparison_error_le w hX B) (r := 4 * sc.T)
      (by nlinarith only [hsquare, hB', hV', sq_nonneg sc.T]) (by positivity))
    have hLoss : radialNorm (J.Y X) + 14 * (4 * sc.T) + 99 * sc.e ≤ 100 * sc.T ^ 2 := by
      nlinarith only [hA, hst, he1, ht, sq_nonneg (sc.T - 100)]
    nlinarith only [mul_le_mul_of_nonneg_right hLoss he.le]
  · have hcs := (abs_le.mp (abs_cone_pairing_le_mul_norm (J.Y X) (B.negateInput w.W))).1
    have hprod := mul_le_mul (show radialNorm (J.Y X) ≤ 2 * sc.T by linarith)
      (le_of_sq_le_sq hB' ht0.le) (radial_norm_nonneg _) (by positivity)
    nlinarith only [hcs, hprod, not_le.mp hV', mul_nonneg he.le (sq_nonneg sc.T)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
@[expose] public section

open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

open Real IsBoundedGridFiltration in
/-- Round each probe, charge one degree error per box operation, then center the fold. -/
private theorem approximate_probe_list {σ : Type} (l : List σ) (p : σ → w.W.M.F) (R B e : σ → ℝ)
    {δ S : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : ∀ i ∈ l, 1 ≤ R i)
    (hS : (l.map fun i ↦ R i + 2).sum ≤ S) (hm : 2 * l.length * δ ≤ S)
    (hp : ∀ i ∈ l, w.HasNearbyRationalFiltration (p i) (R i) (B i) (e i)) :
    ∃ v : w.W.M.F,
      w.IsRat v (2 * S) ((l.map B).sum + (↑(l.length - 1) : ℝ) * (w.fieldConstant * S * log (2 * S / δ))) ∧
      dist v ((l.map p).foldr (· ⊞₂ ·) 0) ≤ (l.map e).sum + 4 * l.length * δ ∧
      ∀ ν : w.PrimeLocalPointFamily, w.localPointAdjustedFiltrationDegree ν v ≤
        (l.map fun i ↦ B i - digitBoxSum ν (p i)).sum + (↑(l.length - 1) : ℝ) * (w.fieldConstant * S * log (2 * S / δ)) +
        ((l.map e).sum + 4 * l.length * δ) * w.weightedLocalPointDistance ν := by
  let K := w.fieldConstant * S * log (2 * S / δ)
  let r (l : List σ) := (l.map fun i ↦ R i + 2).sum
  let err (l : List σ) := (l.map e).sum + 2 * l.length * δ
  have hr0 (l : List σ) (hR : ∀ i ∈ l, 1 ≤ R i) : 0 ≤ r l :=
    List.sum_nonneg (by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      linarith [hR i hi])
  have key (l : List σ) (hR : ∀ i ∈ l, 1 ≤ R i) (hS : r l ≤ S)
      (hp : ∀ i ∈ l, w.HasNearbyRationalFiltration (p i) (R i) (B i) (e i)) :
      ∃ y : w.W.M.F, w.IsFinitelyGeneratedFiltration y ∧ IsBoundedGridFiltration y δ (r l) ∧
        |y.slopeMoment| ≤ 2 * l.length * δ ∧ dist y ((l.map p).foldr (· ⊞₂ ·) 0) ≤ err l ∧
        ∀ ν : w.PrimeLocalPointFamily, w.localPointAdjustedFiltrationDegree ν y ≤
          (l.map fun i ↦ B i - digitBoxSum ν (p i)).sum + (↑(l.length - 1) : ℝ) * K + err l * w.weightedLocalPointDistance ν := by
    induction l with
    | nil =>
      exact ⟨0, Ext.IsRat.inducedConstruction.fin, zero_bounded_grid_filtration hδ, by simp [ValuedFiltration.slope_moment_zero],
        by simp [err], fun ν ↦ by simp [err, finite_support_bound_of_reindexing]⟩
    | cons i l ih =>
      have hi : i ∈ i :: l := List.mem_cons_self
      have hiR := hR i hi
      have hlR j hj := hR j (List.mem_cons_of_mem i hj)
      have hrL := hr0 l hlR
      change R i + 2 + r l ≤ S at hS
      obtain ⟨a, ha, hgrid, hdeg, hd, hmean⟩ := exists_supported_vector_of_rank_bound w (hp i hi) hδ hδ1
      have hlocal (ν : w.PrimeLocalPointFamily) : w.localPointAdjustedFiltrationDegree ν a ≤
          B i - digitBoxSum ν (p i) + (e i + 2 * δ) * w.weightedLocalPointDistance ν := by
        rw [sum_rank_error_le_of_reindexing]
        linarith only [hdeg, (abs_le.mp (rank_bound_of_equivariant_arrow ν a (p i))).1,
          mul_le_mul_of_nonneg_right hd (filtration_bound_of_equivariant_arrow ν)]
      by_cases hn : l = []
      · subst l
        refine ⟨a, ha, by simpa [r] using hgrid, by simpa using hmean, ?_, ?_⟩
        · simpa [err] using hd
        · intro ν
          simpa [err] using hlocal ν
      obtain ⟨b, hb, hbgrid, hbmean, hbdist, hbdeg⟩ :=
        ih hlR (by linarith) (fun j hj ↦ hp j (List.mem_cons_of_mem i hj))
      have hr' : r (i :: l) = R i + 2 + r l := rfl
      have herr : err (i :: l) = e i + 2 * δ + err l := by
        simp [err, List.length_cons]
        ring
      refine ⟨a ⊞₂ b, w.pairing_add_inner_le_pairing_box ha hb, ?_, ?_, ?_, fun ν ↦ ?_⟩
      · rw [hr']
        exact box hδ hgrid hbgrid
      · rw [ValuedFiltration.slope_moment_box_add]
        refine (abs_add_le ..).trans ?_
        push_cast [List.length_cons]
        linarith
      · simp only [List.map_cons, List.foldr_cons]
        rw [herr]
        exact (dist_box_le_sum_dist _ _ _ _).trans (add_le_add hd hbdist)
      · have hh := w.uniform_field_degree_estimates.box a b δ S hδ (by linarith) ha hb
          (mono' hgrid (by linarith)) (mono' hbgrid (by linarith)) ν ∅ (by simp)
        simp only [Finset.sum_empty, add_zero] at hh
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel, herr]
        rw [Nat.cast_sub (List.length_pos_iff.2 hn), Nat.cast_one] at *
        nlinarith only [hh, hbdeg ν, hlocal ν]
  obtain ⟨y, hy, hgrid, hmean, hd, hdeg⟩ := key l hR hS hp
  have hzero := hdeg (RationalFiltrationReduction.baseLocalPointFamily w)
  simp [RationalFiltrationReduction.baseLocalPointFamily, digitBoxSum, NumberFieldLocalShuktaData.weightedLocalPointDistance,
    sum_rank_error_le_of_reindexing] at hzero
  refine ⟨y.centerBySlopeMoment, (Ext.IsRat.centerBySlopeMoment hy ⟨hgrid.2.1, hgrid.2.2⟩).mono (by linarith) hzero, ?_, fun ν ↦ ?_⟩
  · refine (dist_triangle _ y _).trans ?_
    rw [uniform_rank_bound_of_finite_probes]
    dsimp [err] at hd
    linarith only [hd, hmean]
  · rw [local_probe_sum_le_of_finite_support]
    change _ ≤ _ + _ * K + _ * _
    have he := mul_le_mul_of_nonneg_right (show err l ≤ (l.map e).sum + 4 * l.length * δ by
      dsimp [err]
      nlinarith [show (0 : ℝ) ≤ l.length by positivity]) (filtration_bound_of_equivariant_arrow ν)
    linarith only [hdeg ν, he]

open Finset Real in
/-- The individual probe estimates imply the summed bound for each local point family. -/
theorem local_point_sum_le_of_probe_bounds {σ} s {N : ℕ} (hs : s.card ≤ N) (p : σ → w.W.M.F)
    (hp0 : ∀ i ∈ s, (p i).slopeMoment = 0) {R δ S E : ℝ} (B e : σ → ℝ) (hp : ∀ i ∈ s, w.HasNearbyRationalFiltration (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) (hE : E = ∑ i ∈ s, e i + 4 * N * δ) :
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (∑ i ∈ s, B i + N * w.fieldConstant * S * log (2 * S / δ)) ∧
      dist v (finsetBoxFold s p) ≤ E ∧ ∀ ν : w.PrimeLocalPointFamily,
        w.localPointAdjustedFiltrationDegree ν v ≤ ∑ i ∈ s, (B i - digitBoxSum ν (p i)) + N * w.fieldConstant * S * log (2 * S / δ) +
          E * w.weightedLocalPointDistance ν := by
  have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hK : 0 ≤ w.fieldConstant * S * log (2 * S / δ) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [hS, h0]
    · have hN : (1 : ℝ) ≤ N := by exact_mod_cast hpos
      have hl : 0 ≤ log (2 * S / δ) := log_nonneg (by rw [le_div_iff₀ hδ, hS]; nlinarith)
      exact mul_nonneg (mul_nonneg (by linarith [w.uniform_field_degree_estimates.hundred]) hS0) hl
  obtain ⟨v, hv, hd, hl⟩ := approximate_probe_list w s.toList p (fun _ ↦ R) B e (S := S) hδ hδ1
    (fun _ _ ↦ hR) (by rw [sum_map_toList, sum_const, nsmul_eq_mul, hS]; exact mul_le_mul_of_nonneg_right hcard (by linarith))
    (by rw [length_toList, hS]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ s.card by positivity) (show 0 ≤ 1 - δ by linarith)])
    (fun i hi ↦ hp i (mem_toList.1 hi))
  simp only [sum_map_toList, length_toList] at hv hd hl
  have hcost := mul_le_mul_of_nonneg_right (show (↑(s.card - 1) : ℝ) ≤ N by exact_mod_cast (Nat.sub_le ..).trans hs) hK
  have herr : ∑ i ∈ s, e i + 4 * s.card * δ ≤ E := by
    rw [hE]
    nlinarith [mul_le_mul_of_nonneg_right hcard hδ.le]
  refine ⟨v, hv.mono le_rfl (by nlinarith only [hcost]), hd.trans herr, fun ν ↦ ?_⟩
  nlinarith only [hl ν, hcost, mul_le_mul_of_nonneg_right herr (filtration_bound_of_equivariant_arrow ν)]

open Real IsBoundedGridFiltration in
/-- A finite set of probes gives filtration control and a summed estimate for prime local point families. -/
theorem exists_finite_probe_bound {w₁ p : w.W.M.F} {R₁ B₁ R B e δ S E : ℝ} (h₁ : w.IsRat w₁ R₁ B₁) (hp0 : p.slopeMoment = 0)
    (hp : w.HasNearbyRationalFiltration p R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR₁ : 1 ≤ R₁) (hR : 1 ≤ R) (hS : S = R₁ + R + 4)
    (hE : E = e + 8 * δ) :
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (B₁ + B + w.fieldConstant * S * log (2 * S / δ)) ∧ dist v (w₁ ⊞₂ p) ≤ E ∧
      ∀ ν : w.PrimeLocalPointFamily,
        w.localPointAdjustedFiltrationDegree ν v ≤ w.localPointAdjustedFiltrationDegree ν w₁ + B - digitBoxSum ν p + w.fieldConstant * S * log (2 * S / δ) + E * w.weightedLocalPointDistance ν := by
  let pts : Bool → w.W.M.F := fun i ↦ if i then p else w₁
  let radii : Bool → ℝ := fun i ↦ if i then R else R₁
  let degree : Bool → ℝ := fun i ↦ if i then B else w.numberFieldFiltrationDegree w₁
  let errors : Bool → ℝ := fun i ↦ if i then e else 0
  have hnear (i : Bool) : w.HasNearbyRationalFiltration (pts i) (radii i) (degree i) (errors i) := by
    cases i
    · exact ⟨w₁, ⟨h₁.fin, h₁.mean, h₁.range, le_rfl⟩, by simp [pts, errors]⟩
    · exact hp
  obtain ⟨v, hv, hd, hl⟩ := approximate_probe_list w [false, true] pts radii degree errors (S := S) hδ hδ1
    (fun i _ ↦ by cases i <;> assumption)
    (by simp [radii]; linarith) (by simp; linarith) (fun i _ ↦ hnear i)
  simp [degree] at hv
  simp [pts, errors] at hd
  refine ⟨v, hv.mono le_rfl (by linarith [h₁.ht]), hd.trans (by rw [hE]; linarith), fun ν ↦ ?_⟩
  have hh := hl ν
  simp [pts, degree, errors, sum_rank_error_le_of_reindexing] at hh ⊢
  rw [hE]
  linarith only [hh]

noncomputable section

/-- Bounds the reduced-subspace box-convolution defect of two filtrations using nearby approximations. -/
theorem ShuktaAnalyticData.reducedSubspaceHom_box_defect_le (P : Nat.Primes) {x f y z : w.W.M.F} {a b c} (hy : dist y x ≤ a)
    (hz : dist z f ≤ b) (hd : dist (w.reducedSubspaceHom P (y ⊞₂ z)) (w.reducedSubspaceHom P y ⊞₂ w.reducedSubspaceHom P z) ≤ c) :
    dist (w.reducedSubspaceHom P (x ⊞₂ f)) (w.reducedSubspaceHom P x ⊞₂ w.reducedSubspaceHom P f) ≤ 2 * (a + b) + c := by
  let r := w.reducedSubspaceHom P
  have h₁ : dist (r (y ⊞₂ z)) (r (x ⊞₂ f)) ≤ a + b :=
    (w.dist_reduced_subspace_hom_le_dist P _ _).trans
      ((dist_box_le_sum_dist y z x f).trans (add_le_add hy hz))
  have h₂ : dist (r y ⊞₂ r z) (r x ⊞₂ r f) ≤ a + b :=
    (dist_box_le_sum_dist _ _ _ _).trans
      (add_le_add ((w.dist_reduced_subspace_hom_le_dist P _ _).trans hy)
        ((w.dist_reduced_subspace_hom_le_dist P _ _).trans hz))
  rw [dist_comm] at h₁
  exact (dist_triangle4 (r (x ⊞₂ f)) (r (y ⊞₂ z)) (r y ⊞₂ r z) (r x ⊞₂ r f)).trans
    (by dsimp [r] at *; linarith only [h₁, h₂, hd])

open Real PrimeWeightDistribution in
/-- Transfers a prime-weighted distance bound between reduced box convolutions to a global box-convolution distance bound. -/
theorem ShuktaAnalyticData.dist_box_le_of_prime_weight_dist_box (sc : DigitApproximationScales) (hω : w.HasFiniteSupportBound sc.ω) (hc : w.fieldConstant ≤ sc.T) {x x' f : w.W.M.F}
    {logGrowthCutoff firstWeightBound stabilityMargin : ℝ} (hx : w.HasNearbyRationalFiltration x sc.G sc.G sc.e) (hx' : w.HasNearbyRationalFiltration x' sc.G sc.G sc.e) (hNonnegOrNonzero : f.slopeMoment = 0)
    (hf : w.HasNearbyRationalFiltration f logGrowthCutoff firstWeightBound sc.e) (hOneLeRf : 1 ≤ logGrowthCutoff) (hLogGrowthCutoffLe : logGrowthCutoff ≤ 10 * (sc.G / sc.e)) (hBfNonneg : 0 ≤ firstWeightBound)
    (hBf : firstWeightBound ≤ 3000 * w.fieldConstant * sc.G)
    (h : sc.ω.HasSmallExceptionalPrimeWeight (1 / 2) fun P ↦
      dist (w.reducedSubspaceHom P x ⊞₂ w.reducedSubspaceHom P f) (w.reducedSubspaceHom P x' ⊞₂ w.reducedSubspaceHom P f) ≤ stabilityMargin) :
    dist (x ⊞₂ f) (x' ⊞₂ f) ≤ stabilityMargin + 20 * sc.e := by
  have he := sc.entropy_drop_pos
  have he1 := sc.errorParam_le_one_div_hundred
  have hTG := sc.scale_le_size_bound
  have hG : 100 ≤ sc.G := sc.hundred_le_scale.trans hTG
  set t := sc.G / sc.e with ht_def
  have htG : t * sc.e = sc.G := div_mul_cancel₀ _ he.ne'
  have ht : 10 ^ 4 ≤ t := by rw [ht_def, le_div_iff₀ he]; linarith
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hGt : sc.G ≤ t := by rw [← htG]; exact mul_le_of_le_one_right ht0.le (by linarith)
  have hft : w.fieldConstant ≤ t := hc.trans (hTG.trans hGt)
  have hd := w.card_basis_index_le_field_constant
  have hc0 := (show (0 : ℝ) ≤ Fintype.card w.D by positivity).trans hd
  have hRt : logGrowthCutoff ≤ 10 * t := hLogGrowthCutoffLe
  let δ := sc.e / 100
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  let S := 25 * t
  have hS : 0 < S := by dsimp [S]; positivity
  let K := δ ^ 2 / (8 * S)
  have hK : 0 < K := by dsimp [K]; positivity
  have hSK : 8 * S * K = δ ^ 2 := by dsimp [K]; field_simp
  have hKt : 1 ≤ K * t ^ 4 := by
    have hEq : K * t ^ 4 = sc.G ^ 2 * t / 2000000 := by
      dsimp [K, δ, S]
      rw [← htG]
      field_simp
      ring
    rw [hEq, le_div_iff₀ (by norm_num)]
    have hG2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 100 by norm_num) hG 2
    nlinarith only [mul_le_mul hG2 ht (by norm_num) (by positivity)]
  have hratio : 2 * S / δ ≤ 5000 * t ^ 2 := by
    rw [div_le_iff₀ hδ]
    dsimp [δ, S]
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ t * sc.e by linarith) ht0.le]
  have hpow (n : ℕ) (hn : n ≤ 4) : t ^ n ≤ t ^ 4 := pow_le_pow_right₀ ht1 hn
  have hB : sc.G + firstWeightBound ≤ 4000 * t ^ 4 := by
    have hfB := mul_le_mul hft hGt (by linarith) ht0.le
    nlinarith only [hfB, hBf, hGt, hpow 1 (by decide), hpow 2 (by decide), pow_one t, ht0]
  have hden : t ^ 16 ≤ K * sc.ω.Λ := by
    have h₁ := mul_le_mul_of_nonneg_right hKt (pow_nonneg ht0.le 16)
    have h₂ : K * t ^ 20 ≤ K * sc.ω.Λ := mul_le_mul_of_nonneg_left sc.weight_normalizer_ge_error_ratio hK.le
    nlinarith only [h₁, h₂]
  have hpow11 : (10 : ℝ) ^ 8 ≤ t ^ 11 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 11)
  have hbudget {B : ℝ} (hB : B ≤ 10 ^ 6 * t ^ 4) :
      (Fintype.card w.D : ℝ) * (B + w.fieldConstant * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    have hprod : w.fieldConstant * S * (2 * S / δ) ≤ t * S * (5000 * t ^ 2) := by gcongr
    have hinner : B + w.fieldConstant * S * (2 * S / δ) ≤ 10 ^ 7 * t ^ 4 := by
      dsimp [S] at hprod
      nlinarith only [hB, hprod, pow_nonneg ht0.le 4]
    rw [div_le_iff₀ ((pow_pos ht0 16).trans_le hden)]
    nlinarith only [mul_le_mul_of_nonneg_left hinner (show (0 : ℝ) ≤ Fintype.card w.D by positivity),
      mul_le_mul_of_nonneg_right (hd.trans hft) (show 0 ≤ (10 : ℝ) ^ 7 * t ^ 4 by positivity),
      hden, mul_le_mul_of_nonneg_right hpow11 (pow_nonneg ht0.le 5)]
  have hdef {y : w.W.M.F} (hy : w.HasNearbyRationalFiltration y sc.G sc.G sc.e) :
      sc.ω.HasSmallExceptionalPrimeWeight (1 / 10) fun P ↦
        dist (w.reducedSubspaceHom P (y ⊞₂ f)) (w.reducedSubspaceHom P y ⊞₂ w.reducedSubspaceHom P f) ≤ 4 * sc.e + 9 * δ := by
    obtain ⟨a, b, ha, hb, -, -, -, hred⟩ := w.exists_nearby_pair_with_good_reductions hy hf hδ
      (show sc.G + 2 * δ ≤ S by dsimp [S]; linarith)
      (show logGrowthCutoff + 2 * δ ≤ S by dsimp [S]; linarith)
    refine HasSmallExceptionalPrimeWeight.mono _ (hred sc.ω hω K hK)
      (hbudget (by nlinarith only [hB, pow_nonneg ht0.le 4])) ?_
    rintro P - ⟨hP, -⟩
    rw [hSK] at hP
    linarith only [w.reducedSubspaceHom_box_defect_le P ha hb (le_of_sq_le_sq hP hδ.le)]
  have hred : sc.ω.HasSmallExceptionalPrimeWeight (7 / 10) fun P ↦
      dist (w.reducedSubspaceHom P (x ⊞₂ f)) (w.reducedSubspaceHom P (x' ⊞₂ f)) ≤ stabilityMargin + 8 * sc.e + 18 * δ := by
    refine HasSmallExceptionalPrimeWeight.mono _
      (HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison _
        (HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison _ (hdef hx) h) (hdef hx'))
      (by norm_num) ?_
    rintro P - ⟨⟨h₁, h₂⟩, h₃⟩
    rw [dist_comm] at h₃
    let r := w.reducedSubspaceHom P
    exact (dist_triangle4 (r (x ⊞₂ f)) (r x ⊞₂ r f) (r x' ⊞₂ r f) (r (x' ⊞₂ f))).trans
      (by dsimp [r]; linarith only [h₁, h₂, h₃])
  let A := sc.G + logGrowthCutoff + 4
  let C := sc.G + firstWeightBound + w.fieldConstant * A * log (2 * A / δ)
  have hA0 : 0 < A := by dsimp [A]; linarith
  have hAS : 2 * A + 2 * δ ≤ S := by dsimp [A, S]; linarith
  have hAt : A ≤ S := by linarith
  have hrat {y : w.W.M.F} (hy : w.HasNearbyRationalFiltration y sc.G sc.G sc.e) :
      w.HasNearbyRationalFiltration (y ⊞₂ f) (2 * A) C (2 * sc.e + 8 * δ) := by
    obtain ⟨a, ha, had⟩ := hy
    obtain ⟨v, hv, hdist, -⟩ := exists_finite_probe_bound w ha hNonnegOrNonzero hf hδ hδ1
      (by linarith) hOneLeRf rfl rfl
    refine ⟨v, hv, (dist_triangle _ (a ⊞₂ f) _).trans ?_⟩
    have hb := dist_box_le_sum_dist a f y f
    rw [dist_self] at hb
    linarith only [had, hdist, hb]
  have hlog0 : 0 ≤ log (2 * A / δ) := log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hlog : log (2 * A / δ) ≤ 5000 * t ^ 2 :=
    (log_le_self (by positivity)).trans ((show 2 * A / δ ≤ 2 * S / δ by gcongr).trans hratio)
  have hC : C + C ≤ 10 ^ 6 * t ^ 4 := by
    have hprod : w.fieldConstant * A * log (2 * A / δ) ≤ t * S * (5000 * t ^ 2) := by gcongr
    dsimp [S] at hprod
    dsimp [C]
    nlinarith only [hB, hprod, pow_nonneg ht0.le 4]
  have key := w.dist_le_of_most_reductions_close (hrat hx) (hrat hx') hδ hAS hAS hK sc.ω hω hred
    (by linarith [hbudget hC])
  rw [hSK, sqrt_sq hδ.le] at key
  dsimp [δ] at key
  linarith only [key, he]

open Fintype Nat ShuktaAnalyticData DigitProbability in
/-- Constructs a uniform ZMod (P^n) variable independent of Z approximating both X and its shifted modular coordinates. -/
theorem exists_mod_prime_pow_shift_approx (w : ShuktaAnalyticData L) {q : ℕ} [NeZero q] {β : L ≃ₐ[ℚ] L} {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X)
    {Δ} {Z : DigitSampleSpace → Δ} (hXZ : Indep X Z) (idxType : Δ → 𝓞 L) {b : ℝ}
    (hκ : ∀ c, (card w.D : ℝ) * (basisCoeffMaxAbs (w.binaryFormBasisPolynomial β) (idxType c) : ℝ) ≤ b) {P : Primes} (hP : P ∈ w.CoordinateSubspace)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E : DigitSampleSpace → ZMod ((P : ℕ) ^ n), IsLocallyUniform E ∧ Indep E Z ∧
      uniformEventProb (fun o ↦ E o ≠ w.readIndexedCoordinate P n (w.liftBasisVariable β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      uniformEventProb (fun o ↦ E o + w.readIndexedCoordinate P n (idxType (Z o)) ≠ w.readIndexedCoordinate P n (w.liftBasisVariable β (w.translateBasisVariable β X (idxType ∘ Z)) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + b / q := by
  obtain ⟨E₀, h₀⟩ := exists_approx_uniform_reduction w hP (n := n) (β := β) hX
  obtain ⟨E, hU, hI, hd⟩ := DigitFiltrationStabilizerProjection.exists_uniform_coupling_indep_of_pair
    (V := fun o ↦ w.readIndexedCoordinate P n (w.liftBasisVariable β X o)) hXZ
    (fun o o' h ↦ by simp only [liftBasisVariable, h]) h₀.1
  have hE := hd.trans h₀.2
  refine ⟨E, hU, indep_of_left_factor hI (fun _ _ h ↦ congrArg Prod.fst h), hE, ?_⟩
  obtain ⟨o₀⟩ : Nonempty DigitSampleSpace := inferInstance
  have hc : (0 : ℝ) < card w.D := Nat.cast_pos.2 w.card_basis_index_pos
  have hb := le_trans (by positivity) (hκ (Z o₀))
  have hB : ∀ o, basisCoeffMaxAbs (w.binaryFormBasisPolynomial β) ((idxType ∘ Z) o) ≤ ⌊b / card w.D⌋₊ := fun o ↦
    le_floor (by rw [le_div_iff₀ hc, mul_comm]; exact hκ (Z o))
  have hfloor : (card w.D : ℝ) * (⌊b / card w.D⌋₊ : ℕ) ≤ b :=
    (mul_le_mul_of_nonneg_left (floor_le (div_nonneg hb hc.le)) hc.le).trans_eq (by field_simp)
  have hw := prob_lift_translate_ne_add_le (w.binaryFormBasisPolynomial β) hX (t := idxType ∘ Z)
    (indep_of_right_factor (Y := idxType ∘ Z) hXZ (fun _ _ h ↦ congrArg idxType h)) hB
  refine DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered hE
    (hw.trans (div_le_div_of_nonneg_right hfloor (cast_nonneg q))) fun o hB' hC hA ↦ hA ?_
  push Not at hB' hC
  simp only [liftBasisVariable, translateBasisVariable, Function.comp_apply] at hB' hC ⊢
  rw [hC, hB']
  simp only [w.prime_power_residue_eq_tower_hom hP, map_add]

end
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
