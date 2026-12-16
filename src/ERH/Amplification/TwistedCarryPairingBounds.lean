module

public import ERH.Amplification.ShiftedStepPairings
public import ERH.NumberFieldTransfer.DivisorResidueReduction
public import Shukta.DigitFiltration.ShearedFourierStepKernels
public import ERH.Amplification.PrimeWindowApproximation

/-! Bounds global convolution distances using finite projective probes and controls local pairings through uniform twisted carry couplings, mismatch probabilities, and quotient-box errors. -/

section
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
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone ModularCarryCoupling DigitProbabilityLemmas
section
variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem uniform_at {A : D → Type} [∀ j, Fintype (A j)] {E : DigitSampleSpace → ∀ j, A j}
    (hE : IsLocallyUniform E) (j : D) : IsLocallyUniform (fun o => E o j) :=
  (locally_uniform_pi_iff.1 hE).1 j

namespace ModularCarryProb

theorem prob_or {P Q : DigitSampleSpace → Prop} {a b : ℝ}
    (hp : uniformEventProb P ≤ a) (hq : uniformEventProb Q ≤ b) :
    uniformEventProb (fun o => P o ∨ Q o) ≤ a + b :=
  (measureReal_union_le _ _).trans (add_le_add hp hq)

/-- Shows no modular wrap-around occurs in z + u - s when u and z stay away from boundary intervals. -/
theorem zmod_add_sub_val_eq_add_sub_val {q intermModulus : ℕ} [NeZero q] [NeZero intermModulus] {z : ZMod q}
    {u : ZMod intermModulus} {s : ℤ} {B : ℕ} (hs : s.natAbs ≤ B) (h1 : B ≤ u.val) (h2 : u.val + B < intermModulus)
    (h3 : z.val + intermModulus < q) :
    ((z + ((u.val : ℤ) : ZMod q) - (s : ZMod q)).val : ℤ) = (z.val : ℤ) + ((u - (s : ZMod intermModulus)).val : ℤ) := by
  rw [show u - (s : ZMod intermModulus) = (((u.val : ℤ) - s : ℤ) : ZMod intermModulus) by simp,
    show z + ((u.val : ℤ) : ZMod q) - (s : ZMod q) = (((z.val : ℤ) + u.val - s : ℤ) : ZMod q) by simp,
    ZMod.val_intCast, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega), add_sub_assoc]

omit [DecidableEq D] in
private theorem prob_coords {A : DigitSampleSpace → Prop} {r : ℝ}
    (B : D → DigitSampleSpace → Prop) (h : ∀ j, uniformEventProb (B j) ≤ r)
    (f : ∀ ω, A ω → ∃ j, B j ω) : uniformEventProb A ≤ Fintype.card D * r :=
  (DigitProbability.uniform_event_prob_mono f).trans ((uniformEventProb_exists_le_sum B).trans
    ((Finset.sum_le_sum fun j _ => h j).trans (by simp)))

/-- Bounds the wrap-around mismatch probability when lifting a modular coordinate sum Z + U - t. -/
theorem prob_lift_add_sub_mismatch_le (b : Module.Basis D ℤ O) {q intermModulus : ℕ} [NeZero q] [NeZero intermModulus]
    {Z X : DigitSampleSpace → modularBasisCoordinates D q} {U : DigitSampleSpace → modularBasisCoordinates D intermModulus}
    {t : DigitSampleSpace → O} (hZ : IsLocallyUniform Z) (hU : IsLocallyUniform U)
    (hX : ∀ ω, X ω = Z ω + reduceBasisCoords b q (liftModularBasisVector b (U ω)) - reduceBasisCoords b q (t ω)) {B : ℕ}
    (hB : ∀ ω, basisCoeffMaxAbs b (t ω) ≤ B) :
    uniformEventProb (fun ω => liftModularBasisVector b (X ω) ≠ liftModularBasisVector b (Z ω) +
        liftModularBasisVector b (U ω - reduceBasisCoords b intermModulus (t ω))) ≤
      (Fintype.card D : ℝ) * (2 * (B : ℝ) / intermModulus + (intermModulus : ℝ) / q) := by
  classical
  refine prob_coords (fun j ω => (U ω j).val < B ∨ intermModulus ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + intermModulus)
    (fun j => ?_) fun ω hne => ?_
  · rw [two_mul, add_div, add_assoc]
    exact prob_or (ScalarCarryProb.prob_val_lt_le_div (uniform_at hU j) B)
      (prob_or (ScalarCarryProb.prob_upper_wrap_le_div (uniform_at hU j) B)
        (ScalarCarryProb.prob_upper_wrap_le_div (uniform_at hZ j) intermModulus))
  by_contra! hc
  refine hne (b.repr.injective (Finsupp.ext fun j => ?_))
  obtain ⟨g1, g2, hz⟩ := hc j
  simpa [reduceBasisCoords, basis_repr_lift_modular_vector b, hX ω] using zmod_add_sub_val_eq_add_sub_val (z := Z ω j)
    ((Finset.le_sup (f := fun j => (b.repr (t ω) j).natAbs) (Finset.mem_univ j)).trans (hB ω)) g1 g2 hz

/-- Bounds the probability that a twisted carry difference disagrees with a direct modular shift by -(π * lift(W)). -/
theorem prob_twisted_shift_mismatch_le (b : Module.Basis D ℤ O) {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] (π : O)
    {X X' : DigitSampleSpace → modularBasisCoordinates D q} {Y : DigitSampleSpace → modularBasisCoordinates D N}
    {W : DigitSampleSpace → modularBasisCoordinates D M} (hY : IsLocallyUniform Y)
    (hX' : ∀ ω, X' ω = X ω + reduceBasisCoords b q (π * liftModularBasisVector b (Y ω)) -
      reduceBasisCoords b q (π * liftModularBasisVector b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N))))
    {τ : ℝ} (hM : (M : ℝ) ≤ τ * N) :
    uniformEventProb (fun ω => X' ω ≠ translateModularCoords b (X ω) (-(π * liftModularBasisVector b (W ω)))) ≤ (Fintype.card D : ℝ) * τ := by
  refine prob_coords (fun j ω => N ≤ (Y ω j).val + M)
    (fun j => (ScalarCarryProb.prob_upper_wrap_le_div (uniform_at hY j) M).trans
      ((div_le_iff₀ (by exact_mod_cast NeZero.pos N)).2 hM)) fun ω hne => ?_
  by_contra! hno
  apply hne
  have hval (j) : (Y ω j + (((W ω j).val : ℕ) : ZMod N)).val = (Y ω j).val + (W ω j).val := by
    have hsum := (Nat.add_lt_add_left (ZMod.val_lt (W ω j)) (Y ω j).val).trans (hno j)
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show (W ω j).val < N by omega)]
    simp_all
  have hiv : liftModularBasisVector b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N)) = liftModularBasisVector b (Y ω) + liftModularBasisVector b (W ω) := by
    simp only [ShuktaAnalysis.Field.liftModularBasisVector, hval, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  rw [hX' ω, hiv, mul_add, reduce_basis_coords_add, translateModularCoords,
    ← reduce_basis_coords_hom_apply b q (-_), map_neg, reduce_basis_coords_hom_apply]
  abel

end ModularCarryProb

/-- Extends a uniform modular approximation family by adjoining independent reductions of a modular basis vector. -/
theorem exists_extended_uniform_mod_approx {σ Γ T : Type} [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T] {Z : DigitSampleSpace → Γ}
    (integerNodeProjectiveConv : Loc Z) {N m : ℕ} [NeZero N] [NeZero m] (hm : m ≤ N) (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (hCoordinateFormula : Function.Bijective (evalResidueCoordinates b ρ)) {X : DigitSampleSpace → modularBasisCoordinates D N} (hX : IsLocallyUniform X)
    (hXZ : Indep X Z) {t : σ → DigitSampleSpace → ZMod m} (ht : ∀ β, IsDeterminedBy (t β) Z) {E : σ → DigitSampleSpace → ZMod m}
    (hE : IsLocallyUniform (fun ω β => E β ω)) :
    ∃ E' : σ ⊕ T → DigitSampleSpace → ZMod m, IsLocallyUniform (fun ω α => E' α ω) ∧
      (∀ β, uniformEventProb (fun ω => E' (Sum.inl β) ω ≠ t β ω) ≤ uniformEventProb (fun ω => E β ω ≠ t β ω)) ∧
      uniformEventProb (fun ω => ∃ τ, E' (Sum.inr τ) ω ≠ ρ τ (liftModularBasisVector b (X ω))) ≤ Fintype.card D * (m : ℝ) / N := by
  classical
  -- Move the old residues to fresh coordinates while fixing the reference.
  let old o β := E β o
  obtain ⟨I, hZI, hXI⟩ := exists_common_finite_support integerNodeProjectiveConv hX.1
  have hci : IsConditionallyIndependent Z old Z := by
    refine ⟨integerNodeProjectiveConv, hE.1, integerNodeProjectiveConv, fun c z e => ?_⟩
    by_cases hce : c = e
    · grind
    · rw [digit_prob_eq_zero_of_false fun ω h => hce (h.1.symm.trans h.2.2),
        digit_prob_eq_zero_of_false fun ω (h : Z ω = c ∧ Z ω = e) => hce (h.1.symm.trans h.2), zero_mul, zero_mul]
  obtain ⟨g, fresh, hd, hfix, hsupport⟩ := hci.exists_renaming_of_fiber_card_eq (fun _ _ h => h) hZI
  have hT :=
    indep_of_disjoint_coordinate_support (depends_on_restrict_digit_coordinates fresh)
      (by simpa using depends_on_pair_union hXI hZI) hd.symm
  let renamed := renameDigits g old
  have hRenamed := hE.renameDigits g
  have hUnit : IsLocallyUniform fun o (_ : Unit) => X o :=
    locally_uniform_comp_equiv hX (Equiv.funUnique Unit _).symm
  obtain ⟨F, Q, hCode, hind, hprob⟩ :=
    locally_uniform_of_interval_shear (σ := Unit) (q := fun _ => N) (fun _ => b) hUnit (Loc.commonRefinement integerNodeProjectiveConv hRenamed.1) ((Indep.box_assoc_on_compatible_points hT hXZ).2.mono (fun _ _ h => funext fun _ => h) fun ω ω' h =>
      Prod.ext (congrArg Prod.snd h) (hsupport ω ω' (congrArg Prod.swap h))) (fun _ => hm)
  have hIndepF :=
    hind.mono (fun ω ω' h => congrArg (evalResidueCoordinates b ρ) (congrFun (congrArg (fun p => p.2.1) h) ()))
      fun _ _ h => congrArg Prod.snd h
  refine ⟨fun α ω => Sum.elim (fun β => renamed ω β) (fun τ => evalResidueCoordinates b ρ (F () ω) τ) α, ?_, fun β => ?_, ?_⟩
  · exact locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨hRenamed, (locally_uniform_comp_equiv (uniform_at hCode ()).joint_uniform_fst (Equiv.ofBijective _ hCoordinateFormula)), hIndepF.symm⟩)
      (Equiv.sumArrowEquivProdArrow σ T (ZMod m)).symm
  · have hloc : Loc (fun ω => E β ω ≠ t β ω) :=
      (Loc.commonRefinement (hE.1.comp fun s => s β) (integerNodeProjectiveConv.local_of_determined_by (ht β))).comp fun p => p.1 ≠ p.2
    rw [← digit_event_prob_rename g hloc]
    exact (fin_prob_congr fun ω => by
      change renamed ω β ≠ t β ω ↔ renamed ω β ≠ renameDigits g (t β) ω
      rw [show renameDigits g (t β) ω = t β ω from ht β _ _ (congrFun hfix ω)]).le
  · refine le_trans (DigitProbability.uniform_event_prob_mono fun ω ⟨τ, hτ⟩ h => hτ ?_) (hprob ())
    rw [h, map_add, map_zsmul, zsmul_eq_mul, indep_focus_of_reassociated_coords]
    simp [evalResidueCoordinates]

end

namespace GaloisShuktaAnalysis
open PolynomialFiltrations GaloisShuktaAnalysis.ShuktaAnalyticData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section

variable (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L}

private theorem box_right {K : Type} [Field K] {W : FilteredSubspaceSystem K} {x y : W.M.F}
    z {d : ℝ} (h : dist x y ≤ d) : dist (x ⊞₂ z) (y ⊞₂ z) ≤ d :=
  (dist_box_le_sum_dist _ _ _ _).trans (by simp_all)

variable
  {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem uniformEventProb_lift_ne_le {m : ℕ} (X X' : DigitSampleSpace → modularBasisCoordinates w.D m) :
    uniformEventProb (fun o => w.liftBasisVariable β X o ≠ w.liftBasisVariable β X' o) ≤ uniformEventProb (fun o => X o ≠ X' o) :=
  DigitProbability.uniform_event_prob_mono fun o h heq => h (by grind)

omit [DecidableEq σ] in
private theorem dist_boxes {K : Type} [Field K] {W : FilteredSubspaceSystem K} {u v : σ → W.M.F} {d : ℝ} (h : ∀ i, dist (u i) (v i) ≤ d) :
    dist (finsetBoxFold Finset.univ u) (finsetBoxFold Finset.univ v) ≤ Fintype.card σ * d :=
  (dist_finset_box_fold_le_sum _ _ _).trans
    ((Finset.sum_le_sum fun i _ => h i).trans (by simp))

open DigitFiltrationStabilizerProjection

private theorem fixed_lift {Γ : Type} {Z : DigitSampleSpace → Γ} {m : ℕ} [NeZero m]
    {a : ℕ → ℝ → ℝ≥0} (J : w.HasApproximateProjectivePair sc β m a)
    {X : DigitSampleSpace → modularBasisCoordinates w.D m} (hX : IsLocallyUniform X) (hx : IsDeterminedBy X Z) :
    IsNonpositiveOnFixedPoints (J.Y X) ∧ IsFixedOverVariable Z (J.Y X) :=
  ⟨J.toDigitPatternLiftFamily.replication_bound _ hX, (J.toDigitPatternLiftFamily.fix _ hX).mono hx⟩

private theorem fixed_scale {Γ : Type} {Z : DigitSampleSpace → Γ} (c : ℝ≥0) {x : w.W.M.F}
    (hx : IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable Z x) :
    IsNonpositiveOnFixedPoints (c • x) ∧ IsFixedOverVariable Z (c • x) :=
  ⟨hx.1.smul _, stabilizer_fixed_smul hx.2 _⟩

private theorem fixed_add {Γ : Type} {Z : DigitSampleSpace → Γ} {x y : w.W.M.F}
    (hx : IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable Z x)
    (hy : IsNonpositiveOnFixedPoints y ∧ IsFixedOverVariable Z y) :
    IsNonpositiveOnFixedPoints (x ⊞₂ y) ∧ IsFixedOverVariable Z (x ⊞₂ y) :=
  ⟨(Ext.replication_bound_smul_box w.toExt).2.1 _ _ hx.1 hy.1, stabilizer_fixed_box hx.2 hy.2⟩

/-- Bounds the box-convolution distance between shifted product approximate projective-pair filtrations convolved with a joint partition filtration. -/
theorem ShuktaAnalyticData.dist_box_product_approxPair_shift_le {a : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (hc : w.fieldConstant ≤ sc.T)
    (X X' : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) {Δ : σ → Type} [∀ α, Fintype (Δ α)] (W : ∀ α, DigitSampleSpace → Δ α)
    (hΔ : ∀ α, Real.log (Fintype.card (Δ α)) ≤ sc.T) (hU : IsLocallyUniform fun o α => (X α o, W α o))
    (hX' : ∀ α, IsLocallyUniform (X' α)) (κ : ∀ α, Δ α → 𝓞 L) {tol : ℝ} (hTol : tol ≤ 1 / 4)
    (hκ : ∀ α d, (Fintype.card w.D : ℝ) * basisCoeffMaxAbs (w.binaryFormBasisPolynomial β) (κ α d) ≤ tol * q α)
    (hpr : ∀ α, uniformEventProb (fun o => X' α o ≠ w.translateBasisVariable β (X α) (fun o => κ α (W α o)) o) ≤ tol) :
    dist (w.boxDigitPatternLifts J X' ⊞₂ kernelPartitionFiltration w.W (fun o α => W α o))
      (w.boxDigitPatternLifts J X ⊞₂ kernelPartitionFiltration w.W (fun o α => W α o)) ≤
      Fintype.card σ * (70 * sc.e + 40 * fanoBound (2 * tol + 2 * sc.τ) sc.T) := by
  obtain ⟨hV1, hIndepPairs⟩ := locally_uniform_pi_iff.1 hU
  have hUniformX α := (hV1 α).joint_uniform_fst
  have hUniformW α := (hV1 α).snd
  have hInputSideIndep α := (hV1 α).indep_generated_of_disjoint_supports
  have hUniformShiftedX : ∀ α, IsLocallyUniform (w.translateBasisVariable β (X α) (fun o => κ α (W α o))) := fun α =>
    (Indep.shearTransform (hUniformX α) (hInputSideIndep α) fun d => Equiv.addRight (reduceBasisCoords (w.binaryFormBasisPolynomial β) (q α) (κ α d))).1
  have hMutIndepW : IsIndependentDigitFamily W := jointly_indep_comp hIndepPairs fun α => Prod.snd
  have hPartition : kernelPartitionFiltration w.W (fun o α => W α o) = finsetBoxFold Finset.univ fun α => kernelPartitionFiltration w.W (W α) := by
    refine (partFiltration2_comp_eq_spliceConfig w.W ⟨(2 : L), two_ne_zero, by norm_num⟩ hMutIndepW (fun α => (hUniformW α).1)
      (e := id) Function.injective_id).trans ?_
    unfold spliceConfig
    simp
  have hF : ∀ α, IsNonpositiveOnFixedPoints (kernelPartitionFiltration w.W (W α)) ∧
      IsFixedOverVariable (fun o => (X α o, W α o)) (kernelPartitionFiltration w.W (W α)) := fun α =>
    ⟨partitionFiltration_replication_bound (hUniformW α).1, (partitionFiltration_fixed_by_stabilizer (hUniformW α).1).mono fun o o' h => congrArg Prod.snd h⟩
  let F (α : σ) o := (X α o, W α o)
  have hFixedX α := fixed_lift w (Z := F α) (J α) (hUniformX α) fun _ _ h => congrArg Prod.fst h
  have hFixedShift α := fixed_lift w (Z := F α) (J α) (hUniformShiftedX α) fun o o' h => by
    grind
  have hBox := box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) hIndepPairs hFixedX hF
  have r1 := box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) hIndepPairs hFixedShift hF
  let Y := fun α => w.translateBasisVariable β (X α) (κ α ∘ W α)
  refine (dist_triangle _ (w.boxDigitPatternLifts J Y ⊞₂ kernelPartitionFiltration w.W (fun o α => W α o)) _).trans ?_
  refine le_trans (b := Fintype.card σ * (20 * sc.e + 20 * fanoBound (2 * tol + 2 * sc.τ) sc.T) +
    Fintype.card σ * (50 * sc.e + 20 * fanoBound (2 * tol + 2 * sc.τ) sc.T)) (add_le_add (box_right _ ?_) ?_) ?_
  · exact dist_boxes fun α => (J α).projectivePair_logPairing_bound w hc (J α)
      (hX' α) (hUniformShiftedX α) hTol ((uniformEventProb_lift_ne_le w _ _).trans (hpr α))
  · rw [hPartition]
    unfold boxDigitPatternLifts
    dsimp only [Y, Function.comp_def]
    rw [hBox.1, r1.1]
    refine dist_boxes fun α => ?_
    have hX := hUniformX α
    have hZ := (hUniformW α).1
    have hXs := hUniformShiftedX α
    have htau := sc.mismatch_tolerance_pos
    have hq : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos _)
    have hD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
    have ht0 : 0 ≤ tol :=
      nonneg_of_mul_nonneg_left (le_trans (by positivity) (hκ α (W α (Classical.arbitrary _)))) hq
    have hT := sc.hundred_le_scale
    have he := sc.entropy_drop_pos
    have he1 := sc.errorParam_lt_one.le
    have h1 : sc.e / sc.T ≤ 1 / 100 := by bound
    have htau1 : sc.τ ≤ 1 / 100 :=
      sc.mismatch_le_error_ratio_pow.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans h1)
    have hf : 0 ≤ fanoBound (2 * tol + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    have hG := hT.trans sc.scale_le_size_bound
    have hF0 : (kernelPartitionFiltration w.W (W α)).slopeMoment = 0 := (w.W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local hZ)).1
    have hsq : 1 ≤ √sc.G := Real.one_le_sqrt.2 (by linarith)
    have hSqSqrtG : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
    have hFa := scaled_comparison_norm_le w hZ hsq he he1
      (by rw [hSqSqrtG]
          exact ((entropy_le_log_fintype_card hZ).trans (hΔ α)).trans sc.scale_le_size_bound)
    rw [hSqSqrtG] at hFa
    have hc0 := (zero_le_one.trans hD).trans w.card_basis_index_le_field_constant
    have hsG := Real.sqrt_le_self_iff.mpr (.inr (show 1 ≤ sc.G by linarith))
    refine (w.dist_box_le_of_prime_weight_dist_box sc (J α).prime_support_in_coordinates hc
      (stabilityMargin := 2 * sc.e + 4 * fanoBound (2 * tol + 2 * sc.τ) sc.T)
      ((J α).approx _ hXs) ((J α).approx _ hX) hF0 hFa
      (by rw [le_div_iff₀ he]
          linarith) (mul_div_assoc _ _ _).le (by positivity)
      (by nlinarith) ?_).trans (by linarith only [he, hf])
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _
      (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison _ ((J α).names _ hXs) ((J α).names _ hX))
      (by linarith only [sc.errorParam_le_one_div_hundred]) ?_
    rintro P hP ⟨h1, h2⟩
    have hSp : P ∈ w.CoordinateSubspace := (J α).prime_support_in_coordinates hP
    have hPY := (sc.has_bounded_filtration_support P hP).2
    obtain ⟨E, hResidue, hIndep, hE, hShift⟩ := exists_mod_prime_pow_shift_approx w hX (hInputSideIndep α) (κ α) (hκ α) hSp sc.n
    obtain ⟨E'', hApprox⟩ := w.exists_approx_uniform_reduction hSp (n := sc.n) hXs
    have hRatio : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q α ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hq]
      push_cast
      have h := pow_le_pow_left₀ (by positivity) hPY sc.n
      linarith only [(J α).hat, h, le_mul_of_one_le_left (le_trans (by positivity) h) hD]
    rw [mul_div_cancel_right₀ _ hq.ne'] at hShift
    have hUniform : IsLocallyUniform (fun o => E o + w.readIndexedCoordinate P sc.n (κ α (W α o))) :=
      (Indep.shearTransform hResidue hIndep fun c => Equiv.addRight (w.readIndexedCoordinate P sc.n (κ α c))).1
    have hsmall := hRatio.trans (div_le_self htau.le (by norm_num))
    have d1 := h1 E'' (hApprox.mono hsmall)
    have d2 := h2 E ⟨hResidue, hE.trans hsmall⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_supported_prime P hP
    have hlog : Real.log ((P : ℕ) ^ sc.n : ℕ) ≤ sc.T := by
      rw [Nat.cast_pow, Real.log_pow]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hPY)
        (Nat.cast_nonneg _)).trans sc.depth_mul_log_endpoint_le
    have hbound := entropy_le_fano_of_local_mismatch
      (DigitProbability.loc_map_pair hUniform.1 hApprox.1.1 (· - ·))
      (by
      refine le_trans (DigitProbability.eventProb_le_add_of_covered ?_)
        ((add_le_add hApprox.2 hShift).trans (by linarith only [hRatio, htau]))
      intro o ha hb h
      apply h
      rw [not_not.mp ha, not_not.mp hb]
      exact sub_self _) ht0 hTol htau.le htau1 hlog
    have hd := w.toRationalShuktaData.dist_special_fiber_shear_le_entropy P h7 (J α).prefixAggregate (J α).le_one
      hZ (fun c => w.readIndexedCoordinate P sc.n (κ α c)) hResidue hIndep
      hApprox.1 hUniform
    rw [w.reduced_subspace_hom_partition hSp hZ, dist_comm]
    have hlast := box_right (kernelPartitionFiltration (w.A.res P) (W α)) d1
    rw [dist_comm] at hlast
    exact (dist_triangle4 _ _ _ _).trans
      ((add_le_add (add_le_add (box_right _ d2) hd) hlast).trans (by linarith only [hbound]))
  linarith

/-- Lower-bounds the cone pairing between an approximate projective-pair filtration and a three-part weighted box-splice configuration. -/
theorem ShuktaAnalyticData.sum_pairing_sub_err_le_conePairing_box {b a c : σ → ℕ → ℝ → ℝ≥0}
    {intermModulus modQ2 : σ → ℕ} [∀ α, NeZero (intermModulus α)] [∀ α, NeZero (modQ2 α)]
    (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (b α)) (hc : w.fieldConstant ≤ sc.T)
    (unshiftedLiftPair : ∀ α, w.HasApproximateProjectivePair sc β (intermModulus α) (a α))
    (shiftedLiftPair : ∀ α, w.HasApproximateProjectivePair sc β (modQ2 α) (c α)) {s : σ → ℝ≥0} {cap : ℝ≥0} (hs : ∀ α, s α ≤ cap)
    (X Z : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α))
    (shiftedU : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (intermModulus α))
    (combined : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (modQ2 α))
    (hU : IsLocallyUniform fun o α => (Z α o, shiftedU α o, combined α o))
    (hDetermined : ∀ α, IsDeterminedBy (X α) (fun o => (Z α o, shiftedU α o, combined α o))) (hXY : ∀ α, IsLocallyUniform (commonRefinement (X α) (combined α)))
    {tol : ℝ} (hTol : tol ≤ 1 / 4)
    (hpr : ∀ α, uniformEventProb (fun o => w.liftBasisVariable β (X α) o ≠ w.liftBasisVariable β (Z α) o + w.liftBasisVariable β (shiftedU α) o) ≤ tol) :
    ∑ α, (s α : ℝ) * logProfilePairing sc.n (b α) (a α) -
        Fintype.card σ * cap * (10000 * √sc.T * (sc.e + fanoBound (2 * tol + 2 * sc.τ) sc.T)) ≤
      conePairing (w.boxDigitPatternLifts J X)
        ((w.weightedProjectiveBox unshiftedLiftPair s shiftedU
        ⊞₂ w.weightedProjectiveBox shiftedLiftPair s combined) ⊞₂ spliceConfig w.W Z s) := by
  have := w.toNumberFieldLocalShuktaData.toExt.extended_filtered_system_is_dense
  obtain ⟨hCoord, hIndep⟩ := locally_uniform_pi_iff.1 hU
  have hE : 0 ≤ 10000 * √sc.T * (sc.e + fanoBound (2 * tol + 2 * sc.τ) sc.T) := by
    have := sc.entropy_drop_pos
    unfold fanoBound
    positivity
  let F (α : σ) o := (Z α o, shiftedU α o, combined α o)
  have hUniformX α := (hXY α).joint_uniform_fst
  have hz α := locally_uniform_pair_iff.1 (hCoord α)
  have hu α := locally_uniform_pair_iff.1 (hz α).2.1
  have hA α := fixed_scale w (s α) (fixed_lift w (Z := F α) (unshiftedLiftPair α) (hu α).1
    fun _ _ h => congrArg (fun t => t.2.1) h)
  have hC α := fixed_scale w (s α) (fixed_lift w (Z := F α) (shiftedLiftPair α) (hu α).2.1
    fun _ _ h => congrArg (fun t => t.2.2) h)
  have hF α := fixed_scale w (Z := F α) (s α) (x := kernelPartitionFiltration w.W (Z α))
    ⟨partitionFiltration_replication_bound (hz α).1.1,
      (partitionFiltration_fixed_by_stabilizer (hz α).1.1).mono fun _ _ h => congrArg Prod.fst h⟩
  have hAC α := fixed_add w (hA α) (hC α)
  unfold boxDigitPatternLifts weightedProjectiveBox spliceConfig
  rw [(box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) hIndep hA hC).1,
    (box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) hIndep hAC hF).1,
    (box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) hIndep (fun α => fixed_lift w (J α) (hUniformX α) (hDetermined α))
      fun α => fixed_add w (hAC α) (hF α)).2.2, mul_assoc, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨hUniformZ, hUY, hIndepZ⟩ := hz α
  have hg := shift_energy_le_of_mismatch w (J α) hc (unshiftedLiftPair α) (s α)
    (locally_uniform_pair_iff.2 ⟨hUniformZ, (hu α).1, hIndepZ.mono (fun _ _ h => h) fun o o' h => congrArg Prod.fst h⟩) (hUniformX α) hTol (hpr α)
  have hC' := stabilizer_fixed_smul ((shiftedLiftPair α).toDigitPatternLiftFamily.fix _ (hu α).2.1) (s α)
  rw [cone_box_comm _ (s α • kernelPartitionFiltration w.W (Z α)), cone_box_comm (s α • (unshiftedLiftPair α).Y (shiftedU α)),
    projection_norm_comparison hIndepZ (hF α).1 (stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer hUniformZ.1 (W := w.W)) (s α))
      (hC'.mono fun _ _ h => congrArg Prod.snd h)
      ((stabilizer_fixed_smul ((unshiftedLiftPair α).toDigitPatternLiftFamily.fix _ (hu α).1) (s α)).mono fun _ _ h => congrArg Prod.fst h),
    cone_box_comm (s α • kernelPartitionFiltration w.W (Z α))]
  have hi := FiniteDigitModels.indep_box_pairing_eq_right (W := w.W) (locally_uniform_pair_iff.1 (hXY α)).2.2.symm
    (y := 0) (hC α).1 hC' (fun g _ => digit_smul_zero g) ((J α).toDigitPatternLiftFamily.fix _ (hUniformX α))
  rw [box_zero_right, cone_pairing_zero_left] at hi
  refine le_trans ?_ (pairing_sum_le_pairing_box _ _ _)
  rw [cone_pairing_comm _ (s α • (shiftedLiftPair α).Y _), hi, zero_add]
  linarith [mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hs α)) hE]

end

section
variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {indexedStep : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → StepBoxUnion g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.HasApproximateProjectivePair sc indexedStep (q α) (S α).prefixAggregate}
  {p : LiftedFiltration L} {s : σ → ℝ} {cS : ℕ}

/-- Rearrange independent uniform vectors into a uniform vector of pairs. -/
private theorem zip_uniform {A B : σ → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {X : DigitSampleSpace → ∀ i, A i} {Y : DigitSampleSpace → ∀ i, B i}
    (h : IsLocallyUniform (commonRefinement X Y)) : IsLocallyUniform fun o i => (X o i, Y o i) :=
  locally_uniform_comp_equiv h
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Bounds the quotient-box encoding error by 30 * T^(-40) under scale-separation hypotheses. -/
theorem quotientBox_error_le_thirty_inv_pow {T c D q Ω rowKernel h : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ c) (hConstantLeThreshold : c ≤ T) (hRoot : 1 ≤ rowKernel)
    (hh : T ^ 40 ≤ h) (hq : T ^ 3 * h * D * T ^ 41 ≤ q) (hD0 : 0 < D) (hRootLe : T ^ 50 * rowKernel ≤ Ω)
    (hOmegaD : Ω * T ^ 50 ≤ D) :
    10 * c ^ 5 * (T * D / q + T * (Ω + rowKernel) / D + rowKernel / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have hT1 : 1 ≤ T := by linarith
  have h2 := (pow_le_pow_right₀ hT1 (by norm_num : 2 ≤ 40)).trans hh
  have hr := (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hT1)).trans hRootLe
  have hu : 0 < Ω := by linarith
  have hh0 : 0 < h := by nlinarith
  have hq0 := lt_of_lt_of_le (by positivity) hq
  have e1 : T * D / q ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hq0, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  have e2 : T * (Ω + rowKernel) / D ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_self_pow₀ hT1 (by decide : 4 ≠ 0)) : (2 : ℝ) ≤ T ^ 4)
        (by positivity : (0 : ℝ) ≤ T ^ 46 * Ω)]
  have e3 : rowKernel / Ω ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hu, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT1 (by norm_num : 45 ≤ 50)) (by linarith : 0 ≤ rowKernel)]
  calc
    _ ≤ 10 * T ^ 5 * (3 * (T ^ 45)⁻¹) := by bound
    _ = _ := by grind
end

/-- Rewrites the twisted sample shift by -(π * Y) as a pointwise subtraction modulo q. -/
private theorem shift_neg_mul_eq_sub_mod (w : ShuktaAnalyticData L)
    indexedStep {q q' : ℕ} U (Y : DigitSampleSpace → modularBasisCoordinates w.D q') (π : 𝓞 L) :
    w.translateBasisVariable indexedStep U (fun o => -(π * w.liftBasisVariable indexedStep Y o)) =
      fun ω => U ω - reduceBasisCoords (w.binaryFormBasisPolynomial indexedStep) q (π * liftModularBasisVector (w.binaryFormBasisPolynomial indexedStep) (Y ω)) := by
  funext ω j
  simp [translateModularCoords, reduceBasisCoords, sub_eq_add_neg]

/-- Weakens the exponent c' to c ≤ c' in the modulus lower bound sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q0. -/
private theorem modulus_lower_bound_mono {c c' : ℕ} (hcc : c ≤ c') {sc : DigitApproximationScales} {g : IsScaledIntegral} (hR : HasAccurateScaledWindow c' sc g) {q0 : ℝ}
    (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q0) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q0 := by
  have hT1 : 1 ≤ sc.T := by linarith [sc.hundred_le_scale]
  have hY : 0 ≤ sc.Y := by linarith [sc.seven_le_upperY]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
    ((one_le_pow₀ hT1).trans hR.2.2.2.1) hT1) hcc) (by positivity)) hq

/-- Bounds fanoBound τ (2 * T) by 5 * (T ^ 10)⁻¹ when T ≥ 100 and τ ≤ 30 * (T ^ 40)⁻¹. -/
private theorem binEntropy_error_le_five_inv_pow {T τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 30 * (T ^ 40)⁻¹) :
    fanoBound τ (2 * T) ≤ 5 * (T ^ 10)⁻¹ := by
  have h1 : 1 ≤ T := by linarith
  have hτ1 := hτ.trans (by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_trans (by linarith) (le_self_pow₀ h1 (by decide)))
  have hs : √τ ≤ 6 * (T ^ 10)⁻¹ ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine hτ.trans ?_
    field_simp
    norm_num
  have he : τ * (2 * T) ≤ (T ^ 10)⁻¹ ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hτ (by positivity : 0 ≤ 2 * T)).trans ?_
    field_simp
    linarith [le_self_pow₀ h1 (by decide : 19 ≠ 0)]
  have hr : τ ^ ((3 : ℝ) / 4) ≤ √τ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' h0 hτ1 (by norm_num) (by norm_num)
  unfold fanoBound
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [bin_entropy_le_three_mul_rpow h0 hτ1]

/-- Auxiliary inequality bounding the accumulated error terms in the local prime-fiber coupling by k * β / (2 * T). -/
private theorem local_coupling_error_budget_le {T β cap k z e Φ F : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (hIndexPos : 0 ≤ k) (hk : k ≤ T)
    (hz : z ≤ T) (hs0 : 0 ≤ cap) (hs : cap ≤ β * T) (he : e = (T ^ 30)⁻¹) (hFano0 : 0 ≤ Φ)
    (hΦ : Φ ≤ 5 * (T ^ 10)⁻¹) (hF0 : 0 ≤ F) (hF : F ≤ 5 * (T ^ 10)⁻¹) :
    k * cap * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) + 3 * T * (k * β / T ^ 3 + k * cap * (20 * e + 20 * Φ)) +
        k * (70 * e + 40 * Φ) * (10 * cap * √(k * z)) + k * cap * (200 * k * e * T) + 3 * T * (k * cap * (2 * F)) ≤
      k * β / (2 * T) := by
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  let A := (T ^ 10)⁻¹
  have hA : 0 < A := by positivity
  have he0 : 0 ≤ e := by bound
  have heA : e ≤ A := he.trans_le (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ hT1 (by decide)))
  have h2 : √(2 * T) ≤ T := by rw [Real.sqrt_le_left hTpos.le]
                               nlinarith
  have hz' : √(k * z) ≤ T := by
    rw [Real.sqrt_le_left hTpos.le, sq]
    nlinarith
  calc
    _ ≤ k * (β * T) * (10000 * T * (A + 5 * A) + 400 * A * T ^ 2) +
        3 * T * (k * β / T ^ 3 + k * (β * T) * (20 * A + 20 * (5 * A))) +
        k * (70 * A + 40 * (5 * A)) * (10 * (β * T) * T) +
        k * (β * T) * (200 * T * A * T) + 3 * T * (k * (β * T) * (2 * (5 * A))) := by gcongr
    _ = k * β * ((6 * T ^ 6 + 126180 + 1200 * T) / (2 * T ^ 8)) := by
      unfold A
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      have h5 : 1000000 ≤ T ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 5)
      nlinarith [show 0 ≤ T ^ 6 by positivity]

/-- Constructs an equivariant auxiliary random variable achieving the local prime-fiber lower bound and norm estimates. -/
theorem exists_local_prime_fiber_coupling (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : HasStepDigitPatternLifts L)
    (hS : HasLocalShearPlaceInvariance L) : ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g →
    ∀ (indexedStep : L ≃ₐ[ℚ] L) (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → StepBoxUnion g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).BoundedLevel (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.HasApproximateProjectivePair sc indexedStep (q α) (S α).prefixAggregate),
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (p : LiftedFiltration L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T → NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (𝔫 : Ideal (𝓞 L)), 𝔫 ≠ ⊥ → 𝔫 ≤ Ideal.span {π} →
      (∀ α, sc.T ^ c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → ℝ) (primeWeightCap : ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) → (∀ α, s α ≤ primeWeightCap) →
      0 ≤ primeWeightCap → primeWeightCap ≤ g.β * sc.T →
    ∀ (auxiliaryFiberFamily : σ → Type) [∀ α, Fintype (auxiliaryFiberFamily α)] [∀ α, Nonempty (auxiliaryFiberFamily α)] [∀ α, DecidableEq (auxiliaryFiberFamily α)],
      (∀ α, Real.log (Fintype.card (auxiliaryFiberFamily α)) ≤ z) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (DigitSampleSpace → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, IsLocallyUniform G → IsNonpositiveOnFixedPoints (r G)) ∧
      ∀ (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (Rx : ∀ α, DigitSampleSpace → auxiliaryFiberFamily α) (G : DigitSampleSpace → Θ),
        IsLocallyUniform (commonRefinement (commonRefinement (fun ω α => X α ω) (fun ω α => Rx α ω)) G) →
        ∑ α, ((S α).valuationFiltrationPairingSum (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) ≤
            (w.toPlaceEmbedding p).b (w.boxDigitPatternLifts J X) ((w.toPlaceEmbedding p).centeredFiltrationLift ((finsetBoxFold Finset.univ fun α =>
              (s α).toNNReal • kernelPartitionFiltration w.W
                (fun ω => (Ideal.Quotient.mk 𝔫 (w.liftBasisVariable indexedStep (X α) ω), optionalClassCode (Ω α) (X α ω), Rx α ω))) ⊞₂ r G)) ∧
          radialNorm ((finsetBoxFold Finset.univ fun α => (s α).toNNReal • kernelPartitionFiltration w.W
                  (fun ω => (Ideal.Quotient.mk 𝔫 (w.liftBasisVariable indexedStep (X α) ω), optionalClassCode (Ω α) (X α ω), Rx α ω))) ⊞₂ r G) ≤
            10 * primeWeightCap * Real.sqrt (Fintype.card σ * z) ∧
          radialNorm (r G) ≤ 10 * primeWeightCap * Real.sqrt (Fintype.card σ * z) := by
  classical
  obtain ⟨cS, hShifts⟩ := shifted_box_bound_of_scale_transfer L hS
  obtain ⟨cH, hTransfer⟩ := nonempty_stepTruncationTransferData L hH cS
  refine ⟨cH + 12 * cS + 316, ?_⟩
  intro w sc g hR indexedStep σ _ _ hcard S hf hi hLevel q _ z hq hqz hzT J Ω hOmega _ hOmegaQ p hP π hPiZero hPi hHouse hInv
    𝔫 hIdeal hSpan hNormRoot s primeWeightCap hs hsLe hcap0 hcapUpper auxiliaryFiberFamily _ _ _ hAuxLog
  have hT := sc.hundred_le_scale
  have hT1 : 1 ≤ sc.T := by linarith
  have hWindow : w.HasAccurateFieldWindow cH sc g := HasAccurateFieldWindow.mono w (by omega) hR
  have hW : w.fieldConstant ^ 10 ≤ sc.T := hR.2.2.2
  have hc : w.fieldConstant ≤ sc.T :=
    (le_self_pow₀ (by linarith [w.uniform_field_degree_estimates.hundred]) (by decide)).trans hW
  have hLog α := (hqz α).trans hzT
  have hModulus α := modulus_lower_bound_mono (c := cH) (by omega) hR.1 (hq α)
  obtain ⟨ST⟩ := hTransfer w sc g hWindow indexedStep σ hcard S hf hi hLevel q hModulus hLog J p hP s hs
  have ht2 : ST.refinedScale.T = 2 * sc.T := ST.refinedScale_params_eq.2.2.2.2
  let cap := primeWeightCap.toNNReal
  have hcapEq : (cap : ℝ) = primeWeightCap := Real.coe_toNNReal _ hcap0
  have hcap : ∀ α, s α ≤ cap := fun α => hcapEq ▸ hsLe α
  have hcapLe : (cap : ℝ) ≤ g.β * sc.T := hcapEq ▸ hcapUpper
  have hspec := equivariant_and_supported_bundledLift ST cap
  refine ⟨ST.StepTransferCoordTuple, inferInstance, inferInstance, bundledStepTransferLift ST cap, hspec.1, fun G hG => (hspec.2 G hG).1, ?_⟩
  intro input aux G hU
  let X o α := input α o
  let Rx o α := aux α o
  have hX : IsLocallyUniform X := hU.joint_uniform_fst.joint_uniform_fst
  have hnorm := radialNorm_quotientBox_and_bundled_le ST hLevel hf hP hcard hs hcap hcapLe hqz hzT 𝔫 Ω hOmega hAuxLog _ _ G hU
  refine ⟨?_, hcapEq ▸ hnorm.1, hcapEq ▸ hnorm.2⟩
  -- Reduce the global budget to the individual pairing losses.
  have hPairing (α) : (S α).valuationFiltrationPairingSum (hi α) (s α) (p.1.P : ℕ) = s α * (logProfilePairing sc.n (S α).prefixAggregate
      (shiftedStepBoxProfile g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        logTotalValuation sc.n (shiftedStepBoxProfile g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) := by
    rcases hs α with h0 | ⟨h1, _⟩
    · rw [h0, zero_mul]
      unfold StepBoxUnion.valuationFiltrationPairingSum
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos g.base_scale_pos (Real.exp_pos _)).le)]
      ring
    · have hpos : 0 < s α := (div_pos g.base_scale_pos (by linarith)).trans_le h1
      exact StepBoxIntegral.valuation_pairing_eq_prime_factor_sum (S α) (hi α) hpos.le (p.1.P : ℕ) hpos sc.n (hf α)
  have hFano0 : 0 ≤ stepTransferFanoError ST := Real.sqrt_nonneg _
  have hTau := ST.refinedScale.mismatch_tolerance_pos.le
  have hΦ : stepTransferFanoError ST ≤ 5 * (sc.T ^ 10)⁻¹ := by
    unfold stepTransferFanoError
    rw [ht2]
    have ht := ST.τ''.2.2.1
    exact binEntropy_error_le_five_inv_pow hT (by positivity) (by linarith)
  have hF := binEntropy_error_le_five_inv_pow hT (by positivity : (0 : ℝ) ≤ 30 * (sc.T ^ 40)⁻¹) le_rfl
  have hBudget := local_coupling_error_budget_le hT g.base_scale_pos (Nat.cast_nonneg _) hcard hzT cap.2 hcapLe ST.e'' hFano0 hΦ (Real.sqrt_nonneg _) hF
  simp_rw [hPairing]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc]
  refine (sub_le_sub_left hBudget _).trans ?_
  simp only [sub_add_eq_sub_sub]
  have hRootLe : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT1 (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (hNormRoot α)
  have hOmegaD : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α := by
    intro α
    apply le_of_mul_le_mul_left _ (show 0 < 2 * sc.T ^ (12 * cS + 265) by positivity)
    refine le_trans ?_ (((hOmegaQ α).trans (ST.modulus_q_le_two_mul_coarse α)).trans ?_)
    · calc
        _ = (Ω α : ℝ) * (2 * sc.T ^ (12 * cS + 315)) := by ring
        _ ≤ (Ω α : ℝ) * (sc.T ^ (cH + 1) * sc.T ^ (12 * cS + 315)) := by
          gcongr
          exact le_trans (by linarith) (le_self_pow₀ hT1 (by omega))
        _ = _ := by ring
    linarith
  have hShift := hShifts w sc g indexedStep S hi q J p s ST hLevel hf hP hcard hs π
    hPiZero hPi hHouse hInv
  simp_rw [shift_neg_mul_eq_sub_mod] at hShift
  have hI := isometric_place_embedding_on_partitions w.toNumberFieldLocalShuktaData
  have hcRefined : w.fieldConstant ≤ ST.refinedScale.T := by linarith
  -- Couple the carry coordinates and transfer the quotient estimate.
  let basis := w.binaryFormBasisPolynomial indexedStep
  let U (o) := (G o).1
  let high (o) := (G o).2.1
  let H (o) := (G o).2.2.1
  let Lt (o) := (G o).2.2.2
  obtain ⟨low, hv1, hUniformZG, hUniformZUY, hUFactor, hYFactor, hWFactor, hCarry, hReconstruct, hCoupled, switcher, hFixZ, hFixU, hSwitchBlock, hMove⟩ :=
    exists_modular_carry_coupling basis q ST.intermModulus (fun _ => ST.h) ST.D (fun _ => π) X Rx U high H Lt hU
  set combined := combineHighLowBlocks (fun _ => ST.h) ST.D high low
  set Z := twistedCarryCoord basis q ST.intermModulus (fun _ => ST.h) ST.D (fun _ => π) X U combined
  have hn := radialNorm_projectiveBox_le_three_T ST hLevel hf hP hcard hs hcap hcapLe hqz hzT input hX
  set X'' := reconstructShiftedCoord basis q ST.intermModulus (fun _ => ST.h) ST.D (fun _ => π) Z U high
  have hb : HasIntegralBasisBounds basis w.fieldConstant := w.uniform_field_degree_estimates.binary_form_basis_height_bound indexedStep
  let d : ℝ := Fintype.card w.D
  let rowKernel := (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
  have hRoot : 1 ≤ rowKernel :=
    Real.one_le_rpow (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hIdeal))) (by positivity)
  have hCoord α := (uniform_at hCoupled.joint_uniform_fst α).joint_uniform_fst
  have hEnc (α) := exists_quotientBox_fiber_encoding hb hPi hIdeal
    hSpan le_rfl hRoot hHouse hInv (hOmega α) (hCoord α)
  dsimp only at hEnc
  choose C Y' hCf hIndepC hYpFactorsV hY0FactorsEncoded hIndepXY cf cg hcf hcg using hEnc
  have hqpos (α) : (0 : ℝ) < q α := Nat.cast_pos.mpr (NeZero.pos _)
  have hDpos (α) : (0 : ℝ) < ST.D α := Nat.cast_pos.mpr (NeZero.pos _)
  have hτ (α) :=
    quotientBox_error_le_thirty_inv_pow hT hb.one_le hc hRoot
      ((pow_le_pow_right₀ hT1 (by norm_num : 40 ≤ 41)).trans (by exact_mod_cast ST.pow_fortyOne_le_h))
      (ST.cube_mul_h_mul_D_le_q α) (hDpos α) (hRootLe α) (hOmegaD α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have hlog (α) : d * Real.log (q α) + d * Real.log (ST.D α) ≤ 2 * sc.T := by
    have hh : (1 : ℝ) ≤ ST.h := (one_le_pow₀ hT1).trans ST.pow_fortyOne_le_h
    have := mul_le_mul_of_nonneg_left (Real.log_le_log (hDpos α) (by
      refine le_trans ?_ (ST.cube_mul_h_mul_D_le_q α)
      exact le_trans (le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) hh))
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT1)))) (show 0 ≤ d by positivity)
    linarith [(J α).log_modulus_le_budget]
  let quotBlockProj (α : σ) (ω : DigitSampleSpace) := quotientBoxProjection basis 𝔫 (Ω α) (X ω α)
  have hφ (α) : dist (kernelPartitionFiltration w.W (commonRefinement (fun ω => X'' ω α) (C α)))
      (kernelPartitionFiltration w.W (commonRefinement (quotBlockProj α) (Y' α))) ≤
      2 * fanoBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    have hcd := dist_partFiltration_quotBox_enc_le w.W basis 𝔫 π (hCoord α) (C α) (Y' α) (hCf α) (hYpFactorsV α) hτ2 (cf α) (cg α)
      ((hcf α).trans (hτ α)) ((hcg α).trans (hτ α))
    simp only [quotBlockProj, hReconstruct]
    refine hcd.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    unfold fanoBound
    bound
  let liftBox (E : DigitSampleSpace → ∀ α, modularBasisCoordinates w.D (q α)) := w.boxDigitPatternLifts J fun α ω => E ω α
  have hEqv : Eqv liftBox := by
    intro g E hE
    simpa only [liftBox, boxDigitPatternLifts, weightedProjectiveBox, one_smul] using
      w.equivariant_weightedProjectiveBox J (fun _ => 1) g E hE
  have hReplication : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (liftBox E) := fun E hE => by
    simpa only [liftBox, boxDigitPatternLifts, weightedProjectiveBox, one_smul] using
      w.replicationBound_weightedProjectiveBox J (fun _ => 1) hE
  have hy := w.coordSupported_weightedProjectiveBox J (fun _ => 1) hX
  simp only [weightedProjectiveBox, one_smul] at hy
  have hErr0 : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.refinedScale.e * sc.T := by
    rw [ST.e'']
    positivity
  have ho (α) : -(200 * (Fintype.card σ : ℝ) * ST.refinedScale.e * sc.T) ≤
      conePairing (w.boxDigitPatternLifts J (fun α ω => X ω α)) (kernelPartitionFiltration w.W (C α)) := by
    have hH : DigitFiltrations.H (C α) ≤ ST.refinedScale.T := by
      refine (entropy_le_of_fiber_imp (hCoord α).1 (hCf α)).trans ?_
      rw [(hCoord α).H, ht2]
      simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Nat.cast_mul, Nat.cast_pow]
      rw [Real.log_mul (pow_ne_zero _ (hqpos α).ne') (pow_ne_zero _ (hDpos α).ne'), Real.log_pow, Real.log_pow]
      exact hlog α
    simp only [boxDigitPatternLifts, ← ST.refinedBaseLift_eq]
    rw [cone_pairing_comm]
    refine le_trans ?_ (pairing_finset_box_fold _ _ _)
    simp_rw [cone_pairing_comm (kernelPartitionFiltration _ _)]
    refine le_trans ?_ (Finset.sum_le_sum fun j _ =>
      (ST.refinedBaseLiftPair j).pairing_bound_for_projective_box w hcRefined
        (uniform_at hX j) ((hCoord α).1.local_of_determined_by (hCf α)) hH)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ht2]
    linarith
  obtain ⟨hr0, hr⟩ := (equivariant_and_supported_bundledLift ST cap).2 G hCoupled.snd
  have kq := placePairing_splice_exchange_le hI p (fun α ω => X'' ω α) (fun α ω => low ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) C quotBlockProj G hCoupled hCf hIndepC
    (fun α => by simp only [hReconstruct]
                 exact hIndepXY α)
    (fun α ω ω' h => by
      obtain ⟨hx, hy⟩ := Prod.mk.inj h
      exact Prod.ext (by simp [hReconstruct, hx, hy]) (hYpFactorsV α ω ω' (by simp [commonRefinement, hx, hy])))
    (fun α ω ω' h => by
      simp only [commonRefinement, Prod.mk.injEq, hReconstruct] at h
      have hy : low ω α = low ω' α := hY0FactorsEncoded α ω ω' (Prod.ext h.1 h.2)
      rw [hy, sub_left_inj] at h
      exact Prod.ext h.1 hy)
    (fun α ω ω' h => congrArg (quotientBoxProjection basis 𝔫 (Ω α)) h) hφ (hReplication X hX) hy hErr0 ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hcap α))
  have : 0 ≤ fanoBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
  refine le_trans (sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl)
    (le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hn
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) cap.2) (mul_nonneg zero_le_two this))) _) (kq.trans_eq ?_))
  swap
  · congr 3
    unfold spliceConfig
    congr 1
    funext α
    congr 1
    apply partitionFiltration_eq_of_mutual_factor <;> intro ω ω' h <;>
      simp only [commonRefinement, quotBlockProj, quotientBoxProjection, Prod.mk.injEq, liftBasisVariable] at h ⊢ <;> tauto

  -- Compare the original and switched lifts coordinate by coordinate.
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hs'
  have hWeights : ∀ α, s' α ≤ cap := fun α => Real.toNNReal_le_iff_le_coe.2 (hcap α)
  let W := carryDifferenceBlock (fun _ => ST.h) ST.D H Lt low
  let shiftedU (α : σ) (ω : DigitSampleSpace) :=
    U ω α - reduceBasisCoords basis (ST.intermModulus α) (π * liftModularBasisVector basis (combined ω α))
  let baseBox := w.weightedProjectiveBox ST.unshiftedLiftPair s' (fun α ω => U ω α)
  let shiftedBox := w.weightedProjectiveBox ST.unshiftedLiftPair s' shiftedU
  let quotientBox := w.weightedProjectiveBox ST.shiftedLiftPair s' (fun α ω => combined ω α)
  let moved := shiftCombinedBlock (fun _ => ST.h) ST.D combined W
  let target := assembleShiftedModulusCoords ST high H Lt
  let movedBox := w.weightedProjectiveBox ST.shiftedLiftPair s' (fun α ω => moved ω α)
  let targetBox := w.weightedProjectiveBox ST.shiftedLiftPair s' (fun α ω => target ω α)
  let κ (uy : (∀ α, modularBasisCoordinates w.D (ST.intermModulus α)) × (∀ α, modularBasisCoordinates w.D (ST.D α * ST.h ^ 2))) (α : σ) :=
    reduceBasisCoords basis (q α) (liftModularBasisVector basis (uy.1 α)) -
      reduceBasisCoords basis (q α) (π * liftModularBasisVector basis (uy.2 α))
  let κ' (gg : ST.StepTransferCoordTuple) (α : σ) :=
    reduceBasisCoords basis (q α) (liftModularBasisVector basis (gg.1 α)) -
      reduceBasisCoords basis (q α) (π * (ST.D α • liftModularBasisVector basis (gg.2.1 α)))
  let m (E : DigitSampleSpace → ∀ α, modularBasisCoordinates w.D (q α)) := spliceConfig w.W (fun α ω => E ω α) s'
  have hXκ : (fun ω => Z ω + κ (U ω, combined ω)) = X := by
    funext ω α
    exact (add_sub_assoc _ _ _).symm.trans (hCarry ω α).symm
  let original := fun ω => Z ω + κ (U ω, combined ω)
  have hUniformU := hUniformZUY.snd.joint_uniform_fst
  have hUniformY := hUniformZUY.snd.snd.joint_uniform_fst
  have hMoved : IsLocallyUniform moved := by
    unfold moved
    rw [← hMove]
    exact hUniformY.renameDigits switcher
  obtain ⟨hn1, hn2, hn3, hCarrySize, hNegPiLiftNormBound⟩ := field_scaled_error_le_of_lift_bounds ST hLog hHouse hW
  have hUY : IsLocallyUniform (commonRefinement U combined) :=
    locally_uniform_pair_iff.2 ⟨hUniformU, hUniformY, hUniformZUY.snd.indep_generated_of_disjoint_supports.mono
      (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h⟩
  have hSY : IsLocallyUniform (commonRefinement (fun o α => shiftedU α o) combined) :=
    hUY.shearTransform fun y => Equiv.subRight fun α =>
      reduceBasisCoords basis (ST.intermModulus α)
        (π * liftModularBasisVector basis (y α))
  have hShiftedU := hSY.joint_uniform_fst
  have hJoint : IsLocallyUniform fun o α => (Z o α, shiftedU α o, combined o α) := by
    apply zip_uniform (Y := fun o α => (shiftedU α o, combined o α))
    refine locally_uniform_pair_iff.2 ⟨hUniformZUY.joint_uniform_fst, zip_uniform hSY,
      hUniformZUY.indep_generated_of_disjoint_supports.mono (fun _ _ h => h) ?_⟩
    intro o o' h
    obtain ⟨hu, hy⟩ := Prod.mk.inj h
    funext α
    simp only [shiftedU, hu, (Prod.mk.inj hy).1]
  have hXY : ∀ α, IsLocallyUniform (commonRefinement (fun o => X o α) (fun o => combined o α)) :=
    uniform_at (zip_uniform (locally_uniform_pair_iff.2 ⟨hX, hUniformY,
      hv1.indep_generated_of_disjoint_supports.mono (fun _ _ h => congrArg Prod.fst h) hYFactor⟩))
  have hDetermined (α) : IsDeterminedBy (fun o => X o α)
      (fun o => (Z o α, shiftedU α o, combined o α)) := by
    intro o o' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hz, hu, hy⟩ := h
    dsimp only [shiftedU] at hu
    rw [hy, sub_left_inj] at hu
    show X o α = X o' α
    erw [hCarry, hCarry o', hz, hu, hy]
  have hLiftProb (α) : uniformEventProb (fun o =>
      w.liftBasisVariable indexedStep (fun o => X o α) o ≠ w.liftBasisVariable indexedStep (fun o => Z o α) o +
        w.liftBasisVariable indexedStep (shiftedU α) o) ≤ 4 * (sc.T ^ 40)⁻¹ := by
    set Q : ℝ := ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) with hQ
    have h3 : w.fieldConstant ^ 3 ≤ sc.T := (pow_le_pow_right₀ hb.one_le (by decide : 3 ≤ 10)).trans hW
    have hdT : d ≤ sc.T := hb.card_le.trans ((le_self_pow₀ hb.one_le (by decide : 10 ≠ 0)).trans hW)
    have hT0 : 0 < sc.T := by linarith
    have hu : (0 : ℝ) < ST.intermModulus α := Nat.cast_pos.mpr (NeZero.pos _)
    refine (ModularCarryProb.prob_lift_add_sub_mismatch_le basis
      (Z := fun o => Z o α) (X := fun o => X o α) (U := fun o => U o α)
      (t := fun o => π * liftModularBasisVector basis (combined o α)) (B := ⌊sc.T ^ 2 * Q⌋₊)
      (uniform_at hUniformZUY.joint_uniform_fst α) (uniform_at hUniformU α)
      (fun o => hCarry o α) (fun o => Nat.le_floor ?_)).trans ?_
    · refine (hb.basis_max_coeff_mul_le π _).trans ?_
      rw [sq sc.T]
      exact mul_le_mul (mul_le_mul h3 hHouse (NumberField.house_nonneg _) hT0.le)
        (by rw [hQ]
            exact_mod_cast (basis_max_coeff_lift_lt_modulus basis _).le) (Nat.cast_nonneg _) (by positivity)
    have hA : d * (2 * (⌊sc.T ^ 2 * Q⌋₊ : ℝ) / ST.intermModulus α) ≤ (sc.T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ hu]
      refine le_trans ?_ ((ST.four_cube_mul_coarse_le_tau α).trans
        (mul_le_mul_of_nonneg_right ST.τ''.2.2.2 hu.le))
      calc
        _ ≤ sc.T * (4 * (sc.T ^ 2 * Q)) := by gcongr <;> first | exact Nat.floor_le (by positivity) | norm_num
        _ = _ := by ring
    have hC : d * ((ST.intermModulus α : ℝ) / q α) ≤ (sc.T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ (hqpos α), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (ST.interm_mul_pow_le_q α)
      calc
        _ ≤ sc.T * ST.intermModulus α * sc.T ^ 40 := by gcongr
        _ = _ := by ring
    rw [mul_add]
    linarith [show 0 ≤ (sc.T ^ 40)⁻¹ by positivity]
  have hTarget : IsLocallyUniform target :=
    ModularCarryUniformity.uniform_shifted_combinedBlock (n := ST.D) hU.snd
  have hCarryProb (α) :
      uniformEventProb (fun o => moved o α ≠ target o α) ≤ 2 * (Fintype.card w.D : ℝ) / ST.h := by
    have hH := uniform_at hU.snd.snd.snd.joint_uniform_fst α
    refine le_trans (ModularCarryProb.prob_coords (D := w.D) (r := 1 / ST.h)
      (fun j o => moved o α j ≠ target o α j) (fun j => ?_) (fun o h => Function.ne_iff.mp h)) ?_
    · exact ScalarCarryProb.prob_scalar_carry_mismatch_le_inv (D := ST.D α)
        (V₀ := fun o => high o α j) (L := fun o => Lt o α j) (Y₀ := fun o => low o α j)
        (uniform_at hH j)
    · rw [← mul_div_assoc, mul_one]
      bound
  have hMovedProb (α) :
      uniformEventProb (fun o => renameDigits switcher X o α ≠ w.translateBasisVariable indexedStep
        (fun o => X o α) (fun o => -(π * w.liftBasisVariable indexedStep (fun o => W o α) o)) o) ≤
        (Fintype.card w.D : ℝ) / ST.h := by
    rw [← mul_one_div]
    refine ModularCarryProb.prob_twisted_shift_mismatch_le basis π
      (Y := fun o => combined o α) (W := fun o => W o α)
      (uniform_at hUniformY α) ?_ ?_
    · intro ω
      have eZ : Z (switcher.1.symm ω) α = Z ω α := congrFun (congrFun hFixZ ω) α
      have eU : U (switcher.1.symm ω) α = U ω α := congrFun (congrFun hFixU ω) α
      have eY := congrFun (congrFun hMove ω) α
      change combined (switcher.1.symm ω) α = _ at eY
      show X (switcher.1.symm ω) α = _
      erw [hCarry, eZ, eU, eY, hCarry ω]
      abel
    · have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
      push_cast
      field_simp
      exact le_rfl
  -- Each box is fixed by the stabilizer of the coordinates used to build it.
  have hFixedShifted : IsFixedOverVariable (commonRefinement U combined) shiftedBox := by
    refine (w.coordSupported_weightedProjectiveBox ST.unshiftedLiftPair s' hShiftedU).mono ?_
    intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    simp only [shiftedU, h1, h2]
  have hFixedMoved : IsFixedOverVariable (commonRefinement combined W) movedBox := by
    refine (w.coordSupported_weightedProjectiveBox ST.shiftedLiftPair s' hMoved).mono ?_
    intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α j
    simp only [shiftCombinedBlock, h1, h2]
  have hFixedTarget : IsFixedOverVariable G targetBox := by
    refine (w.coordSupported_weightedProjectiveBox ST.shiftedLiftPair s' hTarget).mono ?_
    intro ω ω' h
    exact congrArg (fun g =>
      assembleShiftedModulusCoords ST (fun _ => g.2.1) (fun _ => g.2.2.1) (fun _ => g.2.2.2) ω) h
  have hAction : switcher • quotientBox = movedBox :=
    (w.equivariant_weightedProjectiveBox ST.shiftedLiftPair s' switcher combined hUniformY).trans (by rw [hMove])
  have hContEps := hShift (fun α o => U o α) (fun α o => combined o α) (zip_uniform hUY)
  have hs0 (α) : 0 ≤ s α := (hs α).elim (fun h => h.ge)
    (fun h => (div_nonneg g.base_scale_pos.le (by linarith)).trans h.1)
  have hInitial : (∑ α, s α * logProfilePairing sc.n (S α).prefixAggregate (shiftedStepBoxProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
      Fintype.card σ * cap * (10000 * √(2 * sc.T) * (ST.refinedScale.e + stepTransferFanoError ST))) ≤
      conePairing (liftBox original) ((shiftedBox ⊞₂ quotientBox) ⊞₂ m Z) := by
    have hpg := w.sum_pairing_sub_err_le_conePairing_box ST.refinedBaseLiftPair hcRefined
      ST.unshiftedLiftPair ST.shiftedLiftPair hWeights (fun α ω => X ω α) (fun α ω => Z ω α) shiftedU
      (fun α ω => combined ω α) hJoint hDetermined hXY hn1 hLiftProb
    simpa only [original, hXκ, liftBox, boxDigitPatternLifts, ST.refinedBaseLift_eq, hs', Real.coe_toNNReal _ (hs0 _), ST.refinedScale_params_eq.2.1, stepTransferFanoError, ht2] using hpg
  have ho : dist (liftBox (renameDigits switcher original) ⊞₂ kernelPartitionFiltration w.W W)
      (liftBox original ⊞₂ kernelPartitionFiltration w.W W) ≤
      Fintype.card σ * (70 * ST.refinedScale.e + 40 * stepTransferFanoError ST) := by
    have hps := w.dist_box_product_approxPair_shift_le ST.refinedBaseLiftPair hcRefined
      (fun α ω => X ω α) (fun α ω => renameDigits switcher X ω α) (fun α ω => W ω α) hCarrySize
      (ModularCarryUniformity.uniform_coord_and_carryDiffBlock X Rx U high H Lt low hv1) (uniform_at (hX.renameDigits switcher)) (fun α d => -(π * liftModularBasisVector basis d)) hn1 hNegPiLiftNormBound (fun α => (hMovedProb α).trans hn2)
    simpa only [original, hXκ, liftBox, boxDigitPatternLifts, ST.refinedBaseLift_eq, stepTransferFanoError] using! hps
  have ho' : dist movedBox targetBox ≤ Fintype.card σ * cap * (20 * ST.refinedScale.e + 20 * stepTransferFanoError ST) := by
    unfold movedBox targetBox weightedProjectiveBox
    rw [mul_assoc]
    refine dist_boxes fun α => ?_
    rw [dist_scale_cone_points]
    exact mul_le_mul (NNReal.coe_le_coe.2 (hWeights α)) ((ST.shiftedLiftPair α).projectivePair_logPairing_bound w hcRefined
      (ST.shiftedLiftPair α) (uniform_at hMoved α) (uniform_at hTarget α) hn1
      ((uniformEventProb_lift_ne_le w _ _).trans ((hCarryProb α).trans hn3))) dist_nonneg cap.2
  have hNeg (B : DigitBlock) (hB : B.Is W) : -(∑ α, s α * logTotalValuation sc.n (shiftedStepBoxProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
      Fintype.card σ * cap * (400 * ST.refinedScale.e * sc.T ^ 2)) ≤ conePairing movedBox (B.negateInput w.W) := by
    have htop : B.top w.W = kernelPartitionFiltration w.W W := by
      rw [DigitBlock.top, kernelPartitionFiltration, hB]
    unfold movedBox weightedProjectiveBox
    rw [cone_pairing_comm]
    refine le_trans ?_ (pairing_finset_box_fold _ _ _)
    rw [neg_add, ← sub_eq_add_neg, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [cone_pairing_comm, cone_pairing_smul_left, Real.coe_toNNReal _ (hs0 α)]
    have h := (ST.shiftedLiftPair α).projective_radius_sq_le_of_entropy w hcRefined (uniform_at hMoved α) B (by
      rw [htop, norm_sq_partitionFiltration hB.localExpansion]
      refine (entropy_le_log_fintype_card hB.localExpansion).trans ?_
      rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (by intros
                                                            positivity)]
      refine (Finset.sum_le_sum (fun α _ => hCarrySize α)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
      bound)
    simp only [ST.refinedScale_params_eq.2.1, ht2] at h
    have he := ST.refinedScale.entropy_drop_pos
    linarith [mul_le_mul_of_nonneg_left h (hs0 α),
      mul_le_mul_of_nonneg_right (hcap α) (show 0 ≤ 400 * ST.refinedScale.e * sc.T ^ 2 by positivity)]
  have hShiftNorm : radialNorm ((baseBox ⊞₂ movedBox) ⊞₂ m Z) ≤ 10 * cap * √(Fintype.card σ * z) := by
    obtain ⟨h1, h2⟩ := radialNorm_unshifted_and_shifted_le ST hLevel hf hP hcard hs hcap hcapLe hqz hzT
      (fun α ω => U ω α) hUniformU (fun α ω => moved ω α) hMoved
    have hm : radialNorm (m Z) ≤ cap * √(Fintype.card σ * z) := by
      obtain ⟨hCoord, hI'⟩ := locally_uniform_pi_iff.1 hUniformZUY.joint_uniform_fst
      have hCI : radialNorm (m Z) ^ 2 ≤ (cap : ℝ) ^ 2 * (Fintype.card σ * z) := by
        rw [← cone_pairing_self, fourier_convolution_restriction w.W ⟨(2 : L), two_ne_zero, by norm_num⟩ hI' (fun α => (hCoord α).1) s' s']
        calc ∑ α, (s' α : ℝ) * s' α * DigitFiltrations.H (fun ω => Z ω α) ≤ ∑ _α : σ, (cap : ℝ) * cap * z := by
              refine Finset.sum_le_sum fun α _ => ?_
              rw [(hCoord α).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
              exact mul_le_mul (mul_le_mul (hWeights α) (hWeights α) (s' α).2 cap.2) (hqz α)
                (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (by positivity)
          _ = (cap : ℝ) ^ 2 * (Fintype.card σ * z) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
      have hm := Real.sqrt_le_sqrt hCI
      rw [Real.sqrt_sq (radial_norm_nonneg _), Real.sqrt_mul (sq_nonneg _)] at hm
      erw [Real.sqrt_sq cap.2] at hm
      exact hm
    have hSqrt : √(2 * Fintype.card σ * z) ≤ 2 * √(Fintype.card σ * z) := by
      rw [mul_assoc, Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (.inr one_le_two)) (Real.sqrt_nonneg _)
    have hR : 0 ≤ (cap : ℝ) * √(Fintype.card σ * z) := by positivity
    refine (DigitWindowLifts.projection_comparison_le _ _).trans
      ((add_le_add (DigitWindowLifts.projection_comparison_le _ _) hm).trans ?_)
    exact (add_le_add (add_le_add h1 h2) le_rfl).trans (by
      linarith! only [hR, mul_le_mul_of_nonneg_left hSqrt cap.2])
  -- Apply the shear inequality, then identify the reconstructed and bundled lifts.
  have key := place_pairing_lower_bound_of_shear hI p m (splice_regular_and_order_bounds s')
    (interpolated_family_le_partition hWeights) (fun E hE => isFiniteSupportImage_spliceConfig s' hE)
    liftBox hEqv hReplication
    Z G low U combined W hUniformZG hUniformZUY hUFactor hYFactor hWFactor
    (w.coordSupported_weightedProjectiveBox ST.unshiftedLiftPair s' hUniformU) hFixedShifted (w.coordSupported_weightedProjectiveBox ST.shiftedLiftPair s' hUniformY) hFixedMoved hFixedTarget
    (w.replicationBound_weightedProjectiveBox ST.unshiftedLiftPair s' hUniformU) (w.replicationBound_weightedProjectiveBox ST.unshiftedLiftPair s' hShiftedU) (w.replicationBound_weightedProjectiveBox ST.shiftedLiftPair s' hUniformY) (w.replicationBound_weightedProjectiveBox ST.shiftedLiftPair s' hMoved) (w.replicationBound_weightedProjectiveBox ST.shiftedLiftPair s' hTarget)
    κ κ' switcher hFixZ hFixU
    hSwitchBlock hAction hContEps hInitial ho ho' hNeg hShiftNorm
  have hM : m (fun ω => Z ω + κ' (G ω)) = spliceConfig w.W (fun α ω => X'' ω α) s' := by
    simp only [m]
    congr 1
    funext α ω
    simp only [Pi.add_apply, κ', X'', reconstructShiftedCoord]
    abel
  have hR : (baseBox ⊞₂ targetBox) ⊞₂ cap • kernelPartitionFiltration w.W G = bundledStepTransferLift ST cap G := rfl
  rw [hXκ, hM, hR] at key
  dsimp only [liftBox] at key
  have hepos := ST.refinedScale.entropy_drop_pos
  have hb := g.base_scale_pos
  have hNormMulErrLe := mul_le_mul_of_nonneg_right hn
    (show 0 ≤ Fintype.card σ * g.β / sc.T ^ 3 + Fintype.card σ * cap * (20 * ST.refinedScale.e + 20 * stepTransferFanoError ST) by positivity)
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith! only [key, hNormMulErrLe]

/-- Bounds the radial norm of a product approximate projective-pair filtration by 2 * √T * card(σ). -/
theorem radialNorm_product_approxPair_le (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (β : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α))
    (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (hX : IsLocallyUniform fun ω α => X α ω) :
    radialNorm (w.boxDigitPatternLifts J X) ≤ 2 * √sc.T * Fintype.card σ := by
  have h := dist_boxes (u := fun α => (J α).Y (X α)) (v := fun _ => 0) fun α =>
    (J α).radial_norm_le_support_radius w (uniform_at hX α)
  rwa [finset_box_fold_eq_zero (u := fun _ : σ => (0 : w.W.M.F)) (fun _ _ => rfl), mul_comm] at h

/-- Bounds the total amplification pairing error by N * k * (β / T + 400 * c * ε * cap * √z). -/
theorem amplification_pairing_error_budget_le {T N k z ε β ζ primeWeightCap δ fieldConstant : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ fieldConstant) (hConstantLeThreshold : fieldConstant ≤ T)
    (hCastLower : 1 ≤ k) (hk : k ≤ T) (hNormNonneg : 0 ≤ z) (hz : z ≤ T) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hN : T ^ 9 ≤ N)
    (hβ : N ≤ β) (window_error_nonneg : 0 ≤ ζ) (hζ : ζ ≤ 2 * √T * k) (hs0 : 0 ≤ primeWeightCap) (hδ : δ = 1 / (N * T ^ 5)) :
    N * k * β / (2 * T) + N * ((fieldConstant + 1) * (ε * √k) + δ) * (10 * min primeWeightCap (β * T) * √(k * z)) +
        (√N * (ζ + ((fieldConstant + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * (10 * min primeWeightCap (β * T) * √(k * z)) ≤
      N * k * (β / T + 400 * fieldConstant * ε * primeWeightCap * √z) := by
  have hζ0 := window_error_nonneg
  have hT0 : 0 < T := by linarith
  have hN1 : 1 ≤ N := (one_le_pow₀ (by linarith : 1 ≤ T)).trans hN
  have hN0 : 0 < N := by linarith
  have hb : 0 < β := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hd : 0 ≤ δ := by bound
  have hn := Real.sqrt_le_self_iff.mpr (Or.inr hN1)
  let M := 10 * min primeWeightCap (β * T) * √(k * z)
  have hm : 0 ≤ M := by positivity
  have hM : M ≤ 10 * (β * T) * T := by
    have hs : √(k * z) ≤ T := (Real.sqrt_le_left hT0.le).2 (by nlinarith)
    bound
  have hA : (N + √N) * (fieldConstant + 1) * (ε * √k) * M ≤
      N * k * (400 * fieldConstant * ε * primeWeightCap * √z) := by
    calc
      _ ≤ 2 * N * (20 * fieldConstant) * (ε * √k) * (10 * primeWeightCap * √(k * z)) := by
        bound
      _ = _ := by
        rw [Real.sqrt_mul hk0]
        grind
  have hB : √N * ζ * M ≤ N * k * β / (4 * T) := by
    have hs : 80 * √T * T ^ 3 ≤ √N := by
      rw [Real.le_sqrt (by positivity) hN0.le, mul_pow, mul_pow, Real.sq_sqrt hT0.le]
      nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (6400 : ℝ) ≤ T ^ 2) (pow_nonneg hT0.le 7)]
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) := by gcongr
      _ = (80 * √T * T ^ 3) * √N * (k * β) := by ring
      _ ≤ √N * √N * (k * β) := by gcongr
      _ = _ := by grind
  have hD : (N + √N + 32 * N ^ 2) * δ * M ≤ N * k * β / (4 * T) := by
    have h : N + √N + 32 * N ^ 2 ≤ 34 * N ^ 2 := by nlinarith
    calc
      _ ≤ 34 * N ^ 2 * δ * (10 * (β * T) * T) := by gcongr
      _ ≤ _ := by
        rw [hδ]
        field_simp
        nlinarith
  have e : N * k * (β / T) = N * k * β / (2 * T) + 2 * (N * k * β / (4 * T)) := by ring
  linarith

/-- Establishes polynomial-logarithmic height and square-root error bounds for the N-fold amplification step. -/
theorem amplification_height_and_error_bounds {N R T β G k ε δ fieldConstant : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hT : 100 ≤ T) (hc1 : 1 ≤ fieldConstant)
    (hConstantLeThreshold : fieldConstant ≤ T) (hExpOneLeBetaG : Real.exp 1 ≤ β * G) (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hδ : δ = 1 / (N * T ^ 5)) :
    2 * (N * (fieldConstant * R + 2)) ≤ (N * R * T) ^ 12 ∧
      2 * N * fieldConstant * (N * (fieldConstant * R + 2)) * Real.log (2 * (N * (fieldConstant * R + 2)) / δ) ≤ (N * R * T) ^ 12 ∧
      2 * N * fieldConstant * (N * (fieldConstant * R + 2)) * Real.log (2 * (N * (fieldConstant * R + 2)) / δ) ≤
        (N * R * T * Real.log (β * G)) ^ 12 ∧
      √N * ((fieldConstant + 1) * (ε * √k) + δ) + 5 * N * δ ≤ 4 * fieldConstant * (ε + 1 / T) * √(k * N) := by
  have ht : 0 < T := by linarith
  have hn : 0 < N := by linarith
  have hr : 0 < R := by linarith
  have hc : 0 < fieldConstant := by linarith
  have h4 : 36 ≤ T ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith : 1 ≤ T) (by decide))
  set A := N * (fieldConstant * R + 2)
  have ha : A ≤ 3 * (N * R * T) := by
    nlinarith [mul_le_mul_of_nonneg_right hConstantLeThreshold hr.le, show 2 ≤ 2 * (R * T) by nlinarith]
  have ha0 : 0 < A := by positivity
  have hlog : Real.log (2 * A / δ) ≤ 2 * A * (N * T ^ 5) := by
    rw [hδ, one_div, div_inv_eq_mul]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h : 2 * N * fieldConstant * A * Real.log (2 * A / δ) ≤ (N * R * T) ^ 12 := by
    calc
      _ ≤ 2 * N * fieldConstant * A * (2 * A * (N * T ^ 5)) := by gcongr
      _ ≤ 2 * N * T * (3 * (N * R * T)) * (2 * (3 * (N * R * T)) * (N * T ^ 5)) := by gcongr
      _ = 36 * (N ^ 4 * R ^ 2 * T ^ 8) := by ring
      _ ≤ T ^ 4 * (N ^ 12 * R ^ 12 * T ^ 8) := by bound
      _ = _ := by ring
  refine ⟨?_, h, h.trans ?_, ?_⟩
  · have hx : 100 ≤ N * R * T := by nlinarith [one_le_mul_of_one_le_of_one_le hN hR]
    have hx' := le_self_pow₀ (by linarith : 1 ≤ N * R * T) (by decide : 11 ≠ 0)
    nlinarith
  · exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity)
      ((Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hExpOneLeBetaG)).2 hExpOneLeBetaG)) _
  · have hd : 0 < δ := by simp_all
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr hN)
    have he : √N * δ + 5 * N * δ ≤ 4 * fieldConstant * (1 / T) * √(k * N) := by
      calc
        _ ≤ 6 * N * δ := by nlinarith
        _ = 6 / T ^ 5 := by grind
        _ ≤ 4 * 1 * (1 / T) * 1 := by field_simp
                                      linarith
        _ ≤ _ := by gcongr
                    exact Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hk hN)
    have he' := mul_le_mul_of_nonneg_right (show fieldConstant + 1 ≤ 4 * fieldConstant by linarith)
      (show 0 ≤ ε * √(k * N) by positivity)
    rw [Real.sqrt_mul (by linarith : 0 ≤ k)] at he he' ⊢
    linarith

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData L)

/-- Truncate and discretize using one prime fiber with Gaussian moment bounds. -/
theorem exists_finitelyGenerated_truncation {P : Nat.Primes} (hSp : P ∈ w.CoordinateSubspace)
    {e R B A T : ℝ} {y : w.W.M.F} (hy : w.IsRat y R B) {x : (w.A.res P).M.F}
    (hm : dist (w.reducedSubspaceHom P y) x ≤ e) (hsub : HasGaussianEvenMomentBounds x)
    (hnm : radialNorm x ≤ A * T) (hA : 1 ≤ A) (hT : 100 ≤ T) (hELeA : e ≤ A) :
    ∃ z : w.W.M.F, w.IsFinitelyGeneratedFiltration z ∧ IsBoundedIntegralFiltration z (⌈2 * A * T ^ 4⌉₊ + 4) ∧
      w.numberFieldFiltrationDegree z ≤ w.numberFieldFiltrationDegree y ∧
      dist z y ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
  classical
  have hApos : 0 < A := by linarith
  let a : ℝ≥0 := ⟨A * T ^ 4, by positivity⟩
  have ha : (a : ℝ) = A * T ^ 4 := rfl
  have htail : dist x (x.truncateRange a) ≤ A / T ^ 200 :=
    le_of_sq_le_sq ((hsub.opposite_truncation_dist_eq hnm (NNReal.coe_pos.1 (by rw [ha]
                                                                                positivity)) (k := 100) (by norm_num)).trans (by
      rw [ha]
      field_simp
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 192))) (by positivity)
  have ht : dist y (y.truncateRange a) ≤ 2 * e + A / T ^ 200 := by
    have heq : dist y (y.truncateRange a) = dist (w.reducedSubspaceHom P y) ((w.reducedSubspaceHom P y).truncateRange a) := by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [ValuedFiltration.dist_truncate_sq_eq_tail_integral, ValuedFiltration.dist_truncate_sq_eq_tail_integral,
        w.reduced_subspace_hom_eq_reduce hSp]
      have h : (w.reduceFiltration (w.selectedPair P hSp) y).slopeMeasure = y.slopeMeasure := by
        unfold NumberFieldLocalShuktaData.reduceFiltration SubspaceReduction.reduceFiltration
        exact ValuedFiltration.slope_measure_map_valuation_preserving _ _ _ _
      erw [h]
    rw [heq]
    have hl := (ValuedFiltration.lipschitzWith_truncate_range a).dist_le_mul x (w.reducedSubspaceHom P y)
    rw [NNReal.coe_one, one_mul, dist_comm x] at hl
    exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hm htail) (hl.trans hm)).trans (by linarith))
  have hmean := ValuedFiltration.abs_slope_moment_sub_le_dist (L := w.W.M.Sub Unit) w.W.mass (y.truncateRange a) y
  rw [hy.mean, sub_zero, dist_comm] at hmean
  have hc := Ext.IsRat.truncateRange (⟨hy.fin, hy.mean, hy.range, le_rfl⟩ : w.IsRat y R (w.numberFieldFiltrationDegree y)) a
  have hdiv := div_le_self hApos.le (one_le_pow₀ (by linarith : 1 ≤ T) (n := 200))
  have hpow : 3 ≤ T ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith : 1 ≤ T) (by decide))
  have hR' : (a : ℝ) + |(y.truncateRange a).slopeMoment| + 2 * 1 ≤ ((⌈2 * A * T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.le_ceil (2 * A * T ^ 4)]
  obtain ⟨z, hzf, hgrid, hdegree, hdist, -⟩ := Ext.IsRat.discretizeLevels hc one_pos hR'
  refine ⟨z, hzf, ⟨fun x => by simpa using hgrid.1 x, by simpa using hgrid.2.1,
    hgrid.2.2 _ (by simp)⟩, hdegree, ?_⟩
  refine (dist_triangle4 z (y.truncateRange a).centerBySlopeMoment (y.truncateRange a) y).trans ?_
  rw [dist_comm (y.truncateRange a) y, uniform_rank_bound_of_finite_probes (h := w.toNumberFieldLocalShuktaData), mul_div_assoc]
  linarith

/-- Transfers zero mean, nearby rational filtration, and prime-fiber approximation bounds under nonnegative scalar rescaling. -/
theorem rescaled_filtration_prime_approx (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, IsBoundedDecreasingDigitProfile sc.n (a i)) {V : ν → DigitSampleSpace → 𝓞 L} {x : w.W.M.F}
    (hx : w.HasCenteredDigitBoxLift sc a V x) {MatchesOrbitActivity : ℝ} (hWitnessEstimate : 0 ≤ MatchesOrbitActivity) :
    (MatchesOrbitActivity.toNNReal • x).slopeMoment = 0 ∧ w.HasNearbyRationalFiltration (MatchesOrbitActivity.toNNReal • x) (MatchesOrbitActivity * sc.G) (MatchesOrbitActivity * sc.G) (MatchesOrbitActivity * sc.e) ∧
      sc.ω.HasSmallExceptionalPrimeWeight (1 / 10) fun P =>
        ∀ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateGaloisResidueFamily P sc.n sc.τ E V →
          dist (w.reducedSubspaceHom P (MatchesOrbitActivity.toNNReal • x))
            (finsetBoxFold Finset.univ fun i => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n ((MatchesOrbitActivity.toNNReal • a) i) (E i)) ≤ MatchesOrbitActivity * sc.e := by
  classical
  obtain ⟨hIntegratedFormula, ⟨y, hy, hdy⟩, hProjectionGoodPrimeEstimate⟩ := hx
  have hc := Real.coe_toNNReal _ hWitnessEstimate
  refine ⟨?_, ⟨MatchesOrbitActivity.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [ValuedFiltration.slope_moment_smul, hIntegratedFormula, mul_zero]
  · simpa only [hc] using hy.smul MatchesOrbitActivity.toNNReal
  · rw [MetricCone.dist_scale_cone_points, hc]
    nlinarith
  · refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ hProjectionGoodPrimeEstimate le_rfl (fun P hP hQ E hE => ?_)
    have hm := ShuktaAnalysis.ShuktaAnalyticData.assemble_digit_box_smul w.toRationalShuktaData P (sc.ω.seven_le_supported_prime P hP) ha MatchesOrbitActivity.toNNReal (by convert hE.1)
    change dist _ (w.toRationalShuktaData.assembleDigitBox P sc.n (MatchesOrbitActivity.toNNReal • a) E) ≤ _
    rw [hm, reduced_subspace_hom_smul]
    refine (MetricCone.dist_scale_cone_points _ _ _).le.trans ?_
    bound

/-- Produces a prime-power modular approximation for the algebraic integer family at every prime in the support. -/
theorem exists_prime_mod_approx_for_setup {w : ShuktaAnalyticData L} {c : ℕ} (hc : 2 ≤ c) {sc : DigitApproximationScales} {g : IsScaledIntegral} (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (hω : w.HasFiniteSupportBound sc.ω) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType] {N : ℕ} [NeZero N]
    {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E shearProfileData.V := by
  classical
  intro P hP
  have hSp := hω hP
  obtain ⟨E, hUniform, hModApprox⟩ := shearProfileData.exists_residue_pattern_U P hP
  obtain ⟨hX, hZ, hXZ⟩ := locally_uniform_pair_iff.1 shearProfileData.unitIntervalMeasure
  have hV : ∀ i : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L),
      IsDeterminedBy (fun o => w.readIndexedCoordinate P sc.n (i.2 • w.liftBasisVariable 1 (shearProfileData.U i.1) o))
        (commonRefinement shearProfileData.T₀ shearProfileData.T₁) := by
    rintro ⟨γ, τ⟩ o o' h
    have he : shearProfileData.U γ o = shearProfileData.U γ o' := by
      cases γ with
      | inl a => exact shearProfileData.inl_factors_through_T0 a _ _ (congrArg Prod.fst h)
      | inr b => exact shearProfileData.inr_factors_through_T1 b _ _ (congrArg Prod.snd h)
    grind
  obtain ⟨⟨-, hInv⟩, -, -, hBeta, -⟩ := hScaleIntegralRegime.1
  have hT := sc.hundred_le_scale
  have hT1 : 1 ≤ sc.T := by linarith
  have hb := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ hT1).trans hBeta) hT1
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ≤ coordinateModuli (.inr shearProfileData.j) := by
    refine le_trans ?_ (shearProfileData.coord_modulus_bounds (.inr shearProfileData.j)).1
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (sc.has_bounded_filtration_support P hP).2 _) (le_self_pow₀ hb (by omega)) (by linarith) (by have := sc.seven_le_upperY
                                                                                                                                                    positivity)
  have hN := shearProfileData.base_modulus_N_bounds.1
  obtain ⟨E', hUniform', hLeft, hRight⟩ := exists_extended_uniform_mod_approx hZ.1 (by
    exact_mod_cast ((le_mul_of_one_le_right (by positivity) hb).trans hPQ).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT1)).trans hN)) (w.binaryFormBasisPolynomial 1)
    (fun τ' => (w.primePowerResidueHom P hSp sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
    (w.bijective_coordinate_prime_galois_eval hSp sc.n) hX hXZ hV (by convert hUniform)
  have hD :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by bound)).trans shearProfileData.card
  let idx : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) ≃ ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) :=
    ((Equiv.optionEquivSumPUnit _).prodCongr (Equiv.refl _)).trans ((Equiv.sumProdDistrib _ _ _).trans ((Equiv.refl _).sumCongr (Equiv.punitProd _ : Unit × _ ≃ _)))
  refine ⟨fun i => E' (idx i), ?_, ?_⟩
  · convert locally_uniform_comp_equiv hUniform' (Equiv.arrowCongr idx.symm (Equiv.refl _)) using 1
    rfl
  · rintro (_ | γ) τ'
    · refine le_trans (DigitProbability.uniform_event_prob_mono fun o ho => ⟨τ', ?_⟩) (hRight.trans (by
    have hb0 := g.base_scale_pos
    have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    refine le_trans ?_ (div_le_div_of_nonneg_right hInv (by norm_num : (0 : ℝ) ≤ 4))
    push_cast
    field_simp
    refine le_trans ?_ hN
    calc
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) * 4 := by
        rw [show ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) = sc.T * ((P : ℕ) : ℝ) ^ sc.n * g.β by ring]
        gcongr
      _ ≤ _ := mul_le_mul hPQ (le_trans (by linarith) (le_self_pow₀ hT1 (by omega))) (by norm_num) (by positivity)))
      intro hc'
      apply ho
      show E' (Sum.inr τ') o = w.readIndexedCoordinate P sc.n (τ' • liftModularBasisVector (w.binaryFormBasisPolynomial 1) (shearProfileData.X o))
      rw [hc', w.prime_power_residue_eq_tower_hom hSp]
      rfl
    · exact (hLeft (γ, τ')).trans (hModApprox γ τ')

end ShuktaAnalyticData

namespace ShearedNodeConstruction

variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)

def movedBoxCoordinate (v : ℤ) : DigitSampleSpace → modularBasisCoordinates w.D N :=
  w.translateBasisVariable 1 shearProfileData.X fun o => (v : 𝓞 L) * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o

private theorem indep_shift (v : ℤ) :
    Indep shearProfileData.X fun o => (v : 𝓞 L) * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o := by
  refine DigitProbability.indep_of_right_factor shearProfileData.unitIntervalMeasure.indep_generated_of_disjoint_supports fun o o' he => ?_
  simp [liftBasisVariable, shearProfileData.inr_factors_through_T1 shearProfileData.j o o' (congrArg Prod.snd he)]

/-- Bounds the probability that lifting the modularly sheared X differs from the exact algebraic integer linear combination. -/
theorem prob_shearedX_lift_mismatch_le (v : ℤ) {k : ℕ} (statusFlagWeight : |v| ≤ (k : ℤ) + 2) :
    uniformEventProb (fun o => w.liftBasisVariable 1 (movedBoxCoordinate shearProfileData v) o ≠ w.liftBasisVariable 1 shearProfileData.X o + (v : 𝓞 L) * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤
      Fintype.card w.D * ((((k + 2) * coordinateModuli (.inr shearProfileData.j) : ℕ)) : ℝ) / N := by
  let b := w.binaryFormBasisPolynomial 1
  refine prob_lift_translate_ne_add_le b shearProfileData.unitIntervalMeasure.joint_uniform_fst (indep_shift shearProfileData v) fun o =>
    Finset.sup_le fun i _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul,
    liftBasisVariable, liftModularBasisVector, b.repr_sum_self,
    Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (by linarith) (ZMod.val_lt _).le

end ShearedNodeConstruction

namespace GaloisShearLifts

open Classical in

/-- An approximate shear of the integral samples admits coupled modular digits whose filtration agrees with the shear at the distinguished automorphism. -/
theorem exists_shear_coupled_digit_samples (w : ShuktaAnalyticData L) (P : Nat.Primes) (hP : P ∈ w.CoordinateSubspace) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i))
    (heq : ∀ τ', τ' ≠ indexedStep → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L) {τ τ₀ τ' : ℝ}
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : w.IsApproximateGaloisResidueFamily P n τ E V)
    (u : 𝓞 L) {V₀ : DigitSampleSpace → 𝓞 L} (hShearMismatchProb : uniformEventProb (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀)
    (hτ' : 2 * τ + τ₀ ≤ τ') (hτ : 0 ≤ τ) :
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n),
      w.IsApproximateGaloisResidueFamily P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) ∧
      w.toRationalShuktaData.assembleDigitBox P n b E' =
        w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (w.readIndexedCoordinate P n (indexedStep • u))) := by
  let c (t : L ≃ₐ[ℚ] L) := w.readIndexedCoordinate P n (t • u)
  -- Shear exactly the embeddings in T. Each insertion changes one coordinate.
  let H (T : Finset (L ≃ₐ[ℚ] L)) (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (o : DigitSampleSpace) :=
    if i.1 = none ∧ i.2 ∈ T then E i o + c i.2 * E (some (.inr j), i.2) o else E i o
  have step (T : Finset (L ≃ₐ[ℚ] L)) (t) (ht : t ∉ T) :
      H (insert t T) = shearResidueTuple (H T) (none, t) (some (.inr j), t) (c t) := by
    funext ⟨a, r⟩ o
    by_cases e : r = t
    · subst r
      cases a <;> simp [H, shearResidueTuple, ht]
    · simp [H, shearResidueTuple, e]
  have base : H {indexedStep} = shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (c indexedStep) := by
    simpa [show H ∅ = E by aesop] using step ∅ indexedStep (by simp)
  let S := w.toRationalShuktaData.sys P h7
  -- At all other embeddings the equal profiles make the shear preserve the box.
  have key (T : Finset (L ≃ₐ[ℚ] L)) (ht : indexedStep ∉ T) :
      (IsLocallyUniform fun o i => H (insert indexedStep T) i o) ∧
      Cone.assembleDigitBox S n b (fun o i => H (insert indexedStep T) i o) =
        Cone.assembleDigitBox S n b (fun o i => H {indexedStep} i o) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨?_, rfl⟩
      rw [insert_empty_eq, base]
      exact uniform_sheared_coords (by simp) (by convert hE.1) _
    | @insert t T h ih =>
      simp at ht
      obtain ⟨hu, he⟩ := ih ht.2
      rw [Finset.insert_comm, step _ _ (by grind)]
      have ne : ((none, t) : Option (σ₀ ⊕ σ₁) × _) ≠ (some (.inr j), t) := by simp
      refine ⟨uniform_sheared_coords ne hu _, Eq.trans ?_ he⟩
      convert Cone.digit_box_eq_of_dominated_shear S hb ne 0
        (fun m μ _ => by grind) 1 (c t) hu using 2
      funext o i
      by_cases hi : i = (none, t) <;> simp [shearResidueTuple, hi]
  have hall := key _ (Finset.notMem_erase indexedStep Finset.univ)
  rw [Finset.insert_erase (Finset.mem_univ _), base] at hall
  refine ⟨H Finset.univ, ⟨by convert hall.1, ?_⟩, ?_⟩
  · rintro (_ | a) t
    · rw [two_mul] at hτ'
      refine le_trans (ScalarCarryProb.uniformEventProb_mono_of_imp ?_)
        ((ModularCarryProb.prob_or (ModularCarryProb.prob_or (hE.2 none t)
          (hE.2 (some (.inr j)) t)) hShearMismatchProb).trans hτ')
      intro o ho
      by_contra! bad
      obtain ⟨⟨h1, h2⟩, h3⟩ := bad
      apply ho
      simp [H, c, h1, h2, h3, smul_mul', map_add, w.prime_power_residue_mul hP]
    · have := (uniform_event_prob_nonneg _).trans hShearMismatchProb
      simpa [H] using (hE.2 (some a) t).trans (show τ ≤ τ' by linarith)
  · simp [ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice _ P h7]
    aesop

end GaloisShearLifts

open ShearedNodeConstruction
open Classical in

/-- Constructs a finitely generated filtration approximating a single-embedding sheared digit filtration at almost all primes. -/
theorem exists_finitelyGenerated_sheared_node {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (hH : HasStepDigitPatternLifts L) :
    ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c' sc g → w.HasFiniteSupportBound sc.ω →
      w.fieldConstant ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
      (N : ℕ) [NeZero N] (coordinateModuli : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c' σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli),
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, |v| ≤ (k : ℤ) + 2 →
    ∃ z : w.W.M.F, w.IsFinitelyGeneratedFiltration z ∧ IsBoundedIntegralFiltration z (⌈2 * shearProfileData.MatchesOrbitActivity * sc.T ^ 4⌉₊ + 4) ∧ w.numberFieldFiltrationDegree z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.HasSmallExceptionalPrimeWeight (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
          w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E shearProfileData.V →
          dist (w.reducedSubspaceHom P z) (w.toRationalShuktaData.assembleDigitBox P sc.n shearProfileData.b
            (shearResidueTuple E (none, shearProfileData.τ) (some (.inr shearProfileData.j), shearProfileData.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤
            g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, hLifts⟩ := hH 200
  refine ⟨3 * cH + 1001, by omega, ?_⟩
  intro w sc g hWindow hIn hc σ₀ σ₁ _ _ _ _ FirstLabelType SecondLabelType _ _ _ _ N _ q _ data k hk v hvBound
  obtain ⟨⟨he, -⟩, -, -, hScale, hlo, hΛ, -, -, -⟩ := hWindow.1
  have hT := sc.hundred_le_scale
  have hTpos : 0 < sc.T := by linarith
  have hT1 : 1 ≤ sc.T := by linarith
  have hScale200 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ hT1 (by omega)) hScale
  have hBeta := le_trans (one_le_pow₀ hT1) hScale200
  have hBT := one_le_mul_of_one_le_of_one_le hBeta hT1
  have hScaleLower := data.beta_le_scale
  have hScaleUpper := data.scale_le_beta_mul_sq
  have hActivity : 0 ≤ data.MatchesOrbitActivity := by linarith
  have hCoe := Real.coe_toNNReal _ hActivity
  have h1000 : 1000 ≤ 3 * cH + 1000 := by omega
  have hGal : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_basis_index_eq_finrank, ← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  let Index := Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)
  have hIndex : (Fintype.card Index : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, hGal]
    push_cast
    linarith [data.card]
  have hCard : 1 ≤ Fintype.card Index := Fintype.card_pos
  have hCardReal : (1 : ℝ) ≤ Fintype.card Index := by simp_all
  have hDT :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by bound)).trans data.card
  have hc0 := le_trans (Nat.cast_nonneg _) w.card_basis_index_le_field_constant
  have hSeven := sc.ω.seven_le_supported_prime
  let modulus (a : Option (σ₀ ⊕ σ₁)) := a.elim N q
  have hne (a) : NeZero (modulus a) := by cases a <;> simp only [modulus, Option.elim] <;> infer_instance
  let label : ∀ a, DigitSampleSpace → modularBasisCoordinates w.D (modulus a)
    | none => movedBoxCoordinate data v
    | some i => data.U i
  have hUniform : ∀ a, IsLocallyUniform (label a)
    | none => (Indep.shearTransform data.unitIntervalMeasure.joint_uniform_fst (indep_shift data v) fun u =>
        Equiv.addRight (reduceBasisCoords (w.binaryFormBasisPolynomial 1) N u)).1
    | some i => data.uniform_coord_U i
  have hMod (a) : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (modulus a : ℝ) ∧ (modulus a : ℝ) ≤ Real.exp sc.T := by
    have h : sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1001) ≤ (modulus a : ℝ) ∧
        (Fintype.card w.D : ℝ) * Real.log (modulus a) ≤ sc.T := by
      cases a with
      | some i => exact data.coord_modulus_bounds i
      | none =>
        refine ⟨(data.coord_modulus_bounds (.inr data.j)).1.trans ?_, data.base_modulus_N_bounds.2⟩
        exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT1)).trans data.base_modulus_N_bounds.1
    exact ⟨modulus_lower_bound_mono (by omega) hWindow.1 h.1, (Real.log_le_iff_le_exp (by exact_mod_cast NeZero.pos (modulus a))).1
      (StepTransferNormBounds.le_of_card_basis_mul_le w (Real.log_natCast_nonneg _) h.2)⟩
  let J (i : Index) :=
    Classical.choice (hLifts w i.2 sc g (HasAccurateFieldWindow.mono w (by omega) hWindow).2 (data.a i) (modulus i.1) (data.prefixAggregate i) (data.is_step_profile i)
      (data.le_one i) (hMod i.1).1 (hMod i.1).2)
  have hbpos := g.base_scale_pos
  obtain ⟨-, ⟨y, hyR, -, hShiftInv⟩, -⟩ := w.exists_isRat_near_weighted_galois_box (δ := (sc.T ^ 200)⁻¹) J data.prefixAggregate
    label hUniform (fun _ => 1) (fun _ => le_rfl)
    (N := Fintype.card Index) le_rfl hCard (one_le_pow₀ hT1) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hT1)) (by positivity) (by positivity) hIn
    (prime_weight_threshold_le_lambda hT hBeta hCardReal hIndex (Nat.cast_nonneg _) hDT hc0 hc (le_trans (pow_le_pow_right₀ hBT (by omega)) hΛ))
  simp only [one_mul] at hShiftInv
  have hTransfer := transfer_shift_invariance.smul w data.prefixAggregate hShiftInv data.MatchesOrbitActivity.toNNReal
  have hy1 := IsRat.smul_with_scaled_bounds hyR data.MatchesOrbitActivity.toNNReal
  have hb : ∀ i, IsBoundedDecreasingDigitProfile sc.n (data.b i) := fun i =>
    IsBoundedDecreasingDigitProfile.smul (data.prefixAggregate i) data.MatchesOrbitActivity.toNNReal
  have hError : (Fintype.card w.D : ℝ) * ((((k + 2) * q (.inr data.j) : ℕ)) : ℝ) / N ≤ 3 * (sc.T ^ 939)⁻¹ := by
    have hD0 : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_basis_index_pos
    push_cast
    rw [mul_comm (Fintype.card w.D : ℝ), ← div_div_eq_mul_div]
    refine shear_modulus_ratio_le_inv_pow hT h1000 hk (by exact_mod_cast NeZero.pos _) ?_
    rw [le_div_iff₀ hD0]
    refine le_trans (mul_le_mul_of_nonneg_left hDT (by positivity)) ?_
    rw [mul_assoc, ← pow_succ]
    exact data.base_modulus_N_bounds.1
  have couple (P : Nat.Primes) (hP : P ∈ sc.ω.S) E (hE : w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E data.V) :=
    GaloisShearLifts.exists_shear_coupled_digit_samples w P (hIn hP) (hSeven P hP)
      data.j data.τ data.b hb
      (fun t ht => by funext m μ
                      simp [SingleShearTransferDatum.b, data.eq t ht])
      data.V E hE (v : 𝓞 L) (V₀ := w.liftBasisVariable 1 (movedBoxCoordinate data v))
      (prob_shearedX_lift_mismatch_le data v hvBound) (τ' := (sc.T ^ (4 * 200 + 4))⁻¹)
      (by linarith [combined_shear_error_le_inv_pow hT sc.mismatch_tolerance_pos.le (tau_le_inv_pow_thousand hT (by omega : 1000 ≤ 3 * cH + 1001) sc.entropy_drop_pos he sc.mismatch_le_error_ratio_pow) hError])
      (by have := sc.mismatch_tolerance_pos
          positivity)
  have labels : (fun α => w.liftBasisVariable 1 (label α)) =
      (fun α => Option.elim α (w.liftBasisVariable 1 (movedBoxCoordinate data v)) fun γ => data.V (some γ)) := by
    funext a
    cases a <;> rfl
  obtain ⟨hDefect, hSmallUpper⟩ := mul_quarter_defect_le_inv_pow_nineteen hT hIndex
  obtain ⟨he1, hfin⟩ := truncation_dist_budget_le hT (Nat.cast_nonneg _) hIndex hScale200 hScaleUpper
  obtain ⟨P, hP, hQ⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists _ hTransfer (hDefect.trans_lt hSmallUpper)
  obtain ⟨E, hE⟩ := ShuktaAnalyticData.exists_prime_mod_approx_for_setup (by omega) hWindow hIn data P hP
  obtain ⟨F, hf, -⟩ := couple P hP E hE
  rw [← labels] at hf
  have h7 := hSeven P hP
  have hu : IsLocallyUniform (fun o i => F i o) := by convert hf.1
  have hsub : HasGaussianEvenMomentBounds (w.toRationalShuktaData.assembleDigitBox P sc.n data.b F) := by
    rw [ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice _ P h7]
    intro m
    rw [((w.toRationalShuktaData.core P).core_map_preserves_law_mean _).1,
      ((w.toRationalShuktaData.core P).core_map_preserves_pairing_norm _ 0).2]
    exact Cone.digit_box_even_moment_le_gaussian (w.toRationalShuktaData.sys P h7) hb hu m
  obtain ⟨z, hfg, hbounded, hdegree, hzy⟩ :=
    w.exists_finitelyGenerated_truncation (hIn hP) hy1 (hQ F hf) hsub (by
    refine (w.toRationalShuktaData.radial_norm_digit_box_le P h7 hb (ϱ := data.MatchesOrbitActivity.toNNReal)
      (fun i μ _ => mul_le_of_le_one_right (by positivity) (data.le_one i 0 μ)) hu).trans ?_
    rw [hCoe, mul_assoc (Fintype.card _ : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hActivity
    have hp : (1 : ℝ) ≤ (P : ℕ) := by bound
    have hn := (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith : 0 < ((P : ℕ) : ℝ)) (sc.has_bounded_filtration_support P hP).2) (Nat.cast_nonneg _)).trans sc.depth_mul_log_endpoint_le
    exact (Real.sqrt_le_sqrt (mul_le_mul hIndex hn (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp))
      hTpos.le)).trans_eq (Real.sqrt_mul_self hTpos.le)) (hBeta.trans hScaleLower) hT
      (by rw [hCoe]
          bound)
  refine ⟨z, hfg, hbounded, ?_, ?_⟩
  · refine hdegree.trans (hy1.ht.trans ?_)
    rw [hCoe]
    refine le_trans (scaled_height_param_pow_le hT hBeta hCardReal hIndex hc0 hc hActivity hScaleUpper) ?_
    exact pow_le_pow_right₀ hBT (by omega)
  · refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ hTransfer hDefect (fun P hP hQ E hE => ?_)
    obtain ⟨F, hf, eq⟩ := couple P hP E hE
    rw [← labels] at hf
    have hd := hQ F hf
    change dist _ (w.toRationalShuktaData.assembleDigitBox P sc.n data.b F) ≤ _ at hd
    have hv : data.τ • (v : 𝓞 L) = (v : 𝓞 L) := by rw [← zsmul_one, smul_comm, smul_one]
    rw [eq, hv, w.prime_power_residue_intCast (hIn hP), hCoe] at hd
    rw [hCoe] at hzy
    refine (dist_triangle _ _ _).trans ((add_le_add (w.dist_reduced_subspace_hom_le P z _) hd).trans ?_)
    linarith

/-- Computes the adelic error weight governing exceptional primes for an integral projective node configuration. -/
def integralNodeErrorWeight (w : ShuktaAnalyticData L) {k : ℕ} (E : w.IntegralNumberFieldNodeFamily k) : ℝ :=
  2 * E.totalWindowRadius * (∑ v, w.numberFieldFiltrationDegree (E.z v) + w.fieldConstant * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius))

open Classical in

/-- Compares the global projective filtration norm squared with prime-fiber projective convolutions at almost all primes. -/
theorem projectiveConv_norm_sq_prime_comparison (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {k : ℕ} (E : w.IntegralNumberFieldNodeFamily k) :
    (∀ (P : Nat.Primes) (hP : P ∈ w.CoordinateSubspace) (nd : Fin k → OnePoint (primeFieldAlgClosure P)), Function.Injective nd →
      (∀ v, mappedFirstRowForm (w.ι P hP) (E.integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0) → ∀ (z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reducedSubspaceHom P (E.z v)) → ∀ (s : OnePoint (primeFieldAlgClosure P)) (p : L × L), p ≠ 0 →
        radialNorm ((E.h w.W.mass).evaluationFiber p) ^ 2 ≤ radialNorm (projectiveConv (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.HasSmallExceptionalPrimeWeight (2 * (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E / ω.Λ) fun P => ∀ hP : P ∈ w.CoordinateSubspace,
      ∀ nd : Fin k → OnePoint (primeFieldAlgClosure P), Function.Injective nd →
      (∀ v, mappedFirstRowForm (w.ι P hP) (E.integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0) → ∀ (z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reducedSubspaceHom P (E.z v)) → ∀ (s : OnePoint (primeFieldAlgClosure P)) (p : L × L), p ≠ 0 →
        radialNorm (projectiveConv (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ radialNorm ((E.h w.W.mass).evaluationFiber p) ^ 2 + 1 := by
  obtain ⟨squaredNormExcess, hNonneg, hsum, hReductionComparison⟩ := w.uniform_field_degree_estimates.goodReduction E
  have key : ∀ P (hP : P ∈ w.CoordinateSubspace) (nd : Fin k → _), Function.Injective nd →
      (∀ v, mappedFirstRowForm (w.ι P hP) (E.integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0) →
      ∀ (z : _ → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reducedSubspaceHom P (E.z v)) → ∀ s (p : L × L), p ≠ 0 →
        radialNorm (projectiveConv (P : ℕ) (Finset.univ.image nd) z s) ^ 2 =
          radialNorm ((E.h w.W.mass).evaluationFiber p) ^ 2 + 2 * squaredNormExcess (w.selectedPair P hP) := by
    intro P hP nd hnd hRow z hz s p hp
    let pr := w.selectedPair P hP
    let E' : DivisorFiltrationData (w.A.res P).M k :=
      { g := fun v => (E.integralNodeMatrices v).map (w.ι P hP)
        det := fun v => (det_map_eq_one_of_det_eq_one _ _ (E.one v)).trans_ne one_ne_zero
        pairwise_distinct_directions := by
          have row (v : Fin k) : ∃ a : primeFieldAlgClosure P, a ≠ 0 ∧
              (E.integralNodeMatrices v).map (w.ι P hP) 0 = a • projectiveChartMatrix (nd v) 0 := by
            obtain ⟨a, ha⟩ := CompletedFamilyMaps.exists_smul_first_row_of_annihilates
              (r := (E.integralNodeMatrices v).map (w.ι P hP) 0) (s := nd v) (hRow v)
            refine ⟨a, ?_, ha⟩
            rintro rfl
            have hd := det_map_eq_one_of_det_eq_one (w.ι P hP) _ (E.one v)
            rw [Matrix.det_fin_two, ha] at hd
            simp at hd
          intro u v h
          obtain ⟨a, ha, hu⟩ := row u
          obtain ⟨b, hb, hv⟩ := row v
          simp only [hu, hv, Pi.smul_apply, smul_eq_mul]
          rw [mul_mul_mul_comm, mul_mul_mul_comm a _ b]
          exact (mul_right_injective₀ (mul_ne_zero ha hb)).ne (ConvolutionApproximation.node_first_rows_pairwise_independent (hnd.ne h))
        z := fun v => w.reduceFiltration pr (E.z v)
        R := E.R
        int := fun v => by rw [← w.reduced_subspace_hom_eq_reduce hP]
                           exact w.reduced_subspace_hom_preserves_level hP (E.int v) }
    rw [projective_conv_eq_divisor_fiber (P : ℕ) _ z s E' nd (fun v => by simp) hRow
      (fun v => by rw [hz v, w.reduced_subspace_hom_eq_reduce hP])]
    exact (hReductionComparison pr E' ⟨fun v => rfl, fun v => rfl, rfl⟩).1 p _ hp (projective_real_coordinates_ne_zero s)
  refine ⟨fun P hP nd hnd hRow z hz s p hp => ?_, ?_⟩
  · grind
  · let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.CoordinateSubspace then squaredNormExcess (w.selectedPair P hP) else 0
    have hWeight : ∑ P ∈ ω.S, g P * Real.log P ≤ Fintype.card w.D * integralNodeErrorWeight w E := by
      let pa : ω.S → LiftedFiltration L := fun P => w.selectedPair P.1 (hω P.2)
      have hpa : Function.Injective pa := fun _ _ h => Subtype.ext (congrArg (fun r : LiftedFiltration L => r.1.P) h)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum (ω.S.attach.image pa)) (Nat.cast_nonneg _))
      rw [Finset.sum_image hpa.injOn, Finset.mul_sum, ← Finset.sum_attach ω.S (fun P => g P * Real.log P)]
      refine le_of_eq (Finset.sum_congr rfl fun P _ => ?_)
      simp only [g, dite_eq_left, hω P.2]
      have hd : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_basis_index_pos
      change squaredNormExcess (pa P) * Real.log P.1 = _ * (squaredNormExcess (pa P) * (Real.log P.1 / Fintype.card w.D))
      field_simp
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω
      (PrimeWeightDistribution.exceptional_weight_le_of_log_sum ω g (by grind) (K := 1 / 2) (by norm_num) hWeight)
      (le_of_eq (by ring)) ?_
    grind

namespace FrobeniusPairingEstimates

variable (h : NumberFieldLocalShuktaData L) (p : LiftedFiltration L)

/-- Reduction preserves compatibility with the opposite pair, the pairing with its first member, and box addition by that member. -/
theorem reduce_compatible_box_and_pairing {u u' y : h.W.M.F} (hu : IsFiniteSupportFiltrationImage h u) (hu' : IsFiniteSupportFiltrationImage h u')
    (hPreservedCondition : ValuedFiltration.IsOppositeFiltration u u') (h0 : u ⊞₂ u' = 0) (hk : ValuedFiltration.IsSplitAlongFiltration u u' y)
    (hr : ValuedFiltration.IsOppositeFiltration (h.reduceFiltration p u) (h.reduceFiltration p u')) :
    ValuedFiltration.IsSplitAlongFiltration (h.reduceFiltration p u) (h.reduceFiltration p u') (h.reduceFiltration p y) ∧ conePairing (h.reduceFiltration p y) (h.reduceFiltration p u) = conePairing y u ∧
      h.reduceFiltration p (y ⊞₂ u) = h.reduceFiltration p y ⊞₂ h.reduceFiltration p u := by
  have key : ∀ a b : h.W.M.F, conePairing a b ≤ conePairing (h.reduceFiltration p a) (h.reduceFiltration p b) :=
    fun a b => (ValuedFiltration.pairing_le_map_and_radial_norm_eq _ (h.res p).reduction_preserves_rank (h.res p).red_top_eq_top a b).1
  have hsum := (hPreservedCondition.is_split_along_iff_pairing_sum_zero y).1 hk
  have hle := hr.pairing_opposite_add_nonpos (h.reduceFiltration p y)
  have h1 := key y u
  have h2 := key y u'
  have hip : conePairing (h.reduceFiltration p y) (h.reduceFiltration p u) = conePairing y u := by linarith
  refine ⟨(hr.is_split_along_iff_pairing_sum_zero _).2 (by linarith), hip, ?_⟩
  exact ValuedFiltration.map_box_of_pairing_eq _ (h.res p).reduction_preserves_rank (h.res p).red_top_eq_top y u hip

theorem rational_filtration_pairing_bound {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) : h.reduceFiltration p (kernelPartitionFiltration h.W Z) = kernelPartitionFiltration (h.A.res p.1.P) Z :=
  NumberFieldLocalShuktaData.reduce_realized_filtration h p _ (kernel_partition_admissible_of_local integerNodeProjectiveConv)

theorem reduce_block_top_eq (B : DigitBlock) : h.reduceFiltration p (B.top h.W) = B.top (h.A.res p.1.P) := by
  rw [DigitBlock.partition_filtration_eq_box_complement (W := h.W),
    DigitBlock.partition_filtration_eq_box_complement (W := h.A.res p.1.P),
    FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration,
    NumberFieldLocalShuktaData.reduceFiltration_dist_eq, rational_filtration_pairing_bound h p (local_restrict_digit_coordinates _)]

theorem reduce_block_opposite_eq (B : DigitBlock) : h.reduceFiltration p (B.negateInput h.W) = B.negateInput (h.A.res p.1.P) := by
  unfold DigitBlock.negateInput digitSupportComplement
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration,
    NumberFieldLocalShuktaData.reduceFiltration_dist_eq,
    NumberFieldLocalShuktaData.reduce_realized_filtration h p _ (digit_complement_input_admissible _)]

theorem reduced_scaled_block_pair_is_opposite (B : DigitBlock) (c : ℝ≥0) :
    ValuedFiltration.IsOppositeFiltration (h.reduceFiltration p (c • B.top h.W)) (h.reduceFiltration p (c • B.negateInput h.W)) := by
  simp [NumberFieldLocalShuktaData.reduceFiltration, SubspaceReduction.reduceFiltration_box_eq]
  rw [← NumberFieldLocalShuktaData.reduceFiltration, ← NumberFieldLocalShuktaData.reduceFiltration, reduce_block_top_eq, reduce_block_opposite_eq]
  exact (DigitBlock.opposite_pairs (W := h.A.res p.1.P) B).smul c

end FrobeniusPairingEstimates

/-- Constructs a finitely generated filtration approximating a scaled partition filtration globally and at every prime reduction. -/
theorem exists_finitely_gen_approx_partition (w : ShuktaAnalyticData L) {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : Shukta.DigitFiltrations.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : w.W.M.F, w.IsFinitelyGeneratedFiltration y ∧ IsBoundedIntegralFiltration y R₀ ∧ w.numberFieldFiltrationDegree y ≤ w.fieldConstant * (t * σ + t + 1) ∧
      dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      (∀ p : LiftedFiltration L, dist (w.reduceFiltration p y) (t.toNNReal • kernelPartitionFiltration (w.A.res p.1.P) Z) ≤ 3) ∧
      ∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P y) (t.toNNReal • kernelPartitionFiltration (w.A.res P) Z) ≤ 3 := by
  have htpos : (0 : ℝ) < t := by linarith
  obtain ⟨base, hbase, hdist, -⟩ := exists_rational_partition_approx w integerNodeProjectiveConv hσ
    (by positivity) ((div_le_one htpos).2 ht) hH
  obtain ⟨z, N, hf, hN, hSize, -, hD, hApprox⟩ := exists_scaled_grid_approx_of_is_rat w hbase ht
  rw [one_div, div_inv_eq_mul] at hSize
  have hglobal : dist z (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 := by
    refine (dist_triangle _ (t.toNNReal • base) _).trans ?_
    rw [MetricCone.dist_scale_cone_points, Real.coe_toNNReal _ htpos.le]
    exact (add_le_add hApprox (mul_le_mul_of_nonneg_left hdist htpos.le)).trans (by grind)
  have hReduced (p : LiftedFiltration L) :
      dist (w.reduceFiltration p z) (t.toNNReal • kernelPartitionFiltration (w.A.res p.1.P) Z) ≤ 3 := by
    rw [← FrobeniusPairingEstimates.rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p integerNodeProjectiveConv]
    simpa only [NumberFieldLocalShuktaData.reduceFiltration, SubspaceReduction.reduceFiltration_box_eq] using
      (w.toNumberFieldLocalShuktaData.reduceFiltration_inner_eq p _ _).trans hglobal
  refine ⟨z, hf, hN.mono (by exact_mod_cast (show (N : ℝ) ≤ R₀ by linarith)), hD.trans ?_, hglobal, hReduced, fun P hP => ?_⟩
  · have := le_trans (Nat.cast_nonneg _) w.card_basis_index_le_field_constant
    nlinarith
  · rw [reduced_subspace_hom_eq_reduce w hP]
    aesop

namespace GaloisShearLifts

theorem subgrad_le_of_step_shift_bound {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 1000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have hPenaltyNonneg := lt_of_lt_of_le (by positivity) hΛ
  refine (div_le_div_of_nonneg_right hN (by positivity)).trans ?_
  field_simp
  have h3 := pow_le_pow_left₀ (by norm_num) hX 3
  nlinarith

theorem int_node_matrix_entry_bound (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperUnipotentShearMatrix ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l <;> [use 1; use -c; use 0; use 1] <;> simp [upperUnipotentShearMatrix]

theorem house_int_cast_natAbs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  simp

theorem le_one_of_sq_le_half {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem shear_matrix_annihilates_affine_node {K : Type} [Field K] (f : 𝓞 L →+* K) (c : ℤ) :
    mappedFirstRowForm f (upperUnipotentShearMatrix ((c : ℤ) : 𝓞 L)) (PolynomialFiltrations.toRealCoordinates (((c : K)) : OnePoint K)) = 0 := by
  simp [mappedFirstRowForm, upperUnipotentShearMatrix, PolynomialFiltrations.toRealCoordinates]

theorem exists_scale_budget {k rowKernel R B T fieldConstant hSpectralSequenceData hMirrorOddToEven Hn hu BucketPayloadArray : ℝ} (hk : 3 ≤ k) (hStructuralCompatibility : rowKernel = 0 ∨ 1 ≤ rowKernel) (hMaxNodeRadiusLe : rowKernel ≤ R)
    (hB0 : 0 ≤ B) (hT : 1 ≤ T) (data_const_le_T : fieldConstant ≤ T) (hChosenConstantNonneg : 0 ≤ hSpectralSequenceData) (hComparisonLowerBound : 1 ≤ hMirrorOddToEven) (hcard : hSpectralSequenceData * hMirrorOddToEven ≤ T)
    (hOneLeHouseBound : 1 ≤ Hn) (hLogCombinedHeightLe : Real.log Hn ≤ 2 * T + 1) (hu0 : 0 ≤ hu) (huH : hu ≤ Hn)
    (hBucketPayloadArrayEq : BucketPayloadArray = (k + 2) * (R + B + T + 100)) :
    300 ≤ BucketPayloadArray ∧ k * rowKernel ≤ BucketPayloadArray ∧ k * B ≤ BucketPayloadArray ∧ B ≤ BucketPayloadArray ∧ fieldConstant ≤ BucketPayloadArray ∧ 2 * R + 1 ≤ BucketPayloadArray ∧ hSpectralSequenceData ≤ BucketPayloadArray ∧
      Real.log (2 * Hn * k * rowKernel) ≤ BucketPayloadArray ∧ 0 ≤ Real.log (2 * Hn * k * rowKernel) ∧
      Real.log (2 * (Hn + hu) * (k * rowKernel + 1)) ≤ BucketPayloadArray ∧ 0 ≤ Real.log (2 * (Hn + hu) * (k * rowKernel + 1)) := by
  have hNormRootPos : 0 ≤ rowKernel := by grind
  have hZeroCondition : 0 ≤ R := by linarith
  have hk0 : 0 < k := by linarith
  have hH : 0 < Hn := by linarith
  have hr := mul_nonneg hk0.le hNormRootPos
  have hD := (le_mul_of_one_le_right hChosenConstantNonneg hComparisonLowerBound).trans hcard
  have hlog : Real.log (2 * (Hn + hu) * (k * rowKernel + 1)) ≤ BucketPayloadArray := by
    refine (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith : 2 * (Hn + hu) ≤ 4 * Hn) (by positivity))).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hH.ne']
    nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num),
      Real.log_le_sub_one_of_pos (show 0 < k * rowKernel + 1 by positivity)]
  have hlo : 0 ≤ Real.log (2 * (Hn + hu) * (k * rowKernel + 1)) :=
    by bound
  have hfirst : 0 ≤ Real.log (2 * Hn * k * rowKernel) ∧ Real.log (2 * Hn * k * rowKernel) ≤ BucketPayloadArray := by
    rcases hStructuralCompatibility with h | h
    · simp [h]
      linarith
    refine ⟨Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by nlinarith) h), le_trans (Real.log_le_log (by positivity) ?_) hlog⟩
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hfirst.2, hfirst.1, hlog, hlo⟩ <;> nlinarith

/-- An integer simultaneously represents the local prime power digit reduction and the residue field image of an algebraic integer. -/
theorem exists_int_digit_and_residue_lift (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (n : ℕ) (a : 𝓞 L) :
    ∃ s : ℤ, ((s : ℤ) : ZMod ((P : ℕ) ^ n)) = w.readIndexedCoordinate P n a ∧ ((s : ℤ) : primeFieldAlgClosure P) = w.ι P hP a := by
  refine ⟨(((w.primePowerResidueHom P hP (n + 1) a).val : ℕ) : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast, w.residue_tower_compatible P hP n a, w.prime_power_residue_eq_tower_hom hP]
  · rw [ShuktaAnalyticData.TripleDivisorWitness.residue_embedding_eq_cast_tower (n := n) hP,
      w.prime_power_residue_eq_tower_hom hP, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]

theorem log_ceil_add_one_le_add_one {h T : ℝ} (h0 : 0 ≤ h) (hT : Real.log (1 + h) ≤ T) :
    Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
  refine (Real.log_le_log (by positivity) (y := 2 * (1 + h)) ?_).trans ?_
  · push_cast
    linarith [Nat.ceil_lt_add_one h0]
  · rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_two_lt_d9]

theorem log_sup_int_abs_add_one_le {k : ℕ} (hk : 0 < k) (c : Fin k → ℤ) {T : ℝ} (log_node_abs_le_sq : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) :
    Real.log ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) ≤ T := by
  obtain ⟨v, -, statusFlagWeight⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
  rw [statusFlagWeight, Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs, add_comm]
  simp_all

theorem mul_sq_mul_le_scale_pow_four {c S r X : ℝ} (hc : c ≤ S) (hr0 : 0 ≤ r) (hr : r ≤ S) (hQuantityNonneg : 0 ≤ X) (hX : X ≤ S) :
    c * r ^ 2 * X ≤ S ^ 4 := by
  have hS := hr0.trans hr
  calc
    _ ≤ S * S ^ 2 * S := by gcongr
    _ = _ := by ring

end GaloisShearLifts

end GaloisShuktaAnalysis

open Shukta.DigitFiltrationSynthesis

/-- Maps an optional integer to the projective line over ZMod p, sending none to infinity. -/
def optionIntToProjectivePoint (p : ℕ) (s : Option ℤ) : OnePoint (ZMod p) :=
  s.elim OnePoint.infty fun s => ((s : ZMod p) : OnePoint (ZMod p))

/-- Forms the modular linear combination E i + s * E j for some s, or E j for none. -/
def optionShearLinearComb {p n : ℕ} {I : Type} (E : I → DigitSampleSpace → ZMod (p ^ n)) (i j : I) (s : Option ℤ) : DigitSampleSpace → ZMod (p ^ n) :=
  s.elim (E j) fun s ω => E i ω + (s : ZMod (p ^ n)) * E j ω

/-- Computes the prime-local valuation-pairing target sum for a distinguished pair (i, j) and index subset A. -/
def localPairingTarget (p n : ℕ) [Fact p.Prime] {I : Type} (b : I → ℕ → ℝ → ℝ≥0) (i j : I) (A : Finset I) (t : ℝ≥0) : ℝ :=
  t * Cone.totalValuation p n (b j) +
    ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p fun μ => b i m μ - b j m μ) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) +
    t * ∑ α ∈ A, Cone.totalValuation p n (b α)

end ShuktaAnalysis.Field
end
end
end
end
