module

public import Shukta.PolynomialFiltration.LocalGaussianFiltrations
public import Mathlib

/-! Approximates finite-alphabet partitions by binary blocks, bounds local valuations through shift defects and saturation, and proves a bivariate Gaussian limit for vanishing-weight sums. -/

section
section
@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Shukta.LocalDegreeBounds
open ClosedSubspaceSystem SaturationCalculus

theorem antitone_indicator_neg_const {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ ↦ if b < 0 then m else 0 :=
  fun _ _ _ ↦ by grind

/-- Integrates a difference bound against an antitone function to bound the asymptote B from below. -/
theorem integral_antitone_diff_le_bound {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t ↦ V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t ↦ l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have key s (hs : 0 ≤ s) : ∫ t in (-s)..s, (l t / φ - if t < 0 then m else 0) ≤
      B + m * φ - (V (-(s + φ)) + (s + φ) * m) := by
    rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitone_indicator_neg_const hm).intervalIntegrable,
      intervalIntegral.integral_div, intervalIntegral_ite_neg_eq (by linarith) hs (antitone_indicator_neg_const hm)]
    have h : ∫ t in (-s)..s, l t ≤ φ * (B - V (-s - φ)) := by
      have hV x y : IntervalIntegrable V volume x y := mono.intervalIntegrable
      have hV' : IntervalIntegrable (fun t ↦ V (t - φ)) volume (-s) s :=
        (mono.comp fun _ _ h ↦ sub_le_sub_right h φ).intervalIntegrable
      have h₁ := intervalIntegral.integral_mono_on (by linarith : -s ≤ s) anti.intervalIntegrable ((hV _ _).sub hV') fun t _ ↦ inc t
      rw [intervalIntegral.integral_sub (hV _ _) hV', intervalIntegral.integral_comp_sub_right,
        intervalIntegral.integral_interval_sub_interval_comm' (hV _ _) (hV _ _) (hV _ _)] at h₁
      have up := intervalIntegral.integral_mono_on (by linarith : s - φ ≤ s) (hV _ _) intervalIntegrable_const
        fun t _ ↦ le t
      have low := intervalIntegral.integral_mono_on (by linarith : -s - φ ≤ -s) intervalIntegrable_const (hV _ _)
        fun _ ht ↦ mono ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at up low
      nlinarith
    rw [show -s - φ = -(s + φ) by ring] at h
    linarith [(div_le_iff₀ hφ).2 (by linarith : ∫ t in (-s)..s, l t ≤ (B - V (-(s + φ))) * φ)]
  have := le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id)
    ((tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ))
    ((eventually_ge_atTop 0).mono key)
  linarith

variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {n S : T.Sub ι}

theorem base_pow_mem_lattice : T.o ∈ T.C Unit := ClosedSubspaceSystem.subspace_pow_unit_eq T.o ▸ base_pow_mem_closed

theorem sat_eq_self_of_pure (h : T.IsSaturatedSubspace S) : T.saturateSubspace S = S :=
  le_antisymm (saturateSubspace_le_of_saturated h.1 h le_rfl) (saturateSubspace_spec h.1 h.2.1).2.1

/-- Degree of a subspace intersected with a shifted base lattice power. -/
private def truncDegree (n : T.Sub ι) t := T.integerMatrixDegreeDefect (n ⊓ T.approx_tensor_pow (-t) (T.o.pow ι))

private theorem inf_shift_o_pow_mem_L (hn : n ∈ T.L ι) t : n ⊓ T.approx_tensor_pow t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (shift_mem_lattice t (T.base_pow_mem_lattice ι))

private theorem truncDegree_monotone (hn : n ∈ T.L ι) : Monotone (truncDegree n) := fun _ _ h ↦
  defect_mono_lattice (inf_shift_o_pow_mem_L hn _) (inf_shift_o_pow_mem_L hn _) (inf_le_inf_left n (shift_anti_closed (neg_le_neg h) base_pow_mem_closed))

/-- Lower-bounds a lattice degree by the shifted integral of local shift defects along an antitone family. -/
theorem integral_local_shift_le_degree (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.approx_tensor_pow (-b) (A b) ≤ n) {φ} (hφ : 0 < φ)
    (int : Integrable fun b ↦ T.local_scalar_map_eq_valuation_shift (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.local_scalar_map_eq_valuation_shift (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.integerMatrixDegreeDefect n :=
  integral_antitone_diff_le_bound (truncDegree_monotone hn)
    (fun _ ↦ defect_mono_lattice hn (inf_shift_o_pow_mem_L hn _) inf_le_left) hφ (Nat.cast_nonneg _) (by
      have key (t : ℝ) : truncDegree n (-t) + t * Fintype.card ι = -(T.rel (T.approx_tensor_pow t (T.o.pow ι)) n).toReal := by
        have hW := shift_mem_lattice t (T.base_pow_mem_lattice ι)
        have e' : T.rel (T.approx_tensor_pow t (T.o.pow ι)) n = T.rel (T.approx_tensor_pow t (T.o.pow ι)) (n ⊓ T.approx_tensor_pow t (T.o.pow ι)) := by
          rw [← T.rel_eq_rel_inf_right _ n, inf_comm]
        rw [truncDegree, neg_neg, e', rel_lattice_eq_ofReal_defect_sub hW (inf_shift_o_pow_mem_L hn t) inf_le_right, ENNReal.toReal_ofReal (sub_nonneg.2 (defect_mono_lattice hW (inf_shift_o_pow_mem_L hn t) inf_le_right)),
          defect_shift_closed_eq t (T.base_pow_mem_lattice ι), T.defect_base_pow_eq_zero ι]
        ring
      simpa [key] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_nhds_bot_mono' (T.tails n hn) fun _ ↦ le_add_self)).neg)
    (fun _ _ h ↦ valuationShift_mono_subspace (ho _) (anti h) hφ.le) (fun t ↦ by
      refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (truncDegree_monotone hn (by linarith))) ?_
      rw [truncDegree, truncDegree, ← rel_lattice_eq_ofReal_defect_sub (inf_shift_o_pow_mem_L hn _) (inf_shift_o_pow_mem_L hn _) (inf_le_inf_left n (shift_anti_closed (by linarith) base_pow_mem_closed))]
      calc T.rel (A t) (T.approx_tensor_pow φ (T.o.pow ι)) = T.rel (T.approx_tensor_pow (-t) (A t)) (T.approx_tensor_pow (-(t - φ)) (T.o.pow ι)) := by
            rw [← rel_shift_closed_eq (-t) (hA t) (shift_base_pow_mem_closed φ), shift_shift_base_pow, show -t + φ = -(t - φ) by ring]
        _ ≤ T.rel (n ⊓ T.approx_tensor_pow (-t) (T.o.pow ι)) (T.approx_tensor_pow (-(t - φ)) (T.o.pow ι)) :=
            T.rel_le_rel_of_left_le (le_inf (le t) ((shift_le_shift_iff_closed (-t) (hA t) base_pow_mem_closed).2 (ho t))) _
        _ = _ := T.rel_eq_of_inf_eq (by aesop)) int

end Shukta.LocalDegreeBounds
end
open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace Shukta.LocalRankComparison
open SubspaceSystem SubspaceSystem.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem col_defect_le_int_comb (v : Matrix ρ κ R) (U : κ → M.Sub Unit) i : (U i).localFiltrationBoxDefect (fun j ↦ v j i) ≤ matrixSupSubspace v U :=
  Finset.le_sup (f := fun i ↦ (U i).localFiltrationBoxDefect fun j ↦ v j i) (Finset.mem_univ i)

theorem monomial_span_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : matrixSupSubspace v U ≤ matrixSupSubspace v V :=
  Finset.sup_mono_fun fun i _ ↦ subspace_vector_image_mono _ (h i)

theorem vector_image_le_coordinate_pow v (U : M.Sub Unit) : U.localFiltrationBoxDefect v ≤ U.pow ρ := by
  refine subspace_le_iff_coe_le.2 fun x hx ↦ ?_
  obtain ⟨w, hw, rfl⟩ := mem_subspace_vector_image.1 hx
  exact mem_subspace_coordinate_power.2 fun i ↦ U.1.smul_mem (v i) hw

theorem matrix_sup_le_pow_of_forall_le v {U : κ → M.Sub Unit} {V} (h : ∀ i, U i ≤ V) :
    matrixSupSubspace v U ≤ V.pow ρ :=
  Finset.sup_le fun i _ ↦ (vector_image_le_coordinate_pow _ _).trans (subspace_coordinate_power_mono (h i))

theorem int_comb_fromCols_one_eq_sup_pow [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : matrixSupSubspace (Matrix.fromCols v 1) U = matrixSupSubspace v (fun i ↦ U (.inl i)) ⊔ V.pow ρ := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    rcases i with i | j
    · exact le_sup_of_le_left (by simpa using col_defect_le_int_comb v (fun i ↦ U (.inl i)) i)
    · exact le_sup_of_le_right (h j ▸ vector_image_le_coordinate_pow _ _)
  · exact sup_le (Finset.sup_le fun i _ ↦ by simpa using col_defect_le_int_comb (Matrix.fromCols v 1) U (.inl i)) (by
    refine subspace_le_iff_coe_le.2 fun x hx ↦ ?_
    rw [show x = ∑ j, fun k ↦ Matrix.fromCols v 1 k (.inr j) • x j by funext k
                                                                      simp [Matrix.one_apply]]
    exact Submodule.sum_mem _ fun j _ ↦ subspace_le_iff_coe_le.1 (col_defect_le_int_comb (Matrix.fromCols v 1) U (.inr j))
      (mem_subspace_vector_image.2 ⟨x j, h j ▸ mem_subspace_coordinate_power.1 hx j, rfl⟩))
end PP

theorem rel_int_comb_le_sum_rel {R} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) U {V : κ → M.toSubspaceSystem.Sub Unit} {B}
    (h : ∀ i, (V i).localFiltrationBoxDefect (fun j ↦ v j i) ≤ B) : M.rel (matrixSupSubspace v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  suffices ∀ s : Finset κ, M.rel (s.sup fun i ↦ (U i).localFiltrationBoxDefect fun j ↦ v j i) B ≤ ∑ i ∈ s, M.rel (U i) (V i) from
    this Finset.univ
  refine fun s ↦ Finset.induction_on s ?_ ?_
  · rw [Finset.sup_empty, M.rel_eq_zero_of_le bot_le, Finset.sum_empty]
  · intro a s ha ih
    rw [Finset.sup_insert, Finset.sum_insert ha]
    refine le_self_add.trans ((M.rel_sup_add_rel_inf_le _ _ _).trans (add_le_add ?_ ih))
    exact (M.rel_le_rel_of_right_ge _ (h a)).trans (M.rel_image_le_of_val_control _ _ _)

theorem ranked_int_comb_diff_le_sum {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    RankedSubspaceSystem.subspaceRank (M := M) (matrixSupSubspace v U) - RankedSubspaceSystem.subspaceRank (M := M) (matrixSupSubspace v V) ≤ ∑ i, (RankedSubspaceSystem.subspaceRank (U i) - RankedSubspaceSystem.subspaceRank (V i)) := by
  rw [← RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le (monomial_span_mono v h), ← Finset.sum_congr rfl fun i _ ↦ RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le (h i),
    ← ENNReal.toReal_sum fun i _ ↦ RankedSubspaceSystem.relative_rank_ne_top _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ RankedSubspaceSystem.relative_rank_ne_top _ _) (rel_int_comb_le_sum_rel M.toRelativeRankSubspaceSystem v U (col_defect_le_int_comb v V))

section Closed
variable {T : ClosedSubspaceSystem} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}
open ClosedSubspaceSystem

theorem rel_o_pow_ne_top_of_le (ho : S ≤ T.o.pow ρ) φ : T.rel S (T.approx_tensor_pow φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (shift_mem_lattice φ (T.base_pow_mem_lattice ρ))).2 (T.rel_le_rel_of_left_le ho _)

theorem valuationShift_mono_subspace (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') φ : T.local_scalar_map_eq_valuation_shift S φ ≤ T.local_scalar_map_eq_valuation_shift S' φ :=
  ENNReal.toReal_mono (rel_o_pow_ne_top_of_le ho φ) (T.rel_le_rel_of_left_le le _)

theorem sat_rank_mono_of_le (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.endomorphismRank (T.saturateSubspace S) ≤ T.endomorphismRank (T.saturateSubspace S') := by
  obtain ⟨hp, hle, -⟩ := saturateSubspace_spec hS' ho
  exact valuationShift_mono_subspace hp.2.1 (saturateSubspace_le_of_saturated hS hp (le.trans hle)) 1

theorem sat_rank_o_pow_eq_card : T.endomorphismRank (T.saturateSubspace (T.o.pow ρ)) = Fintype.card ρ := by
  rw [LocalDegreeBounds.sat_eq_self_of_pure isSaturated_base_pow_and_rank.1]
  exact isSaturated_base_pow_and_rank.2

theorem monotoneOn_local_shift_div (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ ↦ T.local_scalar_map_eq_valuation_shift S φ / φ) (Set.Ioi 0) := by
  have h0 : T.local_scalar_map_eq_valuation_shift S 0 = 0 := by
    rw [local_scalar_map_eq_valuation_shift, shift_zero_closed base_pow_mem_closed, T.rel_eq_zero_of_le ho, ENNReal.toReal_zero]
  intro x hx y hy hxy
  simpa [h0] using (convexOn_shifted_lattice_loss hS ho).secant_mono (a := 0) le_rfl (le_of_lt hx) (le_of_lt hy) (ne_of_gt hx) (ne_of_gt hy) hxy

/-- Bounds the saturation rank difference of integer matrix combinations by the sum of component rank drops. -/
theorem sat_rank_int_comb_diff_le_sum (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.IsSaturatedSubspace (U i)) (hV : ∀ i, T.IsSaturatedSubspace (V i))
    (h : ∀ i, V i ≤ U i) :
    T.endomorphismRank (T.saturateSubspace (matrixSupSubspace v U)) - T.endomorphismRank (T.saturateSubspace (matrixSupSubspace v V)) ≤ ∑ i, (T.endomorphismRank (U i) - T.endomorphismRank (V i)) := by
  have hOPowUnitEq : T.o.pow Unit = T.o := ClosedSubspaceSystem.subspace_pow_unit_eq _
  have le (W : κ → T.Sub Unit) (hW : ∀ i, T.IsSaturatedSubspace (W i)) := matrix_sup_le_pow_of_forall_le v fun i ↦ (hW i).2.1.trans hOPowUnitEq.le
  have mem (W : κ → T.Sub Unit) (hW : ∀ i, T.IsSaturatedSubspace (W i)) := saturateSubspace_spec (matrixSup_mem_closed v fun i ↦ (hW i).1) (le W hW)
  have d (i) := sub_nonneg.2 (valuationShift_mono_subspace (hU i).2.1 (h i) 1)
  have step (φ : ℝ) (hφ : 0 ≤ φ) :
      T.local_scalar_map_eq_valuation_shift (matrixSupSubspace v U) φ ≤ φ * ∑ i, (T.endomorphismRank (U i) - T.endomorphismRank (V i)) + T.local_scalar_map_eq_valuation_shift (matrixSupSubspace v V) φ := by
    have hcol (i) : (T.truncateAtLevel φ (V i)).localFiltrationBoxDefect (fun j ↦ v j i) ≤ T.approx_tensor_pow φ (T.o.pow ρ) ⊔ matrixSupSubspace v V := by
      rw [truncateAtLevel, localFiltrationBoxDefect, subspace_map_sup, sup_comm]
      exact sup_le_sup ((vector_image_le_coordinate_pow _ _).trans_eq (by rw [hOPowUnitEq, shift_pow_closed φ LocalDegreeBounds.base_pow_mem_lattice])) (col_defect_le_int_comb v V i)
    have hi (i) := inf_eq_right.2 (h i) ▸ (hU i).rel_saturated_truncate_le (hV i) hφ
    have fin := rel_o_pow_ne_top_of_le (le V hV) φ
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, fin⟩) ((T.rel_triangle_bound _ _ _).trans (add_le_add ((rel_int_comb_le_sum_rel T.toRelativeRankSubspaceSystem v U hcol).trans
      ((Finset.sum_le_sum fun i _ ↦ hi i).trans_eq (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg hφ (d i)).symm))
      (T.rel_sup_eq_of_le le_rfl (matrixSupSubspace v V)).le))).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦
      mul_nonneg hφ (d i)), Finset.mul_sum]
    rfl
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto (mem U hU).2.2 ((mem V hV).2.2.const_add _) ?_)
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  rw [div_le_iff₀ hφ, add_mul, div_mul_cancel₀ _ hφ.ne']
  grind
end Closed

end Shukta.LocalRankComparison
end
open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace Shukta.LocalDegreeBounds
open ClosedSubspaceSystem SubspaceSystem.Sub LocalRankComparison

variable {T : ClosedSubspaceSystem} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}


theorem approx_tensor_pow_col_defect_comm t (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.approx_tensor_pow t (U.localFiltrationBoxDefect v) = (T.approx_tensor_pow t U).localFiltrationBoxDefect v :=
  shift_map_closed t (Matrix.of fun i _ ↦ v i) hU

theorem local_shift_div_le_sat_rank (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ} (hφ : 0 < φ) :
    T.local_scalar_map_eq_valuation_shift S φ / φ ≤ T.endomorphismRank (T.saturateSubspace S) :=
  ge_of_tendsto (saturateSubspace_spec hS ho).2.2 (eventually_atTop.2 ⟨φ, fun _ hψ ↦
    monotoneOn_local_shift_div hS ho hφ (hφ.trans_le hψ) hψ⟩)


variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.IsSaturatedSubspace (U i))
include hU

theorem int_comb_le_o_pow_of_pure : matrixSupSubspace v U ≤ T.o.pow ρ :=
  matrix_sup_le_pow_of_forall_le v fun i ↦ ClosedSubspaceSystem.subspace_pow_unit_eq T.o ▸ (hU i).2.1

theorem sat_rank_int_comb_le_sum_rank : T.endomorphismRank (T.saturateSubspace (matrixSupSubspace v U)) ≤ ∑ i, T.endomorphismRank (U i) := by
  have h := sat_rank_int_comb_diff_le_sum v hU (fun _ ↦ (isSaturated_bot_and_rank_zero (T := T)).1) fun _ ↦ bot_le
  have hb : matrixSupSubspace v (fun _ : κ ↦ (⊥ : T.Sub Unit)) = ⊥ := by simp [matrixSupSubspace, localFiltrationBoxDefect]
  rw [hb, sat_eq_self_of_pure isSaturated_bot_and_rank_zero.1] at h
  simpa [(isSaturated_bot_and_rank_zero (T := T) (ι := ρ)).2, (isSaturated_bot_and_rank_zero (T := T) (ι := Unit)).2] using h

theorem sum_unit_col_rank_le_local_shift_div [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.endomorphismRank (U (c j)) ≤ T.local_scalar_map_eq_valuation_shift (matrixSupSubspace v U) φ / φ := by
  let e := Equiv.uniqueProd ρ Unit
  have hD : (indexedSubspaceProduct fun j ↦ U (c j)).pullbackTensorValuation (reindexMatrix ℤ e) ≤ matrixSupSubspace v U := by
    intro x hx
    rw [mem_pullback_reindex_matrix, mem_indexed_subspace_product] at hx
    have hx' : x = ∑ j, fun i ↦ v i (c j) • x j := by
      aesop
    rw [hx']
    exact Submodule.sum_mem _ fun j _ ↦ col_defect_le_int_comb v U (c j) (mem_subspace_vector_image.2 ⟨x j, hx j, by
      funext i
      exact (int_smul_eq_zsmul _ _ _).symm⟩)
  have hAuxiliaryComparison : T.approx_tensor_pow φ (T.o.pow ρ) = (indexedSubspaceProduct fun _ : ρ ↦ T.approx_tensor_pow φ (T.o.pow Unit)).pullbackTensorValuation (reindexMatrix ℤ e) := by
    rw [shift_pow_closed φ base_pow_mem_lattice, subspace_pow_unit_eq]
    exact ext fun x ↦ by rw [mem_subspace_coordinate_power, mem_pullback_reindex_matrix, mem_indexed_subspace_product]
                         rfl
  have h₁ : reindexMatrix ℤ e * reindexMatrix ℤ e.symm = 1 := by rw [reindex_matrix_mul, Equiv.symm_comp_self, reindex_matrix_id]
  have h₂ : reindexMatrix ℤ e.symm * reindexMatrix ℤ e = 1 := by rw [reindex_matrix_mul, Equiv.self_comp_symm, reindex_matrix_id]
  have key : T.local_scalar_map_eq_valuation_shift ((indexedSubspaceProduct fun j ↦ U (c j)).pullbackTensorValuation (reindexMatrix ℤ e)) φ = ∑ j, T.local_scalar_map_eq_valuation_shift (U (c j)) φ := by
    unfold local_scalar_map_eq_valuation_shift
    rw [hAuxiliaryComparison, ← subspace_map_eq_pullback_inverse h₂ h₁, ← subspace_map_eq_pullback_inverse h₂ h₁, RelativeRankSubspaceSystem.rel_matrix_map_of_left_inverse _ h₁, RelativeRankSubspaceSystem.rel_product_eq_sum,
      ENNReal.toReal_sum fun j _ ↦ SaturationCalculus.rel_le_base_shift_ne_top (hU (c j)).2.1 hφ.le]
  refine Eq.trans_le ?_ (div_le_div_of_nonneg_right (LocalRankComparison.valuationShift_mono_subspace (int_comb_le_o_pow_of_pure hU) hD φ) hφ.le)
  rw [key, Finset.sum_congr rfl fun j _ ↦ (isSaturated_iff_linear_valuationShift (hU (c j)).1 (hU (c j)).2.1).1 (hU (c j)) φ hφ.le, ← Finset.mul_sum, mul_div_cancel_left₀ _ hφ.ne']

omit hU in
theorem col_defect_le_of_shifted_sup {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U}
    (h : T.IsClosedSup (Set.range fun b ↦ T.approx_tensor_pow (-b) (A b)) U) w (hS : S ∈ T.C ρ)
    (le : ∀ b, T.approx_tensor_pow (-b) ((A b).localFiltrationBoxDefect w) ≤ S) : U.localFiltrationBoxDefect w ≤ S := by
  obtain ⟨hUnitMemC, hUniformUpperOrConvexity, hExtremalWitnessProperty⟩ := h
  refine subspace_map_le_iff_le_pullback.2 ((hExtremalWitnessProperty _ (T.inf_comap_mem_closed (Matrix.of fun i (_ : Unit) ↦ w i) U hUnitMemC S hS) ?_).trans inf_le_right)
  rintro _ ⟨b, rfl⟩
  refine le_inf (hUniformUpperOrConvexity _ ⟨b, rfl⟩) (subspace_map_le_iff_le_pullback.1 ?_)
  rw [← shift_map_closed (-b) _ (hA b)]
  aesop

end Shukta.LocalDegreeBounds
end
open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace Shukta
open LocalDegreeBounds ClosedSubspaceSystem LocalRankComparison SubspaceSystem.Sub

theorem LocalDegreeBounds.integrable_gaussian_tail_shifted d β :
    Integrable fun b ↦ gaussianTailProb d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have hI := fun a c ↦
    (((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).integrableOn_Icc (μ := volume) (a := a) (b := c)).mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  refine (((integrable_gaussian_tail_sub_indicator d).comp_sub_right β).add ((hI 0 β).sub (hI β 0))).congr
    (Eventually.of_forall fun b ↦ ?_)
  aesop

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {Q : IndexedPartitionFiltration N → Prop} {f : FiltrationFunctional N}

namespace LocalSubspaceRealization
variable (R : LocalSubspaceRealization Q f) (hQ : IsAdmissibleFiltrationClass Q) (hf : UniformDegreeEstimates Q f) (hp : HasGaussianPairFormula Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput N ρ κ} (hs : s.IsAdmissibleInput Q)
include hQ hf hp hs

theorem levelSubspace_mem_C b : R.levelSubspace s b ∈ R.T.C ρ :=
  matrixSup_mem_closed s.v fun i ↦ (R.limitStep_pure_and_rank_eq_tail hQ hf hp (hs.1 i) _).1.1

theorem levelSubspace_le_o_pow b : R.levelSubspace s b ≤ R.T.o.pow ρ :=
  int_comb_le_o_pow_of_pure fun i ↦ (R.limitStep_pure_and_rank_eq_tail hQ hf hp (hs.1 i) _).1

theorem levelSubspace_antitone : Antitone (R.levelSubspace s) := fun _ _ h ↦
  monomial_span_mono s.v fun i ↦ R.limitStep_antitone hQ hf hp (hs.1 i) (sub_le_sub_right h _)

private theorem bpA_bounds :
    Integrable (fun b ↦ R.T.endomorphismRank (R.T.saturateSubspace (R.levelSubspace s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    f s ≤ ∫ b, (R.T.endomorphismRank (R.T.saturateSubspace (R.levelSubspace s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ : ℝ, 0 < φ → Integrable (fun b ↦ R.T.local_scalar_map_eq_valuation_shift (R.levelSubspace s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      (∫ b, (R.T.local_scalar_map_eq_valuation_shift (R.levelSubspace s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s := by
  have hC := R.levelSubspace_mem_C hQ hf hp hs
  have ho := R.levelSubspace_le_o_pow hQ hf hp hs
  have anti := R.levelSubspace_antitone hQ hf hp hs
  have pr := fun i b ↦ R.limitStep_pure_and_rank_eq_tail hQ hf hp (hs.1 i) b
  have sand {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
      (low : ∀ b, R.T.local_scalar_map_eq_valuation_shift (R.levelSubspace s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.endomorphismRank (R.T.saturateSubspace (R.levelSubspace s b))) :
      Integrable fun b ↦ g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
    choose c hc using hs.2
    set st : ℝ → ℝ := fun b ↦ if b < 0 then 1 else 0
    set t : κ → ℝ → ℝ := fun i b ↦ gaussianTailProb (s.x i).norm (b - s.β i)
    have hLimitStepRankEq i b : R.T.endomorphismRank (R.upperRayWithBot (s.x i) (b - s.β i)) = t i b := by aesop
    have lo := fun b ↦ by
      simpa only [hLimitStepRankEq] using (sum_unit_col_rank_le_local_shift_div (fun i ↦ (pr i (b - s.β i)).1) hc hφ).trans (low b)
    have hi := fun b ↦ by
      simpa only [hLimitStepRankEq] using (high b).trans (sat_rank_int_comb_le_sum_rank fun i ↦ (pr i (b - s.β i)).1)
    have card := fun b ↦ (high b).trans <| by
      simpa only [sat_rank_o_pow_eq_card] using sat_rank_mono_of_le (hC b) base_pow_mem_closed le_rfl (ho b)
    have bound : Integrable fun b ↦ ∑ j, |t (c j) b - st b| + ∑ i, |t i b - st b| :=
      (integrable_finsetSum _ fun j _ ↦ (integrable_gaussian_tail_shifted _ _).abs).add
        (integrable_finsetSum _ fun i _ ↦ (integrable_gaussian_tail_shifted _ _).abs)
    refine bound.mono' ((anti.measurable.sub (antitone_indicator_neg_const (Nat.cast_nonneg _)).measurable).aestronglyMeasurable)
      (Eventually.of_forall fun b ↦ ?_)
    have h₁ := Finset.abs_sum_le_sum_abs (fun j ↦ t (c j) b - st b) Finset.univ
    have h₂ := Finset.abs_sum_le_sum_abs (fun i ↦ t i b - st b) Finset.univ
    simp at h₁ h₂
    rw [Real.norm_eq_abs, abs_le]
    by_cases hb : b < 0 <;> simp only [st, hb, ↓reduceIte, mul_one, mul_zero, sub_zero] at h₁ h₂ ⊢ <;>
      constructor <;> linarith [lo b, hi b, card b, abs_le.1 h₁, abs_le.1 h₂]
  have iS := sand (g := fun b ↦ R.T.endomorphismRank (R.T.saturateSubspace (R.levelSubspace s b)))
    (fun _ _ h ↦ sat_rank_mono_of_le (hC _) (hC _) (ho _) (anti h)) one_pos
      (fun b ↦ local_shift_div_le_sat_rank (hC b) (ho b) one_pos) fun _ ↦ le_rfl
  have iL {φ : ℝ} (hφ : 0 < φ) := sand (g := fun b ↦ R.T.local_scalar_map_eq_valuation_shift (R.levelSubspace s b) φ / φ)
    (fun _ _ h ↦ div_le_div_of_nonneg_right (LocalRankComparison.valuationShift_mono_subspace (ho _) (anti h) φ) hφ.le) hφ (fun _ ↦ le_rfl)
      fun b ↦ local_shift_div_le_sat_rank (hC b) (ho b) hφ
  have le_comb (b : ℝ) : R.T.approx_tensor_pow (-b) (R.levelSubspace s b) ≤ matrixSupSubspace s.v fun i ↦ R.T.approx_tensor_pow (-s.β i) (R.U (s.x i)) := by
    have mem := fun i ↦ (pr i (b - s.β i)).1.1
    rw [levelSubspace, shift_matrixSup_closed _ _ mem]
    refine monomial_span_mono s.v fun i ↦ ?_
    rw [show -b = -s.β i + -(b - s.β i) by ring, shift_add_closed _ _ (mem i),
      shift_le_shift_iff_closed _ (R.T.shift_mem_closed _ _ (mem i)) (R.mem _ (hs.1 i))]
    exact (R.unitSubspace_is_sup_shifted_limitStep hQ hf hp (hs.1 i)).2.1 _ ⟨b - s.β i, rfl⟩
  have hC' := matrixSup_mem_closed s.v fun i ↦ R.T.shift_mem_closed (-s.β i) _ (R.mem _ (hs.1 i))
  have memL := mem_lattice_of_truncate_defect_bdd hC' fun φ ↦ integral_local_shift_le_degree (truncateAtLevel_mem_lattice_closed φ hC') hC ho anti
    (fun b ↦ (le_comb b).trans (le_truncateAtLevel φ _)) one_pos (iL one_pos)
  refine ⟨iS, ?_, fun φ hφ ↦ ⟨iL hφ, R.value s hs ▸ integral_local_shift_le_degree memL hC ho anti le_comb hφ (iL hφ)⟩⟩
  have hS := fun b ↦ saturateSubspace_spec (hC b) (ho b)
  obtain ⟨n, hLatBound, hn, integerMatrixDegreeDefect⟩ := exists_lattice_closedSup_integral (fun b ↦ (hS b).1)
    (fun _ _ h ↦ saturateSubspace_le_of_saturated (hC _) (hS _).1 ((anti h).trans (hS _).2.1)) iS
  have hFiniteRestrictedSum := hn.1
  have up {X : R.T.Sub ρ} (hX : X ∈ R.T.C ρ) t : R.T.approx_tensor_pow (-t) X ≤ n ↔ X ≤ R.T.approx_tensor_pow t n := by
    rw [← shift_le_shift_iff_closed (-t) hX (R.T.shift_mem_closed t n hFiniteRestrictedSum), ← shift_add_closed _ _ hFiniteRestrictedSum, neg_add_cancel, shift_zero_closed hFiniteRestrictedSum]
  rw [← R.value s hs, ← integerMatrixDegreeDefect]
  refine SaturationCalculus.defect_mono_lattice hLatBound memL (Finset.sup_le fun i _ ↦ ?_)
  have hPairingEstimate := fun b ↦ (pr i b).1.1
  have hColDefectMemC {V} (h : V ∈ R.T.C Unit) : localFiltrationBoxDefect (fun j ↦ s.v j i) V ∈ R.T.C ρ := R.T.map_mem_closed _ _ h
  rw [← approx_tensor_pow_col_defect_comm _ _ (R.mem _ (hs.1 i))]
  refine (up (hColDefectMemC (R.mem _ (hs.1 i))) _).2 (col_defect_le_of_shifted_sup hPairingEstimate (R.unitSubspace_is_sup_shifted_limitStep hQ hf hp (hs.1 i)) _
    (R.T.shift_mem_closed _ n hFiniteRestrictedSum) fun b ↦ (up (R.T.shift_mem_closed _ _ (hColDefectMemC (hPairingEstimate b))) _).1 ?_)
  rw [← shift_add_closed _ _ (hColDefectMemC (hPairingEstimate b)), show -s.β i + -b = -(b + s.β i) by ring]
  refine le_trans ((shift_le_shift_iff_closed _ (hColDefectMemC (hPairingEstimate b)) (hS _).1.1).2 (le_trans ?_ (hS _).2.1)) (hn.2.1 _ ⟨b + s.β i, rfl⟩)
  have := col_defect_le_int_comb s.v (fun k ↦ R.upperRayWithBot (s.x k) (b + s.β i - s.β k)) i
  simpa
end LocalSubspaceRealization

end Shukta
end
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Shukta.LocalRankComparison

theorem continuous_gaussian_excess d : Continuous (gaussianExcessIntegral d) := by
  have hi ϑ : Integrable (fun z ↦ max (d * z - ϑ) 0) (gaussianReal 0 1) :=
    ((((memLp_id_gaussianReal 1).integrable le_rfl).const_mul d).sub (integrable_const ϑ)).pos_part
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  have b z : ‖max (d * z - x) 0 - max (d * z - y) 0‖ ≤ |x - y| := by
    simpa [abs_sub_comm] using abs_max_sub_max_le_abs (d * z - x) (d * z - y) 0
  rw [Real.dist_eq, Real.dist_eq, gaussianExcessIntegral, gaussianExcessIntegral, ← integral_sub (hi x) (hi y)]
  simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (ae_of_all _ b)

theorem gaussian_excess_scale_homog {c} (hc : 0 ≤ c) d ϑ : gaussianExcessIntegral (c * d) (c * ϑ) = c * gaussianExcessIntegral d ϑ := by
  simp [gaussianExcessIntegral, ← integral_const_mul, mul_max_of_nonneg _ _ hc, mul_sub, mul_assoc]

theorem tendsto_gaussian_tail_left d b :
    Tendsto (fun ε ↦ gaussianTailProb d (b - ε)) (𝓝[>] 0) (𝓝 (gaussianTailProb d b)) := by
  have lim := tendsto_measure_biInter_gt (μ := gaussianReal 0 1) (s := fun ε ↦ {z : ℝ | b - ε ≤ d * z})
    (a := 0) (fun r _ ↦ (measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet)
    (fun i j _ hij z hz ↦ by grind) ⟨1, one_pos, measure_ne_top _ _⟩
  have inter : ⋂ r > (0 : ℝ), {z : ℝ | b - r ≤ d * z} = {z | b ≤ d * z} := by
    ext z
    simp 
    exact ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ by simp_all, fun h ε hε ↦ by linarith⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

/-- An antitone function bounded by a continuous function with equal integral on (0,∞) agrees on [0,∞). -/
theorem eq_of_le_and_integral_ge_Ioi {g h : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hh : IntegrableOn h (Ioi 0))
    (le : ∀ t, g t ≤ h t) (int : ∫ t in Ioi 0, h t ≤ ∫ t in Ioi 0, g t) (anti : Antitone g) (cont : Continuous h)
    {ϑ} (hStepNonneg : 0 ≤ ϑ) : g ϑ = h ϑ := by
  have nn := fun t ↦ sub_nonneg.2 (le t)
  have ae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ nn) (hh.sub hg)).1 (le_antisymm (by rw [integral_sub hh hg]
                                                                                                    linarith)
    (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ nn t))
  refine le_antisymm (le ϑ) (not_lt.1 fun lt ↦ ?_)
  obtain ⟨η, hη, hb⟩ := Metric.continuous_iff.1 cont ϑ (h ϑ - g ϑ) (by linarith)
  have := ae_restrict_neBot.2 (show volume (Ioo ϑ (ϑ + η)) ≠ 0 by simp_all)
  obtain ⟨t, ht, mem⟩ := ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hStepNonneg)) ae).and
    (ae_restrict_mem (s := Ioo ϑ (ϑ + η)) measurableSet_Ioo)).exists
  have h1 := abs_lt.1 (hb t (by rw [Real.dist_eq, abs_lt]
                                grind))
  simp at ht
  linarith [anti mem.1.le]

theorem scaled_intervalIntegral_sub_le_Ioi {E G : ℝ → ℝ} (hE : Continuous E) (hG : IntegrableOn G (Ioi 0)) (pos : ∀ t, 0 ≤ G t)
    {n ξ} (hn : 0 < n) (hξ : 0 ≤ ξ) (h : ∀ t, n * E t - 2 ≤ G (n * t)) :
    n ^ 2 * (∫ t in (0 : ℝ)..ξ, E t) - 2 * n * ξ ≤ ∫ t in Ioi 0, G t := by
  have hIntegrability : IntervalIntegrable G volume 0 (n * ξ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).2 (hG.mono_set Ioc_subset_Ioi_self)
  calc n ^ 2 * (∫ t in (0 : ℝ)..ξ, E t) - 2 * n * ξ = n * ∫ t in (0 : ℝ)..ξ, (n * E t - 2) := by
        rw [intervalIntegral.integral_sub ((hE.intervalIntegrable _ _).const_mul n) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ n * ∫ t in (0 : ℝ)..ξ, G (n * t) := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hξ
        (((hE.intervalIntegrable _ _).const_mul n).sub intervalIntegrable_const) (by
    simpa [hn.ne'] using hIntegrability.comp_mul_left (c := n)) fun t _ ↦ h t) hn.le
    _ = ∫ t in (0 : ℝ)..n * ξ, G t := by
        simp
    _ ≤ ∫ t in Ioi 0, G t := by
        rw [intervalIntegral.integral_of_le (by positivity)]
        exact setIntegral_mono_set hG (ae_of_all _ pos) Ioc_subset_Ioi_self.eventuallyLE

theorem integral_Ioi_le_of_scaled_bound {E : ℝ → ℝ} (hE : IntegrableOn E (Ioi 0)) {A}
    (h : ∀ n : ℕ, 0 < n → ∀ ξ, 0 ≤ ξ → (n : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, E t) - 2 * n * ξ ≤ (n : ℝ) ^ 2 * A) :
    ∫ t in Ioi 0, E t ≤ A := by
  have step ξ (hξ : 0 ≤ ξ) : ∫ t in (0 : ℝ)..ξ, E t ≤ A := by
    refine ge_of_tendsto (by simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 * ξ)))
      (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have hn' : (0 : ℝ) < n := by simpa
    have := h n hn ξ hξ
    rw [← sub_le_iff_le_add', le_div_iff₀ hn']
    nlinarith
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hE tendsto_id) (eventually_atTop.2 ⟨0, step⟩)

theorem le_of_mul_sub_const_le_mul {a b C : ℝ} (h : ∀ ξ, 0 < ξ → ξ * a - C ≤ ξ * b) : a ≤ b := by
  by_contra! lt
  have := h ((|C| + 1) / (a - b)) (div_pos (by positivity) (sub_pos.2 lt))
  have key : (|C| + 1) / (a - b) * (a - b) = |C| + 1 := by field_simp
  grind

/-- Two antitone functions with identical truncated integrals against a reference function have equal interval integrals. -/
theorem intervalIntegral_eq_of_trunc_integrals {f g e : ℝ → ℝ} {m : ℝ} (hf : Antitone f) (hg : Antitone g)
    (hIntTruncLeft : ∀ δ, Integrable fun t ↦ (if t ≤ δ then m else f t) - e t)
    (hIntTruncRight : ∀ δ, Integrable fun t ↦ (if t ≤ δ then m else g t) - e t)
    (h : ∀ δ, ∫ t, ((if t ≤ δ then m else f t) - e t) = ∫ t, ((if t ≤ δ then m else g t) - e t)) {a b}
    (hab : a ≤ b) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  have key (φ : ℝ → ℝ) (hφ : Antitone φ) (hi : ∀ δ, Integrable fun t ↦ (if t ≤ δ then m else φ t) - e t) :
      (∫ t, ((if t ≤ a then m else φ t) - e t)) - ∫ t, ((if t ≤ b then m else φ t) - e t) =
        (∫ t in a..b, φ t) - (b - a) * m := by
    rw [← integral_sub (hi a) (hi b), ← smul_eq_mul, ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub hφ.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
    congr 1
    ext t
    by_cases ha : t ≤ a <;> by_cases hb : t ≤ b <;> simp [ha, hb, indicator] <;> linarith
  linarith [key f hf hIntTruncLeft, key g hg hIntTruncRight, h a, h b]

theorem le_at_zero_of_intervalIntegral_eq {f g u : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g)
    (h : ∀ {a b}, a ≤ b → ∫ t in a..b, f t = ∫ t in a..b, g t) (hu : Tendsto u (𝓝[>] 0) (𝓝 0))
    (left : ∀ ε, 0 < ε → g (-ε) - g 0 ≤ u ε) : f 0 ≤ g 0 := by
  have key ε (hε : 0 < ε) : f 0 ≤ g 0 + u ε := by
    have h1 : ∫ _ in -ε..0, f 0 ≤ ∫ t in -ε..0, f t := intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const hf.intervalIntegrable fun t ht ↦ hf ht.2
    have h2 : ∫ t in -ε..0, g t ≤ ∫ _ in -ε..0, g (-ε) := intervalIntegral.integral_mono_on (by linarith)
      hg.intervalIntegrable intervalIntegrable_const fun t ht ↦ hg ht.1
    rw [h (show -ε ≤ 0 by linarith)] at h1
    simp at h1 h2
    linarith [le_of_mul_le_mul_left (h1.trans h2) hε, left ε hε]
  exact ge_of_tendsto (by simpa using tendsto_const_nhds.add hu)
    (eventually_nhdsWithin_of_forall fun ε (hε : ε ∈ Ioi 0) ↦ key ε hε)

end Shukta.LocalRankComparison
end
end
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space ClosedSubspaceSystem IndexedPartitionFiltration SubspaceSystem.Sub
set_option warn.classDefReducibility false
universe u

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {Q : IndexedPartitionFiltration N → Prop} {J f : FiltrationFunctional N} {Δ : ℕ → FiltrationFunctional N}

namespace LocalSubspaceRealization
variable (R : LocalSubspaceRealization Q f)
variable (hQ : IsAdmissibleFiltrationClass Q) (hf : UniformDegreeEstimates Q f) (hp : HasGaussianPairFormula Q f) {x : IndexedPartitionFiltration N}
include hQ hf hp
/-- Sandwiches scaled local valuations between integrals of local shift defects and saturation ranks. -/
theorem scaled_val_sandwich_integrals {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ) (hs : s.IsAdmissibleInput Q) :
    Integrable (fun b ↦ R.T.endomorphismRank (R.T.saturateSubspace (R.levelSubspace s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b ↦ R.T.local_scalar_map_eq_valuation_shift (R.levelSubspace s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.local_scalar_map_eq_valuation_shift (R.levelSubspace s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.scaleFiltration ξ) ∧
      f (s.scaleFiltration ξ) ≤ ξ * ∫ b, (R.T.endomorphismRank (R.T.saturateSubspace (R.levelSubspace s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨(R.bpA_bounds hQ hf hp hs).1, fun φ ξ hφ hξ ↦ ?_⟩
  obtain ⟨-, up, lo⟩ := R.bpA_bounds hQ hf hp (s := s.scaleFiltration ξ) ⟨fun i ↦ hQ.scale (hs.1 i) hξ, hs.2⟩
  have sub (g : ℝ → ℝ) : ∫ b, g (b / ξ) = ξ * ∫ b, g b := by
    simpa [abs_of_pos hξ] using Measure.integral_comp_div g ξ
  have e b : R.levelSubspace (s.scaleFiltration ξ) b = R.levelSubspace s (b / ξ) :=
    congrArg (matrixSupSubspace s.v) (funext fun i ↦ by rw [← R.limitStep_scale_eq hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
                                                        rfl)
  simp [e, ← sub, div_lt_iff₀ hξ] at lo up ⊢
  exact ⟨((R.bpA_bounds hQ hf hp hs).2.2 φ hφ).1, (lo φ hφ).2, up⟩
end LocalSubspaceRealization

namespace LocalSubspaceRealization
variable (R : LocalSubspaceRealization Q J) (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : FiltrationMatrixInput N ρ κ}
include hQ h

private theorem levelSubspace_is_pure (hs : s.IsAdmissibleInput Q) b : R.T.IsSaturatedSubspace (R.levelSubspace s b) := by
  have hf := h.degree_bounds_at_two_thousand
  have hp := h.pair
  have hx (o : Option κ) : Q (o.elim inducedConstruction s.x) := by cases o <;> simp [hQ.zero,
      hs.1]
  have hom c (hc : 0 < c) φ (hφ : 0 ≤ φ) : R.T.local_scalar_map_eq_valuation_shift (R.levelSubspace s b) (c * φ) = c * R.T.local_scalar_map_eq_valuation_shift (R.levelSubspace s b) φ := by
    have e := R.local_shift_homog_of_val_homog hQ hf hp (fun o ↦ o.elim inducedConstruction s.x)
      (fun o ↦ (o.elim inducedConstruction s.x).scaleFiltration c) hx (fun o ↦ hQ.scale (hx o) hc)
      ⟨none, rfl, zeroFiltration_scale_eq hc⟩ c hc (by
        intro ρ' κ' _ _ _ v a ξ β hξ statusFlagWeight
        rw [← h.scale ⟨v, fun i ↦ (a i).elim inducedConstruction s.x |>.scaleFiltration (ξ i), β⟩ c hc
          ⟨fun i ↦ hQ.scale (hx _) (hξ i), statusFlagWeight⟩]
        simp [FiltrationMatrixInput.scaleFiltration, scale_scale_eq_mul, mul_comm])
      s.v some (fun i ↦ b - s.β i) hφ
    simp [fun i β ↦ R.limitStep_scale_eq hQ hf hp (hs.1 i) hc β] at e
    simpa
  refine (isSaturated_iff_linear_valuationShift (R.levelSubspace_mem_C hQ hf hp hs b) (R.levelSubspace_le_o_pow hQ hf hp hs b)).2 fun φ hφ ↦ ?_
  rcases hφ.lt_or_eq with hφ | rfl
  · rw [← mul_one φ, hom φ hφ 1 zero_le_one, mul_one]
    rfl
  · simpa [two_mul] using hom 2 two_pos 0 le_rfl

private theorem global_val_eq_integral_level_rank (hs : s.IsAdmissibleInput Q) :
    J s = ∫ b, (R.T.endomorphismRank (R.levelSubspace s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hb := (R.scaled_val_sandwich_integrals hQ h.degree_bounds_at_two_thousand h.pair s hs).2 1
  refine le_antisymm ?_ (LocalRankComparison.le_of_mul_sub_const_le_mul (C := Fintype.card ρ * 1) fun ξ hξ ↦ ?_)
  · simpa only [h.scale s 1 one_pos hs, one_mul,
    fun b ↦ LocalDegreeBounds.sat_eq_self_of_pure (R.levelSubspace_is_pure hQ h hs b)] using (hb 1 one_pos one_pos).2.2
  · simpa only [h.scale s ξ hξ hs, div_one, local_scalar_map_eq_valuation_shift, endomorphismRank] using (hb ξ one_pos hξ).2.1

end LocalSubspaceRealization

theorem LocalSubspaceRealization.scalar_extension_comparison (R : LocalSubspaceRealization Q J) (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) :
    ∃ (M : RankedSubspaceSystem.{0} ℚ) (F : IndexedPartitionFiltration N → M.F), IsDegreeRealization Q J M F := by
  classical
  have hf := h.degree_bounds_at_two_thousand
  have hp := h.pair
  obtain ⟨r⟩ := nonempty_rational_reduction R.T (R.has_unit_invariant_action hQ h)
  have fam {x} (hx : Q x) : IsValuedFiltration (L := r.M.Sub Unit) fun b ↦ r.ρ (R.upperRayWithBot x b) := by
    have hm : Measurable fun z : ℝ ↦ x.norm * z := by fun_prop
    refine MeasurableFiltrationRealization.is_filtration_of_measure_tails (fun a b hab ↦ r.ρ.monotone (R.limitStep_antitone hQ hf hp hx hab))
      ((ProbabilityTheory.gaussianReal 0 1).map fun z ↦ x.norm * z) ?_ (fun a ↦ ?_) ?_
    · show MemLp id 2 _
      rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable]
      exact (by exact_mod_cast ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2 :
        MemLp id 2 _).const_mul x.norm
    · have hr := R.limitStep_pure_and_rank_eq_tail hQ hf hp hx a
      rw [map_measureReal_apply hm measurableSet_Ici]
      exact (r.reduce_preserves_rank _ hr.1.1 hr.1.2.1).trans hr.2
    · exact r.mass.trans probReal_univ.symm
  let F : IndexedPartitionFiltration N → r.M.F := fun x ↦ if hx : Q x then ValuedFiltration.ofSubspaceFamily _ (fam hx) else 0
  refine ⟨r.M, F, r.mass, ValuedFiltration.ext (funext fun b ↦ ?_), ?_⟩
  · simp [F, hQ.zero, R.limitStep_zero_eq_ite hQ hf hp]
    show r.ρ (if b ≤ 0 then R.T.o else ⊥) = if b ≤ 0 then ⊤ else ⊥
    split_ifs
    · exact top_unique (r.reduce_base_pow_eq_top.ge.trans (r.ρ.monotone fun y hy ↦ mem_subspace_coordinate_power.1 hy ()))
    · exact NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos ((r.reduce_preserves_rank _ isSaturated_bot_and_rank_zero.1.1 isSaturated_bot_and_rank_zero.1.2.1).trans isSaturated_bot_and_rank_zero.2).le
  · intro ρ κ _ _ _ s hs
    rw [R.global_val_eq_integral_level_rank hQ h hs]
    simp [integralDegreeFunctional, Finite.of_fintype ρ]
    congr! 3 with b
    rw [← r.reduce_preserves_rank _ (R.levelSubspace_mem_C hQ hf hp hs b) (R.levelSubspace_le_o_pow hQ hf hp hs b), LocalSubspaceRealization.levelSubspace,
      r.reduce_matrix_sup_subspace s.v fun i ↦ (R.limitStep_pure_and_rank_eq_tail hQ hf hp (hs.1 i) _).1.imp_right And.left]
    simp only [F, hs.1, matrixSupSubspace, Finset.sup_univ_eq_iSup]
    all_goals congr!
theorem IsGaussianDegreeSystem.scalar_extension_comparison (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) :
    ∃ (M : RankedSubspaceSystem.{0} ℚ) (F : IndexedPartitionFiltration N → M.F), IsDegreeRealization Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.generatedSubspaceClosure (stepSubspaceImage Q F) ι = Set.univ := by
  obtain ⟨R⟩ := nonempty_lattice_rep hQ h h.densitySubgraph
  obtain ⟨M, F, hR⟩ := R.scalar_extension_comparison hQ h
  exact IsDegreeRealization.action_commutes_with_map hR hQ h

end Shukta
end
end
@[expose] public section

open Filter Topology Finset
noncomputable section
namespace Shukta.BinaryPartitionApprox
open SharedLabelAssignment

variable {Ω Ω' α β ι : Type*} [Fintype Ω] [Fintype Ω']

theorem fin_prob_eq_filter_card_div (p : Ω → Prop) [DecidablePred p] : uniformEventProb p = #(univ.filter p) / Fintype.card Ω := by
  unfold uniformEventProb
  congr

theorem fin_prob_congr {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : uniformEventProb p = uniformEventProb q :=
  congrArg uniformEventProb (funext fun ω ↦ propext (h ω))

theorem uniform_event_prob_mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : uniformEventProb p ≤ uniformEventProb q := by
  classical
  simp [fin_prob_eq_filter_card_div]
  gcongr
  simp_all

theorem fin_prob_exists_le_sum s (p : ι → Ω → Prop) :
    uniformEventProb (fun ω ↦ ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, uniformEventProb (p i) := by
  classical
  simp [fin_prob_eq_filter_card_div, ← sum_div, ← Nat.cast_sum]
  gcongr
  exact (card_le_card fun ω hω ↦ by simp_all).trans card_biUnion_le

theorem fin_prob_comp_equiv (e : Ω ≃ Ω') p : uniformEventProb (fun ω ↦ p (e ω)) = uniformEventProb p := by
  classical
  simp [fin_prob_eq_filter_card_div, ← Fintype.card_subtype]
  rw [Fintype.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl), Fintype.card_congr e]

theorem fin_prob_comp_eq_sum_fibers [Fintype β] (A : Ω → β) (p : β → Prop) [DecidablePred p] :
    uniformEventProb (fun ω ↦ p (A ω)) = ∑ b with p b, uniformEventProb fun ω ↦ A ω = b := by
  classical
  simp [fin_prob_eq_filter_card_div, ← sum_div, ← Nat.cast_sum]
  rw [card_eq_sum_card_fiberwise (f := A) (t := univ.filter p) fun ω hω ↦ by simp_all]
  congr 2
  exact sum_congr rfl fun b hb ↦ congrArg card <| by aesop

theorem fin_prob_comp_surj_addHom {G G'} [AddGroup G] [AddGroup G'] [Fintype G] [Fintype G'] (f : G →+ G')
    (hf : Function.Surjective f) p : uniformEventProb (fun a ↦ p (f a)) = uniformEventProb p := by
  classical
  have hc : ∀ b, uniformEventProb (fun a ↦ f a = b) = uniformEventProb (fun a ↦ f a = 0) := fun b ↦ by
    obtain ⟨a₀, rfl⟩ := hf b
    exact (fin_prob_comp_equiv (Equiv.addRight a₀) _).symm.trans (fin_prob_congr fun a ↦ by simp)
  have h1 : (Fintype.card G' : ℝ) * uniformEventProb (fun a ↦ f a = 0) = 1 := by
    have h := fin_prob_comp_eq_sum_fibers f (fun _ ↦ True)
    rw [fin_prob_eq_filter_card_div, filter_true_of_mem fun _ _ ↦ trivial, card_univ, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      filter_true_of_mem fun _ _ ↦ trivial, sum_congr rfl fun b _ ↦ hc b, sum_const, card_univ, nsmul_eq_mul] at h
    simp_all
  rw [fin_prob_comp_eq_sum_fibers f p, sum_congr rfl fun b _ ↦ hc b, sum_const, nsmul_eq_mul, fin_prob_eq_filter_card_div p,
    eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_assoc, mul_comm (uniformEventProb _), h1, mul_one]

theorem fin_prob_pi_forall_eq_prod [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → Prop) :
    uniformEventProb (fun a : ι → α ↦ ∀ i, p i (a i)) = ∏ i, uniformEventProb (p i) := by
  classical
  rw [fin_prob_eq_filter_card_div, show (univ.filter fun a ↦ ∀ i, p i (a i)) = Fintype.piFinset fun i ↦ univ.filter (p i) by
    aesop]
  simp [fin_prob_eq_filter_card_div]

theorem entropy_eq_sum_negMulLog_prob (Y : Ω → α) s (hs : ∀ ω, Y ω ∈ s) :
    H Y = ∑ a ∈ s, Real.negMulLog (uniformEventProb fun ω ↦ Y ω = a) := by
  classical
  refine sum_subset (image_subset_iff.2 fun ω _ ↦ hs ω) fun a _ ha ↦ ?_
  rw [fin_prob_eq_filter_card_div, filter_false_of_mem fun ω _ (h : Y ω = a) ↦ ha (h ▸ mem_image_of_mem Y (mem_univ ω))]
  simp

/-- Equidistributed maps into a finite alphabet preserve Shannon entropy in the limit. -/
theorem tendsto_entropy_of_equidistributed [Fintype β] {Θ : ℕ → Type*} [∀ k, Fintype (Θ k)] (A : ∀ k, Θ k → β)
    (h : ∀ b, Tendsto (fun k ↦ uniformEventProb fun ω ↦ A k ω = b) atTop (𝓝 (1 / Fintype.card β))) (φ : β → α) :
    Tendsto (fun k ↦ H fun ω ↦ φ (A k ω)) atTop (𝓝 (H φ)) := by
  classical
  have hs := fun b ↦ mem_image_of_mem φ (mem_univ b)
  rw [funext fun k ↦ entropy_eq_sum_negMulLog_prob (fun ω ↦ φ (A k ω)) _ fun ω ↦ hs _, entropy_eq_sum_negMulLog_prob φ _ hs]
  refine tendsto_finsetSum _ fun a _ ↦ (Real.continuous_negMulLog.tendsto _).comp ?_
  rw [funext fun k ↦ fin_prob_comp_eq_sum_fibers (A k) fun b ↦ φ b = a, fin_prob_comp_eq_sum_fibers (fun b ↦ b) fun b ↦ φ b = a]
  exact tendsto_finsetSum _ fun b _ ↦ by rw [fin_prob_eq_filter_card_div, card_eq_one.2 ⟨b, by aesop⟩, Nat.cast_one]
                                         simp_all

/-- Couples two finite-space functions via a permutation with disagreement probability bounded by total variation. -/
theorem exists_perm_disagree_le_tv_dist [Fintype β] (f f' : Ω → β) : ∃ e : Equiv.Perm Ω,
    uniformEventProb (fun ω ↦ f' (e ω) ≠ f ω) ≤ ∑ b, |uniformEventProb (fun ω ↦ f ω = b) - uniformEventProb fun ω ↦ f' ω = b| := by
  classical
  set c : (Ω → β) → β → ℕ := fun g b ↦ #(univ.filter fun ω ↦ g ω = b)
  set m : β → ℕ := fun b ↦ min (c f b) (c f' b) with hm
  have hψ : ∀ g : Ω → β, (∀ b, m b ≤ c g b) →
      ∃ u : (Σ b, Fin (m b)) → Ω, Function.Injective u ∧ ∀ p, g (u p) = p.1 := by
    intro g hg
    have ψ := fun b ↦ (Function.Embedding.nonempty_of_card_le (α := Fin (m b)) (β := {ω // g ω = b})
      (by simpa [Fintype.card_subtype] using hg b)).some
    exact ⟨Equiv.sigmaFiberEquiv g ∘ Sigma.map id fun b ↦ ψ b, (Equiv.injective _).comp (Function.injective_id.sigma_map fun b ↦ (ψ b).injective), fun p ↦ (ψ p.1 p.2).2⟩
  obtain ⟨u, hu, hfu⟩ := hψ f fun b ↦ min_le_left _ _
  obtain ⟨u', hu', hFactorization⟩ := hψ f' fun b ↦ min_le_right _ _
  obtain ⟨g, hg⟩ := (show (Set.range u).MapsTo (Function.extend u u' id) ↑(univ : Finset Ω) from
    fun _ _ ↦ mem_coe.2 (mem_univ _)).exists_equiv_extend_of_card_eq card_univ.symm (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
      rw [hu.extend_apply, hu.extend_apply] at h
      grind)
  refine ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ), ?_⟩
  have he : ∀ p, f' (g (u p)) = f (u p) := fun p ↦ by rw [hg _ ⟨p, rfl⟩, hu.extend_apply, hFactorization, hfu]
  have hM : (#(univ.filter fun ω ↦ f' (g ω) ≠ f ω) : ℝ) + ∑ b, (m b : ℝ) ≤ Fintype.card Ω := by
    have hR : #(univ.image u) = ∑ b, m b := by
      simp [card_image_of_injective _ hu]
    rw [← Nat.cast_sum, ← hR, ← Nat.cast_add, Nat.cast_le, ← card_union_of_disjoint (disjoint_left.2 fun ω hω hR ↦ ?_)]
    · exact card_le_univ _
    grind
  have hN : (Fintype.card Ω : ℝ) = ∑ b, (c f b : ℝ) := by
    rw [← Nat.cast_sum, ← card_univ, card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ (f _)]
  have hPointwiseTermControl := sum_le_sum fun b (_ : b ∈ univ) ↦
    show (c f b : ℝ) - m b ≤ |(c f b : ℝ) - c f' b| by
      grind
  rw [sum_sub_distrib] at hPointwiseTermControl
  simp [fin_prob_eq_filter_card_div, ← sub_div, abs_div, ← sum_div]
  bound

/-- Small disagreement probability between finite-range variables forces small conditional entropy. -/
theorem exists_delta_cond_entropy_le_of_close (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Ω α : Type} [Fintype Ω] (Y Z : Ω → α) (s : Finset α), #s ≤ n → (∀ ω, Y ω ∈ s) →
      uniformEventProb (fun ω ↦ Y ω ≠ Z ω) ≤ δ → conditionalEntropy Y Z ≤ ε := by
  have hc : ContinuousAt (fun x : ℝ ↦ Real.binEntropy x + x * Real.log n) 0 :=
    by fun_prop
  obtain ⟨η, hη, hContEps⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨η / 2, half_pos hη, fun {Ω α} _ Y Z s hs hY hpr ↦ ?_⟩
  have hq := uniform_event_prob_nonneg fun ω ↦ Y ω ≠ Z ω
  have hf := hContEps (x := uniformEventProb fun ω ↦ Y ω ≠ Z ω) (by simp [abs_of_nonneg hq]
                                                                    linarith)
  simp at hf
  have log_node_abs_le_sq : Real.log #s ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos #s with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    gcongr
  have h := cond_entropy_le_fano_of_range_subset Y Z (fun z ↦ z) s hY
  nlinarith [le_abs_self (Real.binEntropy (uniformEventProb fun ω ↦ Y ω ≠ Z ω) + (uniformEventProb fun ω ↦ Y ω ≠ Z ω) * Real.log n)]

end Shukta.BinaryPartitionApprox
namespace Shukta
set_option warn.classDefReducibility false

/-- Maps a product coordinate and bit index to a single coordinate in the binary product space. -/
def RichIndex.bitCoord (n : RichIndex) (j : ℕ) : BinaryIndex := Nat.pair (Nat.pair n.1 n.2) j
/-- Reads the k-bit unsigned integer associated with a coordinate from a binary configuration. -/
def RichIndex.binaryBlockVal (k : ℕ) (ω : ConfigSpace BinaryIndex) (n : RichIndex) :=
  ∑ j ∈ range k, (ω (n.bitCoord j) : ℕ) * 2 ^ (k - 1 - j)

namespace BinaryPartitionApprox
/-- Bijection between k-bit vectors and integers below 2^k in big-endian order. -/
def binaryDigitsEquiv (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem binaryBlockVal_eq_equiv (k : ℕ) (ω : ConfigSpace BinaryIndex) n :
    RichIndex.binaryBlockVal k ω n = binaryDigitsEquiv k fun j ↦ ω (n.bitCoord j) := by
  rw [RichIndex.binaryBlockVal, sum_range fun j ↦ (ω (n.bitCoord j) : ℕ) * 2 ^ (k - 1 - j), binaryDigitsEquiv,
      Equiv.trans_apply,
    finFunctionFinEquiv_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  show _ = (ω (n.bitCoord (Fin.rev (Fin.rev j) : ℕ)) : ℕ) * 2 ^ (Fin.rev j : ℕ)
  grind

end BinaryPartitionApprox

theorem RichIndex.approx_coord_lt_size (k : ℕ) (ω : ConfigSpace BinaryIndex) n :
    AlphabetFamily.size n * RichIndex.binaryBlockVal k ω n / 2 ^ k < AlphabetFamily.size n := Nat.div_lt_of_lt_mul (by nlinarith [AlphabetFamily.two_le n, (BinaryPartitionApprox.binaryBlockVal_eq_equiv k ω n ▸ Fin.isLt _ : RichIndex.binaryBlockVal k ω n < 2 ^ k)])

def RichIndex.approx (k : ℕ) (ω : ConfigSpace BinaryIndex) : ConfigSpace RichIndex := fun n ↦ ⟨_, RichIndex.approx_coord_lt_size k ω n⟩
/-- Finite set of binary coordinates used by the k-bit approximation on a finite support I. -/
def RichIndex.bitSupport (k : ℕ) (I : Finset RichIndex) : Finset BinaryIndex := I.biUnion fun n ↦
    (range k).image n.bitCoord
def IndexedPartitionFiltration.pull (k : ℕ) (x : IndexedPartitionFiltration RichIndex) : IndexedPartitionFiltration BinaryIndex :=
  fun t ↦ if t ≤ 0 then ⊥ else Setoid.comap (RichIndex.approx k) (x t)

namespace BinaryPartitionApprox
open SharedLabelAssignment
variable {I I' : Finset RichIndex} {J : Finset BinaryIndex} {k k' : ℕ}

theorem bitCoord_injective {n n' : RichIndex} {j j' : ℕ} (h : n.bitCoord j = n'.bitCoord j') : n = n' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h1
  exact ⟨Prod.ext h3 h4, h2⟩

theorem mem_bitSupport_iff {b : BinaryIndex} : b ∈ RichIndex.bitSupport k I ↔ ∃ n ∈ I, ∃ j < k, n.bitCoord j = b := by
  simp [RichIndex.bitSupport, mem_biUnion, mem_range]

theorem bitSupport_mono (hk : k ≤ k') (hI : I ⊆ I') : RichIndex.bitSupport k I ⊆ RichIndex.bitSupport k' I' := by
  grind [RichIndex.bitSupport]

theorem cyl_le_comap_approx (shift_scale_tendsto_atTop : RichIndex.bitSupport k I ⊆ J) : coordPartition J ≤
    Setoid.comap (RichIndex.approx k) (coordPartition I) := by
  intro ω ω' h
  rw [Setoid.comap_rel, HasSpliceSupportBounds.coordPartition_iff]
  intro n hn
  have hd : RichIndex.binaryBlockVal k ω n = RichIndex.binaryBlockVal k ω' n :=
    sum_congr rfl fun j hj ↦ by
      rw [HasSpliceSupportBounds.coordPartition_iff.1 h _ (shift_scale_tendsto_atTop (mem_bitSupport_iff.2 ⟨n, hn, j, mem_range.1 hj, rfl⟩))]
  grind [RichIndex.approx]

/-- Uniform probability of an event on a finite cylinder of a product space. -/
def cylProb {N} [AlphabetFamily N] [DecidableEq N] (J : Finset N) (p : ConfigSpace N → Prop) :=
  uniformEventProb fun a ↦ p (extendFromDenseImage J a)

/-- Surjective additive projection extracting k-bit blocks on support I from a binary cylinder J. -/
private def bitBlockProj (shift_scale_tendsto_atTop : RichIndex.bitSupport k I ⊆ J) : (J → Fin 2) →+ (I → Fin k → Fin 2) where
  toFun a i j := a ⟨i.1.bitCoord j, shift_scale_tendsto_atTop (mem_bitSupport_iff.2 ⟨i.1, i.2, j, j.2, rfl⟩)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem binaryBlockVal_eq_equiv_proj shift_scale_tendsto_atTop (a : J → Fin 2) (i : I) :
    RichIndex.binaryBlockVal k (extendFromDenseImage J a) i = binaryDigitsEquiv k (bitBlockProj shift_scale_tendsto_atTop a i) := by
  rw [binaryBlockVal_eq_equiv]
  congr 2
  funext j
  simp [extendFromDenseImage, bitBlockProj, (shift_scale_tendsto_atTop (mem_bitSupport_iff.2 ⟨i.1, i.2, j, j.2, rfl⟩))]

private theorem card_filter_fin_eq_range (m : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    #(univ.filter fun d : Fin m ↦ g d) = #((range m).filter g) := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map]
  rfl

theorem cylProb_forall_binaryBlockVal_eq_prod (shift_scale_tendsto_atTop : RichIndex.bitSupport k I ⊆ J) (p : RichIndex → ℕ → Prop) :
    cylProb J (fun ω ↦ ∀ n ∈ I, p n (RichIndex.binaryBlockVal k ω n)) = ∏ n ∈ I, uniformEventProb fun d : Fin (2 ^ k) ↦
        p n d := by
  refine (fin_prob_congr fun a ↦ by simp [← binaryBlockVal_eq_equiv_proj shift_scale_tendsto_atTop]).trans <| (fin_prob_comp_surj_addHom (bitBlockProj shift_scale_tendsto_atTop) (fun c ↦ by
    have hinj : Function.Injective fun p : I × Fin k ↦
        (⟨p.1.1.bitCoord p.2, shift_scale_tendsto_atTop (mem_bitSupport_iff.2 ⟨p.1.1, p.1.2, p.2, p.2.2, rfl⟩)⟩ : J) := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      obtain ⟨h1, h2⟩ := bitCoord_injective (congrArg Subtype.val h)
      aesop
    obtain ⟨a, ha⟩ := hinj.surjective_comp_right fun p ↦ c p.1 p.2
    exact ⟨a, funext fun i ↦ funext fun j ↦ congrFun ha (i, j)⟩) fun c ↦ ∀ i : I,
      p i (binaryDigitsEquiv k (c i))).trans ?_
  refine (fin_prob_comp_equiv (Equiv.piCongrRight fun _ : I ↦ binaryDigitsEquiv k) fun d ↦ ∀ i : I,
      p i (d i)).trans ?_
  exact (fin_prob_pi_forall_eq_prod fun (i : I) (d : Fin (2 ^ k)) ↦ p i d).trans
    (prod_coe_sort I fun n ↦ uniformEventProb fun d : Fin (2 ^ k) ↦ p n d)

private theorem mul_div_eq_iff_ceil_range {q m c d : ℕ} (hm : 0 < m) (hq : 0 < q) :
    q * d / m = c ↔ ⌈(c / q : ℝ) * m⌉₊ ≤ d ∧ d < ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := by
  have hq' : (0 : ℝ) < q := by simp_all
  have e1 : (c : ℝ) * m ≤ d * q ↔ c * m ≤ q * d := by
    norm_cast
    grind
  have e2 : (d : ℝ) * q < ((c + 1 : ℕ) : ℝ) * m ↔ q * d < (c + 1) * m := by
    norm_cast
    grind
  rw [Nat.ceil_le, Nat.lt_ceil, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq',
      lt_div_iff₀ hq', e1, e2,
    ← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm]
  omega

theorem fin_prob_scaled_div_eq_ceil_diff {q m c : ℕ} (hm : 0 < m) (hc : c < q) : uniformEventProb (fun d : Fin m ↦ q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : 0 < q := by omega
  have hB : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m :=
      Nat.ceil_le.2 <| mul_le_of_le_one_left (Nat.cast_nonneg _)
    (div_le_one_of_le₀ (by exact_mod_cast hc) (Nat.cast_nonneg _))
  have hcard : #(univ.filter fun d : Fin m ↦ q * (d : ℕ) / m = c) =
      ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ - ⌈(c / q : ℝ) * m⌉₊ := by
    rw [card_filter_fin_eq_range m fun d ↦ q * d / m = c, ← Nat.card_Ico]
    congr 1
    ext d
    simp only [mem_filter, mem_range, mem_Ico, mul_div_eq_iff_ceil_range hm hq]
    omega
  rw [fin_prob_eq_filter_card_div, hcard, Fintype.card_fin, Nat.cast_sub (Nat.ceil_mono (by bound)), sub_div]

theorem tendsto_prob_scaled_div_two_pow {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ ↦ uniformEventProb fun d : Fin (2 ^ k) ↦ q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have h2 := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  have key := ((tendsto_nat_ceil_mul_div_atTop (a := ((c + 1 : ℕ) / q : ℝ))
      (by positivity)).comp h2).sub
    ((tendsto_nat_ceil_mul_div_atTop (a := (c / q : ℝ)) (by positivity)).comp h2)
  rw [show ((c + 1 : ℕ) / q : ℝ) - c / q = 1 / q by grind] at key
  refine key.congr fun k ↦ ?_
  simp [fin_prob_scaled_div_eq_ceil_diff (by positivity : 0 < 2 ^ k) hc]

/-- The k-bit approximation becomes asymptotically uniform on any finite cylinder I. -/
theorem tendsto_cylProb_approx_uniform (I : Finset RichIndex) (samplePoint : ConfigSpace RichIndex) :
    Tendsto (fun k ↦ cylProb (RichIndex.bitSupport k I) fun ω ↦ coordPartition I (RichIndex.approx k ω) samplePoint) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (AlphabetFamily.size (n : RichIndex))))) := by
  have hc : (1 / Fintype.card ((n : I) → Fin (AlphabetFamily.size (n : RichIndex))) : ℝ) =
      ∏ n ∈ I, 1 / (AlphabetFamily.size n : ℝ) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, one_div, prod_inv_distrib]
    rw [prod_coe_sort I fun n ↦ (AlphabetFamily.size n : ℝ)]
  rw [hc]
  exact (tendsto_finsetProd I fun n _ ↦ tendsto_prob_scaled_div_two_pow (samplePoint n).isLt).congr fun k ↦ ((fin_prob_congr fun a ↦ by
    simp [HasSpliceSupportBounds.coordPartition_iff, Fin.ext_iff, RichIndex.approx]).trans
      (cylProb_forall_binaryBlockVal_eq_prod subset_rfl fun n d ↦ AlphabetFamily.size n * d / 2 ^ k = samplePoint n)).symm

theorem binaryBlockVal_succ (k : ℕ) (ω : ConfigSpace BinaryIndex) n :
    RichIndex.binaryBlockVal (k + 1) ω n = 2 * RichIndex.binaryBlockVal k ω n + ω (n.bitCoord k) := by
  simp only [RichIndex.binaryBlockVal, sum_range_succ, mul_sum, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero,
    mul_one]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [show k - j = k - 1 - j + 1 by grind, pow_succ]
  ring

theorem binaryBlockVal_add_bounds (k i : ℕ) (ω : ConfigSpace BinaryIndex) n : RichIndex.binaryBlockVal k ω n * 2 ^ i ≤
    RichIndex.binaryBlockVal (k + i) ω n ∧
    RichIndex.binaryBlockVal (k + i) ω n < (RichIndex.binaryBlockVal k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, binaryBlockVal_succ, pow_succ]
    have hb : (ω (n.bitCoord (k + i)) : ℕ) < 2 := (ω _).isLt
    grind

theorem card_monotone_jumps_le {f} (hf : Monotone f) m :
    #((range m).filter fun d ↦ f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_add_one, filter_insert]
    have := hf (Nat.le_add_right m 1)
    grind

theorem cylProb_approx_coord_ne_le (hk : k ≤ k') {n : RichIndex} (shift_scale_tendsto_atTop : RichIndex.bitSupport k {n} ⊆ J) :
    cylProb J (fun ω ↦ RichIndex.approx k ω n ≠ RichIndex.approx k' ω n) ≤ AlphabetFamily.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine (uniform_event_prob_mono fun a hSideCondition ↦ ?_).trans (((cylProb_forall_binaryBlockVal_eq_prod shift_scale_tendsto_atTop
    fun _ d ↦ AlphabetFamily.size n * d / 2 ^ k ≠ AlphabetFamily.size n * (d + 1) / 2 ^ k).trans (prod_singleton _ _)).le.trans ?_)
  · simp 
    intro heq
    obtain ⟨h1, h2⟩ := binaryBlockVal_add_bounds k i (extendFromDenseImage J a) n
    refine hSideCondition (Fin.ext (le_antisymm ?_ ?_))
    all_goals
      simp only [RichIndex.approx]
      rw [show 2 ^ (k + i) = 2 ^ i * 2 ^ k by rw [pow_add, mul_comm], ← Nat.div_div_eq_div_mul]
    · refine Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
      nlinarith
    · refine (Nat.div_le_div_right (Nat.div_le_of_le_mul ?_)).trans heq.ge
      nlinarith
  rw [fin_prob_eq_filter_card_div, card_filter_fin_eq_range (2 ^ k) fun d ↦ AlphabetFamily.size n * d / 2 ^ k ≠
      AlphabetFamily.size n * (d + 1) / 2 ^ k, Fintype.card_fin]
  have h := card_monotone_jumps_le (f := fun d ↦ AlphabetFamily.size n * d / 2 ^ k) (fun a b h ↦ Nat.div_le_div_right (Nat.mul_le_mul_left _ h)) (2 ^ k)
  rw [Nat.mul_div_cancel _ (by positivity)] at h
  push_cast
  gcongr

/-- Bounds the probability that k-bit and k'-bit approximations disagree on a finite support I. -/
theorem cylProb_approx_ne_cyl_le_sum_div (hk : k ≤ k') (shift_scale_tendsto_atTop : RichIndex.bitSupport k I ⊆ J) :
    cylProb J (fun ω ↦ ¬ coordPartition I (RichIndex.approx k ω) (RichIndex.approx k' ω)) ≤
        (∑ n ∈ I, AlphabetFamily.size n : ℝ) / 2 ^ k := by
  refine ((uniform_event_prob_mono fun a h ↦ ?_).trans (fin_prob_exists_le_sum I _)).trans <| (sum_le_sum fun n hn ↦
    cylProb_approx_coord_ne_le hk ((bitSupport_mono le_rfl (singleton_subset_iff.2 hn)).trans shift_scale_tendsto_atTop)).trans_eq (sum_div _ _ _).symm
  simpa [HasSpliceSupportBounds.coordPartition_iff] using h

end BinaryPartitionApprox
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace Shukta.BinaryPartitionApprox
open MetricCone IndexedPartitionFiltration
set_option warn.classDefReducibility false

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I : Finset N} {x y w : IndexedPartitionFiltration N}

open QuantileInnerProd (profileQuantile profileQuantile_eq_of_iff_le truncate_eq_self_of_pos coord_inf_complCoord_eq_bot supportedEntropyProfile
  quantile_stepFiltration quantile_eq_profileQuantile intervalIntegral_congr_entropy_Ioc filtrationEntropyProfile)

omit [DecidableEq N] in
theorem trunc_input_nonpos_eq_cyl (hx : x.ShiftedLatticeFiltration) {t} (ht : t ≤ 0) : x.truncateToFinset I t = coordPartition I := by
  rw [truncateToFinset, hx.2 t ht, bot_sup_eq]

def restrictToDigitInterval (φ : ℝ → ConstraintTerm N) : IndexedPartitionFiltration N := fun t ↦ if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem restrictToDigitInterval_of_pos (φ : ℝ → ConstraintTerm N) {t} (ht : 0 < t) : restrictToDigitInterval φ t = φ t := by grind [restrictToDigitInterval]

theorem restrictToDigitInterval_chain_and_supp {φ : ℝ → ConstraintTerm N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).IsFinitelySupportedSubspace I) : (restrictToDigitInterval φ).ShiftedLatticeFiltration ∧ (restrictToDigitInterval φ).IsSupportedFiltration I := by
  have neg : ∀ t, t ≤ 0 → restrictToDigitInterval φ t = ⊥ := fun t ht ↦ by grind [restrictToDigitInterval]
  obtain ⟨T, hT⟩ := high
  have on : (restrictToDigitInterval φ).IsSupportedFiltration I :=
    { mono := fun s t hst ↦ by
        unfold restrictToDigitInterval
        bound
      finite := (fin.insert ⊥).subset <| Set.range_subset_iff.2 fun t ↦ by
        unfold restrictToDigitInterval
        aesop
      left := fun t ↦ by
        obtain ⟨ε, hε, e⟩ := left t
        rcases le_or_gt t 0 with ht | ht
        · grind
        grind [restrictToDigitInterval]
      low := ⟨0, neg 0 le_rfl⟩
      high := ⟨max T 1, by
        rw [restrictToDigitInterval_of_pos φ (lt_max_of_lt_right one_pos), top_le_iff.1 (hT.symm.trans_le (mono (le_max_left T 1)))]⟩
      pos := fun t ht ↦ restrictToDigitInterval_of_pos φ ht ▸ pos t ht
      neg := fun t ht ↦ by rw [truncateToFinset, neg t ht, bot_sup_eq, coord_inf_complCoord_eq_bot] }
  tauto

def strictThresholdStep (I : Finset N) (x : IndexedPartitionFiltration N) r := {t | 0 < t ∧ r ≤ partitionEntropy I (x t)}

theorem mem_entropy_level_set_le_top (h : Monotone x) {T} (hT : x T = ⊤) {r} (hr : 0 < r) {t}
    (ht : t ∈ strictThresholdStep I x r) : t ≤ T := by
  refine le_of_not_gt fun hlt ↦ ?_
  have := ht.2
  rw [top_le_iff.1 (hT.symm.trans_le (h hlt.le)), partitionEntropy_top_eq_zero] at this
  linarith

theorem bddAbove_entropy_level_set (h : x.IsSupportedFiltration I) {r} (hr : 0 < r) : BddAbove (strictThresholdStep I x r) :=
  let ⟨_, hT⟩ := h.high
  ⟨_, fun _ ht ↦ mem_entropy_level_set_le_top h.mono hT hr ht⟩

theorem sSup_entropy_level_nonneg (r : ℝ) : 0 ≤ sSup (strictThresholdStep I x r) :=
  Real.sSup_nonneg fun _ ht ↦ ht.1.le

theorem clamped_floor_shift_eq_of_no_mismatch (hx : x.ShiftedLatticeFiltration) (h : x.IsSupportedFiltration I) {r} (hr : 0 < r) : x.exists_level_extension_gadget I r = sSup (strictThresholdStep I x r) := by
  have mem : ∀ t, 0 < t → (r ≤ partitionEntropy I (x.truncateToFinset I t) ↔ t ∈ strictThresholdStep I x r) := fun t ht ↦ by
    simp [strictThresholdStep, truncate_eq_self_of_pos h ht, ht]
  have ub := fun t ht ↦
    (le_or_gt t 0).elim (·.trans (sSup_entropy_level_nonneg r)) fun h0 ↦ le_csSup (bddAbove_entropy_level_set h hr) ((mem t h0).1 ht)
  exact le_antisymm (Real.sSup_le ub (sSup_entropy_level_nonneg r))
    (Real.sSup_le (fun t ht ↦ le_csSup ⟨_, ub⟩ ((mem t ht.1).2 ht)) (by
    by_cases e : r ≤ partitionEntropy I (x.truncateToFinset I 0)
    · exact le_csSup ⟨_, ub⟩ e
    refine Real.sSup_nonneg fun t ht ↦ (le_or_gt 0 t).resolve_right fun h0 ↦ e ?_
    rwa [trunc_input_nonpos_eq_cyl hx le_rfl, ← trunc_input_nonpos_eq_cyl (I := I) hx h0.le]))

theorem compat_of_sub_monotone_range (hw : Monotone w) (hx : x.ShiftedLatticeFiltration) (hy : y.ShiftedLatticeFiltration) (hSuppX : x.IsSupportedFiltration I) (hSuppY : y.IsSupportedFiltration I)
    (expandedFirstStageSize : ∀ t, 0 < t → ∃ s, x t = w s) (hRangeYSub : ∀ t, 0 < t → ∃ s, y t = w s) : IsChainCompatible I x y := by
  refine ⟨hSuppX, hSuppY, fun s t ↦ ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · left
    rw [trunc_input_nonpos_eq_cyl hx hs]
    exact le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · right
    rw [trunc_input_nonpos_eq_cyl hy ht]
    exact le_sup_right
  obtain ⟨a, hExpLogEquality⟩ := expandedFirstStageSize s hs
  obtain ⟨b, hSecondWitness⟩ := hRangeYSub t ht
  rw [truncate_eq_self_of_pos hSuppX hs, truncate_eq_self_of_pos hSuppY ht, hExpLogEquality, hSecondWitness]
  exact (le_total a b).imp (hw ·) (hw ·)

def cellGradeComplement (a : ℝ) (x : IndexedPartitionFiltration N) := restrictToDigitInterval fun t ↦ x (t + a)

theorem tailInput_chain_and_supp (h : x.IsSupportedFiltration I) {a : ℝ} (ha : 0 ≤ a) : (cellGradeComplement a x).ShiftedLatticeFiltration ∧ (cellGradeComplement a x).IsSupportedFiltration I := by
  obtain ⟨T, hT⟩ := h.high
  refine restrictToDigitInterval_chain_and_supp (fun s t hst ↦ h.mono (by linarith)) (h.finite.subset ?_) (fun t ↦ ?_)
    ⟨T - a, by simpa⟩ fun t ht ↦ h.pos _ (by linarith)
  · grind
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    grind

/-- Splits a piecewise-constant filtration realization into its first step plus the shifted tail. -/
theorem realization_eq_box_first_step_tail (m : GaussianModel N) (hx : x.ShiftedLatticeFiltration) (h : x.IsSupportedFiltration I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (F (x a))) ⊞₂ m.F (cellGradeComplement a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  obtain ⟨hy, on⟩ := tailInput_chain_and_supp h ha'.le
  have hz := isNonnegSupported_stepFiltration hY
  have sz := isSupported_stepFiltration hY
  obtain ⟨T, hT⟩ := h.high
  have rz : ∀ t, 0 < t → ∃ s, F (x a) t = x s := fun t ht ↦ by
    simp [F]
    grind
  refine GaussianRealization.realization_eq_convolve_of_innerProd m.normal hx hy hz
    (compat_of_sub_monotone_range h.mono hx hy h on (fun t _ ↦ ⟨t, rfl⟩) fun t ht ↦ ⟨t + a, restrictToDigitInterval_of_pos _ ht⟩)
    (compat_of_sub_monotone_range h.mono hx hz h sz (fun t _ ↦ ⟨t, rfl⟩) rz)
    (compat_of_sub_monotone_range h.mono hy hz on sz (fun t ht ↦ ⟨t + a, restrictToDigitInterval_of_pos _ ht⟩) rz) fun u hu ↦ ?_
  have iz := (supportedEntropyProfile sz).profileQuantile_mul_intervalIntegrable (supportedEntropyProfile hu)
  have iy := (supportedEntropyProfile on).profileQuantile_mul_intervalIntegrable (supportedEntropyProfile hu)
  simp [← quantile_eq_profileQuantile] at iz iy
  unfold filtrationInnerProd
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (iz.const_mul _) iy]
  refine intervalIntegral_congr_entropy_Ioc fun r hr ↦ ?_
  rw [quantile_stepFiltration hY hr, ← mul_assoc, ← add_mul]
  congr 1
  have qt := (supportedEntropyProfile on).le_profileQuantile_iff hr
  have hn := (qt 0).2 (by rw [filtrationEntropyProfile, trunc_input_nonpos_eq_cyl hy le_rfl]
                          simp_all)
  rw [quantile_eq_profileQuantile, quantile_eq_profileQuantile]
  by_cases e : r ≤ partitionEntropy I (x a)
  · rw [ite_eq_left e, mul_one]
    refine profileQuantile_eq_of_iff_le fun t ↦ ?_
    rcases le_or_gt t a with ht | ht
    · refine iff_of_true (le_trans ?_ ((supportedEntropyProfile h).anti ht)) (by linarith)
      rwa [filtrationEntropyProfile, truncate_eq_self_of_pos h ha']
    rw [← sub_le_iff_le_add', qt, filtrationEntropyProfile, filtrationEntropyProfile, truncate_eq_self_of_pos h (ha'.trans ht),
      truncate_eq_self_of_pos on (sub_pos.2 ht), cellGradeComplement, restrictToDigitInterval_of_pos _ (sub_pos.2 ht), sub_add_cancel]
  have small (t) (ht : 0 < t) : ¬r ≤ partitionEntropy I (x t) := by
    rcases le_total t a with le | le
    · simp_all
    exact fun he ↦ e (he.trans (partitionEntropy_anti I (h.mono le)))
  have z : profileQuantile (filtrationEntropyProfile I (cellGradeComplement a x)) r = 0 := by
    refine profileQuantile_eq_of_iff_le fun t ↦ ?_
    rw [filtrationEntropyProfile]
    rcases le_or_gt t 0 with ht | ht
    · rw [trunc_input_nonpos_eq_cyl hy ht]
      simp_all
    rw [truncate_eq_self_of_pos on ht, cellGradeComplement, restrictToDigitInterval_of_pos _ ht]
    grind
  rw [ite_eq_right e, mul_zero, z, zero_add]
  refine profileQuantile_eq_of_iff_le fun t ↦ ?_
  rw [filtrationEntropyProfile]
  rcases le_or_gt t 0 with ht | ht
  · rw [trunc_input_nonpos_eq_cyl hx ht]
    simp_all
  rw [truncate_eq_self_of_pos h ht]
  grind

theorem realization_dist_step_eq_sqrt_diff (m : GaussianModel N) {Z Y} (integerNodeProjectiveConv : Z.IsFinitelySupportedSubspace I) (le : Z ≤ Y) :
    dist (m.F (F Z)) (m.F (F Y)) = √(partitionEntropy I Z - partitionEntropy I Y) := by
  obtain ⟨hc, hIntermediateRelation⟩ := chainCompatible_and_innerProd_step integerNodeProjectiveConv le
  rw [← Real.sqrt_sq dist_nonneg]
  rw [m.rep.dist_realization_eq_chain_dist isAdmissibleClass_nonnegSupport m.gaussianModel_isGaussianDegreeSystem (isNonnegSupported_stepFiltration integerNodeProjectiveConv) (isNonnegSupported_stepFiltration (integerNodeProjectiveConv.trans le)) hc, l2Dist_sq_eq_innerProd_expand hc.1 hc.2.1,
    (chainCompatible_and_innerProd_step integerNodeProjectiveConv le_rfl).2, (chainCompatible_and_innerProd_step (integerNodeProjectiveConv.trans le) le_rfl).2, hIntermediateRelation]
  ring

open SharedLabelAssignment

section RenamingActionSection
variable {N N' : Type} [AlphabetFamily N] [DecidableEq N] [AlphabetFamily N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : IndexedPartitionFiltration N} {A A' : ConfigSpace N' → ConfigSpace N}

/-- Pulls back a partition input along a map between product configuration spaces. -/
def comapInput (A : ConfigSpace N' → ConfigSpace N) (x : IndexedPartitionFiltration N) := restrictToDigitInterval fun t ↦ Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem subspace_pullback_mono A : Monotone (Setoid.comap A : ConstraintTerm N → ConstraintTerm N') :=
  fun _ _ h _ _ hab ↦ h hab

private theorem cyl_iff_restrict_eq {M} [AlphabetFamily M] {K} {u v : ConfigSpace M} :
    coordPartition K u v ↔ (fun n : K ↦ u n) = fun n : K ↦ v n := Iff.rfl

private theorem setoid_comap_top (A : ConfigSpace N' → ConfigSpace N) : Setoid.comap A (⊤ : ConstraintTerm N) = ⊤ :=
  rfl

omit [DecidableEq N] [DecidableEq N'] in
private theorem comapInput_of_pos {t : ℝ} (ht : 0 < t) : comapInput A x t = Setoid.comap A (x t) :=
  restrictToDigitInterval_of_pos _ ht

theorem comapInput_chain_and_supp (h : x.IsSupportedFiltration I) (hA : coordPartition J ≤ Setoid.comap A (coordPartition I)) :
    (comapInput A x).ShiftedLatticeFiltration ∧ (comapInput A x).IsSupportedFiltration J :=
  restrictToDigitInterval_chain_and_supp ((subspace_pullback_mono A).comp h.mono)
    ((h.finite.image _).subset (Set.range_comp (Setoid.comap A) x).le)
    (fun t ↦ (h.left t).imp fun _ ⟨hε, hs⟩ ↦
      ⟨hε, fun s hs' ↦ congrArg (Setoid.comap A) (hs s hs')⟩)
    (h.high.imp fun _ ht ↦ (congrArg _ ht).trans (setoid_comap_top A))
    fun t ht ↦ hA.trans (subspace_pullback_mono A (h.pos t ht))

theorem restrict_zeroExtend_eq (I : Finset N) b :
    (fun n : I ↦ extendFromDenseImage I b n) = b := by
  simp [extendFromDenseImage]

theorem cyl_embed_iff_restrict_eq {ω : ConfigSpace N} {b : (n : I) → Fin (AlphabetFamily.size (n : N))} :
    coordPartition I ω (extendFromDenseImage I b) ↔ (fun n : I ↦ ω n) = b := by
  rw [cyl_iff_restrict_eq, restrict_zeroExtend_eq]

theorem coordPartition_zeroExtend_self I (ω : ConfigSpace N) : coordPartition I ω (extendFromDenseImage I fun n ↦ ω n) :=
  cyl_embed_iff_restrict_eq.2 rfl

theorem entropy_comap_eq_quotient_entropy J (A : ConfigSpace N' → ConfigSpace N) (Y : ConstraintTerm N) :
    partitionEntropy J (Setoid.comap A Y) = H fun a ↦ Quotient.mk Y (A (extendFromDenseImage J a)) :=
  (partitionEntropy_eq_quotient_entropy J _).trans (entropy_eq_of_same_fibers fun _ _ ↦ by
    simp [Quotient.eq]
    rfl)

theorem entropy_comap_inf_sub_eq_cond_entropy J (A A' : ConfigSpace N' → ConfigSpace N) (Y : ConstraintTerm N) :
    partitionEntropy J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - partitionEntropy J (Setoid.comap A' Y) =
      conditionalEntropy (fun a ↦ Quotient.mk Y (A (extendFromDenseImage J a))) fun a ↦ Quotient.mk Y (A' (extendFromDenseImage J a)) := by
  rw [entropy_comap_eq_quotient_entropy J A' Y, partitionEntropy_eq_quotient_entropy, conditionalEntropy]
  congr 1
  exact entropy_eq_of_same_fibers fun _ _ ↦ by
    simp [Quotient.eq]
    rfl

/-- Remove the first constant interval. Each recursive call drops one value from the
positive range of the original filtration, for both pullbacks at once. -/
theorem dist_comap_le (m : GaussianModel N') (hA : coordPartition J ≤ Setoid.comap A (coordPartition I))
    (hB : coordPartition J ≤ Setoid.comap A' (coordPartition I)) {ε : ℝ} (he : 0 ≤ ε)
    (close : ∀ Y : ConstraintTerm N, Y.IsFinitelySupportedSubspace I →
      dist (m.F (F (Setoid.comap A Y))) (m.F (F (Setoid.comap A' Y))) ≤ ε)
    {x : IndexedPartitionFiltration N} (h : x.IsSupportedFiltration I) {T : ℝ} (hT : 0 ≤ T) (top : x T = ⊤) :
    dist (m.F (comapInput A x)) (m.F (comapInput A' x)) ≤ T * ε := by
  have fin : (x '' Set.Ioi 0).Finite := h.finite.subset (Set.image_subset_range _ _)
  obtain ⟨t, ht, hm⟩ := fin.exists_minimalFor' x _ Set.nonempty_Ioi
  have lo (s : ℝ) (hs : 0 < s) :=
    (le_total s t).elim (fun e ↦ hm hs (h.mono e)) (h.mono ·)
  by_cases e : x t = ⊤
  · have eq : comapInput A x = comapInput A' x := by
      funext s
      rcases le_or_gt s 0 with hs | hs
      · simp [comapInput, restrictToDigitInterval, hs]
      rw [comapInput_of_pos hs, comapInput_of_pos hs, top_unique (e.ge.trans (lo s hs)), setoid_comap_top, setoid_comap_top]
    simpa [eq] using mul_nonneg hT he
  let S := {s | x s = x t}
  have ne : S.Nonempty := ⟨t, rfl⟩
  have ub := fun s hs ↦ le_of_not_ge fun hTs ↦
    e ((show x s = x t from hs).symm.trans (top_unique (top.ge.trans (h.mono hTs))))
  let a := sSup S
  have bound : a ≤ T := csSup_le ne ub
  have ha : 0 < a := ht.trans_le (le_csSup ⟨T, ub⟩ rfl)
  have ea : x a = x t := by
    obtain ⟨d, hd, hd'⟩ := h.left a
    obtain ⟨s, hs, hsd⟩ := exists_lt_of_lt_csSup ne (sub_lt_self a hd)
    exact (hd' s ⟨hsd, le_csSup ⟨T, ub⟩ hs⟩).symm.trans hs
  let y := cellGradeComplement a x
  have lt : y '' Set.Ioi 0 ⊂ x '' Set.Ioi 0 := by
    refine ⟨?_, fun inv ↦ ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨s + a, add_pos hs ha, (restrictToDigitInterval_of_pos (fun t ↦ x (t + a)) hs).symm⟩
    obtain ⟨s, hs, eq⟩ := inv ⟨t, ht, rfl⟩
    exact (lt_add_of_pos_left a hs).not_ge (le_csSup ⟨T, ub⟩ ((restrictToDigitInterval_of_pos _ hs).symm.trans eq))
  let d : ℝ≥0 := ⟨a, ha.le⟩
  have step {B} (hb : coordPartition J ≤ Setoid.comap B (coordPartition I)) :
      m.F (comapInput B x) = d • m.F (F (Setoid.comap B (x a))) ⊞₂ m.F (comapInput B y) := by
    obtain ⟨c, o⟩ := comapInput_chain_and_supp h hb
    have comm : cellGradeComplement a (comapInput B x) = comapInput B y := by
      funext s
      simp [comapInput, y, cellGradeComplement, restrictToDigitInterval]
      bound
    rw [← comm, ← comapInput_of_pos (A := B) (x := x) ha]
    refine realization_eq_box_first_step_tail m c o (a := d) ha fun s hs le ↦ ?_
    erw [comapInput_of_pos hs, comapInput_of_pos ha, le_antisymm (h.mono le) (ea.le.trans (lo s hs))]
    rfl
  have rem : y (T - a) = ⊤ := by
    have hlt := bound.lt_of_ne fun he ↦ e (ea.symm.trans (he ▸ top))
    simp [y, cellGradeComplement, restrictToDigitInterval_of_pos _ (sub_pos.2 hlt), top]
  rw [step hA, step hB]
  refine (dist_box_le_sum_dist _ _ _ _).trans ?_
  erw [dist_scale_cone_points]
  exact (add_le_add (mul_le_mul_of_nonneg_left (close _ (h.pos a ha)) ha.le) (dist_comap_le m hA hB he close (tailInput_chain_and_supp h ha.le).2 (sub_nonneg.2 bound) rem)).trans_eq (by ring)
termination_by (x '' Set.Ioi 0).ncard
decreasing_by exact Set.ncard_lt_ncard lt fin

/-- Two maps agreeing with high probability produce close pulled-back filtration realizations. -/
theorem exists_delta_realization_dist_comap_le (m : GaussianModel N') (h : x.IsSupportedFiltration I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Finset N') (A A' : ConfigSpace N' → ConfigSpace N),
      coordPartition J ≤ Setoid.comap A (coordPartition I) → coordPartition J ≤ Setoid.comap A' (coordPartition I) →
      cylProb J (fun ω ↦ ¬ coordPartition I (A ω) (A' ω)) ≤ δ →
      dist (m.F (comapInput A x)) (m.F (comapInput A' x)) ≤ ε := by
  classical
  obtain ⟨t₀, ht₀⟩ := h.high
  have hT : (0 : ℝ) < max t₀ 1 := lt_max_of_lt_right one_pos
  have he := div_pos hε hT
  obtain ⟨δ, hδ, hF⟩ := exists_delta_cond_entropy_le_of_close (Fintype.card ((n : I) → Fin (AlphabetFamily.size (n : N))))
    (pow_pos (half_pos he) 2)
  refine ⟨δ, hδ, fun J A A' hA hA' hp ↦ (dist_comap_le m hA hA' he.le (fun Y hY ↦ ?_) h hT.le
    (top_unique (ht₀.ge.trans (h.mono (le_max_left _ _))))).trans_eq (by field_simp)⟩
  have key : ∀ B B' : ConfigSpace N' → ConfigSpace N, cylProb J (fun ω ↦ ¬ coordPartition I (B ω) (B' ω)) ≤ δ →
      √(partitionEntropy J (Setoid.comap B Y ⊓ Setoid.comap B' Y) - partitionEntropy J (Setoid.comap B' Y)) ≤ ε / max t₀ 1 / 2 := by
    intro B B' hB
    rw [entropy_comap_inf_sub_eq_cond_entropy, Real.sqrt_le_left (half_pos he).le]
    exact hF _ _ (univ.image fun b ↦ Quotient.mk Y (extendFromDenseImage I b))
      (card_image_le.trans_eq card_univ)
      (fun a ↦ mem_image.2 ⟨fun n : I ↦ B (extendFromDenseImage J a) n, mem_univ _,
        (Quotient.sound (hY (coordPartition_zeroExtend_self I _))).symm⟩)
      ((uniform_event_prob_mono fun _ h hf ↦ h (Quotient.sound (hY hf))).trans hB)
  have h2 := key A' A ((uniform_event_prob_mono fun _ h h' ↦ h ((coordPartition I).symm h')).trans hp)
  rw [inf_comm] at h2
  have hm := le_inf (hA.trans (subspace_pullback_mono A hY)) (hA'.trans (subspace_pullback_mono A' hY))
  refine (dist_triangle_left _ _ (m.F (F (Setoid.comap A Y ⊓ Setoid.comap A' Y)))).trans ?_
  rw [realization_dist_step_eq_sqrt_diff m hm inf_le_left, realization_dist_step_eq_sqrt_diff m hm inf_le_right]
  linarith [key A A' hp]

omit [DecidableEq N] [DecidableEq N'] in
theorem comapInput_move_eq (A : ConfigSpace N' → ConfigSpace N) (g : Equiv.Perm (ConfigSpace N')) x :
    (comapInput A x).move g = comapInput (A ∘ g.symm) x := by
  funext t
  by_cases ht : t ≤ 0
  · simp [move, comapInput, restrictToDigitInterval, ite_eq_left ht]
    exact eq_bot_iff.2 fun a b h ↦ g.symm.injective h
  · simp [move, comapInput, restrictToDigitInterval, ite_eq_right ht]
    rfl

theorem entropy_comap_le_log_card (J : Finset N') (A : ConfigSpace N' → ConfigSpace N) {Y : ConstraintTerm N} (hY : Y.IsFinitelySupportedSubspace I) :
    partitionEntropy J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (AlphabetFamily.size (n : N)))) := by
  rw [entropy_comap_eq_quotient_entropy]
  exact (entropy_le_of_fiber_refinement (Z := fun a ↦ fun n : I ↦ A (extendFromDenseImage J a) n)
    fun a a' h ↦ Quotient.sound (hY h)).trans (entropy_le_log_fintype_card _)

theorem chain_inner_eq_integral_sSup_prod (hx : x.ShiftedLatticeFiltration) (h : x.IsSupportedFiltration I) {x'} (hx' : x'.ShiftedLatticeFiltration) (h' : x'.IsSupportedFiltration I)
    {L} (hL : ∀ t, 0 < t → partitionEntropy I (x t) ≤ L) :
    filtrationInnerProd I x x' = ∫ r in Set.Ioc 0 L, sSup (strictThresholdStep I x r) * sSup (strictThresholdStep I x' r) := by
  have off : ∀ M, ∀ r ∈ Set.Ioc 0 M \ Set.Ioc 0 (min L (partitionEntropy I (coordPartition I))),
      sSup (strictThresholdStep I x r) * sSup (strictThresholdStep I x' r) = 0 := fun M r hr ↦ by
    rw [Set.eq_empty_of_forall_notMem (s := strictThresholdStep I x r) fun t ⟨ht, hOtherIndexRelation⟩ ↦ hr.2 ⟨hr.1.1,
      le_min (hOtherIndexRelation.trans (hL t ht)) (hOtherIndexRelation.trans (partitionEntropy_anti I (h.pos t ht)))⟩, Real.sSup_empty, zero_mul]
  rw [filtrationInnerProd, intervalIntegral.integral_of_le (partitionEntropy_nonneg _ _)]
  calc _ = ∫ r in Set.Ioc 0 (partitionEntropy I (coordPartition I)), sSup (strictThresholdStep I x r) * sSup (strictThresholdStep I x' r) :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          simp [clamped_floor_shift_eq_of_no_mismatch hx h hr.1, clamped_floor_shift_eq_of_no_mismatch hx' h' hr.1]
    _ = _ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_right _ _)) (off _),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_left _ _)) (off _)]

/-- Extends a permutation of finite cylinder coordinates to the full product space. -/
private def extendCoordPerm (J : Finset N') (e : Equiv.Perm ((n : J) → Fin (AlphabetFamily.size (n : N')))) :
    Equiv.Perm (ConfigSpace N') where
  toFun ω n := if hn : n ∈ J then e (fun m : J ↦ ω m) ⟨n, hn⟩ else ω n
  invFun ω n := if hn : n ∈ J then e.symm (fun m : J ↦ ω m) ⟨n, hn⟩ else ω n
  left_inv ω := funext fun n ↦ by simp_all
  right_inv ω := funext fun n ↦ by simp_all

private theorem extendCoordPerm_restrict_eq e
    ω :
    (fun m : J ↦ extendCoordPerm J e ω m) = e fun m : J ↦ ω m := funext fun m ↦ dite_eq_left m.2

/-- Finds a coordinate renaming aligning two maps up to their total variation distance on I. -/
theorem exists_renaming_disagree_le_tv (A : ConfigSpace N' → ConfigSpace N) (hA' : coordPartition J ≤ Setoid.comap A' (coordPartition I)) :
    ∃ h, Renaming h J ∧ cylProb J (fun ω ↦ ¬ coordPartition I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (AlphabetFamily.size (n : N)),
        |uniformEventProb (fun a ↦ (fun n : I ↦ A (extendFromDenseImage J a) n) = b) -
          uniformEventProb fun a ↦ (fun n : I ↦ A' (extendFromDenseImage J a) n) = b| := by
  obtain ⟨e, he⟩ := exists_perm_disagree_le_tv_dist (fun a ↦ fun n : I ↦ A (extendFromDenseImage J a) n)
    fun a ↦ fun n : I ↦ A' (extendFromDenseImage J a) n
  refine ⟨extendCoordPerm J e.symm, ⟨fun ω ↦ HasSpliceSupportBounds.complCoordPartition_iff.2 fun n hn ↦ dite_eq_right hn, fun ω ω' hω ↦
    cyl_iff_restrict_eq.2 (by rw [extendCoordPerm_restrict_eq, extendCoordPerm_restrict_eq, cyl_iff_restrict_eq.1 hω])⟩,
    (fin_prob_congr fun a ↦ ?_).trans_le he⟩
  have h1 : coordPartition I (A' ((extendCoordPerm J e.symm).symm (extendFromDenseImage J a))) (A' (extendFromDenseImage J (e a))) :=
    hA' (cyl_embed_iff_restrict_eq.2 ((extendCoordPerm_restrict_eq e _).trans (congrArg e (restrict_zeroExtend_eq J a))))
  dsimp only
  rw [cyl_iff_restrict_eq, cyl_iff_restrict_eq.1 h1, eq_comm]

private theorem renaming_symm_restrict_iff {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (u : ConfigSpace N)
    b :
    (fun n : I ↦ g.symm u n) = b ↔ (fun n : I ↦ u n) = fun n : I ↦ g (extendFromDenseImage I b) n := by
  have key :=
    fun v ↦ by
      have := hg.2 _ _ (coordPartition_zeroExtend_self I (g.symm v))
      rwa [Equiv.apply_symm_apply] at this
  have inj : Function.Injective fun c ↦ fun n : I ↦ g (extendFromDenseImage I c) n :=
    Finite.injective_iff_surjective.2 fun d ↦ ⟨_, (key _).symm.trans (restrict_zeroExtend_eq I d)⟩
  exact ⟨fun hb ↦ hb ▸ key u, fun hu ↦ inj ((key u).symm.trans hu)⟩
end RenamingActionSection

variable {I : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex}

theorem pull_eq_residue_block_product (k : ℕ) (x : IndexedPartitionFiltration RichIndex) : x.pull k = comapInput (RichIndex.approx k) x := rfl

theorem pull_chain_and_supp (k : ℕ) (h : x.IsSupportedFiltration I) : (x.pull k).ShiftedLatticeFiltration ∧ (x.pull k).IsSupportedFiltration (RichIndex.bitSupport k I) :=
  comapInput_chain_and_supp h (cyl_le_comap_approx subset_rfl)

theorem tendsto_prob_approx_coord_uniform (I : Finset RichIndex) (b : (n : I) → Fin (AlphabetFamily.size (n : RichIndex))) :
    Tendsto (fun k ↦ uniformEventProb fun a ↦ (fun n : I ↦ RichIndex.approx k (extendFromDenseImage (RichIndex.bitSupport k I) a) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (AlphabetFamily.size (n : RichIndex))))) := by
  simpa only [cylProb, cyl_embed_iff_restrict_eq] using tendsto_cylProb_approx_uniform I (extendFromDenseImage I b)

/-- Entropy of pulled-back partitions converges to the original partition entropy as k → ∞. -/
theorem tendsto_entropy_comap_approx {Y : ConstraintTerm RichIndex} (hY : Y.IsFinitelySupportedSubspace I) :
    Tendsto (fun k ↦ partitionEntropy (RichIndex.bitSupport k I) (Setoid.comap (RichIndex.approx k) Y)) atTop
      (𝓝 (partitionEntropy I Y)) := by
  rw [partitionEntropy_eq_quotient_entropy]
  refine (tendsto_entropy_of_equidistributed _ (tendsto_prob_approx_coord_uniform I)
    fun b ↦ Quotient.mk Y (extendFromDenseImage I b)).congr fun k ↦ ?_
  rw [entropy_comap_eq_quotient_entropy]
  exact congrArg H <| funext fun _ ↦ (Quotient.sound (hY (coordPartition_zeroExtend_self I _))).symm

theorem eventually_entropy_level_pull_eq (h : x.IsSupportedFiltration I) {r : ℝ} (hr : r ∉ partitionEntropy I '' Set.range x) :
    ∀ᶠ k in atTop, strictThresholdStep (RichIndex.bitSupport k I) (x.pull k) r = strictThresholdStep I x r := by
  have hEventuallyLocal : ∀ Y ∈ Set.range x ∩ {Y | ConstraintTerm.IsFinitelySupportedSubspace Y I}, ∀ᶠ k in atTop,
      (r ≤ partitionEntropy (RichIndex.bitSupport k I) (Setoid.comap (RichIndex.approx k) Y) ↔ r ≤ partitionEntropy I Y) := by
    rintro Y ⟨⟨t, rfl⟩, hY⟩
    rcases lt_or_gt_of_ne (fun e ↦ hr ⟨x t, ⟨t, rfl⟩, e.symm⟩ : r ≠ partitionEntropy I (x t)) with hl | hl
    · exact ((tendsto_entropy_comap_approx hY).eventually (lt_mem_nhds hl)).mono fun k hk ↦
        iff_of_true hk.le hl.le
    · exact ((tendsto_entropy_comap_approx hY).eventually (gt_mem_nhds hl)).mono fun k hk ↦
        iff_of_false hk.not_ge hl.not_ge
  refine ((eventually_all_finite (h.finite.inter_of_left _)).2 hEventuallyLocal).mono fun k hk ↦
    Set.ext fun t ↦ ?_
  refine and_congr_right fun ht ↦ ?_
  rw [pull_eq_residue_block_product, comapInput_of_pos ht]
  exact hk _ ⟨⟨t, rfl⟩, h.pos t ht⟩

/-- Chain inner products of pulled-back inputs converge to the original chain inner product. -/
theorem tendsto_chain_inner_pull (hx : x.ShiftedLatticeFiltration) (hx' : x'.ShiftedLatticeFiltration) (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) :
    Tendsto (fun k ↦ filtrationInnerProd (RichIndex.bitSupport k I) (x.pull k) (x'.pull k)) atTop
      (𝓝 (filtrationInnerProd I x x')) := by
  obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := And.intro h.high h'.high
  obtain ⟨T, hT, hTopTimeX, hTopTimeXPrime⟩ : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := ⟨max (max t t') 1, lt_max_of_lt_right one_pos,
    top_unique (ht.symm.trans_le (h.mono (by simp))), top_unique (ht'.symm.trans_le (h'.mono (by simp)))⟩
  set L := Real.log (Fintype.card ((n : I) → Fin (AlphabetFamily.size (n : RichIndex))))
  have top : ∀ {y : IndexedPartitionFiltration RichIndex}, y.IsSupportedFiltration I → y T = ⊤ → ∀ k r, 0 < r →
      ‖sSup (strictThresholdStep (RichIndex.bitSupport k I) (y.pull k) r)‖ ≤ T := fun hy hyT k r hr ↦ by
    rw [Real.norm_of_nonneg (sSup_entropy_level_nonneg r)]
    exact Real.sSup_le (fun _ ↦ mem_entropy_level_set_le_top (pull_chain_and_supp k hy).2.mono
      (by rw [pull_eq_residue_block_product, comapInput_of_pos hT, hyT, setoid_comap_top]) hr) hT.le
  have profile_measurable : ∀ {y : IndexedPartitionFiltration BinaryIndex} {J : Finset BinaryIndex}, y.IsSupportedFiltration J →
      AEMeasurable (fun r ↦ sSup (strictThresholdStep J y r)) (volume.restrict (Set.Ioc 0 L)) := fun {y J} hy ↦
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioc fun r hr r' _ hrr' ↦ by
      rcases (strictThresholdStep J y r').eq_empty_or_nonempty with e | e
      · rw [e, Real.sSup_empty]
        exact sSup_entropy_level_nonneg r
      · exact csSup_le_csSup (bddAbove_entropy_level_set hy hr.1) e fun t ht ↦ ⟨ht.1, hrr'.trans ht.2⟩
  rw [chain_inner_eq_integral_sSup_prod hx h hx' h' (L := L) fun t ht ↦ entropy_comap_le_log_card I id (h.pos t ht)]
  refine Tendsto.congr (fun k ↦ (chain_inner_eq_integral_sSup_prod (pull_chain_and_supp k h).1 (pull_chain_and_supp k h).2
    (pull_chain_and_supp k h').1 (pull_chain_and_supp k h').2 (L := L) fun t ht ↦ ?_).symm) ?_
  · rw [pull_eq_residue_block_product, comapInput_of_pos ht]
    exact entropy_comap_le_log_card _ _ (h.pos t ht)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ T * T)
    (fun k ↦ ((profile_measurable (pull_chain_and_supp k h).2).mul (profile_measurable (pull_chain_and_supp k h').2)).aestronglyMeasurable)
    (integrable_const _) (fun k ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul]
    exact mul_le_mul (top h hTopTimeX k r hr.1) (top h' hTopTimeXPrime k r hr.1) (norm_nonneg _) hT.le
  · filter_upwards [ae_restrict_of_ae (((h.finite.image (partitionEntropy I)).union
      (h'.finite.image (partitionEntropy I))).countable.ae_notMem volume)] with r hr
    exact tendsto_const_nhds.congr' (((eventually_entropy_level_pull_eq h fun e ↦ hr (Or.inl e)).and
      (eventually_entropy_level_pull_eq h' fun e ↦ hr (Or.inr e))).mono fun k hk ↦ by
        simp_all)

/-- Approximates a coordinate renaming on the general product space by binary coordinate renamings. -/
theorem exists_binary_renaming_approx {g : Equiv.Perm (ConfigSpace RichIndex)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (ConfigSpace BinaryIndex), (∀ k, Renaming (h k) (RichIndex.bitSupport k I)) ∧
      Tendsto (fun k ↦ cylProb (RichIndex.bitSupport k I) fun ω ↦
        ¬ coordPartition I (g.symm (RichIndex.approx k ω)) (RichIndex.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h hh hb using fun k ↦ exists_renaming_disagree_le_tv (J := RichIndex.bitSupport k I)
    (fun ω ↦ g.symm (RichIndex.approx k ω)) (cyl_le_comap_approx (k := k) subset_rfl)
  refine ⟨h, hh, squeeze_zero (fun k ↦ uniform_event_prob_nonneg _) hb ?_⟩
  simpa only [sub_self, abs_zero, sum_const_zero] using
    tendsto_finsetSum univ fun b _ ↦
    (((tendsto_prob_approx_coord_uniform I fun n : I ↦ g (extendFromDenseImage I b) n).congr fun _ ↦
    fin_prob_congr fun _ ↦ (renaming_symm_restrict_iff hg _ b).symm).sub (tendsto_prob_approx_coord_uniform I b)).abs

end Shukta.BinaryPartitionApprox
end
end
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space BinaryPartitionApprox
universe u

namespace IndexedPartitionFiltration
variable {I I' : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex} (k : ℕ)
theorem bitSupport_disjoint_of_disjoint (h : Disjoint I I') : Disjoint (RichIndex.bitSupport k I) (RichIndex.bitSupport k I') :=
  Finset.disjoint_left.2 fun b hb hb' ↦ by
    obtain ⟨n, hn, j, -, rfl⟩ := mem_bitSupport_iff.1 hb
    obtain ⟨n', hn', j', -, e⟩ := mem_bitSupport_iff.1 hb'
    exact Finset.disjoint_left.1 h hn ((bitCoord_injective e).1 ▸ hn')
theorem pull_add_eq : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [pull, add, ht]
  rfl

end IndexedPartitionFiltration

namespace SubspaceTerm
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_term_finset_inf {J : Type} (s : Finset J) (w : J → SubspaceTerm R A ι) :
    ∃ w' : SubspaceTerm R A ι, ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j ↦ (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.comap 0 (.bot ι), fun M U ↦ by simp [eval]⟩
  | cons j s hj ih => exact ⟨.inf (w j) ih.choose, fun M U ↦ by simp [eval, ih.choose_spec]⟩

theorem exists_term_repeat_subspace (w : SubspaceTerm R A ι) (κ : Type) [Fintype κ] : ∃ w' : SubspaceTerm R A (ι × κ),
    ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), w'.eval U = SubspaceSystem.Sub.indexedSubspaceProduct fun _ : κ ↦ w.eval U := by
  obtain ⟨v, statusFlagWeight⟩ :=
    exists_term_finset_inf Finset.univ fun j : κ ↦ comap (reindexMatrix R fun i : ι ↦ (i, j)) w
  exact ⟨v, fun M U ↦ by rw [statusFlagWeight, SubspaceSystem.Sub.indexed_product_eq_inf_pullbacks]
                         rfl⟩

theorem exists_term_tensor_subspace (w : SubspaceTerm R A ι) (w' : SubspaceTerm R A κ) : ∃ v : SubspaceTerm R A (ι × κ),
    ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), v.eval U = (w.eval U).subspaceTensorBox (w'.eval U) := by
  obtain ⟨v₁, h₁⟩ := exists_term_repeat_subspace.{u} w κ
  obtain ⟨v₂, h₂⟩ := exists_term_repeat_subspace.{u} w' ι
  classical
  exact ⟨.inf v₁ (.comap (fun p q ↦ if p = q.swap then 1 else 0) v₂),
    fun M U ↦ by simp [eval, SubspaceSystem.Sub.subspaceTensorBox, h₁, h₂]⟩
end SubspaceTerm

variable {N : Type} [AlphabetFamily N] {K : Type} [Field K] {Q : IndexedPartitionFiltration N → Prop}

/-- Represents any subspace generated by filtration steps as the evaluation of a formal term. -/
theorem exists_term_of_generated_subspace {M : RankedSubspaceSystem.{u} K} {F : IndexedPartitionFiltration N → M.F} {A : Finset N} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : SubspaceSystem.IsGeneratedSubspace (supportedStepSet Q F A) ι S) : ∃ w : SubspaceTerm K ({x // Q x} × ℝ) ι, w.eval (indexedStepFamily Q F) = S ∧
      ∀ (M' : RankedSubspaceSystem.{u} K) (F' : IndexedPartitionFiltration N → M'.F) (𝒰 : Set (M'.Sub Unit)),
        (∀ x a, Q x → x.IsSupportedFiltration A → (F' x).step a ∈ 𝒰) → SubspaceSystem.IsGeneratedSubspace 𝒰 ι (w.eval (indexedStepFamily Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hA, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h ↦ .gen (h x a hx hA)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ ↦ .bot ι⟩
  | inf _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.inf w w', rfl, fun M' F' 𝒰 h ↦ (hw M' F' 𝒰 h).inf (hw' M' F' 𝒰 h)⟩
  | sup _ _ ih ih' =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨w', rfl, hw'⟩ := ih'
    exact ⟨.sup w w', rfl, fun M' F' 𝒰 h ↦ (hw M' F' 𝒰 h).sup (hw' M' F' 𝒰 h)⟩
  | map t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.map t w, rfl, fun M' F' 𝒰 h ↦ (hw M' F' 𝒰 h).map t⟩
  | comap t _ ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨.comap t w, rfl, fun M' F' 𝒰 h ↦ (hw M' F' 𝒰 h).comap t⟩

end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.GaussianLawContinuity
open MetricCone IndexedPartitionFiltration ContinuousValuedLattice BinaryPartitionApprox

variable {I : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex}

theorem pull_zero_eq_zero (k : ℕ) : (inducedConstruction : IndexedPartitionFiltration RichIndex).pull k = inducedConstruction := by
  funext t
  simp [pull, inducedConstruction, F]
  aesop

theorem pull_is_chain (hx : x.ShiftedLatticeFiltration) (k : ℕ) : (x.pull k).ShiftedLatticeFiltration :=
  (pull_chain_and_supp k hx.1.choose_spec).1

theorem tendsto_pull_norm (hx : x.ShiftedLatticeFiltration) : Tendsto (fun k ↦ (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, hI⟩ := hx.1
  have lim := (tendsto_chain_inner_pull hx hx hI hI).sqrt
  rw [← hI.norm_sq_eq_innerProd, Real.sqrt_sq (filtration_norm_nonneg x)] at lim
  refine lim.congr fun k ↦ ?_
  rw [← (pull_chain_and_supp k hI).2.norm_sq_eq_innerProd, Real.sqrt_sq (filtration_norm_nonneg _)]

variable (m : GaussianModel BinaryIndex)

/-- Limit of binary realizations along the k-bit pullback sequence. -/
def limitFiltration (x : IndexedPartitionFiltration RichIndex) : m.M.F := limUnder atTop fun k ↦ m.F (x.pull k)

theorem tendsto_realization_pull_limit (hx : x.ShiftedLatticeFiltration) : Tendsto (fun k ↦ m.F (x.pull k)) atTop (𝓝 (limitFiltration m x)) := by
  obtain ⟨I, hI⟩ := hx.1
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hF⟩ := exists_delta_realization_dist_comap_le m hI (half_pos hε)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ n ∈ I, AlphabetFamily.size n : ℝ) / δ) one_lt_two
  refine ⟨k, fun n hn ↦ ?_⟩
  have hJ := bitSupport_mono hn (subset_refl I)
  rw [div_lt_iff₀ hδ] at hk
  rw [dist_comm]
  refine lt_of_le_of_lt (hF _ (RichIndex.approx k) (RichIndex.approx n)
    (cyl_le_comap_approx hJ) (cyl_le_comap_approx subset_rfl)
    ((cylProb_approx_ne_cyl_le_sum_div hn hJ).trans ?_)) (half_lt_self hε)
  rw [div_le_iff₀ (by positivity)]
  linarith


/-- Normalize a tail of the pullbacks to a common Gaussian law before taking the limit. -/
theorem limit_atomless (hx : x.ShiftedLatticeFiltration) (ne : x ≠ inducedConstruction) (b : ℝ) :
    (limitFiltration m x).slopeMeasure {b} = 0 := by
  have hd := (filtration_norm_nonneg x).lt_of_ne' (mt hx.1.norm_eq_zero_iff_eq_zeroFiltration.mp ne)
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((tendsto_pull_norm hx).eventually (lt_mem_nhds hd))
  let u := fun k : ℕ ↦ x.pull (k + n)
  have hu (k) : 0 < (u k).norm := hn _ le_add_self
  have hd' k := div_pos hd (hu k)
  let d (k) : ℝ≥0 := ⟨_, (hd' k).le⟩
  let y k := (u k).scaleFiltration (d k)
  have hy k : (y k).ShiftedLatticeFiltration := isAdmissibleClass_nonnegSupport.scale (pull_is_chain hx _) (hd' k)
  have ey k : (y k).norm = x.norm :=
    ((pull_is_chain hx _).1.norm_scale_eq_mul (hd' k)).trans (div_mul_cancel₀ _ (hu k).ne')
  have t := tendsto_add_atTop_nat n
  have td : Tendsto d atTop (𝓝 1) := by
    rw [← NNReal.tendsto_coe]
    simpa [div_self hd.ne'] using! tendsto_const_nhds.div ((tendsto_pull_norm hx).comp t) hd.ne' (a := x.norm)
  have rank k a :=
    (m.rep.realization_step_rank_eq_gaussian isAdmissibleClass_nonnegSupport m.gaussianModel_isGaussianDegreeSystem (hy k) a).trans (by rw [ey])
  rw [ValuedFiltration.law_eq_of_tendsto_step_rank_eq (by
    have l := (continuous_cone_smul.tendsto _).comp (td.prodMk_nhds ((tendsto_realization_pull_limit m hx).comp t))
    rw [one_smul] at l
    exact l.congr fun k ↦ (m.rep.realization_scale_eq_smul isAdmissibleClass_nonnegSupport
      m.gaussianModel_isGaussianDegreeSystem (pull_is_chain hx _) (ne_of_gt (show 0 < d k from hd' k))).symm) (tendsto_const_nhds (x := m.F (y 0))) fun k a ↦
    (rank k a).trans (rank 0 a).symm]
  exact m.rep.realization_measure_singleton_zero isAdmissibleClass_nonnegSupport m.gaussianModel_isGaussianDegreeSystem (hy 0)
    (fun e ↦ hd.ne' (by rw [← ey 0, e, norm_zeroFiltration_eq_zero])) b

structure HasNearbyRationalFiltration (y : ℕ → IndexedPartitionFiltration BinaryIndex) (x : IndexedPartitionFiltration RichIndex) : Prop where
  chain : x.ShiftedLatticeFiltration
  tendsto : Tendsto (fun k ↦ m.F (y k)) atTop (𝓝 (limitFiltration m x))
  zero : x = inducedConstruction → ∀ k, y k = inducedConstruction

theorem hasNearbyRationalFiltration_pull (hx : x.ShiftedLatticeFiltration) : HasNearbyRationalFiltration m (fun k ↦ x.pull k) x :=
  ⟨hx, tendsto_realization_pull_limit m hx, fun h k ↦ by rw [h, pull_zero_eq_zero]⟩

section
variable {A : Type} {x : A → IndexedPartitionFiltration RichIndex} {y : A → ℕ → IndexedPartitionFiltration BinaryIndex}

theorem degree_limit {ρ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype A]
    (v : Matrix ρ A ℤ) (hv : HasStdBasisCols v) (h : ∀ i, HasNearbyRationalFiltration m (y i) (x i)) β :
    Tendsto (fun k ↦ matrixFiltrationDegree v (fun i ↦ m.F (y i k)) β) atTop
      (𝓝 (matrixFiltrationDegree v (fun i ↦ limitFiltration m (x i)) β)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (Real.dist_eq _ _).trans_le (abs_sub_matrixFiltrationDegree_le m.mass hv _ _ _)) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ ↦
    (h i).tendsto.dist (tendsto_const_nhds (x := limitFiltration m (x i)))

open RankedSubspaceSystem SubspaceSystem.Sub in
theorem span_limit (h : ∀ i, HasNearbyRationalFiltration m (y i) (x i)) (z : A) (hz : x z = inducedConstruction)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun k ↦ subspaceRank (M := m.M) (matrixSupSubspace v fun i ↦
      (a i).elim ⊤ (filtrationStepFamily fun j ↦ m.F (y j k)))) atTop
      (𝓝 (subspaceRank (M := m.M) (matrixSupSubspace v fun i ↦
        (a i).elim ⊤ (filtrationStepFamily fun j ↦ limitFiltration m (x j))))) :=
  GaussianExcessLaw.tendsto_rat_matrix_rank_of_int_degree atTop (fun _ ↦ m.M) (fun _ ↦ m.mass)
    (fun k j ↦ m.F (y j k)) m.M m.mass (fun j ↦ limitFiltration m (x j)) (fun j ↦ x j = inducedConstruction)
    (a₀ := z) hz (fun k j hj ↦ by rw [(h j).zero hj, m.rep.zero])
    (fun j hj ↦ by simp [hj, limitFiltration, pull_zero_eq_zero, tendsto_const_nhds.limUnder_eq, m.rep.zero])
    (fun j ↦ limit_atomless m (h j).chain)
    (fun v a β hv ↦ degree_limit m v hv (fun i ↦ h (a i)) β) v a
end

theorem exists_nearby_binary_renaming {κ : Type} [Finite κ] {x : κ → IndexedPartitionFiltration RichIndex} (hx : ∀ i, (x i).ShiftedLatticeFiltration)
    {g : Equiv.Perm (ConfigSpace RichIndex)} (hg : IsFiniteRenaming g) : ∃ h : ℕ → Equiv.Perm (ConfigSpace BinaryIndex),
      (∀ k, IsFiniteRenaming (h k)) ∧ ∀ i,
          HasNearbyRationalFiltration m (fun k ↦ ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I, hI⟩ := tight_of_eventual_support_bound x fun i ↦ (hx i).1
  have hg := hI₀.mono (Finset.subset_union_left (s₂ := I))
  obtain ⟨h, hh, hlim⟩ := exists_binary_renaming_approx hg
  refine ⟨h, fun k ↦ ⟨_, hh k⟩, fun i ↦ ?_⟩
  have hxg := isAdmissibleClass_nonnegSupport.move (hx i) ⟨I₀, hI₀⟩
  refine ⟨hxg, (tendsto_realization_pull_limit m hxg).congr_dist (Metric.tendsto_atTop.2 fun ε hε ↦ ?_), fun e k ↦ ?_⟩
  · obtain ⟨δ, hδ, hF⟩ := exists_delta_realization_dist_comap_le m ((hI i).isSupported_subset_mono Finset.subset_union_right) (half_pos hε)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim δ hδ
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [show ((x i).move g).pull k = comapInput (g.symm ∘ RichIndex.approx k) (x i) from rfl, pull_eq_residue_block_product, comapInput_move_eq, Real.dist_0_eq_abs,
      abs_of_nonneg dist_nonneg]
    exact lt_of_le_of_lt (hF (RichIndex.bitSupport k (I₀ ∪ I)) _ _ (fun ω ω' hω ↦ (Renaming.renaming_inv hg).2 _ _ (cyl_le_comap_approx subset_rfl hω))
      (fun ω ω' hω ↦ cyl_le_comap_approx subset_rfl ((Renaming.renaming_inv (hh k)).2 _ _ hω)) ((le_abs_self _).trans (by simpa using (hK k hk).le)))
      (half_lt_self hε)
  simp [(hx i).1.norm_eq_zero_iff_eq_zeroFiltration.1 (by
  rw [← (hx i).1.norm_move_eq ⟨I₀, hI₀⟩, e, norm_zeroFiltration_eq_zero]), pull_zero_eq_zero, zeroFiltration_move_eq]

theorem tendsto_int_matrix_rank_of_nearby {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    {x : κ → IndexedPartitionFiltration RichIndex}
    {y : κ → ℕ → IndexedPartitionFiltration BinaryIndex} (h : ∀ i, HasNearbyRationalFiltration m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k ↦ RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (m.F (y i k)).step (a i))) atTop
      (𝓝 (RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (limitFiltration m (x i)).step (a i)))) := by
  let X (i : Option κ) := i.elim inducedConstruction x
  let Y (i : Option κ) (k : ℕ) := i.elim (inducedConstruction.pull k) (fun i ↦ y i k)
  have H : ∀ i, HasNearbyRationalFiltration m (Y i) (X i) := by
    rintro (_ | i)
    exacts [hasNearbyRationalFiltration_pull m isAdmissibleClass_nonnegSupport.zero, h i]
  simp [matrixSpanSubspace_eq_matrixSup]
  exact span_limit m H none rfl (castIntMatrix ℚ v) fun i ↦ some (some i, a i)

theorem tendsto_term_eval_rank {ι : Type} [Fintype ι] (w : SubspaceTerm ℚ ({x : IndexedPartitionFiltration RichIndex // x.ShiftedLatticeFiltration} × ℝ) ι) :
    Tendsto (fun k ↦ RankedSubspaceSystem.subspaceRank (M := m.M)
        (w.eval (indexedStepFamily IndexedPartitionFiltration.ShiftedLatticeFiltration fun x ↦ m.F (x.pull k)))) atTop
      (𝓝 (RankedSubspaceSystem.subspaceRank (M := m.M) (w.eval (indexedStepFamily IndexedPartitionFiltration.ShiftedLatticeFiltration (limitFiltration m))))) := SubspaceTerm.tendsto_subspaceTerm_rank atTop (fun _ ↦ m.M) _ m.M _
    (fun v a ↦ span_limit m (fun i : {x : IndexedPartitionFiltration RichIndex // x.ShiftedLatticeFiltration} ↦
      hasNearbyRationalFiltration_pull m i.2) ⟨_, isAdmissibleClass_nonnegSupport.zero⟩ rfl v a) w

theorem chain_inner_gram_schmidt_identities {N} [AlphabetFamily N] [DecidableEq N] {I : Finset N} {x x' : IndexedPartitionFiltration N}
    (hc : IsChainCompatible I x x') : x.norm ^ 2 = filtrationInnerProd I x x ∧ x.norm * (filtrationInnerProd I x x' / x.norm) =
        filtrationInnerProd I x x' ∧
      (filtrationInnerProd I x x' / x.norm) ^ 2 + √(filtrationInnerProd I x' x' - (filtrationInnerProd I x x' / x.norm) ^ 2) ^ 2 =
          filtrationInnerProd I x' x' := by
  have hA := hc.1.norm_sq_eq_innerProd
  rw [← Real.sqrt_sq (filtration_norm_nonneg x), hA]
  exact cholesky_pair_params (hA ▸ sq_nonneg _) ((hc.2.1.norm_sq_eq_innerProd) ▸ sq_nonneg _) (filtrationInnerProd_cauchy_schwarz hc.1 hc.2.1)

end Shukta.GaussianLawContinuity
end
open Filter Topology
open scoped BigOperators
noncomputable section
namespace Shukta
open IndexedPartitionFiltration

/- Both binary pullbacks and common lifts act on the columns of a matrix input.
The support matters for lifts. Taking a common support before passing to a
limit lets us use the same proof for both constructions. -/
section
variable {N M A : Type} [AlphabetFamily N] [DecidableEq N] [AlphabetFamily M] [DecidableEq M]
  {ρ κ ρ' κ' : Type} {I : Finset N} {l : Filter A} {Q : IndexedPartitionFiltration N → Prop}
  {p : A → Finset N → IndexedPartitionFiltration N → IndexedPartitionFiltration M}
  {f : FiltrationFunctional M} {g : FiltrationFunctional N}

def pushInput (p : A → Finset N → IndexedPartitionFiltration N → IndexedPartitionFiltration M)
    (k : A) (I : Finset N) (s : FiltrationMatrixInput N ρ κ) : FiltrationMatrixInput M ρ κ :=
  ⟨s.v, fun i ↦ p k I (s.x i), s.β⟩

theorem push_indicator (k : A) (s : FiltrationMatrixInput N ρ κ) (u : Matrix ρ κ' ℤ) (t : FiltrationMatrixInput N ρ' κ') :
    pushInput p k I (s.initialIndicatorProfile u t) = (pushInput p k I s).initialIndicatorProfile u (pushInput p k I t) :=
  congrArg (FiltrationMatrixInput.mk _ · _) (funext fun i ↦ by aesop)

theorem initialIndicatorProfile_supp {s : FiltrationMatrixInput N ρ κ} {s' : FiltrationMatrixInput N ρ' κ'} (h : s.IsFinitelySupportedSubspace I) (h' : s'.IsFinitelySupportedSubspace I)
    u :
    (s.initialIndicatorProfile u s').IsFinitelySupportedSubspace I := by
  rintro (i | i)
  exacts [h i, h' i]

structure InputLimit (l : Filter A) (Q : IndexedPartitionFiltration N → Prop)
    (p : A → Finset N → IndexedPartitionFiltration N → IndexedPartitionFiltration M)
    (f : FiltrationFunctional M) (g : FiltrationFunctional N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput N ρ κ} {I},
    s.IsAdmissibleInput Q → s.IsFinitelySupportedSubspace I → Tendsto (fun k ↦ f (pushInput p k I s)) l (𝓝 (g s))

def PreservesInputs (l : Filter A) (Q : IndexedPartitionFiltration N → Prop)
    (p : A → Finset N → IndexedPartitionFiltration N → IndexedPartitionFiltration M) :=
  ∀ {ρ κ : Type} [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput N ρ κ} {I},
    s.IsAdmissibleInput Q → s.IsFinitelySupportedSubspace I →
      ∀ᶠ k in l, (pushInput p k I s).IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : FiltrationMatrixInput N ρ κ} {s' : FiltrationMatrixInput N ρ' κ'}
  (lim : InputLimit l Q p f g) (hQ : IsAdmissibleFiltrationClass Q) (ok : PreservesInputs l Q p)

include hQ
theorem input_support (hs : s.IsAdmissibleInput Q) : ∃ I, s.IsFinitelySupportedSubspace I :=
  tight_of_eventual_support_bound s.x fun i ↦ hQ.plus (hs.1 i)

theorem common_support (hs : s.IsAdmissibleInput Q) (ht : s'.IsAdmissibleInput Q) :
    ∃ I, s.IsFinitelySupportedSubspace I ∧ s'.IsFinitelySupportedSubspace I := by
  obtain ⟨I, h⟩ := input_support hQ (hs.joinVal ht)
  exact ⟨I, fun i ↦ h (.inl i), fun i ↦ h (.inr i)⟩

variable [l.NeBot]
include lim ok

theorem InputLimit.uniform (hf : UniformDegreeEstimates IndexedPartitionFiltration.ShiftedLatticeFiltration f)
    (mv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ)
      (r : Equiv.Perm (ConfigSpace N)), s.IsAdmissibleInput Q → IsFiniteRenaming r → g (s.mapFiltrations (move r)) = g s)
    (ctx : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ) (I J : Finset N)
      (x : IndexedPartitionFiltration N), s.IsAdmissibleInput Q → s.IsFinitelySupportedSubspace I → Q x →
      x.IsSupportedFiltration J → Disjoint I J → g (s.mapFiltrations fun y ↦ y.add x) = g s) :
    UniformDegreeEstimates Q g := by
  refine ⟨fun s t hs ht ↦ ?_, fun x β hx ↦ ?_, fun s t u v q hs ht hu hv e hq ↦ ?_,
    fun s u t hs ht hb ↦ ?_, mv, ctx, fun s c hs ↦ ?_⟩
  · obtain ⟨I, a, b⟩ := common_support hQ hs ht
    refine tendsto_nhds_unique_of_eventuallyEq (lim.tendsto (hs.joinVal ht) (initialIndicatorProfile_supp a b 0))
      ((lim.tendsto hs a).add (lim.tendsto ht b)) ?_
    filter_upwards [ok hs a, ok ht b] with k h h'
    rw [FiltrationMatrixInput.joinVal, push_indicator]
    exact hf.add _ _ h h'
  · have hs := FiltrationMatrixInput.diag_input_valid hx β
    obtain ⟨I, a⟩ := input_support hQ hs
    exact tendsto_nhds_unique_of_eventuallyEq (lim.tendsto hs a) tendsto_const_nhds
      ((ok hs a).mono fun k h ↦ hf.diag _ β h.1)
  · obtain ⟨I, a, b⟩ := common_support hQ hs ht
    refine le_of_tendsto_of_tendsto (lim.tendsto ht b) (lim.tendsto hs a) ?_
    filter_upwards [ok hs a, ok ht b] with k h h'
    exact hf.mono _ _ u v q h h' hu hv e fun i j hij ↦
      ⟨congrArg (p k I) (hq i j hij).1, (hq i j hij).2⟩
  · obtain ⟨I, a, b⟩ := common_support hQ hs ht
    have c := initialIndicatorProfile_supp a b u
    refine le_of_tendsto_of_tendsto (lim.tendsto (hs.joinVal ht) (initialIndicatorProfile_supp a b 0))
      (lim.tendsto hb c) ?_
    filter_upwards [ok hs a, ok ht b, ok hb c] with k h h' h''
    simp [FiltrationMatrixInput.joinVal, push_indicator] at h'' ⊢
    exact hf.upperTriangularBound _ u _ h h' h''
  · obtain ⟨I, a⟩ := input_support hQ hs
    exact tendsto_nhds_unique_of_eventuallyEq (lim.tendsto (s := s.withShifts fun i ↦ s.β i + c) hs a)
      ((lim.tendsto hs a).add_const _) ((ok hs a).mono fun _ h ↦ hf.raise _ c h)

theorem InputLimit.scaleColAndShift [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : FiltrationMatrixInput M ρ κ, s.IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration → (s.scaleColAndShift i q c).IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration →
      f (s.scaleColAndShift i q c) = f s)
    (hs : s.IsAdmissibleInput Q) (hs' : (s.scaleColAndShift i q c).IsAdmissibleInput Q) : g (s.scaleColAndShift i q c) = g s := by
  obtain ⟨I, a⟩ := input_support hQ hs
  refine tendsto_nhds_unique_of_eventuallyEq (lim.tendsto hs' a) (lim.tendsto hs a) ?_
  filter_upwards [ok hs a, ok hs' a] with k h h'
  exact hf _ h h'

theorem InputLimit.primeDefectBounds {Δ : ℕ → FiltrationFunctional M} {D : ℕ → FiltrationFunctional N}
    (h : HasPrimeDefectBounds IndexedPartitionFiltration.ShiftedLatticeFiltration f Δ)
    (conv : ∀ i : ℕ, i.Prime → InputLimit l Q p (Δ i) (D i))
    (deg : ∀ i : ℕ, i.Prime → UniformDegreeEstimates Q (D i)) : HasPrimeDefectBounds Q g D := by
  refine ⟨deg, fun j hj _ _ _ _ _ _ s i hs hs' ↦ (conv j hj).scaleColAndShift hQ ok (fun s hs hs' ↦ h.prime j hj s i hs hs') hs hs', fun j hj _ _ _ _ _ s hs ↦ ?_, ?_⟩
  · obtain ⟨I, a⟩ := input_support hQ hs
    exact le_of_tendsto_of_tendsto ((conv j hj).tendsto hs a) (lim.tendsto hs a)
      ((ok hs a).mono fun _ u ↦ h.le j hj _ u)
  intro ρ κ _ _ _ s hs P hP ε he
  obtain ⟨I, a⟩ := input_support hQ hs
  obtain ⟨sh, w, sub, hw, bound⟩ := exists_limit_subgradient_forall_eps l s.v s.β
    (fun k β ↦ f (pushInput p k I (s.withShifts β))) (fun β ↦ g (s.withShifts β))
    (fun k ↦ ∑ j ∈ P, Real.log j * (f (pushInput p k I s) - Δ j (pushInput p k I s)))
    (∑ j ∈ P, Real.log j * (g s - D j s)) (fun β ↦ lim.tendsto (s := s.withShifts β) hs a)
    (tendsto_finsetSum _ fun j hj ↦ ((lim.tendsto hs a).sub ((conv j (hP j hj)).tendsto hs a)).const_mul _)
    ((ok hs a).mono fun _ u ↦ h.star _ u P hP)
  bound
end

namespace GaussianLawContinuity
open IndexedPartitionFiltration BinaryPartitionApprox

variable {ρ κ ρ' κ' : Type}

/-- Applies the k-bit pullback coordinatewise to the partition inputs of a matrix input. -/
def pullMatrixInput (k : ℕ) (s : FiltrationMatrixInput RichIndex ρ κ) : FiltrationMatrixInput BinaryIndex ρ κ := ⟨s.v, fun i ↦ (s.x i).pull k, s.β⟩

theorem pullMatrixInput_valid [DecidableEq ρ] {s : FiltrationMatrixInput RichIndex ρ κ} (h : s.IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration) (k : ℕ) :
    (pullMatrixInput k s).IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration := ⟨fun i ↦ pull_is_chain (h.1 i) k, h.2⟩

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : GaussianModel BinaryIndex}
  {f : FiltrationFunctional BinaryIndex} {f' : FiltrationFunctional RichIndex}

theorem dominated_val_dist_le_sum_filt_dist (hf : IsDominatedLocalValuation IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional m.F) f) {v : Matrix ρ κ ℤ} (statusFlagWeight : HasStdBasisCols v)
    {x x' : κ → IndexedPartitionFiltration BinaryIndex} (hx : ∀ i, (x i).ShiftedLatticeFiltration) (hx' : ∀ i, (x' i).ShiftedLatticeFiltration) β :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have key := fun y y' hy hy' ↦
    (hf.sub_le_sum_base_pair isAdmissibleClass_nonnegSupport m.gaussianModel_isGaussianDegreeSystem ⟨v, y, β⟩ y' ⟨hy, statusFlagWeight⟩ hy').trans
      (Finset.sum_le_sum fun i _ ↦ m.rep.pair_val_zero_le_dist isAdmissibleClass_nonnegSupport m.gaussianModel_isGaussianDegreeSystem (hy i) (hy' i))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨key x x' hx hx', by simpa only [dist_comm] using key x' x hx' hx⟩

/-- Predicate that a valuation is the limit of a binary valuation along k-bit pullbacks. -/
abbrev IsPullbackLimit := InputLimit atTop IndexedPartitionFiltration.ShiftedLatticeFiltration
  (fun k (_ : Finset RichIndex) ↦ pull k)

theorem pull_valid : PreservesInputs atTop IndexedPartitionFiltration.ShiftedLatticeFiltration
    (fun k (_ : Finset RichIndex) ↦ pull k) :=
  fun hs _ ↦ .of_forall (pullMatrixInput_valid hs)

/-- Pointwise limit of a binary valuation evaluated on k-bit pulled-back matrix inputs. -/
def pullbackLimitVal (f : FiltrationFunctional BinaryIndex) : FiltrationFunctional RichIndex := fun s ↦ limUnder atTop fun k ↦ f (pullMatrixInput k s)

/-- Any dominated binary valuation converges along k-bit pullbacks to its limit valuation. -/
theorem isPullbackLimit_of_dominated (hf : IsDominatedLocalValuation IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional m.F) f) : IsPullbackLimit f (pullbackLimitVal f) := by
  refine ⟨fun {ρ κ _ _ _ s _} hs _ ↦ CauchySeq.tendsto_limUnder ?_⟩
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ dominated_val_dist_le_sum_filt_dist hf hs.2 (fun i ↦ pull_is_chain (hs.1 i) p.1) (fun i ↦ pull_is_chain (hs.1 i) p.2) s.β) ?_
  simpa using tendsto_finsetSum Finset.univ fun i _ ↦
    ((tendsto_realization_pull_limit m (hs.1 i)).comp tendsto_fst).dist ((tendsto_realization_pull_limit m (hs.1 i)).comp tendsto_snd)

namespace IsPullbackLimit
variable (lim : IsPullbackLimit f f') (hf : IsDominatedLocalValuation IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional m.F) f)
include lim hf

theorem move (s : FiltrationMatrixInput RichIndex ρ κ) (g : Equiv.Perm (ConfigSpace RichIndex))
    (hs : s.IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration) (hg : IsFiniteRenaming g) : f' (s.mapFiltrations (IndexedPartitionFiltration.move g)) = f' s := by
  obtain ⟨h, hh, happ⟩ := exists_nearby_binary_renaming m hs.1 hg
  have hs' : (s.mapFiltrations (IndexedPartitionFiltration.move g)).IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration := ⟨fun i ↦ (happ i).chain, hs.2⟩
  obtain ⟨I, on⟩ := input_support isAdmissibleClass_nonnegSupport hs
  obtain ⟨J, on'⟩ := input_support isAdmissibleClass_nonnegSupport hs'
  refine tendsto_nhds_unique (lim.tendsto hs' on') ((lim.tendsto hs on).congr_dist ?_)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (congrArg (dist · _) (hf.degree_bounds_at_two_thousand.move (pullMatrixInput k s) (h k) (pullMatrixInput_valid hs k) (hh k))).symm.trans_le
    (dominated_val_dist_le_sum_filt_dist hf hs.2 (fun i ↦ isAdmissibleClass_nonnegSupport.move (pull_is_chain (hs.1 i) k) (hh k))
      (fun i ↦ pull_is_chain (happ i).chain k) s.β)) ?_
  simpa using tendsto_finsetSum Finset.univ fun i _ ↦ (happ i).tendsto.dist (tendsto_realization_pull_limit m (happ i).chain)

theorem degree_bounds_at_two_thousand : UniformDegreeEstimates IndexedPartitionFiltration.ShiftedLatticeFiltration f' := by
  refine lim.uniform isAdmissibleClass_nonnegSupport pull_valid hf.degree_bounds_at_two_thousand (lim.move hf) ?_
  intro ρ κ _ _ _ s I I' x' hs on hx' right_supported hd
  refine tendsto_nhds_unique_of_eventuallyEq (lim.tendsto ⟨fun i ↦ isAdmissibleClass_nonnegSupport.add (hs.1 i) hx' (on i) right_supported hd, hs.2⟩ (fun i ↦ (on i).add right_supported hd))
    (lim.tendsto hs on) (.of_forall fun k ↦ ?_)
  simp [pushInput, FiltrationMatrixInput.mapFiltrations, pull_add_eq]
  exact hf.degree_bounds_at_two_thousand.context (pullMatrixInput k s) (RichIndex.bitSupport k I) (RichIndex.bitSupport k I') (x'.pull k) (pullMatrixInput_valid hs k)
    (fun i ↦ (pull_chain_and_supp k (on i)).2) (pull_is_chain hx' k) (pull_chain_and_supp k right_supported).2
    (bitSupport_disjoint_of_disjoint k hd)
end IsPullbackLimit

end GaussianLawContinuity
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
universe u

/-- Transfers existence of a binary pre-Shukta model to the general product space. -/
theorem GaussianModel.nonempty_general_model_of_binary (m : GaussianModel BinaryIndex) : Nonempty (GaussianModel RichIndex) :=
  open GaussianLawContinuity IndexedPartitionFiltration BinaryPartitionApprox ContinuousValuedLattice in
  ⟨⟨m.M, m.mass, limitFiltration m, fun v x a g hx hg ↦ by
    obtain ⟨h, hh, ap⟩ := exists_nearby_binary_renaming m hx hg
    refine tendsto_nhds_unique (tendsto_int_matrix_rank_of_nearby m v ap a) ?_
    refine (tendsto_int_matrix_rank_of_nearby m v (fun i ↦ hasNearbyRationalFiltration_pull m (hx i)) a).congr fun k ↦ ?_
    exact (m.move v (fun i ↦ (x i).pull k) a (h k) (fun i ↦ pull_is_chain (hx i) k) (hh k)).symm, by
    intro I x x' hx hx' hc p q r hp hq hr a b
    have c := chain_inner_gram_schmidt_identities hc
    rw [← bivariateGaussianLaw_quadrant_eq, bivariateGaussianLaw_eq_of_cov (hp.trans c.1.symm) (hq.trans c.2.1.symm)
        (hr.trans c.2.2.symm)]
    have corner :=
                fun k a b ↦ by
      have hk : IsChainCompatible (RichIndex.bitSupport k I) (x.pull k) (x'.pull k) := by
          obtain ⟨hI, hI', hc⟩ := hc
          obtain ⟨c, hJ⟩ := pull_chain_and_supp k hI
          obtain ⟨c', hJ'⟩ := pull_chain_and_supp k hI'
          refine ⟨hJ, hJ', fun s t ↦ ?_⟩
          rcases le_or_gt s 0 with hs | hs
          · left
            rw [trunc_input_nonpos_eq_cyl c hs]
            exact le_sup_right
          rcases le_or_gt t 0 with ht | ht
          · right
            rw [trunc_input_nonpos_eq_cyl c' ht]
            exact le_sup_right
          rw [QuantileInnerProd.truncate_eq_self_of_pos hJ hs, QuantileInnerProd.truncate_eq_self_of_pos hJ' ht,
            pull_eq_residue_block_product, pull_eq_residue_block_product, comapInput_of_pos hs, comapInput_of_pos ht]
          have e := hc s t
          rw [QuantileInnerProd.truncate_eq_self_of_pos hI hs, QuantileInnerProd.truncate_eq_self_of_pos hI' ht] at e
          exact e.imp (subspace_pullback_mono _ ·) (subspace_pullback_mono _ ·)
      have d := chain_inner_gram_schmidt_identities hk
      exact m.normal _ _ _ (pull_is_chain hx k) (pull_is_chain hx' k) hk _ _ _ d.1 d.2.1 d.2.2 a b
    have hq' : Tendsto (fun k ↦ filtrationInnerProd (RichIndex.bitSupport k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
        (𝓝 (filtrationInnerProd I x x' / x.norm)) := by
      by_cases h0 : x.norm = 0
      · obtain rfl := hx.1.norm_eq_zero_iff_eq_zeroFiltration.1 h0
        simp only [pull_zero_eq_zero, norm_zeroFiltration_eq_zero, div_zero]
        bound
      · exact (tendsto_chain_inner_pull hx hx' hc.1 hc.2.1).div (tendsto_pull_norm hx) h0
    have hr' := ((tendsto_chain_inner_pull hx' hx' hc.2.1 hc.2.1).sub (hq'.pow 2)).sqrt
    have law : ValuedFiltration.jointSlopeMeasure (limitFiltration m x) (limitFiltration m x') = bivariateGaussianLaw x.norm (filtrationInnerProd I x x' / x.norm)
        √(filtrationInnerProd I x' x' - (filtrationInnerProd I x x' / x.norm) ^ 2) := by
      refine measure_prod_eq_of_tail_and_weak_lim (fun k ↦ bivariateGaussianLaw _ _ _) (fun a b ↦ ?_)
        (fun f hf pointwise_bound ↦ tendsto_integral_bivariateGaussian (tendsto_pull_norm hx) hq' hr' hf pointwise_bound)
      simp only [ValuedFiltration.joint_slope_real_Ici_prod_Ici, bivariateGaussianLaw_quadrant_eq, ← corner]
      exact tendsto_term_eval_rank m (.inf (.gen (⟨x, hx⟩, a)) (.gen (⟨x', hx'⟩, b)))
    rw [← law, ValuedFiltration.joint_slope_real_Ici_prod_Ici]
    rfl, fun I I' x x' hx hx' on right_supported hd ↦ by
    refine tendsto_nhds_unique (tendsto_realization_pull_limit m (isAdmissibleClass_nonnegSupport.add hx hx' on right_supported hd)) ?_
    refine ((continuous_cone_box.tendsto _).comp
        ((tendsto_realization_pull_limit m hx).prodMk_nhds (tendsto_realization_pull_limit m hx'))).congr
      fun k ↦ ?_
    obtain ⟨c, o⟩ := pull_chain_and_supp k on
    obtain ⟨c', o'⟩ := pull_chain_and_supp k right_supported
    rw [Function.comp_apply, pull_add_eq, m.add _ _ _ _ c c' o o' (bitSupport_disjoint_of_disjoint k hd)], by
    intro I I' hd ι κ _ _ S T hS hT
    obtain ⟨w, rfl, hw⟩ := exists_term_of_generated_subspace hS
    obtain ⟨w', rfl, hw'⟩ := exists_term_of_generated_subspace hT
    obtain ⟨v, statusFlagWeight⟩ := SubspaceTerm.exists_term_tensor_subspace.{0} w w'
    have lim := tendsto_term_eval_rank m v
    simp only [statusFlagWeight] at lim
    refine tendsto_nhds_unique lim (((tendsto_term_eval_rank m w).mul (tendsto_term_eval_rank m w')).congr fun k ↦ ?_)
    have steps : ∀ {J : Finset RichIndex} (x : IndexedPartitionFiltration RichIndex) (a : ℝ), x.ShiftedLatticeFiltration → x.IsSupportedFiltration J →
        (m.F (x.pull k)).step a ∈ supportedStepSet IndexedPartitionFiltration.ShiftedLatticeFiltration m.F (RichIndex.bitSupport k J) := fun x a hx on ↦
      ⟨x.pull k, a, pull_is_chain hx k, (pull_chain_and_supp k on).2, rfl⟩
    exact (m.prod _ _ (bitSupport_disjoint_of_disjoint k hd) _ _ (hw m.M _ _ steps) (hw' m.M _ _ steps)).symm,
    pullbackLimitVal ∘ m.Δ, have hP :=
      fun _ hℓ ↦ isPullbackLimit_of_dominated (m.gaussianModel_isGaussianDegreeSystem.isDominatedLocalValuation_prime hℓ)
    (⟨fun {ρ κ _ _ _ s _} hs _ ↦ by simp only [integralDegreeFunctional_eq_degree]
                                    exact degree_limit m s.v hs.2 (fun i ↦ hasNearbyRationalFiltration_pull m (hs.1 i)) s.β⟩ :
      IsPullbackLimit (integralDegreeFunctional m.F) (integralDegreeFunctional (limitFiltration m))).primeDefectBounds isAdmissibleClass_nonnegSupport pull_valid m.primeDefectBounds hP
      fun _ hp ↦ (hP _ hp).degree_bounds_at_two_thousand (m.gaussianModel_isGaussianDegreeSystem.isDominatedLocalValuation_prime hp)⟩⟩
/-- Intermediate Shukta model over finitely supported inputs with exact lift and disjoint-additivity laws. -/
structure LiftedShuktaModel where
  J : FiltrationFunctional RichIndex
  Δ : ℕ → FiltrationFunctional RichIndex
  M : RankedSubspaceSystem.{0} ℚ
  F : IndexedPartitionFiltration RichIndex → M.F
  model : IsGaussianDegreeSystem IndexedPartitionFiltration.HasFiniteFiltrationSupport J Δ
  rep : IsDegreeRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport J M F
  gen : ∀ (ι : Type) [Fintype ι], M.generatedSubspaceClosure (stepSubspaceImage IndexedPartitionFiltration.HasFiniteFiltrationSupport F) ι = Set.univ
  prod : HasIndependentSupports IndexedPartitionFiltration.HasFiniteFiltrationSupport F
  add : ∀ I I' (x x' : IndexedPartitionFiltration RichIndex), x.IsSupportedFiltration I → x'.IsSupportedFiltration I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : IndexedPartitionFiltration RichIndex), x.IsSupportedFiltration I → F (x.lift ϱ I) = (ϱ • F (IndexedPartitionFiltration.F (coordPartition I))) ⊞₂ F x
  common_lift_preserves_distance : ∀ (ϱ : ℝ≥0) I (x x' : IndexedPartitionFiltration RichIndex), x.IsSupportedFiltration I → x'.IsSupportedFiltration I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')

/-- Predicate that global valuations of lifted inputs converge to J as the lift parameter tends to infinity. -/
def GaussianModel.HasLiftLimit (m : GaussianModel RichIndex) (J : FiltrationFunctional RichIndex) :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput RichIndex ρ κ) (I : Finset RichIndex),
    s.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport → s.IsFinitelySupportedSubspace I →
      Tendsto (fun ϱ : ℝ ↦ integralDegreeFunctional m.F (s.mapFiltrations (IndexedPartitionFiltration.lift ϱ I))) atTop (𝓝 (J s))

end Shukta
end
end
@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.LiftLimitConstruction
open IndexedPartitionFiltration

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : FiltrationMatrixInput N ρ κ) := s.mapFiltrations (lift ϱ I)

theorem up_pair_input ϱ (x x' : IndexedPartitionFiltration N) ϑ :
    up ϱ I (FiltrationMatrixInput.commonRefinement x x' ϑ) = FiltrationMatrixInput.commonRefinement (x.lift ϱ I) (x'.lift ϱ I) ϑ := congrArg (FiltrationMatrixInput.mk _ · _) (funext fun b ↦ by aesop)
theorem pair_input_supp {x x'} (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) ϑ :
    (FiltrationMatrixInput.commonRefinement x x' ϑ).IsFinitelySupportedSubspace I := by
  rintro (_ | _)
  exacts [h, h']
theorem pair_input_valid {Q : IndexedPartitionFiltration N → Prop} {x x'} (h : Q x) (h' : Q x') ϑ :
    (FiltrationMatrixInput.commonRefinement x x' ϑ).IsAdmissibleInput Q :=
  ⟨by rintro (_ | _)
      exacts [h, h'], fun _ ↦ ⟨false, fun _ ↦ rfl⟩⟩
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : FiltrationMatrixInput N ρ κ} {s' : FiltrationMatrixInput N ρ' κ'}

theorem lift_valid {l : Filter ℝ} (hl : l ≤ atTop) : PreservesInputs l HasFiniteFiltrationSupport
    (lift (N := N)) :=
  fun hs on ↦ ((eventually_all.2 fun i ↦ (on i).eventually_nonneg_lift).mono
    fun _ h ↦ ⟨h, hs.2⟩).filter_mono hl
variable {f f' : FiltrationFunctional N}

theorem eventually_val_up_add_disjoint_eq (hf : UniformDegreeEstimates IndexedPartitionFiltration.ShiftedLatticeFiltration f) (hs : s.IsAdmissibleInput HasFiniteFiltrationSupport) (on : s.IsFinitelySupportedSubspace I)
    {x' : IndexedPartitionFiltration N} (right_supported : x'.IsSupportedFiltration I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.mapFiltrations fun x ↦ x.add x')) = f (up ϱ I s) := by
  filter_upwards [lift_valid le_rfl hs on, right_supported.eventually_nonneg_lift, eventually_ge_atTop 0]
    with ϱ statusFlagWeight hc hShiftNonneg
  exact (congrArg (fun x ↦ f (FiltrationMatrixInput.mk s.v x s.β)) (funext fun i ↦ add_lift_distrib_disjoint (on i) right_supported hd hShiftNonneg)).trans
    (hf.context (up ϱ I s) I I' (x'.lift ϱ I') statusFlagWeight (fun i ↦ (on i).lift hShiftNonneg) hc (right_supported.lift hShiftNonneg) hd)

/-- Predicate that a valuation is the filter limit of lifted inputs along a filter on ℝ. -/
abbrev IsLiftFilterLimit (l : Filter ℝ) := InputLimit l HasFiniteFiltrationSupport
  (lift (N := N))

/-- Filter limit of a valuation evaluated on lifted matrix inputs. -/
def liftFilterLimitVal (l : Filter ℝ) (f : FiltrationFunctional N) : FiltrationFunctional N :=
  fun s ↦ limUnder l fun ϱ ↦ f (up ϱ (Classical.epsilon s.IsFinitelySupportedSubspace) s)

variable {l : Filter ℝ}

theorem isLiftFilterLimit_of_conv (hl : l ≤ atTop) (hf : UniformDegreeEstimates IndexedPartitionFiltration.ShiftedLatticeFiltration f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput N ρ κ} {I : Finset N},
      s.IsAdmissibleInput HasFiniteFiltrationSupport → s.IsFinitelySupportedSubspace I → ∃ a, Tendsto (fun ϱ ↦ f (up ϱ I s)) l (𝓝 a)) :
    IsLiftFilterLimit l f (liftFilterLimitVal l f) := by
  refine ⟨fun {ρ κ _ _ _ s I} hs on ↦ ?_⟩
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hε := Classical.epsilon_spec ⟨_, on⟩
  obtain ⟨a, ha⟩ := conv hs hε
  unfold liftFilterLimitVal
  rw [ha.limUnder_eq]
  have u {I} (on : s.IsFinitelySupportedSubspace I) J : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ J) s) = f (up ϱ I s) := by
    simpa [FiltrationMatrixInput.mapFiltrations, add_zeroFiltration_right] using (eventually_val_up_add_disjoint_eq hf hs on (isSupported_zeroFiltration (I := J \ I)) Finset.disjoint_sdiff)
  refine ha.congr' (Eventually.filter_mono hl ?_)
  filter_upwards [u hε I, u on (Classical.epsilon s.IsFinitelySupportedSubspace)] with ϱ h h'
  rw [Finset.union_comm] at h'
  exact h.symm.trans h'
namespace IsLiftFilterLimit
variable [l.NeBot] (lim : IsLiftFilterLimit l f f') (hl : l ≤ atTop) (hf : UniformDegreeEstimates IndexedPartitionFiltration.ShiftedLatticeFiltration f)
include lim hl hf

theorem move (s : FiltrationMatrixInput N ρ κ) (g : Equiv.Perm (ConfigSpace N))
    (hs : s.IsAdmissibleInput HasFiniteFiltrationSupport)
    (hg : IsFiniteRenaming g) : f' (s.mapFiltrations (move g)) = f' s := by
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hg
  obtain ⟨I, hI⟩ := input_support isAdmissibleClass_finiteSupport hs
  have hK : Renaming g (I ∪ J) := shift_scale_tendsto_atTop.mono Finset.subset_union_right
  have on : s.IsFinitelySupportedSubspace (I ∪ J) := fun i ↦ (hI i).isSupported_subset_mono Finset.subset_union_left
  refine tendsto_nhds_unique_of_eventuallyEq (lim.tendsto ⟨fun i ↦ (hs.1 i).move ⟨J, shift_scale_tendsto_atTop⟩, hs.2⟩
    (fun i ↦ (on i).move hK.renaming_fixes_coord_and_compl.1 hK.renaming_fixes_coord_and_compl.2))
    (lim.tendsto hs on) (Eventually.filter_mono hl ?_)
  filter_upwards [lift_valid le_rfl hs on] with ϱ statusFlagWeight
  exact (congrArg (fun x ↦ f (FiltrationMatrixInput.mk s.v x s.β))
    (funext fun i ↦ (lift_move_comm hK ϱ (s.x i)).symm)).trans
    (hf.move _ g statusFlagWeight ⟨_, hK⟩)
theorem degree_bounds_at_two_thousand : UniformDegreeEstimates HasFiniteFiltrationSupport f' := by
  refine lim.uniform isAdmissibleClass_finiteSupport (lift_valid hl) hf (lim.move hl hf) ?_
  intro ρ κ _ _ _ s I J x hs on _ ox hd
  have a := fun i ↦ (on i).add ox hd
  exact tendsto_nhds_unique_of_eventuallyEq (lim.tendsto ⟨fun i ↦ ⟨_, a i⟩, hs.2⟩ a) (lim.tendsto hs on)
    ((eventually_val_up_add_disjoint_eq hf hs on ox hd).filter_mono hl)
end IsLiftFilterLimit

end Shukta.LiftLimitConstruction
namespace Shukta.LiftLimitConstruction
open IndexedPartitionFiltration MetricCone

variable {N : Type} [AlphabetFamily N] [DecidableEq N] (m : GaussianModel N) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {I : Finset N} {s : FiltrationMatrixInput N ρ κ}

theorem val_up_le_val_of_chain (hs : s.IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration) (on : s.IsFinitelySupportedSubspace I) (η : ℝ≥0) :
    integralDegreeFunctional m.F (up η I s) ≤ integralDegreeFunctional m.F s := by
  simp [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.mapFiltrations, fun i ↦ m.gaussianModel_lift_eq_convolve (hs.1 i) (on i) η]
  refine (degree_convolve_le_add_mean m.mass hs.2 _ _ _).trans_eq ?_
  simp [ValuedFiltration.slope_moment_smul, (m.rep.degree_realization_endpoint_identity isAdmissibleClass_nonnegSupport m.gaussianModel_isGaussianDegreeSystem (isNonnegSupported_stepFiltration (I := I) le_rfl)).1]

/-- Threshold above which common lifts of a finite family of inputs become compatible chains. -/
structure HasLiftThreshold (cutoffThreshold : ℝ) (I : Finset N) {κ : Type} (x : κ → IndexedPartitionFiltration N) : Prop where
  nonneg : 0 ≤ cutoffThreshold
  on : ∀ i, (x i).IsSupportedFiltration I
  chain : ∀ ϱ, cutoffThreshold ≤ ϱ → ∀ i, ((x i).lift ϱ I).ShiftedLatticeFiltration

theorem antitoneOn_val_up_of_threshold {cutoffThreshold : ℝ} (h : HasLiftThreshold cutoffThreshold I s.x) (statusFlagWeight : HasStdBasisCols s.v) :
    AntitoneOn (fun ϱ ↦ integralDegreeFunctional m.F (up ϱ I s)) (Set.Ici cutoffThreshold) := by
  intro a ha b _ hab
  have hb : up b I s = up (b - a).toNNReal I (up a I s) := by
    simp [FiltrationMatrixInput.mapFiltrations, (h.on _).lift_lift_eq_add, Real.coe_toNNReal _ (sub_nonneg.2 hab), add_sub_cancel]
  simp only [hb]
  exact val_up_le_val_of_chain m (s := up a I s) ⟨h.chain a ha, statusFlagWeight⟩
    (fun i ↦ (h.on i).lift (h.nonneg.trans ha)) _

variable {m} {f : FiltrationFunctional N}

theorem bounded_val_up_of_dominated (hf : IsDominatedLocalValuation IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional m.F) f) (on : s.IsFinitelySupportedSubspace I)
    (statusFlagWeight : HasStdBasisCols s.v) :
    ∃ c, HasLiftThreshold c I s.x ∧ ∃ a b, ∀ ϱ, c ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_all.2 fun i ↦ (on i).eventually_nonneg_lift)
  have h : HasLiftThreshold (max a 0) I s.x := ⟨le_max_right _ _, on, fun ϱ hShiftNonneg ↦ ha ϱ ((le_max_left _ _).trans hShiftNonneg)⟩
  choose c hc using id statusFlagWeight
  refine ⟨_, h, ∑ j, s.β (c j), integralDegreeFunctional m.F (up (max a 0) I s), fun ϱ hShiftNonneg ↦ ?_⟩
  have rayClassCharacterData : (up ϱ I s).IsAdmissibleInput IndexedPartitionFiltration.ShiftedLatticeFiltration := ⟨h.chain ϱ hShiftNonneg, statusFlagWeight⟩
  exact ⟨hf.degree_bounds_at_two_thousand.sum_basis_col_shifts_le_functional _ c rayClassCharacterData hc, (hf.le _ rayClassCharacterData).trans
    (antitoneOn_val_up_of_threshold m h statusFlagWeight le_rfl hShiftNonneg hShiftNonneg)⟩

/-- The global valuation converges monotonically along atTop as the common lift tends to infinity. -/
theorem isLiftFilterLimit_atTop_global (m : GaussianModel N) :
    IsLiftFilterLimit atTop (integralDegreeFunctional m.F) (liftFilterLimitVal atTop (integralDegreeFunctional m.F)) := by
  refine isLiftFilterLimit_of_conv le_rfl m.gaussianModel_isGaussianDegreeSystem.degree_bounds_at_two_thousand fun {ρ κ _ _ _ s I} hs on ↦ ?_
  obtain ⟨cutoffThreshold, h, a, _, hab⟩ := bounded_val_up_of_dominated m.gaussianModel_isGaussianDegreeSystem.densitySubgraph on hs.2
  let g := fun ϱ ↦ integralDegreeFunctional m.F (up (max ϱ cutoffThreshold) I s)
  refine ⟨_, (tendsto_atTop_ciInf (f := g) (fun a b hab' ↦ antitoneOn_val_up_of_threshold m h hs.2
    (le_max_right _ _) (le_max_right _ _) (max_le_max hab' le_rfl))
    ⟨a, Set.forall_mem_range.2 fun _ ↦ (hab _ (le_max_right _ _)).1⟩).congr' ?_⟩
  filter_upwards [eventually_ge_atTop cutoffThreshold] with ϱ hShiftNonneg
  aesop

/-- Assembles the atTop global limit and ultrafilter prime limits into a full valuation model. -/
theorem lift_limit_is_shukta_val_model (m : GaussianModel N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    IsGaussianDegreeSystem HasFiniteFiltrationSupport (liftFilterLimitVal atTop (integralDegreeFunctional m.F)) fun ℓ ↦ liftFilterLimitVal 𝒰 (m.Δ ℓ) :=
  have lim := isLiftFilterLimit_atTop_global m
  have hm := m.gaussianModel_isGaussianDegreeSystem
  have conv := fun i hi ↦
    have hf := hm.isDominatedLocalValuation_prime hi
    isLiftFilterLimit_of_conv h𝒰 hf.degree_bounds_at_two_thousand fun {ρ κ _ _ _ s I} hs on ↦ by
      obtain ⟨cutoffThreshold, -, a, b, hab⟩ := bounded_val_up_of_dominated hf on hs.2
      exact (isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun ϱ ↦ m.Δ i (up ϱ I s))
        (le_principal_iff.2 (((eventually_ge_atTop cutoffThreshold).filter_mono h𝒰).mono hab))).imp
        fun _ ↦ And.right
  { degree_bounds_at_two_thousand := lim.degree_bounds_at_two_thousand le_rfl hm.degree_bounds_at_two_thousand
    primeDefectBounds := (⟨fun hs on ↦ (lim.tendsto hs on).mono_left h𝒰⟩ : IsLiftFilterLimit 𝒰 _ _).primeDefectBounds
      isAdmissibleClass_finiteSupport (lift_valid h𝒰) m.primeDefectBounds conv
      fun i hi ↦ (conv i hi).degree_bounds_at_two_thousand h𝒰 (m.primeDefectBounds.degree_bounds_at_two_thousand i hi)
    unit := fun _ i q hq ↦ lim.scaleColAndShift isAdmissibleClass_finiteSupport (lift_valid le_rfl) fun t ↦
      hm.unit t i q hq
    scale := fun s ξ hξ hs ↦ by
      obtain ⟨I, on⟩ := input_support isAdmissibleClass_finiteSupport hs
      have hs' : (s.scaleFiltration ξ).IsAdmissibleInput HasFiniteFiltrationSupport := ⟨fun i ↦ isAdmissibleClass_finiteSupport.scale (hs.1 i) hξ, hs.2⟩
      have e : ∀ ϱ, up (ξ * ϱ) I (s.scaleFiltration ξ) = (up ϱ I s).scaleFiltration ξ := fun ϱ ↦ by
        simp [FiltrationMatrixInput.mapFiltrations, FiltrationMatrixInput.scaleFiltration, lift_scale_comm hξ]
      refine tendsto_nhds_unique ((lim.tendsto hs' fun i ↦ (on i).scaleFiltration hξ).comp
        (tendsto_id.const_mul_atTop hξ)) (((lim.tendsto hs on).const_mul ξ).congr' ?_)
      filter_upwards [lift_valid le_rfl hs on] with ϱ statusFlagWeight
      exact (hm.scale (up ϱ I s) _ hξ statusFlagWeight).symm.trans (congrArg (integralDegreeFunctional m.F) (e ϱ).symm)
    convex := fun s hs ↦ by
      obtain ⟨I, on⟩ := input_support isAdmissibleClass_finiteSupport hs
      refine ⟨convex_univ, fun β _ β' _ a b ha hb hab ↦ ?_⟩
      have t := fun β ↦ lim.tendsto (s := s.withShifts β) hs on
      refine le_of_tendsto_of_tendsto (t _) (((t β).const_mul a).add ((t β').const_mul b)) ?_
      filter_upwards [lift_valid le_rfl hs on] with ϱ statusFlagWeight
      exact (hm.convex (up ϱ I s) statusFlagWeight).2 trivial trivial ha hb hab
    pair := fun I x x' ϑ _ _ hc ↦ by
      refine tendsto_nhds_unique (lim.tendsto (pair_input_valid ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (pair_input_supp hc.1 hc.2.1 ϑ)) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hc.1.eventually_nonneg_lift, hc.2.1.eventually_nonneg_lift, eventually_ge_atTop 0]
        with ϱ h1 h2 h0
      have hl := hc.lift h0
      change _ = integralDegreeFunctional m.F (up ϱ I (FiltrationMatrixInput.commonRefinement x x' ϑ))
      rw [up_pair_input, hm.pair I _ _ ϑ h1 h2 hl.1, hl.2] }

end Shukta.LiftLimitConstruction
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

namespace GaussianModel
variable (m : GaussianModel RichIndex)
/-- Produces a valuation model whose global component is the atTop lift limit of a general model. -/
theorem exists_lift_limit_val_model : ∃ (J : FiltrationFunctional RichIndex) (Δ : ℕ → FiltrationFunctional RichIndex), m.HasLiftLimit J ∧ IsGaussianDegreeSystem IndexedPartitionFiltration.HasFiniteFiltrationSupport J Δ := by
  refine ⟨_, _, ?_, LiftLimitConstruction.lift_limit_is_shukta_val_model m (Ultrafilter.of_le (atTop : Filter ℝ))⟩
  exact fun _ _ hs on ↦ (LiftLimitConstruction.isLiftFilterLimit_atTop_global m).tendsto hs on

open LiftLimitConstruction IndexedPartitionFiltration

private theorem lift_pair_val_mem_Icc {I : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex} {cutoffThreshold ϱ : ℝ} (h0 : 0 ≤ cutoffThreshold)
    (hx : x.IsSupportedFiltration I) (hx' : x'.IsSupportedFiltration I) (hc : ∀ ϱ, cutoffThreshold ≤ ϱ → (x.lift ϱ I).ShiftedLatticeFiltration ∧ (x'.lift ϱ I).ShiftedLatticeFiltration)
    (hShiftNonneg : cutoffThreshold ≤ ϱ) ϑ :
    integralDegreeFunctional m.F (FiltrationMatrixInput.commonRefinement (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (integralDegreeFunctional m.F (FiltrationMatrixInput.commonRefinement (x.lift cutoffThreshold I) (x'.lift cutoffThreshold I) ϑ) - ϑ) := by
  have le := antitoneOn_val_up_of_threshold m ⟨h0, pair_input_supp hx hx' ϑ,
      fun t ht b ↦ by cases b <;> simp [FiltrationMatrixInput.commonRefinement, hc t ht]⟩ (pair_input_valid ⟨I, hx⟩ ⟨I, hx'⟩ ϑ
    (Q := HasFiniteFiltrationSupport)).2 le_rfl hShiftNonneg hShiftNonneg
  simp [up_pair_input] at le
  exact ⟨sub_nonneg.2 (m.gaussianModel_isGaussianDegreeSystem.degree_bounds_at_two_thousand.shift_le_pair_val
    (hc ϱ hShiftNonneg).1 (hc ϱ hShiftNonneg).2 ϑ), sub_le_sub le le_rfl⟩

variable {m} {J : FiltrationFunctional RichIndex} {Δ : ℕ → FiltrationFunctional RichIndex} (shift_scale_tendsto_atTop : m.HasLiftLimit J) (h : IsGaussianDegreeSystem IndexedPartitionFiltration.HasFiniteFiltrationSupport J Δ)
  {M : RankedSubspaceSystem.{0} ℚ} {F : IndexedPartitionFiltration RichIndex → M.F} (r : IsDegreeRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport J M F)

include shift_scale_tendsto_atTop h r
theorem HasLiftLimit.ultralimit_map_compatibility {I : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex} (hx : x.IsSupportedFiltration I) (hx' : x'.IsSupportedFiltration I) :
    Tendsto (fun ϱ : ℝ ↦ dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨cutoffThreshold, hTailBoundEventually⟩ := eventually_atTop.1
    ((hx.eventually_nonneg_lift.and hx'.eventually_nonneg_lift).and (eventually_ge_atTop (0 : ℝ)))
  have hc := fun ϱ hShiftNonneg ↦ (hTailBoundEventually ϱ hShiftNonneg).1
  have h0 := (hTailBoundEventually cutoffThreshold le_rfl).2
  have hLiftDistInt := fun ϱ hShiftNonneg ↦
    (hc ϱ hShiftNonneg).elim (m.rep.dist_sq_eq_norm_sq_sub_pairing isAdmissibleClass_nonnegSupport m.gaussianModel_isGaussianDegreeSystem)
  have lim {y z : IndexedPartitionFiltration RichIndex} (a : y.IsSupportedFiltration I) (b : z.IsSupportedFiltration I) (t : ℝ) :=
    (shift_scale_tendsto_atTop _ I (pair_input_valid ⟨I, a⟩ ⟨I, b⟩ t) (pair_input_supp a b t)).congr
      (f₂ := fun k ↦ integralDegreeFunctional m.F (FiltrationMatrixInput.commonRefinement (y.lift k I) (z.lift k I) t))
      fun k ↦ by rw [← up_pair_input]
  have hsq : Tendsto (fun ϱ : ℝ ↦ dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I)) ^ 2) atTop
      (𝓝 (dist (F x) (F x') ^ 2)) := by
    rw [(r.dist_sq_eq_norm_sq_sub_pairing isAdmissibleClass_finiteSupport h ⟨I, hx⟩ ⟨I, hx'⟩).2]
    refine ((tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hLiftDistInt cutoffThreshold le_rfl).1
      (.of_forall fun t ↦ ((lim hx hx' t).sub_const t).add ((lim hx' hx t).sub_const t))).const_mul 2).congr' ?_
    all_goals filter_upwards [eventually_ge_atTop cutoffThreshold] with k hk
    · exact (hLiftDistInt k hk).1.aestronglyMeasurable
    · refine .of_forall fun t ↦ ?_
      have a := lift_pair_val_mem_Icc m h0 hx hx' hc hk t
      have b := lift_pair_val_mem_Icc m h0 hx' hx (fun t ht ↦ (hc t ht).symm) hk t
      exact (Real.norm_of_nonneg (add_nonneg a.1 b.1)).trans_le (add_le_add a.2 b.2)
    simp_all
  simpa only [Real.sqrt_sq dist_nonneg] using hsq.sqrt

theorem HasLiftLimit.common_lift_preserves_distance (ϱ : ℝ≥0) I x x' (hx : x.IsSupportedFiltration I) (hx' : x'.IsSupportedFiltration I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := tendsto_nhds_unique (shift_scale_tendsto_atTop.ultralimit_map_compatibility h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg))
    (((shift_scale_tendsto_atTop.ultralimit_map_compatibility h r hx hx').comp (tendsto_atTop_add_const_left atTop (ϱ : ℝ) tendsto_id)).congr
      fun t ↦ by simp [id, hx.lift_lift_eq_add, hx'.lift_lift_eq_add])

omit shift_scale_tendsto_atTop in
private theorem norm_sq {I : Finset RichIndex} {x : IndexedPartitionFiltration RichIndex} (hx : x.IsSupportedFiltration I) :
    radialNorm (F x) ^ 2 = filtrationInnerProd I x x := by
  rw [(r.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport h ⟨I, hx⟩).2, hx.norm_sq_eq_innerProd]

omit shift_scale_tendsto_atTop in
private theorem inner_realization_eq_chain_inner {I : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex} (hc : IsChainCompatible I x x') :
    conePairing (F x) (F x') = filtrationInnerProd I x x' := by
  rw [conePairing, norm_sq h r hc.1, norm_sq h r hc.2.1, r.dist_realization_eq_chain_dist
    isAdmissibleClass_finiteSupport h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, l2Dist_sq_eq_innerProd_expand hc.1 hc.2.1]
  ring

private theorem HasLiftLimit.lift_limit_dist_sq_add_disjoint {I I' : Finset RichIndex} {x y x' y' : IndexedPartitionFiltration RichIndex} (hx : x.IsSupportedFiltration I)
    (hy : y.IsSupportedFiltration I) (hx' : x'.IsSupportedFiltration I') (hy' : y'.IsSupportedFiltration I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique
    (((shift_scale_tendsto_atTop.ultralimit_map_compatibility h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((shift_scale_tendsto_atTop.ultralimit_map_compatibility h r hx hy).pow 2).add ((shift_scale_tendsto_atTop.ultralimit_map_compatibility h r hx' hy').pow 2))
  filter_upwards [eventually_ge_atTop 0, hx.eventually_nonneg_lift, hy.eventually_nonneg_lift,
    hx'.eventually_nonneg_lift, hy'.eventually_nonneg_lift] with ϱ h0 c c' d d'
  rw [add_lift_distrib_disjoint hx hx' hd h0, add_lift_distrib_disjoint hy hy' hd h0, m.add I I' _ _ c d (hx.lift h0) (hx'.lift h0) hd,
    m.add I I' _ _ c' d' (hy.lift h0) (hy'.lift h0) hd]
  exact RankedSubspaceSystem.Indep.dist_sq_convolve_eq_add_of_indep (m.prod.indep_generated_of_disjoint_supports hd) (SubspaceSystem.isClosedFamily_generatedSubspaces _) (SubspaceSystem.isClosedFamily_generatedSubspaces _) m.mass
    (fun a ↦ SubspaceSystem.IsGeneratedSubspace.gen ⟨_, a, c, hx.lift h0, rfl⟩) (fun a ↦ SubspaceSystem.IsGeneratedSubspace.gen ⟨_, a, d, hx'.lift h0, rfl⟩)
    (fun a ↦ SubspaceSystem.IsGeneratedSubspace.gen ⟨_, a, c', hy.lift h0, rfl⟩) (fun a ↦ SubspaceSystem.IsGeneratedSubspace.gen ⟨_, a, d', hy'.lift h0, rfl⟩)
    ((m.rep.degree_realization_endpoint_identity isAdmissibleClass_nonnegSupport m.gaussianModel_isGaussianDegreeSystem c).1.trans
      (m.rep.degree_realization_endpoint_identity isAdmissibleClass_nonnegSupport m.gaussianModel_isGaussianDegreeSystem c').1.symm)

theorem HasLiftLimit.add (I I' : Finset RichIndex) (x x' : IndexedPartitionFiltration RichIndex) (hx : x.IsSupportedFiltration I) (hx' : x'.IsSupportedFiltration I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' := by
  have d0 := shift_scale_tendsto_atTop.lift_limit_dist_sq_add_disjoint h r hx isSupported_zeroFiltration hx' isSupported_zeroFiltration hd
  have d1 := shift_scale_tendsto_atTop.lift_limit_dist_sq_add_disjoint h r hx hx hx' isSupported_zeroFiltration hd
  have d2 := shift_scale_tendsto_atTop.lift_limit_dist_sq_add_disjoint h r hx isSupported_zeroFiltration hx' hx' hd
  have d3 := shift_scale_tendsto_atTop.lift_limit_dist_sq_add_disjoint h r hx isSupported_zeroFiltration isSupported_zeroFiltration hx' hd
  have hZeroAddEq : inducedConstruction.add x' = x' := by rw [IndexedPartitionFiltration.add_comm', add_zeroFiltration_right]
  simp [add_zeroFiltration_right, hZeroAddEq, r.zero, ← radialNorm.eq_1, dist_comm (0 : M.F)] at d0 d1 d2 d3
  refine ConeCalculus.eq_box_of_norm_sq_and_pairing_bounds ?_ ?_ <;>
    simp only [radial_norm_sq_box, conePairing] <;> linarith

theorem HasLiftLimit.lift (ϱ : ℝ≥0) (I : Finset RichIndex) x (hx : x.IsSupportedFiltration I) :
    F (x.lift ϱ I) = (ϱ • F (IndexedPartitionFiltration.F (coordPartition I))) ⊞₂ F x := by
  have c := hx.chainCompatible_lift_and_steps (ϱ := ϱ) ϱ.2 le_rfl
  have d := hx.chainCompatible_lift_and_steps le_rfl le_rfl
  rw [hx.lift_zero_eq_self] at c d
  have step := c.2.1.2.1
  refine ConeCalculus.eq_box_of_norm_sq_and_pairing_bounds ?_ ?_ <;>
    rw [radial_norm_sq_box, radial_norm_smul, mul_pow, cone_pairing_smul_left, norm_sq h r hx,
      norm_sq h r step, inner_realization_eq_chain_inner h r d.2.1.symm]
  rw [norm_sq h r c.1.1, filtrationInnerProd_lift_left hx c.1.1 (ϱ := ϱ) ϱ.2,
    filtrationInnerProd_symm I _ (x.lift ϱ I), filtrationInnerProd_symm I x (x.lift ϱ I)]
  swap
  rw [cone_pairing_smul_right, inner_realization_eq_chain_inner h r c.2.1, inner_realization_eq_chain_inner h r c.1]
  all_goals rw [filtrationInnerProd_lift_left hx step (ϱ := ϱ) ϱ.2, filtrationInnerProd_lift_left hx hx (ϱ := ϱ) ϱ.2,
      filtrationInnerProd_symm I x (IndexedPartitionFiltration.F _)]
            linarith
end GaussianModel
open SubspaceSystem SubspaceSystem.Sub

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace FiniteSubspaceChain
variable (C : M.FiniteSubspaceChain)

abbrev up ι [Fintype ι] (j : Fin C.n) : M.Sub ι := pow ι (C.c j.castSucc)
abbrev low ι [Fintype ι] (j : Fin C.n) : M.Sub ι := pow ι (C.c j.succ)

def shiftedMeet (j : Fin C.n) (S : M.Sub ι) := S ⊓ C.up ι j ⊔ C.low ι j
theorem low_le_slice j (S : M.Sub ι) : C.low ι j ≤ C.shiftedMeet j S := le_sup_right
theorem slice_le_up j (S : M.Sub ι) : C.shiftedMeet j S ≤ C.up ι j := sup_le inf_le_right (C.chain_succ_pow_le_castSucc_pow j)
theorem cell_le_of_ae_subset j {S S' : M.Sub ι} (h : S ≤ S') : C.shiftedMeet j S ≤ C.shiftedMeet j S' := sup_le_sup_right (inf_le_inf_right _ h) _
theorem slice_eq_self_of_between {j} {S} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.shiftedMeet j S = S := by simp_all [shiftedMeet]
theorem slice_eq_up_of_up_le {j} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.shiftedMeet j S = C.up ι j := by rw [shiftedMeet, inf_eq_right.2 h, sup_eq_left.2 (C.chain_succ_pow_le_castSucc_pow j)]
theorem slice_eq_low_of_le_low {j} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.shiftedMeet j S = C.low ι j := by rw [shiftedMeet, sup_eq_right.2 (inf_le_left.trans h)]

/-- Project a separate subspace in each layer of the graded quotient. -/
def gridStepJoin (S : Fin C.n → M.Sub ι) : C.gradedTarget.Sub ι :=
  CompleteRelativeRankSystem.transportData C.chain_lower_product_le_upper (relative_rank_ne_top _ _) (unitPaddedProduct S)

open CompleteRelativeRankSystem

theorem lift_grid (S : Fin C.n → M.Sub ι) :
    lift (C.gridStepJoin S) = unitPaddedProduct fun j ↦ C.shiftedMeet j (S j) := by
  rw [gridStepJoin, ranked_lift_project_eq_clamp, replicate_product_eq_unit_padded_pow,
    replicate_product_eq_unit_padded_pow, unit_padded_product_inf, unit_padded_product_sup]
  rfl

theorem gradedTupleSubspace_mono {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.shiftedMeet j (S j) ≤ C.shiftedMeet j (S' j)) :
    C.gridStepJoin S ≤ C.gridStepJoin S' := by
  apply ranked_lift_le_iff.1
  rw [lift_grid, lift_grid]
  exact RankedSubquotientCalculus.unit_padded_product_mono h

theorem gradedTupleSubspace_congr {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.shiftedMeet j (S j) = C.shiftedMeet j (S' j)) :
    C.gridStepJoin S = C.gridStepJoin S' := injective_ranked_lift (by rw [lift_grid, lift_grid, funext h])

theorem gradedTupleSubspace_eq_top_of_up_le {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.gridStepJoin S = ⊤ := by
  apply injective_ranked_lift
  erw [lift_grid, ranked_lift_top, replicate_product_eq_unit_padded_pow]
  exact congrArg _ (funext fun j ↦ C.slice_eq_up_of_up_le (h j))

theorem gradedTupleSubspace_eq_bot_of_le_low {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.gridStepJoin S = ⊥ := by
  apply injective_ranked_lift
  erw [lift_grid, ranked_lift_bot, replicate_product_eq_unit_padded_pow]
  exact congrArg _ (funext fun j ↦ C.slice_eq_low_of_le_low (h j))

theorem graded_diag_eq_gradedTupleSubspace (S : M.Sub ι) : C.associatedGradedSubspace ι S = C.gridStepJoin fun _ ↦ S := by
  apply injective_ranked_lift
  rw [lift_grid]
  exact C.lift_associated_graded_eq_clamped_product S

/-- The rank of a graded tuple is the sum of the rank increments in its layers. -/
theorem rank_gradedTupleSubspace_eq_sum (S : Fin C.n → M.Sub ι) :
    subspaceRank (M := C.gradedTarget) (C.gridStepJoin S) = ∑ j, (subspaceRank (C.shiftedMeet j (S j)) - subspaceRank (C.low ι j)) :=
  AssociatedGradedCalculus.rank_graded_eq_sum_of_lift_components C (C.lift_grid S)

theorem gradedTupleSubspace_inf (S S' : Fin C.n → M.Sub ι) :
    C.gridStepJoin S ⊓ C.gridStepJoin S' = C.gridStepJoin fun j ↦ C.shiftedMeet j (S j) ⊓ C.shiftedMeet j (S' j) := by
  apply injective_ranked_lift
  erw [ranked_lift_inf, lift_grid, lift_grid, lift_grid, unit_padded_product_inf]
  exact congrArg _ (funext fun j ↦ (C.slice_eq_self_of_between
    (le_inf (C.low_le_slice j _) (C.low_le_slice j _)) (inf_le_left.trans (C.slice_le_up j _))).symm)

theorem gradedTupleSubspace_sup (S S' : Fin C.n → M.Sub ι) :
    C.gridStepJoin S ⊔ C.gridStepJoin S' = C.gridStepJoin fun j ↦ C.shiftedMeet j (S j) ⊔ C.shiftedMeet j (S' j) := by
  apply injective_ranked_lift
  erw [ranked_lift_sup, lift_grid, lift_grid, lift_grid, unit_padded_product_sup]
  exact congrArg _ (funext fun j ↦ (C.slice_eq_self_of_between
    (le_sup_of_le_left (C.low_le_slice j _)) (sup_le (C.slice_le_up j _) (C.slice_le_up j _))).symm)

open RankedSubquotientCalculus (matrixWithIdentityFactor matrix_identity_factor_action)

theorem gradedTupleSubspace_map (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.gridStepJoin S).map t = C.gridStepJoin fun j ↦ (S j ⊓ C.up ι j).map t := by
  have pre (S : Fin C.n → M.Sub ι) : (unitPaddedProduct S).map (matrixWithIdentityFactor _ t) = unitPaddedProduct fun j ↦ (S j).map t := by
    ext x
    simp [mem_unit_padded_product_iff, matrix_identity_factor_action]
    refine ⟨fun ⟨y, hy, e⟩ j ↦ ⟨_, hy j, e ▸ rfl⟩, fun h ↦ ?_⟩
    choose y hy hyx using h
    exact ⟨fun p ↦ y p.2.2 p.1, hy, funext fun p ↦ congrFun (hyx p.2.2) p.1⟩
  apply injective_ranked_lift
  erw [ranked_lift_matrix_map, lift_grid, pre, replicate_product_eq_unit_padded_pow, unit_padded_product_sup, lift_grid]
  congr 1
  funext j
  rw [shiftedMeet, shiftedMeet, subspace_map_sup, sup_assoc, sup_eq_right.2 (matrix_map_pow_le t _),
    inf_eq_left.2 ((subspace_map_mono t inf_le_right).trans (matrix_map_pow_le t _))]

theorem gradedTupleSubspace_comap (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.gridStepJoin S).pullbackTensorValuation t = C.gridStepJoin fun j ↦ (C.shiftedMeet j (S j)).pullbackTensorValuation t := by
  have pre (Y : Fin C.n → M.Sub κ) :
      (unitPaddedProduct Y).pullbackTensorValuation (matrixWithIdentityFactor _ t) =
        unitPaddedProduct fun j ↦ (Y j).pullbackTensorValuation t := by
    ext
    simp [mem_unit_padded_product_iff, matrix_identity_factor_action]
  apply injective_ranked_lift
  erw [ranked_lift_matrix_comap, lift_grid, pre, replicate_product_eq_unit_padded_pow, unit_padded_product_inf, lift_grid]
  congr 1
  funext j
  exact (sup_eq_left.2 (le_inf (subspace_map_le_iff_le_pullback.1
    ((matrix_map_pow_le t _).trans (C.low_le_slice j _))) (C.chain_succ_pow_le_castSucc_pow j))).symm

theorem rank_associated_graded_subspace S : subspaceRank (M := C.gradedTarget) (C.associatedGradedSubspace ι S) = subspaceRank S := (C.exists_rank_preserving_graded_map ι).choose_spec.1 S
theorem graded_diag_top : C.associatedGradedSubspace ι ⊤ = ⊤ := (C.exists_rank_preserving_graded_map ι).choose_spec.2.1
theorem graded_system_mass_eq : C.gradedTarget.totalValuation = M.totalValuation :=
  (congrArg subspaceRank (C.graded_diag_top (ι := Unit))).symm.trans (C.rank_associated_graded_subspace ⊤)

end FiniteSubspaceChain
end RankedSubspaceSystem
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem SubspaceSystem.Sub.mem_tensor_subspace_iff {M : SubspaceSystem.{u} R} {S : M.Sub ι} {T} {x : ι × κ → M.W} :
    x ∈ (S.subspaceTensorBox T).1 ↔ (∀ k, (fun i ↦ x (i, k)) ∈ S.1) ∧ ∀ i, (fun k ↦ x (i, k)) ∈ T.1 := by
  refine Submodule.mem_inf.trans (and_congr mem_indexed_subspace_product ?_)
  refine mem_subspace_pullback.trans (mem_indexed_subspace_product.trans ?_)
  refine forall_congr' fun i ↦ iff_of_eq (congrArg (· ∈ T.1) (funext fun k ↦ ?_))
  refine (generated_subspace_action_apply _ x (k, i)).trans ((Fintype.sum_eq_single (i, k) fun q hq ↦ ?_).trans ?_)
  · aesop
  simp
private theorem tensor_subspace_le_pow {M : SubspaceSystem.{u} R} {S : M.Sub ι} {T : M.Sub κ} {U : M.Sub Unit}
    (h : S ≤ U.pow ι) : S.subspaceTensorBox T ≤ U.pow (ι × κ) := fun _ hx ↦
  mem_subspace_coordinate_power.2 fun p ↦ mem_subspace_coordinate_power.1 (h ((mem_tensor_subspace_iff.1 hx).1 p.2)) p.1

namespace SubspaceSystem.ClosedSubspaceSystem
variable {M : SubspaceSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubspaceSystem.ClosedSubspaceSystem 𝒲)
include c
theorem top_mem_subspace_system ι [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
theorem coordinate_power_mem_system {U} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [subspace_pow_eq_inf_pullbacks]
  exact Finset.inf_induction (c.top_mem_subspace_system ι) c.inf fun i _ ↦ c.comap _ U
      h
end SubspaceSystem.ClosedSubspaceSystem

namespace RankedSubspaceSystem
variable {M : RankedSubspaceSystem.{u} R} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 otherFamily) (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) (c' : SubspaceSystem.ClosedSubspaceSystem otherFamily)
include h c c'
theorem indep_sup_inf_pow_distrib {S S'} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U} (hU : U ∈ otherFamily Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (eq_of_le_of_rank_ge (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _
      le_sup_right)) ?_).symm
  have m := subspace_rank_modular (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [inf_inf_inf_comm, inf_idem] at m
  linear_combination h.rank_inf_pow_eq_mul_of_indep c c' (c.sup S hS S' hS') hU - m - h.rank_inf_pow_eq_mul_of_indep c c' hS hU -
    h.rank_inf_pow_eq_mul_of_indep c c' hS' hU + h.rank_inf_pow_eq_mul_of_indep c c' (c.inf S hS S' hS') hU + subspaceRank U * subspace_rank_modular S S'
theorem map_inf_pow_eq_of_indep t {S} (hS : S ∈ 𝒲 ι) {U} (hU : U ∈ otherFamily Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (eq_of_le_of_rank_ge (le_inf (subspace_map_mono t inf_le_left)
    ((subspace_map_mono t inf_le_right).trans (matrix_map_pow_le t U))) ?_).symm
  have e := rank_eq_matrix_image_add_kernel t (S ⊓ U.pow ι)
  rw [inf_right_comm] at e
  linear_combination h.rank_inf_pow_eq_mul_of_indep c c' (c.map t S hS) hU + e - h.rank_inf_pow_eq_mul_of_indep c c' hS hU +
    h.rank_inf_pow_eq_mul_of_indep c c' (c.inf _ hS _ (c.comap t ⊥ (c.bot κ))) hU - subspaceRank U * rank_eq_matrix_image_add_kernel t S
end Indep
namespace FiniteSubspaceChain
variable (C : M.FiniteSubspaceChain)

/-- Subspace class in the graded quotient formed by tuples from a given subspace class. -/
def gradedTupleClass (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) ι [Fintype ι] :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.gridStepJoin S}
/-- Subspace class in the graded quotient formed by diagonal images of a subspace class. -/
def gradedDiagClass (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) ι [Fintype ι] :=
  {X | ∃ S ∈ 𝒲 ι, X = C.associatedGradedSubspace ι S}

variable {C}
theorem action_proj_mem_shifted_fiber_step (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S} (hS : S ∈ 𝒲 ι) :
    C.shiftedMeet j S ∈ 𝒲 ι :=
  c.sup _ (c.inf _ hS _ (c.coordinate_power_mem_system (hC _))) _ (c.coordinate_power_mem_system (hC _))

theorem gradedTupleClass_is_closed (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : SubspaceSystem.ClosedSubspaceSystem (C.gradedTupleClass 𝒲) where
  bot ι _ := ⟨fun _ ↦ ⊥, fun _ ↦ c.bot ι, (C.gradedTupleSubspace_eq_bot_of_le_low fun _ ↦ bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j ↦ c.inf _ (action_proj_mem_shifted_fiber_step c hC j (hS j)) _ (action_proj_mem_shifted_fiber_step c hC j (hS' j)), C.gradedTupleSubspace_inf S
        S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j ↦ c.sup _ (action_proj_mem_shifted_fiber_step c hC j (hS j)) _ (action_proj_mem_shifted_fiber_step c hC j (hS' j)), C.gradedTupleSubspace_sup S
        S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j ↦ c.map t _ (c.inf _ (hS j) _ (c.coordinate_power_mem_system (hC _))), C.gradedTupleSubspace_map t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j ↦ c.comap t _ (action_proj_mem_shifted_fiber_step c hC j (hS j)), C.gradedTupleSubspace_comap t S⟩
private theorem slice_eq_sup_low_of_le_up {j} {Z : M.Sub ι} (h : Z ≤ C.up ι j) : C.shiftedMeet j Z = Z ⊔ C.low ι j := by
  simp_all [shiftedMeet]
theorem slice_tensor_eq_sup_low (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.shiftedMeet j S).subspaceTensorBox (C.shiftedMeet j T) = (C.shiftedMeet j S).subspaceTensorBox T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (fun x hx ↦ ?_) fun x hx ↦ ?_)
  · obtain ⟨hcol, hCoordinateFormula⟩ := mem_tensor_subspace_iff.1 hx
    choose a ha b hb e using fun i ↦ Submodule.mem_sup.1 (hCoordinateFormula i)
    refine Submodule.mem_sup.2 ⟨fun p ↦ a p.1 p.2,
      mem_tensor_subspace_iff.2 ⟨fun k ↦ ?_, fun i ↦ (Submodule.mem_inf.1 (ha i)).1⟩, fun p ↦ b p.1 p.2,
      mem_subspace_coordinate_power.2 fun p ↦ mem_subspace_coordinate_power.1 (hb p.1) p.2, funext fun p ↦ congrFun (e p.1) p.2⟩
    exact (funext fun i ↦ eq_sub_of_add_eq (congrFun (e i) k)) ▸ sub_mem (hcol k) (C.low_le_slice j S (mem_subspace_coordinate_power.2 fun i ↦ mem_subspace_coordinate_power.1 (hb i) k))
  · obtain ⟨hcol, hCoordinateFormula⟩ := mem_tensor_subspace_iff.1 hx
    exact mem_tensor_subspace_iff.2 ⟨hcol, fun i ↦ (le_sup_left : T ⊓ C.up κ j ≤ C.shiftedMeet j T)
      (Submodule.mem_inf.2 ⟨hCoordinateFormula i, mem_subspace_coordinate_power.2 fun k ↦ mem_subspace_coordinate_power.1 (tensor_subspace_le_pow (C.slice_le_up j S) hx) (i, k)⟩)⟩
  · exact mem_tensor_subspace_iff.2 ⟨fun k ↦ C.low_le_slice j S (mem_subspace_coordinate_power.2 fun i ↦ mem_subspace_coordinate_power.1 hx (i, k)),
      fun i ↦ C.low_le_slice j T (mem_subspace_coordinate_power.2 fun k ↦ mem_subspace_coordinate_power.1 hx (i, k))⟩
theorem slice_tensor_inf_low_eq (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.shiftedMeet j S).subspaceTensorBox T ⊓ C.low (ι × κ) j = (C.low ι j).subspaceTensorBox T := by
  refine le_antisymm (fun x hx ↦ ?_) (le_inf (fun x hx ↦ ?_) (tensor_subspace_le_pow le_rfl))
  · obtain ⟨hx, hl⟩ := Submodule.mem_inf.1 hx
    exact mem_tensor_subspace_iff.2 ⟨fun k ↦ mem_subspace_coordinate_power.2 fun i ↦ mem_subspace_coordinate_power.1 hl (i, k), (mem_tensor_subspace_iff.1 hx).2⟩
  · obtain ⟨hcol, hCoordinateFormula⟩ := mem_tensor_subspace_iff.1 hx
    exact mem_tensor_subspace_iff.2 ⟨fun k ↦ C.low_le_slice j S (hcol k), hCoordinateFormula⟩
private theorem mem_lift_tensor {S : C.gradedTarget.Sub ι} {T : C.gradedTarget.Sub κ} {x : (ι × κ) × Unit × Fin C.n → M.W} :
    x ∈ (C.strictThresholdStep (S.subspaceTensorBox T)).1 ↔
      (∀ k, (fun p ↦ x ((p.1, k), p.2)) ∈ (C.strictThresholdStep S).1) ∧
       ∀ i, (fun p ↦ x ((i, p.1), p.2)) ∈ (C.strictThresholdStep T).1 := by
  refine ⟨fun ⟨h, hx⟩ ↦ ?_, fun ⟨hs, ht⟩ ↦ ?_⟩
  · obtain ⟨ha, hb⟩ := mem_tensor_subspace_iff.1 hx
    exact ⟨fun k ↦ ⟨fun i ↦ h (i,k), ha k⟩, fun i ↦ ⟨fun k ↦ h (i,k), hb i⟩⟩
  · exact ⟨fun p ↦ (hs p.2).choose p.1, mem_tensor_subspace_iff.2
      ⟨fun k ↦ (hs k).choose_spec, fun i ↦ (ht i).choose_spec⟩⟩

theorem gradedTupleSubspace_tensor_diag (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.gridStepJoin S).subspaceTensorBox (C.associatedGradedSubspace κ T) = C.gridStepJoin fun j ↦ (C.shiftedMeet j (S j)).subspaceTensorBox T := by
  have key : ∀ j, C.shiftedMeet j ((C.shiftedMeet j (S j)).subspaceTensorBox T) = (C.shiftedMeet j (S j)).subspaceTensorBox (C.shiftedMeet j T) := fun j
      ↦ by
    rw [slice_eq_sup_low_of_le_up (tensor_subspace_le_pow (C.slice_le_up j _)), slice_tensor_eq_sup_low]
  apply C.injective_lifted_subspace
  ext
  rw [mem_lift_tensor, graded_diag_eq_gradedTupleSubspace]
  simp [strictThresholdStep, lift_grid, mem_unit_padded_product_iff, key, mem_tensor_subspace_iff]
  aesop

variable (h : M.Indep 𝒲 otherFamily) (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) (c' : SubspaceSystem.ClosedSubspaceSystem otherFamily) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
/-- Passing to the associated graded quotient preserves independence between the tuple and diagonal classes. -/
theorem graded_indep_tuple_diag : C.gradedTarget.Indep (C.gradedTupleClass 𝒲) (C.gradedDiagClass otherFamily) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [gradedTupleSubspace_tensor_diag, rank_gradedTupleSubspace_eq_sum, rank_gradedTupleSubspace_eq_sum, C.rank_associated_graded_subspace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have m := subspace_rank_modular ((C.shiftedMeet j (S j)).subspaceTensorBox T) (C.low (ι × κ) j)
  rw [slice_tensor_inf_low_eq, h _ (action_proj_mem_shifted_fiber_step c hC j (hS j)) _ hT, h _ (c.coordinate_power_mem_system (hC _)) _ hT] at m
  rw [slice_eq_sup_low_of_le_up (tensor_subspace_le_pow (C.slice_le_up j _)), sub_mul]
  linarith
include c'
theorem graded_diag_sup_of_indep {S S' : M.Sub ι} (hS : S ∈ otherFamily ι) (hS' : S' ∈ otherFamily ι) :
    C.associatedGradedSubspace ι (S ⊔ S') = C.associatedGradedSubspace ι S ⊔ C.associatedGradedSubspace ι S' := by
  simp [graded_diag_eq_gradedTupleSubspace, gradedTupleSubspace_sup]
  refine C.gradedTupleSubspace_congr fun j ↦ ?_
  rw [C.slice_eq_self_of_between (le_sup_of_le_left (C.low_le_slice j S)) (sup_le (C.slice_le_up j S)
      (C.slice_le_up j S')),
    shiftedMeet, shiftedMeet, shiftedMeet, Indep.indep_sup_inf_pow_distrib h.symm c' c hS hS' (hC _), sup_sup_sup_comm, sup_idem]
theorem graded_diag_inf_of_indep {S S'} (hS : S ∈ otherFamily ι) (hS' : S' ∈ otherFamily ι) :
    C.associatedGradedSubspace ι (S ⊓ S') = C.associatedGradedSubspace ι S ⊓ C.associatedGradedSubspace ι S' := by
  refine eq_of_le_of_rank_ge ((C.associatedGradedSubspace ι).monotone.map_inf_le S S') ?_
  have m1 := subspace_rank_modular (C.associatedGradedSubspace ι S) (C.associatedGradedSubspace ι S')
  rw [← graded_diag_sup_of_indep h c c' hC hS hS'] at m1
  simp [C.rank_associated_graded_subspace] at m1 ⊢
  linarith [subspace_rank_modular S S']
theorem graded_diag_map_of_indep (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ otherFamily ι) :
    C.associatedGradedSubspace κ (S.map t) = (C.associatedGradedSubspace ι S).map t := by
  simp [graded_diag_eq_gradedTupleSubspace, gradedTupleSubspace_map]
  refine C.gradedTupleSubspace_congr fun j ↦ ?_
  rw [shiftedMeet, shiftedMeet, ← Indep.map_inf_pow_eq_of_indep h.symm c' c t hS (hC _), inf_assoc, inf_idem]
theorem graded_diag_comap_of_indep t {S} (hS : S ∈ otherFamily κ) :
    C.associatedGradedSubspace ι (S.pullbackTensorValuation t) = (C.associatedGradedSubspace κ S).pullbackTensorValuation t := by
  refine eq_of_le_of_rank_ge (C.graded_subspace_comap_le t S) ?_
  have e2 : (⊤ : C.gradedTarget.Sub ι).map t = C.associatedGradedSubspace κ ((⊤ : M.Sub ι).map t) := by
    rw [graded_diag_map_of_indep h c c' hC t (c'.top_mem_subspace_system ι), C.graded_diag_top]
  rw [ScalarRestrictionCalculus.rank_comap_eq_top_add_sub_sup, e2,
    ← graded_diag_sup_of_indep h c c' hC (c'.map t ⊤ (c'.top_mem_subspace_system ι)) hS,
    ← C.graded_diag_top]
  simp [C.rank_associated_graded_subspace, ScalarRestrictionCalculus.rank_comap_eq_top_add_sub_sup]

theorem gradedDiagClass_is_closed : SubspaceSystem.ClosedSubspaceSystem (C.gradedDiagClass otherFamily) where
  bot ι _ := ⟨⊥, c'.bot ι, by rw [graded_diag_eq_gradedTupleSubspace]
                              exact (C.gradedTupleSubspace_eq_bot_of_le_low fun _ ↦ bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (graded_diag_inf_of_indep h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (graded_diag_sup_of_indep h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (graded_diag_map_of_indep h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (graded_diag_comap_of_indep h c c' hC t hS).symm⟩
theorem slice_inf_le_slice_of_indep (j : Fin C.n) {U V} (hU : U ∈ 𝒲 Unit) (hV : V ∈ otherFamily Unit) :
    C.shiftedMeet j U ⊓ C.shiftedMeet j V ≤ C.shiftedMeet j (U ⊓ V) := by
  have e := Indep.indep_sup_inf_pow_distrib h c c' (c.inf _ hU _ (c.coordinate_power_mem_system (hC j.castSucc))) (c.coordinate_power_mem_system (hC
      j.succ)) hV
  rw [subspace_pow_unit_eq V] at e
  exact (inf_le_inf_left _ (sup_le_sup_right inf_le_left _)).trans ((inf_sup_assoc_of_le V (C.low_le_slice j U)).symm.trans_le
    ((congrArg (· ⊔ C.low Unit j) e).trans_le (sup_le (sup_le (le_sup_of_le_left (inf_right_comm _ _ _).le)
      (inf_le_left.trans (C.low_le_slice j _))) (C.low_le_slice j _))))
end FiniteSubspaceChain
end RankedSubspaceSystem
open MeasureTheory Filter Topology MetricCone
namespace RankedSubspaceSystem
variable {M : RankedSubspaceSystem.{u} R}
namespace FiniteSubspaceChain
variable (C : M.FiniteSubspaceChain)

theorem rank_gradedTuple_le_sum_up (S : Fin C.n → M.Sub ι) :
    subspaceRank (M := C.gradedTarget) (C.gridStepJoin S) = ∑ j, (subspaceRank (S j ⊓ C.up ι j) - subspaceRank (S j ⊓ C.low ι j)) := by
  rw [rank_gradedTupleSubspace_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := subspace_rank_modular (S j ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.chain_succ_pow_le_castSucc_pow j)] at this
  rw [shiftedMeet]
  linarith

theorem rank_gradedTuple_diff_eq_sum {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    subspaceRank (M := C.gradedTarget) (C.gridStepJoin S) - subspaceRank (M := C.gradedTarget) (C.gridStepJoin S') ≤ ∑ j, (subspaceRank (S j) - subspaceRank (S' j)) := by
  rw [rank_gradedTuple_le_sum_up, rank_gradedTuple_le_sum_up, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have m := subspace_rank_modular (S j ⊓ C.up ι j) (S' j)
  rw [inf_right_comm, inf_eq_right.2 (h j)] at m
  linarith [strictMono_subspace_rank.monotone (sup_le (inf_le_left (b := C.up ι j)) (h j)),
    strictMono_subspace_rank.monotone (inf_le_inf_right (C.low ι j) (h j))]

theorem graded_shift_is_filtration_family (c : Fin C.n → ℝ) (y : M.F) :
    IsValuedFiltration (L := C.gradedTarget.Sub Unit) fun a ↦ C.gridStepJoin fun j ↦ y.step (a + c j) := by
  refine ValuedFiltration.is_filtration_of_summed_val_bounds (fun j ↦ y.translateLevels (-c j)) (fun a b hab ↦ C.gradedTupleSubspace_mono fun j ↦
    C.cell_le_of_ae_subset j (y.anti (by linarith))) (fun a b hab ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_) <;>
    simp only [ValuedFiltration.step_translate_levels, sub_neg_eq_add, lattice_val_eq_subspace_rank]
  · exact C.rank_gradedTuple_diff_eq_sum fun j ↦ y.anti (by linarith)
  · simpa [C.gradedTupleSubspace_eq_bot_of_le_low (S := fun _ ↦ (⊥ : M.Sub Unit)) fun _ ↦ bot_le, subspace_rank_bot] using
      C.rank_gradedTuple_diff_eq_sum (S' := fun _ ↦ ⊥) (S := fun j ↦ y.step (a + c j)) fun _ ↦ bot_le
  · simpa [C.gradedTupleSubspace_eq_top_of_up_le (S := fun _ ↦ (⊤ : M.Sub Unit)) fun _ ↦ le_top, Shukta.totalValuation,
      lattice_val_eq_subspace_rank] using
      C.rank_gradedTuple_diff_eq_sum (S := fun _ ↦ ⊤) (S' := fun j ↦ y.step (a + c j)) fun _ ↦ le_top

def shiftBy (c : Fin C.n → ℝ) (y : M.F) : C.gradedTarget.F := ValuedFiltration.ofSubspaceFamily _ (C.graded_shift_is_filtration_family c y)
theorem graded_shift_step_eq (c : Fin C.n → ℝ) y a : (C.shiftBy c y).step a = C.gridStepJoin fun j ↦ y.step (a + c j) := rfl
theorem graded_diag_filt_step_eq y a : (C.associatedGradedFiltration y).step a = C.associatedGradedSubspace Unit (y.step a) := rfl
theorem shift_zero_le (y : M.F) : C.shiftBy 0 y = C.associatedGradedFiltration y := ValuedFiltration.ext (funext fun a ↦ by
  simp [graded_shift_step_eq, graded_diag_filt_step_eq, graded_diag_eq_gradedTupleSubspace, add_zero])
theorem graded_diag_filt_smul (t : ℝ≥0) y : C.associatedGradedFiltration (t • y) = t • C.associatedGradedFiltration y :=
  ValuedFiltration.map_valuation_preserving_smul _ _ _ t y
theorem graded_diag_filt_mean_eq y : (C.associatedGradedFiltration y).slopeMoment = y.slopeMoment := ValuedFiltration.slope_moment_map_valuation_preserving _ _ _ y
theorem graded_diag_filt_measure_eq y : (C.associatedGradedFiltration y).slopeMeasure = y.slopeMeasure := ValuedFiltration.slope_measure_map_valuation_preserving _ _ _ y

def exists_level_extension_gadget (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (subspaceRank (C.up Unit j) - subspaceRank (C.low Unit j))

private theorem graded_shift_mean_eq_sum_inner c (y : M.F) : (C.shiftBy c y).slopeMoment = ∑ j,
    (conePairing (ValuedFiltration.unitStep (C.c j.castSucc)) (y.translateLevels (-c j)) - conePairing (ValuedFiltration.unitStep (C.c j.succ)) (y.translateLevels (-c j))) := by
  have hm : Shukta.totalValuation (C.gradedTarget.Sub Unit) = ∑ j : Fin C.n, (subspaceRank (C.c j.castSucc) - subspaceRank (C.c j.succ)) := by
    rw [Shukta.totalValuation, lattice_val_eq_subspace_rank, ← C.gradedTupleSubspace_eq_top_of_up_le (S := fun _ ↦ ⊤) fun _ ↦ le_top, rank_gradedTuple_le_sum_up]
    simp only [top_inf_eq, subspace_pow_unit_eq]
  have i := fun U j ↦ ValuedFiltration.integrable_centered_val_inf_step (L := M.Sub Unit) U (y.translateLevels (-c j))
  simp only [ValuedFiltration.pairing_unit_step_eq_integral_val_inf]
  rw [Finset.sum_congr rfl fun j _ ↦ (integral_sub (i _ j) (i _ j)).symm, ← integral_finsetSum,
    ValuedFiltration.slope_moment_eq_integral_centered_val]
  · refine integral_congr_ae (.of_forall fun a ↦ ?_)
    simp only [graded_shift_step_eq, lattice_val_eq_subspace_rank, rank_gradedTuple_le_sum_up, hm, ValuedFiltration.step_translate_levels, sub_neg_eq_add, subspace_pow_unit_eq, inf_comm (C.c _)]
    split_ifs <;> simp only [Finset.sum_sub_distrib, sub_zero]
    ring
  fun_prop

theorem graded_shift_mean_eq_sub_gadget (c : Fin C.n → ℝ) (y : M.F) : (C.shiftBy c y).slopeMoment = y.slopeMoment - C.exists_level_extension_gadget c := by
  have t₁ := Fin.sum_univ_castSucc fun i ↦ conePairing (ValuedFiltration.unitStep (C.c i)) y
  have t₂ := Fin.sum_univ_succ fun i ↦ conePairing (ValuedFiltration.unitStep (C.c i)) y
  simp only [C.last, C.first, ValuedFiltration.unit_step_bot_eq_zero, cone_pairing_zero_left, ValuedFiltration.unit_step_top_eq_const_one, ValuedFiltration.pairing_const_eq_mul_moment] at t₁ t₂
  simp only [graded_shift_mean_eq_sum_inner, ValuedFiltration.pairing_translate_right, ValuedFiltration.slope_moment_unit_step, exists_level_extension_gadget, subspace_pow_unit_eq, lattice_val_eq_subspace_rank, mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

theorem graded_shift_box_eq_shift_add (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.shiftedMeet j (y.step a) ⊓ C.shiftedMeet j (z.step b) ≤ C.shiftedMeet j (y.step a ⊓ z.step b)) :
    C.shiftBy c y ⊞₂ C.shiftBy c' z = C.shiftBy (c + c') (y ⊞₂ z) := by
  refine ValuedFiltration.box_eq_of_step_inf_le_of_moment_le (fun a b ↦ ?_) (le_of_eq ?_)
  · rw [graded_shift_step_eq, graded_shift_step_eq, graded_shift_step_eq, gradedTupleSubspace_inf]
    refine C.gradedTupleSubspace_mono fun j ↦
      (C.cell_le_of_ae_subset j ((h j _ _).trans (C.cell_le_of_ae_subset j (ValuedFiltration.step_inf_le_box_step_add y z _ _)))).trans_eq ?_
    rw [C.slice_eq_self_of_between (C.low_le_slice j _) (C.slice_le_up j _), Pi.add_apply, add_add_add_comm]
  · simp [graded_shift_mean_eq_sub_gadget, ValuedFiltration.slope_moment_box_add, exists_level_extension_gadget, add_mul, Finset.sum_add_distrib]
    ring

theorem graded_shift_zero_box_eq (c c' : Fin C.n → ℝ) (y : M.F) : C.shiftBy c 0 ⊞₂ C.shiftBy c' y = C.shiftBy (c + c') y := by
  rw [C.graded_shift_box_eq_shift_add c c' fun j a b ↦ ?_, cone_box_comm, box_zero_right]
  rw [ValuedFiltration.zero_filtration_step]
  aesop

/-- A shift of zero places the opposite weight on each graded layer. -/
theorem shift_zero (c : Fin C.n → ℝ) :
    C.shiftBy c 0 = C.gradedWeightFiltration fun j ↦ -c j := by
  refine ValuedFiltration.ext (funext fun a ↦ C.injective_lifted_subspace ?_)
  rw [graded_shift_step_eq, graded_weight_filtration_step, lift_selected_graded_layers, strictThresholdStep, lift_grid]
  congr 1
  funext j
  simp only [shiftedMeet, subspace_pow_unit_eq, ValuedFiltration.zero_filtration_step, chooseChainEndpoint, le_neg_iff_add_nonpos_right]
  split <;> simp [C.successor_step_le_bound]

end FiniteSubspaceChain

open FiniteSubspaceChain
section Classes
variable {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

/-- Predicate that every step of a filtration lies in a given subspace class. -/
def StepsInClass (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) := ∀ a, y.step a ∈ 𝒲 Unit

theorem StepsInClass.inducedConstruction (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) : StepsInClass 𝒲 0 := fun a ↦ by
  rw [ValuedFiltration.zero_filtration_step]
  split_ifs
  exacts [c.top_mem_subspace_system Unit, c.bot Unit]
theorem StepsInClass.smul (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) {y : M.F} (hy : StepsInClass 𝒲 y) (t : ℝ≥0) : StepsInClass 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_smul']
    exact StepsInClass.inducedConstruction c
  · intro a
    rw [ValuedFiltration.smul_filtration_step ht]
    aesop
theorem StepsInClass.shiftBy (C : M.FiniteSubspaceChain) (c : Fin C.n → ℝ) {y} (hy : StepsInClass 𝒲 y) :
    StepsInClass (C.gradedTupleClass 𝒲) (C.shiftBy c y) :=
  fun _ ↦ ⟨_, fun _ ↦ hy _, rfl⟩
theorem StepsInClass.associatedGradedFiltration (C : M.FiniteSubspaceChain) {y : M.F} (hy : StepsInClass 𝒲 y) : StepsInClass (C.gradedDiagClass 𝒲) (C.associatedGradedFiltration y) :=
  fun a ↦ ⟨_, hy a, rfl⟩

/-- Predicate that every subspace in a finite chain is top, bottom, or a step of z. -/
def FiniteSubspaceChain.ChainFromFiltration (C : M.FiniteSubspaceChain) (z : M.F) := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem FiniteSubspaceChain.ChainFromFiltration.stepBoxUnion_mem_sublattice {C : M.FiniteSubspaceChain} {z : M.F} (hC : C.ChainFromFiltration z) (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) (hz : StepsInClass 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.top_mem_subspace_system Unit, c.bot Unit, hz a]
/-- Finds a chain built from steps of T whose graded shift sends ϱ • T within norm η. -/
theorem exists_chain_from_filt_norm_le (T : M.F) (ϱ : ℝ≥0) {η} (hη : 0 < η) :
    ∃ (C : M.FiniteSubspaceChain) (c : Fin C.n → ℝ), C.ChainFromFiltration T ∧ radialNorm (C.shiftBy c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hn⟩ := exists_graded_weight_approximation (ϱ • T) hη
  refine ⟨C, c, fun j ↦ ?_, ?_⟩
  · rcases hC j with e | e | ⟨a, e⟩
    · simp_all
    · simp_all
    rcases eq_or_ne ϱ 0 with rfl | hShiftNonneg
    · rw [e, zero_smul', ValuedFiltration.zero_filtration_step]
      aesop
    · exact .inr (.inr ⟨a / ϱ, by rw [e, ValuedFiltration.smul_filtration_step hShiftNonneg]⟩)
  · have he := dist_box_le_sum_dist (C.associatedGradedFiltration (ϱ • T)) (C.shiftBy c 0) (C.gradedWeightFiltration c) (C.shiftBy c 0)
    rw [dist_self, add_zero, cone_box_comm, ← C.shift_zero_le, C.graded_shift_zero_box_eq, add_zero,
      C.shift_zero, C.opposite_graded_weight_neg c] at he
    rw [← C.shift_zero_le] at hn
    grind [radialNorm]

variable (h : M.Indep 𝒲 otherFamily) (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) (c' : SubspaceSystem.ClosedSubspaceSystem otherFamily)
include h c c'
theorem Indep.box_assoc_of_split_along {x y z : M.F} (hx : StepsInClass 𝒲 x) (hy : StepsInClass 𝒲 y) (hz : StepsInClass otherFamily z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine ValuedFiltration.box_assoc_of_finset_sup_distrib fun s d t ↦ le_of_eq ?_
  suffices key : (s.sup fun a ↦ x.step a ⊓ y.step (d - a)) ∈ 𝒲 Unit ∧
      (s.sup fun a ↦ x.step a ⊓ y.step (d - a)) ⊓ z.step t = s.sup fun a ↦ x.step a ⊓ y.step (d - a) ⊓ z.step t from
    key.2
  induction s using Finset.induction_on with
  | empty => exact ⟨c.bot Unit, by simp⟩
  | insert b s _ ih =>
    have hb := c.inf _ (hx b) _ (hy (d - b))
    simp 
    exact ⟨c.sup _ hb _ ih.1, by simpa only [subspace_pow_unit_eq, ih.2] using h.indep_sup_inf_pow_distrib c c' hb ih.1 (hz t)⟩

variable {C : M.FiniteSubspaceChain} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem FiniteSubspaceChain.graded_shift_box_indep_eq (l : Fin C.n → ℝ) {y z : M.F} (hy : StepsInClass 𝒲 y) (hz : StepsInClass otherFamily z) :
    C.shiftBy l (y ⊞₂ z) = C.shiftBy l y ⊞₂ C.associatedGradedFiltration z := by
  have e := C.graded_shift_box_eq_shift_add l 0 fun j a b ↦ slice_inf_le_slice_of_indep h c c' hC j (hy a) (hz b)
  rw [add_zero, shift_zero_le] at e
  simp_all
theorem FiniteSubspaceChain.graded_diag_box_of_indep {y z : M.F} (hy : StepsInClass otherFamily y) (hz : StepsInClass otherFamily z) :
    C.associatedGradedFiltration (y ⊞₂ z) = C.associatedGradedFiltration y ⊞₂ C.associatedGradedFiltration z := by
  refine (ValuedFiltration.box_eq_of_step_inf_le_of_moment_le (fun a b ↦ (graded_diag_inf_of_indep h c c' hC (hy a) (hz b)).symm.le.trans
    ((C.associatedGradedSubspace Unit).mono (ValuedFiltration.step_inf_le_box_step_add y z a b))) ?_).symm
  rw [graded_diag_filt_mean_eq, graded_diag_filt_mean_eq, graded_diag_filt_mean_eq, ValuedFiltration.slope_moment_box_add]
end Classes

section Degree
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v) (C : M.FiniteSubspaceChain) (l : Fin C.n → ℝ)
include hm

theorem FiniteSubspaceChain.abs_gadget_le_graded_shift_norm {V : M.F} (hV : V.slopeMoment = 0) : |C.exists_level_extension_gadget l| ≤ radialNorm (C.shiftBy l V) := by
  simpa [C.graded_shift_mean_eq_sub_gadget, hV] using ValuedFiltration.abs_slope_moment_le_radial_norm (L := C.gradedTarget.Sub Unit) (C.graded_system_mass_eq.trans hm) (C.shiftBy l V)

include statusFlagWeight
theorem FiniteSubspaceChain.int_matrix_degree_graded_shift_eq (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationDegree v (fun i ↦ C.shiftBy l (y i)) β = matrixFiltrationDegree v (fun i ↦ C.associatedGradedFiltration (y i)) β - Fintype.card ρ * C.exists_level_extension_gadget l := by
  have hg := C.graded_system_mass_eq.trans hm
  have u₁ := degree_convolve_le_add_mean hg statusFlagWeight (C.shiftBy l 0) (fun i ↦ C.associatedGradedFiltration (y i)) β
  have u₂ := degree_convolve_le_add_mean hg statusFlagWeight (C.shiftBy (-l) 0) (fun i ↦ C.shiftBy l (y i)) β
  simp only [← C.shift_zero_le, C.graded_shift_zero_box_eq, add_zero, neg_add_cancel, C.graded_shift_mean_eq_sub_gadget, ValuedFiltration.slope_moment_zero, exists_level_extension_gadget, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at u₁ u₂ ⊢
  linarith

variable {η : ℝ} (hη : |C.exists_level_extension_gadget l| ≤ η)
include hη
theorem FiniteSubspaceChain.int_matrix_degree_graded_shift_le (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationDegree v (fun i ↦ C.shiftBy l (y i)) β ≤ matrixFiltrationDegree v y β + Fintype.card ρ * η := by
  rw [int_matrix_degree_graded_shift_eq hm statusFlagWeight C l y β]
  have e₁ : matrixFiltrationDegree v (fun i ↦ C.associatedGradedFiltration (y i)) β ≤ matrixFiltrationDegree v y β := degree_map_le_of_contraction hm statusFlagWeight C.inducedRankedMorphism y β
  nlinarith [neg_le_abs (C.exists_level_extension_gadget l)]
/-- Lower-bounds the shifted graded matrix degree from a uniform lower bound over convolutions with T. -/
theorem FiniteSubspaceChain.int_matrix_degree_graded_shift_ge {T : M.F} (hT : T.slopeMoment = 0) (hAtomlessLaw : ∀ a, T.slopeMeasure {a} = 0) (hC : C.ChainFromFiltration T) (y : κ → M.F)
    β {L} (hL : ∀ τ : ℝ≥0, L ≤ matrixFiltrationDegree v (fun i ↦ τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ matrixFiltrationDegree v (fun i ↦ C.shiftBy l (y i)) β := by
  have e₁ :=
    le_of_forall_pos_le_add fun ε hε ↦ (eventually_degree_convolve_le_proj hm statusFlagWeight hT hAtomlessLaw C hC y β ε hε).exists.elim fun τ ↦ (hL τ).trans
  rw [int_matrix_degree_graded_shift_eq hm statusFlagWeight C l y β]
  nlinarith [le_abs_self (C.exists_level_extension_gadget l)]
end Degree

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

/-- Two-factor graded approximation shrinking both lifts while controlling integer matrix degrees within 2|ρ|η. -/
structure IndependentSplitApprox (𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : RankedSubspaceSystem.{u} K
  mass : N.totalValuation = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  rightSubspaceClass : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : SubspaceSystem.ClosedSubspaceSystem 𝒱
  closed' : SubspaceSystem.ClosedSubspaceSystem rightSubspaceClass
  indep : N.Indep 𝒱 rightSubspaceClass
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, StepsInClass 𝒲 y → StepsInClass 𝒱 (G y)
  steps' : ∀ y, StepsInClass otherFamily y → StepsInClass rightSubspaceClass (G' y)
  small : radialNorm (G (ϱ • T)) ≤ η
  right_norm_le : radialNorm (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, HasStdBasisCols v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepsInClass 𝒲 (y i)) → (∀ i, StepsInClass otherFamily (y' i)) →
      matrixFiltrationDegree v (fun i ↦ G (y i) ⊞₂ G' (y' i)) β ≤ matrixFiltrationDegree v (fun i ↦ y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, HasStdBasisCols v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepsInClass 𝒲 (y i)) → (∀ i, StepsInClass otherFamily (y' i)) →
      (∀ (σ : ℝ≥0) i, StepsInClass otherFamily (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ matrixFiltrationDegree v (fun i ↦ (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ matrixFiltrationDegree v (fun i ↦ G (y i) ⊞₂ G' (y' i)) β

/-- Constructs a two-factor independent graded approximation shrinking both reference filtrations within η. -/
theorem exists_independent_split_approx (hm : M.totalValuation = 1) (h : M.Indep 𝒲 otherFamily) (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) (c' : SubspaceSystem.ClosedSubspaceSystem otherFamily) {T T' : M.F}
    (hT : StepsInClass 𝒲 T) (hT' : StepsInClass otherFamily T') (m₀ : T.slopeMoment = 0) (m₀' : T'.slopeMoment = 0) (hAtomlessLaw : ∀ a, T.slopeMeasure {a} = 0)
    (na' : ∀ a, T'.slopeMeasure {a} = 0) ϱ {η} (hη : 0 < η) : Nonempty (IndependentSplitApprox 𝒲 otherFamily T T' ϱ η) := by
  obtain ⟨C, l, hC, hn⟩ := exists_chain_from_filt_norm_le T ϱ hη
  have hChainMemClass := hC.stepBoxUnion_mem_sublattice c hT
  have hg := C.graded_system_mass_eq.trans hm
  have cc := gradedTupleClass_is_closed c hChainMemClass
  have cg := gradedDiagClass_is_closed h c c' hChainMemClass
  have hi : C.gradedTarget.Indep (C.gradedDiagClass otherFamily) (C.gradedTupleClass 𝒲) := Indep.symm (graded_indep_tuple_diag h c hChainMemClass)
  have hl := (abs_gadget_le_graded_shift_norm hm C l (by rw [ValuedFiltration.slope_moment_smul, m₀, mul_zero])).trans hn
  obtain ⟨D, l', hD, hn'⟩ := exists_chain_from_filt_norm_le (C.associatedGradedFiltration T') ϱ hη
  have hDegreeOrRankCondition := hD.stepBoxUnion_mem_sublattice cg (hT'.associatedGradedFiltration C)
  have hl' := (abs_gadget_le_graded_shift_norm hg D l' (by rw [ValuedFiltration.slope_moment_smul, graded_diag_filt_mean_eq, m₀', mul_zero])).trans hn'
  have hf : ∀ {y y' : M.F}, StepsInClass 𝒲 y → StepsInClass otherFamily y' →
      D.associatedGradedFiltration (C.shiftBy l y) ⊞₂ D.shiftBy l' (C.associatedGradedFiltration y') = D.shiftBy l' (C.shiftBy l (y ⊞₂ y')) := fun hy hy' ↦ by
    rw [graded_shift_box_indep_eq h c c' hChainMemClass l hy hy', cone_box_comm (C.shiftBy l _),
      graded_shift_box_indep_eq hi cg cc hDegreeOrRankCondition l' (hy'.associatedGradedFiltration C) (hy.shiftBy C l), cone_box_comm]
  refine ⟨⟨D.gradedTarget, (graded_system_mass_eq D).trans hg, D.gradedDiagClass (C.gradedTupleClass 𝒲), D.gradedTupleClass (C.gradedDiagClass otherFamily),
    gradedDiagClass_is_closed hi cg cc hDegreeOrRankCondition, gradedTupleClass_is_closed cg hDegreeOrRankCondition, Indep.symm (graded_indep_tuple_diag hi cg hDegreeOrRankCondition),
    fun y ↦ D.associatedGradedFiltration (C.shiftBy l y), fun y ↦ D.shiftBy l' (C.associatedGradedFiltration y), fun y hy ↦ (hy.shiftBy C l).associatedGradedFiltration D,
    fun y hy ↦ (hy.associatedGradedFiltration C).shiftBy D l', (D.inducedRankedMorphism.morphism_filtration_norm _).trans_le hn, ?_, ?_, ?_⟩⟩
  · simpa only [graded_diag_filt_smul] using hn'
  · intro ρ κ _ _ _ v statusFlagWeight y y' β hy hy'
    simp [hf (hy _) (hy' _)]
    linarith [int_matrix_degree_graded_shift_le hg statusFlagWeight D l' hl' (fun i ↦ C.shiftBy l (y i ⊞₂ y' i)) β,
      int_matrix_degree_graded_shift_le hm statusFlagWeight C l hl (fun i ↦ y i ⊞₂ y' i) β]
  · intro ρ κ _ _ _ v statusFlagWeight y y' β hy hy' hσ L hL
    simp only [hf (hy _) (hy' _)]
    refine (int_matrix_degree_graded_shift_ge (L := L - Fintype.card ρ * η) hg statusFlagWeight D l' hl' (by rw [graded_diag_filt_mean_eq, m₀'])
      (fun a ↦ by rw [graded_diag_filt_measure_eq, na']) hD _ β fun σ ↦ ?_).trans_eq' (by ring)
    have hw : ∀ i, σ • C.associatedGradedFiltration T' ⊞₂ C.shiftBy l (y i ⊞₂ y' i) = C.shiftBy l (y i ⊞₂ (σ • T' ⊞₂ y' i)) :=
          fun i ↦ by
        rw [graded_shift_box_indep_eq h c c' hChainMemClass l (hy i) (hy' i),
          graded_shift_box_indep_eq h c c' hChainMemClass l (hy i) (hσ σ i),
          graded_diag_box_of_indep h c c' hChainMemClass (hT'.smul c' σ) (hy' i), graded_diag_filt_smul,
          cone_box_comm (C.shiftBy l (y i)),
          ← hi.box_assoc_of_split_along cg cc ((hT'.associatedGradedFiltration C).smul cg σ) ((hy' i).associatedGradedFiltration C) ((hy i).shiftBy C l),
          cone_box_comm (C.shiftBy l (y i))]
    simp only [hw]
    refine int_matrix_degree_graded_shift_ge hm statusFlagWeight C l hl m₀ hAtomlessLaw hC _ β fun τ ↦ ?_
    simpa only [h.box_assoc_of_split_along c c' (hT.smul c τ) (hy _) (hσ σ _)] using hL τ σ

end RankedSubspaceSystem
end Shukta
end
end
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone RankedSubspaceSystem

open HasSpliceSupportBounds in
theorem IndexedPartitionFiltration.IsSupportedFiltration.eq_zero_of_disjoint_supports {x : IndexedPartitionFiltration RichIndex} {I I' : Finset RichIndex} (h : x.IsSupportedFiltration I) (h' : x.IsSupportedFiltration I')
    (hd : Disjoint I I') : x = .inducedConstruction := by
  funext t
  rw [zeroFiltration_apply]
  split_ifs with ht
  · exact le_bot_iff.1 fun ω ω' e ↦ funext fun n ↦ if hn : n ∈ I then complCoordPartition_iff.1 (((h'.neg t ht).le.trans inf_le_right) e) n (Finset.disjoint_left.1 hd hn) else complCoordPartition_iff.1 (((h.neg t ht).le.trans inf_le_right) e) n hn
  · exact top_unique fun ω ω' _ ↦ (x t).iseqv.trans (y := fun n ↦ if n ∈ I then ω n else ω' n) (h.pos t (not_le.1 ht) (coordPartition_iff.2 fun n hn ↦ by simp [hn])) (h'.pos t (not_le.1 ht) (coordPartition_iff.2 fun n hn ↦ by simp [Finset.disjoint_right.1 hd hn]))

namespace GaussianModel
variable (m : GaussianModel RichIndex)

/-- Class of subspaces generated by filtration steps of inputs supported on I. -/
abbrev supportSubspaceClass (I : Finset RichIndex) ι [Fintype ι] : Set (m.M.Sub ι) :=
  {S | SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.ShiftedLatticeFiltration m.F I) ι S}
abbrev top I := m.F (.F (coordPartition I))

variable {I I' : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex}
theorem realization_steps_in_support_class (hx : x.ShiftedLatticeFiltration) (h : x.IsSupportedFiltration I) : StepsInClass (m.supportSubspaceClass I) (m.F x) :=
  fun a ↦ .gen ⟨x, a, hx, h, rfl⟩
theorem top_filt_steps_in_support_class (I : Finset RichIndex) : StepsInClass (m.supportSubspaceClass I) (m.top I) :=
  m.realization_steps_in_support_class (IndexedPartitionFiltration.isNonnegSupported_stepFiltration le_rfl) (IndexedPartitionFiltration.isSupported_stepFiltration le_rfl)
theorem top_filt_mean_zero I : (m.top I).slopeMoment = 0 :=
  ((HasGaussianPairLaw.gaussianPairLaw_summary m.mass isAdmissibleClass_nonnegSupport m.normal).2.1 _ (IndexedPartitionFiltration.isNonnegSupported_stepFiltration le_rfl)).1
theorem top_filt_measure_singleton_zero (hI : I.Nonempty) (a : ℝ) : (m.top I).slopeMeasure {a} = 0 :=
  m.rep.realization_measure_singleton_zero isAdmissibleClass_nonnegSupport m.gaussianModel_isGaussianDegreeSystem (IndexedPartitionFiltration.isNonnegSupported_stepFiltration le_rfl) (fun h ↦ by
    obtain ⟨n, hn⟩ := hI
    have e := congrFun h 1
    norm_num [IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.F] at e
    let ω : ConfigSpace RichIndex := fun k ↦ ⟨0, Nat.zero_lt_of_lt (AlphabetFamily.two_le k)⟩
    have := AlphabetFamily.two_le n
    have := congrArg Fin.val (HasSpliceSupportBounds.coordPartition_iff.1 (e.ge trivial : coordPartition I ω (Function.update ω n ⟨1, this⟩)) n hn)
    simp [ω] at this
    omega) a
theorem realization_lift_zero_eq_smul_top I (ϱ : ℝ≥0) : m.F (IndexedPartitionFiltration.inducedConstruction.lift ϱ I) = ϱ • m.top I := by
  rw [m.gaussianModel_lift_eq_convolve isAdmissibleClass_nonnegSupport.zero IndexedPartitionFiltration.isSupported_zeroFiltration ϱ,
    (HasGaussianPairLaw.gaussianPairLaw_summary m.mass isAdmissibleClass_nonnegSupport m.normal).1, box_zero_right]
theorem box_top_lift_eq_lift_add (h : x.IsSupportedFiltration I) {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) (hc : (x.lift ϱ I).ShiftedLatticeFiltration) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.lift_lift_eq_add ϱ τ]
  exact (m.gaussianModel_lift_eq_convolve hc (h.lift hShiftNonneg) τ).symm

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → IndexedPartitionFiltration RichIndex) (β : κ → ℝ)

/-- Integer matrix degree of convolutions of independently lifted left and right families. -/
def biLiftDegree I I' ϱ shiftLevelAlt :=
  matrixFiltrationDegree v (fun i ↦ m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift shiftLevelAlt I')) β

variable {v y y'} (statusFlagWeight : HasStdBasisCols v) (hd : Disjoint I I') (hy : ∀ i, (y i).IsSupportedFiltration I) (hy' : ∀ i, (y' i).IsSupportedFiltration I')
  {cutoffThreshold} (h₀ : 0 ≤ cutoffThreshold) (ch : ∀ ϱ ≥ cutoffThreshold, ∀ i, ((y i).lift ϱ I).ShiftedLatticeFiltration) (ch' : ∀ ϱ ≥ cutoffThreshold, ∀ i, ((y' i).lift ϱ I').ShiftedLatticeFiltration)
include hd hy hy' h₀ ch ch'

include statusFlagWeight
open SubspaceSystem in
theorem biLiftDegree_antitone_left {ϱ σ shiftLevelAlt : ℝ} (hShiftNonneg : cutoffThreshold ≤ ϱ) (hσ : ϱ ≤ σ) (hShiftNonnegAlt : cutoffThreshold ≤ shiftLevelAlt) :
    m.biLiftDegree v y y' β I I' σ shiftLevelAlt ≤ m.biLiftDegree v y y' β I I' ϱ shiftLevelAlt := by
  obtain ⟨τ, rfl⟩ : ∃ τ : ℝ≥0, σ = ϱ + τ := ⟨(σ - ϱ).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hσ), add_sub_cancel]⟩
  have add (τ : ℝ≥0) : m.biLiftDegree v y y' β I I' (ϱ + τ) shiftLevelAlt = matrixFiltrationDegree v (fun i ↦ τ • m.top I ⊞₂ (m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift shiftLevelAlt I'))) β :=
    congrArg (fun z ↦ matrixFiltrationDegree v z β) (funext fun i ↦ by
      rw [← m.box_top_lift_eq_lift_add (hy i) (h₀.trans hShiftNonneg) (ch ϱ hShiftNonneg i) τ]
      exact Indep.box_assoc_of_split_along (fun S hS T hT ↦ m.prod I I' hd S T hS hT) (isClosedFamily_generatedSubspaces _) (isClosedFamily_generatedSubspaces _)
        ((m.top_filt_steps_in_support_class I).smul (isClosedFamily_generatedSubspaces _) τ) (m.realization_steps_in_support_class (ch ϱ hShiftNonneg i) ((hy i).lift (h₀.trans hShiftNonneg)))
        (m.realization_steps_in_support_class (ch' shiftLevelAlt hShiftNonnegAlt i) ((hy' i).lift (h₀.trans hShiftNonnegAlt))))
  exact (add τ).trans_le ((degree_smul_convolve_antitone m.mass statusFlagWeight (m.top_filt_mean_zero I) _ β (zero_le : 0 ≤ τ)).trans_eq (by simpa using (add 0).symm))

theorem lift_limit_le_biLiftDegree {L} (lim : Tendsto (fun ϱ ↦ m.biLiftDegree v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ shiftLevelAlt}
    (hShiftNonneg : cutoffThreshold ≤ ϱ) (hShiftNonnegAlt : cutoffThreshold ≤ shiftLevelAlt) : L ≤ m.biLiftDegree v y y' β I I' ϱ shiftLevelAlt := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop shiftLevelAlt] with s h₁ h₂
  exact (biLiftDegree_antitone_left m β statusFlagWeight hd hy hy' h₀ ch ch' hShiftNonneg h₁ (hShiftNonnegAlt.trans h₂)).trans (by simpa only [biLiftDegree, cone_box_comm] using biLiftDegree_antitone_left m β statusFlagWeight hd.symm hy' hy h₀ ch' ch hShiftNonnegAlt h₂ hShiftNonneg)

theorem approx_box_degree_mem_Icc {L : ℝ} (lim : Tendsto (fun ϱ ↦ m.biLiftDegree v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (hShiftNonneg : cutoffThreshold ≤ ϱ) {η} (B : IndependentSplitApprox (m.supportSubspaceClass I) (m.supportSubspaceClass I') (m.top I) (m.top I') ϱ η) :
    matrixFiltrationDegree v (fun i ↦ B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.biLiftDegree v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have hLeftStepsInClass := fun i ↦ m.realization_steps_in_support_class (ch ϱ hShiftNonneg i) ((hy i).lift ϱ.2)
  have hRightStepsInClass := fun i ↦ m.realization_steps_in_support_class (ch' ϱ hShiftNonneg i) ((hy' i).lift ϱ.2)
  have up : ∀ τ : ℝ≥0, cutoffThreshold ≤ ϱ + τ := fun τ ↦ le_add_of_le_of_nonneg hShiftNonneg τ.2
  refine ⟨B.lower statusFlagWeight _ _ β hLeftStepsInClass hRightStepsInClass (fun σ i ↦ ?_) L (fun τ σ ↦ ?_), B.upper statusFlagWeight _ _ β hLeftStepsInClass hRightStepsInClass⟩
  · convert m.realization_steps_in_support_class (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ))) using 1
    exact m.box_top_lift_eq_lift_add (hy' i) ϱ.2 (ch' ϱ hShiftNonneg i) σ
  · convert lift_limit_le_biLiftDegree m β statusFlagWeight hd hy hy' h₀ ch ch' lim (up τ) (up σ) using 1
    exact congrArg (fun z ↦ matrixFiltrationDegree v z β) (funext fun i ↦ congrArg₂ box
      (m.box_top_lift_eq_lift_add (hy i) ϱ.2 (ch ϱ hShiftNonneg i) τ) (m.box_top_lift_eq_lift_add (hy' i) ϱ.2 (ch' ϱ hShiftNonneg i) σ))
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : IndependentSplitApprox (m.supportSubspaceClass I) (m.supportSubspaceClass I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : IndexedPartitionFiltration RichIndex) :=
  if x = .inducedConstruction then 0 else if x.IsSupportedFiltration I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

open Classical in
theorem dist_scaled_round_truncate_le (x : IndexedPartitionFiltration RichIndex) :
    dist (approx B x) (B.G (m.F ((if x.IsSupportedFiltration I then x else .inducedConstruction).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.IsSupportedFiltration I then .inducedConstruction else x).lift ϱ I'))) ≤ 2 * η := by
  have width_pos := dist_nonneg.trans B.small
  unfold approx
  by_cases h0 : x = .inducedConstruction
  ·
    subst h0
    simp only [ite_self, m.realization_lift_zero_eq_smul_top]
    have := dist_box_le_sum_dist (0 : B.N.F) 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [box_zero_right, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    exact this.trans ((add_le_add B.small B.right_norm_le).trans_eq (two_mul η).symm)
  · by_cases h : x.IsSupportedFiltration I
    · simp only [h0, h, ite_false, ite_true, m.realization_lift_zero_eq_smul_top, dist_left_box_eq_radial_norm]
      linarith [B.right_norm_le]
    · simp only [h0, h, ite_false, m.realization_lift_zero_eq_smul_top, cone_box_comm (B.G _), dist_left_box_eq_radial_norm]
      linarith [B.small]

open Fintype IndexedPartitionFiltration Finset in
/-- Evaluates the lift limit J as the limit of integer matrix valuations along independent split approximations. -/
theorem HasLiftLimit.tendsto_approx_val_lift_limit {J : FiltrationFunctional RichIndex} (shift_scale_tendsto_atTop : m.HasLiftLimit J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, IndependentSplitApprox (m.supportSubspaceClass I) (m.supportSubspaceClass I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput RichIndex ρ κ)
    (hs : s.IsAdmissibleInput fun x ↦ x.IsSupportedFiltration I ∨ x.IsSupportedFiltration I') :
    Tendsto (fun n ↦ integralDegreeFunctional (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨hx, statusFlagWeight⟩ := hs
  let y := fun i ↦ if (s.x i).IsSupportedFiltration I then s.x i else .inducedConstruction
  let y' := fun i ↦ if (s.x i).IsSupportedFiltration I then .inducedConstruction else s.x i
  have hy : ∀ i, (y i).IsSupportedFiltration I := fun i ↦ by
    dsimp only [y]; split_ifs with h; exacts [h, isSupported_zeroFiltration]
  have hy' : ∀ i, (y' i).IsSupportedFiltration I' := fun i ↦ by
    dsimp only [y']; split_ifs with h; exacts [isSupported_zeroFiltration, (hx i).resolve_left h]
  have hsum : ∀ i, (y i).add (y' i) = s.x i := fun i ↦ by
    dsimp only [y, y']; split_ifs <;> simp [add_zeroFiltration_right, add_comm' inducedConstruction]
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_all.2 fun i ↦ (hy i).eventually_nonneg_lift).and
    ((eventually_all.2 fun i ↦ (hy' i).eventually_nonneg_lift).and (eventually_ge_atTop 0)))
  have h₀ := (ha a le_rfl).2.2
  have ch := fun ϱ h ↦ (ha ϱ h).1
  have ch' := fun ϱ h ↦ (ha ϱ h).2.1
  have lim : Tendsto (fun ϱ ↦ m.biLiftDegree s.v y y' s.β I I' ϱ ϱ) atTop (𝓝 (J s)) := by
    refine (shift_scale_tendsto_atTop s (I ∪ I') ⟨fun i ↦ (hx i).elim (⟨I, ·⟩) (⟨I', ·⟩), statusFlagWeight⟩ fun i ↦ (hx i).elim
      (·.isSupported_subset_mono subset_union_left) (·.isSupported_subset_mono subset_union_right)).congr' ?_
    filter_upwards [eventually_ge_atTop a] with ϱ hϱ
    rw [biLiftDegree, integralDegreeFunctional_eq_degree]
    refine congrArg (fun z ↦ matrixFiltrationDegree s.v z s.β) (funext fun i ↦ ?_)
    rw [← m.add I I' _ _ (ch ϱ hϱ i) (ch' ϱ hϱ i) ((hy i).lift (h₀.trans hϱ)) ((hy' i).lift (h₀.trans hϱ)) hd, ← add_lift_distrib_disjoint (hy i) (hy' i) hd (h₀.trans hϱ), hsum]
    rfl
  have e := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * card ρ + 2 * card κ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub e)
    (by simpa only [mul_zero, add_zero, Function.comp_def] using (lim.comp tendsto_natCast_atTop_atTop).add e) ?_ ?_ <;>
  · filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
    have b := approx_box_degree_mem_Icc m s.β statusFlagWeight hd hy hy' h₀ ch ch' lim (by simpa using Nat.ceil_le.1 hn) (B n)
    have c := abs_le.1 ((abs_sub_matrixFiltrationDegree_le (B n).mass statusFlagWeight _ _ s.β).trans (sum_le_sum fun i (_ : i ∈ univ) ↦ dist_scaled_round_truncate_le (B n) (s.x i)))
    rw [integralDegreeFunctional_eq_degree]
    simp only [sum_const, card_univ, nsmul_eq_mul, NNReal.coe_natCast] at b c
    linarith [b.1, b.2, c.1, c.2]

end GaussianModel
universe u
open SubspaceSystem SubspaceSystem.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

open SubspaceTerm in
private theorem SubspaceTerm.exists_term_comp_relabel (f : A → B) (w : SubspaceTerm R A ι) :
    ∃ w' : SubspaceTerm R B ι, ∀ (M : SubspaceSystem.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a ↦ U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ ↦ rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ ↦ rfl⟩
  | inf _ _ h h' => exact ⟨.inf h.choose h'.choose, fun M U ↦ by simp only [eval, h.choose_spec, h'.choose_spec]⟩
  | sup _ _ h h' => exact ⟨.sup h.choose h'.choose, fun M U ↦ by simp only [eval, h.choose_spec, h'.choose_spec]⟩
  | map t _ h => exact ⟨.map t h.choose, fun M U ↦ by simp only [eval, h.choose_spec]⟩
  | comap t _ h => exact ⟨.comap t h.choose, fun M U ↦ by simp only [eval, h.choose_spec]⟩

theorem SubspaceTerm.eventually_term_eval_mem_class {I} {l : Filter I} {M : I → SubspaceSystem.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubspaceSystem.ClosedSubspaceSystem (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : SubspaceTerm R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i ↦ (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi ↦ (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi ↦ (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi ↦ (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi ↦ (c i).comap t _ hi

open RankedSubspaceSystem SubspaceTerm in
/-- Transfers independence of subspace classes along a rank-convergent family of ranked subspace systems. -/
theorem RankedSubspaceSystem.indep_of_tendsto_term_ranks {I} {l : Filter I} [l.NeBot] {M : I → RankedSubspaceSystem.{u} R} {N : RankedSubspaceSystem.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : SubspaceTerm R A ι), Tendsto (fun i ↦ subspaceRank (M := M i) (w.eval (U i))) l
      (𝓝 (subspaceRank (M := N) (w.eval V))))
    {𝒱 rightSubspaceClass : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, SubspaceSystem.ClosedSubspaceSystem (𝒱 i)) (c' : ∀ i, SubspaceSystem.ClosedSubspaceSystem (rightSubspaceClass i))
    (h : ∀ i, (M i).Indep (𝒱 i) (rightSubspaceClass i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ rightSubspaceClass i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : IsGeneratedSubspace (Set.range fun a : Subtype p ↦ V a) ι S) (hT : IsGeneratedSubspace (Set.range fun a : Subtype p' ↦ V a) κ T) :
    subspaceRank (M := N) (S.subspaceTensorBox T) = subspaceRank S * subspaceRank T := by
  obtain ⟨w, rfl⟩ := (isGeneratedSubspace_iff_exists_term _ S).1 hS
  obtain ⟨w', rfl⟩ := (isGeneratedSubspace_iff_exists_term _ T).1 hT
  obtain ⟨v, statusFlagWeight⟩ := exists_term_comp_relabel Subtype.val w
  obtain ⟨v', hv'⟩ := exists_term_comp_relabel Subtype.val w'
  obtain ⟨q, hq⟩ := exists_term_tensor_subspace.{u} v v'
  have e := eventually_term_eval_mem_class c (U := fun i (a : Subtype p) ↦ U i a) (fun a ↦ hp a a.2) w
  have e' := eventually_term_eval_mem_class c' (U := fun i (a : Subtype p') ↦ U i a) (fun a ↦ hp' a a.2) w'
  have := tendsto_nhds_unique ((lim q).congr' ((e.and e').mono fun i hi ↦ by rw [hq, statusFlagWeight, hv']; exact h i _ hi.1 _ hi.2)) ((lim v).mul (lim v'))
  rwa [hq, statusFlagWeight, hv'] at this

namespace GaussianModel
variable {m : GaussianModel RichIndex} {J : FiltrationFunctional RichIndex} {Δ : ℕ → FiltrationFunctional RichIndex} (shift_scale_tendsto_atTop : m.HasLiftLimit J) (h : IsGaussianDegreeSystem IndexedPartitionFiltration.HasFiniteFiltrationSupport J Δ)
  {M : RankedSubspaceSystem.{0} ℚ} {F : IndexedPartitionFiltration RichIndex → M.F} (r : IsDegreeRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport J M F)
include shift_scale_tendsto_atTop h r

open Finset IndexedPartitionFiltration SubspaceSystem in
/-- Establishes the disjoint-support independence axiom for the lift-limit realization. -/
theorem HasLiftLimit.lift_limit_has_indep_prod : HasIndependentSupports HasFiniteFiltrationSupport F := by
  intro J J' hJ ι κ _ _ S T hS hT
  obtain ⟨a, ha⟩ : ∃ a : RichIndex, a ∉ J ∪ J' := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  obtain ⟨b, hb⟩ : ∃ b : RichIndex, b ∉ insert a (J ∪ J') := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  have hd : Disjoint (insert a J) (insert b J') := by simp_all [eq_comm]
  set I := insert a J
  set I' := insert b J'
  have B : ∀ n : ℕ, IndependentSplitApprox (m.supportSubspaceClass I) (m.supportSubspaceClass I') (m.top I) (m.top I') n (1 / (n + 1)) := fun n ↦
    Classical.choice <| exists_independent_split_approx m.mass (m.prod.indep_generated_of_disjoint_supports hd) (isClosedFamily_generatedSubspaces _) (isClosedFamily_generatedSubspaces _)
      (m.top_filt_steps_in_support_class I) (m.top_filt_steps_in_support_class I') (m.top_filt_mean_zero I) (m.top_filt_mean_zero I') (m.top_filt_measure_singleton_zero (insert_nonempty a J)) (m.top_filt_measure_singleton_zero (insert_nonempty b J')) n
      (by positivity)
  refine indep_of_tendsto_term_ranks (p := fun a ↦ a.1.1.IsSupportedFiltration I) (p' := fun a ↦ a.1.1.IsSupportedFiltration I')
    (fun w ↦ r.tendsto_term_eval_rank isAdmissibleClass_finiteSupport h atTop (fun x ↦ x.IsSupportedFiltration I ∨ x.IsSupportedFiltration I')
      (fun x hx ↦ hx.elim (⟨I, ·⟩) (⟨I', ·⟩)) (.inl isSupported_zeroFiltration)
      (fun n ↦ (B n).N) (fun n ↦ (B n).mass) (fun n ↦ approx (B n)) (fun n ↦ by simp [approx])
      (fun s hs ↦ shift_scale_tendsto_atTop.tendsto_approx_val_lift_limit hd B s hs) w)
    (fun n ↦ (B n).closed) (fun n ↦ (B n).closed') (fun n ↦ (B n).indep) ?_ ?_ (hS.mono ?_) (hT.mono ?_)
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.IsSupportedFiltration I)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.eventually_nonneg_lift] with n hn
    show (approx (B n) x).step b ∈ _
    unfold approx
    split_ifs
    exacts [StepsInClass.inducedConstruction (B n).closed b, (B n).steps _ (m.realization_steps_in_support_class (by simpa using hn) (hx.lift (n : ℝ≥0).2)) b]
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.IsSupportedFiltration I')
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.eventually_nonneg_lift] with n hn
    show (approx (B n) x).step b ∈ _
    unfold approx
    split_ifs with h0 h1
    exacts [StepsInClass.inducedConstruction (B n).closed' b, absurd (h1.eq_zero_of_disjoint_supports hx hd) h0, (B n).steps' _ (m.realization_steps_in_support_class (by simpa using hn) (hx.lift (n : ℝ≥0).2)) b]
  all_goals rintro _ ⟨x, t, -, hx, rfl⟩
  exacts [.gen ⟨⟨(⟨x, .inl (hx.isSupported_subset_mono (subset_insert a J))⟩, t), hx.isSupported_subset_mono (subset_insert a J)⟩, rfl⟩, .gen ⟨⟨(⟨x, .inr (hx.isSupported_subset_mono (subset_insert b J'))⟩, t), hx.isSupported_subset_mono (subset_insert b J')⟩, rfl⟩]

end GaussianModel

/-- Constructs a LiftedShuktaModel from any general pre-Shukta model. -/
theorem GaussianModel.nonempty_lifted_shukta_model (m : GaussianModel RichIndex) : Nonempty LiftedShuktaModel :=
  let ⟨J, Δ, shift_scale_tendsto_atTop, h⟩ := m.exists_lift_limit_val_model
  let ⟨M, F, r, gen⟩ := h.scalar_extension_comparison isAdmissibleClass_finiteSupport
  ⟨⟨J, Δ, M, F, h, r, gen, shift_scale_tendsto_atTop.lift_limit_has_indep_prod h r, shift_scale_tendsto_atTop.add h r, shift_scale_tendsto_atTop.lift h r, shift_scale_tendsto_atTop.common_lift_preserves_distance h r⟩⟩
open BoundedContinuousFunction
namespace CentralLimitGaussian

section LevyContinuity
variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : ℕ → Measure E} {limitMeasure : Measure E}
  [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure limitMeasure] {f : E → ℝ}

/-- Lévy continuity via dual characteristic functions plus a uniform L² bound gives convergence of integrals of continuous functions. -/
theorem tendsto_integral_of_charFunDual
    (h : ∀ L : StrongDual ℝ E, Tendsto (fun i ↦ charFunDual (ν i) L) atTop (𝓝 (charFunDual limitMeasure L)))
    (hf : Continuous f) (h2 : ∀ i, MemLp f 2 (ν i)) (hLimitMemL2 : MemLp f 2 limitMeasure) {B : ℝ}
    (hB : ∀ i, ∫ z, f z ^ 2 ∂ν i ≤ B) : Tendsto (fun i ↦ ∫ z, f z ∂ν i) atTop (𝓝 (∫ z, f z ∂limitMeasure)) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have h0 : 0 ≤ ∫ z, f z ^ 2 ∂limitMeasure := by positivity
  obtain ⟨c, hc, hcK⟩ := exists_pos_mul_lt (by positivity : 0 < ε / 3) (|B| + ∫ z, f z ^ 2 ∂limitMeasure)
  have hR := inv_pos.2 hc
  let g : E →ᵇ ℝ := .ofNormedAddCommGroup (fun z ↦ max (-c⁻¹) (min c⁻¹ (f z))) (by fun_prop) _
    fun z ↦ abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have key (ρ : Measure E) [IsProbabilityMeasure ρ] (h2 : MemLp f 2 ρ) (hρ : ∫ z, f z ^ 2 ∂ρ ≤ |B| + ∫ z, f z ^ 2 ∂limitMeasure) :
      |∫ z, f z ∂ρ - ∫ z, g z ∂ρ| < ε / 3 := by
    have hi := h2.integrable one_le_two
    rw [← integral_sub hi (g.integrable ρ)]
    refine (abs_integral_le_integral_abs.trans <| integral_mono (hi.sub (g.integrable ρ)).abs (h2.integrable_sq.mul_const c) fun z ↦ ?_).trans_lt ?_
    · show |f z - max _ _| ≤ f z ^ 2 * c
      rw [← div_inv_eq_mul, abs_sub_le_iff, le_div_iff₀ hR, le_div_iff₀ hR]
      constructor <;> rcases le_total (f z) c⁻¹ with h | h <;> rcases le_total (-c⁻¹) (f z) with h' | h' <;> simp [h, h', hR.le] <;> nlinarith
    · rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_right hρ hc.le).trans_lt hcK
  have hw : Tendsto (fun i ↦ ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂limitMeasure)) := by
    let e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (toEuclidean : E ≃L[ℝ] _)
    have key := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (ProbabilityMeasure.tendsto_of_tendsto_charFun
      (μ := fun i ↦ ProbabilityMeasure.map ⟨ν i, inferInstance⟩ e) (μ₀ := ProbabilityMeasure.map ⟨limitMeasure, inferInstance⟩ e)
      fun t ↦ by simpa [ProbabilityMeasure.map, charFun_eq_charFunDual_toDualMap, charFunDual_map] using h _) (g.compContinuous ⟨_, toEuclidean.symm.continuous⟩)
    simp only [ProbabilityMeasure.map, ProbabilityMeasure.coe_mk] at key
    rw [integral_map (by fun_prop) (by fun_prop), funext fun i ↦ integral_map (by fun_prop) (by fun_prop)] at key
    simpa [e, compContinuous_apply] using key
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hw (ε / 3) (by positivity)
  refine ⟨N, fun i hi ↦ ?_⟩
  have h1 := abs_lt.1 (key (ν i) (h2 i) (by linarith [hB i, le_abs_self B]))
  have h3 := abs_lt.1 (key limitMeasure hLimitMemL2 (by linarith [abs_nonneg B]))
  have h4 := hN i hi
  rw [Real.dist_eq, abs_lt] at h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

end LevyContinuity
open Complex Asymptotics ProbabilityTheory

theorem norm_prod_sub_prod_le_sum_norm_sub {ι} s {a b : ι → ℂ} (ha : ∀ c, ‖a c‖ ≤ 1)
    (hb : ∀ c, ‖b c‖ ≤ 1) : ‖∏ c ∈ s, a c - ∏ c ∈ s, b c‖ ≤ ∑ c ∈ s, ‖a c - b c‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, show a i * ∏ c ∈ s, a c - b i * ∏ c ∈ s, b c =
      (a i - b i) * ∏ c ∈ s, a c + b i * (∏ c ∈ s, a c - ∏ c ∈ s, b c) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ ha c)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans ih

theorem cexp_quad_sub_taylor_isLittleO (v : ℝ) :
    (fun t : ℝ ↦ cexp (-(v * t ^ 2 / 2)) - (1 - v * t ^ 2 / 2)) =o[𝓝 0] fun t ↦ t ^ 2 := by
  have hg := (by fun_prop : Continuous fun t : ℝ ↦ (-(v * t ^ 2 / 2) : ℂ)).tendsto' 0 0 (by simp)
  have hO : (fun t : ℝ ↦ (-(v * t ^ 2 / 2) : ℂ)) =O[𝓝 0] fun t : ℝ ↦ t ^ 2 :=
    .of_bound (|v| / 2) (.of_forall fun t ↦ le_of_eq (by simp [sq_abs]; ring))
  refine (((exp_sub_sum_range_succ_isLittleO_pow 1).comp_tendsto hg).trans_isBigO
    (by simpa [Function.comp_def] using hO)).congr_left fun t ↦ ?_
  simp [Finset.sum_range_succ]; ring

/-- Second-order expansion of the characteristic function of a centered L² probability measure. -/
theorem charFun_sub_gaussian_isLittleO (ν : Measure ℝ) [IsProbabilityMeasure ν] (h2 : MemLp id 2 ν)
    (h0 : ∫ x, x ∂ν = 0) :
    (fun t : ℝ ↦ charFun ν t - cexp (-((∫ x, x ^ 2 ∂ν : ℝ) * t ^ 2 / 2))) =o[𝓝 0] fun t ↦ t ^ 2 := by
  have key : ∀ t : ℝ, taylorWithinEval (charFun ν) 2 Set.univ 0 t
      = 1 - (∫ x, x ^ 2 ∂ν : ℝ) * t ^ 2 / 2 := fun t ↦ by
    rw [taylorWithinEval_charFun_zero h2 t]
    simp [Finset.sum_range_succ, h0]
    ring_nf; rw [I_sq]; ring
  have ht := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun h2)
  simp_rw [key, sub_zero] at ht
  exact (ht.sub (cexp_quad_sub_taylor_isLittleO _)).congr_left fun t ↦ by ring

/-- Factors any positive semidefinite binary quadratic form into Cholesky parameters (p, q, r). -/
theorem exists_cholesky_factor_2d {a b c} (h : ∀ s t : ℝ, 0 ≤ s ^ 2 * a + 2 * s * t * b + t ^ 2 * c) :
    ∃ p q r : ℝ, p ^ 2 = a ∧ p * q = b ∧ q ^ 2 + r ^ 2 = c :=
  have hc : 0 ≤ c := by simpa using h 0 1
  ⟨_, _, _, GaussianLawContinuity.cholesky_pair_params (by simpa using h 1 0) hc
    (by nlinarith [h (-b) a, h (-(c + 1)) b, mul_nonneg hc (sq_nonneg (b ^ 2 - a * c))])⟩

theorem strongDual_prod_apply (L : StrongDual ℝ (ℝ × ℝ)) z : L z = L (1, 0) * z.1 + L (0, 1) * z.2 := by
  conv_lhs => rw [show z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

variable {μ : Measure (ℝ × ℝ)}

theorem integral_linear_comb_sq_prod (h2 : MemLp id 2 μ) (s t : ℝ) :
    ∫ z, (s * z.1 + t * z.2) ^ 2 ∂μ =
      s ^ 2 * ∫ z, z.1 ^ 2 ∂μ + 2 * s * t * ∫ z, z.1 * z.2 ∂μ + t ^ 2 * ∫ z, z.2 ^ 2 ∂μ := by
  have h1 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ := h2.fst.integrable_sq
  have h3 : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ := h2.fst.integrable_mul h2.snd
  have h4 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ := h2.snd.integrable_sq
  rw [show (fun z : ℝ × ℝ ↦ (s * z.1 + t * z.2) ^ 2) = fun z ↦ (s ^ 2 * z.1 ^ 2 + 2 * s * t * (z.1 * z.2)) + t ^ 2 * z.2 ^ 2 from
      funext fun z ↦ by ring, integral_add ?_ (h4.const_mul _), integral_add (h1.const_mul _) (h3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  exact (h1.const_mul _).add (h3.const_mul _)

theorem memLp_of_linear_growth [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hC : ∀ z, |f z| ≤ C * (1 + ‖z‖)) : MemLp f 2 μ := by
  have hg : MemLp (fun z : ℝ × ℝ ↦ 1 + ‖z‖) 2 μ := (memLp_const (1 : ℝ)).add h2.norm
  exact hg.of_le_mul hf.aestronglyMeasurable (.of_forall fun z ↦ (hC z).trans_eq (by rw [Real.norm_of_nonneg (by positivity)]))

theorem integral_sq_le_of_linear_growth [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hC : ∀ z, |f z| ≤ C * (1 + ‖z‖)) :
    ∫ z, f z ^ 2 ∂μ ≤ 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
  have h1 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ := h2.fst.integrable_sq
  have h3 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ := h2.snd.integrable_sq
  have h4 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) μ := h1.add h3
  calc ∫ z, f z ^ 2 ∂μ ≤ ∫ z, 2 * C ^ 2 * (1 + (z.1 ^ 2 + z.2 ^ 2)) ∂μ :=
        integral_mono (memLp_of_linear_growth h2 hf hC).integrable_sq
          (((integrable_const (1 : ℝ)).add h4).const_mul _) fun z ↦ by
        have hn : ‖z‖ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          rcases max_choice |z.1| |z.2| with hh | hh <;> rw [hh, sq_abs] <;> nlinarith
        have hf2 := mul_self_le_mul_self (abs_nonneg (f z)) (hC z)
        rw [abs_mul_abs_self] at hf2
        nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (1 - ‖z‖)), mul_le_mul_of_nonneg_left hn (sq_nonneg C)]
    _ = _ := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) h4, integral_add h1 h3]
        simp

variable (p q r : ℝ)

open ContinuousLinearMap in
def upperTriangularBound :=
  (p • fst ℝ ℝ ℝ).prod (q • fst ℝ ℝ ℝ + r •
      snd ℝ ℝ ℝ)

theorem choleskyMap_apply z : upperTriangularBound p q r z = (p * z.1, q * z.1 + r * z.2) := by
  simp [upperTriangularBound]

def bivariateGaussianLaw := ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (upperTriangularBound p q r)

instance instIsGaussianProdRealBivariateGaussianLaw : IsGaussian (bivariateGaussianLaw p q r) := by
  unfold bivariateGaussianLaw; infer_instance

theorem integral_bivariateGaussianLaw {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂bivariateGaussianLaw p q r =
      ∫ z, f (p * z.1, q * z.1 + r * z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [bivariateGaussianLaw, integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp only [choleskyMap_apply]

theorem charFunDual_gaussianReal_std (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = cexp (-((L 1 ^ 2 : ℝ) / 2)) := by
  rw [charFunDual_apply, show (fun v : ℝ ↦ cexp (L v * I)) = fun v : ℝ ↦ cexp (((L 1 : ℝ) : ℂ) * (v : ℂ) * I) from
    funext fun v ↦ by rw [show L v = L 1 * v by simpa [mul_comm] using L.map_smul v 1]; push_cast; rfl,
    ← charFun_apply_real, charFun_gaussianReal]
  congr 1
  push_cast
  ring

theorem charFunDual_bivariateGaussian (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (bivariateGaussianLaw p q r) L =
      cexp (-(((L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 : ℝ) / 2)) := by
  rw [bivariateGaussianLaw, charFunDual_map, charFunDual_prod, charFunDual_gaussianReal_std,
    charFunDual_gaussianReal_std, ← exp_add]
  simp [choleskyMap_apply, strongDual_prod_apply L (p, q), strongDual_prod_apply L (0, r)]
  ring

end CentralLimitGaussian
open Complex Asymptotics ProbabilityTheory CompleteCAT0Space

def WeightedCopyScheme.HasApproximateProjectivePair (W : ℕ → WeightedCopyScheme) := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def WeightedCopyScheme.slopeMeasure (W : WeightedCopyScheme) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s ↦ μ).map fun ω ↦ ∑ c : W.s, W.w c • ω c

section WeightedSumCLT
open CentralLimitGaussian
variable (W : WeightedCopyScheme) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem measurable_weighted_sum : Measurable fun ω : W.s → ℝ × ℝ ↦ ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem isProbabilityMeasure_weighted_sum : IsProbabilityMeasure (W.slopeMeasure μ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_weighted_sum W).aemeasurable).2 inferInstance

private theorem memLp_id_slope_measure (h2 : MemLp id 2 μ) : MemLp id 2 (W.slopeMeasure μ) := by
  rw [WeightedCopyScheme.slopeMeasure, memLp_map_measure_iff aestronglyMeasurable_id (measurable_weighted_sum W).aemeasurable]
  exact memLp_finsetSum _ fun c _ ↦
    (h2.comp_measurePreserving (measurePreserving_eval _ c)).const_smul (W.w c)

open Finset in
private theorem charFunDual_weighted_sum_eq_prod (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.slopeMeasure μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [charFunDual_apply, WeightedCopyScheme.slopeMeasure, integral_map (measurable_weighted_sum W).aemeasurable
    (by fun_prop : Continuous fun v ↦ exp (L v * I)).aestronglyMeasurable]
  simp_rw [map_sum, map_smul, ofReal_sum, sum_mul, exp_sum]
  rw [integral_fintype_prod_eq_prod
      (fun (c : W.s) z ↦ exp (((W.w c • L z : ℝ) : ℂ) * I)),
    ← prod_coe_sort W.s]
  refine prod_congr rfl fun c _ ↦ ?_
  rw [charFun_map_eq_charFunDual_smul, charFunDual_apply]
  rfl

private theorem integral_strongDual_eq_zero (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  rw [ContinuousLinearMap.integral_comp_id_comm (h2.integrable one_le_two) L, h0, map_zero]

private theorem integral_strongDual_sq_weighted_sum (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.slopeMeasure μ = ∫ z, L z ^ 2 ∂μ := by
  have hL := L.continuous.measurable
  have := isProbabilityMeasure_weighted_sum W (μ := μ)
  have hReindexedWeightCondition : ∫ z, z ∂W.slopeMeasure μ = 0 := by
    rw [WeightedCopyScheme.slopeMeasure, integral_map (f := fun z ↦ z) (measurable_weighted_sum W).aemeasurable aestronglyMeasurable_id,
      integral_finsetSum (f := fun (c : W.s) (ω : W.s → ℝ × ℝ) ↦ W.w c • ω c) _ fun c _ ↦
      ((h2.comp_measurePreserving (measurePreserving_eval _ c)).integrable one_le_two).smul (W.w c)]
    exact Finset.sum_eq_zero fun c _ ↦ by rw [integral_smul, integral_eval, h0, smul_zero]
  have hVarBound : Var[L; W.slopeMeasure μ] = Var[L; μ] := by
    rw [WeightedCopyScheme.slopeMeasure, variance_map hL.aemeasurable (measurable_weighted_sum W).aemeasurable, show (L ∘ fun ω : W.s → ℝ × ℝ ↦ ∑ c : W.s, W.w c • ω c) =
      ∑ c : W.s, fun ω ↦ W.w c * L (ω c) from funext fun ω ↦ by simp [Finset.sum_apply],
      variance_sum_pi fun c : W.s ↦ (show MemLp L 2 μ from h2.continuousLinearMap_comp L).const_mul (W.w c)]
    simp_rw [variance_const_mul, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort W.s (fun c ↦ W.w c ^ 2), W.sq, one_mul]
  rw [variance_of_integral_eq_zero hL.aemeasurable (integral_strongDual_eq_zero (memLp_id_slope_measure W h2) hReindexedWeightCondition L),
    variance_of_integral_eq_zero hL.aemeasurable (integral_strongDual_eq_zero h2 h0 L)] at hVarBound
  simpa using hVarBound

/-- Bivariate central limit theorem for vanishing-weight sums against linear-growth continuous test functions. -/
theorem WeightedCopyScheme.HasApproximateProjectivePair.tendsto_integral_weighted_sum_gaussian {W : ℕ → WeightedCopyScheme} (hW : WeightedCopyScheme.HasApproximateProjectivePair W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i ↦ ∫ z, f z ∂(W i).slopeMeasure μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hpq, hqr⟩ := exists_cholesky_factor_2d fun s t ↦ by
    rw [← integral_linear_comb_sq_prod h2 s t]
    exact integral_nonneg fun z ↦ sq_nonneg _
  refine ⟨p, q, r, hp, hpq, hqr, fun f C hf hC ↦ ?_⟩
  have := fun i ↦ isProbabilityMeasure_weighted_sum (W i) (μ := μ)
  rw [← CentralLimitGaussian.integral_bivariateGaussianLaw p q r hf]
  refine tendsto_integral_of_charFunDual (fun L ↦ ?_) hf (fun i ↦ memLp_of_linear_growth (memLp_id_slope_measure (W i) h2) hf hC)
    (memLp_of_linear_growth IsGaussian.memLp_two_id hf hC) (B := 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ))) fun i ↦ ?_
  · rw [charFunDual_bivariateGaussian, show (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 = ∫ z, L z ^ 2 ∂μ by
      rw [show (fun z ↦ L z ^ 2) = _ from funext fun z ↦ by rw [strongDual_prod_apply L z], integral_linear_comb_sq_prod h2, ← hp, ← hpq, ← hqr]
      ring]
    have hL := L.continuous.measurable.aemeasurable (μ := μ)
    have := (Measure.isProbabilityMeasure_map_iff hL).2 ‹_›
    simp_rw [charFunDual_weighted_sum_eq_prod]
    rw [← integral_map hL (continuous_pow 2).aestronglyMeasurable, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 ((charFun_sub_gaussian_isLittleO _
      ((memLp_map_measure_iff aestronglyMeasurable_id hL).2 (h2.continuousLinearMap_comp L))
        ((integral_map (f := fun x : ℝ ↦ x) hL aestronglyMeasurable_id).trans (integral_strongDual_eq_zero h2 h0 L))).def (half_pos hε))
    filter_upwards [hW (δ / 2) (half_pos hδ)] with i hi
    rw [dist_eq_norm, show cexp (-((∫ x, x ^ 2 ∂μ.map L : ℝ) / 2)) = ∏ c ∈ (W i).s, cexp (-((∫ x, x ^ 2 ∂μ.map L : ℝ) * (W i).w c ^ 2 / 2)) by
      rw [← exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, show ∑ c ∈ (W i).s, ((W i).w c : ℂ) ^ 2 = 1 by exact_mod_cast (W i).sq, mul_one]]
    refine (norm_prod_sub_prod_le_sum_norm_sub _ (fun c ↦ norm_charFun_le_one _) fun c ↦ by rw [norm_exp]; norm_num [← ofReal_pow]; positivity).trans_lt ?_
    calc _ ≤ ∑ c ∈ (W i).s, ε / 2 * (W i).w c ^ 2 := Finset.sum_le_sum fun c hc ↦
          (hb (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ((W i).pos c hc)]; linarith [hi c hc])).trans_eq
            (by rw [norm_pow, Real.norm_eq_abs, sq_abs])
      _ < ε := by rw [← Finset.mul_sum, (W i).sq]; linarith
  · have h1 := integral_strongDual_sq_weighted_sum (W i) h2 h0 (.fst ℝ ℝ ℝ)
    have h2' := integral_strongDual_sq_weighted_sum (W i) h2 h0 (.snd ℝ ℝ ℝ)
    simp at h1 h2'
    simpa [h1, h2'] using integral_sq_le_of_linear_growth (memLp_id_slope_measure (W i) h2) hf hC

end WeightedSumCLT

/-- Predicate that a valuation is invariant under replacing independent sums by replicated power inputs. -/
def IsPowerInvariant (f : FiltrationFunctional RichIndex) :=
  ∀ {m : ℕ} (c : ReplicationScheme m) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → IndexedPartitionFiltration RichIndex) (β : κ → ℝ), HasStdBasisCols v → (∀ i j, (x i j).IsSupportedFiltration (c.I j)) →
    f ⟨v, fun i ↦ c.pow (x i), β⟩ = f ⟨v, fun i ↦ IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)), β⟩

structure ShuktaConstructionData extends LiftedShuktaModel where
  normal : ∀ x x' : IndexedPartitionFiltration RichIndex, x.HasFiniteFiltrationSupport → x'.HasFiniteFiltrationSupport → ∃ p q r, ∀ a b,
    RankedSubspaceSystem.subspaceRank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTailProb p q r a b
  power_inv_global : IsPowerInvariant J
  power_inv_prime_delta : ∀ ℓ, ℓ.Prime → IsPowerInvariant (Δ ℓ)

namespace LiftedShuktaModel
variable (P : LiftedShuktaModel) (W : ℕ → WeightedCopyScheme) (𝒰 : Ultrafilter ℕ)
/-- Predicate that J and Δ are the ultrafilter limits of a lifted model along weight schemes W. -/
def IsGaussianLimit (J : FiltrationFunctional RichIndex) (Δ : ℕ → FiltrationFunctional RichIndex) :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput RichIndex ρ κ), s.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport →
    Tendsto (fun i ↦ P.J (s.mapFiltrations (W i).applyWeightedCopies)) 𝒰 (𝓝 (J s)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → Tendsto (fun i ↦ P.Δ ℓ (s.mapFiltrations (W i).applyWeightedCopies)) 𝒰 (𝓝 (Δ ℓ s))
end LiftedShuktaModel

namespace WeightedCopyScheme
variable (W : WeightedCopyScheme) {ρ κ ρ' κ' : Type}

theorem weight_scheme_preserves_fin_supp {x} (h : x.HasFiniteFiltrationSupport) : (W.applyWeightedCopies x).HasFiniteFiltrationSupport :=
  Exists.elim h fun _ hI ↦ ⟨_, W.isSupported_applyWeightedCopies hI⟩

theorem weight_scheme_matrix_input_valid [DecidableEq ρ] {s : FiltrationMatrixInput RichIndex ρ κ} (h : s.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport) :
    (s.mapFiltrations W.applyWeightedCopies).IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport :=
  ⟨fun i ↦ W.weight_scheme_preserves_fin_supp (h.1 i), h.2⟩

theorem weight_scheme_initialIndicator_comm (s : FiltrationMatrixInput RichIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : FiltrationMatrixInput RichIndex ρ' κ') :
    (s.initialIndicatorProfile u s').mapFiltrations W.applyWeightedCopies = (s.mapFiltrations W.applyWeightedCopies).initialIndicatorProfile u (s'.mapFiltrations W.applyWeightedCopies) := by
  unfold FiltrationMatrixInput.initialIndicatorProfile FiltrationMatrixInput.mapFiltrations
  congr 1
  funext i
  cases i <;> rfl

open FiltrationMatrixInput in
theorem weight_scheme_pair_input_comm x x' ϑ :
    (commonRefinement x x' ϑ).mapFiltrations W.applyWeightedCopies = commonRefinement (W.applyWeightedCopies x) (W.applyWeightedCopies x') ϑ := by
  unfold commonRefinement mapFiltrations
  congr 1
  funext b
  cases b <;> rfl

end WeightedCopyScheme

/-- Predicate that a valuation is the filter limit of another along a family of weight schemes. -/
structure IsWeightFilterLimit {I : Type*} (l : Filter I) (W : I → WeightedCopyScheme) (f f' : FiltrationFunctional RichIndex) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput RichIndex ρ κ), s.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport →
    Tendsto (fun i ↦ f (s.mapFiltrations (W i).applyWeightedCopies)) l (𝓝 (f' s))

namespace IsWeightFilterLimit
variable {I} {l : Filter I} [l.NeBot] {W : I → WeightedCopyScheme} {f f' : FiltrationFunctional RichIndex} (lim : IsWeightFilterLimit l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : FiltrationMatrixInput RichIndex ρ κ} {s' : FiltrationMatrixInput RichIndex ρ' κ'} (hs : s.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport) (hs' : s'.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport)
    (h : ∀ i, f (s.mapFiltrations (W i).applyWeightedCopies) = f (s'.mapFiltrations (W i).applyWeightedCopies)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

open IndexedPartitionFiltration WeightedCopyScheme in
theorem degree_bounds_at_two_thousand (h : UniformDegreeEstimates HasFiniteFiltrationSupport f) : UniformDegreeEstimates HasFiniteFiltrationSupport f' where
  add s s' hs hs' := tendsto_nhds_unique (lim.tendsto _ (hs.joinVal hs')) (((lim.tendsto s hs).add (lim.tendsto s' hs')).congr fun i ↦
    (h.add _ _ ((W i).weight_scheme_matrix_input_valid hs) ((W i).weight_scheme_matrix_input_valid hs')).symm.trans (congrArg f ((W i).weight_scheme_initialIndicator_comm s 0 s')).symm)
  diag x β hx := tendsto_nhds_unique (lim.tendsto _ (FiltrationMatrixInput.diag_input_valid hx β)) (tendsto_const_nhds.congr fun i ↦
    (h.diag (fun j ↦ (W i).applyWeightedCopies (x j)) β fun j ↦ (W i).weight_scheme_preserves_fin_supp (hx j)).symm)
  mono s s' p p' q hs hs' hpp hp'p statusFlagWeight hx :=
    le_of_tendsto_of_tendsto' (lim.tendsto _ hs') (lim.tendsto _ hs) fun i ↦ h.mono _ _ p p' q ((W i).weight_scheme_matrix_input_valid hs) ((W i).weight_scheme_matrix_input_valid hs') hpp hp'p statusFlagWeight
      fun a b hq ↦ ⟨congrArg (W i).applyWeightedCopies (hx a b hq).1, (hx a b hq).2⟩
  upperTriangularBound s u s' hs hs' hb := le_of_tendsto_of_tendsto' (lim.tendsto _ (hs.joinVal hs')) (lim.tendsto _ hb) fun i ↦ by
    have := (W i).weight_scheme_matrix_input_valid hb
    simp only [FiltrationMatrixInput.joinVal, weight_scheme_initialIndicator_comm] at this ⊢
    exact h.upperTriangularBound _ u _ ((W i).weight_scheme_matrix_input_valid hs) ((W i).weight_scheme_matrix_input_valid hs') this
  move s g hs hg := lim.eq ⟨fun i ↦ (hs.1 i).move hg, hs.2⟩ hs fun i ↦ by
    obtain ⟨I₀, hI₀⟩ := hg
    obtain ⟨I₁, hI₁⟩ := tight_of_eventual_support_bound s.x hs.1
    obtain ⟨g', hg', e⟩ := (W i).exists_renaming_weightedCopies_move (hI₀.mono (Finset.subset_union_left : I₀ ⊆ I₀ ∪ I₁))
    rw [← h.move _ g' ((W i).weight_scheme_matrix_input_valid hs) hg']
    unfold FiltrationMatrixInput.mapFiltrations
    congr 2
    funext j
    exact e _ ((hI₁ j).isSupported_subset_mono Finset.subset_union_right)
  context s I I' x' hs hSuppCols hx' hSuppExtra hd := lim.eq ⟨fun i ↦ ⟨_, (hSuppCols i).add hSuppExtra hd⟩, hs.2⟩ hs fun i ↦ by
    rw [← h.context _ _ _ _ ((W i).weight_scheme_matrix_input_valid hs) (fun j ↦ (W i).isSupported_applyWeightedCopies (hSuppCols j)) ((W i).weight_scheme_preserves_fin_supp hx')
      ((W i).isSupported_applyWeightedCopies hSuppExtra) ((W i).replicatedSupport_disjoint hd)]
    unfold FiltrationMatrixInput.mapFiltrations
    congr 2
    funext j
    exact (W i).applyWeightedCopies_add_disjoint (hSuppCols j) hSuppExtra hd
  raise s c hs :=
    tendsto_nhds_unique (lim.tendsto (s.withShifts fun i ↦ s.β i + c) hs)
      (((lim.tendsto s hs).add_const _).congr fun i ↦ (h.raise _ c ((W i).weight_scheme_matrix_input_valid hs)).symm)

open IndexedPartitionFiltration in
theorem scaleFiltration {Δ : ℕ → FiltrationFunctional RichIndex} (h : IsGaussianDegreeSystem HasFiniteFiltrationSupport f Δ) (s : FiltrationMatrixInput RichIndex ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.IsAdmissibleInput HasFiniteFiltrationSupport) : f' (s.scaleFiltration ξ) = ξ * f' s := by
  refine tendsto_nhds_unique (lim.tendsto _ ⟨fun i ↦ Exists.elim (hs.1 i) fun _ hI ↦ ⟨_, hI.scaleFiltration hξ⟩, hs.2⟩) (((lim.tendsto s hs).const_mul ξ).congr fun i ↦ ?_)
  rw [← h.scale _ ξ hξ ((W i).weight_scheme_matrix_input_valid hs)]
  unfold FiltrationMatrixInput.scaleFiltration FiltrationMatrixInput.mapFiltrations
  congr 2
  funext j
  exact ((W i).applyWeightedCopies_scale hξ _).symm

open Set in
theorem lift_limit_convex_shifts {Δ : ℕ → FiltrationFunctional RichIndex} (h : IsGaussianDegreeSystem IndexedPartitionFiltration.HasFiniteFiltrationSupport f Δ) (s : FiltrationMatrixInput RichIndex ρ κ) (hs : s.IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport) :
    ConvexOn ℝ univ fun β ↦ f' (s.withShifts β) := by
  have t := fun γ ↦ lim.tendsto (s.withShifts γ) hs
  exact ⟨convex_univ, fun β _ β' _ a b ha hb hab ↦ le_of_tendsto_of_tendsto' (t _) (((t β).const_mul a).add ((t β').const_mul b)) fun i ↦
    (h.convex _ ((W i).weight_scheme_matrix_input_valid hs)).2 (mem_univ β) (mem_univ β') ha hb hab⟩

theorem primeDefectBounds {Δ Δ' : ℕ → FiltrationFunctional RichIndex} (h : HasPrimeDefectBounds IndexedPartitionFiltration.HasFiniteFiltrationSupport f Δ)
    (hPrimePullLimit : ∀ ℓ : ℕ, ℓ.Prime → IsWeightFilterLimit l W (Δ ℓ) (Δ' ℓ)) : HasPrimeDefectBounds IndexedPartitionFiltration.HasFiniteFiltrationSupport f' Δ' where
  degree_bounds_at_two_thousand ℓ hℓ := (hPrimePullLimit ℓ hℓ).degree_bounds_at_two_thousand (h.degree_bounds_at_two_thousand ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (hPrimePullLimit ℓ hℓ).eq hs' hs fun i ↦
    h.prime ℓ hℓ _ k ((W i).weight_scheme_matrix_input_valid hs) ((W i).weight_scheme_matrix_input_valid hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((hPrimePullLimit ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i ↦ h.le ℓ hℓ _ ((W i).weight_scheme_matrix_input_valid hs)
  star s hs P hP ε hε :=
    let ⟨sh, w, share, routing_profile_of_endpoint_degree, quadraticLoad⟩ := exists_limit_subgradient_forall_eps l s.v s.β _ _ _ _ (fun β ↦ lim.tendsto (s.withShifts β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ ↦ ((lim.tendsto s hs).sub ((hPrimePullLimit ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i ↦ h.star _ ((W i).weight_scheme_matrix_input_valid hs) P hP)
    ⟨sh, w, share, routing_profile_of_endpoint_degree, quadraticLoad.trans (le_add_of_nonneg_right hε.le)⟩
end IsWeightFilterLimit

namespace LiftedShuktaModel
variable (P : LiftedShuktaModel)

/-- Every dominated valuation admits an ultrafilter limit along any sequence of weight schemes. -/
theorem isWeightFilterLimit_ultrafilter {f : FiltrationFunctional RichIndex} (hf : IsDominatedLocalValuation IndexedPartitionFiltration.HasFiniteFiltrationSupport P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → WeightedCopyScheme) : IsWeightFilterLimit 𝒰 W f fun s ↦ realUltralimit 𝒰 fun i ↦ f (s.mapFiltrations (W i).applyWeightedCopies) where
  tendsto s hs := by
    choose c hc using hs.2
    refine tendsto_real_ultralimit_of_bounded 𝒰 (C := max (matrixFiltrationDegree s.v (fun _ ↦ P.F .inducedConstruction) s.β + ∑ i, (s.x i).norm) (-∑ j, s.β (c j)))
      (.of_forall fun i ↦ abs_le.2 ⟨?_, (hf.le _ ((W i).weight_scheme_matrix_input_valid hs)).trans (le_max_of_le_left ?_)⟩)
    · exact (neg_le.2 (le_max_right _ _)).trans (hf.degree_bounds_at_two_thousand.sum_basis_col_shifts_le_functional _ c ((W i).weight_scheme_matrix_input_valid hs) hc)
    · rw [← P.rep.deg _ ((W i).weight_scheme_matrix_input_valid hs), integralDegreeFunctional_eq_degree]
      refine sub_le_iff_le_add'.1 ((le_abs_self _).trans ((abs_sub_matrixFiltrationDegree_le P.rep.mass hs.2 (fun j ↦ P.F ((W i).applyWeightedCopies (s.x j))) _ s.β).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ ?_)))
      obtain ⟨I, hI⟩ := (W i).weight_scheme_preserves_fin_supp (hs.1 j)
      rw [P.rep.dist_realization_eq_chain_dist isAdmissibleClass_finiteSupport P.model ⟨I, hI⟩ ⟨∅, IndexedPartitionFiltration.isSupported_zeroFiltration⟩ hI.isChainCompatible_zeroFiltration,
        hI.l2Dist_zeroFiltration_eq_norm, (W i).weightedCopies_norm_eq (hs.1 j)]
end LiftedShuktaModel

namespace ValuedFiltration
variable {L} [NormalizedCompleteValuedLattice L]

theorem isProbabilityMeasure_joint_measure (hm : totalValuation L = 1) (x y : ValuedFiltration L) : IsProbabilityMeasure (jointSlopeMeasure x y) :=
  ⟨by rw [← ofReal_measureReal (measure_ne_top _ _), joint_slope_measure_real_univ, hm, ENNReal.ofReal_one]⟩

end ValuedFiltration

open RichIndex Finset in
private theorem disjoint_copy_image_of_ne {c c'} (h : c ≠ c') (I : Finset RichIndex) :
    Disjoint (I.image (pairCopyEmbed c)) (I.image (pairCopyEmbed c')) :=
  disjoint_left.2 fun n hn hn' ↦ by
    obtain ⟨m, -, rfl⟩ := mem_image.1 hn
    obtain ⟨m', -, e⟩ := mem_image.1 hn'
    exact h (pairCopyEmbed_injective e).1.symm

namespace LiftedShuktaModel
variable (P : LiftedShuktaModel) {I : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex}

instance instIsProbabilityMeasureProdRealJointSlopeMeasureSubRatMUnitF (x x' : IndexedPartitionFiltration RichIndex) : IsProbabilityMeasure (ValuedFiltration.jointSlopeMeasure (P.F x) (P.F x')) :=
  ValuedFiltration.isProbabilityMeasure_joint_measure (L := P.M.Sub Unit) P.rep.mass _ _

open ValuedFiltration Real in
theorem joint_measure_copy_scale_eq_map (hx : x.IsSupportedFiltration I) (hx' : x'.IsSupportedFiltration I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    jointSlopeMeasure (P.F ((x.embedCopyFiltration c).scaleFiltration w)) (P.F ((x'.embedCopyFiltration c).scaleFiltration w)) =
      (jointSlopeMeasure (P.F x) (P.F x')).map fun z ↦ w • z := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_copy_embed c I
  obtain ⟨a, hlg, ha⟩ := P.rep.exists_equivariant_group_action isAdmissibleClass_finiteSupport P.model P.gen
  have ne := (toNNReal_pos.2 hw).ne'
  rw [← coe_toNNReal _ hw.le, hg x hx, hg x' hx', P.rep.realization_scale_eq_smul isAdmissibleClass_finiteSupport P.model (isAdmissibleClass_finiteSupport.move ⟨I, hx⟩ g.2) ne,
    P.rep.realization_scale_eq_smul isAdmissibleClass_finiteSupport P.model (isAdmissibleClass_finiteSupport.move ⟨I, hx'⟩ g.2) ne, smul_eq_act_on_filtration, smul_eq_act_on_filtration,
    joint_slope_measure_scale_scale]
  congr 1
  refine joint_slope_measure_eq_of_rectangle _ _ fun s t ↦ ?_
  rw [joint_slope_real_Ici_prod_Ici, ← ha g x s ⟨I, hx⟩, ← ha g x' t ⟨I, hx'⟩, ← map_inf ((a.hom g).app Unit)]
  exact (hlg g Unit _).symm

open IndexedPartitionFiltration in
theorem joint_slope_measure_join_right (hx : x.IsSupportedFiltration I) (hx' : x'.IsSupportedFiltration I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    ValuedFiltration.jointSlopeMeasure (P.F (joinVal s fun k ↦ (x.embedCopyFiltration (c k)).scaleFiltration (w k)))
        (P.F (joinVal s fun k ↦ (x'.embedCopyFiltration (c k)).scaleFiltration (w k))) =
      (Measure.pi fun _ : J ↦ ValuedFiltration.jointSlopeMeasure (P.F x) (P.F x')).map fun ω ↦ ∑ k ∈ s, w k • ω k := by
  have on := fun {z : IndexedPartitionFiltration RichIndex} (hz : z.IsSupportedFiltration I) (t : Finset J) ↦
    isSupported_joinVal_disjoint t _ _ (fun k _ ↦ (hz.embedCopyFiltration (c k)).scaleFiltration (hw k)) fun k _ k' _ hk ↦ disjoint_copy_image_of_ne (hc.ne hk) I
  have gen : ∀ {z : IndexedPartitionFiltration RichIndex} {A : Finset RichIndex}, z.IsSupportedFiltration A → ∀ a,
      (P.F z).step a ∈ {S | SubspaceSystem.IsGeneratedSubspace (supportedStepSet HasFiniteFiltrationSupport P.F A) Unit S} :=
    fun hz a ↦ .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  induction s using Finset.induction_on with
  | empty =>
    simp [joinVal_empty_eq_zero, P.rep.zero]
    refine ValuedFiltration.joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ ?_
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;> simp [Measure.real, ValuedFiltration.zero_filtration_step, ha, hb, Set.indicator_apply, Prod.le_def, NormalizedCompleteValuedLattice.val_bot] <;> exact P.rep.mass.symm
  | insert k t hk ih =>
    have hd : Disjoint _ _ :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' ↦ disjoint_copy_image_of_ne (hc.ne (ne_of_mem_of_not_mem hk' hk).symm) I
    have hX := (hx.embedCopyFiltration (c k)).scaleFiltration (hw k)
    have hX' := (hx'.embedCopyFiltration (c k)).scaleFiltration (hw k)
    rw [joinVal_insert_eq_add, joinVal_insert_eq_add, pi_measure_weighted_sum_insert _ w hk, ← ih, ← P.joint_measure_copy_scale_eq_map hx hx' (c k) (hw k),
      P.add _ _ _ _ hX (on hx t) hd, P.add _ _ _ _ hX' (on hx' t) hd]
    exact RankedSubspaceSystem.Indep.joint_measure_convolution_compat (P.prod.indep_generated_of_disjoint_supports hd) (SubspaceSystem.isClosedFamily_generatedSubspaces _)
      (SubspaceSystem.isClosedFamily_generatedSubspaces _) P.rep.mass (gen hX) (gen (on hx t)) (gen hX') (gen (on hx' t))
end LiftedShuktaModel

open IndexedPartitionFiltration Finset in
theorem WeightedCopyScheme.weight_scheme_eq_joinVal_copies (W : WeightedCopyScheme) x :
    W.applyWeightedCopies x = joinVal univ fun c : W.s ↦ (x.embedCopyFiltration c).scaleFiltration (W.w c) := by
  funext t
  simp only [WeightedCopyScheme.applyWeightedCopies, joinVal, univ_eq_attach]
  split_ifs
  · exact (sup_attach W.s fun c ↦ scaleFiltration (W.w c) (embedCopyFiltration c x) t).symm
  · exact (inf_attach W.s fun c ↦ scaleFiltration (W.w c) (embedCopyFiltration c x) t).symm

end Shukta
end
end
end
end
