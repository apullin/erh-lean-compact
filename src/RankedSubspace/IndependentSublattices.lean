module

public import RankedSubspace.ChainProjection
public import Filtration.Partition.QuantileGeometry
public import Filtration.Valued.ConvolutionMoments
public import Ultraproduct.RankedSystems
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.OppositePairings
public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization
public import Filtration.Partition.EntropyInputs
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.ConvolutionMetric
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import Mathlib

/-! Controls chain-projection degree errors and proves product slope laws and convolution identities for independent sublattices. -/

section
@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone ValuedFiltration
universe u

/-- Decrease in filtration step rank across a symmetric radius around a real threshold. -/
def ChainProjection.stepRankOscillation {L} [NormalizedCompleteValuedLattice L] (z : ValuedFiltration L) g r := val (z.step (g - r)) - val (z.step (g + r))
open ChainProjection

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]
  [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v)
include hm statusFlagWeight
/-- Convolving every input filtration with a fixed filtration increases degree by at most card times its mean. -/
theorem degree_convolve_le_add_mean z (y : κ → M.F) β :
    matrixFiltrationDegree v (fun i ↦ z ⊞₂ y i) β ≤ matrixFiltrationDegree v y β + Fintype.card ρ * z.slopeMoment := by
  simpa only [matrixFiltrationDegree_eq_mean hm statusFlagWeight, pow_filtration_mean_eq_card_mul, slope_moment_box_add, add_comm] using
    slope_moment_mono (matrixFiltration_convolve_step_le statusFlagWeight z y β)
/-- Applying a filtration contraction decreases the matrix-filtration degree. -/
theorem degree_map_le_of_contraction {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') y β :
    matrixFiltrationDegree v (fun i ↦ d.actOnFiltration2 (y i)) β ≤ matrixFiltrationDegree v y β :=
  integral_mono (matrixFiltrationIntegrand_integrable (d.totalValuation.trans hm) statusFlagWeight _ β) (matrixFiltrationIntegrand_integrable hm statusFlagWeight y β) fun _ ↦ sub_le_sub_right (rank_matrixSpan_subspaceMap_le d _) _
/-- The degree under scaling and convolving with a zero-mean filtration is antitone in the scale parameter. -/
theorem degree_smul_convolve_antitone {z} (hz : z.slopeMoment = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 ↦ matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ y i) β := fun ϱ shiftLevelAlt h ↦ by
  have e i : shiftLevelAlt • z ⊞₂ y i = (shiftLevelAlt - ϱ) • z ⊞₂ (ϱ • z ⊞₂ y i) := by
    rw [cone_box_comm _ (ϱ • z ⊞₂ y i), cone_box_comm (ϱ • z), convolution_smul_same_add, add_tsub_cancel_of_le h, cone_box_comm]
  simpa only [← e, slope_moment_smul, hz, mul_zero, add_zero] using degree_convolve_le_add_mean hm statusFlagWeight ((shiftLevelAlt - ϱ) • z) (fun i ↦ ϱ • z ⊞₂ y i) β
open ValuedFiltration Finset in
/-- For large scaling of an atomless zero-mean filtration, the convolved degree is asymptotically bounded by the chain-projected degree. -/
theorem eventually_degree_convolve_le_proj {z : M.F} (hz : z.slopeMoment = 0) (hAtomlessLaw : ∀ a, z.slopeMeasure {a} = 0) (C : M.FiniteSubspaceChain)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) β :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ y i) β ≤ matrixFiltrationDegree v (fun i ↦ C.associatedGradedFiltration (y i)) β + ε := by
  set d := C.inducedRankedMorphism
  have hm' := d.totalValuation.trans hm
  suffices h : ∀ w : κ → M.F, ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ w i) 0 ≤ matrixFiltrationDegree v (d.actOnFiltration2 ∘ w) 0 + ε by
    intro ε hε
    filter_upwards [h (fun i ↦ (y i).translateLevels (β i)) ε hε] with ϱ hShiftNonneg
    rw [matrixFiltrationDegree_eq_shifted_zero hm statusFlagWeight, matrixFiltrationDegree_eq_shifted_zero hm' statusFlagWeight]
    simp only [cone_box_comm (ϱ • z), ← translate_levels_box] at hShiftNonneg ⊢
    exact hShiftNonneg
  intro w ε hε
  choose g hg using fun j ↦ (by simpa only [exists_or, exists_const] using hC j : ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a)
  have cz k a : C.c k ≤ z.step a ∨ z.step a ≤ C.c k := by
    rcases hg k with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, (le_total a (g k)).imp (z.anti ·) (z.anti ·)]
  obtain ⟨A, hA⟩ := ((tendsto_order.1 (tendsto_finsetSum univ fun i _ ↦ tendsto_iff_dist_tendsto_zero.1 (tendsto_truncate_range_atTop (w i)))).2 (ε / 3) (by simp; positivity)).exists
  obtain ⟨y, hy, hA⟩ : ∃ y : κ → M.F, (∀ i, (y i).HasPrimeSupportInClosedInterval A) ∧ ∑ i, dist (y i) (w i) < ε / 3 :=
    ⟨_, fun i ↦ bounded_support_truncate_range (w i) A, hA⟩
  have : Tendsto (fun ϱ : ℝ≥0 ↦ ∑ j, 2 * A * Fintype.card κ * stepRankOscillation z (g j) (2 * A / ϱ)) atTop (𝓝 0) := by
    simpa [stepRankOscillation] using tendsto_finsetSum _ fun j _ ↦ have c := continuousAt_val_step_of_no_atom z (hAtomlessLaw (g j))
      (((c.comp_of_eq (continuous_sub_left (g j)).continuousAt (sub_zero _)).sub (c.comp_of_eq (continuous_const.add continuous_id).continuousAt (add_zero _))).tendsto.comp
        (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))).const_mul _
  filter_upwards [eventually_ne_atTop 0, (tendsto_order.1 this).2 (ε / 3) (by positivity)] with ϱ hShiftNonneg hl
  have s i b : z.step ((b + A) / ϱ) ≤ (ϱ • z ⊞₂ y i).step b ∧ (ϱ • z ⊞₂ y i).step b ≤ z.step ((b - A) / ϱ) := by
    simp only [← smul_filtration_step hShiftNonneg]
    refine ⟨by simpa [(hy i).low] using step_inf_le_box_step_add (ϱ • z) (y i) (b + A) (-A), ?_⟩
    rw [(ϱ • z).left, filtration_box_step]
    refine le_iInf₂ fun c hc ↦ iInf₂_le_of_le (c + A) (by simp at hc ⊢; linarith) (iSup_le fun a ↦ ?_)
    rcases le_or_gt c a with h | h
    · exact inf_le_left.trans ((ϱ • z).anti h)
    · simp [(hy i).high (c + A - a) (by linarith)]
  have I₃ j : Integrable ((Ioo (ϱ * g j - A) (ϱ * g j + A)).indicator
      fun _ ↦ (Fintype.card κ : ℝ) * stepRankOscillation z (g j) (2 * A / ϱ)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  have term j : 0 ≤ stepRankOscillation z (g j) (2 * A / ϱ) := sub_nonneg.2 (val_le_val_of_le (z.anti (by field_simp; linarith)))
  have key : matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ y i) 0 - matrixFiltrationDegree v (fun i ↦ d.actOnFiltration2 (ϱ • z ⊞₂ y i)) 0 ≤ ε / 3 := by
    unfold matrixFiltrationDegree
    rw [← integral_sub (matrixFiltrationIntegrand_integrable hm statusFlagWeight _ 0) (matrixFiltrationIntegrand_integrable hm' statusFlagWeight _ 0)]
    refine (integral_mono ((matrixFiltrationIntegrand_integrable hm statusFlagWeight _ 0).sub (matrixFiltrationIntegrand_integrable hm' statusFlagWeight _ 0)) (integrable_finsetSum univ fun j _ ↦ I₃ j) fun b ↦ ?_).trans (le_of_eq_of_le ?_ hl.le)
    · simp only [matrixFiltrationIntegrand, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]
      by_cases hb : ∀ j, b ≤ ϱ * g j - A ∨ ϱ * g j + A ≤ b
      · refine (sub_nonpos.2 (rank_matrixSpan_chainProj_eq statusFlagWeight C fun k ↦ ?_).ge).trans (sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (term k)) b)
        rcases hg k with h | h | h <;> rw [h]
        exacts [.inr fun _ ↦ le_top, .inl fun _ ↦ bot_le, (hb k).imp (fun l i ↦ (z.anti (by field_simp; linarith)).trans (s i b).1)
          fun l i ↦ (s i b).2.trans (z.anti (by field_simp; linarith))]
      · push_neg at hb
        obtain ⟨j, hj⟩ := hb
        refine (rank_matrixSpan_sub_chainProj_le statusFlagWeight C (s · b |>.1) (s · b |>.2) fun k ↦ cz k _).trans
          (le_trans ?_ (single_le_sum (fun k _ ↦ indicator_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (term k)) b) (mem_univ j)))
        rw [indicator_of_mem (Set.mem_Ioo.2 hj)]
        gcongr
        refine sub_le_sub (val_le_val_of_le (z.anti ?_)) (val_le_val_of_le (z.anti ?_)) <;> field_simp <;> linarith [hj.1, hj.2]
    rw [integral_finsetSum _ fun j _ ↦ I₃ j]
    exact sum_congr rfl fun j _ ↦ by rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]; ring
  have e u := d.filtration_action_convolution (x := ϱ • z) (y := u) (by rw [cone_pairing_comm, cone_pairing_comm (ϱ • z)]; exact C.graded_pairing_eq_of_comparable u fun j a ↦ smul_filtration_step hShiftNonneg z a ▸ cz j _)
  have hFirstDerivedBound := degree_convolve_le_add_mean hm' statusFlagWeight (d.actOnFiltration2 (ϱ • z)) (d.actOnFiltration2 ∘ y) 0
  simp only [← e, Function.comp_apply, d.morphism_filtration_first_moment, slope_moment_smul, hz, mul_zero, add_zero] at hFirstDerivedBound
  have e1 := (abs_sub_matrixFiltrationDegree_le hm statusFlagWeight (fun i ↦ ϱ • z ⊞₂ y i) (fun i ↦ ϱ • z ⊞₂ w i) 0).trans
    (sum_le_sum fun i _ ↦ (dist_box_le_sum_dist _ _ _ _).trans (by rw [dist_self, zero_add]))
  have e2 := (abs_sub_matrixFiltrationDegree_le hm' statusFlagWeight (d.actOnFiltration2 ∘ y) (d.actOnFiltration2 ∘ w) 0).trans
    (sum_le_sum fun i _ ↦ (d.lipschitz_filtration_morphism.dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]))
  linarith [abs_le.1 e1, abs_le.1 e2]

end Shukta
end
noncomputable section
namespace Shukta
namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- Extends a filtration step function to WithBot ℝ by sending bottom to the top lattice element. -/
def stepWithBot (x : ValuedFiltration L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem stepWithBot_bot (x : ValuedFiltration L) : x.stepWithBot ⊥ = ⊤ := rfl
@[simp] theorem stepWithBot_coe (x : ValuedFiltration L) (a : ℝ) : x.stepWithBot a = x.step a := rfl
theorem stepWithBot_antitone (x : ValuedFiltration L) : Antitone x.stepWithBot := fun a b h ↦ by
  induction a <;> induction b <;> simp at h ⊢; exact x.anti h

/-- Closed upper ray in ℝ indexed by an element of WithBot ℝ, equal to univ at bot. -/
def upperRayWithBot (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem upperRayWithBot_bot : upperRayWithBot ⊥ = univ := by ext; simp [upperRayWithBot]
@[simp] theorem upperRayWithBot_coe (a : ℝ) : upperRayWithBot a = Ici a := by ext; simp [upperRayWithBot]
theorem upperRayWithBot_measurableSet (a : WithBot ℝ) : MeasurableSet (upperRayWithBot a) := by
  induction a <;> simp

/-- Pair of extended real thresholds in WithBot ℝ indexing planar upper boxes. -/
abbrev WithBotPair := WithBot ℝ × WithBot ℝ
def cat0_four_point_bound (p : WithBotPair) : Set (ℝ × ℝ) := upperRayWithBot p.1 ×ˢ upperRayWithBot p.2
def pairedMeet (x y : ValuedFiltration L) (p : WithBotPair) : L := x.stepWithBot p.1 ⊓ y.stepWithBot p.2

theorem upperBox_measurableSet (p : WithBotPair) : MeasurableSet (cat0_four_point_bound p) :=
  (upperRayWithBot_measurableSet _).prod (upperRayWithBot_measurableSet _)
theorem upperBox_sup_eq_inter (p q : WithBotPair) : cat0_four_point_bound (p ⊔ q) = cat0_four_point_bound p ∩ cat0_four_point_bound q := by
  ext; simp [cat0_four_point_bound, upperRayWithBot] <;> tauto
theorem joint_slope_real_Ici_pair (x y : ValuedFiltration L) (p : WithBotPair) : (jointSlopeMeasure x y).real (cat0_four_point_bound p) = val (pairedMeet x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;>
    simp [cat0_four_point_bound, pairedMeet, joint_slope_measure_real_univ, totalValuation, joint_slope_real_univ_prod_Ici, joint_slope_real_Ici_prod_univ, joint_slope_real_Ici_prod_Ici, -Ici_prod_Ici]

theorem sup_stepBox_inf_eq_prod (x y : ValuedFiltration L) (s t : Finset WithBotPair) :
    s.sup (pairedMeet x y) ⊓ t.sup (pairedMeet x y) = (s ×ˢ t).sup fun q ↦ pairedMeet x y (q.1 ⊔ q.2) :=
  inf_finset_sup_eq_sup_paired_max x.stepWithBot_antitone y.stepWithBot_antitone s t

open Finset in
private theorem sup_stepBox_inf_single (x y : ValuedFiltration L) {J : Type*} (s : Finset J) (p : J → WithBotPair) q :
    s.sup (fun j ↦ pairedMeet x y (p j)) ⊓ pairedMeet x y q = s.sup fun j ↦ pairedMeet x y (p j ⊔ q) := by
  classical
  simpa [sup_image, product_singleton, sup_map, Function.comp_def] using
    sup_stepBox_inf_eq_prod x y (s.image p) {q}

private theorem iUnion_upperBox_inter_eq_prod (s t : Finset WithBotPair) :
    (⋃ p ∈ s, cat0_four_point_bound p) ∩ (⋃ q ∈ t, cat0_four_point_bound q) = ⋃ r ∈ s ×ˢ t, cat0_four_point_bound (r.1 ⊔ r.2) := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_product, upperBox_sup_eq_inter, exists_prop, Prod.exists]
  aesop

/-- Valuation of a finite join of step intersections equals the joint filtration measure of the corresponding box union. -/
theorem val_sup_stepBox_eq_measure_iUnion (x y : ValuedFiltration L) {J : Type*} (s : Finset J) (p : J → WithBotPair) :
    val (s.sup fun j ↦ pairedMeet x y (p j)) = (jointSlopeMeasure x y).real (⋃ j ∈ s, cat0_four_point_bound (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [NormalizedCompleteValuedLattice.val_bot]
  | insert k s hk ih =>
    have h₁ := ContinuousValuedLattice.val_sup_add_val_inf (pairedMeet x y (p k)) (s.sup fun j ↦ pairedMeet x y (p j))
    have h₂ := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := cat0_four_point_bound (p k)) (Finset.measurableSet_biUnion s fun j _ ↦ upperBox_measurableSet (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [inf_comm, sup_stepBox_inf_single] at h₁
    rw [show _ ∩ _ = ⋃ j ∈ s, cat0_four_point_bound (p j ⊔ p k) by simp only [inter_iUnion₂, upperBox_sup_eq_inter, inter_comm],
      ← ih fun j ↦ p j ⊔ p k, joint_slope_real_Ici_pair, ← ih p] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    linarith

/-- Representation of a lattice element and planar set as a finite join/union of upper step boxes. -/
def StepBoxUnion (x y : ValuedFiltration L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset WithBotPair, U = s.sup (pairedMeet x y) ∧ A = ⋃ p ∈ s, cat0_four_point_bound p

namespace StepBoxUnion
variable {x y : ValuedFiltration L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem bottomStep : StepBoxUnion x y ⊥ ∅ := ⟨∅, by simp, by simp⟩
theorem stepBoxUnion_single (p : WithBotPair) : StepBoxUnion x y (pairedMeet x y p) (cat0_four_point_bound p) := ⟨{p}, by simp, by simp⟩
theorem top : StepBoxUnion x y ⊤ univ := ⟨{(⊥, ⊥)}, by simp [pairedMeet], by simp [cat0_four_point_bound]⟩
theorem join_closed (h : StepBoxUnion x y U A) (h' : StepBoxUnion x y V B) : StepBoxUnion x y (U ⊔ V) (A ∪ B) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem meet_closed (h : StepBoxUnion x y U A) (h' : StepBoxUnion x y V B) : StepBoxUnion x y (U ⊓ V) (A ∩ B) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun r ↦ r.1 ⊔ r.2, ?_, ?_⟩
  · rw [sup_stepBox_inf_eq_prod, Finset.sup_image]; rfl
  · rw [iUnion_upperBox_inter_eq_prod, Finset.set_biUnion_finset_image]
theorem stepBoxUnion_val_eq_measure (h : StepBoxUnion x y U A) : val U = (jointSlopeMeasure x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  simpa using val_sup_stepBox_eq_measure_iUnion x y s id
theorem stepBoxUnion_measurableSet (h : StepBoxUnion x y U A) : MeasurableSet A := by
  obtain ⟨s, -, rfl⟩ := h
  exact Finset.measurableSet_biUnion s fun p _ ↦ upperBox_measurableSet p
theorem stepBoxUnion_mem_sublattice (h : StepBoxUnion x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  exact Finset.sup_induction (p := (· ∈ 𝒜)) bot (fun _ ha _ hb ↦ 𝒜.sup_mem ha hb)
    fun ⟨a, b⟩ _ ↦ 𝒜.inf_mem (by induction a <;> simp [top, hx]) (by induction b <;> simp [top, hy])
end StepBoxUnion

end ValuedFiltration
open MetricCone ContinuousValuedLattice ValuedFiltration

private theorem exists_rat_le_add_gt {u v c : ℝ} (h : c < u + v) :
    ∃ a b : ℚ, (a : ℝ) ≤ u ∧ (b : ℝ) ≤ v ∧ c < a + b := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show u - (u + v - c) / 2 < u by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v - (u + v - c) / 2 < v by linarith)
  exact ⟨a, b, ha'.le, hb'.le, by linarith⟩

private theorem jointMeasure_union_rays_eq_val_sup {L} [NormalizedCompleteValuedLattice L] (x y : ValuedFiltration L) a b :
    (jointSlopeMeasure x y).real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b) = val (x.step a ⊔ y.step b) := by
  have e := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := Ici a ×ˢ univ)
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, joint_slope_real_Ici_prod_Ici, joint_slope_real_Ici_prod_univ, joint_slope_real_univ_prod_Ici] at e
  linarith [val_sup_add_val_inf (x.step a) (y.step b)]

private theorem rel_inf_add_rel_sup_le {L} [NormalizedCompleteValuedLattice L] (a b c : L) : rel (a ⊓ b) c + rel a (c ⊔ b) ≤ rel a c := by
  have m := val_sup_add_val_inf (a ⊓ b) (a ⊓ c)
  rw [← inf_inf_distrib_left] at m
  simp only [rel, inf_assoc]
  linarith [ContinuousValuedLattice.val_le_val_of_le (sup_le (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_left) : a ⊓ b ⊔ a ⊓ c ≤ a ⊓ (c ⊔ b))]

theorem measureReal_le_iInter_of_le_anti {X} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] {C : ℝ → Set X}
    (anti : ∀ r r', r ≤ r' → C r ⊆ C r') (hm : ∀ r, MeasurableSet (C r)) {D E : Set X} (hE : ⋂ r > 0, C r ⊆ E)
    (h : ∀ r > 0, ν.real D ≤ μ.real (C r)) : ν.real D ≤ μ.real E :=
  (ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_biInter_gt (fun r _ ↦ (hm r).nullMeasurableSet)
    (fun r r' _ ↦ anti r r') ⟨1, one_pos, measure_ne_top _ _⟩)) (eventually_nhdsWithin_of_forall h)).trans (measureReal_mono hE)

theorem measureReal_iUnion_le_of_finset {X J} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop fun _ _ h ↦ biUnion_subset_biUnion_left h)) h

open Prod in
/-- Two finite measures on ℝ² with matching marginals and dominated open-quadrant and union-ray tails are equal. -/
theorem measure_prod_eq_of_marginals_and_tails {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map fst = ν.map fst) (snd : μ.map snd = ν.map snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  refine measure_eq_of_real_Ici_prod_Ici fun c c' ↦ le_antisymm ?_ ?_
  · have U : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
      refine measureReal_le_iInter_of_le_anti (C := fun r ↦ Ici (c - r) ×ˢ univ ∪ univ ×ˢ Ici (c' - r))
        (fun r r' h ↦ union_subset_union (prod_mono (Ici_subset_Ici.2 (by linarith)) subset_rfl) (prod_mono subset_rfl (Ici_subset_Ici.2 (by linarith))))
        (fun r ↦ (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici)) (fun p hp ↦ ?_)
        fun r hr ↦ (measureReal_mono (union_subset_union (prod_mono (Ici_subset_Ioi.2 (by linarith)) subset_rfl)
          (prod_mono subset_rfl (Ici_subset_Ioi.2 (by linarith))))).trans (hs _ _)
      simp only [mem_iInter₂, mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and] at hp ⊢
      refine or_iff_not_and_not.2 fun ⟨h1, h2⟩ ↦ ?_
      rcases hp (min (c - p.1) (c' - p.2) / 2) (half_pos (lt_min (by linarith) (by linarith))) with h | h <;>
        linarith [min_le_left (c - p.1) (c' - p.2), min_le_right (c - p.1) (c' - p.2)]
    have m1 : μ.real (Ici c ×ˢ univ) = ν.real (Ici c ×ˢ univ) := by
      rw [prod_univ, ← map_measureReal_apply measurable_fst measurableSet_Ici, fst,
        map_measureReal_apply measurable_fst measurableSet_Ici]
    have hAuxiliaryIdentity : μ.real (univ ×ˢ Ici c') = ν.real (univ ×ˢ Ici c') := by
      rw [univ_prod, ← map_measureReal_apply measurable_snd measurableSet_Ici, snd,
        map_measureReal_apply measurable_snd measurableSet_Ici]
    have hB : MeasurableSet (univ ×ˢ Ici c' : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ici
    have hUnionInterMu := measureReal_union_add_inter (μ := μ) (s := Ici c ×ˢ univ) hB
    have hUnionInterNu := measureReal_union_add_inter (μ := ν) (s := Ici c ×ˢ univ) hB
    rw [prod_inter_prod, inter_univ, univ_inter] at hUnionInterMu hUnionInterNu
    linarith [m1, hAuxiliaryIdentity]
  · refine measureReal_le_iInter_of_le_anti (C := fun r ↦ Ici (c - r) ×ˢ Ici (c' - r))
      (fun r r' h ↦ prod_mono (Ici_subset_Ici.2 (by linarith)) (Ici_subset_Ici.2 (by linarith))) (fun r ↦ measurableSet_Ici.prod measurableSet_Ici) (fun p hp ↦ ?_)
      fun r hr ↦ (measureReal_mono (Set.prod_mono (Ici_subset_Ioi.2 (by linarith)) (Ici_subset_Ioi.2 (by linarith)))).trans (hi _ _)
    simp only [mem_iInter₂, mem_prod, mem_Ici] at hp ⊢
    exact ⟨le_of_forall_pos_le_add fun r hr ↦ by linarith [(hp r hr).1], le_of_forall_pos_le_add fun r hr ↦ by linarith [(hp r hr).2]⟩

/-- Predicate stating that two bounded sublattices satisfy multiplicative valuation on all pairwise meets. -/
structure IndependentSublattices {L : Type*} [NormalizedCompleteValuedLattice L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace IndependentSublattices
variable {L : Type*} [NormalizedCompleteValuedLattice L] {𝒜 ℬ : Sublattice L} (h : IndependentSublattices 𝒜 ℬ)
include h

theorem indep_sublattice_sup_inf_le {U U' V} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (eq_of_le_of_val_le (sup_le (inf_le_inf_right _ le_sup_left)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
  have m1 := val_sup_add_val_inf (U ⊓ V) (U' ⊓ V)
  have hAuxiliaryIdentity := val_sup_add_val_inf U U'
  rw [← inf_inf_distrib_right, h.mul _ (𝒜.inf_mem hU hU') _ hV, h.mul _ hU _ hV, h.mul _ hU' _
      hV] at m1
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV]
  linear_combination val V * hAuxiliaryIdentity - m1

variable {y y' z z' : ValuedFiltration L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

/-- Joint measure of two filtrations taking values in independent sublattices equals the product of their laws. -/
theorem jointMeasure_eq_prod_of_indep : jointSlopeMeasure y z = y.slopeMeasure.prod z.slopeMeasure :=
  joint_slope_measure_eq_of_rectangle y z (μ := y.slopeMeasure.prod z.slopeMeasure) fun a b ↦ by
    rw [measureReal_prod_prod, slope_measure_real_Ici, slope_measure_real_Ici, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

/-- Inductive measure-vs-relative-valuation bound for finite unions of product step boxes. -/
theorem prod_measure_box_diff_le_rel {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, StepBoxUnion y y' (U j) (A j))
    (hV : ∀ j, StepBoxUnion z z' (V j) (B j)) {W} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ inclLattice exclLattice A₀ inclSet exclSet} (h₀ : StepBoxUnion y y' U₀ A₀) (hp : StepBoxUnion z z' inclLattice inclSet) (hm : StepBoxUnion z z' exclLattice exclSet)
    (hBaseInfLeTarget : U₀ ⊓ inclLattice ≤ W) :
    ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (inclSet \ exclSet)) ≤
      rel (W ⊓ inclLattice) exclLattice := by
  classical
  induction s using Finset.induction_on generalizing U₀ inclLattice exclLattice A₀ inclSet exclSet with
  | empty =>
    have hU₀ := h₀.stepBoxUnion_mem_sublattice h.bot h.top hy hy'
    have d : (jointSlopeMeasure z z').real (inclSet \ exclSet) = val inclLattice - val (inclLattice ⊓ exclLattice) := by
      rw [hp.stepBoxUnion_val_eq_measure, (hp.meet_closed hm).stepBoxUnion_val_eq_measure]
      linarith [measureReal_inter_add_sdiff (μ := jointSlopeMeasure z z') (s := inclSet) hm.stepBoxUnion_measurableSet]
    have r := rel_le_rel_of_left_le (le_inf hBaseInfLeTarget inf_le_right) exclLattice
    rw [rel, inf_assoc, h.mul _ hU₀ _ (hp.stepBoxUnion_mem_sublattice h.bot' h.top' hz hz'),
      h.mul _ hU₀ _ ((hp.meet_closed hm).stepBoxUnion_mem_sublattice h.bot' h.top' hz hz')] at r
    rw [show (⋃ j ∈ (∅ : Finset J), A j ×ˢ B j) = ∅ by simp, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod, d, ← h₀.stepBoxUnion_val_eq_measure, mul_sub]
    exact r
  | insert k s hk ih =>
    have hs := fun j hj ↦ hW j (Finset.mem_insert_of_mem hj)
    have finite_alphabet_instance := ih hs (h₀.join_closed (hU k)) (hp.meet_closed (hV k)) hm
      ((h.indep_sublattice_sup_inf_le (h₀.stepBoxUnion_mem_sublattice h.bot h.top hy hy') ((hU k).stepBoxUnion_mem_sublattice h.bot h.top hy hy')
        ((hp.meet_closed (hV k)).stepBoxUnion_mem_sublattice h.bot' h.top' hz hz')).trans (sup_le
            ((inf_le_inf_left _ inf_le_left).trans hBaseInfLeTarget)
        ((inf_le_inf_left _ inf_le_right).trans (hW k (Finset.mem_insert_self k s)))))
    have alphabet_auxiliary_instance := ih hs h₀ hp (hm.join_closed (hV k)) hBaseInfLeTarget
    rw [← inf_assoc] at finite_alphabet_instance
    refine le_of_eq_of_le (measureReal_inter_add_sdiff (t := univ ×ˢ B k)
      (MeasurableSet.univ.prod (hV k).stepBoxUnion_measurableSet)).symm
      ((add_le_add (le_of_eq_of_le ?_ finite_alphabet_instance) (le_of_eq_of_le ?_ alphabet_auxiliary_instance)).trans (rel_inf_add_rel_sup_le _ _ _))
    all_goals
      congr 1
      ext ⟨u, v⟩
      simp
      tauto

theorem prod_measure_countable_boxes_le {J : Type*} [Countable J] (p q : J → WithBotPair) {W : L}
    (hW : ∀ j, pairedMeet y y' (p j) ⊓ pairedMeet z z' (q j) ≤ W) :
    ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).real (⋃ j, cat0_four_point_bound (p j) ×ˢ cat0_four_point_bound (q j)) ≤ val W := by
  refine measureReal_iUnion_le_of_finset fun s ↦ ?_
  simpa [rel, NormalizedCompleteValuedLattice.val_bot] using h.prod_measure_box_diff_le_rel hy hz hy' hz' s (fun j ↦ .stepBoxUnion_single (p j)) (fun j ↦ .stepBoxUnion_single (q j)) (fun j _ ↦ hW j) .bottomStep .top .bottomStep (inf_le_left.trans bot_le)

theorem prod_measure_add_preimage_Ioi_le {S : Set (ℝ × ℝ)} {W : L}
    (hS : ∀ r s : ℝ × ℝ, r + s ∈ S → ∃ c₁ c₂, c₁ < r.1 + s.1 ∧ c₂ < r.2 + s.2 ∧ ∀ u v, c₁ < u → c₂ < v → (u, v) ∈ S)
    (hW : ∀ u v, (u, v) ∈ S → (y ⊞₂ z).step u ⊓ (y' ⊞₂ z').step v ≤ W) :
    ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).real ((fun r ↦ r.1 + r.2) ⁻¹' S) ≤ val W := by
  refine (measureReal_mono ?_).trans (h.prod_measure_countable_boxes_le hy hz hy' hz'
    (J := {r : ℚ × ℚ × ℚ × ℚ // ((r.1 + r.2.2.1 : ℝ), (r.2.1 + r.2.2.2 : ℝ)) ∈ S})
    (fun j ↦ ((j.1.1 : ℝ), (j.1.2.1 : ℝ))) (fun j ↦ ((j.1.2.2.1 : ℝ), (j.1.2.2.2 : ℝ))) fun j ↦ by simpa [pairedMeet] using ((le_inf ((inf_le_inf inf_le_left inf_le_left).trans (step_inf_le_box_step_add y z _ _))
      ((inf_le_inf inf_le_right inf_le_right).trans (step_inf_le_box_step_add y' z' _ _))).trans (hW _ _ j.2)))
  rintro ⟨r, s⟩ hr
  obtain ⟨c₁, c₂, h1, h2, hq⟩ := hS r s hr
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rat_le_add_gt h1
  obtain ⟨a', b', ha', hb', hab'⟩ := exists_rat_le_add_gt h2
  exact mem_iUnion.2 ⟨⟨(a, a', b, b'), hq _ _ hab hab'⟩, by simp [cat0_four_point_bound, Prod.le_def, ha, ha', hb, hb']⟩

end IndependentSublattices

end Shukta
end
open scoped ENNReal
noncomputable section
namespace Shukta
universe u
variable {R : Type} [CommRing R]
namespace RankedSubspaceSystem
open MetricCone

variable {M N : RankedSubspaceSystem.{u} R} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) {ι : Type} [Fintype ι]
open ContinuousValuedLattice ValuedFiltration

theorem isometric_hom_rel_eq (h : ∀ A : M.Sub ι, subspaceRank (M := N) (φ.app ι A) = subspaceRank A) (A B : M.Sub ι) :
    valuationDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = valuationDistance A B := by
  simp only [valuationDistance, ← SupHomClass.map_sup, ← InfHomClass.map_inf, lattice_val_eq_subspace_rank, h]

theorem isometric_hom_le_iff (h : ∀ A : M.Sub ι, subspaceRank (M := N) (φ.app ι A) = subspaceRank A) :
    Function.Injective (φ.app ι) := fun A B e ↦
  eq_of_valuation_distance_eq_zero (by rw [← isometric_hom_rel_eq φ h, e, valuation_distance_self])

theorem hom_map_iSup_eq {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  simp [← Finset.sup_univ_eq_iSup, map_finset_sup, Function.comp_def]


variable (h : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A)

theorem isometric_hom_map_innerProd_eq x y : conePairing (mapFiltration φ h x) (mapFiltration φ h y) = conePairing x y := map_filtration_pairing φ h x y

theorem isometric_hom_map_mean_eq x : (mapFiltration φ h x).slopeMoment = x.slopeMoment := by
  simp [slopeMoment, map_filtration_slope_measure]

theorem isometric_hom_orthog_iff {x y} : IsOppositeFiltration (mapFiltration φ h x) (mapFiltration φ h y) ↔ IsOppositeFiltration x y := by
  unfold IsOppositeFiltration
  rw [← map_filtration_convolution, ← map_filtration_zero φ h]
  exact (isometry_map_filtration φ h).injective.eq_iff

private theorem isometric_hom_step_filtration (S : M.Sub Unit) : unitStep (φ.app Unit S) = mapFiltration φ h (unitStep S) :=
  by unfold mapFiltration; rw [map_valuation_preserving_unit_step]; rfl

theorem isometric_hom_preserves_convolution {n n' x : M.F} (o : IsOppositeFiltration n n') (k : IsSplitAlongFiltration n n' x) :
    IsSplitAlongFiltration (mapFiltration φ h n) (mapFiltration φ h n') (mapFiltration φ h x) := fun a ↦ by
  simpa only [IsSplitElement, map_filtration_step, isometric_hom_step_filtration φ h, isometric_hom_map_innerProd_eq] using k a

theorem exists_preimage_filtration_of_steps {y : N.F} (hy : ∀ a, y.step a ∈ range (φ.app Unit)) :
    ∃ x : M.F, mapFiltration φ h x = y := by
  choose g hg using hy
  have hle {A B} (e : φ.app Unit A ≤ φ.app Unit B) : A ≤ B :=
    inf_eq_left.1 (isometric_hom_le_iff φ h (by rw [InfHomClass.map_inf, inf_eq_left.2 e]))
  have m := OrderHomClass.mono (φ.app Unit)
  have v A : val A = val (φ.app Unit A) := (h A).symm
  have an : Antitone g := fun a b hab ↦ hle (by rw [hg, hg]; exact y.anti hab)
  exact ⟨.ofSubspaceFamily g ⟨an, fun a ↦ le_antisymm (le_iInf₂ fun b hb ↦ an hb.le)
      (hle (by rw [hg a, y.left a]; exact le_iInf₂ fun b hb ↦ hg b ▸ m (iInf₂_le b hb))),
    top_unique (hle (by rw [TopHomClass.map_top, ← y.top]; exact iSup_le fun a ↦ hg a ▸ m (le_iSup g a))),
    bot_unique (hle (by rw [BotHomClass.map_bot, ← y.bot]; exact le_iInf fun a ↦ hg a ▸ m (iInf_le g a))),
    by simpa [v, hg] using y.integrable_pos_valuation_tail, by simpa [v, hg, Shukta.totalValuation] using y.integrable_neg_valuation_deficit⟩,
    ValuedFiltration.ext (funext hg)⟩
variable (M : RankedSubspaceSystem.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]

theorem gen_subspace_rank_eq (A : (M.gen 𝒰).Sub ι) : subspaceRank (M := M) ((M.generatedSubsystemInclusion 𝒰).app ι A) = subspaceRank A := rfl

theorem mem_range_gen_incl_iff {A : M.Sub ι} :
    A ∈ range ((M.generatedSubsystemInclusion 𝒰).app ι) ↔ A ∈ M.generatedSubspaceClosure 𝒰 ι := by
  rw [range_generated_inclusion]

theorem isGeneratedSubspace_mem_closure {A : M.Sub ι} (h : SubspaceSystem.IsGeneratedSubspace 𝒰 ι A) : A ∈ M.generatedSubspaceClosure 𝒰 ι := generated_mem_generated_closure h

variable {M 𝒰}
theorem exists_generated_preimage_of_gens {N : RankedSubspaceSystem.{u} R} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) {𝒱 : Set (M.Sub Unit)}
    {𝒰 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι}
    (hB : SubspaceSystem.IsGeneratedSubspace 𝒰 ι B) : ∃ A, SubspaceSystem.IsGeneratedSubspace 𝒱 ι A ∧ φ.app ι A = B :=
  φ.exists_generated_preimage_of_hom h hB

theorem gen_closure_eq_univ_of_surj_gens {𝒱 : Set ((M.gen 𝒰).Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.generatedSubsystemInclusion 𝒰).app Unit V = U) :
    (M.gen 𝒰).generatedSubspaceClosure 𝒱 ι = univ :=
  eq_univ_of_univ_subset <| generated_subsystem_closure_eq_univ (M := M) (ι := ι) ▸ generatedSubspaceClosure.mono fun W hW ↦
    let ⟨V, hV, e⟩ := h _ hW; generated_inclusion_preserves_rank.injective_app_of_rank_preserving e ▸ generated_mem_generated_closure (.gen hV)
end RankedSubspaceSystem

namespace RelativeRankSubspaceSystem
variable (M : RelativeRankSubspaceSystem.{u} R) {ι : Type} [Fintype ι]

theorem rel_sup_sup_le_add (A A' B B' : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' :=
  RelativeRankTheory.rel_sup_sup_le_add M A A' B B'

theorem rel_inf_inf_le_add (A A' B B' : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' :=
  RelativeRankTheory.rel_inf_inf_le_add M A A' B B'

theorem rel_le_of_le_of_ge {A A' B B' : M.toSubspaceSystem.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  RelativeRankTheory.rel_le_of_le_of_ge M hA hB

theorem rel_le_add_rel_sup_inf {P P' Q X : M.toSubspaceSystem.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  rw [← M.rel_sup_right_eq ((X ⊔ P') ⊓ Q) P']
  exact (M.rel_triangle_bound _ _ _).trans <| add_le_add ((M.rel_eq_of_inf_eq (by rw [inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc, inf_sup_self, sup_comm])).trans_le <|
    (M.rel_le_rel_of_left_le hX _).trans (M.rel_sup_sup_le P P' Q)) le_rfl

/-- An antitone subspace curve of finite total variation contains a nontrivial subinterval of arbitrarily small relative rank. -/
theorem exists_subinterval_rel_le {P : ℝ → M.toSubspaceSystem.Sub ι} (hP : Antitone P) {s t} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  by_contra! hcon
  have hCardNatPos : (0 : ℝ) < n := by rcases n with _ | n; simp at hn; positivity
  set d := (t - s) / n
  have hd := div_pos (sub_pos.2 hst) hCardNatPos
  have hnd : n * d = t - s := mul_div_cancel₀ _ hCardNatPos.ne'
  have key (k : ℕ) (hk : k ≤ n) : k * ε ≤ M.rel (P s) (P (s + k * d)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k : ℝ) + 1) * d ≤ n * d := by gcongr; exact_mod_cast hk
      have h2 : s ≤ s + k * d := le_add_of_nonneg_right (by positivity)
      push_cast
      rw [M.rel_add (hP (by linarith)) (hP h2), add_one_mul]
      exact add_le_add (ih (by omega)) (hcon _ _ h2 (by linarith) (by linarith)).le
  exact not_le.2 hn (by simpa [hnd] using key n le_rfl)

def IsReductionCompatible {α : Type} (l : Filter α) (A B : α → M.toSubspaceSystem.Sub ι) :=
  Tendsto (fun x ↦ M.rel (A x) (B x)) l (𝓝 0)

namespace IsReductionCompatible
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toSubspaceSystem.Sub ι}

theorem relTendsto_of_le_tendsto_zero {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) : M.IsReductionCompatible l A B :=
  tendsto_nhds_bot_mono hf h

theorem propagate_equality_of_le (h : ∀ᶠ x in l, A x ≤ B x) : M.IsReductionCompatible l A B :=
  relTendsto_of_le_tendsto_zero tendsto_const_nhds (h.mono fun _ hx ↦ (M.rel_eq_zero_of_le hx).le)

theorem trans (h : M.IsReductionCompatible l A B) (h' : M.IsReductionCompatible l B C) : M.IsReductionCompatible l A C :=
  relTendsto_of_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ ↦ M.rel_triangle_bound _ _ _)

theorem mono (h : M.IsReductionCompatible l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) :
    M.IsReductionCompatible l A B :=
  relTendsto_of_le_tendsto_zero h ((hA.and hB).mono fun _ hx ↦ M.rel_le_of_le_of_ge hx.1 hx.2)

theorem join_closed (h : M.IsReductionCompatible l A A') (h' : M.IsReductionCompatible l B B') :
    M.IsReductionCompatible l (fun x ↦ A x ⊔ B x) fun x ↦ A' x ⊔ B' x :=
  relTendsto_of_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ ↦ M.rel_sup_sup_le_add _ _ _ _)

theorem meet_closed (h : M.IsReductionCompatible l A A') (h' : M.IsReductionCompatible l B B') :
    M.IsReductionCompatible l (fun x ↦ A x ⊓ B x) fun x ↦ A' x ⊓ B' x :=
  relTendsto_of_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ ↦ M.rel_inf_inf_le_add _ _ _ _)

theorem relTendsto_sup_left (h : M.IsReductionCompatible l A C) (h' : M.IsReductionCompatible l B C) : M.IsReductionCompatible l (fun x ↦ A x ⊔ B x) C := by
  simpa only [sup_idem] using join_closed h h'

theorem relTendsto_inf_right (h : M.IsReductionCompatible l A B) (h' : M.IsReductionCompatible l A C) : M.IsReductionCompatible l A fun x ↦ B x ⊓ C x := by
  simpa only [inf_idem] using meet_closed h h'

theorem relTendsto_finset_sup_left {J : Type*} {s : Finset J} {F : J → α → M.toSubspaceSystem.Sub ι}
    (h : ∀ j ∈ s, M.IsReductionCompatible l (F j) C) : M.IsReductionCompatible l (fun x ↦ s.sup fun j ↦ F j x) C := by
  simpa only [← Finset.sup_apply] using Finset.sup_induction (p := (M.IsReductionCompatible l · C))
    (propagate_equality_of_le (.of_forall fun _ ↦ bot_le)) (fun _ h _ h' ↦ relTendsto_sup_left h h') h

theorem relTendsto_finset_inf_right {J : Type*} {s : Finset J} {F : J → α → M.toSubspaceSystem.Sub ι}
    (h : ∀ j ∈ s, M.IsReductionCompatible l A (F j)) : M.IsReductionCompatible l A fun x ↦ s.inf fun j ↦ F j x := by
  simpa only [← Finset.inf_apply] using Finset.inf_induction (p := (M.IsReductionCompatible l A ·))
    (propagate_equality_of_le (.of_forall fun _ ↦ le_top)) (fun _ h _ h' ↦ relTendsto_inf_right h h') h
end IsReductionCompatible
end RelativeRankSubspaceSystem

namespace CompleteRelativeRankSystem
variable (M : CompleteRelativeRankSystem.{u} R) {ι : Type} [Fintype ι] {A B : M.toSubspaceSystem.Sub ι}

theorem le_of_rel_le_forall_pos (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem closed_superlevel_of_degree_usc {α : Type} {l : Filter α} [l.NeBot]
    (h : M.toRelativeRankSubspaceSystem.IsReductionCompatible l (fun _ ↦ A) fun _ ↦ B) : A ≤ B :=
  M.strict (tendsto_const_nhds_iff.mp h)
end CompleteRelativeRankSystem

end Shukta
end
noncomputable section
namespace Shukta
open MetricCone
universe u

variable {R : Type} [CommRing R]

/-- Closed subspace family or integral shifted-lattice system equipped with closed subspaces, scaling shifts, and inverse limits. -/
structure SubspaceSystem.ClosedSubspaceSystem {M : SubspaceSystem.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.pullbackTensorValuation t ∈ 𝒲 ι
open SubspaceSystem in
theorem SubspaceSystem.isClosedFamily_generatedSubspaces {M : SubspaceSystem.{u} R} (𝒰 : Set (M.Sub Unit)) :
    ClosedSubspaceSystem fun ι _ ↦ {S | IsGeneratedSubspace 𝒰 ι S} :=
  ⟨fun ι _ ↦ IsGeneratedSubspace.bot ι, fun _ a _ b ↦ IsGeneratedSubspace.inf a b, fun _ a _ b ↦ IsGeneratedSubspace.sup a b,
    fun t _ a ↦ IsGeneratedSubspace.map t a, fun t _ b ↦ IsGeneratedSubspace.comap t b⟩
theorem RankedSubspaceSystem.isClosedFamily_generatedClosure {M : RankedSubspaceSystem.{u} R} (𝒰 : Set (M.Sub Unit)) : SubspaceSystem.ClosedSubspaceSystem fun ι _ ↦ M.generatedSubspaceClosure 𝒰 ι := by
  simp only [← RankedSubspaceSystem.range_generated_inclusion]
  exact ⟨fun _ _ ↦ ⟨⊥, rfl⟩, by rintro _ _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩; exact ⟨A ⊓ B, rfl⟩, by rintro _ _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩; exact ⟨A ⊔ B, rfl⟩,
    by rintro _ _ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, rfl⟩, by rintro _ _ _ _ t _ ⟨A, rfl⟩; exact ⟨A.pullbackTensorValuation t, rfl⟩⟩

namespace SubspaceSystem.ClosedSubspaceSystem
variable {M : SubspaceSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubspaceSystem.ClosedSubspaceSystem 𝒲)
include c
private theorem top_mem_closedFamily ι [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
/-- Sublattice of unit subspaces extracted from a closed subspace family. -/
private def unitSublattice : Sublattice (M.Sub Unit) :=
  ⟨𝒲 Unit, fun _ a _ b ↦ c.sup _ a _ b, fun _ a _ b ↦ c.inf _ a _ b⟩
end SubspaceSystem.ClosedSubspaceSystem

namespace SubspaceSystem.Sub
variable {M : SubspaceSystem.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem mem_subspaceTensorBox_iff {S : M.Sub ι} {T} {x : ι × κ → M.W} :
    x ∈ (S.subspaceTensorBox T).1 ↔ (∀ k, (fun i ↦ x (i, k)) ∈ S.1) ∧ ∀ i, (fun k ↦ x (i, k)) ∈ T.1 := by
  refine Submodule.mem_inf.trans (and_congr mem_indexed_subspace_product (mem_subspace_pullback.trans (mem_indexed_subspace_product.trans ?_)))
  refine forall_congr' fun i ↦ iff_of_eq (congrArg (· ∈ T.1) (funext fun k ↦ ?_))
  refine (generated_subspace_action_apply _ x (k, i)).trans ((Fintype.sum_eq_single (i, k) fun q hq ↦ ?_).trans ?_)
  · simp [show (k, i) ≠ q.swap from fun e ↦ hq (by rw [← Prod.swap_swap q, ← e]; rfl)]
  · simp
private theorem indexed_prod_inf_unit_eq V (U : M.Sub Unit) :
    (indexedSubspaceProduct fun i ↦ V i ⊓ U) = indexedSubspaceProduct V ⊓ U.pow (Unit × κ) := by
  rw [indexed_subspace_product_inf V fun _ ↦ U]
  congr 1
  refine ext fun x ↦ (mem_indexed_subspace_product.trans ?_).trans mem_subspace_coordinate_power.symm
  exact ⟨fun h p ↦ h p.2, fun h j ↦ h ((), j)⟩

end SubspaceSystem.Sub

namespace RankedSubspaceSystem
variable {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open SubspaceSystem Sub
private theorem rank_tensorBox_comm (S : M.Sub ι) (T : M.Sub κ) :
    subspaceRank (M := M) (T.subspaceTensorBox S) = subspaceRank (M := M) (S.subspaceTensorBox T) := by
  rw [← rank_reindex_subspace (Equiv.prodComm ι κ) _]
  exact congrArg _ (Sub.ext fun x ↦ mem_subspaceTensorBox_iff.trans (and_comm.trans ((mem_pullback_reindex_matrix (f := Prod.swap)).trans mem_subspaceTensorBox_iff).symm))
private theorem rank_tensorBox_unit_eq_inf_pow (S : M.Sub ι) (U : M.Sub Unit) :
    subspaceRank (M := M) (S.subspaceTensorBox U) = subspaceRank (M := M) (S ⊓ U.pow ι) := by
  rw [← rank_reindex_subspace (Equiv.prodPUnit ι).symm _]
  refine congrArg _ (Sub.ext fun x ↦ mem_subspaceTensorBox_iff.trans (Iff.trans ?_
    (mem_pullback_reindex_matrix.trans (Submodule.mem_inf.trans (and_congr Iff.rfl mem_subspace_coordinate_power))).symm))
  exact ⟨fun h ↦ ⟨h.1 (), h.2⟩, fun h ↦ ⟨fun _ ↦ h.1, h.2⟩⟩
end RankedSubspaceSystem

open RankedSubspaceSystem in
def RankedSubspaceSystem.Indep (M : RankedSubspaceSystem.{u} R) (𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ otherFamily κ,
    subspaceRank (M := M) (S.subspaceTensorBox T) = subspaceRank S * subspaceRank T

namespace RankedSubspaceSystem.Indep
variable {M : RankedSubspaceSystem.{u} R} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 otherFamily) : M.Indep otherFamily 𝒲 := by
  intro ι κ _ _ S hS T hT
  rw [← rank_tensorBox_comm, h T hT S hS, mul_comm]
variable (h : M.Indep 𝒲 otherFamily) (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) (c' : SubspaceSystem.ClosedSubspaceSystem otherFamily)
include h c c'
/-- Meet of a subspace with a power of an independent unit subspace multiplies their ranks. -/
theorem rank_inf_pow_eq_mul_of_indep {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ otherFamily Unit) :
    subspaceRank (M := M) (S ⊓ U.pow ι) = subspaceRank S * subspaceRank U := by
  rw [← rank_tensorBox_unit_eq_inf_pow]
  exact h S hS U hU
open SubspaceSystem in
private theorem map_inf_pow_eq_of_indep {μ : Type} [Fintype μ] {A : M.Sub μ} (hA : A ∈ 𝒲 μ) {U}
    (hU : U ∈ otherFamily Unit) t : (A ⊓ U.pow μ).map t = A.map t ⊓ U.pow ι := by
  refine eq_of_le_of_rank_ge (le_inf (Sub.subspace_map_mono t inf_le_left) ((Sub.subspace_map_mono t inf_le_right).trans (Sub.matrix_map_pow_le t U))) (le_of_eq ?_)
  have e1 := rank_eq_matrix_image_add_kernel t (A ⊓ U.pow μ)
  have e2 := rank_eq_matrix_image_add_kernel t A
  rw [inf_right_comm, rank_inf_pow_eq_mul_of_indep h c c' (c.inf A hA _ (c.comap t ⊥ (c.bot ι))) hU,
    rank_inf_pow_eq_mul_of_indep h c c' hA hU] at e1
  rw [rank_inf_pow_eq_mul_of_indep h c c' (c.map t A hA) hU]
  linear_combination e1 - subspaceRank U * e2
open SubspaceSystem in
/-- Matrix span distributes over meeting every input subspace with an independent unit subspace. -/
theorem matrixSup_inf_unit_eq_of_indep (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ otherFamily Unit) : Sub.matrixSupSubspace v (fun i ↦ V i ⊓ U) = Sub.matrixSupSubspace v V ⊓ U.pow ι := by
  rw [Sub.subspace_restrict_le, Sub.subspace_restrict_le, Sub.indexed_prod_inf_unit_eq]
  refine map_inf_pow_eq_of_indep h c c' ?_ hU _
  rw [Sub.indexed_product_eq_inf_pullbacks]
  exact Finset.inf_induction (ClosedSubspaceSystem.top_mem_closedFamily c _) (fun _ a _ b ↦ c.inf _ a _ b) fun j _ ↦ c.comap _ _ (hV j)
variable {y y' z z' : M.F} (hm : M.totalValuation = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit)
  (hz : ∀ a, z.step a ∈ otherFamily Unit)
include hm hy hz
open ValuedFiltration Measure
open ValuedFiltration in
theorem joint_measure_convolution_compat (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ otherFamily Unit) :
    jointSlopeMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).map fun p ↦ p.1 + p.2 := by
  have H : IndependentSublattices (SubspaceSystem.ClosedSubspaceSystem.unitSublattice c) (SubspaceSystem.ClosedSubspaceSystem.unitSublattice c') :=
  ⟨c.bot Unit, SubspaceSystem.ClosedSubspaceSystem.top_mem_closedFamily c Unit, c'.bot Unit, SubspaceSystem.ClosedSubspaceSystem.top_mem_closedFamily c' Unit,
    fun U hU V hV ↦ by simpa only [SubspaceSystem.Sub.subspace_pow_unit_eq, lattice_val_eq_subspace_rank] using rank_inf_pow_eq_mul_of_indep h c c' hU hV⟩
  refine measure_prod_eq_of_marginals_and_tails ?_ ?_ (fun c c' ↦ ?_) fun c c' ↦ ?_
  · rw [map_map measurable_fst measurable_add, joint_slope_fst_map_eq_slope_measure, slope_measure_box_eq_map_add, H.jointMeasure_eq_prod_of_indep hy hz,
        ← joint_slope_fst_map_eq_slope_measure y y',
      ← joint_slope_fst_map_eq_slope_measure z z', map_prod_map _ _ measurable_fst measurable_fst,
      map_map measurable_add (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [map_map measurable_snd measurable_add, joint_slope_snd_map_eq_slope_measure, slope_measure_box_eq_map_add, H.jointMeasure_eq_prod_of_indep hy' hz',
        ← joint_slope_snd_map_eq_slope_measure y y',
      ← joint_slope_snd_map_eq_slope_measure z z', map_prod_map _ _ measurable_snd measurable_snd,
      map_map measurable_add (measurable_snd.prodMap measurable_snd)]
    rfl
  · rw [map_measureReal_apply measurable_add (measurableSet_Ioi.prod measurableSet_Ioi), joint_slope_real_Ici_prod_Ici]
    exact H.prod_measure_add_preimage_Ioi_le hy hz hy' hz' (fun r s hr ↦ ⟨c, c', hr.1, hr.2, fun _ _ h1 h2 ↦ ⟨h1, h2⟩⟩) fun u v huv ↦
      inf_le_inf ((y ⊞₂ z).anti (le_of_lt huv.1)) ((y' ⊞₂ z').anti (le_of_lt huv.2))
  · rw [map_measureReal_apply measurable_add ((measurableSet_Ioi.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod measurableSet_Ioi)), jointMeasure_union_rays_eq_val_sup]
    refine H.prod_measure_add_preimage_Ioi_le hy hz hy' hz' (fun r s hr ↦ ?_) fun u v huv ↦ ?_
    · rcases hr with ⟨hc, -⟩ | ⟨-, hc⟩
      exacts [⟨c, r.2 + s.2 - 1, hc, by linarith, fun u v hu _ ↦ Or.inl ⟨hu, mem_univ _⟩⟩, ⟨r.1 + s.1 - 1, c', by linarith, hc, fun u v _ hv ↦ Or.inr ⟨mem_univ _, hv⟩⟩]
    · rcases huv with ⟨hc, -⟩ | ⟨-, hc⟩
      exacts [le_sup_of_le_left (inf_le_left.trans ((y ⊞₂ z).anti (le_of_lt hc))), le_sup_of_le_right (inf_le_right.trans ((y' ⊞₂ z').anti (le_of_lt hc)))]
theorem dist_sq_convolve_eq_add_of_indep (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ otherFamily Unit)
    (h0 : y.slopeMoment = y'.slopeMoment) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have one (x x' : M.F) : Integrable (fun p : ℝ × ℝ ↦ p.1 - p.2) (jointSlopeMeasure x x') :=
    ((memLp_fst_joint_slope_measure x x').sub (memLp_snd_joint_slope_measure x x')).integrable one_le_two
  have sq (x x' : M.F) : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (jointSlopeMeasure x x') :=
    ((memLp_fst_joint_slope_measure x x').sub (memLp_snd_joint_slope_measure x x')).integrable_sq
  have zero : ∫ p : ℝ × ℝ, p.1 - p.2 ∂jointSlopeMeasure y y' = 0 := by
    rw [integral_sub ((memLp_fst_joint_slope_measure y y').integrable one_le_two) ((memLp_snd_joint_slope_measure y y').integrable one_le_two),
      ← slope_moment_eq_integral_fst, ← slope_moment_eq_integral_snd, h0, sub_self]
  simp only [dist_sq_eq_slope_difference_moment]
  rw [joint_measure_convolution_compat h c c' hm hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm, add_sq', mul_assoc]
  rw [integral_add ?_ (((one y y').mul_prod (one z z')).const_mul 2),
    integral_add ((sq y y').comp_fst _) ((sq z z').comp_snd _),
    integral_const_mul, integral_prod_mul (fun p : ℝ × ℝ ↦ p.1 - p.2) (fun p : ℝ × ℝ ↦ p.1 - p.2), zero,
    integral_fun_fst (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2), integral_fun_snd (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2),
    joint_slope_measure_real_univ, joint_slope_measure_real_univ, show Shukta.totalValuation (M.Sub Unit) = 1 from hm]
  · simp
  · exact ((sq y y').comp_fst _).add ((sq z z').comp_snd _)
end RankedSubspaceSystem.Indep

/-- Disjointly supported generated subspace families are independent in rank. -/
theorem HasIndependentSupports.indep_generated_of_disjoint_supports {N : Type} [AlphabetFamily N] [DecidableEq N] {K} [Field K]
    {M : RankedSubspaceSystem.{u} K} {Q : IndexedPartitionFiltration N → Prop} {F : IndexedPartitionFiltration N → M.F} (h : HasIndependentSupports Q F)
    {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ ↦ {S | SubspaceSystem.IsGeneratedSubspace (supportedStepSet Q F I) ι S})
      fun ι _ ↦ {S | SubspaceSystem.IsGeneratedSubspace (supportedStepSet Q F I') ι S} :=
  fun S hS T hT ↦ h I I' hd S T hS hT

end Shukta
end
end
@[expose] public section

noncomputable section
namespace Shukta
open HasSpliceSupportBounds PartitionSupport Finset
namespace StabilizerSubgroups

/-- Renamings supported on disjoint coordinate finsets commute. -/
theorem renaming_comm_of_disjoint {g h : Equiv.Perm (ConfigSpace RichIndex)} {S T : Finset RichIndex} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  cases' hg with a a'
  cases' hh with b b'
  ext ω n
  have := a' _ _ (complCoord_le_coord_of_disjoint hd.symm (b ω))
  have := b' _ _ (complCoord_le_coord_of_disjoint hd (a ω))
  by_cases n ∈ S <;> by_cases n ∈ T <;> simp_all [coordPartition_iff, complCoordPartition_iff, disjoint_left.1 hd]

/-- Subgroup of finite renamings stabilizing the intersection coordinates and acting outside the difference set. -/
def interSupportStabilizer I I' S :=
  partitionStabilizer (coordPartition (I ∩ I')) ⊓ (renamingSubgroup (S \ (I \ I'))).subgroupOf _

end StabilizerSubgroups
open CompleteCAT0Space StabilizerSubgroups MulAction

variable {X : Type} [MetricSpace X] [CompleteCAT0Space X] [MulAction (finiteRenamingGroup RichIndex) X] [IsIsometricSMul (finiteRenamingGroup RichIndex) X]

/-- Set of fixed points of the partition stabilizer subgroup acting on a metric space. -/
abbrev partitionFixedPoints (X : Type) [MulAction (finiteRenamingGroup RichIndex) X] Z := MulAction.fixedPoints (partitionStabilizer Z) X
private theorem isClosedConvex_subgroup_fixedPoints (h : (fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) (H : Subgroup (finiteRenamingGroup RichIndex)) :
    IsNonemptyClosedGeodesicConvex (fixedPoints H X) := by
  have : IsIsometricSMul H X := ⟨fun g ↦ isometry_smul X (g : finiteRenamingGroup RichIndex)⟩
  exact closed_geodesic_convex_fixedPoints ⟨_, fun g ↦ h.some_mem g⟩
theorem isClosedConvex_partitionFixedPoints (h : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) (Z : ConstraintTerm RichIndex) : IsNonemptyClosedGeodesicConvex (partitionFixedPoints X Z) :=
  isClosedConvex_subgroup_fixedPoints h (partitionStabilizer Z)
private theorem dist_move_le_four_mul_of_conj_fix {H : Subgroup (finiteRenamingGroup RichIndex)} (hH : IsNonemptyClosedGeodesicConvex (fixedPoints H X))
    {g s} {p q} (comm : ∀ h ∈ H, s * h = h * s) (hp : s • p = p) (hq : (s * g * s⁻¹) • q = q) :
    dist (g • q) q ≤ 4 * dist (proj (fixedPoints H X) p) q := by
  set q'' := proj (fixedPoints H X) p
  have hs : s • q'' = q'' :=
    eq_proj_of_dist_le hH (fun h ↦ by rw [Subgroup.smul_def, smul_smul, ← comm _ h.2, mul_smul]; exact congrArg _ (proj_mem_closed_geodesic_convex hH p h))
      (by rw [← dist_smul s p q'', hp])
  have h1 := dist_triangle (s • q) (s • q'') q
  have h2 := dist_triangle ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) (s • q)
  rw [dist_smul, hs, dist_comm q] at h1
  rw [dist_smul, hq, ← mul_smul, inv_mul_cancel_right, mul_smul, dist_smul, dist_comm q] at h2
  linarith
omit [MetricSpace X] [CompleteCAT0Space X] [IsIsometricSMul (finiteRenamingGroup RichIndex) X] in
theorem partitionFixedPoints_empty_eq_all : partitionFixedPoints X (coordPartition ∅) = MulAction.fixedPoints (finiteRenamingGroup RichIndex) X :=
  Set.ext fun _ ↦ ⟨fun hp g ↦ hp ⟨g, fun _ ↦ coordPartition_iff.2 (by simp)⟩, (· ·)⟩
/-- CAT(0) distance squared to intersection fixed points is bounded by the sum of squared distances to each factor. -/
theorem dist_sq_proj_inter_le_add (h : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) I I' p :
    dist p (proj (partitionFixedPoints X (coordPartition (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (partitionFixedPoints X (coordPartition I)) p) ^ 2 + dist p (proj (partitionFixedPoints X (coordPartition I')) p) ^ 2 := by
  have hp := proj_mem_closed_geodesic_convex (isClosedConvex_partitionFixedPoints h (coordPartition I')) p
  generalize proj (partitionFixedPoints X (coordPartition I')) p = p' at hp ⊢
  have c := isClosedConvex_subgroup_fixedPoints h
  refine (pow_le_pow_left₀ dist_nonneg (dist_proj_le_dist_of_mem (c _) p ?_) 2).trans (dist_sq_proj_le_dist_sq_add_residual (c _) p _)
  have ne : (⋂ S, fixedPoints (interSupportStabilizer I I' S) X).Nonempty := ⟨_, Set.mem_iInter.2 fun S g ↦ h.some_mem g⟩
  have hK := IsNonemptyClosedGeodesicConvex.geodesic_convex_iInter (fun S ↦ c _) ne
  have lim := (tendsto_iff_dist_tendsto_zero.1 (tendsto_proj_antitone_iInter (c <| interSupportStabilizer I I' ·)
    (fun _ _ hST x hx g ↦ hx ⟨g, g.2.1, g.2.2.mono (sdiff_le_sdiff_right hST)⟩) ne p')).const_mul 4
  rw [mul_zero] at lim
  have hq' : proj (⋂ S, fixedPoints (interSupportStabilizer I I' S) X) p' ∈ partitionFixedPoints X (coordPartition (I ∩ I')) := by
    refine fun ⟨⟨g, B, hB⟩, hg⟩ ↦ dist_le_zero.1 (ge_of_tendsto' lim fun S ↦ ?_)
    obtain ⟨σ, hsize, hinv, hdisj, hfix⟩ := exists_disjoint_label_involution (I \ I') (I' ∪ S ∪ B)
    obtain ⟨t, ht, -, hC⟩ := exists_renaming_of_coord_perm σ (congrArg (· + 2) <| hsize ·) _ hfix
    simp only [disjoint_union_right] at hdisj
    obtain ⟨⟨⟨d1, d2⟩, d3⟩, -⟩ := hdisj
    let s : finiteRenamingGroup RichIndex := ⟨t, _, ht⟩
    have hs' : s ∈ partitionStabilizer (coordPartition I') := fun ω ↦ complCoord_le_coord_of_disjoint (disjoint_union_left.2 ⟨sdiff_disjoint, d1⟩) (ht.1 ω)
    have hs : s ∈ partitionStabilizer (coordPartition (I ∩ I')) := fun ω ↦ coordPartition_anti inter_subset_right (hs' ω)
    refine dist_move_le_four_mul_of_conj_fix (c _) (fun h hh ↦ Subtype.ext (renaming_comm_of_disjoint ht hh.2
      (disjoint_union_left.2 ⟨disjoint_sdiff, d2.mono_right sdiff_subset⟩)))
      (hp ⟨s, hs'⟩) (Set.mem_iInter.1 (proj_mem_closed_geodesic_convex hK p') (B.image σ) ⟨_, Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hs hg) (inv_mem hs),
        (renaming_conjugate_of_move_eq hB (hC B).1 (hC B).2).mono fun x hx ↦ mem_sdiff.2 ⟨hx, fun h' ↦ ?_⟩⟩⟩)
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    exact disjoint_left.1 d3 (mem_image.2 ⟨_, h', DFunLike.congr_fun hinv n⟩) hn
  rwa [proj_eq_of_proj_superset_mem (isClosedConvex_partitionFixedPoints h (coordPartition I)) hK (Set.subset_iInter fun S x hx g ↦ hx ⟨g, fun ω ↦
    coordPartition_iff.2 fun n hn ↦ by have := g.2.1 ω; have := g.2.2.1 ω; by_cases n ∈ I' <;> simp_all [coordPartition_iff, complCoordPartition_iff]⟩) fun g ↦ hq' ⟨g, fun ω ↦ coordPartition_anti inter_subset_left (g.2 ω)⟩]
/-- Distance to the fixed-point set of a partition stabilizer is bounded by the supremum orbit displacement. -/
theorem dist_proj_fixedPoints_le_sup_disp (h : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) Z p r
    (hr : ∀ g ∈ partitionStabilizer Z, dist (g • p) p ≤ r) : dist p (proj (partitionFixedPoints X Z) p) ≤ r := by
  have : IsIsometricSMul (partitionStabilizer Z) X := ⟨fun g ↦ isometry_smul X (g : finiteRenamingGroup RichIndex)⟩
  obtain ⟨q, hq, hd⟩ := exists_fixed_point_of_bounded_orbit (G := partitionStabilizer Z) p r fun g ↦ hr g g.2
  exact (dist_proj_le_dist_of_mem (isClosedConvex_partitionFixedPoints h Z) p hq).trans (dist_comm p q ▸ hd)

end Shukta
open MeasureTheory Filter Topology
namespace Shukta
open MetricCone
universe u

variable {N : Type} [AlphabetFamily N] [DecidableEq N]

/-- General model of Gaussian filtrations over an arbitrary alphabet family with independence, convolution, and prime defect bounds. -/
structure GaussianModel (N : Type) [AlphabetFamily N] [DecidableEq N] where
  M : RankedSubspaceSystem.{0} ℚ
  mass : M.totalValuation = 1
  F : IndexedPartitionFiltration N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → IndexedPartitionFiltration N) (a : κ → ℝ)
    (g : Equiv.Perm (ConfigSpace N)), (∀ i, (x i).ShiftedLatticeFiltration) → IsFiniteRenaming g →
    RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (F ((x i).move g)).step (a i)) =
      RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (F (x i)).step (a i))
  normal : HasGaussianPairLaw IndexedPartitionFiltration.ShiftedLatticeFiltration F
  add : ∀ (I I' : Finset N) (x x' : IndexedPartitionFiltration N), x.ShiftedLatticeFiltration → x'.ShiftedLatticeFiltration → x.IsSupportedFiltration I → x'.IsSupportedFiltration I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : HasIndependentSupports IndexedPartitionFiltration.ShiftedLatticeFiltration F
  Δ : ℕ → FiltrationFunctional N
  primeDefectBounds : HasPrimeDefectBounds IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional F) Δ

/-- Converts a binary Gaussian model into a general Gaussian model specialized to the binary index. -/
def BinaryGaussianModel.toGaussianModel (m : BinaryGaussianModel) : GaussianModel BinaryIndex :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.primeDefectBounds⟩

/-- Predicate asserting that a ranked subspace system and filtration map realize a given filtration degree functional. -/
structure IsDegreeRealization (Q : IndexedPartitionFiltration N → Prop) (J : FiltrationFunctional N) (M : RankedSubspaceSystem.{0} ℚ) (F : IndexedPartitionFiltration N → M.F) : Prop where
  mass : M.totalValuation = 1
  zero : F IndexedPartitionFiltration.inducedConstruction = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ), s.IsAdmissibleInput Q → integralDegreeFunctional F s = J s

/-- Set of all unit subspaces appearing as filtration steps of admissible inputs. -/
def stepSubspaceImage {K} [Field K] {M : RankedSubspaceSystem.{u} K} (Q : IndexedPartitionFiltration N → Prop) (F : IndexedPartitionFiltration N → M.F) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
/-- Family of unit subspaces indexed by admissible filtrations paired with real thresholds. -/
def indexedStepFamily {K} [Field K] {M : RankedSubspaceSystem.{u} K} (Q : IndexedPartitionFiltration N → Prop) (F : IndexedPartitionFiltration N → M.F)
    (p : {x // Q x} × ℝ) := (F p.1.1).step p.2

open ProbabilityTheory Set Real

open OrderDual in
theorem le_measureReal_Ici_of_forall_lt (μ : Measure ℝ) [IsFiniteMeasure μ] {t c}
    (h : ∀ c' < c, t ≤ μ.real (Ici c')) : t ≤ μ.real (Ici c) := by
  have hs : ⋂ r > toDual c, Ici (ofDual r) = Ici c := by
    ext
    simp [OrderDual.forall, forall_lt_imp_le_iff_le_of_dense]
  have := tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝᵒᵈ ↦ Ici (ofDual r))
    (a := toDual c) (fun _ _ ↦ measurableSet_Ici.nullMeasurableSet)
    (fun _ _ _ hij ↦ Ici_subset_Ici.2 hij)
    ⟨toDual (c - 1), sub_one_lt c, measure_ne_top _ _⟩
  rw [hs] at this
  exact ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp this)
    (eventually_nhdsWithin_of_forall fun r hr ↦ h _ hr)

/-- Two finite Borel measures on ℝ whose shifted upper tails dominate each other are equal. -/
theorem measure_real_eq_of_upper_tail_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c c', c < c' → μ.real (Ici c') ≤ ν.real (Ici c))
    (h' : ∀ c c', c < c' → ν.real (Ici c') ≤ μ.real (Ici c)) : μ = ν :=
  Measure.ext_of_Ici μ ν fun c ↦ by
  rw [← ofReal_measureReal, ← ofReal_measureReal, (le_measureReal_Ici_of_forall_lt ν fun c' hc' ↦ h c' c hc').antisymm
    (le_measureReal_Ici_of_forall_lt μ fun c' hc' ↦ h' c' c hc')]

/-- Two random variables with matching moment generating functions and finite exponential moments have the same distribution. -/
theorem map_eq_of_mgf_eq_integrable {Ω Ω'} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ'] {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Measurable X)
    (hY : Measurable Y)
    (int : ∀ t, Integrable (fun ω ↦ Real.exp (t * X ω)) μ) (h : mgf X μ = mgf Y μ') :
    μ.map X = μ'.map Y := Measure.ext_of_complexMGF_eq hX.aemeasurable hY.aemeasurable
    (funext fun _ ↦ eqOn_complexMGF_of_mgf h (by simp [integrableExpSet, int]))

/-- Bivariate moment generating function of a measure on ℝ². -/
def bivariateMgf (ν : Measure (ℝ × ℝ)) s t := ∫ p, Real.exp (s * p.1 + t * p.2) ∂ν

/-- Predicate stating that all bivariate exponential moments of a measure on ℝ² are integrable. -/
def HasFiniteBivariateMgf (ν : Measure (ℝ × ℝ)) :=
  ∀ s t : ℝ, Integrable (fun p : ℝ × ℝ ↦ Real.exp (s * p.1 + t * p.2)) ν

theorem hasFiniteBivariateMgf_of_marginals {ν}
    (h₁ : ∀ s, Integrable (fun p : ℝ × ℝ ↦ exp (s * p.1)) ν)
    (h₂ : ∀ t, Integrable (fun p : ℝ × ℝ ↦ exp (t * p.2)) ν) : HasFiniteBivariateMgf ν := by
  refine fun s t ↦ ((h₁ (2 * s)).add (h₂ (2 * t))).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  simp [two_mul, add_mul, exp_add]
  nlinarith [sq_nonneg (exp (s * p.1) - exp (t * p.2)), exp_pos (s * p.1), exp_pos (t * p.2)]

/-- The bivariate moment generating function is real-analytic along every affine line in ℝ². -/
theorem HasFiniteBivariateMgf.bivariateMgf_analyticOnNhd_line {ν : Measure (ℝ × ℝ)} (h : HasFiniteBivariateMgf ν) u v :
    AnalyticOnNhd ℝ (fun τ ↦ bivariateMgf ν (1 + τ * u) (1 + τ * v)) univ := by
  set f : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  set X : ℝ × ℝ → ℝ := fun p ↦ u * p.1 + v * p.2
  have hf : Integrable (fun p ↦ exp (f p)) ν := by simpa [f] using h 1 1
  rcases eq_zero_or_neZero ν with rfl | hν
  · simpa [bivariateMgf] using analyticOnNhd_const
  have hScaledSetEquality : integrableExpSet X (ν.tilted f) = univ := eq_univ_of_forall fun τ ↦
    (integrable_tilted_iff hf _).2 ((h (1 + τ * u) (1 + τ * v)).congr (ae_of_all _ fun p ↦ by
      simp only [smul_eq_mul, f, X, ← exp_add]
      ring_nf))
  convert ((analyticOnNhd_const (v := ∫ p, exp (f p) ∂ν)).mul
    (analyticOnNhd_mgf (X := X) (μ := ν.tilted f))).mono (by simp [hScaledSetEquality]) with τ
  rw [mgf, integral_tilted, ← integral_const_mul, bivariateMgf]
  congr 1 with p
  rw [smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ (integral_exp_pos hf).ne',
    ← exp_add]
  simp only [f, X]
  ring_nf

/-- A bivariate probability measure with finite MGF is uniquely determined by its MGF on the positive quadrant. -/
theorem measure_prod_eq_of_bivariateMgf_pos {ν γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] [IsFiniteMeasure γ]
    (hν : HasFiniteBivariateMgf ν)
    (hγ : HasFiniteBivariateMgf γ) (h : ∀ s > 0, ∀ t > 0, bivariateMgf ν s t = bivariateMgf γ s t) : ν = γ := by
  have H s t : bivariateMgf ν s t = bivariateMgf γ s t := by
    have e (w : ℝ) : ∀ᶠ τ in 𝓝 0, 0 < 1 + τ * w :=
      ((by fun_prop : Continuous fun τ : ℝ ↦ 1 + τ * w).tendsto 0).eventually_const_lt (by simp)
    simpa using (hν.bivariateMgf_analyticOnNhd_line (s - 1) (t - 1)).eqOn_of_preconnected_of_eventuallyEq
      (hγ.bivariateMgf_analyticOnNhd_line (s - 1) (t - 1)) isPreconnected_univ trivial
      (by filter_upwards [e (s - 1), e (t - 1)] with τ h₁ h₂ using h _ h₁ _ h₂) (mem_univ 1)
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  have hPointwiseFormula (τ : ℝ) (p : ℝ × ℝ) : exp (τ * L p) = exp (τ * L (1, 0) * p.1 + τ * L (0, 1) * p.2) := by
    rw [show L p = L (p.1 • (1, 0) + p.2 • (0, 1)) by simp]
    simp only [map_add, map_smul, smul_eq_mul]
    ring_nf
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    map_eq_of_mgf_eq_integrable L.continuous.measurable L.continuous.measurable
      (fun τ ↦ (hν _ _).congr (ae_of_all _ fun p ↦ (hPointwiseFormula τ p).symm))
      (funext fun τ ↦ by simp only [mgf, hPointwiseFormula]; exact H _ _)]

/-- Correlated bivariate Gaussian probability measure generated by linear combinations of two independent standard Gaussians. -/
def bivariateGaussianLaw p q s :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z ↦ (p * z.1, q * z.1 + s * z.2)

instance (p q s : ℝ) : IsProbabilityMeasure (bivariateGaussianLaw p q s) :=
  by rw [bivariateGaussianLaw]; infer_instance

theorem standard_gaussian_mgf_eq t :
    ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t

private theorem exp_bivariate_linear_factor p q s a b (z : ℝ × ℝ) :
    exp (a * (p * z.1) + b * (q * z.1 + s * z.2)) =
      exp ((a * p + b * q) * z.1) * exp (b * s * z.2) := by
  rw [← exp_add]; ring_nf

theorem hasFiniteBivariateMgf_gaussianLaw (p q s : ℝ) : HasFiniteBivariateMgf (bivariateGaussianLaw p q s) := by
  intro a b
  rw [bivariateGaussianLaw, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, exp_bivariate_linear_factor]
  exact (integrable_exp_mul_gaussianReal _).mul_prod (integrable_exp_mul_gaussianReal _)

/-- Closed-form formula for the bivariate moment generating function of a correlated Gaussian law. -/
theorem bivariateMgf_gaussianLaw_eq (p q s a b : ℝ) :
    bivariateMgf (bivariateGaussianLaw p q s) a b = exp (((a * p + b * q) ^ 2 + (b * s) ^ 2) / 2) := by
  rw [bivariateMgf, bivariateGaussianLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [exp_bivariate_linear_factor]
  rw [integral_prod_mul (fun x ↦ exp ((a * p + b * q) * x))
    (fun y ↦ exp (b * s * y)), standard_gaussian_mgf_eq, standard_gaussian_mgf_eq,
    ← exp_add]
  ring_nf

end Shukta
end
end
end
