module

public import Filtration.Valued.OppositePairings
public import Filtration.Geometry.CatZeroSpaces
import Filtration.Valued.ConvolutionMoments
public import Mathlib
import Ultraproduct.TightFiltrations
public import Filtration.Valued.SlopeMeasures

/-! Realizes compatible opposite filtrations in common measured cells via Stone space and develops the geometry of shifted valued lattices. -/

@[expose] public section
noncomputable section
section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace Shukta


/-- Assigns lattice elements to measurable sets, preserving top, finite unions and intersections, and assigning valuations equal to their finite measure. -/
structure MeasuredLatticeCells (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [NormalizedCompleteValuedLattice L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  cell_univ_eq_top : cell Set.univ = ⊤
  cell_inter_eq_inf : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  cell_union_eq_sup : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  val_cell_eq_measure_real : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] MeasuredLatticeCells.fin
namespace MeasuredLatticeCells
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [NormalizedCompleteValuedLattice L] (C : MeasuredLatticeCells Ω L)
open MetricCone ValuedFiltration
private theorem eq_of_le_of_val_reverse_le {a b : L} (h : a ≤ b) (statusFlagWeight : val b ≤ val a) : a = b :=
  h.eq_of_not_lt fun hl => (ContinuousValuedLattice.strict hl).not_ge statusFlagWeight

theorem cell_empty_eq_bot : C.cell ∅ = ⊥ :=
  (eq_of_le_of_val_reverse_le bot_le (by rw [C.val_cell_eq_measure_real _ .empty, measureReal_empty, NormalizedCompleteValuedLattice.val_bot])).symm

theorem cell_le_of_ae_subset {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  rw [← inf_eq_left, ← C.cell_inter_eq_inf E F hE hF]
  exact eq_of_le_of_val_reverse_le ((C.cell_inter_eq_inf E F hE hF).trans_le inf_le_left) (by
    rw [C.val_cell_eq_measure_real _ hE, C.val_cell_eq_measure_real _ (hE.inter hF)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (h.mono fun _ h1 h2 => ⟨h2, h1 h2⟩)))

private theorem cell_eq_of_ae_eq {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E =ᵐ[C.ν] F) : C.cell E = C.cell F :=
  le_antisymm (C.cell_le_of_ae_subset hE hF h.le) (C.cell_le_of_ae_subset hF hE h.symm.le)

theorem isCompl_cell_compl {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨disjoint_iff.2 (by rw [← C.cell_inter_eq_inf _ _ hE hE.compl, Set.inter_compl_self, C.cell_empty_eq_bot]), codisjoint_iff.2 (by
    rw [← C.cell_union_eq_sup _ _ hE hE.compl, Set.union_compl_self, C.cell_univ_eq_top])⟩

theorem cell_iUnion_nat {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have hA (k) : MeasurableSet (Set.accumulate E k) := .biUnion (Set.to_countable _) fun i _ => hE i
  have step (k) : C.cell (Set.accumulate E k) ≤ ⨆ n, C.cell (E n) := by
    induction k with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ k ih =>
      rw [Set.accumulate_succ, C.cell_union_eq_sup _ _ (hA k) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (eq_of_le_of_val_reverse_le (iSup_le fun n => C.cell_le_of_ae_subset (hE n) (.iUnion hE) (.of_forall (Set.subset_iUnion E n))) ?_).symm
  rw [C.val_cell_eq_measure_real _ (.iUnion hE)]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iUnion_accumulate (μ := C.ν) (s := E))) fun k => (C.val_cell_eq_measure_real _ (hA k)).symm.trans_le
    (ContinuousValuedLattice.strict.monotone (step k))

theorem cell_iInter_nat {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have hD (k) : MeasurableSet (Set.dissipate E k) := .biInter (Set.to_countable _) fun i _ => hE i
  have step (k) : ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E k) := by
    induction k with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le _ 0
    | succ k ih =>
      rw [Set.dissipate_succ, C.cell_inter_eq_inf _ _ (hD k) (hE _)]
      exact le_inf ih (iInf_le _ _)
  refine eq_of_le_of_val_reverse_le (le_iInf fun n => C.cell_le_of_ae_subset (.iInter hE) (hE n) (.of_forall (Set.iInter_subset E n))) ?_
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iInter_atTop (μ := C.ν) (fun k => (hD k).nullMeasurableSet)
      Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)
  rw [Set.iInter_dissipate] at t
  rw [C.val_cell_eq_measure_real _ (.iInter hE)]
  exact ge_of_tendsto' t fun k => (ContinuousValuedLattice.strict.monotone (step k)).trans_eq (C.val_cell_eq_measure_real _ (hD k))

private theorem exists_level_extension_gadget {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} :=
  measurableSet_le measurable_const hg

private theorem integrable_weighted_measure_tail {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IntegrableOn (fun a => a * C.ν.real {ω | a ≤ g ω}) (Set.Ioi 0) := by
  have hmeas : Measurable fun a : ℝ => a * C.ν.real {ω | a ≤ g ω} :=
    measurable_id.mul (Antitone.measurable fun a b hab =>
      measureReal_mono (fun ω hω => le_trans hab hω))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have fin : ∫⁻ ω, ENNReal.ofReal (max (g ω) 0 ^ (2 : ℝ)) ∂C.ν < ∞ := by
    refine (lintegral_mono fun ω => ?_).trans_lt h.pos_part.integrable_sq.hasFiniteIntegral
    rw [Real.rpow_two, Real.enorm_of_nonneg (sq_nonneg _)]
  rw [lintegral_rpow_eq_lintegral_meas_le_mul C.ν (f := fun ω => max (g ω) 0)
    (.of_forall fun ω => le_max_right _ _) (hg.max measurable_const).aemeasurable two_pos] at fin
  refine (le_of_eq ?_).trans_lt (ENNReal.lt_top_of_mul_ne_top_right fin.ne (ENNReal.ofReal_pos.2 two_pos).ne')
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : 0 ≤ t := (Set.mem_Ioi.1 ht).le
  rw [Real.enorm_of_nonneg (mul_nonneg ht' measureReal_nonneg), ENNReal.ofReal_mul ht',
    ofReal_measureReal (measure_ne_top _ _), mul_comm]
  norm_num [le_max_iff, not_le.2 (Set.mem_Ioi.1 ht)]

private theorem is_filtration_of_measurable_ae_levels {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IsValuedFiltration fun a => C.cell {ω | a ≤ g ω} := by
  have lv := exists_level_extension_gadget hg
  have anti : Antitone fun a => C.cell {ω | a ≤ g ω} := fun a b hab =>
    C.cell_le_of_ae_subset (lv b) (lv a) (.of_forall fun ω hω => hab.trans hω)
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti hb.le) ?_, ?_, ?_,
    (C.integrable_weighted_measure_tail hg h).congr_fun (fun a _ => by rw [C.val_cell_eq_measure_real _ (lv a)])
      measurableSet_Ioi, ?_⟩
  · have e : {ω | a ≤ g ω} = ⋂ n : ℕ, {ω | a - 1 / ((n : ℝ) + 1) ≤ g ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h n => (sub_le_self _ Nat.one_div_pos_of_nat.le).trans h, le_of_tendsto' (by
        simpa using (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat)⟩
    rw [e, C.cell_iInter_nat fun n => lv _]
    exact le_iInf fun n => iInf₂_le _
      (by simp only [Set.mem_Iio]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  · refine top_unique ?_
    rw [← C.cell_univ_eq_top,
      ← (Set.iUnion_eq_univ_iff (f := fun n : ℕ => {ω | -(n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_ge (-g ω)).imp fun _ hn => neg_le.1 hn, C.cell_iUnion_nat fun n => lv _]
    exact iSup_le fun n => le_iSup (fun a => C.cell {ω | a ≤ g ω}) _
  · refine bot_unique ?_
    rw [← C.cell_empty_eq_bot,
      ← (Set.iInter_eq_empty_iff (f := fun n : ℕ => {ω | (n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_gt (g ω)).imp fun _ hn => not_le.2 hn, C.cell_iInter_nat fun n => lv _]
    exact le_iInf fun n => iInf_le _ _
  · have hG := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2
        (C.integrable_weighted_measure_tail (g := fun ω => -g ω) hg.neg h.neg)
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext; simp] at hG
    refine Integrable.mono hG
      (measurable_id.mul (measurable_const.sub (ContinuousValuedLattice.strict.monotone.comp_antitone anti).measurable)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2 (.of_forall fun a _ => ?_))
    have e : totalValuation L - val (C.cell {ω | a ≤ g ω}) = C.ν.real {ω | a ≤ g ω}ᶜ := by
      rw [totalValuation, ← C.cell_univ_eq_top, C.val_cell_eq_measure_real _ .univ, C.val_cell_eq_measure_real _ (lv a), measureReal_compl (lv a)]
    simp only [Function.comp_apply, e, norm_mul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω (hω : ¬ a ≤ g ω) =>
      show -a ≤ -g ω from neg_le_neg (not_le.1 hω).le) (abs_nonneg a)

theorem is_filtration_of_level_sets (f : Lp ℝ 2 C.ν) :
    IsValuedFiltration fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.is_filtration_of_measurable_ae_levels (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)

/-- Realizes the given level data as a filtration, using measurable superlevel cells for square-integrable functions. -/
def realizeFiltration (f : Lp ℝ 2 C.ν) : ValuedFiltration L :=
  ValuedFiltration.ofSubspaceFamily _ (C.is_filtration_of_level_sets f)

theorem step_lp_realization_of_ae_eq (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.realizeFiltration f).step a = C.cell {ω | a ≤ g ω} :=
  C.cell_eq_of_ae_eq (exists_level_extension_gadget (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable a) (exists_level_extension_gadget hg a)
    (((Lp.aestronglyMeasurable f).ae_eq_mk.symm.trans h).mono fun _ hω => congrArg (a ≤ ·) hω)

private theorem step_neg {f : Lp ℝ 2 C.ν} {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.realizeFiltration (-f)).step a = C.cell {ω | a ≤ -g ω} :=
  C.step_lp_realization_of_ae_eq _ hg.neg ((Lp.coeFn_neg f).trans (h.mono fun ω hω => by simp [hω])) a

private theorem scalar_extension_comparison (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable f).ae_eq_mk⟩

/-- The joint slope measure of two realized functions is their joint pushforward measure. -/
theorem joint_slope_measure_lp_realization (f g : Lp ℝ 2 C.ν) : jointSlopeMeasure (C.realizeFiltration f) (C.realizeFiltration g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf', hMeasurableRepresentativeAeEq⟩ := C.scalar_extension_comparison f
  obtain ⟨g', hg', eg⟩ := C.scalar_extension_comparison g
  rw [Measure.map_congr (hMeasurableRepresentativeAeEq.prodMk eg)]
  refine joint_slope_measure_eq_of_rectangle _ _ fun a b => ?_
  rw [map_measureReal_apply (hf'.prodMk hg') (measurableSet_Ici.prod measurableSet_Ici),
    C.step_lp_realization_of_ae_eq f hf' hMeasurableRepresentativeAeEq, C.step_lp_realization_of_ae_eq g hg' eg, ← C.cell_inter_eq_inf _ _ (exists_level_extension_gadget hf' a) (exists_level_extension_gadget hg' b),
    C.val_cell_eq_measure_real _ ((exists_level_extension_gadget hf' a).inter (exists_level_extension_gadget hg' b))]
  rfl

theorem slope_measure_lp_realization (f : Lp ℝ 2 C.ν) : (C.realizeFiltration f).slopeMeasure = C.ν.map f := by
  obtain ⟨f', hf', hMeasurableRepresentativeAeEq⟩ := C.scalar_extension_comparison f
  rw [Measure.map_congr hMeasurableRepresentativeAeEq]
  refine slope_measure_eq_of_real_Ici _ fun a => ?_
  rw [map_measureReal_apply hf' measurableSet_Ici, C.step_lp_realization_of_ae_eq f hf' hMeasurableRepresentativeAeEq, C.val_cell_eq_measure_real _ (exists_level_extension_gadget hf' a)]
  rfl

theorem isometry_lp_filtration_map : Isometry C.realizeFiltration := by
  refine Isometry.of_dist_eq fun f g => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  rw [dist_sq_eq_slope_difference_moment, joint_slope_measure_lp_realization, integral_map
    ((Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable)
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) ^ 2).aestronglyMeasurable, dist_eq_norm,
    ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem realization_map_zero : C.realizeFiltration 0 = 0 := by
  refine ValuedFiltration.ext (funext fun a => ?_)
  rw [C.step_lp_realization_of_ae_eq 0 measurable_zero (Lp.coeFn_zero ℝ 2 C.ν) a, ValuedFiltration.zero_filtration_step]
  split_ifs with h <;> simp [h, C.cell_univ_eq_top, C.cell_empty_eq_bot]

theorem map_addition_compatible (f g : Lp ℝ 2 C.ν) : C.realizeFiltration (f + g) = C.realizeFiltration f ⊞₂ C.realizeFiltration g :=
  (MetricCone.isometric_cone_map_preserves_operations (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometry_lp_filtration_map.dist_eq v w) C.realization_map_zero trivial trivial).1

theorem lp_filtration_map_smul (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.realizeFiltration ((c : ℝ) • f) = c • C.realizeFiltration f :=
  (MetricCone.isometric_cone_map_preserves_operations (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometry_lp_filtration_map.dist_eq v w) C.realization_map_zero trivial (w := f) trivial).2.2 c


theorem is_opposite_lp_realization_neg (f : Lp ℝ 2 C.ν) : IsOppositeFiltration (C.realizeFiltration f) (C.realizeFiltration (-f)) := by
  change C.realizeFiltration f ⊞₂ C.realizeFiltration (-f) = 0
  rw [← C.map_addition_compatible, add_neg_cancel, C.realization_map_zero]

def IsSplitElement (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ

theorem is_split_element_iff_step_decomposition (S : L) : C.IsSplitElement S ↔ ∀ f, ValuedFiltration.IsSplitElement (C.realizeFiltration f) (C.realizeFiltration (-f)) S := by
  constructor
  · intro h f
    obtain ⟨f', hf', hMeasurableRepresentativeAeEq⟩ := C.scalar_extension_comparison f
    refine ((C.is_opposite_lp_realization_neg f).is_split_element_iff_step_decomposition S).2 fun a ha => ?_
    have hE := exists_level_extension_gadget hf' a
    have h0 : C.ν (f' ⁻¹' {a}) = 0 := by
      rwa [C.slope_measure_lp_realization, Measure.map_congr hMeasurableRepresentativeAeEq, Measure.map_apply hf' (measurableSet_singleton a)] at ha
    have e : C.cell {ω | -a ≤ -f' ω} = C.cell {ω | a ≤ f' ω}ᶜ :=
      C.cell_eq_of_ae_eq (exists_level_extension_gadget hf'.neg _) hE.compl ((measure_eq_zero_iff_ae_notMem.1 h0).mono
        fun ω hω => propext (by simp at hω ⊢; grind))
    rw [C.step_lp_realization_of_ae_eq f hf' hMeasurableRepresentativeAeEq, C.step_neg hf' hMeasurableRepresentativeAeEq, e]
    exact h _ hE
  · intro h E hE
    let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top C.ν E) (1 : ℝ)
    have hMeasurableRepresentativeAeEq : f =ᵐ[C.ν] E.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
    have hm : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have k := ((C.is_opposite_lp_realization_neg f).is_split_element_iff_step_decomposition S).1 (h f) (1 / 2) (by
      rw [C.slope_measure_lp_realization, Measure.map_congr hMeasurableRepresentativeAeEq, Measure.map_apply hm (measurableSet_singleton _)]
      convert measure_empty (μ := C.ν)
      ext ω
      by_cases hω : ω ∈ E <;> norm_num [hω])
    rw [C.step_lp_realization_of_ae_eq f hm hMeasurableRepresentativeAeEq, C.step_neg hm hMeasurableRepresentativeAeEq] at k
    convert k using 4 <;> ext ω <;> by_cases hω : ω ∈ E <;> norm_num [hω]

def pullbackTensorValuation {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : MeasuredLatticeCells Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  cell_univ_eq_top := C.cell_univ_eq_top
  cell_inter_eq_inf E F hE hF := C.cell_inter_eq_inf _ _ (hπ hE) (hπ hF)
  cell_union_eq_sup E F hE hF := C.cell_union_eq_sup _ _ (hπ hE) (hπ hF)
  val_cell_eq_measure_real E hE := by rw [C.val_cell_eq_measure_real _ (hπ hE), map_measureReal_apply hπ hE]
end MeasuredLatticeCells

end Shukta


namespace Shukta.MeasurableFiltrationRealization
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [NormalizedCompleteValuedLattice L]

/-- A measurable function whose positive and negative level cells realize two filtrations gives a square-integrable representative realizing both. -/
theorem exists_lp_realizing_opposite_steps (C : MeasuredLatticeCells Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : ValuedFiltration L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.realizeFiltration f = x ∧ C.realizeFiltration (-f) = x' := by
  have e : C.ν.map g = x.slopeMeasure := Measure.ext_of_Ici _ _ fun a => by
    have h1 := C.val_cell_eq_measure_real {ω | a ≤ g ω} (measurableSet_le measurable_const hg)
    rw [(h a).1, ← ValuedFiltration.slope_measure_real_Ici] at h1
    rw [Measure.map_apply hg measurableSet_Ici]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1.symm
  have hL := (memLp_map_measure_iff (g := fun a : ℝ => a) aestronglyMeasurable_id hg.aemeasurable).1 (e ▸ ValuedFiltration.memLp_id_slope_measure x)
  exact ⟨hL.toLp g, hL.coeFn_toLp, ValuedFiltration.ext (funext fun a => (C.step_lp_realization_of_ae_eq _ hg hL.coeFn_toLp a).trans (h a).1),
    ValuedFiltration.ext (funext fun a => (C.step_neg hg hL.coeFn_toLp a).trans (h a).2)⟩

end Shukta.MeasurableFiltrationRealization


open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace Shukta.StoneCellRepresentation
variable {B : Type*} [BooleanAlgebra B]

/-- Consists of the prime ideals of a Boolean algebra. -/
def BooleanStoneSpace (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

/-- Assigns to a Boolean element the set of prime ideals that omit it. -/
def stoneBasicSet (b : B) : Set (BooleanStoneSpace B) := {I | b ∉ I.1}

theorem stone_basic_set_top : stoneBasicSet (⊤ : B) = univ :=
  eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem stone_basic_set_bot : stoneBasicSet (⊥ : B) = ∅ :=
  eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem stone_basic_set_sup (a b : B) : stoneBasicSet (a ⊔ b) = stoneBasicSet a ∪ stoneBasicSet b :=
  Set.ext fun _ => (not_congr Order.Ideal.sup_mem_iff).trans not_and_or

theorem stone_basic_set_inf (a b : B) : stoneBasicSet (a ⊓ b) = stoneBasicSet a ∩ stoneBasicSet b :=
  Set.ext fun I => (not_congr ⟨I.2.mem_or_mem, fun h => h.elim (I.1.lower inf_le_left)
    (I.1.lower inf_le_right)⟩).trans not_or

theorem stone_basic_set_compl (a : B) : stoneBasicSet aᶜ = (stoneBasicSet a)ᶜ :=
  Set.ext fun I => ⟨fun h ha => ha (I.2.mem_or_compl_mem.resolve_right h),
    fun h hc => h (I.2.toIsProper.notMem_of_compl_mem hc)⟩

theorem stone_basic_set_sdiff (a b : B) : stoneBasicSet (a \ b) = stoneBasicSet a \ stoneBasicSet b := by
  rw [_root_.sdiff_eq (x := a), stone_basic_set_inf, stone_basic_set_compl]; rfl

theorem exists_mem_antitone_stone_basic_sets {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) :
    ∃ I, ∀ n, I ∈ stoneBasicSet (b n) := by
  have shift_scale_tendsto_atTop : Order.IsIdeal {x : B | ∃ n, x ≤ (b n)ᶜ} :=
    ⟨fun x y hyx ⟨n, hn⟩ => ⟨n, hyx.trans hn⟩, ⟨⊥, 0, bot_le⟩, fun x ⟨m, hm⟩ y ⟨n, hn⟩ => ⟨_, ⟨max m n, le_rfl⟩,
      hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩⟩
  have hd : Disjoint (Order.PFilter.principal (⊤ : B) : Set B) (shift_scale_tendsto_atTop.toIdeal : Set B) :=
    Set.disjoint_left.2 fun x hx ⟨n, hn⟩ =>
      ne n (compl_eq_top.1 (top_le_iff.1 ((show ⊤ ≤ x from hx).trans hn)))
  obtain ⟨J, hPrimeIdealWitness, hle, -⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  exact ⟨⟨J, hPrimeIdealWitness⟩, fun n => hPrimeIdealWitness.toIsProper.notMem_of_compl_mem
    (hle ((Order.Ideal.mem_toIdeal shift_scale_tendsto_atTop).2 ⟨n, le_rfl⟩))⟩

theorem eq_bot_of_stone_basic_set_empty {b : B} (h : stoneBasicSet b = ∅) : b = ⊥ := by
  by_contra hb
  obtain ⟨I, hI⟩ := exists_mem_antitone_stone_basic_sets (b := fun _ => b) antitone_const fun _ => hb
  exact h.subset (hI 0)

theorem le_of_stone_basic_set_subset {a b : B} (h : stoneBasicSet a ⊆ stoneBasicSet b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (eq_bot_of_stone_basic_set_empty (by rw [stone_basic_set_sdiff, sdiff_eq_empty.2 h]))

theorem injective_stone_basic_set : Function.Injective (stoneBasicSet : B → Set (BooleanStoneSpace B)) :=
  fun _ _ h => le_antisymm (le_of_stone_basic_set_subset h.subset) (le_of_stone_basic_set_subset h.symm.subset)

theorem isSetRing_range_stone_basic_set : IsSetRing (range (stoneBasicSet : B → Set (BooleanStoneSpace B))) where
  empty_mem := ⟨⊥, stone_basic_set_bot⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⊔ b, stone_basic_set_sup a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a \ b, stone_basic_set_sdiff a b⟩

instance : MeasurableSpace (BooleanStoneSpace B) := .generateFrom (range stoneBasicSet)

theorem measurableSet_stone_basic_set (b : B) : MeasurableSet (stoneBasicSet b) :=
  MeasurableSpace.measurableSet_generateFrom ⟨b, rfl⟩

section Cells
variable {L : Type*} [NormalizedCompleteValuedLattice L] (ι : BoundedLatticeHom B L)

theorem exists_stone_measure_of_valuation :
    ∃ ν : Measure (BooleanStoneSpace B), IsFiniteMeasure ν ∧ ∀ b, ν.real (stoneBasicSet b) = val (ι b) := by
  have hC := isSetRing_range_stone_basic_set (B := B)
  have h0 (b : B) : 0 ≤ val (ι b) := NormalizedCompleteValuedLattice.val_nonneg_of_normalized _
  have bot : ENNReal.ofReal (val (ι ⊥)) = 0 := by simp [NormalizedCompleteValuedLattice.val_bot]
  let m := Function.extend stoneBasicSet (fun b => ENNReal.ofReal (val (ι b))) 0
  have hm : ∀ b, m (stoneBasicSet b) = ENNReal.ofReal (val (ι b)) := injective_stone_basic_set.extend_apply _ _
  let μ := hC.addContent_of_union m (by rw [← stone_basic_set_bot (B := B), hm, bot]) (by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hd
    rw [← stone_basic_set_sup, hm, hm, hm, SupHomClass.map_sup, ← ENNReal.ofReal_add (h0 a) (h0 b),
      ← ContinuousValuedLattice.val_sup_add_val_inf (ι a) (ι b), ← InfHomClass.map_inf,
      eq_bot_of_stone_basic_set_empty ((stone_basic_set_inf a b).trans hd.inter_eq), BotHomClass.map_bot,
      NormalizedCompleteValuedLattice.val_bot, add_zero])
  have hμ (b : B) : μ (stoneBasicSet b) = _ := hm b
  have hσ : μ.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC fun f hf hU hd =>
      addContent_iUnion_eq_sum_of_tendsto_zero hC μ ?_ ?_ hf hU hd
    · rintro _ ⟨b, rfl⟩
      exact (hμ b).trans_ne ENNReal.ofReal_ne_top
    · intro s hs anti hempty
      choose c hc using hs
      have hanti : Antitone c := fun i j hij => le_of_stone_basic_set_subset (hc j ▸ hc i ▸ anti hij)
      obtain ⟨n, hn⟩ : ∃ n, c n = ⊥ := by
        by_contra! hSideCondition
        obtain ⟨I, hI⟩ := exists_mem_antitone_stone_basic_sets hanti hSideCondition
        exact hempty.subset (mem_iInter.2 fun n => hc n ▸ hI n)
      refine tendsto_atTop_of_eventually_const (i₀ := n) fun k hk => ?_
      rw [← hc k, hμ, le_bot_iff.1 ((hanti hk).trans hn.le), bot]
  have hν (b : B) := (μ.measure_eq hC.isSetSemiring rfl hσ ⟨b, rfl⟩).trans (hμ b)
  exact ⟨μ.measure hC.isSetSemiring le_rfl hσ, ⟨stone_basic_set_top (B := B) ▸ (hν ⊤).trans_lt ENNReal.ofReal_lt_top⟩,
    fun b => by rw [measureReal_def, hν, ENNReal.toReal_ofReal (h0 b)]⟩

/-- A countably closed Boolean embedding extends to measured lattice cells with exactly the embedding's range. -/
theorem exists_cells_of_boolean_embedding (inj : Function.Injective ι) (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : MeasuredLatticeCells (BooleanStoneSpace B) L, (∀ b, C.cell (stoneBasicSet b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, hfin, hν⟩ := exists_stone_measure_of_valuation ι
  have key {a b : B} (h0 : ν (stoneBasicSet a \ stoneBasicSet b) = 0) : a ≤ b :=
    sdiff_eq_bot_iff.1 (inj ((NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (le_of_eq (by
      rw [← hν, stone_basic_set_sdiff, measureReal_def, h0, ENNReal.toReal_zero]))).trans (BotHomClass.map_bot ι).symm))
  have rep {E : Set (BooleanStoneSpace B)} (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] stoneBasicSet b := by
    refine MeasurableSpace.generateFrom_induction (range stoneBasicSet)
      (fun E _ => ∃ b, E =ᵐ[ν] stoneBasicSet b) (fun _ ⟨b, hb⟩ _ => ⟨b, .of_eq hb.symm⟩)
      ⟨⊥, .of_eq stone_basic_set_bot.symm⟩ (fun _ _ ⟨b, hb⟩ => ⟨bᶜ, stone_basic_set_compl b ▸ hb.compl⟩)
      (fun s _ ih => ?_) E hE
    choose b hb using ih
    have hsub n : stoneBasicSet (partialSups b n) ⊆ ⋃ i, stoneBasicSet (b i) := fun I hI => by
      have h := mt (partialSups_iff_forall (· ∈ I.1) Order.Ideal.sup_mem_iff).2 hI
      push Not at h
      exact mem_iUnion.2 (h.imp fun _ h => h.2)
    obtain ⟨c, hc⟩ := closed (partialSups b) (partialSups b).monotone
    have hle n : partialSups b n ≤ c := inf_eq_left.1 (inj (by
      rw [InfHomClass.map_inf, hc, inf_eq_left]
      exact le_iSup (fun k => ι (partialSups b k)) n))
    have hlim : Tendsto (fun n => ν.real (stoneBasicSet (partialSups b n))) atTop
        (𝓝 (ν.real (stoneBasicSet c))) := by
      simpa only [hν, hc] using NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone (a := fun n => ι (partialSups b n))
        ((OrderHomClass.mono ι).comp (partialSups b).monotone)
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans (ae_eq_of_subset_of_measure_ge
      (iUnion_subset fun i I ha hb => ha (I.1.lower ((le_partialSups b i).trans (hle i)) hb)) ?_
      (MeasurableSet.iUnion fun i => measurableSet_stone_basic_set _).nullMeasurableSet
      (measure_ne_top _ _))⟩
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      (le_of_tendsto' hlim fun n => measureReal_mono (hsub n))
  let g : Set (BooleanStoneSpace B) → B := fun E => Classical.epsilon fun b => E =ᵐ[ν] stoneBasicSet b
  have hg {E b} (h : E =ᵐ[ν] stoneBasicSet b) : g E = b :=
    have h := (Classical.epsilon_spec (p := fun b => E =ᵐ[ν] stoneBasicSet b) ⟨b, h⟩).symm.trans h
    le_antisymm (key (ae_eq_set.1 h).1) (key (ae_eq_set.1 h).2)
  have hrep {E} (hE : MeasurableSet E) : E =ᵐ[ν] stoneBasicSet (g E) := Classical.epsilon_spec (rep hE)
  refine ⟨⟨ν, hfin, fun E => ι (g E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_,
    fun E hE => by rw [measureReal_congr (hrep hE), hν]⟩,
    fun b => congrArg ι (hg (E := stoneBasicSet b) .rfl), fun E => ⟨g E, rfl⟩⟩
  · rw [hg (b := ⊤) (.of_eq stone_basic_set_top.symm), TopHomClass.map_top]
  · rw [hg (((hrep hE).inter (hrep hF)).trans (.of_eq (stone_basic_set_inf _ _).symm)), InfHomClass.map_inf]
  · rw [hg (((hrep hE).union (hrep hF)).trans (.of_eq (stone_basic_set_sup _ _).symm)), SupHomClass.map_sup]
end Cells

end Shukta.StoneCellRepresentation


namespace Shukta.StoneCellRepresentation
open ContinuousValuedLattice NormalizedCompleteValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L] {K : Sublattice L}

/-- Two sublattice elements are central complements when they complement each other and their meets with any sublattice element join to that element. -/
structure IsCentralComplementPair (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

private theorem val_sup_eq_add_of_disjoint {a b : L} (h : Disjoint a b) : val (a ⊔ b) = val a + val b := by
  rw [← val_sup_add_val_inf a b, h.eq_bot, val_bot, add_zero]

private theorem mem_closed_sublattice_of_val_tendsto (closed : valuationClosure (K : Set L) ⊆ K) {a : ℕ → L} {b : L}
    (ha : ∀ n, a n ∈ K) (hd : ∀ n, valuationDistance b (a n) ≤ |val (a n) - val b|)
    (t : Tendsto (fun n => val (a n)) atTop (𝓝 (val b))) : b ∈ K :=
  closed fun ε hε =>
    let ⟨n, hn⟩ := Metric.tendsto_atTop.1 t ε hε
    ⟨a n, ha n, (hd n).trans_lt (hn n le_rfl)⟩

theorem split_eq_iff_val_add_of_disjoint {S e e' : L} (h : Disjoint e e') :
    S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  rw [← val_sup_eq_add_of_disjoint (h.mono inf_le_right inf_le_right)]
  exact ⟨fun h' => h' ▸ rfl, fun h' =>
    (eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) h'.le).symm⟩

namespace IsCentralComplementPair
variable {e e' f f' : L}

theorem symm (h : IsCentralComplementPair K e e') : IsCentralComplementPair K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : IsCentralComplementPair K ⊤ ⊥ :=
  ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem le_central_compl_of_disjoint (h : IsCentralComplementPair K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' :=
  (h.cut S hS).le.trans (sup_le (d.eq_bot.trans_le bot_le) inf_le_right)

theorem central_complement_unique (h : IsCentralComplementPair K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine eq_of_le_of_val_le (h.le_central_compl_of_disjoint hf c.disjoint.symm) ?_
  have := congrArg val (c.sup_eq_top.trans h.isCompl.sup_eq_top.symm)
  rw [val_sup_eq_add_of_disjoint c.disjoint, val_sup_eq_add_of_disjoint h.isCompl.disjoint] at this
  linarith

theorem complement_le_of_element_le (h : IsCentralComplementPair K e e') (g : IsCentralComplementPair K f f') (le : e ≤ f) : f' ≤ e' :=
  h.le_central_compl_of_disjoint g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem sup_inf_eq_of_central_compl (h : IsCentralComplementPair K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) :
    (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  conv_lhs => rw [h.cut S hS, h.cut T hT, sup_sup_sup_comm]
  rw [sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem meet_closed (h : IsCentralComplementPair K e e') (g : IsCentralComplementPair K f f') : IsCentralComplementPair K (e ⊓ f) (e' ⊔ f') := by
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem',
    ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩, fun S hS => ?_⟩
  · rw [inf_comm, ← inf_assoc, h.sup_inf_eq_of_central_compl h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq,
      inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · refine g.isCompl.sup_eq_top.ge.trans (sup_le ((h.cut f g.mem).le.trans ?_) ?_)
    · exact sup_le_sup (inf_comm f e).le (inf_le_right.trans le_sup_left)
    · exact le_sup_right.trans le_sup_right
  · refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = S ⊓ f ⊓ e ⊔ S ⊓ f ⊓ e' ⊔ S ⊓ f' := by
          rw [← h.cut _ (K.inf_mem hS g.mem), ← g.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup ((inf_assoc S f e).trans_le (inf_le_inf_left S (inf_comm f e).le))
          ((inf_le_inf_right e' inf_le_left).trans (inf_le_inf_left S le_sup_left)))
          (le_sup_of_le_right (inf_le_inf_left S le_sup_right))

theorem join_closed (h : IsCentralComplementPair K e e') (g : IsCentralComplementPair K f f') : IsCentralComplementPair K (e ⊔ f) (e' ⊓ f') :=
  (h.symm.meet_closed g.symm).symm

/-- An increasing sequence of central elements in a closed sublattice has a central supremum whose complement is the infimum of the complements. -/
theorem is_central_compl_iSup_iInf (closed : valuationClosure (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, IsCentralComplementPair K (e n) (e' n))
    (mono : Monotone e) : IsCentralComplementPair K (⨆ n, e n) (⨅ n, e' n) := by
  have hComplementsAntitone : Antitone e' := fun m n hmn => (h m).complement_le_of_element_le (h n) (mono hmn)
  have disjoint_base_supports : Disjoint (⨆ n, e n) (⨅ n, e' n) := by
    rw [disjoint_iff, inf_comm, inf_iSup_eq_of_directed mono.directed_le, iSup_eq_bot]
    exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le e' n)).eq_bot
  refine ⟨mem_closed_sublattice_of_val_tendsto closed (fun n => (h n).mem) (fun n => ?_) (tendsto_val_iSup_of_monotone mono),
    mem_closed_sublattice_of_val_tendsto closed (fun n => (h n).mem') (fun n => ?_) (tendsto_val_iInf_of_antitone hComplementsAntitone),
    ⟨disjoint_base_supports, ?_⟩, fun S hS => (split_eq_iff_val_add_of_disjoint disjoint_base_supports).2 <| tendsto_nhds_unique (l := atTop)
      (tendsto_const_nhds.congr fun n =>
        (split_eq_iff_val_add_of_disjoint (h n).isCompl.disjoint).1 ((h n).cut S hS)) ?_⟩
  · rw [valuation_distance_comm, valuation_distance_eq_sub_of_le (le_iSup e n), abs_sub_comm]
    exact le_abs_self _
  · rw [valuation_distance_eq_sub_of_le (iInf_le e' n)]
    exact le_abs_self _
  · rw [codisjoint_iff, sup_iInf_eq_of_directed hComplementsAntitone.directed_ge, iInf_eq_top]
    exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup e n)).eq_top
  · rw [inf_iSup_eq_of_directed mono.directed_le, inf_iInf]
    exact (tendsto_val_iSup_of_monotone fun m n hmn => inf_le_inf_left S (mono hmn)).add
      (tendsto_val_iInf_of_antitone fun m n hmn => inf_le_inf_left S (hComplementsAntitone hmn))
end IsCentralComplementPair

/-- Collects the elements of a sublattice admitting central complements. -/
def centralSublattice (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', IsCentralComplementPair K e e'}
  supClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.join_closed hb⟩
  infClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.meet_closed hb⟩

theorem exists_cells_of_central_sublattice.{u} {L : Type u} [NormalizedCompleteValuedLattice L] {K : Sublattice L} (hb : ⊥ ∈ K)
    (ht : ⊤ ∈ K) (closed : valuationClosure (K : Set L) ⊆ K) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : MeasuredLatticeCells Ω L),
      (∀ e ∈ centralSublattice K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.IsSplitElement S := by
  let _ : BoundedOrder (centralSublattice K) :=
    Subtype.boundedOrder ⟨⊤, (IsCentralComplementPair.top hb ht).symm⟩ ⟨⊥, IsCentralComplementPair.top hb ht⟩
  let _ : DistribLattice (centralSublattice K) := DistribLattice.ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    exact ((inf_comm (a : L) _).trans (ha.sup_inf_eq_of_central_compl b.2.choose_spec.mem c.2.choose_spec.mem)).trans_le
      (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)
  let _ : ComplementedLattice (centralSublattice K) := ⟨fun a => by
    obtain ⟨a', ha⟩ := a.2
    exact ⟨⟨a', a, ha.symm⟩, IsCompl.of_eq (Subtype.ext ha.isCompl.inf_eq_bot)
      (Subtype.ext ha.isCompl.sup_eq_top)⟩⟩
  let _ : BooleanAlgebra (centralSublattice K) := DistribLattice.booleanAlgebraOfComplemented _
  let ι : BoundedLatticeHom (centralSublattice K) L :=
    ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, hMajorantConstantLower, hCellInEmbeddingRange⟩ := exists_cells_of_boolean_embedding ι Subtype.val_injective fun b hmono => by
    choose c hc using fun n => (b n).2
    exact ⟨⟨_, _, IsCentralComplementPair.is_central_compl_iSup_iInf closed hc fun m n hmn => hmono hmn⟩, rfl⟩
  refine ⟨BooleanStoneSpace (centralSublattice K), inferInstance, C,
    fun e he => ⟨stoneBasicSet (⟨e, he⟩ : centralSublattice K), measurableSet_stone_basic_set _, hMajorantConstantLower _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨b, b', hw⟩, hb1⟩ := hCellInEmbeddingRange E
  obtain ⟨c, hb2⟩ := hCellInEmbeddingRange Eᶜ
  have hc := C.isCompl_cell_compl hE
  rw [hb1] at hc ⊢
  rw [hw.central_complement_unique (hb2 ▸ c.2.choose_spec.mem) hc]
  exact hw.cut S hS

end Shukta.StoneCellRepresentation


namespace Shukta.StoneCellRepresentation
open ContinuousValuedLattice NormalizedCompleteValuedLattice ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem iInf_step_eq_of_cofinal {ι : Sort*} (x : ValuedFiltration L) {u : ι → ℝ} {a : ℝ} (lt : ∀ i, u i < a)
    (h : ∀ b < a, ∃ i, b ≤ u i) : ⨅ i, x.step (u i) = x.step a := by
  refine le_antisymm ?_ (le_iInf fun i => x.anti (lt i).le)
  rw [x.left a]
  exact le_iInf₂ fun b hb => let ⟨i, hi⟩ := h b hb; (iInf_le _ i).trans (x.anti hi)

theorem iSup_step_eq_of_tendsto_from_right (x : ValuedFiltration L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n)
    (lim : Tendsto u atTop (𝓝 a)) : ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) ?_
  refine iSup₂_le fun b hb => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hb)).exists
  exact (x.anti hn.le).trans (le_iSup (fun n => x.step (u n)) n)

theorem iInf_step_nat_eq_bot (x : ValuedFiltration L) : ⨅ n : ℕ, x.step n = ⊥ := by
  rw [eq_bot_iff, ← x.bot]
  exact le_iInf fun a => (iInf_le _ ⌈a⌉₊).trans (x.anti (Nat.le_ceil a))

theorem iSup_step_neg_nat_eq_top (x : ValuedFiltration L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  rw [eq_top_iff, ← x.top]
  exact iSup_le fun a =>
    (x.anti (neg_le.1 (Nat.le_ceil (-a)))).trans (le_iSup (fun n : ℕ => x.step (-n)) _)

/-- If an opposite pair lies in a closed sublattice and splits all its elements, each step of the pair is central there. -/
theorem step_mem_center_of_opposite_split {K : Sublattice L} (closed : valuationClosure (K : Set L) ⊆ K) {x x' : ValuedFiltration L}
    (h : IsOppositeFiltration x x') (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K)
    (pairwise_split : ∀ S ∈ K, IsSplitElement x x' S) (a : ℝ) : x.step a ∈ centralSublattice K := by
  have hA : {t : ℝ | x.slopeMeasure {t} ≠ 0}.Countable :=
    (Measure.countable_meas_level_set_pos measurable_id).mono fun _ => pos_iff_ne_zero.2
  obtain ⟨u, mono, hu, lim⟩ := (hA.dense_compl ℝ).exists_seq_strictMono_tendsto a
  have hc (n : ℕ) : IsCentralComplementPair K (x.step (u n)) (x'.step (-u n)) :=
    ⟨hx _, hx' _, h.isCompl_steps_of_atomless_level (not_not.1 (hu n).2),
      fun S hS => (h.is_split_element_iff_step_decomposition S).1 (pairwise_split S hS) _ (not_not.1 (hu n).2)⟩
  rw [← iInf_step_eq_of_cofinal x (fun n => (hu n).1) fun b hb => (lim.eventually (lt_mem_nhds hb)).exists.imp fun _ => le_of_lt]
  exact ⟨_, (IsCentralComplementPair.is_central_compl_iSup_iInf closed (fun n => (hc n).symm)
    fun m n hmn => (hc n).complement_le_of_element_le (hc m) (x.anti (mono.monotone hmn))).symm⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : MeasuredLatticeCells Ω L)

theorem cell_iInter_countable {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  rw [← hf.iInter_comp E, C.cell_iInter_nat fun n => hE (f n)]
  exact hf.iInf_comp fun i => C.cell (E i)

theorem measure_eq_zero_of_cell_eq_bot {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 := by
  have h0 : C.ν.real E = 0 := by rw [← C.val_cell_eq_measure_real E hE, h, val_bot]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0

theorem cell_eq_compl_of_isCompl {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have hc := C.isCompl_cell_compl hE
  have le : C.cell F ≤ C.cell Eᶜ := C.cell_le_of_ae_subset hF hE.compl <| ae_le_set.2 <| by
    rw [sdiff_compl]
    exact measure_eq_zero_of_cell_eq_bot C (hF.inter hE) (by rw [C.cell_inter_eq_inf _ _ hF hE, h.symm.inf_eq_bot])
  refine eq_of_le_of_val_le le ?_
  linarith [h.sup_eq_top ▸ h.inf_eq_bot ▸ val_sup_add_val_inf (C.cell E) (C.cell F),
    hc.sup_eq_top ▸ hc.inf_eq_bot ▸ val_sup_add_val_inf (C.cell E) (C.cell Eᶜ)]

theorem exists_measurable_level_function (x : ValuedFiltration L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  classical
  choose E hE hCellEqThresholdStep using fun q : ℚ => hx q
  let F : ℚ → Set Ω := fun q => ⋂ r : {r : ℚ // r ≤ q}, E r
  have hThresholdSetsMeasurable q : MeasurableSet (F q) := .iInter fun r => hE r
  have hFc (q : ℚ) : C.cell (F q) = x.step q := by
    have : Nonempty {r : ℚ // r ≤ q} := ⟨⟨q, le_rfl⟩⟩
    simp only [F, cell_iInter_countable C fun r : {r : ℚ // r ≤ q} => hE r, hCellEqThresholdStep]
    exact le_antisymm (iInf_le_of_le ⟨q, le_rfl⟩ le_rfl)
      (le_iInf fun r => x.anti (by exact_mod_cast r.2))
  let g : Ω → EReal := fun ω => ⨆ q : ℚ, if ω ∈ F q then ((q : ℝ) : EReal) else ⊥
  have hScaledSetEquality (a : ℝ) : {ω | (a : EReal) ≤ g ω} = ⋂ p : {p : ℚ // (p : ℝ) < a}, F p := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h p => ?_, fun h => not_lt.1 fun hlt => ?_⟩
    · obtain ⟨q, hq⟩ := lt_iSup_iff.1 ((EReal.coe_lt_coe_iff.2 p.2).trans_le h)
      split_ifs at hq with hω
      exacts [mem_iInter.2 fun r => mem_iInter.1 hω ⟨r, r.2.trans (by exact_mod_cast hq.le)⟩,
        absurd hq not_lt_bot]
    · obtain ⟨p, hp1, hp2⟩ := EReal.lt_iff_exists_rat_btwn.1 hlt
      exact lt_irrefl _ (hp1.trans_le (le_iSup_of_le p (by simp [h ⟨p, by exact_mod_cast hp2⟩])))
  have hg : Measurable g := .iSup fun q => .ite (hThresholdSetsMeasurable q) measurable_const measurable_const
  have hLevelRepresentationFormula (a : ℝ) : C.cell {ω | (a : EReal) ≤ g ω} = x.step a := by
    have : Nonempty {p : ℚ // (p : ℝ) < a} := nonempty_subtype.2 (exists_rat_lt a)
    simp only [hScaledSetEquality a, cell_iInter_countable C fun p : {p : ℚ // (p : ℝ) < a} => hThresholdSetsMeasurable p, hFc]
    exact iInf_step_eq_of_cofinal x (fun p => p.2) fun b hb => let ⟨q, hbq, hqa⟩ := exists_rat_btwn hb; ⟨⟨q, hqa⟩, hbq.le⟩
  have hm (c : ℝ) : MeasurableSet {ω | (c : EReal) ≤ g ω} := measurableSet_le measurable_const hg
  have hT : MeasurableSet {ω | g ω = ⊤} := hg (measurableSet_singleton _)
  have hB : MeasurableSet {ω | g ω = ⊥} := hg (measurableSet_singleton _)
  have htop : C.cell {ω | g ω = ⊤} = ⊥ := by
    rw [eq_bot_iff, ← iInf_step_nat_eq_bot x]
    exact le_iInf fun n => (hLevelRepresentationFormula n).le.trans' <|
      C.cell_le_of_ae_subset hT (hm n) (.of_forall fun ω (h : g ω = ⊤) => show _ ≤ g ω from h ▸ le_top)
  have hbot : C.cell {ω | g ω = ⊥} = ⊥ := by
    have hU := C.cell_iUnion_nat fun n : ℕ => hm (-n)
    simp only [hLevelRepresentationFormula, iSup_step_neg_nat_eq_top] at hU
    rw [← inf_top_eq (C.cell _), ← hU, ← C.cell_inter_eq_inf _ _ hB (.iUnion fun n => hm _),
      ← C.cell_empty_eq_bot]
    congr 1
    simp +contextual [Set.ext_iff, EReal.natCast_ne_top]
  have ae : ∀ᵐ ω ∂C.ν, g ω ≠ ⊤ ∧ g ω ≠ ⊥ :=
    (measure_eq_zero_iff_ae_notMem.1 (measure_eq_zero_of_cell_eq_bot C hT htop)).and
      (measure_eq_zero_iff_ae_notMem.1 (measure_eq_zero_of_cell_eq_bot C hB hbot))
  refine ⟨fun ω => (g ω).toReal, hg.ereal_toReal, fun a => ?_⟩
  have e : {ω | a ≤ (g ω).toReal} =ᵐ[C.ν] {ω | (a : EReal) ≤ g ω} :=
    (ae.mono fun ω h => by simp [← EReal.coe_le_coe_iff, EReal.coe_toReal h.1 h.2]).set_eq
  have hm' : MeasurableSet {ω | a ≤ (g ω).toReal} :=
    measurableSet_le measurable_const hg.ereal_toReal
  exact hLevelRepresentationFormula a ▸ (C.cell_le_of_ae_subset hm' (hm a) e.le).antisymm (C.cell_le_of_ae_subset (hm a) hm' e.symm.le)

/-- When an opposite filtration has measurable step cells, the negated function realizing the first filtration realizes the opposite one. -/
theorem neg_level_cells_eq_opposite_steps {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x')
    (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (profile_measurable : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, hCellEqThresholdStep⟩ := hx' a
  obtain ⟨v, -, statusFlagWeight, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have hv' n : MeasurableSet {ω | v n ≤ f ω} := measurableSet_le measurable_const profile_measurable
  have hU : ⋃ n, {ω | v n ≤ f ω} = {ω | a ≤ -f ω}ᶜ := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, not_le]
    rw [neg_lt]
    exact ⟨fun ⟨n, hn⟩ => (statusFlagWeight n).trans_le hn,
      fun hω => (lim.eventually (gt_mem_nhds hω)).exists.imp fun _ => le_of_lt⟩
  have hc : IsCompl (C.cell (⋃ n, {ω | v n ≤ f ω})) (C.cell E) := by
    rw [C.cell_iUnion_nat hv', hCellEqThresholdStep]
    simpa [cell, iSup_step_eq_of_tendsto_from_right x statusFlagWeight lim] using (h.symm.isCompl_step_sup_opposite_strict a).symm
  rw [← hCellEqThresholdStep, cell_eq_compl_of_isCompl C (.iUnion hv') hE hc, hU, compl_compl]
end Cells

/-- Collects the lattice elements split by every pair of a compatible opposite family. -/
private def commonSplitSublattice {J : Type} {x x' : J → ValuedFiltration L} (h : IsCompatibleOppositeFamily x x') : Sublattice L where
  carrier := {S | ∀ j, IsSplitElement (x j) (x' j) S}
  supClosed' _ hS _ hT j := (h.opposite_pairs j).split_elements_form_closed_sublattice.2.2.1 (hS j) (hT j)
  infClosed' _ hS _ hT j := (h.opposite_pairs j).split_elements_form_closed_sublattice.2.2.2.1 (hS j) (hT j)

/-- A compatible opposite family admits a common measured-cell realization whose coordinate levels recover both signs of every family member. -/
theorem exists_common_cell_realization {J : Type} {x x' : J → ValuedFiltration L} (h : ValuedFiltration.IsCompatibleOppositeFamily x x') :
    ∃ C : MeasuredLatticeCells (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧
      C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, ValuedFiltration.IsSplitElement (x j) (x' j) S) → C.IsSplitElement S := by
  let K := commonSplitSublattice h
  have closed : valuationClosure (K : Set L) ⊆ K := fun S hS j =>
    (h.opposite_pairs j).split_elements_form_closed_sublattice.2.2.2.2 fun ε hε => (hS ε hε).imp fun T hT => ⟨hT.1 j, hT.2⟩
  obtain ⟨Ω, _, C, hcell, hAllSublatticeElementsSplit⟩ := exists_cells_of_central_sublattice (K := K)
    (fun j => (h.opposite_pairs j).split_elements_form_closed_sublattice.1) (fun j => (h.opposite_pairs j).split_elements_form_closed_sublattice.2.1) closed
  choose f hf hfc using fun j => exists_measurable_level_function C (x j) fun a => hcell _ (step_mem_center_of_opposite_split closed
    (h.opposite_pairs j) (fun b i => (h.pairwise_split i j).1 b) (fun b i => (h.pairwise_split i j).2 b) (fun S hS => hS j) a)
  have hπ : Measurable fun ω j => f j ω := measurable_pi_iff.2 hf
  refine ⟨C.pullbackTensorValuation _ hπ, fun j a => ⟨hfc j a, neg_level_cells_eq_opposite_steps C (h.opposite_pairs j)
    (fun b => hcell _ (step_mem_center_of_opposite_split closed (h.opposite_pairs j).symm (fun b i => (h.pairwise_split i j).2 b)
      (fun b i => (h.pairwise_split i j).1 b) (fun S hS => (hS j).symm) b)) (hf j) (hfc j) a⟩, fun S hS E hE => hAllSublatticeElementsSplit S hS _ (hπ hE)⟩

end Shukta.StoneCellRepresentation


namespace Shukta

namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]
open MetricCone
theorem IsCompatibleOppositeFamily.exists_filtration_representation {J : Type} [Fintype J] {x x' : J → ValuedFiltration L} (h : IsCompatibleOppositeFamily x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (realizeFiltration : Lp ℝ 2 ν → ValuedFiltration L), Isometry realizeFiltration ∧
      (∀ f g, realizeFiltration (f + g) = realizeFiltration f ⊞₂ realizeFiltration g) ∧ (∀ (c : ℝ≥0) f, realizeFiltration ((c : ℝ) • f) = c • realizeFiltration f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ realizeFiltration f = x j ∧ realizeFiltration (-f) = x' j) ∧
      (∀ f, (realizeFiltration f).slopeMeasure = ν.map f) ∧
      ∀ S, (∀ j, IsSplitElement (x j) (x' j) S) → ∀ f, IsSplitElement (realizeFiltration f) (realizeFiltration (-f)) S := by
  obtain ⟨C, hc, hk⟩ := StoneCellRepresentation.exists_common_cell_realization h
  refine ⟨C.ν, inferInstance, C.realizeFiltration, C.isometry_lp_filtration_map, C.map_addition_compatible, C.lp_filtration_map_smul,
    fun j => MeasurableFiltrationRealization.exists_lp_realizing_opposite_steps C (measurable_pi_apply j) (hc j), C.slope_measure_lp_realization,
    fun S hS f => (C.is_split_element_iff_step_decomposition S).1 (hk S hS) f⟩
end ValuedFiltration

end Shukta


namespace Shukta
variable {g : ℝ → ℝ}

theorem integrableOn_shift_of_antitone_tail (anti : Antitone g) (int : IntegrableOn g (Ioi 0))
    (s : ℝ) :
    IntegrableOn (fun r => g (r + s)) (Ioi 0) := by
  have e := (measurePreserving_add_right volume s).integrableOn_comp_preimage (measurableEmbedding_addRight s) (f := g) (s := Ioi s)
  rw [preimage_add_const_Ioi, sub_self] at e
  exact e.2 (((anti.antitoneOn (Icc s 0)).integrableOn_isCompact isCompact_Icc).union int |>.mono_set fun x hx => (le_or_gt x 0).imp (⟨le_of_lt hx, ·⟩) id)

/-- A nonnegative antitone function integrable on the positive half-line tends to zero at positive infinity. -/
theorem tendsto_zero_of_integrable_antitone (anti : Antitone g) (pos : ∀ r, 0 ≤ g r)
    (int : IntegrableOn g (Ioi 0)) :
    Tendsto g atTop (𝓝 0) := by
  have hbdd : BddBelow (range g) := ⟨0, forall_mem_range.2 pos⟩
  convert tendsto_atTop_ciInf anti hbdd
  by_contra h
  have hL := (le_ciInf pos).lt_of_ne h
  have hc : IntegrableOn (fun _ : ℝ => ⨅ r, g r) (Ioi 0) :=
    Integrable.mono' int aestronglyMeasurable_const (.of_forall fun r => (Real.norm_of_nonneg hL.le).trans_le (ciInf_le hbdd r))
  simp [integrableOn_const_iff, hL.ne'] at hc
end Shukta


namespace Shukta

/-- A point of a shifted valued lattice with an increasing shift orbit and integrable relative tails against the base point. -/
@[ext] structure ShiftedLatticeFiltration (L : Type*) [Lattice L] [ShiftedValuedLattice L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ ShiftedValuedLattice.shift s pt
  integrable_point_from_shifted_base : IntegrableOn (fun r => ContinuousValuedLattice.rel pt (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0)
  integrable_shifted_point_from_base : IntegrableOn (fun r => ContinuousValuedLattice.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r pt)) (Set.Ioi 0)
namespace ShiftedLatticeFiltration
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]
def local_scalar_map_eq_valuation_shift (F G : ShiftedLatticeFiltration L) (r : ℝ) : ℝ := ContinuousValuedLattice.rel F.pt (ShiftedValuedLattice.shift r G.pt)
/-- Defines distance by integrating the two directional relative valuations along positive shifts and taking the square root of twice the integral. -/
def shiftedLatticeDistance (F G : ShiftedLatticeFiltration L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (local_scalar_map_eq_valuation_shift F G r + local_scalar_map_eq_valuation_shift G F r))
theorem integrable_rel_base_shift_base : IntegrableOn
    (fun r => ContinuousValuedLattice.rel (ShiftedValuedLattice.base : L) (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0) :=
  integrableOn_zero.congr_fun
    (fun r hr => (ContinuousValuedLattice.rel_eq_zero_of_le (ShiftedValuedLattice.base_le_shift_of_nonneg r (le_of_lt hr))).symm) measurableSet_Ioi
def o : ShiftedLatticeFiltration L := ⟨ShiftedValuedLattice.base, ShiftedValuedLattice.base_le_shift_of_nonneg, integrable_rel_base_shift_base, integrable_rel_base_shift_base⟩
def integerMatrixDegreeDefect (F : ShiftedLatticeFiltration L) : ℝ := val F.pt
end ShiftedLatticeFiltration
namespace ShiftedValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]
theorem shift_zero_eq_self (a : L) : shift 0 a = a :=
  (shift 0).injective (by rw [← shift_add, add_zero])
theorem shift_neg_shift_cancel (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by
  rw [← shift_add, neg_add_cancel, shift_zero_eq_self]
theorem lattice_shift_shift_comm (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem rel_shift_shift_eq (s : ℝ) (a b : L) : ContinuousValuedLattice.rel (shift s a) (shift s b) = ContinuousValuedLattice.rel a b := by
  simp only [ContinuousValuedLattice.rel, ← OrderIso.map_inf, val_shift_eq_add_mul_rank, add_sub_add_right_eq_sub]
theorem shifted_lattice_rank_nonneg : 0 ≤ rank L := by
  simpa [val_shift_eq_add_mul_rank] using ContinuousValuedLattice.val_le_val_of_le (base_le_shift_of_nonneg (L := L) 1 zero_le_one)
private theorem monotone_shift_of_le_shift_nonneg {a : L} (h : ∀ s, 0 ≤ s → a ≤ shift s a) :
    Monotone fun s => shift s a := fun s t hst => by
  simpa [← shift_add] using (shift s).monotone (h (t - s) (sub_nonneg.2 hst))
private theorem rel_shift_left_eq_neg_shift_right (s : ℝ) (a b : L) :
    ContinuousValuedLattice.rel (shift s a) b = ContinuousValuedLattice.rel a (shift (-s) b) := by
  rw [← rel_shift_shift_eq s a, ← shift_add, add_neg_cancel, shift_zero_eq_self]
end ShiftedValuedLattice
namespace ShiftedLatticeFiltration
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]
open ContinuousValuedLattice ShiftedValuedLattice
theorem monotone_filtration_shift_orbit (F : ShiftedLatticeFiltration L) : Monotone fun s => ShiftedValuedLattice.shift s F.pt :=
  ShiftedValuedLattice.monotone_shift_of_le_shift_nonneg F.chain
private theorem antitone_rel_shift_base (a : L) : Antitone fun r => rel a (shift r base) :=
  fun _ _ h => rel_le_rel_of_right_ge a (ShiftedValuedLattice.monotone_shift_of_le_shift_nonneg base_le_shift_of_nonneg h)
private theorem antitone_base_rel_shift (a : L) :
    Antitone fun r => rel (base : L) (shift r a) := fun r r' h => by
  simpa [ShiftedValuedLattice.rel_shift_left_eq_neg_shift_right] using
    rel_le_rel_of_left_le (ShiftedValuedLattice.monotone_shift_of_le_shift_nonneg base_le_shift_of_nonneg (neg_le_neg h)) a
/-- Translating an admissible shifted lattice filtration preserves integrability of both relative tails against the base. -/
theorem integrable_tails_of_shift (s : ℝ) (F : ShiftedLatticeFiltration L) :
    IntegrableOn (fun r => rel (shift s F.pt) (shift r base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => rel base (shift r (shift s F.pt))) (Set.Ioi 0) := by
  refine ⟨?_, by simpa only [← shift_add] using
    integrableOn_shift_of_antitone_tail (antitone_base_rel_shift F.pt) F.integrable_shifted_point_from_base s⟩
  simpa only [ShiftedValuedLattice.rel_shift_left_eq_neg_shift_right, ← shift_add, add_comm] using
    integrableOn_shift_of_antitone_tail (antitone_rel_shift_base F.pt) F.integrable_point_from_shifted_base (-s)
def shift (s : ℝ) (F : ShiftedLatticeFiltration L) : ShiftedLatticeFiltration L where
  pt := ShiftedValuedLattice.shift s F.pt
  chain t ht := ShiftedValuedLattice.lattice_shift_shift_comm s t F.pt ▸ (ShiftedValuedLattice.shift s).monotone (F.chain t ht)
  integrable_point_from_shifted_base := (integrable_tails_of_shift s F).1
  integrable_shifted_point_from_base := (integrable_tails_of_shift s F).2
@[simp] theorem shift_point_eq_lattice_shift (s : ℝ) (F : ShiftedLatticeFiltration L) : (F.shift s).pt = ShiftedValuedLattice.shift s F.pt := rfl
@[simp] theorem origin_point_eq_shift_base : (o : ShiftedLatticeFiltration L).pt = ShiftedValuedLattice.base := rfl
theorem valuation_shift_eq_add_mul_rank (s : ℝ) (F : ShiftedLatticeFiltration L) : (F.shift s).integerMatrixDegreeDefect = F.integerMatrixDegreeDefect + s * ShiftedValuedLattice.rank L :=
  val_shift_eq_add_mul_rank s F.pt
/-- Points lying between two admissible shifted lattice filtration points satisfy both required relative-tail integrability conditions. -/
theorem integrable_shift_tails_of_between {F G : ShiftedLatticeFiltration L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => rel a (ShiftedValuedLattice.shift r base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => rel base (ShiftedValuedLattice.shift r a)) (Set.Ioi 0) :=
  ⟨Integrable.mono' G.integrable_point_from_shifted_base (antitone_rel_shift_base a).measurable.aestronglyMeasurable
      (ae_of_all _ fun _ => by simpa [abs_of_nonneg, rel_nonneg] using rel_le_rel_of_left_le h₂ _),
    Integrable.mono' F.integrable_shifted_point_from_base (antitone_base_rel_shift a).measurable.aestronglyMeasurable
      (ae_of_all _ fun r => by simpa [abs_of_nonneg, rel_nonneg] using rel_le_rel_of_right_ge _ ((ShiftedValuedLattice.shift r).monotone h₁))⟩
end ShiftedLatticeFiltration

end Shukta


open Set
namespace Shukta

/-- A continuous real function satisfying the symmetric midpoint convexity condition is convex on the real line. -/
theorem convexOn_univ_of_continuous_midpoint {f : ℝ → ℝ} (hc : Continuous f)
    (hm : ∀ z h, 0 ≤ h → 2 * f z ≤ f (z - h) + f (z + h)) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  wlog hpq : p < q generalizing p q a b
  · rcases (not_lt.1 hpq).eq_or_lt with rfl | h
    · simp [← add_mul, hab]
    · simpa [add_comm] using this q trivial p trivial b a hb ha (by linarith) h
  obtain rfl : a = 1 - b := by linarith
  have hq := sub_ne_zero.2 hpq.ne'
  have := nonpos_on_Icc_of_midpoint_and_endpoints (g := fun u => f u - f p - (f q - f p) / (q - p) * (u - p))
    hpq.le (by fun_prop) (fun c h hh _ _ => by linarith [hm c h hh]) (by simp)
    (by field_simp; ring) ((1 - b) * p + b * q) ⟨by nlinarith, by nlinarith⟩
  have hs : (f q - f p) / (q - p) * ((1 - b) * p + b * q - p) = b * (f q - f p) := by
    field_simp; ring
  linarith

end Shukta


namespace Shukta
namespace ShiftedLatticeFiltration
open ContinuousValuedLattice ShiftedValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L] (F G H : ShiftedLatticeFiltration L)

theorem shifted_lattice_loss_nonneg (r : ℝ) : 0 ≤ local_scalar_map_eq_valuation_shift F G r := rel_nonneg _ _

theorem antitone_shifted_lattice_loss : Antitone (local_scalar_map_eq_valuation_shift F G) := fun _ _ h => rel_le_rel_of_right_ge _ (monotone_filtration_shift_orbit G h)

theorem shifted_loss_add_shift_le_add (r r' : ℝ) : local_scalar_map_eq_valuation_shift F H (r + r') ≤ local_scalar_map_eq_valuation_shift F G r + local_scalar_map_eq_valuation_shift G H r' := by
  simpa only [local_scalar_map_eq_valuation_shift, shift_add, rel_shift_shift_eq] using rel_triangle_bound F.pt (ShiftedValuedLattice.shift r G.pt) (ShiftedValuedLattice.shift r (ShiftedValuedLattice.shift r' H.pt))

/-- Negative shifts are expressed through the reverse directional loss plus the valuation difference and the rank times the shift. -/
theorem shifted_loss_neg_eq_swap_add (r : ℝ) : local_scalar_map_eq_valuation_shift F G (-r) = local_scalar_map_eq_valuation_shift G F r + (F.integerMatrixDegreeDefect - G.integerMatrixDegreeDefect) + r * rank L := by
  have h := rel_shift_shift_eq r F.pt (ShiftedValuedLattice.shift (-r) G.pt)
  rw [lattice_shift_shift_comm, shift_neg_shift_cancel] at h
  unfold local_scalar_map_eq_valuation_shift integerMatrixDegreeDefect
  linarith [val_sub_eq_rel_sub_rel (ShiftedValuedLattice.shift r F.pt) G.pt, val_shift_eq_add_mul_rank r F.pt]

theorem shifted_loss_self_eq_zero_of_nonneg {r : ℝ} (hr : 0 ≤ r) : local_scalar_map_eq_valuation_shift F F r = 0 := rel_eq_zero_of_le (F.chain r hr)

theorem continuous_shifted_lattice_loss : Continuous (local_scalar_map_eq_valuation_shift F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun x y => ?_).continuous
  rcases le_total x y with hxy | hxy
  · have h2 := val_sub_eq_rel_sub_rel (ShiftedValuedLattice.shift y G.pt) (ShiftedValuedLattice.shift x G.pt)
    rw [rel_eq_zero_of_le (monotone_filtration_shift_orbit G hxy), val_shift_eq_add_mul_rank, val_shift_eq_add_mul_rank] at h2
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
    unfold local_scalar_map_eq_valuation_shift
    linarith [rel_triangle_bound F.pt (ShiftedValuedLattice.shift y G.pt) (ShiftedValuedLattice.shift x G.pt)]
  · nlinarith [antitone_shifted_lattice_loss F G hxy, shifted_lattice_rank_nonneg (L := L), dist_nonneg (x := x) (y := y)]

private theorem val_inf_rectangle_inequality {a a' b b' : L} (ha : a ≤ a') (hb : b ≤ b') :
    val (a ⊓ b') + val (a' ⊓ b) ≤ val (a' ⊓ b') + val (a ⊓ b) := by
  linarith [ContinuousValuedLattice.val_sup_add_val_inf (a ⊓ b') (a' ⊓ b), val_le_val_of_le (sup_le (inf_le_inf_right b' ha) (inf_le_inf_left a' hb)),
    val_le_val_of_le (inf_le_inf (inf_le_left : a ⊓ b' ≤ a) (inf_le_right : a' ⊓ b ≤ b))]

/-- The valuation of the meet of two shifted points is the first shifted valuation minus the loss at the difference of shifts. -/
theorem val_inf_shifts_eq_val_sub_loss (β γ : ℝ) : val (ShiftedValuedLattice.shift β F.pt ⊓ ShiftedValuedLattice.shift γ G.pt) =
    F.integerMatrixDegreeDefect + β * rank L - local_scalar_map_eq_valuation_shift F G (γ - β) := by
  rw [show ShiftedValuedLattice.shift γ G.pt = ShiftedValuedLattice.shift β (ShiftedValuedLattice.shift (γ - β) G.pt) by rw [← shift_add]; ring_nf,
    ← OrderIso.map_inf, val_shift_eq_add_mul_rank]
  unfold local_scalar_map_eq_valuation_shift rel integerMatrixDegreeDefect
  ring

/-- The relative loss between two points of a shifted lattice is convex as a function of the shift parameter. -/
theorem convexOn_shifted_lattice_loss : ConvexOn ℝ univ (local_scalar_map_eq_valuation_shift F G) := by
  refine convexOn_univ_of_continuous_midpoint (continuous_shifted_lattice_loss F G) fun z h hh => ?_
  have e1 := val_inf_shifts_eq_val_sub_loss F G 0 (z + h)
  have e2 := val_inf_shifts_eq_val_sub_loss F G h z
  have e3 := val_inf_shifts_eq_val_sub_loss F G h (z + h)
  have e4 := val_inf_shifts_eq_val_sub_loss F G 0 z
  simp only [sub_zero, add_sub_cancel_right] at e1 e3 e4
  linarith [val_inf_rectangle_inequality (monotone_filtration_shift_orbit F hh) (monotone_filtration_shift_orbit G (le_add_of_nonneg_right hh : z ≤ z + h))]

theorem integrableOn_mul_arg_pos_Ioi {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).mpr (by rwa [mul_zero])

theorem integrableOn_shift_loss_pos (F G : ShiftedLatticeFiltration L) : IntegrableOn (local_scalar_map_eq_valuation_shift F G) (Set.Ioi 0) := by
  refine ((integrableOn_mul_arg_pos_Ioi F.integrable_point_from_shifted_base one_half_pos).add
    (integrableOn_mul_arg_pos_Ioi G.integrable_shifted_point_from_base one_half_pos)).mono'
      (continuous_shifted_lattice_loss F G).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (shifted_lattice_loss_nonneg F G r)]
  have h := shifted_loss_add_shift_le_add F o G (1 / 2 * r) (1 / 2 * r)
  rwa [← add_mul, add_halves, one_mul] at h

theorem tendsto_shifted_loss_atTop_zero : Tendsto (local_scalar_map_eq_valuation_shift F G) atTop (𝓝 0) :=
  tendsto_zero_of_integrable_antitone (antitone_shifted_lattice_loss F G) (shifted_lattice_loss_nonneg F G) (integrableOn_shift_loss_pos F G)

/-- At negative infinity the loss plus the shift times the rank converges to the valuation difference. -/
theorem tendsto_shifted_loss_add_rank_atBot :
    Tendsto (fun r => local_scalar_map_eq_valuation_shift F G r + r * rank L) atBot (𝓝 (F.integerMatrixDegreeDefect - G.integerMatrixDegreeDefect)) := by
  have h := ((tendsto_shifted_loss_atTop_zero G F).comp tendsto_neg_atBot_atTop).add_const (F.integerMatrixDegreeDefect - G.integerMatrixDegreeDefect)
  rw [zero_add] at h
  refine h.congr fun r => ?_
  have := shifted_loss_neg_eq_swap_add F G (-r)
  simp only [neg_neg, Function.comp_apply] at this ⊢
  linarith

theorem shifted_lattice_distance_nonneg : 0 ≤ shiftedLatticeDistance F G := Real.sqrt_nonneg _

/-- The squared shifted-lattice distance is given by the integrated symmetrized loss or its equivalent second-moment formula. -/
theorem shifted_lattice_distance_sq_formula : shiftedLatticeDistance F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (local_scalar_map_eq_valuation_shift F G r + local_scalar_map_eq_valuation_shift G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (shifted_lattice_loss_nonneg F G r) (shifted_lattice_loss_nonneg G F r)))

/-- The squared shifted-lattice distance satisfies a weighted two-leg bound for positive weights adding to one. -/
theorem shifted_dist_sq_le_weighted_add {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    shiftedLatticeDistance F H ^ 2 ≤ shiftedLatticeDistance F G ^ 2 / t + shiftedLatticeDistance G H ^ 2 / t' := by
  have iA := integrableOn_mul_arg_pos_Ioi ((integrableOn_shift_loss_pos F G).add (integrableOn_shift_loss_pos G F)) ht
  have iB := integrableOn_mul_arg_pos_Ioi ((integrableOn_shift_loss_pos G H).add (integrableOn_shift_loss_pos H G)) ht'
  have eA := integral_comp_mul_left_Ioi (fun r => local_scalar_map_eq_valuation_shift F G r + local_scalar_map_eq_valuation_shift G F r) 0 ht
  have eB := integral_comp_mul_left_Ioi (fun r => local_scalar_map_eq_valuation_shift G H r + local_scalar_map_eq_valuation_shift H G r) 0 ht'
  simp only [mul_zero, smul_eq_mul, Pi.add_apply] at eA eB iA iB
  have key := setIntegral_mono ((integrableOn_shift_loss_pos F H).add (integrableOn_shift_loss_pos H F)) (iA.add iB) fun r => by
    have h1 := shifted_loss_add_shift_le_add F G H (t * r) (t' * r)
    have h2 := shifted_loss_add_shift_le_add H G F (t' * r) (t * r)
    rw [← add_mul, sum, one_mul] at h1
    rw [← add_mul, add_comm t', sum, one_mul] at h2
    simp only [Pi.add_apply]
    linarith
  rw [integral_add' iA iB, eA, eB] at key
  simp only [Pi.add_apply] at key
  simp only [shifted_lattice_distance_sq_formula, div_eq_mul_inv]
  linarith

theorem shifted_dist_triangle_of_pos (h₁ : 0 < shiftedLatticeDistance F G) (h₂ : 0 < shiftedLatticeDistance G H) :
    shiftedLatticeDistance F H ≤ shiftedLatticeDistance F G + shiftedLatticeDistance G H := by
  have hab := add_pos h₁ h₂
  have h := shifted_dist_sq_le_weighted_add F G H (div_pos h₁ hab) (div_pos h₂ hab)
    (by rw [← add_div, div_self hab.ne'])
  field_simp at h
  nlinarith [shifted_lattice_distance_nonneg F H]

end ShiftedLatticeFiltration
end Shukta



namespace Shukta
namespace SlopeExcessIntegrals

/-- For a nonnegative locally integrable function, convergence of its truncated integrals to a finite limit identifies the positive-half-line integral. -/
private theorem lintegral_Ioi_eq_of_interval_limit {h : ℝ → ℝ} {I : ℝ} (nn : ∀ t, 0 ≤ h t)
    (ii : ∀ b, IntervalIntegrable h volume 0 b)
    (lim : Tendsto (fun b => ∫ t in (0:ℝ)..b, h t) atTop (𝓝 I)) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (h t) = ENNReal.ofReal I ∧ 0 ≤ I := by
  have hI : IntegrableOn h (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto I 0 (fun b => (ii b).1) tendsto_id
      (by simpa [Real.norm_eq_abs, abs_of_nonneg, nn] using lim)
  have e := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hI tendsto_id) lim
  refine ⟨?_, e ▸ setIntegral_nonneg measurableSet_Ioi fun t _ => nn t⟩
  rw [← e, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ nn)]

private theorem integrable_and_integral_eq_of_lintegral {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    {v : ℝ} (profile_measurable : Measurable f) (nn : ∀ a, 0 ≤ f a)
    (h : ∫⁻ a, ENNReal.ofReal (f a) ∂ν = ENNReal.ofReal v ∧ 0 ≤ v) :
    Integrable f ν ∧ ∫ a, f a ∂ν = v := by
  have hIntegrandAeNonnegative : 0 ≤ᵐ[ν] f := ae_of_all _ nn
  refine ⟨⟨profile_measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hIntegrandAeNonnegative).2 (by simp [h.1])⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hIntegrandAeNonnegative profile_measurable.aestronglyMeasurable, h.1, ENNReal.toReal_ofReal h.2]

/-- A function bounded between unit backward and forward secants converges to the slope of the affine asymptote along a translation-invariant filter. -/
private theorem tendsto_of_secant_bounds_of_affine_lim {φ S : ℝ → ℝ} {l : Filter ℝ}
    (between : ∀ t, φ t - φ (t - 1) ≤ S t ∧ S t ≤ φ (t + 1 + 1) - φ (t + 1))
    (move : ∀ s, Tendsto (· + s) l l) {n c : ℝ}
    (lim : Tendsto (fun r => φ r + r * n) l (𝓝 c)) : Tendsto S l (𝓝 (-n)) := by
  have lo := ((lim.comp (move 0)).sub (lim.comp (move (-1)))).sub_const n
  have hi := ((lim.comp (move 2)).sub (lim.comp (move 1))).sub_const n
  rw [sub_self, zero_sub] at lo hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (lo.congr fun t => by simp; ring_nf)
    (hi.congr fun t => by simp; ring_nf) (fun t => (between t).1) (fun t => (between t).2)

theorem exists_measure_of_tail_representation {φ : ℝ → ℝ} (convex_distance_profile : ConvexOn ℝ univ φ) {n c : ℝ}
    (top : Tendsto φ atTop (𝓝 0))
    (bot : Tendsto (fun r => φ r + r * n) atBot (𝓝 c)) :
    ∃ μ : Measure ℝ, μ univ = ENNReal.ofReal n ∧
      Integrable (fun a => a) μ ∧ ∫ a, a ∂μ = c ∧ ∀ r, ∫ a, max (a - r) 0 ∂μ = φ r := by
  have hI (x : ℝ) : x ∈ interior univ := by simp
  have mono : Monotone fun t => derivWithin φ (Ioi t) t := fun x y => convex_distance_profile.monotoneOn_rightDeriv (hI x) (hI y)
  set F := mono.stieltjesFunction with hF
  have between (t : ℝ) : φ t - φ (t - 1) ≤ F t ∧ F t ≤ φ (t + 1 + 1) - φ (t + 1) := by
    rw [hF, mono.stieltjesFunction_eq]
    refine ⟨le_trans ?_ (mono.le_rightLim le_rfl), (mono.rightLim_le (lt_add_one t)).trans ?_⟩
    · simpa [slope_def_field] using (convex_distance_profile.slope_le_leftDeriv_of_mem_interior (mem_univ (t - 1))
        (hI t) (sub_one_lt t)).trans (convex_distance_profile.leftDeriv_le_rightDeriv_of_mem_interior (hI t))
    · simpa [slope_def_field] using convex_distance_profile.rightDeriv_le_slope (mem_univ _) (mem_univ (t + 1 + 1))
        (lt_add_one _) (convex_distance_profile.differentiableWithinAt_Ioi_of_mem_interior (hI _))
  have hRightDerivAtTop : Tendsto F atTop (𝓝 0) := by
    simpa using tendsto_of_secant_bounds_of_affine_lim between (fun s => tendsto_atTop_add_const_right _ s tendsto_id) (n := 0) (c := 0) (by simpa using top)
  have hRightDerivAtBot : Tendsto F atBot (𝓝 (-n)) :=
    tendsto_of_secant_bounds_of_affine_lim between (fun s => tendsto_atBot_add_const_right _ s tendsto_id) bot
  have hFi (a b : ℝ) : ∫ t in a..b, F t = φ b - φ a := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right ((convex_distance_profile.continuousOn isOpen_univ).mono (subset_univ _))
      (fun x _ => convex_distance_profile.hasDerivWithinAt_rightDeriv_of_mem_interior (hI x)) mono.intervalIntegrable]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((mono.monotoneOn univ).countable_not_continuousWithinAt_Ioi.measure_zero volume)] with t ht _
    simp only [mem_univ, univ_inter, true_and, not_not] at ht
    rw [hF, mono.stieltjesFunction_eq]
    exact rightLim_eq_of_tendsto ht
  have upper (r : ℝ) : ∫⁻ a, ENNReal.ofReal (max (a - r) 0) ∂F.measure = ENNReal.ofReal (φ r) ∧
      0 ≤ φ r := by
    rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun a => le_max_right (a - r) 0)
      (by fun_prop), setLIntegral_congr_fun measurableSet_Ioi (g := fun t => ENNReal.ofReal (-F (r + t))) fun t (ht : 0 < t) => by
      simp only [show {a : ℝ | t < max (a - r) 0} = Ioi (r + t) by
        ext a; simp [lt_max_iff, ht.not_gt]; grind, F.measure_Ioi hRightDerivAtTop, zero_sub]]
    have eq (b : ℝ) : ∫ t in (0:ℝ)..b, -F (r + t) = φ r - φ (r + b) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_left, hFi, add_zero]
      ring
    refine lintegral_Ioi_eq_of_interval_limit (fun t => neg_nonneg.2 (F.mono.ge_of_tendsto hRightDerivAtTop _))
      (fun b => Antitone.intervalIntegrable fun x y hxy => neg_le_neg (F.mono (by linarith)))
      (Tendsto.congr (fun b => (eq b).symm) ?_)
    simpa using tendsto_const_nhds.sub (top.comp (tendsto_atTop_add_const_left _ r tendsto_id))
  have lower : ∫⁻ a, ENNReal.ofReal (max (-a) 0) ∂F.measure = ENNReal.ofReal (φ 0 - c) ∧
      0 ≤ φ 0 - c := by
    rw [lintegral_eq_lintegral_meas_le _ (ae_of_all _ fun a => le_max_right (-a) 0)
      (by fun_prop), setLIntegral_congr_fun measurableSet_Ioi (g := fun t => ENNReal.ofReal (F (-t) + n)) fun t (ht : 0 < t) => by
      simp only [show {a : ℝ | t ≤ max (-a) 0} = Iic (-t) by
        ext a; simp [le_max_iff, ht.not_ge]; grind, F.measure_Iic hRightDerivAtBot, sub_neg_eq_add]]
    have eq (b : ℝ) : ∫ t in (0:ℝ)..b, (F (-t) + n) = φ 0 - (φ (-b) + -b * n) := by
      rw [intervalIntegral.integral_comp_neg (fun x => F x + n), intervalIntegral.integral_add F.mono.intervalIntegrable intervalIntegrable_const,
        hFi, intervalIntegral.integral_const, neg_zero, smul_eq_mul]
      ring
    refine lintegral_Ioi_eq_of_interval_limit (fun t => by linarith [F.mono.le_of_tendsto hRightDerivAtBot (-t)])
      (fun b => Antitone.intervalIntegrable fun x y hxy => by linarith [F.mono (neg_le_neg hxy)])
      (Tendsto.congr (fun b => (eq b).symm) ?_)
    exact tendsto_const_nhds.sub (bot.comp tendsto_neg_atTop_atBot)
  have up := fun r => integrable_and_integral_eq_of_lintegral (by fun_prop) (fun a => le_max_right _ _) (upper r)
  obtain ⟨finite_alphabet_instance, e1⟩ := up 0
  obtain ⟨alphabet_auxiliary_instance, e2⟩ := integrable_and_integral_eq_of_lintegral (by fun_prop) (fun a => le_max_right _ _) lower
  have id_eq : (fun a : ℝ => a) = fun a => max (a - 0) 0 - max (-a) 0 := by
    ext a; simp [max_zero_sub_max_neg_zero_eq_self]
  refine ⟨F.measure, by simp [F.measure_univ hRightDerivAtBot hRightDerivAtTop], id_eq ▸ finite_alphabet_instance.sub alphabet_auxiliary_instance, ?_,
    fun r => (up r).2⟩
  rw [id_eq, integral_sub finite_alphabet_instance alphabet_auxiliary_instance, e1, e2]; ring

private theorem lintegral_positive_part_Ioi_half_sq {m : ℝ} (hm : 0 ≤ m) :
    ∫⁻ r in Ioi 0, ENNReal.ofReal (max (m - r) 0) = ENNReal.ofReal (m ^ 2 / 2) := by
  have hc : Continuous fun r : ℝ => max (m - r) 0 := by fun_prop
  refine (lintegral_Ioi_eq_of_interval_limit (fun r => le_max_right _ _) (fun b => hc.intervalIntegrable _ _)
    (tendsto_const_nhds.congr' ?_)).1
  filter_upwards [eventually_ge_atTop m] with b hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 m) (hc.intervalIntegrable m b),
    intervalIntegral.integral_congr (a := 0) (b := m) (g := fun r => m - r) fun r hr => by grind [uIcc_of_le hm],
    intervalIntegral.integral_congr (a := m) (b := b) (g := fun _ => (0:ℝ)) fun r hr => by grind [uIcc_of_le hb],
    intervalIntegral.integral_comp_sub_left (fun x => x)]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}

theorem integrable_threshold_integrand (int : Integrable X μ) (r : ℝ) :
    Integrable (fun ω => max (X ω - r) 0) μ :=
  (int.sub (integrable_const r)).pos_part

/-- Integrability of the symmetric excess profile yields a finite second moment equal to twice its integral over positive thresholds. -/
theorem sq_integral_eq_integrated_excess_tails (profile_measurable : Measurable X) (int : Integrable X μ)
    (conv : IntegrableOn
      (fun r => ∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ) (Ioi 0)) :
    Integrable (fun ω => X ω ^ 2) μ ∧
      ∫ ω, X ω ^ 2 ∂μ =
        2 * ∫ r in Ioi 0, (∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ) := by
  set J := ∫ r in Ioi 0, (∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ)
  have neg : ∀ r, Integrable (fun ω => max (-X ω - r) 0) μ := integrable_threshold_integrand int.neg
  have nn (r : ℝ) : 0 ≤ ∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ := by positivity
  have inner : ∀ r, ∫⁻ ω, ENNReal.ofReal (max (X ω - r) 0 + max (-X ω - r) 0) ∂μ =
      ENNReal.ofReal (∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ) := fun r => by
    rw [← integral_add (integrable_threshold_integrand int r) (neg r)]
    exact (ofReal_integral_eq_lintegral_ofReal ((integrable_threshold_integrand int r).add (neg r))
      (ae_of_all _ fun ω => add_nonneg (le_max_right _ _) (le_max_right _ _))).symm
  have point (y : ℝ) : ∫⁻ r in Ioi 0, ENNReal.ofReal (max (y - r) 0 + max (-y - r) 0) =
      ENNReal.ofReal (y ^ 2 / 2) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (g := fun r => ENNReal.ofReal (max (|y| - r) 0))
      fun r (hr : 0 < r) => congrArg ENNReal.ofReal (by grind [abs_of_nonneg, abs_of_nonpos]),
      lintegral_positive_part_Ioi_half_sq (abs_nonneg y), sq_abs]
  have total : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2 / 2) ∂μ = ENNReal.ofReal J := by
    simp only [← point]
    rw [lintegral_lintegral_swap (by fun_prop)]
    simp only [inner]
    exact (ofReal_integral_eq_lintegral_ofReal conv (ae_of_all _ nn)).symm
  have sumThresholdSup := integrable_and_integral_eq_of_lintegral (by fun_prop) (fun ω => by positivity) ⟨total, setIntegral_nonneg measurableSet_Ioi fun r _ => nn r⟩
  rw [integral_div] at sumThresholdSup
  exact ⟨by simpa using sumThresholdSup.1.mul_const 2, by linarith [sumThresholdSup.2]⟩

theorem integral_abs_le_sqrt_mass_mul_L2 (int : Integrable X μ) (sq : Integrable (fun ω => X ω ^ 2) μ) :
    ∫ ω, |X ω| ∂μ ≤ √(μ.real univ) * √(∫ ω, X ω ^ 2 ∂μ) := by
  set A := ∫ ω, |X ω| ∂μ
  set B := ∫ ω, X ω ^ 2 ∂μ
  have key : ∀ t : ℝ, 0 ≤ μ.real univ * (t * t) + (-2 * A) * t + B := fun t => by
    have h := integral_mono (g := fun ω => X ω ^ 2 + t ^ 2) (int.abs.const_mul (2 * t))
      (sq.add (integrable_const (t ^ 2)))
      (fun ω => by nlinarith [sq_nonneg (|X ω| - t), sq_abs (X ω)])
    rw [integral_const_mul, integral_add sq (integrable_const _), integral_const,
      smul_eq_mul] at h
    nlinarith [h]
  have d := discrim_le_zero key
  rw [discrim] at d
  rw [← Real.sqrt_mul measureReal_nonneg]
  exact (le_abs_self A).trans (Real.abs_le_sqrt (by nlinarith))

end SlopeExcessIntegrals
end Shukta


namespace Shukta
namespace ShiftedLatticeFiltration
open ContinuousValuedLattice ShiftedValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

/-- A measure has the prescribed lattice rank and first moment and realizes directional shift loss through positive-part slope integrals. -/
structure IsShiftedSlopeMeasure (F G : ShiftedLatticeFiltration L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.integerMatrixDegreeDefect - G.integerMatrixDegreeDefect
  shift_loss_eq_integral_excess : ∀ r, ∫ a, max (a - r) 0 ∂μ = local_scalar_map_eq_valuation_shift F G r

/-- Every pair of shifted lattice filtrations admits a slope measure realizing its directional loss, total rank, and valuation difference. -/
theorem exists_shifted_slope_measure (F G : ShiftedLatticeFiltration L) : ∃ μ, IsShiftedSlopeMeasure F G μ :=
  let ⟨μ, hm, hi, he, hl⟩ := SlopeExcessIntegrals.exists_measure_of_tail_representation (convexOn_shifted_lattice_loss F G) (tendsto_shifted_loss_atTop_zero F G)
    (tendsto_shifted_loss_add_rank_atBot F G)
  ⟨μ, hm, hi, he, hl⟩

namespace IsShiftedSlopeMeasure
variable {F G : ShiftedLatticeFiltration L} {μ : Measure ℝ} (h : IsShiftedSlopeMeasure F G μ)
include h

theorem isFiniteMeasure_of_shifted_slope_law : IsFiniteMeasure μ :=
  ⟨by rw [h.mass]; exact ENNReal.ofReal_lt_top⟩

theorem real_mass_eq_total_rank : μ.real univ = rank L := by
  rw [Measure.real, h.mass, ENNReal.toReal_ofReal shifted_lattice_rank_nonneg]

theorem reverse_shifted_loss_eq_neg_excess (r : ℝ) : local_scalar_map_eq_valuation_shift G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.isFiniteMeasure_of_shifted_slope_law
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := by
    funext a; rw [max_def, max_def]; split_ifs <;> linarith
  rw [e, integral_sub (g := fun a => a + r) (SlopeExcessIntegrals.integrable_threshold_integrand h.integrable (-r))
    (h.integrable.add (integrable_const r)), integral_add h.integrable (integrable_const r), h.mean,
    integral_const, smul_eq_mul, h.real_mass_eq_total_rank, h.shift_loss_eq_integral_excess, shifted_loss_neg_eq_swap_add F G r]
  ring

/-- The squared distance after shifting the first point is the second moment of the slopes shifted by the same amount. -/
theorem shifted_dist_sq_eq_integral_shift_sq (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ shiftedLatticeDistance (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.isFiniteMeasure_of_shifted_slope_law
  have e (r : ℝ) : local_scalar_map_eq_valuation_shift (F.shift s) G r + local_scalar_map_eq_valuation_shift G (F.shift s) r =
      ∫ a, max ((a + s) - r) 0 ∂μ + ∫ a, max (-(a + s) - r) 0 ∂μ := by
    have e1 : local_scalar_map_eq_valuation_shift (F.shift s) G r = local_scalar_map_eq_valuation_shift F G (r - s) := by
      simp only [local_scalar_map_eq_valuation_shift, shift_point_eq_lattice_shift]
      rw [← rel_shift_shift_eq s F.pt, ← shift_add, add_sub_cancel]
    have e2 : local_scalar_map_eq_valuation_shift G (F.shift s) r = local_scalar_map_eq_valuation_shift G F (r + s) := by
      simp only [local_scalar_map_eq_valuation_shift, shift_point_eq_lattice_shift, ← shift_add]
    rw [e1, e2, ← h.shift_loss_eq_integral_excess, h.reverse_shifted_loss_eq_neg_excess]
    congr! 4 <;> ring
  obtain ⟨hi, hq⟩ := SlopeExcessIntegrals.sq_integral_eq_integrated_excess_tails (X := fun a => a + s) (by fun_prop)
    (h.integrable.add (integrable_const s)) (((integrableOn_shift_loss_pos _ G).add
      (integrableOn_shift_loss_pos G _)).congr_fun (fun r _ => e r) measurableSet_Ioi)
  exact ⟨hi, by rw [ShiftedLatticeFiltration.shifted_lattice_distance_sq_formula, hq]; simp only [e]⟩

theorem integrable_sq_shifted_slope : Integrable (fun a => a ^ 2) μ := by
  simpa using (h.shifted_dist_sq_eq_integral_shift_sq 0).1

theorem shifted_lattice_distance_sq_formula : shiftedLatticeDistance F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have e : F.shift 0 = F := ShiftedLatticeFiltration.ext (by simp [shift_zero_eq_self])
  simpa [e] using (h.shifted_dist_sq_eq_integral_shift_sq 0).2

end IsShiftedSlopeMeasure

theorem valuation_dist_le_sqrt_rank_mul_shifted (F G : ShiftedLatticeFiltration L) : valuationDistance F.pt G.pt ≤ √(rank L) * shiftedLatticeDistance F G := by
  obtain ⟨μ, h⟩ := exists_shifted_slope_measure F G
  have := h.isFiniteMeasure_of_shifted_slope_law
  have hd : valuationDistance F.pt G.pt = local_scalar_map_eq_valuation_shift F G 0 + local_scalar_map_eq_valuation_shift G F 0 := by
    simp only [local_scalar_map_eq_valuation_shift, shift_zero_eq_self, valuation_distance_eq_rel_add_rel]
  rw [hd, ← h.shift_loss_eq_integral_excess, h.reverse_shifted_loss_eq_neg_excess, ← integral_add (SlopeExcessIntegrals.integrable_threshold_integrand h.integrable 0)
    (SlopeExcessIntegrals.integrable_threshold_integrand (X := fun a => -a) h.integrable.neg 0)]
  simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  refine (SlopeExcessIntegrals.integral_abs_le_sqrt_mass_mul_L2 (X := fun a => a) h.integrable h.integrable_sq_shifted_slope).trans_eq ?_
  rw [h.real_mass_eq_total_rank, ← h.shifted_lattice_distance_sq_formula, Real.sqrt_sq (shifted_lattice_distance_nonneg F G)]

/-- Vanishing directional losses at a common nonnegative shift bound the distance by that shift times the square root of the rank. -/
theorem shifted_dist_le_of_losses_eq_zero {F G : ShiftedLatticeFiltration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : local_scalar_map_eq_valuation_shift F G δ = 0)
    (h₂ : local_scalar_map_eq_valuation_shift G F δ = 0) :
    shiftedLatticeDistance F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := exists_shifted_slope_measure F G
  have := h.isFiniteMeasure_of_shifted_slope_law
  have hb : ∀ᵐ a ∂μ, a ^ 2 ≤ δ ^ 2 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
      (SlopeExcessIntegrals.integrable_threshold_integrand h.integrable δ)).1 ((h.shift_loss_eq_integral_excess δ).trans h₁),
      (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
      (SlopeExcessIntegrals.integrable_threshold_integrand (X := fun a => -a) h.integrable.neg δ)).1 ((h.reverse_shifted_loss_eq_neg_excess δ).symm.trans h₂)] with a e1 e2
    simp only [Pi.zero_apply, max_eq_right_iff, sub_nonpos] at e1 e2
    nlinarith
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [h.shifted_lattice_distance_sq_formula, mul_pow, Real.sq_sqrt shifted_lattice_rank_nonneg, ← h.real_mass_eq_total_rank]
  exact (integral_mono_ae h.integrable_sq_shifted_slope (integrable_const _) hb).trans_eq (by simp [mul_comm])

end ShiftedLatticeFiltration
end Shukta


namespace Shukta

namespace ShiftedLatticeFiltration
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

theorem shifted_lattice_distance_self (F : ShiftedLatticeFiltration L) : shiftedLatticeDistance F F = 0 :=
  ((shifted_dist_le_of_losses_eq_zero le_rfl (shifted_loss_self_eq_zero_of_nonneg F le_rfl)
    (shifted_loss_self_eq_zero_of_nonneg F le_rfl)).trans_eq (zero_mul _)).antisymm (shifted_lattice_distance_nonneg F F)

theorem shifted_lattice_distance_comm (F G : ShiftedLatticeFiltration L) : shiftedLatticeDistance F G = shiftedLatticeDistance G F := by
  simp only [shiftedLatticeDistance, add_comm (local_scalar_map_eq_valuation_shift F G _)]

theorem eq_of_shifted_lattice_distance_zero {F G : ShiftedLatticeFiltration L} (h : shiftedLatticeDistance F G = 0) : F = G :=
  ShiftedLatticeFiltration.ext (ContinuousValuedLattice.eq_of_valuation_distance_eq_zero (((valuation_dist_le_sqrt_rank_mul_shifted F G).trans_eq (by rw [h, mul_zero])).antisymm (ContinuousValuedLattice.valuation_distance_nonneg _ _)))

theorem shifted_lattice_distance_triangle (F G H : ShiftedLatticeFiltration L) : shiftedLatticeDistance F H ≤ shiftedLatticeDistance F G + shiftedLatticeDistance G H := by
  rcases (shifted_lattice_distance_nonneg F G).eq_or_lt with h₁ | h₁
  · simp [eq_of_shifted_lattice_distance_zero h₁.symm, shifted_lattice_distance_self]
  rcases (shifted_lattice_distance_nonneg G H).eq_or_lt with h₂ | h₂
  · simp [eq_of_shifted_lattice_distance_zero h₂.symm, shifted_lattice_distance_self]
  exact shifted_dist_triangle_of_pos F G H h₁ h₂

instance : MetricSpace (ShiftedLatticeFiltration L) where
  dist := shiftedLatticeDistance
  dist_self := shifted_lattice_distance_self
  dist_comm := shifted_lattice_distance_comm
  dist_triangle := shifted_lattice_distance_triangle
  eq_of_dist_eq_zero := eq_of_shifted_lattice_distance_zero

theorem dist_eq_sqrt_integrated_shift_loss (F G : ShiftedLatticeFiltration L) :
    dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (local_scalar_map_eq_valuation_shift F G r + local_scalar_map_eq_valuation_shift G F r)) := rfl


/-- The valuation distance of the underlying points is bounded by their filtration distance times the square root of the shifted lattice rank. -/
theorem point_valuation_dist_le_sqrt_rank_dist (F G : ShiftedLatticeFiltration L) : ContinuousValuedLattice.valuationDistance F.pt G.pt ≤ √(ShiftedValuedLattice.rank L) * dist F G :=
  valuation_dist_le_sqrt_rank_mul_shifted F G

theorem continuous_shifted_point_valuation : Continuous (integerMatrixDegreeDefect : ShiftedLatticeFiltration L → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal √(ShiftedValuedLattice.rank L)) fun F G => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact (ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance _ _).trans (point_valuation_dist_le_sqrt_rank_dist F G)).continuous

theorem dist_shift_shift_eq_dist (s : ℝ) (F G : ShiftedLatticeFiltration L) : dist (F.shift s) (G.shift s) = dist F G := by
  simp only [dist, shiftedLatticeDistance, local_scalar_map_eq_valuation_shift, shift_point_eq_lattice_shift, ShiftedValuedLattice.lattice_shift_shift_comm _ s, ShiftedValuedLattice.rel_shift_shift_eq]

/-- The squared distance after shifting one point is a quadratic in the shift with coefficients determined by the original distance, valuation difference, and rank. -/
theorem dist_shift_sq_eq_quadratic (s : ℝ) (F G : ShiftedLatticeFiltration L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.integerMatrixDegreeDefect - G.integerMatrixDegreeDefect) + s ^ 2 * ShiftedValuedLattice.rank L := by
  obtain ⟨μ, h⟩ := exists_shifted_slope_measure F G
  have := h.isFiniteMeasure_of_shifted_slope_law
  have j : Integrable (fun a : ℝ => 2 * s * a) μ := h.integrable.const_mul (2 * s)
  have e (a : ℝ) : (a + s) ^ 2 = a ^ 2 + 2 * s * a + s ^ 2 := by ring
  simp_rw [dist, (h.shifted_dist_sq_eq_integral_shift_sq s).2, h.shifted_lattice_distance_sq_formula, e]
  rw [integral_add (f := fun a => a ^ 2 + 2 * s * a) (h.integrable_sq_shifted_slope.add j) (integrable_const _),
    integral_add h.integrable_sq_shifted_slope j,
    integral_const_mul, h.mean, integral_const, smul_eq_mul, h.real_mass_eq_total_rank]
  ring

/-- Half the squared distance equals the two half-line integrals of valuation deficits from the meet of a fixed point with the shifted point. -/
theorem half_dist_sq_eq_split_val_integrals (F H : ShiftedLatticeFiltration L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ShiftedValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)) := by
  have e : ∀ r, local_scalar_map_eq_valuation_shift F H r =
      val (ShiftedValuedLattice.shift (-r) F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift (-r) F.pt) := fun r => by
    rw [local_scalar_map_eq_valuation_shift, ← ShiftedValuedLattice.rel_shift_shift_eq (-r), ShiftedValuedLattice.shift_neg_shift_cancel, ContinuousValuedLattice.rel, inf_comm]
  erw [shifted_lattice_distance_sq_formula,
    integral_add (integrableOn_shift_loss_pos F H) (integrableOn_shift_loss_pos H F)]
  simp only [e]
  rw [integral_comp_neg_Ioi (f := fun β => val (ShiftedValuedLattice.shift β F.pt) -
    val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)), neg_zero]
  simp only [local_scalar_map_eq_valuation_shift, ContinuousValuedLattice.rel]
  ring

variable {L' : Type*} [Lattice L'] [ShiftedValuedLattice L']

end ShiftedLatticeFiltration

end Shukta


namespace Shukta.ShiftedLatticeGeodesics

/-- A pointwise limit of nonnegative integrable functions is integrable and inherits their eventual integral bound. -/
theorem integrable_limit_of_integral_bound {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hf : ∀ n, Integrable (f n) μ) (h₀ : ∀ n x, 0 ≤ f n x)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hc : ∀ᶠ n in atTop, ∫ x, f n x ∂μ ≤ c) : Integrable g μ ∧ ∫ x, g x ∂μ ≤ c := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).1) (ae_of_all _ lim)
  have key : ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ENNReal.ofReal c :=
    (lintegral_enorm_le_liminf_of_tendsto (ae_of_all _ lim) fun n => (hf n).1.aemeasurable.enorm).trans
      (liminf_le_of_frequently_le' (hc.mono fun n hn => by
        rw [← ofReal_integral_norm_eq_lintegral_enorm (hf n)]
        simp_rw [Real.norm_of_nonneg (h₀ n _)]
        exact ENNReal.ofReal_le_ofReal hn).frequently)
  exact ⟨⟨hm, key.trans_lt ENNReal.ofReal_lt_top⟩, (Real.le_norm_self _).trans ((norm_integral_le_integral_norm g).trans
    ((integral_norm_eq_lintegral_enorm hm).trans_le (ENNReal.toReal_le_of_le_ofReal (let ⟨n, hn⟩ := hc.exists; (integral_nonneg (h₀ n)).trans hn) key)))⟩

/-- For a nonnegative antitone function integrable on the positive half-line, the argument times the function tends to zero. -/
theorem tendsto_mul_antitone_tail_zero {e : ℝ → ℝ} (anti : Antitone e) (h₀ : ∀ x, 0 ≤ e x)
    (int : IntegrableOn e (Ioi 0)) : Tendsto (fun b => b * e b) atTop (𝓝 0) := by
  have hUniformUpperOrConvexity : Tendsto (fun b => 2 * ((∫ x in (0:ℝ)..b, e x) - ∫ x in (0:ℝ)..b / 2, e x))
      atTop (𝓝 0) := by
    simpa using ((intervalIntegral_tendsto_integral_Ioi 0 int tendsto_id).sub (intervalIntegral_tendsto_integral_Ioi 0 int (tendsto_id.atTop_div_const two_pos))).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUniformUpperOrConvexity ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with b hb using mul_nonneg hb (h₀ b)
  · filter_upwards [eventually_ge_atTop 0] with b hb
    rw [intervalIntegral.integral_interval_sub_left anti.intervalIntegrable
      anti.intervalIntegrable]
    have h : ∫ _ in b / 2..b, e b ≤ ∫ x in b / 2..b, e x :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        anti.intervalIntegrable fun x hx => anti hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith

/-- The truncated integral of a nonnegative integrable antitone function minus its endpoint term converges to the full integral. -/
theorem tendsto_corrected_interval_integral {e : ℝ → ℝ} (anti : Antitone e) (h₀ : ∀ x, 0 ≤ e x)
    (int : IntegrableOn e (Ioi 0)) :
    Tendsto (fun b => (∫ x in (0:ℝ)..b, e x) - b * e b) atTop (𝓝 (∫ x in Ioi 0, e x)) := by
  simpa using (intervalIntegral_tendsto_integral_Ioi 0 int tendsto_id).sub
    (tendsto_mul_antitone_tail_zero anti h₀ int)

section IsScaledIntegral
variable {G g : ℝ → ℝ}

/-- A backward increment of a differentiable function equals the interval length times a derivative value attained on the interval. -/
private theorem exists_backward_mean_value (hG : ∀ x, HasDerivAt G (g x) x) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ ξ ∈ Icc (x - t) x, G x - G (x - t) = t * g ξ := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨x, ⟨by simp, le_rfl⟩, by simp⟩
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope G g (sub_lt_self x ht)
    (HasDerivAt.continuousOn fun y _ => hG y) (fun y _ => hG y)
  refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
  rw [h, sub_sub_cancel]
  field_simp

/-- A common grid shift makes the sum of fractional-step increments equal the step fraction times a difference of two endpoint values. -/
private theorem exists_shifted_grid_mean_values (hG : ∀ x, HasDerivAt G (g x) x) (a : ℝ) {δ τ : ℝ} (hδ : 0 < δ)
    (hτ : τ ∈ Icc (0:ℝ) 1) (k : ℕ) :
    ∃ θ ∈ Icc 0 δ, ∃ ξ ∈ Icc a (a + δ), ∃ ζ ∈ Icc (a + k * δ) (a + k * δ + δ),
      ∑ j ∈ Finset.range k, (g (a + θ + (j + 1) * δ) - g (a + θ + (j + 1) * δ - τ * δ)) =
        τ * (g ζ - g ξ) := by
  have h1 : τ * δ ≤ δ := mul_le_of_le_one_left hδ.le hτ.2
  have h0 : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ.le
  let φ : ℕ → ℝ := fun j => G (a + (j + 1) * δ) - G (a + (j + 1) * δ - τ * δ)
  let H : ℝ → ℝ := fun θ =>
    ∑ j ∈ Finset.range k, (G (θ + (a + (j + 1) * δ)) - G (θ + (a + (j + 1) * δ - τ * δ)))
  have hAveragingDerivative : ∀ θ, HasDerivAt H (∑ j ∈ Finset.range k,
      (g (θ + (a + (j + 1) * δ)) - g (θ + (a + (j + 1) * δ - τ * δ)))) θ := fun θ =>
    HasDerivAt.fun_sum fun j _ => ((hG _).comp_add_const θ _).fun_sub ((hG _).comp_add_const θ _)
  have hTelescopingSum : H δ - H 0 = φ k - φ 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub φ]
    exact Finset.sum_congr rfl fun j _ => by simp only [φ]; push_cast; ring_nf
  obtain ⟨θ, hθ, hS⟩ := exists_hasDerivAt_eq_slope H _ hδ
    (HasDerivAt.continuousOn fun x _ => hAveragingDerivative x) (fun x _ => hAveragingDerivative x)
  obtain ⟨ζ, ⟨hζ, hζ'⟩, hRightMeanValue⟩ := exists_backward_mean_value hG (a + (k + 1) * δ) h0
  obtain ⟨ξ, ⟨hξ, hξ'⟩, hLeftEndpointFormula⟩ := exists_backward_mean_value hG (a + δ) h0
  simp only [φ, Nat.cast_zero, zero_add, one_mul, hRightMeanValue, hLeftEndpointFormula] at hTelescopingSum
  refine ⟨θ, Ioo_subset_Icc_self hθ, ξ, ⟨by linarith, by linarith⟩, ζ, ⟨by linarith, by linarith⟩, ?_⟩
  convert hS using 1
  · exact Finset.sum_congr rfl fun j _ => by ring_nf
  · rw [hTelescopingSum, sub_zero]
    field_simp

/-- Continuous functions admit a fine grid on which the sum of fractional-step increments satisfies the endpoint bound up to any positive error. -/
theorem exists_mesh_with_increment_bound {f : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b τ ε : ℝ}
    (hab : a < b) (hτ : τ ∈ Icc (0:ℝ) 1) (hε : 0 < ε) :
    ∃ (a' δ : ℝ) (k : ℕ), 0 < δ ∧ δ ≤ ε ∧ a' ≤ a + ε ∧ b ≤ a' + k * δ ∧
      f a' + ∑ j ∈ Finset.range k, (g (a' + (j + 1) * δ) - g (a' + (j + 1) * δ - τ * δ)) ≤
        f a + τ * (g b - g a) + ε := by
  obtain ⟨initialContinuityRadius, hInitialRadiusPos, hF⟩ := Metric.continuous_iff.1 hf a (ε / 3) (by positivity)
  obtain ⟨leftContinuityRadius, hSliceTailFormula, hA⟩ := Metric.continuous_iff.1 hg a (ε / 3) (by positivity)
  obtain ⟨rightContinuityRadius, hRightRadiusPos, hB⟩ := Metric.continuous_iff.1 hg b (ε / 3) (by positivity)
  obtain ⟨m, hm0, hMeshLeTolerance, hmf, hLeftScaleBound, hmb⟩ : ∃ m > 0, m ≤ ε ∧ m ≤ initialContinuityRadius ∧ m ≤ leftContinuityRadius ∧ m ≤ rightContinuityRadius :=
    ⟨min ε (min initialContinuityRadius (min leftContinuityRadius rightContinuityRadius)), by positivity, by simp, by simp, by simp, by simp⟩
  have hδ : 0 < m / 2 := by positivity
  set k := ⌈(b - a) / (m / 2)⌉₊
  have hCastLower : b - a ≤ k * (m / 2) := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have hCastUpper : (k:ℝ) < _ + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ b - a) hδ.le)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at hCastUpper
  obtain ⟨θ, ⟨hθ, hShiftUpper⟩, ξ, ⟨hξ, hRatePos⟩, ζ, ⟨hζ, hζ'⟩, hsum⟩ := exists_shifted_grid_mean_values
    (fun x => (hg.integral_hasStrictDerivAt 0 x).hasDerivAt) a hδ hτ k
  have hMeasurableRepresentativeAeEq := abs_lt.1 (hF (a + θ) (abs_lt.2 ⟨by linarith, by linarith⟩))
  have hExpLogEquality := abs_lt.1 (hA ξ (abs_lt.2 ⟨by linarith, by linarith⟩))
  have hSecondWitness := abs_lt.1 (hB ζ (abs_lt.2 ⟨by linarith, by linarith⟩))
  refine ⟨a + θ, m / 2, k, hδ, by linarith, by linarith, by linarith, ?_⟩
  rw [hsum]
  obtain ⟨hWeightNonneg, hτ1⟩ := hτ
  nlinarith [mul_nonneg hWeightNonneg (by linarith : 0 ≤ ε / 3 - (g ζ - g b)),
    mul_nonneg hWeightNonneg (by linarith : 0 ≤ ε / 3 - (g a - g ξ)), mul_nonneg (sub_nonneg.2 hτ1) hε.le]
end IsScaledIntegral

/-- A point between the first and last grid points lies within one step of a grid point. -/
theorem exists_grid_point_within_step {a δ t : ℝ} {k : ℕ} (hδ : 0 < δ) (h₁ : a ≤ t) (h₂ : t ≤ a + k * δ) :
    ∃ j ≤ k, |t - (a + j * δ)| ≤ δ := by
  have h1 := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg (by linarith : 0 ≤ t - a) hδ.le))
  have h2 := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((t - a) / δ))
  exact ⟨_, Nat.cast_le.1 (le_of_mul_le_mul_right (by linarith) hδ),
    abs_le.2 ⟨by linarith, by linarith⟩⟩

end Shukta.ShiftedLatticeGeodesics


namespace Shukta
namespace ShiftedLatticeFiltration
open ShiftedValuedLattice ContinuousValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

/-- An integrable majorant makes the relative rank along a nondecreasing shift orbit integrable on the positive half-line. -/
theorem integrableOn_shift_rel_of_le (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftedValuedLattice.shift s a)
    {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (ShiftedValuedLattice.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ShiftedValuedLattice.shift r a)) (Ioi 0) :=
  hf.mono' (Antitone.measurable fun s t h' =>
    rel_le_rel_of_right_ge x (by simpa [← shift_add] using (ShiftedValuedLattice.shift s).monotone (ha (t - s) (sub_nonneg.2 h')))).aestronglyMeasurable
    (.of_forall fun r => (Real.norm_of_nonneg (rel_nonneg _ _)).trans_le (h r))

theorem meet_pt_le_shift_of_nonneg (F G : ShiftedLatticeFiltration L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊓ G.pt ≤ ShiftedValuedLattice.shift s (F.pt ⊓ G.pt) :=
  (inf_le_inf (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_inf _ _ _).symm

theorem join_pt_le_shift_of_nonneg (F G : ShiftedLatticeFiltration L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊔ G.pt ≤ ShiftedValuedLattice.shift s (F.pt ⊔ G.pt) :=
  (sup_le_sup (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_sup _ _ _).symm

def meet_closed (F G : ShiftedLatticeFiltration L) : ShiftedLatticeFiltration L where
  pt := F.pt ⊓ G.pt
  chain := meet_pt_le_shift_of_nonneg F G
  integrable_point_from_shifted_base := integrableOn_shift_rel_of_le _ base_le_shift_of_nonneg F.integrable_point_from_shifted_base fun _ => rel_le_rel_of_left_le inf_le_left _
  integrable_shifted_point_from_base := integrableOn_shift_rel_of_le _ (meet_pt_le_shift_of_nonneg F G) (Integrable.add F.integrable_shifted_point_from_base G.integrable_shifted_point_from_base) fun _ =>
    (congrArg (rel _) (OrderIso.map_inf _ _ _)).trans_le (rel_inf_right_le_add _ _ _)

def join_closed (F G : ShiftedLatticeFiltration L) : ShiftedLatticeFiltration L where
  pt := F.pt ⊔ G.pt
  chain := join_pt_le_shift_of_nonneg F G
  integrable_point_from_shifted_base := integrableOn_shift_rel_of_le _ base_le_shift_of_nonneg (Integrable.add F.integrable_point_from_shifted_base G.integrable_point_from_shifted_base)
    fun _ => rel_sup_left_le_add _ _ _
  integrable_shifted_point_from_base := integrableOn_shift_rel_of_le _ (join_pt_le_shift_of_nonneg F G) F.integrable_shifted_point_from_base
    fun r => rel_le_rel_of_right_ge _ ((ShiftedValuedLattice.shift r).monotone le_sup_left)

@[simp] theorem shifted_lattice_meet_pt (F G : ShiftedLatticeFiltration L) : (F.meet_closed G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem shifted_lattice_join_pt (F G : ShiftedLatticeFiltration L) : (F.join_closed G).pt = F.pt ⊔ G.pt := rfl

private theorem integrableOn_symm_shift_rel (F G : ShiftedLatticeFiltration L) :
    IntegrableOn (fun r => local_scalar_map_eq_valuation_shift F G r + local_scalar_map_eq_valuation_shift G F r) (Ioi 0) :=
  Integrable.add (integrableOn_shift_loss_pos F G) (integrableOn_shift_loss_pos G F)

/-- The sum of squared distances to a join and meet is bounded by the sum of squared distances to the original points. -/
theorem dist_sq_join_add_meet_le (H A B : ShiftedLatticeFiltration L) :
    dist H (A.join_closed B) ^ 2 + dist H (A.meet_closed B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  simp only [dist, shifted_lattice_distance_sq_formula, ← mul_add]
  rw [← integral_add (integrableOn_symm_shift_rel H _) (integrableOn_symm_shift_rel H _),
    ← integral_add (integrableOn_symm_shift_rel H _) (integrableOn_symm_shift_rel H _)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((integrableOn_symm_shift_rel H _).add
    (integrableOn_symm_shift_rel H _)) ((integrableOn_symm_shift_rel H _).add (integrableOn_symm_shift_rel H _))
    measurableSet_Ioi fun r _ => by
      simp only [Pi.add_apply, local_scalar_map_eq_valuation_shift, rel, shifted_lattice_join_pt, shifted_lattice_meet_pt, OrderIso.map_sup, OrderIso.map_inf,
        inf_comm _ (ShiftedValuedLattice.shift r H.pt)]
      linarith [val_inf_supermodular H.pt (ShiftedValuedLattice.shift r A.pt) (ShiftedValuedLattice.shift r B.pt),
        val_inf_supermodular (ShiftedValuedLattice.shift r H.pt) A.pt B.pt, val_sup_add_val_inf A.pt B.pt]) zero_le_two

theorem rel_shift_le_abs_sub_mul_rank (F : ShiftedLatticeFiltration L) (s t : ℝ) :
    rel (ShiftedValuedLattice.shift s F.pt) (ShiftedValuedLattice.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · exact (rel_eq_zero_of_le (F.monotone_filtration_shift_orbit h)).trans_le (mul_nonneg (abs_nonneg _) shifted_lattice_rank_nonneg)
  · rw [rel, inf_eq_right.2 (F.monotone_filtration_shift_orbit h), val_shift_eq_add_mul_rank, val_shift_eq_add_mul_rank,
      abs_of_nonneg (sub_nonneg.2 h)]
    linarith

theorem continuous_shift_meet (F G : ShiftedLatticeFiltration L) : Continuous fun s => (F.shift s).meet_closed G := by
  have key : ∀ s t : ℝ,
      ((F.shift s).meet_closed G).pt ≤ ShiftedValuedLattice.shift |s - t| ((F.shift t).meet_closed G).pt := fun s t => by
    simpa [← shift_add] using inf_le_inf (F.monotone_filtration_shift_orbit
      (by linarith [le_abs_self (s - t)] : s ≤ |s - t| + t)) (G.chain _ (abs_nonneg _))
  exact (LipschitzWith.of_dist_le' fun s t => (shifted_dist_le_of_losses_eq_zero (abs_nonneg _) (rel_eq_zero_of_le (key s t))
    (rel_eq_zero_of_le (abs_sub_comm s t ▸ key t s))).trans_eq (by rw [Real.dist_eq, mul_comm])).continuous

private theorem integral_shifted_rel_eq_tail (F G : ShiftedLatticeFiltration L) (s : ℝ) :
    ∫ r in Ioi (0:ℝ), local_scalar_map_eq_valuation_shift G (F.shift s) r = ∫ u in Ioi s, local_scalar_map_eq_valuation_shift G F u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_right_eq_self _ s]
  congr 1 with r
  simp [Set.indicator, local_scalar_map_eq_valuation_shift, ← shift_add]

/-- Meeting a point shifted toward positive infinity with a fixed point converges to the fixed point. -/
theorem tendsto_shift_meet_atTop (F G : ShiftedLatticeFiltration L) : Tendsto (fun s => (F.shift s).meet_closed G) atTop (𝓝 G) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hg := ((tendsto_setIntegral_of_antitone (μ := volume) (f := local_scalar_map_eq_valuation_shift G F)
    (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h)
    ⟨0, integrableOn_shift_loss_pos G F⟩).const_mul 2).sqrt
  simp only [(iInter_eq_empty_iff (f := (Ioi : ℝ → Set ℝ))).2 fun x => ⟨x, lt_irrefl x⟩,
    Measure.restrict_empty, integral_zero_measure, mul_zero, Real.sqrt_zero] at hg
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hg
  rw [← integral_shifted_rel_eq_tail F G s]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ((shifted_lattice_distance_sq_formula _ _).trans_le ?_))
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_symm_shift_rel _ _)
    (integrableOn_shift_loss_pos _ _) measurableSet_Ioi fun r hr => ?_) zero_le_two
  have h := rel_inf_right_le_add G.pt (ShiftedValuedLattice.shift r (F.shift s).pt) (ShiftedValuedLattice.shift r G.pt)
  rw [rel_eq_zero_of_le (G.chain r hr.le)] at h
  simp only [local_scalar_map_eq_valuation_shift, shifted_lattice_meet_pt, OrderIso.map_inf, rel_eq_zero_of_le (inf_le_right.trans (G.chain r hr.le))]
  linarith

end ShiftedLatticeFiltration
end Shukta


namespace Shukta.ShiftedLatticeGeodesics
open ShiftedLatticeFiltration ShiftedValuedLattice ContinuousValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

theorem lattice_dist_shift_shift (s : ℝ) (a b : L) : valuationDistance (shift s a) (shift s b) = valuationDistance a b := by
  simp only [valuation_distance_eq_rel_add_rel, rel_shift_shift_eq]

theorem abs_rel_sub_le_lattice_dist_add (a a' b b' : L) : |rel a b - rel a' b'| ≤ valuationDistance a a' + valuationDistance b b' := by
  rw [valuation_distance_eq_rel_add_rel, valuation_distance_eq_rel_add_rel, abs_le]
  constructor <;> linarith [rel_triangle_bound a a' b, rel_triangle_bound a' b' b, rel_triangle_bound a' a b',
    rel_triangle_bound a b b', rel_nonneg a a', rel_nonneg a' a, rel_nonneg b b', rel_nonneg b' b]

/-- The symmetrized relative rank profile of a lattice limit is integrable and its integral is bounded by half the eventual squared distance bound. -/
private theorem integral_limit_rel_le {A : ℕ → ShiftedLatticeFiltration L} {a : L}
    (lim : Tendsto (fun n => valuationDistance (A n).pt a) atTop (𝓝 0))
    (H : ShiftedLatticeFiltration L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (shift r a) + rel a (shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (shift r a) + rel a (shift r H.pt)) ≤ c / 2 := by
  have key : ∀ n r, ‖(local_scalar_map_eq_valuation_shift H (A n) r + local_scalar_map_eq_valuation_shift (A n) H r) -
      (rel H.pt (shift r a) + rel a (shift r H.pt))‖ ≤ 2 * valuationDistance (A n).pt a := fun n r => by
    have h1 := abs_rel_sub_le_lattice_dist_add H.pt H.pt (shift r (A n).pt) (shift r a)
    have h2 := abs_rel_sub_le_lattice_dist_add (A n).pt a (shift r H.pt) (shift r H.pt)
    simp only [valuation_distance_self, lattice_dist_shift_shift, zero_add, add_zero] at h1 h2
    rw [add_sub_add_comm, two_mul]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  refine integrable_limit_of_integral_bound (μ := volume.restrict (Ioi 0))
    (f := fun n r => local_scalar_map_eq_valuation_shift H (A n) r + local_scalar_map_eq_valuation_shift (A n) H r)
    (fun n => (integrableOn_shift_loss_pos _ _).add (integrableOn_shift_loss_pos _ _))
    (fun n r => add_nonneg (rel_nonneg _ _) (rel_nonneg _ _))
    (fun r => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun n => norm_nonneg _) (key · r) (by simpa using lim.const_mul 2)))
    (hc.mono fun n hn => ?_)
  erw [shifted_lattice_distance_sq_formula] at hn
  linarith

/-- Eventual squared distance bounds pass to a limit in the underlying lattice metric. -/
theorem dist_sq_le_of_lattice_limit {A : ℕ → ShiftedLatticeFiltration L} {B : ShiftedLatticeFiltration L}
    (lim : Tendsto (fun n => valuationDistance (A n).pt B.pt) atTop (𝓝 0))
    (H : ShiftedLatticeFiltration L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  simp only [dist, shifted_lattice_distance_sq_formula, local_scalar_map_eq_valuation_shift]
  linarith [(integral_limit_rel_le lim H hc).2]

/-- The induced metric is complete under the lattice limit conditions. -/
theorem completeSpace_of_lattice_limits : CompleteSpace (ShiftedLatticeFiltration L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨b, hb⟩ := exists_limit_of_valuation_cauchy (fun n => (u n).pt) fun ε hε => by
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.1 hu (ε / (√(rank L) + 1)) (by positivity)
    refine ⟨k, fun m hm n hn => (point_valuation_dist_le_sqrt_rank_dist _ _).trans_lt ?_⟩
    nlinarith [dist_nonneg (x := u m) (y := u n), (lt_div_iff₀ (by positivity)).1 (hk m hm n hn)]
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  have ha : ∀ s, 0 ≤ s → b ≤ shift s b := fun s hs =>
    le_of_tendsto_valuation_distance (a := fun n => (u n).pt) (b := fun n => shift s (u n).pt)
      hb (by simpa only [lattice_dist_shift_shift] using hb) (.of_forall fun n => (u n).chain s hs)
  obtain ⟨hg, -⟩ := integral_limit_rel_le hb o (c := (dist o (u 0) + R) ^ 2) (.of_forall fun n => by
    gcongr
    linarith [dist_triangle o (u 0) (u n), hR 0 n])
  obtain ⟨B, rfl⟩ : ∃ B : ShiftedLatticeFiltration L, B.pt = b := ⟨⟨b, ha, integrableOn_shift_rel_of_le b base_le_shift_of_nonneg hg fun r => le_add_of_nonneg_left (rel_nonneg _ _),
    integrableOn_shift_rel_of_le base ha hg fun r => le_add_of_nonneg_right (rel_nonneg _ _)⟩, rfl⟩
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  have h := dist_sq_le_of_lattice_limit hb (u n) (c := (ε / 2) ^ 2)
    (eventually_atTop.2 ⟨M, fun m hm => by gcongr; exact (hM n hn m hm).le⟩)
  nlinarith [dist_nonneg (x := u n) (y := B)]

end Shukta.ShiftedLatticeGeodesics


namespace Shukta.ShiftedLatticeGeodesics
open ShiftedLatticeFiltration ShiftedValuedLattice ContinuousValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L] (F G H : ShiftedLatticeFiltration L)

/-- Takes the meet of two points after applying their specified shifts. -/
def shiftedMeet (β γ : ℝ) : ShiftedLatticeFiltration L := (F.shift β).meet_closed (G.shift γ)
def term (τ s : ℝ) : ShiftedLatticeFiltration L := shiftedMeet F G (τ * s) (-(1 - τ) * s)
/-- Accumulates contributions from the initial segment of the indexing set. -/
def prefixAggregate (τ a δ : ℝ) : ℕ → ShiftedLatticeFiltration L
  | 0 => term F G τ a
  | k + 1 => (prefixAggregate τ a δ k).join_closed (term F G τ (a + (k + 1) * δ))
def restrictToDigitInterval (s : ℝ) : ℝ := ((F.shift s).meet_closed G).integerMatrixDegreeDefect
/-- Subtracts an integral correction involving the shifted meet degree from the squared distance. -/
def correctedDistSq (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).meet_closed G) ^ 2 - 2 * (1 - τ) * (s * restrictToDigitInterval F G s - ∫ r in 0..s, restrictToDigitInterval F G r)

theorem shifted_meet_pt (β γ : ℝ) :
    (shiftedMeet F G β γ).pt = ShiftedValuedLattice.shift β F.pt ⊓ ShiftedValuedLattice.shift γ G.pt := rfl

/-- The squared distance to a doubly shifted meet expands in terms of one relative shift, a degree difference and a quadratic shift term. -/
theorem dist_sq_shifted_meet (β γ : ℝ) : dist H (shiftedMeet F G β γ) ^ 2 = dist H ((F.shift (β - γ)).meet_closed G) ^ 2 +
    2 * γ * (restrictToDigitInterval F G (β - γ) - H.integerMatrixDegreeDefect) + γ ^ 2 * rank L := by
  rw [show shiftedMeet F G β γ = ((F.shift (β - γ)).meet_closed G).shift γ by
    ext1; rw [shifted_meet_pt, shift_point_eq_lattice_shift, shifted_lattice_meet_pt, shift_point_eq_lattice_shift, OrderIso.map_inf, ← ShiftedValuedLattice.shift_add, add_sub_cancel],
    dist_comm, dist_shift_sq_eq_quadratic, dist_comm]
  rfl

/-- The squared distance to a weighted meet is the one-sided shifted meet distance with explicit linear and quadratic corrections. -/
theorem dist_sq_weighted_meet (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).meet_closed G) ^ 2 -
    2 * (1 - τ) * s * (restrictToDigitInterval F G s - H.integerMatrixDegreeDefect) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, dist_sq_shifted_meet, show τ * s - -(1 - τ) * s = s by ring]
  ring

theorem threshold_indicator_eq_Ioc_difference (s : ℝ) : local_scalar_map_eq_valuation_shift G F s = G.integerMatrixDegreeDefect - restrictToDigitInterval F G s := by
  unfold restrictToDigitInterval ShiftedLatticeFiltration.integerMatrixDegreeDefect local_scalar_map_eq_valuation_shift rel
  rw [shifted_lattice_meet_pt, shift_point_eq_lattice_shift, inf_comm]

theorem shift_neg_meet_eq_swap_shift (r : ℝ) : (F.shift (-r)).meet_closed G = ((G.shift r).meet_closed F).shift (-r) := by
  ext1
  simp only [shifted_lattice_meet_pt, shift_point_eq_lattice_shift, OrderIso.map_inf, shift_neg_shift_cancel, inf_comm]

theorem shift_meet_degree_neg (r : ℝ) : restrictToDigitInterval F G (-r) = restrictToDigitInterval G F r - r * rank L := by
  unfold restrictToDigitInterval
  rw [shift_neg_meet_eq_swap_shift, ShiftedLatticeFiltration.valuation_shift_eq_add_mul_rank]
  ring

theorem monotone_shift_meet_degree : Monotone (restrictToDigitInterval F G) := fun _ _ h =>
  val_le_val_of_le (inf_le_inf_right _ (monotone_filtration_shift_orbit F h))

theorem continuous_clamp_comp : Continuous (restrictToDigitInterval F G) :=
  continuous_shifted_point_valuation.comp (continuous_shift_meet F G)

theorem continuous_corrected_dist_sq (τ : ℝ) : Continuous (correctedDistSq F G H τ) ∧ Continuous fun s => dist H (term F G τ s) ^ 2 := by
  have := intervalIntegral.continuous_primitive ((continuous_clamp_comp F G).intervalIntegrable (μ := volume)) 0
  have : Continuous fun s => dist H ((F.shift s).meet_closed G) := continuous_const.dist (continuous_shift_meet F G)
  have := continuous_clamp_comp F G
  simp_rw [dist_sq_weighted_meet]
  unfold correctedDistSq
  constructor <;> fun_prop

/-- The corrected distance expression tends to the weighted squared-distance bound with the geodesic correction. -/
theorem tendsto_corrected_dist_to_cnbound (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (correctedDistSq F G H τ c - correctedDistSq F G H τ (-c)))
      atTop (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  have d (X Y : ShiftedLatticeFiltration L) := ((tendsto_const_nhds (x := H)).dist (tendsto_shift_meet_atTop X Y)).pow 2
  have i (X Y : ShiftedLatticeFiltration L) := tendsto_corrected_interval_integral (antitone_shifted_lattice_loss X Y)
    (shifted_lattice_loss_nonneg X Y) (integrableOn_shift_loss_pos X Y)
  erw [shifted_lattice_distance_sq_formula F G, integral_add (integrableOn_shift_loss_pos F G) (integrableOn_shift_loss_pos G F)]
  refine (((tendsto_const_nhds.mul (d G F)).add (tendsto_const_nhds.mul (d F G))).sub
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((i F G).add (i G F))))).congr fun c => ?_
  have hShiftPairIdentity (X Y : ShiftedLatticeFiltration L) :
      ∫ r in 0..c, local_scalar_map_eq_valuation_shift Y X r = c * Y.integerMatrixDegreeDefect - ∫ r in 0..c, restrictToDigitInterval X Y r := by
    simp_rw [threshold_indicator_eq_Ioc_difference X Y]
    rw [intervalIntegral.integral_sub intervalIntegrable_const ((continuous_clamp_comp X Y).intervalIntegrable _ _)]
    simp
  have hReversedIntervalIdentity : ∫ r in 0..(-c), restrictToDigitInterval F G r =
      -(∫ r in 0..c, restrictToDigitInterval G F r) + rank L * c ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := c) (fun r => restrictToDigitInterval F G r)
    simp only [shift_meet_degree_neg, neg_zero] at h
    rw [intervalIntegral.integral_sub ((continuous_clamp_comp G F).intervalIntegrable _ _)
      ((continuous_mul_const _).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_symm 0 (-c)] at h
    linarith
  have hX : dist H ((F.shift (-c)).meet_closed G) ^ 2 =
      dist H ((G.shift c).meet_closed F) ^ 2 - 2 * c * (restrictToDigitInterval G F c - H.integerMatrixDegreeDefect) + c ^ 2 * rank L := by
    rw [shift_neg_meet_eq_swap_shift, dist_comm, dist_shift_sq_eq_quadratic, dist_comm]
    unfold restrictToDigitInterval
    ring
  unfold correctedDistSq
  rw [dist_sq_weighted_meet, hX, shift_meet_degree_neg, hReversedIntervalIdentity, hShiftPairIdentity F G, hShiftPairIdentity G F,
    threshold_indicator_eq_Ioc_difference G F c, threshold_indicator_eq_Ioc_difference F G c]
  ring

theorem prefix_join_pt_le_iff {τ a δ : ℝ} {k : ℕ} {x : L} :
    (prefixAggregate F G τ a δ k).pt ≤ x ↔ ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x := by
  induction k with
  | zero => simp [prefixAggregate]
  | succ k ih => simp [prefixAggregate, ih, Nat.le_add_one_iff, or_imp, forall_and]

variable {τ : ℝ} (ht : τ ∈ Icc 0 1)
include ht

/-- Meeting a finite grid join with the next term gives a meet using the last two grid positions. -/
theorem prefix_join_meet_next (a : ℝ) {δ : ℝ} (hd : 0 ≤ δ) (k : ℕ) :
    (prefixAggregate F G τ a δ k).meet_closed (term F G τ (a + (k + 1) * δ)) =
      shiftedMeet F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have h0 := ht.1
  ext1
  refine le_antisymm (le_inf (inf_le_left.trans ((prefix_join_pt_le_iff F G).2 fun j hj =>
    inf_le_left.trans (monotone_filtration_shift_orbit F (by gcongr))))
      (inf_le_right.trans inf_le_right)) (le_inf ?_ ?_)
  · exact (inf_le_inf_left _ (monotone_filtration_shift_orbit G (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hd]))).trans
      ((prefix_join_pt_le_iff F G).1 le_rfl k le_rfl)
  · exact inf_le_inf_right _ (monotone_filtration_shift_orbit F (by nlinarith [mul_nonneg h0 hd]))

/-- Bounds the change in a single step by the corresponding comparison quantity. -/
theorem successor_step_le_bound (s : ℝ) {δ : ℝ} (hd : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (shiftedMeet F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤
      correctedDistSq F G H τ s - correctedDistSq F G H τ (s - τ * δ) := by
  have hss : s - τ * δ ≤ s := by nlinarith [mul_nonneg ht.1 hd]
  have hc := continuous_clamp_comp F G
  have hint : (s - (s - τ * δ)) * restrictToDigitInterval F G (s - τ * δ) ≤
      (∫ r in 0..s, restrictToDigitInterval F G r) - ∫ r in 0..(s - τ * δ), restrictToDigitInterval F G r := by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    simpa using intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ => restrictToDigitInterval F G (s - τ * δ)) hss
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun r hr => monotone_shift_meet_degree F G hr.1)
  rw [dist_sq_shifted_meet, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, dist_sq_weighted_meet]
  unfold correctedDistSq
  nlinarith [mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr ht.2)]

/-- Successive increments of the corrected squared distance bound the squared distance to a finite grid join. -/
theorem dist_sq_prefix_join_le_sum (a : ℝ) {δ : ℝ} (hd : 0 ≤ δ) (k : ℕ) :
    dist H (prefixAggregate F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k,
        (correctedDistSq F G H τ (a + (j + 1) * δ) - correctedDistSq F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [prefixAggregate]
  | succ k ih =>
    have h := dist_sq_join_add_meet_le H (prefixAggregate F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have := successor_step_le_bound F G H ht (a + (k + 1) * δ) hd
    rw [prefix_join_meet_next F G ht a hd k] at h
    rw [show a + ((k:ℝ) + 1) * δ - δ = a + k * δ by ring] at this
    rw [Finset.sum_range_succ, prefixAggregate]
    linarith

end Shukta.ShiftedLatticeGeodesics


namespace Shukta.ShiftedLatticeGeodesics
open ShiftedLatticeFiltration ShiftedValuedLattice ContinuousValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

/-- Points below a least upper bound converge to it when the relative rank from every generating point tends to zero. -/
private theorem tendsto_lub_of_tendsto_rel {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M)
    {J : ℕ → L} (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => valuationDistance (J n) M) atTop (𝓝 0) := by
  let T : Set L := {y | y ≤ M ∧ Tendsto (fun n => rel y (J n)) atTop (𝓝 0)}
  have hST : S ⊆ T := fun x hx => ⟨hM.1 hx, h x hx⟩
  have hsup : SupClosed T := fun y hy z hz => ⟨sup_le hy.1 hz.1,
    squeeze_zero (fun _ => rel_nonneg _ _) (fun _ => rel_sup_left_le_add _ _ _)
      (by simpa using hy.2.add hz.2)⟩
  obtain ⟨b, hb, hvb⟩ := exists_isLUB_with_valuation hsup.directedOn (ne.mono hST)
    ⟨val M, by rintro _ ⟨y, hy, rfl⟩; exact val_le_val_of_le hy.1⟩
  obtain rfl : b = M := hb.unique ⟨fun y hy => hy.1, fun z hz => hM.2 fun x hx => hz (hST hx)⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hy', -⟩ := hvb.exists_between (sub_lt_self (val b) (half_pos hε))
  refine (Metric.tendsto_atTop.1 hy.2 _ (half_pos hε)).imp fun N hN n hn => ?_
  have h1 := hN n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (rel_nonneg _ _), rel] at h1
  rw [Real.dist_0_eq_abs, abs_of_nonneg (valuation_distance_nonneg _ _), valuation_distance_eq_sub_of_le (le n)]
  linarith [val_le_val_of_le (inf_le_right : y ⊓ J n ≤ J n)]

variable (F G : ShiftedLatticeFiltration L) {τ : ℝ} (ht : τ ∈ Icc 0 1)
include ht

/-- The parametrized family has a least upper bound. -/
private theorem exists_lub_of_parametric_range : ∃ M : ShiftedLatticeFiltration L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  set R := range fun s => (term F G τ s).pt
  have hU : F.pt ⊔ G.pt ∈ upperBounds R := by
    rintro _ ⟨s, rfl⟩
    simp only [term, shifted_meet_pt]
    rcases le_total 0 s with hs | hs
    · refine le_sup_of_le_right (inf_le_right.trans ?_)
      simpa [shift_zero_eq_self] using G.monotone_filtration_shift_orbit (show -(1 - τ) * s ≤ 0 by nlinarith [ht.2])
    · refine le_sup_of_le_left (inf_le_left.trans ?_)
      simpa [shift_zero_eq_self] using F.monotone_filtration_shift_orbit (show τ * s ≤ 0 by nlinarith [ht.1])
  have h0 : (term F G τ 0).pt ∈ R := ⟨0, rfl⟩
  obtain ⟨b, hb, -⟩ := exists_isLUB_with_valuation (s := lowerBounds (upperBounds R))
    (SupClosed.directedOn fun y hy z hz u hu => sup_le (hy hu) (hz hu)) ⟨_, fun u hu => hu h0⟩
    ⟨val (F.pt ⊔ G.pt), by rintro _ ⟨y, hy, rfl⟩; exact val_le_val_of_le (hy hU)⟩
  have hM : IsLUB R b := ⟨fun x hx => hb.1 fun u hu => hu hx, fun u hu => hb.2 fun y hy => hy hu⟩
  obtain ⟨f₁, f₂⟩ := integrable_shift_tails_of_between (F := F.meet_closed G) (G := F.join_closed G)
    (by simpa [term, shifted_meet_pt, shift_zero_eq_self] using hM.1 h0) (hM.2 hU)
  refine ⟨⟨b, fun s hs => hM.2 ?_, f₁, f₂⟩, hM⟩
  rintro _ ⟨t, rfl⟩
  exact ((term F G τ t).chain s hs).trans ((ShiftedValuedLattice.shift s).monotone (hM.1 ⟨t, rfl⟩))

/-- The shifted meets have a least upper bound satisfying the CAT(0) squared-distance inequality. -/
theorem exists_shifted_meet_lub_cnbound : ∃ M : ShiftedLatticeFiltration L, IsLUB (range fun s => (term F G τ s).pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  obtain ⟨M, hM⟩ := exists_lub_of_parametric_range F G ht
  refine ⟨M, hM, fun H => ?_⟩
  choose a δ k hd hMeshUpper ha hb hsum using fun n : ℕ =>
    exists_mesh_with_increment_bound (a := -((n:ℝ) + 1)) (b := (n:ℝ) + 1) (ε := 1 / ((n:ℝ) + 1))
      (continuous_corrected_dist_sq F G H τ).2 (continuous_corrected_dist_sq F G H τ).1 (by linarith) ht (by positivity)
  have hlim : Tendsto (fun n => valuationDistance (prefixAggregate F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendsto_lub_of_tendsto_rel (range_nonempty _) hM
      (fun n => (prefix_join_pt_le_iff F G).2 fun j _ => hM.1 ⟨_, rfl⟩) ?_
    rintro _ ⟨s, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => rel_nonneg _ _) ?_
      (by simpa only [zero_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (rank L))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    obtain ⟨j, hj, hj'⟩ := exists_grid_point_within_step (a := a n) (t := s) (k := k n) (hd n)
      (by linarith [ha n, neg_abs_le s, (div_le_one_of_le₀ (by simp) (by positivity) : 1 / ((n:ℝ) + 1) ≤ 1)])
      (by linarith [hb n, le_abs_self s])
    refine (rel_triangle_bound _ (term F G τ (a n + j * δ n)).pt _).trans ?_
    rw [rel_eq_zero_of_le ((prefix_join_pt_le_iff F G).1 le_rfl j hj), add_zero]
    simp only [term, shifted_meet_pt]
    refine (rel_inf_right_le_add _ _ _).trans ((add_le_add
      ((rel_le_rel_of_left_le inf_le_left _).trans (rel_shift_le_abs_sub_mul_rank F _ _))
      ((rel_le_rel_of_left_le inf_le_right _).trans (rel_shift_le_abs_sub_mul_rank G _ _))).trans ?_)
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_neg, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith [mul_le_mul_of_nonneg_right (hj'.trans (hMeshUpper n)) (shifted_lattice_rank_nonneg (L := L))]
  have hc := ((tendsto_corrected_dist_to_cnbound F G H τ).comp (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_forall_pos_le_add fun η hη => dist_sq_le_of_lattice_limit hlim H ?_
  filter_upwards [hc.eventually (gt_mem_nhds (add_lt_add_right hη _))] with n hn
  exact ((dist_sq_prefix_join_le_sum F G H ht (a n) (hd n).le (k n)).trans (hsum n)).trans hn.le

end Shukta.ShiftedLatticeGeodesics


namespace Shukta

namespace ShiftedLatticeFiltration
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]
theorem to_complete_cat0_subtype : CompleteCAT0Space (ShiftedLatticeFiltration L) := by
  refine { toCompleteSpace := ShiftedLatticeGeodesics.completeSpace_of_lattice_limits, exists_cat0_midpoint := fun F G => ?_ }
  obtain ⟨M, -, hM⟩ := ShiftedLatticeGeodesics.exists_shifted_meet_lub_cnbound F G (τ := 1 / 2) (by norm_num)
  exact ⟨M, fun H => by linarith [hM H]⟩
instance : CompleteCAT0Space (ShiftedLatticeFiltration L) := to_complete_cat0_subtype

/-- The underlying lattice point of geodesic interpolation is the least upper bound of the weighted shifted meets. -/
theorem geodesic_pt_isLUB_shifted_meets (F G : ShiftedLatticeFiltration L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => ShiftedValuedLattice.shift (τ * s) F.pt ⊓ ShiftedValuedLattice.shift (-(1 - τ) * s) G.pt)
    (CompleteCAT0Space.geodesicInterpolate F G τ).pt := by
  obtain ⟨M, hl, hM⟩ := ShiftedLatticeGeodesics.exists_shifted_meet_lub_cnbound F G h
  have h1 := hM F
  have h2 := hM G
  simp only [dist_self, dist_comm G F] at h1 h2
  have d0 := dist_nonneg (x := F) (y := G)
  rwa [← CompleteCAT0Space.eq_geodesic_interpolate_of_dist_le (p := M) h
    ((pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg h.1 d0) two_ne_zero).1 (by linarith))
    (by rw [dist_comm]; exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (by linarith [h.2]) d0) two_ne_zero).1 (by linarith))]
/-- A nonempty fixed-degree fiber is geodesically convex. -/
theorem is_convex_nonempty_degree_fiber {c : ℝ} (ne : ∃ F : ShiftedLatticeFiltration L, F.integerMatrixDegreeDefect = c) :
    CompleteCAT0Space.IsNonemptyClosedGeodesicConvex {F : ShiftedLatticeFiltration L | F.integerMatrixDegreeDefect = c} := by
  refine ⟨isClosed_eq continuous_shifted_point_valuation continuous_const, fun F hF G hG τ h => ?_, ne⟩
  simp only [Set.mem_ofPred_eq] at hF hG ⊢
  set M := CompleteCAT0Space.geodesicInterpolate F G τ
  have hF' : dist M F = τ * dist F G := by rw [dist_comm]; exact CompleteCAT0Space.dist_left_geodesic_interpolate F G h
  have hG' : dist M G = (1 - τ) * dist F G := CompleteCAT0Space.dist_geodesic_interpolate_right F G h
  have key (s : ℝ) : 0 ≤ 2 * s * (M.integerMatrixDegreeDefect - c) := by
    have e := CompleteCAT0Space.dist_sq_geodesic_interpolate_le F G (M.shift s) h
    rw [dist_shift_sq_eq_quadratic, dist_shift_sq_eq_quadratic, dist_shift_sq_eq_quadratic, dist_self, hF', hG', hF, hG] at e
    nlinarith
  linarith [key 1, key (-1)]
end ShiftedLatticeFiltration

end Shukta


namespace Shukta

namespace SharedLabelAssignment
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
/-- Computes the probability of an event by dividing its cardinality by the cardinality of the finite sample space. -/
def uniformEventProb (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (uniformEventProb fun ω => Y ω = a)
/-- Subtracts the conditioning variable's entropy from the joint entropy. -/
def conditionalEntropy (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

private theorem filter_card (p : Ω → Prop) [DecidablePred p] :
    uniformEventProb p = (Finset.univ.filter p).card / Fintype.card Ω := by
  unfold uniformEventProb; congr

theorem uniform_event_prob_nonneg (p : Ω → Prop) : 0 ≤ uniformEventProb p := by
  unfold uniformEventProb; positivity

private theorem pos_of_mem {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < uniformEventProb p := by
  classical
  rw [filter_card]
  exact div_pos (by exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩) (by exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem fiber_pos (Y : Ω → α) (ω : Ω) : 0 < uniformEventProb fun ω' => Y ω' = Y ω :=
  pos_of_mem rfl

private theorem mean_eq (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, uniformEventProb (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_card_nsmul fun ω hω => congrArg g (Finset.mem_filter.1 hω).2, filter_card, nsmul_eq_mul]
  ring

private theorem mean_ite (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = uniformEventProb p * x + uniformEventProb (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, filter_card, filter_card (fun ω => ¬ p ω), nsmul_eq_mul, nsmul_eq_mul]
  ring

private theorem mean_const [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  simp

private theorem sum_le_one (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, uniformEventProb (fun ω => Y ω = a) ≤ 1 := by
  simpa using (mean_eq Y (fun _ => (1 : ℝ)) hs).symm.trans_le (div_le_one_of_le₀ (by simp) (by positivity))

theorem entropy_eq_expected_surprisal (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (uniformEventProb fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [mean_eq Y (fun a => -Real.log (uniformEventProb fun ω' => Y ω' = a))
    (fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)), H]
  simp [Real.negMulLog]

theorem entropy_le_of_fiber_refinement {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := by
  classical
  rw [entropy_eq_expected_surprisal, entropy_eq_expected_surprisal]
  gcongr with ω
  · exact fiber_pos Z ω
  · rw [filter_card, filter_card]
    gcongr
    exact h _ _

/-- A nonnegative subprobability mass function positive on the observed values gives a cross-entropy upper bound. -/
private theorem entropy_le_cross_entropy (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  classical
  have ht : ∀ ω, Y ω ∈ Finset.univ.image Y := fun ω => by simp
  rw [mean_eq Y (fun a => -Real.log (q a)) ht, H]
  have key : ∀ a ∈ Finset.univ.image Y, Real.negMulLog (uniformEventProb fun ω => Y ω = a) +
      ((uniformEventProb fun ω => Y ω = a) - q a) ≤ (uniformEventProb fun ω => Y ω = a) * -Real.log (q a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    have hp := fiber_pos Y ω
    have hm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq ω) hp)) hp.le
    rw [Real.log_div (hq ω).ne' hp.ne', mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne'] at hm
    simp only [Real.negMulLog]
    linarith
  have hsum : ∑ a ∈ Finset.univ.image Y, q a ≤ ∑ a ∈ Finset.univ.image Y, uniformEventProb fun ω => Y ω = a := by
    rcases isEmpty_or_nonempty Ω with _ | _
    · simp
    have h := mean_eq Y (fun _ => (1 : ℝ)) ht
    simp only [mean_const, mul_one] at h
    rw [← h]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun ω _ => hs ω) fun a ha _ => h0 a ha).trans h1
  have h2 := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
  linarith

/-- Conditional entropy is bounded by expected negative log mass under any conditional subprobability positive on the observed outcomes. -/
private theorem cond_entropy_le_cross_entropy (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ)
    (hr : ∀ ω, 0 < r (Y ω) (Z ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a b, 0 ≤ r a b)
    (h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1) :
    conditionalEntropy Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have hZ : ∀ ω, Z ω ∈ Finset.univ.image Z := fun ω => by simp
  have hg := entropy_le_cross_entropy (fun ω => (Y ω, Z ω)) (fun x => (uniformEventProb fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (fiber_pos Z ω) (hr ω)) (s ×ˢ Finset.univ.image Z)
    (fun ω => Finset.mem_product.2 ⟨hs ω, hZ ω⟩) (fun x _ => mul_nonneg (uniform_event_prob_nonneg _) (h0 _ _)) (by
      rw [Finset.sum_product_right]
      simp_rw [← Finset.mul_sum]
      exact (Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (uniform_event_prob_nonneg _) (h1 b)).trans (sum_le_one Z hZ))
  simp only [Real.log_mul (fiber_pos Z _).ne' (hr _).ne', neg_add, Finset.sum_add_distrib, add_div,
    ← entropy_eq_expected_surprisal Z] at hg
  unfold conditionalEntropy
  linarith

/-- Prediction error bounds conditional entropy through binary entropy and the size of any finite set containing the observed values. -/
theorem cond_entropy_le_fano_of_range_subset (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    conditionalEntropy Y Z ≤ Real.binEntropy (uniformEventProb fun ω => Y ω ≠ f (Z ω)) +
      (uniformEventProb fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with _ | _
  · simp [conditionalEntropy, H, uniformEventProb]
  have hn : uniformEventProb (fun ω => Y ω = f (Z ω)) = 1 - uniformEventProb fun ω => Y ω ≠ f (Z ω) := by
    simpa [eq_sub_iff_add_eq] using (mean_ite (fun ω => Y ω = f (Z ω)) 1 1).symm
  set ε := uniformEventProb fun ω => Y ω ≠ f (Z ω)
  have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩
  have hq : 0 ≤ ε / s.card := div_nonneg (uniform_event_prob_nonneg _) hc.le
  have hε1 : ε ≤ 1 := by linarith [uniform_event_prob_nonneg fun ω => Y ω = f (Z ω)]
  have hm := cond_entropy_le_cross_entropy Y Z (fun a b => if a = f b then 1 - ε else ε / s.card) (fun ω => by
    split_ifs with h
    · linarith [pos_of_mem (p := fun ω => Y ω = f (Z ω)) h]
    · exact div_pos (pos_of_mem (p := fun ω => Y ω ≠ f (Z ω)) h) hc) s hs
    (fun a b => by split_ifs <;> linarith) fun b => (Finset.sum_le_sum fun a _ => (by split_ifs <;> linarith :
      _ ≤ (if a = f b then 1 - ε else 0) + ε / s.card)).trans ?_
  · rw [Finset.sum_congr rfl fun ω _ => apply_ite (fun x => -Real.log x) (Y ω = f (Z ω)) _ _, mean_ite, hn,
      show uniformEventProb (fun ω => ¬ Y ω = f (Z ω)) = ε from rfl] at hm
    refine hm.trans_eq ?_
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    rcases eq_or_ne ε 0 with hz | hz
    · simp [hz]
    · rw [Real.log_div hz hc.ne']
      ring
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
  split_ifs <;> linarith

/-- Bounds conditional entropy using binary entropy of the prediction error and the alphabet size. -/
theorem fanoBound [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    conditionalEntropy Y Z ≤ Real.binEntropy (uniformEventProb fun ω => Y ω ≠ f (Z ω)) +
      (uniformEventProb fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) := by
  simpa using cond_entropy_le_fano_of_range_subset Y Z f Finset.univ fun _ => Finset.mem_univ _
theorem entropy_eq_of_same_fibers {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (entropy_le_of_fiber_refinement fun ω ω' => (h ω ω').1) (entropy_le_of_fiber_refinement fun ω ω' => (h ω ω').2)
theorem entropy_comp_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  classical
  rw [entropy_eq_expected_surprisal, entropy_eq_expected_surprisal, Fintype.card_congr e, ← Equiv.sum_comp e]
  simp_rw [filter_card, Function.comp_apply, Fintype.card_congr e]
  congr! 6
  exact Finset.card_equiv e (by simp)
theorem entropy_le_log_fintype_card [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) := by
  rcases isEmpty_or_nonempty Ω with _ | _
  · simpa [H] using Real.log_natCast_nonneg _
  have := Nonempty.map Y ‹_›
  have h := entropy_le_cross_entropy Y (fun _ => 1 / (Fintype.card α : ℝ)) (fun _ => by positivity) Finset.univ
    (fun _ => Finset.mem_univ _) (fun _ _ => by positivity) (by simp)
  rwa [mean_const, one_div, Real.log_inv, neg_neg] at h
/-- A uniformly distributed finite-valued variable has entropy equal to the logarithm of its alphabet cardinality. -/
theorem entropy_eq_log_card_of_uniform [Fintype α] [Nonempty Ω] {Y : Ω → α}
    (h : ∀ a, uniformEventProb (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [entropy_eq_expected_surprisal]
  simp_rw [h, one_div, Real.log_inv, neg_neg]
  exact mean_const _
/-- Joint entropy is bounded by the sum of marginal entropies. -/
theorem entropy_pair_le_add (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y := fun ω => by simp
  have h := cond_entropy_le_cross_entropy Y Z (fun a _ => uniformEventProb fun ω => Y ω = a) (fiber_pos Y) _ hY
    (fun _ _ => uniform_event_prob_nonneg _) (fun _ => sum_le_one Y hY)
  rw [← entropy_eq_expected_surprisal Y] at h
  unfold conditionalEntropy at h
  linarith
/-- Joint entropy equals the sum of marginal entropies when the joint event probabilities factor. -/
theorem entropy_pair_eq_add_of_independent {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, uniformEventProb (fun ω => Y ω = a ∧ Z ω = b) =
    uniformEventProb (fun ω => Y ω = a) * uniformEventProb fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [entropy_eq_expected_surprisal, entropy_eq_expected_surprisal Y, entropy_eq_expected_surprisal Z, ← add_div, ← Finset.sum_add_distrib]
  simp only [Prod.mk.injEq, h, Real.log_mul (fiber_pos Y _).ne' (fiber_pos Z _).ne', neg_add]
end SharedLabelAssignment

end Shukta
end

section

namespace Shukta.SubspaceGraphCalculus
open SubspaceSystem
universe u
variable {R : Type} [CommRing R] {M N : SubspaceSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

/-- States that a two-coordinate subspace is exactly the graph of a given linear endomorphism. -/
def IsEndomorphismGraph (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop :=
  ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))





def commonRefinement (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ :=
  Γ.pullbackTensorValuation (reindexMatrix R (Sum.elim (fun _ => a) fun _ => b))

theorem IsEndomorphismGraph.mem_graph_on_pair_iff {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsEndomorphismGraph Γ f) {a b : μ} {x} :
    x ∈ (commonRefinement Γ a b).1 ↔ x b = f (x a) :=
  Sub.mem_pullback_reindex_matrix.trans (h _)


theorem is_endomorphism_graph_scalar (r : R) : ∃ Γ : M.Sub (Unit ⊕ Unit), IsEndomorphismGraph Γ (algebraMap R (Module.End R M.W) r) :=
  ⟨Sub.pullbackTensorValuation (reindexMatrix R Sum.inr - r • reindexMatrix R Sum.inl) ⊥, fun x => by
    simp [generated_subspace_action_sub_apply, generated_subspace_action_smul_apply, sub_eq_zero, funext_iff]
    exact ⟨fun h => h (), fun h _ => h⟩⟩



theorem IsEndomorphismGraph.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : IsEndomorphismGraph Γ f)
    (hg : IsEndomorphismGraph Δ g) : ∃ Θ : M.Sub (Unit ⊕ Unit), IsEndomorphismGraph Θ (f * g) :=
  ⟨(commonRefinement Δ (0 : Fin 3) 1 ⊓ commonRefinement Γ 1 2).map (reindexMatrix R (Sum.elim (fun _ => 0) fun _ => 2)), fun x => by
  simp only [Sub.mem_map_reindex_matrix, Sub.coe_subspace_inf, Submodule.mem_inf, hg.mem_graph_on_pair_iff, hf.mem_graph_on_pair_iff]
  exact ⟨by rintro ⟨z, ⟨h1, h2⟩, rfl⟩; simp [h1, h2], fun hx => ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], by simp [hx], by ext (⟨⟩ | ⟨⟩) <;> simp⟩⟩⟩



theorem IsEndomorphismGraph.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : IsEndomorphismGraph Γ f)
    (hg : IsEndomorphismGraph Δ g) : ∃ Θ : M.Sub (Unit ⊕ Unit), IsEndomorphismGraph Θ (f + g) :=
  ⟨(commonRefinement Γ (0 : Fin 3) 1 ⊓ commonRefinement Δ 0 2).map
    (Matrix.fromRows (reindexMatrix R fun _ => 0) (reindexMatrix R (fun _ => 1) + reindexMatrix R fun _ => 2)), fun x => by
  simp only [Sub.mem_subspace_map, Sub.coe_subspace_inf, Submodule.mem_inf, hf.mem_graph_on_pair_iff, hg.mem_graph_on_pair_iff]
  exact ⟨by rintro ⟨z, ⟨h1, h2⟩, rfl⟩; simp [generated_action_fromRows_apply, generated_subspace_action_add_apply, h1, h2],
    fun hx => ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], by simp, by ext (⟨⟩ | ⟨⟩) <;> simp [generated_action_fromRows_apply, generated_subspace_action_add_apply, hx]⟩⟩⟩


theorem graph_map_comap_mem {F : (ι → M.W) →ₗ[R] (κ → M.W)}
    (hΓ : ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = F fun i => x (.inl i)) :
    (∀ A ∈ M.D ι, A.map F ∈ M.D κ) ∧ ∀ B ∈ M.D κ, B.comap F ∈ M.D ι := by
  obtain ⟨Γ, hΓ, h⟩ := hΓ
  refine ⟨fun A hA => ?_, fun B hB => ?_⟩
  · convert M.map_mem (reindexMatrix R Sum.inr) (M.inf_mem hΓ (M.matrix_preimage_mem (reindexMatrix R Sum.inl) hA)) using 1
    ext y
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, reindex_matrix_action_apply]
    exact ⟨fun ⟨a, ha, e⟩ => ⟨Sum.elim a (F a), ⟨(h _).2 rfl, ha⟩, e⟩, fun ⟨x, ⟨hx, hA⟩, e⟩ => ⟨_, hA, ((h x).1 hx).symm.trans e⟩⟩
  · convert M.map_mem (reindexMatrix R Sum.inl) (M.inf_mem hΓ (M.matrix_preimage_mem (reindexMatrix R Sum.inr) hB)) using 1
    ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, reindex_matrix_action_apply]
    exact ⟨fun hx => ⟨Sum.elim x (F x), ⟨(h _).2 rfl, hx⟩, rfl⟩, by rintro ⟨z, ⟨hz, hB⟩, rfl⟩; exact (h z).1 hz ▸ hB⟩

theorem IsEndomorphismGraph.coordinatewise {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsEndomorphismGraph Γ f) :
    ∃ G ∈ M.D (ι ⊕ ι), ∀ x, x ∈ G ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) :=
  ⟨_, (Finset.univ.inf fun i => commonRefinement Γ (.inl i) (.inr i)).2, fun x => by
    rw [Sub.coe_subspace_finset_inf, Submodule.mem_finsetInf, funext_iff]
    simp only [Finset.mem_univ, true_implies, h.mem_graph_on_pair_iff]
    rfl⟩


/-- Builds a matrix graph by imposing the entrywise graph relations and summing each row's outputs. -/
def matrixEndomorphismGraph (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => commonRefinement (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (reindexMatrix R Sum.inl) (Matrix.fromCols 0 (reindexMatrix R Prod.fst).transpose))

private theorem matrix_action_fst_transpose_apply (w : κ × ι → M.W) (k : κ) :
    generated_subspace_action M.W (reindexMatrix R (Prod.fst : κ × ι → κ)).transpose w k = ∑ i, w (k, i) := by
  classical
  simp [generated_subspace_action_apply, Fintype.sum_prod_type_right, Matrix.transpose_apply, reindexMatrix]

/-- Membership in a matrix graph is equivalent to each output coordinate being the sum of the associated endomorphism values. -/
theorem mem_matrix_endomorphism_graph_iff {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, IsEndomorphismGraph (Γ k i) (f k i)) (x) :
    x ∈ (matrixEndomorphismGraph Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  simp only [matrixEndomorphismGraph, Sub.mem_subspace_map, Sub.coe_subspace_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, true_implies,
    (h _ _).mem_graph_on_pair_iff, generated_action_fromRows_apply, generated_action_fromCols_apply, reindex_matrix_action_apply, generated_subspace_action_zero_apply, zero_add]
  constructor
  · rintro ⟨z, hz, rfl⟩ k
    simp [hz, matrix_action_fst_transpose_apply]
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun p => rfl, ?_⟩
    ext (i | k)
    · rfl
    · simp [hx k, matrix_action_fst_transpose_apply]

end Shukta.SubspaceGraphCalculus
end

section

namespace Shukta.SubspaceGraphCalculus
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y']
  [Module R Y'] [AddCommGroup Q'] [Module R Q']

def strictThresholdStep (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem lifted_subspace_le_iff (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    strictThresholdStep j q S ≤ strictThresholdStep j q T ↔ S ≤ T :=
  (Submodule.map_le_map_iff_of_injective hj _ _).trans
    (Submodule.comap_le_comap_iff_of_surjective hq)

theorem lifted_subspace_inf (hj : Function.Injective j) (S T : Submodule R Q) :
    strictThresholdStep j q (S ⊓ T) = strictThresholdStep j q S ⊓ strictThresholdStep j q T := by
  simp only [strictThresholdStep, Submodule.comap_inf, Submodule.map_inf _ hj]

theorem lift_image_eq_image_sup_bot (Z : Submodule R X) : strictThresholdStep j q (Z.map q) = Z.map j ⊔ strictThresholdStep j q ⊥ := by
  simp only [strictThresholdStep, Submodule.comap_map_eq, Submodule.map_sup, Submodule.comap_bot]

theorem lifted_subspace_sup (hq : Function.Surjective q) (S T : Submodule R Q) :
    strictThresholdStep j q (S ⊔ T) = strictThresholdStep j q S ⊔ strictThresholdStep j q T := by
  rw [← Submodule.map_sup_comap_of_surjective hq S T, lift_image_eq_image_sup_bot, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem lift_clamp_eq_inf_top_sup_bot (Z : Submodule R Y) :
    strictThresholdStep j q ((Z.comap j).map q) = Z ⊓ strictThresholdStep j q ⊤ ⊔ strictThresholdStep j q ⊥ := by
  rw [lift_image_eq_image_sup_bot, Submodule.map_comap_eq, inf_comm]
  simp only [strictThresholdStep, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

/-- Lifting a matrix image gives the image of the lift joined with the lift of bottom. -/
theorem lift_map_eq_map_sup_bot (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : strictThresholdStep j' q' (S.map a) = (strictThresholdStep j q S).map c ⊔ strictThresholdStep j' q' ⊥ := by
  have hS : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp,
      Submodule.map_comap_eq_of_surjective hq]
  rw [hS, lift_image_eq_image_sup_bot, ← Submodule.map_comp, ← hcb, Submodule.map_comp]
  rfl

/-- Lifting a matrix preimage gives the preimage of the lift intersected with the lift of top. -/
theorem lift_comap_eq_comap_inf_top (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b)
    (hcb : c ∘ₗ j = j' ∘ₗ b) (S : Submodule R Q') :
    strictThresholdStep j q (S.comap a) = (strictThresholdStep j' q' S).comap c ⊓ strictThresholdStep j q ⊤ := by
  ext y
  simp only [strictThresholdStep, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_map, Submodule.mem_top,
    true_and]
  have h1 := LinearMap.congr_fun hab
  have h2 := LinearMap.congr_fun hcb
  simp only [LinearMap.comp_apply] at h1 h2
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨b x, h1 x ▸ hx, (h2 x).symm⟩, x, rfl⟩
  · rintro ⟨⟨z, hz, e⟩, x, rfl⟩
    obtain rfl := hj' (e.trans (h2 x))
    exact ⟨x, (h1 x).symm ▸ hz, rfl⟩
end Over

section NodeStepIndices
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

/-- Includes a family of submodule-valued vectors into the ambient module indexed by pairs. -/
def piSubmoduleInclusion (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective_pi_submodule_inclusion (A : Submodule R (κ → W)) : Function.Injective (piSubmoduleInclusion A ι) :=
  fun _ _ h => funext fun i => Subtype.ext (funext fun k => congrFun h (i, k))

theorem surjective_linear_map_compLeft {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] {q : X →ₗ[R] Q} (hq : Function.Surjective q) :
    Function.Surjective (q.compLeft ι) :=
  fun g => ⟨fun i => (hq (g i)).choose, funext fun i => (hq (g i)).choose_spec⟩

theorem matrix_action_compLeft_comm [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q]
    [Module R Q] (q : X →ₗ[R] Q) (t : Matrix ι' ι R) :
    generated_subspace_action Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ generated_subspace_action X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [generated_subspace_action_apply, map_sum]

open Classical in
theorem kronecker_action_comp_pi_inclusion [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    generated_subspace_action W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ piSubmoduleInclusion A ι =
      piSubmoduleInclusion A ι' ∘ₗ generated_subspace_action A t := by
  refine LinearMap.ext fun y => funext fun p => ?_
  obtain ⟨i', k⟩ := p
  simp [generated_subspace_action_apply, piSubmoduleInclusion, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Finset.sum_apply]

theorem matrix_action_pi_component [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => generated_subspace_action (∀ i, V i) t x k i) = generated_subspace_action (V i) t fun k => x k i := by
  funext k
  simp [generated_subspace_action_apply, Finset.sum_apply]
end NodeStepIndices

end Shukta.SubspaceGraphCalculus
end

section

open Filter Topology MeasureTheory
namespace Shukta
universe u

namespace SubspaceSystem
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- States that the graph of a linear endomorphism belongs to the system. -/
def IsAdmissibleEndomorphism (M : SubspaceSystem.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem admissible_iff_exists_graph {f : M.W →ₗ[R] M.W} : M.IsAdmissibleEndomorphism f ↔ ∃ Γ, SubspaceGraphCalculus.IsEndomorphismGraph Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem IsAdmissibleEndomorphism.mul {f g : Module.End R M.W} (hf : M.IsAdmissibleEndomorphism f) (hg : M.IsAdmissibleEndomorphism g) : M.IsAdmissibleEndomorphism (f * g) :=
  (admissible_iff_exists_graph.1 hf).elim fun _ hΓ => (admissible_iff_exists_graph.1 hg).elim fun _ hΔ => admissible_iff_exists_graph.2 (hΓ.mul hΔ)
theorem IsAdmissibleEndomorphism.add {f g : Module.End R M.W} (hf : M.IsAdmissibleEndomorphism f) (hg : M.IsAdmissibleEndomorphism g) : M.IsAdmissibleEndomorphism (f + g) :=
  (admissible_iff_exists_graph.1 hf).elim fun _ hΓ => (admissible_iff_exists_graph.1 hg).elim fun _ hΔ => admissible_iff_exists_graph.2 (hΓ.add hΔ)
theorem is_admissible_endomorphism_algebraMap (r : R) : M.IsAdmissibleEndomorphism (algebraMap R (Module.End R M.W) r) :=
  admissible_iff_exists_graph.2 (SubspaceGraphCalculus.is_endomorphism_graph_scalar r)
/-- Forms the subalgebra of linear endomorphisms whose graphs are admissible. -/
def admissibleEndomorphismAlgebra (M : SubspaceSystem.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.IsAdmissibleEndomorphism f}
  mul_mem' := IsAdmissibleEndomorphism.mul
  add_mem' := IsAdmissibleEndomorphism.add
  algebraMap_mem' := is_admissible_endomorphism_algebraMap
/-- Selects the admissible graph of an endomorphism in the system's endomorphism algebra. -/
def chosenEndomorphismGraph (f : M.admissibleEndomorphismAlgebra) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem mem_linear_graph_iff {f : M.admissibleEndomorphismAlgebra} {x} : x ∈ (chosenEndomorphismGraph f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) :=
  f.2.choose_spec.2 x
private theorem is_chosen_endomorphism_graph (f : M.admissibleEndomorphismAlgebra) : SubspaceGraphCalculus.IsEndomorphismGraph (chosenEndomorphismGraph f) f.1 :=
  fun _ => mem_linear_graph_iff
theorem endomorphism_map_mem (f : M.admissibleEndomorphismAlgebra) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  (SubspaceGraphCalculus.graph_map_comap_mem (is_chosen_endomorphism_graph f).coordinatewise).1 _ A.2
/-- Takes the admissible image under coordinatewise application of an endomorphism. -/
def Sub.endomorphismImage (f : M.admissibleEndomorphismAlgebra) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.map (LinearMap.compLeft f.1 ι), endomorphism_map_mem f A⟩
theorem endomorphism_comap_mem (f : M.admissibleEndomorphismAlgebra) (A : M.Sub ι) :
    A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  (SubspaceGraphCalculus.graph_map_comap_mem (is_chosen_endomorphism_graph f).coordinatewise).2 _ A.2
/-- Takes the admissible preimage under coordinatewise application of an endomorphism. -/
def Sub.endomorphismPreimage (f : M.admissibleEndomorphismAlgebra) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.comap (LinearMap.compLeft f.1 ι), endomorphism_comap_mem f A⟩
theorem Sub.mem_endomorphism_image_iff {f : M.admissibleEndomorphismAlgebra} {A : M.Sub ι} {y} :
    y ∈ (A.endomorphismImage f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.mem_endomorphism_preimage_iff {f : M.admissibleEndomorphismAlgebra} {A : M.Sub ι} {x} :
    x ∈ (A.endomorphismPreimage f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
/-- Coordinatewise image and preimage under an admissible endomorphism form a Galois connection. -/
theorem Sub.endomorphism_image_preimage_gc (f : M.admissibleEndomorphismAlgebra) : GaloisConnection (Sub.endomorphismImage (ι := ι) f) (Sub.endomorphismPreimage f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.endomorphism_image_mul (f g : M.admissibleEndomorphismAlgebra) (A : M.Sub ι) :
    A.endomorphismImage (f * g) = (A.endomorphismImage g).endomorphismImage f :=
  Subtype.ext (Submodule.map_comp (LinearMap.compLeft g.1 ι) (LinearMap.compLeft f.1 ι) A.1)
theorem Sub.endomorphism_image_one (A : M.Sub ι) : A.endomorphismImage 1 = A :=
  Subtype.ext (Submodule.map_id A.1)
theorem Sub.endomorphism_image_zero (A : M.Sub ι) : A.endomorphismImage 0 = ⊥ :=
  Subtype.ext (Submodule.map_zero A.1)
theorem Sub.endomorphism_image_add_le_sup (f g : M.admissibleEndomorphismAlgebra) (A : M.Sub ι) :
    A.endomorphismImage (f + g) ≤ A.endomorphismImage f ⊔ A.endomorphismImage g := by
  rw [Sub.subspace_le_iff_coe_le, Sub.coe_subspace_sup]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.add_mem_sup (s := LinearMap.compLeft f.1 ι x) (t := LinearMap.compLeft g.1 ι x)
    ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
private theorem matrix_action_endomorphism_comm (f : M.admissibleEndomorphismAlgebra) (t : Matrix κ ι R) (x : ι → M.W) :
    generated_subspace_action M.W t (fun i => f.1 (x i)) = fun k => f.1 (generated_subspace_action M.W t x k) := by
  funext k
  simp only [generated_subspace_action_apply, map_sum, map_smul]
theorem Sub.endomorphism_image_matrix_map_comm (f : M.admissibleEndomorphismAlgebra) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).endomorphismImage f = (A.endomorphismImage f).map t := by
  refine Subtype.ext ?_
  simp only [Sub.endomorphismImage, Sub.map, ← Submodule.map_comp]
  exact congrArg (Submodule.map · A.1) (LinearMap.ext fun x => (matrix_action_endomorphism_comm f t x).symm)
theorem Sub.endomorphism_image_pow (f : M.admissibleEndomorphismAlgebra) (U : M.Sub Unit) :
    (U.pow ι).endomorphismImage f = (U.endomorphismImage f).pow ι := by
  ext y
  simp only [Sub.mem_endomorphism_image_iff, Sub.mem_subspace_coordinate_power]
  refine ⟨fun ⟨x, hx, h⟩ i => ⟨fun _ => x i, hx i, by subst h; rfl⟩, fun h => ?_⟩
  choose u hu e using h
  exact ⟨fun i => u i (), hu, funext fun i => congrFun (e i) ()⟩
/-- Acts linearly by summing the entrywise endomorphism applications in each matrix row. -/
def endomorphismMatrixAction (t : Matrix κ ι M.admissibleEndomorphismAlgebra) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem endomorphism_matrix_action_apply (t : Matrix κ ι M.admissibleEndomorphismAlgebra) (x : ι → M.W) (k : κ) :
    endomorphismMatrixAction t x k = ∑ i, (t k i).1 (x i) := by
  simp [endomorphismMatrixAction, LinearMap.sum_apply]
/-- A matrix of admissible endomorphisms has an admissible graph for its induced linear map. -/
theorem exists_endomorphism_matrix_graph (t : Matrix κ ι M.admissibleEndomorphismAlgebra) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = endomorphismMatrixAction t fun i => x (.inl i) :=
  ⟨_, (SubspaceGraphCalculus.matrixEndomorphismGraph fun k i => chosenEndomorphismGraph (t k i)).2, fun x => by
    simp only [SubspaceGraphCalculus.mem_matrix_endomorphism_graph_iff fun k i => is_chosen_endomorphism_graph (t k i), funext_iff, endomorphism_matrix_action_apply]⟩
theorem endomorphism_matrix_map_mem (t : Matrix κ ι M.admissibleEndomorphismAlgebra) (A : M.Sub ι) : A.1.map (endomorphismMatrixAction t) ∈ M.D κ :=
  (SubspaceGraphCalculus.graph_map_comap_mem (exists_endomorphism_matrix_graph t)).1 _ A.2
theorem endomorphism_matrix_comap_mem (t : Matrix κ ι M.admissibleEndomorphismAlgebra) (B : M.Sub κ) :
    B.1.comap (endomorphismMatrixAction t) ∈ M.D ι :=
  (SubspaceGraphCalculus.graph_map_comap_mem (exists_endomorphism_matrix_graph t)).2 _ B.2
/-- Takes the admissible image of a subspace under a matrix of admissible endomorphisms. -/
def Sub.endomorphismMatrixImage (t : Matrix κ ι M.admissibleEndomorphismAlgebra) (A : M.Sub ι) : M.Sub κ :=
  ⟨A.1.map (endomorphismMatrixAction t), endomorphism_matrix_map_mem t A⟩
/-- Takes the admissible preimage of a subspace under a matrix of admissible endomorphisms. -/
def Sub.endomorphismMatrixPreimage (t : Matrix κ ι M.admissibleEndomorphismAlgebra) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (endomorphismMatrixAction t), endomorphism_matrix_comap_mem t B⟩
/-- Complementary subspaces are the images of complementary idempotents in the admissible endomorphism algebra. -/
theorem exists_idempotent_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.admissibleEndomorphismAlgebra, e * e = e ∧ Sub.endomorphismImage e ⊤ = A ∧ Sub.endomorphismImage (1 - e) ⊤ = B := by
  have hpq : IsCompl A.1 B.1 := .of_eq (congrArg (·.1) h.inf_eq_bot) (congrArg (·.1) h.sup_eq_top)
  let e : M.W →ₗ[R] M.W := LinearMap.proj () ∘ₗ A.1.projection B.1 hpq ∘ₗ LinearMap.pi fun _ => LinearMap.id
  have hA : ∀ w, (fun _ : Unit => e w) ∈ A.1 := fun w => Submodule.projection_apply_mem hpq (fun _ => w)
  have he : ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := fun w v =>
    ⟨by rintro rfl; exact ⟨hA w, Submodule.sub_projection_mem hpq (fun _ => w)⟩, fun ⟨hv, hw⟩ => by
      have : A.1.projection B.1 hpq ((fun _ => w) - fun _ => v) = 0 := (Submodule.projection_apply_eq_zero_iff hpq).2 hw
      rw [map_sub, Submodule.projection_apply_of_mem_left hpq hv, sub_eq_zero] at this
      exact (congrFun this ()).symm⟩
  have hProjectionFixesImage : ∀ a, (fun _ : Unit => a) ∈ A.1 → e a = a := fun a ha =>
    congrFun (Submodule.projection_apply_of_mem_left hpq ha) ()
  refine ⟨⟨e, admissible_iff_exists_graph.2 ⟨A.pullbackTensorValuation (reindexMatrix R Sum.inr) ⊓ B.pullbackTensorValuation (reindexMatrix R Sum.inl - reindexMatrix R Sum.inr), fun x => by
    simp only [Sub.coe_subspace_inf, Submodule.mem_inf, Sub.mem_subspace_pullback, generated_subspace_action_sub_apply, reindex_matrix_action_apply]
    exact (he (x (.inl ())) (x (.inr ()))).symm⟩⟩, Subtype.ext (LinearMap.ext fun w => hProjectionFixesImage _ (hA w)), ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ hA (y ()), fun hx => ⟨x, by simp, funext fun i => hProjectionFixesImage _ hx⟩⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ Submodule.sub_projection_mem hpq (fun _ => y ()), fun hx => ⟨x, by simp, funext fun i =>
      sub_eq_self.2 (congrFun ((Submodule.projection_apply_eq_zero_iff hpq).2 hx) ())⟩⟩
private theorem idempotent_endomorphism_apply_apply {e : M.admissibleEndomorphismAlgebra} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
/-- Stability under an idempotent is equivalent to splitting along the images of that idempotent and its complement. -/
theorem endomorphism_stable_iff_idempotent_split {e : M.admissibleEndomorphismAlgebra} (he : e * e = e) (S : M.Sub ι) :
    S.endomorphismImage e ≤ S ↔ S = S ⊓ Sub.endomorphismImage e ⊤ ⊔ S ⊓ Sub.endomorphismImage (1 - e) ⊤ := by
  refine ⟨fun hS => ?_, fun hS => Sub.subspace_le_iff_coe_le.2 ?_⟩
  · refine le_antisymm (Sub.subspace_le_iff_coe_le.2 fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : LinearMap.compLeft e.1 ι x ∈ S.1 := Sub.subspace_le_iff_coe_le.1 hS ⟨x, hx, rfl⟩
    rw [Sub.coe_subspace_sup, show x = LinearMap.compLeft e.1 ι x + (x - LinearMap.compLeft e.1 ι x) by abel]
    exact Submodule.add_mem_sup ⟨hex, x, by simp, rfl⟩ ⟨S.1.sub_mem hx hex, x, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hS, Sub.coe_subspace_sup] at hx
    obtain ⟨_, ⟨haS, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    refine (congrArg (· ∈ S.1) (funext fun i => ?_ : _ = LinearMap.compLeft e.1 ι y)).mpr haS
    simp [idempotent_endomorphism_apply_apply he]
private theorem Sub.endomorphism_image_unit_eq_inv_preimage (f : M.admissibleEndomorphismAlgebraˣ) (A : M.Sub ι) :
    A.endomorphismImage f.1 = A.endomorphismPreimage f⁻¹.1 := by
  refine le_antisymm ((Sub.endomorphism_image_preimage_gc _).le_iff_le.1 ?_) ?_
  · rw [← Sub.endomorphism_image_mul, Units.inv_mul, Sub.endomorphism_image_one]
  · have h := (Sub.endomorphism_image_preimage_gc f.1).monotone_l ((Sub.endomorphism_image_preimage_gc (f⁻¹).1).l_u_le A)
    rwa [← Sub.endomorphism_image_mul, Units.mul_inv, Sub.endomorphism_image_one] at h
/-- A unit of the endomorphism algebra induces a system homomorphism acting by coordinatewise images. -/
theorem exists_hom_of_endomorphism_unit (f : M.admissibleEndomorphismAlgebraˣ) :
    ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.endomorphismImage f.1 :=
  ⟨{ app := fun ι _ =>
      { toFun := fun A => A.endomorphismImage f.1
        map_sup' := fun A B => (Sub.endomorphism_image_preimage_gc f.1).l_sup
        map_inf' := fun A B => by simpa only [Sub.endomorphism_image_unit_eq_inv_preimage] using (Sub.endomorphism_image_preimage_gc (f⁻¹).1).u_inf
        map_top' := by simpa only [Sub.endomorphism_image_unit_eq_inv_preimage] using (Sub.endomorphism_image_preimage_gc (f⁻¹).1).u_top
        map_bot' := (Sub.endomorphism_image_preimage_gc f.1).l_bot }
     app_map_eq := fun t A => Sub.endomorphism_image_matrix_map_comm f.1 t A
     app_pullback_eq := fun t B => by
       show (B.pullbackTensorValuation t).endomorphismImage f.1 = (B.endomorphismImage f.1).pullbackTensorValuation t
       ext x
       simp only [Sub.endomorphism_image_unit_eq_inv_preimage, Sub.mem_endomorphism_preimage_iff, Sub.mem_subspace_pullback, matrix_action_endomorphism_comm] },
    fun _ _ _ => rfl⟩
end SubspaceSystem

end Shukta
end

section

namespace Shukta
open SubspaceGraphCalculus
open Submodule (mem_iInf mem_map mem_sup mkQ_surjective smul_mem)
universe u

namespace SubspaceSystem
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section ComponentwiseSubmodules
variable {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

/-- Forms the submodule of vectors satisfying the designated submodule condition in each component. -/
private def componentwiseSubmodule (ι : Type) (P : ∀ i, Submodule R (ι → V i)) : Submodule R (ι → ∀ i, V i) :=
  ⨅ i, (P i).comap ((LinearMap.proj i : (∀ i, V i) →ₗ[R] V i).compLeft ι)

private theorem mem_componentwise_submodule_iff {ι : Type} {P : ∀ i, Submodule R (ι → V i)} {x : ι → ∀ i, V i} :
    x ∈ componentwiseSubmodule ι P ↔ ∀ i, (fun k => x k i) ∈ P i := mem_iInf _
private theorem pi_submodule_matrix_map {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (ι → V i)) :
    (componentwiseSubmodule ι P).map (generated_subspace_action (∀ i, V i) t) = componentwiseSubmodule κ fun i => (P i).map (generated_subspace_action (V i) t) := by
  ext x
  simp only [mem_map, mem_componentwise_submodule_iff]
  refine ⟨fun ⟨y, hy, e⟩ i => e ▸ ⟨_, hy i, (matrix_action_pi_component t y i).symm⟩, ?_⟩
  choose y hy e
  let z k i := y i k
  exact ⟨z, hy, funext₂ fun k i => congrFun ((matrix_action_pi_component t z i).trans (e i)) k⟩
end ComponentwiseSubmodules

/-- Componentwise admissible subspaces satisfy the closure laws for a system on the product module. -/
theorem product_subspaces_closed {I : Type} (M : I → SubspaceSystem.{u} R) : IsSubspaceSystemFamily R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} := by
  constructor <;> simp only [Set.mem_ofPred_eq, ← mem_componentwise_submodule_iff, ← Submodule.ext_iff]
  · exact fun ι _ => ⟨⊥, by ext; simp [mem_componentwise_submodule_iff, funext_iff, forall_comm (α := ι)]⟩
  · rintro ι _ _ _ ⟨S, rfl⟩ ⟨T, rfl⟩
    exact ⟨S ⊓ T, by ext; simp [mem_componentwise_submodule_iff, forall_and]⟩
  · rintro ι _ _ _ ⟨S, rfl⟩ ⟨T, rfl⟩
    refine ⟨S ⊔ T, ?_⟩
    ext x
    simp [mem_sup, mem_componentwise_submodule_iff]
    refine ⟨fun ⟨y, hy, z, hz, e⟩ i => e ▸ ⟨_, hy i, _, hz i, rfl⟩, ?_⟩
    choose y hy z hz e
    exact ⟨fun k i => y i k, hy, fun k i => z i k, hz, funext₂ fun k i => congrFun (e i) k⟩
  · rintro ι κ _ _ t _ ⟨S, rfl⟩
    exact ⟨fun i => (S i).map t, pi_submodule_matrix_map t _⟩
  · rintro ι κ _ _ t _ ⟨S, rfl⟩
    exact ⟨fun i => (S i).pullbackTensorValuation t, by ext; simp [mem_componentwise_submodule_iff, matrix_action_pi_component]⟩
def indexedSubspaceProduct {I : Type} (M : I → SubspaceSystem.{u} R) : SubspaceSystem.{u} R := ofSubspaceFamily (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (product_subspaces_closed M)
/-- Collects ambient vectors whose slices lie in the upper subspace and whose quotient classes belong to the given submodule. -/
def quotientLiftCarrier (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem add_mem_quotient_lift_carrier (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ quotientLiftCarrier A B S) (hy : y ∈ quotientLiftCarrier A B S) : x + y ∈ quotientLiftCarrier A B S := by
  rcases hx, hy with ⟨⟨h, hs⟩, k, ks⟩
  exact ⟨fun i => add_mem (h i) (k i), add_mem hs ks⟩
omit [Fintype κ] in
theorem zero_mem_quotient_lift_carrier (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ quotientLiftCarrier A B S := ⟨fun _ => zero_mem _, zero_mem _⟩
omit [Fintype κ] in
theorem smul_mem_quotient_lift_carrier (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ quotientLiftCarrier A B S) : c • x ∈ quotientLiftCarrier A B S := by
  obtain ⟨h, hs⟩ := hx
  exact ⟨fun i => smul_mem _ c (h i), smul_mem _ c hs⟩
/-- Forms the ambient submodule of vectors whose slices lie in the upper subspace and whose quotient classes lie in the specified submodule. -/
def quotientLiftSubmodule (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := quotientLiftCarrier A B S
  add_mem' := add_mem_quotient_lift_carrier A B S
  zero_mem' := zero_mem_quotient_lift_carrier A B S
  smul_mem' := smul_mem_quotient_lift_carrier A B S
/-- Replicates an admissible subspace independently across an additional coordinate index. -/
def Sub.replicateSubspace (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) :=
  (Sub.indexedSubspaceProduct fun _ : ι => A).pullbackTensorValuation (reindexMatrix R Prod.swap)
theorem Sub.mem_replicate_subspace_iff {A : M.Sub κ} {x} : x ∈ (A.replicateSubspace ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 := by
  simp [Sub.replicateSubspace, Sub.mem_indexed_subspace_product]
section QuotientLiftSubmodules
variable (A B : M.Sub κ) {ι : Type}
omit [Fintype κ] in
private theorem quotient_lift_submodule_eq_map_comap (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    quotientLiftSubmodule A B S = SubspaceGraphCalculus.strictThresholdStep (SubspaceGraphCalculus.piSubmoduleInclusion A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S := by
  ext
  exact ⟨fun ⟨h, hs⟩ => ⟨fun i => ⟨_, h i⟩, hs, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
private theorem quotient_lift_top_eq_upper [Fintype ι] :
    quotientLiftSubmodule A B (ι := ι) ⊤ = (A.replicateSubspace ι).1 := by
  ext x
  simp [quotientLiftSubmodule, quotientLiftCarrier, Sub.mem_replicate_subspace_iff]
private theorem quotient_lift_bot_eq_lower [Fintype ι] (hBA : B ≤ A) :
    quotientLiftSubmodule A B (ι := ι) ⊥ = (B.replicateSubspace ι).1 := by
  ext x
  simp [quotientLiftSubmodule, quotientLiftCarrier, Sub.mem_replicate_subspace_iff, funext_iff]
  exact fun h i => hBA (h i)
end QuotientLiftSubmodules
/-- Subspaces specified by admissible ambient lifts satisfy the subspace system closure laws on the quotient. -/
theorem subquotient_subspaces_closed (A B : M.Sub κ) (hBA : B ≤ A) : IsSubspaceSystemFamily R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | quotientLiftSubmodule A B S ∈ M.D (ι × κ)} := by
  classical
  have hbot (ι : Type) [Fintype ι] :=
    (quotient_lift_bot_eq_lower A B (ι := ι) hBA).symm ▸ (B.replicateSubspace ι).2
  refine ⟨hbot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;>
    simp only [Set.mem_ofPred_eq, quotient_lift_submodule_eq_map_comap] at *
  · rw [lifted_subspace_inf (injective_pi_submodule_inclusion _)]
    exact M.inf_mem hS hT
  · rw [lifted_subspace_sup (surjective_linear_map_compLeft (mkQ_surjective _))]
    exact M.sup_mem hS hT
  · erw [lift_map_eq_map_sup_bot (surjective_linear_map_compLeft (mkQ_surjective _))
      (matrix_action_compLeft_comm _ t) (kronecker_action_comp_pi_inclusion _ t)]
    exact M.sup_mem (M.map_mem _ hS) (hbot _)
  · erw [lift_comap_eq_comap_inf_top (injective_pi_submodule_inclusion _) (matrix_action_compLeft_comm _ t)
      (kronecker_action_comp_pi_inclusion _ t)]
    apply M.inf_mem (M.matrix_preimage_mem _ hS)
    simpa only [← quotient_lift_submodule_eq_map_comap A B, quotient_lift_top_eq_upper] using (A.replicateSubspace _).2
/-- Forms a subspace system on the quotient of an admissible upper subspace by an admissible lower one. -/
def subquotientSystem (A B : M.Sub κ) (hBA : B ≤ A) : SubspaceSystem.{u} R :=
  ofSubspaceFamily (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | quotientLiftSubmodule A B S ∈ M.D (ι × κ)}) (subquotient_subspaces_closed A B hBA)
/-- Builds an admissible product subspace from a family of admissible component subspaces. -/
def assembleSubspaces {I : Type} {M : I → SubspaceSystem.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (indexedSubspaceProduct M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section ProductProjections
variable {I : Type} {N : I → SubspaceSystem.{u} R}
omit [Fintype ι] in
theorem mem_assembled_subspaces_iff {S : ∀ i, (N i).Sub ι} {x} :
    x ∈ (assembleSubspaces S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := mem_componentwise_submodule_iff
/-- Extracts the specified component from a subspace of a product system. -/
def productSubspaceComponent (A : (indexedSubspaceProduct N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem assemble_product_components (A : (indexedSubspaceProduct N).Sub ι) : assembleSubspaces (productSubspaceComponent A) = A := by ext x; exact mem_assembled_subspaces_iff.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem bijective_assemble_subspaces : Function.Injective (assembleSubspaces : (∀ i, (N i).Sub ι) → (indexedSubspaceProduct N).Sub ι) := by
  classical
  refine fun S T h => funext fun i => Sub.ext fun x => ?_
  have e (S : ∀ i, (N i).Sub ι) :
      (fun k => Pi.single i (x k)) ∈ (assembleSubspaces S).1 ↔ x ∈ (S i).1 := by
    refine mem_assembled_subspaces_iff.trans ⟨fun h => by simpa using h i, ?_⟩
    intro h j
    obtain rfl | hne := eq_or_ne j i <;> simp [*]
    exact zero_mem _
  exact (e S).symm.trans (h.symm ▸ e T)
theorem assembled_subspaces_le_iff {S T : ∀ i, (N i).Sub ι} : assembleSubspaces S ≤ assembleSubspaces T ↔ S ≤ T := by
  have e : assembleSubspaces (S ⊓ T) = assembleSubspaces S ⊓ assembleSubspaces T := by
    ext x
    simp [mem_assembled_subspaces_iff, forall_and]
  simp only [← inf_eq_left, ← e, bijective_assemble_subspaces.eq_iff]
omit [Fintype ι] in
theorem product_components_assemble (S : ∀ i, (N i).Sub ι) : productSubspaceComponent (assembleSubspaces S) = S :=
  bijective_assemble_subspaces (assemble_product_components _)
private def productSubspaceOrderIso : (∀ i, (N i).Sub ι) ≃o (indexedSubspaceProduct N).Sub ι :=
  ⟨⟨assembleSubspaces, productSubspaceComponent, product_components_assemble, assemble_product_components⟩, assembled_subspaces_le_iff⟩
theorem assemble_subspaces_inf (S T : ∀ i, (N i).Sub ι) : assembleSubspaces (S ⊓ T) = assembleSubspaces S ⊓ assembleSubspaces T :=
  productSubspaceOrderIso.map_inf S T
theorem assemble_subspaces_sup (S T : ∀ i, (N i).Sub ι) : assembleSubspaces (S ⊔ T) = assembleSubspaces S ⊔ assembleSubspaces T :=
  productSubspaceOrderIso.map_sup S T
theorem assemble_subspaces_top : assembleSubspaces (⊤ : ∀ i, (N i).Sub ι) = ⊤ := productSubspaceOrderIso.map_top
theorem assemble_subspaces_bot : assembleSubspaces (⊥ : ∀ i, (N i).Sub ι) = ⊥ := productSubspaceOrderIso.map_bot
theorem assemble_subspaces_matrix_map (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) :
    assembleSubspaces (fun i => (S i).map t) = (assembleSubspaces S).map t := Subtype.ext (pi_submodule_matrix_map t _).symm
theorem assemble_subspaces_matrix_comap (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    assembleSubspaces (fun i => (S i).pullbackTensorValuation t) = (assembleSubspaces S).pullbackTensorValuation t :=
  Sub.ext fun _ => by
    simp [mem_assembled_subspaces_iff]
    exact forall_congr' fun _ => by erw [matrix_action_pi_component]
/-- Bundles a family of system homomorphisms with common source into a homomorphism to the product system. -/
def Hom.productHom (φ : ∀ i, M.Hom (N i)) : M.Hom (indexedSubspaceProduct N) where
  app ι _ :=
    { toFun A := assembleSubspaces fun i => (φ i).app ι A
      map_sup' A B := (congrArg assembleSubspaces (funext fun _ => map_sup _ A B)).trans (assemble_subspaces_sup _ _)
      map_inf' A B := (congrArg assembleSubspaces (funext fun _ => map_inf _ A B)).trans (assemble_subspaces_inf _ _)
      map_top' := (congrArg assembleSubspaces (funext fun _ => map_top _)).trans assemble_subspaces_top
      map_bot' := (congrArg assembleSubspaces (funext fun _ => map_bot _)).trans assemble_subspaces_bot }
  app_map_eq t A := (congrArg assembleSubspaces (funext fun i => (φ i).app_map_eq t A)).trans (assemble_subspaces_matrix_map t _)
  app_pullback_eq t A := (congrArg assembleSubspaces (funext fun i => (φ i).app_pullback_eq t A)).trans (assemble_subspaces_matrix_comap t _)
theorem Hom.product_hom_app (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) :
    (Hom.productHom φ).app ι A = assembleSubspaces fun i => (φ i).app ι A := rfl
omit [Fintype ι] in
private theorem product_component_eq_of_assembly {A : (indexedSubspaceProduct N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : assembleSubspaces S = A) :
    productSubspaceComponent A = S := h ▸ product_components_assemble S
/-- Projects a product subspace onto a chosen component as a bounded lattice homomorphism. -/
private def productProjectionApp (i : I) (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((indexedSubspaceProduct N).Sub ι) ((N i).Sub ι) where
  toFun A := productSubspaceComponent A i
  map_sup' A B := congrFun (product_component_eq_of_assembly (S := productSubspaceComponent A ⊔ productSubspaceComponent B)
    (by rw [assemble_subspaces_sup, assemble_product_components, assemble_product_components])) i
  map_inf' A B := congrFun (product_component_eq_of_assembly (S := productSubspaceComponent A ⊓ productSubspaceComponent B)
    (by rw [assemble_subspaces_inf, assemble_product_components, assemble_product_components])) i
  map_top' := congrFun (product_component_eq_of_assembly (S := ⊤) assemble_subspaces_top) i
  map_bot' := congrFun (product_component_eq_of_assembly (S := ⊥) assemble_subspaces_bot) i
/-- A product system admits a projection homomorphism to each factor. -/
theorem exists_product_system_projection (i : I) :
    ∃ φ : (indexedSubspaceProduct N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (assembleSubspaces S) = S i := by
  refine ⟨⟨productProjectionApp i, ?_, ?_⟩, ?_⟩ <;> intros
  all_goals
    try
      rename_i A
      rw [← assemble_product_components A]
    simp [productProjectionApp, ← assemble_subspaces_matrix_map, ← assemble_subspaces_matrix_comap, product_components_assemble]
end ProductProjections
section FourCycleFactorData
variable {A B : M.Sub κ} {hBA : B ≤ A}
/-- Lifts an admissible subquotient subspace to the ambient coordinate space. -/
def subquotientLift (S : (subquotientSystem A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨quotientLiftSubmodule A B S.1, S.2⟩
theorem subquotient_lift_le_iff {S T : (subquotientSystem A B hBA).Sub ι} : subquotientLift S ≤ subquotientLift T ↔ S ≤ T := by
  change quotientLiftSubmodule A B _ ≤ quotientLiftSubmodule A B _ ↔ _
  repeat erw [quotient_lift_submodule_eq_map_comap]
  apply lifted_subspace_le_iff (injective_pi_submodule_inclusion _)
  exact surjective_linear_map_compLeft (mkQ_surjective _)
theorem subquotient_lift_inf (S T : (subquotientSystem A B hBA).Sub ι) : subquotientLift (S ⊓ T) = subquotientLift S ⊓ subquotientLift T := by
  apply Subtype.ext
  change quotientLiftSubmodule A B _ = quotientLiftSubmodule A B _ ⊓ quotientLiftSubmodule A B _
  repeat erw [quotient_lift_submodule_eq_map_comap]
  exact lifted_subspace_inf (injective_pi_submodule_inclusion _) _ _
theorem subquotient_lift_sup (S T : (subquotientSystem A B hBA).Sub ι) : subquotientLift (S ⊔ T) = subquotientLift S ⊔ subquotientLift T := by
  apply Subtype.ext
  change quotientLiftSubmodule A B _ = quotientLiftSubmodule A B _ ⊔ quotientLiftSubmodule A B _
  repeat erw [quotient_lift_submodule_eq_map_comap]
  exact lifted_subspace_sup (surjective_linear_map_compLeft (mkQ_surjective _)) _ _
theorem subquotient_lift_top : subquotientLift (⊤ : (subquotientSystem A B hBA).Sub ι) = A.replicateSubspace ι := Subtype.ext (quotient_lift_top_eq_upper A B)
theorem subquotient_lift_bot : subquotientLift (⊥ : (subquotientSystem A B hBA).Sub ι) = B.replicateSubspace ι := Subtype.ext (quotient_lift_bot_eq_lower A B hBA)
open Classical in
/-- The lift of a matrix image is the corresponding block-matrix image of the lift joined with the replicated lower subspace. -/
theorem subquotient_lift_map {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (subquotientSystem A B hBA).Sub ι) :
    subquotientLift (S.map t) =
      (subquotientLift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.replicateSubspace ι' := by
  apply Subtype.ext
  change quotientLiftSubmodule A B _ =
    (quotientLiftSubmodule A B _).map _ ⊔ (B.replicateSubspace ι').1
  erw [← quotient_lift_bot_eq_lower A B hBA]
  repeat erw [quotient_lift_submodule_eq_map_comap]
  exact lift_map_eq_map_sup_bot (surjective_linear_map_compLeft (mkQ_surjective _)) (matrix_action_compLeft_comm _ t)
    (kronecker_action_comp_pi_inclusion _ t) _
open Classical in
/-- The lift of a matrix preimage is the corresponding block-matrix preimage of the lift intersected with the replicated upper subspace. -/
theorem subquotient_lift_comap {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (subquotientSystem A B hBA).Sub ι') :
    subquotientLift (S.pullbackTensorValuation t) =
      (subquotientLift S).pullbackTensorValuation (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.replicateSubspace ι := by
  apply Subtype.ext
  change quotientLiftSubmodule A B _ =
    (quotientLiftSubmodule A B _).comap _ ⊓ (A.replicateSubspace ι).1
  erw [← quotient_lift_top_eq_upper A B]
  repeat erw [quotient_lift_submodule_eq_map_comap]
  exact lift_comap_eq_comap_inf_top (injective_pi_submodule_inclusion _) (matrix_action_compLeft_comm _ t)
    (kronecker_action_comp_pi_inclusion _ t) _
/-- Clamping an ambient admissible subspace between replicated endpoints yields the lift of an admissible subquotient subspace. -/
theorem exists_subquotient_lift_eq_clamp (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (subquotientSystem A B hBA).Sub ι, subquotientLift S = X ⊓ A.replicateSubspace ι ⊔ B.replicateSubspace ι := by
  have e := lift_clamp_eq_inf_top_sup_bot (j := piSubmoduleInclusion A.1 ι)
    (q := (B.1.comap A.1.subtype).mkQ.compLeft ι) X.1
  simp only [← quotient_lift_submodule_eq_map_comap A B, quotient_lift_top_eq_upper,
    quotient_lift_bot_eq_lower _ _ hBA] at e
  exact ⟨⟨_, (congrArg (· ∈ M.D _) e).mpr (X ⊓ A.replicateSubspace ι ⊔ B.replicateSubspace ι).2⟩, Subtype.ext e⟩
/-- Clamps an ambient admissible subspace to the subquotient interval and returns the corresponding quotient subspace. -/
def subquotientProject (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (subquotientSystem A B hBA).Sub ι := (exists_subquotient_lift_eq_clamp hBA X).choose
theorem subquotient_lift_project_eq_clamp (X : M.Sub (ι × κ)) : subquotientLift (subquotientProject hBA X) = X ⊓ A.replicateSubspace ι ⊔ B.replicateSubspace ι :=
  (exists_subquotient_lift_eq_clamp hBA X).choose_spec
private theorem injective_subquotient_lift : Function.Injective (subquotientLift : (subquotientSystem A B hBA).Sub ι → _) := (OrderEmbedding.ofMapLEIff _ fun _ _ => subquotient_lift_le_iff).injective
theorem subquotient_project_mono {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : subquotientProject hBA X ≤ subquotientProject hBA Y := by
  apply subquotient_lift_le_iff.1
  simp only [subquotient_lift_project_eq_clamp]
  gcongr
private theorem Hom.hom_app_replicate_subspace {N : SubspaceSystem.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.replicateSubspace ι) = (φ.app κ A).replicateSubspace ι := by simp [Sub.replicateSubspace, Hom.app_pullback_eq, Hom.subspace_hom_app_indexed_product]
private theorem lift_project_hom_lift_eq {N : SubspaceSystem.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (subquotientSystem A B hBA).Sub ι) :
    subquotientLift (subquotientProject h' (φ.app _ (subquotientLift S))) = φ.app _ (subquotientLift S) := by
  subst_vars
  simp [subquotient_lift_project_eq_clamp, ← Hom.hom_app_replicate_subspace,
    ← subquotient_lift_top (hBA := hBA), ← subquotient_lift_bot (hBA := hBA), ← map_inf,
    ← map_sup, ← subquotient_lift_inf, ← subquotient_lift_sup]
/-- Defines the bounded lattice map on subquotient subspaces induced by a homomorphism carrying the endpoints. -/
private def subquotientHomApp {N : SubspaceSystem.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((subquotientSystem A B hBA).Sub ι) ((subquotientSystem A' B' h').Sub ι) := by
  refine ⟨⟨⟨fun S => subquotientProject h' (φ.app _ (subquotientLift S)), ?_⟩, ?_⟩, ?_, ?_⟩ <;> intros <;>
    apply injective_subquotient_lift <;>
    simp only [↓lift_project_hom_lift_eq φ hA hB h', subquotient_lift_sup, Hom.subspace_hom_app_sup, subquotient_lift_inf,
      Hom.subspace_hom_app_inf, subquotient_lift_top, subquotient_lift_bot, Hom.hom_app_replicate_subspace, hA, hB]
private theorem subquotient_lift_hom_app {N : SubspaceSystem.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (subquotientSystem A B hBA).Sub ι) :
    subquotientLift (subquotientHomApp φ hA hB h' ι S) = φ.app _ (subquotientLift S) := lift_project_hom_lift_eq φ hA hB h' S
/-- Constructs the homomorphism on subquotient systems induced by an endpoint-preserving homomorphism. -/
private def inducedSubquotientHom {N : SubspaceSystem.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : (subquotientSystem A B hBA).Hom (subquotientSystem A' B' h') := by
  refine ⟨fun ι _ => subquotientHomApp φ hA hB h' ι, ?_, ?_⟩ <;> intros <;> apply injective_subquotient_lift <;>
    simp only [subquotient_lift_hom_app, subquotient_lift_map, subquotient_lift_comap, Hom.subspace_hom_app_sup,
      Hom.subspace_hom_app_inf, Hom.app_map_eq, Hom.app_pullback_eq, Hom.hom_app_replicate_subspace, hA, hB]
/-- Invariant upper and lower subspaces allow the given maps to descend to the subquotient. -/
theorem SubspaceSystemAction.exists_induced_subquotient_map {G : Type} [Group G] (a : SubspaceSystemAction G M) (hBA : B ≤ A)
    (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : SubspaceSystemAction G (subquotientSystem A B hBA),
      ∀ g ι [Fintype ι] S, subquotientLift ((b.hom g).app ι S) = (a.hom g).app _ (subquotientLift S) := by
  refine ⟨⟨fun g => inducedSubquotientHom (a.hom g) (hA g) (hB g) hBA, ?_, ?_⟩,
    fun g _ _ => lift_project_hom_lift_eq _ (hA g) (hB g) hBA⟩ <;>
    intros <;> apply injective_subquotient_lift <;>
    simp only [inducedSubquotientHom, subquotient_lift_hom_app, a.one, a.mul]
end FourCycleFactorData
end SubspaceSystem

end Shukta
end

section

end

section

open Filter Topology MeasureTheory
namespace Shukta
universe u

namespace SubspaceSystem
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- A generated subspace is the matrix image of a finite product of generators or top intersected with the kernel of a matrix. -/
theorem IsGeneratedSubspace.exists_fin_subspace_presentation {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι}
    (h : IsGeneratedSubspace 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R)
      (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.indexedSubspaceProduct U ⊓ Sub.pullbackTensorValuation k ⊥).map p := by
  have hS {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
    rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ : ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R)
      (p : Matrix ι n R), (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ generated_subspace_action M.W k x = 0 ∧ generated_subspace_action M.W p x = y := by
    induction h with
    | @gen U hU => exact ⟨Unit, Empty, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => by
        simp; exact ⟨fun h _ => h, (· ())⟩⟩
    | bot => exact ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, 0, 0, (·.elim), fun y => by simp [eq_comm]⟩
    | @inf ι _ A B _ _ h h' =>
      obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
      obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
      refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
        Matrix.fromRows (Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'))
          (Matrix.fromCols p (-p')), Matrix.fromCols p 0, Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
      simp only [Sub.coe_subspace_inf, Submodule.mem_inf, hA, hB, generated_action_fromRows_apply, generated_action_fromCols_apply, generated_subspace_action_zero_apply, generated_subspace_action_neg_apply,
        add_zero, zero_add, add_neg_eq_zero, hS, Sum.forall, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', hp⟩
        exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, hp.symm⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hw'⟩, ⟨⟨hk, hk'⟩, hp⟩, rfl⟩
        exact ⟨⟨_, hw, hk, rfl⟩, _, hw', hk', hp.symm⟩
    | sup _ _ h h' =>
      obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
      obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
      refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U',
        Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'), Matrix.fromCols p p',
        Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
      simp only [Sub.coe_subspace_sup, Submodule.mem_sup, hA, hB, generated_action_fromRows_apply, generated_action_fromCols_apply, generated_subspace_action_zero_apply, add_zero,
        zero_add, hS, Sum.forall, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
        exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hw'⟩, ⟨hk, hk'⟩, rfl⟩
        exact ⟨_, ⟨_, hw, hk, rfl⟩, _, ⟨_, hw', hk', rfl⟩, rfl⟩
    | map t _ h =>
      obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
      exact ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => by
        simp [hA, generated_subspace_action_mul, and_assoc]⟩
    | @comap ι κ _ _ t B _ h =>
      obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
      refine ⟨n ⊕ ι, m ⊕ κ, inferInstance, inferInstance, Sum.elim U fun _ => ⊤,
        Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols p (-t)), reindexMatrix R Sum.inr,
        Sum.forall.2 ⟨hU, fun _ => .inr rfl⟩, fun y => ?_⟩
      simp only [Sub.mem_subspace_pullback, hB, generated_action_fromRows_apply, generated_action_fromCols_apply, generated_subspace_action_zero_apply, generated_subspace_action_neg_apply, add_zero,
        add_neg_eq_zero, reindex_matrix_action_apply, hS, Sum.forall, Sum.elim_inl, Sum.elim_inr,
        Sub.coe_subspace_top, Submodule.mem_top, implies_true, and_true]
      constructor
      · rintro ⟨x, hx, hk, hp⟩
        exact ⟨Sum.elim x y, hx, ⟨hk, hp⟩, Sum.elim_comp_inr _ _⟩
      · rintro ⟨w, hw, ⟨hk, hp⟩, rfl⟩
        exact ⟨_, hw, hk, hp⟩
  let e := Fintype.equivFin n
  let e' := Fintype.equivFin m
  let g : n → Unit × Fin (Fintype.card n) := fun j => ((), e j)
  refine ⟨_, _, U ∘ e.symm, reindexMatrix R e'.symm * k * reindexMatrix R g, p * reindexMatrix R g, fun j => hU _, ?_⟩
  ext y
  rw [hA, Sub.mem_subspace_map]
  simp only [Sub.coe_subspace_inf, Submodule.mem_inf, Sub.mem_indexed_subspace_product, Sub.mem_subspace_pullback, Sub.coe_subspace_bot,
    Submodule.mem_bot, generated_subspace_action_mul, reindex_matrix_action_apply]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨fun q => x (e.symm q.2), ⟨fun j => hx _, by simp [g, Function.comp_def, hk]; rfl⟩,
      by simp [g, Function.comp_def]⟩
  · rintro ⟨z, ⟨hz, hk⟩, rfl⟩
    refine ⟨z ∘ g, fun j => by simpa [g] using hz (e j), funext fun j => ?_, rfl⟩
    simpa using congrFun hk (e' j)
end SubspaceSystem

end Shukta
end

section

namespace Shukta.SubspaceCongruenceQuotient
open SubspaceSystem Function Set
universe u v

variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem tight_of_eventual_support_bound (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n),
      Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hr⟩ := ((finite_range x).union (finite_range y)).fin_embedding
  exact ⟨n, w, _, _, w.injective, (range_subset_range_iff_exists_comp.1 (subset_union_left.trans hr.ge)).choose_spec,
    (range_subset_range_iff_exists_comp.1 (subset_union_right.trans hr.ge)).choose_spec⟩

theorem map_comap_selector_of_injective {f : ι → κ} (hf : Injective f) (S : M.Sub ι) :
    (S.pullbackTensorValuation (reindexMatrix R f)).map (reindexMatrix R f) = S := by
  ext z
  simp only [Sub.mem_map_reindex_matrix, Sub.mem_pullback_reindex_matrix]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hz => ⟨extend f z 0, by rwa [extend_comp hf], extend_comp hf z 0⟩⟩

theorem map_sum_inl_comap_sum_map {ν : Type} [Fintype ν] (f : ι → κ) {g : μ → ν} (hg : Injective g)
    (T : M.Sub (ι ⊕ μ)) :
    (T.pullbackTensorValuation (reindexMatrix R (Sum.map f g))).map (reindexMatrix R Sum.inl) =
      (T.map (reindexMatrix R Sum.inl)).pullbackTensorValuation (reindexMatrix R f) := by
  ext y
  simp only [Sub.mem_map_reindex_matrix, Sub.mem_pullback_reindex_matrix]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz, e ▸ rfl⟩, fun ⟨x, hx, hxy⟩ => ⟨Sum.elim y (extend g (x ∘ Sum.inr) 0),
    by rwa [Sum.elim_comp_map, extend_comp hg, ← hxy, Sum.elim_comp_inl_inr], rfl⟩⟩

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) :=
  S.1.comap (LinearMap.funLeft R M.W x)

theorem mem_coordinate_pullback_iff {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 :=
  Iff.rfl

theorem pullback_comp_index_map (z : κ → X) (f : ι → κ) (S : M.Sub ι) :
    pull (z ∘ f) S = pull z (S.pullbackTensorValuation (reindexMatrix R f)) :=
  Submodule.ext fun ω => (Sub.mem_pullback_reindex_matrix (x := ω ∘ z)).symm

theorem pullback_inf (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem le_of_pullback_le_of_injective {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) :
    S ≤ T := fun x hx => extend_comp hz x 0 ▸ h (x := extend z x 0) (by rwa [mem_coordinate_pullback_iff, extend_comp hz])

/-- States that a submodule is given by a constraint on finitely many coordinates from the specified support set. -/
def IsFinitelySupportedSubspace (M : SubspaceSystem.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem finitely_supported_pullback_of_range {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : IsFinitelySupportedSubspace M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem IsFinitelySupportedSubspace.mono {s t : Set X} {A} (h : IsFinitelySupportedSubspace M s A) (hst : s ⊆ t) : IsFinitelySupportedSubspace M t A :=
  h.imp fun _ ⟨i, x, S, hx, e⟩ => ⟨i, x, S, hx.trans hst, e⟩

theorem finitely_supported_finset_inf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, IsFinitelySupportedSubspace M s (A j)) : IsFinitelySupportedSubspace M s (G.inf A) := by
  refine Finset.inf_induction ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨i, _⟩ => i.elim, rfl⟩ ?_ h
  rintro _ ⟨ι', _, x, S, hx, rfl⟩ _ ⟨κ', _, y, T, hy, rfl⟩
  exact ⟨ι' ⊕ κ', inferInstance, Sum.elim x y, S.degree_direct_sum_of_generated T, Sum.elim_range x y ▸ union_subset hx hy, rfl⟩

def Le (c : M.SubspacePreorder) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.SubspacePreorder} {A B C : Submodule R (X → M.W)}

theorem Le.congr_le_of_left_le (h : Le c B C) (hAB : A ≤ B) : Le c A C :=
  h.imp fun _ ⟨i, x, S, T, h1, h2, h3⟩ => ⟨i, x, S, T, hAB.trans h1, h2, h3⟩

theorem Le.congr_le_of_right_le (h : Le c A B) (hBC : B ≤ C) : Le c A C :=
  h.imp fun _ ⟨i, x, S, T, h1, h2, h3⟩ => ⟨i, x, S, T, h1, h2, h3.trans hBC⟩

theorem IsFinitelySupportedSubspace.le_self_of_finitely_supported {s : Set X} (h : IsFinitelySupportedSubspace M s A) : Le c A A :=
  h.imp fun _ ⟨i, x, S, _, e⟩ => ⟨i, x, S, S, e.le, c.of_le le_rfl, e.ge⟩

theorem congr_le_top : Le c A ⊤ :=
  ⟨Empty, inferInstance, Empty.elim, ⊤, ⊤, fun _ _ => trivial, c.of_le le_rfl, le_top⟩

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, h6⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := tight_of_eventual_support_bound x y
  rw [pullback_comp_index_map] at h1 h3 h4 h6
  exact ⟨Fin n, inferInstance, w, _, _, h1, c.trans (c.comap _ h2) (c.trans (c.of_le (le_of_pullback_le_of_injective hw (h3.trans h4))) (c.comap _ h5)), h6⟩

theorem Le.meet_closed (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, h6⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := tight_of_eventual_support_bound x y
  have h7 := le_inf h1 h4
  have h8 := inf_le_inf h3 h6
  simp only [pullback_comp_index_map, ← pullback_inf] at h7 h8
  refine ⟨Fin n, inferInstance, w, _, _, h7, c.trans (c.inf _ (c.comap _ h2)) ?_, h8⟩
  simpa only [inf_comm] using c.inf (T.pullbackTensorValuation (reindexMatrix R f)) (c.comap (reindexMatrix R g) h5)

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) :
    c.le S T := by
  obtain ⟨κ', _, x, S', T', h1, h2, h3⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := tight_of_eventual_support_bound z x
  simp only [pullback_comp_index_map] at h1 h3
  simpa only [map_comap_selector_of_injective hz.of_comp] using c.map (reindexMatrix R f) <|
    c.trans (c.of_le (le_of_pullback_le_of_injective hw h1)) (c.trans (c.comap _ h2) (c.of_le (le_of_pullback_le_of_injective hw h3)))

theorem Le.elim {s : Set X} (hC : IsFinitelySupportedSubspace M s C) (hA : IsFinitelySupportedSubspace M s A) {x : ι → X} (hx : range x ⊆ s)
    {y : μ → X} (hy : Injective y) (hOutsideSupport : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)}
    (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (reindexMatrix R Sum.inl))) A := by
  obtain ⟨α, _, a, P, ha, rfl⟩ := hC
  obtain ⟨β, _, b, Q, hb, rfl⟩ := hA
  obtain ⟨κ', _, u, S', T', h1, h2, h3⟩ := h
  have tfin := (((((finite_range a).union (finite_range b)).union (finite_range x)).union
    (finite_range u)).union (finite_range y))
  obtain ⟨k, d, hdr⟩ := (tfin.inter_of_left s).fin_embedding
  obtain ⟨m, e, her⟩ := (tfin.sdiff (t := s)).fin_embedding
  have hz : Injective (Sum.elim d e) :=
    d.injective.sumElim e.injective fun i j hij => (her.le ⟨j, rfl⟩).2 (hij ▸ (hdr.le ⟨i, rfl⟩).2)
  obtain ⟨fa, rfl⟩ := (range_subset_range_iff_exists_comp (g := d)).1 (hdr ▸ subset_inter (fun _ h => by simp_all) ha)
  obtain ⟨fb, rfl⟩ := (range_subset_range_iff_exists_comp (g := d)).1 (hdr ▸ subset_inter (fun _ h => by simp_all) hb)
  obtain ⟨fx, rfl⟩ := (range_subset_range_iff_exists_comp (g := d)).1 (hdr ▸ subset_inter (fun _ h => by simp_all) hx)
  obtain ⟨gy, rfl⟩ := (range_subset_range_iff_exists_comp (f := y) (g := e)).1 (her ▸ fun _ ⟨j, h⟩ => h ▸ ⟨subset_union_right ⟨j, rfl⟩, hOutsideSupport j⟩)
  obtain ⟨hu, rfl⟩ := (range_subset_range_iff_exists_comp (f := u) (g := Sum.elim d e)).1 (by
    rw [Sum.elim_range, hdr, her, inter_union_sdiff]
    exact subset_union_right.trans subset_union_left)
  rw [← Sum.elim_comp_map] at h1
  change pull (Sum.elim d e ∘ (Sum.inl ∘ fa)) P ⊓ _ ≤ _ at h1
  change _ ≤ pull (Sum.elim d e ∘ (Sum.inl ∘ fb)) Q at h3
  simp only [pullback_comp_index_map, ← pullback_inf, ← reindex_matrix_mul, ← Sub.subspace_pullback_pullback_eq_mul] at h1 h3
  have key := c.map (reindexMatrix R Sum.inl) (c.trans (c.of_le (le_of_pullback_le_of_injective hz h1))
    (c.trans (c.comap _ h2) (c.of_le (le_of_pullback_le_of_injective hz h3))))
  rw [map_comap_selector_of_injective Sum.inl_injective, inf_comm, Sub.subspace_inf_pullback_map,
    map_sum_inl_comap_sum_map fx hy.of_comp] at key
  refine ⟨Fin k, inferInstance, d, _, _, ?_, key, (pullback_comp_index_map _ _ _).ge⟩
  rw [pullback_inf, ← pullback_comp_index_map, ← pullback_comp_index_map, inf_comm]

def ev (M : SubspaceSystem.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := funext fun i => by simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
  map_smul' r ω := funext fun i => by
    simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_smul, mul_comm]

/-- Represents a family of coordinate selections by finitely supported basis vectors with unit coefficients. -/
def coordinateBasisVectors (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R :=
  fun i => Finsupp.single (x i) 1

theorem eval_coordinate_basis_vectors {α : Type} (x : α → X) (ω : X → M.W) : ev M (coordinateBasisVectors R x) ω = ω ∘ x := by
  ext
  simp [ev, coordinateBasisVectors]

theorem eval_matrix_action_comm (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (generated_subspace_action (X →₀ R) t v) ω = generated_subspace_action M.W t (ev M v ω) := by
  ext
  simp [ev, generated_subspace_action_apply, map_sum, map_smul]

theorem eval_coeff_add {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v + v') ω = ev M v ω + ev M v' ω := by
  ext
  simp [ev]

theorem eval_coeff_sub {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v - v') ω = ev M v ω - ev M v' ω := by
  ext
  simp [ev]

theorem eval_coeff_smul {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) :
    ev M (r • v) ω = r • ev M v ω := by
  ext
  simp [ev]

theorem eval_zero_coeff {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  ext
  simp [ev]

/-- A finite family of finitely supported vectors is the matrix image of a finite family of coordinate basis vectors. -/
theorem exists_matrix_of_finitely_supported_rows (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = generated_subspace_action (X →₀ R) V (coordinateBasisVectors R x) := by
  classical
  obtain ⟨n, w, hr⟩ := (finite_iUnion fun i => (v i).support.finite_toSet).fin_embedding
  refine ⟨n, w, Matrix.of fun i j => v i (w j), funext fun i => ?_⟩
  conv_lhs => rw [← (v i).sum_single]
  rw [generated_subspace_action_apply, Finsupp.sum_of_support_subset (v i) (s := Finset.univ.map w)
    (fun a ha => by simpa using hr.symm.subset (mem_iUnion.2 ⟨i, ha⟩)) _ (by simp), Finset.sum_map]
  simp [coordinateBasisVectors]

def subtractProfiles {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem mem_eval_pullback_iff {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} :
    ω ∈ subtractProfiles v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem eval_pullback_basis_eq_pull {α : Type} (x : α → X) (S : M.Sub α) : subtractProfiles (coordinateBasisVectors R x) S = pull x S :=
  Submodule.ext fun ω => by rw [mem_eval_pullback_iff, mem_coordinate_pullback_iff, eval_coordinate_basis_vectors]

theorem eval_pullback_matrix_action (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    subtractProfiles (generated_subspace_action (X →₀ R) t v) S = subtractProfiles v (S.pullbackTensorValuation t) :=
  Submodule.ext fun ω => by rw [mem_eval_pullback_iff, mem_eval_pullback_iff, eval_matrix_action_comm, Sub.mem_subspace_pullback]

/-- A system congruence inequality persists after pulling back both subspaces along a finite linear evaluation. -/
theorem congr_le_eval_pullback (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (subtractProfiles v S) (subtractProfiles v T) := by
  obtain ⟨n, x, V, rfl⟩ := exists_matrix_of_finitely_supported_rows v
  simp only [eval_pullback_matrix_action, eval_pullback_basis_eq_pull]
  exact ⟨Fin n, inferInstance, x, _, _, le_rfl, c.comap V h, le_rfl⟩

end Shukta.SubspaceCongruenceQuotient
end

end
end
