module

public import TensorValuation.Gaussian.MatrixPresentations
public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.StepComparisons
public import RankedSubspace.IndependentSublattices
public import Filtration.Partition.EntropyInputs
import TensorValuation.Gaussian.LatticeRealization
import TensorValuation.Gaussian.OrderedMatrixValues
public import Mathlib

/-! Computes directional layer ranks through exponential integrals and identifies the resulting single and joint spectral laws as Gaussian. -/

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.GaussianSpectralMeasures

section len
variable {M : CompleteRelativeRankSystem.{0} ℚ}

theorem rel_add_eq_sup_add_inf {A B K : M.toSubspaceSystem.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hA le_sup_left, M.rel_add (le_inf hA hB) inf_le_right (A := B), M.rel_sup_left_eq,
    inf_comm, M.rel_eq_rel_inf_right]
  ring

theorem rel_sup_le_add_rel (A B S : M.toSubspaceSystem.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  simpa using M.rel_sup_sup_le_add A S B S

variable {A B S T : M.toSubspaceSystem.Sub Unit} (W : FiniteFiltrationAssembly M A B)

theorem read_rel_eq_of_interval (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T := by
  simpa [SubspaceSystem.Sub.subspace_pow_unit_eq, hS, hS', hT, hT'] using W.read_rel_eq_of_interval Unit S T

theorem read_inf_of_interval (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T := by
  simpa [SubspaceSystem.Sub.subspace_pow_unit_eq, hS, hS', hT, hT'] using W.read_inf_of_interval Unit S T

theorem read_subspace_val_eq_rel_lower (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have hB := W.read_lower_eq_bot Unit
  rw [SubspaceSystem.Sub.subspace_pow_unit_eq] at hB
  rw [RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.subspaceRank, ← hB, read_rel_eq_of_interval W hS hS' le_rfl (hS.trans hS')]

theorem total_subquotient_val_eq_rel (h : B ≤ A) : totalValuation (W.N.Sub Unit) = (M.rel A B).toReal := by
  have hA := W.read_upper_eq_top Unit
  rw [SubspaceSystem.Sub.subspace_pow_unit_eq] at hA
  rw [Shukta.totalValuation, ← hA, read_subspace_val_eq_rel_lower W h le_rfl]

theorem le_of_read_le_on_interval (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← read_rel_eq_of_interval W hS hS' hT hT']; exact W.N.rel_eq_zero_of_le h)

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : TaggedMatrixValue E E}

section order
variable (ρ : MatrixValueRealization r)

theorem base_le_origin_directional_layer (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.selectedGradedLayers e b a :=
  (ρ.isGLB_digit_interval _ _ _ _).2 fun _ ⟨_, _, hX⟩ => hX ▸ le_sup_right

theorem origin_layer_le_nonneg_ray_term (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.selectedGradedLayers e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.isGLB_digit_interval _ _ _ _).1 ⟨y, hy, by simp [upperRayWithBot]⟩

theorem origin_layer_le_origin_sup_base (e : E) (b c : ℝ) : ρ.selectedGradedLayers e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using origin_layer_le_nonneg_ray_term ρ e b c le_rfl

theorem origin_layer_le_shifted_generator (e : E) (b c : ℝ) : ρ.selectedGradedLayers e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using origin_layer_le_nonneg_ray_term ρ e b (c + b) zero_le_one

theorem origin_layer_mono_height_threshold (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.selectedGradedLayers e b ⟨0, c⟩ ≤ ρ.selectedGradedLayers e b' ⟨0, c'⟩ :=
  ρ.restriction_mono_parameters _ _ hc hb

theorem graded_layer_smul_eq_pow_smul (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) :
    ρ.selectedGradedLayers (y • e) (y * b) ⟨0, c⟩ = ρ.selectedGradedLayers e b ⟨0, c⟩ := by
  refine (ρ.isGLB_digit_interval _ _ _ _).unique ?_
  convert ρ.isGLB_digit_interval ⟨0, 0⟩ (upperRayWithBot 0 e) c b using 1
  ext X
  simp only [Set.mem_ofPred_eq, upperRayWithBot, zero_add, smul_smul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by rw [mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    rw [div_mul_cancel₀ _ hy.ne', ← mul_assoc, div_mul_cancel₀ _ hy.ne']

def tailEnvelope (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem tail_envelope_nonneg (e : E) (b : ℝ) : 0 ≤ tailEnvelope ρ e b :=
  ENNReal.toReal_nonneg

abbrev HasCompatibleProfile : Type 1 := FiniteFiltrationAssembly ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : IsGaussianMatrixValue r) (ρ : MatrixValueRealization r)
include h

theorem rel_generator_sup_base_eq_gaussian (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.rel_sup_right_eq, ρ.rel_generator_constraint_eq_scalar, h.gaussian_scalar_value_eq, sub_zero, sub_zero]

theorem normalized_base_interval_rel_eq_one : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by
  simpa using rel_generator_sup_base_eq_gaussian h ρ 0 0

theorem nonempty_normalized_rank_interval : Nonempty (HasCompatibleProfile ρ) :=
  exists_lattice_sup_representative ρ.M _ _ le_sup_right (by rw [normalized_base_interval_rel_eq_one h ρ]; exact ENNReal.one_ne_top)

theorem directional_layer_rel_ne_top (e : E) (b c : ℝ) : ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.rel_le_rel_of_left_le (origin_layer_le_origin_sup_base ρ e b c) _)
  rw [rel_generator_sup_base_eq_gaussian h ρ]
  exact ENNReal.ofReal_ne_top

theorem ofReal_tail_envelope_eq_rel (e : E) (b : ℝ) :
    ENNReal.ofReal (tailEnvelope ρ e b) = ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (directional_layer_rel_ne_top h ρ e b 0)

theorem antitone_tail_envelope (e : E) : Antitone (tailEnvelope ρ e) := by
  exact fun _ _ hb => ENNReal.toReal_mono (directional_layer_rel_ne_top h ρ e _ 0)
    (ρ.M.rel_le_rel_of_left_le (origin_layer_mono_height_threshold ρ e le_rfl hb) _)

theorem tail_envelope_le_one (e : E) (b : ℝ) : tailEnvelope ρ e b ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top
    ((ρ.M.rel_le_rel_of_left_le (origin_layer_le_origin_sup_base ρ e b 0) _).trans (normalized_base_interval_rel_eq_one h ρ).le)
  simpa [tailEnvelope] using this

theorem tail_bound_of_integral_comparison (e : E) (b : ℝ) : tailEnvelope ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have hp := origin_layer_le_shifted_generator ρ e b (-b)
  rw [neg_add_cancel] at hp
  refine le_of_le_of_eq (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ρ.M.rel_le_rel_of_left_le hp _).trans (rel_generator_sup_base_eq_gaussian h ρ e (-b)).le)) ?_
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, add_comm]

private theorem shear_compatibility_comparison (e : E) (b b' : ℝ) : tailEnvelope ρ e b + tailEnvelope ρ (-e) b' =
    (ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, 0⟩ ⊔ ρ.selectedGradedLayers (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, 0⟩ ⊓ ρ.selectedGradedLayers (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  unfold tailEnvelope
  rw [rel_add_eq_sup_add_inf (base_le_origin_directional_layer ρ e b _) (base_le_origin_directional_layer ρ (-e) b' _),
    ENNReal.toReal_add (directional_layer_rel_ne_top h ρ e b 0) (directional_layer_rel_ne_top h ρ _ _ 0)]

theorem one_le_opposite_tails_add (e : E) (b : ℝ) : 1 ≤ tailEnvelope ρ e b + tailEnvelope ρ (-e) (-b) := by
  rw [shear_compatibility_comparison h ρ, h.selected_graded_layers_sup ρ, normalized_base_interval_rel_eq_one h ρ, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (directional_layer_rel_ne_top h ρ e b 0) (ρ.M.rel_le_rel_of_left_le inf_le_left _)),
    ENNReal.toReal_one]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem opposite_tails_add_le_one (e : E) {b b' : ℝ} (hb : b' < b) : tailEnvelope ρ e b + tailEnvelope ρ (-e) (-b') ≤ 1 := by
  have hi : ρ.selectedGradedLayers e b ⟨0, 0⟩ ⊓ ρ.selectedGradedLayers (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.opposite_layer_sup_inf_le_base ρ e hb (fun _ : Unit => ⟨0, 0⟩) fun _ : Unit => ⟨0, 0⟩
  rw [shear_compatibility_comparison h ρ, ρ.M.rel_eq_zero_of_le hi, add_zero]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one ((ρ.M.rel_le_rel_of_left_le (sup_le
    (origin_layer_le_origin_sup_base ρ e b 0) (origin_layer_le_origin_sup_base ρ _ _ 0)) _).trans_eq (normalized_base_interval_rel_eq_one h ρ) |>.trans
    ENNReal.ofReal_one.ge)

theorem one_sub_tail_le_exp (e : E) (b : ℝ) : 1 - tailEnvelope ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have := tail_bound_of_integral_comparison h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at this
  linarith [one_le_opposite_tails_add h ρ e b]

variable {ρ} (W : HasCompatibleProfile ρ)

theorem normalized_read_total_val_eq_one : totalValuation (W.N.Sub Unit) = 1 := by
  simp [total_subquotient_val_eq_rel W le_sup_right, normalized_base_interval_rel_eq_one h ρ]

omit h in
theorem read_layer_val_eq_tail_envelope (e : E) (b : ℝ) : val (W.read Unit (ρ.selectedGradedLayers e b ⟨0, 0⟩)) = tailEnvelope ρ e b :=
  read_subspace_val_eq_rel_lower W (base_le_origin_directional_layer ρ e b _) (origin_layer_le_origin_sup_base ρ e b 0)

omit h in
private theorem antitone_read_directional_layer (e : E) : Antitone fun b => W.read Unit (ρ.selectedGradedLayers e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (origin_layer_mono_height_threshold ρ e le_rfl hb)

private theorem read_layer_eq_iInf_below (e : E) (b : ℝ) :
    W.read Unit (ρ.selectedGradedLayers e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.selectedGradedLayers e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb' => antitone_read_directional_layer W e hb'.le) ?_
  obtain ⟨S, hS, hS', hWitnessImageOrBound⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.selectedGradedLayers e b' ⟨0, 0⟩))
  rw [SubspaceSystem.Sub.subspace_pow_unit_eq] at hS hS'
  rw [← hWitnessImageOrBound]
  refine (W.read Unit).mono ((ρ.isGLB_digit_interval_of_lt h.scalar_shift_compat _ _ _ b).2 ?_)
  rintro _ ⟨b', hb', rfl⟩
  exact le_of_read_le_on_interval W hS hS' (base_le_origin_directional_layer ρ e b' _) (origin_layer_le_origin_sup_base ρ e b' 0)
    (hWitnessImageOrBound.trans_le (iInf₂_le b' hb'))

private theorem iSup_read_directional_layer (e : E) : ⨆ b, W.read Unit (ρ.selectedGradedLayers e b ⟨0, 0⟩) = ⊤ := by
  refine NormalizedCompleteValuedLattice.eq_top_of_val_ge_total (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := one_sub_tail_le_exp h ρ e (Real.log ε - ‖e‖ ^ 2 / 2)
  rw [← Real.exp_add, add_sub_cancel, Real.exp_log hε] at h1
  have := (read_layer_val_eq_tail_envelope W e (Real.log ε - ‖e‖ ^ 2 / 2)).symm.trans_le
    (ContinuousValuedLattice.valuation_mono_of_order (le_iSup (fun b => W.read Unit (ρ.selectedGradedLayers e b ⟨0, 0⟩)) _))
  rw [normalized_read_total_val_eq_one h]
  linarith

private theorem iInf_read_directional_layer (e : E) : ⨅ b, W.read Unit (ρ.selectedGradedLayers e b ⟨0, 0⟩) = ⊥ := by
  refine NormalizedCompleteValuedLattice.eq_bot_of_nonpos_valuation (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := tail_bound_of_integral_comparison h ρ e (‖e‖ ^ 2 / 2 - Real.log ε)
  rw [neg_sub, ← Real.exp_add, add_sub_cancel, Real.exp_log hε] at h1
  have := (ContinuousValuedLattice.valuation_mono_of_order (iInf_le (fun b => W.read Unit (ρ.selectedGradedLayers e b ⟨0, 0⟩))
    (‖e‖ ^ 2 / 2 - Real.log ε))).trans_eq (read_layer_val_eq_tail_envelope W e _)
  linarith

omit h in
private theorem integrable_pos_mul_exp_decay (C : ℝ) :
    IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((Real.GammaIntegral_convergent two_pos).const_mul C)
    (fun a _ => ?_) measurableSet_Ioi
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  ring

private theorem integrable_pos_mul_tail_envelope (e : E) : IntegrableOn (fun a => a * tailEnvelope ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrable_pos_mul_exp_decay (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (antitone_tail_envelope h ρ e).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have ha' : 0 ≤ a := le_of_lt ha
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha' (tail_envelope_nonneg ρ e a))]
  exact mul_le_mul_of_nonneg_left (tail_bound_of_integral_comparison h ρ e a) ha'

private theorem integrable_neg_mul_one_sub_tail (e : E) : IntegrableOn (fun a => a * (1 - tailEnvelope ρ e a)) (Iio 0) := by
  refine Integrable.mono' (IntegrableOn.comp_neg_Iio (c := 0)
    (by simpa using integrable_pos_mul_exp_decay (Real.exp (‖e‖ ^ 2 / 2))))
    (measurable_id.mul (measurable_const.sub (antitone_tail_envelope h ρ e).measurable)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with a ha
  have ha' : a ≤ 0 := le_of_lt ha
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha'
    (sub_nonneg.2 (tail_envelope_le_one h ρ e a))), neg_neg, ← neg_mul]
  exact mul_le_mul_of_nonneg_left (one_sub_tail_le_exp h ρ e a) (neg_nonneg.2 ha')

theorem is_filtration_of_projector_weights (e : E) : IsValuedFiltration fun b => W.read Unit (ρ.selectedGradedLayers e b ⟨0, 0⟩) := by
  exact ⟨antitone_read_directional_layer W e, read_layer_eq_iInf_below h W e, iSup_read_directional_layer h W e, iInf_read_directional_layer h W e,
    by simp only [read_layer_val_eq_tail_envelope W]; exact integrable_pos_mul_tail_envelope h e,
    by simp only [read_layer_val_eq_tail_envelope W, normalized_read_total_val_eq_one h W]; exact integrable_neg_mul_one_sub_tail h e⟩

def exists_level_extension_gadget (e : E) : ValuedFiltration (W.N.Sub Unit) := ValuedFiltration.ofSubspaceFamily _ (is_filtration_of_projector_weights h W e)

theorem spectral_filtration_step_eq_read (e : E) (b : ℝ) : (exists_level_extension_gadget h W e).step b = W.read Unit (ρ.selectedGradedLayers e b ⟨0, 0⟩) := rfl

theorem layer_measure_Ici_eq_tail (e : E) (b : ℝ) : (exists_level_extension_gadget h W e).slopeMeasure.real (Ici b) = tailEnvelope ρ e b :=
  (ValuedFiltration.slope_measure_real_Ici _ b).trans (read_layer_val_eq_tail_envelope W e b)

instance (e : E) : IsProbabilityMeasure (exists_level_extension_gadget h W e).slopeMeasure :=
  isProbabilityMeasure_iff_real.2 (by rw [ValuedFiltration.slope_measure_real_univ, normalized_read_total_val_eq_one h])

instance (ξ η : E) : IsProbabilityMeasure (ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W ξ) (exists_level_extension_gadget h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [ValuedFiltration.joint_slope_measure_real_univ, normalized_read_total_val_eq_one h])

end Shukta.TensorValuations.GaussianSpectralMeasures
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.GaussianSpectralMeasures


def divisorPairWeight (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def prefixAggregate (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => divisorPairWeight (φ b) b x

section prefixAggregate
variable {φ : ℝ → ℝ}

private theorem divisor_pair_weight_eq_indicator (c b : ℝ) :
    divisorPairWeight c b = (Ici b).indicator fun _ => ENNReal.ofReal (Real.exp c) := by
  ext x; simp [divisorPairWeight, indicator_apply]

theorem measurable_divisor_pair_weight (c b : ℝ) : Measurable (divisorPairWeight c b) := by
  rw [divisor_pair_weight_eq_indicator]; exact measurable_const.indicator measurableSet_Ici

theorem lintegral_step_weight_eq_tail (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, divisorPairWeight c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [divisor_pair_weight_eq_indicator, lintegral_indicator_const measurableSet_Ici]

theorem prefix_aggregate_insert (b : ℝ) (B : Finset ℝ) (x : ℝ) :
    prefixAggregate φ (insert b B) x = divisorPairWeight (φ b) b x ⊔ prefixAggregate φ B x :=
  Finset.sup_insert

theorem measurable_evaluation_profile (B : Finset ℝ) : Measurable (prefixAggregate φ B) :=
  Monotone.measurable fun _ _ h => Finset.sup_mono_fun fun b _ => by
    unfold divisorPairWeight; split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; linarith)

theorem prefix_join_pt_le_of_forall (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) :
    prefixAggregate φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold divisorPairWeight; split_ifs with hb
    exacts [ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)), zero_le]

theorem step_inf_prefix_eq_last_weight (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) (x : ℝ) :
    divisorPairWeight (φ b) b x ⊓ prefixAggregate φ B x = divisorPairWeight (φ b') b x := by
  unfold divisorPairWeight; split_ifs with hx
  · have hs : prefixAggregate φ B x = ENNReal.ofReal (Real.exp (φ b')) := le_antisymm
      (Finset.sup_le fun c hc => by
        rw [divisorPairWeight, if_pos ((last c hc).trans (hb.trans hx))]; gcongr; exact hφ (last c hc))
      ((if_pos (hb.trans hx)).symm.trans_le (Finset.le_sup (f := fun c => divisorPairWeight (φ c) c x) hb'))
    rw [hs, inf_eq_right]; gcongr; exact hφ hb
  · exact inf_le_left.antisymm zero_le

/-- Integrating the exponential of a continuous function is bounded by the supremum of integrals of its finite rational prefix approximants. -/
theorem lintegral_exp_le_sup_rational_prefix (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤
      ⨆ t : Finset ℚ, ∫⁻ x, prefixAggregate φ (t.image (↑)) x ∂μ := by
  calc _ ≤ ∫⁻ x, ⨆ t : Finset ℚ, prefixAggregate φ (t.image (↑)) x ∂μ := lintegral_mono fun x => by
        obtain ⟨u, -, hu, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
        exact le_of_tendsto'
          (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hφ)).tendsto x).comp lim)
          fun n => le_iSup_of_le {u n} (by simp [prefixAggregate, divisorPairWeight, (hu n).le])
    _ = _ := lintegral_iSup_directed_of_measurable (fun _ => measurable_evaluation_profile _)
        (Monotone.directed_le fun _ _ h _ => Finset.sup_mono (Finset.image_subset_image h))

end prefixAggregate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : TaggedMatrixValue E E}

/-- This joins the finitely many weighted directional layers with the base constraint. -/
def finiteLayerJoin (ρ : MatrixValueRealization r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.selectedGradedLayers e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem finite_layer_join_insert (ρ : MatrixValueRealization r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    finiteLayerJoin ρ e φ (insert b B) = ρ.selectedGradedLayers e b ⟨0, φ b⟩ ⊔ finiteLayerJoin ρ e φ B := by
  simp [finiteLayerJoin, sup_assoc]

theorem base_le_finite_layer_join (ρ : MatrixValueRealization r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) :
    ρ.K ⟨0, 0⟩ ≤ finiteLayerJoin ρ e φ B :=
  le_sup_right

theorem layer_le_finite_join_of_mem (ρ : MatrixValueRealization r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.selectedGradedLayers e b ⟨0, φ b⟩ ≤ finiteLayerJoin ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.selectedGradedLayers e b ⟨0, φ b⟩) hb)

variable (h : IsGaussianMatrixValue r) {ρ : MatrixValueRealization r} (W : HasCompatibleProfile ρ) {φ : ℝ → ℝ}
include h

theorem layer_rel_eq_lintegral_step (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, divisorPairWeight c b x ∂(exists_level_extension_gadget h W e).slopeMeasure := by
  rw [lintegral_step_weight_eq_tail, h.directional_layer_rel_height_scale, ← ofReal_tail_envelope_eq_rel h ρ, ← layer_measure_Ici_eq_tail h W,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem layer_inf_finite_join_eq_last_weight (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) :
    ρ.selectedGradedLayers e b ⟨0, φ b⟩ ⊓ finiteLayerJoin ρ e φ B = ρ.selectedGradedLayers e b ⟨0, φ b'⟩ :=
  le_antisymm ((h.layer_inf_generator_le_rebased_layer ρ e b _ _).trans' (inf_le_inf_left _ (sup_le (Finset.sup_le
    fun c hc => (origin_layer_mono_height_threshold ρ e (hφ (last c hc)) le_rfl).trans (origin_layer_le_origin_sup_base ρ e c _))
      le_sup_right)))
    (le_inf (origin_layer_mono_height_threshold ρ e (hφ hb) le_rfl)
      ((origin_layer_mono_height_threshold ρ e le_rfl hb).trans (layer_le_finite_join_of_mem ρ e φ hb')))

/-- The relative rank of a finite join of weighted layers equals the integral of the corresponding prefix aggregate. -/
theorem finite_layer_join_rel_eq_lintegral (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (finiteLayerJoin ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, prefixAggregate φ B x ∂(exists_level_extension_gadget h W e).slopeMeasure := by
  induction B using Finset.induction_on_max with
  | empty => simp [finiteLayerJoin, prefixAggregate, ρ.M.rel_same_eq_zero]
  | insert a s hlt ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [finiteLayerJoin, prefixAggregate, ρ.M.rel_sup_right_eq] using layer_rel_eq_lintegral_step h W e a (φ a)
    have hIndexedEstimate := rel_add_eq_sup_add_inf (base_le_origin_directional_layer ρ e a ⟨0, φ a⟩) (base_le_finite_layer_join ρ e φ s)
    have key := step_inf_prefix_eq_last_weight hφ (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le
    rw [layer_inf_finite_join_eq_last_weight h hφ e (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le,
      ← finite_layer_join_insert, layer_rel_eq_lintegral_step h W, layer_rel_eq_lintegral_step h W, ih] at hIndexedEstimate
    refine (ENNReal.add_left_inj ?_).1 (hIndexedEstimate.trans ?_)
    · rw [← layer_rel_eq_lintegral_step h W]; exact directional_layer_rel_ne_top h ρ e a _
    rw [← lintegral_add_left (measurable_divisor_pair_weight _ _), ← lintegral_add_left (measurable_evaluation_profile _)]
    exact lintegral_congr fun x => by
      rw [prefix_aggregate_insert, ← key]; exact (min_add_max _ _).symm.trans (add_comm _ _)

/-- A subspace approximated by finite directional layer joins has relative rank equal to the integral of the exponential profile. -/
theorem rel_eq_lintegral_of_layer_approx (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit}
    (hK : ρ.K ⟨0, 0⟩ ≤ T) (below : ∀ b, ρ.selectedGradedLayers e b ⟨0, φ b⟩ ≤ T)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (finiteLayerJoin ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(exists_level_extension_gadget h W e).slopeMeasure := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    ((lintegral_exp_le_sup_rational_prefix hφ' _).trans (iSup_le fun t => ?_))
  · obtain ⟨B, hB⟩ := span ε (ENNReal.coe_pos.2 hε)
    rw [add_comm]
    exact (ρ.M.rel_triangle_bound _ _ _).trans (add_le_add hB
      ((finite_layer_join_rel_eq_lintegral h W hφ e B).trans_le (lintegral_mono (prefix_join_pt_le_of_forall hφ B))))
  · rw [← finite_layer_join_rel_eq_lintegral h W hφ]
    exact ρ.M.rel_le_rel_of_left_le (sup_le (Finset.sup_le fun b _ => below b) hK) _

/-- The first exponential moment of the directional law is the exponential of half the squared norm of the direction. -/
theorem lintegral_exp_spectral_measure (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(exists_level_extension_gadget h W e).slopeMeasure =
      ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  simpa [rel_generator_sup_base_eq_gaussian h] using (rel_eq_lintegral_of_layer_approx h W (φ := fun x => 0 + x) (monotone_id.const_add 0)
    (by fun_prop) e le_sup_right (fun b => origin_layer_le_shifted_generator ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.exists_finite_layers_approx_generator ρ e 0 hε
      exact ⟨B, (ρ.M.rel_le_rel_of_left_le (sup_le_sup_left (base_le_finite_layer_join ρ e _ B) _) _).trans
        ((ρ.M.rel_sup_right_eq _ _).trans_le hB)⟩).symm

theorem exists_threshold_origin_rel_le (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.selectedGradedLayers e b ⟨0, c⟩) ≤ ε := by
  obtain ⟨δ, -, hδ, hMeshUpper⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log δ - c - ‖e‖ ^ 2 / 2 := ⟨_, rfl⟩
  refine ⟨b, ((ENNReal.le_sub_of_add_le_right (directional_layer_rel_ne_top h ρ e b c)
    (ρ.M.rel_add (base_le_origin_directional_layer ρ e b _) (origin_layer_le_origin_sup_base ρ e b c)).ge).trans (le_trans ?_ hMeshUpper.le))⟩
  have key : Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) = δ := by
    rw [← Real.exp_add, ← Real.exp_add, hb]; ring_nf; exact Real.exp_log (ENNReal.ofReal_pos.1 hδ)
  rw [rel_generator_sup_base_eq_gaussian h, h.directional_layer_rel_height_scale, ← ofReal_tail_envelope_eq_rel h ρ, ← ENNReal.ofReal_mul (Real.exp_pos c).le,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (tail_envelope_nonneg ρ e b))]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [one_sub_tail_le_exp h ρ e b, Real.exp_pos c])

/-- The relative rank of the join of two tagged generators is the spectral exponential integral of the maximum of their shifted weights. -/
theorem rel_sup_generators_eq_max_integral (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(exists_level_extension_gadget h W ξ).slopeMeasure := by
  rw [← ρ.M.rel_sup_right_eq]
  refine rel_eq_lintegral_of_layer_approx h W (φ := fun x => max (x + β) β')
    (fun a b hab => max_le_max_right β' (add_le_add_left hab β)) (by fun_prop) ξ le_sup_right
    (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (origin_layer_le_origin_sup_base ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (origin_layer_le_shifted_generator ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.exists_finite_layers_approx_generator ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b₀, hb₀⟩ := exists_threshold_origin_rel_le h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b₀ B, ?_⟩
  rw [sup_assoc, ← ENNReal.add_halves ε]
  refine (rel_sup_le_add_rel _ _ _).trans (add_le_add ((ρ.M.rel_le_rel_of_right_ge _ (sup_le
    (Finset.sup_le fun b hb => ?_) (base_le_finite_layer_join ρ ξ _ _))).trans hB)
    ((ρ.M.rel_le_rel_of_right_ge _ ?_).trans hb₀))
  · exact (origin_layer_mono_height_threshold ρ ξ (le_max_of_le_left (add_comm β b).le) le_rfl).trans
      (layer_le_finite_join_of_mem ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_of_mem hb))
  · exact (origin_layer_mono_height_threshold ρ ξ (le_max_right _ _) le_rfl).trans
      (layer_le_finite_join_of_mem ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_self _ _))

end Shukta.TensorValuations.GaussianSpectralMeasures
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.GaussianSpectralMeasures

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : TaggedMatrixValue E E}
  (h : IsGaussianMatrixValue r) {ρ : MatrixValueRealization r} (W : HasCompatibleProfile ρ)
include h

theorem spectral_step_pos_smul (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (exists_level_extension_gadget h W (y • e)).step b = (exists_level_extension_gadget h W e).step (b / y) := by
  rw [spectral_filtration_step_eq_read, spectral_filtration_step_eq_read, ← graded_layer_smul_eq_pow_smul _ e hy (b / y), mul_div_cancel₀ b hy.ne']

/-- Positive rescaling of each direction pushes the joint spectral measure forward by coordinatewise scaling. -/
theorem joint_spectral_measure_pos_smul (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W (s • ξ)) (exists_level_extension_gadget h W (t • η)) =
      (ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W ξ) (exists_level_extension_gadget h W η)).map fun p => (s * p.1, t * p.2) := by
  refine ValuedFiltration.joint_slope_measure_eq_of_rectangle _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    spectral_step_pos_smul h W ξ hs, spectral_step_pos_smul h W η ht, ← ValuedFiltration.joint_slope_real_Ici_prod_Ici]
  congr 1
  ext p
  simp [Prod.le_def, div_le_iff₀' hs, div_le_iff₀' ht]

theorem spectral_measure_pos_smul (e : E) {y : ℝ} (hy : 0 < y) :
    (exists_level_extension_gadget h W (y • e)).slopeMeasure = (exists_level_extension_gadget h W e).slopeMeasure.map (y * ·) := by
  refine ValuedFiltration.slope_measure_eq_of_real_Ici _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, spectral_step_pos_smul h W e hy,
    ← ValuedFiltration.slope_measure_real_Ici]
  congr 1
  ext x
  simp [div_le_iff₀' hy]

theorem spectral_measure_neg_eq_map_neg (e : E) : (exists_level_extension_gadget h W (-e)).slopeMeasure = (exists_level_extension_gadget h W e).slopeMeasure.map fun x => -x := by
  have low : ∀ b, (exists_level_extension_gadget h W e).slopeMeasure.real (Iio b) = 1 - tailEnvelope ρ e b := fun b => by
    rw [ValuedFiltration.slope_measure_real_Iio, normalized_read_total_val_eq_one h, spectral_filtration_step_eq_read, read_layer_val_eq_tail_envelope]
  have pre : ∀ c, (fun x : ℝ => -x) ⁻¹' Ici c = Iic (-c) := fun c => by
    ext x
    simp
  apply measure_real_eq_of_upper_tail_le <;> intro c c' hc <;>
    rw [map_measureReal_apply measurable_neg measurableSet_Ici, pre, layer_measure_Ici_eq_tail]
  · calc tailEnvelope ρ (-e) c' ≤ 1 - tailEnvelope ρ e (-c) := by
          have := opposite_tails_add_le_one h ρ e (neg_lt_neg hc)
          rw [neg_neg] at this
          linarith
      _ = _ := (low _).symm
      _ ≤ _ := measureReal_mono Iio_subset_Iic_self
  · calc _ ≤ (exists_level_extension_gadget h W e).slopeMeasure.real (Iio (-c)) :=
          measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))
      _ ≤ tailEnvelope ρ (-e) c := by
          have := one_le_opposite_tails_add h ρ e (-c)
          rw [neg_neg] at this
          linarith [low (-c)]

/-- The exponential moment at any real argument has the Gaussian value determined by the direction norm. -/
theorem lintegral_exp_mul_spectral_measure (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(exists_level_extension_gadget h W e).slopeMeasure =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ e : E, ∀ t > (0 : ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(exists_level_extension_gadget h W e).slopeMeasure =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := lintegral_exp_spectral_measure h W (t • e)
    rwa [spectral_measure_pos_smul h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul,
      Real.norm_of_nonneg ht.le] at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (-t) (neg_pos.2 ht)
    rw [spectral_measure_neg_eq_map_neg, lintegral_map (by fun_prop) (by fun_prop), norm_neg, neg_mul,
      neg_sq] at this
    simpa using this
  · simp
  · exact pos e t ht

theorem integrable_exp_spectral_measure (e : E) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) (exists_level_extension_gadget h W e).slopeMeasure :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (.of_forall fun _ => (Real.exp_pos _).le)).1 (by simp [lintegral_exp_mul_spectral_measure])

theorem integral_exp_mul_spectral_measure (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(exists_level_extension_gadget h W e).slopeMeasure = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), lintegral_exp_mul_spectral_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The directional spectral measure is the standard Gaussian scaled by the norm of its direction. -/
theorem spectral_measure_eq_scaled_gaussian (e : E) : (exists_level_extension_gadget h W e).slopeMeasure = (gaussianReal 0 1).map (‖e‖ * ·) := by
  have := map_eq_of_mgf_eq_integrable (μ := (exists_level_extension_gadget h W e).slopeMeasure) (μ' := gaussianReal 0 1) (X := id)
    (Y := (‖e‖ * ·)) measurable_id (by fun_prop) (integrable_exp_spectral_measure h W e) (by
      ext t
      simp only [mgf, id, ← mul_assoc, integral_exp_mul_spectral_measure, standard_gaussian_mgf_eq])
  rwa [Measure.map_id] at this

theorem spectral_filtration_mean_zero (e : E) : (exists_level_extension_gadget h W e).slopeMoment = 0 := by
  rw [ValuedFiltration.slopeMoment, spectral_measure_eq_scaled_gaussian, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem spectral_steps_inf_eq_read_inf (ξ η : E) (a b : ℝ) : (exists_level_extension_gadget h W ξ).step a ⊓ (exists_level_extension_gadget h W η).step b =
    W.read Unit (ρ.selectedGradedLayers ξ a ⟨0, 0⟩ ⊓ ρ.selectedGradedLayers η b ⟨0, 0⟩) := by
  rw [spectral_filtration_step_eq_read, spectral_filtration_step_eq_read, read_inf_of_interval W (base_le_origin_directional_layer _ _ _ _) (origin_layer_le_origin_sup_base _ _ _ _)
    (base_le_origin_directional_layer _ _ _ _) (origin_layer_le_origin_sup_base _ _ _ _)]

/-- The spectral measure in the sum direction is the pushforward of the joint measure by addition. -/
theorem spectral_measure_add_eq_map_joint (ξ η : E) :
    (exists_level_extension_gadget h W (ξ + η)).slopeMeasure = (ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W ξ) (exists_level_extension_gadget h W η)).map fun p => p.1 + p.2 :=
  ValuedFiltration.slope_measure_eq_map_add_of_step_bound (fun a b => by
      rw [spectral_steps_inf_eq_read_inf, spectral_filtration_step_eq_read]
      exact (W.read Unit).monotone (h.directional_layer_inf_le_add ρ ξ η 0 a b))
    (by simp [spectral_filtration_mean_zero])

/-- At positive arguments, the joint moment generating function is the exponential of half the squared norm of the corresponding linear combination. -/
theorem joint_spectral_mgf_eq_gaussian (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    bivariateMgf (ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W ξ) (exists_level_extension_gadget h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := integral_exp_mul_spectral_measure h W (s • ξ + t • η) 1
  rw [spectral_measure_add_eq_map_joint, joint_spectral_measure_pos_smul h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa [bivariateMgf] using this

theorem finite_bivariate_mgf_spectral_measure (ξ η : E) : HasFiniteBivariateMgf (ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W ξ) (exists_level_extension_gadget h W η)) := by
  refine hasFiniteBivariateMgf_of_marginals (fun s => ?_) (fun t => ?_)
  · have := integrable_exp_spectral_measure h W ξ s
    rwa [← ValuedFiltration.joint_slope_fst_map_eq_slope_measure _ (exists_level_extension_gadget h W η), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this
  · have := integrable_exp_spectral_measure h W η t
    rwa [← ValuedFiltration.joint_slope_snd_map_eq_slope_measure (exists_level_extension_gadget h W ξ), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this

/-- The joint directional law is bivariate Gaussian with the specified covariance factorization. -/
theorem joint_spectral_measure_eq_gaussian (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : ValuedFiltration.jointSlopeMeasure (exists_level_extension_gadget h W ξ) (exists_level_extension_gadget h W η) = bivariateGaussianLaw p q s := by
  refine measure_prod_eq_of_bivariateMgf_pos (finite_bivariate_mgf_spectral_measure h W ξ η) (hasFiniteBivariateMgf_gaussianLaw p q s) fun a ha b hb => ?_
  rw [joint_spectral_mgf_eq_gaussian h W ξ η ha hb, bivariateMgf_gaussianLaw_eq, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  linear_combination (-a ^ 2) * hp - 2 * a * b * hq - b ^ 2 * hs

end Shukta.TensorValuations.GaussianSpectralMeasures
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- This is the standard Gaussian expectation of the exponential of the maximum of an affine term and a constant. -/
def gaussianExpMaxMoment (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

/-- This is the probability that a scaled standard real Gaussian reaches the given threshold. -/
def scaledGaussianTail (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace IsGaussianMatrixValue
variable {r : TaggedMatrixValue E E} (h : IsGaussianMatrixValue r) (ρ : MatrixValueRealization r)
include h

theorem directional_rel_eq_gaussian_tail (e : E) (b : ℝ) :
    ρ.M.rel (ρ.selectedGradedLayers e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (scaledGaussianTail ‖e‖ b) := by
  obtain ⟨W⟩ := GaussianSpectralMeasures.nonempty_normalized_rank_interval h ρ
  rw [← GaussianSpectralMeasures.ofReal_tail_envelope_eq_rel h ρ, ← GaussianSpectralMeasures.layer_measure_Ici_eq_tail h W,
    GaussianSpectralMeasures.spectral_measure_eq_scaled_gaussian h W, scaledGaussianTail, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Ici]
  rfl

/-- The relative rank of intersecting directional layers equals the bivariate Gaussian upper-tail probability. -/
theorem directional_inf_rel_eq_gaussian_tail (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.selectedGradedLayers ξ a ⟨0, 0⟩ ⊓ ρ.selectedGradedLayers η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (bivariateGaussianTailProb p q s a b) := by
  obtain ⟨W⟩ := GaussianSpectralMeasures.nonempty_normalized_rank_interval h ρ
  have hξ := GaussianSpectralMeasures.base_le_origin_directional_layer ρ ξ a ⟨0, 0⟩
  have hη := GaussianSpectralMeasures.base_le_origin_directional_layer ρ η b ⟨0, 0⟩
  have hfin := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨GaussianSpectralMeasures.directional_layer_rel_ne_top h ρ ξ a 0,
    GaussianSpectralMeasures.directional_layer_rel_ne_top h ρ η b 0⟩) (GaussianSpectralMeasures.rel_add_eq_sup_add_inf hξ hη ▸ le_add_self)
  rw [← ENNReal.ofReal_toReal hfin, ← GaussianSpectralMeasures.read_subspace_val_eq_rel_lower W (le_inf hξ hη)
    (inf_le_left.trans (GaussianSpectralMeasures.origin_layer_le_origin_sup_base ρ ξ a 0)),
    ← GaussianSpectralMeasures.spectral_steps_inf_eq_read_inf h W, ← ValuedFiltration.joint_slope_real_Ici_prod_Ici,
    GaussianSpectralMeasures.joint_spectral_measure_eq_gaussian h W ξ η hp hq hs,
    bivariateGaussianLaw, bivariateGaussianTailProb, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem ones_value_two_columns_eq_gaussian (ξ : E) (β β' : ℝ) :
    r.sumRowMatrix (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) =
      gaussianExpMaxMoment ‖ξ‖ β β' := by
  obtain ⟨ρ'⟩ := OrderedMatrixValue.nonempty_matrix_value_realization r
  obtain ⟨W⟩ := GaussianSpectralMeasures.nonempty_normalized_rank_interval h ρ'
  have key := ρ'.rel_high_low_eq_ones_value (fun o : Bool => if o then (⟨ξ, β⟩ : Tag E) else ⟨0, β'⟩)
    (fun _ : Unit => (⟨0, 0⟩ : Tag E))
  simp only [MatrixValueRealization.high, MatrixValueRealization.low, Fintype.univ_bool, univ_unique, sup_insert, sup_singleton,
    inf_singleton, Function.comp_apply, ite_true, Bool.false_eq_true, ite_false,
    GaussianSpectralMeasures.rel_sup_generators_eq_max_integral h W, GaussianSpectralMeasures.spectral_measure_eq_scaled_gaussian h W] at key
  rw [lintegral_map (by fun_prop) (by fun_prop)] at key
  rw [gaussianExpMaxMoment, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), key, ENNReal.toReal_ofReal (by unfold OrderedMatrixValue.sumRowMatrix; positivity)]

theorem ones_value_two_rows_eq_gaussian (ζ : E) (β β' : ℝ) :
    r.sumRowMatrix (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) =
      gaussianExpMaxMoment ‖ζ‖ β β' := by
  rw [← h.transpose_of_mirror.ones_value_two_columns_eq_gaussian ζ β β', OrderedMatrixValue.sumRowMatrix, OrderedMatrixValue.sumRowMatrix]
  erw [OrderedMatrixValue.transpose_mirror_matrix_value]
  congr 2 <;> funext o <;> first | rfl | (cases o <;> simp [Tag.negateInput])

end IsGaussianMatrixValue
end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.GaussianRayComparison

variable {C R J : Type}

/-- This evaluates a tagged ray index at its nonnegative parameter while preserving its height. -/
def rayTagOrderHom (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem ray_tag_order_hom_apply (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) :
    rayTagOrderHom p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

theorem pull_ray_cut_eq {r : TaggedMatrixValue C R} (ρ : MatrixValueRealization r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J)
    (c b : ℝ) :
    (ρ.pull (rayTagOrderHom pc) (rayTagOrderHom pr)).restrictToDigitInterval ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.restrictToDigitInterval ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  refine ((ρ.pull _ _).isGLB_digit_interval _ _ c b).unique ?_
  convert ρ.isGLB_digit_interval ⟨pr j₀ 0, 0⟩ (pc j) c b using 1
  refine Eq.to_iff (congrArg (IsGLB · _) (Set.ext fun A => exists_congr fun y =>
    and_congr_right fun hy => ?_))
  simp [MatrixValueRealization.pull, ray_tag_order_hom_apply, Real.coe_toNNReal y hy]
  exact Iff.rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- This sends a ray label and a real parameter to the corresponding scalar multiple of its direction vector. -/
def gaussianDirectionRay (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure FiltrationSplitting (r : TaggedMatrixValue C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : TaggedMatrixValue E E)
    (ξ : J → E) :
    Prop where
  gaussian_model_value : IsGaussianMatrixValue r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (rayTagOrderHom pr ∘ b) (rayTagOrderHom pc ∘ a) m =
      r'.N (rayTagOrderHom (gaussianDirectionRay ξ) ∘ b) (rayTagOrderHom (gaussianDirectionRay ξ) ∘ a) m

variable {r : TaggedMatrixValue C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : TaggedMatrixValue E E} {ξ : J → E}

/-- The corresponding subspaces are related after restricting the two realizations to the designated labels. -/
def HasRealizationCorrespondence (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  MatrixValueRealization.ClosedCorrespondence (ρ.pull (rayTagOrderHom pc) (rayTagOrderHom pr)) (ρ'.pull (rayTagOrderHom (gaussianDirectionRay ξ)) (rayTagOrderHom (gaussianDirectionRay ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace FiltrationSplitting
variable (h : FiltrationSplitting r pc pr c₀ r₀ r' ξ)
include h

theorem gaussian_scalar_value_eq (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.trivialObject ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal (h.agree (fun _ : Unit => ⟨(j', ⟨y', hy'⟩), d⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩) 1)).trans
    (h.gaussian_model_value.gaussian_scalar_value_eq (y • ξ j) (y' • ξ j') c d)

theorem ones_value_two_columns_eq_gaussian (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.sumRowMatrix (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      gaussianExpMaxMoment ‖y • ξ j‖ β β' := by
  have e := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, ray_tag_order_hom_apply, gaussianDirectionRay, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.gaussian_model_value.ones_value_two_columns_eq_gaussian (y • ξ j) β β')

theorem ones_value_two_rows_eq_gaussian (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.sumRowMatrix (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      gaussianExpMaxMoment ‖y • ξ j‖ β β' := by
  have e := h.agree (fun o : Bool => if o then ⟨(j, ⟨y, hy⟩), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite, ray_tag_order_hom_apply, gaussianDirectionRay, NNReal.coe_mk, NNReal.coe_zero,
    zero_smul, h.hc, h.hr] at e
  exact (congrArg NNReal.toReal e).trans (h.gaussian_model_value.ones_value_two_rows_eq_gaussian (y • ξ j) β β')

variable (j₀ : J) (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization r')

theorem isometric_pair_rel_eq {j₀ : J} {ρ : MatrixValueRealization r} {ρ' : MatrixValueRealization r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' A A') (hB : HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' B B') :
    ρ.M.rel A B = ρ'.M.rel A' B' := by
  simpa [MatrixValueRealization.pull] using (MatrixValueRealization.ClosedCorrespondence.isometric_pair_rel_eq (c := 1)
    (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB).symm

private theorem correspondence_ray_high_inf_low {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0))
    (b : κ → Tag (J × ℝ≥0)) :
    HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' (ρ.high (rayTagOrderHom pc ∘ a) ⊓ ρ.low (rayTagOrderHom pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (rayTagOrderHom (gaussianDirectionRay ξ) ∘ a) ⊓ ρ'.low (rayTagOrderHom (gaussianDirectionRay ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  rw [show ρ.K ⟨r₀, 0⟩ = (ρ.pull (rayTagOrderHom pc) (rayTagOrderHom pr)).low fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [RelativeRankRealizations.low_unit_eq_constraint, MatrixValueRealization.pull, ray_tag_order_hom_apply, h.hr],
    show ρ'.K ⟨0, 0⟩ = (ρ'.pull (rayTagOrderHom (gaussianDirectionRay ξ)) (rayTagOrderHom (gaussianDirectionRay ξ))).low
      fun _ : Unit => ⟨(j₀, 0), 0⟩ by
      simp [RelativeRankRealizations.low_unit_eq_constraint, MatrixValueRealization.pull, ray_tag_order_hom_apply, gaussianDirectionRay]]
  exact GaussianLatticeCalculus.closed_correspondence_high_inf_low _ _ _ a b

theorem correspondence_base_constraint : HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [MatrixValueRealization.high, MatrixValueRealization.low] using
    h.correspondence_ray_high_inf_low j₀ ρ ρ' Empty.elim Empty.elim

theorem correspondence_ray_generator_sup_base (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.correspondence_ray_high_inf_low j₀ ρ ρ' (fun _ : Unit => ⟨(j, ⟨y, hy⟩), c⟩)
    Empty.elim
  simp [MatrixValueRealization.high, MatrixValueRealization.low] at e
  exact e

theorem correspondence_origin_inf_ray_constraint (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  have e := h.correspondence_ray_high_inf_low j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩)
    (fun _ : Unit => ⟨(j, ⟨y, hy⟩), d⟩)
  simp [MatrixValueRealization.high, MatrixValueRealization.low] at e
  nth_rw 1 [← h.hc j, ← zero_smul ℝ (ξ j)]
  exact e

theorem correspondence_ray_cut (j : J) (c b : ℝ) :
    HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b) (ρ'.selectedGradedLayers (ξ j) b ⟨0, c⟩) := by
  have e := MatrixValueRealization.closed_correspondence_digit_interval (ρ.pull (rayTagOrderHom pc) (rayTagOrderHom pr))
    (ρ'.pull (rayTagOrderHom (gaussianDirectionRay ξ)) (rayTagOrderHom (gaussianDirectionRay ξ))) ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal))
    c b
  rw [pull_ray_cut_eq, pull_ray_cut_eq, h.hr] at e
  have hPairingEstimate : upperRayWithBot 0 (ξ j) = gaussianDirectionRay ξ j := funext fun y => zero_add _
  simpa [HasRealizationCorrespondence, gaussianDirectionRay, MatrixValueRealization.selectedGradedLayers, hPairingEstimate] using e

theorem correspondence_finset_sup_with_base {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    HasRealizationCorrespondence pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa using h.correspondence_base_constraint j₀ ρ ρ'
  | cons b B _ ih =>
    simp only [Finset.sup_cons, sup_assoc]
    exact MatrixValueRealization.ClosedCorrespondence.sup (hA b) ih

/-- The relative rank of a ray cut equals the Gaussian tail probability multiplied by the exponential of the height. -/
theorem ray_cut_rel_eq_gaussian_tail (j : J) (c b : ℝ) : ρ.M.rel (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * scaledGaussianTail ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_matrix_value_realization
  rw [h.isometric_pair_rel_eq (h.correspondence_ray_cut j ρ ρ' j c b) (h.correspondence_base_constraint j ρ ρ'), h.gaussian_model_value.directional_layer_rel_height_scale,
    h.gaussian_model_value.directional_rel_eq_gaussian_tail, ENNReal.ofReal_mul (Real.exp_pos c).le]

/-- The relative rank of two intersecting ray cuts equals the joint Gaussian tail determined by their covariance data. -/
theorem ray_cut_inf_rel_eq_gaussian_tail (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2)
    (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariateGaussianTailProb p q s a b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_matrix_value_realization
  exact (h.isometric_pair_rel_eq (MatrixValueRealization.ClosedCorrespondence.inf (h.correspondence_ray_cut j ρ ρ' j 0 a) (h.correspondence_ray_cut j ρ ρ' j' 0 b))
    (h.correspondence_base_constraint j ρ ρ')).trans (h.gaussian_model_value.directional_inf_rel_eq_gaussian_tail ρ' _ _ hp hq hs a b)

/-- Finite joins of ray cuts with adjusted heights approximate each generator at positive ray parameter. -/
theorem exists_finite_ray_cuts_approx (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨ρ'⟩ := r'.nonempty_matrix_value_realization
  obtain ⟨B, hB⟩ := h.gaussian_model_value.exists_finite_layers_approx_generator ρ' (y • ξ j) c hε
  have e : ((fun b => ρ'.selectedGradedLayers (ξ j) b ⟨0, c + y * b⟩) ∘ (· / y)) =
      fun b => ρ'.selectedGradedLayers (y • ξ j) b ⟨0, c + b⟩ := funext fun b => by
    rw [Function.comp_apply, mul_div_cancel₀ b hy.ne', ← GaussianSpectralMeasures.graded_layer_smul_eq_pow_smul ρ' (ξ j) hy,
      mul_div_cancel₀ b hy.ne']
  refine ⟨B.image (· / y), (ρ.M.rel_le_rel_of_left_le le_sup_left _).trans ((h.isometric_pair_rel_eq
    (h.correspondence_ray_generator_sup_base j ρ ρ' j hy.le c) (h.correspondence_finset_sup_with_base j ρ ρ' (B.image (· / y))
    fun b => h.correspondence_ray_cut j ρ ρ' j (c + y * b) b)).le.trans ?_)⟩
  rw [Finset.sup_image, e]
  exact (GaussianSpectralMeasures.rel_sup_le_add_rel _ _ _).trans
    (by rwa [ρ'.M.rel_eq_zero_of_le le_sup_right, add_zero])

/-- The relative rank from the constrained origin generator to the ray cut tends to zero under a strict slope separation. -/
theorem ray_constraint_rel_cut_tendsto (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.IsReductionCompatible atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.nonempty_matrix_value_realization
  refine .relTendsto_of_le_tendsto_zero (h.gaussian_model_value.constrained_generator_rel_layer_tendsto ρ' (ξ j) c hb) ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  exact (h.isometric_pair_rel_eq (h.correspondence_origin_inf_ray_constraint j ρ ρ' j hy c _) (h.correspondence_ray_cut j ρ ρ' j c b)).le.trans
    ((GaussianSpectralMeasures.rel_sup_le_add_rel _ _ _).trans
      (by rw [ρ'.M.rel_eq_zero_of_le (GaussianSpectralMeasures.base_le_origin_directional_layer ρ' _ _ _), add_zero]))

end FiltrationSplitting
end Shukta.TensorValuations.GaussianRayComparison
end
end
end

section
@[expose] public section

open Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.GaussianRayComparison
open ProbabilityTheory MeasureTheory

section lattice
variable {L : Type*} [Lattice L] [IsModularLattice L] {U V K T : L}

theorem sup_inf_assoc_lattice_bound : (U ⊔ K ⊓ T) ⊓ T ≤ U ⊓ T ⊔ K := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
  exact sup_le (le_sup_of_le_right inf_le_left) le_sup_left

theorem inf_sup_le_of_constraint_inf_le (h : K ⊓ (U ⊔ V) ≤ T) : (U ⊔ K) ⊓ (V ⊓ T ⊔ K) ≤ U ⊓ T ⊔ K := by
  rw [inf_comm, sup_comm (V ⊓ T), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_sup_right (le_trans ?_ (sup_le_sup_left (inf_le_left (b := U ⊔ V)) _))
  calc V ⊓ T ⊓ (U ⊔ K) ≤ (U ⊔ K) ⊓ (U ⊔ V) ⊓ T :=
        le_inf (le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans le_sup_right)))
          (inf_le_left.trans inf_le_right)
    _ = U ⊓ T ⊔ K ⊓ (U ⊔ V) := by
        rw [sup_inf_assoc_of_le _ le_sup_left, sup_comm U]
        exact (sup_inf_assoc_of_le _ h).trans (sup_comm _ _)
end lattice

section len
variable (M : RelativeRankSubspaceSystem.{0} ℚ) {X Y K T : M.toSubspaceSystem.Sub Unit}

theorem rel_interval_le_of_real_bounds (hK : K ≤ X) (hX : X ≤ Y) {s t : ℝ} (hY : M.rel Y K ≤ ENNReal.ofReal s)
    (ht : 0 ≤ t) (hX' : M.rel X K = ENNReal.ofReal t) :
    M.rel Y X ≤ ENNReal.ofReal (s - t) := by
  have e := M.rel_add hK hX
  rw [hX'] at e
  rw [ENNReal.ofReal_sub _ ht]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (by rwa [← e])

theorem rel_eq_rel_add_inf_of_base_le (h : K ⊓ X ≤ T) : M.rel X K = M.rel X T + M.rel (X ⊓ T) K := by
  rw [← M.rel_eq_rel_inf_right X K, M.rel_add (le_inf inf_le_left ((inf_comm X K).trans_le h)) inf_le_left,
    M.rel_eq_rel_inf_right, M.rel_eq_of_inf_eq (by simp [inf_left_comm, inf_comm] : X ⊓ T ⊓ (X ⊓ K) = X ⊓ T ⊓ K)]
end len


theorem scalar_value_shift_eq_exp_mul {C R : Type} {r : TaggedMatrixValue C R} (hs : r.IsScalarShiftCompat) (τ : R) (u : C) (c d : ℝ) :
    r.trivialObject ⟨τ, d⟩ ⟨u, c⟩ = Real.exp (c - d) * r.trivialObject ⟨τ, 0⟩ ⟨u, 0⟩ := by
  have e : ∀ {D : Type} (w : D) (x : ℝ),
      (fun _ : Unit => (⟨w, x⟩ : Tag D)) = Tag.up x ∘ fun _ => ⟨w, 0⟩ :=
    fun _ x => funext fun _ => Tag.ext rfl (zero_add x).symm
  simp only [OrderedMatrixValue.trivialObject]
  rw [e u c, hs.col, e τ d, hs.row, sub_eq_add_neg, Real.exp_add]
  ring

/-- An exponentially decaying scalar matrix value makes the relative rank between the corresponding moving generator and constraint tend to zero. -/
theorem rel_tendsto_zero_of_scalar_decay {C R : Type} {r : TaggedMatrixValue C R} (ρ : MatrixValueRealization r) {u : ℝ → Tag C}
    {τ : ℝ → Tag R} {c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y ≥ (0 : ℝ), r.trivialObject (τ y) (u y) ≤ Real.exp (c - y * δ)) :
    ρ.M.IsReductionCompatible atTop (fun y => ρ.U (u y)) fun y => ρ.K (τ y) := by
  have hf : Tendsto (fun y : ℝ => c - y * δ) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left _ c
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ))
  refine RelativeRankSubspaceSystem.IsReductionCompatible.relTendsto_of_le_tendsto_zero (f := fun y => ENNReal.ofReal (Real.exp (c - y * δ))) ?_ ?_
  · simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hf)
  · filter_upwards [eventually_ge_atTop 0] with y hy
    exact (ρ.rel_generator_constraint_eq_scalar _ _).trans_le (ENNReal.ofReal_le_ofReal (h y hy))

theorem scaled_gaussian_tail_nonneg (σ b : ℝ) : 0 ≤ scaledGaussianTail σ b :=
  measureReal_nonneg

theorem scaled_gaussian_tail_right_continuous {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (scaledGaussianTail σ) (𝓝[>] b) (𝓝 (scaledGaussianTail σ b)) := by
  have hc : scaledGaussianTail σ = fun x => 1 - cdf (gaussianReal 0 1) (x / σ) := by
    ext x
    have hs : {z : ℝ | x ≤ σ * z} = (Iio (x / σ))ᶜ := by
      ext z; simp [div_le_iff₀ hσ, mul_comm]
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    rw [scaledGaussianTail, hs, probReal_compl_eq_one_sub measurableSet_Iio, cdf_eq_real,
      measureReal_congr Iio_ae_eq_Iic]
  have := ((cdf (gaussianReal 0 1)).right_continuous (b / σ)).comp (x := b) (s := Ioi b)
    (continuous_id.div_const σ).continuousWithinAt
    fun x (hx : b < x) => div_le_div_of_nonneg_right hx.le hσ.le
  rw [hc]
  exact tendsto_const_nhds.sub this.tendsto

end Shukta.TensorValuations.GaussianRayComparison
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

/-- The tagged matrix values along the given rays are realized by a Gaussian matrix value with the specified Gram matrix. -/
def HasGaussianRayModel (r : TaggedMatrixValue C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q))
    (r' : TaggedMatrixValue (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    IsGaussianMatrixValue r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ)
      (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
        (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩)
        (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

/-- A dominated source label satisfies an exponential decay bound along the row ray and carries at least the Gaussian tail mass. -/
structure IsGaussianSourceCut (r : TaggedMatrixValue C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.IsColumnLabelDominated u c₀
  kill : ∀ y ≥ (0 : ℝ), r.trivialObject ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : scaledGaussianTail σ b ≤ r.trivialObject ⟨pr 0, 0⟩ ⟨u, 0⟩

/-- A dominated target label satisfies an exponential growth bound along the column ray and carries at least the complementary Gaussian tail mass. -/
structure IsGaussianTargetCut (r : TaggedMatrixValue C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.IsRowLabelDominated τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.trivialObject ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - scaledGaussianTail σ b ≤ r.trivialObject ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace HasGaussianRayModel
variable {r : TaggedMatrixValue C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : HasGaussianRayModel r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : MatrixValueRealization r)
include h hc hr

private theorem exists_common_filtration_splitting : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : TaggedMatrixValue _ _),
    GaussianRayComparison.FiltrationSplitting r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
      (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧ ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h
  have hn : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← hG, real_inner_self_eq_norm_sq]
  refine ⟨q, ξ, r', ⟨hf, hc, hr, fun b a m => hN (fun k => ((b k).c.1, (b k).c.2, (b k).h))
    (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩, hG, hn, fun j => ?_⟩
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

theorem gaussian_scalar_value_eq (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.trivialObject ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := exists_common_filtration_splitting h hc hr
  rw [← hr j, hC.gaussian_scalar_value_eq j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem ray_cut_rel_eq_gaussian_tail (j : J) (c b : ℝ) : ρ.M.rel (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * scaledGaussianTail √(G j j) b) := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_common_filtration_splitting h hc hr
  rw [hC.ray_cut_rel_eq_gaussian_tail, hs]

theorem ray_cut_inf_rel_eq_gaussian_tail (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
    (hs : q ^ 2 + s ^ 2 = G j' j') (a b : ℝ) :
    ρ.M.rel (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariateGaussianTailProb p q s a b) := by
  obtain ⟨n, ξ, r', hC, hG, hn, -⟩ := exists_common_filtration_splitting h hc hr
  exact hC.ray_cut_inf_rel_eq_gaussian_tail ρ j j' (by rw [hn, hp]) (by rw [hG, hq]) (by rw [hn, hs]) a b

theorem ones_value_two_columns_eq_gaussian (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.sumRowMatrix (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      gaussianExpMaxMoment (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_common_filtration_splitting h hc hr
  rw [hC.ones_value_two_columns_eq_gaussian j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem ones_value_two_rows_eq_gaussian (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.sumRowMatrix (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      gaussianExpMaxMoment (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_common_filtration_splitting h hc hr
  rw [hC.ones_value_two_rows_eq_gaussian j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem gaussian_row_ray_scalar_value (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.trivialObject ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := exists_common_filtration_splitting h hc hr
  rw [← hc j, hC.gaussian_scalar_value_eq j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem exists_finite_ray_cuts_approx (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨q, ξ, r', hC, -⟩ := exists_common_filtration_splitting h hc hr
  exact hC.exists_finite_ray_cuts_approx ρ j hy c hε

omit h hc hr in
private theorem base_constraint_le_ray_cut (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b :=
  (MatrixValueRealization.isGLB_digit_interval ρ _ _ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

private theorem source_generator_le_ray_cut (hs : r.IsScalarShiftCompat) (j : J) {b : ℝ} {u : C} (below : r.IsColumnLabelDominated u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.trivialObject ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', hC, -⟩ := exists_common_filtration_splitting h hc hr
  refine (MatrixValueRealization.isGLB_digit_interval_of_lt ρ hs _ _ c b).2 ?_
  rintro _ ⟨b'', hStrictThresholdIncrease, rfl⟩
  obtain ⟨b', h1, h2⟩ := exists_between hStrictThresholdIncrease
  have hK : ρ.M.IsReductionCompatible atTop (fun _ : ℝ => ρ.U ⟨u, c⟩) fun y => ρ.K ⟨pr j y, -(y * b')⟩ :=
    GaussianRayComparison.rel_tendsto_zero_of_scalar_decay ρ (c := c) (sub_pos.2 h2) fun y hy => by
      rw [GaussianRayComparison.scalar_value_shift_eq_exp_mul hs]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hU : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y =>
    (MatrixValueRealization.generator_le_sup_low_of_dominated ρ below c fun o : Bool =>
      if o then (⟨r₀, 0⟩ : Tag R) else ⟨pr j y, -(y * b')⟩).trans <| sup_le_sup_left (by
        rw [MatrixValueRealization.low.eq_1]
        exact le_inf (Finset.inf_le (mem_univ true)) (Finset.inf_le (mem_univ false))) _
  exact CompleteRelativeRankSystem.closed_superlevel_of_degree_usc ρ.M (l := atTop) <|
    ((RelativeRankSubspaceSystem.IsReductionCompatible.propagate_equality_of_le (Eventually.of_forall hU)).relTendsto_inf_right hK).trans <|
      (RelativeRankSubspaceSystem.IsReductionCompatible.propagate_equality_of_le (Eventually.of_forall fun _ => GaussianRayComparison.sup_inf_assoc_lattice_bound)).trans
        (hC.ray_constraint_rel_cut_tendsto ρ j c h1)

/-- A source cut certificate identifies the ray cut with the source generator joined with the base. -/
theorem source_cut_generator_sup_base_eq (hs : r.IsScalarShiftCompat) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : IsGaussianSourceCut r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b := by
  have hX : ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ≤ ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b :=
    sup_le (source_generator_le_ray_cut h hc hr ρ hs j hu.below hu.kill c) (base_constraint_le_ray_cut ρ j c b)
  refine le_antisymm hX (CompleteRelativeRankSystem.strict _ ?_)
  have hUniformPointwiseBound : ρ.M.rel (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) ≤
      ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) := by
    refine (ray_cut_rel_eq_gaussian_tail h hc hr ρ j c b).le.trans
      ((?_ : _ ≤ ρ.M.rel (ρ.U ⟨u, c⟩) _).trans (ρ.M.rel_le_of_le_of_ge le_sup_left le_rfl))
    rw [MatrixValueRealization.rel_generator_constraint_eq_scalar, GaussianRayComparison.scalar_value_shift_eq_exp_mul hs, sub_zero, ← hr j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le)
  rw [ρ.M.rel_add le_sup_right hX] at hUniformPointwiseBound
  exact le_zero_iff.1 ((ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((ρ.M.rel_le_of_le_of_ge hX le_rfl).trans (ray_cut_rel_eq_gaussian_tail h hc hr ρ j c b).le))).1 (by rwa [zero_add]))

omit h hr in
private theorem ray_cut_le_target_of_lt (hs : r.IsScalarShiftCompat) (j : J) {b b' : ℝ} (hb : b < b') {τ : R}
    (below : r.IsRowLabelDominated τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.trivialObject ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have h0 : ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa [hc] using (MatrixValueRealization.isGLB_digit_interval ρ ⟨r₀, 0⟩ (pc j) c b').1 ⟨0, le_rfl, rfl⟩
  have hK : ρ.M.IsReductionCompatible atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ :=
    GaussianRayComparison.rel_tendsto_zero_of_scalar_decay ρ (c := c) (sub_pos.2 hb) fun y hy => by
      rw [GaussianRayComparison.scalar_value_shift_eq_exp_mul hs, sub_zero]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hX : ρ.M.IsReductionCompatible atTop (fun _ : ℝ => ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b')
      fun y => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (((RelativeRankSubspaceSystem.IsReductionCompatible.propagate_equality_of_le (Eventually.of_forall fun _ => le_rfl)).relTendsto_inf_right hK).join_closed
    (RelativeRankSubspaceSystem.IsReductionCompatible.propagate_equality_of_le (Eventually.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun y hy => (MatrixValueRealization.isGLB_digit_interval ρ _ _ c b').1 ⟨y, hy, rfl⟩)
    (Eventually.of_forall fun _ => le_rfl)
  have hStructureIdentity : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := by
    intro y
    refine (inf_le_inf_left _ (sup_le ?_ ?_)).trans (MatrixValueRealization.inf_high_le_constraint_of_dominated ρ below 0 fun o : Bool =>
      if o then (⟨c₀, c⟩ : Tag C) else ⟨pc j y, c - y * b'⟩)
    all_goals rw [MatrixValueRealization.high.eq_1]
    exacts [Finset.le_sup_of_le (Finset.mem_univ true) le_rfl,
      Finset.le_sup_of_le (Finset.mem_univ false) le_rfl]
  exact CompleteRelativeRankSystem.closed_superlevel_of_degree_usc ρ.M (l := atTop) <|
    ((RelativeRankSubspaceSystem.IsReductionCompatible.propagate_equality_of_le (Eventually.of_forall fun _ => h0)).relTendsto_inf_right hX).trans
      (RelativeRankSubspaceSystem.IsReductionCompatible.propagate_equality_of_le (Eventually.of_forall fun y => GaussianRayComparison.inf_sup_le_of_constraint_inf_le (hStructureIdentity y)))

/-- A subspace containing the right-hand cuts with no more than the limiting Gaussian mass is approached in relative rank by those cuts. -/
private theorem tendsto_rel_right_ray_cut (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * scaledGaussianTail √(G j j) b)) :
    ρ.M.IsReductionCompatible (𝓝[>] b) (fun _ => Y) fun b' => ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b' := by
  have ht : Tendsto (fun b' => Real.exp c * scaledGaussianTail √(G j j) b - Real.exp c * scaledGaussianTail √(G j j) b')
      (𝓝[>] b) (𝓝 0) := by
    have := (tendsto_const_nhds (x := Real.exp c * scaledGaussianTail √(G j j) b)).sub
      ((GaussianRayComparison.scaled_gaussian_tail_right_continuous (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c))
    rwa [sub_self] at this
  refine RelativeRankSubspaceSystem.IsReductionCompatible.relTendsto_of_le_tendsto_zero (by simpa using ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [self_mem_nhdsWithin] with b' hb'
  exact GaussianRayComparison.rel_interval_le_of_real_bounds ρ.M.toRelativeRankSubspaceSystem (base_constraint_le_ray_cut ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (GaussianRayComparison.scaled_gaussian_tail_nonneg _ _)) (ray_cut_rel_eq_gaussian_tail h hc hr ρ j c b')

/-- A target cut certificate identifies the ray cut with the constrained origin generator joined with the base. -/
theorem target_cut_inf_origin_sup_base_eq (hs : r.IsScalarShiftCompat) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : IsGaussianTargetCut r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) c b := by
  have hab := fun b' (hb' : b < b') => ray_cut_le_target_of_lt hc ρ hs j hb' hτ.below hτ.kill c
  have hcb := fun b' (hb' : b < b') => MatrixValueRealization.restriction_mono_parameters ρ ⟨r₀, 0⟩ (pc j) (c := c) le_rfl hb'.le
  have hStructureIdentity : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
    simpa [MatrixValueRealization.high.eq_1] using
      MatrixValueRealization.inf_high_le_constraint_of_dominated ρ hτ.below 0 fun _ : Unit => (⟨c₀, c⟩ : Tag C)
  have e := GaussianRayComparison.rel_eq_rel_add_inf_of_base_le ρ.M.toRelativeRankSubspaceSystem hStructureIdentity
  have h1 : r.trivialObject ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using gaussian_scalar_value_eq h hc hr j le_rfl c 0
  have h2 : ENNReal.ofReal (Real.exp c * (1 - scaledGaussianTail √(G j j) b)) ≤
      ρ.M.rel (ρ.U ⟨c₀, c⟩) (ρ.K ⟨τ, 0⟩) := by
    rw [MatrixValueRealization.rel_generator_constraint_eq_scalar, GaussianRayComparison.scalar_value_shift_eq_exp_mul hs, sub_zero, ← hc j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le)
  rw [MatrixValueRealization.rel_generator_constraint_eq_scalar, h1] at e
  refine le_antisymm (CompleteRelativeRankSystem.closed_superlevel_of_degree_usc ρ.M ((tendsto_rel_right_ray_cut h hc hr ρ j hj hab ?_).mono
    (Eventually.of_forall fun _ => le_rfl) ?_)) (CompleteRelativeRankSystem.closed_superlevel_of_degree_usc ρ.M
    ((tendsto_rel_right_ray_cut h hc hr ρ j hj hcb (ray_cut_rel_eq_gaussian_tail h hc hr ρ j c b).le).mono
    (Eventually.of_forall fun _ => le_rfl) ?_))
  · refine ((RelativeRankSubspaceSystem.rel_le_add_rel_sup_inf ρ.M.toRelativeRankSubspaceSystem (sup_comm _ _).le le_rfl).trans ?_).trans
      (ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add h2 le_rfl).trans e.ge)
        |>.trans (tsub_le_iff_right.2 ?_))
    · rw [RelativeRankSubspaceSystem.rel_same_eq_zero, zero_add]; exact RelativeRankSubspaceSystem.rel_le_of_le_of_ge _ inf_le_right le_rfl
    · exact (ENNReal.ofReal_add_le).trans_eq' (by congr 1; ring)
  all_goals filter_upwards [self_mem_nhdsWithin] with b' hb'
  exacts [hcb b' hb', hab b' hb']

end HasGaussianRayModel
end Shukta.TensorValuations
end
end
end

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations

/-- This scales a partition filtration at positive parameters and uses the zero filtration at nonpositive parameters. -/
def scaleFiltrationRay (x : IndexedPartitionFiltration BinaryIndex) (y : ℝ) : IndexedPartitionFiltration BinaryIndex := if y ≤ 0 then IndexedPartitionFiltration.inducedConstruction else x.scaleFiltration y

/-- The partition filtration satisfies its validity conditions and is supported on the specified coordinate window. -/
def IsSupportedValidFiltration (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : Prop := x.ShiftedLatticeFiltration ∧ x.IsSupportedFiltration I

/-- This is the square root of the filtration's self-inner product on the specified window. -/
def filtrationWindowNorm (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : ℝ := √(IndexedPartitionFiltration.filtrationInnerProd I x x)

/-- The matrix value satisfies height shifts, finite renaming invariance, and Gaussian ray laws for chains and disjoint sums. -/
structure HasGaussianFiltrationMatrixLaws (r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) : Prop where
  scalar_shift_compat : r.IsScalarShiftCompat
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (ConfigSpace BinaryIndex)), (∀ k, (b k).c.ShiftedLatticeFiltration) → (∀ i, (a i).c.ShiftedLatticeFiltration) →
      IsFiniteRenaming g →
    r.N (Tag.map (IndexedPartitionFiltration.move g) ∘ b) (Tag.map (IndexedPartitionFiltration.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset BinaryIndex) (x : Bool → IndexedPartitionFiltration BinaryIndex), (∀ j, (x j).ShiftedLatticeFiltration) → IndexedPartitionFiltration.IsChainCompatible I (x false)
    (x true) →
    HasGaussianRayModel r (fun j => scaleFiltrationRay (x j)) (fun j => scaleFiltrationRay (x j)) fun j j' => IndexedPartitionFiltration.filtrationInnerProd I (x j) (x j')
  add : ∀ (I I' : Finset BinaryIndex) (x x' : IndexedPartitionFiltration BinaryIndex), IsSupportedValidFiltration I x → IsSupportedValidFiltration I' x' → Disjoint I I' →
    HasGaussianRayModel r (fun j => scaleFiltrationRay (![x, x', x.add x'] j)) (fun j => scaleFiltrationRay (![x, x', x.add x'] j))
      !![IndexedPartitionFiltration.filtrationInnerProd I x x, 0, IndexedPartitionFiltration.filtrationInnerProd I x x;
        0, IndexedPartitionFiltration.filtrationInnerProd I' x' x', IndexedPartitionFiltration.filtrationInnerProd I' x' x';
        IndexedPartitionFiltration.filtrationInnerProd I x x, IndexedPartitionFiltration.filtrationInnerProd I' x' x', IndexedPartitionFiltration.filtrationInnerProd I x x + IndexedPartitionFiltration.filtrationInnerProd I' x' x']

/-- A matrix value extension realizes supported source and target cuts and satisfies the augmented matrix value formulas. -/
structure FiltrationCutExtension (r₀ : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) (I : Finset BinaryIndex) : Type 1 where
  C : Type
  R : Type
  r : TaggedMatrixValue C R
  pc : IndexedPartitionFiltration BinaryIndex → C
  pr : IndexedPartitionFiltration BinaryIndex → R
  sourceCutLabel : IndexedPartitionFiltration BinaryIndex → ℝ → C
  sτ : IndexedPartitionFiltration BinaryIndex → ℝ → R
  scalar_shift_compat : r.IsScalarShiftCompat
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (IndexedPartitionFiltration BinaryIndex)) (a : ι → Tag (IndexedPartitionFiltration BinaryIndex))
    (m : Matrix κ ι ℚ), (∀ k, IsSupportedValidFiltration I (b k).c) → (∀ i, IsSupportedValidFiltration I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, IsSupportedValidFiltration I x → 0 < filtrationWindowNorm I x →
    IsGaussianSourceCut r (pc IndexedPartitionFiltration.inducedConstruction) (fun y => pr (scaleFiltrationRay x y)) (filtrationWindowNorm I x) b (sourceCutLabel x b)
  target : ∀ x b, IsSupportedValidFiltration I x → 0 < filtrationWindowNorm I x →
    IsGaussianTargetCut r (pr IndexedPartitionFiltration.inducedConstruction) (fun y => pc (scaleFiltrationRay x y)) (filtrationWindowNorm I x) b (sτ x b)
  eval_fromCols_one_eq : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ i, a i = pc IndexedPartitionFiltration.inducedConstruction ∨ ∃ x b, IsSupportedValidFiltration I x ∧ 0 < filtrationWindowNorm I x ∧ a i = sourceCutLabel x b) →
    (r.N (fun _ : ρ => ⟨pr IndexedPartitionFiltration.inducedConstruction, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc
      IndexedPartitionFiltration.inducedConstruction, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr IndexedPartitionFiltration.inducedConstruction, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card
        ρ
  eval_from_rows_one_eq : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ k, b k = pr IndexedPartitionFiltration.inducedConstruction ∨ ∃ x β, IsSupportedValidFiltration I x ∧ 0 < filtrationWindowNorm I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr IndexedPartitionFiltration.inducedConstruction, 0⟩) (fun _ : ρ => ⟨pc
      IndexedPartitionFiltration.inducedConstruction, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc IndexedPartitionFiltration.inducedConstruction, 0⟩) v + Fintype.card
        ρ

/-- A product matrix value realizes the two disjoint filtration factors, their tensor products, and the associated cut dominance laws. -/
structure DisjointFiltrationProductModel (r₀ : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) (I I' : Finset BinaryIndex) : Type 1 where
  A : FiltrationCutExtension r₀ I
  B : FiltrationCutExtension r₀ I'
  r : TaggedMatrixValue (A.C × B.C) (A.R × B.R)
  scalar_shift_compat : r.IsScalarShiftCompat
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a
    : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex))
    (a : ι → Tag (IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex)) (m : Matrix κ ι ℚ), (∀ k, IsSupportedValidFiltration I (b k).c.1 ∧ IsSupportedValidFiltration I' (b
      k).c.2) →
    (∀ i, IsSupportedValidFiltration I (a i).c.1 ∧ IsSupportedValidFiltration I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  source_left_factor_dominated : ∀ x b u', IsSupportedValidFiltration I x → 0 < filtrationWindowNorm I x → r.IsColumnLabelDominated (A.sourceCutLabel x b, u') (A.pc IndexedPartitionFiltration.inducedConstruction, u')
  source_right_factor_dominated : ∀ x b u, IsSupportedValidFiltration I' x → 0 < filtrationWindowNorm I' x → r.IsColumnLabelDominated (u, B.sourceCutLabel x b) (u, B.pc IndexedPartitionFiltration.inducedConstruction)
  dom_left_factor : ∀ x b τ', IsSupportedValidFiltration I x → 0 < filtrationWindowNorm I x → r.IsRowLabelDominated (A.sτ x b, τ') (A.pr IndexedPartitionFiltration.inducedConstruction, τ')
  dom_right_factor : ∀ x b τ, IsSupportedValidFiltration I' x → 0 < filtrationWindowNorm I' x → r.IsRowLabelDominated (τ, B.sτ x b) (τ, B.pr IndexedPartitionFiltration.inducedConstruction)

/-- This is the subspace cut associated to a partition filtration ray, a height, and a slope. -/
abbrev filtrationRayCut {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} (ρ : MatrixValueRealization r) (x : IndexedPartitionFiltration BinaryIndex) (c b : ℝ) : ρ.Sub Unit
  :=
  ρ.restrictToDigitInterval ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩ (scaleFiltrationRay x) c b

/-- A ranked interval carries filtrations whose steps read out the partition filtration ray cuts. -/
structure FiltrationRayReadout {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} (ρ : MatrixValueRealization r) where
  W : FiniteFiltrationAssembly ρ.M (ρ.U ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩ ⊔ ρ.K ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩) (ρ.K ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩)
  F : IndexedPartitionFiltration BinaryIndex → W.N.F
  step : ∀ x, x.ShiftedLatticeFiltration → ∀ b, (F x).step b = W.read Unit (filtrationRayCut ρ x 0 b)

/-- This evaluates the matrix on scaled filtration columns at height proportional to the column shifts. -/
def filtrationRayMatrixValue (r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : FiltrationMatrixInput BinaryIndex ρ κ)
    (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨IndexedPartitionFiltration.inducedConstruction, 0⟩) (fun i => ⟨scaleFiltrationRay (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end Shukta.TensorValuations
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.TensorValuations.PartitionFiltrationRays
variable {I I' : Finset BinaryIndex} {x x' : IndexedPartitionFiltration BinaryIndex}

theorem renaming_symm {g : Equiv.Perm (ConfigSpace BinaryIndex)} (hg : Renaming g I) : Renaming g.symm I := by
  classical
  have hoff (ω : ConfigSpace BinaryIndex) n (hn : n ∉ I) : g.symm ω n = ω n := by
    simpa using (HasSpliceSupportBounds.complCoordPartition_iff.1 (hg.1 (g.symm ω)) n hn).symm
  refine ⟨fun ω => HasSpliceSupportBounds.complCoordPartition_iff.2 fun n hn => hoff ω n hn,
    fun ω ω' h => HasSpliceSupportBounds.coordPartition_iff.2 fun n hn => ?_⟩
  let η : ConfigSpace BinaryIndex := fun m => if m ∈ I then g.symm ω' m else g.symm ω m
  have hη : g η = ω := funext fun m => by
    by_cases hm : m ∈ I
    · have h1 := HasSpliceSupportBounds.coordPartition_iff.1 (hg.2 η (g.symm ω')
        (HasSpliceSupportBounds.coordPartition_iff.2 fun k hk => by simp [η, hk])) m hm
      rw [h1, Equiv.apply_symm_apply, HasSpliceSupportBounds.coordPartition_iff.1 h m hm]
    · rw [HasSpliceSupportBounds.complCoordPartition_iff.1 (hg.1 η) m hm]
      simp [η, hm, hoff ω m hm]
  rw [← show η = g.symm ω by simp [← hη]]
  simp [η, hn]

/-- The step, support, monotonicity, and boundary conditions characterize a valid filtration on the given window. -/
theorem supported_valid_filtration_of_steps (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → ConstraintTerm.IsFinitelySupportedSubspace (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : IsSupportedValidFiltration I x := by
  have hon : x.IsSupportedFiltration I := by
    refine ⟨mono, finite, fun t => ?_, ⟨0, neg 0 le_rfl⟩, high, pos, fun t ht => ?_⟩
    · rcases lt_or_ge 0 t with ht | ht
      · exact left t ht
      · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · classical
      refine (neg t ht).trans (le_antisymm bot_le fun a b hab => ?_)
      rw [IndexedPartitionFiltration.truncateToFinset, neg t ht, bot_sup_eq, Setoid.inf_iff_and, HasSpliceSupportBounds.coordPartition_iff, HasSpliceSupportBounds.complCoordPartition_iff] at hab
      rw [Setoid.bot_def]
      exact funext fun n => if hn : n ∈ I then hab.1 n hn else hab.2 n hn
  exact ⟨⟨⟨I, hon⟩, neg⟩, hon⟩

theorem supported_valid_filtration_mono (h : IsSupportedValidFiltration I x) (hI : I ⊆ I') : IsSupportedValidFiltration I' x := ⟨h.1, HasSpliceSupportBounds.isSupportedFiltration_mono h.2 hI⟩

theorem zero_filtration_supported_valid (I : Finset BinaryIndex) : IsSupportedValidFiltration I IndexedPartitionFiltration.inducedConstruction :=
  ⟨⟨⟨∅, HasSpliceSupportBounds.isSupported_zeroFiltration⟩, fun t ht => by simp [HasSpliceSupportBounds.zeroFiltration_apply, ht]⟩,
    HasSpliceSupportBounds.isSupportedFiltration_mono HasSpliceSupportBounds.isSupported_zeroFiltration (Finset.empty_subset I)⟩

theorem supported_valid_filtration_rescale_pos (h : IsSupportedValidFiltration I x) {y : ℝ} (hy : 0 < y) : IsSupportedValidFiltration I (x.scaleFiltration y) := by
  refine supported_valid_filtration_of_steps (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (Set.range_comp_subset_range (· / y) x)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy))
    (fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le))
  · obtain ⟨ε, hε, hc⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => hc _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [sub_lt_comm, ← sub_div, div_lt_iff₀ hy]
    linarith [hs.1]
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by simp [IndexedPartitionFiltration.scaleFiltration, hy.ne', ht]⟩

theorem ray_origin_eq_base (x : IndexedPartitionFiltration BinaryIndex) : scaleFiltrationRay x 0 = IndexedPartitionFiltration.inducedConstruction := by simp [scaleFiltrationRay]

theorem scale_filtration_ray_supported_valid (h : IsSupportedValidFiltration I x) (y : ℝ) : IsSupportedValidFiltration I (scaleFiltrationRay x y) := by
  unfold scaleFiltrationRay; split_ifs with hy
  exacts [zero_filtration_supported_valid I, supported_valid_filtration_rescale_pos h (not_le.1 hy)]

theorem scale_filtration_ray_valid (h : x.ShiftedLatticeFiltration) (y : ℝ) : (scaleFiltrationRay x y).ShiftedLatticeFiltration :=
  let ⟨_, hI⟩ := h.1; (scale_filtration_ray_supported_valid ⟨h, hI⟩ y).1

private theorem supported_valid_filtration_add_same (h : IsSupportedValidFiltration I x) (h' : IsSupportedValidFiltration I x') : IsSupportedValidFiltration I (x.add x') := by
  have e : x.add x' = fun t => x t ⊓ x' t := funext fun t => by
    unfold IndexedPartitionFiltration.add; split_ifs with ht
    exacts [by simp [h.1.2 t ht, h'.1.2 t ht], rfl]
  rw [e]
  refine supported_valid_filtration_of_steps (fun s t hst => inf_le_inf (h.2.mono hst) (h'.2.mono hst))
    ((h.2.finite.image2 (· ⊓ ·) h'.2.finite).subset ?_) (fun t _ => ?_) ?_
    (fun t ht => le_inf (h.2.pos t ht) (h'.2.pos t ht))
    (fun t ht => by simp [h.1.2 t ht, h'.1.2 t ht])
  · rintro _ ⟨t, rfl⟩; exact Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩
  · obtain ⟨a, ha, hc⟩ := h.2.left t
    obtain ⟨b, hb, hc'⟩ := h'.2.left t
    refine ⟨min a b, lt_min ha hb, fun s hs => ?_⟩
    simp only [hc s ⟨by linarith [hs.1, min_le_left a b], hs.2⟩,
      hc' s ⟨by linarith [hs.1, min_le_right a b], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    exact ⟨max a b, eq_top_iff.2 (le_inf (ha.symm.trans_le (h.2.mono (le_max_left a b)))
      (hb.symm.trans_le (h'.2.mono (le_max_right a b))))⟩

theorem supported_valid_filtration_add_union (h : IsSupportedValidFiltration I x) (h' : IsSupportedValidFiltration I' x') : IsSupportedValidFiltration (I ∪ I') (x.add x') :=
  supported_valid_filtration_add_same (supported_valid_filtration_mono h Finset.subset_union_left) (supported_valid_filtration_mono h' Finset.subset_union_right)

theorem supported_valid_filtration_move (h : IsSupportedValidFiltration I x) {g : Equiv.Perm (ConfigSpace BinaryIndex)} (hg : Renaming g I) :
    IsSupportedValidFiltration I (x.move g) := by
  have hon := HasSpliceSupportBounds.isSupportedFiltration_move h.2 hg (renaming_symm hg)
  refine ⟨⟨⟨I, hon⟩, fun t ht => ?_⟩, hon⟩
  show HasSpliceSupportBounds.partitionMoveOrderIso g (x t) = ⊥
  rw [h.1.2 t ht, map_bot]

theorem zero_filtration_add_identities (x : IndexedPartitionFiltration BinaryIndex) : x.add IndexedPartitionFiltration.inducedConstruction = x ∧ IndexedPartitionFiltration.inducedConstruction.add x = x := by
  constructor <;> funext t <;> unfold IndexedPartitionFiltration.add <;> split_ifs <;> simp [HasSpliceSupportBounds.zeroFiltration_apply, *]

theorem zeroFiltration_move_eq (g : Equiv.Perm (ConfigSpace BinaryIndex)) : (IndexedPartitionFiltration.inducedConstruction : IndexedPartitionFiltration BinaryIndex).move g = IndexedPartitionFiltration.inducedConstruction := by
  funext t
  show HasSpliceSupportBounds.partitionMoveOrderIso g _ = _
  rw [HasSpliceSupportBounds.zeroFiltration_apply]
  split_ifs <;> simp

theorem scale_filtration_ray_move (x : IndexedPartitionFiltration BinaryIndex) (g : Equiv.Perm (ConfigSpace BinaryIndex)) (y : ℝ) :
    scaleFiltrationRay (x.move g) y = (scaleFiltrationRay x y).move g := by
  unfold scaleFiltrationRay; split_ifs
  exacts [(zeroFiltration_move_eq g).symm, rfl]

theorem scale_filtration_ray_add (x x' : IndexedPartitionFiltration BinaryIndex) (y : ℝ) : scaleFiltrationRay (x.add x') y = (scaleFiltrationRay x y).add (scaleFiltrationRay x' y) := by
  unfold scaleFiltrationRay; split_ifs with hy
  · exact (zero_filtration_add_identities _).1.symm
  · funext t
    simp [IndexedPartitionFiltration.add, IndexedPartitionFiltration.scaleFiltration, div_le_iff₀ (not_le.1 hy)]

theorem isChainCompatible_refl (h : x.IsSupportedFiltration I) : IndexedPartitionFiltration.IsChainCompatible I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun hst => sup_le_sup_right (h.mono hst) _)
    (fun scalarExtensionGaloisAction => sup_le_sup_right (h.mono scalarExtensionGaloisAction) _)⟩

theorem filtrationInnerProd_self_nonneg (I : Finset BinaryIndex) (x : IndexedPartitionFiltration BinaryIndex) : 0 ≤ IndexedPartitionFiltration.filtrationInnerProd I x x := by
  refine intervalIntegral.integral_nonneg (Finset.expect_nonneg fun a _ => ?_)
    fun _ _ => mul_self_nonneg _
  exact neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

end Shukta.TensorValuations.PartitionFiltrationRays
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.FiltrationTransportLimits
variable {ρ κ α : Type} [Fintype ρ] [Fintype κ]

/-- A nonnegative weight array has total mass one and vanishes on zero entries of the matrix. -/
structure IsSupportedMatrixDistribution (v : Matrix ρ κ ℤ) (π : ρ → κ → ℝ) : Prop where
  nonneg : ∀ r i, 0 ≤ π r i
  supp : ∀ r i, v r i = 0 → π r i = 0
  total : ∑ r, ∑ i, π r i = 1

/-- This is the sum of negative mass times log mass over the row marginal of the weight array. -/
def rowMarginalEntropy (π : ρ → κ → ℝ) : ℝ := ∑ r, Real.negMulLog (∑ i, π r i)

variable {v : Matrix ρ κ ℤ} {π : ρ → κ → ℝ}

theorem IsSupportedMatrixDistribution.row_marginal_nonneg (h : IsSupportedMatrixDistribution v π) (r : ρ) : 0 ≤ ∑ i, π r i :=
  sum_nonneg fun i _ => h.nonneg r i

theorem IsSupportedMatrixDistribution.row_marginal_le_one (h : IsSupportedMatrixDistribution v π) (r : ρ) : ∑ i, π r i ≤ 1 :=
  (single_le_sum (f := fun r => ∑ i, π r i) (fun r _ => h.row_marginal_nonneg r) (mem_univ r)).trans
    h.total.le

theorem IsSupportedMatrixDistribution.distribution_entry_le_one (h : IsSupportedMatrixDistribution v π) (r : ρ) (i : κ) : π r i ≤ 1 :=
  (single_le_sum (fun i _ => h.nonneg r i) (mem_univ i)).trans (h.row_marginal_le_one r)

theorem IsSupportedMatrixDistribution.weighted_column_sum_le_sum_abs (h : IsSupportedMatrixDistribution v π) (β : κ → ℝ) :
    ∑ i, (∑ r, π r i) * β i ≤ ∑ i, |β i| := by
  refine sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ ∑ r, π r i := sum_nonneg fun r _ => h.nonneg r i
  have h1 : ∑ r, π r i ≤ 1 :=
    (sum_le_sum fun r _ => single_le_sum (fun i _ => h.nonneg r i) (mem_univ i)).trans h.total.le
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (β i)) h0,
    mul_le_of_le_one_left (abs_nonneg (β i)) h1]

theorem IsSupportedMatrixDistribution.quadratic_load_bound (h : IsSupportedMatrixDistribution v π) :
    weightedLogEntropy v π - rowMarginalEntropy π ≤ ∑ r, ∑ i, (abs (Real.log |(v r i : ℝ)|) + 1) := by
  unfold weightedLogEntropy rowMarginalEntropy
  rw [← sum_sub_distrib]
  refine sum_le_sum fun r _ => ?_
  have := Real.negMulLog_nonneg (h.row_marginal_nonneg r) (h.row_marginal_le_one r)
  have key : ∀ i (x : ℝ), π r i * x + Real.negMulLog (π r i) ≤ |x| + 1 := fun i x => by
    have := Real.negMulLog_le_one_sub_self (h.nonneg r i)
    have := mul_le_mul_of_nonneg_left (le_abs_self x) (h.nonneg r i)
    have := mul_le_of_le_one_left (abs_nonneg x) (h.distribution_entry_le_one r i)
    linarith [h.nonneg r i]
  linarith [sum_le_sum fun i (_ : i ∈ univ) => key i (Real.log |(v r i : ℝ)|)]

/-- A probability distribution whose entropy reaches the logarithm of the cardinality is uniform. -/
theorem uniform_of_log_card_le_entropy {ν : ρ → ℝ} (h0 : ∀ r, 0 ≤ ν r) (h1 : ∑ r, ν r = 1)
    (h : Real.log (Fintype.card ρ) ≤ ∑ r, Real.negMulLog (ν r)) (r : ρ) :
    Fintype.card ρ * ν r = 1 := by
  by_contra hSideCondition
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨r⟩)
  have e : Real.negMulLog (Fintype.card ρ) = -Fintype.card ρ * Real.log (Fintype.card ρ) := rfl
  have hlt := sum_lt_sum
    (fun r _ => Real.negMulLog_le_one_sub_self (mul_nonneg hb.le (h0 r)))
    ⟨r, mem_univ r, Real.negMulLog_lt_one_sub_self (mul_nonneg hb.le (h0 r)) hSideCondition⟩
  simp only [Real.negMulLog_mul, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h1,
    sum_const, card_univ, nsmul_eq_mul] at hlt
  linarith [mul_le_mul_of_nonneg_left h hb.le]

theorem weighted_log_entropy_smul (h : IsSupportedMatrixDistribution v π) (b : ℝ) :
    weightedLogEntropy v (fun r i => b * π r i) = b * (weightedLogEntropy v π - Real.log b) := by
  simp only [weightedLogEntropy, Real.negMulLog_mul]
  simp only [Real.negMulLog, mul_assoc, sum_add_distrib, ← sum_mul, ← mul_sum, h.total]
  ring

theorem exists_supported_distribution_ultralimit (u : Ultrafilter α) {π : α → ρ → κ → ℝ}
    (h : ∀ᶠ p in u, IsSupportedMatrixDistribution v (π p)) : ∃ π₀, IsSupportedMatrixDistribution v π₀ ∧ Tendsto π u (𝓝 π₀) := by
  have hI : ∀ᶠ p in u, π p ∈ Set.Icc 0 1 :=
    h.mono fun p hp => ⟨fun r i => hp.nonneg r i, fun r i => hp.distribution_entry_le_one r i⟩
  obtain ⟨x, hx, ht⟩ :=
    (isCompact_Icc (a := (0 : ρ → κ → ℝ)) (b := 1)).ultrafilter_le_nhds' (u.map π) hI
  have hc : ∀ r i, Tendsto (fun p => π p r i) u (𝓝 (x r i)) := fun r i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ht r) i
  refine ⟨x, ⟨hx.1, fun r i statusFlagWeight => tendsto_nhds_unique (hc r i)
    (tendsto_const_nhds.congr' (h.mono fun p hp => (hp.supp r i statusFlagWeight).symm)), tendsto_nhds_unique
    (tendsto_finsetSum univ fun r _ => tendsto_finsetSum univ fun i _ => hc r i)
    (tendsto_const_nhds.congr' (h.mono fun p hp => hp.total.symm))⟩, ht⟩

/-- A bounded height-scaled row entropy deficit gives a limiting transport weight and convergence of the column masses and conditional entropy. -/
theorem exists_transport_limit_of_entropy_gap (u : Ultrafilter α) {π : α → ρ → κ → ℝ} {L : α → ℝ}
    (hL : Tendsto L u atTop) {K : ℝ}
    (h : ∀ᶠ p in u, IsSupportedMatrixDistribution v (π p) ∧ L p * (Real.log (Fintype.card ρ) - rowMarginalEntropy (π p)) ≤ K) :
    ∃ w : Matrix ρ κ ℝ, IsTransportWeight v (fun i => ∑ r, w r i) w ∧
      (∀ i, Tendsto (fun p => (Fintype.card ρ : ℝ) * ∑ r, π p r i) u (𝓝 (∑ r, w r i))) ∧
      Tendsto (fun p => Fintype.card ρ * (weightedLogEntropy v (π p) - rowMarginalEntropy (π p))) u
        (𝓝 (weightedLogEntropy v w)) := by
  obtain ⟨π₀, hj, ht⟩ := exists_supported_distribution_ultralimit u (h.mono fun p hp => hp.1)
  have hb : (0 : ℝ) ≤ Fintype.card ρ := Nat.cast_nonneg _
  have hle : Real.log (Fintype.card ρ) ≤ rowMarginalEntropy π₀ := by
    have := le_of_tendsto_of_tendsto (((by unfold rowMarginalEntropy; fun_prop : Continuous
      fun f : ρ → κ → ℝ => Real.log (Fintype.card ρ) - rowMarginalEntropy f).tendsto π₀).comp ht)
      ((tendsto_const_nhds (x := K)).div_atTop hL)
      ((h.and (hL.eventually_gt_atTop 0)).mono fun p hp => (le_div_iff₀' hp.2).2 hp.1.2)
    exact sub_nonpos.1 this
  have hCoordinateFormula := uniform_of_log_card_le_entropy hj.row_marginal_nonneg hj.total hle
  generalize hbc : (Fintype.card ρ : ℝ) = b at hb hle hCoordinateFormula ⊢
  have hSupportEntropySum : b * rowMarginalEntropy π₀ = b * Real.log b := by
    rw [rowMarginalEntropy, mul_sum]
    calc _ = ∑ r : ρ, Real.log b := sum_congr rfl fun r _ => by
          have := Real.negMulLog_mul b (∑ i, π₀ r i)
          have e : Real.negMulLog b = -b * Real.log b := rfl
          rw [hCoordinateFormula r, Real.negMulLog_one] at this
          linear_combination -this - (∑ i, π₀ r i) * e + Real.log b * hCoordinateFormula r
      _ = _ := by simp [hbc]
  refine ⟨fun r i => b * π₀ r i, ⟨fun r i => mul_nonneg hb (hj.nonneg r i),
    fun r i statusFlagWeight => by simp [hj.supp r i statusFlagWeight], fun r => by simp only [← mul_sum]; exact hCoordinateFormula r,
    fun i => rfl⟩,
    fun i => ?_, ?_⟩
  · simp only [← mul_sum]
    exact ((by fun_prop : Continuous fun f : ρ → κ → ℝ => b * ∑ r, f r i).tendsto π₀).comp ht
  · rw [weighted_log_entropy_smul hj, mul_sub, ← hSupportEntropySum, ← mul_sub]
    exact ((by unfold weightedLogEntropy rowMarginalEntropy; fun_prop : Continuous
      fun f : ρ → κ → ℝ => b * (weightedLogEntropy v f - rowMarginalEntropy f)).tendsto π₀).comp ht

end Shukta.TensorValuations.FiltrationTransportLimits
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.TensorValuations.AdditiveMinorants

variable {A ι : Type*} [AddCommGroup A]

/-- The value at a sum is bounded above by the sum of the values. -/
def IsSubadditiveFunctional (p : A → ℝ) : Prop := ∀ a b, p (a + b) ≤ p a + p b

theorem IsSubadditiveFunctional.subadditive_zero_nonneg {p : A → ℝ} (hp : IsSubadditiveFunctional p) : 0 ≤ p 0 := by
  simpa using hp 0 0

theorem IsSubadditiveFunctional.neg_subadditive_neg_le {p : A → ℝ} (hp : IsSubadditiveFunctional p) (a : A) : -p (-a) ≤ p a := by
  have h := hp a (-a)
  rw [add_neg_cancel] at h
  linarith [hp.subadditive_zero_nonneg]

theorem IsSubadditiveFunctional.subadditive_succ_nsmul_le {p : A → ℝ} (hp : IsSubadditiveFunctional p) (n : ℕ) (a : A) :
    p ((n + 1) • a) ≤ (n + 1) * p a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    push_cast
    linarith [hp ((n + 1) • a) a]

theorem valuation_distance_ultralimit_control {p : A → ℝ} (hp : IsSubadditiveFunctional p) (e : ι → A) (c : ι → ℝ)
    (hc : ∀ s : Multiset ι, (s.map c).sum ≤ p (s.map e).sum) :
    ∃ p' : A → ℝ, IsSubadditiveFunctional p' ∧ p' ≤ p ∧ ∀ i, p' (-e i) ≤ p 0 - c i := by
  have bdd : ∀ a, BddBelow (Set.range fun s : Multiset ι =>
      p (a + (s.map e).sum) - (s.map c).sum) := fun a => ⟨-p (-a), by
    rintro _ ⟨s, rfl⟩
    have h := hp (a + (s.map e).sum) (-a)
    rw [show a + (s.map e).sum + -a = (s.map e).sum by abel] at h
    linarith [hc s]⟩
  refine ⟨fun a => ⨅ s : Multiset ι, p (a + (s.map e).sum) - (s.map c).sum,
    fun a b => ?_, fun a => (ciInf_le (bdd a) 0).trans (by simp),
    fun i => (ciInf_le (bdd _) {i}).trans (by simp)⟩
  refine le_ciInf_add_ciInf fun s t => (ciInf_le (bdd _) (s + t)).trans ?_
  simp only [Multiset.map_add, Multiset.sum_add, add_add_add_comm a b]
  linarith [hp (a + (s.map e).sum) (b + (t.map e).sum)]

/-- A subadditive function admits a subadditive minorant whose positive integer multiples are bounded by values on the corresponding multiples. -/
theorem exists_subadditive_nsmul_minorant {p : A → ℝ} (hp : IsSubadditiveFunctional p) :
    ∃ p' : A → ℝ, IsSubadditiveFunctional p' ∧ ∀ (n : ℕ) a, (n + 1) * p' a ≤ p ((n + 1) • a) := by
  have bdd : ∀ a : A, BddBelow (Set.range fun n : ℕ => p ((n + 1) • a) / (n + 1)) :=
    fun a => ⟨-p (-a), by
      rintro _ ⟨n, rfl⟩
      rw [le_div_iff₀ (by positivity)]
      have h := hp.neg_subadditive_neg_le ((n + 1) • a)
      rw [← smul_neg] at h
      linarith [hp.subadditive_succ_nsmul_le n (-a)]⟩
  refine ⟨fun a => ⨅ n : ℕ, p ((n + 1) • a) / (n + 1), fun a b => ?_, fun n a => ?_⟩
  · refine le_ciInf_add_ciInf fun n m => (ciInf_le (bdd _) (n * m + n + m)).trans ?_
    have e : ∀ x : A, (n * m + n + m + 1) • x = (m + 1) • (n + 1) • x := fun x => by
      rw [smul_smul]; congr 1; ring
    have hk : ((n * m + n + m : ℕ) : ℝ) + 1 = (n + 1) * (m + 1) := by push_cast; ring
    rw [smul_add, e, e, smul_comm (m + 1) (n + 1) b, hk,
      div_add_div _ _ (by positivity) (by positivity)]
    gcongr
    linarith [hp ((m + 1) • (n + 1) • a) ((n + 1) • (m + 1) • b),
      hp.subadditive_succ_nsmul_le m ((n + 1) • a), hp.subadditive_succ_nsmul_le n ((m + 1) • b)]
  · exact (le_div_iff₀' (by positivity)).1 (ciInf_le (bdd a) n)

theorem exists_minimal_of_chain_lower_bound {p : A → ℝ} (hp : IsSubadditiveFunctional p) : ∃ f, f ≤ p ∧ Minimal IsSubadditiveFunctional f := by
  refine (zorn_ge_nonempty₀ {f | IsSubadditiveFunctional f ∧ f ≤ p} (fun c hcs hc g hg => ?_) p
    ⟨hp, le_rfl⟩).imp fun f hf => ⟨hf.1, hf.2.1.1, fun g hg hgf => hf.2.2 ⟨hg, hgf.trans hf.1⟩ hgf⟩
  have : Nonempty c := ⟨⟨g, hg⟩⟩
  have bdd : ∀ x, BddBelow (Set.range fun f : c => f.1 x) := fun x =>
    ⟨-p (-x), by rintro _ ⟨⟨f, hf⟩, rfl⟩; linarith [(hcs hf).1.neg_subadditive_neg_le x, (hcs hf).2 (-x)]⟩
  refine ⟨fun x => ⨅ f : c, f.1 x, ⟨fun a b => ?_, fun x => (ciInf_le (bdd x) ⟨g, hg⟩).trans
    ((hcs hg).2 x)⟩, fun f hf x => ciInf_le (bdd x) ⟨f, hf⟩⟩
  dsimp only
  refine le_ciInf_add_ciInf fun u v => ?_
  rcases hc.total u.2 v.2 with h | h
  · linarith [ciInf_le (bdd (a + b)) v, (hcs v.2).1 a b, h a]
  · linarith [ciInf_le (bdd (a + b)) u, (hcs u.2).1 a b, h b]

/-- A minimal subadditive function that is nonpositive at zero is odd. -/
theorem minimal_subadditive_neg_eq_neg {f : A → ℝ} (hf : Minimal IsSubadditiveFunctional f) (h0 : f 0 ≤ 0) (a : A) :
    f (-a) = -f a := by
  obtain ⟨q, hq, hqf⟩ := exists_subadditive_nsmul_minorant hf.1
  have hfq := hf.2 hq fun x => by simpa using hqf 0 x
  have left_normalized : ∀ (k : ℕ) x, (k + 1) * f x ≤ f ((k + 1) • x) := fun k x =>
    (mul_le_mul_of_nonneg_left (hfq x) (by positivity)).trans (hqf k x)
  obtain ⟨q', hq', hMinorantPointwiseLe, hLoweredValueAtNeg⟩ := valuation_distance_ultralimit_control hf.1 (fun _ : Unit => a) (fun _ => f a) fun s => by
    simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    cases Multiset.card s with
    | zero => simpa using hf.1.subadditive_zero_nonneg
    | succ k => push_cast; exact left_normalized k a
  linarith [hf.2 hq' hMinorantPointwiseLe (-a), hLoweredValueAtNeg (), hf.1.neg_subadditive_neg_le a]

/-- A subadditive function with zero value at zero admits an additive minorant satisfying prescribed generator bounds under the multiset condition. -/
theorem exists_additive_minorant_of_multiset {p : A → ℝ} (hp : IsSubadditiveFunctional p) (h0 : p 0 ≤ 0) (e : ι → A) (c : ι → ℝ)
    (hc : ∀ s : Multiset ι, (s.map c).sum ≤ p (s.map e).sum) :
    ∃ f : A →+ ℝ, (∀ a, f a ≤ p a) ∧ ∀ i, c i ≤ f (e i) := by
  obtain ⟨q, hq, hqp, hGeneratorValueAtNeg⟩ := valuation_distance_ultralimit_control hp e c hc
  obtain ⟨f, hfq, hf⟩ := exists_minimal_of_chain_lower_bound hq
  have odd := minimal_subadditive_neg_eq_neg hf ((hfq 0).trans ((hqp 0).trans h0))
  refine ⟨AddMonoidHom.mk' f fun a b => le_antisymm (hf.1 a b) ?_, fun a => (hfq a).trans (hqp a),
    fun i => ?_⟩
  · have h := hf.1 (-a) (-b)
    rw [← neg_add, odd, odd, odd] at h
    linarith
  · show c i ≤ f (e i)
    linarith [hGeneratorValueAtNeg i, hfq (-e i), odd (e i)]

end Shukta.TensorValuations.AdditiveMinorants
end
end
end

section
@[expose] public section

noncomputable section
namespace Shukta.TensorValuations.AdditiveMinorants

open Algebra

variable {M : Type*} [AddCommMonoid M]

/-- After every common translation, the first argument's value is at most the second argument's value plus the given constant. -/
def HasUniformTranslateBound (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ} {a b a' b' : M} {c c' : ℝ}

theorem HasUniformTranslateBound.reductionChain_refl (q : M → ℝ) (a : M) : HasUniformTranslateBound q a a 0 := fun u => by rw [add_zero]

theorem HasUniformTranslateBound.add (h : HasUniformTranslateBound q a b c) (h' : HasUniformTranslateBound q a' b' c') :
    HasUniformTranslateBound q (a + a') (b + b') (c + c') := fun u => by
  have := h (a' + u)
  have := h' (b + u)
  abel_nf at *
  linarith

theorem HasUniformTranslateBound.translate_left_preserves_comparison (h : HasUniformTranslateBound q a b c) (z : M) : HasUniformTranslateBound q (z + a) (z + b) c := fun u => by
  have := h (z + u)
  abel_nf at *
  linarith

theorem grothendieck_of_eq_iff_exists_add :
    GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z + a = z + b :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨z, h⟩ => ⟨z, h⟩, fun ⟨z, h⟩ => ⟨⟨z, trivial⟩, h⟩⟩

theorem exists_add_eq_of_group_completion (ξ : GrothendieckAddGroup M) :
    ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨x, hx⟩ := (AddLocalization.addMonoidOf ⊤).surj ξ
  exact ⟨x.1, x.2, hx⟩

theorem gain_le_entropy_of_stable_balance (hDoublingLower : ∀ a, 2 * q a ≤ q (a + a)) {w : M} {r : ℝ}
    (hw : ∀ u, q u + r ≤ q (w + u)) (h : HasUniformTranslateBound q (a + w) w c) : q a ≤ c := by
  have hn (n : ℕ) : q (w + n • a) ≤ q w + n * c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul', add_left_comm, ← add_assoc]
      push_cast
      linarith [h (n • a)]
  have hk (k : ℕ) : 2 ^ k * q a ≤ q (2 ^ k • a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_two, mul_two, add_nsmul]
      linarith [hDoublingLower (2 ^ k • a)]
  by_contra! hlt
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt ((q w - r) / (q a - c)) one_lt_two
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hk'
  have := hn (2 ^ k)
  push_cast at this
  linarith [hw (2 ^ k • a), hk k]

/-- A subadditive monoid function with doubling and translate bounds extends to a subadditive majorant respecting the uniform translate comparisons. -/
theorem exists_grothendieck_subadditive_bound (hsub : ∀ a b, q (a + b) ≤ q a + q b)
    (hDoublingLower : ∀ a, 2 * q a ≤ q (a + a)) (hUniformPointwiseBound : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, IsSubadditiveFunctional p ∧
      (∀ a b c, HasUniformTranslateBound q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  obtain ⟨S, hS⟩ : ∃ S : GrothendieckAddGroup M → Set ℝ, ∀ ξ c, c ∈ S ξ ↔
      ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ HasUniformTranslateBound q a b c :=
    ⟨fun ξ c => ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ HasUniformTranslateBound q a b c,
      fun _ _ => Iff.rfl⟩
  have hSideCondition (ξ) : (S ξ).Nonempty := by
    obtain ⟨a, b, hab⟩ := exists_add_eq_of_group_completion ξ
    obtain ⟨r, hr⟩ := hUniformPointwiseBound b
    exact ⟨q a - r, (hS _ _).2 ⟨a, b, hab, fun u => by linarith [hsub a u, hr u]⟩⟩
  have hAdditivityLaw {ξ η c c'} (hc : c ∈ S ξ) (hc' : c' ∈ S η) : c + c' ∈ S (ξ + η) := by
    obtain ⟨a, b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨a', b', hab', h'⟩ := (hS _ _).1 hc'
    exact (hS _ _).2 ⟨_, _, by rw [map_add, map_add, ← hab, ← hab']; abel, h.add h'⟩
  have hbdd (ξ) : BddBelow (S ξ) := by
    obtain ⟨c', hc'⟩ := hSideCondition (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := hAdditivityLaw hc hc'
    rw [add_neg_cancel, hS] at this
    obtain ⟨a, b, hab, h⟩ := this
    rw [zero_add, eq_comm, grothendieck_of_eq_iff_exists_add] at hab
    obtain ⟨z, hz⟩ := hab
    have := h.translate_left_preserves_comparison z 0
    rw [hz] at this
    linarith
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_,
    fun a b c h => csInf_le (hbdd _) ((hS _ _).2 ⟨a, b, sub_add_cancel _ _, h⟩),
    fun a => le_csInf (hSideCondition _) fun c hc => ?_⟩
  · exact sub_le_iff_le_add.1 (le_csInf (hSideCondition ξ) fun c hc => sub_le_comm.1
      (le_csInf (hSideCondition η) fun c' hc' => sub_le_iff_le_add'.2 (csInf_le (hbdd _) (hAdditivityLaw hc hc'))))
  · obtain ⟨a', b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨z, hz⟩ := grothendieck_of_eq_iff_exists_add.1 ((map_add _ _ _).trans hab)
    obtain ⟨r, hr⟩ := hUniformPointwiseBound (z + b)
    refine gain_le_entropy_of_stable_balance hDoublingLower hr fun u => ?_
    have := h.translate_left_preserves_comparison z u
    rw [← hz] at this
    abel_nf at this ⊢
    linarith

def partitionStabilizer (X : AddSubmonoid (M × ℝ)) (q : M → ℝ) (a : M) : ℝ := ⨅ x : X, (q (a + x.1.1) - x.1.2)

section partitionStabilizer
variable {X : AddSubmonoid (M × ℝ)}
  (hb : ∀ a, BddBelow (Set.range fun x : X => q (a + x.1.1) - x.1.2))
include hb

theorem partition_stabilizer_le_shifted_value (a : M) {x : M × ℝ} (hx : x ∈ X) : partitionStabilizer X q a ≤ q (a + x.1) - x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩

theorem HasUniformTranslateBound.partitionStabilizer (h : HasUniformTranslateBound q a b c) : HasUniformTranslateBound (partitionStabilizer X q) a b c := fun u =>
  sub_le_iff_le_add.1 (le_ciInf fun x => by
    have := h (u + x.1.1)
    simp only [← add_assoc] at this
    linarith [partition_stabilizer_le_shifted_value hb (a + u) x.2])

theorem partition_stabilizer_subadditive (hsub : ∀ a b, q (a + b) ≤ q a + q b) (a b : M) :
    partitionStabilizer X q (a + b) ≤ partitionStabilizer X q a + partitionStabilizer X q b :=
  sub_le_iff_le_add.1 (le_ciInf fun x => sub_le_comm.1 (le_ciInf fun y => by
    have h1 := partition_stabilizer_le_shifted_value hb (a + b) (add_mem x.2 y.2)
    have := hsub (a + x.1.1) (b + y.1.1)
    rw [add_add_add_comm] at this
    simp only [Prod.fst_add, Prod.snd_add] at h1
    linarith))

theorem partition_stabilizer_doubling_lower (hsub : ∀ a b, q (a + b) ≤ q a + q b) (hDoublingLower : ∀ a, 2 * q a ≤ q (a + a))
    (hX : ∀ x ∈ X, q x.1 ≤ x.2) (a : M) : 2 * partitionStabilizer X q a ≤ partitionStabilizer X q (a + a) :=
  le_ciInf fun x => by
    have := hDoublingLower (a + x.1.1)
    rw [add_add_add_comm, ← add_assoc] at this
    linarith [hsub (a + a + x.1.1) x.1.1, hX _ x.2, partition_stabilizer_le_shifted_value hb a x.2]

theorem partition_stabilizer_add_cost_le {x : M × ℝ} (hx : x ∈ X) (u : M) : partitionStabilizer X q u + x.2 ≤ partitionStabilizer X q (x.1 + u) :=
  le_ciInf fun y => by
    have := partition_stabilizer_le_shifted_value hb u (add_mem hx y.2)
    simp only [Prod.fst_add, Prod.snd_add, ← add_assoc] at this
    rw [add_comm u] at this
    linarith

end partitionStabilizer

end Shukta.TensorValuations.AdditiveMinorants
end
end
end

section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.AdditiveMinorants

open Algebra

variable {M L : Type*} [AddCommMonoid M] [Fintype L] {w : L → ℝ} {B : AddSubmonoid (M × ℝ)}

theorem eq_of_weighted_sum_le_of_forall_le (hw : ∀ ℓ, 0 < w ℓ) {t : L → ℝ} {r : ℝ} (hle : ∀ ℓ, t ℓ ≤ r)
    (hDepthLeOutside : (∑ ℓ, w ℓ) * r ≤ ∑ ℓ, w ℓ * t ℓ) (ℓ : L) : t ℓ = r := by
  refine (hle ℓ).antisymm (not_lt.1 fun h => (not_lt.2 hDepthLeOutside) ?_)
  rw [sum_mul]
  exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw i).le)
    ⟨ℓ, mem_univ _, mul_lt_mul_of_pos_left h (hw ℓ)⟩

/-- Subadditivity, a doubling bound, and uniform translation bounds yield additive functionals preserving the comparisons and weighted height bound. -/
theorem exists_additive_bounds_of_subadditivity (hw : ∀ ℓ, 0 < w ℓ) (q : L → M → ℝ)
    (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    (hDoublingLower : ∀ ℓ a, 2 * q ℓ a ≤ q ℓ (a + a)) (hUniformPointwiseBound : ∀ ℓ b, ∃ r, ∀ u, q ℓ u + r ≤ q ℓ (b + u))
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) :
    ∃ Δ : L → M →+ ℝ, (∀ ℓ a b c, HasUniformTranslateBound (q ℓ) a b c → Δ ℓ a ≤ Δ ℓ b + c) ∧
      ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * Δ ℓ x.1 := by
  classical
  choose p hp hrel hqp using fun ℓ => exists_grothendieck_subadditive_bound (hsub ℓ) (hDoublingLower ℓ) (hUniformPointwiseBound ℓ)
  have hp0 : ∀ ℓ, p ℓ 0 = 0 := fun ℓ =>
    (by simpa using hrel ℓ 0 0 0 (HasUniformTranslateBound.reductionChain_refl _ 0) : p ℓ 0 ≤ 0).antisymm (hp ℓ).subadditive_zero_nonneg
  obtain ⟨f, hfP, hfB⟩ := exists_additive_minorant_of_multiset (p := fun ξ : L → GrothendieckAddGroup M =>
      ∑ ℓ, w ℓ * p ℓ (ξ ℓ))
    (fun ξ η => by
      rw [← sum_add_distrib]
      exact sum_le_sum fun ℓ _ => by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hp ℓ _ _) (hw ℓ).le)
    (by simp [hp0])
    ((AddMonoidHom.pi fun _ => GrothendieckAddGroup.of.comp (AddMonoidHom.fst M ℝ)).comp
      B.subtype) ((AddMonoidHom.snd M ℝ).comp B.subtype) fun s => by
      rw [← map_multiset_sum, ← map_multiset_sum]
      exact (hB _ s.sum.2).trans
        (sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hqp ℓ _) (hw ℓ).le)
  have hf1 : ∀ ℓ ξ, (w ℓ)⁻¹ * f (Pi.single ℓ ξ) ≤ p ℓ ξ := fun ℓ ξ => by
    rw [inv_mul_le_iff₀ (hw ℓ)]
    refine (hfP _).trans_eq ?_
    rw [sum_eq_single ℓ (fun b _ hb => by simp [Pi.single_eq_of_ne hb, hp0]) (by simp),
      Pi.single_eq_same]
  refine ⟨fun ℓ => (AddMonoidHom.mulLeft (w ℓ)⁻¹).comp
    ((f.comp (AddMonoidHom.single _ ℓ)).comp GrothendieckAddGroup.of),
    fun ℓ a b c h => ?_, fun x hx => (hfB ⟨x, hx⟩).trans_eq ?_⟩
  · have := (hf1 ℓ _).trans (hrel ℓ a b c h)
    rw [Pi.single_sub, map_sub, mul_sub] at this
    exact sub_le_iff_le_add'.1 this
  · exact (congrArg f (univ_sum_single fun _ : L => GrothendieckAddGroup.of x.1).symm).trans
      ((map_sum f _ _).trans (sum_congr rfl fun ℓ _ => (mul_inv_cancel_left₀ (hw ℓ).ne' _).symm))

/-- Collects pairs whose height bounds every component functional and whose rescaled height lies in the original submonoid. -/
def weightedEpigraphSubmonoid (w : L → ℝ) (B : AddSubmonoid (M × ℝ)) (q : L → M → ℝ)
    (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b) (h0 : ∀ ℓ, q ℓ 0 = 0) : AddSubmonoid (M × ℝ) where
  carrier := {x | (x.1, (∑ ℓ, w ℓ) * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2}
  zero_mem' := ⟨by rw [Prod.snd_zero, mul_zero]; exact B.zero_mem, fun ℓ => (h0 ℓ).le⟩
  add_mem' := fun {x y} hx hy => ⟨by rw [Prod.snd_add, mul_add]; exact B.add_mem hx.1 hy.1,
    fun ℓ => (hsub ℓ _ _).trans (add_le_add (hx.2 ℓ) (hy.2 ℓ))⟩

/-- Partition stabilization preserves the weighted lower bound on heights in the original submonoid. -/
theorem le_weighted_sum_partition_stabilizer (hw : ∀ ℓ, 0 < w ℓ) {q : L → M → ℝ} (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    {X : AddSubmonoid (M × ℝ)} (hX : ∀ x ∈ X, (x.1, (∑ ℓ, w ℓ) * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2)
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * partitionStabilizer X (q ℓ) x.1 := by
  classical
  intro x hx
  have : Nonempty X := ⟨0⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : 0 < ∑ ℓ, w ℓ + 1 := by linarith [sum_nonneg fun ℓ (_ : ℓ ∈ univ) => (hw ℓ).le]
  have h2 := div_mul_cancel₀ ε h1.ne'
  have h3 := div_pos hε h1
  choose d hd using fun ℓ => exists_lt_of_ciInf_lt (lt_add_of_pos_right (partitionStabilizer X (q ℓ) x.1) h3)
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ ℓ, (d ℓ : M × ℝ) := ⟨_, rfl⟩
  have hq : ∀ ℓ, q ℓ (x.1 + D.1) ≤ q ℓ (x.1 + (d ℓ).1.1) - (d ℓ).1.2 + D.2 := fun ℓ => by
    have := (hX _ (X.sum_mem fun localPrime (_ : localPrime ∈ univ.erase ℓ) => (d localPrime).2)).2 ℓ
    have := hsub ℓ (x.1 + (d ℓ).1.1) (∑ localPrime ∈ univ.erase ℓ, (d localPrime : M × ℝ)).1
    rw [hD, ← add_sum_erase _ _ (mem_univ ℓ), Prod.fst_add, Prod.snd_add, ← add_assoc]
    linarith
  have hz := hB _ (B.add_mem hx (hX D (hD ▸ X.sum_mem fun ℓ _ => (d ℓ).2)).1)
  simp only [Prod.fst_add, Prod.snd_add] at hz
  have : ∑ ℓ, w ℓ * q ℓ (x.1 + D.1) ≤
      ∑ ℓ, w ℓ * partitionStabilizer X (q ℓ) x.1 + (ε / (∑ ℓ, w ℓ + 1) + D.2) * ∑ ℓ, w ℓ := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun ℓ _ => by nlinarith [hq ℓ, hd ℓ, hw ℓ]
  linarith

/-- Cofinal simultaneous upper bounds yield additive functionals that respect translated comparisons and dominate the weighted height. -/
theorem exists_additive_bounds_of_cofinality (hw : ∀ ℓ, 0 < w ℓ) (q : L → M → ℝ)
    (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    (hDoublingLower : ∀ ℓ a, q ℓ (a + a) = 2 * q ℓ a)
    (hUniformPointwiseBound : ∀ a, ∃ d r, (d, (∑ ℓ, w ℓ) * r) ∈ B ∧ (∀ ℓ, q ℓ d ≤ r) ∧ ∀ ℓ, HasUniformTranslateBound (q ℓ) d a 0)
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) :
    ∃ Δ : L → M →+ ℝ, (∀ ℓ a b c, HasUniformTranslateBound (q ℓ) a b c → Δ ℓ a ≤ Δ ℓ b + c) ∧
      ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * Δ ℓ x.1 := by
  have h0 : ∀ ℓ, q ℓ 0 = 0 := fun ℓ => by have := hDoublingLower ℓ 0; rw [add_zero] at this; linarith
  let X := weightedEpigraphSubmonoid w B q hsub h0
  have hmem : ∀ x, x ∈ X ↔ (x.1, (∑ ℓ, w ℓ) * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2 :=
    fun _ => Iff.rfl
  have hb : ∀ ℓ a, BddBelow (Set.range fun y : X => q ℓ (a + y.1.1) - y.1.2) := fun ℓ a => by
    obtain ⟨d, r, hChosenWitnessMem, hSelectedPointEstimate, hrel⟩ := hUniformPointwiseBound a
    refine ⟨r, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h := (hmem _).1 (X.add_mem ((hmem (d, r)).2 ⟨hChosenWitnessMem, hSelectedPointEstimate⟩) y.2)
    have := eq_of_weighted_sum_le_of_forall_le hw (t := fun ℓ => q ℓ _) h.2 (hB _ h.1) ℓ
    simp only [Prod.fst_add, Prod.snd_add] at this
    beta_reduce
    linarith [hrel ℓ y.1.1]
  obtain ⟨Δ, hΔ, hWeightedDomination⟩ := exists_additive_bounds_of_subadditivity hw (fun ℓ => partitionStabilizer X (q ℓ))
    (fun ℓ => partition_stabilizer_subadditive (hb ℓ) (hsub ℓ))
    (fun ℓ => partition_stabilizer_doubling_lower (hb ℓ) (hsub ℓ) (fun a => (hDoublingLower ℓ a).ge)
      fun x hx => ((hmem x).1 hx).2 ℓ) (fun ℓ b => by
        obtain ⟨d, r, hChosenWitnessMem, hSelectedPointEstimate, hrel⟩ := hUniformPointwiseBound b
        exact ⟨r, fun u => (partition_stabilizer_add_cost_le (hb ℓ) ((hmem (d, r)).2 ⟨hChosenWitnessMem, hSelectedPointEstimate⟩) u).trans
          ((HasUniformTranslateBound.partitionStabilizer (hb ℓ) (hrel ℓ) u).trans_eq (add_zero _))⟩)
    (le_weighted_sum_partition_stabilizer hw hsub (fun x hx => (hmem x).1 hx) hB)
  exact ⟨Δ, fun ℓ a b c h => hΔ ℓ a b c (HasUniformTranslateBound.partitionStabilizer (hb ℓ) h), hWeightedDomination⟩

end Shukta.TensorValuations.AdditiveMinorants
end
end
end
