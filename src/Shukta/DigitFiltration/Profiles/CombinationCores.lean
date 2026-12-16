module

public import Shukta.DigitFiltration.Profiles.SingleDigitSystems

/-! Defines Gram and shear axioms for weighted prime-power digit combinations and constructs dense cores with Gaussian complement moment bounds. -/

section
@[expose] public section

open Filter Topology MeasureTheory Polynomial

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone

section DigitCombinationSystem

variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : PrimeFiberFilteredSystem p)



variable {W}



end DigitCombinationSystem

end Shukta.DigitFiltrations
end
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

open RankedSubspaceSystem in
structure Core {K : Type} [Field K] (W : FilteredSubspaceSystem K) where
  W' : FilteredSubspaceSystem K
  dense : W'.IsDense
  φ : W'.M.toSubspaceSystem.Hom W.M.toSubspaceSystem
  subspaceRank : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), subspaceRank (M := W.M) (φ.app ι S) = subspaceRank S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.generatedSubspaceClosure W.generatingFiltrationSteps ι
  F : ∀ x : IndexedPartitionFiltration RichIndex, x.HasFiniteFiltrationSupport → mapFiltration φ (subspaceRank Unit) (W'.F x) = W.F x
  g : ∀ (g : DigitRenamingGroup) (y : W'.M.F), mapFiltration φ (subspaceRank Unit) (g • y) = g • mapFiltration φ (subspaceRank Unit) y
attribute [instance] Core.dense

/-- A filtered subspace system over a field with an element distinct from zero and one admits a dense core. -/
theorem nonempty_core_of_nontrivial_field {K} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : FilteredSubspaceSystem K) :
    Nonempty (Core W) := by
  obtain ⟨b, hb⟩ := exists_neighborhood_rank_le W
  exact ⟨⟨b.shukta_witness_of_extremal_flat, ⟨fun ι _ ↦ b.generated_hull_eq_univ_of_range fun S ↦ (hb ι).subset ⟨S, rfl⟩, hK⟩, b.φ, b.pairwise_split,
    fun ι _ S ↦ Set.ext_iff.1 (hb ι) S, b.map_F, b.matrix_map_smul_eq_of_ne_zero⟩⟩
namespace Core
section Field
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} (c : Core W) {Γ : Type}
def levelSliceRel y := RankedSubspaceSystem.mapFiltration c.φ (c.subspaceRank Unit) y
theorem isometry_core_filtration_map : Isometry c.levelSliceRel := RankedSubspaceSystem.isometry_map_filtration _ _
theorem core_map_box x y : c.levelSliceRel (x ⊞₂ y) = c.levelSliceRel x ⊞₂ c.levelSliceRel y := RankedSubspaceSystem.map_filtration_convolution _ _ x y
theorem core_map_smul (t : ℝ≥0) x : c.levelSliceRel (t • x) = t • c.levelSliceRel x := RankedSubspaceSystem.map_filtration_smul _ _ t x
theorem core_map_zero : c.levelSliceRel 0 = 0 := RankedSubspaceSystem.map_filtration_zero _ _
theorem core_map_preserves_pairing_norm x y : conePairing (c.levelSliceRel x) (c.levelSliceRel y) = conePairing x y ∧ radialNorm (c.levelSliceRel x) = radialNorm x :=
  ⟨RankedSubspaceSystem.map_filtration_pairing _ _ x y, by simpa [radialNorm, c.core_map_zero] using c.isometry_core_filtration_map.dist_eq x 0⟩
theorem core_map_preserves_law_mean x : (c.levelSliceRel x).slopeMeasure = x.slopeMeasure ∧ (c.levelSliceRel x).slopeMoment = x.slopeMoment :=
  ⟨RankedSubspaceSystem.map_filtration_slope_measure _ _ x, RankedSubspaceSystem.isometric_hom_map_mean_eq _ _ x⟩
theorem core_map_action (g : DigitRenamingGroup) x : c.levelSliceRel (g • x) = g • c.levelSliceRel x := c.g g x
theorem core_map_partitionFiltration {Z : DigitSampleSpace → Γ} (h : Loc Z) : c.levelSliceRel (kernelPartitionFiltration c.W' Z) = kernelPartitionFiltration W Z := c.F _ (kernel_partition_admissible_of_local h)
end Field
variable {p} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} (c : Core W)
end Core

end Shukta.DigitFiltrations
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone

section Exact
variable {L} [NormalizedCompleteValuedLattice L]

private theorem bounded_slope_range_iff_closed_interval {z : ValuedFiltration L} {R} : HasBoundedSlopeRange z R ↔ z.HasPrimeSupportInClosedInterval R :=
  ⟨fun h ↦ ⟨fun _ ha ↦ top_unique (h.1.symm.le.trans (z.anti ha)), h.2⟩,
    fun h ↦ ⟨h.low _ le_rfl, h.high⟩⟩
theorem HasBoundedSlopeRange.mono {z : ValuedFiltration L} {R R' : ℝ} (h : HasBoundedSlopeRange z R) (hR : R ≤ R') : HasBoundedSlopeRange z R' :=
  bounded_slope_range_iff_closed_interval.2 ((bounded_slope_range_iff_closed_interval.1 h).mono hR)
theorem HasBoundedSlopeRange.radius_nonneg_of_mass_one {z : ValuedFiltration L} {R} (h : HasBoundedSlopeRange z R) (hL : totalValuation L = 1) : 0 ≤ R := by
  by_contra hR
  have e := h.2 (-R) (by linarith)
  rw [h.1] at e
  exact one_ne_zero (hL.symm.trans (show totalValuation L = 0 by rw [totalValuation, e, NormalizedCompleteValuedLattice.val_bot]))
theorem HasBoundedSlopeRange.radial_norm_le_support_radius {z : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange z R) (hL : totalValuation L = 1) :
    radialNorm z ≤ R ∧ |z.slopeMoment| ≤ R := by
  have hn := (bounded_slope_range_iff_closed_interval.1 h).radial_norm_le_support_radius (h.radius_nonneg_of_mass_one hL) hL.le
  exact ⟨hn, (ValuedFiltration.abs_slope_moment_le_radial_norm hL z).trans hn⟩
theorem HasBoundedSlopeRange.smul {z : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange z R) (c : ℝ≥0) : HasBoundedSlopeRange (c • z) (c * R) :=
  bounded_slope_range_iff_closed_interval.2 ((bounded_slope_range_iff_closed_interval.1 h).smul c)
theorem HasBoundedSlopeRange.translateLevels {z : ValuedFiltration L} {R} (h : HasBoundedSlopeRange z R) c :
    HasBoundedSlopeRange (z.translateLevels c) (R + |c|) := by
  refine ⟨?_, fun a ha ↦ ?_⟩ <;> rw [ValuedFiltration.step_translate_levels]
  exacts [top_unique (h.1.symm.le.trans (z.anti (by grind))),
    h.2 _ (by grind)]
open ValuedFiltration in
theorem HasBoundedSlopeRange.box {y z : ValuedFiltration L} {R R'} (h : HasBoundedSlopeRange y R) (h' : HasBoundedSlopeRange z R') :
    HasBoundedSlopeRange (y ⊞₂ z) (R + R') := by
  refine ⟨top_unique ?_, fun a ha ↦ bot_unique ?_⟩
  · simpa [h.1, h'.1, add_comm] using step_inf_le_box_step_add y z (-R) (-R')
  refine (box_step_le_of_step_inf_le (z := const (R + R')) (fun b c ↦ ?_) a).trans
    (step_const_eq_bot_of_lt ha).le
  rcases lt_or_ge R b with hb | hb
  · simp [h.2 b hb]
  rcases lt_or_ge R' c with hc | hc
  · simp [h'.2 c hc]
  simp [step_const_eq_top_of_le (by linarith : b + c ≤ R + R')]
theorem truncate_has_bounded_slope_range (a : ℝ≥0) (z : ValuedFiltration L) : HasBoundedSlopeRange (z.truncateRange a) a :=
  bounded_slope_range_iff_closed_interval.2 (ValuedFiltration.bounded_support_truncate_range z a)
theorem HasBoundedSlopeRange.truncate_range_eq_self_of_bounded {z : ValuedFiltration L} {a : ℝ≥0} (h : HasBoundedSlopeRange z a) : z.truncateRange a = z :=
  (bounded_slope_range_iff_closed_interval.1 h).truncate_range_eq_self_of_bounded
theorem centered_dist_le_dist (hL : totalValuation L = 1) y {x : ValuedFiltration L} (hx : x.slopeMoment = 0) :
    dist y.centerBySlopeMoment x ≤ dist y x ∧ |y.slopeMoment| ≤ dist y x := by
  have hc : x.centerBySlopeMoment = x := by simp_all [ValuedFiltration.centerBySlopeMoment]
  have d := ValuedFiltration.centered_dist_le_dist hL y x
  have e := ValuedFiltration.dist_sq_eq_centered_add_mean_diff hL y x
  rw [hc] at d e
  exact ⟨d, abs_le_of_sq_le_sq (by simp_all) dist_nonneg⟩
private theorem sq_positive_tail_le_scaled_even_pow {a} (ha : 0 < a) {k} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (by linarith), zero_pow two_ne_zero, pow_mul t]
    positivity
  have h1 : 1 ≤ t ^ 2 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs t]
  calc _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) := by
        rw [max_eq_left (by linarith), mul_div_cancel₀ _ (by positivity)]
        nlinarith [sq_abs t]
    _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) ^ k := by bound
    _ = _ := by ring
theorem HasGaussianEvenMomentBounds.opposite_truncation_dist_eq {L : Type} [NormalizedCompleteValuedLattice L] {x : ValuedFiltration L} (h : HasGaussianEvenMomentBounds x) {σ : ℝ} (hσ : radialNorm x ≤ σ)
    {a} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    dist x (x.truncateRange a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  obtain ⟨hint, hDualQuadForm⟩ := h k
  rw [ValuedFiltration.dist_truncate_sq_eq_tail_integral]
  calc _ ≤ ∫ t, (a : ℝ) ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.slopeMeasure :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (hint.const_mul _)
          (.of_forall (sq_positive_tail_le_scaled_even_pow ha hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * (((2 * k) ^ k : ℕ) * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        refine hDualQuadForm.trans (mul_le_mul ?_ (pow_le_pow_left₀ (radial_norm_nonneg x) hσ _)
          (pow_nonneg (radial_norm_nonneg x) _) (by positivity))
        exact_mod_cast doubleFactorial_odd_le_pow k
    _ = _ := by push_cast
                ring

end Exact

section Model
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}

theorem realization_has_gaussian_moment_bounds {x} (h : x.HasFiniteFiltrationSupport) : HasGaussianEvenMomentBounds (W.F x) := by
  have hm : AEMeasurable (fun z : ℝ ↦ x.norm * z) (ProbabilityTheory.gaussianReal 0 1) :=
    by fun_prop
  intro k
  rw [(ValuedFiltration.slope_measure_eq_of_real_Ici _ fun b ↦ by
      rw [map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
      exact (W.realization_step_rank_eq_gaussian h b).symm), ((W.realization_mean_zero_and_norm h).2)]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (continuous_pow _).aestronglyMeasurable hm]
    simpa [Function.comp_def, mul_pow] using
      (integrable_pow_standard_gaussian (2 * k)).const_mul (x.norm ^ (2 * k))
  · rw [integral_map hm (continuous_pow _).aestronglyMeasurable]
    simp_rw [mul_pow]
    rw [integral_const_mul, standard_gaussian_even_moment, mul_comm]
theorem digit_complement_input_admissible (I : Finset RichIndex) : (IndexedPartitionFiltration.negUnitStepFiltration ⊤ I).HasFiniteFiltrationSupport := ⟨I, IndexedPartitionFiltration.isSupported_negUnitStep le_top⟩
/-- The complement filtration satisfies Gaussian even moment bounds and its squared norm is the entropy of the coordinate partition. -/
theorem digit_complement_moments_norm_sq (I : Finset RichIndex) : HasGaussianEvenMomentBounds (digitSupportComplement W I) ∧ radialNorm (digitSupportComplement W I) ^ 2 = H (restrictDigitCoordinates I) := by
  refine ⟨realization_has_gaussian_moment_bounds (digit_complement_input_admissible I), ?_⟩
  rw [← norm_sq_partitionFiltration (W := W) (⟨I, by intro ω ω' hω
                                                     grind [restrictDigitCoordinates]⟩), kernelPartitionFiltration, ker_restrict_digit_coordinates]
  exact congrArg (· ^ 2) (opposite_box_norm_pairing_dist (W.box_complement_of_support_pair I)).1
open ValuedFiltration in
/-- A rank-preserving order map preserving top transports both bounded slope ranges and slope-grid constraints. -/
theorem map_preserves_slope_range_grid {L L'} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L'] (f : L →o L')
    statusFlagWeight ht {u} {δ R} :
    (HasBoundedSlopeRange u R → HasBoundedSlopeRange (mapValuationPreserving f statusFlagWeight ht u) R) ∧
      (HasSlopeGrid u δ R → HasSlopeGrid (mapValuationPreserving f statusFlagWeight ht u) δ R) := by
  have r : HasBoundedSlopeRange u R → HasBoundedSlopeRange (mapValuationPreserving f statusFlagWeight ht u) R := fun h ↦
    ⟨by rw [step_map_valuation_preserving, h.1, ht], fun a ha ↦ by
      rw [step_map_valuation_preserving, h.2 a ha]
      exact NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (by rw [statusFlagWeight, NormalizedCompleteValuedLattice.val_bot])⟩
  exact ⟨r, fun h ↦ ⟨fun a ↦ congrArg f (h.1 a), r h.2⟩⟩

end Model

variable {A : ArithmeticShukta}


structure IsRat (d : ShuktaDegree A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.IsFinitelyGeneratedFiltration y
  mean : y.slopeMoment = 0
  range : HasBoundedSlopeRange y R
  ht : d.D y ≤ B












variable {d : ShuktaDegree A} {C : ℝ}


namespace IsRat
variable {y : A.M.F} {R B : ℝ}







end IsRat


end Shukta.DigitFiltrations
end
end
end
