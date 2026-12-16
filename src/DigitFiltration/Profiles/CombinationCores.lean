module

public import DigitFiltration.Projective.SystemDecomposition
public import RankedSubspace.FilteredSymmetries
public import ShuktaDegree.LatticeDegrees
public import PolynomialFiltration.GeneratedPairings
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import ShuktaDegree.AdelicConstruction
public import ShuktaDegree.Nodes.RationalMatrixBounds
public import DigitFiltration.Profiles.SingleDigitSystems
public import DigitFiltration.Equivariance.PrimePowerActions
import RankedSubspace.IndependentSublattices
public import DigitFiltration.Probability.PartitionComplements
import Filtration.Valued.ConvolutionMoments
import Filtration.Partition.GaussianPairLaws
import Filtration.Valued.StepComparisons
import DigitFiltration.Replication.IndependentCones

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

/-- The filtration has generated steps and is fixed by the stabilizer of the specified variable. -/
def IsGeneratedAndVariableFixed {Γ : Type} (Z : DigitSampleSpace → Γ) y := HasGeneratedFiltrationSteps W y ∧ IsFixedOverVariable Z y

/-- This packages weighted prime-power digit combinations with their Gram formula, equivariance, shear laws, and moment estimates. -/
structure DigitCombinationSystem (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → DigitSampleSpace → ZMod (p ^ n)) → (σ × Λ × Fin n → ℝ≥0) →
    W.M.F
  multiset_combination_add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a b,
    IsLocallyUniform (fun ω α ↦ E α ω) → comb E (a + b) = comb E a ⊞₂ comb E b
  comb_smul_weights : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) (t : ℝ≥0)
    a, IsLocallyUniform (fun ω α ↦ E α ω) → comb E (t • a) = t • comb E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a b,
    IsLocallyUniform (fun ω α ↦ E α ω) →
    conePairing (comb E a) (comb E b) =
      ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowLogWidth η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → DigitSampleSpace → ZMod (p ^ n))
    (i : τ ↪ σ) a, IsLocallyUniform (fun ω α ↦ E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    comb E a = comb (E ∘ i) fun q ↦ a (i q.1, q.2)
  commutes_with_action : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a (g : DigitRenamingGroup),
    IsLocallyUniform (fun ω α ↦ E α ω) → g • comb E a = comb (fun α ↦ E α ∘ g.1.symm) a
  comb_congr_of_digit_congruence : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E E' : σ → DigitSampleSpace → ZMod (p ^ n)) a,
    IsLocallyUniform (fun ω α ↦ E α ω) → IsLocallyUniform (fun ω α ↦ E' α ω) →
    (∀ α l (j : Fin n), a (α, l, j) ≠ 0 →
      ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E α ω - E' α ω) →
    comb E a = comb E' a
  shearTransform : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a (α γ : σ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2), α ≠ γ → IsLocallyUniform (fun ω α ↦ E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω ↦ β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω)
      a = comb E a
  comb_shift_box_partition : ∀ {Δ : Type} (E : DigitSampleSpace → ZMod (p ^ n)) (Z : DigitSampleSpace → Δ) (κ : Δ → ZMod (p ^ n)) a
    (ϱ : ℝ≥0), IsLocallyUniform E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    comb (fun _ : Unit ↦ fun ω ↦ E ω + κ (Z ω)) a ⊞₂ ϱ • kernelPartitionFiltration W Z =
      comb (fun _ : Unit ↦ E) a ⊞₂ ϱ • kernelPartitionFiltration W Z
  mass : ∀ (E : DigitSampleSpace → ZMod (p ^ n)) a, IsLocallyUniform E →
    conePairing (comb (fun _ : Unit ↦ E) a) (kernelPartitionFiltration W E) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * windowLogWidth η
  comb_pairing_joint_partition : ∀ {Δ : Type} (E : DigitSampleSpace → ZMod (p ^ n)) (Z : DigitSampleSpace → Δ) a, IsLocallyUniform E → Indep E Z →
    conePairing (comb (fun _ : Unit ↦ E) a) (kernelPartitionFiltration W fun ω ↦ (E ω, Z ω)) =
      ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * windowLogWidth η
  comb_has_generated_steps : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a,
    IsLocallyUniform (fun ω α ↦ E α ω) → HasGeneratedFiltrationSteps W (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) (Z : DigitSampleSpace → Δ)
    a b (y y' : W.M.F), IsLocallyUniform (fun ω α ↦ E α ω) → Indep (fun ω α ↦ E α ω) Z →
    IsGeneratedAndVariableFixed W Z y → IsGeneratedAndVariableFixed W Z y' →
    dist (comb E a ⊞₂ y) (comb E b ⊞₂ y') ^ 2 = dist (comb E a) (comb E b) ^ 2 + dist y y' ^ 2
  pos : ∀ {Δ : Type} (E : DigitSampleSpace → ZMod (p ^ n)) (Z : DigitSampleSpace → Δ) a (y : W.M.F), IsLocallyUniform E → Loc Z →
    IsGeneratedAndVariableFixed W Z y → 0 ≤ conePairing (comb (fun _ : Unit ↦ E) a) y
  moment : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a (k : ℕ),
    IsLocallyUniform (fun ω α ↦ E α ω) → Integrable (fun t : ℝ ↦ t ^ (2 * k)) (comb E a).slopeMeasure ∧
      ∫ t, t ^ (2 * k) ∂(comb E a).slopeMeasure ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * radialNorm (comb E a) ^ (2 * k)
  comb_dist_le_difference_entropy : ∀ (E E' : DigitSampleSpace → ZMod (p ^ n)) a (ϱ : ℝ≥0), IsLocallyUniform E → IsLocallyUniform E' →
    (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _ : Unit ↦ E) a) (comb (fun _ : Unit ↦ E') a) ≤
      4 * ϱ * √(H fun ω ↦ E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a,
    IsLocallyUniform (fun ω α ↦ E α ω) → (comb E a).slopeMoment = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a
    (β : σ → (ZMod (p ^ n))ˣ), IsLocallyUniform (fun ω α ↦ E α ω) → comb (fun α ω ↦ β α * E α ω) a = comb E a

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
  exacts [top_unique (h.1.symm.le.trans (z.anti (by linarith [neg_abs_le c]))),
    h.2 _ (by linarith [le_abs_self c])]
open ValuedFiltration in
theorem HasBoundedSlopeRange.box {y z : ValuedFiltration L} {R R'} (h : HasBoundedSlopeRange y R) (h' : HasBoundedSlopeRange z R') :
    HasBoundedSlopeRange (y ⊞₂ z) (R + R') := by
  refine ⟨top_unique ?_, fun a ha ↦ bot_unique ?_⟩
  · simpa [h.1, h'.1, neg_add_rev, add_comm] using step_inf_le_box_step_add y z (-R) (-R')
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
  have hc : x.centerBySlopeMoment = x := by rw [ValuedFiltration.centerBySlopeMoment, hx, neg_zero, ValuedFiltration.translate_levels_zero]
  have d := ValuedFiltration.centered_dist_le_dist hL y x
  have e := ValuedFiltration.dist_sq_eq_centered_add_mean_diff hL y x
  rw [hc] at d e; rw [hx, sub_zero] at e
  exact ⟨d, abs_le_of_sq_le_sq (by linarith [sq_nonneg (dist y.centerBySlopeMoment x)]) dist_nonneg⟩
private theorem sq_positive_tail_le_scaled_even_pow {a} (ha : 0 < a) {k} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (by linarith), zero_pow two_ne_zero, pow_mul t]; positivity
  have h1 : 1 ≤ t ^ 2 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  calc _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) := by
        rw [max_eq_left (by linarith), mul_div_cancel₀ _ (by positivity)]
        nlinarith [abs_nonneg t, sq_abs t]
    _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) ^ k := by gcongr; exact le_self_pow₀ h1 (by omega)
    _ = _ := by rw [div_pow, ← pow_mul, ← pow_mul]; ring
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
    _ = _ := by push_cast; simp only [div_pow, mul_pow, ← pow_mul]; ring

end Exact

section Model
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}

theorem realization_has_gaussian_moment_bounds {x} (h : x.HasFiniteFiltrationSupport) : HasGaussianEvenMomentBounds (W.F x) := by
  have hn := (W.realization_mean_zero_and_norm h).2
  have hm : AEMeasurable (fun z : ℝ ↦ x.norm * z) (ProbabilityTheory.gaussianReal 0 1) :=
    (measurable_const_mul _).aemeasurable
  have hMeasureSliceBounds : (W.F x).slopeMeasure = (ProbabilityTheory.gaussianReal 0 1).map fun z ↦ x.norm * z :=
    ValuedFiltration.slope_measure_eq_of_real_Ici _ fun b ↦ by
      rw [map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
      exact (W.realization_step_rank_eq_gaussian h b).symm
  intro k
  rw [hMeasureSliceBounds, hn]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (continuous_pow _).aestronglyMeasurable hm]
    simpa [Function.comp_def, mul_pow] using
      (integrable_pow_standard_gaussian (2 * k)).const_mul (x.norm ^ (2 * k))
  · rw [integral_map hm (continuous_pow _).aestronglyMeasurable]
    simp_rw [mul_pow]; rw [integral_const_mul, standard_gaussian_even_moment, mul_comm]
theorem digit_complement_input_admissible (I : Finset RichIndex) : (IndexedPartitionFiltration.negUnitStepFiltration ⊤ I).HasFiniteFiltrationSupport := ⟨I, IndexedPartitionFiltration.isSupported_negUnitStep le_top⟩
/-- The complement filtration satisfies Gaussian even moment bounds and its squared norm is the entropy of the coordinate partition. -/
theorem digit_complement_moments_norm_sq (I : Finset RichIndex) : HasGaussianEvenMomentBounds (digitSupportComplement W I) ∧ radialNorm (digitSupportComplement W I) ^ 2 = H (restrictDigitCoordinates I) := by
  refine ⟨realization_has_gaussian_moment_bounds (digit_complement_input_admissible I), ?_⟩
  have hl : Loc (restrictDigitCoordinates I) := ⟨I, by intro ω ω' hω; exact funext fun n ↦ hω n n.2⟩
  rw [← norm_sq_partitionFiltration (W := W) hl, kernelPartitionFiltration, ker_restrict_digit_coordinates]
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

abbrev HasUniformShuktaDegreeBounds (d : ShuktaDegree A) C := d.HasUniformShuktaDegreeBounds C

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
