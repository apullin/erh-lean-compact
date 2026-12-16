module

public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Shukta.AnalyticPrerequisites
public import NumberFieldTransfer.Scalars.PrimeComponents
public import NumberFieldTransfer.Sampling.TranslatedBoxes
public import PrimeEstimate.QuarticSmoothing
public import Amplification.Theta.ProfileInterlacing
import Filtration.Partition.GaussianPairLaws
public import Amplification.Windows.InterpolationScales
import Filtration.Valued.StepComparisons

/-! Constructs rational approximations to box sums and partition projections with controlled degree, reduction error, and exceptional prime weight. -/

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem indep_focus_of_reassociated_coords {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : modularBasisCoordinates D q) :
    ρ (liftModularBasisVector b x) = ∑ j, (((x j).val : ℕ) : ZMod m) * ρ (b j) := by
  show ρ (∑ c, ((x c).val : ℤ) • b c) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul]
  push_cast
  rfl

/-- Independence yields a residue shift satisfying the interval comparison bound. -/
theorem exists_residue_shift_of_indep {q : ℕ} [NeZero m] [NeZero q] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) {Δ : Type}
    {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) (hXZ : Indep X Z) (hm : m ≤ q) :
    ∃ E : DigitSampleSpace → ZMod m, IsLocallyUniform E ∧ Indep E Z ∧ uniformEventProb (fun ω ↦ E ω ≠ ρ (liftModularBasisVector b (X ω))) ≤ (m : ℝ) / q := by
  obtain ⟨j₀, hu⟩ := hρ
  have hSumOrderOrCompatibility :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hX (Equiv.piSplitAt j₀ fun _ ↦ ZMod q)
  obtain ⟨hY, _, hFocusIndependentOfOtherCoords⟩ := locally_uniform_pair_iff.1 hSumOrderOrCompatibility
  have hFocusOtherCoordsIndependentOfNoise :=
    hXZ.mono (fun ω ω' h ↦ congrArg (fun x : modularBasisCoordinates D q ↦ (x j₀, fun i : {i // i ≠ j₀} ↦ x i.1)) h)
      (DigitProbabilityLemmas.determined_by_refl Z)
  have hFocusIndependentOfOtherCoordsNoise := (Indep.box_assoc_on_compatible_points hFocusOtherCoordsIndependentOfNoise.symm hFocusIndependentOfOtherCoords).2
  obtain ⟨E', hPointwiseCompatibility, hIntervalLabelIndependent, hRequiredEstimate⟩ := DigitProbability.exists_interval_subspace_order_map hm hY hFocusIndependentOfOtherCoordsNoise
  have hs := Indep.shearTransform hPointwiseCompatibility hIntervalLabelIndependent fun w : Δ × ({i // i ≠ j₀} → ZMod q) ↦
    (Units.mulRight hu.unit).trans
      (Equiv.addRight (∑ i : {i // i ≠ j₀}, (((w.2 i).val : ℕ) : ZMod m) * ρ (b i.1)))
  refine ⟨_, hs.1, hs.2.mono (DigitProbabilityLemmas.determined_by_refl _) (DigitProbabilityLemmas.determined_by_pair_left _ _), ?_⟩
  refine (DigitProbability.uniform_event_prob_mono fun ω hω ↦ ?_).trans hRequiredEstimate
  intro heq
  apply hω
  rw [indep_focus_of_reassociated_coords, Fintype.sum_eq_add_sum_subtype_ne _ j₀, ← heq]
  simp [IsUnit.unit_spec]

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas ShuktaAnalysis.Field

namespace ModularPivotCoupling

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

def joinResidueQuotient (c : ZMod m × Fin (q / m)) := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
theorem join_residue_quotient_lt (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := ZMod.val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
theorem join_residue_quotient_val (c : ZMod m × Fin (q / m)) : (joinResidueQuotient c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold joinResidueQuotient
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((join_residue_quotient_lt c).trans_le (Nat.div_mul_le_self q m))]

end Split

def cellGradeComplement {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} (r : D → ZMod m) (j : D)
    (y : {c // c ≠ j} → ZMod q) : ZMod m :=
  ∑ c : {c // c ≠ j}, ((y c).val : ZMod m) * r c.1

/-- Reconstructs a modular basis vector by solving for its pivot residue and retaining its quotient block and other coordinates. -/
def restorePivotCoordinate {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} [NeZero m] [NeZero q] (r : D → ZMod m) (j : D)
    (u : (ZMod m)ˣ) (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) : D → ZMod q :=
  fun c ↦ if h : c = j then joinResidueQuotient ((p.1 - cellGradeComplement r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), p.2.1) else p.2.2 ⟨c, h⟩

section UnitPivotRecovery
variable {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} [NeZero m] [NeZero q] (r : D → ZMod m) (j : D)
  (u : (ZMod m)ˣ)

theorem restore_pivot_at_pivot (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) :
    restorePivotCoordinate r j u p j = joinResidueQuotient ((p.1 - cellGradeComplement r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), p.2.1) := by
  simp [restorePivotCoordinate]

theorem restore_pivot_at_other_coordinate (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) (c : {c // c ≠ j}) :
    restorePivotCoordinate r j u p c.1 = p.2.2 c := by
  simp [restorePivotCoordinate, c.2]

theorem weighted_sum_restore_pivot_eq (hj : r j = u) (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) :
    ∑ c, ((restorePivotCoordinate r j u p c).val : ZMod m) * r c = p.1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j, restore_pivot_at_pivot]
  simp only [restore_pivot_at_other_coordinate, join_residue_quotient_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val, hj]
  change (p.1 - cellGradeComplement r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (u : ZMod m) + cellGradeComplement r j p.2.2 = p.1
  rw [mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]

theorem restore_pivot_coordinate_injective (hj : r j = u) : Function.Injective (restorePivotCoordinate (q := q) r j u) := by
  intro p p' h
  have h1 : p.1 = p'.1 := by rw [← weighted_sum_restore_pivot_eq r j u hj p, ← weighted_sum_restore_pivot_eq r j u hj p', h]
  have h3 : p.2.2 = p'.2.2 := by
    funext c
    have := congrFun h c.1
    rwa [restore_pivot_at_other_coordinate, restore_pivot_at_other_coordinate] at this
  have h2 : p.2.1 = p'.2.1 := by
    have hj' := congrFun h j
    rw [restore_pivot_at_pivot, restore_pivot_at_pivot, h1, h3] at hj'
    have statusFlagWeight := congrArg ZMod.val hj'
    rw [join_residue_quotient_val, join_residue_quotient_val] at statusFlagWeight
    dsimp only at statusFlagWeight
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (by omega)
  exact Prod.ext h1 (Prod.ext h2 h3)

end UnitPivotRecovery

end ModularPivotCoupling

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsApproximateUniformReduction.mono {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformReduction P n τ E V) (hτ : τ ≤ τ') :
    w.IsApproximateUniformReduction P n τ' E V :=
  by grind [IsApproximateUniformReduction]

theorem IsApproximateUniformReduction.unitIntervalMeasure {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformReduction P n τ E V) : IsLocallyUniform E :=
  h.1

/-- Two uniform approximations to the same residue target differ with probability at most the sum of their mismatch bounds. -/
theorem IsApproximateUniformReduction.event_prob_ne_le_of_approx_reductions {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E E' : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformReduction P n τ E V) (h' : w.IsApproximateUniformReduction P n τ' E' V) :
    uniformEventProb (fun o ↦ E o ≠ E' o) ≤ τ + τ' := by
  calc uniformEventProb (fun o ↦ E o ≠ E' o) = digitProductMeasure.real {o | E o ≠ E' o} := rfl
    _ ≤ digitProductMeasure.real ({o | E o ≠ w.readIndexedCoordinate P n (V o)} ∪ {o | E' o ≠ w.readIndexedCoordinate P n (V o)}) := measureReal_mono (by
    grind)
    _ ≤ digitProductMeasure.real {o | E o ≠ w.readIndexedCoordinate P n (V o)} + digitProductMeasure.real {o | E' o ≠ w.readIndexedCoordinate P n (V o)} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

/-- A modular lift admits an approximately matching uniform residue variable with a quantitative error bound. -/
theorem exists_approx_uniform_reduction (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) :
    ∃ E : DigitSampleSpace → ZMod ((P : ℕ) ^ n),
      w.IsApproximateUniformReduction P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X o)) := by
  simp only [IsApproximateUniformReduction, w.prime_power_residue_eq_tower_hom hP]
  by_cases hm : (P : ℕ) ^ n ≤ q
  · obtain ⟨E, hE, -, h⟩ := exists_residue_shift_of_indep _ _ (by simpa only [w.prime_power_residue_eq_tower_hom hP] using w.exists_basis_residue_is_unit hP β n)
      hX (DigitProbability.local_const_variable ()) (DigitProbability.indep_const_of_local hX.1) hm
    exact ⟨E, hE, h⟩
  · obtain ⟨E, -, -, hE, -⟩ := exists_fresh_uniform_block (ZMod ((P : ℕ) ^ n)) ∅
    exact ⟨E, hE, (finite_entropy_formula _).trans ((one_le_div (Nat.cast_pos.2 (NeZero.pos q))).2 (by exact_mod_cast (not_le.1 hm).le))⟩

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ModularKernelCoordinates
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_matrix_splitting_of_exactness (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (n c₁ : ℕ) [NeZero c₁] :
    ∃ (ρ' : Type) (_ : Fintype ρ') (_ : DecidableEq ρ') (_ : Nonempty ρ')
      (triple_shift_estimate : ZMod ((P : ℕ) ^ (n + 1)) × ρ' ≃ modularBasisCoordinates w.D (c₁ * (P : ℕ) ^ (n + 1))),
      ∀ a r, w.readIndexedCoordinate P (n + 1) (liftModularBasisVector (w.binaryFormBasisPolynomial β) (triple_shift_estimate (a, r))) = a := by
  classical
  have : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  obtain ⟨j, hj⟩ := w.exists_basis_residue_is_unit hP β (n + 1)
  have hd : c₁ * (P : ℕ) ^ (n + 1) / (P : ℕ) ^ (n + 1) = c₁ := Nat.mul_div_cancel _ (pow_pos P.2.pos _)
  refine ⟨_, inferInstance, inferInstance, ⟨(⟨0, by rw [hd]; exact NeZero.pos c₁⟩, 0)⟩, Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨ModularPivotCoupling.restore_pivot_coordinate_injective (fun c ↦ w.readIndexedCoordinate P (n + 1) (w.binaryFormBasisPolynomial β c)) j hj.unit hj.unit_spec.symm, ?_⟩), fun a r ↦ ?_⟩
  · simp [Fintype.card_congr (Equiv.funSplitAt j _), hd]
    ring
  · rw [w.prime_power_residue_eq_tower_hom hP, indep_focus_of_reassociated_coords]
    simp only [← w.prime_power_residue_eq_tower_hom hP]
    exact ModularPivotCoupling.weighted_sum_restore_pivot_eq _ j hj.unit hj.unit_spec.symm (a, r)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ModularKernelCoordinates
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field

theorem UniformDegreeEstimates.binary_form_basis_height_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {fieldConstant : ℝ} {m0 : ℕ}
    (hL : UniformDegreeEstimates h fieldConstant m0) (τ : L ≃ₐ[ℚ] L) : HasIntegralBasisBounds (h.binaryFormBasisPolynomial τ) fieldConstant := by
  exact
    { one_le := le_trans (by norm_num) hL.hundred
      card_le := hL.generated_integral_le_generic_pairing
      cover := hL.cover τ
      basis_coeff_le_house_bound := fun a j ↦ (hL.house τ a).1 j
      pi_house_le_bound := fun a ↦ (hL.house τ a).2 }

end ShuktaAnalysis.Field
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.WindowShiftHeights
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}

theorem window_shift_scale_pos [NeZero Y] : 0 < w.idealNormRoot Y := Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)) _

theorem house_integral_shift_quotient_le (T : w.TripleDivisorWitness ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : DigitSampleSpace) :
    house ((T.tripleDifferenceQuotient β N' o : 𝓞 L) : L) ≤ w.fieldConstant ^ 4 * ((Y : ℝ) * N') / w.idealNormRoot Y := by
  have house_inv_window_shift_le [NeZero Y] (hc : 0 < w.fieldConstant) : house ((T.H : L)⁻¹) ≤ w.fieldConstant / w.idealNormRoot Y ∧ (T.H : L) ≠ 0 := by
    have hr : 0 < w.idealNormRoot Y := window_shift_scale_pos
    have hH : ∀ φ : L →+* ℂ, w.idealNormRoot Y / w.fieldConstant ≤ ‖φ (T.H : L)‖ := fun φ ↦ by
      rw [div_le_iff₀ hc]
      linarith [(T.emb φ).1]
    refine ⟨?_, ?_⟩
    · rw [house_le_iff_all_embedding_norms (div_nonneg hc.le hr.le)]
      intro φ
      rw [map_inv₀, norm_inv, inv_le_comm₀ (lt_of_lt_of_le (div_pos hr hc) (hH φ)) (div_pos hc hr), inv_div]
      simp_all
    · intro h0
      have h1 := hH (Classical.arbitrary (InfinitePlace L)).embedding
      rw [h0, map_zero, norm_zero] at h1
      linarith [div_pos hr hc]
  have house_paired_input_diff_le [NeZero Y] [NeZero N'] : house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤ w.fieldConstant ^ 2 * ((Y : ℝ) * N') := by
    have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound β
    have hj : ∀ j, (|(w.binaryFormBasisPolynomial β).repr (T.U' β N' o - T.U β N' o) j| : ℝ) ≤ (Y : ℝ) * N' := by
      intro j
      have e1 : (w.binaryFormBasisPolynomial β).repr (T.U' β N' o) j = ((T.secondTripleCoordinates β N' o j).val : ℤ) := basis_repr_lift_modular_vector _ _ _
      have e2 : (w.binaryFormBasisPolynomial β).repr (T.U β N' o) j = ((T.firstTripleCoordinates β N' o j).val : ℤ) := basis_repr_lift_modular_vector _ _ _
      have h1 : ((T.secondTripleCoordinates β N' o j).val : ℝ) < (Y : ℝ) * N' := by
        exact_mod_cast ZMod.val_lt (T.secondTripleCoordinates β N' o j)
      have h2 : ((T.firstTripleCoordinates β N' o j).val : ℝ) < (Y : ℝ) * N' := by
        exact_mod_cast ZMod.val_lt (T.firstTripleCoordinates β N' o j)
      rw [map_sub, Finsupp.sub_apply, e1, e2]
      push_cast
      grind
    refine (hb.pi_house_le_bound _).trans ?_
    calc w.fieldConstant * ∑ j, (|(w.binaryFormBasisPolynomial β).repr (T.U' β N' o - T.U β N' o) j| : ℝ)
        ≤ w.fieldConstant * ∑ _j : w.D, ((Y : ℝ) * N') :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj j) (by linarith [hb.one_le])
      _ = w.fieldConstant * ((Fintype.card w.D : ℝ) * ((Y : ℝ) * N')) := by simp
      _ ≤ w.fieldConstant * (w.fieldConstant * ((Y : ℝ) * N')) := by
          gcongr
          · linarith [hb.one_le]
          · exact hb.card_le
      _ = w.fieldConstant ^ 2 * ((Y : ℝ) * N') := by ring
  classical
  have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound β
  have hc := lt_of_lt_of_le one_pos hb.one_le
  have hr : 0 < w.idealNormRoot Y := window_shift_scale_pos
  obtain ⟨hInverseWindowShiftHouseLe, hOriginOrSign⟩ := house_inv_window_shift_le hc
  unfold ShuktaAnalyticData.TripleDivisorWitness.tripleDifferenceQuotient
  split_ifs with hUnitDiagVal
  · have hspec := hUnitDiagVal.choose_spec
    have hcoe : (((T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) : 𝓞 L) : L) =
        (T.H : L) * ((hUnitDiagVal.choose : 𝓞 L) : L) := (congrArg (fun x : 𝓞 L ↦ (x : L)) hspec).trans rfl
    have ht : ((hUnitDiagVal.choose : 𝓞 L) : L) =
        (T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) := by
      rw [← inv_mul_cancel_left₀ hOriginOrSign ((hUnitDiagVal.choose : 𝓞 L) : L), ← hcoe]
      congr 1
    rw [ht]
    calc house ((T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)))
        ≤ house ((T.H : L)⁻¹) * house ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) :=
          house_mul_le _ _
      _ = house ((T.H : L)⁻¹) * ((T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L)) := by
          rw [house_nat_mul]
      _ ≤ (w.fieldConstant / w.idealNormRoot Y) * (w.fieldConstant * (w.fieldConstant ^ 2 * ((Y : ℝ) * N'))) :=
          mul_le_mul hInverseWindowShiftHouseLe (mul_le_mul T.divisor_multiplier_le_field_constant (house_paired_input_diff_le) (house_nonneg _) hc.le) (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) (div_nonneg hc.le hr.le)
      _ = w.fieldConstant ^ 4 * ((Y : ℝ) * N') / w.idealNormRoot Y := by field_simp
  · have h0 : ((0 : 𝓞 L) : L) = 0 := rfl
    rw [h0]
    simpa [house] using (div_nonneg (mul_nonneg (by positivity) (by positivity)) hr.le)

/-- The basis coefficients of both shift products satisfy a bound with the inverse scale to the two hundredth power. -/
theorem basis_repr_shift_products_le (T : w.TripleDivisorWitness ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ}
    {P : Nat.Primes} (hP : P ∈ ω.S) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hS : 100 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) {u : 𝓞 L}
    (hu : house (u : L) ≤ 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S) (o : DigitSampleSpace) (j : w.D) :
    (|(w.binaryFormBasisPolynomial β).repr (u * T.tripleDifferenceQuotient β N' o) j| : ℝ) ≤ 4 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') ∧
      (|(w.binaryFormBasisPolynomial β).repr ((u + T.u P) * T.tripleDifferenceQuotient β N' o) j| : ℝ) ≤ 4 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') := by
  have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound β
  have hc1 := hb.one_le
  have hc := lt_of_lt_of_le one_pos hc1
  have hr : 0 < w.idealNormRoot Y := window_shift_scale_pos
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hS0 : 0 < S := by linarith
  have hs' : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hParameterLowerBound : (w.fieldSamplingBoxWidth Y S : ℝ) ≤ w.idealNormRoot Y * S⁻¹ ^ 200 := Nat.floor_le (mul_nonneg hr.le (by positivity))
  have hDifferenceQuotientIdentity := house_integral_shift_quotient_le T β (N' := N') o
  have key : ∀ (x : 𝓞 L) (K : ℝ), 0 ≤ K → house (x : L) ≤ K * w.idealNormRoot Y →
      (|(w.binaryFormBasisPolynomial β).repr (x * T.tripleDifferenceQuotient β N' o) j| : ℝ) ≤ w.fieldConstant ^ 5 * K * ((Y : ℝ) * N') := by
    intro x K hK hx
    refine (hb.basis_coeff_le_house_bound _ j).trans ?_
    have hm : ((x * T.tripleDifferenceQuotient β N' o : 𝓞 L) : L) = (x : L) * ((T.tripleDifferenceQuotient β N' o : 𝓞 L) : L) := rfl
    have h1 : house ((x * T.tripleDifferenceQuotient β N' o : 𝓞 L) : L) ≤ (K * w.idealNormRoot Y) * (w.fieldConstant ^ 4 * ((Y : ℝ) * N') / w.idealNormRoot Y) := (house_mul_le _ _).trans (mul_le_mul hx hDifferenceQuotientIdentity (house_nonneg _) (mul_nonneg hK hr.le))
    have h2 : (K * w.idealNormRoot Y) * (w.fieldConstant ^ 4 * ((Y : ℝ) * N') / w.idealNormRoot Y) = w.fieldConstant ^ 4 * K * ((Y : ℝ) * N') := by
      field_simp
    nlinarith
  have hu' : house (u : L) ≤ (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200) * w.idealNormRoot Y := by
    nlinarith
  have hFieldConstantPowFiveLeSeven : w.fieldConstant ^ 5 ≤ w.fieldConstant ^ 7 := by bound
  constructor
  · refine (key u _ (by positivity) hu').trans ?_
    have : w.fieldConstant ^ 5 * (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200) = 3 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 := by ring
    rw [this]
    bound
  · have hsum : house ((u + T.u P : 𝓞 L) : L) ≤ (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) * w.idealNormRoot Y := by
      have ha : ((u + T.u P : 𝓞 L) : L) = (u : L) + (T.u P : L) := rfl
      calc house ((u : L) + (T.u P : L)) ≤ house (u : L) + house (T.u P : L) := house_add_le _ _
        _ ≤ (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200) * w.idealNormRoot Y + S⁻¹ ^ 300 * w.idealNormRoot Y := add_le_add hu' ((T.local_perturbation_house_le P hP).trans (mul_le_mul_of_nonneg_right hζ hr.le))
        _ = _ := by ring
    refine (key _ _ (by positivity) hsum).trans ?_
    have hCombinedDecayBound := mul_le_mul hFieldConstantPowFiveLeSeven hs' (by positivity) (by positivity)
    nlinarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.WindowShiftHeights
end
open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

def intervalMixingProfile (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ → 2 ≤ fixedEntryIndex → Real.log S ≤ fixedEntryIndex → Real.log G ≤ fixedEntryIndex →
    Real.log Y ≤ fixedEntryIndex → 2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k →
    ((k : ℝ) * S) ^ c ≤ lam / k → lam ^ c ≤ Y → lam ^ 3 ≤ G → w.ShiftData ω S n (fun _ : Unit ↦ q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S →
    w.HasValuationTableEntry ω S n (fun _ (_ : Unit) ↦ geometricIteration (triangularSlopeExpression k lam) (1 / (2 * B)) N) β
      (fun _ ↦ q) (N * lam * z * fixedEntryIndex ^ c) (10 * N / S)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.RationalFiltrationReduction
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_const_of_bounded_slope_range {L : Type} [NormalizedCompleteValuedLattice L] {x : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange x R) : x ≤ ValuedFiltration.const R := by
  intro a
  rw [ValuedFiltration.step_const_cut]
  split_ifs with ha
  · simp
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem const_neg_le_of_bounded_slope_range {L : Type} [NormalizedCompleteValuedLattice L] {x : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange x R) : ValuedFiltration.const (-R) ≤ x := by
  intro a
  rw [ValuedFiltration.step_const_cut]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  simp

theorem generic_unit_total_valuation_eq_one (w : ShuktaAnalyticData L) : totalValuation (w.W.M.Sub Unit) = 1 := RankedSubspaceSystem.total_valuation_eq_total_mass.trans w.W.mass

theorem residue_unit_total_valuation_eq_one (w : ShuktaAnalyticData L) (q : LiftedFiltration L) : totalValuation ((w.A.res q.1.P).M.Sub Unit) = 1 :=
  RankedSubspaceSystem.total_valuation_eq_total_mass.trans (w.A.res q.1.P).mass

theorem grid_box_defect_bounds_dist_sq (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {y z : w.W.M.F} (hy : w.IsFinitelyGeneratedFiltration y) (hz : w.IsFinitelyGeneratedFiltration z) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ w.gridBoxReductionDefect p y z R ∧
      dist (w.reduceFiltration p (y ⊞₂ z)) (w.reduceFiltration p y ⊞₂ w.reduceFiltration p z) ^ 2 ≤ 8 * R * w.gridBoxReductionDefect p y z R ∧
        dist y z ^ 2 ≤ dist (w.reduceFiltration p y) (w.reduceFiltration p z) ^ 2 + 8 * R * w.gridBoxReductionDefect p y z R := by
  have reduced_output_dist_sq_le_rank_gain : dist y z ^ 2 = dist (w.reduceFiltration p y) (w.reduceFiltration p z) ^ 2 +
        2 * (conePairing (w.reduceFiltration p y).centerBySlopeMoment (w.reduceFiltration p z).centerBySlopeMoment - conePairing y.centerBySlopeMoment z.centerBySlopeMoment) := by
    obtain ⟨m1, n1⟩ := NumberFieldLocalShuktaData.reduceFiltration_mean_eq (h := w.toNumberFieldLocalShuktaData) p y
    obtain ⟨hAuxiliaryIdentity, hIntermediateEstimate⟩ := NumberFieldLocalShuktaData.reduceFiltration_mean_eq (h := w.toNumberFieldLocalShuktaData) p z
    rw [ValuedFiltration.centered_innerProd_eq_sub_means (residue_unit_total_valuation_eq_one w p), ValuedFiltration.centered_innerProd_eq_sub_means (generic_unit_total_valuation_eq_one w), m1, hAuxiliaryIdentity]
    unfold conePairing
    grind
  have e := NumberFieldLocalShuktaData.grid_box_defect_pairing_formula (h := w.toNumberFieldLocalShuktaData) (p := p) hy hz hR
  have i := NumberFieldLocalShuktaData.centered_pairing_le_residue_pairing (h := w.toNumberFieldLocalShuktaData) p y z
  have d := reduced_output_dist_sq_le_rank_gain
  have s := sq_nonneg (dist (w.reduceFiltration p (y ⊞₂ z)) (w.reduceFiltration p y ⊞₂ w.reduceFiltration p z))
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 (by linarith), by linarith, by linarith⟩

def baseLocalPointFamily (w : ShuktaAnalyticData L) : w.PrimeLocalPointFamily := ⟨∅, fun _ ↦ ShiftedLatticeFiltration.o, fun q ↦ (w.toPlaceEmbedding q).defect_base_pow_eq_zero⟩

theorem finitely_generated_of_shift (w : ShuktaAnalyticData L) {y : w.W.M.F} (hy : w.IsFinitelyGeneratedFiltration y) (c : ℝ) : w.IsFinitelyGeneratedFiltration (y.translateLevels c) := by
  refine ⟨hy.1.subset ?_, fun a ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩
    simp
  · exact hy.2 (a - c)

theorem reduced_subspace_hom_eq_reduce (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (y : w.W.M.F) :
    w.reducedSubspaceHom P y = w.reduceFiltration (w.selectedPair P hP) y := by
  unfold ShuktaAnalyticData.reducedSubspaceHom ShuktaAnalyticData.selectedPair
  simp_all

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.RationalFiltrationReduction
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis.RationalFiltrationReduction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace RationalBoxApproximation

theorem rational_filtration_comparison (w : ShuktaAnalyticData L) (y : w.W.M.F) (c : ℝ) : w.numberFieldFiltrationDegree (y.translateLevels c) = w.numberFieldFiltrationDegree y := by
  simp [Ext.numberFieldFiltrationDegree]
  rw [integral_sub_right_eq_self (fun a ↦ w.normalizedLevelObjective (y.step a)) c]

/-- A rational filtration admits a bounded grid approximation lying below it and above its downward shift, with degree and mean control. -/
theorem exists_grid_approx_below_rational (w : ShuktaAnalyticData L) {y : w.W.M.F} {R B δ : ℝ} (hy : w.IsRat y R B) (hδ : 0 < δ) :
    ∃ y', w.IsFinitelyGeneratedFiltration y' ∧ IsBoundedGridFiltration y' δ (R + 2 * δ) ∧ w.numberFieldFiltrationDegree y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.slopeMoment| ≤ 2 * δ ∧
      y.translateLevels (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm := generic_unit_total_valuation_eq_one w
  obtain ⟨θ, hθ, hD⟩ := Ext.filtration_comparison_bound (h := w.toExt) hy.fin hδ
  have hdist : dist ((y.discretizeLevels δ θ hδ).translateLevels (-θ)) y ≤ 2 * δ := by
    have h1 := ValuedFiltration.dist_translate_self_of_total_val_one hm (y.discretizeLevels δ θ hδ) (-θ)
    have h2 := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.discretizeLevels δ θ hδ).translateLevels (-θ)) (y.discretizeLevels δ θ hδ) y
    rw [dist_comm (y.discretizeLevels δ θ hδ) y] at h3
    grind
  refine ⟨(y.discretizeLevels δ θ hδ).translateLevels (-θ), finitely_generated_of_shift w (Ext.finitely_generated_discretize (h := w.toExt) hδ hy.fin) _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a ↦ ?_, ?_, fun a ha ↦ ?_⟩
    · simp 
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · refine top_le_iff.1 ?_
      calc (⊤ : w.W.M.Sub Unit) = y.step (-R) := hy.range.1.symm
        _ ≤ _ := y.anti ?_
      have h := Int.ceil_lt_add_one (-(R + 2 * δ) / δ)
      have h' := mul_lt_mul_of_pos_left h hδ
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
      grind
    · apply hy.range.2
      have h := Int.le_ceil (a / δ)
      have h' := mul_le_mul_of_nonneg_left h hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h'
      grind
  · rw [rational_filtration_comparison]
    exact hD.trans hy.ht
  · exact ((DigitFiltrations.centered_dist_le_dist hm _ hy.mean).2).trans hdist
  · intro a
    apply y.anti
    have h := Int.ceil_lt_add_one (a / δ)
    have h' := mul_lt_mul_of_pos_left h hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
    grind
  · intro a
    apply y.anti
    have h := Int.le_ceil (a / δ)
    have h' := mul_le_mul_of_nonneg_left h hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h'
    grind

/-- The normalized degree budget bounds exceptional prime weight by the tolerance when the prime-weight scale is sufficiently large. -/
theorem exception_weight_ratio_le_tolerance {S δ ρ B B' L c d Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hRhoNonneg : 0 < ρ)
    (hChosenRadiusSmall : ρ ≤ 2 * S) (hB0 : 0 ≤ B) (hSecondDegreeBoundNonneg : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (hZeroTermFiniteOrScalePos : 0 ≤ L)
    (hL : L ≤ 3 * Real.log S) (hc0 : 0 ≤ c) (hc : c ≤ S) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ S) (hΛ : S ^ 10 ≤ Λ) :
    d * (B + B' + c * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ
                             linarith
  have hPenaltyNonneg := lt_of_lt_of_le (by positivity) hΛ
  have hLogarithmicScaleBound : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have hGridLogProductBound : c * ρ * L ≤ S * (2 * S) * (3 * S) :=
    by bound
  have hExtendedConstraint : S ≤ S ^ 3 := by bound
  have hN : B + B' + c * ρ * L ≤ 8 * S ^ 3 := by linarith
  have hScalarNeZero : 0 ≤ B + B' + c * ρ * L := by positivity
  have hDivisorStep := mul_le_mul hd hN hScalarNeZero hS0.le
  have hScaledDegreeBudgetNonneg := mul_nonneg hDenominatorCondition hScalarNeZero
  have a1 : 32 * ρ * (d * (B + B' + c * ρ * L)) ≤ 32 * (2 * S) * (S * (8 * S ^ 3)) :=
    by nlinarith
  have h2 := pow_le_pow_left₀ (by norm_num) hS 2
  have a3 : 512 * S ^ 5 ≤ S ^ 7 := by
    calc 512 * S ^ 5 ≤ S ^ 2 * S ^ 5 := by bound
      _ = S ^ 7 := by ring
  have hPairingSelfFormula : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := by bound
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := by simp_all
      _ = δ ^ 3 * Λ := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  linarith

end RationalBoxApproximation

open RationalBoxApproximation in
set_option maxHeartbeats 400000 in
/-- Two rational filtrations admit a rational box approximation with slope control and simultaneous reduction estimates outside a small exceptional set. -/
theorem exists_rational_box_with_slope_shift (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.fieldConstant ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S)
    (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.fieldConstant * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      IsWithinSlopeShift (R' + δ) v y ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P ↦ dist (w.reducedSubspaceHom P v) (w.reducedSubspaceHom P y ⊞₂ w.reducedSubspaceHom P z) ≤ δ ∧
        dist y z ≤ dist (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P z) + δ := by
  have enlarged_radius_and_grid_log_bounds (hZeroCondition : 0 ≤ R) (hSecondRadiusNonneg : 0 ≤ R') : max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
        Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
    have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
    have hmax : max R R' ≤ R + R' := by simp_all
    have hMaxRadiusLeScale := max_le hR hR'
    refine ⟨by linarith, by linarith, ?_⟩
    have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ (by linarith)] at hδ
                               linarith
    calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
          Real.log_le_log (by positivity) (by
      rw [div_le_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left hSd (by positivity)
      nlinarith)
      _ = 3 * Real.log S := by rw [Real.log_pow]
                               norm_num
  have base_point_adjusted_degree_eq (x : w.W.M.F) : w.localPointAdjustedFiltrationDegree (baseLocalPointFamily w) x = w.numberFieldFiltrationDegree x := by
    simp [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, baseLocalPointFamily]
  classical
  have hS0 : 0 < S := by linarith
  have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
  have hm := generic_unit_total_valuation_eq_one w
  have hZeroCondition := hy.range.radius_nonneg_of_mass_one hm
  have hSecondRadiusNonneg := hz.range.radius_nonneg_of_mass_one hm
  have hB0 := (Ext.number_field_filtration_degree_nonneg (h := w.toExt) hy.fin).trans hy.ht
  have hSecondDegreeBoundNonneg := (Ext.number_field_filtration_degree_nonneg (h := w.toExt) hz.fin).trans hz.ht
  have hc0 : 0 ≤ w.fieldConstant := le_trans (by norm_num) w.uniform_field_degree_estimates.hundred
  have hdc := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing
  obtain ⟨hEnlargedRadiusBound, hChosenRadiusSmall, log_node_abs_le_sq⟩ := enlarged_radius_and_grid_log_bounds hZeroCondition hSecondRadiusNonneg
  have hDenominatorCondition : 0 < δ / 40 := by positivity
  obtain ⟨y', hLeftFiltrationGenerated, my, hFirstGridDistanceLe, second_degree_le, hSecondCoordinateFormula, ly, uy⟩ := exists_grid_approx_below_rational w hy hDenominatorCondition
  obtain ⟨z', hRightFiltrationGenerated, hGridBound, hGridDegreeLe, hTestDistTendstoZero, hForwardImageEq, hSecondApproxShiftLower, hSecondApproxLeOriginal⟩ := exists_grid_approx_below_rational w hz hDenominatorCondition
  have hTruncationLength := le_max_left R R'
  have hSecondRadiusLeMax := le_max_right R R'
  generalize chosenRhoDef : max R R' + 2 * (δ / 40) = ρ at hEnlargedRadiusBound hChosenRadiusSmall log_node_abs_le_sq
  have hFirstApproxOnCommonGrid : IsBoundedGridFiltration y' (δ / 40) ρ := ⟨my.1, top_le_iff.1 (my.2.1.symm.trans_le (y'.anti (by linarith))),
    fun a ha ↦ my.2.2 a (by linarith)⟩
  have hSecondApproxOnCommonGrid : IsBoundedGridFiltration z' (δ / 40) ρ := ⟨hGridBound.1, top_le_iff.1 (hGridBound.2.1.symm.trans_le (z'.anti (by linarith))),
    fun a ha ↦ hGridBound.2.2 a (by linarith)⟩
  have hyr : HasBoundedSlopeRange y' (R + 2 * (δ / 40)) := ⟨my.2.1, my.2.2⟩
  have hzr : HasBoundedSlopeRange z' (R' + 2 * (δ / 40)) := ⟨hGridBound.2.1, hGridBound.2.2⟩
  have hGridMeshLeRadius : δ / 40 ≤ ρ := by linarith
  have hDiscretizationRadiusPos := lt_of_lt_of_le hDenominatorCondition hGridMeshLeRadius
  have fb := Ext.pairing_add_inner_le_pairing_box (h := w.toExt) hLeftFiltrationGenerated hRightFiltrationGenerated
  have key : ∀ s : Finset (LiftedFiltration L), w.numberFieldFiltrationDegree (y' ⊞₂ z') + ∑ q ∈ s, w.normalizedPrimeLogWeight q * w.gridBoxReductionDefect q y' z' ρ ≤
      B + B' + w.fieldConstant * ρ * Real.log (2 * ρ / (δ / 40)) := by
    intro s
    have k := w.uniform_field_degree_estimates.box y' z' (δ / 40) ρ hDenominatorCondition hGridMeshLeRadius hLeftFiltrationGenerated hRightFiltrationGenerated hFirstApproxOnCommonGrid hSecondApproxOnCommonGrid (baseLocalPointFamily w) s
      (by intro _ _ _ hq
          simp [baseLocalPointFamily] at hq)
    simp only [base_point_adjusted_degree_eq] at k
    linarith
  have hD0 := Ext.number_field_filtration_degree_nonneg (h := w.toExt) fb
  have hLogScaleComparison : 0 ≤ Real.log S := by bound
  have hZeroTermFiniteOrScalePos : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ hDenominatorCondition]
                                                                                          linarith)
  have hRadiusMulGridLogLe :=
    (mul_le_mul_of_nonneg_left log_node_abs_le_sq hDiscretizationRadiusPos.le).trans (mul_le_mul_of_nonneg_right hEnlargedRadiusBound (by positivity))
  have hFieldScaledGridLogLe : w.fieldConstant * ρ * Real.log (2 * ρ / (δ / 40)) ≤ w.fieldConstant * ((R + R' + 1) * (3 * Real.log S)) := by
    rw [mul_assoc]
    bound
  have hIntegratedFormula : (y ⊞₂ z).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_box_add, hy.mean, hz.mean]
                                                           ring
  have hFiberInj : dist (y' ⊞₂ z') (y ⊞₂ z) ≤ 4 * (δ / 40) := by
    have := dist_box_le_sum_dist y' z' y z
    linarith
  have hwq :=
    ((DigitFiltrations.centered_dist_le_dist hm (y' ⊞₂ z') hIntegratedFormula).1).trans hFiberInj
  have hGridBoxMeanAbsLe : |(y' ⊞₂ z').slopeMoment| ≤ 4 * (δ / 40) := by
    rw [ValuedFiltration.slope_moment_box_add]
    grind
  have hSecondApproxLeConst := le_const_of_bounded_slope_range hzr
  have hSecondApproxGeConst := const_neg_le_of_bounded_slope_range hzr
  have hCenteredNormEstimate : (y' ⊞₂ z').centerBySlopeMoment = (y' ⊞₂ z').translateLevels (-(y' ⊞₂ z').slopeMoment) := rfl
  have hLeftScaleBound := abs_le.1 hGridBoxMeanAbsLe
  have hlo : y.translateLevels (-(R' + δ)) ≤ (y' ⊞₂ z').centerBySlopeMoment := by
    rw [hCenteredNormEstimate]
    intro a
    have h1 : y'.translateLevels (-(R' + 2 * (δ / 40))) ≤ y' ⊞₂ z' := by
      rw [← ValuedFiltration.box_const_eq_translate_levels]
      exact ValuedFiltration.filtration_box_mono le_rfl hSecondApproxGeConst
    have e1 := h1 (a + (y' ⊞₂ z').slopeMoment)
    have e2 := ly (a + (y' ⊞₂ z').slopeMoment + (R' + 2 * (δ / 40)))
    simp only [ValuedFiltration.step_translate_levels, sub_neg_eq_add] at e1 e2 ⊢
    calc y.step (a + (R' + δ))
        ≤ y.step (a + (y' ⊞₂ z').slopeMoment + (R' + 2 * (δ / 40)) + 2 * (δ / 40)) := y.anti (by linarith)
      _ ≤ (y' ⊞₂ z').step (a + (y' ⊞₂ z').slopeMoment) := by grind
  have hhi : (y' ⊞₂ z').centerBySlopeMoment ≤ y.translateLevels (R' + δ) := by
    rw [hCenteredNormEstimate]
    intro a
    have h1 : y' ⊞₂ z' ≤ y'.translateLevels (R' + 2 * (δ / 40)) := by
      rw [← ValuedFiltration.box_const_eq_translate_levels]
      exact ValuedFiltration.filtration_box_mono le_rfl hSecondApproxLeConst
    have e1 := h1 (a + (y' ⊞₂ z').slopeMoment)
    have e2 := uy (a + (y' ⊞₂ z').slopeMoment - (R' + 2 * (δ / 40)))
    simp only [ValuedFiltration.step_translate_levels, sub_neg_eq_add] at e1 e2 ⊢
    calc (y' ⊞₂ z').step (a + (y' ⊞₂ z').slopeMoment) ≤ y.step (a + (y' ⊞₂ z').slopeMoment - (R' + 2 * (δ / 40))) := by grind
      _ ≤ y.step (a - (R' + δ)) := y.anti (by linarith)
  refine ⟨(y' ⊞₂ z').centerBySlopeMoment, ?_, by linarith, fun a ↦ ⟨?_, ?_⟩, ?_⟩
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    refine (Ext.IsRat.centerBySlopeMoment (h := w.toExt) fb (hyr.box hzr)).mono ?_ ?_
    · linarith
    · have hProductEstimate : 0 ≤ w.fieldConstant * ((R + R' + 1) * Real.log S) := by positivity
      linarith
  · have h := hlo a
    simp only [ValuedFiltration.step_translate_levels, sub_neg_eq_add] at h
    exact h
  · bound
  have hDefectThresholdPos : 0 < δ ^ 2 / (32 * ρ) := by positivity
  set f : Nat.Primes → ℝ := fun P ↦ if hP : P ∈ w.CoordinateSubspace then w.gridBoxReductionDefect (w.selectedPair P hP) y' z' ρ else 0 with hf
  have hNonnegOrNonzero : ∀ P, 0 ≤ f P := by
    intro P
    simp only [hf]
    split_ifs with hP
    · exact (grid_box_defect_bounds_dist_sq w _ hLeftFiltrationGenerated hRightFiltrationGenerated hDiscretizationRadiusPos).1
    simp
  have hSp : ∀ P ∈ ω.S, P ∈ w.CoordinateSubspace := by simpa
  have hfP : ∀ P (hP : P ∈ w.CoordinateSubspace), f P = w.gridBoxReductionDefect (w.selectedPair P hP) y' z' ρ := by
    simp_all
  have hcard0 : (0 : ℝ) < Fintype.card w.D := by
    have := Fintype.card_pos_iff.2 w.b.index_nonempty
    exact_mod_cast this
  let s : Finset (LiftedFiltration L) := ω.S.attach.image fun P ↦ w.selectedPair P.1 (hSp P.1 P.2)
  have hinj : ∀ a ∈ ω.S.attach, ∀ b ∈ ω.S.attach,
      w.selectedPair a.1 (hSp a.1 a.2) = w.selectedPair b.1 (hSp b.1 b.2) → a = b :=
    fun a _ b _ hab ↦ Subtype.ext (congrArg (fun q : LiftedFiltration L ↦ q.1.P) hab)
  have hLogWeightedDefectSumEq : ∑ P ∈ ω.S, f P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.normalizedPrimeLogWeight q * w.gridBoxReductionDefect q y' z' ρ := by
    calc ∑ P ∈ ω.S, f P * Real.log P = ∑ P ∈ ω.S.attach, f P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P ↦ f P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) *
            (w.normalizedPrimeLogWeight (w.selectedPair P.1 (hSp P.1 P.2)) * w.gridBoxReductionDefect (w.selectedPair P.1 (hSp P.1 P.2)) y' z' ρ) := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [hfP P.1 (hSp P.1 P.2)]
          have hw : w.normalizedPrimeLogWeight (w.selectedPair P.1 (hSp P.1 P.2)) = Real.log ((P.1 : ℕ) : ℝ) / Fintype.card w.D := rfl
          grind
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.normalizedPrimeLogWeight q * w.gridBoxReductionDefect q y' z' ρ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
  have hLogWeightedDefectSumLe : ∑ P ∈ ω.S, f P * Real.log P ≤
      (Fintype.card w.D : ℝ) * (B + B' + w.fieldConstant * ρ * Real.log (2 * ρ / (δ / 40))) := by
    rw [hLogWeightedDefectSumEq]
    have k := key s
    exact mul_le_mul_of_nonneg_left (by linarith) hcard0.le
  have hClassOrNormalizationEq := ω.exceptional_weight_le_of_log_sum f hNonnegOrNonzero hDefectThresholdPos hLogWeightedDefectSumLe
  have hε := exception_weight_ratio_le_tolerance hS hδ hDiscretizationRadiusPos hChosenRadiusSmall hB0 hSecondDegreeBoundNonneg hB hB' hZeroTermFiniteOrScalePos log_node_abs_le_sq hc0 hc hcard0.le (hdc.trans hc) hΛ
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hClassOrNormalizationEq hε fun P hSelectedWitnessCondition hP ↦ ?_
  have hPrimeInCoordinateLocus := hSp P hSelectedWitnessCondition
  have hP' : f P < δ ^ 2 / (32 * ρ) := hP
  rw [hfP P hPrimeInCoordinateLocus] at hP'
  obtain ⟨-, hb1, hb2⟩ := grid_box_defect_bounds_dist_sq w (w.selectedPair P hPrimeInCoordinateLocus) hLeftFiltrationGenerated hRightFiltrationGenerated hDiscretizationRadiusPos
  simp only [reduced_subspace_hom_eq_reduce w hPrimeInCoordinateLocus]
  have hfK : 8 * ρ * w.gridBoxReductionDefect (w.selectedPair P hPrimeInCoordinateLocus) y' z' ρ < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by grind
    linarith
  have hReducedFirstGridDistLe : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y) ≤ 2 * (δ / 40) :=
    (NumberFieldLocalShuktaData.reduceFiltration_inner_eq (h := w.toNumberFieldLocalShuktaData) (p := w.selectedPair P hPrimeInCoordinateLocus) y' y).trans second_degree_le
  have hTranslationSlotBudget : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) ≤ 2 * (δ / 40) :=
    (NumberFieldLocalShuktaData.reduceFiltration_inner_eq (h := w.toNumberFieldLocalShuktaData) (p := w.selectedPair P hPrimeInCoordinateLocus) z' z).trans hTestDistTendstoZero
  constructor
  · have h1 : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z').centerBySlopeMoment) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z')) ≤
        8 * (δ / 40) := by
      refine (NumberFieldLocalShuktaData.reduceFiltration_inner_eq (h := w.toNumberFieldLocalShuktaData) (p := w.selectedPair P hPrimeInCoordinateLocus) _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').centerBySlopeMoment (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z'))
        (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y' ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') < δ / 2 := by
      have hsq : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z'))
          (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y' ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') ^ 2 < (δ / 2) ^ 2 := by
        linarith
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := dist_box_le_sum_dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
      (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z)
    have := dist_triangle4 (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z').centerBySlopeMoment) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z'))
      (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y' ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
      (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z)
    have hPullbackComparison : dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y' ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
        (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) ≤
        dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y) +
          dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) := h3
    show dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) (y' ⊞₂ z').centerBySlopeMoment)
      (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y ⊞₂ w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) ≤ δ
    linarith
  · have hD := dist_nonneg (x := w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (y := w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
    have hsq : dist y' z' ^ 2 < (dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') + δ / 2) ^ 2 := by
      nlinarith [hb2]
    have hle : dist y' z' < dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y') (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y)
      (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have hTransportedIdentity := dist_comm (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z')
    show dist y z ≤ dist (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) y) (w.reduceFiltration (w.selectedPair P hPrimeInCoordinateLocus) z) + δ
    linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Two rational filtrations admit a rational box approximation with controlled degree and reduction errors outside a small exceptional set. -/
theorem exists_rational_box_approx (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S)
    (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.fieldConstant * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P ↦ dist (w.reducedSubspaceHom P v) (w.reducedSubspaceHom P y ⊞₂ w.reducedSubspaceHom P z) ≤ δ ∧
        dist y z ≤ dist (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P z) + δ := by
  obtain ⟨v, h1, h2, -, h3⟩ := exists_rational_box_with_slope_shift w ω hω hS hc hδ hδ₁ hR hR' hB hB' hΛ hy hz
  aesop

/-- The scale, combined radius, and accumulated degree budgets all fit within the seventh-power scale bound. -/
theorem iterated_box_budget_le_scale_seven {c S T n IndicatorTermIndex : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (hc : c ≤ S) (hTargetNonzero : 0 ≤ T) (hT : T ≤ S ^ 2)
    (hCardNatPos : 0 ≤ n) (hn : n ≤ S) (hBs : IndicatorTermIndex ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ IndicatorTermIndex + n * (70 * c * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hLogArgumentGeOne := Real.log_nonneg hS1
  have log_node_abs_le_sq : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    nlinarith
  have h1 : S ≤ S ^ 2 := by nlinarith
  have hScaleSqLeFifth : S ^ 2 ≤ S ^ 5 := by bound
  have hScaleCubeLeFifth : S ^ 3 ≤ S ^ 5 := by nlinarith
  have h7 : 10 ^ 4 * S ^ 5 ≤ S ^ 7 := by
    nlinarith
  have hPrimaryStepRepresentation : n * (70 * c * (T + 2) * Real.log S) ≤ S * (70 * S * (S ^ 2 + 2) * S) := by
    bound
  have hInitialDegreeBudgetLe : IndicatorTermIndex ≤ S ^ 2 := by
    nlinarith
  grind

private theorem field_degree_constant_nonneg (w : ShuktaAnalyticData L) : 0 ≤ w.fieldConstant :=
  le_trans (Nat.cast_nonneg _) w.uniform_field_degree_estimates.generated_integral_le_generic_pairing

private theorem reduced_subspace_hom_smul_eq (w : ShuktaAnalyticData L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.reducedSubspaceHom P (c • y) = c • w.reducedSubspaceHom P y := by
  unfold ShuktaAnalyticData.reducedSubspaceHom
  split_ifs with hP
  · exact SubspaceReduction.reduceFiltration_box_eq _ c y
  · first
    | exact (smul_cone_origin c).symm
    | exact (_root_.smul_cone_origin c).symm

theorem dist_reduced_zero_le_zero (w : ShuktaAnalyticData L) (P : Nat.Primes) : dist (w.reducedSubspaceHom P 0) 0 ≤ 0 := by
  unfold ShuktaAnalyticData.reducedSubspaceHom
  split_ifs with hP
  · show radialNorm (w.reduceFiltration _ 0) ≤ 0
    rw [(NumberFieldLocalShuktaData.reduceFiltration_mean_eq w.toNumberFieldLocalShuktaData _ 0).2, radial_norm_zero]
  simp

/-- A list box fold admits a rational approximation with error and exceptional weight proportional to the list length. -/
theorem exists_rational_list_box_approx (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ T : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → w.W.M.F} {R B : σ → ℝ} (hTermwiseComparison : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ y, w.IsRat y ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (70 * w.fieldConstant * (T + 2) * Real.log S)) ∧
        dist y ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.HasSmallExceptionalPrimeWeight (l.length * δ) fun P ↦
          dist (w.reducedSubspaceHom P y) ((l.map fun i ↦ w.reducedSubspaceHom P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg := le_trans (by positivity) hδ
  have hc0 := field_degree_constant_nonneg w
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.inducedConstruction (h := w.toExt)
    · simp
    · simpa using
        PrimeWeightDistribution.exceptional_weight_zero_of_support ω (Q := fun P ↦ dist (w.reducedSubspaceHom P 0) 0 ≤ 0) fun P _ ↦ dist_reduced_zero_le_zero w P
  | cons a l ih =>
    intro hlen hListLengthMulErrorLeOne hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen hListLengthMulErrorLeOne hsum ⊢
    push_cast at hlen hListLengthMulErrorLeOne ⊢
    obtain ⟨hua, hListHeadRadiusLeScale, hCellCircuitBounds⟩ := hl a (List.mem_cons_self ..)
    have hListHeadRadiusNonneg := hua.range.radius_nonneg_of_mass_one w.W.mass
    have hl' := fun i hi ↦ hl i (List.mem_cons_of_mem a hi)
    have hListLengthLeScale : (l.length : ℝ) ≤ S := by linarith
    have hTailLengthMulErrorLeOne : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨v, statusFlagWeight, hd, hm⟩ := ih hListLengthLeScale hTailLengthMulErrorLeOne hl' (by linarith)
    have hSummedQuantityNonneg := List.sum_nonneg fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.radius_nonneg_of_mass_one w.W.mass
    have hTargetNonzero : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx ↦ by
        aesop
      simp_all
    obtain ⟨hExtendedConstraint, hSummationOrLowerBound, hBudgetSlack⟩ := iterated_box_budget_le_scale_seven hS hc0 hc hTargetNonzero hTermwiseComparison (Nat.cast_nonneg _) hListLengthLeScale hBs
    have hListApproxRadiusNonneg := statusFlagWeight.range.radius_nonneg_of_mass_one w.W.mass
    obtain ⟨v', hv', hd', hm'⟩ := exists_rational_box_approx w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (70 * w.fieldConstant * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) hBudgetSlack
      (by linarith) hua statusFlagWeight
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]
      push_cast
      have : 10 * w.fieldConstant * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          70 * w.fieldConstant * (T + 2) * Real.log S := by
        calc 10 * w.fieldConstant * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S)
            = (70 * w.fieldConstant * Real.log S) * (R a + ((l.map R).sum + l.length * δ) + 1) := by ring
          _ ≤ (70 * w.fieldConstant * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (mul_nonneg (by norm_num) hc0) (Real.log_nonneg (by linarith)))
          _ = 70 * w.fieldConstant * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist v' (u a ⊞₂ v) + dist (u a ⊞₂ v) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := by bound
        _ ≤ δ + (dist (u a) (u a) + dist v ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (dist_box_le_sum_dist _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp 
                                     linarith
    · refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (w.reducedSubspaceHom P v') (w.reducedSubspaceHom P (u a) ⊞₂ (l.map fun i ↦ w.reducedSubspaceHom P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (w.reducedSubspaceHom P v') (w.reducedSubspaceHom P (u a) ⊞₂ w.reducedSubspaceHom P v) +
            dist (w.reducedSubspaceHom P (u a) ⊞₂ w.reducedSubspaceHom P v)
              (w.reducedSubspaceHom P (u a) ⊞₂ (l.map fun i ↦ w.reducedSubspaceHom P (u i)).foldr (· ⊞₂ ·) 0) := by bound
        _ ≤ δ + (dist (w.reducedSubspaceHom P (u a)) (w.reducedSubspaceHom P (u a)) +
            dist (w.reducedSubspaceHom P v) ((l.map fun i ↦ w.reducedSubspaceHom P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (dist_box_le_sum_dist _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp 
                                     linarith

/-- A finite box sum admits a rational approximation with explicit degree cost and the same distance tolerance globally and at most weighted primes. -/
theorem exists_rational_finset_box_approx (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → w.W.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, w.IsRat (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 200 * w.fieldConstant * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist y (finsetBoxFold s u) ≤ δ ∧ ω.HasSmallExceptionalPrimeWeight δ fun P ↦ dist (w.reducedSubspaceHom P y) (finsetBoxFold s fun i ↦ w.reducedSubspaceHom P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
  have hc0 := field_degree_constant_nonneg w
  have hk1 : (1 : ℝ) ≤ max (s.card : ℝ) 1 := le_max_right _ _
  have hck : (s.card : ℝ) * (δ / max (s.card : ℝ) 1) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [le_max_left (s.card : ℝ) 1]
  obtain ⟨v, statusFlagWeight, hd, hm⟩ := exists_rational_list_box_approx w ω hω (u := u) (R := R) (B := B) (δ := δ / max (s.card : ℝ) 1) hS hc
    (calc 1 / S ^ 7 ≤ 1 / S ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = (1 / S) / S := by ring
      _ ≤ δ / max (s.card : ℝ) 1 := div_le_div₀ total_error_nonneg.le hδ (by linarith) (max_le hs (by linarith)))
    ((div_le_self total_error_nonneg.le hk1).trans hδ₁)
    (calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring) hΛ s.toList (by simpa using hs) (by simpa using hck.trans hδ₁)
    (fun i hi ↦ by rw [Finset.mem_toList] at hi; exact ⟨hu i hi, hR i hi, hB i hi⟩) (by rw [Finset.sum_map_toList])
  rw [Finset.length_toList, Finset.sum_map_toList, Finset.sum_map_toList] at statusFlagWeight
  rw [Finset.length_toList] at hd hm
  refine ⟨v, statusFlagWeight.mono (by linarith) ?_, hd.trans hck, PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hm hck fun P _ h ↦ h.trans hck⟩
  have hZeroOrNonnegativeSum := Finset.sum_nonneg fun i hi ↦ (hu i hi).range.radius_nonneg_of_mass_one w.W.mass
  have h1 : 70 * w.fieldConstant * (∑ i ∈ s, R i + 2) ≤ 200 * w.fieldConstant * (∑ i ∈ s, R i + 1) := by
    nlinarith [mul_nonneg hc0 hZeroOrNonnegativeSum]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg s.card) (Real.log_nonneg (by linarith : (1 : ℝ) ≤ S)))
  nlinarith

/-- A finite box average admits a rational approximation with a common slope bound and simultaneous control at almost all weighted primes. -/
theorem exists_rational_iterated_box_average (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℝ} (hu : ∀ i < N, w.IsRat (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (R + δ) (B + 200 * w.fieldConstant * N * (R + 1) * Real.log S) ∧ dist y (DigitFiltrations.averageBoxPrefix u N) ≤ δ ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P ↦ dist (w.reducedSubspaceHom P y) (DigitFiltrations.averageBoxPrefix (fun i ↦ w.reducedSubspaceHom P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
  have hLogArgumentGeOne : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hc0 := field_degree_constant_nonneg w
  have hPositiveNormOrScale : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have hZeroCondition := (hu 0 hN₀).range.radius_nonneg_of_mass_one w.W.mass
  have hCountMulPerTermError : (N : ℝ) * (δ / N) = δ := by field_simp
  have e : ∀ {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (v : ℕ → X) n,
      ((List.range n).reverse.map v).foldr (· ⊞₂ ·) 0 = DigitFiltrations.iteratedBoxSum v n := fun v n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [DigitFiltrations.iteratedBoxSum, cone_box_comm, ← ih, List.range_succ, List.reverse_append]; rfl
  obtain ⟨v, statusFlagWeight, hd, hm⟩ := exists_rational_list_box_approx w ω hω (u := u) (R := fun _ ↦ R) (B := fun _ ↦ B) (T := N * R) hS hc
    (calc 1 / S ^ 7 ≤ 1 / S ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = (1 / S) / S := by ring
      _ ≤ δ / N := div_le_div₀ total_error_nonneg.le hδ hPositiveNormOrScale hN)
    ((div_le_self total_error_nonneg.le hN1).trans hδ₁) (by nlinarith) hΛ (List.range N).reverse (by simpa using hN)
    (by simpa [hCountMulPerTermError] using hδ₁) (fun i hi ↦ ⟨hu i (by simpa using hi), hR, hB⟩) (by simp)
  simp only [List.map_const', List.sum_replicate, List.length_reverse, List.length_range, nsmul_eq_mul, hCountMulPerTermError, e] at statusFlagWeight hd hm
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc'
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc', NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have hCoefficientNonneg := c.2
  refine ⟨c • v, (statusFlagWeight.smul c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self total_error_nonneg.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + N * (70 * w.fieldConstant * (N * R + 2) * Real.log S)) =
        B + 70 * w.fieldConstant * (N * R + 2) * Real.log S := by field_simp
    rw [this]
    have h1 : 70 * ((N : ℝ) * R + 2) ≤ 200 * N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ w.fieldConstant * Real.log S)
    nlinarith
  · show dist (c • v) (c • DigitFiltrations.iteratedBoxSum u N) ≤ δ
    rw [dist_scale_cone_points]
    nlinarith [dist_nonneg (x := v) (y := DigitFiltrations.iteratedBoxSum u N)]
  · refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hm le_rfl fun P _ hP ↦ ?_
    show dist (w.reducedSubspaceHom P (c • v)) (c • DigitFiltrations.iteratedBoxSum (fun i ↦ w.reducedSubspaceHom P (u i)) N) ≤ δ
    rw [reduced_subspace_hom_smul_eq, dist_scale_cone_points]
    nlinarith [dist_nonneg (x := w.reducedSubspaceHom P v) (y := DigitFiltrations.iteratedBoxSum (fun i ↦ w.reducedSubspaceHom P (u i)) N)]

private theorem exceptional_weight_le_of_weighted_sum (ω : PrimeWeightDistribution) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.HasSmallExceptionalPrimeWeight (M / t) fun P ↦ f P ≤ t := by
  unfold PrimeWeightDistribution.HasSmallExceptionalPrimeWeight
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (le_trans (Finset.sum_le_sum fun P hP ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ ↦ mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (Finset.mem_filter.1 hP).2)) (ω.nonneg P)

private theorem reduced_subspace_hom_eq_lift_reduction (w : ShuktaAnalyticData L) {P : Nat.Primes} hP y :
    w.reducedSubspaceHom P y = w.reduceFiltration (w.selectedPair P hP) y := by
  unfold ShuktaAnalyticData.reducedSubspaceHom
  aesop

private theorem reduce_partial_orbit_average (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) {S : Subgroup DigitRenamingGroup} {N : ℕ}
    (θ : Fin N → S) v i :
    w.reducedSubspaceHom P (Lift.extendSampledOrbit θ v i) = Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v) i := by
  rw [reduced_subspace_hom_eq_lift_reduction w hP, reduced_subspace_hom_eq_lift_reduction w hP]
  unfold Lift.extendSampledOrbit
  by_cases hi : i < N
  · simp [hi, FilteredSubspaceSystem.smul_eq_act_on_filtration, NumberFieldLocalShuktaData.reduceFiltration_dist_eq]
    rfl
  grind

/-- A rational approximation to a partition projection satisfies a uniform comparison with projected prime-fiber filtrations outside a small exceptional set. -/
theorem ShuktaAnalyticData.exists_rational_projection_comparison (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.fieldConstant ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {v : w.W.M.F} (statusFlagWeight : w.IsRat v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (hSigmaPreservesFirst : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, w.IsRat u (R + δ) (B + 400 * w.fieldConstant * N * (R + 1) * Real.log S) ∧
      dist u (projFixedOverVariable Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.HasSmallExceptionalPrimeWeight (σ + δ) fun P ↦ ∀ x : (w.core P).W'.M.F,
        dist (w.reducedSubspaceHom P u) ((w.core P).levelSliceRel (projFixedOverVariable Z x)) ≤
          dist (w.reducedSubspaceHom P v) ((w.core P).levelSliceRel x) + (δ + 2 * R / Real.sqrt (N * σ)) := by
  have exists_rational_partition_projection : ∃ u, w.IsRat u (R + δ) (B + 400 * w.fieldConstant * N * (R + 1) * Real.log S) ∧
        dist u (projFixedOverVariable Z v) ≤ δ + 2 * R / Real.sqrt N ∧
        ω.HasSmallExceptionalPrimeWeight (σ + δ) fun P ↦ dist (w.reducedSubspaceHom P u) (projFixedOverVariable Z (w.reducedSubspaceHom P v)) ≤ δ + 2 * R / Real.sqrt (N * σ) := by
    classical
    have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h ↦ by nlinarith
    have hS0 : 0 < S := by linarith
    have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
    have hDigitRoundTripOrBound := (statusFlagWeight.range.radial_norm_le_support_radius w.W.mass).1
    have hZeroCondition := statusFlagWeight.range.radius_nonneg_of_mass_one w.W.mass
    have hPositiveNormOrScale : (0 : ℝ) < N := by simp_all
    have hε : 0 < δ / 4 := by positivity
    obtain ⟨I, hI₀, hIP⟩ := ((Lift.finite_stabilizer_project_eventually_le integerNodeProjectiveConv v hε).and
      ((Filter.eventually_all_finset ω.S).2 fun P _ ↦ Lift.finite_stabilizer_project_eventually_le integerNodeProjectiveConv (w.reducedSubspaceHom P v) hε)).exists
    haveI := Lift.projection_comparison_bound Z I
    letI : Fintype (Lift.projectionAuxiliary Z I) := Fintype.ofFinite _
    let f₀ : (Fin N → Lift.projectionAuxiliary Z I) → ℝ := fun θ ↦
      dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ v) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) v) ^ 2
    let f : Nat.Primes → (Fin N → Lift.projectionAuxiliary Z I) → ℝ := fun P θ ↦
      dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v)) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) (w.reducedSubspaceHom P v)) ^ 2
    have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.expected_sq_dist_orbit_mean_le _ hDigitRoundTripOrBound hN₀
    have hFirstGatedBranchEval : ∀ P ∈ ω.S, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P hP ↦
      Lift.expected_sq_dist_orbit_mean_le _ (by
        rw [reduced_subspace_hom_eq_lift_reduction w (hω hP)]
        exact (NumberFieldLocalShuktaData.reduceFiltration_mean_eq w.toNumberFieldLocalShuktaData _ v).2.trans_le hDigitRoundTripOrBound) hN₀
    have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
      rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
      have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
        refine Finset.sum_le_sum fun P hP ↦ ?_
        rw [← Finset.mul_expect]
        exact mul_le_mul_of_nonneg_left (hFirstGatedBranchEval P hP) (ω.nonneg P)
      rw [← Finset.sum_mul, ω.prime_weights_sum_one, one_mul] at h
      linarith
    obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
    have hf₀ :=
      le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ ↦ mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
    have hfP := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
    have hS2 : 100 ≤ S ^ 2 := by nlinarith
    have hSecondaryRatePos : w.fieldConstant ≤ S ^ 2 := by nlinarith
    have hOneLeToleranceMulScale : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ
                                                   linarith
    have hδ2 : 1 / S ^ 2 ≤ δ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hu : ∀ i < N, w.IsRat (Lift.extendSampledOrbit θ v i) R B := fun i hi ↦ by
      unfold Lift.extendSampledOrbit
      rw [dif_pos hi, FilteredSubspaceSystem.smul_eq_act_on_filtration]
      exact statusFlagWeight.actOnFiltration _
    obtain ⟨y, hy, hApproximationIdentity, hApproximationLocalOrCentered⟩ := exists_rational_iterated_box_average w ω hω hS2 hSecondaryRatePos hδ2 (by linarith) hN₀ (by nlinarith) hu
      (by nlinarith) (by nlinarith) (by linarith)
    have log_node_abs_le_sq : Real.log (S ^ 2) = 2 * Real.log S := by simp
    have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt hPositiveNormOrScale.le]
                                                                 ring
    have hVarianceOrAssemblyBound : 0 ≤ R ^ 2 / N := by positivity
    have h₁ : dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ v) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) v) ≤ 2 * R / Real.sqrt N :=
      key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by linarith)
    refine ⟨y, hy.mono (by linarith) (le_of_eq (by grind)), ?_, ?_⟩
    · linarith [dist_triangle4 y (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ v) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) v) (projFixedOverVariable Z v)]
    · set t : ℝ := 2 * (R ^ 2 / N) / σ + δ ^ 2 / 16 with hScaleDependentThresholdDef
      have hScaledVarianceThresholdNonneg : 0 ≤ 2 * (R ^ 2 / N) / σ := by positivity
      have ht : 0 < t := by positivity
      have hMk := exceptional_weight_le_of_weighted_sum ω (f := fun P ↦ f P θ) (fun P ↦ sq_nonneg _) ht hfP
      have hApproachLimitCondition : 2 * (R ^ 2 / N) / t ≤ σ := by
        rw [div_le_iff₀ ht, hScaleDependentThresholdDef, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
        bound
      refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hApproximationLocalOrCentered hMk) (by linarith) fun P hP hQ ↦ ?_
      obtain ⟨h₂, h₃⟩ := hQ
      have e :=
        funext fun i ↦ reduce_partial_orbit_average w (hω hP) θ v i
      rw [e] at h₂
      have hSampleCountMulWeightNonneg : 0 ≤ (N : ℝ) * σ := by positivity
      have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
        rw [div_pow, Real.sq_sqrt hSampleCountMulWeightNonneg]
        ring
      have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := by positivity
      have h₄ : dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v)) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) (w.reducedSubspaceHom P v)) ≤
          2 * R / Real.sqrt (N * σ) + δ / 4 := by
        refine key _ _ dist_nonneg (by positivity) ?_
        have h₅ : f P θ ≤ t := h₃
        have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
        nlinarith [mul_nonneg hx0 hε.le]
      linarith [hIP P hP, dist_triangle4 (w.reducedSubspaceHom P y) (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v)) N)
        (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) (w.reducedSubspaceHom P v)) (projFixedOverVariable Z (w.reducedSubspaceHom P v))]
  obtain ⟨u, hu, hud, hProjectionExceptionalWeight⟩ := exists_rational_partition_projection
  refine ⟨u, hu, hud, PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hProjectionExceptionalWeight le_rfl fun P _ hP x ↦ ?_⟩
  rw [level_slice_partition_projection (w.core P) integerNodeProjectiveConv x]
  have hl : dist (projFixedOverVariable Z (w.reducedSubspaceHom P v)) (projFixedOverVariable Z ((w.core P).levelSliceRel x)) ≤ dist (w.reducedSubspaceHom P v) ((w.core P).levelSliceRel x) := by
    have := (CompleteCAT0Space.lipschitzWith_proj_closed_convex ((fixed_over_variable_is_closed_cone Z).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone Z).2)).dist_le_mul (w.reducedSubspaceHom P v) ((w.core P).levelSliceRel x)
    simpa
  linarith [dist_triangle (w.reducedSubspaceHom P u) (projFixedOverVariable Z (w.reducedSubspaceHom P v)) (projFixedOverVariable Z ((w.core P).levelSliceRel x))]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
