module

public import DigitFiltration.Profiles.WeightedLines
public import DigitFiltration.Equivariance.PrimePowerActions
import Filtration.Geometry.CatZeroSpaces
public import DigitFiltration.Profiles.RoundingRepresentation
public import DigitFiltration.Probability.StabilizerGeometry
public import DigitFiltration.Profiles.SingleDigitSystems
public import RankedSubspace.IndependentSublattices

/-! Constructs digit models from disjoint rescaled blocks and proves that normalized replication preserves matrix join ranks. -/

section
@[expose] public section

open MeasureTheory

open scoped NNReal

noncomputable section

namespace Shukta.DigitFiltrations

/-- This multiplies the coordinate by the scale and divides by the prime power that returns a positive product to the prime interval. -/
def scaleModPrimePower (p : ℕ) c μ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace DigitReplication

variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}


theorem one_lt_prime_real : (1 : ℝ) < p := by
  exact_mod_cast hp.out.one_lt

omit hp in
theorem measurable_scale_mod_prime (c : ℝ) : Measurable (scaleModPrimePower p c) := by
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp
      ((Real.measurable_log.comp (measurable_const.mul measurable_id)).div_const _)))


open Real in
theorem scale_mod_prime_mem_interval_of_pos (h : 0 < c * μ) : scaleModPrimePower p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp1 : (1 : ℝ) < p := one_lt_prime_real
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊logb p (c * μ)⌋ := zpow_pos (by linarith) _
  refine ⟨by rw [scaleModPrimePower, le_div_iff₀ hpos, one_mul, ← rpow_intCast,
    ← le_logb_iff_rpow_le hp1 h]; exact Int.floor_le _, ?_⟩
  rw [scaleModPrimePower, div_lt_iff₀ hpos, mul_comm (p : ℝ), ← rpow_intCast,
    ← rpow_add_one (by linarith), ← logb_lt_iff_lt_rpow hp1 h]
  exact Int.lt_floor_add_one _

theorem scale_mod_prime_mem_interval (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) :
    scaleModPrimePower p c μ ∈ Set.Ico (1 : ℝ) p := scale_mod_prime_mem_interval_of_pos (mul_pos hc (lt_of_lt_of_le one_pos h.1))

theorem isDigitWeight_comp_scale_mod_prime {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (hc : 0 < c) :
    IsDigitWeight p (γ ∘ scaleModPrimePower p c) := ⟨h.1.comp (measurable_scale_mod_prime c),
    h.2.mono (by rintro _ ⟨μ, hμ, rfl⟩; exact ⟨_, scale_mod_prime_mem_interval hc hμ, rfl⟩)⟩

theorem map_scale_mod_prime_supported {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (scaleModPrimePower p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_scale_mod_prime c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ hInDigitInterval ↦ hμ (scale_mod_prime_mem_interval hc hInDigitInterval)) h

theorem integrable_slope_product {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ'} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') :
    Integrable (fun μ ↦ (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨⟨ϱ, hShiftNonneg⟩, ⟨shiftLevelAlt, hShiftNonnegAlt⟩⟩ := And.intro hγ.2 hγ'.2
  refine Integrable.of_bound
    ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable) (ϱ * shiftLevelAlt) ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact h] with μ hμ
  rw [norm_mul]
  exact mul_le_mul (by simpa using hShiftNonneg ⟨μ, hμ, rfl⟩) (by simpa using hShiftNonnegAlt ⟨μ, hμ, rfl⟩)
    (norm_nonneg _) ϱ.2

end DigitReplication

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.DigitReplication


variable {p : ℕ} [hp : Fact p.Prime]

instance fact_log_prime_pos : Fact (0 < Real.log p) := ⟨Real.log_pos one_lt_prime_real⟩

/-- This takes the real logarithm and views it modulo the logarithm of the prime. -/
def logToPrimeCircle (p : ℕ) (μ : ℝ) : AddCircle (Real.log p) := (Real.log μ : ℝ)

/-- This exponentiates the representative in the fundamental interval of the logarithmic circle. -/
def expCircleRepresentative (p : ℕ) [Fact p.Prime] x :=
  Real.exp (AddCircle.measurableEquivIco (Real.log p) 0 x)



open Real in
omit hp in
theorem log_mem_prime_log_interval {μ} (h : μ ∈ Set.Ico (1 : ℝ) p) : log μ ∈ Set.Ico 0 (0 + log p) := by
  rw [zero_add]; exact ⟨log_nonneg h.1, log_lt_log (by linarith [h.1]) h.2⟩




open Set Measure in
/-- The logarithm pushes the logarithmic digit measure to Lebesgue measure restricted to the corresponding logarithmic interval. -/
theorem map_logDigitMeasure_log : (logDigitMeasure p).map Real.log = volume.restrict (Ico 0 (0 + Real.log p)) := by
  ext s hs
  rw [map_apply Real.measurable_log hs, restrict_apply hs, logDigitMeasure,
    withDensity_apply _ (Real.measurable_log hs),
    restrict_restrict (Real.measurable_log hs)]
  have hImageSetIdentity :
      Real.log ⁻¹' s ∩ Ico 1 (p : ℝ) = Real.exp '' (s ∩ Ico 0 (0 + Real.log p)) := by
    ext x; constructor
    · rintro ⟨hx, hI⟩; exact ⟨Real.log x, ⟨hx, log_mem_prime_log_interval hI⟩, Real.exp_log (by linarith [hI.1])⟩
    · rintro ⟨t, ⟨ht, hPositiveOrNonneg, hRepresentativeConstraint⟩, rfl⟩
      exact ⟨by simpa using ht, Real.one_le_exp hPositiveOrNonneg,
        (Real.lt_log_iff_exp_lt (Nat.cast_pos.2 hp.out.pos)).1 (by simpa using hRepresentativeConstraint)⟩
  have h1 (x : ℝ) : ENNReal.ofReal |Real.exp x| * ENNReal.ofReal (Real.exp x)⁻¹ = 1 := by
    simp [← ENNReal.ofReal_mul (Real.exp_pos x).le, Real.exp_ne_zero]
  rw [hImageSetIdentity, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp_rw [h1, setLIntegral_one]


omit hp in
theorem log_measure_compl_interval : logDigitMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  unfold logDigitMeasure
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self, measure_empty]



end Shukta.DigitFiltrations.DigitReplication
end
end
@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.DigitReplication

open MetricCone ProjectiveDigitRealization

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {L : Type}

theorem linearIndependent_digit_basis_pair {i j} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s u hThirdDirectionNe ↦ by
    simpa [e, h, h.symm] using And.intro (congrArg (· i) hThirdDirectionNe) (congrArg (· j) hThirdDirectionNe)

theorem reference_line_compatible_of_le_two {X Y : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X Y) i j : Y.IsParallelToDigitBasis i
    (X.f j) ∧ Y.IsParallelToDigitBasis i (X.h j) := by
  have hii : coordinateCovector p i (e p i) ≠ 0 := by simp
  refine ⟨h.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite i) hii (digit_basis_vector_ne_zero j) ?_, h.dual_parallel_of_kernel_or_line (coordinate_covector_is_finite i) hii
      (coordinate_covector_is_finite j) ?_⟩ <;>
  · by_cases hij : i = j
    · exact Or.inr ⟨1, by rw [one_smul, hij]⟩
    · exact Or.inl (by simp [hij, Ne.symm hij])

section Block

variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : HasLeaveOneOutProjection t) {δ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p}
    (hδ : IsBlockDiagonalAction t Finset.univ δ)

include ht hδ

open LinearIndependent Set in
/-- Embedding vectors and functionals into one block yields the projective profile laws for the pulled-back block-diagonal action. -/
theorem block_embedded_profile_laws (X : ProjectiveDigitRealization a) l :
    IsProjectiveDigitRealization (a.comp δ) (fun d ↦ X.F (embedDigitVector (t l) d)) fun φ ↦ X.H (embedDigitCovector (t l) φ) := by
  have hEmbeddedFirstSecondNe := (t l).injective.ne zero_ne_one
  have hEmbeddedDualIndependent : LinearIndependent (ZMod p) ![coordinateCovector p (t l 0), coordinateCovector p (t l 1)] :=
    pair_iff.2 fun s u hThirdDirectionNe ↦ by
      simpa [hEmbeddedFirstSecondNe, hEmbeddedFirstSecondNe.symm] using
        And.intro (LinearMap.congr_fun hThirdDirectionNe (e p (t l 0))) (LinearMap.congr_fun hThirdDirectionNe (e p (t l 1)))
  have span : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] (x y : V),
      Submodule.span (ZMod p) {x + y, y} = Submodule.span (ZMod p) {x, y} := fun {V} _ _ x y ↦ by
    have m := fun {s : Set V} {z : V} (h : z ∈ s) ↦ Submodule.subset_span (R := ZMod p) h
    apply le_antisymm <;> rw [Submodule.span_le, insert_subset_iff, singleton_subset_iff] <;>
      refine ⟨?_, m (by simp)⟩
    · exact Submodule.add_mem _ (m (by simp)) (m (by simp))
    · simpa using Submodule.sub_mem _ (m (mem_insert (x + y) {y})) (m (by simp : y ∈ ({x + y, y} : Set _)))
  constructor
  · intro g d hd
    rw [SubspaceSystemAction.filtration_action_comp, X.vector_equivariant _ _ (reindex_vector_ne_zero hd), (hδ g).1 l (Finset.mem_univ _)]
  · intro g φ hφ
    rw [SubspaceSystemAction.filtration_action_comp, X.covector_equivariant _ _ (hφ.embedDigitCovector _)]
    exact congrArg X.H (hδ.contragredientAction ht g l φ)
  · intro c d hc
    rw [map_smul, X.vector_smul_invariant _ _ hc]
  · intro c φ hc
    rw [show embedDigitCovector (t l) (c • φ) = c • embedDigitCovector (t l) φ from LinearMap.smul_comp _ _ _]
    exact X.covector_smul_invariant c _ hc
  · simpa using X.realization_mean_zero_and_norm (digit_basis_vector_ne_zero (t l 0))
  · simpa using X.reversed_directions_are_opposite (coordinate_covector_is_finite (t l 0)) (by simp)
  · simpa using X.realizations_compatible_self.vector_pairing_eq_zero_of_independent (linearIndependent_digit_basis_pair hEmbeddedFirstSecondNe)
  · simpa [Ne.symm hEmbeddedFirstSecondNe] using X.realizations_compatible_self.vector_dual_pairing_eq_if (coordinate_covector_is_finite (t l 1)) (digit_basis_vector_ne_zero (t l 0))
  · simpa using X.realizations_compatible_self.dual_pairing_eq_zero_of_independent (coordinate_covector_is_finite _) (coordinate_covector_is_finite _) hEmbeddedDualIndependent
  · simpa using X.vector_box_eq_of_span_eq (pair_add_left_iff.mpr (linearIndependent_digit_basis_pair hEmbeddedFirstSecondNe)) (span _ _)
  · rw [show embedDigitCovector (t l) (coordinateCovector p 0 + coordinateCovector p 1) = coordinateCovector p (t l 0) + coordinateCovector p (t l 1) by
      rw [← embed_coordinate_covector, ← embed_coordinate_covector]; exact LinearMap.add_comp _ _ _]
    simpa using X.dual_box_eq_of_span_eq (⟨fun e0 ↦ by simpa [hEmbeddedFirstSecondNe] using LinearMap.congr_fun e0 (e p (t l 0)),
      ((coordinate_covector_is_finite (p := p) (t l 0)).2.and (coordinate_covector_is_finite (p := p) (t l 1)).2).mono
          fun n hn ↦ by
        rw [LinearMap.add_apply, hn.1, hn.2, add_zero]⟩) (coordinate_covector_is_finite _)
            (pair_add_left_iff.mpr hEmbeddedDualIndependent) (span _ _)

def initialIndicatorProfile (X : ProjectiveDigitRealization a) l := (block_embedded_profile_laws ht hδ X l).linearProductPullback

theorem initialIndicatorProfile_f (X : ProjectiveDigitRealization a) l i : (initialIndicatorProfile ht hδ X l).f i = X.f (t l i) := congrArg X.F
    (embed_digit_vector_basis (t l) i)

theorem initialIndicatorProfile_h (X : ProjectiveDigitRealization a) l i : (initialIndicatorProfile ht hδ X l).h i = X.h (t l i) := congrArg X.H
    (embed_coordinate_covector (t l) i)

theorem compatible_block_profiles {X Y : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X Y) l l' : AreCompatibleRealizations (initialIndicatorProfile ht hδ X l)
    (initialIndicatorProfile ht hδ Y l') := by
  have key : ∀ j, (initialIndicatorProfile ht hδ Y l').IsParallelToDigitBasis 0 ((initialIndicatorProfile ht hδ X l).f j) ∧
      (initialIndicatorProfile ht hδ Y l').IsParallelToDigitBasis 0 ((initialIndicatorProfile ht hδ X l).h j) := fun j ↦ by
    simp only [IsParallelToDigitBasis, initialIndicatorProfile_f, initialIndicatorProfile_h]
    exact reference_line_compatible_of_le_two h _ _
  exact ⟨(key 0).1, (key 0).2, (key 1).1, (key 1).2⟩

/-- Block profiles have the original pairing when their blocks agree and zero pairing for distinct blocks. -/
theorem pairing_block_profiles_eq_ite [DecidableEq L] {X Y : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X Y) l l' :
    basisVectorPairing (initialIndicatorProfile ht hδ X l) (initialIndicatorProfile ht hδ Y l') = if l = l' then basisVectorPairing X Y else 0 := by
  simp only [basisVectorPairing, initialIndicatorProfile_f]
  split_ifs with hl
  · subst hl
    exact h.vector_pairing_eq_basis_pairing (digit_basis_vector_ne_zero _)
  · exact h.vector_pairing_eq_zero_of_independent (linearIndependent_digit_basis_pair fun h' ↦ Set.disjoint_left.1 (ht hl) ⟨0, rfl⟩ ⟨0, h'.symm⟩)

end Block

section Products

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : BoundedMeasurableProfile (p := p) → X}
  (hf : ∀ γ γ', conePairing (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)

include supp hf

/-- A map with the given weight-product pairing sends pointwise weight sums to convolution. -/
theorem weight_isometry_add_eq_box {γ γ' sumProfile} (h : ∀ μ, sumProfile.1 μ = γ.1 μ + γ'.1 μ) : f sumProfile = f γ ⊞₂ f γ' := by
  have I := fun (γ γ' : BoundedMeasurableProfile (p := p)) ↦ integrable_slope_product supp γ.2 γ'.2
  have g : ∀ γ₀ : BoundedMeasurableProfile, ∫ μ, (sumProfile.1 μ * γ₀.1 μ : ℝ) ∂m =
      ∫ μ, (γ.1 μ * γ₀.1 μ : ℝ) ∂m + ∫ μ, (γ'.1 μ * γ₀.1 μ : ℝ) ∂m := fun γ₀ ↦ by
    rw [← integral_add (I _ _) (I _ _)]; congr 1; ext μ; simp only [h]; push_cast; ring
  have c : ∀ a b : BoundedMeasurableProfile (p := p), ∫ μ, (a.1 μ * b.1 μ : ℝ) ∂m = ∫ μ, (b.1 μ * a.1 μ : ℝ) ∂m :=
    fun a b ↦ by simp only [mul_comm]
  refine MetricCone.ConeCalculus.eq_of_norm_sq_sum_le_pairing ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (pairing_sum_le_pairing_box _ _ _) two_pos.le))
  rw [radial_norm_sq_box, ← cone_pairing_self, ← cone_pairing_self, ← cone_pairing_self]
  simp only [hf, g, c γ sumProfile, c γ' sumProfile, c γ' γ]
  ring

omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem weight_isometry_smul {c} {γ γ'} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have e1 : ∫ μ, (γ'.1 μ * γ'.1 μ : ℝ) ∂m = c ^ 2 * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  have e2 : ∫ μ, (γ'.1 μ * γ.1 μ : ℝ) ∂m = c * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  refine MetricCone.ConeCalculus.eq_of_norm_sq_sum_le_pairing (le_of_eq ?_)
  rw [cone_pairing_smul_right, hf, radial_norm_smul, mul_pow, ← cone_pairing_self, ← cone_pairing_self, hf, hf, e1, e2]
  ring

end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

/-- This constructs a projective decomposition from mutually compatible weight profiles with the prescribed weight pairing and indicator property. -/
def decompositionOfWeightProfiles (P : BoundedMeasurableProfile (p := p) → ProjectiveDigitRealization a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', AreCompatibleRealizations (P γ) (P γ'))
    (hip : ∀ γ γ', basisVectorPairing (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (conv_triple_eq_self : ∀ (I : Set ℝ) (γ : BoundedMeasurableProfile), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).IsSharpStar) :
    ProfileRepresentation (P (.const 1)) :=
  have hDualWeightPairing := fun γ γ' ↦ ((hc γ γ').dual_pairing_eq_basis_pairing (coordinate_covector_is_finite 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, filtrationEntropyProfile := P, cone_pairing_eq_joint_moment := hip, one := ⟨rfl, rfl⟩, indicator_profile_is_flat := conv_triple_eq_self
    add γ γ' _ h := ⟨hc γ γ', weight_isometry_add_eq_box supp hip h, weight_isometry_add_eq_box supp hDualWeightPairing h⟩
    smul _ _ _ h := ⟨weight_isometry_smul hip h, weight_isometry_smul hDualWeightPairing h⟩ }

variable [IsAlgClosed K]

open List in
/-- A duplicate-free list of mutually compatible profiles admits a convolution profile with additive pairings and the stated preservation of indicators. -/
private theorem exists_list_box_profile (hM : M.totalValuation = 1) (X₀ : ProjectiveDigitRealization a) (Y : L → ProjectiveDigitRealization a)
    (hY : ∀ i j, AreCompatibleRealizations (Y i) (Y j)) (l : List L) (hl : l.Nodup) :
    ∃ Z : ProjectiveDigitRealization a, (∀ d, Z.F d = (l.map fun i ↦ (Y i).F d).foldr box 0) ∧
      (∀ φ, Z.H φ = (l.map fun i ↦ (Y i).H φ).foldr box 0) ∧
      (∀ V : ProjectiveDigitRealization a, (∀ i ∈ l, AreCompatibleRealizations (Y i) V) → AreCompatibleRealizations Z V ∧ basisVectorPairing Z V =
          (l.map fun i ↦ basisVectorPairing (Y i) V).sum) ∧
      ((∀ i ∈ l, ∀ j ∈ l, i ≠ j → basisVectorPairing (Y i) (Y j) = 0) → (∀ i ∈ l, (Y i).IsSharpStar) →
          Z.IsSharpStar) := by
  induction l with
  | nil =>
    refine ⟨0 • X₀, fun d ↦ by simp, fun φ ↦ by simp, fun V _ ↦ ⟨?_, ?_⟩, fun _ _ ↦
        is_sharp_star_zero_smul hM X₀⟩
    · have h0 := (realizations_compatible_self V).smul 0 1
      rw [digit_realization_one_smul] at h0
      simpa [AreCompatibleRealizations, IsParallelToDigitBasis] using h0
    · simp [basisVectorPairing]
  | cons i l ih =>
    obtain ⟨Z, hF, hH, hC, hU⟩ := ih (nodup_cons.1 hl).2
    have hProfileCompatibility := hC (Y i) fun j _ ↦ hY j i
    have hs := is_box_of_box_realization hProfileCompatibility.1.symm
    refine ⟨(Y i).box Z hProfileCompatibility.1.symm, fun d ↦ by simp [hF], fun φ ↦ by simp [hH], fun V hV ↦ ?_,
        fun hOrthogonalPairings hSquaredNormDecomposition ↦ ?_⟩
    · have hCombinedProfilePairing := hC V fun j hj ↦ hV j (mem_cons_of_mem _ hj)
      refine ⟨hs.compat_of_isDominated (hV i mem_cons_self) hCombinedProfilePairing.1, ?_⟩
      rw [hs.basisVectorPairing (hV i mem_cons_self) hCombinedProfilePairing.1, hCombinedProfilePairing.2, map_cons, sum_cons]
    · refine IsSharpStar.joinVal hM hs ?_ (hSquaredNormDecomposition i mem_cons_self)
        (hU (fun j hj k hk ↦ hOrthogonalPairings j (mem_cons_of_mem _ hj) k (mem_cons_of_mem _ hk))
          fun j hj ↦ hSquaredNormDecomposition j (mem_cons_of_mem _ hj))
      have hVanishing : basisVectorPairing Z (Y i) = 0 := by
        rw [hProfileCompatibility.2]
        refine sum_eq_zero fun x hx ↦ ?_
        obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
        exact hOrthogonalPairings j (mem_cons_of_mem _ hj) i mem_cons_self fun h ↦
            (nodup_cons.1 hl).1 (h ▸ hj)
      rw [basisVectorPairing, cone_pairing_comm]
      exact hVanishing

open Finset in
theorem exists_endomorphism_of_grade_components [Fintype L] (hM : M.totalValuation = 1) (X₀ : ProjectiveDigitRealization a) (Y : L → ProjectiveDigitRealization a)
    (hc : ∀ i j, AreCompatibleRealizations (Y i) (Y j)) : ∃ Z : ProjectiveDigitRealization a,
        (∀ d, Z.F d = finsetBoxFold univ fun i ↦ (Y i).F d) ∧
      (∀ φ, Z.H φ = finsetBoxFold univ fun i ↦ (Y i).H φ) ∧
      (∀ V, (∀ i, AreCompatibleRealizations (Y i) V) → AreCompatibleRealizations Z V ∧ basisVectorPairing Z V = ∑ i, basisVectorPairing (Y i) V) ∧
      ((∀ i j, i ≠ j → basisVectorPairing (Y i) (Y j) = 0) → (∀ i, (Y i).IsSharpStar) → Z.IsSharpStar) := by
  classical
  obtain ⟨Z, hF, hH, hC, hU⟩ := exists_list_box_profile hM X₀ Y hc univ.toList
      (nodup_toList _)
  refine ⟨Z, hF, hH, fun V hV ↦ ?_, fun hOrthogonalPairings hSquaredNormDecomposition ↦ hU (fun i _ j _ hij ↦ hOrthogonalPairings i j hij)
      fun i _ ↦ hSquaredNormDecomposition i⟩
  obtain ⟨h1, h2⟩ := hC V fun i _ ↦ hV i
  exact ⟨h1, h2.trans (sum_map_toList _ _)⟩

end Shukta.DigitFiltrations.DigitReplication
namespace Shukta.DigitFiltrations.DigitReplication

open MetricCone ProjectiveDigitRealization

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {L : Type}

open RankedSubspaceSystem in
theorem map_filtration_finset_box {K} [Field K] {M N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) (h)
    (s : Finset L) (u : L → M.F) :
    mapFiltration φ h (finsetBoxFold s u) = finsetBoxFold s fun l ↦ mapFiltration φ h (u l) := by
  unfold finsetBoxFold; induction s.toList <;> simp_all [map_filtration_zero, map_filtration_convolution]

theorem F_eq_weight_profile_image (B : DigitFiltrationModel p M) {γ} (hγ : IsDigitWeight p γ) d :
    B.F γ d = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile ⟨γ, hγ⟩).F d) := by
  simp [DigitFiltrationModel.F, hγ]

theorem H_eq_weight_profile_image (B : DigitFiltrationModel p M) {γ} (hγ : IsDigitWeight p γ) φ :
    B.H γ φ = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile ⟨γ, hγ⟩).H φ) := by
  simp [DigitFiltrationModel.H, hγ]

theorem exists_interval_subspace_order_map (B : DigitFiltrationModel p M) (ι : ℕ ↪ ℕ) : ∃ B' : DigitFiltrationModel p M, ∀ γ, IsDigitWeight p γ →
    (∀ d, B'.F γ d = B.F γ (embedDigitVector ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (embedDigitCovector ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, B.X.transportData ι, B.B.transportData B.mass ι, B.φ, B.subspaceRank⟩,
    fun γ hγ ↦ ⟨fun d ↦ ?_, fun φ ↦ ?_⟩⟩ <;>
  simp only [F_eq_weight_profile_image _ hγ, H_eq_weight_profile_image _ hγ, ProfileRepresentation.profile_reindex_apply B.B B.mass ι ⟨γ, hγ⟩] <;> rfl

/-- This pulls a digit weight back along normalized prime scaling and multiplies its values by the reciprocal scale. -/
def rescaledDigitWeight {c : ℝ≥0} (hc : 0 < c) (γ : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ scaleModPrimePower p c), (isDigitWeight_comp_scale_mod_prime (p := p) γ.2 hc).smul _⟩

open Real Set in
theorem rescaled_weight_indicator_formula {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : BoundedMeasurableProfile (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator toNNReal μ) {μ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (rescaledDigitWeight hc γ).1 μ = 0 ∨ ∃ n : ℤ, (rescaledDigitWeight hc γ).1 μ = μ * (p : ℝ) ^ n := by
  simp only [rescaledDigitWeight, Pi.smul_apply, Function.comp_apply, smul_eq_mul, h]
  by_cases hI : scaleModPrimePower p c μ ∈ I
  · refine Or.inr ⟨-⌊logb p (c * μ)⌋, ?_⟩
    have hNormalizedWeightCondition : 0 ≤ scaleModPrimePower p c μ := by unfold scaleModPrimePower; have := hμ.1; positivity
    simp only [indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv, coe_toNNReal _ hNormalizedWeightCondition]
    unfold scaleModPrimePower; rw [zpow_neg]; field_simp
  · simp [indicator_of_notMem hI]

theorem pairing_rescaled_digit_weights {c : ℝ≥0} (hc : 0 < c) (γ γ' : BoundedMeasurableProfile (p := p)) m n :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (scaleModPrimePower p c) =
      n * ∫ μ, ((rescaledDigitWeight hc γ).1 μ * (rescaledDigitWeight hc γ').1 μ : ℝ) ∂m := by
  have hmeas : Measurable fun μ : ℝ ↦ ((γ.1 μ : ℝ) * (γ'.1 μ : ℝ)) :=
    (measurable_coe_nnreal_real.comp γ.2.1).mul (measurable_coe_nnreal_real.comp γ'.2.1)
  rw [integral_smul_nnreal_measure, integral_map (measurable_scale_mod_prime (p := p) c).aemeasurable
    hmeas.aestronglyMeasurable]
  simp only [rescaledDigitWeight, Pi.smul_apply, Function.comp_apply, smul_eq_mul, NNReal.smul_def, NNReal.coe_mul,
    ← integral_const_mul]
  congr 1; ext μ; push_cast; ring

open Finset in
/-- Disjoint blocks yield a digit model whose lines and hyperplanes are rescaled block convolutions of the original model at the transformed weights. -/
theorem exists_rescaled_block_digit_model (B : DigitFiltrationModel p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : HasLeaveOneOutProjection t)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ B' : DigitFiltrationModel p M, ∀ γ, IsDigitWeight p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • finsetBoxFold univ fun l ↦ B.F (γ ∘ scaleModPrimePower p c) (embedDigitVector (t l) d)) ∧
      ∀ φ, IsFiniteNonzeroCovector p φ →
        B'.H γ φ = c⁻¹ • finsetBoxFold univ fun l ↦ B.H (γ ∘ scaleModPrimePower p c) (embedDigitCovector (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := real_ultralimit_compatible_bound (p := p) ht univ
  have := B.B.fin
  let Y : BoundedMeasurableProfile (p := p) → L → ProjectiveDigitRealization (B.a.comp δ) := fun γ l ↦
    initialIndicatorProfile ht hδ (B.B.filtrationEntropyProfile (rescaledDigitWeight hc γ)) l
  have hBlockProfilesMutuallyCompatible : ∀ γ γ' l l', (Y γ l).AreCompatibleRealizations (Y γ' l') := fun γ γ' l l' ↦
    compatible_block_profiles ht hδ (B.B.compat_of_isDominated _ _) l l'
  choose Z hCombinedLineFormula hCombinedHyperplaneFormula hCombinedProfilePairing hZU using fun γ ↦ exists_endomorphism_of_grade_components B.mass (Y γ (Classical.arbitrary L))
    (Y γ) (fun i j ↦ hBlockProfilesMutuallyCompatible γ γ i j)
  have hProfileCompatibleWithCombined := fun γ γ' l ↦
    ((hCombinedProfilePairing γ' (Y γ l) fun j ↦ hBlockProfilesMutuallyCompatible γ' γ j l).1).symm
  have hZc := fun γ γ' ↦ (hCombinedProfilePairing γ (Z γ') (hProfileCompatibleWithCombined γ γ')).1
  let m' : Measure ℝ := ((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • Measure.map (scaleModPrimePower p c) B.B.m
  have hc' : (0 : ℝ) < c := hc
  have hsupp : m' (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [m', map_scale_mod_prime_supported B.B.supp hc']
  have hip : ∀ γ γ', (Z γ).basisVectorPairing (Z γ') = ∫ μ, (γ.1 μ : ℝ) * (γ'.1 μ : ℝ) ∂m' := by
    intro γ γ'
    have hl : ∀ l, (Y γ l).basisVectorPairing (Z γ') = (B.B.filtrationEntropyProfile (rescaledDigitWeight hc γ)).basisVectorPairing (B.B.filtrationEntropyProfile (rescaledDigitWeight hc γ')) :=
      fun l ↦ by
      rw [basisVectorPairing, cone_pairing_comm, ← basisVectorPairing, (hCombinedProfilePairing γ' (Y γ l) fun j ↦ hBlockProfilesMutuallyCompatible γ' γ j l).2]
      simp [Y, pairing_block_profiles_eq_ite ht hδ (B.B.compat_of_isDominated _ _), basisVectorPairing, cone_pairing_comm]
    rw [(hCombinedProfilePairing γ (Z γ') (hProfileCompatibleWithCombined γ γ')).2, pairing_rescaled_digit_weights hc γ γ' B.B.m]
    simp [hl, B.B.cone_pairing_eq_joint_moment]
  refine ⟨⟨B.M₀, B.mass, B.a.comp δ, Z (BoundedMeasurableProfile.const 1), decompositionOfWeightProfiles Z m' hsupp hZc hip
      (fun I γ hγ ↦ hZU γ (fun i j hij ↦ by simp [Y, pairing_block_profiles_eq_ite ht hδ (B.B.compat_of_isDominated _ _), hij])
        fun i ↦ (B.B.image_is_flat_of_geometric_profile B.mass _ fun μ hμ ↦ rescaled_weight_indicator_formula hc hγ hμ).transportData B.mass (t i)),
      B.φ, B.subspaceRank⟩,
    fun γ hγ ↦ ⟨fun d hd ↦ ?_, fun φ hφ ↦ ?_⟩⟩ <;>
  have hNormalizedWeightCondition := isDigitWeight_comp_scale_mod_prime hγ hc' <;>
  have hRescaledDecompositionSmul := B.B.smul c⁻¹ ⟨γ ∘ scaleModPrimePower p c, hNormalizedWeightCondition⟩ (rescaledDigitWeight hc ⟨γ, hγ⟩) fun μ ↦ rfl
  · rw [F_eq_weight_profile_image _ hγ]; refine (congrArg _ (hCombinedLineFormula ⟨γ, hγ⟩ d)).trans ?_
    simp only [map_filtration_finset_box, smul_box_fold_finset, F_eq_weight_profile_image B hNormalizedWeightCondition]
    exact congrArg _ (funext fun l ↦ (congrArg _ (hRescaledDecompositionSmul.F (reindex_vector_ne_zero hd))).trans
      (RankedSubspaceSystem.map_filtration_smul _ _ _ _))
  · rw [H_eq_weight_profile_image _ hγ]; refine (congrArg _ (hCombinedHyperplaneFormula ⟨γ, hγ⟩ φ)).trans ?_
    simp only [map_filtration_finset_box, smul_box_fold_finset, H_eq_weight_profile_image B hNormalizedWeightCondition]
    exact congrArg _ (funext fun l ↦ (congrArg _ (hRescaledDecompositionSmul.H (hφ.embedDigitCovector _))).trans
      (RankedSubspaceSystem.map_filtration_smul _ _ _ _))

end Shukta.DigitFiltrations.DigitReplication
end
open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.DigitReplication

open MetricCone

section Graph

variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}

/-- This is the rank of the join of matrix-column images of the selected filtration steps. -/
def matrixFiltrationJoinRank {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) :=
  RankedSubspaceSystem.subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r ↦ v r i) ((y i).step (a i)))

open RankedSubspaceSystem SubspaceSystem Set in
/-- Equality of all matrix filtration join ranks along a relation containing zero gives a common ranked model for the related filtrations. -/
theorem exists_common_model_of_join_rank (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F)
      (a : κ → ℝ), (∀ i, z i ∈ R) → matrixFiltrationJoinRank v (fun i ↦ (z i).1) a = matrixFiltrationJoinRank v (fun i ↦ (z i).2) a) :
    ∃ (M₀ : RankedSubspaceSystem.{0} K) (φ : M₀.toSubspaceSystem.Hom M.toSubspaceSystem) (ψ : M₀.toSubspaceSystem.Hom N.toSubspaceSystem)
      (hφ : ∀ S : M₀.Sub Unit, subspaceRank (M := M) (φ.app Unit S) = subspaceRank S)
      (hψ : ∀ S : M₀.Sub Unit, subspaceRank (M := N) (ψ.app Unit S) = subspaceRank S),
      ∀ z ∈ R, ∃ x, mapFiltration φ hφ x = z.1 ∧ mapFiltration ψ hψ x = z.2 := by
  classical
  let T := {t : (M.F × N.F) × ℝ // t.1 ∈ R}
  let small_bias_family : Set (M.Sub Unit) := range fun t : T ↦ t.1.1.1.step t.1.2
  let φ := M.generatedSubsystemInclusion small_bias_family
  have hφ : ∀ (ι : Type) [Fintype ι] (A : (M.gen small_bias_family).Sub ι), subspaceRank (φ.app ι A) = subspaceRank A :=
    fun _ _ ↦ gen_subspace_rank_eq M small_bias_family
  choose S hS using fun t : T ↦ (mem_range_gen_incl_iff M small_bias_family).2
    (isGeneratedSubspace_mem_closure M small_bias_family (.gen ⟨t, rfl⟩))
  let U : Option T → (M.gen small_bias_family).Sub Unit := fun o ↦ o.elim ⊤ S
  let V : Option T → N.Sub Unit := fun o ↦ o.elim ⊤ fun t ↦ t.1.1.2.step t.1.2
  have hgen : ∀ (ι : Type) [Fintype ι], (M.gen small_bias_family).generatedSubspaceClosure (range U) ι = univ := fun ι _ ↦
    gen_closure_eq_univ_of_surj_gens fun _ ⟨t, ht⟩ ↦ ⟨S t, ⟨some t, rfl⟩, (hS t).trans ht⟩
  let pair : Option T → M.F × N.F := fun o ↦ o.elim (0, 0) fun t ↦ t.1.1
  let level : Option T → ℝ := fun o ↦ o.elim 0 fun t ↦ t.1.2
  have hSlopeFamilyProperties : ∀ o, pair o ∈ R := by rintro (_ | t); exacts [h0, t.2]
  have hU : ∀ o, φ.app Unit (U o) = (pair o).1.step (level o) := by
    rintro (_ | t)
    exacts [by simpa [U, pair, level, ValuedFiltration.zero_filtration_step] using φ.subspace_hom_app_top, hS t]
  have hV : ∀ o, V o = (pair o).2.step (level o) := by
    rintro (_ | t) <;> simp [V, pair, level, ValuedFiltration.zero_filtration_step]
  have hSpanningFamily : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι K),
      subspaceRank (⨆ i, Sub.localFiltrationBoxDefect (fun k ↦ t k i) (U (a i))) =
        subspaceRank (⨆ i, Sub.localFiltrationBoxDefect (fun k ↦ t k i) (V (a i))) := by
    intro ι κ _ _ a t
    rw [← hφ κ (⨆ i, Sub.localFiltrationBoxDefect (fun k ↦ t k i) (U (a i))), hom_map_iSup_eq]
    simp only [Hom.subspace_hom_app_vector_image, hU, hV]
    exact h t (fun i ↦ pair (a i)) (fun i ↦ level (a i)) fun i ↦ hSlopeFamilyProperties (a i)
  obtain ⟨ψ, hMorphismsAgreeOnGenerators, hψ⟩ := exists_rank_preserving_hom (M.gen small_bias_family) N U V rfl rfl hgen hSpanningFamily
  refine ⟨M.gen small_bias_family, φ, ψ, hφ Unit, hψ Unit, fun z hz ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_preimage_filtration_of_steps φ (hφ Unit) (y := z.1) fun a ↦ ⟨S ⟨(z, a), hz⟩, hS _⟩
  exact ⟨x, hx, ValuedFiltration.ext (funext fun a ↦ (congrArg (ψ.app Unit) (isometric_hom_le_iff φ (hφ Unit)
    ((congrArg (ValuedFiltration.step · a) hx).trans (hS ⟨(z, a), hz⟩).symm))).trans (hMorphismsAgreeOnGenerators (some ⟨(z, a), hz⟩)))⟩

end Graph

open RankedSubspaceSystem in
/-- The joint range of two rank-preserving filtration maps from a common system is a pair fiber cone. -/
theorem is_pair_fiber_cone_range_two_maps {p : ℕ} [Fact p.Prime] {M₀ M N : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (φ : M₀.toSubspaceSystem.Hom M.toSubspaceSystem)
    (ψ : M₀.toSubspaceSystem.Hom N.toSubspaceSystem) (hφ) (hψ) :
    IsPairFiberCone (Set.range fun x ↦ (mapFiltration φ hφ x, mapFiltration ψ hψ x)) := by
  refine
    { zero := ⟨0, Prod.ext (map_filtration_zero φ hφ) (map_filtration_zero ψ hψ)⟩
      smul := ?_, box := ?_, closed := ?_, fib := ?_ }
  · rintro c _ _ ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (map_filtration_smul φ hφ c x) (map_filtration_smul ψ hψ c x)⟩
  · rintro _ _ _ _ ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨box x y, Prod.ext (map_filtration_convolution φ hφ x y) (map_filtration_convolution ψ hψ x y)⟩
  · exact (Isometry.of_dist_eq fun x y ↦ by
      rw [Prod.dist_eq, (isometry_map_filtration φ hφ).dist_eq, (isometry_map_filtration ψ hψ).dist_eq,
        max_self]).isClosedEmbedding.isClosed_range
  · classical
    intro nodes z z' s hz
    choose x hx using hz
    let y : OnePoint (ZMod p) → M₀.F := fun v ↦ if h : v ∈ nodes then x v h else 0
    refine ⟨realPlaceFourierKernel p nodes y s, Prod.ext ?_ ?_⟩ <;> dsimp only <;> rw [realPlaceFourierKernel, realPlaceFourierKernel, ← projective_conv_map_hom] <;>
      refine projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight ↦ ?_ <;>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 statusFlagWeight <;>
      rw [Function.leftInverse_invFun (primePointEmbedding p).injective u] <;>
      simp [y, hu, Prod.mk.inj (hx u hu)]

section Power

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}

open IndexedPartitionFiltration in
private theorem joinVal_eq_zero_of_all_zero {J} [DecidableEq J] s {x : J → IndexedPartitionFiltration RichIndex}
    (hx : ∀ i ∈ s, x i = inducedConstruction) : joinVal s x = inducedConstruction := by
  induction s using Finset.induction_on with
  | empty => exact joinVal_empty_eq_zero x
  | insert j s hj ih => rw [joinVal_insert_eq_add, hx j (Finset.mem_insert_self j s),
      ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi), add_zeroFiltration_right]

open IndexedPartitionFiltration in
private theorem joinVal_toFinset_eq_foldr {J} [DecidableEq J] (x : J → IndexedPartitionFiltration RichIndex) (l : List J)
    (hl : l.Nodup) : joinVal l.toFinset x = l.foldr (fun j y ↦ (x j).add y) inducedConstruction := by
  induction l with
  | nil => exact joinVal_empty_eq_zero x
  | cons j l ih => rw [List.toFinset_cons, joinVal_insert_eq_add, ih hl.of_cons, List.foldr_cons]

open List IndexedPartitionFiltration in
private theorem realization_foldr_add_eq_box {J : Type} [DecidableEq J] (x : J → IndexedPartitionFiltration RichIndex) (A : J → Finset RichIndex)
    (hx : ∀ j, (x j).IsSupportedFiltration (A j)) (hA : Pairwise fun i j ↦ Disjoint (A i) (A j)) (l : List J)
    (hl : l.Nodup) : W.F (l.foldr (fun j y ↦ (x j).add y) inducedConstruction) =
      (l.map fun j ↦ W.F (x j)).foldr box 0 := by
  induction l with
  | nil => exact W.realization_zero_test_function
  | cons j l ih =>
    have hj := (nodup_cons.1 hl).1
    have hFunctionalEquationData : (l.foldr (fun j y ↦ (x j).add y) inducedConstruction).IsSupportedFiltration (l.toFinset.biUnion A) := by
      rw [← joinVal_toFinset_eq_foldr x l hl.of_cons]
      exact isSupported_joinVal_disjoint _ x A (fun i _ ↦ hx i) fun i _ k _ ne ↦ hA ne
    have hdisj : Disjoint (A j) (l.toFinset.biUnion A) := Finset.disjoint_biUnion_right _ _ _
      |>.2 fun i hi ↦ hA fun e ↦ hj (e ▸ mem_toFinset.1 hi)
    rw [foldr_cons, W.add _ _ _ _ (hx j) hFunctionalEquationData hdisj, ih hl.of_cons, map_cons,
      foldr_cons]

/-- Realization sends the join of finitely many disjointly supported inputs to the convolution of their realizations. -/
theorem realization_joinVal_eq_box {J : Type} (s : Finset J) (x : J → IndexedPartitionFiltration RichIndex) (A : J → Finset RichIndex)
    (h : ∀ j, (x j).IsSupportedFiltration (A j)) (hd : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    W.F (IndexedPartitionFiltration.joinVal s x) = finsetBoxFold s fun j ↦ W.F (x j) := by
  classical
  conv_lhs => rw [← Finset.toList_toFinset s]
  rw [joinVal_toFinset_eq_foldr x _ s.nodup_toList, realization_foldr_add_eq_box x A h hd _ s.nodup_toList]
  rfl

open IndexedPartitionFiltration Finset in
theorem joinVal_univ_eq_single_of_zero {J} [Fintype J] [DecidableEq J] j {x : J → IndexedPartitionFiltration RichIndex}
    (h : ∀ i ≠ j, x i = inducedConstruction) : joinVal univ x = x j := by
  rw [← insert_erase (mem_univ j), joinVal_insert_eq_add,
    joinVal_eq_zero_of_all_zero _ fun i hi ↦ h i (ne_of_mem_erase hi), add_zeroFiltration_right]

open IndexedPartitionFiltration Function in
/-- A power with one active component realizes the normalized convolution of that component's replicated translates. -/
theorem realization_power_eq_normalized_box {m : ℕ} (c : ReplicationScheme m) (j : Fin m) {x : IndexedPartitionFiltration RichIndex} (hx : x.IsSupportedFiltration (c.I j)) :
    W.F (c.pow (update (fun _ ↦ .inducedConstruction) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • finsetBoxFold Finset.univ fun k ↦ c.g j k • W.F x := by
  have hPowerOrMembershipBound : c.pow (update (fun _ ↦ inducedConstruction) j x) =
      (joinVal Finset.univ fun k ↦ x.move (c.g j k).1).scaleFiltration (1 / √(c.q j : ℝ)) := by
    rw [ReplicationScheme.pow, listAdd_ofFn_eq_joinVal, joinVal_univ_eq_single_of_zero j fun i hi ↦ ?_]
    · rw [update_self, listAdd_ofFn_eq_joinVal]
    · rw [update_of_ne hi, listAdd_ofFn_eq_joinVal]
      simp only [zeroFiltration_move_eq]
      rw [joinVal_eq_zero_of_all_zero _ fun _ _ ↦ rfl, zeroFiltration_scale_eq
        (one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos i))))]
  have hMovedInputSupported := fun k ↦
    hx.move (c.move_coordPartition_eq j k) (c.move_complCoord_eq j k)
  have hd : Pairwise fun k k' ↦ Disjoint (c.I' j k) (c.I' j k') := fun k k' ne ↦
    c.disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e ↦ ne (by simpa using e)
  have hcoe : ((NNReal.sqrt (c.q j))⁻¹ : NNReal) = (1 / √(c.q j : ℝ) : ℝ) := by simp
  rw [hPowerOrMembershipBound, ← hcoe,
    W.scale _ _ (by simpa using (c.pos j).ne')
      ⟨_, isSupported_joinVal_disjoint _ _ _ (fun k _ ↦ hMovedInputSupported k) fun k _ k' _ ne ↦ hd ne⟩,
    realization_joinVal_eq_box _ _ (c.I' j) hMovedInputSupported hd]
  congr 2
  funext k
  exact (smul_realization_eq_realization_move (c.g j k) ⟨_, hx⟩).symm

open Fintype in
/-- This builds finite replication data from disjoint source supports and disjoint transported copies indexed by an arbitrary finite type. -/
private noncomputable def replicationDataOfIndexedBlocks {σ : Type} [Fintype σ] {I : σ → Finset RichIndex}
    (hI : Pairwise fun α β ↦ Disjoint (I α) (I β)) {q : σ → ℕ} (hq : ∀ α, 0 < q α)
    {g : ∀ α, Fin (q α) → DigitRenamingGroup}
    {I' : ∀ α, Fin (q α) → Finset RichIndex}
    (hg : ∀ α k, (coordPartition (I α)).move (g α k).1 = coordPartition (I' α k) ∧
      (complCoordPartition (I α)).move (g α k).1 = complCoordPartition (I' α k))
    (hI' : Pairwise fun a b : Σ α, Fin (q α) ↦ Disjoint (I' a.1 a.2) (I' b.1 b.2)) :
    ReplicationScheme (card σ) where
  I j := I ((equivFin σ).symm j)
  disjoint_base_supports j j' ne := hI ((equivFin σ).symm.injective.ne ne)
  q j := q ((equivFin σ).symm j)
  pos j := hq _
  g j k := g _ k
  I' j k := I' _ k
  move_coordPartition_eq j k := (hg _ k).1
  move_complCoord_eq j k := (hg _ k).2
  disjoint_copies := by
    rintro ⟨a, k⟩ ⟨b, l⟩ ne
    refine hI' (i := ⟨_, k⟩) (j := ⟨_, l⟩) fun e ↦ ne ?_
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := (equivFin σ).symm.injective e₁
    rw [eq_of_heq e₂]

open IndexedPartitionFiltration Function in
/-- Normalized convolution of disjoint translated copies preserves the matrix join ranks of the associated family of filtration steps. -/
theorem matrix_join_rank_eq_of_replication {σ : Type} [Fintype σ] {I : σ → Finset RichIndex}
    (disjoint_base_supports : Pairwise fun α β ↦ Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → DigitRenamingGroup} {I' : ∀ α, Fin (q α) → Finset RichIndex}
    (move_coordPartition_eq : ∀ α k, (coordPartition (I α)).move (g α k).1 = coordPartition (I' α k) ∧
      (complCoordPartition (I α)).move (g α k).1 = complCoordPartition (I' α k))
    (disjoint_copies : Pairwise fun a b : Σ α, Fin (q α) ↦ Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) a
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, IsSupportedFiltration x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • finsetBoxFold Finset.univ fun k ↦ g α k • W.F x)) :
    matrixFiltrationJoinRank v (fun i ↦ (z i).1) a = matrixFiltrationJoinRank v (fun i ↦ (z i).2) a := by
  classical
  set c := replicationDataOfIndexedBlocks disjoint_base_supports pos move_coordPartition_eq disjoint_copies
  have hExistsSupportedComponents : ∀ i, ∃ x : Fin (Fintype.card σ) → IndexedPartitionFiltration RichIndex, (∀ j, (x j).IsSupportedFiltration (c.I j)) ∧
      z i = (W.F (listAddFiltration (List.ofFn x)), W.F (c.pow x)) := by
    intro i
    rcases hz i with hVanishing | ⟨α, x, hx, hzi⟩
    · refine ⟨fun _ ↦ inducedConstruction, fun _ ↦ isSupported_zeroFiltration, ?_⟩
      rw [hVanishing, c.replication_pow_zero.1, c.replication_pow_zero.2, W.realization_zero_test_function]
    · obtain ⟨j, rfl⟩ := (Fintype.equivFin σ).symm.surjective α
      refine ⟨update (fun _ ↦ inducedConstruction) j x, fun j' ↦ ?_, ?_⟩
      · by_cases h : j' = j <;> simp [h, isSupported_zeroFiltration]
        exact hx
      · rw [hzi, listAdd_ofFn_eq_joinVal, joinVal_univ_eq_single_of_zero j fun i hi ↦ update_of_ne hi _ _,
          update_self, realization_power_eq_normalized_box c j hx]
        rfl
  choose x hx hzx using hExistsSupportedComponents
  simp only [hzx]
  exact (W.power c v x a hx).symm

end Power

end Shukta.DigitFiltrations.DigitReplication
end
end
end
