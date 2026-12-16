module

public import DigitFiltration.Projective.FlatConfigurationOrder
public import DigitFiltration.Projective.CommonSlopeWitnesses
public import PolynomialFiltration.CellSpecialization
import Ultraproduct.EquivariantExtensions

/-! Constructs dense projective step families and expresses star evaluations through prime-scale rounding deviations of represented profiles. -/

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization
/-- A compatible family of projective steps on a dense set of scales, ordered between nearby scales with a factor p upper bound. -/
structure DenseProjectiveStepFamily (X : ProjectiveDigitRealization a) where
  Λ : Set ℝ≥0
  dense : Dense Λ
  P : ℝ≥0 → ProjectiveDigitRealization a
  is_projective_step_at_scale : ∀ l ∈ Λ, HasSharpStarComparison (l • X) (P l)
  base : ∀ l ∈ Λ, AreCompatibleRealizations X (P l)
  compat : ∀ l ∈ Λ, ∀ l' ∈ Λ, AreCompatibleRealizations (P l) (P l')
  mono : ∀ l ∈ Λ, ∀ l' ∈ Λ, 0 < l → l < l' → l' < p * l →
    Le (P l) (P l') ∧ Le (P l') ((p : ℝ≥0) • P l)
open Real in
private theorem DenseProjectiveStepFamily.exists_interval_subspace_order_map [IsAlgClosed K] (hM : M.totalValuation = 1) {X : ProjectiveDigitRealization a}
    (P : DenseProjectiveStepFamily X) {l₀} (h₀ : l₀ ∈ P.Λ) (hpos : 0 < l₀) :
    Nonempty (ConfigurationSpectrum.SpectralResolution X (P.P l₀) l₀
      {t | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hl : (0 : ℝ) < l₀ := hpos
  have hX l (h : l ∈ P.Λ) := (P.is_projective_step_at_scale l h).le hM
  have hPrimeScaledLevelCondition : ∀ t : ℝ, 0 ≤ t → (p * t).toNNReal = (p : ℝ≥0) * t.toNNReal := fun t ht ↦ by
    rw [toNNReal_mul (by positivity), toNNReal_natCast]
  have c₀ := P.base l₀ h₀
  have u₀ : Le (P.P l₀) ((p : ℝ≥0) • P.P l₀) := by
    simpa only [digit_realization_one_smul] using scaled_realization_le_of_le (P.P l₀) (s := 1) (by exact_mod_cast hp.le)
  let Q : ℝ → ProjectiveDigitRealization a := fun t ↦
    if t ≤ l₀ then P.P l₀ else if p * (l₀ : ℝ) ≤ t then (p : ℝ≥0) • P.P l₀ else P.P t.toNNReal
  have cases : ∀ t ∈ {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ},
      (t ≤ l₀ ∧ Q t = P.P l₀) ∨ (p * (l₀ : ℝ) ≤ t ∧ Q t = (p : ℝ≥0) • P.P l₀) ∨
      (l₀ < t ∧ t < p * l₀ ∧ t.toNNReal ∈ P.Λ ∧ Q t = P.P t.toNNReal) := fun t ht ↦ by
    by_cases h₁ : t ≤ l₀
    · exact .inl ⟨h₁, by simp [Q, h₁]⟩
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · exact .inr (.inl ⟨h₂, by simp [Q, h₁, h₂]⟩)
    refine .inr (.inr ⟨not_le.1 h₁, not_le.1 h₂, ?_, by simp [Q, h₁, h₂]⟩)
    exact (ht.resolve_left h₁).resolve_left h₂
  have lt {s t : ℝ} (hs : 0 < s) (h : s < t) : s.toNNReal < t.toNNReal :=
    (toNNReal_lt_toNNReal_iff (hs.trans h)).2 h
  have basisPermutationAction : ∀ t ∈ _, (Le (P.P l₀) (Q t) ∧ Le (Q t) ((p : ℝ≥0) • P.P l₀)) ∧ (Q t).IsSharpStar ∧
      ∃ l ∈ P.Λ, ∃ c : ℝ≥0, Q t = c • P.P l := fun t ht ↦ by
    rcases cases t ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨h₁, h₂, hΛ, e⟩ <;> rw [e]
    · exact ⟨⟨Le.reductionChain_refl _, u₀⟩, (P.is_projective_step_at_scale l₀ h₀).conv_triple_eq_self, l₀, h₀, 1, (digit_realization_one_smul _).symm⟩
    · exact ⟨⟨u₀, Le.reductionChain_refl _⟩, (is_sharp_star_prime_smul_iff hM).2 (P.is_projective_step_at_scale l₀ h₀).conv_triple_eq_self, l₀, h₀, p, rfl⟩
    refine ⟨P.mono l₀ h₀ _ hΛ hpos ?_ ?_, (P.is_projective_step_at_scale _ hΛ).conv_triple_eq_self, _, hΛ, 1, (digit_realization_one_smul _).symm⟩
    · simpa using lt hl h₁
    · simpa [hPrimeScaledLevelCondition _ hl.le] using lt (by linarith) h₂
  refine ConfigurationSpectrum.exists_interval_subspace_order_map hM Q (P.is_projective_step_at_scale l₀ h₀).conv_triple_eq_self c₀.symm ?_ ?_
    (fun t h ↦ (basisPermutationAction t h).2.1) (fun t h ↦ (basisPermutationAction t h).1.1) (fun t h ↦ (basisPermutationAction t h).1.2) ?_
    (fun t _ h ↦ by simp [Q, h.le]) (fun t _ h ↦ by simp [Q, h, show ¬ t ≤ l₀ by nlinarith]) ?_ ?_
  · intro t ht
    obtain ⟨l, hl, c, e⟩ := (basisPermutationAction t ht).2.2
    simpa only [e, digit_realization_one_smul] using ((P.base l hl).smul 1 c).symm
  · intro s hs t ht
    obtain ⟨⟨l, hl, c, e⟩, ⟨l', hl', c', e'⟩⟩ := And.intro (basisPermutationAction s hs).2.2 (basisPermutationAction t ht).2.2
    exact e ▸ e' ▸ (P.compat l hl l' hl').smul c c'
  · intro s hs t ht hst
    by_cases h₁ : s ≤ l₀
    · simpa [Q, h₁] using (basisPermutationAction t ht).1.1
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · simpa [Q, h₂, show ¬ t ≤ l₀ by nlinarith] using (basisPermutationAction s hs).1.2
    have h₃ : ¬ p * (l₀ : ℝ) ≤ s := fun h ↦ h₂ (h.trans hst)
    simp only [Q, h₁, h₂, h₃, show ¬ t ≤ l₀ by linarith, ↓reduceIte]
    rcases hst.eq_or_lt with rfl | hlt
    · exact Le.reductionChain_refl _
    refine (P.mono _ ((hs.resolve_left h₁).resolve_left h₃) _
      ((ht.resolve_left (by linarith)).resolve_left h₂) (toNNReal_pos.2 (by linarith))
      (lt (by linarith) hlt) ?_).1
    rw [← hPrimeScaledLevelCondition _ (by linarith)]
    exact lt (by linarith) (by nlinarith)
  · intro t ht
    rcases cases t ht with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, h, hΛ, e⟩ <;> rw [e]
    · rw [min_eq_left (by nlinarith)]
      exact (scaled_realization_le_of_le X (toNNReal_le_iff_le_coe.2 h)).trans (hX l₀ h₀).1
        (by simpa only [digit_realization_one_smul] using c₀.smul _ 1)
    · rw [min_eq_right h, hPrimeScaledLevelCondition _ hl.le, toNNReal_coe, ← digit_realization_smul_smul]
      exact (hX l₀ h₀).1.smul _
    · rw [min_eq_left h.le]
      exact (hX _ hΛ).1
  · intro t ht hlt
    rw [hPrimeScaledLevelCondition t (hl.le.trans hlt), ← digit_realization_smul_smul]
    rcases cases t ht with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, -, hΛ, e⟩ <;> rw [e]
    · rw [le_antisymm h hlt, toNNReal_coe]
      exact (hX l₀ h₀).2
    · have h' : (p : ℝ≥0) * l₀ ≤ t.toNNReal := by
        simpa only [hPrimeScaledLevelCondition _ hl.le, toNNReal_coe] using toNNReal_le_toNNReal h
      refine ((hX l₀ h₀).2.smul p).trans (Le.smul ?_ p) ?_
      · rw [digit_realization_smul_smul]; exact scaled_realization_le_of_le X h'
      · simpa only [digit_realization_smul_smul] using (c₀.smul (p * t.toNNReal) p).symm
    · exact (hX _ hΛ).2
open Real Metric in
theorem DenseProjectiveStepFamily.profile_representation [IsAlgClosed K] (hM : M.totalValuation = 1) {X : ProjectiveDigitRealization a} (P : DenseProjectiveStepFamily X) :
    Nonempty (ProfileRepresentation X) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨l₀, h₀, h₁, h₂⟩ := P.dense.exists_between hp
  obtain ⟨R⟩ := P.exists_interval_subspace_order_map hM h₀ (zero_lt_one.trans h₁)
  have h₁' : (1 : ℝ) < l₀ := by exact_mod_cast h₁
  refine (R.nonempty_spec_of_dense_resolution hM (dense_iff.2 fun x r hr ↦ ?_) (P.is_projective_step_at_scale l₀ h₀).conv_triple_eq_self).elim
    fun S ↦ S.profile_representation h₁' (by exact_mod_cast h₂) hM
  rcases le_or_gt x l₀ with hx | hx
  · exact ⟨x, mem_ball_self hr, .inl hx⟩
  obtain ⟨z, hz, hxz, hzr⟩ := P.dense.exists_between
    ((toNNReal_lt_toNNReal_iff (by linarith)).2 (lt_add_of_pos_right x hr))
  have := (toNNReal_lt_iff_lt_coe (by linarith)).1 hxz
  have := lt_toNNReal_iff_coe_lt.1 hzr
  exact ⟨z, by rw [mem_ball, dist_eq, abs_lt]; constructor <;> linarith, by simp [hz]⟩

end Shukta.DigitFiltrations
end
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.BoundedMeasurableProfile
variable {p : ℕ}

theorem measurable_bdd_restrict_profile (γ : BoundedMeasurableProfile (p := p)) {A} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)

def on (γ : BoundedMeasurableProfile (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : BoundedMeasurableProfile (p := p) := ⟨_, measurable_bdd_restrict_profile γ hA⟩
open Real in
theorem measurable_bdd_toNNReal : Measurable toNNReal ∧ BddAbove (toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_id.real_toNNReal, (p : ℝ).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact toNNReal_le_toNNReal hμ.2.le

protected def identityHom : BoundedMeasurableProfile (p := p) := ⟨_, measurable_bdd_toNNReal⟩
def inducedValuation (γ : BoundedMeasurableProfile (p := p)) (n : ℤ) := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem measurable_set_geometric_level (γ : BoundedMeasurableProfile (p := p)) (n : ℤ) : MeasurableSet (γ.inducedValuation n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem one_lt_prime_real : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

theorem round_up_mem_Ico_mul_prime (ht : 0 < t) (hμ : 0 < μ) : t ≤ roundUpGeometric p t μ ∧ roundUpGeometric p t μ < p * t := by
  rw [roundUpGeometric, ite_eq_right ht.ne']
  exact GeometricRounding.stepBoxUnion_mem_sublattice one_lt_prime_real ht hμ

theorem round_up_mem_Icc_mul_prime (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ roundUpGeometric p t μ ∧ roundUpGeometric p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [roundUpGeometric]
  · exact (round_up_mem_Ico_mul_prime ht hμ).imp_right le_of_lt

theorem round_up_eq_of_geometric_window (ht : 0 < t) (hμ : 0 < μ) {n : ℤ}
    (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    roundUpGeometric p t μ = μ * (p : ℝ) ^ n := by
  rw [roundUpGeometric, ite_eq_right ht.ne', GeometricRounding.eq_of_same_limit_data one_lt_prime_real hμ (GeometricRounding.stepBoxUnion_mem_sublattice one_lt_prime_real ht hμ) h]

theorem round_up_geometric_idempotent (ht : 0 < t) (hμ : 0 < μ) : roundUpGeometric p (roundUpGeometric p t μ) μ = roundUpGeometric p t μ := by
  have hc := ht.trans_le (round_up_mem_Ico_mul_prime (p := p) ht hμ).1
  obtain ⟨N, e⟩ : ∃ N : ℤ, roundUpGeometric p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hc ⊢
  exact round_up_eq_of_geometric_window hc hμ ⟨le_rfl, lt_mul_of_one_lt_left hc one_lt_prime_real⟩

/-- Within a factor p increase of the threshold, the rounded value is unchanged or multiplied by p. -/
theorem round_up_eq_or_mul_of_nearby {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    roundUpGeometric p t' μ = roundUpGeometric p t μ ∨ roundUpGeometric p t' μ = p * roundUpGeometric p t μ := by
  have hw := round_up_mem_Ico_mul_prime (p := p) ht hμ
  have hp := one_pos.trans (one_lt_prime_real (p := p))
  obtain ⟨N, e⟩ : ∃ N : ℤ, roundUpGeometric p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hw ⊢
  by_cases hc : t' ≤ μ * (p : ℝ) ^ N
  · exact .inl (round_up_eq_of_geometric_window (ht.trans h) hμ ⟨hc, by nlinarith⟩)
  have e' : μ * (p : ℝ) ^ (N + 1) = p * (μ * (p : ℝ) ^ N) := by rw [zpow_add_one₀ hp.ne']; ring
  exact .inr ((round_up_eq_of_geometric_window (ht.trans h) hμ (by rw [e']; constructor <;> nlinarith)).trans e')

variable (γ : BoundedMeasurableProfile (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
private theorem profile_rounding_bounds : (γ.1 μ : ℝ) ≤ roundUpGeometric p (γ.1 μ) μ ∧ roundUpGeometric p (γ.1 μ) μ ≤ p * γ.1 μ :=
  round_up_mem_Icc_mul_prime (γ.1 μ).coe_nonneg (one_pos.trans_le hμ.1)

theorem coe_rounded_profile_apply : (γ.roundProfileUp.1 μ : ℝ) = roundUpGeometric p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).coe_nonneg.trans (profile_rounding_bounds γ hμ).1)

theorem profile_le_rounded_profile : γ.1 μ ≤ γ.roundProfileUp.1 μ :=
  NNReal.coe_le_coe.1 ((profile_rounding_bounds γ hμ).1.trans_eq (coe_rounded_profile_apply γ hμ).symm)

theorem rounded_profile_le_prime_mul : γ.roundProfileUp.1 μ ≤ p * γ.1 μ :=
  NNReal.coe_le_coe.1 <| by simpa [coe_rounded_profile_apply γ hμ] using (profile_rounding_bounds γ hμ).2

theorem rounded_profile_eq_zero_or_geom_level : γ.roundProfileUp.1 μ = 0 ∨ ∃ n : ℤ, γ.roundProfileUp.1 μ = μ * (p : ℝ) ^ n := by
  have e := coe_rounded_profile_apply γ hμ
  unfold roundUpGeometric at e
  split_ifs at e
  exacts [.inl (by exact_mod_cast e), .inr ⟨_, e⟩]

theorem coe_excess_eq_max : (γ.roundingExcess.1 μ : ℝ) = max (roundUpGeometric p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  change ((γ.roundProfileUp.1 μ - (p + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, coe_rounded_profile_apply γ hμ]
  congr 1; push_cast; ring

theorem coe_shortfall_eq_max : (γ.roundingShortfall.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - roundUpGeometric p (γ.1 μ) μ) 0 := by
  change (((p + 1) / 2 * γ.1 μ - γ.roundProfileUp.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, coe_rounded_profile_apply γ hμ]
  congr 1; push_cast; ring

theorem shortfall_sub_excess_eq : (γ.roundingShortfall.1 μ - γ.roundingExcess.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - roundUpGeometric p (γ.1 μ) μ := by
  rw [coe_shortfall_eq_max γ hμ, coe_excess_eq_max γ hμ, max_def, max_def]
  split_ifs <;> linarith

omit hμ in
theorem shortfall_mul_excess_eq_zero μ : γ.roundingShortfall.1 μ * γ.roundingExcess.1 μ = 0 := by
  rcases le_total ((p + 1) / 2 * γ.1 μ) (γ.roundProfileUp.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)

theorem excess_add_shortfall_sq :
    (γ.roundingExcess.1 μ + γ.roundingShortfall.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - roundUpGeometric p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.roundingShortfall.1 μ * γ.roundingExcess.1 μ : ℝ) = 0 := by exact_mod_cast shortfall_mul_excess_eq_zero γ μ
  rw [← shortfall_sub_excess_eq γ hμ]
  linear_combination 4 * h

theorem midpoint_add_excess_eq_round_shortfall : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.roundingExcess.1 μ = 2 * γ.roundProfileUp.1 μ + 2 * γ.roundingShortfall.1 μ := by
  apply NNReal.coe_injective
  push_cast
  linarith [shortfall_sub_excess_eq γ hμ, coe_rounded_profile_apply γ hμ]

omit hμ in
theorem twice_excess_le_mul_rounded μ : 2 * γ.roundingExcess.1 μ ≤ ((p : ℝ≥0) + 2) * γ.roundProfileUp.1 μ :=
  mul_le_mul' le_add_self tsub_le_self

theorem twice_shortfall_le_mul_rounded : 2 * γ.roundingShortfall.1 μ ≤ ((p : ℝ≥0) + 2) * γ.roundProfileUp.1 μ := by
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [coe_shortfall_eq_max γ hμ, coe_rounded_profile_apply γ hμ, max_def]
  have h := (γ.1 μ).coe_nonneg.trans (profile_rounding_bounds γ hμ).1
  split_ifs <;> nlinarith [(profile_rounding_bounds γ hμ).1, mul_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) h]

end Shukta.DigitFiltrations.BoundedMeasurableProfile
end
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
namespace ProfileRepresentation
open ProjectiveDigitRealization ConfigurationSpectrum
variable [IsAlgClosed K] (hM : M.totalValuation = 1) {X : ProjectiveDigitRealization a} (B : ProfileRepresentation X)
include hM
private theorem profile_restrict_level_is_flat (γ : BoundedMeasurableProfile) {A : Set ℝ} (hA : MeasurableSet A) {n}
    (h : A ⊆ γ.inducedValuation n) : (B.filtrationEntropyProfile (γ.on hA)).IsSharpStar := by
  refine ((B.indicator_profile_is_flat A _ fun _ ↦ rfl).is_sharp_star_prime_zpow_smul hM n).congr hM
    (configuration_eqv_symm (B.profile_image_eqv_of_eq_smul_on (γ := (BoundedMeasurableProfile.identityHom (p := p)).on hA) fun μ hμ ↦ ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    exact NNReal.eq <| by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by linarith [hμ.1]), h hμA]; push_cast; ring
  · simp [hμA]
open Set in
private theorem profile_restrict_finite_levels_is_flat (γ : BoundedMeasurableProfile) (s : Finset ℤ)
    (hs : MeasurableSet (⋃ n ∈ s, γ.inducedValuation n)) : (B.filtrationEntropyProfile (γ.on hs)).IsSharpStar := by
  induction s using Finset.induction_on with
  | empty =>
    refine (is_sharp_star_zero_smul hM (B.filtrationEntropyProfile γ)).congr hM (configuration_eqv_symm (B.profile_image_eqv_of_eq_smul_on fun μ _ ↦ ?_))
    simp [BoundedMeasurableProfile.on]
  | insert n s hn ih =>
    have hA := s.measurableSet_biUnion fun n _ ↦ γ.measurable_set_geometric_level n
    have hd : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ γ.inducedValuation n ∩ ⋃ m ∈ s, γ.inducedValuation m := fun μ hμ ⟨hn', hs⟩ ↦ by
      obtain ⟨m, hm, hs⟩ := mem_iUnion₂.1 hs
      have hp := BoundedMeasurableProfile.one_lt_prime_real (p := p)
      refine hn (zpow_right_injective₀ (by linarith) hp.ne' (mul_left_cancel₀ ?_
        ((hn' : _ = _).symm.trans hs)) ▸ hm)
      linarith [hμ.1]
    revert hs
    rw [Finset.set_biUnion_insert]
    refine fun _ ↦ IsSharpStar.joinVal hM (B.is_profile_sum_of_eq_add_on (γ := γ.on (γ.measurable_set_geometric_level n))
      (γ' := γ.on hA) fun μ hμ ↦ indicator_union_of_notMem_inter (hd μ hμ) γ.1) ?_
      (profile_restrict_level_is_flat hM B γ _ subset_rfl) (ih _)
    rw [B.cone_pairing_eq_joint_moment, ← integral_zero ℝ ℝ]
    refine B.profile_integral_congr_on_interval fun μ hμ ↦ ?_
    change ((indicator _ γ.1 μ : ℝ≥0) : ℝ) * (indicator _ γ.1 μ : ℝ≥0) = 0
    by_cases h : μ ∈ γ.inducedValuation n
    · simp [indicator_of_notMem fun h' ↦ hd μ hμ ⟨h, h'⟩]
    · simp [h]
open Real Set in
omit [IsAlgClosed K] hM in
/-- Restricting the profile to sets eventually containing each point of its support yields convergence of the corresponding configurations. -/
private theorem tendsto_restrict_profile_image (γ : BoundedMeasurableProfile) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    ConfigurationConvergence (fun n ↦ B.filtrationEntropyProfile (γ.on (hA n))) (B.filtrationEntropyProfile γ) := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  have hI := tendsto_integral_of_dominated_convergence (f := 0) (fun _ ↦ (C : ℝ) ^ 2)
    (fun n ↦ (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const
      2).aestronglyMeasurable) (integrable_const _) (fun n ↦ B.ae_mem_fundamental_interval.mono fun μ hμ ↦ ?_)
    (B.ae_mem_fundamental_interval.mono fun μ hμ ↦ ?_)
  · have hs := hI.sqrt
    simp only [Pi.zero_apply, integral_zero, sqrt_zero] at hs
    exact ⟨tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n ↦
        (congrArg sqrt (B.dist_sq_eq_slope_difference_moment (γ.on (hA n)) γ).1).symm.trans (sqrt_sq dist_nonneg)),
      tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n ↦
        (congrArg sqrt (B.dist_sq_eq_slope_difference_moment (γ.on (hA n)) γ).2).symm.trans (sqrt_sq dist_nonneg))⟩
  · have h₁ : (((A n).indicator γ.1 μ : ℝ≥0) : ℝ) ≤ γ.1 μ :=
      NNReal.coe_le_coe.2 (indicator_le_self _ _ μ)
    have h₂ := hC ⟨μ, hμ, rfl⟩
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (((A n).indicator γ.1 μ : ℝ≥0) - γ.1 μ : ℝ) ^ 2 ≤ _
    nlinarith [((A n).indicator γ.1 μ).2]
  · rcases h μ hμ with h0 | hEventuallyLocal
    · simp [BoundedMeasurableProfile.on, indicator, h0]
    · exact tendsto_const_nhds.congr' (hEventuallyLocal.mono fun n hn ↦ by simp [BoundedMeasurableProfile.on, hn])
theorem image_is_flat_of_geometric_profile (γ : BoundedMeasurableProfile)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.filtrationEntropyProfile γ).IsSharpStar := by
  have hA := fun N : ℕ ↦
    (Finset.Icc (-(N : ℤ)) N).measurableSet_biUnion fun n _ ↦ γ.measurable_set_geometric_level n
  have hl := tendsto_restrict_profile_image B γ hA fun μ hμ ↦ (h μ hμ).imp_right fun ⟨n, hn⟩ ↦
    (eventually_ge_atTop n.natAbs).mono fun N hN ↦
      Set.mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hn⟩
  exact IsSharpStar.realization_le_of_tendsto hM (fun N ↦ profile_restrict_finite_levels_is_flat hM B γ _ _) hl.1 hl.2
theorem rounded_profile_image_is_flat (γ : BoundedMeasurableProfile) : (B.filtrationEntropyProfile γ.roundProfileUp).IsSharpStar :=
  image_is_flat_of_geometric_profile hM B γ.roundProfileUp fun _ ↦ γ.rounded_profile_eq_zero_or_geom_level
/-- The star evaluation of a represented profile equals the projective line of the profile given by twice the absolute rounding deviation. -/
theorem star_eq_image_of_rounding_deviation (γ : BoundedMeasurableProfile) (s) :
    (B.filtrationEntropyProfile γ).star 1 (primePointEmbedding p s) = (B.filtrationEntropyProfile ((γ.roundingExcess.add γ.roundingShortfall).smul 2)).projectivePointFiltration s := by
  have le : ∀ {δ δ' : BoundedMeasurableProfile} {c : ℝ≥0}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.filtrationEntropyProfile δ) (c • B.filtrationEntropyProfile δ') := fun {δ δ' c} h ↦
    (B.profile_image_le_of_pointwise_le (γ' := δ'.smul c) h).congr (configuration_eqv_refl _) (B.profile_image_eqv_of_eq_smul_on fun _ _ ↦ rfl)
  rw [(B.is_profile_sum_of_eq_add_on (γ := γ.roundingShortfall.smul 2) (γ' := γ.roundingExcess.smul 2) (sumProfile := (γ.roundingExcess.add γ.roundingShortfall).smul 2)
    fun _ _ ↦ (mul_add _ _ _).trans (add_comm _ _)).projectivePointFiltration s]
  refine star_eq_conv_of_orthogonal_sums hM (rounded_profile_image_is_flat hM B γ) (B.profile_image_le_of_pointwise_le fun _ ↦ γ.profile_le_rounded_profile)
    (le fun _ ↦ γ.rounded_profile_le_prime_mul) (le fun _ ↦ γ.twice_shortfall_le_mul_rounded) (le fun μ _ ↦ γ.twice_excess_le_mul_rounded μ)
    (B.compat_of_isDominated _ _) ?_ (configuration_sum_congr_eqv (B.add _ _ _ fun _ ↦ rfl) (B.smul _ γ _ fun _ ↦ rfl)
      (configuration_eqv_refl _) (configuration_eqv_refl _))
    (configuration_sum_congr_eqv (B.is_profile_sum_of_eq_add_on (γ := γ.roundProfileUp.smul 2) (γ' := γ.roundingShortfall.smul 2)
      (sumProfile := (γ.smul ((p : ℝ≥0) + 1)).add (γ.roundingExcess.smul 2)) fun _ ↦ γ.midpoint_add_excess_eq_round_shortfall)
      (B.smul _ _ _ fun _ ↦ rfl) (configuration_eqv_refl _) (configuration_eqv_refl _)) s
  rw [B.cone_pairing_eq_joint_moment, ← integral_zero ℝ ℝ]
  refine integral_congr_ae (.of_forall fun μ ↦ ?_)
  change ((2 * γ.roundingShortfall.1 μ : ℝ≥0) : ℝ) * ((2 * γ.roundingExcess.1 μ : ℝ≥0) : ℝ) = 0
  rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.shortfall_mul_excess_eq_zero, mul_zero, NNReal.coe_zero]
theorem energy_sq_eq_profile_rounding_energy γ : (B.filtrationEntropyProfile γ).S ^ 2 = γ.profileRoundingEnergy B.m := by
  rw [S, show (OnePoint.infty : OnePoint K) = primePointEmbedding p OnePoint.infty by simp [primePointEmbedding],
    star_eq_image_of_rounding_deviation hM B, midpoint_norm_sq, ← configuration_pairing_self, B.cone_pairing_eq_joint_moment, BoundedMeasurableProfile.profileRoundingEnergy, ← integral_div]
  refine B.profile_integral_congr_on_interval fun μ hμ ↦ ?_
  dsimp only [BoundedMeasurableProfile.smul, BoundedMeasurableProfile.add]
  push_cast
  linear_combination 2 * γ.excess_add_shortfall_sq hμ
private theorem is_projective_step_of_rounding_sq_eq {γ δ} (hδ : (B.filtrationEntropyProfile δ).IsSharpStar) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - BoundedMeasurableProfile.roundUpGeometric p (γ.1 μ) μ) ^ 2) :
    HasSharpStarComparison (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile δ) := by
  refine ⟨B.compat_of_isDominated γ δ, hδ, (sq_eq_sq₀ (radial_norm_nonneg _) dist_nonneg).1 ?_⟩
  have hx : γ.profileRoundingEnergy B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [BoundedMeasurableProfile.profileRoundingEnergy, ← integral_div]
    exact B.profile_integral_congr_on_interval fun μ hμ ↦ by rw [← h μ hμ]; ring
  change (B.filtrationEntropyProfile γ).S ^ 2 = scaledMidpointDistance (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile δ) ^ 2
  rw [energy_sq_eq_profile_rounding_energy hM B, hx, B.profile_integral_comparison, scaled_midpoint_dist_sq_eq (B.compat_of_isDominated γ δ), ← configuration_pairing_self, ← configuration_pairing_self]
  ring
theorem rounded_profile_is_projective_step (γ : BoundedMeasurableProfile) : HasSharpStarComparison (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ.roundProfileUp) :=
  is_projective_step_of_rounding_sq_eq hM B (rounded_profile_image_is_flat hM B γ) fun μ hμ ↦ by rw [γ.coe_rounded_profile_apply hμ]
set_option linter.unusedSectionVars false in
theorem norm_sq_mixed_rounding_coords (γ : BoundedMeasurableProfile) (i) : radialNorm (B.realizeFiltration γ.roundingExcess γ.roundingShortfall i) ^ 2 = γ.profileRoundingEnergy B.m / 2 := by
  rw [B.norm_sq_mixed_coords_eq_integral, BoundedMeasurableProfile.profileRoundingEnergy, ← integral_div]
  exact B.profile_integral_congr_on_interval fun μ hμ ↦ by rw [← γ.shortfall_sub_excess_eq hμ]; ring
open BoundedMeasurableProfile in
theorem rounded_const_projective_step_of_nearby {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    HasSharpStarComparison (B.filtrationEntropyProfile (const l).roundProfileUp) (B.filtrationEntropyProfile (const l').roundProfileUp) := by
  refine is_projective_step_of_rounding_sq_eq hM B (rounded_profile_image_is_flat hM B _) fun μ hμ ↦ ?_
  have hμ0 := one_pos.trans_le hμ.1
  have hl : (0 : ℝ) < l := h0
  rw [coe_rounded_profile_apply _ hμ, coe_rounded_profile_apply _ hμ]
  dsimp only [const]
  rw [round_up_geometric_idempotent hl hμ0]
  rcases round_up_eq_or_mul_of_nearby (t' := l') hl hμ0 (by exact_mod_cast h) (by exact_mod_cast h') with e | e
    <;> rw [e]; ring
open BoundedMeasurableProfile in
theorem star_const_norm_sq_eq_integral l (hl : 0 < l) : radialNorm (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [star_smul_input_eq hM X l, ← (B.profile_image_const_eqv_smul l).star hM]
  change (B.filtrationEntropyProfile (const l)).S ^ 2 = _
  rw [energy_sq_eq_profile_rounding_energy hM B, profileRoundingEnergy]
  exact integral_congr_ae (.of_forall fun μ ↦ by
    dsimp only [const]; rw [roundUpGeometric, ite_eq_right (by exact_mod_cast hl.ne')])
end ProfileRepresentation
end Shukta.DigitFiltrations
end
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.RoundingMeasureAnalysis
open BoundedMeasurableProfile
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}
theorem one_lt_prime_real : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem round_up_eq_of_pos (ht : 0 < t) μ :
    roundUpGeometric p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := by simp [roundUpGeometric, ht.ne']
theorem round_up_bounds_strict_upper (ht : 0 < t) (hμ : 0 < μ) : t ≤ roundUpGeometric p t μ ∧ roundUpGeometric p t μ < p * t := by
  rw [round_up_eq_of_pos ht]; exact GeometricRounding.stepBoxUnion_mem_sublattice one_lt_prime_real ht hμ
theorem round_up_eq_of_geometric_window (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n)
    (h₂ : μ * (p : ℝ) ^ n < p * t) : roundUpGeometric p t μ = μ * (p : ℝ) ^ n := by
  rw [round_up_eq_of_pos ht, GeometricRounding.eq_of_same_limit_data one_lt_prime_real hμ (GeometricRounding.stepBoxUnion_mem_sublattice one_lt_prime_real ht hμ) ⟨h₁, h₂⟩]
theorem round_up_eq_base_of_in_window (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : roundUpGeometric p t μ = μ := by
  simpa using round_up_eq_of_geometric_window (n := 0) ht (ht.trans_le h₁) (by simpa) (by simpa)
theorem round_up_base_mul_prime (hμ : 0 < μ) (ht : 0 ≤ t) : roundUpGeometric p t (p * μ) = roundUpGeometric p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [roundUpGeometric]
  have hp : (0 : ℝ) < p := one_pos.trans one_lt_prime_real
  have h := round_up_bounds_strict_upper ht (mul_pos hp hμ) (p := p)
  rw [round_up_eq_of_pos ht, mul_assoc, mul_left_comm, ← zpow_one_add₀ hp.ne'] at h ⊢
  exact (round_up_eq_of_geometric_window ht hμ h.1 h.2).symm
theorem eventually_round_up_eq_of_regular (ht : 0 < t) (hμ : 0 < μ) (h : roundUpGeometric p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, roundUpGeometric p s μ = roundUpGeometric p t μ := by
  have hp : (0 : ℝ) < p := one_pos.trans one_lt_prime_real
  obtain ⟨h₁, h₂⟩ := round_up_bounds_strict_upper ht hμ (p := p)
  filter_upwards [Ioo_mem_nhds ((div_lt_iff₀ hp).2 (by linarith)) (h₁.lt_of_ne' h)] with s hs
  have h₀ := (div_pos (ht.trans_le h₁) hp).trans hs.1
  have := (div_lt_iff₀ hp).1 hs.1
  rw [round_up_eq_of_pos ht] at hs this ⊢
  exact round_up_eq_of_geometric_window h₀ hμ hs.2.le (by linarith)
omit [Fact p.Prime] in
theorem measurable_round_up_geometric {f} (hf : Measurable f) :
    Measurable fun μ ↦ roundUpGeometric p (f μ) μ :=
  Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul
    ((measurable_of_countable fun n : ℤ ↦ (p : ℝ) ^ n).comp
      ((hf.div measurable_id).log.div_const _).ceil))
def nodePairingScore p t μ := |(p + 1) * t / 2 - roundUpGeometric p t μ|
omit [Fact p.Prime] in
theorem rounding_dev_nonneg : 0 ≤ nodePairingScore p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem rounding_dev_sq_eq : nodePairingScore p t μ ^ 2 = ((p + 1) * t / 2 - roundUpGeometric p t μ) ^ 2 := sq_abs _
theorem rounding_dev_le_half_width (ht : 0 ≤ t) (hμ : 0 < μ) : nodePairingScore p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [nodePairingScore, roundUpGeometric]
  obtain ⟨h₁, h₂⟩ := round_up_bounds_strict_upper ht hμ (p := p)
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem rounding_dev_le_midpoint (ht : 0 ≤ t) (hμ : 0 < μ) : nodePairingScore p t μ ≤ (p + 1) / 2 * t :=
  (rounding_dev_le_half_width ht hμ).trans (by linarith)
theorem rounding_dev_le_dist_geometric_level (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) :
    nodePairingScore p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [nodePairingScore, roundUpGeometric]; positivity
  have hp := one_lt_prime_real (p := p)
  obtain ⟨h₁, h₂⟩ := round_up_bounds_strict_upper ht hμ (p := p)
  have hx : 0 ≤ μ * (p : ℝ) ^ n := by positivity
  rcases lt_trichotomy n ⌈Real.logb p (t / μ)⌉ with h | rfl | h
  · have h₃ := GeometricRounding.mul_geometric_level_le_of_index_lt hp hμ h
    rw [← round_up_eq_of_pos ht] at h₃
    have := lt_of_mul_lt_mul_left (h₃.trans_lt h₂) (by linarith)
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_abs_self _)
  · rw [nodePairingScore, round_up_eq_of_pos ht]
  · have h₃ := GeometricRounding.mul_geometric_level_le_of_index_lt hp hμ h
    rw [← round_up_eq_of_pos ht] at h₃
    have := mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ p)
    have := le_mul_of_one_le_left (ht.le.trans h₁) hp.le
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (neg_le_abs _)
theorem rounding_dev_le_add_lipschitz (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    nodePairingScore p t μ ≤ nodePairingScore p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa [abs_of_nonneg ht, nodePairingScore, roundUpGeometric] using rounding_dev_le_midpoint ht hμ
  have h := abs_sub_abs_le_abs_sub ((p + 1) * t / 2 - roundUpGeometric p s μ) ((p + 1) * s / 2 - roundUpGeometric p s μ)
  rw [show (p + 1) * t / 2 - roundUpGeometric p s μ - ((p + 1) * s / 2 - roundUpGeometric p s μ)
    = (p + 1) / 2 * (t - s) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (p + 1) / 2)] at h
  have := rounding_dev_le_dist_geometric_level ht hμ ⌈Real.logb p (s / μ)⌉ (p := p)
  rw [← round_up_eq_of_pos hs] at this
  unfold nodePairingScore at *
  linarith
theorem abs_rounding_dev_sub_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |nodePairingScore p t μ - nodePairingScore p s μ| ≤ (p + 1) / 2 * |t - s| :=
  abs_sub_le_iff.2 ⟨by linarith [rounding_dev_le_add_lipschitz hs ht hμ (p := p)],
    by rw [abs_sub_comm t s]; linarith [rounding_dev_le_add_lipschitz ht hs hμ (p := p)]⟩
theorem abs_rounding_dev_sq_sub_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |nodePairingScore p t μ ^ 2 - nodePairingScore p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h := add_le_add (rounding_dev_le_midpoint ht hμ (p := p)) (rounding_dev_le_midpoint hs hμ (p := p))
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg rounding_dev_nonneg rounding_dev_nonneg)]
  calc _ ≤ ((p + 1) / 2 * t + (p + 1) / 2 * s) * ((p + 1) / 2 * |t - s|) :=
        mul_le_mul h (abs_rounding_dev_sub_le hs ht hμ) (abs_nonneg _)
          ((add_nonneg rounding_dev_nonneg rounding_dev_nonneg).trans h)
    _ = _ := by ring
omit [Fact p.Prime] in
theorem rounding_dev_eq_base_mul (hμ : 0 < μ) : nodePairingScore p t μ = μ * nodePairingScore p (t / μ) 1 := by
  have : (p + 1) * t / 2 - roundUpGeometric p t μ = μ * ((p + 1) * (t / μ) / 2 - roundUpGeometric p (t / μ) 1) := by
    simp only [roundUpGeometric, div_one, div_eq_zero_iff, hμ.ne', or_false]
    split_ifs with h0
    · simp [h0]
    · field_simp
  rw [nodePairingScore, nodePairingScore, this, abs_mul, abs_of_pos hμ]
open Real in
theorem continuousOn_rounding_dev_base (ht : 0 ≤ t) : ContinuousOn (nodePairingScore p t) (Ioi 0) := by
  have hL : LipschitzOnWith (toNNReal ((p + 1) / 2)) (nodePairingScore p · 1) (Ici 0) :=
    .of_dist_le_mul fun u hu v statusFlagWeight ↦ by
      rw [dist_eq, dist_eq, coe_toNNReal _ (by positivity)]
      exact abs_rounding_dev_sub_le statusFlagWeight hu one_pos
  exact (continuousOn_id.mul (hL.continuousOn.comp (continuousOn_const.div continuousOn_id
    fun _ hx ↦ hx.ne') fun _ hx ↦ div_nonneg ht hx.le)).congr fun μ hμ ↦ rounding_dev_eq_base_mul hμ
section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem rounding_deviation_measurable (γ : BoundedMeasurableProfile (p := p)) : γ.profileRoundingEnergy m = ∫ μ, 2 * nodePairingScore p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [profileRoundingEnergy, rounding_dev_sq_eq]
include h
omit [Fact p.Prime] in
theorem integrable_of_bdd_on_fundamental {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) : Integrable f m :=
  .of_bound hf.aestronglyMeasurable C (by filter_upwards [mem_ae_iff.2 h] with μ hμ using hC μ hμ)
theorem integrable_sq_rounding_dev_profile (γ : BoundedMeasurableProfile (p := p)) :
    Integrable (fun μ ↦ 2 * nodePairingScore p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨B, hB⟩ := γ.2.2
  have hγ := γ.2.1.coe_nnreal_real
  refine integrable_of_bdd_on_fundamental h (((continuous_abs.measurable.comp (((hγ.const_mul _).div_const _).sub
    (measurable_round_up_geometric hγ))).pow_const 2).const_mul 2) (2 * ((p + 1) / 2 * B) ^ 2) fun μ hμ ↦ ?_
  have := (rounding_dev_le_midpoint (p := p) (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hB ⟨μ, hμ, rfl⟩)) (by positivity))
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exacts [rounding_dev_nonneg, this]
end Integral
end Shukta.DigitFiltrations.RoundingMeasureAnalysis
end
end
end
