module

public import Shukta.DigitFiltration.FlatConfigurationOrder
public import Shukta.DigitFiltration.ProjectiveKernelConvolutions

/-! Represents star evaluations by prime-scale rounding, recovers measures from rounding energies, and extends plane norm inequalities to convolution while constructing split opposite filtrations. -/

section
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
      (l₀ < t ∧ t < p * l₀ ∧ t.toNNReal ∈ P.Λ ∧ Q t = P.P t.toNNReal) := by grind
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
    · aesop
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · grind
    have h₃ : ¬ p * (l₀ : ℝ) ≤ s := fun h ↦ h₂ (h.trans hst)
    simp only [Q, h₁, h₂, h₃, show ¬ t ≤ l₀ by linarith]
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
    grind
  · intro t ht hlt
    rw [hPrimeScaledLevelCondition t (hl.le.trans hlt), ← digit_realization_smul_smul]
    rcases cases t ht with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, -, hΛ, e⟩ <;> rw [e]
    · rw [le_antisymm h hlt, toNNReal_coe]
      exact (hX l₀ h₀).2
    · refine ((hX l₀ h₀).2.smul p).trans (Le.smul ?_ p) ?_
      · rw [digit_realization_smul_smul]
        exact scaled_realization_le_of_le X (by
        simpa only [hPrimeScaledLevelCondition _ hl.le, toNNReal_coe] using toNNReal_le_toNNReal h)
      · simpa only [digit_realization_smul_smul] using (c₀.smul (p * t.toNNReal) p).symm
    simp_all
open Real Metric in
theorem DenseProjectiveStepFamily.profile_representation [IsAlgClosed K] (hM : M.totalValuation = 1) {X : ProjectiveDigitRealization a} (P : DenseProjectiveStepFamily X) :
    Nonempty (ProfileRepresentation X) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨l₀, h₀, h₁, h₂⟩ := P.dense.exists_between hp
  obtain ⟨R⟩ := P.exists_interval_subspace_order_map hM h₀ (zero_lt_one.trans h₁)
  refine (R.nonempty_spec_of_dense_resolution hM (dense_iff.2 fun x r hr ↦ ?_) (P.is_projective_step_at_scale l₀ h₀).conv_triple_eq_self).elim
    fun S ↦ S.profile_representation (by simp_all) (by simpa) hM
  rcases le_or_gt x l₀ with hx | hx
  · exact ⟨x, mem_ball_self hr, .inl hx⟩
  obtain ⟨z, hz, hxz, hzr⟩ := P.dense.exists_between
    ((toNNReal_lt_toNNReal_iff (by linarith)).2 (lt_add_of_pos_right x hr))
  have := (toNNReal_lt_iff_lt_coe (by linarith)).1 hxz
  have := lt_toNNReal_iff_coe_lt.1 hzr
  exact ⟨z, by rw [mem_ball, dist_eq, abs_lt]
               grind, by simp_all⟩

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
  have e' : μ * (p : ℝ) ^ (N + 1) = p * (μ * (p : ℝ) ^ N) := by rw [zpow_add_one₀ hp.ne']
                                                                ring
  exact .inr ((round_up_eq_of_geometric_window (ht.trans h) hμ (by constructor <;> nlinarith)).trans e')

variable (γ : BoundedMeasurableProfile (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
private theorem profile_rounding_bounds : (γ.1 μ : ℝ) ≤ roundUpGeometric p (γ.1 μ) μ ∧ roundUpGeometric p (γ.1 μ) μ ≤ p * γ.1 μ := by
  rcases eq_or_lt_of_le (γ.1 μ).coe_nonneg with h | ht
  · simp [roundUpGeometric, ← h]
  · exact (round_up_mem_Ico_mul_prime ht (one_pos.trans_le hμ.1)).imp_right le_of_lt

theorem coe_rounded_profile_apply : (γ.roundProfileUp.1 μ : ℝ) = roundUpGeometric p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).coe_nonneg.trans (profile_rounding_bounds γ hμ).1)

theorem profile_le_rounded_profile : γ.1 μ ≤ γ.roundProfileUp.1 μ :=
  NNReal.coe_le_coe.1 ((profile_rounding_bounds γ hμ).1.trans_eq (coe_rounded_profile_apply γ hμ).symm)

theorem rounded_profile_le_prime_mul : γ.roundProfileUp.1 μ ≤ p * γ.1 μ :=
  NNReal.coe_le_coe.1 <| by simpa [coe_rounded_profile_apply γ hμ] using (profile_rounding_bounds γ hμ).2

theorem rounded_profile_eq_zero_or_geom_level : γ.roundProfileUp.1 μ = 0 ∨ ∃ n : ℤ, γ.roundProfileUp.1 μ = μ * (p : ℝ) ^ n := by
  have e := coe_rounded_profile_apply γ hμ
  unfold roundUpGeometric at e
  bound

theorem coe_excess_eq_max : (γ.roundingExcess.1 μ : ℝ) = max (roundUpGeometric p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  change ((γ.roundProfileUp.1 μ - (p + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, coe_rounded_profile_apply γ hμ]
  push_cast
  ring

theorem coe_shortfall_eq_max : (γ.roundingShortfall.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - roundUpGeometric p (γ.1 μ) μ) 0 := by
  change (((p + 1) / 2 * γ.1 μ - γ.roundProfileUp.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, coe_rounded_profile_apply γ hμ]
  push_cast
  ring

theorem shortfall_sub_excess_eq : (γ.roundingShortfall.1 μ - γ.roundingExcess.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - roundUpGeometric p (γ.1 μ) μ := by
  rw [coe_shortfall_eq_max γ hμ, coe_excess_eq_max γ hμ, max_def, max_def]
  grind

omit hμ in
theorem shortfall_mul_excess_eq_zero μ : γ.roundingShortfall.1 μ * γ.roundingExcess.1 μ = 0 := by
  rcases le_total ((p + 1) / 2 * γ.1 μ) (γ.roundProfileUp.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)

theorem excess_add_shortfall_sq :
    (γ.roundingExcess.1 μ + γ.roundingShortfall.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - roundUpGeometric p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.roundingShortfall.1 μ * γ.roundingExcess.1 μ : ℝ) = 0 := by exact_mod_cast shortfall_mul_excess_eq_zero γ μ
  rw [← shortfall_sub_excess_eq γ hμ]
  linarith

theorem midpoint_add_excess_eq_round_shortfall : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.roundingExcess.1 μ = 2 * γ.roundProfileUp.1 μ + 2 * γ.roundingShortfall.1 μ := by
  linarith [shortfall_sub_excess_eq γ hμ, coe_rounded_profile_apply γ hμ]

omit hμ in
theorem twice_excess_le_mul_rounded μ : 2 * γ.roundingExcess.1 μ ≤ ((p : ℝ≥0) + 2) * γ.roundProfileUp.1 μ :=
  mul_le_mul' le_add_self tsub_le_self

theorem twice_shortfall_le_mul_rounded : 2 * γ.roundingShortfall.1 μ ≤ ((p : ℝ≥0) + 2) * γ.roundProfileUp.1 μ := by
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [coe_shortfall_eq_max γ hμ, coe_rounded_profile_apply γ hμ, max_def]
  split_ifs <;> nlinarith [(profile_rounding_bounds γ hμ).1, mul_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) ((γ.1 μ).coe_nonneg.trans (profile_rounding_bounds γ hμ).1)]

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
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by grind), h hμA]
      push_cast
      ring
  simp_all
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
      grind
    revert hs
    rw [Finset.set_biUnion_insert]
    refine fun _ ↦ IsSharpStar.joinVal hM (B.is_profile_sum_of_eq_add_on (γ := γ.on (γ.measurable_set_geometric_level n))
      (γ' := γ.on hA) fun μ hμ ↦ indicator_union_of_notMem_inter (hd μ hμ) γ.1) ?_
      (profile_restrict_level_is_flat hM B γ _ subset_rfl) (ih _)
    rw [B.cone_pairing_eq_joint_moment, ← integral_zero ℝ ℝ]
    refine B.profile_integral_congr_on_interval fun μ hμ ↦ ?_
    change ((indicator _ γ.1 μ : ℝ≥0) : ℝ) * (indicator _ γ.1 μ : ℝ≥0) = 0
    by_cases h : μ ∈ γ.inducedValuation n
    · simp_all
    simp_all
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
    simp at hs
    exact ⟨tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n ↦
        (congrArg sqrt (B.dist_sq_eq_slope_difference_moment (γ.on (hA n)) γ).1).symm.trans (sqrt_sq dist_nonneg)),
      tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n ↦
        (congrArg sqrt (B.dist_sq_eq_slope_difference_moment (γ.on (hA n)) γ).2).symm.trans (sqrt_sq dist_nonneg))⟩
  · have h₁ : (((A n).indicator γ.1 μ : ℝ≥0) : ℝ) ≤ γ.1 μ :=
      NNReal.coe_le_coe.2 (indicator_le_self _ _ μ)
    have h₂ := hC ⟨μ, hμ, rfl⟩
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (((A n).indicator γ.1 μ : ℝ≥0) - γ.1 μ : ℝ) ^ 2 ≤ _
    nlinarith
  · rcases h μ hμ with h0 | hEventuallyLocal
    · simp [BoundedMeasurableProfile.on, indicator, h0]
    · exact tendsto_const_nhds.congr' (hEventuallyLocal.mono fun n hn ↦ by simp [BoundedMeasurableProfile.on, hn])
theorem image_is_flat_of_geometric_profile (γ : BoundedMeasurableProfile)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.filtrationEntropyProfile γ).IsSharpStar := by
  have hl := tendsto_restrict_profile_image B γ (fun N : ℕ ↦
    (Finset.Icc (-(N : ℤ)) N).measurableSet_biUnion fun n _ ↦ γ.measurable_set_geometric_level n) fun μ hμ ↦ (h μ hμ).imp_right fun ⟨n, hn⟩ ↦
    (eventually_ge_atTop n.natAbs).mono fun N hN ↦
      Set.mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 (by omega), hn⟩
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
  rw [S, show (OnePoint.infty : OnePoint K) = primePointEmbedding p OnePoint.infty by rfl,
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
    exact B.profile_integral_congr_on_interval fun μ hμ ↦ by grind
  change (B.filtrationEntropyProfile γ).S ^ 2 = scaledMidpointDistance (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile δ) ^ 2
  rw [energy_sq_eq_profile_rounding_energy hM B, hx, B.profile_integral_comparison, scaled_midpoint_dist_sq_eq (B.compat_of_isDominated γ δ), ← configuration_pairing_self, ← configuration_pairing_self]
  ring
theorem rounded_profile_is_projective_step (γ : BoundedMeasurableProfile) : HasSharpStarComparison (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ.roundProfileUp) :=
  is_projective_step_of_rounding_sq_eq hM B (rounded_profile_image_is_flat hM B γ) fun μ hμ ↦ by rw [γ.coe_rounded_profile_apply hμ]
theorem norm_sq_mixed_rounding_coords (γ : BoundedMeasurableProfile) (i) : radialNorm (B.realizeFiltration γ.roundingExcess γ.roundingShortfall i) ^ 2 = γ.profileRoundingEnergy B.m / 2 := by
  rw [B.norm_sq_mixed_coords_eq_integral, BoundedMeasurableProfile.profileRoundingEnergy, ← integral_div]
  exact B.profile_integral_congr_on_interval fun μ hμ ↦ by rw [← γ.shortfall_sub_excess_eq hμ]
                                                           ring
open BoundedMeasurableProfile in
theorem rounded_const_projective_step_of_nearby {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    HasSharpStarComparison (B.filtrationEntropyProfile (const l).roundProfileUp) (B.filtrationEntropyProfile (const l').roundProfileUp) := by
  refine is_projective_step_of_rounding_sq_eq hM B (rounded_profile_image_is_flat hM B _) fun μ hμ ↦ ?_
  have hμ0 := one_pos.trans_le hμ.1
  have hl : (0 : ℝ) < l := h0
  rw [coe_rounded_profile_apply _ hμ, coe_rounded_profile_apply _ hμ]
  dsimp only [const]
  rw [round_up_geometric_idempotent hl hμ0]
  rcases round_up_eq_or_mul_of_nearby (t' := l') hl hμ0 (by simp_all) (by simpa) with e | e
    <;> rw [e]
  ring
open BoundedMeasurableProfile in
theorem star_const_norm_sq_eq_integral l (hl : 0 < l) : radialNorm (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [star_smul_input_eq hM X l, ← (B.profile_image_const_eqv_smul l).star hM]
  change (B.filtrationEntropyProfile (const l)).S ^ 2 = _
  rw [energy_sq_eq_profile_rounding_energy hM B, profileRoundingEnergy]
  exact integral_congr_ae (.of_forall fun μ ↦ by
    dsimp only [const]
    rw [roundUpGeometric, ite_eq_right (by linarith)])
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
    roundUpGeometric p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := by grind [roundUpGeometric]
theorem round_up_eq_of_geometric_window (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n)
    (h₂ : μ * (p : ℝ) ^ n < p * t) : roundUpGeometric p t μ = μ * (p : ℝ) ^ n :=
  BoundedMeasurableProfile.round_up_eq_of_geometric_window ht hμ ⟨h₁, h₂⟩
theorem round_up_eq_base_of_in_window (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : roundUpGeometric p t μ = μ := by
  simpa using round_up_eq_of_geometric_window (n := 0) ht (ht.trans_le h₁) (by simpa) (by simpa)
theorem round_up_base_mul_prime (hμ : 0 < μ) (ht : 0 ≤ t) : roundUpGeometric p t (p * μ) = roundUpGeometric p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [roundUpGeometric]
  have hp : (0 : ℝ) < p := one_pos.trans one_lt_prime_real
  have h := BoundedMeasurableProfile.round_up_mem_Ico_mul_prime ht (mul_pos hp hμ) (p := p)
  rw [round_up_eq_of_pos ht, mul_assoc, mul_left_comm, ← zpow_one_add₀ hp.ne'] at h ⊢
  exact (round_up_eq_of_geometric_window ht hμ h.1 h.2).symm
theorem eventually_round_up_eq_of_regular (ht : 0 < t) (hμ : 0 < μ) (h : roundUpGeometric p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, roundUpGeometric p s μ = roundUpGeometric p t μ := by
  have hp : (0 : ℝ) < p := one_pos.trans one_lt_prime_real
  obtain ⟨h₁, h₂⟩ := BoundedMeasurableProfile.round_up_mem_Ico_mul_prime ht hμ (p := p)
  filter_upwards [Ioo_mem_nhds ((div_lt_iff₀ hp).2 (by linarith)) (h₁.lt_of_ne' h)] with s hs
  have h₀ := (div_pos (ht.trans_le h₁) hp).trans hs.1
  have := (div_lt_iff₀ hp).1 hs.1
  rw [round_up_eq_of_pos ht] at hs this ⊢
  exact round_up_eq_of_geometric_window h₀ hμ hs.2.le (by linarith)
def nodePairingScore p t μ := |(p + 1) * t / 2 - roundUpGeometric p t μ|
omit [Fact p.Prime] in
theorem rounding_dev_sq_eq : nodePairingScore p t μ ^ 2 = ((p + 1) * t / 2 - roundUpGeometric p t μ) ^ 2 := sq_abs _
theorem rounding_dev_le_midpoint (ht : 0 ≤ t) (hμ : 0 < μ) : nodePairingScore p t μ ≤ (p + 1) / 2 * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [nodePairingScore, roundUpGeometric]
  obtain ⟨h₁, h₂⟩ := BoundedMeasurableProfile.round_up_mem_Ico_mul_prime ht hμ (p := p)
  grind [nodePairingScore]
theorem rounding_dev_le_dist_geometric_level (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) :
    nodePairingScore p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [nodePairingScore, roundUpGeometric]
    positivity
  have hp := one_lt_prime_real (p := p)
  obtain ⟨h₁, h₂⟩ := BoundedMeasurableProfile.round_up_mem_Ico_mul_prime ht hμ (p := p)
  rcases lt_trichotomy n ⌈Real.logb p (t / μ)⌉ with h | rfl | h
  · have h₃ := GeometricRounding.mul_geometric_level_le_of_index_lt hp hμ h
    rw [← round_up_eq_of_pos ht] at h₃
    have := lt_of_mul_lt_mul_left (h₃.trans_lt h₂) (by linarith)
    grind [nodePairingScore]
  · rw [nodePairingScore, round_up_eq_of_pos ht]
  · have h₃ := GeometricRounding.mul_geometric_level_le_of_index_lt hp hμ h
    rw [← round_up_eq_of_pos ht] at h₃
    have := mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ p)
    grind [nodePairingScore]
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
  grind [nodePairingScore]
theorem abs_rounding_dev_sub_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |nodePairingScore p t μ - nodePairingScore p s μ| ≤ (p + 1) / 2 * |t - s| :=
  abs_sub_le_iff.2 ⟨by linarith [rounding_dev_le_add_lipschitz hs ht hμ (p := p)],
    by rw [abs_sub_comm t s]
       linarith [rounding_dev_le_add_lipschitz ht hs hμ (p := p)]⟩
theorem abs_rounding_dev_sq_sub_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |nodePairingScore p t μ ^ 2 - nodePairingScore p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h := add_le_add (rounding_dev_le_midpoint ht hμ (p := p)) (rounding_dev_le_midpoint hs hμ (p := p))
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  calc _ ≤ ((p + 1) / 2 * t + (p + 1) / 2 * s) * ((p + 1) / 2 * |t - s|) :=
        mul_le_mul h (abs_rounding_dev_sub_le hs ht hμ) (abs_nonneg _)
          ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h)
    _ = _ := by ring
omit [Fact p.Prime] in
theorem rounding_dev_eq_base_mul (hμ : 0 < μ) : nodePairingScore p t μ = μ * nodePairingScore p (t / μ) 1 := by
  have : (p + 1) * t / 2 - roundUpGeometric p t μ = μ * ((p + 1) * (t / μ) / 2 - roundUpGeometric p (t / μ) 1) := by
    simp only [roundUpGeometric, div_eq_zero_iff, or_false]
    grind
  grind [nodePairingScore]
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
  simp [profileRoundingEnergy, rounding_dev_sq_eq]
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
    (Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (measurable_id.mul
    ((measurable_of_countable fun n : ℤ ↦ (p : ℝ) ^ n).comp
      ((hγ.div measurable_id).log.div_const _).ceil))))).pow_const 2).const_mul 2) (2 * ((p + 1) / 2 * B) ^ 2) fun μ hμ ↦ ?_
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exacts [abs_nonneg _, ((rounding_dev_le_midpoint (p := p) (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hB ⟨μ, hμ, rfl⟩)) (by positivity)))]
end Integral
end Shukta.DigitFiltrations.RoundingMeasureAnalysis
end
end
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.RoundingMeasureAnalysis
open BoundedMeasurableProfile
private theorem ae_mem_fundamental_interval {b q} {m : Measure ℝ} (h : m (Ico b q)ᶜ = 0) : ∀ᵐ a ∂m, a ∈ Ico b q :=
  ae_iff.2 h
private theorem integrable_continuousOn_fundamental {q : ℝ} {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 q)ᶜ = 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 q)) : Integrable f m := by
  rw [← Measure.restrict_eq_self_of_ae_mem ((ae_mem_fundamental_interval h).mono fun _ ha ↦ Ico_subset_Icc_self ha)]
  exact hf.integrableOn_compact isCompact_Icc
private theorem continuousOn_inv_fundamental_Icc {q} : ContinuousOn (fun a : ℝ ↦ a⁻¹) (Icc 1 q) :=
  continuousOn_inv₀.mono fun _ hx ↦ (zero_lt_one.trans_le hx.1).ne'

section MeasureTails
variable {q : ℝ} {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
/-- Extracts the difference of closed tail masses as the negative derivative of the quadratic difference of integrated positive parts. -/
theorem tail_sub_eq_neg_derivative (hν : Integrable (fun a ↦ a) ν) (hν' : Integrable (fun a ↦ a) ν') {α β γ : ℝ}
    (e : ∀ l ∈ Icc 1 q, ∫ a, max (a - l) 0 ∂ν - ∫ a, max (a - l) 0 ∂ν' = α * l ^ 2 + β * l + γ)
    {b} (hb : b ∈ Ioc 1 q) : ν.real (Ici b) - ν'.real (Ici b) = -(2 * α * b + β) := by
  have h1 := (SlopeExcessIntegrals.tendsto_excess_diff_quotient_tail hν b).sub (SlopeExcessIntegrals.tendsto_excess_diff_quotient_tail hν' b)
  have h2 := ((tendsto_inv_atTop_zero.sub_const (2 * b)).const_mul α).sub_const β
  have hb1 : 0 < b - 1 := by linarith [hb.1]
  rw [tendsto_nhds_unique (h1.congr' ?_) h2]; ring
  filter_upwards [eventually_gt_atTop (b - 1)⁻¹] with ξ hξ
  have hXiValueCondition := (inv_pos.2 hb1).trans hξ
  have hinv := (inv_lt_comm₀ hXiValueCondition hb1).2 hξ
  have e1 := e (b - ξ⁻¹) ⟨by linarith, by linarith [hb.2, inv_pos.2 hXiValueCondition]⟩
  rw [← mul_sub, sub_sub_sub_comm, e1, e b ⟨hb.1.le, hb.2⟩]
  field_simp; ring
theorem measure_tail_eq_total_below_support (h : ν (Ico 1 q)ᶜ = 0) {b} (hb : b ≤ 1) : ν.real (Ici b) = ν.real univ :=
  measureReal_congr (ae_eq_univ.2
    (measure_mono_null (compl_subset_compl.2 fun _ hx ↦ hb.trans hx.1) h))
theorem measure_tail_eq_zero_above_support (h : ν (Ico 1 q)ᶜ = 0) {b} (hb : q ≤ b) : ν.real (Ici b) = 0 :=
  (measureReal_eq_zero_iff).2 (measure_mono_null (fun x (hx : x ∈ Ici b) (h2 : x ∈ Ico 1 q) ↦ not_le.2 (h2.2.trans_le hb) hx) h)
/-- A linear difference of tail masses on the fundamental interval identifies the difference as a constant multiple of restricted Lebesgue measure. -/
theorem measure_eq_add_volume_of_tail_eq (hq : 1 ≤ q) (h : ν (Ico 1 q)ᶜ = 0) (h' : ν' (Ico 1 q)ᶜ = 0) (c : ℝ≥0)
    (e : ∀ b ∈ Icc 1 q, ν.real (Ici b) = ν'.real (Ici b) + c * (q - b)) :
    ν = ν' + c • volume.restrict (Ico 1 q) := by
  refine Measure.ext_of_Ici _ _ fun a ↦ (measureReal_eq_measureReal_iff).1 ?_
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_restrict_apply₀ measurableSet_Ici.nullMeasurableSet]
  rcases le_total a 1 with ha | ha
  · rw [measure_tail_eq_total_below_support h ha, measure_tail_eq_total_below_support h' ha, ← measure_tail_eq_total_below_support h le_rfl,
      ← measure_tail_eq_total_below_support h' le_rfl, e 1 ⟨le_rfl, hq⟩,
      inter_eq_right.2 (show Ico 1 q ⊆ Ici a from fun _ hx ↦ ha.trans hx.1),
      Real.volume_real_Ico, max_eq_left (sub_nonneg.2 hq)]
  have hs : Ici a ∩ Ico 1 q = Ico a q := by
    show Ici a ∩ (Ici 1 ∩ Iio q) = _
    rw [← inter_assoc, inter_eq_left.2 (Ici_subset_Ici.2 ha)]; rfl
  rw [hs, Real.volume_real_Ico]
  rcases le_total a q with ha' | ha'
  · rw [e a ⟨ha, ha'⟩, max_eq_left (sub_nonneg.2 ha')]
  · simp [measure_tail_eq_zero_above_support h ha', measure_tail_eq_zero_above_support h' ha', max_eq_right (sub_nonpos.2 ha')]

end MeasureTails

def wt (m : Measure ℝ) := m.withDensity fun a ↦ ENNReal.ofReal a
section
variable {p : ℕ} {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
  (h : m (Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Ico 1 (p : ℝ))ᶜ = 0)
include h
theorem weighted_measure_supported : wt m (Ico 1 (p : ℝ))ᶜ = 0 := withDensity_absolutelyContinuous m _ h
theorem isFiniteMeasure_weighted : IsFiniteMeasure (wt m) := isFiniteMeasure_withDensity_ofReal (integrable_continuousOn_fundamental h continuousOn_id).2
open ENNReal in
theorem integral_weighted_eq_integral_mul (f : ℝ → ℝ) : ∫ a, f a ∂wt m = ∫ a, a * f a ∂m := by
  rw [wt, integral_withDensity_eq_integral_toReal_smul measurable_ofReal
    (ae_of_all _ fun _ ↦ ofReal_lt_top)]
  refine integral_congr_ae ((ae_mem_fundamental_interval h).mono fun a ha ↦ ?_)
  simp only [smul_eq_mul, toReal_ofReal (zero_le_one.trans ha.1)]
theorem integral_inv_weighted_eq_mass : ∫ a, a⁻¹ ∂wt m = m.real univ := by
  rw [integral_weighted_eq_integral_mul h, integral_congr_ae ((ae_mem_fundamental_interval h).mono fun a ha ↦
    mul_inv_cancel₀ (zero_lt_one.trans_le ha.1).ne')]
  simp
theorem withDensity_inv_cancel_weight : (wt m).withDensity (fun a ↦ (ENNReal.ofReal a)⁻¹) = m :=
  withDensity_inv_same₀ ENNReal.measurable_ofReal.aemeasurable
    ((ae_mem_fundamental_interval h).mono fun _ ha ↦ (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le ha.1)).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
variable [Fact p.Prime]
theorem const_rounding_energy_eq_tail_integral {l : ℝ≥0} (hl : (l : ℝ) ∈ Icc (1 : ℝ) p) : (const (p := p) l).profileRoundingEnergy m =
    (p + 1) ^ 2 / 2 * m.real univ * l ^ 2 - 2 * (p + 1) * p * (wt m).real univ * l +
      2 * p ^ 2 * ∫ a, a ∂wt m - 2 * (p + 1) * (p - 1) * ∫ a, max (a - l) 0 ∂wt m := by
  have hp : (1 : ℝ) < p := one_lt_prime_real
  have hl0 := zero_lt_one.trans_le hl.1
  have key : ∫ μ, 2 * nodePairingScore p ((const (p := p) l).1 μ) μ ^ 2 ∂m =
      ∫ μ, ((p + 1) ^ 2 / 2 * (l : ℝ) ^ 2 - 2 * (p + 1) * p * l * μ + 2 * p ^ 2 * (μ * μ)
        - 2 * (p + 1) * (p - 1) * (μ * max (μ - l) 0)) ∂m := by
    refine integral_congr_ae ((ae_mem_fundamental_interval h).mono fun μ hμ ↦ ?_)
    change 2 * nodePairingScore p (l : ℝ) μ ^ 2 = _
    beta_reduce
    rw [rounding_dev_sq_eq]
    rcases le_or_gt (l : ℝ) μ with hLevelOrder | hLevelOrder
    · rw [round_up_eq_base_of_in_window hl0 hLevelOrder (hμ.2.trans_le (le_mul_of_one_le_right (by linarith) hl.1)),
        max_eq_left (sub_nonneg.2 hLevelOrder)]; ring
    · rw [round_up_eq_of_geometric_window (n := 1) hl0 (zero_lt_one.trans_le hμ.1)
        (by rw [zpow_one]; nlinarith [hl.2, hμ.1])
        (by rw [zpow_one, mul_comm]; exact mul_lt_mul_of_pos_left hLevelOrder (by linarith)), zpow_one,
        max_eq_right (by linarith)]; ring
  have fintype_source_slots : (wt m).real univ = ∫ a, a ∂m := by simpa using integral_weighted_eq_integral_mul h fun _ ↦ (1 : ℝ)
  rw [rounding_deviation_measurable, key, integral_weighted_eq_integral_mul h, integral_weighted_eq_integral_mul h, fintype_source_slots, integral_sub, integral_add, integral_sub,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [smul_eq_mul]; ring
  all_goals exact integrable_continuousOn_fundamental h (by fun_prop)
include h'
variable (e : ∀ l : ℝ≥0, 0 < l → (const (p := p) l).profileRoundingEnergy m = (const (p := p) l).profileRoundingEnergy m')
include e
theorem measure_eq_of_energy_eq_of_mass_le (hle : m'.real univ ≤ m.real univ) : m = m' := by
  have hp : (1 : ℝ) < p := one_lt_prime_real
  have h1 := (sub_pos.2 hp).ne'
  have := isFiniteMeasure_weighted h; have := isFiniteMeasure_weighted h'
  have W := weighted_measure_supported h; have W' := weighted_measure_supported h'
  have d : ∀ l ∈ Icc 1 (p : ℝ), ∫ a, max (a - l) 0 ∂wt m - ∫ a, max (a - l) 0 ∂wt m' =
      (p + 1) * (m.real univ - m'.real univ) / (4 * (p - 1)) * l ^ 2 +
      -(p * ((wt m).real univ - (wt m').real univ) / (p - 1)) * l +
      p ^ 2 * (∫ a, a ∂wt m - ∫ a, a ∂wt m') / ((p + 1) * (p - 1)) := by
    intro l hl
    have hc := Real.coe_toNNReal l (zero_le_one.trans hl.1)
    have E := e l.toNNReal (Real.toNNReal_pos.2 (by linarith [hl.1]))
    rw [const_rounding_energy_eq_tail_integral h (by rwa [hc]), const_rounding_energy_eq_tail_integral h' (by rwa [hc]), hc] at E
    linear_combination (norm := skip) (-1 / (2 * ((p : ℝ) + 1) * (p - 1))) * E
    field_simp; ring
  have s := fun {b} hb ↦ tail_sub_eq_neg_derivative (integrable_continuousOn_fundamental W continuousOn_id)
    (integrable_continuousOn_fundamental W' continuousOn_id) d (b := b) hb
  have hP := s ⟨hp, le_rfl⟩
  rw [measure_tail_eq_zero_above_support W le_rfl, measure_tail_eq_zero_above_support W' le_rfl] at hP
  have c0 : 0 ≤ (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hle)) (by linarith)
  have E := measure_eq_add_volume_of_tail_eq hp.le W W' _ fun b hb ↦ by
    rw [Real.coe_toNNReal _ c0]
    rcases hb.1.eq_or_lt with rfl | hb1
    · rw [measure_tail_eq_total_below_support W le_rfl, measure_tail_eq_total_below_support W' le_rfl]
      linear_combination (norm := skip) (-((p : ℝ) - 1) / p) * hP
      field_simp; ring
    · linear_combination (norm := skip) s ⟨hb1, hb.2⟩ - hP
      field_simp; ring
  have M := congrArg (fun κ ↦ ∫ a, a⁻¹ ∂κ) E
  rw [integral_inv_weighted_eq_mass h, integral_add_measure (integrable_continuousOn_fundamental W' continuousOn_inv_fundamental_Icc)
    ((continuousOn_inv_fundamental_Icc.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self).smul_measure_nnreal,
    integral_inv_weighted_eq_mass h', integral_smul_nnreal_measure, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hp.le, integral_inv_of_pos one_pos (by linarith), div_one,
    NNReal.smul_def, Real.coe_toNNReal _ c0, smul_eq_mul] at M
  have L := Real.lt_log_one_add_of_pos (sub_pos.2 hp)
  rw [add_sub_cancel, div_lt_iff₀ (by linarith)] at L
  have hD : (m.real univ - m'.real univ) * (Real.log p * (p - 1 + 2) - 2 * (p - 1)) = 0 := by
    linear_combination (norm := skip) (-2 * ((p : ℝ) - 1)) * M
    field_simp; ring
  have hD : m.real univ = m'.real univ := by rcases mul_eq_zero.1 hD with h0 | h0 <;> linarith
  simp [hD] at E
  rw [← withDensity_inv_cancel_weight h, E, withDensity_inv_cancel_weight h']

end
section
variable {p : ℕ} [Fact p.Prime]

theorem rounding_fixed_bases_subset_zpow {l} (hl : 0 < l) :
    {μ | roundUpGeometric p l μ = l} ⊆ ⋃ n : ℤ, {l * (p : ℝ) ^ n} := by
  intro μ (hμ : roundUpGeometric p l μ = l)
  rw [round_up_eq_of_pos hl] at hμ
  refine mem_iUnion.2 ⟨-⌈Real.logb p (l / μ)⌉, ?_⟩
  rwa [mem_singleton_iff, zpow_neg,
    eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ (one_pos.trans one_lt_prime_real).ne')]

/-- Takes the symmetric second difference of the squared rounding energy density and divides it by the perturbation size. -/
def roundingSecondDifferenceQuotient p l g ε μ :=
  (2 * nodePairingScore p (l + ε * g : ℝ≥0) μ ^ 2 + 2 * nodePairingScore p (l - ε * g : ℝ≥0) μ ^ 2 -
    2 * (2 * nodePairingScore p l μ ^ 2)) / ε

/-- The symmetric second difference quotient tends to zero from the right away from a rounding breakpoint. -/
theorem tendsto_rounding_second_diff_quotient {l : ℝ≥0} (hl : 0 < l) g {μ} (hμ : 0 < μ)
    (h : roundUpGeometric p l μ ≠ l) :
    Tendsto (fun ε ↦ roundingSecondDifferenceQuotient p l g ε μ) (𝓝[>] 0) (𝓝 0) := by
  have T : ∀ f : ℝ≥0 → ℝ≥0, Continuous f → f 0 = l →
      ∀ᶠ ε in 𝓝[>] 0, roundUpGeometric p (f ε) μ = roundUpGeometric p l μ := fun f hf h0 ↦
    nhdsWithin_le_nhds (((NNReal.continuous_coe.comp hf).tendsto' 0 l (by simp [h0])).eventually
      (eventually_round_up_eq_of_regular (NNReal.coe_pos.2 hl) hμ h))
  have hs : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε * g < l := nhdsWithin_le_nhds <|
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hl)
  have hq : Tendsto (fun ε : ℝ≥0 ↦ ((p : ℝ) + 1) ^ 2 * g ^ 2 * ε) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul NNReal.continuous_coe).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine hq.congr' ?_
  filter_upwards [T (l + · * g) (by fun_prop) (by simp), T (l - · * g) (by fun_prop) (by simp), hs, self_mem_nhdsWithin] with ε h1 h2 hs hε
  simp only [roundingSecondDifferenceQuotient, rounding_dev_sq_eq]
  rw [h1, h2, NNReal.coe_sub hs.le, NNReal.coe_add, NNReal.coe_mul]
  field_simp [(NNReal.coe_pos.2 hε).ne']
  ring

theorem abs_rounding_second_diff_le l {g C ε} (hg : g ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {μ} (hμ : 0 < μ) :
    |roundingSecondDifferenceQuotient p l g ε μ| ≤ 4 * (((p + 1) / 2) ^ 2 * ((2 * l + C) * C)) := by
  have hε' := NNReal.coe_pos.2 hε
  have hg' := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hg) ε.coe_nonneg
  have hC : (ε : ℝ) * g ≤ C := by
    simpa using NNReal.coe_le_coe.2 (mul_le_mul hε₁ hg zero_le zero_le_one)
  have key : ∀ t : ℝ≥0, (t : ℝ) + l ≤ 2 * l + C → |(t : ℝ) - l| ≤ ε * C →
      |nodePairingScore p t μ ^ 2 - nodePairingScore p l μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((2 * l + C) * (ε * C)) :=
    fun t h₁ h₂ ↦ (abs_rounding_dev_sq_sub_le l.coe_nonneg t.coe_nonneg hμ).trans (by gcongr)
  have hUniformUpperOrConvexity := key (l + ε * g) (by push_cast; linarith)
    (by rw [NNReal.coe_add, NNReal.coe_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        exact hg')
  have hv₁ := NNReal.coe_le_coe.2 (tsub_le_self (a := l) (b := ε * g))
  have hv₂ := NNReal.coe_le_coe.2 (le_tsub_add (b := l) (a := ε * g))
  push_cast at hv₂
  have hdn := key (l - ε * g) (by linarith [C.coe_nonneg])
    (abs_le.2 ⟨by linarith, by linarith [hε'.le]⟩)
  rw [roundingSecondDifferenceQuotient, abs_div, abs_of_pos hε', div_le_iff₀ hε']
  rw [abs_le] at hUniformUpperOrConvexity hdn ⊢
  constructor <;> linarith [hUniformUpperOrConvexity.1, hUniformUpperOrConvexity.2, hdn.1, hdn.2]

end
section CircleApproximation
variable {T a : ℝ} [Fact (0 < T)]
open Real in
/-- A uniformly dense circle family approximates a bounded measurable function in squared integral on a supported fundamental interval. -/
theorem exists_circle_approx_integral_sq_lt (L : Set C(AddCircle T, ℝ)) (hL : closure L = ⊤) {m : Measure ℝ}
    [IsFiniteMeasure m] (h : m (Ico a (a + T))ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ μ ∈ Ico a (a + T), |f μ| ≤ C) {ε} (hε : 0 < ε) :
    ∃ θ ∈ L, ∫ μ, (f μ - θ μ) ^ 2 ∂m < ε := by
  set ν := m.map ((↑) : ℝ → AddCircle T)
  set F := AddCircle.liftIco T a f
  have hF : MemLp F 2 ν := .of_bound (hf.comp (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco T a).measurable)).aestronglyMeasurable C
    (ae_of_all _ fun x ↦ hC _ (AddCircle.equivIco T a x).2)
  obtain ⟨g, hg, hg2⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (by simpa using hF) (ε := ε / 4) (by positivity)
  have hi : Integrable (fun x ↦ (F x - g x) ^ 2) ν := (hF.sub (by simpa using hg2)).integrable_sq
  set N := ν.real univ
  set η := min 1 (ε / (8 * (N + 1)))
  have hη : 0 < η := by positivity
  obtain ⟨θ, hθ, hd⟩ := Metric.mem_closure_iff.1
    (by simp [hL] : g.toContinuousMap ∈ closure L) η hη
  refine ⟨θ, hθ, ?_⟩
  have hApproximationSizeBound : η ^ 2 * N ≤ ε / 8 := by
    have : η * (8 * (N + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [min_le_left 1 (ε / (8 * (N + 1))), measureReal_nonneg (μ := ν) (s := univ)]
  simp_rw [rpow_two, norm_eq_abs, sq_abs] at hg
  calc ∫ μ, (f μ - θ μ) ^ 2 ∂m = ∫ x, (F x - θ x) ^ 2 ∂ν := (integral_congr_ae ((ae_mem_fundamental_interval h).mono
          fun μ hμ ↦ by simp [F, AddCircle.liftIco_coe_apply hμ])).trans (integral_map AddCircle.measurable_mk'.aemeasurable
          ((hF.aestronglyMeasurable.sub θ.continuous.aestronglyMeasurable).pow 2)).symm
    _ ≤ ∫ x, (2 * (F x - g x) ^ 2 + 2 * η ^ 2) ∂ν := integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ sq_nonneg _) ((hi.const_mul 2).add (integrable_const _))
        (ae_of_all _ fun x ↦ by
          have := (ContinuousMap.dist_apply_le_dist x).trans_lt hd
          rw [dist_eq, abs_lt] at this
          change -η < g x - θ x ∧ g x - θ x < η at this
          nlinarith [sq_nonneg (F x - g x - (g x - θ x))])
    _ < ε := by
        rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul]
        nlinarith
end CircleApproximation
variable {p : ℕ} (R : BoundedMeasurableProfile (p := p) → BoundedMeasurableProfile (p := p) → Prop)
def IsDegreeRealization (θ : ℝ → ℝ) := ∃ γ γ', R γ γ' ∧ ∀ μ ∈ Ico (1 : ℝ) p, θ μ = γ.1 μ - γ'.1 μ
structure ClosedSubspaceSystem [Fact p.Prime] : Prop where
  add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ')
  smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)
  neg : ∀ γ γ', R γ γ' → R γ' γ
  pos : ∀ γ γ', R γ γ' → R (γ.subNonnegativeProfile γ') (.const 0)
  one : R (.const 1) (.const 0)
  star : ∀ l, 0 < l → R ((const l).roundingExcess.add (const l).roundingShortfall) (.const 0)
variable {R} [Fact p.Prime] (H : ClosedSubspaceSystem R) {θ θ' : ℝ → ℝ}
theorem IsDegreeRealization.congr (h : IsDegreeRealization R θ) (e : ∀ μ ∈ Ico (1 : ℝ) p, θ' μ = θ μ) : IsDegreeRealization R θ' :=
  let ⟨γ, γ', r, hθ⟩ := h; ⟨γ, γ', r, fun μ hμ ↦ (e μ hμ).trans (hθ μ hμ)⟩
instance fact_prime_sub_one_pos : Fact (0 < (p : ℝ) - 1) := ⟨sub_pos.2 one_lt_prime_real⟩
/-- Periodically extends the rounding deviation from the fundamental interval as a continuous function on the additive circle. -/
def circleRoundingDeviation {l : ℝ} (hl : 0 ≤ l) : C(AddCircle ((p : ℝ) - 1), ℝ) :=
  ⟨AddCircle.liftIco ((p : ℝ) - 1) 1 (nodePairingScore p l), AddCircle.liftIco_continuous
    (by rw [add_sub_cancel, nodePairingScore, nodePairingScore, ← round_up_base_mul_prime one_pos hl, mul_one])
    ((continuousOn_rounding_dev_base hl).mono fun _ hμ ↦ one_pos.trans_le hμ.1)⟩
theorem circle_rounding_deviation_apply {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ∈ Ico (1 : ℝ) p) :
    circleRoundingDeviation (p := p) hl μ = nodePairingScore p l μ :=
  show AddCircle.liftIco _ 1 (nodePairingScore p l) μ = _ from
    AddCircle.liftIco_coe_apply (by rwa [add_sub_cancel])
theorem rounding_dev_midpoint_eq_zero_iff {μ ν} (hμ : μ ∈ Ico (1 : ℝ) p) (hν : ν ∈ Ico (1 : ℝ) p) :
    nodePairingScore p (2 * μ / (p + 1)) ν = 0 ↔ ν = μ := by
  have hp : (1 : ℝ) < p := one_lt_prime_real
  have hNuNonneg := lt_of_lt_of_le one_pos hν.1
  have hl : 0 < 2 * μ / (p + 1) := by have := hμ.1; positivity
  have hmid : ((p : ℝ) + 1) * (2 * μ / (p + 1)) / 2 = μ := by field_simp
  rw [nodePairingScore, hmid, abs_eq_zero, sub_eq_zero]
  constructor
  · intro h
    rw [round_up_eq_of_pos hl] at h
    rw [GeometricRounding.eq_of_same_limit_data (t := 1) (m := ⌈Real.logb p (2 * μ / (p + 1) / ν)⌉) (n := 0) hp hNuNonneg ⟨h ▸ hμ.1, by rw [mul_one, ← h]; exact hμ.2⟩
      ⟨by simpa using hν.1, by simpa using hν.2⟩, zpow_zero, mul_one] at h
    exact h.symm
  · rintro rfl
    refine (round_up_eq_base_of_in_window hl ?_ ?_).symm
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]; nlinarith
namespace ClosedSubspaceSystem
include H
theorem representable_add (h : IsDegreeRealization R θ) (h' : IsDegreeRealization R θ') : IsDegreeRealization R fun μ ↦ θ μ + θ' μ :=
  let ⟨_, _, r, e⟩ := h; let ⟨_, _, r', e'⟩ := h'
  ⟨_, _, H.add _ _ _ _ r r', fun μ hμ ↦ by simp [BoundedMeasurableProfile.add, e μ hμ, e' μ hμ]; ring⟩
theorem rep_neg_of_opposite (h : IsDegreeRealization R θ) : IsDegreeRealization R fun μ ↦ -θ μ :=
  let ⟨γ, γ', r, e⟩ := h; ⟨γ', γ, H.neg _ _ r, fun μ hμ ↦ by simp [e μ hμ]⟩
theorem representable_nnreal_smul (c : ℝ≥0) (h : IsDegreeRealization R θ) : IsDegreeRealization R fun μ ↦ c * θ μ :=
  let ⟨_, _, r, e⟩ := h; ⟨_, _, H.smul c _ _ r, fun μ hμ ↦ by simp [BoundedMeasurableProfile.smul, e μ hμ]; ring⟩
theorem representable_real_smul (c : ℝ) (h : IsDegreeRealization R θ) : IsDegreeRealization R fun μ ↦ c * θ μ := by
  rcases le_total 0 c with hc | hc
  · exact (H.representable_nnreal_smul c.toNNReal h).congr fun μ _ ↦ by simp [hc]
  · exact (H.representable_nnreal_smul (-c).toNNReal (H.rep_neg_of_opposite h)).congr fun μ _ ↦ by simp [hc]
theorem representable_max (h : IsDegreeRealization R θ) (h' : IsDegreeRealization R θ') : IsDegreeRealization R fun μ ↦ max (θ μ) (θ' μ) :=
  let ⟨_, _, r, e⟩ := H.representable_add h (H.rep_neg_of_opposite h')
  (H.representable_add (θ := fun μ ↦ max (θ μ + -θ' μ) 0) ⟨_, _, H.pos _ _ r, fun μ hμ ↦ by simp [subNonnegativeProfile, const, NNReal.coe_sub_def, e μ hμ]⟩ h').congr
    fun μ _ ↦ by simp [← max_add_add_right]
theorem representable_const (c : ℝ) : IsDegreeRealization R fun _ ↦ c :=
  (H.representable_real_smul c (θ := fun _ ↦ 1) ⟨_, _, H.one, fun μ _ ↦ by simp [const]⟩).congr
    fun μ _ ↦ by simp
theorem representable_rounding_deviation {l : ℝ} (hl : 0 < l) : IsDegreeRealization R (nodePairingScore p l) := by
  refine ⟨_, _, H.star l.toNNReal (by simpa), fun μ hμ ↦ ?_⟩
  simp only [BoundedMeasurableProfile.add, NNReal.coe_add, coe_excess_eq_max _ hμ, coe_shortfall_eq_max _ hμ]
  simp [const, nodePairingScore, hl.le]
  rw [← max_zero_add_max_neg_zero_eq_abs_self, add_comm]; congr 2 <;> ring
/-- The representable continuous functions are dense on the additive circle of circumference p minus one. -/
theorem dense_representable_circle_functions :
    closure {θ : C(AddCircle ((p : ℝ) - 1), ℝ) | IsDegreeRealization R fun μ ↦ θ μ} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨0, H.representable_const 0⟩
    (fun f hf g hg ↦ (H.rep_neg_of_opposite (H.representable_max (H.rep_neg_of_opposite hf) (H.rep_neg_of_opposite hg))).congr fun μ _ ↦ by simp [max_neg_neg])
    (fun f hf g hg ↦ H.representable_max hf hg) fun v x y ↦ ?_
  have lift (x : AddCircle ((p : ℝ) - 1)) : ∃ μ ∈ Ico (1 : ℝ) p, (μ : AddCircle _) = x :=
    ⟨_, by simpa using (AddCircle.equivIco _ 1 x).2, (AddCircle.equivIco _ 1).symm_apply_apply x⟩
  obtain ⟨μ, hμ, rfl⟩ := lift x
  obtain ⟨ν, hν, rfl⟩ := lift y
  have hl : 0 < 2 * μ / (p + 1) := by have := hμ.1; positivity
  set G := circleRoundingDeviation (p := p) hl.le
  by_cases e : ν = μ
  · exact ⟨.const _ (v μ), H.representable_const (v μ), rfl, by simp [e]⟩
  have hG : G ν ≠ 0 := by rw [circle_rounding_deviation_apply _ hν]; exact mt (rounding_dev_midpoint_eq_zero_iff hμ hν).1 e
  refine ⟨.const _ (v μ) + ((v ν - v μ) / G ν) • G, (H.representable_add (H.representable_const (v μ)) (H.representable_real_smul
    ((v ν - v μ) / G ν) (H.representable_rounding_deviation hl))).congr fun z hz ↦ by simp [G, circle_rounding_deviation_apply _ hz], ?_, ?_⟩
  · simp [G, circle_rounding_deviation_apply _ hμ, (rounding_dev_midpoint_eq_zero_iff hμ hμ).2 rfl]
  · simp [hG]
theorem valuation_limit_comparison {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Ico 1 (p : ℝ))ᶜ = 0) (γ γ' : BoundedMeasurableProfile (p := p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ δ', R δ δ' ∧ ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  obtain ⟨θ, ⟨δ, δ', r, e⟩, hθ⟩ := exists_circle_approx_integral_sq_lt (a := 1) _ H.dense_representable_circle_functions
    (by rwa [add_sub_cancel]) (γ.2.1.coe_nnreal_real.sub γ'.2.1.coe_nnreal_real)
    (C := C + C') (fun μ hμ ↦ by
      rw [add_sub_cancel] at hμ
      have := NNReal.coe_le_coe.2 (hC ⟨μ, hμ, rfl⟩)
      have := NNReal.coe_le_coe.2 (hC' ⟨μ, hμ, rfl⟩)
      exact abs_sub_le_iff.2 ⟨by linarith [(γ'.1 μ).2], by linarith [(γ.1 μ).2]⟩) hε
  exact ⟨δ, δ', r, (integral_congr_ae ((ae_mem_fundamental_interval h).mono fun μ hμ ↦ by simp [show θ μ = _ from e μ hμ])).trans_lt hθ⟩
end ClosedSubspaceSystem
end Shukta.DigitFiltrations.RoundingMeasureAnalysis
end
end
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
variable {p : ℕ} [Fact p.Prime]
open RoundingMeasureAnalysis Set
theorem measure_eq_of_rounding_energies {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (BoundedMeasurableProfile.const (p := p) l).profileRoundingEnergy m =
      (BoundedMeasurableProfile.const (p := p) l).profileRoundingEnergy m') : m = m' :=
  (le_total _ _).elim (measure_eq_of_energy_eq_of_mass_le h h' e) fun hle ↦
    (measure_eq_of_energy_eq_of_mass_le h' h (fun l hl ↦ (e l hl).symm) hle).symm
theorem countable_nonregular_rounding_levels (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬IsRegularRoundingLevel p m l}.Countable := by
  refine ((countable_singleton 0).union (countable_iUnion fun n : ℤ ↦
    (Measure.countable_meas_level_set_pos (μ := m) measurable_id).preimage (f := fun l : ℝ≥0 ↦ (l : ℝ) * (p : ℝ) ^ n) fun a b h ↦
      NNReal.coe_injective (mul_right_cancel₀ (zpow_ne_zero _ (one_pos.trans one_lt_prime_real).ne') h)))
    |>.mono fun l hl ↦ ?_
  rcases eq_zero_or_pos l with rfl | h0
  · exact .inl rfl
  refine .inr (mem_iUnion.2 (not_forall_not.1 fun hn ↦ hl ⟨h0,
    measure_mono_null (rounding_fixed_bases_subset_zpow (NNReal.coe_pos.2 h0))
      (measure_iUnion_null fun n ↦ by simpa using hn n)⟩))

open BoundedMeasurableProfile in
theorem tendsto_integral_rounding_second_diff (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {l} (hl : IsRegularRoundingLevel p m l) (γ : BoundedMeasurableProfile (p := p)) :
    Tendsto (fun ε : ℝ≥0 ↦ (((const l).add (γ.smul ε)).profileRoundingEnergy m +
      ((const l).subNonnegativeProfile (γ.smul ε)).profileRoundingEnergy m -
      2 * (const (p := p) l).profileRoundingEnergy m) / ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have I := integrable_sq_rounding_dev_profile h
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (F := fun ε μ ↦ roundingSecondDifferenceQuotient p l (γ.1 μ) ε μ) _
    (.of_forall fun ε ↦ ((((I ((const l).add (γ.smul ε))).add (I ((const l).subNonnegativeProfile (γ.smul ε)))).sub
      ((I (const l)).const_mul 2)).div_const _).aestronglyMeasurable)
    ((Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε ∈ Ioi 0)
      (nhdsWithin_le_nhds (gt_mem_nhds one_pos))).mono fun ε hε ↦
      (ae_mem_fundamental_interval h).mono fun μ hμ ↦
        abs_rounding_second_diff_le l (hC ⟨μ, hμ, rfl⟩) hε.1 hε.2.le (one_pos.trans_le hμ.1))
    (integrable_const _) (by
      filter_upwards [ae_iff.2 (by simpa using hl.2 : m {μ | ¬roundUpGeometric p l μ ≠ l} = 0),
        ae_mem_fundamental_interval h] with μ hk hμ
      exact tendsto_rounding_second_diff_quotient hl.1 _ (one_pos.trans_le hμ.1) hk)
  rw [integral_zero] at hlim
  refine hlim.congr fun ε ↦ ?_
  simp only [rounding_deviation_measurable]
  rw [← integral_add, ← integral_const_mul, ← integral_sub, ← integral_div]
  · rfl
  all_goals first | exact I _ | exact (I _).const_mul 2 | exact (I _).add (I _)

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space ProjectiveDigitRealization ProjectiveComparison
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}

namespace ProfileRepresentation
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ProjectiveDigitRealization a}
  (B : ProfileRepresentation X)
/-- Convolves two represented profiles evaluated at their respective projective directions. -/
def profilePairConvolution (γ γ' : BoundedMeasurableProfile (p := p)) s t :=
  (B.filtrationEntropyProfile γ).projectivePointFiltration s ⊞₂ (B.filtrationEntropyProfile γ').projectivePointFiltration t
variable {s t u : OnePoint (ZMod p)}
theorem line_profile_add_eq_conv γ δ (s) :
    (B.filtrationEntropyProfile (γ.add δ)).projectivePointFiltration s = (B.filtrationEntropyProfile γ).projectivePointFiltration s ⊞₂ (B.filtrationEntropyProfile δ).projectivePointFiltration s :=
  (B.add γ δ (γ.add δ) fun _ ↦ rfl).projectivePointFiltration s
theorem projective_point_filtration_smul c γ (s) : (B.filtrationEntropyProfile (γ.smul c)).projectivePointFiltration s = c • (B.filtrationEntropyProfile γ).projectivePointFiltration s :=
  ((B.smul c γ (γ.smul c) fun _ ↦ rfl).projectivePointFiltration s).trans (ProjectiveDigitRealization.projective_point_filtration_smul c _ s)
theorem profile_pair_conv_zero_right γ (s t) : B.profilePairConvolution γ (.const 0) s t = (B.filtrationEntropyProfile γ).projectivePointFiltration s := by
  simp only [profilePairConvolution, (B.profile_image_const_eqv_smul 0).projectivePointFiltration t, ProjectiveDigitRealization.projective_point_filtration_smul, zero_smul_cone_point, box_zero_right]
theorem profile_pair_conv_add_of_ne (h : s ≠ t) γ γ' δ δ' :
    B.profilePairConvolution (γ.add δ) (γ'.add δ') s t = B.profilePairConvolution γ γ' s t ⊞₂ B.profilePairConvolution δ δ' s t := by
  have c := B.compat_of_isDominated
  simp only [profilePairConvolution, line_profile_add_eq_conv]
  exact FlatLocus.box_translate_swap_middle (projective_point_filtrations_opposite _ h) (projective_point_filtrations_opposite _ h.symm) (line_compatible_with_first_of_ne (c γ δ) h)
    (line_compatible_with_second_of_ne (c γ' δ) h) (line_compatible_with_second_of_ne (c γ δ') h.symm) (line_compatible_with_first_of_ne (c γ' δ') h.symm)
    (line_compatible_with_second_of_ne (c δ δ') h.symm)
private theorem profile_pair_conv_cancel_same_direction (h : s ≠ t) γ γ' δ' :
    B.profilePairConvolution γ γ' s t ⊞₂ ((B.filtrationEntropyProfile δ').projectivePointFiltration s ⊞₂ (B.filtrationEntropyProfile γ').projectivePointFiltration s) = (B.filtrationEntropyProfile (γ.add δ')).projectivePointFiltration s := by
  rw [line_profile_add_eq_conv, profilePairConvolution]
  exact FlatLocus.box_translate_cancel_opposites (projective_point_filtrations_opposite _ h.symm) (line_compatible_with_second_of_ne (B.compat_of_isDominated γ γ') h.symm)
    (line_compatible_with_second_of_ne (B.compat_of_isDominated δ' γ') h.symm)
/-- At distinct directions, the squared distance between two profile convolutions is half the integral of their squared difference of profile differences. -/
theorem dist_sq_profile_pair_conv_eq_integral (h : s ≠ t) γ γ' δ δ' : dist (B.profilePairConvolution γ γ' s t) (B.profilePairConvolution δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  have o := (B.filtrationEntropyProfile (δ'.add γ')).projective_point_filtrations_opposite h
  have par : ∀ η η', FlatLocus _ _ (B.profilePairConvolution η η' s t) := fun η η' ↦
    FlatLocus.box o (line_compatible_with_first_of_ne (B.compat_of_isDominated _ _) h) (line_compatible_with_second_of_ne (B.compat_of_isDominated _ _) h)
  have e := FlatLocus.dist_box_le_sum_dist o (par γ γ') (par δ δ')
  rw [line_profile_add_eq_conv, B.profile_pair_conv_cancel_same_direction h, cone_box_comm ((B.filtrationEntropyProfile δ').projectivePointFiltration s), B.profile_pair_conv_cancel_same_direction h] at e
  rw [← e, IsQuadraticallyExposed.dist_sq_projective_line_eq (B.compat_of_isDominated _ _), ← B.quantile_linear_comb_normSq]
  congr 2 with μ
  push_cast [BoundedMeasurableProfile.add]
  ring
theorem profile_pair_conv_eq_of_cross_sum (h : s ≠ t) {γ γ' δ δ'} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.profilePairConvolution γ γ' s t = B.profilePairConvolution δ δ' s t := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, B.dist_sq_profile_pair_conv_eq_integral h]
  simp [fun μ ↦ sub_eq_zero.2 (sub_eq_sub_iff_add_eq_add.2 (by exact_mod_cast e μ : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ))]
/-- Convolving the same profile pair at two distinct secondary directions gives twice the represented positive difference at the common direction. -/
theorem profile_pair_conv_two_dirs_eq_excess (hst : s ≠ t) (hThirdDirectionNe : s ≠ u) (htu : t ≠ u) γ γ' :
    B.profilePairConvolution γ γ' s t ⊞₂ B.profilePairConvolution γ γ' s u = (2 : ℝ≥0) • (B.filtrationEntropyProfile (γ.subNonnegativeProfile γ')).projectivePointFiltration s := by
  have e : ∀ μ, γ.1 μ + (γ'.subNonnegativeProfile γ).1 μ = (γ.subNonnegativeProfile γ').1 μ + γ'.1 μ := fun μ ↦
    add_tsub_eq_max.trans tsub_add_eq_max.symm
  have c := (B.compat_of_isDominated (γ.subNonnegativeProfile γ') (γ'.subNonnegativeProfile γ)).cross_pairing_eq_zero_of_orthogonal (by
    rw [B.cone_pairing_eq_joint_moment]
    exact integral_eq_zero_of_ae (.of_forall fun μ ↦ by rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [BoundedMeasurableProfile.subNonnegativeProfile, tsub_eq_zero_of_le le]))
  have par : FlatLocus _ _ _ := (congrArg₂ (· + ·) (c s t) (c s u)).trans (add_zero 0)
  rw [B.profile_pair_conv_eq_of_cross_sum hst e, B.profile_pair_conv_eq_of_cross_sum hThirdDirectionNe e, profilePairConvolution, profilePairConvolution,
    FlatLocus.box_translate_cancel_opposites (projective_point_filtrations_opposite _ htu) par par, ← one_add_one_eq_two, ← smul_box_smul_same,
    _root_.one_smul]
end ProfileRepresentation

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.ConfigurationDescent
open MetricCone CompleteCAT0Space ProjectiveDigitRealization ProjectiveComparison
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
theorem exists_act_normalized_vector_and_dual {d} {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ contragredientAction g (coordinateCovector p 0) = φ :=
  (finitaryDigitAutomorphisms.exists_finitary_map_standard_frame (n := 1) (fun _ ↦ (φ d)⁻¹ • d) (fun _ ↦ φ) (fun _ ↦ hφ)
    fun i j ↦ by simp [Subsingleton.elim i j, inv_mul_cancel₀ hd]).imp fun _ hg ↦ hg 0
/-- A closed set stable under scaling and convolution contains the first coordinate pair if it contains all sufficiently late swapped projective lines. -/
theorem basis_pair_mem_cone_of_tail_lines (Y : ProjectiveDigitRealization a) {𝒦} (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦) (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ)
    (h : ∀ l > n, ∀ s, a.actOnFiltration2 (finitaryBasisSwap p 1 l) (Y.projectivePointFiltration s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  obtain ⟨t₀, t₁⟩ := tendsto_point_swap_averages Y n
  have sumThresholdSup : ∀ y : M.F, (1 / 2 : ℝ≥0) • y ∈ 𝒦 → y ∈ 𝒦 := fun y hy ↦ by
    simpa [_root_.smul_smul] using hs 2 _ hy
  refine ⟨sumThresholdSup _ (hc.mem_of_tendsto t₀ ?_), sumThresholdSup _ (hc.mem_of_tendsto t₁ ?_)⟩ <;>
    exact .of_forall fun k ↦ by
      rw [inductive_mean_eq_smul_iterated_box]
      apply hs
      exact (k + 1).rec (by simpa [iteratedBoxSum] using hs 0 _ (h (n + 1) (by omega) .infty)) fun k ih ↦ hb _ ih _ (h _ (by omega) _)
theorem smul_mem_nonneg_pairing_set (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ conePairing z u}, c • z ∈ {z | 0 ≤ conePairing z u} :=
  fun z hz ↦ by rw [Set.mem_setOf_eq, cone_pairing_smul_left]; exact mul_nonneg c.coe_nonneg hz
theorem conv_mem_nonneg_pairing_set (u : M.F) :
    ∀ z ∈ {z | 0 ≤ conePairing z u}, ∀ w ∈ {z | 0 ≤ conePairing z u}, z ⊞₂ w ∈ {z | 0 ≤ conePairing z u} :=
  fun z hz w hw ↦ (add_nonneg hz hw).trans (by simpa only [cone_pairing_comm u] using pairing_sum_le_pairing_box u z w)
theorem cross_pairing_eq_zero_of_orthogonal (X : ProjectiveDigitRealization a) (g : finitaryDigitAutomorphisms p) {u : M.F}
    (h : ∀ s t, s ≠ t → conePairing u (X.F (g.1 (projectiveDigitVector s))) + conePairing u (X.H (contragredientAction g (projectiveDigitCovector t))) = 0) (s) :
    conePairing u (a.actOnFiltration2 g (X.projectivePointFiltration s)) = 0 := by
  have pair : ∀ s t, s ≠ t → conePairing u (a.actOnFiltration2 g (X.projectivePointFiltration s)) + conePairing u (a.actOnFiltration2 g (X.projectivePointFiltration t)) = 0 :=
    fun s t hst ↦ by
    refine le_antisymm (pairing_sum_nonpos_of_box_eq_zero (by rw [← filtration_action_convolution, X.projective_point_filtrations_opposite hst]; exact map_filtration_zero _ _) u) ?_
    simp only [act_projective_midpoint_eq, cone_pairing_smul_right]
    push_cast
    have hp := fun s ↦ pairing_sum_le_pairing_box u (X.F (g.1 (projectiveDigitVector s))) (X.H (contragredientAction g (projectiveDigitCovector s)))
    linarith [h s t hst, h t s hst.symm, hp s, hp t]
  obtain ⟨t, w, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
  linarith [pair s t h₁, pair s w h₂, pair t w h₃]
theorem exists_translate_dist_sq_eq_two_norm_sq (g : finitaryDigitAutomorphisms p) {n} (hn : ∀ i < n, contragredientAction g (coordinateCovector p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, contragredientAction (g * finitaryBasisSwap p 1 l) (projectiveDigitCovector s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((finitaryDigitAutomorphisms.eventually_fixes_coordinate_covectors g).and (eventually_gt_atTop n))
  refine ⟨N, fun l hl s i hi ↦ ?_⟩
  obtain ⟨hg, hln⟩ := hN l hl.le
  have c₀ : contragredientAction g (contragredientAction (finitaryBasisSwap p 1 l) (coordinateCovector p 0)) (e p i) = 0 := by
    rw [finitaryBasisSwap, finitary_perm_action_coordinate_covector, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega)]
    exact hn i hi
  have c₁ : contragredientAction g (contragredientAction (finitaryBasisSwap p 1 l) (coordinateCovector p 1)) (e p i) = 0 := by
    rw [finitaryBasisSwap, finitary_perm_action_coordinate_covector, Equiv.swap_apply_left, hg, coordinate_covector_apply_basis]
    exact if_neg (by omega)
  change contragredientAction g (contragredientAction (finitaryBasisSwap p 1 l) (projectiveDigitCovector s)) (e p i) = 0
  induction s using OnePoint.rec with
  | infty => exact c₀
  | coe c =>
    simp only [projectiveDigitCovector, contragredientAction, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.sub_apply,
      LinearMap.smul_apply] at c₀ c₁ ⊢
    rw [c₀, c₁, _root_.smul_zero, sub_zero]
variable (i : EquivariantRankEmbedding a b)
theorem filtration_embedding_injective : Function.Injective i.actOnFiltration2 := (isometry_rank_hom_filtration_map _ _).injective
theorem act_mem_filtration_embedding_range {z} (h : z ∈ Set.range i.actOnFiltration2) g :
    b.actOnFiltration2 g z ∈ Set.range i.actOnFiltration2 := by
  obtain ⟨x, rfl⟩ := h; exact ⟨a.actOnFiltration2 g x, i.filtration_map_commutes_with_action g x⟩
theorem isClosed_filtration_embedding_range : IsClosed (Set.range i.actOnFiltration2) :=
  (isometry_rank_hom_filtration_map _ _).isClosedEmbedding.isClosed_range
theorem smul_mem_filtration_embedding_range (c : ℝ≥0) : ∀ z ∈ Set.range i.actOnFiltration2, c • z ∈ Set.range i.actOnFiltration2 := by
  rintro _ ⟨x, rfl⟩; exact ⟨c • x, map_filtration_smul _ _ c x⟩
open Set in
theorem conv_mem_filtration_embedding_range : ∀ z ∈ range i.actOnFiltration2, ∀ w ∈ range i.actOnFiltration2, z ⊞₂ w ∈ range i.actOnFiltration2 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊞₂ y, map_filtration_convolution _ _ x y⟩
variable {Y : ProjectiveDigitRealization b} (hf : Y.f 0 ∈ Set.range i.actOnFiltration2) (hh : Y.h 0 ∈ Set.range i.actOnFiltration2)
open Function in
include hf hh in
/-- Pulls back the primal and dual families through the embedding when their base coordinates lie in its image. -/
theorem is_projective_pair_of_inv_embedding :
    IsProjectiveDigitRealization a (fun v ↦ invFun i.actOnFiltration2 (Y.F v)) fun φ ↦ invFun i.actOnFiltration2 (Y.H φ) := by
  have F' : ∀ {v}, v ≠ 0 → i.actOnFiltration2 (invFun i.actOnFiltration2 (Y.F v)) = Y.F v := fun {v} hv ↦ invFun_eq (by
    obtain ⟨j, hj : coordinateCovector p j v ≠ 0⟩ := Finsupp.ne_iff.1 hv
    obtain ⟨g, hg, -⟩ := exists_act_normalized_vector_and_dual (coordinate_covector_is_finite j) hj
    have := act_mem_filtration_embedding_range i hf g
    rwa [Y.vector_equivariant g _ (digit_basis_vector_ne_zero 0), hg, Y.vector_smul_invariant _ _ (inv_ne_zero hj)] at this)
  have H' : ∀ {φ}, IsFiniteNonzeroCovector p φ → i.actOnFiltration2 (invFun i.actOnFiltration2 (Y.H φ)) = Y.H φ := fun hφ ↦ invFun_eq (by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hφ.1
    obtain ⟨g, -, hg⟩ := exists_act_normalized_vector_and_dual hφ hv
    have := act_mem_filtration_embedding_range i hh g
    rw [Y.covector_equivariant g _ (coordinate_covector_is_finite 0)] at this
    exact hg ▸ this)
  have hRangePairingPreserved : ∀ x y, conePairing (i.actOnFiltration2 x) (i.actOnFiltration2 y) = conePairing x y := isometric_hom_map_innerProd_eq _ _
  have four_card_mul_Y_pow_le_tau : ∀ x y, i.actOnFiltration2 (x ⊞₂ y) = i.actOnFiltration2 x ⊞₂ i.actOnFiltration2 y := map_filtration_convolution _ _
  have mean' : ∀ x, (i.actOnFiltration2 x).slopeMoment = x.slopeMoment := isometric_hom_map_mean_eq _ _
  have reversed_directions_are_opposite : ∀ {x y}, ValuedFiltration.IsOppositeFiltration (i.actOnFiltration2 x) (i.actOnFiltration2 y) → ValuedFiltration.IsOppositeFiltration x y := (opposite_map_filtration _ _).1
  have e₂ : e p 0 + e p 1 ≠ 0 := fun h ↦ by simpa using congrArg (coordinateCovector p 0) h
  have s₂ : IsFiniteNonzeroCovector p (coordinateCovector p 0 + coordinateCovector p 1) := by
    rw [← coordinate_dual_basis, ← coordinate_dual_basis, ← coordinate_dual_add]; exact coordinate_dual_is_finite_of_ne_zero e₂
  refine
    { vector_equivariant := fun g v statusFlagWeight ↦ filtration_embedding_injective i (by
        rw [i.filtration_map_commutes_with_action, F' statusFlagWeight, F' (g.1.map_ne_zero_iff.2 statusFlagWeight), Y.vector_equivariant g v statusFlagWeight])
      covector_equivariant := fun g φ hφ ↦ filtration_embedding_injective i (by rw [i.filtration_map_commutes_with_action, H' hφ, H' (hφ.contragredientAction g), Y.covector_equivariant g φ hφ])
      vector_smul_invariant := fun c v hc ↦ congrArg _ (Y.vector_smul_invariant c v hc)
      covector_smul_invariant := fun c φ hc ↦ congrArg _ (Y.covector_smul_invariant c φ hc)
      mean := (mean' _).symm.trans ?_
      opposite_pairs := reversed_directions_are_opposite ?_
      basis_vector_pairing_zero := (hRangePairingPreserved _ _).symm.trans ?_
      basis_vector_dual_pairing_zero := (hRangePairingPreserved _ _).symm.trans ?_
      basis_dual_pairing_zero := (hRangePairingPreserved _ _).symm.trans ?_
      vector_basis_shear_box := filtration_embedding_injective i ?_
      dual_basis_shear_box := filtration_embedding_injective i ?_ }
  all_goals simp only [four_card_mul_Y_pow_le_tau, F' (digit_basis_vector_ne_zero 0), F' (digit_basis_vector_ne_zero 1), F' e₂, H' (coordinate_covector_is_finite 0),
    H' (coordinate_covector_is_finite 1), H' s₂, Y.mean, Y.opposite_pairs, Y.basis_vector_pairing_zero, Y.basis_vector_dual_pairing_zero, Y.basis_dual_pairing_zero, Y.vector_basis_shear_box, Y.dual_basis_shear_box]
end Shukta.DigitFiltrations.ConfigurationDescent
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space ProjectiveComparison ConfigurationDescent ConfigurationSpectrum

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}

private theorem inner_prod_map_eq g x y : conePairing (a.actOnFiltration2 g x) y = conePairing x (a.actOnFiltration2 g⁻¹ y) := by
  conv_rhs => rw [← action_preserves_filtration_pairing g, ← SubspaceSystemAction.filtration_action_mul2, mul_inv_cancel, SubspaceSystemAction.filtration_action_one2]

private theorem half_smul_two_smul (x : M.F) : (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • x) = x := by
  rw [← mul_smul]; norm_num

namespace ProfileRepresentation
open ProjectiveDigitRealization
variable [IsAlgClosed K] (hM : M.totalValuation = 1) {X : ProjectiveDigitRealization a} (B : ProfileRepresentation X)
include hM
private theorem star_eq_twice_const_rounding_dev l (s) : X.star l (primePointEmbedding p s) =
    (2 : ℝ≥0) • (B.filtrationEntropyProfile ((BoundedMeasurableProfile.const l).roundingExcess.add (BoundedMeasurableProfile.const l).roundingShortfall)).projectivePointFiltration s := by
  rw [ProjectiveDigitRealization.star_smul_input_eq hM, ((B.profile_image_const_eqv_smul l).star hM 1 _).symm, star_eq_image_of_rounding_deviation hM B, projective_point_filtration_smul]

/-- Paired profile evaluations belong to a closed convolution cone containing the paired reference lines and star evaluations. -/
theorem profile_pair_mem_closed_conv_cone {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K] {a}
    {b} (hN : N.totalValuation = 1) {X : ProjectiveDigitRealization a} {X' : ProjectiveDigitRealization b} (B : ProfileRepresentation X)
    (B' : ProfileRepresentation X') (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.projectivePointFiltration s, X'.projectivePointFiltration s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (primePointEmbedding p s), X'.star l (primePointEmbedding p s)) ∈ 𝒦) (γ s) :
    ((B.filtrationEntropyProfile γ).projectivePointFiltration s, (B'.filtrationEntropyProfile γ).projectivePointFiltration s) ∈ 𝒦 := by
  have := B.fin; have := B'.fin
  obtain ⟨u, hu, -⟩ := IsQuadraticallyExposed.exists_direction_ne_both s s
  have H : RoundingMeasureAnalysis.ClosedSubspaceSystem fun γ γ' ↦ ∀ s t, s ≠ t →
      (B.profilePairConvolution γ γ' s t, B'.profilePairConvolution γ γ' s t) ∈ 𝒦 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro γ γ' δ δ' h₁ h₂ s t hst
      rw [B.profile_pair_conv_add_of_ne hst, B'.profile_pair_conv_add_of_ne hst]; exact hb (_, _) (h₁ s t hst) (_, _) (h₂ s t hst)
    · intro c γ γ' h s t hst; simpa only [profilePairConvolution, B.projective_point_filtration_smul, B'.projective_point_filtration_smul, smul_box_distrib] using hs c (_, _) (h s t hst)
    · intro γ γ' h s t hst; simpa only [profilePairConvolution, cone_box_comm] using h t s hst.symm
    · intro γ γ' h s t hst
      obtain ⟨u, hu, htu⟩ := IsQuadraticallyExposed.exists_direction_ne_both s t
      simpa only [B.profile_pair_conv_zero_right, B'.profile_pair_conv_zero_right, B.profile_pair_conv_two_dirs_eq_excess hst hu htu, B'.profile_pair_conv_two_dirs_eq_excess hst hu htu, half_smul_two_smul] using hs (1 / 2) _ (hb (_, _) (h s t hst) (_, _) (h s u hu))
    · intro s t _; rw [B.profile_pair_conv_zero_right, B'.profile_pair_conv_zero_right, B.one.projectivePointFiltration, B'.one.projectivePointFiltration]; exact hl s
    · intro l _ s t _
      simpa only [B.profile_pair_conv_zero_right, B'.profile_pair_conv_zero_right, star_eq_twice_const_rounding_dev hM B, star_eq_twice_const_rounding_dev hN B', half_smul_two_smul] using hs (1 / 2) _ (hf l s)
  rw [← B.profile_pair_conv_zero_right γ s u, ← B'.profile_pair_conv_zero_right γ s u, ← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, δ', hδ, hI⟩ := H.valuation_limit_comparison (m := B.m + B'.m) (by simp [B.supp, B'.supp]) γ (.const 0) (pow_pos hε 2)
  have int := (((B.profile_value_bound γ).sub (B.profile_value_bound (.const 0))).sub ((B.profile_value_bound δ).sub (B.profile_value_bound δ'))).integrable_sq.add_measure (((B'.profile_value_bound γ).sub (B'.profile_value_bound (.const 0))).sub ((B'.profile_value_bound δ).sub (B'.profile_value_bound δ'))).integrable_sq
  simp only [Pi.sub_apply] at int
  have := integral_mono_measure (Measure.le_add_right le_rfl) (.of_forall fun _ ↦ sq_nonneg _) int
  have := integral_mono_measure (Measure.le_add_left le_rfl) (.of_forall fun _ ↦ sq_nonneg _) int
  refine ⟨_, hδ s u hu, max_lt (lt_of_pow_lt_pow_left₀ 2 hε.le ?_) (lt_of_pow_lt_pow_left₀ 2 hε.le ?_)⟩ <;> rw [dist_sq_profile_pair_conv_eq_integral _ hu] <;> linarith [sq_nonneg ε]

theorem specialFiberDigitFiltration 𝒦 (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.projectivePointFiltration s ∈ 𝒦)
    (hf : ∀ l s, X.star l (primePointEmbedding p s) ∈ 𝒦) (γ s) : (B.filtrationEntropyProfile γ).projectivePointFiltration s ∈ 𝒦 :=
  profile_pair_mem_closed_conv_cone hM hM B B _ (hc.preimage continuous_fst) (fun c x hx ↦ hs c x.1 hx)
    (fun _ hx _ hy ↦ hb _ hx _ hy) hl hf γ s

private theorem profile_line_pairing_nonneg {u : M.F} (h : ∀ s, 0 ≤ conePairing (X.projectivePointFiltration s) u) (γ s) :
    0 ≤ conePairing ((B.filtrationEntropyProfile γ).projectivePointFiltration s) u :=
  specialFiberDigitFiltration hM B _ (closed_convex_pairing_nonneg u).1 (smul_mem_nonneg_pairing_set u) (conv_mem_nonneg_pairing_set u) h
    (fun l t ↦ le_trans (Finset.sum_nonneg fun v _ ↦ by simp only [cone_pairing_smul_left]; exact mul_nonneg l.2 (h _)) (sum_pairing_le_projective_conv (u := u) ..)) γ s

open ValuedFiltration in
/-- Compatibility of a subspace with the specified tail pairs forces orthogonality to both coordinate filtrations of each represented profile. -/
theorem profile_coords_orthogonal_of_tail_compat (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, IsFiniteNonzeroCovector p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 →
      IsSplitElement (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsFiniteNonzeroCovector p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    conePairing (unitStep S) ((B.filtrationEntropyProfile γ).F d) = 0 ∧ conePairing (unitStep S) ((B.filtrationEntropyProfile γ).H φ) = 0 := by
  set Y := B.filtrationEntropyProfile γ
  obtain ⟨g, hg₁, hg₂⟩ := exists_act_normalized_vector_and_dual hφ hd
  obtain ⟨N, hN⟩ := exists_translate_dist_sq_eq_two_norm_sq g (n := n) (hg₂ ▸ hn)
  obtain ⟨hF, hH⟩ := basis_pair_mem_cone_of_tail_lines Y (closed_convex_pairing_nonneg (a.actOnFiltration2 g⁻¹ (unitStep S))).1 (smul_mem_nonneg_pairing_set _)
    (conv_mem_nonneg_pairing_set _) N fun l hl s ↦ by
      change 0 ≤ conePairing _ _
      rw [inner_prod_map_eq, ← SubspaceSystemAction.filtration_action_mul2, ← mul_inv_rev]
      refine profile_line_pairing_nonneg hM B (fun s ↦ ?_) γ s
      rw [← inner_prod_map_eq, cone_pairing_comm]; exact (cross_pairing_eq_zero_of_orthogonal X _ (fun s t hst ↦
      h _ _ ((projective_covector_is_finite t).contragredientAction _) (hN l hl t) (by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; exact mt projective_covector_eval_eq_zero_iff.1 hst.symm)) s).ge
  have hEquivariantPointFormula : a.actOnFiltration2 g (Y.f 0) = Y.F d := by
    rw [← Y.vector_smul_invariant _ d (inv_ne_zero hd), ← hg₁]; exact Y.vector_equivariant g _ (digit_basis_vector_ne_zero 0)
  have hEvaluationRewrite : a.actOnFiltration2 g (Y.h 0) = Y.H φ := hg₂ ▸ Y.covector_equivariant g _ (coordinate_covector_is_finite 0)
  have := (Y.reversed_directions_are_opposite hφ hd).pairing_opposite_add_nonpos (unitStep S)
  simp only [← hEquivariantPointFormula, ← hEvaluationRewrite, cone_pairing_comm (unitStep S), inner_prod_map_eq] at this ⊢
  constructor <;> linarith [hF.out, hH.out]


end ProfileRepresentation
open ProjectiveDigitRealization in
theorem ProfileRepresentation.hom_preserves_generated_subspace [IsAlgClosed K] (hM : M.totalValuation = 1) (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a)
    (B : ProfileRepresentation (X.mapAlongEmbedding i)) : Nonempty (ProfileRepresentation X) := by
  have hN := (RankedSubspaceSystem.IsRankPreservingHom.totalValuation (φ := i.hom) i.subspaceRank).trans hM
  choose hf hh using fun γ ↦ basis_pair_mem_cone_of_tail_lines _ (isClosed_filtration_embedding_range i) (smul_mem_filtration_embedding_range i) (conv_mem_filtration_embedding_range i) 0
    fun _ _ s ↦ act_mem_filtration_embedding_range i (specialFiberDigitFiltration hN B _ (isClosed_filtration_embedding_range i) (smul_mem_filtration_embedding_range i) (conv_mem_filtration_embedding_range i)
      (fun s ↦ ⟨_, (map_embedding_projective_point i X s).symm⟩) (fun l s ↦ ⟨_, (star_embedding_eq hM i X l _).symm⟩) γ s) _
  let P γ := (is_projective_pair_of_inv_embedding i (hf γ) (hh γ)).linearProductPullback
  have inj : ∀ {Y Z : ProjectiveDigitRealization a}, (Y.mapAlongEmbedding i).Eqv (Z.mapAlongEmbedding i) → Y.Eqv Z := fun h ↦
    ⟨filtration_embedding_injective i h.1, filtration_embedding_injective i h.2⟩
  have hObjectiveNonneg : ∀ γ, i.actOnFiltration2 ((P γ).f 0) = (B.filtrationEntropyProfile γ).f 0 := fun γ ↦ Function.invFun_eq (hf γ)
  have h0 : ∀ γ, i.actOnFiltration2 ((P γ).h 0) = (B.filtrationEntropyProfile γ).h 0 := fun γ ↦ Function.invFun_eq (hh γ)
  have hP' : ∀ γ, (B.filtrationEntropyProfile γ).Eqv ((P γ).mapAlongEmbedding i) := fun γ ↦ ⟨(hObjectiveNonneg γ).symm, (h0 γ).symm⟩
  refine ⟨⟨B.m, B.fin, B.supp, P, fun γ γ' sumProfile e ↦ ?_, fun c γ γ' e ↦ inj ?_,
    fun γ γ' ↦ (isometric_hom_map_innerProd_eq _ (i.subspaceRank Unit) _ _).symm.trans ((congrArg₂ conePairing (hObjectiveNonneg γ) (hObjectiveNonneg γ')).trans (B.cone_pairing_eq_joint_moment γ γ')),
    inj (configuration_eqv_trans (configuration_eqv_symm (hP' _)) B.one),
    fun I γ e ↦ (is_sharp_star_embedding_iff hM i).1 ((B.indicator_profile_is_flat I γ e).congr hN (hP' γ))⟩⟩
  · have s := B.add γ γ' sumProfile e
    have box : ∀ x y : M.F, i.actOnFiltration2 (x ⊞₂ y) = i.actOnFiltration2 x ⊞₂ i.actOnFiltration2 y := map_filtration_convolution _ (i.subspaceRank Unit)
    refine ⟨(map_embedding_compatible_iff i).1 (s.1.congr (hP' γ) (hP' γ')), filtration_embedding_injective i ?_,
      filtration_embedding_injective i ?_⟩
    · simpa only [box, hObjectiveNonneg] using s.2.1
    · simpa only [box, h0] using s.2.2
  · rw [map_embedding_smul]
    exact configuration_eqv_trans (configuration_eqv_symm (hP' γ')) (configuration_eqv_trans (B.smul c γ γ' e) (configuration_eqv_smul (hP' γ) c))

end Shukta.DigitFiltrations
end
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.ProfilePairingBounds
open MetricCone CompleteCAT0Space

section State
variable {K : Type} [Field K] {M N P : RankedSubspaceSystem.{0} K}
/-- Defines the identity rank preserving map with identity action on each subspace lattice. -/
def rankPreservingIdentity (M : RankedSubspaceSystem.{0} K) : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M where
  gradedTarget _ _ := OrderHom.id
  preserves_subspace_rank _ _ _ := rfl
  image_top_eq_top _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  image_direct_sum_eq _ _ := rfl
open RankedSubspaceSystem in
/-- Composes two rank preserving maps on subspaces and their induced filtration maps. -/
def composeRankPreservingMaps (d : RankPreservingSubspaceMorphism M N) (d' : RankPreservingSubspaceMorphism N P) : RankPreservingSubspaceMorphism M P where
  gradedTarget ι _ := (d'.gradedTarget ι).comp (d.gradedTarget ι)
  preserves_subspace_rank ι _ A := (d'.preserves_subspace_rank ι _).trans (d.preserves_subspace_rank ι A)
  image_top_eq_top ι _ := by simp [d.image_top_eq_top, d'.image_top_eq_top]
  map_le t A := (d'.map_le t _).trans ((d'.gradedTarget _).mono (d.map_le t A))
  le_comap t B := ((d'.gradedTarget _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  image_direct_sum_eq A B := by simp [d.image_direct_sum_eq, d'.image_direct_sum_eq]
theorem compose_rank_preserving_filtration_apply (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (d' : RankedSubspaceSystem.RankPreservingSubspaceMorphism N P) (x) :
    (composeRankPreservingMaps d d').actOnFiltration2 x = d'.actOnFiltration2 (d.actOnFiltration2 x) := rfl
/-- A rank preserving map into an extension that preserves oppositeness for the specified pairs. -/
structure OppositePairExtension (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : RankedSubspaceSystem.{0} K
  d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N
  opposite_pairs : ∀ g ∈ 𝒢, ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 g.1) (d.actOnFiltration2 g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def OppositePairExtension.init (h : ∀ g ∈ 𝒢, ValuedFiltration.IsOppositeFiltration g.1 g.2) : OppositePairExtension 𝒢 := ⟨M, rankPreservingIdentity M, h⟩
end State

section Frames
variable {p : ℕ} [Fact p.Prime]
/-- Chooses a second vector completing the projective direction vector to a frame in the first two coordinates. -/
def projectiveFrameComplement : OnePoint (ZMod p) → DigitVector p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
/-- Chooses the coordinate functional dual to the first vector of the frame at the specified projective direction. -/
def frameFirstFunctional : OnePoint (ZMod p) → DigitCovector p
  | OnePoint.infty => coordinateCovector p 1
  | (_ : ZMod p) => coordinateCovector p 0
theorem frame_dual_apply_complement_ne_zero (s : OnePoint (ZMod p)) : projectiveDigitCovector s (projectiveFrameComplement s) ≠ 0 := by
  induction s using OnePoint.rec <;> simp [projectiveDigitCovector, projectiveFrameComplement]
/-- Realizes the chosen frame vectors and complementary functional by one coordinate automorphism. -/
theorem exists_projective_frame_change s :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = projectiveDigitVector s ∧ g.1 (e p 1) = projectiveFrameComplement s ∧
      contragredientAction g (coordinateCovector p 1) = projectiveDigitCovector s := by
  refine (finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![projectiveDigitVector s, projectiveFrameComplement s] ![frameFirstFunctional s, projectiveDigitCovector s]
    ?_ ?_).imp fun g hg ↦ ⟨(hg 0).1, (hg 1).1, (hg 1).2⟩ <;> induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, frameFirstFunctional, coordinate_covector_is_finite, projective_covector_is_finite] <;> simp [projectiveDigitVector, projectiveFrameComplement, projectiveDigitCovector]
/-- Chooses a coordinate automorphism carrying the standard basis pair to the frame at the specified direction. -/
def projectiveFrameChange (s : OnePoint (ZMod p)) := (exists_projective_frame_change s).choose
theorem frame_change_first_basis (s : OnePoint (ZMod p)) : (projectiveFrameChange s).1 (e p 0) = projectiveDigitVector s :=
  (exists_projective_frame_change s).choose_spec.1
theorem frame_change_second_basis (s : OnePoint (ZMod p)) : (projectiveFrameChange s).1 (e p 1) = projectiveFrameComplement s :=
  (exists_projective_frame_change s).choose_spec.2.1
theorem frame_change_second_dual (s : OnePoint (ZMod p)) : contragredientAction (projectiveFrameChange s) (coordinateCovector p 1) = projectiveDigitCovector s :=
  (exists_projective_frame_change s).choose_spec.2.2

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
open ProjectiveDigitRealization
theorem span_eq_projective_frame_conv (X : ProjectiveDigitRealization a) s : X.V = X.F (projectiveDigitVector s) ⊞₂ X.F (projectiveFrameComplement s) :=
  X.vector_box_eq_of_span_eq (LinearIndependent.pair_iff.2 fun s t h ↦
    ⟨by simpa using congrArg (coordinateCovector p 0) h, by simpa using congrArg (coordinateCovector p 1) h⟩) (by
    induction s using OnePoint.rec with
    | infty => simp only [projectiveDigitVector, projectiveFrameComplement]; rw [Set.pair_comm]
    | coe s =>
      simp only [projectiveDigitVector, projectiveFrameComplement]
      apply le_antisymm <;>
        simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_pair] <;>
        exact ⟨⟨1, s, by module⟩, ⟨0, -1, by module⟩⟩)
theorem span_configuration_sum {X Y Z : ProjectiveDigitRealization a} (h : IsRealizationBox X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  show Z.F (e p 0) ⊞₂ Z.F (e p 1) = (X.f 0 ⊞₂ X.f 1) ⊞₂ (Y.f 0 ⊞₂ Y.f 1)
  rw [h.F (digit_basis_vector_ne_zero 0), h.F (digit_basis_vector_ne_zero 1)]
  exact DigitRealizationLemmas.vector_box_interchange_of_annihilates h.1 (coordinate_covector_is_finite 0) (by simp) (digit_basis_vector_ne_zero 1) (by simp)
theorem dist_spans_le_twice_dist_first {X Y : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have hs : dist (X.F (e p 1)) (Y.F (e p 1)) = dist (X.f 0) (Y.f 0) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, X.vector_realization_norm_eq (digit_basis_vector_ne_zero 1), Y.vector_realization_norm_eq (digit_basis_vector_ne_zero 1), h.vector_pairing_eq_basis_pairing (digit_basis_vector_ne_zero 1)]
  exact (dist_box_le_sum_dist _ _ _ _).trans_eq (by rw [hs]; ring)

end Frames
open ProjectiveDigitRealization Finset
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {X : ProjectiveDigitRealization a} (B : ProfileRepresentation X)
/-- Collects distinct line pairs, complementary frame pairs, and span pairs from represented profiles. -/
def preservedProfilePairs :=
  {g | ∃ δ : BoundedMeasurableProfile (p := p), (∃ s t, s ≠ t ∧ g = ((B.filtrationEntropyProfile δ).projectivePointFiltration s, (B.filtrationEntropyProfile δ).projectivePointFiltration t)) ∨
    (∃ s, g = ((B.filtrationEntropyProfile δ).F (projectiveFrameComplement s), (B.filtrationEntropyProfile δ).H (projectiveDigitCovector s))) ∨
      g = ((B.filtrationEntropyProfile δ).V, (B.filtrationEntropyProfile δ).V')}
theorem preserved_profile_pairs_are_opposite : ∀ g ∈ preservedProfilePairs B, ValuedFiltration.IsOppositeFiltration g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (B.filtrationEntropyProfile δ).projective_point_filtrations_opposite h
  · exact (B.filtrationEntropyProfile δ).reversed_directions_are_opposite (projective_covector_is_finite s) (frame_dual_apply_complement_ne_zero s)
  · exact (B.filtrationEntropyProfile δ).plane_filtrations_are_opposite
theorem frame_primal_compatible_with_pair (δ ψ s) :
    ValuedFiltration.IsSplitAlongFiltration ((B.filtrationEntropyProfile δ).F (projectiveFrameComplement s)) ((B.filtrationEntropyProfile δ).H (projectiveDigitCovector s)) ((B.filtrationEntropyProfile ψ).F (projectiveDigitVector s)) :=
  (B.compat_of_isDominated ψ δ).vector_parallel_of_kernel_or_line (projective_covector_is_finite s) (frame_dual_apply_complement_ne_zero s) (projective_vector_ne_zero s)
    (.inl (projective_covector_eval_eq_zero_iff.2 rfl))
theorem span_compatible_with_preserved_pairs (ψ) : ∀ g ∈ preservedProfilePairs B, ValuedFiltration.IsSplitAlongFiltration g.1 g.2 (B.filtrationEntropyProfile ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (mutual_filtration_parallelism ((B.filtrationEntropyProfile δ).projective_point_filtrations_opposite h) (B.filtrationEntropyProfile ψ).plane_filtrations_are_opposite
      ((B.compat_of_isDominated δ ψ).plane_parallel_set_contains_point_data s).1 ((B.compat_of_isDominated δ ψ).plane_parallel_set_contains_point_data t).1).1
  · rw [span_eq_projective_frame_conv _ s]
    exact (preserved_profile_pairs_are_opposite B _ ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩).is_split_along_box
      (frame_primal_compatible_with_pair B δ ψ s)
      ((B.compat_of_isDominated ψ δ).vector_parallel_of_kernel_or_line (projective_covector_is_finite s) (frame_dual_apply_complement_ne_zero s) (fun h ↦ frame_dual_apply_complement_ne_zero s (by rw [h, map_zero]))
        (.inr ⟨1, (one_smul _ _).symm⟩))
  · have k := (B.compat_of_isDominated ψ δ).plane_parallel_set_contains_point_data
    exact (B.filtrationEntropyProfile δ).plane_filtrations_are_opposite.is_split_along_box (by simpa only [ProjectiveComparison.standard_line_zero_eq_basis] using (k (0 : ZMod p)).2.1)
      (k OnePoint.infty).2.1
/-- Requires each filtration in the direction family to pair to zero with the complementary primal vector and dual functional for every represented profile. -/
def IsFrameOrthogonal (z : OnePoint (ZMod p) → M.F) :=
  ∀ δ s, conePairing (z s) ((B.filtrationEntropyProfile δ).F (projectiveFrameComplement s)) = 0 ∧ conePairing (z s) ((B.filtrationEntropyProfile δ).H (projectiveDigitCovector s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem IsFrameOrthogonal.pairwise_split (hz : IsFrameOrthogonal B z) (δ s) :
    ValuedFiltration.IsSplitAlongFiltration ((B.filtrationEntropyProfile δ).F (projectiveFrameComplement s)) ((B.filtrationEntropyProfile δ).H (projectiveDigitCovector s)) (z s) :=
  ((preserved_profile_pairs_are_opposite B _ ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩).is_split_along_iff_pairing_sum_zero _).2
    (by simp [hz δ s])
theorem IsFrameOrthogonal.line_pairing_direction_and_compat (hz : IsFrameOrthogonal B z) (σ : OppositePairExtension (preservedProfilePairs B)) (ψ s) :
    conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile ψ).V) =
      conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 ((B.filtrationEntropyProfile ψ).F (projectiveDigitVector s))) := by
  have o := σ.opposite_pairs (_, _) ⟨ψ, .inr (.inl ⟨s, rfl⟩)⟩
  have hv := map_parallel_and_pairing_eq σ.d o (frame_primal_compatible_with_pair B ψ ψ s)
  have hw := map_parallel_and_pairing_eq σ.d o (hz.pairwise_split ψ s)
  rw [span_eq_projective_frame_conv _ s, σ.d.filtration_action_convolution hv.2.1,
    FlatLocus.pairing_sum_le_pairing_box o (o.is_split_along_iff_flat_locus.1 hv.1) (o.is_split_along_iff_flat_locus.1 hw.1), hw.2.1, (hz ψ s).1, add_zero]
/-- Sums the pairings of the mapped direction filtrations with the image of the profile span. -/
def sumExtendedSpanPairings (z : OnePoint (ZMod p) → M.F) (σ : OppositePairExtension (preservedProfilePairs B)) (ψ : BoundedMeasurableProfile (p := p)) :=
  ∑ s, conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile ψ).V)
theorem standard_triple_card : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 :=
  mod_cast IsQuadraticallyExposed.standard_triple_card
/-- Bounds the squared line norm by the summed point norms with a pairing correction against any flat represented profile. -/
theorem IsFrameOrthogonal.line_norm_sq_le_sum_sq_sub_pairings [IsAlgClosed K] (hM : M.totalValuation = 1) (hz : IsFrameOrthogonal B z) (σ : OppositePairExtension (preservedProfilePairs B))
    {u} (hu : (B.filtrationEntropyProfile u).IsSharpStar) :
    primeFieldSectionNorm z ^ 2 ≤ (p + 1) * ∑ s, radialNorm (z s) ^ 2 - 2 * sumExtendedSpanPairings z σ u + 2 * radialNorm ((B.filtrationEntropyProfile u).f 0) ^ 2 := by
  have h₂ := projective_norm_le_add_sum_dist ((ambient_rank_eq_of_rank_morphism σ.d).trans hM) (fun s ↦ σ.d.actOnFiltration2 (z s))
    (fun s ↦ (2 / ((p : ℝ≥0) + 1)) • σ.d.actOnFiltration2 ((B.filtrationEntropyProfile u).projectivePointFiltration s))
  rw [projective_norm_rescale_eq_zero ((ambient_rank_eq_of_rank_morphism σ.d).trans hM) (fun s ↦ σ.d.actOnFiltration2 ((B.filtrationEntropyProfile u).projectivePointFiltration s)) (fun s t h ↦ σ.opposite_pairs (_, _) ⟨u, .inl ⟨s, t, h, rfl⟩⟩) (fun s ↦ (rank_morphism_filtration_norm σ.d _).trans (norm_midpoint_eq_of_points _ s OnePoint.infty)) ((Eq.symm hu).trans_le ((star_norm_eq_projective_line_norm _).trans_le (projective_line_norm_le_reduction hM σ.d _))), zero_add] at h₂
  set c : ℝ≥0 := 2 / ((p : ℝ≥0) + 1) with hc
  have hk : ((p : ℝ) + 1) * c = 2 := by rw [hc]; push_cast; field_simp
  have hd (s) : dist (σ.d.actOnFiltration2 (z s)) (c • σ.d.actOnFiltration2 ((B.filtrationEntropyProfile u).projectivePointFiltration s)) ^ 2 ≤ radialNorm (z s) ^ 2 +
      c ^ 2 * (radialNorm ((B.filtrationEntropyProfile u).f 0) ^ 2 / 2) - c * conePairing (σ.d.actOnFiltration2 (z s)) (σ.d.actOnFiltration2 (B.filtrationEntropyProfile u).V) := by
    have o := σ.opposite_pairs (_, _) ⟨u, .inr (.inl ⟨s, rfl⟩)⟩
    have hv := map_parallel_and_pairing_eq σ.d o (frame_primal_compatible_with_pair B u u s)
    have hw := map_parallel_and_pairing_eq σ.d o (hz.pairwise_split u s)
    rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, rank_morphism_filtration_norm, rank_morphism_filtration_norm, cone_pairing_smul_right, mul_pow, midpoint_norm_sq,
      hz.line_pairing_direction_and_compat σ u s, projectivePointFiltration, rank_morphism_map_smul, cone_pairing_smul_right,
      σ.d.filtration_action_convolution hv.2.2,
      FlatLocus.pairing_sum_le_pairing_box o.symm (o.is_split_along_iff_flat_locus.1 hv.1).symm (o.is_split_along_iff_flat_locus.1 hw.1).symm, hw.2.2, (hz u s).2]
    push_cast; linarith
  have h4 := ((pow_le_pow_left₀ (radial_norm_nonneg _) ((projective_line_norm_le_reduction hM σ.d z).trans h₂) 2).trans sq_sum_le_card_mul_sum_sq).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun s (_ : s ∈ univ) ↦ hd s) (by positivity))
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, standard_triple_card, ← mul_sum, ← sumExtendedSpanPairings.eq_1, primeFieldSectionNorm] at h4 ⊢
  linear_combination h4 + (radialNorm ((B.filtrationEntropyProfile u).f 0) ^ 2 / 2 * ((p + 1) * c + 2) - sumExtendedSpanPairings z σ u) * hk
/-- Subtracts the reference profile pairing multiplied by p plus one from the sum of pairings in the extension. -/
def centeredProfilePairing (z : OnePoint (ZMod p) → M.F) (c : BoundedMeasurableProfile (p := p)) (σ : OppositePairExtension (preservedProfilePairs B))
    (ψ : BoundedMeasurableProfile (p := p)) :=
  sumExtendedSpanPairings z σ ψ - (p + 1) * basisVectorPairing (B.filtrationEntropyProfile ψ) (B.filtrationEntropyProfile c)
variable {c : BoundedMeasurableProfile (p := p)}
theorem centered_profile_pairing_smul (σ : OppositePairExtension (preservedProfilePairs B)) (t : ℝ≥0) (ψ) : centeredProfilePairing z c σ (ψ.smul t) = t * centeredProfilePairing z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ ↦ rfl
  have hV : (B.filtrationEntropyProfile (ψ.smul t)).V = t • (B.filtrationEntropyProfile ψ).V := (congrArg₂ (· ⊞₂ ·) h.1 (h.F (digit_basis_vector_ne_zero 1))).trans (smul_box_distrib t _ _).symm
  have hf : (B.filtrationEntropyProfile (ψ.smul t)).f 0 = t • (B.filtrationEntropyProfile ψ).f 0 := h.1
  simp only [centeredProfilePairing, sumExtendedSpanPairings, basisVectorPairing, hV, hf, rank_morphism_map_smul, cone_pairing_smul_right, cone_pairing_smul_left, ← mul_sum]
  ring
def nonexpansive (B : ProfileRepresentation X) (z : OnePoint (ZMod p) → M.F) (c : BoundedMeasurableProfile (p := p)) :=
  2 * ∑ s, radialNorm (z s) + (p + 1) * radialNorm ((B.filtrationEntropyProfile c).f 0)
/-- Bounds the centered profile pairing uniformly over all extensions preserving the designated opposite pairs. -/
def HasUniformPairingBound (B : ProfileRepresentation X) (z : OnePoint (ZMod p) → M.F) (c ψ : BoundedMeasurableProfile (p := p)) (C : ℝ) :=
  ∀ σ : OppositePairExtension (preservedProfilePairs B), centeredProfilePairing z c σ ψ ≤ C
theorem HasUniformPairingBound.add_common_summand_preserves_bound {firstSummandProfile ψ₁ ψ C} (h : HasUniformPairingBound B z c firstSummandProfile C)
    (hs : IsRealizationBox (B.filtrationEntropyProfile firstSummandProfile) (B.filtrationEntropyProfile ψ₁) (B.filtrationEntropyProfile ψ)) (σ : OppositePairExtension (preservedProfilePairs B)) :
    centeredProfilePairing z c σ ψ ≤ C + centeredProfilePairing z c σ ψ₁ := by
  obtain ⟨N', d', V', -, hg, -, -, hP, -⟩ := RankedSubspaceSystem.exists_equivariant_asymptotic_model σ.N (σ.d.actOnFiltration2 (B.filtrationEntropyProfile ψ₁).V)
    (RankedSubspaceSystem.SubspaceSystemAction.triv Unit σ.N) fun _ ↦ rfl
  let τ : OppositePairExtension (preservedProfilePairs B) := ⟨N', composeRankPreservingMaps σ.d d', fun g hg' ↦ by
    simp only [compose_rank_preserving_filtration_apply]
    exact hP _ _ (σ.opposite_pairs g hg') (map_parallel_and_pairing_eq σ.d (σ.opposite_pairs g hg') (span_compatible_with_preserved_pairs B ψ₁ g hg')).1⟩
  have hC := τ.d.filtration_action_convolution (map_parallel_and_pairing_eq τ.d (τ.opposite_pairs _ ⟨ψ₁, .inr (.inr rfl)⟩) (span_compatible_with_preserved_pairs B firstSummandProfile (_, _) ⟨ψ₁, .inr (.inr rfl)⟩)).2.1
  have hN : sumExtendedSpanPairings z σ ψ ≤ sumExtendedSpanPairings z τ firstSummandProfile + sumExtendedSpanPairings z σ ψ₁ := by
    simp only [sumExtendedSpanPairings, ← sum_add_distrib]
    refine sum_le_sum fun s _ ↦ ?_
    simp only [τ, compose_rank_preserving_filtration_apply] at hC ⊢
    rw [span_configuration_sum hs]
    exact (d'.pairing_opposite_add_nonpos _ _).trans_eq (by rw [hC, hg.opposite_pairs.pairing_sum_le_pairing_box (hg.pairwise_split _) (hg.pairwise_split _), hg.cone_pairing_eq_joint_moment])
  have h₀ := h τ
  simp only [centeredProfilePairing, hs.basisVectorPairing (B.compat_of_isDominated firstSummandProfile c) (B.compat_of_isDominated ψ₁ c)] at h₀ ⊢
  linarith
theorem HasUniformPairingBound.add {firstSummandProfile ψ₁ ψ C₀ C₁} (h₀ : HasUniformPairingBound B z c firstSummandProfile C₀) (h₁ : HasUniformPairingBound B z c ψ₁ C₁)
    (hs : IsRealizationBox (B.filtrationEntropyProfile firstSummandProfile) (B.filtrationEntropyProfile ψ₁) (B.filtrationEntropyProfile ψ)) : HasUniformPairingBound B z c ψ (C₀ + C₁) := fun σ ↦
  by linarith [h₀.add_common_summand_preserves_bound hs σ, h₁ σ]
theorem HasUniformPairingBound.ultralimit_of_tendsto_dist_zero {ψ ψ' C ρ} (h : HasUniformPairingBound B z c ψ' C)
    (hρ : dist ((B.filtrationEntropyProfile ψ).f 0) ((B.filtrationEntropyProfile ψ').f 0) ≤ ρ) :
    HasUniformPairingBound B z c ψ (C + nonexpansive B z c * ρ) := fun σ ↦ by
  have hs : sumExtendedSpanPairings z σ ψ ≤
      sumExtendedSpanPairings z σ ψ' + 2 * (∑ s, radialNorm (z s)) * ρ := by
    simp only [mul_sum, sum_mul, sumExtendedSpanPairings, ← sum_add_distrib]
    refine sum_le_sum fun s _ ↦ ?_
    refine le_add_of_sub_left_le ((le_abs_self _).trans ((abs_pairing_sub_le_norm_mul_dist _ _ _).trans ?_))
    rw [rank_morphism_filtration_norm, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((((lipschitz_rank_morphism_filtration_map σ.d).dist_le_mul _ _).trans_eq (one_mul _)).trans ((dist_spans_le_twice_dist_first (B.compat_of_isDominated ψ ψ')).trans (mul_le_mul_of_nonneg_left hρ zero_le_two))) (radial_norm_nonneg _)
  have hc := abs_pairing_sub_le_norm_mul_dist ((B.filtrationEntropyProfile c).f 0) ((B.filtrationEntropyProfile ψ).f 0) ((B.filtrationEntropyProfile ψ').f 0)
  have h₀ := h σ
  simp only [centeredProfilePairing, nonexpansive, basisVectorPairing, cone_pairing_comm _ ((B.filtrationEntropyProfile c).f 0)] at h₀ ⊢
  linarith [mul_le_mul_of_nonneg_left ((neg_le_neg (mul_le_mul_of_nonneg_left hρ (radial_norm_nonneg _))).trans (abs_le.1 hc).1) (by positivity : (0 : ℝ) ≤ p + 1)]

end Shukta.DigitFiltrations.ProfilePairingBounds
end
end
end
end
