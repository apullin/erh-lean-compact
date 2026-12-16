module

public import Amplification.Windows.InterpolationScales
public import Amplification.Theta.ProfileInterlacing
public import Amplification.Theta.PairedProfileSymmetry
public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Assembly.ProfileOrder
public import Shukta.AnalyticPrerequisites
public import Filtration.Geometry.CatZeroSpaces

/-! Controls digit splitting errors by partition distances, coordinate mismatch probabilities, and squared logarithmic profile differences. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open ShuktaAnalyticData in
/-- Partition distances and coordinate mismatch probabilities bound the error of splitting a digit filtration after convolution with the support complements. -/
theorem ShuktaAnalyticData.dist_split_digits_le_of_prob_bounds (w : ShuktaAnalyticData) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {θ T : ℝ≥0} (hT : ∀ α μ, A α 0 μ ≤ T) {ϱ : ℝ≥0} (hShiftNonneg : ∀ α i μ, A α i μ ≤ ϱ)
    {I I' : Finset RichIndex} (hd : Disjoint I I') {Γ Γ' : Type} {Z : DigitSampleSpace → Γ} {X' : DigitSampleSpace → Γ'} (hSideVariableLocal : Loc Z)
    (hScaledPowerMono : Loc X') (integerNodeProjectiveConv : IsDeterminedBy Z (restrictDigitCoordinates I)) (hZ' : IsDeterminedBy (restrictDigitCoordinates I) Z) (hX : IsDeterminedBy X' (restrictDigitCoordinates I')) (hX' : IsDeterminedBy (restrictDigitCoordinates I') X')
    {Θ correctionSampleType : Type} [Fintype Θ] [Fintype correctionSampleType] {F F' : DigitSampleSpace → σ → ZMod ((P : ℕ) ^ n)} {Q : DigitSampleSpace → Θ} {Q' : DigitSampleSpace → correctionSampleType}
    (hU : IsLocallyUniform (commonRefinement (commonRefinement F Q) (commonRefinement F' Q'))) {η₁ : ℝ}
    (h₁ : dist (kernelPartitionFiltration (w.core P).W' Z) (kernelPartitionFiltration (w.core P).W' (commonRefinement F Q)) ≤ η₁)
    (h₁' : dist (kernelPartitionFiltration (w.core P).W' X') (kernelPartitionFiltration (w.core P).W' (commonRefinement F' Q')) ≤ η₁)
    {f : σ → Γ → ZMod ((P : ℕ) ^ n)} {f' : σ → Γ' → ZMod ((P : ℕ) ^ n)} {τ' : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, uniformEventProb (fun o ↦ F o α ≠ f α (Z o)) ≤ τ') (hf' : ∀ α, uniformEventProb (fun o ↦ F' o α ≠ f' α (X' o)) ≤ τ') :
    dist ((((w.assembleDigitBox P n A (fun α o ↦ F o α + F' o α) ⊞₂ θ • kernelPartitionFiltration (w.A.res P) X') ⊞₂ T • kernelPartitionFiltration (w.A.res P) Z) ⊞₂
        T • digitSupportComplement (w.A.res P) I) ⊞₂ θ • digitSupportComplement (w.A.res P) I')
      (w.assembleDigitBox P n (fun α i μ ↦ min (A α i μ) θ) (fun α o ↦ F o α) ⊞₂
        w.assembleDigitBox P n (fun α i μ ↦ A α i μ - θ) (fun α o ↦ F' o α)) ≤
      (2 * θ + 2 * T) * η₁ + 4 * (4 * ϱ * Fintype.card σ * entropyMismatchRadius (2 * τ') (n * Real.log P)) := by
  have hCarrylessPairUniform := (locally_uniform_pair_iff.1 (locally_uniform_pair_iff.1 hU).1).1
  have hSecondDigitsUniform := (locally_uniform_pair_iff.1 (locally_uniform_pair_iff.1 hU).2.1).1
  have hWitnessEstimate : ∀ α, IsBoundedDecreasingDigitProfile n (fun i μ ↦ min (A α i μ) θ) := fun α ↦
    ⟨fun m ↦ (hA α).1 m |>.min measurable_const, ⟨θ, fun _ _ ↦ min_le_right _ _⟩,
      fun m μ ↦ min_le_min_right θ ((hA α).2.2.1 m μ),
      fun m hm ↦ funext fun μ ↦ by simp [(hA α).2.2.2 m hm]⟩
  have hAs : ∀ α, IsBoundedDecreasingDigitProfile n (fun i μ ↦ A α i μ - θ) := fun α ↦
    ⟨fun m ↦ ((continuous_sub_right θ).measurable).comp ((hA α).1 m),
      ⟨ϱ, fun m μ ↦ tsub_le_self.trans (hShiftNonneg α m μ)⟩,
      fun m μ ↦ tsub_le_tsub_right ((hA α).2.2.1 m μ) θ,
      fun m hm ↦ funext fun μ ↦ by simp [(hA α).2.2.2 m hm]⟩
  have h₂ := multidigit_projection_dist_le_coupling (w.sys P hP) hWitnessEstimate (ϱ := ϱ)
    (fun α i μ ↦ (min_le_left _ _).trans (hShiftNonneg α i μ)) hCarrylessPairUniform hSideVariableLocal hMismatchToleranceNonneg hτ₁ hf
  have h₂' := multidigit_projection_dist_le_coupling (w.sys P hP) hAs (ϱ := ϱ)
    (fun α i μ ↦ tsub_le_self.trans (hShiftNonneg α i μ)) hSecondDigitsUniform hScaledPowerMono hMismatchToleranceNonneg hτ₁ hf'
  have key := dist_split_box_le_of_approx_partitions (w.sys P hP) hA (θ := θ) (fun α μ _ ↦ hT α μ) hd integerNodeProjectiveConv hZ' hX hX' hU h₁ h₁' h₂ h₂'
  rw [multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP,
    ← (w.core P).core_map_partitionFiltration hScaledPowerMono, ← (w.core P).core_map_partitionFiltration hSideVariableLocal, ← level_slice_support_complement (w.core P) I, ← level_slice_support_complement (w.core P) I',
    ← (w.core P).core_map_smul, ← (w.core P).core_map_smul, ← (w.core P).core_map_smul, ← (w.core P).core_map_smul,
    ← (w.core P).core_map_box, ← (w.core P).core_map_box, ← (w.core P).core_map_box, ← (w.core P).core_map_box,
    ← (w.core P).core_map_box, (w.core P).isometry_core_filtration_map.dist_eq]
  exact key

end ShuktaAnalysis
namespace ShuktaAnalysis

private theorem sq_sub_restrict_digit_interval_le p f g μ :
    ((restrictToDigitInterval p f μ : ℝ) - restrictToDigitInterval p g μ) ^ 2 ≤ ((f μ : ℝ) - g μ) ^ 2 := by
  by_cases hm : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p
  · simp [restrictToDigitInterval, hm]
  · simp [restrictToDigitInterval, hm, sq_nonneg]

open Set Shukta NNReal in
/-- The error between restricted digit functions is bounded by their squared difference integrated against logarithmic measure. -/
private theorem digit_error_le_log_integral (p : ℕ) [Fact p.Prime] {f g : ℝ → ℝ≥0} {lo hi C : ℝ} (hlo : 0 < lo)
    (hf : Measurable f) (hg : Measurable g) (hC : ∀ μ, f μ ≤ C ∧ g μ ≤ C)
    (hs : ∀ μ, (f μ ≠ 0 ∨ g μ ≠ 0) → μ ∈ Icc lo hi) :
    DigitFiltrationSynthesis.digitWeightDistSq p (restrictToDigitInterval p f) (restrictToDigitInterval p g) ≤
      ∫ μ in Ioi (0 : ℝ), ((f μ : ℝ) - g μ) ^ 2 / μ := by
  set G : ℝ → ℝ := fun μ ↦ ((f μ : ℝ) - g μ) ^ 2 / μ with hG
  have hMellinTermsMeasurable : Measurable G := by
    exact ((hf.coe_nnreal_real.sub hg.coe_nnreal_real).pow_const 2).div measurable_id
  have hVanishing : ∀ μ ∉ Icc lo hi, G μ = 0 := by
    intro μ hμ
    have h1 : f μ = 0 := by
      by_contra h; exact hμ (hs μ (Or.inl h))
    have h2 : g μ = 0 := by
      by_contra h; exact hμ (hs μ (Or.inr h))
    simp [hG, h1, h2]
  have hIntegrability : Integrable G := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ hVanishing
    refine Measure.integrableOn_of_bounded (M := C ^ 2 / lo) (by simp) hMellinTermsMeasurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with μ hμ
    have hMuPositive := lt_of_lt_of_le hlo hμ.1
    have hNonnegOrNonzero := (f μ).coe_nonneg
    have hg0 := (g μ).coe_nonneg
    have hfC := (hC μ).1
    have hConeLimitMem := (hC μ).2
    have habs : |(f μ : ℝ) - g μ| ≤ C := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hsq : ((f μ : ℝ) - g μ) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hMuPositive.le)]
    calc ((f μ : ℝ) - g μ) ^ 2 / μ ≤ C ^ 2 / μ := div_le_div_of_nonneg_right hsq hMuPositive.le
      _ ≤ C ^ 2 / lo := div_le_div_of_nonneg_left (sq_nonneg _) hlo hμ.1
  have hNormalizedMeasureIdentification : DigitFiltrations.logDigitMeasure p = (volume.restrict (Ico (1 : ℝ) p)).withDensity
      (fun μ ↦ ((μ⁻¹).toNNReal : ENNReal)) := rfl
  have hdm := measurable_inv.real_toNNReal
  unfold DigitFiltrationSynthesis.digitWeightDistSq
  rw [hNormalizedMeasureIdentification, integral_withDensity_eq_integral_smul hdm]
  have hsub : Ico (1 : ℝ) p ⊆ Ioi 0 := fun μ hμ ↦ lt_of_lt_of_le one_pos hμ.1
  calc ∫ μ in Ico (1 : ℝ) p, (μ⁻¹).toNNReal • ((restrictToDigitInterval p f μ : ℝ) - restrictToDigitInterval p g μ) ^ 2
      ≤ ∫ μ in Ico (1 : ℝ) p, G μ := by
        refine integral_mono_of_nonneg ?_ hIntegrability.integrableOn ?_
        · exact Filter.Eventually.of_forall fun μ ↦ by
            dsimp only [Pi.zero_apply]
            rw [smul_def, smul_eq_mul]; exact mul_nonneg (coe_nonneg _) (sq_nonneg _)
        · filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ
          have hMuPositive := hsub hμ
          rw [smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.2 hMuPositive.le), hG]
          simp only
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (sq_sub_restrict_digit_interval_le p f g μ) (inv_nonneg.2 hMuPositive.le)
    _ ≤ ∫ μ in Ioi (0 : ℝ), G μ := by
        refine setIntegral_mono_set hIntegrability.integrableOn ?_ hsub.eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
        exact div_nonneg (sq_nonneg _) (le_of_lt hμ)

/-- The digit profile error is bounded by the sum of the squared logarithmic integral errors of the individual levels. -/
theorem profile_error_le_sum_log_integrals (p n : ℕ) [Fact p.Prime] {a b : ℕ → ℝ → ℝ≥0} {lo hi C : ℝ} (hlo : 0 < lo)
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i)) (hC : ∀ i μ, a i μ ≤ C ∧ b i μ ≤ C)
    (hs : ∀ i μ, (a i μ ≠ 0 ∨ b i μ ≠ 0) → μ ∈ Set.Icc lo hi) :
    Cone.submoduleDimensionGap p n a b ≤ ∑ i ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a i μ : ℝ) - b i μ) ^ 2 / μ := by
  unfold Cone.submoduleDimensionGap
  exact Finset.sum_le_sum fun i _ ↦ digit_error_le_log_integral p hlo (ha i) (hb i) (hC i) (hs i)

open Shukta Shukta.DigitFiltrations MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem bounded_decreasing_digit_profile_zero n : IsBoundedDecreasingDigitProfile n 0 :=
  ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩


open Function in
theorem uniform_family_comp_injective {τ} [Fintype τ] [DecidableEq τ] {m : ℕ} [NeZero m] {i : τ → σ}
    (hi : Injective i) {E : σ → DigitSampleSpace → ZMod m} (hE : IsLocallyUniform fun o α ↦ E α o) :
    IsLocallyUniform fun o β ↦ E (i β) o := by
  let f : (σ → ZMod m) →+ (τ → ZMod m) :=
    { toFun := fun x β ↦ x (i β), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hf : Surjective f := fun y ↦
    ⟨extend i y 0, funext fun β ↦ hi.extend_apply y 0 β⟩
  exact hE.comp (equal_fiber_sizes_of_surjective_add_hom f hf)

theorem uniform_of_joint_uniform_digits {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m} (hE : IsLocallyUniform fun o α ↦ E α o) α :
    IsLocallyUniform (E α) :=
  (locally_uniform_pi_iff.mp hE).1 α

open ZMod in
theorem zmod_truncate_eq_cast_hom {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (x : ZMod ((P : ℕ) ^ n)) :
    reducedSubspaceHom (P : ℕ) j x = castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j)) x := by
  rw [castHom_apply, cast_eq_val]; rfl


open ZMod in
theorem lower_truncation_uniform {P : Nat.Primes} {j n} (hjn : j ≤ n) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform fun o α ↦ E α o) : IsLocallyUniform fun o α ↦ reducedSubspaceHom (P : ℕ) j (E α o) := by
  let g := castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j))
  let f : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ j)) :=
    { toFun := fun x α ↦ g (x α), map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp }
  have hf : Function.Surjective f := fun y ↦
    ⟨fun α ↦ (ringHom_surjective g (y α)).choose,
      funext fun α ↦ (ringHom_surjective g (y α)).choose_spec⟩
  have := hE.comp (equal_fiber_sizes_of_surjective_add_hom f hf)
  have e : (fun o α ↦ reducedSubspaceHom (P : ℕ) j (E α o)) = f ∘ fun o α ↦ E α o := by
    funext o α; exact zmod_truncate_eq_cast_hom hjn _
  rw [e]; exact this


/-- A profile supported through a smaller digit order gives the same filtration after reducing the residue variables to that order. -/
theorem ShuktaAnalyticData.digit_filtration_eq_reduce_order (w : ShuktaAnalyticData) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, IsBoundedDecreasingDigitProfile j (a α)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α ↦ E α o) :
    w.assembleDigitBox P n a E = w.assembleDigitBox P j a (fun α o ↦ reducedSubspaceHom (P : ℕ) j (E α o)) := by
  unfold ShuktaAnalyticData.assembleDigitBox
  congr 1
  funext α
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  split_ifs with h
  · exact congrArg _ (Cone.assemble_prime_power_eq_reduction (w.sys P h) (ha α) hjn (uniform_of_joint_uniform_digits hE α)).2
  · rfl

end ShuktaAnalysis
end
end
end
