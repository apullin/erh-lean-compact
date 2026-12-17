module

public import Mathlib
public import ERH.NumberFieldTransfer.LocalShearIsometries
public import ERH.Amplification.QuarticTileDepthBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Shukta.SubspaceSystem.Sub
section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas

open Set in
theorem range_ncard_le_of_factors {α β : Type} {A : DigitSampleSpace → α} {Z : DigitSampleSpace → β} (h : IsDeterminedBy A Z)
    [Finite (range Z)] : (range A).ncard ≤ (range Z).ncard := by
  classical
  have h' : Function.FactorsThrough A Z := h
  rw [← h'.extend_comp (fun _ ↦ A default), Set.range_comp]
  exact Set.ncard_image_le (Set.toFinite _)

/-- Bounds the distance between original and quotient-box encoded partition filtrations via two-sided decoding failure probabilities. -/
theorem dist_partFiltration_quotBox_enc_le {K : Type} [Field K] (W : FilteredSubspaceSystem K) {O} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (𝔫 : Ideal O) π {q yMod Ω : ℕ} [NeZero q] [NeZero yMod]
    {X'' : DigitSampleSpace → modularBasisCoordinates D q} {Y₀ : DigitSampleSpace → modularBasisCoordinates D yMod} (hU : IsLocallyUniform (commonRefinement X'' Y₀)) (C : DigitSampleSpace → ℕ) (Y' : DigitSampleSpace → modularBasisCoordinates D yMod)
    (hC : IsDeterminedBy C (commonRefinement X'' Y₀))
    (hY' : IsDeterminedBy Y' (commonRefinement (fun ω ↦ X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω))) Y₀)) {τ₀} (hτ : τ₀ ≤ 1 / 2)
    (f : modularBasisCoordinates D q × ℕ → ((O ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod) (g : ((O ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod → modularBasisCoordinates D q × ℕ)
    (hf : uniformEventProb (fun ω ↦ f (X'' ω, C ω) ≠
      ((Ideal.Quotient.mk 𝔫 (liftModularBasisVector b (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)))),
        optionalClassCode Ω (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)))), Y' ω)) ≤ τ₀)
    (hg : uniformEventProb (fun ω ↦ g ((Ideal.Quotient.mk 𝔫 (liftModularBasisVector b (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)))),
        optionalClassCode Ω (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)))), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (kernelPartitionFiltration W (commonRefinement X'' C))
      (kernelPartitionFiltration W (commonRefinement (fun ω ↦ (Ideal.Quotient.mk 𝔫 (liftModularBasisVector b (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)))),
        optionalClassCode Ω (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω))))) Y')) ≤
      2 * fanoBound τ₀ (Fintype.card D * Real.log q + Fintype.card D * Real.log yMod) := by
  classical
  let V := commonRefinement X'' Y₀
  let A (z : modularBasisCoordinates D q × modularBasisCoordinates D yMod) :=
    z.1 - reduceBasisCoords b q (π * liftModularBasisVector b z.2)
  let Q (x : modularBasisCoordinates D q) :=
    (Ideal.Quotient.mk 𝔫 (liftModularBasisVector b x), optionalClassCode Ω x)
  let Z₁ := commonRefinement X'' C
  let Z₂ := commonRefinement (Q ∘ A ∘ V) Y'
  have h₁ : IsDeterminedBy Z₁ V := fun a b e ↦ Prod.ext (DigitProbabilityLemmas.determined_by_pair_left X'' Y₀ a b e) (hC a b e)
  have h₂ : IsDeterminedBy Z₂ V := fun a b e ↦ Prod.ext (congrArg (Q ∘ A) e)
    (hY' a b (congrArg (fun z ↦ (A z, z.2)) e))
  have l₁ := hU.1.local_of_determined_by h₁
  have l₂ := hU.1.local_of_determined_by h₂
  let J := commonRefinement Z₁ Z₂
  have hJ := l₁.commonRefinement l₂
  let N := q ^ Fintype.card D * yMod ^ Fintype.card D
  have hN : (Set.range J).ncard ≤ N := by
    refine (range_ncard_le_of_factors (Z := V) (A := J) (fun a b e ↦ Prod.ext (h₁ a b e) (h₂ a b e))).trans ?_
    simpa [N, Nat.card_eq_fintype_card] using Set.ncard_le_card (Set.range V)
  let T := Fintype.card D * Real.log q + Fintype.card D * Real.log yMod
  have hT : Real.log N = T := by
    push_cast [N]
    rw [Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne q)))
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne yMod))), Real.log_pow, Real.log_pow]
  have bound {α : Type} {U : DigitSampleSpace → α} (l : Loc U) (d : α → _)
      (hd : Function.Injective d) (hU : IsDeterminedBy U J)
      (he : uniformEventProb (fun a ↦ J a ≠ d (U a)) ≤ τ₀) : √(H J - H U) ≤ fanoBound τ₀ T := by
    have hDU := DigitProbabilityLemmas.determined_by_of_comp U d
    have l' := l.local_of_determined_by hDU
    have h := joint_sub_entropy_le_error_bound hJ l' hN
    rw [le_antisymm (entropy_le_of_fiber_imp hJ
      (fun _ _ e ↦ Prod.ext e (congrArg d (hU _ _ e))))
      (entropy_le_of_fiber_imp (hJ.commonRefinement l') fun _ _ e ↦ congrArg Prod.fst e),
      le_antisymm (entropy_le_of_fiber_imp l hDU) (entropy_le_of_fiber_imp l' fun _ _ e ↦ hd e), hT] at h
    have h0 := uniform_event_prob_nonneg (fun a ↦ J a ≠ d (U a))
    have hm := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans he, by linarith⟩ he
    have : 0 ≤ T := by dsimp [T]; positivity
    exact Real.sqrt_le_sqrt (h.trans (by nlinarith))
  rw [two_mul]
  refine (dist_partition_le_joint_entropy (W := W) l₁ l₂).trans (add_le_add ?_ ?_)
  · refine bound l₂ (fun z ↦ (g z, z)) (fun a b e ↦ congrArg Prod.snd e) (fun _ _ e ↦ congrArg Prod.snd e) ?_
    simpa only [J, commonRefinement, ne_eq, Prod.mk.injEq, and_true, Z₁, Z₂, Q, A, V, Function.comp_apply, eq_comm] using hg
  · refine bound l₁ (fun z ↦ (z, f z)) (fun a b e ↦ congrArg Prod.fst e) (fun _ _ e ↦ congrArg Prod.fst e) ?_
    simpa only [J, commonRefinement, ne_eq, Prod.mk.injEq, true_and, Z₁, Z₂, Q, A, V, Function.comp_apply, eq_comm] using hf

end ShuktaAnalysis.Field
end
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ShuktaAnalyticData

theorem HasAccurateFieldWindow.mono (w : ShuktaAnalyticData L) {c c' : ℕ} (hcc : c ≤ c') {sc : DigitApproximationScales} {g} (h : w.HasAccurateFieldWindow c' sc g) :
    w.HasAccurateFieldWindow c sc g := ⟨HasAccurateScaledWindow.mono hcc h.1, HasScaledFieldWindow.prime_window_of_exponent_le w h.2 (le_trans (by norm_num) sc.hundred_le_scale) hcc⟩

theorem HasAccurateFieldWindow.of_compatible_scale (w : ShuktaAnalyticData L) {c : ℕ} {sc sc₁ : DigitApproximationScales} {g} (h : w.HasAccurateFieldWindow c sc g)
    (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) : w.HasAccurateFieldWindow c sc₁ g := by
  unfold HasAccurateFieldWindow HasScaledFieldWindow HasAccurateScaledWindow HasScaledPrimeWindow at *
  grind

theorem HasApproximateProjectivePair.of_scale_bounds (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a b}
    (J : w.HasApproximateProjectivePair sc β q a) (h : a = b) : ∃ J' : w.HasApproximateProjectivePair sc β q b, J'.Y = J.Y := by
  aesop

end ShuktaAnalyticData

theorem HasRationalDigitBoxApproximation.entropyProfile_nonneg (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {σ} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)} {R D ε : ℝ}
    (h : w.HasRationalDigitBoxApproximation J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := exists_fresh_uniform_block (∀ α, modularBasisCoordinates w.D (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω ↦ E ω α) hE
  exact (Ext.number_field_filtration_degree_nonneg _ hy.fin).trans hy.ht

theorem HasRationalDigitBoxApproximation.mono_digit_box_approximation_bounds (w : ShuktaAnalyticData L) {sc sc' : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {σ} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)}
    {J' : ∀ α, w.HasApproximateProjectivePair sc' β (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.HasRationalDigitBoxApproximation J R D ε) :
    w.HasRationalDigitBoxApproximation J' R D ε := fun X hX ↦ by simpa [ShuktaAnalyticData.boxDigitPatternLifts, h] using hP X hX

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Finset in
/-- Finds k distinct negative integers in [-(k+2), -1] avoiding a forbidden finset of size at most two. -/
theorem exists_neg_int_nodes_disjoint (k : ℕ) (F : Finset (𝓞 L)) (hF : F.card ≤ 2) :
    ∃ cN : Fin k → ℤ, Function.Injective cN ∧
      ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1 ∧ ((cN v : ℤ) : 𝓞 L) ∉ F := by
  classical
  let I : Finset ℤ := Icc (-((k : ℤ) + 2)) (-1)
  have hIc : I.card = k + 2 := by simp [I, Int.card_Icc]; omega
  have he : (I.filter fun x ↦ ((x : ℤ) : 𝓞 L) ∈ F).card ≤ 2 :=
    (card_le_card_of_injOn (fun x : ℤ ↦ (x : 𝓞 L)) (fun _ h ↦ (mem_filter.1 h).2) (by simp)).trans hF
  have hs := card_filter_add_card_filter_not (s := I) (fun x ↦ ((x : ℤ) : 𝓞 L) ∈ F)
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq
    (show k ≤ (I.filter fun x ↦ ((x : ℤ) : 𝓞 L) ∉ F).card by omega)
  exact ⟨t.orderEmbOfFin hc, (t.orderEmbOfFin hc).injective, fun v ↦ by
    simpa [I, and_assoc] using ht (t.orderEmbOfFin_mem hc v)⟩

open NumberField in
/-- Bounds the prime-weight measure of primes dividing a nonzero algebraic integer in terms of its house. -/
theorem small_exceptional_weight_mod_prime_nz (w : ShuktaAnalyticData L) {ω} (hω : w.HasFiniteSupportBound ω) {a : 𝓞 L} (ha : a ≠ 0) {T'} (hT' : 0 ≤ T')
    (hH : Real.log (1 + house (a : L)) ≤ T') :
    ω.HasSmallExceptionalPrimeWeight (2 * (Fintype.card w.D : ℝ) * (T' + 1) / ω.Λ) fun P ↦ w.readIndexedCoordinate P 1 a ≠ 0 := by
  have := house_nonneg (a : L)
  exact (w.exceptional_weight_residue_vanishing hω ha (Hn := 1 + house (a : L)) (by linarith) (by linarith)).mono ω ((div_le_div_iff_of_pos_right ω.prime_weight_normalizer_pos).2 (by nlinarith)) fun P h hP h0 ↦ hP (hω h) ((w.residue_embedding_eq_zero_iff_level_one (hω h) a).2 h0)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearedNodeConstruction

open Real in
theorem height_log_param_bounds {T β modulusFactor fieldConstant R} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ modulusFactor) (hFactorLeScale : modulusFactor ≤ T)
    (hc0 : 0 ≤ fieldConstant) (hConstantLeThreshold : fieldConstant ≤ T) (hR : 1 ≤ R) :
    0 ≤ modulusFactor * (β * R) + fieldConstant * modulusFactor * (modulusFactor * (R + 2)) * log (2 * (modulusFactor * (R + 2)) / (T ^ 200)⁻¹) ∧
    modulusFactor * (β * R) + fieldConstant * modulusFactor * (modulusFactor * (R + 2)) * log (2 * (modulusFactor * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (19 * T ^ 204 * R ^ 2) := by
  have ht : 1 ≤ T := by linarith
  have hA : modulusFactor * (R + 2) ≤ 3 * T * R := by nlinarith
  have hA' : 1 ≤ modulusFactor * (R + 2) := by nlinarith
  rw [div_inv_eq_mul]
  have hL0 : 0 ≤ log (2 * (modulusFactor * (R + 2)) * T ^ 200) := log_nonneg (by bound)
  have hL : log (2 * (modulusFactor * (R + 2)) * T ^ 200) ≤ 6 * T ^ 201 * R := by
    refine (log_le_self (by positivity)).trans ?_
    calc _ ≤ 2 * (3 * T * R) * T ^ 200 := by gcongr
      _ = _ := by ring
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ T * (β * R) + T * T * (3 * T * R) * (6 * T ^ 201 * R) := by gcongr
    _ = β * (T * R) + (18 * (T ^ 204 * R ^ 2)) := by ring
    _ ≤ β * (T ^ 204 * R ^ 2) + (18 * (T ^ 204 * R ^ 2)) * β := by
      apply add_le_add
      · gcongr
        · exact le_self_pow₀ ht (by decide)
        · nlinarith
      · exact le_mul_of_one_le_right (by positivity) hβ
    _ = _ := by ring

theorem prime_weight_threshold_le_lambda {T β modulusFactor basisIndexDecidableEq fieldConstant Λ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ modulusFactor) (hFactorLeScale : modulusFactor ≤ T)
    (hDenominatorCondition : 0 ≤ basisIndexDecidableEq) (hCoordinateSupportBound : basisIndexDecidableEq ≤ T) (hc0 : 0 ≤ fieldConstant) (hConstantLeThreshold : fieldConstant ≤ T) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    basisIndexDecidableEq * (8 * (modulusFactor * (T ^ cH + 2)) * modulusFactor ^ 3 * (modulusFactor * (β * T ^ cH) + fieldConstant * modulusFactor * (modulusFactor * (T ^ cH + 2)) *
      Real.log (2 * (modulusFactor * (T ^ cH + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  refine le_trans ?_ hΛ
  rw [mul_pow, add_comm (3 * cH), pow_add T, mul_comm 3 cH, pow_mul T]
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  generalize T ^ cH = R at *
  obtain ⟨hI0, hI⟩ := height_log_param_bounds hT hβ hN1 hFactorLeScale hc0 hConstantLeThreshold hR
  have hA : modulusFactor * (R + 2) ≤ 3 * T * R := by nlinarith
  have hT' : 1 ≤ T := by linarith
  have hbig : 456 ≤ T ^ 191 :=
    (show 456 ≤ T ^ 2 by nlinarith).trans (pow_le_pow_right₀ hT' (by decide))
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  calc
    _ ≤ T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) * (T ^ 200) ^ 3 := by gcongr
    _ = β * ((T ^ 809 * 456) * R ^ 3) := by ring
    _ ≤ _ := by
      rw [show T ^ 1000 = T ^ 809 * T ^ 191 by ring]
      gcongr
      exact le_self_pow₀ hβ (by omega)

theorem scaled_height_param_pow_le {T β modulusFactor fieldConstant MatchesOrbitActivity} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ modulusFactor) (hFactorLeScale : modulusFactor ≤ T)
    (hc0 : 0 ≤ fieldConstant) (hConstantLeThreshold : fieldConstant ≤ T) (hNormScaleNonneg : 0 ≤ MatchesOrbitActivity) (hWitnessEstimate : MatchesOrbitActivity ≤ β * T ^ 2) :
    MatchesOrbitActivity * (modulusFactor * (β * T ^ cH) + fieldConstant * modulusFactor * (modulusFactor * (T ^ cH + 2)) *
      Real.log (2 * (modulusFactor * (T ^ cH + 2)) / (T ^ 200)⁻¹)) ≤ (β * T) ^ (3 * cH + 1000) := by
  rw [mul_pow, add_comm (3 * cH), pow_add T, mul_comm 3 cH, pow_mul T]
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  generalize T ^ cH = R at *
  obtain ⟨hI0, hI⟩ := height_log_param_bounds hT hβ hN1 hFactorLeScale hc0 hConstantLeThreshold hR
  refine (mul_le_mul hWitnessEstimate hI hI0 (by positivity)).trans ?_
  rw [show β * T ^ 2 * (β * (19 * T ^ 204 * R ^ 2)) = β ^ 2 * (19 * T ^ 206 * R ^ 2) by ring]
  have hConstLeScalePow19 : 19 * T ^ 206 ≤ T ^ 1000 := by
    have : T ^ 2 ≤ T ^ 794 := by bound
    calc
      _ ≤ T ^ 794 * T ^ 206 := by gcongr; nlinarith
      _ = _ := (pow_add _ _ _).symm
  bound

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearedNodeConstruction
noncomputable section
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

/-- Reduces each graded subspace of a divisor to the residue field. -/
def reducedGradedSteps (𝔟 : SaturatedGradedFamily M) : GradedSubspaceFamily R := fun e ↦ Z.red (𝔟.b e)

theorem reduced_graded_steps_compatible (𝔟 : SaturatedGradedFamily M) : (Z.reducedGradedSteps 𝔟).IsLinearMulStable := by
  intro α β e
  have key a b : (Z.red (𝔟.b e)).map (linearPolynomialMulMatrix (ι a) (ι b) e) ≤ Z.red (𝔟.b (e + 1)) := by
    rw [← linear_polynomial_mul_matrix_map]
    refine (Z.reduction_map_le_and_defect_le _ _).trans (Z.red.monotone ?_)
    simp [toF]
    rw [linear_polynomial_mul_matrix_map]
    exact 𝔟.sat.mul _ _ e
  show (Z.red (𝔟.b e)).map (linearPolynomialMulMatrix α β e) ≤ Z.red (𝔟.b (e + 1))
  rw [show linearPolynomialMulMatrix α β e = α • linearPolynomialMulMatrix (1 : primeFieldAlgClosure P) 0 e + β • linearPolynomialMulMatrix (0 : primeFieldAlgClosure P) 1 e by ext; simp [linearPolynomialMulMatrix]]
  refine (FiniteJetPairings.matrix_map_add_le_sup _ _ _).trans (sup_le ?_ ?_) <;> refine (matrix_map_smul_le _ _ _).trans ?_
  · simpa using key 1 0
  · simpa using key 0 1

/-- Generates a graded divisor from the reductions of its graded subspaces. -/
def reduceGradedDivisor (𝔟 : SaturatedGradedFamily M) : SaturatedGradedFamily R := SaturatedGradedFamily.gen (Z.reducedGradedSteps 𝔟) (Z.reduced_graded_steps_compatible 𝔟)

end SubspaceReduction

section RenamingActionSection
open Polynomial

theorem IsSaturated.graded_closure_eq_of_pullback_stable {K : Type} [Field K] {N : RankedSubspaceSystem.{0} K} {a : GradedSubspaceFamily N} (h : a.IsSaturated) : a.saturateGradedFamily = a := by
  funext e
  refine le_antisymm (iSup_le fun m ↦ iSup_le fun l ↦ iSup_le fun hl ↦ ?_)
    (GradedSaturation.graded_family_le_saturation a e)
  have hp := GradedMatrixCalculus.HasPolynomialPullback.finiteProduct Finset.univ
    (fun i : Fin m ↦ GradedMatrixCalculus.HasPolynomialPullback.windowLogLinearForm h (hl i))
  rw [show (∑ _ : Fin m, 1) = m by simp] at hp
  exact (hp.comap_eq e _ rfl).le


open RankedSubspaceSystem in
/-- The ranks of graded subspaces bound the rank of evaluation at a nonzero homogeneous pair. -/
theorem graded_eval_rank_le_growth {K} [Field K] {N} {a : GradedSubspaceFamily N} (h : a.IsLinearMulStable) {ρ}
    (hlg : ∀ e : ℕ, subspaceRank (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) e :
    subspaceRank (M := N) ((a e).map (homogeneousEvaluationMatrix p e)) ≤ ρ := by
  let L := subspaceRank (M := N) ((a e).map (homogeneousEvaluationMatrix p e))
  let r j := subspaceRank (a j)
  have step (j : ℕ) : r (e + j) + L ≤ r (e + j + 1) := by
    have h₁ := GradedSaturation.rank_eq_evaluation_add_linear_kernel (M := N) hp (a (e + j + 1))
    have h₂ := subspace_rank_mono (subspace_map_le_iff_le_pullback.1 (h p.2 (-p.1) (e + j)))
    have h₃ := subspace_rank_mono (GradedSaturation.evaluation_images_monotone h hp (by omega : e ≤ e + j + 1))
    linarith only [h₁, h₂, h₃]
  have ind (j : ℕ) : j * L ≤ r (e + j) := by
    induction j with
    | zero => simpa using subspace_rank_nonneg (a e)
    | succ j ih => rw [← Nat.add_assoc]; push_cast; linarith [step j]
  by_contra! hc
  obtain ⟨j, hj⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hj' := ind j
  have hlg' := hlg (e + j)
  rw [div_lt_iff₀ (sub_pos.2 hc)] at hj
  push_cast at hlg'
  linarith only [hj, hj', hlg']

end RenamingActionSection


namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

open RankedSubspaceSystem in
theorem red_bot_eq_bot {κ : Type} [Fintype κ] : Z.red (⊥ : M.Sub κ) = ⊥ := Z.reduction_bot_eq_bot

/-- Reduction preserves the divisor condition and endomorphism rank, weakly decreases degree, and contains each reduced graded subspace. -/
theorem reduce_divisor_rank_degree_le {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) :
    (Z.reduceGradedDivisor 𝔟).HasBoundedDegreeDefect ∧ (Z.reduceGradedDivisor 𝔟).endomorphismRank = 𝔟.endomorphismRank ∧ (Z.reduceGradedDivisor 𝔟).degreeDefect ≤ 𝔟.degreeDefect ∧
      ∀ e, Z.reducedGradedSteps 𝔟 e ≤ (Z.reduceGradedDivisor 𝔟).b e := by
  have hEventuallyLocal :=
    fun s e ↦ graded_eval_rank_le_growth (Z.reduced_graded_steps_compatible 𝔟) (by
    intro e
    have := 𝔟.level_deficit_monotone (Nat.zero_le e)
    simp only [reducedGradedSteps, Z.reduction_preserves_rank]
    simp only [Nat.cast_zero, zero_mul, (GradedSaturation.rank_fin_zero_subspace _)] at this
    linarith) (projective_coordinates_ne_zero s) e
  obtain ⟨h1, h2, h3, h4, -⟩ := SaturatedGradedFamily.saturation_rank_and_defect_bounds (Z.reduced_graded_steps_compatible 𝔟) 𝔟.endomorphismRank 𝔟.degreeDefect hEventuallyLocal (by
    intro e
    simp [reducedGradedSteps, Z.reduction_preserves_rank]
    have := le_ciSup h e
    unfold SaturatedGradedFamily.degreeDefect
    linarith)
  aesop

theorem reduce_graded_divisor_mono {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟 ≤ upperGradedFamily) : Z.reduceGradedDivisor 𝔟 ≤ Z.reduceGradedDivisor upperGradedFamily := by
  intro e
  show (Z.reducedGradedSteps 𝔟).saturateGradedFamily e ≤ (Z.reducedGradedSteps upperGradedFamily).saturateGradedFamily e
  rw [GradedSaturation.saturation_eq_iSup_linear_products, GradedSaturation.saturation_eq_iSup_linear_products]
  refine iSup_mono fun x ↦ ?_
  exact subspace_pullback_mono _ (Z.red.monotone (SaturatedGradedFamily.subspace_le_iff_coe_le.1 h _))

theorem reduce_graded_divisor_const (S : M.Sub Unit) : Z.reduceGradedDivisor (SaturatedGradedFamily.const S) = SaturatedGradedFamily.const (Z.red S) := by
  apply SaturatedGradedFamily.ext
  show (Z.reducedGradedSteps (SaturatedGradedFamily.const S)).saturateGradedFamily = _
  rw [show Z.reducedGradedSteps (SaturatedGradedFamily.const S) = (SaturatedGradedFamily.const (Z.red S)).b from funext fun e ↦ Z.red_box_subspace_eq _]
  exact IsSaturated.graded_closure_eq_of_pullback_stable (SaturatedGradedFamily.const (Z.red S)).sat


/-- Reduces every step of a divisor filtration and preserves the filtration conditions. -/
def reduceDivisorFiltration (c : FiniteGradedFamilyFiltration M) : FiniteGradedFamilyFiltration R where
  step a := Z.reduceGradedDivisor (c.step a)
  fin := by
    have : (Set.range fun a ↦ Z.reduceGradedDivisor (c.step a)) = Z.reduceGradedDivisor '' Set.range c.step := by
      ext x; simp
    rw [this]; exact c.fin.image _
  deg a := (Z.reduce_divisor_rank_degree_le (c.deg a)).1
  anti _ _ h := Z.reduce_graded_divisor_mono (c.anti h)
  left a := by
    obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs ↦ by simp only [h s hs]⟩
  low := by
    obtain ⟨a, ha⟩ := c.low
    exact ⟨a, by simp only [ha, Z.reduce_graded_divisor_const, Z.red_top_eq_top]⟩
  high := by
    obtain ⟨a, ha⟩ := c.high
    exact ⟨a, by simp only [ha, Z.reduce_graded_divisor_const, Z.red_bot_eq_bot]⟩

/-- Evaluates the reduced divisor filtration at a homogeneous pair in the residue field. -/
def reducedDivisorEval (c : FiniteGradedFamilyFiltration M) (p : primeFieldAlgClosure P × primeFieldAlgClosure P) : R.F := (Z.reduceDivisorFiltration c).evaluationFiber p

/-- Takes the supremum of the images of the reduced graded steps under the projective jet matrices. -/
def reducedJetSubspace (𝔟 : SaturatedGradedFamily M) (x : OnePoint (primeFieldAlgClosure P)) q : R.Sub (Fin q) :=
  ⨆ e, (Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix x) q e)

def scalarExtensionOrderHom (𝔟 : SaturatedGradedFamily M) (x : OnePoint (primeFieldAlgClosure P)) (q : ℕ) : ℝ := q * 𝔟.endomorphismRank - RankedSubspaceSystem.subspaceRank (Z.reducedJetSubspace 𝔟 x q)

/-- Integrates the truncated reduction order over the steps of a divisor filtration. -/
def integratedReductionOrder (c : FiniteGradedFamilyFiltration M) (x : OnePoint (primeFieldAlgClosure P)) q := ∫ a, Z.scalarExtensionOrderHom (c.step a) x q

end SubspaceReduction

open Polynomial in
theorem symm_power_succ_mul_trunc {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    homogeneousSubstitutionMatrix g (e + 1) * trunc K (e + 1) e = linearPolynomialMulMatrix (g 1 0) (g 1 1) e * homogeneousSubstitutionMatrix g e := by
  have ht : linearPolynomialMulMatrix (0 : K) 1 e = trunc K (e + 1) e := by
    ext i j
    simp [linearPolynomialMulMatrix, trunc]
  simpa [ht] using GradedSaturation.substitution_mul_linear_matrix g 0 1 e

theorem inverse_jet_succ_mul_linear {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) q e :
    jetExtractionMatrix g q (e + 1) * linearPolynomialMulMatrix (g 1 0) (g 1 1) e = jetExtractionMatrix g q e := by
  have key : (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * linearPolynomialMulMatrix (g 1 0) (g 1 1) e = trunc K (e + 1) e * (homogeneousSubstitutionMatrix g e)⁻¹ := by
    rw [← Matrix.mul_nonsing_inv_cancel_right _ (_ * linearPolynomialMulMatrix _ _ _) (homogeneous_substitution_det_ne_zero hg e).isUnit, Matrix.mul_assoc _⁻¹, ← symm_power_succ_mul_trunc, Matrix.nonsing_inv_mul_cancel_left _ _ (homogeneous_substitution_det_ne_zero hg _).isUnit]
  unfold jetExtractionMatrix
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc]
  congr 1
  rw [GradedMatrixCalculus.trunc_eq_polynomial_mul_one (e + 1) e,
    GradedMatrixCalculus.trunc_mul_polynomial_mul_matrix (by simp),
    ← GradedMatrixCalculus.trunc_eq_polynomial_mul_one]

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

theorem reduced_jet_le_generated_jet {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) x (q : ℕ) :
    Z.reducedJetSubspace 𝔟 x q ≤ (Z.reduceGradedDivisor 𝔟).jetFiber (projectiveChartMatrix x) q := by
  refine iSup_le fun e ↦ ?_
  rw [GradedMatrixCalculus.jet_extract_map_eq_trunc_comap (by simp [projective_chart_det_eq_one])]
  exact le_iSup_of_le e (subspace_map_mono _ (subspace_pullback_mono _ ((Z.reduce_divisor_rank_degree_le h).2.2.2 e)))

open RankedSubspaceSystem in
/-- The ranks of the finite graded jet images converge to the rank of their supremum. -/
theorem tendsto_rank_reduced_jet_images (𝔟 : SaturatedGradedFamily M) x (q : ℕ) :
    Filter.Tendsto (fun e ↦ subspaceRank (M := R) ((Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix x) q e)))
      Filter.atTop (nhds (subspaceRank (Z.reducedJetSubspace 𝔟 x q))) := by
  refine NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone
    (a := fun e ↦ (Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix x) q e)) (monotone_nat_of_le_succ fun e ↦ ?_)
  rw [← inverse_jet_succ_mul_linear (by simp [projective_chart_det_eq_one]) q e, ← subspace_map_map_eq_mul]
  exact subspace_map_mono _ (Z.reduced_graded_steps_compatible 𝔟 _ _ e)


theorem scalar_extension_order_nonneg {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) x q : 0 ≤ Z.scalarExtensionOrderHom 𝔟 x q := by
  have h1 := RankedSubspaceSystem.strictMono_subspace_rank.monotone (Z.reduced_jet_le_generated_jet h x q)
  rw [(Z.reduceGradedDivisor 𝔟).rank_jet_fiber (by simp [projective_chart_det_eq_one]) q, (Z.reduce_divisor_rank_degree_le h).2.1] at h1
  unfold scalarExtensionOrderHom
  linarith

open RankedSubspaceSystem SubspaceSystem.Sub in
theorem scalar_extension_order_monotone {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) x : Monotone fun q ↦ Z.scalarExtensionOrderHom 𝔟 x q := by
  have hg : (projectiveChartMatrix x).det ≠ 0 := by simp [projective_chart_det_eq_one]
  refine monotone_nat_of_le_succ fun q ↦ ?_
  have hsplit := rank_eq_matrix_image_add_kernel (trunc _ q (q + 1)) (Z.reducedJetSubspace 𝔟 x (q + 1))
  have : (Z.reducedJetSubspace 𝔟 x (q + 1)).map (trunc _ q (q + 1)) = Z.reducedJetSubspace 𝔟 x q := by
    unfold reducedJetSubspace
    rw [matrix_map_iSup]
    refine iSup_congr fun e ↦ ?_
    rw [subspace_map_map_eq_mul]
    unfold jetExtractionMatrix
    rw [← Matrix.mul_assoc, GradedMatrixCalculus.trunc_mul_trunc_of_le (Nat.le_succ q)]
  rw [this] at hsplit
  have shift_scale_tendsto_atTop := rank_eq_matrix_image_add_kernel (trunc _ q (q + 1)) ((Z.reduceGradedDivisor 𝔟).jetFiber (projectiveChartMatrix x) (q + 1))
  simp only [(Z.reduceGradedDivisor 𝔟).trunc_map_jet_fiber_eq hg (Nat.le_succ q), (Z.reduceGradedDivisor 𝔟).rank_jet_fiber hg, (Z.reduce_divisor_rank_degree_le h).2.1] at shift_scale_tendsto_atTop
  have hk := strictMono_subspace_rank.monotone
    (inf_le_inf_right (pullbackTensorValuation (trunc _ q (q + 1)) ⊥) (Z.reduced_jet_le_generated_jet h x (q + 1)))
  unfold scalarExtensionOrderHom
  grind

end SubspaceReduction

open MeasureTheory SaturatedGradedFamily Set in
theorem integrable_apply_step_of_finite_range {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (c : FiniteGradedFamilyFiltration M) (f : SaturatedGradedFamily M → ℝ) (htop : f (SaturatedGradedFamily.const ⊤) = 0)
    (hbot : f (SaturatedGradedFamily.const ⊥) = 0) : MeasureTheory.Integrable fun a ↦ f (c.step a) := by
  simpa using PolynomialBundleEstimates.integrable_step_sub_strict_baseline c f hbot htop

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

open Matrix in
/-- The stepwise scalar extension order of a divisor filtration is integrable at each residue point and truncation depth. -/
theorem integrable_scalar_extension_order (c : FiniteGradedFamilyFiltration M) (x : OnePoint (primeFieldAlgClosure P)) (q : ℕ) :
    MeasureTheory.Integrable fun a ↦ Z.scalarExtensionOrderHom (c.step a) x q :=by
  open SaturatedGradedFamily SubspaceSystem.Sub in
  refine integrable_apply_step_of_finite_range c (Z.scalarExtensionOrderHom · x q) ?_ (by simp [scalarExtensionOrderHom, reducedJetSubspace, reducedGradedSteps, const_bot_family_apply, red_bot_eq_bot, asymptotic_rank_const_family, RankedSubspaceSystem.subspace_rank_bot])
  have hu := isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero (by simp [projective_chart_det_eq_one] : (projectiveChartMatrix x).det ≠ 0) q)
  have : Z.reducedJetSubspace (const (⊤ : M.Sub Unit)) x q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    simp only [reducedGradedSteps, const_top_family_apply, Z.reduction_top_eq_top2, jetExtractionMatrix]
    rw [← subspace_map_map_eq_mul, subspace_map_eq_pullback_inverse (nonsing_inv_mul _ hu) (mul_nonsing_inv _ hu), subspace_pullback_top, GradedMatrixCalculus.trunc_eq_polynomial_mul_one,
      GradedMatrixCalculus.polynomial_mul_one_square, subspace_map_one]
  simp [scalarExtensionOrderHom, this, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, asymptotic_rank_const_family, Z.residue_total_valuation_eq_one, B.total_valuation_eq_one]

theorem integrated_reduction_order_nonneg (c : FiniteGradedFamilyFiltration M) (x : OnePoint (primeFieldAlgClosure P)) q : 0 ≤ Z.integratedReductionOrder c x q :=
  MeasureTheory.integral_nonneg fun a ↦ Z.scalar_extension_order_nonneg (c.deg a) x q

theorem integrated_reduction_order_monotone (c : FiniteGradedFamilyFiltration M) (x : OnePoint (primeFieldAlgClosure P)) : Monotone fun q ↦ Z.integratedReductionOrder c x q := fun _ _ hModulusRatioLeDefect ↦
  MeasureTheory.integral_mono (Z.integrable_scalar_extension_order c x _) (Z.integrable_scalar_extension_order c x _)
    fun a ↦ Z.scalar_extension_order_monotone (c.deg a) x hModulusRatioLeDefect

end SubspaceReduction

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

open RankedSubspaceSystem SubspaceSystem.Sub Finset in
theorem cube_weight_sum_le_presentation {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) V q :
    (Z.reduceGradedDivisor 𝔟).degreeDefect + ∑ x ∈ V, Z.scalarExtensionOrderHom 𝔟 x q ≤ 𝔟.degreeDefect := by
  obtain ⟨hfd, hrk, -, hsub⟩ := Z.reduce_divisor_rank_degree_le h
  let x (i : Fin V.card) := (V.equivFin.symm i).1
  let g i := projectiveChartMatrix (x i)
  let J i := Z.reducedJetSubspace 𝔟 (x i) q
  let Q : ℕ := ∑ i : Fin V.card, q
  let b := Z.reduceGradedDivisor 𝔟
  have hK := b.tendsto_simultaneous_jet_rank g
    (fun _ ↦ by simp [g, projective_chart_det_eq_one]) (Shukta.DigitFiltrations.node_first_rows_pairwise_independent V) (fun _ ↦ q) J
  have hj (i : Fin V.card) : b.jetFiber (g i) q ⊓ J i = J i :=
    inf_eq_right.2 (Z.reduced_jet_le_generated_jet h _ _)
  simp only [hj] at hK
  let f e := subspaceRank (b.b (e + Q) ⊓ ⨅ i, (J i).pullbackTensorValuation (jetExtractionMatrix (g i) q (e + Q)))
  change Filter.Tendsto (fun e ↦ f e - subspaceRank (b.b e)) _ _ at hK
  have hle e : subspaceRank (𝔟.b (e + Q)) ≤ f e :=
    (Z.reduction_preserves_rank _).symm.le.trans (subspace_rank_mono
      (le_inf (hsub _) (le_iInf fun i ↦ subspace_map_le_iff_le_pullback.1 (le_iSup_of_le (e + Q) le_rfl))))
  have he : ∑ i, subspaceRank (J i) = Q * 𝔟.endomorphismRank - ∑ v ∈ V, Z.scalarExtensionOrderHom 𝔟 v q := by
    rw [← V.sum_coe_sort, ← V.equivFin.symm.sum_comp]
    simp [Q, J, x, scalarExtensionOrderHom, sum_sub_distrib]
    ring
  rw [he] at hK
  have hh := le_of_tendsto_of_tendsto' (hfd.tendsto_defect_sequence.sub (h.tendsto_defect_sequence.comp (Filter.tendsto_add_atTop_nat Q)))
    (hK.sub_const ((Q : ℝ) * 𝔟.endomorphismRank)) fun e ↦ by
      change (e : ℝ) * b.endomorphismRank - subspaceRank (b.b e) -
        (((e + Q : ℕ) : ℝ) * 𝔟.endomorphismRank - subspaceRank (𝔟.b (e + Q))) ≤
        f e - subspaceRank (b.b e) - (Q : ℝ) * 𝔟.endomorphismRank
      rw [show b.endomorphismRank = _ from hrk, Nat.cast_add]
      linarith only [hle e]
  linarith

theorem HasAggregateStatusCap (c : FiniteGradedFamilyFiltration M) (V : Finset (OnePoint (primeFieldAlgClosure P))) (q : ℕ) :
    (Z.reduceDivisorFiltration c).degreeDefect + ∑ x ∈ V, Z.integratedReductionOrder c x q ≤ c.degreeDefect :=
  open MeasureTheory SaturatedGradedFamily in by
  have hi := fun x (_ : x ∈ V) ↦ Z.integrable_scalar_extension_order c x q
  have hR := FractionalDegreeApproximation.integrable_finite_filtration_degree (Z.reduceDivisorFiltration c)
  unfold integratedReductionOrder
  rw [← integral_finsetSum V hi]
  exact (integral_add hR (integrable_finsetSum V hi)).symm.trans_le (integral_mono (hR.add (integrable_finsetSum V hi)) (FractionalDegreeApproximation.integrable_finite_filtration_degree c) fun a ↦ Z.cube_weight_sum_le_presentation (c.deg a) V q)

end SubspaceReduction


/-- For a determinant one matrix, the jet matrix after scalar mapping is the mapped truncation times the symmetric power of the adjugate. -/
theorem map_jet_eq_map_trunc_mul_adjugate {O K : Type} [CommRing O] [Field K] (φ : O →+* K) {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) q e :
    jetExtractionMatrix (g.map φ) q e = (trunc O q e * homogeneousSubstitutionMatrix g.adjugate e).map φ := by
  have hinv : (homogeneousSubstitutionMatrix (g.map φ) e)⁻¹ = (homogeneousSubstitutionMatrix g.adjugate e).map φ := by
    apply Matrix.inv_eq_right_inv
    rw [← homogeneous_substitution_matrix_map, ← Matrix.map_mul, ← homogeneous_substitution_matrix_mul, Matrix.adjugate_mul, hg, one_smul,
      homogeneous_substitution_matrix_one, Matrix.map_one φ φ.map_zero φ.map_one]
  unfold jetExtractionMatrix
  rw [hinv, Matrix.map_mul]
  congr 1
  ext
  simp [trunc]

theorem map_integral_shear_eq_affine_chart {O K : Type} [CommRing O] [Field K] (φ : O →+* K) u :
    (!![1, -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map φ = projectiveChartMatrix ((φ u : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projectiveChartMatrix]

theorem infty_chart_eq_integral_rotation {K : Type} [Field K] :
    projectiveChartMatrix (OnePoint.infty : OnePoint K) = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projectiveChartMatrix]


open RankedSubspaceSystem SubspaceSystem.Sub in
/-- The rank of an intersection with a pullback equals the original rank minus the image rank plus the rank of the image intersection. -/
theorem rank_inf_pullback_eq {K : Type} [CommRing K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    t (A : M.Sub ι) (L : M.Sub κ) :
    subspaceRank (A ⊓ L.pullbackTensorValuation t) = subspaceRank A - subspaceRank (A.map t) + subspaceRank (A.map t ⊓ L) := by
  have h := congrArg ENNReal.toReal (RelativeRankTheory.rel_matrix_map_eq_comap M.toRelativeRankSubspaceSystem t A L)
  simp only [rel_toReal_eq_lattice_rel, ContinuousValuedLattice.rel, lattice_val_eq_subspace_rank] at h
  linarith

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

/-- Reduction bounds the truncated divisor pairing by the reduced pairing plus the truncated reduction order. -/
theorem truncated_divisor_pairing_le_red {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (primeFieldAlgClosure P)} (hgx : g.map ι = projectiveChartMatrix x) {z : M.F} {n} (hz : IsBoundedIntegralFiltration z n) {q}
    (hq : 2 * n ≤ q) :
    𝔟.finiteJetPairing (toF g) z n ≤ (Z.reduceGradedDivisor 𝔟).finiteJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) n + Z.scalarExtensionOrderHom 𝔟 x q := by
  open RankedSubspaceSystem in
  let d := 2 * n
  let gx := projectiveChartMatrix x
  let J := 𝔟.jetFiber (toF g) d
  let Jr := (Z.reduceGradedDivisor 𝔟).jetFiber gx d
  let U := integralStepWindow z n
  let V := integralStepWindow (Z.reduceFiltration z) n
  let A e := (Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix gx d e)
  have hg' : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
    change ((algebraMap O 𝔽).mapMatrix g).det ≠ 0
    rw [← RingHom.map_det, hg, map_one]; exact one_ne_zero
  have hV : Z.red U = V := (Z.reduce_filtration_level_component z n).symm
  have key (e : ℕ) : subspaceRank (J ⊓ U) ≤ subspaceRank J + subspaceRank (Jr ⊓ V) - subspaceRank (A e) := by
    let t := trunc O d e * homogeneousSubstitutionMatrix g.adjugate e
    let L := 𝔟.b e
    let X := L.map (toF t)
    have hX : X ≤ J := by
      change L.map (t.map (algebraMap O 𝔽)) ≤ _
      rw [← map_jet_eq_map_trunc_mul_adjugate (algebraMap O 𝔽) hg]
      exact (GradedMatrixCalculus.jet_extract_map_eq_trunc_comap hg' d _).trans_le (le_iSup_of_le e le_rfl)
    have hA : A e ≤ Jr := (le_iSup A e).trans (Z.reduced_jet_le_generated_jet h x d)
    have hr := rank_inf_pullback_eq (toF t) L U
    have hs := rank_inf_pullback_eq (t.map ι) (Z.red L) V
    have hs' : (Z.red L).map (t.map ι) = A e := by
      rw [← map_jet_eq_map_trunc_mul_adjugate ι hg, hgx]
      rfl
    rw [hs', Z.reduction_preserves_rank] at hs
    have hm := subspace_rank_mono (le_inf (Z.red.monotone (inf_le_left (a := L)))
      ((Z.red.monotone inf_le_right).trans (Z.red_inf_comap_le t U)))
    rw [Z.reduction_preserves_rank, hV] at hm
    have hmod := ContinuousValuedLattice.val_inf_increment_le U hX
    simp only [lattice_val_eq_subspace_rank, inf_comm U] at hmod
    linarith only [hr, hs, hm, hmod, subspace_rank_mono (inf_le_inf_right V hA)]
  have hk := ge_of_tendsto' ((Z.tendsto_rank_reduced_jet_images 𝔟 x d).const_sub _) key
  have ho := Z.scalar_extension_order_monotone h x hq
  unfold scalarExtensionOrderHom at ho ⊢
  have hr := 𝔟.rank_jet_fiber hg' d
  change subspaceRank J = _ at hr
  simp only [SaturatedGradedFamily.finiteJetPairing, (Z.reduce_divisor_rank_degree_le h).2.1]
  change subspaceRank (J ⊓ U) - n * 𝔟.endomorphismRank ≤ subspaceRank (Jr ⊓ V) - n * 𝔟.endomorphismRank + _
  linarith only [hk, ho, hr]

private theorem integrable_centered_jet_pairing {K : Type} [Field K] {N : RankedSubspaceSystem.{0} K}
    (c : FiniteGradedFamilyFiltration N) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {z : N.F} {n} (hz : IsBoundedIntegralFiltration z n) :
    MeasureTheory.Integrable fun a ↦ (c.step a).finiteJetPairing g z n - if a < 0 then z.slopeMoment else 0 :=
  PolynomialBundleEstimates.integrable_step_sub_strict_baseline c (·.finiteJetPairing g z n)
    (by rw [PolynomialBundleEstimates.const_bundle_cutoff_pairing_eq hg hz, FiltrationDegreeTheory.pairing_unit_step_bot_eq_zero])
    (by rw [PolynomialBundleEstimates.const_bundle_cutoff_pairing_eq hg hz, ValuedFiltration.pairing_unit_step_top_eq_moment])

/-- Reduction bounds the truncated divisor filtration pairing by its residue field counterpart plus the integrated reduction order. -/
theorem truncated_filtration_pairing_le_red c {g} (hg : g.det = 1)
    {x} (hgx : g.map ι = projectiveChartMatrix x) {z : M.F} {n} (hz : IsBoundedIntegralFiltration z n) {q}
    (hq : 2 * n ≤ q) :
    c.finiteJetPairing (toF g) z n ≤ (Z.reduceDivisorFiltration c).finiteJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) n + Z.integratedReductionOrder c x q := by
  open PolynomialBundleEstimates in
  have hd : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
    change ((algebraMap O 𝔽).mapMatrix g).det ≠ 0
    rw [← RingHom.map_det, hg, map_one]; exact one_ne_zero
  have hdx : (projectiveChartMatrix x).det ≠ 0 := by simp [projective_chart_det_eq_one]
  have hF := integrable_centered_jet_pairing c hd hz
  have hG := integrable_centered_jet_pairing (Z.reduceDivisorFiltration c) hdx (Z.reduce_preserves_finite_level hz)
  have hO := Z.integrable_scalar_extension_order c x q
  have hm := (Z.reduceFiltration_mean_eq z).1
  refine (MeasureTheory.integral_mono hF (hG.add hO) fun a ↦ ?_).trans_eq (MeasureTheory.integral_add hG hO)
  have hs := Z.truncated_divisor_pairing_le_red (c.deg a) hg hgx hz hq
  have hst : (Z.reduceDivisorFiltration c).step a = Z.reduceGradedDivisor (c.step a) := rfl
  grind [Pi.add_apply]


open OnePoint in
/-- The infinity pairing minus degree plus the summed finite reduction orders is bounded above by every nonzero reduced divisor evaluation pairing. -/
theorem infty_divisor_pairing_sub_deg_le {𝔟} (h : 𝔟.HasBoundedDegreeDefect) {y : M.F} {n} (hy : IsBoundedIntegralFiltration y n) V
    (hV : infty ∉ V) q {p} (hp : p ≠ 0) :
    𝔟.finiteJetPairing (projectiveChartMatrix infty) y n - 𝔟.degreeDefect + ∑ x ∈ V, Z.scalarExtensionOrderHom 𝔟 x q ≤
      conePairing (ValuedFiltration.unitStep ((Z.reduceGradedDivisor 𝔟).evaluationFiber p)) (Z.reduceFiltration y) := by
  classical
  let g : Matrix (Fin 2) (Fin 2) O := !![0, 1; -1, 0]
  have hg (K : Type) [Field K] (φ : O →+* K) : g.map φ = projectiveChartMatrix infty := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g, projectiveChartMatrix]
  let q' := max q (2 * n)
  have hG := Z.truncated_divisor_pairing_le_red h (g := g) (by simp [g]) (hg _ ι) hy (le_max_right q (2 * n))
  change 𝔟.finiteJetPairing (g.map (algebraMap O 𝔽)) y n ≤ _ at hG
  rw [hg] at hG
  have hO := Finset.sum_le_sum fun x (_ : x ∈ V) ↦ Z.scalar_extension_order_monotone h x (le_max_left q (2 * n))
  have hB := Z.cube_weight_sum_le_presentation h (insert infty V) q'
  rw [Finset.sum_insert hV] at hB
  let D : DivisorFiltrationData R 1 :=
    ⟨fun _ ↦ projectiveChartMatrix infty, fun _ ↦ by simp [projective_chart_det_eq_one],
      fun v w ↦ absurd (Subsingleton.elim v w), fun _ ↦ Z.reduceFiltration y, fun _ ↦ n,
      fun _ ↦ Z.reduce_preserves_finite_level hy⟩
  have hD := D.bundle_pairing_le_const_fiber_pairing (Z.reduce_divisor_rank_degree_le h).1 hp
  rw [generated_fiber_one_eq_input D p hp] at hD
  simp only [DivisorFiltrationData.familyDivisorDegree, D, Fin.sum_univ_one] at hD
  linarith

open PolynomialBundleEstimates MeasureTheory OnePoint in
/-- The infinity filtration pairing minus degree plus the summed finite reduction orders is bounded above by the reduced evaluation pairing. -/
theorem infty_filtration_pairing_sub_deg_le c {y : M.F} {n} (hy : IsBoundedIntegralFiltration y n) V
    (hV : infty ∉ V) q {p} (hp : p ≠ 0) :
    c.finiteJetPairing (projectiveChartMatrix infty) y n - c.degreeDefect + ∑ x ∈ V, Z.integratedReductionOrder c x q ≤ conePairing (Z.reduceFiltration y) (Z.reducedDivisorEval c p) := by
  have hg : (projectiveChartMatrix (infty : OnePoint 𝔽)).det ≠ 0 := by simp [projective_chart_det_eq_one]
  have hF := integrable_centered_jet_pairing c hg hy
  have hD := FractionalDegreeApproximation.integrable_finite_filtration_degree c
  have hO := fun x (_ : x ∈ V) ↦ Z.integrable_scalar_extension_order c x q
  obtain ⟨hG, hip⟩ := pairing_eq_integral_centered_step (Z.reducedDivisorEval c p) (Z.reduceFiltration y)
  have hm := (Z.reduceFiltration_mean_eq y).1
  rw [cone_pairing_comm, hip]
  refine Eq.trans_le ?_ (integral_mono ((hF.sub hD).add (integrable_finsetSum V hO)) hG fun a ↦ ?_)
  · simp only [integral_add' (hF.sub hD) (integrable_finsetSum V hO),
      integral_sub' hF hD, integral_finsetSum V hO, FiniteGradedFamilyFiltration.finiteJetPairing,
      FiniteGradedFamilyFiltration.degreeDefect, integratedReductionOrder]
  have h := Z.infty_divisor_pairing_sub_deg_le (c.deg a) hy V hV q hp
  have hs : (Z.reducedDivisorEval c p).step a = (Z.reduceGradedDivisor (c.step a)).evaluationFiber p := rfl
  simp only [Pi.add_apply, Pi.sub_apply, hs, hm]
  split_ifs <;> linarith

theorem reduced_eval_distribution_eq (c : FiniteGradedFamilyFiltration M) {p} (hp : p ≠ 0) {p'} (hp' : p' ≠ 0) :
    (Z.reducedDivisorEval c p).slopeMeasure = (c.evaluationFiber p').slopeMeasure := by
  refine ValuedFiltration.law_eq_of_tendsto_step_rank_eq (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a ↦ ?_
  change val ((Z.reduceGradedDivisor (c.step a)).evaluationFiber p) = val ((c.step a).evaluationFiber p')
  simp only [RankedSubspaceSystem.lattice_val_eq_subspace_rank, SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hp, SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hp']
  exact (Z.reduce_divisor_rank_degree_le (c.deg a)).2.1

end SubspaceReduction

open Real in
theorem projective_real_coordinates_ne_zero {K : Type} [Field K] (s : OnePoint K) : toRealCoordinates s ≠ 0 := projective_coordinates_ne_zero s

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

open SaturatedGradedFamily in
theorem rank_inf_const_le_reduced_eval {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) U {p} (hp : p ≠ 0) :
    (𝔟.meet_closed (const U)).endomorphismRank ≤ RankedSubspaceSystem.subspaceRank (M := R) ((Z.reduceGradedDivisor 𝔟).evaluationFiber p ⊓ Z.red U) := by
  obtain ⟨-, hrk, -, -⟩ := Z.reduce_divisor_rank_degree_le (h.meet_closed (const_family_bounded_zero_defect U).1)
  rw [← hrk, ← rank_evaluation_fiber_eq_asymptotic _ hp]
  exact RankedSubspaceSystem.subspace_rank_mono <| le_inf (evaluation_fiber_mono (Z.reduce_graded_divisor_mono (bundle_inf_le_left _ _)) p) ((evaluation_fiber_mono (by
    rw [← Z.reduce_graded_divisor_const]
    exact Z.reduce_graded_divisor_mono (bundle_inf_le_right _ _)) p).trans (evaluation_fiber_const _ p).le)

open Set in
/-- The reduced divisor evaluation controls the pairing with a test filtration whose steps satisfy the stated rank comparisons. -/
theorem divisor_step_pairing_le_reduced_eval {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect)
    {p} (hp : p ≠ 0) {y : M.F} (hy : (range y.step).Finite) :
    let d := FiniteGradedFamilyFiltration.constBundleFiltration y hy
    d.windowLogLinearForm (fun u ↦ (𝔟.meet_closed u).endomorphismRank) ≤
      d.windowLogLinearForm (fun u ↦ val ((Z.reduceGradedDivisor 𝔟).evaluationFiber p ⊓
        (Z.reduceGradedDivisor u).evaluationFiber p)) := by
  open SaturatedGradedFamily RankedSubspaceSystem in
  refine (FiniteGradedFamilyFiltration.constBundleFiltration y hy).bundle_step_integral_mono ?_ ?_ ?_ fun a ↦ ?_
  · simp [bundle_inf_eq_right_of_le (const_bot_le_bundle _), const_bot_bundle_rank]
  · simp [Z.reduce_graded_divisor_const, Z.red_bot_eq_bot, evaluation_fiber_const, NormalizedCompleteValuedLattice.val_bot]
  · simp [bundle_inf_eq_left_of_le (bundle_le_const_top _), Z.reduce_graded_divisor_const, Z.red_top_eq_top,
      evaluation_fiber_const, lattice_val_eq_subspace_rank, rank_evaluation_fiber_eq_asymptotic _ hp,
      (Z.reduce_divisor_rank_degree_le h).2.1]
  · change (𝔟.meet_closed (const (y.step a))).endomorphismRank ≤ _
    have ha := Z.rank_inf_const_le_reduced_eval h (y.step a) hp
    simpa [lattice_val_eq_subspace_rank, FiniteGradedFamilyFiltration.constBundleFiltration,
      Z.reduce_graded_divisor_const, evaluation_fiber_const] using ha

open SaturatedGradedFamily in
/-- For finite step range, the sum of node pairings is bounded by the reduced divisor evaluation paired with the reduced test filtration. -/
theorem sum_pairing_le_red_eval_of_finite {k : ℕ} (D : DivisorFiltrationData M k) {p : primeFieldAlgClosure P × primeFieldAlgClosure P} (hp : p ≠ 0) {y : M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, conePairing (D.z v) y ≤ conePairing (Z.reducedDivisorEval D.divisorFiltration p) (Z.reduceFiltration y) := by
  let c := D.divisorFiltration
  let d := FiniteGradedFamilyFiltration.constBundleFiltration y hy
  have h : ∑ v, conePairing (D.z v) y ≤ c.integratedMeetPairing d :=
    ge_of_tendsto' (c.tendsto_fiber_pairing_cofinite d) fun s ↦ by
      rw [FiniteGradedFamilyFiltration.fiber_const_bundle_filtration]
      exact sum_pairing_le_pairing D _ (projective_coordinates_ne_zero s) y
  refine h.trans ?_
  let F (u : SaturatedGradedFamily M) := (Z.reduceGradedDivisor u).evaluationFiber p
  have hF S : F (const S) = Z.red S := by
    simp [F, Z.reduce_graded_divisor_const, evaluation_fiber_const]
  have hm a : (Z.reduceFiltration y).step a = ((Z.reduceDivisorFiltration d).step a).evaluationFiber p :=
    (Z.reduceFiltration_step_eq _ _).trans (hF (y.step a)).symm
  have mapint (x : FiniteGradedFamilyFiltration M) (f : SaturatedGradedFamily R → ℝ) :
      (Z.reduceDivisorFiltration x).windowLogLinearForm f = x.windowLogLinearForm (f ∘ Z.reduceGradedDivisor) := by
    unfold FiniteGradedFamilyFiltration.windowLogLinearForm
    change (∫ a, f (Z.reduceGradedDivisor (x.step a)) - if a ≤ 0 then f (const ⊤) else 0) = _
    simp only [Function.comp_apply, Z.reduce_graded_divisor_const, Z.red_top_eq_top]
  rw [(is_rank_scaled_fiber_map hp).mapped_pairing_eq_double_integral
    (c := Z.reduceDivisorFiltration c) (c' := Z.reduceDivisorFiltration d) (fun _ ↦ rfl) hm]
  simp only [mapint]
  unfold FiniteGradedFamilyFiltration.integratedMeetPairing
  change _ ≤ c.windowLogLinearForm fun b ↦ d.windowLogLinearForm fun u ↦ val (F b ⊓ F u)
  refine c.bundle_step_integral_mono ?_ ?_ ?_ fun a ↦ Z.divisor_step_pairing_le_reduced_eval (c.deg a) hp hy
  · exact d.bundle_step_integral_eq_zero fun u ↦ by simp [bundle_inf_eq_left_of_le (const_bot_le_bundle u), const_bot_bundle_rank]
  · exact d.bundle_step_integral_eq_zero fun u ↦ by simp [hF, Z.reduction_bot_eq_bot, NormalizedCompleteValuedLattice.val_bot]
  · apply d.bundle_step_integral_congr
    intro a
    rw [bundle_inf_eq_right_of_le (bundle_le_const_top _), hF, Z.red_top_eq_top, top_inf_eq]
    dsimp only [F]
    rw [RankedSubspaceSystem.lattice_val_eq_subspace_rank, rank_evaluation_fiber_eq_asymptotic _ hp,
      (Z.reduce_divisor_rank_degree_le (d.deg a)).2.1]

/-- The sum of node pairings is bounded by the pairing of the reduced divisor evaluation with the reduced test filtration. -/
theorem sum_pairing_le_reduced_divisor_eval {k : ℕ} (D : DivisorFiltrationData M k) {p} (hp : p ≠ 0) y :
    ∑ v, conePairing (D.z v) y ≤ conePairing (Z.reducedDivisorEval D.divisorFiltration p) (Z.reduceFiltration y) := by
  refine ValuedFiltration.finite_range_valued_filtrations_dense.induction
    (fun _ ↦ Z.sum_pairing_le_red_eval_of_finite D hp) (isClosed_le ?_ ?_) y
  · exact continuous_finsetSum _ fun v _ ↦ continuous_cone_pairing.comp₂ continuous_const continuous_id
  · exact continuous_cone_pairing.comp₂ continuous_const (LipschitzWith.mk_one Z.dist_reduce_filtration_le).continuous

end SubspaceReduction

open scoped NNReal
open Shukta MetricCone PolynomialFiltrations

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)


open Finset in
/-- A nonnegative finite family whose sum is bounded by each entry times a deficient cardinality factor has total bounded by the slack divided by the margin. -/
theorem sum_le_of_pointwise_ratio_margin {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {κ o θ} (hθ : 0 < θ) (hκ : κ ≤ (Fintype.card V : ℝ) * (1 - θ))
    (hNormOrOrbitWitness : ∀ v', ∑ v, f v ≤ κ * f v' + o) v : f v ≤ (1 + 1 / θ) * max o 0 := by
  obtain ⟨w, -, hw⟩ := exists_min_image univ f univ_nonempty
  have h1 := card_nsmul_le_sum _ f _ hw
  simp at h1
  have h2 := mul_le_mul_of_nonneg_right hκ (hf w)
  have h3 := hNormOrOrbitWitness w
  have h4 := (le_div_iff₀ hθ).2 (show (Fintype.card V : ℝ) * f w * θ ≤ max o 0 by linarith [le_max_left o 0])
  linarith [le_max_left o 0, mul_nonneg hθ.le (mul_nonneg (Nat.cast_nonneg (Fintype.card V)) (hf w)), single_le_sum (fun i _ ↦ hf i) (mem_univ v), div_eq_mul_one_div (max o 0) θ]

open OnePoint in
/-- When the scale ratio lies below the cardinality by a positive relative margin, each integrated reduction order is bounded by the common error. -/
theorem reduction_order_le_of_ratio_gap {k : ℕ} (D : DivisorFiltrationData M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (hParameterAtMostOne : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O) (hu : Function.Injective fun v ↦ ι (u v))
    (hScaledWidthPowerLeLo : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ)) {T₀ oppositeAfterReduction F₁} (F₂ : V → M.F)
    (hT : Z.reduceFiltration T₀ ⊞₂ Z.reduceFiltration oppositeAfterReduction = 0) (hF : ∀ v, Z.reduceFiltration F₁ ⊞₂ Z.reduceFiltration (F₂ v) = Z.reduceFiltration T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : IsBoundedIntegralFiltration y n) (hx : ∀ v, IsBoundedIntegralFiltration (x v) n) {δ}
    (hApproximationIdentity : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r}
    (h₁ : α₁ ≤ D.divisorFiltration.finiteJetPairing (projectiveChartMatrix infty) y n - D.divisorFiltration.degreeDefect)
    (h₂ : ∀ v, α₂ ≤ D.divisorFiltration.finiteJetPairing (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, conePairing (D.z w) oppositeAfterReduction)
    (hr : radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ r) v :
    Z.integratedReductionOrder D.divisorFiltration (ι (u v) : OnePoint (primeFieldAlgClosure P)) q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  refine sum_le_of_pointwise_ratio_margin _ (fun w ↦ Z.integrated_reduction_order_nonneg _ (ι (u w)) q) hθ hScaledWidthPowerLeLo (fun v' ↦ ?_) v
  classical
  set κ : ℝ := (hi / lo : ℝ)
  have hl : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hκ := div_nonneg hi.coe_nonneg hl.le
  have hscale : κ * lo = hi := div_mul_cancel₀ _ hl.ne'
  let t := (ι (u v') : OnePoint (primeFieldAlgClosure P))
  let p := firstRowKernelVector (projectiveChartMatrix t)
  have hp : p ≠ 0 := by simp [p, t, firstRowKernelVector, projectiveChartMatrix]
  let H := Z.reducedDivisorEval D.divisorFiltration p
  have hR : radialNorm H ≤ r := by
    refine (le_of_eq ((pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1 ?_)).trans hr
    simp only [H, ValuedFiltration.radial_norm_sq_eq_slope_second_moment,
      Z.reduced_eval_distribution_eq D.divisorFiltration hp (by simp : ((0 : 𝔽), (1 : 𝔽)) ≠ 0)]
  have cmp (c : ℝ≥0) (a b : M.F) (h : dist a (c • b) ≤ δ) :
      conePairing H (Z.reduceFiltration a) - r * δ ≤ c * conePairing H (Z.reduceFiltration b) := by
    have hd : dist (Z.reduceFiltration a) (Z.reduceFiltration (c • b)) ≤ δ :=
      (Z.dist_reduce_filtration_le a (c • b)).trans h
    have h' := (MetricCone.cone_pairing_sub_le_norm_mul_dist H (Z.reduceFiltration a) (Z.reduceFiltration (c • b))).trans
      (mul_le_mul hR hd dist_nonneg ((radial_norm_nonneg H).trans hR))
    rw [Z.reduceFiltration_box_eq, cone_pairing_smul_right] at h'
    linarith
  have hI := Z.infty_filtration_pairing_sub_deg_le D.divisorFiltration hy _ (show infty ∉ Finset.univ.image fun v ↦ (ι (u v) : OnePoint (primeFieldAlgClosure P)) by simp) q hp
  rw [Finset.sum_image (fun a _ b _ hab ↦ hu (coe_injective hab)), cone_pairing_comm] at hI
  have hg : (!![(1 : O), -u v'; 0, 1]).map ι = projectiveChartMatrix t := map_integral_shear_eq_affine_chart ι _
  have hJ := Z.truncated_filtration_pairing_le_red D.divisorFiltration (by simp) hg (hx v') hq
  let d := Z.reduceDivisorFiltration D.divisorFiltration
  have hd : (projectiveChartMatrix t).det ≠ 0 := by simp [projective_chart_det_eq_one]
  have hJ' := d.slope_pairing_le_fiber_pairing hd (Z.reduceFiltration (x v'))
  rw [d.slope_pairing_eq_at_cutoff hd (Z.reduce_preserves_finite_level (hx v')), cone_pairing_comm] at hJ' 
  have hOpp := Z.sum_pairing_le_reduced_divisor_eval D hp oppositeAfterReduction
  have hz := pairing_sum_le_pairing_box H (Z.reduceFiltration T₀) (Z.reduceFiltration oppositeAfterReduction)
  rw [hT, cone_pairing_zero_right] at hz
  have hbox := pairing_sum_le_pairing_box H (Z.reduceFiltration F₁) (Z.reduceFiltration (F₂ v'))
  rw [hF v'] at hbox
  have hB : conePairing H (Z.reduceFiltration F₁) + conePairing H (Z.reduceFiltration (F₂ v')) ≤ b := by
    change _ ≤ conePairing H (Z.reduceFiltration oppositeAfterReduction) at hOpp
    linarith
  have hy' := cmp hi y F₁ hApproximationIdentity
  have hx' : α₂ - Z.integratedReductionOrder D.divisorFiltration t q - r * δ ≤ (lo : ℝ) * conePairing H (Z.reduceFiltration (F₂ v')) := by
    change _ ≤ conePairing H (Z.reduceFiltration (x v')) at hJ'
    linarith [cmp lo (x v') (F₂ v') (hxd v'), h₂ v']
  have hxs := mul_le_mul_of_nonneg_left hx' hκ
  rw [← mul_assoc, hscale] at hxs
  change _ ≤ conePairing H (Z.reduceFiltration y) at hI
  change _ ≤ κ * Z.integratedReductionOrder D.divisorFiltration t q + _
  nlinarith only [hI, h₁, hy', hxs, mul_le_mul_of_nonneg_left hB hi.coe_nonneg]

end SubspaceReduction

end ShuktaAnalysis.Field
open scoped ENNReal
namespace ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem local_matrix_image_comp (s : Matrix μ κ O) t (S : B.T.Sub ι) : B.ofComparison s (B.ofComparison t S) = B.ofComparison (s * t) S := by
  simp [ofComparison, subspace_map_map_eq_mul]

theorem local_image_pullback_gc (t : Matrix κ ι O) : GaloisConnection (B.ofComparison t) (B.localMatrixComap t) := by
  intro S S'
  simp [ofComparison]
  rw [← OrderIso.le_symm_apply]
  exact (galoisConnection_subspace_map_pullback t _ _).trans (OrderIso.symm_apply_le (B.iso ι))

theorem local_matrix_image_add_le_sup (t t' : Matrix κ ι O) (S : B.T.Sub ι) : B.ofComparison (t + t') S ≤ B.ofComparison t S ⊔ B.ofComparison t' S := by
  simp only [ofComparison, ← map_sup (B.iso κ)]
  exact (B.iso κ).monotone (FiniteJetPairings.matrix_map_add_le_sup ..)

end ShuktaAnalysis.Field.PrimeLocalScalarExtension
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

theorem local_order_le_mul_endomorphism_rank (𝔟 : SaturatedGradedFamily M) (s : O) {E : ℝ} (hE : 0 ≤ E) (e : ℕ) :
    let I := B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))
    let Y := B.ofComparison (homogeneousEvaluationMatrix (s, 1) e) (B.localSubspaceOrderHom (𝔟.b e))
    B.infimalLocalShearDefect 𝔟 s E + (B.T.rel Y (B.T.approx_tensor_pow E (B.T.o.pow Unit))).toReal ≤ E * 𝔟.endomorphismRank ∧
      B.T.rel I (Y ⊔ B.T.approx_tensor_pow E I) ≠ ⊤ ∧
      B.T.rel Y (B.T.approx_tensor_pow E (B.T.o.pow Unit)) ≠ ⊤ := by
  dsimp only
  set I := B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))
  set Y := B.ofComparison (homogeneousEvaluationMatrix (s, 1) e) (B.localSubspaceOrderHom (𝔟.b e))
  have hp := B.local_image_pure_and_rank_eq (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))
  have hr : B.T.endomorphismRank I = 𝔟.endomorphismRank := by
    rw [hp.2, 𝔟.rank_evaluation_fiber_eq_asymptotic (by simp)]
  have hY : Y ≤ I := (B.local_matrix_image_le _ _).trans (B.localSubspaceOrderHom.monotone (by
    rw [toF, homogeneous_evaluation_matrix_map, map_one]
    exact le_iSup_of_le e le_rfl))
  have hs := FiniteJetPairings.rel_truncation_add_rel_eq_rank_mul hp.1 hY hE
  rcases ENNReal.add_ne_top.1 (hs ▸ ENNReal.ofReal_ne_top) with ⟨h₁, h₂⟩
  have hn : 0 ≤ E * B.T.endomorphismRank I := mul_nonneg hE ENNReal.toReal_nonneg
  have h := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_ofReal hn, hr] at h
  refine ⟨h ▸ add_le_add_left ?_ _, h₁, h₂⟩
  exact ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; positivity⟩ e

open SaturatedGradedFamily in
theorem local_order_const_top (S : M.Sub Unit) (s : O) (E : ℝ) :
    B.infimalLocalShearDefect (const S) s E = 0 := by
  classical
  refine le_antisymm ((ciInf_le ⟨0, by rintro _ ⟨e, rfl⟩; positivity⟩ 1).trans (le_of_eq ?_))
    (Real.iInf_nonneg fun _ ↦ ENNReal.toReal_nonneg)
  rw [evaluation_fiber_const]
  let t := homogeneousEvaluationMatrix (s, 1) 1
  let r := reindexMatrix O (fun _ : Fin 1 ↦ ())
  have ht : t * r = 1 := by
    ext i j
    simp [t, r, reindexMatrix, homogeneousEvaluationMatrix, Matrix.mul_apply]
  have hr : S.map (toF r) ≤ (const S).b 1 := by
    rw [toF, reindex_matrix_map]
    intro f hf
    obtain ⟨y, hy, rfl⟩ := mem_map_reindex_matrix.1 hf
    exact (mem_coordinate_product_iff _ _).2 fun _ ↦ (show (fun _ : Unit ↦ y ()) = y by ext; rfl).symm ▸ hy
  have hle := (B.local_image_pullback_gc t).monotone_l ((B.local_matrix_image_le r S).trans (B.localSubspaceOrderHom.monotone hr))
  change B.ofComparison t (B.ofComparison r _) ≤ _ at hle
  rw [B.local_matrix_image_comp, ht] at hle
  have hS : B.localSubspaceOrderHom S ≤ B.ofComparison t (B.localSubspaceOrderHom ((const S).b 1)) := by
    simpa [ofComparison] using hle
  exact congrArg ENNReal.toReal (B.T.rel_eq_zero_of_le (le_sup_of_le_left hS))

end PrimeLocalScalarExtension

/-- Evaluates monomials at the arithmetic progression starting at the given center with step P. -/
def progressionEvalMatrix {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) : Matrix (Fin q) (Fin e) O :=
  fun i j ↦ (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ)

/-- Factors the progression evaluation matrix through an integral matrix with a controlled inverse denominator and a normalized factor congruent to the truncated translation matrix. -/
theorem exists_progression_eval_factorization {O : Type} [CommRing O] (P : ℕ) (hP : P.Prime) u {q} (hq : 1 ≤ q)
    e :
    ∃ (reducedVandermonde : Matrix (Fin q) (Fin e) O) (V L : Matrix (Fin q) (Fin q) ℤ),
      progressionEvalMatrix P u q e = toshiftedReference V * reducedVandermonde ∧ L * V = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • 1 ∧
      (∀ i j, (P : O) ∣ reducedVandermonde i j -
        (toshiftedReference (trunc ℤ q e) * homogeneousSubstitutionMatrix !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) ∧
      padicValNat P (P ^ (q - 1) * (q - 1).factorial) ≤ 2 * q := by
  obtain ⟨W, V, L, hV, hL, hW, hw⟩ := exists_arith_prog_vandermonde_factor P hP 0 hq e
  let g := homogeneousSubstitutionMatrix !![(1 : O), u; 0, 1] e
  let W' : Matrix (Fin q) (Fin e) O := toshiftedReference W
  let V' : Matrix (Fin q) (Fin q) O := toshiftedReference V
  let D : Matrix (Fin q) (Fin e) O := toshiftedReference (trunc ℤ q e)
  refine ⟨W' * g, V, L, ?_, hL, fun i j ↦ ?_, hw⟩
  · change _ = V' * (W' * g)
    have hM : V' * W' = toshiftedReference (arithProgVandermonde P 0 q e) := by
      change V.map (Int.castRingHom O) * W.map (Int.castRingHom O) = (arithProgVandermonde P 0 q e).map (Int.castRingHom O)
      rw [← Matrix.map_mul, ← hV]
    rw [← Matrix.mul_assoc, hM]
    ext i j
    have h := congrFun (congrFun (evaluation_matrix_mul_substitution (A := O)
      !![(1 : O), u; 0, 1] ((P : O) * (i : ℕ), 1) e) ()) j
    simpa [progressionEvalMatrix, arithProgVandermonde, homogeneousEvaluationMatrix, Matrix.mul_apply, g, add_comm] using h.symm
  · change (P : O) ∣ (W' * g) i j - (D * g) i j
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, ← sub_mul]
    refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
    have h := hW i k
    rw [show (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1 by decide,
      homogeneous_substitution_matrix_one, Matrix.mul_one] at h
    simpa only [W', D, Matrix.map_apply, map_sub, map_natCast] using
      map_dvd (Int.castRingHom O) h

end ShuktaAnalysis.Field
open scoped ENNReal
namespace ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem homogeneous_eval_mul {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : B.val (a * b) = B.val a + B.val b := by
  let S := B.T.o.pow Unit
  have hS : S ∈ B.T.C Unit := B.T.base_pow_mem_closed
  have hs (r : O) (hr : r ≠ 0) {Y : B.T.Sub Unit} (hY : Y ∈ B.T.C Unit) :
      B.ofComparison (r • (1 : Matrix Unit Unit O)) Y = _ := B.scalar r hr Y hY
  have h := hs (a * b) (mul_ne_zero ha hb) hS
  rw [show (a * b) • (1 : Matrix Unit Unit O) = (a • (1 : Matrix Unit Unit O)) * (b • 1) by
      rw [smul_mul_smul_comm, one_mul],
    ← B.local_matrix_image_comp, hs b hb hS, hs a ha (B.T.shift_mem_closed _ _ hS),
    SaturationCalculus.shift_shift_base_pow] at h
  have val (m : ℕ) : (B.T.rel S (B.T.approx_tensor_pow m S)).toReal = m := by
    dsimp only [S]
    rw [SaturationCalculus.rel_base_pow_shift_eq_ofReal m.cast_nonneg]
    simp
  have h' := congrArg (fun Y ↦ (B.T.rel S Y).toReal) h
  rw [← Nat.cast_add, val, val] at h'
  exact_mod_cast h'.symm

theorem binary_complement_index_sum : B.val 1 = 0 := by
  have h := B.homogeneous_eval_mul (one_ne_zero (α := O)) one_ne_zero
  simp only [one_mul] at h
  omega

theorem local_val_prime_pow {a : O} (ha : a ≠ 0) (n : ℕ) : B.val (a ^ n) = n * B.val a := by
  induction n with
  | zero => simpa using B.binary_complement_index_sum
  | succ n ih => rw [pow_succ, B.homogeneous_eval_mul (pow_ne_zero _ ha) ha, ih, Nat.succ_mul]

open Nat in
theorem local_val_nat_cast_eq_padic {n : ℕ} (hn : n ≠ 0) : B.val (n : O) = padicValNat P n := by
  letI := (algebraMap O 𝔽).charZero
  obtain ⟨e, m, hd, rfl⟩ := exists_eq_pow_mul_and_not_dvd hn P P.prop.ne_one
  have hm : m ≠ 0 := by simp_all
  have hz : B.val (m : O) = 0 := by
    have hm₁ {a : O} (ha : a ≠ 0) : a ∈ 𝔓 ↔ 1 ≤ B.val a := by
      simpa using B.mem_prime_pow_iff_le_valuation a ha 1
    by_contra h0
    obtain ⟨u, v, hu⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd P.prop).2 hd).symm
    have h := congrArg (Int.cast : ℤ → O) hu
    push_cast at h
    have h1 : (1 : O) ∈ 𝔓 := h ▸ 𝔓.add_mem
      (𝔓.mul_mem_left _ ((hm₁ (Nat.cast_ne_zero.2 hm)).2 (by omega)))
      (𝔓.mul_mem_left _ ((hm₁ (Nat.cast_ne_zero.2 P.prop.ne_zero)).2 B.valuation_rational_prime_eq_one.ge))
    simpa [B.binary_complement_index_sum] using (hm₁ one_ne_zero).1 h1
  rw [cast_mul, cast_pow, B.homogeneous_eval_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr P.prop.ne_zero)) (Nat.cast_ne_zero.mpr hm),
    B.local_val_prime_pow (Nat.cast_ne_zero.mpr P.prop.ne_zero), B.valuation_rational_prime_eq_one, mul_one, hz, padicValNat.mul (pow_ne_zero _ P.prop.ne_zero) hm,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hd]

theorem local_val_int_cast_eq_padic {q : ℤ} (hq : q ≠ 0) : B.val (q : O) = padicValInt P q := by
  letI := (algebraMap O 𝔽).charZero
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · rw [Int.cast_natCast, B.local_val_nat_cast_eq_padic (by simp_all)]
    simp
  · have hn : n ≠ 0 := by simp_all
    have h₁ : (-1 : O) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have h := B.homogeneous_eval_mul h₁ h₁
    simp [B.binary_complement_index_sum] at h
    rw [Int.cast_neg, Int.cast_natCast, neg_eq_neg_one_mul, B.homogeneous_eval_mul h₁ (Nat.cast_ne_zero.2 hn),
      show B.val (-1 : O) = 0 by omega, zero_add, B.local_val_nat_cast_eq_padic hn]
    simp [padicValInt]

theorem has_prime_shift_action : B.T.IsPadicScalingAt P := by
  letI := (algebraMap O 𝔽).charZero
  intro ι _ _ S hS q hq
  have h := B.scalar ((q : ℤ) : O) (Int.cast_ne_zero.mpr hq) S hS
  have ht : ((q : ℤ) : O) • (1 : Matrix ι ι O) = toshiftedReference (q • (1 : Matrix ι ι ℤ)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    simp
  rw [ht, B.iso_map, OrderIso.apply_symm_apply, B.local_val_int_cast_eq_padic hq] at h
  simp_all

end ShuktaAnalysis.Field.PrimeLocalScalarExtension

namespace ShuktaAnalysis.Field.SubspaceReduction
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}

end ShuktaAnalysis.Field.SubspaceReduction
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

theorem map_congruent_matrix_eq_residue_jet {O : Type} [CommRing O] {P : Nat.Primes} {ι : O →+* primeFieldAlgClosure P} u {q e : ℕ} {reducedVandermonde : Matrix (Fin q) (Fin e) O}
    (hNormalizedMatrixCongruence : ∀ i j, ((P : ℕ) : O) ∣ reducedVandermonde i j -
      (toshiftedReference (trunc ℤ q e) * homogeneousSubstitutionMatrix !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) :
    reducedVandermonde.map ι = jetExtractionMatrix (projectiveChartMatrix ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))) q e := by
  rw [← map_integral_shear_eq_affine_chart ι u, map_jet_eq_map_trunc_mul_adjugate ι (by simp) q e]
  have ht : (toshiftedReference (trunc ℤ q e) : Matrix (Fin q) (Fin e) O) = trunc O q e := by
    ext
    simp [trunc]
  rw [show (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).adjugate = !![(1 : O), u; 0, 1] by simp, ← ht]
  ext i j
  obtain ⟨c, hc⟩ := hNormalizedMatrixCongruence i j
  have h := congrArg ι hc
  rw [map_sub, map_mul, show ι ((P : ℕ) : O) = 0 by simp, zero_mul] at h
  exact sub_eq_zero.mp h

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

open ClosedSubspaceSystem in
/-- The progression order sum is bounded by the full rank budget minus the reduced jet rank weighted by depth after the valuation loss. -/
theorem sum_progression_orders_le_rank_defect {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)} (Z : SubspaceReduction B ι R) (𝔟 : SaturatedGradedFamily M)
    (u : O) {q} (hq : 1 ≤ q) (E e : ℕ)
    (hTransferTagWidthFits : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, B.infimalLocalShearDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      q * E * 𝔟.endomorphismRank - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        RankedSubspaceSystem.subspaceRank (M := R) ((Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))) q e)) := by
  classical
  obtain ⟨W, V, L, hV, hL, hW, -⟩ := exists_progression_eval_factorization (P : ℕ) P.2 u hq e
  let d := (P : ℕ) ^ (q - 1) * (q - 1).factorial
  let w := padicValNat (P : ℕ) d
  set t : ℝ := E - w
  have ht : 1 ≤ t := by dsimp [t]; linarith
  set S := B.localSubspaceOrderHom (𝔟.b e)
  set X := B.ofComparison W S
  let A (i : Fin q) := B.ofComparison (homogeneousEvaluationMatrix (u + (P : ℕ) * (i : ℕ), 1) e) S
  let U := B.T.approx_tensor_pow (E : ℝ) (B.T.o.pow Unit)
  let Uq := B.T.approx_tensor_pow (E : ℝ) (B.T.o.pow (Fin q))
  let C := B.T.approx_tensor_pow t (B.T.o.pow (Fin q))
  have hS := (B.local_image_pure_and_rank_eq (𝔟.b e)).1
  have hX := B.iso_matrix_image_mem_closed W S hS.1
  have hB : ∀ (κ : Type) [Fintype κ], B.T.o.pow κ ∈ B.T.C κ := fun _ _ ↦ B.T.base_pow_mem_closed
  have hrow (i : Fin q) : B.T.rel (A i) U =
      B.T.rel X (U.pullbackTensorValuation (reindexMatrix ℤ (fun _ : Unit ↦ i) * V)) := by
    dsimp only [A]
    rw [← RelativeRankSubspaceSystem.rel_matrix_map_eq_comap B.T.toRelativeRankSubspaceSystem, ← B.local_matrix_image_int_cast, B.local_matrix_image_comp]
    congr 2
    rw [ScalarRestrictionCalculus.selector_mul_eq_row_reindex]
    ext k j
    simp only [homogeneousEvaluationMatrix, one_pow, mul_one]
    exact congrFun (congrFun hV i) j
  have hU : U.pow (Fin q) = Uq := by
    simpa only [U, Uq, subspace_pow_unit_eq] using (shift_pow_closed (T := B.T) (ι := Fin q) (E : ℝ)
      (by simpa only [subspace_pow_unit_eq] using hB Unit)).symm
  let Y := X ⊓ Uq.pullbackTensorValuation V
  have hY := B.T.inf_comap_mem_closed V X hX Uq (B.T.shift_mem_closed _ _ (hB _))
  have hYC : Y ≤ C := by
    have hVY : Y.map V ≤ Uq := subspace_map_le_iff_le_pullback.2 inf_le_right
    have hh : L * V = (d : ℤ) • 1 := by simpa [d] using hL
    have h := B.has_prime_shift_action Y hY (d : ℤ) (by dsimp [d]; exact_mod_cast Nat.mul_ne_zero (pow_ne_zero _ P.2.ne_zero) (Nat.factorial_ne_zero _))
    rw [padicValInt.of_nat] at h
    change _ = B.T.approx_tensor_pow (w : ℝ) Y at h
    have hC : B.T.approx_tensor_pow (w : ℝ) C = Uq := by
      dsimp only [C, Uq]
      rw [← shift_add_closed (T := B.T) _ _ (hB _)]
      congr 1
      dsimp [t]
      ring
    apply (B.T.shift_le_shift_iff_closed (w : ℝ) hY (B.T.shift_mem_closed _ _ (hB _))).1
    rw [hC, ← h, ← hh, ← subspace_map_map_eq_mul]
    exact (subspace_map_mono L hVY).trans (ClosedSystemBasic.map_shift_base_pow_le _ _)
  have hrel : B.T.rel X C ≤ ∑ i, B.T.rel (A i) U := by
    calc
      _ ≤ B.T.rel X (Uq.pullbackTensorValuation V) := by
        rw [← B.T.rel_eq_rel_inf_right X (Uq.pullbackTensorValuation V)]
        exact RelativeRankSubspaceSystem.rel_le_rel_of_right_ge B.T.toRelativeRankSubspaceSystem X hYC
      _ ≤ _ := by
        simp_rw [hrow]
        let T := B.T
        let R : Shukta.TensorValuations.GaussianLatticeCalculus.LatticeRelativeRank (T.Sub (Fin q)) :=
          ⟨T.rel, T.rel_eq_zero_of_le, T.rel_eq_rel_inf_right,
            RelativeRankTheory.rel_sup_right_eq T.toRelativeRankSubspaceSystem, T.rel_add, T.strict⟩
        let F : InfTopHom (T.Sub (Fin q)) (T.Sub (Fin q)) :=
          ⟨⟨_, subspace_pullback_inf V⟩, subspace_pullback_top V⟩
        rw [← hU, subspace_pow_eq_inf_pullbacks]
        change R.rel X (F (Finset.univ.inf _)) ≤ _
        rw [map_finset_inf]
        simp_rw [← subspace_pullback_pullback_eq_mul]
        exact R.rel_finset_inf_le_sum Finset.univ X _
  have hX₀ : X ≤ B.T.o.pow (Fin q) :=
    ((B.local_image_pullback_gc W).monotone_l hS.2.1).trans (B.iso_matrix_image_base_pow_le W)
  let f := B.T.local_scalar_map_eq_valuation_shift X
  have htf : t * f 1 ≤ f t := by
    have ht' := zero_lt_one.trans_le ht
    have h := LocalRankComparison.monotoneOn_local_shift_div hX hX₀
      (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one) ht' ht
    change f 1 / 1 ≤ f t / t at h
    rw [div_one, le_div_iff₀ ht'] at h
    simpa only [mul_comm] using h
  have hpoint (i : Fin q) := B.local_order_le_mul_endomorphism_rank 𝔟 (u + (P : ℕ) * (i : ℕ)) E.cast_nonneg e
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hpoint i).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hm (i : Fin q) (_ : i ∈ Finset.univ) : B.T.rel (A i) U ≠ ⊤ := (hpoint i).2.2
  have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hm) hrel
  rw [ENNReal.toReal_sum hm] at h
  change f t ≤ _ at h
  have hr : RankedSubspaceSystem.subspaceRank ((Z.reducedGradedSteps 𝔟 e).map (W.map ι)) = f 1 :=
    Z.reduced_matrix_rank_eq_local_rank W (𝔟.b e)
  rw [← map_congruent_matrix_eq_residue_jet u hW, hr]
  linarith

open Finset in
/-- The sum of local orders along a prime progression is at most the integrated scale factor times the truncated reduction order plus a quadratic rank error. -/
theorem sum_progression_orders_le_jet_bound {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)} (Z : SubspaceReduction B ι R) {𝔟}
    (h : 𝔟.HasBoundedDegreeDefect) u {q} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, B.infimalLocalShearDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      2 * q ^ 2 * 𝔟.endomorphismRank + E * Z.scalarExtensionOrderHom 𝔟 ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q := by
  open RankedSubspaceSystem in
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := exists_progression_eval_factorization (P : ℕ) P.2 u hq 0
  let w := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)
  let x : OnePoint (primeFieldAlgClosure P) := ι u
  let r := 𝔟.endomorphismRank
  let j := subspaceRank (Z.reducedJetSubspace 𝔟 x q)
  have hj := sub_nonneg.mp (Z.scalar_extension_order_nonneg h x q)
  have hj₀ : 0 ≤ j := subspace_rank_nonneg _
  have hW : (w : ℝ) * j ≤ (2 * q) * (q * r) :=
    mul_le_mul (by exact_mod_cast hw) hj hj₀ (by positivity)
  change _ ≤ 2 * q ^ 2 * r + E * (q * r - j)
  by_cases hE : w < E
  · have hle := ge_of_tendsto' (((Z.tendsto_rank_reduced_jet_images 𝔟 x q).const_mul ((E : ℝ) - w)).const_sub (q * E * r))
      (fun e ↦ B.sum_progression_orders_le_rank_defect Z 𝔟 u hq E e (by exact_mod_cast hE))
    change _ ≤ (q : ℝ) * E * r - (E - w) * j at hle
    linarith
  · have h := sum_le_sum fun (i : Fin q) (_ : i ∈ univ) ↦
      (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans
        (B.local_order_le_mul_endomorphism_rank 𝔟 (u + (P : ℕ) * (i : ℕ)) E.cast_nonneg 0).1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith only [h, hW, mul_le_mul_of_nonneg_right (show (E : ℝ) ≤ w by exact_mod_cast le_of_not_gt hE) hj₀]

end PrimeLocalScalarExtension
open scoped NNReal
open Shukta MetricCone PolynomialFiltrations

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}

end ShuktaAnalysis.Field
end
noncomputable section
namespace ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Matrix in
/-- For congruent matrices, the local image of a bounded closed subspace is contained in the other image joined with the valuation shifted base. -/
theorem local_image_le_of_matrix_congruence {c : O} (hc : c ≠ 0) {t t' : Matrix κ ι O} (h : ∀ k i, c ∣ t k i - t' k i)
    {Y : B.T.Sub ι} (hY : Y ∈ B.T.C ι) (hLocalTargetLeBase : Y ≤ B.T.o.pow ι) :
    B.ofComparison t Y ≤ B.ofComparison t' Y ⊔ B.T.approx_tensor_pow (B.val c) (B.T.o.pow κ) := by
  classical
  choose r hr using h
  have ht : t = t' + (c • (1 : Matrix κ κ O)) * of r := by
    ext
    simp
    grind
  have hC := B.iso_matrix_image_mem_closed (of r) Y hY
  have hle := ((B.local_image_pullback_gc (of r)).monotone_l hLocalTargetLeBase).trans (B.iso_matrix_image_base_pow_le (of r))
  rw [ht]
  refine (B.local_matrix_image_add_le_sup _ _ Y).trans (sup_le_sup_left ?_ _)
  rw [← B.local_matrix_image_comp]
  exact (B.scalar c hc _ hC).trans_le ((B.T.shift_le_shift_iff_closed _ hC ClosedSubspaceSystem.base_pow_mem_closed).2 hle)

end ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Polynomial
namespace ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Shukta PolynomialFiltrations
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
/-- Returns the one row matrix extracting the specified coordinate. -/
def coordinateRow {R : Type} [CommRing R] {J : Type} (j : J) : Matrix Unit J R :=
  reindexMatrix R (fun _ ↦ j)

private theorem pow_dvd_sub_trunc_sum {A : Type} [CommRing A] (a : A) (n m : ℕ) :
    a ^ n ∣ a ^ m - ∑ r : Fin n, if (r : ℕ) = m then a ^ (r : ℕ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r = m then a ^ r else 0), Finset.sum_ite_eq']
  split <;> simp_all [pow_dvd_pow]

end ShuktaAnalysis.Field.PrimeLocalScalarExtension
open scoped ENNReal NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations Polynomial

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

open ENNReal in
/-- A valuation weighted truncated pairing, corrected by the mean and local order, bounds the local pairing from below at a congruent point. -/
theorem local_eval_pairing_ge_order_defect (𝔟 : SaturatedGradedFamily M) {s u : O} (hThirdDirectionNe : s ≠ u) (hP : s - u ∈ 𝔓)
    {z : M.F} {R : ℕ} (hz : IsBoundedIntegralFiltration z R) :
    (B.val (s - u) : ℝ) * (𝔟.finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R - z.slopeMoment * 𝔟.endomorphismRank - B.infimalLocalShearDefect 𝔟 s (2 * R)) ≤
      B.T.latticeDegree (B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))) (B.toPlaceEmbedding.centeredFiltrationLift ((B.val (s - u) : ℝ≥0) • z)).pt.1 := by
  classical
  set T := B.T
  let n := 2 * R
  let w := B.val (s - u)
  let θ : ℝ≥0 := w
  let G := toF (𝔽 := 𝔽) (upperUnipotentShearMatrix u)
  have hsu := sub_ne_zero.2 hThirdDirectionNe
  have hw : (0 : ℝ) < w := Nat.cast_pos.2 ((B.mem_prime_pow_iff_le_valuation _ hsu 1).1 (by simpa using hP))
  let I := B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))
  have hI := B.local_image_pure_and_rank_eq (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))
  have hrk : T.endomorphismRank I = 𝔟.endomorphismRank := hI.2.trans (𝔟.rank_evaluation_fiber_eq_asymptotic (by simp))
  have hg : G.det ≠ 0 := by simp [G, upperUnipotentShearMatrix, Matrix.det_fin_two]
  let H := 𝔟.jetFiber G n
  let U (i : ℕ) := z.step ((R : ℝ) - i)
  let N := T.approx_tensor_pow (R * (θ : ℝ)) (B.toPlaceEmbedding.filtrationLift (θ • z)).pt.1
  have hU : Monotone U := fun i j hij ↦ z.anti (by gcongr)
  have htop : U n = ⊤ := by simpa [U, n, two_mul] using hz.2.1
  have hN (i : ℕ) : T.approx_tensor_pow ((i * w : ℕ) : ℝ) (B.localSubspaceOrderHom (U i)) ≤ N := by
    push_cast
    have hR : IsBoundedGridFiltration z 1 R :=
      ⟨fun a ↦ by simpa using hz.1 a, hz.2.1, (integral_filtration_has_support hz).high⟩
    exact FiniteJetPairings.shift_local_step_le_tensor_point B.toPlaceEmbedding
      (hR.finite_range_of_finite_dependence one_pos) θ R i
  let Y := T.approx_tensor_pow ((n * w : ℕ) : ℝ) (T.o.pow Unit)
  have hY : Y ≤ N := by simpa only [htop, B.local_subspace_map_top] using hN n
  let X := B.ofComparison (homogeneousEvaluationMatrix (s - u, 1) n) (B.localSubspaceOrderHom H)
  let A (e : ℕ) := B.ofComparison (homogeneousEvaluationMatrix (s, 1) e) (B.localSubspaceOrderHom (𝔟.b e))
  let C (e : ℕ) := A e ⊔ T.approx_tensor_pow (2 * R) I
  have hshift : T.approx_tensor_pow ((w : ℝ) * (2 * R : ℝ)) I ≤ N := by
    exact (T.shift_le_shift_iff_closed _ hI.1.1 T.base_pow_mem_closed).2 hI.1.2.1 |>.trans
      (by simpa [Y, n, mul_comm, mul_left_comm] using hY)
  have hAC (e : ℕ) : A e ≤ X ⊔ Y := by
    let F := homogeneousSubstitutionMatrix (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O) e
    have hE : homogeneousEvaluationMatrix (s - u, 1) e * F = homogeneousEvaluationMatrix (s, 1) e := by
      simp [F, evaluation_matrix_mul_substitution]
    have hd : (upperUnipotentShearMatrix u).det = 1 := by simp [upperUnipotentShearMatrix]
    have hJ : jetExtractionMatrix G n e = toF (trunc O n e * F) := by
      change jetExtractionMatrix ((upperUnipotentShearMatrix u).map _) n e = _
      rw [map_jet_eq_map_trunc_mul_adjugate _ hd]
      simp [toF, F, upperUnipotentShearMatrix, Matrix.adjugate_fin_two]
    dsimp only [A]
    rw [← hE, ← B.local_matrix_image_comp]
    refine ((B.local_image_pullback_gc _).monotone_l (B.local_matrix_image_le F (𝔟.b e))).trans ?_
    let a := s - u
    let Γ := (𝔟.b e).map (toF F)
    have hdvd k i : a ^ n ∣ homogeneousEvaluationMatrix (a, 1) e k i - (homogeneousEvaluationMatrix (a, 1) n * trunc O n e) k i := by
      simpa [homogeneousEvaluationMatrix, trunc, Matrix.mul_apply, mul_ite] using
        pow_dvd_sub_trunc_sum a n i
    have hY := B.local_image_pure_and_rank_eq Γ
    have h1 := B.local_image_le_of_matrix_congruence (pow_ne_zero n hsu) hdvd hY.1.1 hY.1.2.1
    rw [B.local_val_prime_pow hsu n] at h1
    refine h1.trans (sup_le_sup_right ?_ _)
    rw [← B.local_matrix_image_comp]
    refine (B.local_image_pullback_gc _).monotone_l ((B.local_matrix_image_le _ Γ).trans (B.localSubspaceOrderHom.monotone ?_))
    have h' : (𝔟.b e).map (jetExtractionMatrix G n e) ≤ H :=
      (GradedMatrixCalculus.jet_extract_map_eq_trunc_comap hg n _).trans_le (le_iSup_of_le e le_rfl)
    rw [hJ] at h'
    change ((𝔟.b e).map (toF F)).map (toF (trunc O n e)) ≤ H
    rw [subspace_map_map_eq_mul, toF, toF, ← Matrix.map_mul]
    exact h' 
  have hC (e : ℕ) : T.rel I N ≤ (w : ENNReal) * T.rel I (C e) + T.rel X N := by
    have hA := B.iso_matrix_image_mem_closed (homogeneousEvaluationMatrix (s, 1) e) _ (B.local_image_pure_and_rank_eq (𝔟.b e)).1.1
    refine (RelativeRankSubspaceSystem.rel_triangle_bound _ _ _ _).trans (add_le_add
      (FiniteJetPairings.rel_shift_mul_nat_le_mul_rel (T := T) hI.1.1 hA (by positivity : (0 : ℝ) ≤ 2 * R) w) ?_)
    rw [← RelativeRankTheory.rel_sup_right_eq T.toRelativeRankSubspaceSystem X N]
    exact RelativeRankTheory.rel_le_rel_of_left_le _ (sup_le ((hAC e).trans (sup_le_sup_left hY _)) (hshift.trans le_sup_right)) _
  let d := RankedSubspaceSystem.subspaceRank (H ⊓ coordinateProduct fun j : Fin n ↦ U j)
  have ht : T.rel X N + ENNReal.ofReal ((w : ℝ) * d) ≤ ENNReal.ofReal (w * RankedSubspaceSystem.subspaceRank H) := by
    let a := s - u
    have hSubgradBound := 𝔟.jet_fiber_polynomial_map_le hg Polynomial.X n
    have local_eval_le_of_coordinate_bounds {Y} (hY : ∀ j : Fin n, B.ofComparison (coordinateRow j) Y ≤ B.localSubspaceOrderHom (U j)) : B.ofComparison (homogeneousEvaluationMatrix (a, 1) n) Y ≤ N := by
      rw [show homogeneousEvaluationMatrix (a, 1) n = ∑ j : Fin n, a ^ (j : ℕ) • coordinateRow j by
        ext
        simp [Matrix.sum_apply, coordinateRow, reindexMatrix, homogeneousEvaluationMatrix]]
      refine Finset.sum_induction _ (fun t ↦ B.ofComparison t Y ≤ N) ?_ ?_ ?_
      · intro t t' h h'
        exact (B.local_matrix_image_add_le_sup t t' Y).trans (sup_le h h')
      · simp [ofComparison]
      · intro j _
        rw [← Matrix.one_mul (coordinateRow j), ← Matrix.smul_mul, ← B.local_matrix_image_comp]
        exact ((B.local_image_pullback_gc _).monotone_l (hY j)).trans ((B.scalar _ (pow_ne_zero _ hsu) _ (B.local_image_pure_and_rank_eq _).1.1).trans_le (by rw [B.local_val_prime_pow hsu]; exact hN j))
    let F (i : ℕ) := H ⊓ coordinateProduct (fun j : Fin n ↦ U (j + i))
    have shifted_graded_slice_le_sup_pullback i : T.approx_tensor_pow w (B.localSubspaceOrderHom (F (i + 1))) ≤
          B.localSubspaceOrderHom (F i) ⊔ B.localMatrixComap (homogeneousEvaluationMatrix (a, 1) n) N := by
      have hS := (B.local_image_pure_and_rank_eq (F (i + 1))).1
      rw [← (B.scalar a hsu _ hS.1)]
      have hsplit : a • (1 : Matrix (Fin n) (Fin n) O) = polynomialMulMatrix (Polynomial.X : O[X]) n n +
          (a • (1 : Matrix (Fin n) (Fin n) O) - polynomialMulMatrix (Polynomial.X : O[X]) n n) := by abel
      rw [hsplit]
      refine (B.local_matrix_image_add_le_sup _ _ _).trans (sup_le_sup ?_ ?_)
      · refine le_trans (B.local_matrix_image_le _ _) (B.localSubspaceOrderHom.monotone ?_)
        rw [toF, polynomial_mul_matrix_map, map_X]
        exact le_inf ((subspace_map_mono _ inf_le_left).trans hSubgradBound) ((subspace_map_mono _ inf_le_right).trans (FiniteJetPairings.shift_matrix_maps_step_product_le U n i))
      · refine (B.local_image_pullback_gc _).le_u ?_
        rw [B.local_matrix_image_comp]
        refine (B.local_image_le_of_matrix_congruence (t' := 0) (pow_ne_zero n hsu) (fun k i ↦ ?_) hS.1 hS.2.1).trans ?_
        · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply]
          simp only [homogeneousEvaluationMatrix, Matrix.mul_apply, polynomialMulMatrix, coeff_X_pow,
            one_pow, mul_one, mul_ite, ← pow_succ']
          simpa [pow_succ' a (i : ℕ)] using pow_dvd_sub_trunc_sum a n ((i : ℕ) + 1)
        ·
          simp only [ofComparison, subspace_map_zero, map_bot, bot_sup_eq, B.local_val_prime_pow hsu, ← B.local_subspace_map_top, ← htop]
          exact hN n
    have hU' (i : ℕ) : B.localSubspaceOrderHom (F i) ≤ B.localSubspaceOrderHom (F (i + 1)) :=
      B.localSubspaceOrderHom.monotone (inf_le_inf_left _ (coordinate_product_mono fun j ↦ hU (by omega)))
    have h0 : B.localSubspaceOrderHom (F 0) ≤ B.localMatrixComap (homogeneousEvaluationMatrix (a, 1) n) N := by
      refine (B.local_image_pullback_gc _).le_u (local_eval_le_of_coordinate_bounds fun j ↦ (B.local_image_pullback_gc _).l_le ?_)
      refine (B.localSubspaceOrderHom.monotone ?_).trans ((B.localization_inf_comap _ ⊤ _).le.trans inf_le_right)
      simp only [coordinateRow, toF, reindex_matrix_map, top_inf_eq]
      exact inf_le_right.trans (iInf_le (fun j' : Fin n ↦ (U j').pullbackTensorValuation (coordinateRow (R := 𝔽) j')) j)
    have hc := FiniteJetPairings.rel_chain_add_initial_rank_le (fun i ↦ (B.local_image_pure_and_rank_eq (F i)).1)
      hU' h0 (Nat.cast_nonneg _) shifted_graded_slice_le_sup_pullback n
    have hFn : F n = H := by
      have he (j : Fin n) : U (j + n) = ⊤ := top_unique (htop ▸ hU (Nat.le_add_left n j))
      simp [F, he, coordinate_product_top]
    rw [hFn, (B.local_image_pure_and_rank_eq _).2, (B.local_image_pure_and_rank_eq _).2,
      ← B.rel_local_map_sup_eq_rel_pullback, RelativeRankTheory.rel_sup_right_eq] at hc
    exact hc
  have hX := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans ht)
  have hd : (T.rel X N).toReal ≤ (w : ℝ) * (2 * R * 𝔟.endomorphismRank - d) := by
    have h := toReal_mono ofReal_ne_top ht
    rw [toReal_add hX ofReal_ne_top, toReal_ofReal (mul_nonneg (Nat.cast_nonneg w) (RankedSubspaceSystem.subspace_rank_nonneg _)),
      𝔟.rank_jet_fiber hg, toReal_ofReal (mul_nonneg (Nat.cast_nonneg w) (mul_nonneg (Nat.cast_nonneg n) (hrk ▸ toReal_nonneg)))] at h
    push_cast [n] at h
    linarith
  have ho : ((T.rel I N).toReal - (w : ℝ) * (2 * R * 𝔟.endomorphismRank - d)) / w ≤ B.infimalLocalShearDefect 𝔟 s (2 * R) :=
    le_ciInf fun e ↦ by
      have he : (w : ENNReal) * T.rel I (C e) ≠ ⊤ :=
        mul_ne_top (natCast_ne_top w) (B.local_order_le_mul_endomorphism_rank 𝔟 s (E := 2 * R) (by positivity) e).2.1
      have h := toReal_mono (add_ne_top.2 ⟨he, hX⟩) (hC e)
      rw [toReal_add he hX, toReal_mul, toReal_natCast] at h
      exact (div_le_iff₀ hw).2 (by linarith)
  have hb := FiniteJetPairings.rank_shift_sub_rel_le_centered_value B.toPlaceEmbedding hI.1 z θ (R : ℝ)
  let D := T.latticeDegree I (B.toPlaceEmbedding.centeredFiltrationLift (θ • z)).pt.1
  change ((R : ℝ) - z.slopeMoment) * (w : ℝ) * T.endomorphismRank I - (T.rel I N).toReal ≤ D at hb
  rw [hrk] at hb
  change (w : ℝ) * (d - R * 𝔟.endomorphismRank - z.slopeMoment * 𝔟.endomorphismRank - _) ≤ D
  nlinarith only [hb, (div_le_iff₀ hw).1 ho]


open ValuedFiltration in
/-- The truncated filtration pairing minus the mean correction and integrated local order is bounded above by the local pairing at the congruent point. -/
theorem truncated_pairing_sub_order_le_local (c : FiniteGradedFamilyFiltration M) {s u} (hThirdDirectionNe : s ≠ u) (hP : s - u ∈ 𝔓) {z : M.F} {R}
    (hz : IsBoundedIntegralFiltration z R) :
    c.finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R - z.slopeMoment * (c.evaluationFiber (algebraMap O 𝔽 s, 1)).slopeMoment -
        ∫ a, B.infimalLocalShearDefect (c.step a) s (2 * R) ≤
      B.toPlaceEmbedding.b (c.evaluationFiber (algebraMap O 𝔽 s, 1)) (B.toPlaceEmbedding.centeredFiltrationLift z) := by
  set v := B.toPlaceEmbedding
  let p : 𝔽 × 𝔽 := (algebraMap O 𝔽 s, 1)
  let y := c.evaluationFiber p
  let w : ℝ≥0 := B.val (s - u)
  have hw : 1 ≤ w := by
    simpa [w] using (B.mem_prime_pow_iff_le_valuation _ (sub_ne_zero.2 hThirdDirectionNe) 1).1 (by simpa using hP)
  have hm : totalValuation (M.Sub Unit) = 1 := B.total_valuation_eq_one
  let n := v.centeredFiltrationLift (w • z)
  have hn := (v.centered_lift_metric_and_slope (w • z) 0).2.1
  have hy : (Set.range y.step).Finite := Set.range_comp (·.evaluationFiber p) c.step ▸ c.fin.image _
  let g := toF (𝔽 := 𝔽) (upperUnipotentShearMatrix u)
  have hg : g.det ≠ 0 := by simp [g, upperUnipotentShearMatrix, Matrix.det_fin_two]
  let f (a : ℝ) := (c.step a).finiteJetPairing g z R - if a < 0 then z.slopeMoment else 0
  let m (a : ℝ) := ContinuousValuedLattice.val (y.step a) - if a < 0 then totalValuation (M.Sub Unit) else 0
  let o (a : ℝ) := B.infimalLocalShearDefect (c.step a) s (2 * R)
  have hF : MeasureTheory.Integrable f := SubspaceReduction.integrable_centered_jet_pairing c hg hz
  have hM := (integrable_val_step_sub_strict_baseline y).const_mul z.slopeMoment
  have hO : MeasureTheory.Integrable o := integrable_apply_step_of_finite_range c
    (B.infimalLocalShearDefect · s (2 * R)) (B.local_order_const_top ⊤ ..) (B.local_order_const_top ⊥ ..)
  have hD := ValuedFiltration.integrable_apply_step_of_finite_range hy
    (fun S ↦ v.T.latticeDegree (v.localSubspaceOrderHom S) n.pt.1)
    (by rw [v.local_subspace_map_bot]; exact v.T.lattice_degree_bot n.pt.2)
    (by rw [v.local_subspace_map_top, ClosedSubspaceSystem.SaturatedLatticeEmbedding.lattice_degree_origin_eq_degree_defect n.pt.2]; exact hn)
  have hi := MeasureTheory.integral_mono (((hF.sub hM).sub hO).const_mul (w : ℝ)) hD fun a ↦ by
    change (w : ℝ) * (f a - z.slopeMoment * m a - o a) ≤ _
    have hval : ContinuousValuedLattice.val (y.step a) = (c.step a).endomorphismRank :=
      (RankedSubspaceSystem.lattice_val_eq_subspace_rank _).trans
        ((c.step a).rank_evaluation_fiber_eq_asymptotic (by simp [p]))
    convert B.local_eval_pairing_ge_order_defect (c.step a) hThirdDirectionNe hP hz using 1
    · simp only [f, m, o, hval, hm, w, g, NNReal.coe_natCast]
      split_ifs <;> ring
    · rfl
  have hsub := MeasureTheory.integral_sub (hF.sub hM) hO
  simp only [Pi.sub_apply] at hi hsub
  rw [MeasureTheory.integral_const_mul, hsub, MeasureTheory.integral_sub hF hM,
    MeasureTheory.integral_const_mul, ← slope_moment_eq_integral_strict_center,
    ← v.busemann_eq_integral_on_degree_zero y hy n hn] at hi
  have hc (r : ℝ≥0) : v.centeredFiltrationLift (r • z.centerBySlopeMoment) = v.centeredFiltrationLift (r • z) := by
    apply congrArg v.filtrationLift
    rw [centered_filtration_smul, centered_filtration_smul, centered_idem hm]
  have hb x : v.b y.centerBySlopeMoment x = v.b y x := by
    simpa [ValuedFiltration.centerBySlopeMoment] using v.busemann_scale_translate 1 (-y.slopeMoment) y x
  have hw' := zero_lt_one.trans_le hw
  have hs := place_pairing_smul_ge_of_le_one v (centered_mean_eq_zero hm y)
    (show (w • z.centerBySlopeMoment).slopeMoment = 0 by simp [slope_moment_smul, centered_mean_eq_zero hm])
    (inv_le_one_of_one_le₀ hw)
  have hc' : v.centeredFiltrationLift z.centerBySlopeMoment = v.centeredFiltrationLift z := by simpa using hc 1
  rw [smul_smul, inv_mul_cancel₀ hw'.ne', one_smul, hc, hc', hb, hb, NNReal.coe_inv] at hs
  exact ((le_inv_mul_iff₀ (NNReal.coe_pos.2 hw')).2 hi).trans hs

open MeasureTheory

open Set in
/-- The progression order sum at each divisor step is bounded by a support indicator term plus the truncated reduction order term. -/
theorem sum_step_orders_le_indicator_add {ι : O →+* primeFieldAlgClosure P} {windowUpperNNReal : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)} (Z : SubspaceReduction B ι windowUpperNNReal) {k}
    (D : DivisorFiltrationData M k) u {q} (hq : 1 ≤ q) (R : ℕ) a :
    ∑ i : Fin q, B.infimalLocalShearDefect (D.divisorFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Ioc (-(D.totalWindowRadius : ℝ)) D.totalWindowRadius).indicator 1 a +
        2 * R * Z.scalarExtensionOrderHom (D.divisorFiltration.step a) ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q := by
  by_cases ha : a ∈ Ioc (-(D.totalWindowRadius : ℝ)) D.totalWindowRadius
  · rw [indicator_of_mem ha]
    have h := B.sum_progression_orders_le_jet_bound Z (D.divisorFiltration.deg a) u hq (2 * R)
    push_cast at h ⊢
    have hr : (D.divisorFiltration.step a).endomorphismRank ≤ 1 := by
      rw [← (D.divisorFiltration.step a).rank_evaluation_fiber_eq_asymptotic (p := ((1 : 𝔽), 0)) (by simp)]
      exact (RankedSubspaceSystem.subspace_rank_mono le_top).trans_eq B.total_valuation_eq_one
    simp
    nlinarith
  · have hconst : ∃ S : M.Sub Unit, D.divisorFiltration.step a = SaturatedGradedFamily.const S := by
      rcases le_or_gt a (-(D.totalWindowRadius : ℝ)) with hlow | hhigh
      · have hc := Int.ceil_le.2 (by exact_mod_cast hlow)
        refine ⟨⊤, SaturatedGradedFamily.ext (funext fun e ↦ ?_)⟩
        rw [SaturatedGradedFamily.const_top_family_apply]
        exact D.divisor_generated_eq_top_of_radius_lt (by unfold DivisorFiltrationData.signedRelRank; omega) e
      · have hc := Int.lt_ceil.2 (by simp_all : (D.totalWindowRadius : ℝ) < a)
        have hzero : D.signedRelRank a = 0 := by unfold DivisorFiltrationData.signedRelRank; omega
        refine ⟨⊥, SaturatedGradedFamily.ext (funext fun e ↦ ?_)⟩
        change D.divisorGeneratedFamily (D.signedRelRank a) e = _
        rw [hzero, SaturatedGradedFamily.const_bot_family_apply]
        exact D.divisor_generated_zero_eq_bot e
    obtain ⟨S, hs⟩ := hconst
    have ho := Z.scalar_extension_order_nonneg (D.divisorFiltration.deg a) ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q
    simpa [indicator_of_notMem ha, hs, B.local_order_const_top] using mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * R) ho

open Finset in
/-- Some point in the prime progression has integrated local order bounded by the average of the uniform progression budget. -/
theorem exists_progression_point_order_le {ι : O →+* primeFieldAlgClosure P} {windowUpperNNReal} (Z : SubspaceReduction B ι windowUpperNNReal) {k}
    (D : DivisorFiltrationData M k) u {q} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, B.infimalLocalShearDefect (D.divisorFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.totalWindowRadius + 2 * R * Z.integratedReductionOrder D.divisorFiltration ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q) / q := by
  have hint (i : Fin q) := integrable_apply_step_of_finite_range D.divisorFiltration
    (B.infimalLocalShearDefect · (u + (P : ℕ) * (i : ℕ)) (2 * R))
    (B.local_order_const_top ⊤ ..) (B.local_order_const_top ⊥ ..)
  have hind : Integrable fun a : ℝ ↦ 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.totalWindowRadius : ℝ)) D.totalWindowRadius).indicator 1 a :=
    (continuous_one.integrableOn_Ioc.integrable_indicator measurableSet_Ioc).const_mul _
  have hCoordinateOrder := (Z.integrable_scalar_extension_order D.divisorFiltration (ι u) q).const_mul (2 * (R : ℝ))
  refine (exists_le_of_sum_le ⟨⟨0, hq⟩, mem_univ _⟩ ?_).imp fun _ h ↦ h.2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_pos.2 hq).ne', ← integral_finsetSum _ fun i _ ↦ hint i]
  refine (integral_mono (integrable_finsetSum _ fun i _ ↦ hint i) (hind.add hCoordinateOrder)
    (B.sum_step_orders_le_indicator_add Z D u hq R)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hind hCoordinateOrder, integral_const_mul, integral_const_mul,
    integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc_of_le (by simp),
    SubspaceReduction.integratedReductionOrder]
  ring

end PrimeLocalScalarExtension
end ShuktaAnalysis.Field
end
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}

theorem centered_proj_conv_norm_sq_le (hM : M.totalValuation = 1) {h : M.F} {totalWindowRadius R₀ k} (hk : 1 ≤ k) (hh : IsBoundedIntegralFiltration h totalWindowRadius)
    (hAggregateEquality : totalWindowRadius ≤ k * R₀) : dist (truncateToIntegralFiltration (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  let c := (k : ℝ≥0)⁻¹
  have hk' : (0 : ℝ) < k := by positivity
  have hm : totalValuation (M.Sub Unit) = 1 := by simpa
  have hR : (totalWindowRadius : ℝ) ≤ k * R₀ := by exact_mod_cast hAggregateEquality
  have hu : (c • h).HasPrimeSupportInClosedInterval (((R₀ + 1 : ℕ) : ℝ≥0) : ℝ) :=
    ((integral_filtration_has_support hh).smul c).mono (by
      push_cast [c]
      rw [inv_mul_le_iff₀ hk']
      nlinarith)
  rw [truncateToIntegralFiltration, hu.truncate_range_eq_self_of_bounded, dist_comm]
  simpa [hm] using ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val one_pos (c • h)

theorem centered_proj_conv_eval_dist_le {k : ℕ} (D : DivisorFiltrationData M k) {R₀} (hR : ∀ v, D.R v ≤ R₀) : D.totalWindowRadius ≤ k * R₀ :=
  (Finset.sum_le_sum fun v _ ↦ hR v).trans (by simp)

end ShuktaAnalysis.Field
open MeasureTheory
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

open ValuedFiltration in
/-- For congruent points, the squared local distance between normalized centered divisor evaluations is bounded by the node radius and integrated local order. -/
theorem local_eval_dist_sq_le_order {k : ℕ} (D : DivisorFiltrationData M k) (hk : 2 ≤ k) {R₀} (hR : ∀ v, D.R v ≤ R₀) {s t}
    (hP : s - t ∈ 𝔓) (ht : D.IsOffDivisor (algebraMap O 𝔽 t, 1)) :
    dist (B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 t, 1)).centerBySlopeMoment))
        (B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 s, 1)).centerBySlopeMoment)) ^ 2 ≤
      4 * R₀ + 2 * (∫ a, B.infimalLocalShearDefect (D.divisorFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) / k := by
  by_cases hst : s = t
  · simp [hst]
    exact add_nonneg (by positivity) (div_nonneg (mul_nonneg zero_le_two (integral_nonneg fun a ↦ Real.iInf_nonneg fun _ ↦ ENNReal.toReal_nonneg)) k.cast_nonneg)
  set v := B.toPlaceEmbedding
  let p (a : O) : 𝔽 × 𝔽 := (algebraMap O 𝔽 a, 1)
  let F (a : O) := D.divisorFiltration.evaluationFiber (p a)
  let c := (k : ℝ≥0)⁻¹
  set x := c • (F t).centerBySlopeMoment
  set y := c • (F s).centerBySlopeMoment
  set z := truncateToIntegralFiltration (R₀ + 1) (c • F t)
  set I : ℝ := ∫ a, B.infimalLocalShearDefect (D.divisorFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))
  change dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift y) ^ 2 ≤ 4 * R₀ + 2 * I / k
  have hm := v.total_valuation_eq_one
  have hk₀ : (0 : ℝ) < k := by positivity
  have hp (a : O) : p a ≠ 0 := by simp [p]
  have hz : IsBoundedIntegralFiltration z (R₀ + 1) := truncate_to_integral_is_bounded ..
  have hi := B.truncated_pairing_sub_order_le_local D.divisorFiltration hst hP hz
  rw [D.generated_fiber_mean_eq_sum (hp s)] at hi
  let g := toF (𝔽 := 𝔽) (upperUnipotentShearMatrix t)
  let j := D.divisorFiltration.finiteJetPairing g z (R₀ + 1) - z.slopeMoment * ∑ v, (D.z v).slopeMoment
  change j - I ≤ v.b (F s) (v.centeredFiltrationLift z) at hi
  have hg : g.det ≠ 0 := by simp [g, upperUnipotentShearMatrix, Matrix.det_fin_two]
  have hgp : (-g 0 1, g 0 0) = p t := by simp [g, p, upperUnipotentShearMatrix]
  have hj := centeredFiberComparison hm D hk g hg (hgp ▸ ht) (k : ℝ≥0) (by simp) (by positivity) z _ hz
  dsimp only at hj
  rw [hgp, ← D.generated_fiber_eq_of_avoids_nodes ht] at hj
  have hx : x.slopeMoment = 0 := by simp [x, slope_moment_smul, centered_mean_eq_zero hm]
  have hy : y.slopeMoment = 0 := by simp [y, slope_moment_smul, centered_mean_eq_zero hm]
  set r := radialNorm x
  set d := dist z.centerBySlopeMoment x
  have hd : d ≤ 1 := by
    dsimp only [d, x, z]
    rw [← centered_filtration_smul]
    exact (centered_dist_le_dist hm _ _).trans
      (centered_proj_conv_norm_sq_le hm (by omega) (D.convolution_fiber_has_integral_cutoff (hp t)) (centered_proj_conv_eval_dist_le D hR))
  have hrt : radialNorm (F t).centerBySlopeMoment = r * k := by
    simp [r, x, radial_norm_smul, c, hk₀.ne', mul_comm]
  have hry : radialNorm y = r := by
    have he : radialNorm (F s).centerBySlopeMoment = radialNorm (F t).centerBySlopeMoment := by
      apply (pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1
      have hn a := D.divisorFiltration.fiber_norm_eq_sqrt_integrated_meet (hp a)
      have hm' a := D.generated_fiber_mean_eq_sum (hp a)
      simp only [F, centered_norm_sq_eq_sub_mean_sq hm, hn, hm']
    simp [r, x, y, radial_norm_smul, he]
  have hr₀ : 0 ≤ r := radial_norm_nonneg _
  have hr' : r ≤ (R₀ : ℝ) := by
    have hh := (D.convolution_fiber_has_integral_cutoff (hp t)).has_bounded_filtration_support.radial_norm_le_support_radius (Nat.cast_nonneg _) hm.le
    rw [← mul_le_mul_iff_left₀ hk₀, ← hrt]
    exact (centered_norm_le_norm hm _).trans (hh.trans (by exact_mod_cast (centered_proj_conv_eval_dist_le D hR).trans_eq (mul_comm _ _)))
  have hrd : d * r ≤ R₀ := by nlinarith [mul_nonneg (sub_nonneg.2 hd) hr₀]
  change radialNorm (F t).centerBySlopeMoment ^ 2 / (k : ℝ) - d * radialNorm (F t).centerBySlopeMoment ≤ j at hj
  rw [hrt, show (r * k) ^ 2 / (k : ℝ) = k * r ^ 2 by field_simp] at hj
  have hb : r ^ 2 - d * r - I / k ≤ v.b y (v.centeredFiltrationLift z) := by
    change _ ≤ v.b (c • (F s).centerBySlopeMoment) _
    rw [← centered_filtration_smul, ValuedFiltration.centerBySlopeMoment,
      v.busemann_scale_translate, show (c : ℝ) = (k : ℝ)⁻¹ by simp [c], le_inv_mul_iff₀ hk₀,
      mul_sub, mul_div_cancel₀ _ hk₀.ne']
    linarith
  have dx := (v.centered_lift_metric_and_slope x 0).2.1
  have dz := (v.centered_lift_metric_and_slope z 0).2.1
  have hdist := (v.centered_lift_metric_and_slope z x).1
  rw [center_eq_self_of_slope_moment_zero hx] at hdist
  have herr := (abs_le.1 (abs_lift_pairing_error_le v hy dz dx)).2.trans
    (mul_le_mul_of_nonneg_left hdist (radial_norm_nonneg _))
  rw [hry] at herr
  change _ ≤ r * d at herr
  have h := (v.centered_lift_pairing_and_dist_bounds y y).2 _ dx
  rw [v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hx, center_eq_self_of_slope_moment_zero hy, hry] at h
  rw [mul_div_assoc]
  nlinarith only [h, herr, hb, hrd]

/-- At congruent off-node points, the squared local distance between normalized centered evaluations is bounded by the truncation depth, node radius, and integrated reduction order. -/
theorem local_eval_dist_sq_le_jet_order {ι : O →+* primeFieldAlgClosure P} {windowUpperNNReal : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)} (Z : SubspaceReduction B ι windowUpperNNReal) {k} (D : DivisorFiltrationData M k)
    (hk : 2 ≤ k) {R₀} (hR : ∀ v, D.R v ≤ R₀) {q} (hq : 1 ≤ q) {u u'} (hPointDifferenceInPrime : u - u' ∈ 𝔓)
    (hu : D.IsOffDivisor (algebraMap O 𝔽 u, 1)) (hu' : D.IsOffDivisor (algebraMap O 𝔽 u', 1)) :
    dist (B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 u, 1)).centerBySlopeMoment))
        (B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 u', 1)).centerBySlopeMoment)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * Z.integratedReductionOrder D.divisorFiltration ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q / (q * k) +
        20 * (R₀ + 1)) := by
  obtain ⟨i, hi⟩ := B.exists_progression_point_order_le Z D u hq (R₀ + 1)
  have hp : ((P : ℕ) : O) ∈ 𝔓 := by
    rw [← Z.ker, RingHom.mem_ker, map_natCast]
    simp
  have key {X} [PseudoMetricSpace X] {x y z : X} {T : ℝ} (h1 : dist x z ^ 2 ≤ T) (h2 : dist y z ^ 2 ≤ T) : dist x y ^ 2 ≤ 4 * T := by
    nlinarith [dist_triangle_right x y z, dist_nonneg (x := x) (y := y), sq_nonneg (dist x z - dist y z)]
  have m (t) (h : u - t ∈ 𝔓) := B.local_eval_dist_sq_le_order D hk hR (s := u + (P : ℕ) * (i : ℕ)) (t := t) (by rw [add_sub_right_comm]; exact Ideal.add_mem _ h (Ideal.mul_mem_right _ _ hp))
  refine (key (m u (by simp) hu) (m u' hPointDifferenceInPrime hu')).trans ?_
  set pointReductionOrder : ℝ := Z.integratedReductionOrder D.divisorFiltration ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q
  have : (D.totalWindowRadius : ℝ) ≤ k * R₀ := by exact_mod_cast centered_proj_conv_eval_dist_le D hR
  have : 2 * ((4 * q ^ 2 * D.totalWindowRadius + 2 * ((R₀ + 1 : ℕ) : ℝ) * pointReductionOrder) / q) / k = 8 * q * D.totalWindowRadius / k + 4 * (R₀ + 1) * pointReductionOrder / (q * k) := by
    grind
  have : 8 * q * (D.totalWindowRadius : ℝ) / k ≤ 8 * q * R₀ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi zero_le_two) k.cast_nonneg
  linarith

end PrimeLocalScalarExtension
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearCongruenceBounds

theorem amplified_error_le_scale_budget {β T R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (hk : T ^ 60 ≤ k)
    (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀) (hR0LeThreeBetaTPow6 : R₀ ≤ 3 * β * T ^ 6)
    (hOrderControl : 0 ≤ Ord) (hOrderLeBetaSqPow40 : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (β / T ^ 9) + √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  obtain ⟨B, rfl⟩ : ∃ B, β = B * T ^ 10 := ⟨β / T ^ 10, by field_simp⟩
  field_simp at hq hq'
  have hB : 100 ≤ B := by nlinarith [pow_pos (by linarith : 0 < T) 10, hT.trans (le_self_pow₀ (n := 190) (by linarith) (by norm_num))]
  have hO : Ord / (q * k) ≤ B := by
    rw [div_le_iff₀ (mul_pos (by linarith) (lt_of_lt_of_le (by positivity) hk))]
    nlinarith [mul_le_mul hq hk (by positivity) (by positivity)]
  have hU : 1 ≤ B * T ^ 16 := by bound
  refine (add_le_add le_rfl ((Real.sqrt_le_left (y := 17 * (B * T ^ 8)) (by positivity)).mpr ?_)).trans ?_
  · have t2 : 4 * (R₀ + 1) * Ord / (q * k) ≤ 16 * (B * T ^ 16) * B := by
      rw [mul_div_assoc]
      nlinarith
    nlinarith [mul_le_mul hq' hR0LeThreeBetaTPow6 hR₀ (by positivity)]
  · field_simp
    linarith [mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ T ^ 7), one_le_pow₀ (by linarith : 1 ≤ T) (n := 7)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearCongruenceBounds
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {σ : Type}


theorem admissible_box_fold (u : σ → h.W.M.F) (hu : ∀ j, IsNonpositiveOnFixedPoints (u j)) (l : List σ) :
    IsNonpositiveOnFixedPoints ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp [IsNonpositiveOnFixedPoints]
  | cons j l ih =>
    exact h.replication_bound_smul_box.2.1 _ _ (hu j) ih

theorem fixed_by_coord_partition_mono {I K : Finset RichIndex} {x : h.W.M.F} (hx : IsFixedOverVariable (restrictDigitCoordinates I) x) (hIK : I ⊆ K) : IsFixedOverVariable (restrictDigitCoordinates K) x :=
  hx.mono (DigitIntervalProjection.determined_by_restrict_of_depends_on hIK)

variable [DecidableEq σ]

open Finset in
theorem local_pairing_le_box_fold_of_zero (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {y : h.W.M.F} (hy : y.slopeMoment = 0) (u : σ → h.W.M.F)
    (I : σ → Finset RichIndex) (hu : ∀ j, IsFiniteSupportFiltrationImage h (u j)) (huf : ∀ j, IsFixedOverVariable (restrictDigitCoordinates (I j)) (u j))
    (hu0 : ∀ j, IsNonpositiveOnFixedPoints (u j)) (S : Set σ) (hOtherBlockPairingsZero : ∀ j ∈ S, conePairing y (u j) = 0) :
    ∀ (l : List σ) (K : Finset RichIndex) (x : h.W.M.F), (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, Disjoint K (I j)) →
      l.Pairwise (fun a b ↦ Disjoint (I a) (I b)) → IsFixedOverVariable (restrictDigitCoordinates K) x → IsNonpositiveOnFixedPoints x →
      (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift x) ≤ (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (x ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)) := by
  intro l
  haveI := h.toExt.extended_filtered_system_is_dense
  induction l with
  | nil => simp
  | cons j l ih =>
    intro K x hS hK hp hx hx0
    simp at hp ⊢
    have hKM : Disjoint K (I j ∪ l.toFinset.biUnion I) := disjoint_union_right.mpr
      ⟨hK j (by simp), (disjoint_biUnion_right _ _ _).mpr fun k hk ↦ hK k (by simp [List.mem_toFinset.mp hk])⟩
    rw [(box_dist_assoc_of_indep (indep_coord_partitions_of_disjoint hKM) hx0 hx (fixed_by_coord_partition_mono (huf j) subset_union_left) (box_fold_mem_of_is_cone (fixed_over_variable_is_closed_cone _).1 u l fun k hk ↦ fixed_by_coord_partition_mono (huf k)
        ((subset_biUnion_of_mem I (List.mem_toFinset.mpr hk)).trans subset_union_right))).2]
    obtain ⟨a, hFirstConstraint, hSecondConstraint⟩ := hu j
    have hoff := place_pairing_of_independent_inputs hI p (indep_coord_partitions_of_disjoint (hK j (by simp)).symm) hFirstConstraint (by simp_all) hx hx0.slopeMoment hy
    rw [hSecondConstraint, hOtherBlockPairingsZero j (hS j (by simp)), add_zero] at hoff
    refine hoff.trans (ih _ _ (fun k hk ↦ hS k (by simp_all))
      (fun k hk ↦ disjoint_union_left.mpr ⟨hK k (by simp_all), hp.1 k hk⟩) hp.2
      ((fixed_over_variable_is_closed_cone _).1.box _ (fixed_by_coord_partition_mono hx subset_union_left) _
        (fixed_by_coord_partition_mono (huf j) subset_union_right)) (h.replication_bound_smul_box.2.1 _ _ hx0 (hu0 j)))

open Finset in
theorem local_pairing_le_add_other_blocks (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {y : h.W.M.F} (hy : y.slopeMoment = 0) (u : σ → h.W.M.F)
    (I : σ → Finset RichIndex) (hu : ∀ j, IsFiniteSupportFiltrationImage h (u j)) (huf : ∀ j, IsFixedOverVariable (restrictDigitCoordinates (I j)) (u j))
    (hu0 : ∀ j, IsNonpositiveOnFixedPoints (u j)) (i : σ) (hOtherBlockPairingsZero : ∀ j, j ≠ i → conePairing y (u j) = 0) (J : Finset RichIndex) (ρ : h.W.M.F)
    (hρ : IsFixedOverVariable (restrictDigitCoordinates J) ρ) (hRhoNonneg : IsNonpositiveOnFixedPoints ρ) :
    ∀ l : List σ, i ∈ l → l.Nodup → (∀ j ∈ l, Disjoint J (I j)) → l.Pairwise (fun a b ↦ Disjoint (I a) (I b)) →
      (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (u i ⊞₂ ρ)) ≤
        (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ)) := by
  intro l hi hn hJ hp
  haveI := h.toExt.extended_filtered_system_is_dense
  let s := l.toFinset
  letI : Std.Symm (fun a b ↦ Disjoint (I a) (I b)) := ⟨fun _ _ h ↦ h.symm⟩
  have d := hn.pairwise_coe.2 hp
  obtain ⟨C, hC, hm, -⟩ := exists_flat_cone_of_indep_family
    (DigitProbabilityLemmas.independent_family_of_disjoint_support
      (fun j : s ↦ DigitProbabilityLemmas.depends_on_restrict_digit_coordinates (I j))
      fun a b hab ↦ d (List.mem_toFinset.1 a.2) (List.mem_toFinset.1 b.2) (Subtype.val_injective.ne hab))
    (x := fun j : s ↦ u j) (fun j ↦ ⟨hu0 j, huf j⟩)
  rw [DigitProjectionLemmas.box_fold_eq_of_list_perm hC ((List.perm_cons_erase hi).map u) (by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hm ⟨j, List.mem_toFinset.2 hj⟩)]
  let m := l.erase i
  have hmem {j : σ} (hj : j ∈ m) := hn.mem_erase_iff.1 hj
  have hP := List.pairwise_cons.1 (hp.perm (List.perm_cons_erase hi) (fun h ↦ h.symm))
  have hd : Disjoint J (I i ∪ m.toFinset.biUnion I) := disjoint_union_right.2
    ⟨hJ i hi, (disjoint_biUnion_right _ _ _).2 fun j hj ↦ hJ j (hmem (List.mem_toFinset.1 hj)).2⟩
  have hf := box_fold_mem_of_is_cone (fixed_over_variable_is_closed_cone _).1 u m fun j hj ↦
    fixed_by_coord_partition_mono (huf j) (subset_biUnion_of_mem I (List.mem_toFinset.2 hj))
  change _ ≤ (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift ((u i ⊞₂ (m.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ))
  rw [cone_box_comm (u i ⊞₂ _) ρ, (box_dist_assoc_of_indep (indep_coord_partitions_of_disjoint hd) hRhoNonneg hρ
    (fixed_by_coord_partition_mono (huf i) subset_union_left) (fixed_by_coord_partition_mono hf subset_union_right)).2,
    cone_box_comm ρ]
  exact local_pairing_le_box_fold_of_zero hI p hy u I hu huf hu0 {j | j ≠ i} hOtherBlockPairingsZero m _ _
    (fun _ hj ↦ (hmem hj).1) (fun j hj ↦ disjoint_union_left.2 ⟨hP.1 j hj, hJ j (hmem hj).2⟩) hP.2
    ((fixed_over_variable_is_closed_cone _).1.box _ (fixed_by_coord_partition_mono (huf i) subset_union_left) _
      (fixed_by_coord_partition_mono hρ subset_union_right)) (h.replication_bound_smul_box.2.1 _ _ (hu0 i) hRhoNonneg)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

open DigitBlock in
/-- Adding an independent weighted partition filtration cannot increase the local pairing of admissible filtrations fixed by the original partition. -/
theorem local_pairing_box_indep_le (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {Γ Δ} [Fintype Γ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E)
    {Z : DigitSampleSpace → Δ} (hi : Indep E Z) {q y : h.W.M.F} (hq : IsFixedOverVariable Z q) (hScalarSignOrAnnihilation : IsNonpositiveOnFixedPoints q) (hy : IsFixedOverVariable Z y)
    (hy0 : IsNonpositiveOnFixedPoints y) (t : ℝ≥0) :
    (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (q ⊞₂ t • kernelPartitionFiltration h.W E)) ≤ (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift q) := by
  classical
  haveI := h.toExt.extended_filtered_system_is_dense
  obtain ⟨B, hB, hiB⟩ := hE.exists_lift_of_slice_tuple_mem_up hi
  have eB : kernelPartitionFiltration h.W E = B.top h.W := by
    unfold kernelPartitionFiltration top
    rw [hB]
  rw [eB]
  obtain ⟨ht, hn⟩ := B.replication_bound (W := h.W)
  obtain ⟨hft, hfn⟩ := finitely_supported_top (W := h.W) B
  have hc := (block_fixed_set_is_closed_cone (X := h.W.M.F) B).1
  let a := t • B.top h.W
  let a' := t • B.negateInput h.W
  have ho : ValuedFiltration.IsOppositeFiltration a a' := (B.opposite_pairs (W := h.W)).smul t
  have ha : IsNonpositiveOnFixedPoints a ∧ B.IsFinitelySupportedSubspace a := ⟨ht.smul t, hc.smul t _ hft⟩
  have ha' : IsNonpositiveOnFixedPoints a' ∧ B.IsFinitelySupportedSubspace a' := ⟨hn.smul t, hc.smul t _ hfn⟩
  obtain ⟨hq', hqa, hqa'⟩ := away_compatible_with_opposite ho ha ha' (hq.complCoordPartition hiB)
  have hIsoT : IsFiniteSupportFiltrationImage h (B.top h.W) := eB ▸ finite_support_image_of_local_expansion hE.1
  have hIsoN := finite_support_image_negate_input (h := h) B
  have hx : (q ⊞₂ a).slopeMoment = 0 := by
    simp [ValuedFiltration.slope_moment_box_add, hScalarSignOrAnnihilation.slopeMoment, ha.1.slopeMoment]
  have hpy : conePairing y a' = 0 := by
    rw [cone_pairing_comm]
    exact pairing_block_away_eq_zero ha'.1 ha'.2 (hy.complCoordPartition hiB)
  have hh := centered_lift_pairing_bound (h.toPlaceEmbedding p) hx ha'.1.slopeMoment ha.1.slopeMoment hy0.slopeMoment ho.symm
    ((hIsoN.smul t).centered_lifts_opposite_of_finite_support hI p (hIsoT.smul t)) (by
      rw [cone_pairing_comm _ a', cone_pairing_comm _ a, ho.pairing_sum_le_pairing_box hq' ho.is_split_along_opposite_right,
        ho.pairing_sum_le_pairing_box hq' ho.is_split_along_opposite_left, hqa, hqa', zero_add, zero_add,
        cone_pairing_comm a' a, (opposite_box_norm_pairing_dist ho).2.1, cone_pairing_self]
      ring)
  simpa only [hpy, add_zero, ho.box_box_opposite_cancel hq'] using hh

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section

variable {ι : Type} [Fintype ι] {Γ : ι → Type}

/-- Splicing independent paired partitions gives the box sum of the two separate splices with the same weights. -/
theorem splice_joint_eq_box_of_indep {h : NumberFieldLocalShuktaData L} {Δ : ι → Type} (Z : ∀ j, DigitSampleSpace → Γ j) (Z' : ∀ j, DigitSampleSpace → Δ j)
    (hP : IsIndependentDigitFamily fun j ↦ commonRefinement (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) t :
    spliceConfig h.W (fun j ↦ commonRefinement (Z j) (Z' j)) t = spliceConfig h.W Z t ⊞₂ spliceConfig h.W Z' t := by
  classical
  haveI := h.toExt.extended_filtered_system_is_dense
  let x : ι ⊕ ι → h.W.M.F := Sum.elim
    (fun j ↦ t j • kernelPartitionFiltration h.W (Z j)) (fun j ↦ t j • kernelPartitionFiltration h.W (Z' j))
  have hx : ∀ y, IsNonpositiveOnFixedPoints (x y) ∧ IsFixedOverVariable (Sum.rec (motive := fun x ↦ DigitSampleSpace → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    rintro (j | j) <;> refine ⟨h.replication_bound_smul_box.2.2 _ _ (admissible_realization_replication_bound (kernel_partition_admissible_of_local ?_)), (fixed_over_variable_is_closed_cone _).1.smul _ _ (partitionFiltration_fixed_by_stabilizer ?_)⟩ <;> first | exact (hi j).1 | exact (hi j).2.1
  obtain ⟨𝒦, hCone, hmem, -⟩ := exists_flat_cone_of_indep_family (jointly_indep_sum_of_pairs hP hi) hx
  refine Eq.trans ?_ (hCone.finset_box_fold_pointwise_box (s := Finset.univ) (fun j _ ↦ hmem (Sum.inl j)) (fun j _ ↦ hmem (Sum.inr j)))
  refine finset_box_fold_congr_on fun j _ ↦ ?_
  rw [(partition_joint_eq_box_of_indep (hi j)).1, smul_box_distrib]

open IndexedPartitionFiltration in
theorem bounded_splice_of_indep_family {h : NumberFieldLocalShuktaData L} (Z : ∀ j, DigitSampleSpace → Γ j) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) t :
    IsFiniteSupportFiltrationImage h (spliceConfig h.W Z t) := by
  classical
  obtain ⟨g, I, hI, hRenamedCoordinateSupport⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  have hConjugatedMem : g • spliceConfig h.W Z t = spliceConfig h.W (fun j ↦ renameDigits g (Z j)) t := by
    simp only [spliceConfig, smul_finset_box_fold, smul_comm g,
      smul_partitionFiltration g (integerNodeProjectiveConv.1 _)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : IndexedPartitionFiltration RichIndex) (J : Finset RichIndex), p.IsSupportedFiltration J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      h.W.F p = (l.map fun j ↦ t j • kernelPartitionFiltration h.W (renameDigits g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      exact fun _ ↦ ⟨inducedConstruction, ∅, isSupported_zeroFiltration, fun _ _ ↦ Finset.disjoint_empty_left _, h.W.realization_zero_test_function⟩
    | cons a l ih =>
      intro hnd
      obtain ⟨p, J, hp, shift_scale_tendsto_atTop, hProjectionFixedByJoint⟩ := ih (List.nodup_cons.1 hnd).2
      by_cases h0 : t a = 0
      · exact ⟨p, J, hp, by simp_all, by simp_all⟩
      · have hon :=
          isSupported_stepFiltration (depends_on_iff_kernel_support.1 (hRenamedCoordinateSupport a))
        have hTestScalarRealPos : (0 : ℝ) < t a := by positivity
        have hCardinalityPos := hon.scaleFiltration hTestScalarRealPos
        have hd := (shift_scale_tendsto_atTop a (List.nodup_cons.1 hnd).1).symm
        refine ⟨((F (Setoid.ker (renameDigits g (Z a)))).scaleFiltration (t a)).add p, I a ∪ J, hCardinalityPos.add hp hd, ?_, ?_⟩
        · aesop
        · rw [h.W.add _ _ _ _ hCardinalityPos hp hd, h.W.scale _ _ h0 ⟨I a, hon⟩, hProjectionFixedByJoint,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, hProjectionFixedByJoint⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have hf : p.HasFiniteFiltrationSupport := ⟨J, hp⟩
  refine ⟨_, hf.move (g⁻¹).2, ?_⟩
  rw [← smul_realization_eq_realization_move (W := h.W) g⁻¹ hf, hProjectionFixedByJoint]
  exact inv_smul_eq_iff.2 hConjugatedMem.symm

end

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
