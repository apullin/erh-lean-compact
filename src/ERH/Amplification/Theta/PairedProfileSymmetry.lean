module

public import Shukta.DigitFiltration.Profiles.LogarithmicPairings
import Shukta.DigitFiltration.Probability.LeaveOneOutProjection
public import Shukta.DigitFiltration.Analysis.PairedProfileSymmetry
public import ERH.Amplification.Theta.ProfileInterlacing
public import ERH.Amplification.Theta.QuadraticContraction
public import ERH.Amplification.Windows.InterpolationScales
public import ERH.PrimeEstimate.QuarticSmoothing
public import ERH.PrimeEstimate.StepBoxEntropy
public import ERH.PrimeEstimate.TiledWindowSums

/-! Combines profile-swap averaging and shear invariance with projection, cancellation, and quantitative error bounds for a theta step. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone
namespace PairedProfileSymmetry

/-- Takes the pointwise arithmetic mean of two digit profiles. -/
def averageDigitProfile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => (a i μ + c i μ) / 2

theorem bounded_decreasing_profile_const_smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) : IsBoundedDecreasingDigitProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp 
    bound
  · simp 
    bound
  simp_all

theorem bounded_profile_average {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) :
    IsBoundedDecreasingDigitProfile n (averageDigitProfile a c) := by
  obtain ⟨ham, ⟨A, hA⟩, hVectorSupportBound, hProfileSupportedBelowLength⟩ := ha
  obtain ⟨hSecondBasisCoordinateEq, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ((ham m).add (hSecondBasisCoordinateEq m)).div_const 2, ⟨(A + C) / 2, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold averageDigitProfile
    bound
  · unfold averageDigitProfile
    bound
  · funext μ
    simp_all [averageDigitProfile]

section ShuktaAnalyticData
variable (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

private theorem multidigit_assembly_eq_core_image {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ → ℝ → ℝ≥0)
    E :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P hP) n a fun o α => E α o) := by
  unfold ShuktaAnalyticData.assembleDigitBox Cone.assembleDigitBox ShuktaAnalyticData.specialFiberDigitFiltration
  simp [dif_pos hP]
  rw [level_slice_finset_box_sum]

/-- When the second profile is dominated by the first, shearing the second coordinate preserves the paired assembly. -/
theorem pair_assembly_ordered_shear_eq {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hca : ∀ m μ, c m μ ≤ a m μ) {E₀ E₁ : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => ![E₀, E₁] α o)
    (β : (ZMod ((P : ℕ) ^ n))ˣ) (χ : ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n ![a, c] ![E₀, fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + χ * E₀ o] = w.assembleDigitBox P n ![a, c] ![E₀, E₁] := by
  rw [multidigit_assembly_eq_core_image w hP, multidigit_assembly_eq_core_image w hP]
  congr 1
  have hA : ∀ α, IsBoundedDecreasingDigitProfile n (![a, c] α) := by
    simp_all
  convert (Cone.digit_box_eq_of_dominated_shear (w.sys P hP) hA (α := 1) (γ := 0) (by decide) 0
    (fun m μ _ => by simp_all) β χ hE) using 2
  funext o α
  fin_cases α <;> simp [Function.update]

theorem pair_assembly_swap_coordinates (a c : ℕ → ℝ → ℝ≥0) (F₀ F₁ : DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n ![a, c] ![F₀, F₁] = w.assembleDigitBox P n ![c, a] ![F₁, F₀] := by
  unfold ShuktaAnalyticData.assembleDigitBox
  rw [fin_two_filtration_convolution, fin_two_filtration_convolution]
  exact cone_box_comm _ _

/-- The half-weighted box sum of a pair assembly and its profile swap is the assembly with both profiles averaged. -/
theorem half_box_swapped_pair_eq_average {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {F : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hF : IsLocallyUniform fun o α => F α o) :
    (1 / 2 : ℝ≥0) • w.assembleDigitBox P n ![a, c] F ⊞₂ (1 / 2 : ℝ≥0) • w.assembleDigitBox P n ![c, a] F =
      w.assembleDigitBox P n ![averageDigitProfile a c, averageDigitProfile a c] F := by
  have hA : ∀ α, IsBoundedDecreasingDigitProfile n (![a, c] α) := by
    simp_all
  have hB : ∀ α, IsBoundedDecreasingDigitProfile n (![c, a] α) := by
    simp_all
  rw [multidigit_assembly_eq_core_image w hP, multidigit_assembly_eq_core_image w hP, multidigit_assembly_eq_core_image w hP, ← Core.core_map_smul, ← Core.core_map_smul, ← Core.core_map_box,
    ← Cone.assemble_digit_box_smul (w.sys P hP) hA _ hF, ← Cone.assemble_digit_box_smul (w.sys P hP) hB _ hF]
  rw [← (Cone.assemble_digit_box_add (w.sys P hP) (A := (1 / 2 : ℝ≥0) • ![a, c]) (B := (1 / 2 : ℝ≥0) • ![c, a])
    (fun α => bounded_decreasing_profile_const_smul (hA α) _) (fun α => bounded_decreasing_profile_const_smul (hB α) _) hF)]
  congr 2
  funext α i μ
  fin_cases α <;> simp [averageDigitProfile] <;> ring

end ShuktaAnalyticData


end PairedProfileSymmetry
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone
namespace PairedProfileSymmetry


theorem fin_two_family_eq_pair {X : Type} (F : Fin 2 → X) : F = ![F 0, F 1] := by
  funext α
  fin_cases α <;> rfl

/-- Adds a unit multiple of the second coordinate to the first and negates the second coordinate. -/
def add_scaled_second_neg_equiv {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![(β : ZMod m) * x 1 + 1 * x 0, -x 1]
  invFun y := ![y 0 + (β : ZMod m) * y 1, -y 1]
  left_inv x := by
    funext α
    fin_cases α <;> simp <;> ring
  right_inv y := by
    funext α
    fin_cases α <;> simp <;> ring

/-- Keeps the first coordinate and replaces the second by the first plus a unit multiple of the second. -/
def firstAddScaledSecondEquiv {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![x 0, (β : ZMod m) * x 1 + 1 * x 0]
  invFun y := ![y 0, ((β⁻¹ : (ZMod m)ˣ) : ZMod m) * (y 1 - y 0)]
  left_inv x := by
    funext α
    fin_cases α <;> simp [← mul_assoc]
  right_inv y := by
    funext α
    fin_cases α <;> simp [← mul_assoc]




end PairedProfileSymmetry
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem closed_ball_is_geodesically_convex {X : Type*} [MetricSpace X] [CompleteCAT0Space X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    CompleteCAT0Space.IsNonemptyClosedGeodesicConvex (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := CompleteCAT0Space.dist_sq_geodesic_interpolate_le y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]
    bound
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]
    bound
  have hPositiveOrNonneg := ht.1
  have hAlmostEverywhereCondition := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := by positivity
  rw [dist_comm]
  nlinarith

/-- The distance between two assemblies of the same profiles is controlled by coordinate disagreement, the profile cap, and the entropy modulus. -/
private theorem multidigit_dist_le_mismatch_modulus {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {ϱ : ℝ≥0}
    (hShiftNonneg : ∀ α i μ, A α i μ ≤ ϱ) {F F' : DigitSampleSpace → σ → ZMod (p ^ n)} (hF : IsLocallyUniform F) (hF' : IsLocallyUniform F') {τ'' : ℝ}
    (hτ : ∀ α, uniformEventProb (fun o => F o α ≠ F' o α) ≤ τ'') :
    dist (Cone.assembleDigitBox exteriorLabel n A F) (Cone.assembleDigitBox exteriorLabel n A F') ≤
      4 * ϱ * Fintype.card σ * entropyMismatchRadius τ'' (n * Real.log p) := by
  have hu := (locally_uniform_pi_iff (E := fun α o => F o α)).1 hF
  have hu' := (locally_uniform_pi_iff (E := fun α o => F' o α)).1 hF'
  have hPointwiseTermControl : ∀ α, dist (assemblePrimePowerDigitFiltration exteriorLabel n (A α) fun o => F o α) (assemblePrimePowerDigitFiltration exteriorLabel n (A α) fun o => F' o α) ≤
      4 * ϱ * entropyMismatchRadius τ'' (n * Real.log p) := by
    intro α
    have hm := Cone.dist_assemble_le_sqrt_diff_entropy (S := exteriorLabel) (hA α) (ϱ := ϱ) (fun μ _ => hShiftNonneg α 0 μ) (hu.1 α) (hu'.1 α)
    refine hm.trans ?_
    gcongr
    have hloc : Loc fun o => F o α - F' o α :=
      ((hu.1 α).1.commonRefinement (hu'.1 α).1).comp fun x => x.1 - x.2
    have hH := entropy_le_of_prob_ne_constant hloc 0
    rw [(DigitProbabilityLemmas.fin_prob_congr fun o => sub_ne_zero), ZMod.card, Nat.cast_pow, Real.log_pow] at hH
    have h0 := DigitProbabilityLemmas.uniform_event_prob_nonneg (fun o => F o α ≠ F' o α)
    have h1 := DigitProbabilityLemmas.finite_entropy_formula (fun o => F o α ≠ F' o α)
    have hb := bin_entropy_le_three_mul_rpow h0 h1
    have hr : (uniformEventProb fun o => F o α ≠ F' o α) ^ ((3 : ℝ) / 4) ≤ τ'' ^ ((3 : ℝ) / 4) :=
      by bound
    have hl : 0 ≤ (n : ℝ) * Real.log p :=
      by positivity
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
  calc dist (Cone.assembleDigitBox exteriorLabel n A F) (Cone.assembleDigitBox exteriorLabel n A F')
      ≤ ∑ α ∈ Finset.univ, dist (assemblePrimePowerDigitFiltration exteriorLabel n (A α) fun o => F o α) (assemblePrimePowerDigitFiltration exteriorLabel n (A α) fun o => F' o α) :=
        dist_finset_box_fold_le_sum _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * entropyMismatchRadius τ'' (n * Real.log p) :=
        by bound
    _ = 4 * ϱ * Fintype.card σ * entropyMismatchRadius τ'' (n * Real.log p) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring


end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem ShuktaAnalyticData.multidigit_assembly_as_core_level_slice (w : ShuktaAnalyticData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P h7) n a fun o α => E α o) := by
  unfold ShuktaAnalyticData.assembleDigitBox Cone.assembleDigitBox
  rw [level_slice_finset_box_sum]
  simp [ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos h7]

/-- Joint uniformity of a family on a sum type gives uniformity of both subfamilies and independence between them. -/
theorem uniform_sum_family_split {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m} {E' : σ' → DigitSampleSpace → ZMod m}
    (h : IsLocallyUniform fun o α => Sum.elim E E' α o) :
    IsLocallyUniform (fun o α => E α o) ∧ IsLocallyUniform (fun o α => E' α o) ∧ Indep (fun o α => E α o) (fun o α => E' α o) :=
  locally_uniform_pair_iff.1 (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)))

section Core
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}

/-- A partition projection discards the assembly of the extra coordinates when they are independent of the partition and retained coordinates. -/
theorem project_sum_assembly_drop_indep {A : σ → ℕ → ℝ → ℝ≥0} {A' : σ' → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α))
    (hA' : ∀ α, IsBoundedDecreasingDigitProfile n (A' α)) {E : σ → DigitSampleSpace → ZMod (p ^ n)} {E' : σ' → DigitSampleSpace → ZMod (p ^ n)}
    (hU : IsLocallyUniform fun o α => Sum.elim E E' α o) {Γ : Type} {V : DigitSampleSpace → Γ}
    (hi : Indep (fun o α => E' α o) (commonRefinement V fun o α => E α o)) :
    projFixedOverVariable V (Cone.assembleDigitBox exteriorLabel n (Sum.elim A A') fun o α => Sum.elim E E' α o) =
      projFixedOverVariable V (Cone.assembleDigitBox exteriorLabel n A fun o α => E α o) := by
  obtain ⟨hE, hPointwiseCompatibility, -⟩ := uniform_sum_family_split hU
  rw [Cone.assemble_digit_box_sum_index exteriorLabel (by
    simp_all) hU, MetricCone.cone_box_comm]
  exact proj_box_eq_proj_right_of_indep hi (fun ω ω' h => congrArg Prod.fst h) ((Cone.digit_box_replication_family exteriorLabel hA').replication_bound _ hPointwiseCompatibility)
    (Cone.digit_box_stabilizer_fixed exteriorLabel hA' hPointwiseCompatibility) ((Cone.digit_box_stabilizer_fixed exteriorLabel hA hE).mono fun ω ω' h => congrArg Prod.snd h)


end Core

theorem projection_sampling_error_le_inv_sq {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) {k : ℝ} (hk : k ≤ S⁻¹ ^ 4) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) + k ≤ S⁻¹ ^ 2 := by
  have hS0 : 0 < S := by linarith
  have hNormOrOrbitWitness : 4 * S ^ 5 ≤ Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by
    rw [show 4 * S ^ 5 = Real.sqrt ((4 * S ^ 5) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : S ^ 20 * (S⁻¹ ^ 9 / 2) ≤ (N : ℝ) * (S⁻¹ ^ 9 / 2) :=
      by simp_all
    have h2 : S ^ 20 * (S⁻¹ ^ 9 / 2) = S ^ 10 * S / 2 := by
      field_simp
    nlinarith
  have h3 : 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) ≤ S⁻¹ ^ 2 / 2 := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hNormOrOrbitWitness)]
    calc 2 * S ^ 3 = S⁻¹ ^ 2 / 2 * (4 * S ^ 5) := by grind
      _ ≤ S⁻¹ ^ 2 / 2 * Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by gcongr
  have hPositiveOrNonneg := inv_pos.2 hS0
  have hAlmostEverywhereCondition : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]
                                                        bound
  have h4 : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 / 2 := by
    have h7 : S⁻¹ ^ 7 ≤ 1 / 100 := le_trans (pow_le_of_le_one hPositiveOrNonneg.le (by linarith) (by norm_num)) hAlmostEverywhereCondition
    have h2 : S⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith
  linarith


/-- Regular scale parameters imply the listed growth, inverse-power, sample-size, and prime-weight bounds. -/
theorem regular_scale_numeric_bounds {ω : PrimeWeightDistribution} {S G : ℝ} (h : ShiftScaleData ω S G) :
    0 < S ∧ 1 ≤ G ∧ 100 ≤ G ^ 2 ∧ 1 / G ^ 2 ≤ S⁻¹ ^ 9 / 2 ∧ S ^ 3 ≤ G ^ 2 ∧ 4 * G ≤ G ^ 2 ∧
      2 * S ^ 20 ≤ G ^ 2 ∧ (G ^ 2) ^ 140 ≤ ω.Λ := by
  obtain ⟨hS, hFirstWitnessProperty, -, hΛ⟩ := h
  have hS0 : 0 < S := by linarith
  have hScalePowersLeGrowth : ∀ k ≤ 50, S ^ k ≤ G := fun k hk => le_trans (pow_le_pow_right₀ (by linarith) hk) hFirstWitnessProperty
  have hBaseScaleLeGrowth : S ≤ G := by simpa using hScalePowersLeGrowth 1 (by norm_num)
  have hIntegrandFormula : 1 ≤ G := by linarith
  have hMeasurableRepresentativeEq : G ≤ G ^ 2 := by nlinarith
  have hTwiceNinthPowerLeTenth : 2 * S ^ 9 ≤ S ^ 10 := by
    nlinarith [pow_pos hS0 9]
  refine ⟨hS0, hIntegrandFormula, by nlinarith, ?_, le_trans (hScalePowersLeGrowth 3 (by norm_num)) hMeasurableRepresentativeEq, by nlinarith,
    le_trans (by
    nlinarith [pow_pos hS0 20]) (le_trans (hScalePowersLeGrowth 21 (by norm_num)) hMeasurableRepresentativeEq), ?_⟩
  · have hp : 0 < 2 * S ^ 9 := by positivity
    calc 1 / G ^ 2 ≤ 1 / (2 * S ^ 9) := one_div_le_one_div_of_le hp (by grind)
      _ = S⁻¹ ^ 9 / 2 := by field_simp
  · calc (G ^ 2) ^ 140 = G ^ 280 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hIntegrandFormula (by norm_num)
      _ ≤ ω.Λ := hΛ

theorem uniform_sampling_error_le_inv_scale {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt N ≤ 1 / S := by
  have hS0 : 0 < S := by linarith
  have hNormOrOrbitWitness : S ^ 10 ≤ Real.sqrt N := by
    rw [show S ^ 10 = Real.sqrt ((S ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    bound
  have hsq := lt_of_lt_of_le (by positivity) hNormOrOrbitWitness
  have h1 : 2 * S ^ 3 / Real.sqrt N ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ hsq (by positivity)]
    have hTerminalRelation : 4 ≤ S ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 6)
    nlinarith
  have h2 : S⁻¹ ^ 9 / 2 ≤ 1 / (2 * S) := by
    have hPositiveOrNonneg := inv_pos.2 hS0
    have : S⁻¹ ^ 9 ≤ S⁻¹ := pow_le_of_le_one hPositiveOrNonneg.le (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have e : 1 / (2 * S) = S⁻¹ / 2 := by field_simp
    linarith
  have e : 1 / S = 1 / (2 * S) + 1 / (2 * S) := by ring
  linarith

/-- A uniform penalty on exceptional primes increases the weighted sum by at most that penalty times the exceptional weight bound. -/
theorem weighted_sum_add_exception_penalty_le (ω : PrimeWeightDistribution) {f : Nat.Primes → ℝ} {Q : Nat.Primes → Prop} [DecidablePred Q]
    {C ε c : ℝ} (hC : 0 ≤ C) (hQ : ω.HasSmallExceptionalPrimeWeight ε Q) :
    ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) ≤ ∑ P ∈ ω.S, ω.w P * f P + c + C * ε := by
  have hsum : ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) =
      ∑ P ∈ ω.S, ω.w P * f P + c * ∑ P ∈ ω.S, ω.w P + ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    field_simp
  have hExceptionalPrimeEstimate : ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) ≤ C * ε := by
    calc ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C)
        ≤ ∑ P ∈ ω.S, C * (if ¬ Q P then ω.w P else 0) := by
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hq : Q P
          · simp_all
          · simp [mul_comm]
      _ = C * ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) := by rw [Finset.mul_sum]
      _ ≤ C * ε := mul_le_mul_of_nonneg_left (by
    unfold PrimeWeightDistribution.HasSmallExceptionalPrimeWeight at hQ
    rw [Finset.sum_filter] at hQ
    convert hQ) hC
  rw [hsum, ω.prime_weights_sum_one, mul_one]
  linarith

theorem uniform_dependent_pair_fst {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {E : (α : σ) → DigitSampleSpace → Γ α}
    {Q : (α : σ) → DigitSampleSpace → Δ α} (h : IsLocallyUniform fun o α => (E α o, Q α o)) : IsLocallyUniform fun o α => E α o :=
  DigitProbabilityLemmas.locally_uniform_fst_of_pair (E := fun o α => E α o) (E' := fun o α => Q α o)
    (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.arrowProdEquivProdArrow σ Γ Δ))

theorem uniform_sum_family_of_indep {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m} {E' : σ' → DigitSampleSpace → ZMod m}
    (h : IsLocallyUniform fun o α => E α o) (h' : IsLocallyUniform fun o α => E' α o)
    (hi : Indep (fun o α => E α o) (fun o α => E' α o)) : IsLocallyUniform fun o α => Sum.elim E E' α o := by
  convert (DigitProbabilityLemmas.locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨h, h', hi⟩) (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)).symm) using 1
  aesop



end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone Shukta.DigitFiltrations.DigitProbabilityLemmas
namespace PairedProfileSymmetry

/-- Identifies the two indices of Fin two with the two summands of a sum of unit types. -/
def finTwoUnitSumEquiv : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl


end PairedProfileSymmetry
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ThetaStepEstimates
open Shukta Shukta.DigitFiltrations MetricCone







theorem log_shift_radius_le_two_hundred_sq {S G σ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (hRegularGrowthScaleBound : Real.log G ≤ S) (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) :
    40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 ≤ 200 * S ^ 2 := by
  have hScalePositive : 0 < σ := by linarith
  have hl : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul hScalePositive.ne' (by positivity), Real.log_pow]
    simp
  have hls := Real.log_le_sub_one_of_pos hScalePositive
  nlinarith




private lemma scale_power_absorption_bounds {S : ℝ} (hS : 100 ≤ S) :
    100 * S ≤ S ^ 2 ∧ 100 * S ^ 2 ≤ S ^ 3 ∧ 100 * S ^ 3 ≤ S ^ 4 ∧ 4 * 10 ^ 4 * S ^ 5 ≤ S ^ 10 := by
  have hSecondDerivedBound : S ^ 4 = S * S ^ 3 := by ring
  have hScalePowerComparison := pow_le_pow_left₀ (by norm_num) hS 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · rw [hSecondDerivedBound]
    bound
  nlinarith

/-- The cubed growth parameter controls the tolerances, height, total range and degree required for the shifted node construction. -/
theorem shift_parameters_le_cube {S G σ t₀ lam k ρ₀ B : ℝ} {Hn : ℕ} (hS : 100 ≤ S) (hFirstWitnessProperty : S ^ 50 ≤ G)
    (hRegularGrowthScaleBound : Real.log G ≤ S) (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) (hScaledSizeComparison : Real.log Hn ≤ S) (hk : 0 ≤ k) (hNodeCountLeG : k ≤ G)
    (ht₀ : 1 ≤ t₀) (node_count_mul_scale_le_prime : k * t₀ = lam) (hLambdaLeG : lam ≤ G) (hFourLeShiftRadius : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B)
    (hB : B ≤ G) :
    100 ≤ G ^ 3 ∧ 1 / G ^ 3 ≤ S⁻¹ ^ 10 ∧ S⁻¹ ^ 10 ≤ 1 ∧ Real.log Hn ≤ G ^ 3 ∧
      k * (t₀ * (S ^ 3 + ρ₀) + 3) ≤ G ^ 3 ∧
      lam * (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  obtain ⟨p2, hFirstComponentRelation, hSecondComponentBound, hThousandLeScalePower⟩ := scale_power_absorption_bounds hS
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hScalePowTenBound : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hFirstWitnessProperty
  have hFourthLeTenth : S ^ 4 ≤ S ^ 10 := by nlinarith
  have hIntegrandFormula : (1 : ℝ) ≤ G := by linarith
  have hRequiredSideCondition : (0 : ℝ) < G := by linarith
  have hGLeCube : G ≤ G ^ 3 := by bound
  have hGroupVolumeUpper : 100 * G ≤ G ^ 2 := by
    nlinarith
  have hCubeEqMulSq : G ^ 3 = G * G ^ 2 := by ring
  have hGrowthLogNonneg := Real.log_nonneg hIntegrandFormula
  refine ⟨by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [inv_pow, ← one_div]
    bound
  · bound
  · nlinarith
  · have h1 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * S ^ 4 * S :=
      by nlinarith
    rw [hCubeEqMulSq]
    exact mul_le_mul hLambdaLeG (by
      linarith) (by positivity) hRequiredSideCondition.le



/-- The scale separation hypotheses control the averaging loss, exceptional prime weight, approximation error and resulting range. -/
theorem theta_step_error_bounds {S G o t₀ lam k ρ₀ : ℝ} (hS : 100 ≤ S) (hFirstWitnessProperty : S ^ 50 ≤ G) (ho : o ≤ S⁻¹ ^ 8)
    (ht₀ : S ^ 4 ≤ t₀) (hInitialStepLeLambda : t₀ ≤ lam) (hk : 0 ≤ k) (hNodeCountLeG : k ≤ G) (hErrorRadiusGeFour : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ 1 / S ∧ 2 * k * G⁻¹ ^ 2 + S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 ≤ S⁻¹ ^ 2 ∧ S ^ 3 + ρ₀ + 5 ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  set x : ℝ := S⁻¹ with hScalarArgumentDef
  have hx0 : 0 < x := by simp_all
  have hx : x ≤ 1 / 100 := by
    rw [hScalarArgumentDef, ← one_div]
    bound
  have hScaleMulInvEqOne : S * x = 1 := by grind
  have hScalePowFiftyBound : 0 < S ^ 50 := by positivity
  have hRequiredSideCondition : 0 < G := lt_of_lt_of_le hScalePowFiftyBound hFirstWitnessProperty
  have hIntegrability : G⁻¹ ≤ x ^ 50 := by
    rw [hScalarArgumentDef, inv_pow]
    bound
  have hInvGNonneg : 0 ≤ G⁻¹ := by positivity
  have hFourthPowerScaleComparison : 0 < S ^ 4 := by positivity
  have hPositiveOrNonneg : 0 < t₀ := lt_of_lt_of_le hFourthPowerScaleComparison ht₀
  have hti : t₀⁻¹ ≤ x ^ 4 := by
    rw [hScalarArgumentDef, inv_pow]
    bound
  have hli : lam⁻¹ ≤ x ^ 4 := (inv_anti₀ hPositiveOrNonneg hInitialStepLeLambda).trans hti
  have hIntersectionBasisIndependent : 0 ≤ lam⁻¹ := by bound
  have hPowerBudgetComparison : S ^ 3 + 201 * S ^ 2 + 6 ≤ S ^ 7 := by
    have h2 : S ^ 2 * 100 ≤ S ^ 2 * S := by
      simp_all
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hK0 : 0 ≤ 1 + (S ^ 3 + ρ₀ + 5 + S ^ 2) := by positivity
    have h1 :=
      mul_le_mul_of_nonneg_left ho hK0
    have h3 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 ≤ S ^ 7 * x ^ 8 :=
      by bound
    have h4 : S ^ 7 * x ^ 8 = x := by
      grind
    grind
  · have h1 : 2 * k * G⁻¹ ^ 2 ≤ 2 * G⁻¹ := by
      have hKMulInvGLeOne : k * G⁻¹ ≤ 1 := by
        bound
      nlinarith
    have h3 : 2 * x ^ 50 + x ^ 10 ≤ x ^ 9 := by
      have hInverseNinthPowerBound : 0 < x ^ 9 := by positivity
      have hExponentFortyComparison : x ^ 40 ≤ 1 := by bound
      have hPowFortyOneBound : x ^ 41 ≤ x := by
        nlinarith
      nlinarith
    linarith
  · have h1 : 4 * G⁻¹ ^ 2 ≤ 4 * x ^ 100 := by
      nlinarith
    have h2 : 2 / t₀ ≤ 2 * x ^ 4 := by
      grind
    have h3 : lam⁻¹ * x ^ 10 ≤ x ^ 14 := by
      have : lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := by simp_all
      linarith
    have h4 : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 ≤ x ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      have a1 : x ^ 98 ≤ x := by
        calc x ^ 98 = x * x ^ 97 := by ring
          _ ≤ x * 1 := by bound
          _ = x := by ring
      have a2 : x ^ 12 ≤ x := by
        calc x ^ 12 = x * x ^ 11 := by ring
          _ ≤ x * 1 := by bound
          _ = x := by ring
      have e : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 = x ^ 2 * (4 * x ^ 98 + 2 * x ^ 2 + x ^ 12) := by ring
      rw [e]
      have : 4 * x ^ 98 + 2 * x ^ 2 + x ^ 12 ≤ 1 := by nlinarith
      nlinarith
    linarith
  linarith


end ShuktaAnalysis.ThetaStepEstimates
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace IsSplitCodimOne


variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]


private theorem uniform_event_prob_mono {A B : DigitSampleSpace → Prop} (h : ∀ o, A o → B o) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono fun o ho => h o ho

private theorem event_prob_or_le_add (A B : DigitSampleSpace → Prop) : uniformEventProb (fun o => A o ∨ B o) ≤ uniformEventProb A + uniformEventProb B :=
  measureReal_union_le {ω | A ω} {ω | B ω}















theorem uniform_prob_ne_triangle {Γ : Type} (A B C : DigitSampleSpace → Γ) :
    uniformEventProb (fun o => A o ≠ C o) ≤ uniformEventProb (fun o => A o ≠ B o) + uniformEventProb (fun o => C o ≠ B o) := by
  refine le_trans (uniform_event_prob_mono (B := fun o => A o ≠ B o ∨ C o ≠ B o) fun o ho => ?_) (event_prob_or_le_add _ _)
  grind


end IsSplitCodimOne
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]










end ShuktaAnalysis
end
end
end
