module

public import ERH.Amplification.Windows.InterpolationScales
public import Mathlib
import Shukta.DigitFiltration.Windows.SmallBiasCones
public import Mathlib.Analysis.Complex.ExponentialBounds
public import ERH.PrimeEstimate.TiledWindowSums
public import Shukta.DigitFiltration.Analysis.ProfileInterlacing

/-! Constructs bounded interlaced digit profiles and estimates projective node scores using fixed points and Frobenius factorization. -/

@[expose] public section
noncomputable section
namespace ShuktaAnalysis

namespace ShiftDigitProfiles
open MeasureTheory ShiftedProfileRecurrence ShuktaAnalysis.PointwiseShiftProfile
open scoped NNReal














variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private lemma measurable_shift_profile_parameters (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    (Measurable fun μ => shortScaleRatio t μ) ∧ (Measurable fun μ => longScaleRatio lam μ) ∧
      ∀ i, Measurable fun μ => realProfileSlice om μ i :=
  ⟨measurable_const.min ((measurable_id'.max measurable_const).div_const t),
    (measurable_id'.max measurable_const).div_const lam, fun i => (h.prefixAggregate.1 i).coe_nnreal_real⟩

private lemma long_scale_pos (h : HasShiftProfileConditions t lam e S k i₀ n om) : 0 < lam := by
  rw [h.long_scale_eq_count_mul_short]
  exact mul_pos (Nat.cast_pos.2 h.k_pos) h.interval_scale_pos

private lemma adjacent_profile_increment_le_one (h : HasShiftProfileConditions t lam e S k i₀ n om) (μ : ℝ) : adjacentProfileIncrement t lam μ ≤ 1 := by
  have := div_nonneg (le_max_right μ 0) (long_scale_pos h).le
  unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio
  grind


private lemma bounded_decreasing_integer_step {g : ℝ → ℕ → ℝ} (N : ℕ) (h : HasShiftProfileConditions t lam e S k i₀ n om)
    (hm : (Measurable fun μ => shortScaleRatio t μ) → (Measurable fun μ => longScaleRatio lam μ) →
      (∀ i, Measurable fun μ => realProfileSlice om μ i) → ∀ i, Measurable fun μ => g μ i)
    (hB : ∀ {μ}, IsAdmissible e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      (∀ i, realProfileSlice om μ i ≤ S) → ∀ i, g μ i ≤ S + 1 + n)
    (hmono : ∀ {μ}, IsAdmissible e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      ∀ i, g μ (i + 1) ≤ max (g μ i) 0)
    (hz : ∀ {μ}, IsAdmissible e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      ∀ {i}, N ≤ i → g μ i = 0) :
    IsBoundedDecreasingDigitProfile N fun i μ => if 0 < μ then (g μ i).toNNReal else 0 := by
  obtain ⟨hA, hP, hW⟩ := measurable_shift_profile_parameters h
  refine ⟨fun i => Measurable.ite (measurableSet_lt measurable_const measurable_id) (hm hA hP hW i).real_toNNReal
    measurable_const, ⟨(S + 1 + n).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => funext fun μ => ?_⟩ <;>
    dsimp only <;> split_ifs with hμ
  · exact Real.toNNReal_le_toNNReal (hB (pointwise_shift_conditions_of_profile h hμ) (h.profile_height_le_scale · μ) i)
  · simp
  · exact max_le (hmono (pointwise_shift_conditions_of_profile h hμ) i) (le_max_right _ _)
  · simp
  · simp [hz (pointwise_shift_conditions_of_profile h hμ) hi]
  simp

private lemma coe_integer_step_le_of_bound {f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ} (h : HasShiftProfileConditions t lam e S k i₀ n om) {i : ℕ} {μ : ℝ}
    (hB : IsAdmissible e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      (∀ i, realProfileSlice om μ i ≤ S) → ∀ i, f e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) i ≤ S + 1 + n) :
    (integerStep f t lam e om i μ : ℝ) ≤ S + n + 2 := by
  have := (om 0 μ).2.trans (h.profile_height_le_scale 0 μ)
  unfold integerStep
  split_ifs with hμ
  · exact max_le (by linarith [hB (pointwise_shift_conditions_of_profile h hμ) (h.profile_height_le_scale · μ) i]) (by positivity)
  positivity







end ShiftDigitProfiles

namespace ShiftProfilePairing
open MeasureTheory Shukta Shukta.DigitFiltrations
open scoped NNReal


variable {f g : ℝ → ℝ}












end ShiftProfilePairing

namespace ProjectiveNodeScores
open Polynomial Shukta Shukta.DigitFiltrations

section Field
variable {k : Type} [Field k]






end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]

private theorem polynomial_frobenius_pow_eq_expand f (i : ℕ) : f ^ p ^ i = expand (ZMod p) (p ^ i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, ← ZMod.expand_card, ← expand_mul, mul_comm]





end Frobenius

end ProjectiveNodeScores
namespace ProjectiveNodeScores
open Polynomial Filter Topology Shukta Shukta.DigitFiltrations
open scoped NNReal

variable {p : ℕ} [Fact p.Prime]






variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)






/-- With at least three nodes and total uniform weight at most two, the uniform limit score is bounded by node count divided by the prime. -/
theorem uniform_limit_score_le_card_div_prime (hk : 3 ≤ N.card) {w : ℝ≥0} (hw : N.card * (w : ℝ) ≤ 2) :
    (uniformLimitScore N w : ℝ) ≤ N.card / p := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1p : (1 : ℝ) ≤ p := by aesop
  have hk' : (3 : ℝ) ≤ N.card := by simp_all
  refine UniformWeightBounds.uniform_limit_le_of_score_bound N w (c := 0) fun e f g hc => ?_
  have hq : (0 : ℝ) < (p : ℝ) ^ e := by simp_all
  have hm : 0 ≤ (N.card : ℝ) / p * (p : ℝ) ^ e := by positivity
  rw [add_zero]
  by_cases hD : polynomialPairNatDegree f g = 0
  · have h0 := (Int.cast_le (R := ℝ)).2 (UniformWeightBounds.uniform_score_le_of_degree_zero (UniformWeightBounds.realizeFiltration p w e) N hc hD)
    push_cast at h0
    nlinarith
  obtain ⟨r, f₀, g₀, rfl, rfl, hc₀, hW, hD0, -, -, -⟩ := exists_frobenius_root_pair hc hD
  have hpr := pow_pos hp0 r
  rcases le_or_gt e r with h | h
  · have c2 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_weight_sum (fun _ => UniformWeightBounds.realizeFiltration p w e) N r f₀ g₀)
    push_cast [Finset.sum_const, nsmul_eq_mul] at c2
    have : (1 : ℝ) ≤ polynomialPairNatDegree f₀ g₀ := by simp_all
    linarith [mul_le_mul_of_nonneg_left (UniformWeightBounds.uniform_weight_le_prime_pow_mul p w e) (Nat.cast_nonneg (α := ℝ) N.card), mul_le_mul_of_nonneg_left hw hq.le,
      mul_le_mul_of_nonneg_left this hpr.le, pow_le_pow_right₀ h1p h]
  · have c1 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_card_sub_two (fun _ => UniformWeightBounds.realizeFiltration p w e) N (r := r) hc₀ hW)
    push_cast at c1
    have : (p : ℝ) ^ r * p ≤ (p : ℝ) ^ e := pow_le_pow_right₀ h1p h
    rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
    nlinarith

open MeasureTheory




end ProjectiveNodeScores

open MeasureTheory Shukta Shukta.DigitFiltrations MetricCone
open scoped NNReal
section
open CompleteCAT0Space

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense] (I₀ : Finset RichIndex)


variable {I₀}

private theorem support_fixed_set_closed_convex : IsNonemptyClosedGeodesicConvex {y : W.M.F | IsFixedOverVariable (restrictDigitCoordinates I₀) y} :=
  IsBoxCone.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I₀)).1 (fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I₀)).2




variable {g : DigitRenamingGroup}





private theorem scaled_translated_support_box_cancel (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) (θ : ℝ≥0) :
    θ • (g • digitSupportComplement W I₀) ⊞₂ θ • kernelPartitionFiltration W (restrictDigitCoordinates I₀) = 0 := by
  rw [← smul_box_distrib, cone_box_comm, partition_opposite_translated_support hg, MetricCone.smul_cone_origin]

private theorem fixed_mem_scaled_support_flat (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) (θ : ℝ≥0) :
    FlatLocus (θ • (g • digitSupportComplement W I₀)) (θ • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) u := by
  show conePairing u _ + conePairing u _ = 0
  rw [cone_pairing_smul_right, cone_pairing_smul_right, ← mul_add]
  exact mul_eq_zero_of_right _ (fixed_mem_translated_support_flat hg hu).symm





end
section
open CompleteCAT0Space PolynomialFiltrations
open scoped BigOperators

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {SecondLabelType : Type} [Fintype SecondLabelType]

/-- A tuple is valid when its classes are distinct and all belong to the specified set. -/
def IsValidClassTuple (cls : SecondLabelType → OnePoint K) (A : Set (OnePoint K)) {k : ℕ} (x : Fin k → SecondLabelType) : Prop :=
  Function.Injective (cls ∘ x) ∧ ∀ j, cls (x j) ∈ A

open Classical in
/-- Constructs a Fourier kernel from the classes and filtration steps of a finite tuple. -/
def tupleClassFourierKernel (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) {k : ℕ} (x : Fin k → SecondLabelType) : FrobeniusFamilyFiltration p M :=
  complexPlaceFourierKernel p (Finset.univ.image (cls ∘ x)) fun v => if h : ∃ j, cls (x j) = v then indexedStep (x h.choose) else 0

open Classical in
/-- Selects a representative's filtration step at a represented class and returns zero outside the represented classes. -/
def stepAtIndexedClass {ι : Type} (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (y : ι → SecondLabelType) (v : OnePoint K) : DigitFiltration M :=
  if h : ∃ i, cls (y i) = v then indexedStep (y h.choose) else 0

open Classical in
/-- Constructs the Fourier kernel of a finite family of filtration steps indexed by their projective classes. -/
def indexedClassFourierKernel {ι : Type} [Fintype ι] (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (y : ι → SecondLabelType) : FrobeniusFamilyFiltration p M :=
  complexPlaceFourierKernel p (Finset.univ.image (cls ∘ y)) (stepAtIndexedClass cls indexedStep y)

variable {p}

theorem step_at_indexed_class_eq {ι : Type} {cls : SecondLabelType → OnePoint K} (indexedStep : SecondLabelType → DigitFiltration M) {y : ι → SecondLabelType}
    (hy : Function.Injective (cls ∘ y)) (i : ι) : stepAtIndexedClass cls indexedStep y (cls (y i)) = indexedStep (y i) := by
  have h : ∃ i', cls (y i') = cls (y i) := by simp
  rw [stepAtIndexedClass, dif_pos h, hy h.choose_spec]

open Classical in
/-- An injective class map allows the sum over the image to be written as a sum over the original indices. -/
theorem sum_indexed_steps_over_image {ι : Type} [Fintype ι] {cls : SecondLabelType → OnePoint K} (indexedStep : SecondLabelType → DigitFiltration M) {y : ι → SecondLabelType}
    (hy : Function.Injective (cls ∘ y)) (f : OnePoint K → DigitFiltration M → ℝ) :
    ∑ v ∈ Finset.univ.image (cls ∘ y), f v (stepAtIndexedClass cls indexedStep y v) = ∑ i, f (cls (y i)) (indexedStep (y i)) := by
  classical
  rw [Finset.sum_image (fun a _ b _ h => hy h)]
  exact Finset.sum_congr rfl fun i _ => by simp [step_at_indexed_class_eq indexedStep hy i]

open Classical in
theorem dist_indexed_kernel_erase_le {ι : Type} [Fintype ι] [DecidableEq ι] {cls : SecondLabelType → OnePoint K} (indexedStep : SecondLabelType → DigitFiltration M) {y : ι → SecondLabelType}
    (hy : Function.Injective (cls ∘ y)) (i₀ : ι) :
    dist (indexedClassFourierKernel p cls indexedStep y) (indexedClassFourierKernel p cls indexedStep fun i : {i // i ≠ i₀} => y i) ≤ radialNorm (indexedStep (y i₀)) := by
  classical
  set y' : {i // i ≠ i₀} → SecondLabelType := fun i => y i
  set N' := Finset.univ.image (cls ∘ y')
  have hnot : cls (y i₀) ∉ N' := fun h => by obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
                                             exact i.2 (hy hi)
  have hN : Finset.univ.image (cls ∘ y) = insert (cls (y i₀)) N' := by
    ext v
    simp only [N', Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    exact ⟨fun ⟨i, h⟩ => if hi : i = i₀ then .inl (hi ▸ h.symm) else .inr ⟨⟨i, hi⟩, h⟩, by aesop⟩
  have h0 : stepAtIndexedClass cls indexedStep y' (cls (y i₀)) = 0 := dif_neg fun ⟨i, h⟩ => i.2 (hy h)
  have e : ∀ ξ : FrobeniusFamilyFiltration p M, CompletedFamilyFiltration.divisorDegree (Finset.univ.image (cls ∘ y)) (stepAtIndexedClass cls indexedStep y') ξ = CompletedFamilyFiltration.divisorDegree N' (stepAtIndexedClass cls indexedStep y') ξ := fun ξ => by
    simp only [CompletedFamilyFiltration.divisorDegree, hN, Finset.sum_insert hnot, h0, CompletedFamilyFiltration.completed_filtration_pairing_zero, zero_add]
  have H' := projective_limit_is_objective_support p N' (stepAtIndexedClass cls indexedStep y')
  refine ((projective_limit_is_objective_support p _ _).dist_le_of_near_minimizers ⟨H'.fin, fun ξ hξ => (e ξ).trans_le (H'.le ξ hξ), (e _).trans H'.eq⟩).trans_eq ?_
  rw [hN, Finset.sum_insert hnot, h0, Finset.sum_eq_zero fun v hv => ?_, add_zero, step_at_indexed_class_eq indexedStep hy]
  · rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact (congrArg₂ dist (step_at_indexed_class_eq indexedStep hy i) (step_at_indexed_class_eq indexedStep (fun a b h => Subtype.ext (hy h)) i)).trans (dist_self _)

theorem expect_update_uniform_eq {Θ : Type} [Fintype Θ] [Nonempty Θ] {k : ℕ} (j : Fin k) (F : (Fin k → Θ) → ℝ) :
    (𝔼 x : Fin k → Θ, 𝔼 θ : Θ, F (Function.update x j θ)) = 𝔼 x : Fin k → Θ, F x := by
  classical
  let e : (Fin k → Θ) × Θ ≃ (Fin k → Θ) × Θ :=
    { toFun := fun q => (Function.update q.1 j q.2, q.1 j)
      invFun := fun q => (Function.update q.1 j q.2, q.1 j)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : (∑ q : (Fin k → Θ) × Θ, F (Function.update q.1 j q.2)) = ∑ q : (Fin k → Θ) × Θ, F q.1 :=
    Equiv.sum_comp e (fun q => F q.1)
  simp [Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul] at h1
  simp [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, h1]
  rw [← Finset.mul_sum]
  field_simp

theorem r3_tuple_eq {k : ℕ} (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (x : Fin k → SecondLabelType) :
    tupleClassFourierKernel p cls indexedStep x = indexedClassFourierKernel p cls indexedStep x := by
  unfold tupleClassFourierKernel indexedClassFourierKernel
  congr
  funext v
  congr

open Classical in
/-- The expected squared kernel norm on valid tuples is controlled by the expected score, the kernel correction, and a per-coordinate error. -/
theorem expect_kernel_norm_sq_le_score [Nonempty SecondLabelType] (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (A : Set (OnePoint K)) (k : ℕ)
    (Ψ : OnePoint K → FrobeniusFamilyFiltration p M → ℝ) {ℓ localPrime ε : ℝ} (node_prime_approx : ∀ θ, radialNorm (indexedStep θ) ≤ ℓ)
    (hΨ : ∀ s w w', Ψ s w - Ψ s w' ≤ localPrime * dist w w') (hAuxiliaryConstraint : 0 ≤ localPrime) (hε : 0 ≤ ε)
    (hyp : ∀ w : FrobeniusFamilyFiltration p M, radialNorm w ≤ k * ℓ → ∀ A' ⊆ A,
      (𝔼 θ, if cls θ ∈ A' then CompletedFamilyFiltration.asymptoticJetPairing (cls θ) (indexedStep θ) w - Ψ (cls θ) w else 0) ≤ ε) :
    (𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then radialNorm (tupleClassFourierKernel p cls indexedStep x) ^ 2 else 0) ≤
      (𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then
          (∑ j, Ψ (cls (x j)) (tupleClassFourierKernel p cls indexedStep x)) - (tupleClassFourierKernel p cls indexedStep x).degreeDefect else 0) +
        k * (ε + ℓ ^ 2 + ℓ * localPrime) := by
  classical
  simp [r3_tuple_eq]
  have hℓ := (radial_norm_nonneg _).trans (node_prime_approx (Classical.arbitrary _))
  set T : Fin k → (Fin k → SecondLabelType) → ℝ := fun j x =>
    CompletedFamilyFiltration.asymptoticJetPairing (cls (x j)) (indexedStep (x j)) (indexedClassFourierKernel p cls indexedStep x) - Ψ (cls (x j)) (indexedClassFourierKernel p cls indexedStep x) with hT
  have hj : ∀ j : Fin k, (𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then T j x else 0) ≤ ε + (ℓ ^ 2 + ℓ * localPrime) := fun j => by
    rw [← expect_update_uniform_eq j]
    refine (Finset.expect_le_expect fun x _ => ?_).trans_eq (Finset.expect_const Finset.univ_nonempty _)
    set w := indexedClassFourierKernel p cls indexedStep fun i : {i // i ≠ j} => x i
    set A' := cls '' {θ | IsValidClassTuple cls A (Function.update x j θ)}
    have hv : ∀ θ, IsValidClassTuple cls A (Function.update x j θ) ↔ cls θ ∈ A' := fun θ => ⟨fun h => ⟨θ, h, rfl⟩, fun ⟨θ', h, e⟩ => by
      have c : ∀ i, cls (Function.update x j θ' i) = cls (Function.update x j θ i) := by grind
      exact ⟨fun a b hab => h.1 ((c a).trans (hab.trans (c b).symm)), fun i => c i ▸ h.2 i⟩⟩
    refine (Finset.expect_le_expect fun θ _ => ?_).trans ((Finset.expect_add_distrib _ _ _).trans_le (add_le_add (hyp w ((norm_projective_support_eq_section_norm p _ _ OnePoint.infty).trans_le <| (norm_projective_conv_le_sum p _ _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ ℓ fun v _ => by unfold stepAtIndexedClass
                                                    simp_all).trans <| by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k))) A' fun _ ⟨θ, h, e⟩ => e ▸ by simpa using h.2 j) (Finset.expect_const Finset.univ_nonempty _).le))
    by_cases h : IsValidClassTuple cls A (Function.update x j θ)
    · rw [if_pos h, if_pos ((hv θ).1 h)]
      have hd : dist (indexedClassFourierKernel p cls indexedStep (Function.update x j θ)) w ≤ ℓ := by
        have := (dist_indexed_kernel_erase_le (p := p) indexedStep h.1 j).trans (node_prime_approx _)
        grind
      simp [hT]
      linarith [CompletedFamilyFiltration.completed_pairing_sub_le_family_dist (indexedClassFourierKernel p cls indexedStep (Function.update x j θ)) w (cls θ) (indexedStep θ), hΨ (cls θ) w (indexedClassFourierKernel p cls indexedStep (Function.update x j θ)), mul_le_mul (node_prime_approx θ) hd dist_nonneg hℓ, mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hd) hAuxiliaryConstraint]
    · rw [if_neg h, if_neg (mt (hv θ).2 h), zero_add]
      positivity
  rw [← sub_le_iff_le_add', ← Finset.expect_sub_distrib]
  calc _ = ∑ j, 𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then T j x else 0 := by
        rw [← Finset.expect_sum_comm]
        refine Finset.expect_congr rfl fun x _ => ?_
        by_cases hg : IsValidClassTuple cls A x
        · have H : CompletedFamilyFiltration.IsDegreeRealizingFiltration (Finset.univ.image (cls ∘ x)) (stepAtIndexedClass cls indexedStep x) (indexedClassFourierKernel p cls indexedStep x) :=
            projective_limit_is_objective_support p (Finset.univ.image (cls ∘ x)) (stepAtIndexedClass cls indexedStep x)
          rw [if_pos hg, if_pos hg, ← H.eq, CompletedFamilyFiltration.divisorDegree, sum_indexed_steps_over_image indexedStep hg.1 fun v z => CompletedFamilyFiltration.asymptoticJetPairing v z (indexedClassFourierKernel p cls indexedStep x)]
          simp_all
        simp_all
    _ ≤ ∑ _j : Fin k, (ε + (ℓ ^ 2 + ℓ * localPrime)) := by bound
    _ = _ := by simp 
                ring

end

section

open DigitProbabilityLemmas PrimeLocalFiltrationGeometry.PartitionEntropy in
/-- The coordinate, node, and complementary partition filtrations all satisfy the same logarithmic norm bound. -/
theorem interval_partitions_and_compl_norm_le {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates (tripleTensorSupport Y N'))) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ∧
      (∀ v : ℤ, radialNorm (kernelPartitionFiltration W (tripleAffineVariable Y N' v)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) ∧
      radialNorm (digitSupportComplement W (tripleTensorSupport Y N')) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) := by
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set V : DigitSampleSpace → ZMod Y × ZMod N' × ZMod N' := fun o => (tensorFunctional Y 0 o, tensorFunctional N' 1 o, tensorFunctional N' 2 o) with hV
  have hEncodingLocal : Loc V := by
    have h0 := (DigitProbability.coordinate_digit_uniform (q := Y) (by omega) 0).1
    have h1 := (DigitProbability.coordinate_digit_uniform (q := N') (by omega) 1).1
    exact h0.commonRefinement (h1.commonRefinement ((DigitProbability.coordinate_digit_uniform (q := N') (by omega) 2).1))
  have hLocalComponentIdentity : (1 : ℝ) ≤ Y := by bound
  have hN1 : (1 : ℝ) ≤ N' := by bound
  have hEncodingEntropyLe : H V ≤ 2 * Real.log ((Y : ℝ) * N') := by
    have h := entropy_le_log_card_of_local hEncodingLocal
    have hc : (Fintype.card (ZMod Y × ZMod N' × ZMod N') : ℝ) = (Y : ℝ) * N' * N' := by
      simp [mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * N' * N') = Real.log Y + Real.log N' + Real.log N' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    rw [(Real.log_mul (by positivity) (by positivity))]
    nlinarith [Real.log_nonneg hLocalComponentIdentity]
  have hCoordinateCompatibility : IsDeterminedBy (restrictDigitCoordinates (tripleTensorSupport Y N')) V := by
    intro o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext ⟨m, hm⟩
    simp only [tripleTensorSupport, Finset.mem_insert, Finset.mem_singleton] at hm
    show o m = o' m
    rcases hm with rfl | rfl | rfl
    · rw [DigitProbability.digit_variable_eq_coordinate_equiv (by omega), DigitProbability.digit_variable_eq_coordinate_equiv (by omega)] at h0
      simp_all
    · rw [DigitProbability.digit_variable_eq_coordinate_equiv (by omega), DigitProbability.digit_variable_eq_coordinate_equiv (by omega)] at h1
      simp_all
    · rw [DigitProbability.digit_variable_eq_coordinate_equiv (by omega), DigitProbability.digit_variable_eq_coordinate_equiv (by omega)] at h2
      simp_all
  have hL : ∀ v : ℤ, IsDeterminedBy (tripleAffineVariable Y N' v) V := by
    intro v o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [tripleAffineVariable, tripleBaseVariable, tripleDifferenceVariable, liftModularBasisVector, h0, h1, h2]
  have hT := (entropy_le_of_fiber_imp hEncodingLocal hCoordinateCompatibility).trans hEncodingEntropyLe
  refine ⟨?_, fun v => ?_, ?_⟩
  · have e := norm_sq_partitionFiltration (W := W) (local_restrict_digit_coordinates (tripleTensorSupport Y N'))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by simp_all))
  · exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [(norm_sq_partitionFiltration (W := W) (hEncodingLocal.local_of_determined_by (hL v)))]
                                                      exact (entropy_le_of_fiber_imp hEncodingLocal (hL v)).trans hEncodingEntropyLe))
  · have e := (digit_complement_moments_norm_sq (W := W) (tripleTensorSupport Y N')).2
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by simp_all))

section Field
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} (c : Core W)

theorem level_slice_iterated_box_sum (u : ℕ → c.W'.M.F) (N : ℕ) :
    c.levelSliceRel (DigitFiltrations.iteratedBoxSum u N) = DigitFiltrations.iteratedBoxSum (fun i => c.levelSliceRel (u i)) N := by
  induction N with
  | zero => exact c.core_map_zero
  | succ n ih =>
    show c.levelSliceRel (DigitFiltrations.iteratedBoxSum u n ⊞₂ u n) = DigitFiltrations.iteratedBoxSum (fun i => c.levelSliceRel (u i)) n ⊞₂ c.levelSliceRel (u n)
    rw [c.core_map_box, ih]


theorem level_slice_iterated_box_average (u : ℕ → c.W'.M.F) (N : ℕ) : c.levelSliceRel (DigitFiltrations.averageBoxPrefix u N) = averageBoxPrefix (fun i => c.levelSliceRel (u i)) N := by
  unfold DigitFiltrations.averageBoxPrefix
  rw [c.core_map_smul, level_slice_iterated_box_sum]


theorem level_slice_partial_orbit_average {S : Subgroup DigitRenamingGroup} {N : ℕ} (θ : Fin N → S) (u : c.W'.M.F) (i : ℕ) :
    c.levelSliceRel (Lift.extendSampledOrbit θ u i) = Lift.extendSampledOrbit θ (c.levelSliceRel u) i := by
  unfold Lift.extendSampledOrbit
  by_cases h : i < N <;> simp [h, c.core_map_action]

theorem level_slice_group_average (S : Subgroup DigitRenamingGroup) [Finite S] (u : c.W'.M.F) : c.levelSliceRel (Lift.projectSubgroupFixedPoints S u) = Lift.projectSubgroupFixedPoints S (c.levelSliceRel u) := by
  haveI := Fintype.ofFinite S
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * radialNorm u ^ 2 / ε ^ 2)
  have hScalarNeZero : 0 < N := by
    have := lt_of_le_of_lt (by positivity) hN
    simp_all
  have h1 := Lift.expected_sq_dist_orbit_mean_le S (u := u) (R := radialNorm u) le_rfl hScalarNeZero
  have h3 := add_le_add h1 (Lift.expected_sq_dist_orbit_mean_le S (u := c.levelSliceRel u) (R := radialNorm u) (le_of_eq (c.core_map_preserves_pairing_norm u u).2) hScalarNeZero)
  rw [← Finset.expect_add_distrib] at h3
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h3
  have hm : c.levelSliceRel (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N) = DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (c.levelSliceRel u)) N := by
    rw [level_slice_iterated_box_average]
    congr 1
    funext i
    exact level_slice_partial_orbit_average c θ u i
  have hd : dist (c.levelSliceRel (Lift.projectSubgroupFixedPoints S u)) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u)) ≤
      dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N) (Lift.projectSubgroupFixedPoints S u) +
        dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (c.levelSliceRel u)) N) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u)) := by
    calc _ ≤ dist (c.levelSliceRel (Lift.projectSubgroupFixedPoints S u)) (c.levelSliceRel (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N)) +
          dist (c.levelSliceRel (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N)) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u)) := by bound
      _ = _ := by rw [c.isometry_core_filtration_map.dist_eq, dist_comm, hm]
  have hb : 4 * radialNorm u ^ 2 / N < ε ^ 2 := by
    rw [div_lt_iff₀ (by simp_all)]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have e : 4 * radialNorm u ^ 2 / N = 2 * (radialNorm u ^ 2 / N + radialNorm u ^ 2 / N) := by ring
  set a := dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N) (Lift.projectSubgroupFixedPoints S u)
  set b := dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (c.levelSliceRel u)) N) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u))
  have hsq : (a + b) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (a - b)]
  nlinarith

theorem level_slice_partition_projection {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (u : c.W'.M.F) : c.levelSliceRel (projFixedOverVariable Z u) = projFixedOverVariable Z (c.levelSliceRel u) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨I, h1, h2⟩ :=
    ((Lift.finite_stabilizer_project_eventually_le integerNodeProjectiveConv u (half_pos hε)).and (Lift.finite_stabilizer_project_eventually_le integerNodeProjectiveConv (c.levelSliceRel u) (half_pos hε))).exists
  haveI := Lift.projection_comparison_bound Z I
  have hd := dist_triangle_left (c.levelSliceRel (projFixedOverVariable Z u)) (projFixedOverVariable Z (c.levelSliceRel u)) (c.levelSliceRel (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) u))
  rw [c.isometry_core_filtration_map.dist_eq, level_slice_group_average] at hd
  linarith

theorem level_slice_centering_comm (u : c.W'.M.F) : c.levelSliceRel (projGloballyFixed u) = projGloballyFixed (c.levelSliceRel u) := by
  rw [← proj_over_constant_eq_global_proj () u, ← proj_over_constant_eq_global_proj () (c.levelSliceRel u)]
  exact level_slice_partition_projection c (⟨∅, fun _ _ _ => rfl⟩) u


end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} (c : Core W)

theorem level_slice_integer_node_conv {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective fun i => (e i : AlgebraicClosure (ZMod p)))
    (z : Fin k → c.W'.M.F) (s : ℤ) : c.levelSliceRel (integerNodeProjectiveConv p e z s) = integerNodeProjectiveConv p e (fun v => c.levelSliceRel (z v)) s := (map_integer_node_projective_conv p he c.φ (c.subspaceRank Unit) z s).symm

end Char

end

namespace FiniteResidueProbabilities
open Shukta.DigitFiltrations.DigitProbabilityLemmas

theorem uniform_event_prob_mono2 {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono fun ω hω => h ω hω

theorem uniform_event_prob_union_le (A B : DigitSampleSpace → Prop) : uniformEventProb (fun ω => A ω ∨ B ω) ≤ uniformEventProb A + uniformEventProb B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem uniform_event_prob_disjoint_union {A B : DigitSampleSpace → Prop} (hB : Loc B) (h : ∀ ω, A ω → ¬ B ω) :
    uniformEventProb (fun ω => A ω ∨ B ω) = uniformEventProb A + uniformEventProb B :=
  measureReal_union (Set.disjoint_left.2 fun ω ha hb => h ω ha hb) (measurable_set_of_local_event hB)

theorem card_filter_zmod_val_eq_range {r : ℕ} [NeZero r] (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : ZMod r => P x.val).card = ((Finset.range r).filter P).card := Finset.card_bij (fun x _ => x.val) (fun x hx => by grind) (fun x _ y _ h => ZMod.val_injective r h) fun v hv => by
    simp at hv
    exact ⟨(v : ZMod r), by simp [ZMod.val_cast_of_lt hv.1, hv.2], ZMod.val_cast_of_lt hv.1⟩

theorem modular_approximation_bound {r : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (P : ℕ → Prop) [DecidablePred P] :
    uniformEventProb (fun ω => P (X ω).val) = ((Finset.range r).filter P).card / r := by
  rw [event_prob_of_locally_uniform hX (fun x => P x.val), SharedLabelAssignment.uniformEventProb, ZMod.card]
  congr 2
  convert card_filter_zmod_val_eq_range (r := r) P using 2
  aesop

theorem uniform_prob_zmod_val_lt {r t : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (ht : t ≤ r) :
    uniformEventProb (fun ω => (X ω).val < t) = t / r := by
  rw [modular_approximation_bound hX (· < t)]
  rw [show (Finset.range r).filter (· < t) = Finset.range t by grind, Finset.card_range]

theorem uniform_prob_zmod_val_ge {r t : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (ht : t ≤ r) :
    uniformEventProb (fun ω => t ≤ (X ω).val) = (r - t : ℕ) / r := by
  rw [modular_approximation_bound hX (t ≤ ·)]
  rw [show (Finset.range r).filter (t ≤ ·) = Finset.Ico t r by aesop, Nat.card_Ico]

theorem card_range_mod_eq_of_mul {s u v₀ : ℕ} (hv₀ : v₀ < s) :
    ((Finset.range (s * u)).filter fun v => v % s = v₀).card = u := by
  have key : (Finset.range u).card = ((Finset.range (s * u)).filter fun v => v % s = v₀).card := by
    refine Finset.card_bij (fun i _ => v₀ + s * i) ?_ ?_ ?_
    · intro i hi
      simp at hi
      have h2 := Nat.mul_le_mul_left s hi
      simp [Finset.mem_range, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv₀, and_true]
      linarith
    · aesop
    · intro v statusFlagWeight
      simp at statusFlagWeight
      refine ⟨v / s, Finset.mem_range.2 (Nat.div_lt_of_lt_mul statusFlagWeight.1), ?_⟩
      rw [← statusFlagWeight.2]
      exact Nat.mod_add_div v s
  grind

theorem cast_div_le_div_of_nat_cross_mul {x y m b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * b ≤ m * y) :
    (x : ℝ) / y ≤ m / b := by
  rw [div_le_div_iff₀ (by simp_all) (by simp_all)]
  exact_mod_cast h

end FiniteResidueProbabilities
namespace ProjectiveNodeScores
open Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]






variable (w : ι → ℝ≥0)








variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)






end ProjectiveNodeScores

section
open CompleteCAT0Space PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- A pairing lower bound and a comparison kernel norm bound control squared evaluation distance under perturbations of the steps. -/
theorem projective_conv_dist_sq_le_pairing_gap (N : Finset (OnePoint K)) (z z' : OnePoint K → DigitFiltration M) {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree)
    (s : OnePoint K) (x : DigitFiltration M) {D δ ε ε' : ℝ} (hD : D ≤ CompletedFamilyFiltration.divisorDegree N z' ξ) (hn : radialNorm ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.evaluationFiber s) x ≤ ε') :
    dist (projectiveConv p N z s) x ^ 2 ≤
      2 * (radialNorm (complexPlaceFourierKernel p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * radialNorm ξ + 2 * ε' ^ 2 := by
  have hs := (projective_limit_is_objective_support p N z).two_objective_sub_norm_sq_le hξ
  have hW := Finset.sum_le_sum fun v hv => (CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (ξ := ξ) (s := v) (z := z' v) (z' := z v)).trans (mul_le_mul_of_nonneg_right ((dist_comm _ _).trans_le (hz v hv)) (radial_norm_nonneg ξ))
  simp at hW
  have hF : dist (projectiveConv p N z s) x ≤ dist ξ (complexPlaceFourierKernel p N z) + ε' := by
    rw [← eval_projective_support_eq_section p N z s, dist_comm ξ]
    exact (dist_triangle _ (ξ.evaluationFiber s) _).trans (add_le_add (CompletedFamilyFiltration.dist_triple_fiber_scaled_le _ _ _) hx)
  unfold CompletedFamilyFiltration.divisorDegree at hs hD
  nlinarith [sq_nonneg (dist ξ (complexPlaceFourierKernel p N z) - ε'), pow_le_pow_left₀ dist_nonneg hF 2]

end

section

/-- Computes the triangular slope expression with breakpoint at the scale divided by the node count. -/
def triangularSlopeExpression (k : ℕ) (lam : ℝ) (μ : ℝ) : ℝ := 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam

theorem hundred_mul_pow_four_le_of_log_le {y : ℝ} (hy : 1 ≤ y) {k : ℕ} (hk : 1 + Real.log y ≤ k) : 100 * y ^ 4 ≤ (100 : ℝ) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by
    have : (1 : ℝ) ≤ k := by linarith [Real.log_nonneg hy]
    simp_all⟩
  have : y ^ 4 ≤ 100 ^ m := by
    calc y ^ 4 ≤ (Real.exp 1 ^ m) ^ 4 := by
          gcongr
          rw [← Real.exp_nat_mul, mul_one, ← Real.log_le_iff_le_exp (by linarith)]
          grind
      _ = (Real.exp 1 ^ 4) ^ m := by ring
      _ ≤ 100 ^ m := by gcongr
                        exact (pow_le_pow_left₀ (by positivity) Real.exp_one_lt_d9.le 4).trans (by norm_num)
  linarith [pow_succ (100 : ℝ) m]

/-- The Gaussian clipping threshold fits within the cubic scale budget after reserving twice the squared scale. -/
theorem gaussian_clip_threshold_le_budget {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν) (hNormCapLeScaleSq : ν ≤ S ^ 2) :
    20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := by
  have hs : 10 ≤ Real.sqrt S := Real.le_sqrt_of_sq_le (by linarith)
  have hu : 0 ≤ Real.sqrt S - 10 := by linarith
  have h3 := Real.log_le_log (by positivity) (show ν * S ≤ S ^ 3 by nlinarith)
  have h4 := Real.pow_div_factorial_le_exp (3 / 4 * Real.sqrt S) (by positivity) 4
  rw [mul_pow, show Real.sqrt S ^ 4 = (Real.sqrt S ^ 2) ^ 2 by ring, Real.sq_sqrt (by linarith)] at h4
  have h5 : Real.log S ≤ 3 / 4 * Real.sqrt S := (Real.log_le_iff_le_exp (by linarith)).2 (by nlinarith)
  rw [Real.log_pow] at h3
  push_cast at h3
  have ht : Real.sqrt (1 + Real.log (ν * S)) ≤ Real.sqrt S ^ 2 / 20 - 1 / 10 := (Real.sqrt_le_left (by nlinarith)).2 (by
    nlinarith [mul_nonneg hu hu])
  rw [Real.sq_sqrt (by linarith)] at ht
  nlinarith

/-- Gaussian even moment bounds control the distance to a slope clipping at the stated logarithmic cutoff. -/
theorem dist_slope_clip_le_of_gaussian_moments {L : Type} [NormalizedCompleteValuedLattice L] {x : ValuedFiltration L} (hx : HasGaussianEvenMomentBounds x) {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν)
    (hNormCapLeScaleSq : ν ≤ S ^ 2) (hn : radialNorm x ≤ ν) :
    dist x (x.truncateRange (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤ 1 / (3 * S) := by
  have hy : 100 ≤ ν * S := by nlinarith
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 1 + Real.log (ν * S) ≤ k ∧ (k : ℝ) < 1 + Real.log (ν * S) + 1 :=
    by bound
  have hyk := hundred_mul_pow_four_le_of_log_le (by linarith) hk1
  have h1 : 1 ≤ 1 + Real.log (ν * S) := by bound
  have h2 : 1 + Real.log (ν * S) ≤ ν * S := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < ν * S)]
  generalize 1 + Real.log (ν * S) = Λ at h1 h2 hk1 hk2 ⊢
  have ha0 : 0 < 20 * ν * Real.sqrt Λ := by positivity
  have h := hx.opposite_truncation_dist_eq hn (Real.toNNReal_pos.2 ha0) (k := k) (by exact_mod_cast h1.trans hk1)
  rw [Real.coe_toNNReal _ ha0.le, mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at h
  have hP : (1 / 100 : ℝ) ^ k * 100 ^ k = 1 := by simp
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h.trans ?_)
  rw [show (1 / (3 * S)) ^ 2 = 1 / (3 * S) ^ 2 by ring, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show 2 * k * ν ^ 2 / (20 ^ 2 * ν ^ 2 * Λ) ≤ 1 / 100 by
    rw [div_le_iff₀ (by positivity)]
    nlinarith) k) (by positivity : (0 : ℝ) ≤ 20 ^ 2 * ν ^ 2 * Λ * (3 * S) ^ 2),
    mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3600 * ν ^ 2 * S ^ 2 * (1 / 100) ^ k),
    mul_le_mul_of_nonneg_left hyk (by positivity : (0 : ℝ) ≤ (1 / 100) ^ k),
    mul_le_mul_of_nonneg_left (by linarith : 36 ≤ ν * S) (by positivity : (0 : ℝ) ≤ 100 * (ν * S) ^ 3 * (1 / 100) ^ k)]

/-- Two filtrations are related when every step of one lies between oppositely shifted steps of the other. -/
def IsWithinSlopeShift {L : Type*} [NormalizedCompleteValuedLattice L] (r : ℝ) (x y : ValuedFiltration L) : Prop :=
  ∀ a, y.step (a + r) ≤ x.step a ∧ x.step a ≤ y.step (a - r)

section Lat
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem IsWithinSlopeShift.trans {r r' : ℝ} {x y z : ValuedFiltration L} (h : IsWithinSlopeShift r x y) (h' : IsWithinSlopeShift r' y z) : IsWithinSlopeShift (r + r') x z := by grind [IsWithinSlopeShift]

theorem IsWithinSlopeShift.mono {r r' : ℝ} {x y : ValuedFiltration L} (h : IsWithinSlopeShift r x y) (hr : r ≤ r') : IsWithinSlopeShift r' x y := fun a =>
  ⟨(y.anti (by linarith)).trans (h a).1, (h a).2.trans (y.anti (by linarith))⟩

theorem IsWithinSlopeShift.smul_filtration_step {r : ℝ} {x y : ValuedFiltration L} (h : IsWithinSlopeShift r x y) {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    y.step (a / t + r) ≤ (t • x).step a ∧ (t • x).step a ≤ y.step (a / t - r) := by
  rw [ValuedFiltration.smul_filtration_step ht]
  exact h (a / t)

end Lat


theorem exists_smul_eq_of_cross_mul_eq {K : Type} [Field K] {x y : K × K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.1 * y.2 = x.2 * y.1) : ∃ c : K, c ≠ 0 ∧ x = c • y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp at *
  by_cases hd : d = 0
  · have hc : c ≠ 0 := by tauto
    exact ⟨a / c, by simp_all, by field_simp, by simp_all⟩
  · exact ⟨b / d, by aesop, by grind, by field_simp⟩

theorem projective_point_rep_ne_zero {K : Type} [Field K] (s : OnePoint K) : PolynomialFiltrations.toRealCoordinates s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [PolynomialFiltrations.toRealCoordinates]


theorem bounded_slope_range_of_integral_grid {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {R : ℕ} (h : PolynomialFiltrations.IsBoundedIntegralFiltration z R) :
    HasBoundedSlopeRange z R := by
  refine ⟨h.2.1, fun a ha => ?_⟩
  rw [h.1 a, ← le_bot_iff, ← h.2.2]
  exact z.anti (by exact_mod_cast Int.lt_ceil.2 (by simp_all : (R : ℝ) < a))

/-- Projectively proportional representatives give the same frame evaluation when the representative used for the frame is admissible. -/
theorem frame_eval_eq_of_cross_mul_eq {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) {x y : K × K}
    (hx : x ≠ 0) (hy : D.IsOffDivisor y) (h : x.1 * y.2 = x.2 * y.1) : D.divisorFiltration.evaluationFiber x = D.evaluationFiber y := by
  obtain ⟨c, hc, rfl⟩ := exists_smul_eq_of_cross_mul_eq hx hy.1 h
  rw [PolynomialFiltrations.generated_fiber_shift_of_embedding D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp) (fun w hw => absurd (Set.mem_range_self w) hw) y c hc]
  simp 
  exact PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes D hy

open Classical in
def specializedLineFiltration {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (nd : Fin k → OnePoint K)
    (z : OnePoint K → M.F) (R : ℕ) (s : OnePoint K) : M.F :=
  roundedConv (Finset.univ.image nd) z R s

namespace IsSplitCodimOne

theorem modulus_ratio_le_defect_log_sum {m q S : ℝ} (hS : 0 < S) (hm : 0 ≤ m) (h : 4 * m * S ^ 20 ≤ q) : m / q ≤ matrixDefectLogSum S / 4 := by
  rcases hm.eq_or_lt with rfl | hm
  · rw [zero_div, matrixDefectLogSum]
    positivity
  rw [matrixDefectLogSum, inv_pow, ← one_div, div_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h) (by positivity)]
  linarith

theorem ratio_le_matrix_defect_of_pow_gap {q' q S : ℝ} (hS : 0 < S) (hq' : 0 < q') (h : q' * S ^ 20 ≤ q) : q' / q ≤ matrixDefectLogSum S := by
  rw [matrixDefectLogSum, inv_pow, ← one_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h) (by positivity)]
  linarith

theorem nat_le_modulus_of_scale_gap {m q : ℕ} {S : ℝ} (hS : 100 ≤ S) (h : 4 * (m : ℝ) * S ^ 20 ≤ q) : m ≤ q := by
  have := one_le_pow₀ (n := 20) (by linarith : 1 ≤ S)
  exact_mod_cast (by nlinarith : (m : ℝ) ≤ q)

theorem twice_entropy_error_le_inv_pow_six {S t h : ℝ} (hS : 100 ≤ S) (ht₀ : 0 ≤ t) (ht : t ≤ S⁻¹ ^ 19) (hh₀ : 0 ≤ h) (hh : h ≤ S ^ 2) :
    2 * entropyMismatchRadius t h ≤ S⁻¹ ^ 6 := by
  have hu0 : 0 < S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 / 100 := by rw [one_div]
                                 bound
  have hr : t ^ ((3 : ℝ) / 4) ≤ S⁻¹ ^ 14 := (Real.rpow_le_rpow ht₀ ht (by norm_num)).trans (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast]
    bound)
  have : t * h ≤ S⁻¹ ^ 17 := by
    calc t * h ≤ S⁻¹ ^ 19 * S ^ 2 := by gcongr
      _ = S⁻¹ ^ 17 := by field_simp
  unfold entropyMismatchRadius
  rw [← le_div_iff₀' two_pos, Real.sqrt_le_left (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 2) (pow_pos hu0 12).le, mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 3) hu0.le (by linarith)) (pow_pos hu0 14).le]

theorem card_mul_inv_T_pow_five_le {S θ f : ℝ} (hS : 100 ≤ S) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ S) :
    S⁻¹ ^ 8 + (f + S⁻¹ ^ 4) + ((2 * θ + 2 * S) * S⁻¹ ^ 6 + 4 * S⁻¹ ^ 4) ≤ f + S⁻¹ ^ 2 := by
  have hu0 : 0 < S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 / 100 := by rw [one_div]
                                 bound
  have : (2 * θ + 2 * S) * S⁻¹ ^ 6 ≤ 4 * S⁻¹ ^ 5 := by
    calc _ ≤ 4 * S * S⁻¹ ^ 6 := by bound
      _ = _ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 2) (pow_pos hu0 2).le, mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 1) hu0.le (by linarith)) (pow_pos hu0 4).le]

theorem mul_quarter_defect_le_inv_pow_nineteen {S c : ℝ} (hS : 100 ≤ S) (hc₀ : 0 ≤ c) (hc : c ≤ S) : c * (matrixDefectLogSum S / 4) ≤ S⁻¹ ^ 19 := by
  calc c * (S⁻¹ ^ 20 / 4) ≤ S * (S⁻¹ ^ 20 / 4) := by gcongr
    _ = S⁻¹ ^ 19 / 4 := by field_simp
    _ ≤ _ := by bound

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- Splitting each profile into its minimum with a threshold and its truncated remainder preserves admissibility under the doubled cardinality bound. -/
theorem admissible_profiles_split_at {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  obtain ⟨h1, -, h3⟩ := ha
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h3⟩
  · rintro (α | α) <;> obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := (h1 P hP).1 α
    exacts [⟨fun i => (hm i).min measurable_const, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
        fun i μ => min_le_min_right _ (hmono i μ), fun i hi => funext fun μ => by simp_all⟩,
      ⟨fun i => (hm i).sub measurable_const, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
        fun i μ => tsub_le_tsub_right (hmono i μ) _, fun i hi => funext fun μ => by simp_all⟩]
  · rintro (α | α) i μ <;> refine le_trans ?_ ((h1 P hP).2 α i μ) <;> simp
  · rw [Fintype.card_sum, Nat.cast_add]
    linarith

end IsSplitCodimOne
end

section

namespace RoundedConvolutionBounds

theorem integral_slope_bound_of_unit_grid {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {R : ℕ} (h : HasSlopeGrid z 1 R) :
    PolynomialFiltrations.IsBoundedIntegralFiltration z R :=
  ⟨fun a => by simpa using h.1 a, h.2.1, h.2.2 _ (by linarith)⟩

theorem bounded_slope_radius_nonneg_of_mass_one {L : Type*} [NormalizedCompleteValuedLattice L] (hm : totalValuation L = 1) {z : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange z R) :
    0 ≤ R := by
  by_contra hR
  rw [totalValuation, ← ((h.2 (-R) (by linarith)).symm.trans h.1), NormalizedCompleteValuedLattice.val_bot] at hm
  simp_all

theorem defect_div_prime_weight_le_third {S δ Λ X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (hX : X ≤ 10 ^ 5 * S ^ 7) : X / Λ ≤ δ / 3 := by
  have h12 : (3 * 10 ^ 5 : ℝ) ≤ S ^ 12 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 12)
  calc X / Λ ≤ 10 ^ 5 * S ^ 7 / S ^ 20 := by gcongr
    _ ≤ 1 / S / 3 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h12 (pow_pos (by linarith : (0 : ℝ) < S) 8).le]
    _ ≤ δ / 3 := by gcongr

end RoundedConvolutionBounds

end
section

theorem initial_indicator_profile_le_one (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : initialIndicatorProfile j I m μ ≤ 1 := by
  unfold initialIndicatorProfile
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator, hμ]
  simp

theorem bounded_decreasing_step_profile {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : IsBoundedDecreasingDigitProfile n (initialIndicatorProfile j I) := by
  refine ⟨fun m => ?_, ⟨1, initial_indicator_profile_le_one j I⟩, fun m μ => ?_, fun m hm => ?_⟩ <;> unfold initialIndicatorProfile <;> split_ifs <;>
    first | omega | exact measurable_one.indicator hI | exact measurable_const | simp


namespace IndicatorLiftBounds

def exponentFinsupp (c : ℕ) : ℕ := 10 ^ 6 * (c + 1) ^ 2

theorem one_le_lift_exponent (c : ℕ) : 1 ≤ exponentFinsupp c := by
  unfold exponentFinsupp
  grind

theorem pow_le_pow_of_mul_exponents_le {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) {m k l : ℕ} (hyx : y ≤ x ^ m) (h : m * k ≤ l) :
    y ^ k ≤ x ^ l :=
  (pow_le_pow_left₀ hy hyx k).trans (by rw [← pow_mul]
                                        bound)

theorem two_mul_pow_le_of_lt_exponent {x : ℝ} (hx : 2 ≤ x) {m k : ℕ} (h : m + 1 ≤ k) : 2 * x ^ m ≤ x ^ k :=
  (mul_le_mul_of_nonneg_right hx (by positivity)).trans (by rw [← pow_succ']
                                                            bound)

structure DivisorFiltrationData (c : ℕ) (T lam lo hi S : ℝ) : Prop where
  two_le : 2 ≤ T
  pow_le : T ^ exponentFinsupp c ≤ lam
  scaled_lambda_lt_lower : 0.96 * lam < lo
  lower_endpoint_lt_upper : lo < hi
  hi_lt : hi < 1.09 * lam
  lambda_le_exp_time : lam ≤ Real.exp T
  scale : S = (100 * T ^ 2) ^ (c + 1)

namespace DivisorFiltrationData

variable {c : ℕ} {T lam lo hi S : ℝ} (h : DivisorFiltrationData c T lam lo hi S)
include h

theorem one_le_lift_time : 1 ≤ T := by linarith [h.two_le]

theorem time_le_window_lambda : T ≤ lam :=
  (le_self_pow₀ h.one_le_lift_time (by unfold exponentFinsupp
                                       positivity)).trans h.pow_le

theorem two_le_window_lambda : 2 ≤ lam := h.two_le.trans h.time_le_window_lambda

theorem lower_endpoint_pos_and_le_upper : 0 < lo := by linarith [h.scaled_lambda_lt_lower, h.two_le_window_lambda]

theorem one_le_lower_endpoint : 1 ≤ lo := by linarith [h.scaled_lambda_lt_lower, h.two_le_window_lambda]

theorem one_le_upper_endpoint : 1 ≤ hi := by linarith [h.one_le_lower_endpoint, h.lower_endpoint_lt_upper]

theorem star_norm_le_prime_sub_one_mul : S ≤ T ^ (9 * (c + 1)) := by
  have := pow_le_pow_left₀ (by norm_num) h.two_le 7
  rw [h.scale, pow_mul]
  gcongr
  nlinarith

theorem hundred_mul_time_sq_le_lift_scale : 100 * T ^ 2 ≤ S := by
  rw [h.scale]
  exact le_self_pow₀ (by nlinarith [h.two_le]) (by omega)

theorem one_le_lift_scale : 1 ≤ S := by nlinarith [h.hundred_mul_time_sq_le_lift_scale, h.two_le]

theorem time_le_lift_scale : T ≤ S := by nlinarith [h.hundred_mul_time_sq_le_lift_scale, h.two_le]

theorem upper_mul_scale_le_lambda_pow : hi * S ≤ lam ^ (9 * (c + 1) + 2) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul (h.star_norm_le_prime_sub_one_mul.trans (pow_le_pow_left₀ (by linarith [h.two_le]) h.time_le_window_lambda _))
    (by nlinarith [h.hi_lt, h.two_le_window_lambda]) (by linarith [h.one_le_upper_endpoint]) (pow_nonneg (by linarith [h.two_le_window_lambda]) _)

theorem one_le_upper_mul_scale : 1 ≤ hi * S := by nlinarith [h.one_le_upper_endpoint, h.one_le_lift_scale]

theorem growth_pow_thousand_le_lambda_pow : ((hi * S) ^ 50) ^ 1000 ≤ lam ^ exponentFinsupp c := by
  rw [← pow_mul]
  exact pow_le_pow_of_mul_exponents_le (by linarith [h.two_le_window_lambda]) (by linarith [h.one_le_upper_mul_scale]) h.upper_mul_scale_le_lambda_pow
    (by unfold exponentFinsupp
        nlinarith)

theorem scale_pow_fifty_le_upper_scale_pow : S ^ 50 ≤ (hi * S) ^ 50 :=
  pow_le_pow_left₀ (by linarith [h.one_le_lift_scale]) (by nlinarith [h.one_le_upper_endpoint, h.one_le_lift_scale]) 50

theorem slope_range_control : (S * hi / lo) ^ c ≤ lo := by
  have h4 := two_mul_pow_le_of_lt_exponent h.two_le (show (9 * (c + 1) + 1) * c + 1 ≤ exponentFinsupp c by unfold exponentFinsupp
                                                                                                           nlinarith)
  have h1 : S * hi / lo ≤ 2 * S := by
    rw [div_le_iff₀ h.lower_endpoint_pos_and_le_upper]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith [h.hi_lt, h.scaled_lambda_lt_lower, h.two_le_window_lambda] : hi ≤ 2 * lo) (by linarith [h.one_le_lift_scale] : (0 : ℝ) ≤ S)]
  have h2 : 2 * S ≤ T ^ (9 * (c + 1) + 1) := by
    rw [pow_succ]
    nlinarith [h.star_norm_le_prime_sub_one_mul, h.two_le, pow_nonneg (by linarith [h.two_le] : (0 : ℝ) ≤ T) (9 * (c + 1))]
  linarith [h.scaled_lambda_lt_lower, h.pow_le, h.two_le_window_lambda, pow_le_pow_of_mul_exponents_le (k := c) h.one_le_lift_time (div_nonneg (mul_nonneg (by linarith [h.one_le_lift_scale]) (by linarith [h.one_le_upper_endpoint])) h.lower_endpoint_pos_and_le_upper.le) (h1.trans h2) le_rfl]

theorem twice_upper_scale_pow_le_lambda_pow : 2 * (hi * S) ^ c ≤ lam ^ exponentFinsupp c :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_of_mul_exponents_le (by linarith [h.two_le_window_lambda]) (by linarith [h.one_le_upper_mul_scale])
    h.upper_mul_scale_le_lambda_pow le_rfl) zero_le_two).trans (two_mul_pow_le_of_lt_exponent h.two_le_window_lambda (by unfold exponentFinsupp
                                                                                                                         nlinarith))

theorem upper_scale_pow_le_lambda_pow : (hi * S) ^ c ≤ lam ^ exponentFinsupp c := by
  linarith [h.twice_upper_scale_pow_le_lambda_pow, pow_nonneg (by linarith [h.one_le_upper_mul_scale] : (0 : ℝ) ≤ hi * S) c]

theorem four_scale_pow_le_lambda_pow : 4 * S ^ 20 ≤ lam ^ exponentFinsupp c := by
  have h3 := two_mul_pow_le_of_lt_exponent h.two_le (show 9 * (c + 1) * 20 + 1 + 1 ≤ exponentFinsupp c by unfold exponentFinsupp
                                                                                                          nlinarith)
  have h1 := pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale]) h.star_norm_le_prime_sub_one_mul (le_refl (9 * (c + 1) * 20))
  have h2 := two_mul_pow_le_of_lt_exponent h.two_le (le_refl (9 * (c + 1) * 20 + 1))
  linarith [h.pow_le, le_self_pow₀ (by linarith [h.two_le_window_lambda] : 1 ≤ lam) (by unfold exponentFinsupp
                                                                                        positivity : exponentFinsupp c ≠ 0)]

theorem scale_cube_add_one_le_time_pow : S ^ 3 + 1 ≤ T ^ exponentFinsupp c := by
  linarith [pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale]) h.star_norm_le_prime_sub_one_mul (le_refl (9 * (c + 1) * 3)),
    one_le_pow₀ (n := 3) h.one_le_lift_scale, two_mul_pow_le_of_lt_exponent h.two_le (show 9 * (c + 1) * 3 + 1 ≤ exponentFinsupp c by unfold exponentFinsupp
                                                                                                                                      nlinarith)]

theorem base_pow_le_lift_scale : (100 * T ^ 2) ^ c ≤ S := by
  rw [h.scale]
  exact pow_le_pow_right₀ (by nlinarith [h.two_le]) (by omega)

theorem total_degree_cost_le : hi * (100 * T ^ 2) ^ c + S ^ 30 ≤ lam * T ^ exponentFinsupp c := by
  have h2 := two_mul_pow_le_of_lt_exponent h.two_le (show 9 * (c + 1) * 30 + 1 ≤ exponentFinsupp c by unfold exponentFinsupp
                                                                                                      nlinarith)
  have h1 := pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale]) h.star_norm_le_prime_sub_one_mul (le_refl (9 * (c + 1) * 30))
  have hS0 : 0 ≤ S ^ 30 := by positivity
  have a1 : hi * (100 * T ^ 2) ^ c ≤ hi * S ^ 30 :=
    mul_le_mul_of_nonneg_left (h.base_pow_le_lift_scale.trans (le_self_pow₀ h.one_le_lift_scale (by norm_num))) (by linarith [h.one_le_upper_endpoint])
  have a2 := mul_le_mul_of_nonneg_right h.hi_lt.le hS0
  nlinarith [h.two_le_window_lambda]

theorem indicator_cost_le_growth : hi * (100 * T ^ 2) ^ c ≤ (hi * S) ^ 50 :=
  (mul_le_mul_of_nonneg_left h.base_pow_le_lift_scale (by linarith [h.one_le_upper_endpoint])).trans
    (le_self_pow₀ h.one_le_upper_mul_scale (by norm_num))

theorem log_lambda_le_time : Real.log lam ≤ T :=
  (Real.log_le_iff_le_exp (by linarith [h.two_le_window_lambda])).2 h.lambda_le_exp_time

theorem ten_pow_five_le_time : 10 ^ 5 ≤ T := by
  have h3 : (exponentFinsupp c : ℝ) * Real.log 2 ≤ Real.log lam := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) ((pow_le_pow_left₀ (by norm_num) h.two_le _).trans h.pow_le)
  have h4 : (10 : ℝ) ^ 6 ≤ exponentFinsupp c := by exact_mod_cast Nat.le_mul_of_pos_right (10 ^ 6) (by positivity : 0 < (c + 1) ^ 2)
  nlinarith [h.log_lambda_le_time, Real.log_two_gt_d9]

theorem log_growth_le_lift_scale : Real.log ((hi * S) ^ 50) ≤ S := by
  have hLargeTComparison := h.ten_pow_five_le_time
  have hS := h.hundred_mul_time_sq_le_lift_scale
  rw [Real.log_pow, Real.log_mul (by linarith [h.one_le_upper_endpoint]) (by nlinarith)]
  have h1 : Real.log hi ≤ 1 + T := by
    have e : Real.log hi ≤ Real.log (2 * lam) := Real.log_le_log (by linarith [h.one_le_upper_endpoint]) (by linarith [h.hi_lt, h.two_le_window_lambda])
    rw [Real.log_mul (by norm_num) (by linarith [h.two_le_window_lambda])] at e
    linarith [h.log_lambda_le_time, Real.log_two_lt_d9]
  have hSp : 0 < S := by nlinarith
  have h2 : Real.log S ≤ 2 * Real.sqrt S := by
    have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hSp)
    rw [Real.log_sqrt hSp.le] at e
    linarith
  have h3 : (200 : ℝ) ≤ Real.sqrt S := by
    rw [Real.le_sqrt (by norm_num) hSp.le]
    nlinarith
  have h4 := Real.mul_self_sqrt hSp.le
  push_cast
  nlinarith

theorem four_entropy_error_le_half_inv : 4 * entropyMismatchRadius (2 * (T ^ 4)⁻¹) T ≤ 1 / (2 * T) := by
  have hLargeTComparison := h.ten_pow_five_le_time
  have hTargetNonzero : 0 < T := by linarith
  unfold entropyMismatchRadius
  have r : (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul hTargetNonzero.le]
      norm_num
    rw [e2]
    exact mul_le_mul_of_nonneg_right (by
      calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
            by bound
        _ = 2 := by simp) (by positivity)
  have k : Real.sqrt (3 * (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + 2 * (T ^ 4)⁻¹ * T) ≤ 1 / (8 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hFirstDerivedBound : 2 * (T ^ 4)⁻¹ * T = 2 * (T ^ 3)⁻¹ := by field_simp
    have hSecondDerivedBound : (1 / (8 * T)) ^ 2 = 8 * (T ^ 3)⁻¹ * (T / 512) := by grind
    nlinarith
  have e : 4 * (1 / (8 * T)) = 1 / (2 * T) := by ring
  linarith

theorem matrix_defect_le_complement : matrixDefectLogSum S ≤ (T ^ 4)⁻¹ := by
  unfold matrixDefectLogSum
  rw [inv_pow]
  exact inv_anti₀ (pow_pos (by linarith [h.two_le]) 4) ((pow_le_pow_left₀ (by linarith [h.two_le]) h.time_le_lift_scale 4).trans (pow_le_pow_right₀ h.one_le_lift_scale (by norm_num)))

theorem inv_fourth_pow_le_quarter : (T ^ 4)⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have := pow_le_pow_left₀ (by norm_num) h.two_le 4
  linarith

theorem inv_time_pow_le_inv_scale_pow : (T ^ exponentFinsupp c)⁻¹ ≤ (S ^ c)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith [h.one_le_lift_scale]) c) (pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale])
    h.star_norm_le_prime_sub_one_mul (by unfold exponentFinsupp
                                         nlinarith))

end DivisorFiltrationData

end IndicatorLiftBounds

open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

theorem r5_coe {γ e N i μ} : (geometricIteration γ e N i μ : ℝ) = AdjacentProfileAveraging.geometricIteration (γ μ) e N i :=
  Real.coe_toNNReal _ (AdjacentProfileAveraging.theta_iterate_nonneg _ _ _ _)

namespace IntervalProfileBounds

theorem admissible_const_unit_profile {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (haS : ∀ i μ, (a i μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n (fun _ (_ : Unit) => a) :=
  by simp_all [HasBoundedPrimeDigitProfiles]

theorem theta_iterate_le_count_div_four {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    (geometricIteration γ e N i μ : ℝ) ≤ N / 4 :=
  (r5_coe ..).trans_le (AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he N i)

/-- A measurable theta profile with the given input bound and vanishing tail is a bounded decreasing digit profile. -/
theorem bounded_theta_profile_of_vanish {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N n : ℕ}
    (hz : ∀ i, n ≤ i → ∀ μ, geometricIteration γ e N i μ = 0) : IsBoundedDecreasingDigitProfile n (geometricIteration γ e N) :=
  ⟨fun i => (AdjacentProfileAveraging.measurable_theta_iterate hDigitWeightMeasurable e N i).real_toNNReal,
    ⟨((N : ℝ) / 4).toNNReal, fun i μ => Real.toNNReal_le_toNNReal (AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he N i)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (AdjacentProfileAveraging.theta_iterate_antitone he N i.le_succ), fun i hi => funext (hz i hi)⟩

theorem order_mul_log_prime_le_of_shift_data {ω : PrimeWeightDistribution} {S : ℝ} (hS : 1 ≤ S) {n q : ℕ} (hq : ShiftData ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := fun P hP => by
  rw [← Real.log_pow]
  exact (Real.log_le_log (pow_pos (by exact_mod_cast P.2.pos) n) (by nlinarith [(hq ()).2 P hP, one_le_pow₀ (n := 20) hS])).trans (hq ()).1



theorem bounded_initial_indicator_ioc (j : ℕ) (lo hi : ℝ) : IsBoundedDecreasingDigitProfile j (initialIndicatorProfile j (Set.Ioc lo hi)) :=
  bounded_decreasing_step_profile le_rfl measurableSet_Ioc

end IntervalProfileBounds

namespace ThetaIterationBounds

theorem step_weight_le_one2 {t lam : ℝ} (hl : 0 < lam) (μ : ℝ) : adjacentProfileIncrement t lam μ ≤ 1 := by
  unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio
  linarith [min_le_left (1 : ℝ) (max μ 0 / t), div_nonneg (le_max_right μ 0) hl.le]

theorem measurable_step_weight (t lam : ℝ) : Measurable (adjacentProfileIncrement t lam) := by
  unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio
  fun_prop

theorem theta_iterate_bounded_digit_profile {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (r : ℕ)
    {m : ℕ} (hm : B ≤ m) : IsBoundedDecreasingDigitProfile m (geometricIteration γ (1 / (2 * (B : ℝ))) r) :=
  IntervalProfileBounds.bounded_theta_profile_of_vanish hDigitWeightMeasurable hγ (by positivity) fun i hi μ => by
    simp only [geometricIteration, AdjacentProfileAveraging.theta_iterate_zero_of_cutoff_le (hγ μ) hB r (hm.trans hi), Real.toNNReal_zero]

theorem theta_profile_le_quarter_iterations {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (geometricIteration γ e r i μ : ℝ) ≤ r / 4 :=
  IntervalProfileBounds.theta_iterate_le_count_div_four hγ he r i μ

theorem theta_profile_le_succ_add_pos_part (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (geometricIteration γ e r i μ : ℝ) ≤ geometricIteration γ e r (i + 1) μ + max (γ μ) 0 :=by
  simp [r5_coe]
  exact AdjacentProfileAveraging.theta_iterate_le_succ_add_shift he r i

/-- The iterated profile is Lipschitz in the logarithmic coordinate with constant half the iteration count. -/
theorem theta_profile_log_lipschitz {t lam : ℝ} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    |(geometricIteration (adjacentProfileIncrement t lam) e r i μ : ℝ) - geometricIteration (adjacentProfileIncrement t lam) e r i μ'| ≤ r / 2 * |Real.log μ - Real.log μ'| :=by
  have hg : ∀ x, 0 < x → adjacentProfileIncrement t lam x = coordinateRenaming.valuationFiltrationPairingSum t lam x := fun x hx => by
    unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio coordinateRenaming.valuationFiltrationPairingSum
    grind
  simp [r5_coe]
  refine (AdjacentProfileAveraging.abs_theta_iterate_sub_le_shift he r i).trans ?_
  rw [hg μ hμ, hg μ' hμ']
  nlinarith [coordinateRenaming.pairing_pos_part_log_lipschitz ht hRepresentativeConstraint hμ hμ', (by positivity : (0 : ℝ) ≤ r)]

/-- The indexed weight and its equivalent step parameterization give the same iterated theta profile. -/
theorem theta_profile_eq_of_step_div {k : ℕ} {lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    geometricIteration (triangularSlopeExpression k lam) e N = geometricIteration (adjacentProfileIncrement (lam / k) ((k : ℝ) * (lam / k))) e N :=by
  funext i μ
  have hk' : (1 : ℝ) ≤ k := by simpa
  simp [geometricIteration, triangularSlopeExpression, adjacentProfileIncrement, cappedScaleRatio, positiveScaleRatio]
  rcases le_or_gt 0 μ with hμ | hμ
  · grind
  · have : μ * k / lam ≤ μ / lam := div_le_div_of_nonneg_right (by nlinarith) hl.le
    rw [max_eq_right hμ.le, AdjacentProfileAveraging.theta_iterate_eq_zero_of_shift_nonpos (by grind) he,
      AdjacentProfileAveraging.theta_iterate_eq_zero_of_shift_nonpos (by simp) he]


theorem log_enlarged_window_le {S z : ℝ} {Y q n : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hn : 6 ≤ n)
    (hnz : (n : ℝ) ≤ z) (hDigitCountMulLogYLe : n * Real.log Y ≤ z) (hqz : Real.log q ≤ z) (hTwentyLogScaleLeZ : 20 * Real.log S ≤ z) :
    Real.log ((Y * (max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊) : ℕ) : ℝ) ≤ 7 * z :=by
  have h6 : (6 : ℝ) ≤ n := by simp_all
  have l2 := Real.log_two_lt_d9
  have P := mul_nonneg (sub_nonneg.2 h6) (Real.log_nonneg (show (1 : ℝ) ≤ Y by exact_mod_cast hY))
  have hC := Real.log_le_log (by positivity) (show ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * S ^ 20 by
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity), one_le_pow₀ (n := 20) hS])
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at hC
  push_cast at hC ⊢
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  rcases max_cases (q : ℝ) ((2 * Y) ^ (n + 6)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith
  · rw [Real.log_pow, Real.log_mul two_ne_zero (by positivity)]
    push_cast
    nlinarith

end ThetaIterationBounds


/-- The theta window formula is unchanged by taking the positive part of its first profile difference before clipping. -/
theorem coordinateRenaming.theta_window_eq_pos_part_form (j : ℕ) {de e : ℝ} (hde : 0 < de) (he : 0 ≤ e) (dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL : ℝ) (i : ℕ) (μ : ℝ) :
    coordinateRenaming.thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ =
      max (min (4 * max (AdjacentProfileAveraging.geometricIteration (coordinateRenaming.valuationFiltrationPairingSum dualComponentData heightLambda μ) e ((4 * j + 2) ^ 3) i - AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) j) 0) 1 +
          min (20 / de * AdjacentProfileAveraging.geometricIteration (coordinateRenaming.valuationFiltrationPairingSum upperCutoffStep upperCutoffLambda μ) e ((4 * j + 2) ^ 3) i) 1 +
          min (20 / de * AdjacentProfileAveraging.geometricIteration (coordinateRenaming.valuationFiltrationPairingSum projectiveTransportWitness lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0 :=
  by grind [thetaWindowProfile]

end

private theorem initial_indicator_profile_apply (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) :
    initialIndicatorProfile j I m μ = if m < j then I.indicator 1 μ else 0 := by
  unfold initialIndicatorProfile
  aesop

/-- A sum of successive differences weighted by initial segment indicators telescopes to the difference at the initial and terminal indices. -/
private theorem sum_weighted_tsub_eq_tsub_max {b : ℕ → ℝ≥0} (hb : ∀ k, b (k + 1) ≤ b k) (m k : ℕ) :
    ∑ j ∈ Finset.range k, (b j - b (j + 1)) * (if m < j + 1 then (1 : ℝ≥0) else 0) =
      b m - b (max m k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_or_ge k m with h | h
    · grind
    · simp [show m < k + 1 by omega, max_eq_right h, max_eq_right (show m ≤ k + 1 by omega), mul_one]
      exact tsub_add_tsub_cancel (antitone_nat_of_succ_le hb h) (hb k)

section

/-- The first theta iterate is the single-level profile given by the clipped and rescaled positive input. -/
theorem theta_first_iterate_eq_single_level (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) :
    geometricIteration γ e 1 = singleLevelDigitProfile fun μ => (max (max (γ μ) 0 / 2 - e) 0 / 2).toNNReal := by
  funext i μ
  cases i <;> simp [geometricIteration, singleLevelDigitProfile, AdjacentProfileAveraging.geometricIteration, AdjacentProfileAveraging.thetaSeries, AdjacentProfileAveraging.backwardAverageProfile, AdjacentProfileAveraging.forwardAverageProfile, AdjacentProfileAveraging.finPredSaturating, max_eq_right (neg_nonpos.mpr he)]

theorem admissible_prime_weight_family {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {g : ℝ → ℝ≥0} (hg : Measurable g) {M : ℝ}
    (hM : 0 ≤ M) (hWeightUniformBound : ∀ μ, (g μ : ℝ) ≤ M) (hWeightBoundLeScale : M ≤ S) (hn : 1 ≤ n) (hS : 1 ≤ S)
    (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n (fun _ (_ : Unit) => singleLevelDigitProfile g) := by
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨⟨M, hM⟩, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun _ m μ => ?_⟩, by simp_all, hP⟩ <;> simp only [singleLevelDigitProfile]
  · split_ifs
    exacts [hg, measurable_const]
  · aesop
  · simp
  · aesop
  · split_ifs
    exacts [(hWeightUniformBound μ).trans hWeightBoundLeScale, by positivity]

/-- The first theta weight is measurable, bounded above by one quarter and bounded below by one sixteenth on the specified window. -/
theorem first_theta_weight_bounds_on_window {k : ℕ} (hk : (16 : ℝ) ≤ k) {l : ℝ} (hl : 0 < l) :
    Measurable (fun μ => (max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) ∧
    (∀ μ, ((max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) ≤ 1 / 4) ∧
    ∀ μ ∈ Set.Icc (l / 2) (2 * l),
      (1 : ℝ) / 16 ≤ ((max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) := by
  refine ⟨by unfold triangularSlopeExpression
             fun_prop, fun μ => ?_, fun μ hμ => ?_⟩ <;>
    rw [Real.coe_toNNReal _ (by positivity)]
  · have : triangularSlopeExpression k (8 * l) μ ≤ 1 := by
      have e : μ * k / (8 * l) = μ / (8 * l) * k := by ring
      have e2 : 2 * μ / (8 * l) = 2 * (μ / (8 * l)) := by ring
      unfold triangularSlopeExpression
      rw [e, e2]
      rcases le_or_gt 0 μ with hμ | hμ
      · nlinarith [min_le_left 1 (μ / (8 * l) * k), div_nonneg hμ (by positivity : (0 : ℝ) ≤ 8 * l)]
      · nlinarith [min_le_right 1 (μ / (8 * l) * k), div_neg_of_neg_of_pos hμ (by positivity : (0 : ℝ) < 8 * l)]
    grind
  · obtain ⟨h1, h2⟩ := hμ
    have : min 1 (μ * k / (8 * l)) = 1 := min_eq_left (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith)
    have : 2 * μ / (8 * l) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]
                                         linarith
    have : 1 / 2 ≤ triangularSlopeExpression k (8 * l) μ := by unfold triangularSlopeExpression
                                                               linarith
    grind

/-- A sufficiently large window scale permits a count satisfying the lower size and step separation requirements. -/
theorem exists_count_of_large_window_scale {S l : ℝ} (c : ℕ) (hS : 100 ≤ S) (hl : S ^ (c * c + 4 * c + 40) ≤ l) :
    ∃ k : ℕ, (16 : ℝ) ≤ k ∧ S ^ c ≤ k ∧ ((k : ℝ) * S) ^ c ≤ 8 * l / k := by
  have hS1 : 1 ≤ S := by linarith
  have hc : 1 ≤ S ^ c := one_le_pow₀ hS1
  have hk1 : (⌊S ^ (c + 1)⌋₊ : ℝ) ≤ S ^ (c + 1) := Nat.floor_le (by positivity)
  have hk : 99 * S ^ c < ⌊S ^ (c + 1)⌋₊ := by
    linarith [Nat.lt_floor_add_one (S ^ (c + 1)), mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ S ^ c), pow_succ S c]
  refine ⟨⌊S ^ (c + 1)⌋₊, by linarith, by linarith, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  calc ((⌊S ^ (c + 1)⌋₊ : ℝ) * S) ^ c * ⌊S ^ (c + 1)⌋₊ ≤ (S ^ (c + 1) * S) ^ c * S ^ (c + 1) := by gcongr
    _ = S ^ (c * c + 3 * c + 1) := by ring
    _ ≤ 8 * l := by
      linarith [(pow_le_pow_right₀ hS1 (by nlinarith : c * c + 3 * c + 1 ≤ c * c + 4 * c + 40)).trans hl,
        (by positivity : (0 : ℝ) ≤ S ^ (c * c + 3 * c + 1))]

/-- The amplified single-level construction has degree cost bounded by both the growth parameter and the enlarged logarithmic power. -/
theorem single_level_degree_cost_bounds {S G L l : ℝ} (c : ℕ) (hS : 40000 ≤ S) (hL2 : 2 ≤ L) (hDualCompSum : 100 * L ≤ S)
    (hl : S ^ (c * c + 4 * c + 40) ≤ l) (hWindowLengthBound : l ^ 4 ≤ G) :
    12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ G ∧
      12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ l * L ^ (c * c + 4 * c + 40) := by
  have hp : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ (by linarith) hm).trans hl
  have hL1 : 1 ≤ L ^ (c + 1) := by bound
  have h1 :=
    calc 12800 * L ^ (c + 1) ≤ S ^ 2 * S ^ (c + 1) := by gcongr <;> nlinarith
      _ = S ^ (c + 3) := by ring
      _ ≤ l := by grind
  have hl1 : (0 : ℝ) ≤ l := by linarith
  have h4 : (2 : ℝ) ≤ l * l := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ l * l)
  have h7 := mul_le_mul_of_nonneg_left h1 hl1
  have h8 := mul_le_mul_of_nonneg_left (calc 16384 * L ^ (c + 1) = 2 ^ 14 * L ^ (c + 1) := by norm_num
      _ ≤ L ^ 14 * L ^ (c + 1) := by gcongr
      _ = L ^ (c + 15) := by ring
      _ ≤ L ^ (c * c + 4 * c + 40) := pow_le_pow_right₀ (by linarith) (by nlinarith)) hl1
  have h9 := mul_le_mul_of_nonneg_left hL1 hl1
  grind

/-- A common enlarged modulus satisfies the shift conditions through order thirteen, the required separation bounds and a logarithmic size bound. -/
theorem exists_shift_modulus_through_thirteen {ω : PrimeWeightDistribution} {S L : ℝ} {Y q : ℕ} [NeZero q] (hS : 40000 ≤ S) (hL2 : 2 ≤ L)
    (hIntegralComparisonOrInputBound : Real.log S ≤ L) (hDualCompSum : 100 * L ≤ S) (hLocalComponentIdentity : (1 : ℝ) ≤ Y) (hLogYUpper : Real.log Y ≤ L)
    (hSupportedPrimesLeTwiceY : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y) (hMismatchOrLogBound : Real.log q ≤ L) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (∀ m ≤ 13, ShiftData ω S m (fun _ : Unit => Q)) ∧
      (∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q) ∧ (q : ℝ) * S ^ 20 ≤ Q ∧ Real.log Q ≤ 100 * L := by
  have hY : (1 : ℝ) ≤ 2 * Y := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT := Nat.le_ceil S
  have hT2 : (⌈S⌉₊ : ℝ) ≤ 2 * S := by linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S)]
  have hA : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 := by linarith [one_le_pow₀ (n := 13) hY]
  have hB : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 40 := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans (pow_le_pow_left₀ (by positivity) hT 40)
  have hPY : ∀ P ∈ ω.S, ∀ m ≤ 13, ((P : ℕ) : ℝ) ^ m ≤ (2 * Y) ^ 13 := fun P hP m hm =>
    (pow_le_pow_left₀ (by positivity) (hSupportedPrimesLeTwiceY P hP) m).trans (pow_le_pow_right₀ hY hm)
  have hlog : Real.log (q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)) ≤ 100 * L := by
    have h8 : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := Real.log_le_log (by positivity) hT2
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
    push_cast
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (Q : ℝ) = q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40) :=
    ⟨q * (8 * (2 * Y) ^ 13 * ⌈S⌉₊ ^ 40), by push_cast
                                            ring⟩
  have hQ0 : (0 : ℝ) < Q := by rw [hQ]
                               positivity
  refine ⟨Q, (Nat.cast_pos.mp hQ0).ne', fun m hm α => ⟨by rw [hQ]
                                                          linarith, fun P hP => ?_⟩, fun P hP => ?_,
    ?_, by rw [hQ]
           exact hlog⟩ <;> rw [hQ]
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hq)
    bound
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hq)
    bound
  · exact mul_le_mul_of_nonneg_left (hB.trans (le_mul_of_one_le_left (by positivity) hA)) (by positivity)

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)

/-- The special fiber single-digit filtration is transported through the core level slice map. -/
def singleDigitFiberSlice (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : DigitSampleSpace → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).levelSliceRel ((w.digits P).specialFiberSingleDigitFiltration γ e)

end ShuktaAnalyticData

/-- The weight is reduced by the nonnegative input divided by the count, with half the original weight as a lower bound. -/
def dampedDigitWeight (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => max (f μ - Real.toNNReal μ / k) (f μ / 2)

theorem bounded_grid_mono_range {L : Type} [NormalizedCompleteValuedLattice L] {y : ValuedFiltration L} {δ R S : ℝ} (h : IsBoundedGridFiltration y δ R) (hRS : R ≤ S) :
    IsBoundedGridFiltration y δ S := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem zero_bounded_grid_filtration {L : Type} [NormalizedCompleteValuedLattice L] {δ : ℝ} (hδ : 0 < δ) : IsBoundedGridFiltration (0 : ValuedFiltration L) δ 0 := by
  refine ⟨fun a => ?_, by simp [ValuedFiltration.zero_filtration_step], fun a ha => by simp [ValuedFiltration.zero_filtration_step, not_le.2 ha]⟩
  simp [ValuedFiltration.zero_filtration_step, mul_nonpos_iff, div_nonpos_iff, Int.ceil_le, hδ.le, not_le.2 hδ]

theorem mean_zero_filtration {L : Type} [NormalizedCompleteValuedLattice L] : (0 : ValuedFiltration L).slopeMoment = 0 := by
  have h := ValuedFiltration.slope_moment_box_add (0 : ValuedFiltration L) 0
  simp_all

/-- The multiplicative grid ratio at an index is the exponential of that index times the logarithmic spacing. -/
def IsScaledIntegral.gridRatioPower (g : IsScaledIntegral) (L : ℕ) : ℝ := Real.exp (L * g.η)

/-- The endpoint at a grid index is the base scale multiplied by the corresponding exponential ratio. -/
def IsScaledIntegral.gridEndpoint (g : IsScaledIntegral) (L : ℕ) : ℝ := g.β * g.gridRatioPower L

end

section
open ShuktaAnalysis.StepBoxUnion

/-- Returns the step-box band upper index m / 4 - 1. -/
def stepBandLimit (m : ℕ) : ℕ := m / 4 - 1

/-- Computes the base step-box gadget height at scale parameter 1/(2k) for band index a. -/
def initialStepBoxHeight (m A k a : ℕ) : ℕ := exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A a) (1 / (2 * k))

/-- Defines the piecewise step-box height profile on the exponential grid. -/
def stepBoxProfile (g : IsScaledIntegral) (L m A k : ℕ) (wd r : ℝ) (tileEnd a i : ℕ) : ℕ :=
  if i < L then initialStepBoxHeight m A k a
  else if i < tileEnd then
    exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) (g.β * Real.exp (i * g.η) / (r * wd))
  else 0

/-- Evaluates the normalized depth ratio at parameter mu scaled by r * wd. -/
def scaledDepthRatio (m A : ℕ) (wd r : ℝ) (a : ℕ) (μ : ℝ) : ℝ :=
  depth (boxScale (stepBandLimit m)) (depthGridThreshold (stepBandLimit m) A (a + 1)) (μ / (r * wd)) / (μ / (r * wd))

/-- Packages parameter inequalities ensuring valid step-box union tiling and scale bounds. -/
structure StepBoxUnionParams (g : IsScaledIntegral) (L m A k : ℕ) (wd : ℝ) (r : ℕ → ℝ) (iA tileEnd : ℕ → ℕ) : Prop where
  m_ge : 12 ≤ m
  one_le_tile_count : 1 ≤ A
  mesh_le_tile_count : m ≤ A
  one_le_lower_index : 1 ≤ L
  mesh_mul_step_le_one : (m : ℝ) * g.η ≤ 1
  k_pos : 1 ≤ k
  scale_parameter_pos : 0 < wd
  scale_factor_mem_Icc : ∀ α < A, r α ∈ Set.Icc (3 / 4 : ℝ) 2
  tiles : ∀ α < A, L ≤ iA α ∧ iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K
  lower_scale_ratio_ge : ∀ α < A, 1 / (2 * (k : ℝ)) ≤ g.gridEndpoint L / (r α * wd)
  top_eq : ∀ α < A, r α * ((m : ℝ) ^ 2 * wd) = g.β * Real.exp (tileEnd α * g.η)
  lower_level_le : ∀ α < A, 2 * (m * wd) / 3 ≤ g.β * Real.exp (iA α * g.η)

private lemma band_capacity_le_mesh {m : ℕ} (hm : 12 ≤ m) : (boxScale (stepBandLimit m) : ℝ) ≤ m := by
  exact_mod_cast (by unfold boxScale stepBandLimit
                     omega)

private lemma one_le_band_capacity (B₁ : ℕ) : (1 : ℝ) ≤ boxScale B₁ := by
  exact_mod_cast (by unfold boxScale
                     omega)

private lemma band_offset_nonneg (B₁ A a : ℕ) : 0 ≤ depthGridThreshold B₁ A a := by
  unfold depthGridThreshold profileHeightBound
  positivity

private lemma band_offset_mono (B₁ A : ℕ) {a b : ℕ} (hab : a ≤ b) :
    depthGridThreshold B₁ A a ≤ depthGridThreshold B₁ A b := by
  unfold depthGridThreshold profileHeightBound
  gcongr

private lemma level_extension_gadget_antitone_shift (B₁ : ℕ) {c c' : ℝ} (hc : c ≤ c') (μ : ℝ) :
    exists_level_extension_gadget B₁ c' μ ≤ exists_level_extension_gadget B₁ c μ := by
  unfold exists_level_extension_gadget boxSuperlevelCount
  gcongr

private lemma scaled_exp_mono (g : IsScaledIntegral) {s t : ℝ} (hst : s ≤ t) :
    g.β * Real.exp (s * g.η) ≤ g.β * Real.exp (t * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst g.log_step_pos.le)) g.base_scale_pos.le

private lemma level_gadget_le_initial_height (m A k a : ℕ) {y : ℝ} (hy : 1 / (2 * (k : ℝ)) ≤ y) :
    exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) y ≤ initialStepBoxHeight m A k a := (level_extension_gadget_antitone_shift _ (band_offset_mono _ _ (Nat.le_succ a)) y).trans
    (padded_count_antitone_mu _ _ hy)

/-- Shows that the step-box height profile is antitone in the grid index. -/
theorem StepBoxProfile.step_box_profile_antitone {g : IsScaledIntegral} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}
    (h : StepBoxUnionParams g L m A k wd r iA tileEnd) {α : ℕ} (hα : α < A) (a : ℕ) :
    Antitone (stepBoxProfile g L m A k wd (r α) (tileEnd α) a) := by
  have hr := mul_pos (by linarith [(h.scale_factor_mem_Icc α hα).1]) h.scale_parameter_pos
  intro i j hij
  simp [stepBoxProfile]
  split_ifs <;> first | omega | exact level_gadget_le_initial_height _ _ _ _ ((h.lower_scale_ratio_ge α hα).trans (div_le_div_of_nonneg_right (scaled_exp_mono g (by exact_mod_cast not_lt.mp ‹¬j < L›)) hr.le)) | exact padded_count_antitone_mu _ _ (div_le_div_of_nonneg_right (scaled_exp_mono g (by simp_all)) hr.le)

/-- Approximates the level-extension gadget by depth divided by y up to an additive error of 6. -/
private lemma level_gadget_approx_depth_div {m : ℕ} (hm : 12 ≤ m) (A a : ℕ) {y : ℝ} (hy : 0 < y) :
    depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1)) y / y ≤
        exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) y ∧
      (exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) y : ℝ) ≤
        depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1)) y / y + 6 := by
  have hB : 2 ≤ stepBandLimit m := by unfold stepBandLimit
                                      omega
  have h1 := depth_le_mul_padded_count hB (band_offset_nonneg (stepBandLimit m) A (a + 1)) hy
  have h2 := mul_padded_count_le_depth_add_six hB (band_offset_nonneg (stepBandLimit m) A (a + 1)) hy
  exact ⟨by rw [div_le_iff₀ hy]
            linarith, by rw [← sub_le_iff_le_add, le_div_iff₀ hy]
                         linarith⟩

/-- Constructs the equivariant limit data associated with the step-box profile at indices alpha and a. -/
def stepBoxLimitData {g : IsScaledIntegral} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}
    (h : StepBoxUnionParams g L m A k wd r iA tileEnd) (α a : ℕ) (hα : α < A) : EquivariantLimitData g L where
  rankProfile := stepBoxProfile g L m A k wd (r α) (tileEnd α) a
  anti := StepBoxProfile.step_box_profile_antitone h hα a
  flat := by
    intro i hi
    have := h.one_le_lower_index
    unfold stepBoxProfile
    split_ifs <;> first | rfl | omega
  zero := by
    intro i hi
    have := h.tiles α hα
    unfold stepBoxProfile
    split_ifs <;> first | rfl | omega

variable {g : IsScaledIntegral} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ} (h : StepBoxUnionParams g L m A k wd r iA tileEnd)
include h

private lemma scaled_ratio_pos_and_ge {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : g.gridEndpoint L ≤ μ) :
    0 < r α * wd ∧ 0 < μ ∧ 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
  have hrw := mul_pos (by linarith [(h.scale_factor_mem_Icc α hα).1] : 0 < r α) h.scale_parameter_pos
  exact ⟨hrw, (mul_pos g.base_scale_pos (Real.exp_pos _)).trans_le hμ,
    (h.lower_scale_ratio_ge α hα).trans (div_le_div_of_nonneg_right hμ hrw.le)⟩

theorem step_box_limit_data_height_eq {α : ℕ} (hα : α < A) (a : ℕ) : (stepBoxLimitData h α a hα).n = initialStepBoxHeight m A k a := by
  have := h.one_le_lower_index
  show stepBoxProfile g L m A k wd (r α) (tileEnd α) a 0 = _
  unfold stepBoxProfile
  aesop

theorem step_box_profile_eq_one_on_tile {α : ℕ} (hα : α < A) (a : ℕ) {i : ℕ} (hi : iA α ≤ i) (hi' : i < tileEnd α) :
    stepBoxProfile g L m A k wd (r α) (tileEnd α) a i = 1 := by
  have := h.tiles α hα
  have hr0 : 0 < r α := by linarith [(h.scale_factor_mem_Icc α hα).1]
  have hTransportedMembership := h.scale_parameter_pos
  have hmw := band_capacity_le_mesh h.m_ge
  have := (h.lower_level_le α hα).trans (scaled_exp_mono g (by simp_all : (iA α : ℝ) ≤ i))
  unfold stepBoxProfile
  simp only [show ¬ i < L by omega, hi']
  apply padded_count_eq_one_of_mu_ge (band_offset_nonneg _ _ _)
  rw [le_div_iff₀ (mul_pos hr0 hTransportedMembership)]
  nlinarith [mul_nonneg (sub_nonneg.2 hmw) (mul_nonneg hr0.le hTransportedMembership.le),
    mul_nonneg (sub_nonneg.2 ((h.scale_factor_mem_Icc α hα).2)) (mul_nonneg hTransportedMembership.le (Nat.cast_nonneg (α := ℝ) m))]

theorem initial_step_box_height_le_two_mul (a : ℕ) (ha : a < A) : initialStepBoxHeight m A k a ≤ 2 * m := by
  have := h.k_pos
  have := fiber_step_budget_le_node_budget (B₁ := stepBandLimit m) (band_offset_nonneg (stepBandLimit m) A a)
    (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ)))
  have := band_capacity_le_mesh h.m_ge
  have : (12 : ℝ) ≤ m := by exact_mod_cast h.m_ge
  have : (initialStepBoxHeight m A k a : ℝ) ≤ 2 * m := by unfold initialStepBoxHeight
                                                          linarith
  exact_mod_cast this

theorem measurable_scaled_depth_ratio (α a : ℕ) : Measurable (scaledDepthRatio m A wd (r α) a) := by
  have hmono : Monotone (depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1))) :=
    depth_monotone_mu (by bound) (band_offset_nonneg _ _ _)
  have hWeightedIntegrandEstimate : Measurable fun μ : ℝ => μ / (r α * wd) := by fun_prop
  exact (hmono.measurable.comp hWeightedIntegrandEstimate).div hWeightedIntegrandEstimate

/-- Bounds the scaled depth ratio between zero and min(m, m * wd / mu). -/
theorem scaled_depth_ratio_bounds {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.gridEndpoint L ≤ μ) :
    0 ≤ scaledDepthRatio m A wd (r α) a μ ∧ scaledDepthRatio m A wd (r α) a μ ≤ min (m : ℝ) (m * wd / μ) := by
  obtain ⟨hrw, hμ0, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  have hCutoffComparison := (h.scale_factor_mem_Icc α hα).2
  have hTransportedMembership := h.scale_parameter_pos
  have hy := div_pos hμ0 hrw
  have hmw := band_capacity_le_mesh h.m_ge
  have hBandCapGeOne := one_le_band_capacity (stepBandLimit m)
  have hDenominatorCondition : 0 ≤ depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1))
      (μ / (r α * wd)) := ENNReal.toReal_nonneg
  have hDepthIdentity := depth_le_scaled_min_div_eight (m := (boxScale (stepBandLimit m) : ℝ)) (c := depthGridThreshold (stepBandLimit m) A (a + 1))
    (by linarith) hy
  have hMinimizerCondition := mul_le_mul_of_nonneg_left (min_le_left (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ boxScale (stepBandLimit m))
  have hRankProfileEq := mul_le_mul_of_nonneg_left (min_le_right (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ boxScale (stepBandLimit m))
  unfold scaledDepthRatio
  generalize depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1))
    (μ / (r α * wd)) = D at hDenominatorCondition hDepthIdentity ⊢
  refine ⟨div_nonneg hDenominatorCondition hy.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hy]
    nlinarith
  · rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hμ0.le
    nlinarith [mul_nonneg (Nat.cast_nonneg m) hTransportedMembership.le]

/-- Shows that the scaled depth ratio increases by at most 10 when mu increases. -/
theorem scaled_depth_ratio_almost_antitone {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμμ' : μ ≤ μ') : scaledDepthRatio m A wd (r α) a μ' ≤ scaledDepthRatio m A wd (r α) a μ + 10 := by
  obtain ⟨hrw, hμ0, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  have h1 := (level_gadget_approx_depth_div h.m_ge A a (div_pos (hμ0.trans_le hμμ') hrw)).1
  have h2 := (level_gadget_approx_depth_div h.m_ge A a (div_pos hμ0 hrw)).2
  have h3 : (exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) (μ' / (r α * wd)) : ℝ) ≤
      exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) (μ / (r α * wd)) := by
    exact_mod_cast padded_count_antitone_mu _ _ (div_le_div_of_nonneg_right hμμ' hrw.le)
  unfold scaledDepthRatio
  linarith

/-- Shows that mu times the scaled depth ratio is monotone increasing above the lower grid endpoint. -/
theorem mul_scaled_depth_ratio_mono {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμμ' : μ ≤ μ') : μ * scaledDepthRatio m A wd (r α) a μ ≤ μ' * scaledDepthRatio m A wd (r α) a μ' := by
  obtain ⟨hrw, hμ0, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  have key : ∀ ν : ℝ, 0 < ν → ν * scaledDepthRatio m A wd (r α) a ν =
      r α * wd * depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1)) (ν / (r α * wd)) := by
    intro ν hν
    unfold scaledDepthRatio
    field_simp
  rw [key μ hμ0, key μ' (hμ0.trans_le hμμ')]
  exact mul_le_mul_of_nonneg_left (depth_monotone_mu (by bound)
    (band_offset_nonneg _ _ _) (div_le_div_of_nonneg_right hμμ' hrw.le)) hrw.le

/-- Bounds the scaled depth ratio above by the equivariant limit profile on the active interval. -/
theorem scaled_depth_ratio_le_limit_profile {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμ' : μ ≤ r α * ((m : ℝ) ^ 2 * wd)) :
    scaledDepthRatio m A wd (r α) a μ ≤ (stepBoxLimitData h α a hα).limitRankIntegrand μ := by
  classical
  obtain ⟨hrw, hμ0, hLineNormSqIneq⟩ := scaled_ratio_pos_and_ge h hα hμ
  obtain ⟨-, hTileStartLeEnd, hTK⟩ := h.tiles α hα
  have hL := h.one_le_lower_index
  have hF := (level_gadget_approx_depth_div h.m_ge A a (div_pos hμ0 hrw)).1
  have htop := hμ'.trans_eq (h.top_eq α hα)
  have hBetaLtMu := (lt_mul_of_one_lt_right g.base_scale_pos
    (Real.one_lt_exp_iff.mpr (mul_pos (by exact_mod_cast hL) g.log_step_pos))).trans_le hμ
  have hex : ∃ n : ℕ, μ ≤ g.β * Real.exp (n * g.η) := by aesop
  have hspec := Nat.find_spec hex
  have hTimeIndexBound := Nat.find_min' hex htop
  have hMinimizerCondition : ∀ j < Nat.find hex, ¬ μ ≤ g.β * Real.exp (j * g.η) := by simp_all
  generalize Nat.find hex = n₀ at hspec hTimeIndexBound hMinimizerCondition
  have hn1 : n₀ ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hspec
    linarith
  obtain ⟨i₀, rfl⟩ : ∃ i₀, n₀ = i₀ + 1 := ⟨n₀ - 1, by omega⟩
  have hUniformPointwiseBound := not_le.mp (hMinimizerCondition i₀ (by omega))
  have hIndexLtGridTop : i₀ < g.K := by omega
  have hmem : μ ∈ g.encodedInput i₀ := ⟨hUniformPointwiseBound, (by simp_all)⟩
  have hft : (stepBoxLimitData h α a hα).limitRankIntegrand μ = (stepBoxProfile g L m A k wd (r α) (tileEnd α) a i₀ : ℝ) := by
    simp only [EquivariantLimitData.limitRankIntegrand, stepBoxLimitData, not_le.mpr hBetaLtMu, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp_all
    · intro j _ hj
      rw [Set.indicator_of_notMem (Set.disjoint_right.mp (g.disjoint_log_grid_intervals hj) hmem), mul_zero]
    simp_all
  rw [hft]
  refine hF.trans ?_
  exact_mod_cast (by
    have IsEligiblePermMatch : i₀ < tileEnd α := by omega
    unfold stepBoxProfile
    by_cases hi : i₀ < L
    · simp only [hi, ↓reduceIte]
      exact level_gadget_le_initial_height m A k a hLineNormSqIneq
    · simp only [hi, IsEligiblePermMatch, ↓reduceIte]
      exact padded_count_antitone_mu _ _ (div_le_div_of_nonneg_right hUniformPointwiseBound.le hrw.le))

end
