module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Shukta.DigitFiltration.ShearedFourierStepKernels
public import ERH.Amplification.QuarticTileDepthBounds
public import Shukta.DigitFiltration.FractionalProjectiveSteps
public import ERH.Amplification.NodePairingErrorBounds
public import Mathlib
public import ERH.Amplification.SplitPrimeSampling

/-! Develops square-root modulus iteration and snapped grids, estimates shifted-step profiles and prime interval mass, and constructs rational box approximations with controlled reduction errors. -/

section
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

theorem is_bounded_decreasing_single_level {γ : ℝ → ℝ≥0} (hDigitWeightMeasurable : Measurable γ) (hWeightUniformlyBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    IsBoundedDecreasingDigitProfile 1 (singleLevelDigitProfile γ) := by
  obtain ⟨B, hB⟩ := hWeightUniformlyBounded
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩ <;> unfold singleLevelDigitProfile <;> split_ifs <;>
    first | exact measurable_const | simp_all

theorem ShuktaAnalyticData.special_fiber_digit_level_one (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {γ : ℝ → ℝ≥0}
    (hDigitWeightMeasurable : Measurable γ) (hWeightUniformlyBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsLocallyUniform E) :
    w.specialFiberDigitFiltration P 1 (singleLevelDigitProfile γ) E = w.specialFiberSingleDigitFiltration P γ (zmodBaseDigit (P : ℕ) 0 ∘ E) := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration ShuktaAnalyticData.specialFiberSingleDigitFiltration
  rw [dif_pos hP, Cone.assemble_eq_single_digit_of_tail_zero (w.sys P hP) (is_bounded_decreasing_single_level hDigitWeightMeasurable hWeightUniformlyBounded) rfl le_rfl hE]
  rfl

theorem ShuktaAnalyticData.multi_channel_digit_unit (w : ShuktaAnalyticData) (P : Nat.Primes) (n : ℕ) (a : Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) : w.assembleDigitBox P n a E = w.specialFiberDigitFiltration P n (a ()) (E ()) := by
  simp [assembleDigitBox]

theorem ShuktaAnalyticData.multi_channel_digit_sum_unit (w : ShuktaAnalyticData) (P : Nat.Primes) (n : ℕ) (a : Unit ⊕ Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit ⊕ Unit → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = w.specialFiberDigitFiltration P n (a (.inl ())) (E (.inl ())) ⊞₂ w.specialFiberDigitFiltration P n (a (.inr ())) (E (.inr ())) := by
  unfold ShuktaAnalyticData.assembleDigitBox
  rw [show (Finset.univ : Finset (Unit ⊕ Unit)) = {.inl (), .inr ()} by decide]
  exact FiniteDigitModels.convolution_pair_of_ne (by simp) _

section
open Shukta.DigitFiltrations.DigitProbabilityLemmas
variable {Γ : Type} [Fintype Γ]

theorem partition_norm_bound_of_entropy {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) : IsLocallyUniform fun o (_ : Unit) => E o :=
  locally_uniform_comp_equiv h (Equiv.funUnique Unit Γ).symm

theorem uniform_sum_elim_unit_pair {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform fun o (α : Unit ⊕ Unit) => Sum.elim (fun _ => E) (fun _ => E') α o := by
  convert (locally_uniform_comp_equiv h (((Equiv.funUnique Unit Γ).symm.prodCongr (Equiv.funUnique Unit Γ).symm).trans
      (Equiv.sumArrowEquivProdArrow Unit Unit Γ).symm)) using 1
  aesop



/-- Bounds the radial norm of a unit-bounded single-digit special-fiber filtration by sqrt(log P). -/
theorem ShuktaAnalyticData.radial_norm_single_digit_le (w : ShuktaAnalyticData) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (hDigitWeightMeasurable : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : DigitSampleSpace → ZMod (P : ℕ)} (he : IsLocallyUniform e) :
    radialNorm (w.specialFiberSingleDigitFiltration P γ e) ≤ Real.sqrt (Real.log P) := by
  have hEndpointWeightFormula : IsDigitWeight (P : ℕ) (restrictToDigitInterval P γ) := by
    have := Cone.DigitProfileTruncation.is_digit_weight_restrict_profile (p := (P : ℕ)) (is_bounded_decreasing_single_level hDigitWeightMeasurable ⟨1, hγ⟩) 0
    simpa
  have hDecompositionEq : ∀ μ, (restrictToDigitInterval P γ μ : ℝ) ≤ 1 := fun μ => by
    by_cases μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval (P : ℕ) <;> simp_all [restrictToDigitInterval]
  unfold ShuktaAnalyticData.specialFiberSingleDigitFiltration
  rw [((w.core P).core_map_preserves_pairing_norm _ 0).2]
  have hip := (w.digits P).cone_pairing_eq_joint_moment hEndpointWeightFormula hEndpointWeightFormula he
  have hsq : radialNorm ((w.digits P).specialFiberSingleDigitFiltration (restrictToDigitInterval P γ) e) ^ 2 = conePairing ((w.digits P).specialFiberSingleDigitFiltration (restrictToDigitInterval P γ) e) ((w.digits P).specialFiberSingleDigitFiltration (restrictToDigitInterval P γ) e) := by
    unfold conePairing
    simp
  obtain ⟨hfin, -, hTotalValuationComparison⟩ := (w.digits P).digit_measure_finite_support_mass
  rw [← Real.sqrt_sq (radial_norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [hsq, hip, ← hTotalValuationComparison]
  have : ∫ μ, ((restrictToDigitInterval P γ μ : ℝ) * (restrictToDigitInterval P γ μ : ℝ)) ∂(w.digits P).m ≤ ∫ _μ, (1 : ℝ) ∂(w.digits P).m := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      · simp
      · exact Filter.Eventually.of_forall fun μ => by
          bound
  simp_all

end

namespace ThreeNodeBump
theorem admissible_prime_weight_family {ω : PrimeWeightDistribution} {S r : ℝ} (hS : 1 ≤ S) (hrS : r ≤ S)
    (log_node_abs_le_sq : ∀ P ∈ ω.S, Real.log P ≤ S) {γ : Nat.Primes → ℝ → ℝ≥0}
    (hγ : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ r) :
    HasBoundedPrimeDigitProfiles ω S 1 fun P (_ : Unit) => singleLevelDigitProfile (γ P) := by
  refine ⟨fun P hP => ⟨fun _ => is_bounded_decreasing_single_level (hγ P hP).1 ⟨r.toNNReal, fun μ => NNReal.le_toNNReal_of_coe_le ((hγ P hP).2 μ)⟩, fun _ m μ => ?_⟩, by simp_all, fun P hP => by simp_all⟩
  by_cases hm : m = 0
  · simp only [singleLevelDigitProfile, hm]
    grind
  · simp [singleLevelDigitProfile, hm]
    linarith

end ThreeNodeBump

namespace ShiftedLatticeFiltration

/-- Specifies a measurable profile bounded by min(1, x) and supported on [1/l, 2]. -/
def IsNormalizedBumpProfile (l : ℝ) (e : ℝ → ℝ≥0) : Prop :=
  Measurable e ∧ (∀ x, e x ≤ 1) ∧ (∀ x, 0 ≤ x → (e x : ℝ) ≤ x) ∧ ∀ x, e x ≠ 0 → x ∈ Set.Icc (1 / l) 2

theorem IsNormalizedBumpProfile.dampedDigitWeight {l : ℝ} {e : ℝ → ℝ≥0} (h : IsNormalizedBumpProfile l e) (k : ℕ) : IsNormalizedBumpProfile l (dampedDigitWeight k e) := by
  obtain ⟨hm, h1, hx, hs⟩ := h
  refine ⟨measurable_trimmed_weight k hm, fun x => (trimmed_weight_le k e x).trans (h1 x),
    fun x hx0 => (NNReal.coe_le_coe.mpr (trimmed_weight_le k e x)).trans (hx x hx0), fun x h' => hs x fun h0 => h' (trimmed_weight_eq_zero_of_eq_zero h0)⟩

theorem IsNormalizedBumpProfile.iterate {l : ℝ} {e : ℝ → ℝ≥0} (h : IsNormalizedBumpProfile l e) (k n : ℕ) :
    IsNormalizedBumpProfile l ((ShuktaAnalysis.dampedDigitWeight k)^[n] e) :=
  Function.Iterate.rec (IsNormalizedBumpProfile l) h (fun _ h => h.dampedDigitWeight k) n



/-- Computes the scaled L1 mass l * integral e(x) dx of a normalized profile. -/
def scaledProfileMass (l : ℝ) (e : ℝ → ℝ≥0) : ℝ := l * ∫ x, (e x : ℝ)

theorem scaled_profile_mass_nonneg {l : ℝ} (hl : 0 ≤ l) (e : ℝ → ℝ≥0) : 0 ≤ scaledProfileMass l e :=
  mul_nonneg hl (integral_nonneg fun x => (e x).2)

theorem scaled_profile_mass_le_two_mul {l : ℝ} (hl : 0 < l) {e : ℝ → ℝ≥0} (he : IsNormalizedBumpProfile l e) : scaledProfileMass l e ≤ 2 * l := by
  obtain ⟨hm, h1, -, hs⟩ := he
  have hle : ∫ x, (e x : ℝ) ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (e x).2)
      ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : e x = 0
    · simpa [hx] using Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · have := hs x hx
      have := le_trans (by positivity) this.1
      simp_all
  unfold scaledProfileMass
  nlinarith [show ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x = 2 by simp]


theorem admissible_rescaled_profile_family {ω : PrimeWeightDistribution} {S l : ℝ} (hS : 1 ≤ S) (hDigitLogNonneg : ∀ P ∈ ω.S, Real.log P ≤ S) {e : ℝ → ℝ≥0}
    (he : IsNormalizedBumpProfile l e) :
    HasBoundedPrimeDigitProfiles ω S 1 (fun _ (_ : Unit) => singleLevelDigitProfile fun μ => e (μ / l)) :=
  ThreeNodeBump.admissible_prime_weight_family (γ := fun _ μ => e (μ / l)) hS hS hDigitLogNonneg fun _ _ =>
    ⟨he.1.comp (measurable_id.div_const l), fun _ => by exact_mod_cast he.2.1 _⟩


end ShiftedLatticeFiltration

/-- Returns the number of bootstrap trimming iterations ceil(4 * L). -/
def bootstrapIterCount (L : ℝ) : ℕ := ⌈4 * L⌉₊

/-- Returns the trimming arity 20 * ceil(4 * L) used in the modulus bootstrap. -/
def bootstrapTrimArity (L : ℝ) : ℕ := 20 * bootstrapIterCount L

/-- Applies the digit-weight trimming operator ceil(4 * L) times to an initial profile. -/
def iteratedTrimProfile (L : ℝ) (e₀ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (dampedDigitWeight (bootstrapTrimArity L))^[bootstrapIterCount L] e₀











theorem single_level_profile_sub_const (g : ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun i μ => singleLevelDigitProfile g i μ - θ) = singleLevelDigitProfile fun μ => g μ - θ := by
  funext i μ
  by_cases h : i = 0 <;> simp [singleLevelDigitProfile, h]

theorem smul_single_level_profile (c : ℝ≥0) (g : ℝ → ℝ≥0) : c • singleLevelDigitProfile g = singleLevelDigitProfile (c • g) := by
  funext i μ
  by_cases h : i = 0 <;> simp [singleLevelDigitProfile, h]

theorem inv_eta_mul_scaled_tent_toNNReal {η : ℝ} (hη : 0 < η) (x : ℝ) :
    (1 / η).toNNReal * (η * normalizedWindowTent η x).toNNReal = (normalizedWindowTent η x).toNNReal := by
  rw [← Real.toNNReal_mul (by positivity)]
  field_simp




namespace ThreeNodeBump

/-- Defines the 2x2 integer upper-triangular shear matrix !![1, -v; 0, 1]. -/
def negShearIntMatrix (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(v : ℤ); 0, 1]

/-- Verifies determinant, pairwise separation, height, and off-node properties for the three bump matrices. -/
theorem three_node_shear_matrix_props :
    (∀ v : Fin 3, (negShearIntMatrix (standardTripleLabels v)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 => negShearIntMatrix (standardTripleLabels v) 0 0 * negShearIntMatrix (standardTripleLabels v') 0 1 -
        negShearIntMatrix (standardTripleLabels v) 0 1 * negShearIntMatrix (standardTripleLabels v') 0 0 ≠ 0) ∧
      (∀ v : Fin 3, intMatrixMaxAbs (negShearIntMatrix (standardTripleLabels v)) ≤ 6) ∧ IsCoprime ((6, 1) : ℤ × ℤ).1 ((6, 1) : ℤ × ℤ).2 ∧
      (∀ v : Fin 3, negShearIntMatrix (standardTripleLabels v) 0 0 * ((6, 1) : ℤ × ℤ).1 + negShearIntMatrix (standardTripleLabels v) 0 1 * ((6, 1) : ℤ × ℤ).2 ≠ 0) ∧
      ht ((6, 1) : ℤ × ℤ) ≤ Real.log ((6 : ℕ) : ℝ) := by
  refine ⟨by decide, fun v v' _ => ?_, by decide, by norm_num, by decide, by aesop⟩
  fin_cases v <;> fin_cases v' <;> simp_all [negShearIntMatrix, standardTripleLabels]

theorem uniform_add_const_mul {R : Type} [CommRing R] [Fintype R] {A B : DigitSampleSpace → R} (h : IsLocallyUniform (commonRefinement A B))
    (c : R) : IsLocallyUniform fun ω => A ω + c * B ω := by
  let e : R × R ≃ R × R := ⟨fun x => (x.1 + c * x.2, x.2), fun x => (x.1 - c * x.2, x.2), fun x => by simp, fun x => by simp⟩
  have h2 := h.comp (equal_fiber_sizes_of_equiv e)
  exact IsLocallyUniform.joint_uniform_fst (E' := B) (by simpa)

open Classical in
theorem projective_conv_three_nodes_eq {A : ArithmeticShukta} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (primeFieldAlgClosure P) → (A.res P).M.F)
    (hz : ∀ v, z ((((standardTripleLabels v : ℕ) : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = y v) :
    projectiveConv (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((standardTripleLabels v : ℕ) : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))) z
        (((6 : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) =
      integerNodeProjectiveConv (P : ℕ) (fun i => ((standardTripleLabels i : ℕ) : ℤ)) y 6 := by
  rw [InvariantSplitWitness.node_conv_eq_fourier_kernel (w := fun x => z (primePointEmbedding (P : ℕ) x)) (fun i => by bound) 6,
    ← Shukta.DigitFiltrationSynthesis.ProjectiveFiberConvolution.projective_conv_prime_embed_eq_real, InvariantSplitWitness.prime_point_embedding_int_node]
  congr 1
  ext x
  simp [InvariantSplitWitness.standardTriple, InvariantSplitWitness.prime_point_embedding_int_node]

end ThreeNodeBump

namespace ThreeNodeBudget


theorem sqrt_log_degree_radius_le {S L : ℝ} (hL : 2 ≤ L) (hS : 1 ≤ S) (hLogScaleComparison : Real.log S ≤ L) :
    0 ≤ 20 * √L * √(1 + Real.log (√L * S)) + 2 ∧ 20 * √L * √(1 + Real.log (√L * S)) + 2 ≤ 41 * L := by
  have hZeroTermFiniteOrScalePos : 0 < L := by linarith
  have hsL := Real.sqrt_pos.mpr hZeroTermFiniteOrScalePos
  have hOneLeSqrtL : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have hSqrtLLeL : √L ≤ L := by simp_all
  have hLogArgumentExpansion : Real.log (√L * S) = Real.log √L + Real.log S := Real.log_mul hsL.ne' (by linarith)
  have hLogSqrtLLeL : Real.log √L ≤ L := (Real.log_le_sub_one_of_pos hsL).trans (by linarith)
  have key : √L * √(1 + Real.log (√L * S)) ≤ 2 * L := by
    rw [← Real.sqrt_mul hZeroTermFiniteOrScalePos.le]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  bound

/-- Bounds the rescaled three-node degree budget by l * L^(c0 + 40). -/
theorem rescaled_three_node_budget_le {L l R : ℝ} {c₀ : ℕ} (hL : 2 ≤ L) (hl : 2 ≤ l) (hLogLLeL : Real.log l ≤ L)
    (hZeroCondition : 0 ≤ R) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * L ^ c₀) +
      4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * L ^ (c₀ + 40) := by
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hl0.le), inv_mul_le_iff₀ hl0]
  simp 
  have hT : l * R + 3 ≤ 42 * (l * L) := by nlinarith
  have hX : 4000 * (3 * (l * R + 3)) ^ 2 * Real.log (2 * 6 * (3 * (l * R + 3))) ≤ 4000 * (126 * (l * L)) ^ 2 * (13 * L) :=
    mul_le_mul (by have := pow_le_pow_left₀ (by positivity) (show 3 * (l * R + 3) ≤ 126 * (l * L) by linarith) 2
                   linarith) (by
    have h1 := Real.log_le_log (by positivity) (show 2 * 6 * (3 * (l * R + 3)) ≤ L ^ 11 * l * L by
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 11) (mul_pos hl0 hL0).le, mul_pos hl0 hL0])
    rw [Real.log_mul (by positivity) hL0.ne', Real.log_mul (by positivity) hl0.ne', Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_le_sub_one_of_pos hL0])
      (Real.log_nonneg (by nlinarith)) (by positivity)
  have hM : 1 ≤ L ^ c₀ := by bound
  have h3 : 1 ≤ L ^ 3 := by bound
  have key : 3 * L ^ c₀ + 825552000 * L ^ 3 ≤ L ^ c₀ * L ^ 37 * L ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 37) (by positivity : (0 : ℝ) ≤ L ^ c₀ * L ^ 3)]
  calc _ ≤ l * l * (L ^ c₀ * L ^ 37 * L ^ 3) := by nlinarith
    _ = l * (l * L ^ (c₀ + 40)) := by ring

theorem rescaled_three_node_radius_le {S L l R : ℝ} (hS : 100 ≤ S) (hDualCompSum : L ≤ S) (hl : 1 ≤ l) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3) + 2 * ((3 : ℕ) : ℝ)) ≤ S ^ 7 := by
  have hl : 0 < l := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hl.le), inv_mul_le_iff₀ hl]
  push_cast
  have := pow_le_pow_left₀ (by norm_num) hS 6
  have : 138 * S ≤ S ^ 7 := by nlinarith
  nlinarith


end ThreeNodeBudget

section
attribute [-instance] Shukta.PrimeLocalFiltrationGeometry.instFactPrimeOfNatPrimes
end




/-- Interleaves two copies of Fin (2^r) into Fin (2^(r+1)) as even and odd indices. -/
def finPowTwoInterleaveEquiv (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun β => ⟨2 * β, by have := β.2; rw [pow_succ]; omega⟩)
      (fun β => ⟨2 * β + 1, by have := β.2; rw [pow_succ]; omega⟩))
    (by
      constructor
      · rintro (x | x) (y | y) hxy <;> simp [Fin.ext_iff] at hxy
        · exact congrArg Sum.inl (Fin.ext hxy)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext hxy)
      · intro k
        have hk : (k : ℕ) < 2 ^ r * 2 := lt_of_lt_of_eq k.2 (pow_succ 2 r)
        rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
        · exact ⟨Sum.inl ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩
        · exact ⟨Sum.inr ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩)

theorem fin_pow_two_interleave_inl (r : ℕ) (β : Fin (2 ^ r)) : ((finPowTwoInterleaveEquiv r (Sum.inl β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β :=
  rfl

theorem fin_pow_two_interleave_inr (r : ℕ) (β : Fin (2 ^ r)) :
    ((finPowTwoInterleaveEquiv r (Sum.inr β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β + 1 :=
  rfl


section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

omit [DecidableEq σ] in
theorem HasBoundedPrimeDigitProfiles.split {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  refine ⟨fun P hP => ⟨fun α => ?_, fun α => ?_⟩, by simp; linarith, ha.2.2⟩ <;> cases α
  exacts [((ha.1 P hP).1 _).min_threshold θ, ((ha.1 P hP).1 _).sub_threshold θ, fun m μ => (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((ha.1 P hP).2 _ m μ), fun m μ => (NNReal.coe_le_coe.2 tsub_le_self).trans ((ha.1 P hP).2 _ m μ)]




end Shapes


end ShuktaAnalysis

namespace ShuktaAnalysis

/-- Converts the asymmetric tent bump function into an NNReal-valued digit profile. -/
def nnrealTentBump (η : ℝ) : ℝ → ℝ≥0 := fun x => (asymmetricTentBump η x).toNNReal

namespace TentKernelVerify

theorem asymmetric_tent_bump_nonneg {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ asymmetricTentBump η x := by
  unfold asymmetricTentBump
  positivity

theorem asymmetric_tent_bump_le_half {η : ℝ} (hη : 0 < η) (x : ℝ) : asymmetricTentBump η x ≤ 1 / 2 := by
  unfold asymmetricTentBump
  rw [div_le_iff₀ hη, max_le_iff, min_le_iff]
  grind

theorem asymmetric_tent_bump_pos_mem_Ioo {η x : ℝ} (hη : 0 < η) (h : 0 < asymmetricTentBump η x) :
    x ∈ Set.Ioo (1 - η / 4) (1 + η / 2) := by
  unfold asymmetricTentBump at h
  have hm : 0 < min (1 + η / 2 - x) (2 * x - 2 + η / 2) := by
    simp_all
  grind

theorem quarter_le_asymmetric_tent_bump {η x : ℝ} (hη : 0 < η) (hx : x ∈ Set.Icc (1 - η / 8) (1 + η / 8)) :
    1 / 4 ≤ asymmetricTentBump η x := by
  unfold asymmetricTentBump
  rw [le_div_iff₀ hη]
  grind

theorem asymmetric_tent_bump_lipschitz {η : ℝ} (hη : 0 < η) (x y : ℝ) : |asymmetricTentBump η x - asymmetricTentBump η y| ≤ 2 / η * |x - y| := by
  unfold asymmetricTentBump
  rw [← sub_div, abs_div, abs_of_pos hη, div_le_iff₀ hη]
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0
    (min (1 + η / 2 - y) (2 * y - 2 + η / 2))
  have h2 := abs_min_sub_min_le_max (1 + η / 2 - x) (2 * x - 2 + η / 2) (1 + η / 2 - y) (2 * y - 2 + η / 2)
  have e1 : |1 + η / 2 - x - (1 + η / 2 - y)| = |x - y| := by
    grind
  have e2 : |2 * x - 2 + η / 2 - (2 * y - 2 + η / 2)| = 2 * |x - y| := by
    grind
  rw [sub_self, abs_zero] at h1
  rw [(max_eq_right (by grind))] at h2
  have h5 : 2 / η * |x - y| * η = 2 * |x - y| := by field_simp
  grind

theorem coe_trimmed_weight_eq_max (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (dampedDigitWeight k f μ : ℝ) = max ((f μ : ℝ) - max μ 0 / k) ((f μ : ℝ) / 2) := by
  unfold dampedDigitWeight
  simp [NNReal.coe_max, NNReal.coe_sub_def, Real.coe_toNNReal', NNReal.coe_natCast, NNReal.coe_ofNat]
  have h0 : (0 : ℝ) ≤ (f μ : ℝ) / 2 := by positivity
  grind

theorem sub_div_le_trimmed_weight (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (f μ : ℝ) - max μ 0 / k ≤ dampedDigitWeight k f μ := by
  rw [coe_trimmed_weight_eq_max]
  simp

theorem trimmed_weight_lipschitz (k : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) (x y : ℝ) :
    |(dampedDigitWeight k f x : ℝ) - dampedDigitWeight k f y| ≤ (C + 1 / k) * |x - y| := by
  rw [coe_trimmed_weight_eq_max, coe_trimmed_weight_eq_max]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · calc |(f x : ℝ) - max x 0 / k - ((f y : ℝ) - max y 0 / k)|
        = |((f x : ℝ) - f y) - (max x 0 / k - max y 0 / k)| := by ring
      _ ≤ |(f x : ℝ) - f y| + |max x 0 / k - max y 0 / k| := abs_sub _ _
      _ ≤ C * |x - y| + 1 / k * |x - y| := add_le_add (hf x y) (by
      rw [← sub_div, abs_div, Nat.abs_cast, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y 0) (Nat.cast_nonneg k))
      _ = (C + 1 / k) * |x - y| := by ring
  · rw [← sub_div, abs_div, abs_two]
    nlinarith [hf x y, abs_nonneg (x - y), (by positivity : (0 : ℝ) ≤ 1 / k)]

theorem iter_trimmed_weight_le (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : ((dampedDigitWeight k)^[n] f μ : ℝ) ≤ f μ :=
  Function.Iterate.rec (fun g => ∀ μ, (g μ : ℝ) ≤ f μ) (fun _ => le_rfl) (fun g hg μ => (NNReal.coe_le_coe.2 (trimmed_weight_le k g μ)).trans (hg μ)) n μ

theorem sub_iter_mul_div_le_iter_trimmed (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f μ : ℝ) - n * (max μ 0 / k) ≤ (dampedDigitWeight k)^[n] f μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := sub_div_le_trimmed_weight k ((dampedDigitWeight k)^[n] f) μ
    grind

theorem iter_trimmed_weight_lipschitz (k n : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) :
    ∀ x y : ℝ, |((dampedDigitWeight k)^[n] f x : ℝ) - (dampedDigitWeight k)^[n] f y| ≤ (C + n * (1 / k)) * |x - y| := by
  induction n with
  | zero => simp_all
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply']
    have h1 := trimmed_weight_lipschitz k (by positivity) ih x y
    grind

theorem coe_nnreal_tent_bump {η : ℝ} (hη : 0 < η) (x : ℝ) : (nnrealTentBump η x : ℝ) = asymmetricTentBump η x :=
  Real.coe_toNNReal _ (asymmetric_tent_bump_nonneg hη x)

end TentKernelVerify

open TentKernelVerify

theorem measurable_nnreal_tent_bump (η : ℝ) : Measurable (nnrealTentBump η) :=
  (show Continuous (asymmetricTentBump η) by unfold asymmetricTentBump; fun_prop).measurable.real_toNNReal


theorem nnreal_tent_bump_le_one {η : ℝ} (hη : 0 < η) (x : ℝ) : nnrealTentBump η x ≤ 1 :=
  Real.toNNReal_le_one.2 (by linarith [asymmetric_tent_bump_le_half hη x])

theorem nnreal_tent_bump_le_self {η : ℝ} (hη : 0 < η) (hContEps : η ≤ 1 / 5) (x : ℝ) (hx : 0 ≤ x) :
    (nnrealTentBump η x : ℝ) ≤ x := by
  rw [coe_nnreal_tent_bump hη]
  rcases le_or_gt (1 / 2) x with h | h
  · exact (asymmetric_tent_bump_le_half hη x).trans h
  grind [asymmetricTentBump]

theorem nnreal_tent_bump_support_subset {η l : ℝ} (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hl : 2 ≤ l) (x : ℝ)
    (hx : nnrealTentBump η x ≠ 0) : x ∈ Set.Icc (1 / l) 2 := by
  obtain ⟨h1, h2⟩ := asymmetric_tent_bump_pos_mem_Ioo hη (not_le.mp fun hle => hx (Real.toNNReal_eq_zero.mpr hle))
  refine ⟨?_, by linarith⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem measurable_iterated_trim_tent (η L : ℝ) : Measurable (iteratedTrimProfile L (nnrealTentBump η)) :=
  Function.Iterate.rec Measurable (measurable_nnreal_tent_bump η) (fun _ => measurable_trimmed_weight _) _

/-- Proves that the iterated trimmed tent bump satisfies all tiled-window kernel axioms. -/
theorem is_tiled_kernel_iter_trim_tent {η L : ℝ} (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hL : 1 ≤ L) :
    IsTiledWindowKernel η fun x => (iteratedTrimProfile L (nnrealTentBump η) x : ℝ) := by
  have hScaledWidthPowerLeLo : (bootstrapIterCount L : ℝ) * (1 / (bootstrapTrimArity L : ℝ)) = 1 / 20 := by
    have : (bootstrapIterCount L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    unfold bootstrapTrimArity
    simp_all
  have hle := fun x =>
    (iter_trimmed_weight_le (bootstrapTrimArity L) (bootstrapIterCount L) (nnrealTentBump η) x).trans_eq (coe_nnreal_tent_bump hη x)
  refine ⟨fun x hx => asymmetric_tent_bump_pos_mem_Ioo hη ((asymmetric_tent_bump_nonneg hη x).lt_of_ne fun h =>
    hx (le_antisymm ((hle x).trans h.symm.le) (NNReal.coe_nonneg _))), fun x => NNReal.coe_nonneg _,
    fun x => (hle x).trans (asymmetric_tent_bump_le_half hη x), ?_, ?_⟩
  · intro x y
    have h := iter_trimmed_weight_lipschitz (bootstrapTrimArity L) (bootstrapIterCount L) (f := nnrealTentBump η) (C := 2 / η)
      (by positivity) (fun x y => by rw [coe_nnreal_tent_bump hη, coe_nnreal_tent_bump hη]
                                     exact asymmetric_tent_bump_lipschitz hη x y) x y
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · intro x hx
    have h := sub_iter_mul_div_le_iter_trimmed (bootstrapTrimArity L) (bootstrapIterCount L) (nnrealTentBump η) x
    rw [coe_nnreal_tent_bump hη] at h
    have hq := quarter_le_asymmetric_tent_bump hη hx
    obtain ⟨hx1, hx2⟩ := hx
    have he : (bootstrapIterCount L : ℝ) * (max x 0 / bootstrapTrimArity L) = x / 20 := by
      grind
    rw [he] at h
    have h' : asymmetricTentBump η x - x / 20 ≤ (iteratedTrimProfile L (nnrealTentBump η) x : ℝ) := h
    linarith

end ShuktaAnalysis

namespace ShuktaAnalysis.SplitWindowArithmetic
open ShuktaAnalysis

theorem piecewise_value_apply_mem {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) (μ : ℝ) :
    tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∈
      Set.Icc 0 1 := by
  unfold tiledWindowProfile
  split_ifs
  · exact discrete_window_mem_Icc (is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) hℓ) (by norm_num)
      (by norm_num) hh hh' j₁ j₂ _
  simp

theorem tiled_window_eq_zero_of_outside {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hβ : 0 < β)
    {j₁ j₂ : ℤ} {μ : ℝ} (hμ : β * Real.exp (((j₂ : ℝ) + kernelSupportRadius (1 / 20) h₀) * h₀) ≤ μ) :
    tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ = 0 := by
  have hμ0 := lt_of_lt_of_le (by positivity) hμ
  unfold tiledWindowProfile
  simp [hμ0]
  apply discrete_window_eq_zero_outside (is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) hℓ) (by norm_num) (by norm_num) hh
  intro hmem
  refine absurd hmem.2 (not_lt.mpr (Int.le_floor.mpr ?_))
  rw [le_div_iff₀ hh, Real.le_log_iff_exp_le (div_pos hμ0 hβ), le_div_iff₀ hβ, mul_comm]
  simp_all

theorem integral_tent_tiled_window_bounds {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀)
    (hh' : h₀ ≤ (1 / 20) ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) :
    0 ≤ ∫ μ, tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∧
      ∫ μ, tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ≤
        β * Real.exp (((j₂ : ℝ) + kernelSupportRadius (1 / 20) h₀) * h₀) := by
  set t := β * Real.exp (((j₂ : ℝ) + kernelSupportRadius (1 / 20) h₀) * h₀)
  have hPositiveOrNonneg : 0 ≤ t := by positivity
  have hmem := piecewise_value_apply_mem (β := β) hℓ hh hh' j₁ j₂
  refine ⟨integral_nonneg fun μ => (hmem μ).1, ?_⟩
  calc _ ≤ ∫ μ, (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (hmem μ).1) ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp)))
          (Filter.Eventually.of_forall (by
    intro μ
    by_cases hμ : μ ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hμ]
      exact (hmem μ).2
    · rw [Set.indicator_of_notMem hμ]
      rcases le_or_gt μ 0 with h0 | h0
      · simp only [tiledWindowProfile, not_lt.mpr h0, ↓reduceIte, le_refl]
      · exact (tiled_window_eq_zero_of_outside hℓ hh hβ (not_lt.mp fun hc => hμ ⟨h0, hc.le⟩)).le))
    _ = t := by
        rw [integral_indicator_const _ measurableSet_Ioc]
        simp [hPositiveOrNonneg]

theorem is_bounded_decreasing_tent_window {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) :
    IsBoundedDecreasingDigitProfile 1 (singleLevelDigitProfile fun μ => (tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) ∧
      ∀ n μ, ((singleLevelDigitProfile (fun μ => (tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) n μ : ℝ≥0) : ℝ) ≤ 1 := by
  have hmem := piecewise_value_apply_mem (β := β) hℓ hh hh' j₁ j₂
  refine ⟨is_bounded_decreasing_single_level (TiledWindowSupport.measurable_tiled_window _ _ _ _ _ _).real_toNNReal
    ⟨1, fun μ => Real.toNNReal_le_one.mpr (hmem μ).2⟩, fun n μ => ?_⟩
  unfold singleLevelDigitProfile
  aesop



theorem split_single_level_eq_ramp_slice {h : ℕ} {φ : ℝ → ℝ} (h0 : ∀ μ, 0 ≤ φ μ) :
    (fun _ (α : Fin (2 ^ h)) (n : ℕ) (μ : ℝ) =>
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * ((singleLevelDigitProfile (fun μ => (φ μ).toNNReal) n μ : ℝ≥0) : ℝ) / 1 - α))) =
      fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLevelDigitProfile fun μ => (basePoint (2 ^ h) α (φ μ)).toNNReal := by
  funext P α n μ
  rcases n with _ | n
  · simp [singleLevelDigitProfile]
    apply NNReal.coe_injective
    simp only [NNReal.coe_min, basePoint, max_eq_left (h0 μ)]
    simp
  simp [singleLevelDigitProfile]

end ShuktaAnalysis.SplitWindowArithmetic

namespace ShuktaAnalysis.GridWindowSetup
open Shukta Shukta.DigitFiltrations MetricCone

def edgeLocalRealization (g : IsScaledIntegral) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

/-- Tiled smoothed window supported between scales m*wd and m^2*wd with step m^-40. -/
def gridMainWindow (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) ((m : ℝ) ^ 40)⁻¹
    (g.gridEndpoint L / 2) (edgeLocalRealization g L m (m * wd)) (edgeLocalRealization g L m ((m : ℝ) ^ 2 * wd))

theorem grid_main_window_eq_zero_of_nonpos (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    gridMainWindow g L m ℓ wd μ = 0 := by
  simp [gridMainWindow, tiledWindowProfile, not_lt.mpr hμ]




theorem edge_index_bound {g : IsScaledIntegral} {L m : ℕ} {x : ℝ} (hm : 2 ≤ (m : ℝ)) (hx : g.gridEndpoint L ≤ x) :
    0 ≤ edgeLocalRealization g L m x ∧ g.gridEndpoint L / 2 * Real.exp (((edgeLocalRealization g L m x : ℝ) +
      kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 3 * x := by
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  have h0 : 0 < ((m : ℝ) ^ 40)⁻¹ := by positivity
  have h1 : ((m : ℝ) ^ 40)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (hm.trans (le_self_pow₀ (by linarith) (by norm_num)))
  have e1 := (le_div_iff₀ h0).mp (Int.floor_le (Real.log (x / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹))
  have e2 := (lt_div_iff₀ h0).mp (by linarith [Nat.ceil_lt_add_one (show 0 ≤ (1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ by positivity)] :
    (⌈(1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹⌉₊ : ℝ) - 1 < 1 / 20 / ((m : ℝ) ^ 40)⁻¹)
  refine ⟨Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]
                                                                linarith)) h0.le), ?_⟩
  calc _ ≤ g.gridEndpoint L / 2 * Real.exp (Real.log (x / (g.gridEndpoint L / 2)) + 1) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold edgeLocalRealization kernelSupportRadius
                                                           linarith)) (by linarith)
    _ = x * Real.exp 1 := by rw [Real.exp_add, Real.exp_log (div_pos (by linarith) (by linarith))]
                             field_simp
    _ ≤ 3 * x := by nlinarith [Real.exp_one_lt_d9]

/-- Bounds the floor-log endpoint indices and upper support scale of the grid main window. -/
theorem grid_window_index_bounds {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    0 ≤ edgeLocalRealization g L m (m * wd) ∧ edgeLocalRealization g L m (m * wd) ≤ edgeLocalRealization g L m ((m : ℝ) ^ 2 * wd) ∧
      g.gridEndpoint L / 2 * Real.exp (((edgeLocalRealization g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
        kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  have hm : (2 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  have hw := le_trans (le_mul_of_one_le_right hj.le (one_le_pow₀ (by linarith))) hR.half_width_le_window_log_width
  have h1 : g.gridEndpoint L ≤ m * wd := by nlinarith
  have h2 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by nlinarith
  have h3 := (edge_index_bound hm (h1.trans h2)).2
  refine ⟨(edge_index_bound hm h1).1, Int.floor_le_floor (div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith)
    (by linarith)) (div_le_div_of_nonneg_right h2 (by linarith))) (by positivity)), by linarith⟩

theorem grid_main_window_nonneg (g : IsScaledIntegral) (L m : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ 200 * ℓ) (wd μ : ℝ) :
    0 ≤ gridMainWindow g L m ℓ wd μ := by
  unfold gridMainWindow tiledWindowProfile
  split_ifs
  · exact TiledWindowSupport.discrete_window_nonneg (is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) hℓ) (by norm_num) _ _ _
  simp

/-- Verifies that each split ramp of the grid-scale tiled window defines a bounded decreasing single-level digit profile. -/
theorem isBoundedDecreasing_split_grid_window (g : IsScaledIntegral) (L m h : ℕ) (ℓ wd : ℝ) (α : ℕ) :
    IsBoundedDecreasingDigitProfile 1 (singleLevelDigitProfile fun μ => (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ)).toNNReal) :=
  is_bounded_decreasing_single_level (TiledWindowSupport.measurable_comp_linearSliceRamp _ α (TiledWindowSupport.measurable_tiled_window _ _ _ _ _ _)).real_toNNReal
    ⟨1, fun μ => by simpa using TiledWindowSupport.ramp_slice_le_one _ α _⟩

theorem split_grid_window_profile_le_one (g : IsScaledIntegral) (L m h : ℕ) (ℓ wd : ℝ) (α i : ℕ) (μ : ℝ) :
    ((singleLevelDigitProfile (fun μ => (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 := by
  unfold singleLevelDigitProfile
  split_ifs <;> simp [TiledWindowSupport.ramp_slice_le_one]

theorem exists_pos_support_grid_main_window (g : IsScaledIntegral) (L m : ℕ) {ℓ : ℝ} (wd : ℝ) (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ μ, gridMainWindow g L m ℓ wd μ ≠ 0 → μ ∈ Set.Icc lo hi := by
  unfold gridMainWindow tiledWindowProfile
  generalize hh₀ : ((m : ℝ) ^ 40)⁻¹ = h₀
  generalize hβ' : g.gridEndpoint L / 2 = β'
  generalize edgeLocalRealization g L m (m * wd) = j₁
  generalize edgeLocalRealization g L m ((m : ℝ) ^ 2 * wd) = j₂
  have hh : 0 < h₀ := hh₀ ▸ by positivity
  have hβ : 0 < β' := hβ' ▸ half_pos (mul_pos g.base_scale_pos (Real.exp_pos _))
  refine ⟨β' * Real.exp ((j₁ - kernelSupportRadius (1 / 20) h₀) * h₀), β' * Real.exp ((j₂ + kernelSupportRadius (1 / 20) h₀) * h₀), by positivity, fun μ hμ => ?_⟩
  split_ifs at hμ with hpos
  · have ht := mt (TiledWindowSupport.tiled_window_eq_zero_of_outside (is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) hℓ) (by norm_num) (by norm_num) hh) hμ
    push Not at ht
    set x := Real.log (μ / β') / h₀
    have hx1 := (by exact_mod_cast ht.1 : (j₁ : ℝ) - kernelSupportRadius (1 / 20) h₀ ≤ ⌊x⌋).trans (Int.floor_le x)
    have hx2 : x ≤ (j₂ : ℝ) + kernelSupportRadius (1 / 20) h₀ := (Int.lt_floor_add_one x).le.trans (by exact_mod_cast Int.add_one_le_iff.mpr ht.2)
    have hμβ : μ = β' * Real.exp (x * h₀) := by
      rw [div_mul_cancel₀ _ hh.ne', Real.exp_log (div_pos hpos hβ)]
      field_simp
    rw [hμβ]
    constructor <;> gcongr
  simp_all

theorem measurable_step_profile (g : IsScaledIntegral) (i₀ i₁ i : ℕ) : Measurable (g.intervalBlockDigitProfile i₀ i₁ i) := by
  unfold IsScaledIntegral.intervalBlockDigitProfile
  split_ifs
  · exact Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator measurableSet_Ioc
  simp

theorem step_profile_le_upper_idx (g : IsScaledIntegral) (i₀ i₁ i : ℕ) (μ : ℝ) : ((g.intervalBlockDigitProfile i₀ i₁ i μ : ℝ≥0) : ℝ) ≤ i₁ := by
  unfold IsScaledIntegral.intervalBlockDigitProfile
  split_ifs
  · exact (NNReal.coe_le_coe.mpr (Finset.sum_le_card_nsmul _ _ 1 fun j _ => Set.indicator_le (fun _ _ => le_rfl) μ)).trans (by simp only [Nat.card_Ico, nsmul_eq_mul, mul_one, NNReal.coe_natCast]; simp)
  simp

theorem step_profile_ne_zero_imp (g : IsScaledIntegral) (i₀ i₁ i : ℕ) (μ : ℝ) (h : g.intervalBlockDigitProfile i₀ i₁ i μ ≠ 0) :
    i = 0 ∧ μ ∈ Set.Icc g.β (g.β * Real.exp (i₁ * g.η)) := by
  unfold IsScaledIntegral.intervalBlockDigitProfile at h
  split_ifs at h with hi
  · obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2⟩ := Set.mem_of_indicator_ne_zero hj0
    have := g.log_step_pos
    have : ((j : ℝ) + 1) ≤ i₁ := by exact_mod_cast (Finset.mem_Ico.mp hj).2
    exact ⟨hi, (le_mul_of_one_le_right g.base_scale_pos.le (Real.one_le_exp (by positivity))).trans h1.le, h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) g.base_scale_pos.le)⟩
  simp_all

/-- Bounds the cone distance between a split grid-window profile and a step profile by their logarithmic L2 integral. -/
theorem cone_dist_split_window_le_integral (p : ℕ) [Fact p.Prime] (g : IsScaledIntegral) (L m h : ℕ) {ℓ : ℝ} (wd : ℝ)
    (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) (α i₀ i₁ : ℕ) :
    Cone.submoduleDimensionGap p 1 (singleLevelDigitProfile fun μ => (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ)).toNNReal) (g.intervalBlockDigitProfile i₀ i₁) ≤
      ∫ μ in Set.Ioi (0 : ℝ), (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ) - g.intervalBlockDigitProfile i₀ i₁ 0 μ) ^ 2 / μ := by
  obtain ⟨lo, hi, hlo, hsupp⟩ := exists_pos_support_grid_main_window g L m wd hm hℓ
  have key := profile_error_le_sum_log_integrals p 1 (lo := min lo g.β) (hi := max hi (g.β * Real.exp (i₁ * g.η)))
    (C := 1 + i₁) (lt_min hlo g.base_scale_pos) (isBoundedDecreasing_split_grid_window g L m h ℓ wd α).1 (fun i => measurable_step_profile g i₀ i₁ i)
    (fun i μ => ⟨(split_grid_window_profile_le_one g L m h ℓ wd α i μ).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),
      (step_profile_le_upper_idx g i₀ i₁ i μ).trans (by linarith)⟩) ?_
  · refine key.trans_eq ?_
    rw [Finset.sum_range_one]
    simp [singleLevelDigitProfile, Real.coe_toNNReal _ (StepGadgetThresholdLemmas.linearSliceRamp_nonneg_and_le_one _ _ _).1]
  · rintro i μ (h' | h')
    · unfold singleLevelDigitProfile at h'
      split_ifs at h'
      · have := hsupp μ fun h0 => h' (by simp [h0, TiledWindowSupport.ramp_slice_zero])
        simp_all
      simp_all
    · have := (step_profile_ne_zero_imp g i₀ i₁ i μ h').2
      simp_all

end ShuktaAnalysis.GridWindowSetup

namespace ShuktaAnalysis

/-- Real-valued version of the iterated smoothed bump kernel at scale L and width eta. -/
abbrev iteratedBumpReal (L η : ℝ) : ℝ → ℝ := fun x => (iteratedTrimProfile L (nnrealTentBump η) x : ℝ)

/-- Integer log-grid index corresponding to scale x relative to half the base cutoff. -/
def gridWindowIndex (g : IsScaledIntegral) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

/-- Tiled smoothed window on the exponential grid with step m^-40 and iterated bump kernel. -/
def gridTiledWindow (g : IsScaledIntegral) (L m : ℕ) (ℓ : ℝ) (j₁ j₂ : ℤ) : ℝ → ℝ :=
  tiledWindowProfile (iteratedBumpReal (200 * ℓ) (1 / 20)) (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.gridEndpoint L / 2) j₁ j₂

/-- Grid-tiled smoothed window spanning scales from the base cutoff to m*wd. -/
def lowerGridWindow (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  gridTiledWindow g L m ℓ 0 (gridWindowIndex g L m (m * wd))

/-- Grid-tiled smoothed window spanning scales from m*wd to m^2*wd. -/
def upperGridWindow (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  gridTiledWindow g L m ℓ (gridWindowIndex g L m (m * wd)) (gridWindowIndex g L m ((m : ℝ) ^ 2 * wd))

/-- Predicate asserting that snapped exponential grid endpoints approximate the lower and upper grid windows in logarithmic L2. -/
def SnappedGridWindowSpec (g : IsScaledIntegral) (L m h : ℕ) (ℓ wd : ℝ) (iA tileEnd : ℕ → ℕ) : Prop :=
  (∀ α < 2 ^ h, iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K ∧
    0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
    g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
    0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (tileEnd α * g.η) ∧
    g.β * Real.exp (tileEnd α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
      (basePoint (2 ^ h) α (upperGridWindow g L m ℓ wd μ) - g.intervalBlockDigitProfile (iA α) (tileEnd α) 0 μ) ^ 2 / μ ≤
    2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ), upperGridWindow g L m ℓ wd μ ≤
    ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tileEnd α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.gridEndpoint L),
      (basePoint (2 ^ h) (2 ^ h - 1 - α) (lowerGridWindow g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
    2 + 2 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ∀ μ, μ ≤ g.gridEndpoint L / 3 → lowerGridWindow g L m ℓ wd μ = 0

end ShuktaAnalysis

namespace ShuktaAnalysis
namespace RemainderBoxDecomposition
open ShuktaAnalysis.StepBoxUnion

theorem blockWeightCoeff_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B := by
  have := Real.log_nonneg (x := 1 + 1 / (B : ℝ)) (by simp)
  unfold boxStep boxIntercept
  positivity

theorem blockWeightCoeff_nonneg_and_le {B : ℕ} (hB : 2 ≤ B) :
    Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B ≤ 10 / (B : ℝ) ^ 2 := by
  have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by positivity)
  unfold boxStep boxIntercept
  calc _ ≤ 1 / B * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1)) := by bound
    _ = 4 * ((B : ℝ) + 5) / ((B : ℝ) * ((B : ℝ) + 1) ^ 2) := by grind
    _ ≤ 10 / (B : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

theorem blockStepCount_le_mul_sq_mul_log {m B : ℕ} {ℓ : ℝ} (hB : B ∈ Finset.Icc 2 (stepBandLimit m)) (hℓ : 200 ≤ ℓ) (h : Real.log m ≤ ℓ) :
    (B : ℝ) ≤ m ∧ (core_existence_of_weak_reduction B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ ∧
      Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B * core_existence_of_weak_reduction B ≤ 910 * ℓ := by
  obtain ⟨hB, hb⟩ := Finset.mem_Icc.mp hB
  have hB' : (2 : ℝ) ≤ B := by simp_all
  have hBm : (B : ℝ) ≤ m := by unfold stepBandLimit at hb
                               exact_mod_cast (by omega : B ≤ m)
  have hl := (Real.log_le_log (by linarith) hBm).trans h
  have hL : 0 ≤ Real.log (24 * ((B : ℝ) + 4) ^ 4) := by bound
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4))
  have hlg : Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 31 + 4 * ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have : Real.log ((B : ℝ) + 4) ≤ Real.log 3 + Real.log B := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      bound
    grind
  have hsq : ((B : ℝ) + 4) ^ 2 ≤ 9 * (B : ℝ) ^ 2 := by nlinarith
  have hN : (core_existence_of_weak_reduction B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ := by
    unfold core_existence_of_weak_reduction
    nlinarith
  have hW := blockWeightCoeff_nonneg_and_le hB
  refine ⟨hBm, hN, ?_⟩
  calc _ ≤ 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) := by gcongr
    _ = 910 * ℓ := by grind

theorem blockCutoffScale_mem_Icc_bounds {m B : ℕ} {wd r : ℝ} (hB : B ∈ Finset.Icc 2 (stepBandLimit m))
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hw : 0 < wd) :
    wd ≤ bandNormalizedScale m wd r B ∧ bandNormalizedScale m wd r B ≤ 3 * m * wd / B := by
  obtain ⟨hB, h⟩ := Finset.mem_Icc.mp hB
  obtain ⟨hr1, hr2⟩ := hr
  have hB' : (2 : ℝ) ≤ B := by simp_all
  have h1 : 4 * ((B : ℝ) + 1) ≤ (boxScale (stepBandLimit m) : ℝ) := by unfold boxScale stepBandLimit at *
                                                                       simp_all
  have h2 : (boxScale (stepBandLimit m) : ℝ) ≤ m := by unfold boxScale stepBandLimit at *
                                                       norm_cast
                                                       omega
  have hg1 : 1 ≤ boxIntercept B := by
    unfold boxIntercept
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hg2 : boxIntercept B ≤ 7 / 3 := by
    unfold boxIntercept
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold bandNormalizedScale
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : 2 * (B : ℝ) ≤ boxIntercept B * (boxScale (stepBandLimit m) : ℝ) * r := by
      calc 2 * (B : ℝ) ≤ 1 * (4 * ((B : ℝ) + 1)) * (1 / 2) := by linarith
        _ ≤ _ := by gcongr
    nlinarith
  · have : boxIntercept B * (boxScale (stepBandLimit m) : ℝ) * r ≤ 6 * m := by
      calc _ ≤ 7 / 3 * (m : ℝ) * 2 := by gcongr
        _ ≤ 6 * m := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ wd * (B : ℝ))]

theorem sum_inv_Icc_two_le_one_add_log {M m : ℕ} (h : M ≤ m) : ∑ B ∈ Finset.Icc 2 M, (1 : ℝ) / B ≤ 1 + Real.log m := by
  have h' := harmonic_le_one_add_log m
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h'
  refine le_trans ?_ h'
  simp_rw [one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by norm_num) h) (fun _ _ _ => by positivity)

/-- Bounds the weighted sums of block capacities and cutoff scales over all dyadic blocks. -/
theorem sum_blockWeight_mul_cutoff_bounds {m : ℕ} {wd r ℓ : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hTransportedMembership : 0 < wd)
    (hℓ : 200 ≤ ℓ) (log_node_abs_le_sq : Real.log m ≤ ℓ) :
    (∑ B ∈ Finset.Icc 2 (stepBandLimit m), Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B *
        (core_existence_of_weak_reduction B : ℝ) * bandNormalizedScale m wd r B ≤ 6000 * ℓ ^ 2 * m * wd) ∧
      (∑ B ∈ Finset.Icc 2 (stepBandLimit m), Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B *
        (core_existence_of_weak_reduction B : ℝ) ≤ 910 * ℓ * m) := by
  have hcg : stepBandLimit m ≤ m := by unfold stepBandLimit
                                       omega
  have hwn := fun B (hB : B ∈ Finset.Icc 2 (stepBandLimit m)) => (blockStepCount_le_mul_sq_mul_log hB hℓ log_node_abs_le_sq).2.2
  refine ⟨?_, (Finset.sum_le_sum hwn).trans ?_⟩
  · calc _ ≤ ∑ B ∈ Finset.Icc 2 (stepBandLimit m), 2730 * ℓ * m * wd * (1 / (B : ℝ)) := Finset.sum_le_sum fun B hB => ?_
      _ ≤ 2730 * ℓ * m * wd * (1 + ℓ) := by
          rw [← Finset.mul_sum]
          gcongr
          linarith [sum_inv_Icc_two_le_one_add_log hcg]
      _ ≤ 6000 * ℓ ^ 2 * m * wd := by
          have : 0 ≤ ℓ * m * wd := by positivity
          nlinarith
    obtain ⟨hlo, hhi⟩ := blockCutoffScale_mem_Icc_bounds hB hr hTransportedMembership
    calc _ ≤ 910 * ℓ * (3 * m * wd / B) := mul_le_mul (hwn B hB) hhi (by linarith) (by positivity)
      _ = _ := by ring
  · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    rw [Nat.card_Icc]
    omega


theorem remainderBoxProfile_le_totalCap {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (hTransportedMembership : 0 < wd) (hr : 0 < r)
    (μ : ℝ) (i : ℕ) : bandLogReductionSum m k wd r μ i ≤ profileHeightBound (stepBandLimit m) := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · rw [remainderBoxProfile_eq_zero_of_le hTransportedMembership hr hk hμ i]
    unfold profileHeightBound
    positivity
  · exact (remainderBoxProfile_le_targetProfile m k hTransportedMembership hr μ i).trans (box_profile_le_height_bound (by have : 10 ^ 6 ≤ m := (by exact_mod_cast hm); unfold stepBandLimit; omega)
      (div_nonneg ((by positivity : (0 : ℝ) ≤ r * wd / (2 * k)).trans (not_le.1 hμ).le) (by positivity)) i)

theorem cutoffKernel_le_one_of_pos {k : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hl : 0 < lam) (μ : ℝ) : triangularSlopeExpression k lam μ ≤ 1 := by
  unfold triangularSlopeExpression
  have h3 := mul_div_assoc (2 : ℝ) μ lam
  rcases le_or_gt 0 μ with h | h
  · linarith [min_le_left 1 (μ * k / lam), (by positivity : 0 ≤ μ / lam)]
  · have hk' : (1 : ℝ) ≤ k := by simp_all
    linarith [min_le_right 1 (μ * k / lam), (div_le_div_iff_of_pos_right hl).2 (by nlinarith : μ * k ≤ μ)]

theorem bandLogReductionSum_eq_zero_of_two_mul_le {m k : ℕ} {wd r : ℝ} (hk : 1 ≤ k) (hw : 0 < wd) (hr : 0 < r) (μ : ℝ) {i : ℕ} (hi : 2 * m ≤ i) :
    bandLogReductionSum m k wd r μ i = 0 :=
  Finset.sum_eq_zero fun B hB => by
    rw [Finset.mem_Icc] at hB
    have hB' : B ≤ m / 4 - 1 := hB.2
    have hz := AdjacentProfileAveraging.theta_iterate_zero_of_cutoff_le (cutoffKernel_le_one_of_pos (lam := bandNormalizedScale m wd r B) hk
      (by have := hB.1; unfold bandNormalizedScale boxIntercept boxScale; positivity) μ) (B := B + 5) (by omega) (core_existence_of_weak_reduction B) (i := i) (by omega)
    simp_all

theorem isBoundedDecreasing_remainderProfile {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (hTransportedMembership : 0 < wd) (hr : 0 < r) :
    IsBoundedDecreasingDigitProfile (2 * m) (fun i μ => (bandLogReductionSum m k wd r μ i).toNNReal) := by
  refine bounded_profile_of_real_slices (measurable_remainderBoxProfile m k wd r) (fun i μ => remainderBoxProfile_le_totalCap hm hk hTransportedMembership hr μ i)
    (fun μ i => antitone_remainderBoxProfile m k wd r μ (Nat.le_succ i)) fun μ i => bandLogReductionSum_eq_zero_of_two_mul_le hk hTransportedMembership hr μ

/-- Expresses the remainder box profile as a weighted sum of cutoff step digit profiles. -/
theorem sum_stepDigitProfile_eq_remainder {m k : ℕ} {wd r : ℝ} (i : ℕ) (μ : ℝ) :
    ((∑ B ∈ Finset.Icc 2 (stepBandLimit m), (Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal •
      geometricIteration (triangularSlopeExpression k (bandNormalizedScale m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (core_existence_of_weak_reduction B)) i μ : ℝ) =
      bandLogReductionSum m k wd r μ i := by
  simp only [Finset.sum_apply, NNReal.coe_sum, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, coe_theta_iterate_apply]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Real.coe_toNNReal _ (blockWeightCoeff_nonneg B)]
  simp



theorem linearSliceRamp_toNNReal_eq_min (A α : ℕ) (x : ℝ) :
    (basePoint A α x).toNNReal = min 1 (Real.toNNReal (A * x - α)) := by
  apply NNReal.coe_injective
  exact max_eq_left (le_min zero_le_one (le_max_right _ _))

theorem le_rpow_quarter_of_pow_four_le {x S : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (h : x ^ 4 ≤ S) :
    x ≤ S ^ ((1 : ℝ) / 4) := by
  calc x = (x ^ 4) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
        norm_num
    _ ≤ S ^ ((1 : ℝ) / 4) := by gcongr

/-- Verifies all per-block parameter bounds needed to assemble the remainder profile valuation table entry. -/
theorem block_cutoff_parameters_admissible {m k B c Y : ℕ} {S G wd r ℓ : ℝ} (hDimensionLeSixRadius : (10 : ℝ) ^ 6 ≤ m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hWidthGeOne : 1 ≤ wd) (hℓ : 200 ≤ ℓ) (hLogMultiplicityUpper : Real.log m ≤ ℓ) (hLogBoundLeMesh : ℓ ≤ m)
    (hLogPowSuccThreeLeM : ℓ ^ (c + 3) ≤ m) (hB : B ∈ Finset.Icc 2 (stepBandLimit m)) (hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S)
    (hMPowFourLeS : (m : ℝ) ^ 4 ≤ S) (hS1 : 1 ≤ S) (hIndexPos : (0 : ℝ) < k) (hStepScalePowLeWidth : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd)
    (hXY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y) (hG : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G) :
    2 ≤ B + 5 ∧ 2 * (B + 5) + 5 ≤ 2 * m ∧ ((core_existence_of_weak_reduction B : ℕ) : ℝ) ≤ Real.sqrt S ∧
      ((k : ℝ) * S) ^ c ≤ bandNormalizedScale m wd r B / k ∧ bandNormalizedScale m wd r B ^ c ≤ Y ∧ bandNormalizedScale m wd r B ^ 3 ≤ G ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal : ℝ≥0) : ℝ) ≤ S ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (core_existence_of_weak_reduction B : ℝ) / S) ≤ 1 / 2 ∧
      (core_existence_of_weak_reduction B : ℝ) * bandNormalizedScale m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c ≤ G := by
  obtain ⟨h2, hb⟩ := Finset.mem_Icc.mp hB
  have hB2 : (2 : ℝ) ≤ B := by simp_all
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hw : 0 < wd := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  obtain ⟨hBm, hN, hR⟩ := blockStepCount_le_mul_sq_mul_log hB hℓ hLogMultiplicityUpper
  have hW := blockWeightCoeff_nonneg_and_le h2
  obtain ⟨hl, hu⟩ := blockCutoffScale_mem_Icc_bounds hB hr hw
  rw [Real.coe_toNNReal _ (blockWeightCoeff_nonneg B)]
  have hs : bandNormalizedScale m wd r B ≤ 2 * m * wd :=
    hu.trans (by rw [div_le_iff₀ (by linarith)]
                 linarith [mul_le_mul_of_nonneg_left (by linarith : 3 / 2 ≤ (B : ℝ)) (by positivity : (0 : ℝ) ≤ m * wd)])
  have hc : (core_existence_of_weak_reduction B : ℝ) ≤ 91 * (m ^ 2 * ℓ) := by
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hBm 2) hℓ0]
  have F1 := mul_le_mul_of_nonneg_left hLogBoundLeMesh (pow_nonneg hm0 2)
  have F2 := mul_le_mul_of_nonneg_left (by linarith : (18200 : ℝ) ≤ m) (pow_nonneg hm0 3)
  have F3 := mul_le_mul_of_nonneg_left (by linarith : (18200 : ℝ) ≤ m) (pow_nonneg hm0 2)
  have F4 := mul_le_mul_of_nonneg_left (by linarith : (18200 : ℝ) ≤ m) hm0
  have hX2 : bandNormalizedScale m wd r B ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) ≤ m ^ 2) hw.le]
  rw [pow_add] at hLogPowSuccThreeLeM
  refine ⟨by omega, by unfold stepBandLimit at hb
                       omega, by linarith, by rw [le_div_iff₀ hIndexPos]
                                              linarith,
    (pow_le_pow_left₀ (by linarith) (by linarith [mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd))]) c).trans hXY,
    (pow_le_pow_left₀ (by linarith) hX2 3).trans ((pow_le_pow_right₀ (by linarith) (by norm_num)).trans hG),
    hW.trans ((div_le_self (by norm_num) (one_le_pow₀ (by linarith))).trans (by linarith)),
    by rw [mul_div_assoc', div_le_iff₀ (by linarith)]
       linarith, ?_⟩
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul hc hs (by linarith) (by positivity)) (by positivity : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 * ℓ ^ c),
    mul_le_mul_of_nonneg_left hLogPowSuccThreeLeM (by positivity : (0 : ℝ) ≤ 364 * m ^ 4 * wd),
    mul_le_mul_of_nonneg_left (one_le_pow₀ hWidthGeOne : (1 : ℝ) ≤ wd ^ 3) (by positivity : (0 : ℝ) ≤ m ^ 8 * wd),
    mul_le_mul_of_nonneg_left (by linarith : 91 / 64 ≤ (m : ℝ) ^ 3) (by positivity : (0 : ℝ) ≤ m ^ 5 * wd)]

end RemainderBoxDecomposition

open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.StepBoxUnion ShuktaAnalysis.TiledWindowSupport

theorem IsScaledIntegral.beta_lt_of_mem_scaleBin (g : IsScaledIntegral) {i : ℕ} {μ : ℝ} (hi : μ ∈ g.encodedInput i) : g.β < μ := by
  exact (le_mul_of_one_le_right g.base_scale_pos.le (Real.one_le_exp (by have := g.log_step_pos; positivity))).trans_lt hi.1

theorem IsScaledIntegral.le_beta_mul_exp_of_mem_scaleBin (g : IsScaledIntegral) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.encodedInput i) :
    μ ≤ g.β * Real.exp (j * g.η) := by
  have := g.log_step_pos
  have := g.base_scale_pos
  exact hi.2.trans (by gcongr; exact_mod_cast hij)

namespace EquivariantLimitData
variable {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L)

theorem truncatedLimitProfile_le_one (j d : ℕ) (μ : ℝ) : t.prefixRankDropProfile j d μ ≤ 1 := by
  unfold EquivariantLimitData.prefixRankDropProfile
  by_cases hμ : ∃ i ∈ Finset.range j, μ ∈ g.encodedInput i
  · obtain ⟨i₀, hi₀, hMemGridCell⟩ := hμ
    rw [Finset.sum_eq_single i₀]
    · aesop
    · intro b _ hSideCondition
      have hb := fun h => hSideCondition (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem h hMemGridCell)
      simp_all
    simp_all
  · rw [Finset.sum_eq_zero]
    · simp
    simp_all

theorem isBoundedDecreasing_truncatedLimit (j : ℕ) {n : ℕ} (hn : t.n ≤ n) : IsBoundedDecreasingDigitProfile n (t.prefixRankDropProfile j) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => t.truncatedLimitProfile_le_one j d μ⟩, fun d μ => ?_, fun d hd => ?_⟩
  · refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : d < t.binomialLayer i
    · simp only [h]
      exact measurable_const.indicator measurableSet_Ioc
    bound
  · unfold EquivariantLimitData.prefixRankDropProfile
    bound
  · funext μ
    refine Finset.sum_eq_zero fun i _ => ?_
    have : t.binomialLayer i ≤ t.n := le_trans (Nat.sub_le _ _) (t.anti (Nat.zero_le i))
    have : ¬ d < t.binomialLayer i := by omega
    simp_all

end EquivariantLimitData

theorem band_capacity_le_mesh {m : ℕ} (hm : 4 ≤ m) : (boxScale (stepBandLimit m) : ℝ) ≤ m := by
  exact_mod_cast (by unfold boxScale stepBandLimit; omega)

theorem isBoundedDecreasing_sliced_remainder {m k : ℕ} {wd r : ℝ} (hm : 12 ≤ m) (hTransportedMembership : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (A a : ℕ) :
    IsBoundedDecreasingDigitProfile (2 * m) fun i μ => (basePoint A a (bandLogReductionSum m k wd r μ i / profileHeightBound (stepBandLimit m))).toNNReal := by
  have := DepthRiemannSums.profile_height_bound_pos (B₁ := stepBandLimit m) (by unfold stepBandLimit; omega)
  refine bounded_profile_of_real_slices (C := 1) (fun i => measurable_comp_linearSliceRamp A a ((measurable_remainderBoxProfile m k wd r i).div_const _))
    (fun _ _ => ramp_slice_le_one _ _ _) (fun μ i => ?_) fun μ i hi => ?_
  · have h := antitone_remainderBoxProfile m k wd r μ (Nat.le_succ i)
    unfold basePoint
    gcongr
  · rw [RemainderBoxDecomposition.bandLogReductionSum_eq_zero_of_two_mul_le hk hTransportedMembership hr μ hi, zero_div, ramp_slice_zero]

end ShuktaAnalysis

namespace ShuktaAnalysis

open ShuktaAnalysis.StepBoxUnion ShuktaAnalysis.TiledWindowSupport

/-- Combines the sliced remainder, single-level window ramp, and lower limit digit profiles with unit truncation. -/
def combinedTiledProfile {g : IsScaledIntegral} {L : ℕ} (m A k : ℕ) (wd r : ℝ) (prefixWindow : ℝ → ℝ) (t : EquivariantLimitData g L) (α a : ℕ) :
    ℕ → ℝ → ℝ≥0 := fun d μ =>
  min 1 ((basePoint A a (bandLogReductionSum m k wd r μ d / profileHeightBound (stepBandLimit m))).toNNReal +
    singleLevelDigitProfile (fun ν => (basePoint A (A - 1 - α) (prefixWindow ν)).toNNReal) d μ + t.prefixRankDropProfile L d μ)

theorem linearSliceRamp_at_zero (A α : ℕ) : basePoint A α 0 = 0 := ramp_slice_zero A α

theorem measurable_primeWindowRamp (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) : Measurable (lowerGridWindow g L m ℓ wd) :=
  measurable_tiled_window _ _ _ _ _ _

theorem primeWindowRamp_mem_Icc_zero_one {g : IsScaledIntegral} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (μ : ℝ) :
    0 ≤ lowerGridWindow g L m ℓ wd μ ∧ lowerGridWindow g L m ℓ wd μ ≤ 1 := by
  unfold lowerGridWindow gridTiledWindow tiledWindowProfile
  split_ifs
  · exact Set.mem_Icc.mp (discrete_window_mem_Icc (is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) (by linarith)) (by norm_num) (by norm_num) (by positivity)
      (by rw [show (1 / 20 : ℝ) ^ 2 / 100 = (40000 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm : (2 : ℝ) ≤ m) 40))) _ _ _)
  simp

theorem primeWindowRamp_eq_zero_of_gt {g : IsScaledIntegral} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (hTransportedMembership : 0 < wd)
    {μ : ℝ} (hμ : 2 * ((m : ℝ) * wd) < μ) : lowerGridWindow g L m ℓ wd μ = 0 := by
  have hM : 0 < (m : ℝ) * wd := by positivity
  have hμ0 : 0 < μ := by linarith
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  have hP : (40000 : ℝ) ≤ (m : ℝ) ^ 40 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm : (2 : ℝ) ≤ m) 40)
  have h2 := Real.log_lt_log (by norm_num) ((lt_div_iff₀ hM).2 hμ)
  have hρ : (kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) < (m : ℝ) ^ 40 / 20 + 1 := by
    unfold kernelSupportRadius
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / 20 / ((m : ℝ) ^ 40)⁻¹ by positivity)
    grind
  have hxy : Real.log (μ / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹ =
      Real.log ((m : ℝ) * wd / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹ + Real.log (μ / ((m : ℝ) * wd)) * (m : ℝ) ^ 40 := by
    rw [div_inv_eq_mul, div_inv_eq_mul, Real.log_div hμ0.ne' (by positivity), Real.log_div hM.ne' (by positivity), Real.log_div hμ0.ne' hM.ne']
    ring
  unfold lowerGridWindow gridTiledWindow tiledWindowProfile gridWindowIndex
  rw [if_pos hμ0]
  refine TiledWindowSupport.tiled_window_eq_zero_of_outside (is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) (by linarith)) (by norm_num) (by norm_num)
    (by positivity) (Or.inr (Int.le_floor.2 ?_))
  rw [Int.cast_add, Int.cast_natCast, hxy]
  linarith [Int.floor_le (Real.log ((m : ℝ) * wd / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹),
    mul_lt_mul_of_pos_right (Real.log_two_gt_d9.trans h2) (by positivity : (0 : ℝ) < (m : ℝ) ^ 40)]

theorem PrimeWindowRegime.log_width_div_cutoff_le {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : Real.log ((m : ℝ) * wd / g.gridEndpoint L) ≤ (m : ℝ) / 24 := by
  obtain ⟨hS, hm1, -, hC⟩ := RegimeBounds.regime_basic hR
  have hw := hR.widthParam_pos
  have hj : 1 ≤ g.gridEndpoint L := by
    linarith [hR.beta_le_stepCutoff_div_three, (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS hC)).trans hR.scale_grid_span_pow_le_beta]
  have hM : 0 < (m : ℝ) * wd := by positivity
  have h1 : Real.log ((m : ℝ) * wd / g.gridEndpoint L) ≤ Real.log (4 * ((m : ℝ) ^ 2 * wd)) :=
    Real.log_le_log (div_pos hM (by linarith)) (le_trans (div_le_self hM.le hj) (by nlinarith))
  have h2 :=
    le_trans (Real.log_le_log (by positivity) hR.window_top_pow_four_le_budget) hR.log_budget_le_log_bound
  rw [Real.log_pow] at h2
  have h3 :=
    le_trans (le_self_pow₀ (by linarith [hR.log_bound_ge_two_hundred]) (by have := hR.exponent_ge_ten
                                                                           omega)) hR.log_bound_pow_le_mesh
  grind

theorem isBoundedDecreasing_min_one_add3 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b)
    (hc : IsBoundedDecreasingDigitProfile n c) : IsBoundedDecreasingDigitProfile n fun d μ => min 1 (a d μ + b d μ + c d μ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => min_le_left _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · exact measurable_const.min (((ha.1 d).add (hb.1 d)).add (hc.1 d))
  · exact min_le_min_left _ (add_le_add (add_le_add (ha.2.2.1 d μ) (hb.2.2.1 d μ)) (hc.2.2.1 d μ))
  · funext μ
    simp [ha.2.2.2 d hd, hb.2.2.2 d hd, hc.2.2.2 d hd]

section
variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}

theorem combinedTiledProfile_le_one (m A k : ℕ) (wd r : ℝ) (prefixWindow : ℝ → ℝ) (t : EquivariantLimitData g L) (α a d : ℕ) (μ : ℝ) :
    combinedTiledProfile m A k wd r prefixWindow t α a d μ ≤ 1 :=
  min_le_left _ _

theorem isBoundedDecreasing_combinedProfile (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (α a : Fin (2 ^ h)) :
    IsBoundedDecreasingDigitProfile (2 * m) (combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a) := by
  have h2 := is_bounded_decreasing_single_level (measurable_comp_linearSliceRamp (2 ^ h) (2 ^ h - 1 - α) (measurable_primeWindowRamp g L m ℓ wd)).real_toNNReal
    ⟨1, fun μ => Real.toNNReal_le_one.2 (ramp_slice_le_one _ _ _)⟩
  have := hT.m_ge
  exact isBoundedDecreasing_min_one_add3 (isBoundedDecreasing_sliced_remainder hT.m_ge hT.scale_parameter_pos (by linarith [(hT.scale_factor_mem_Icc α α.isLt).1]) hT.k_pos (2 ^ h) a)
    ⟨h2.1, h2.2.1, h2.2.2.1, fun d hd => h2.2.2.2 d (by omega)⟩ (EquivariantLimitData.isBoundedDecreasing_truncatedLimit (t := stepBoxLimitData hT α a α.isLt) L
      (by rw [step_box_limit_data_height_eq hT α.isLt a]; exact initial_step_box_height_le_two_mul hT a a.isLt))

theorem combinedTiledProfile_eq_zero_outside (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ : μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) :
    combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ = 0 := by
  have hr := hT.scale_factor_mem_Icc α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hTransportedMembership := hT.scale_parameter_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hT.k_pos
  have hm := hT.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hComparisonInequality : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hβ := g.base_scale_pos
  have hCoordinateRealization := hR.arity_mul_mesh_sq_le_grid_span
  have hj : g.gridEndpoint L = g.β * g.gridRatioPower L := rfl
  have hLowerCutoffPos : 0 < g.gridEndpoint L := mul_pos hβ (Real.exp_pos _)
  have hGridCutoffLeWidth : g.gridEndpoint L ≤ wd :=
    le_trans (le_mul_of_one_le_right hLowerCutoffPos.le (one_le_pow₀ hm1)) hR.half_width_le_window_log_width
  have hWidthLeMSqMulWidth : wd ≤ (m : ℝ) ^ 2 * wd := by simp_all
  have hmm : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    nlinarith
  have hX : bandLogReductionSum m k wd (r α) μ d = 0 := by
    rcases hμ with hμ | hμ
    · apply remainderBoxProfile_eq_zero_of_le hTransportedMembership hr0 hT.k_pos
      rw [le_div_iff₀ (by positivity)]
      have e1 : 8 * (k : ℝ) * g.β ≤ wd := by
        nlinarith
      linarith [mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ 2 * k), mul_le_mul_of_nonneg_right hr.1 hTransportedMembership.le]
    · refine le_antisymm ((remainderBoxProfile_le_targetProfile m k hTransportedMembership hr0 μ d).trans (box_profile_eq_zero_of_mu_ge ?_ d).le)
        (remainderBoxProfile_nonneg _ _ _ _ _ _)
      rw [le_div_iff₀ (mul_pos hr0 hTransportedMembership)]
      nlinarith [mul_le_mul (band_capacity_le_mesh (m := m) (by omega)) (mul_le_mul_of_nonneg_right hr.2 hTransportedMembership.le) (by positivity) (by positivity)]
  have hφ : lowerGridWindow g L m ℓ wd μ = 0 := by
    rcases hμ with hμ | hμ
    · exact hE.2.2.2.2 μ (hμ.trans hR.beta_le_stepCutoff_div_three)
    · exact primeWindowRamp_eq_zero_of_gt (by omega) (by linarith [hR.log_bound_ge_two_hundred]) hTransportedMembership (by linarith)
  have hZ : (stepBoxLimitData hT α a α.isLt).prefixRankDropProfile L d μ = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · refine Set.indicator_of_notMem (fun hmem => ?_) _
      rcases hμ with hμ | hμ
      · exact absurd (g.beta_lt_of_mem_scaleBin hmem) (not_lt.mpr hμ)
      · linarith [g.le_beta_mul_exp_of_mem_scaleBin (Finset.mem_range.mp hi) hmem, show g.β * Real.exp (L * g.η) = g.gridEndpoint L from rfl]
    simp
  unfold combinedTiledProfile
  rw [hX, hZ]
  simp [singleLevelDigitProfile]
  split_ifs <;> simp [hφ, ramp_slice_zero]

end

end ShuktaAnalysis

namespace ShuktaAnalysis

open StepBoxUnion StepGadgetThresholdLemmas

variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}

theorem regB_cap (B : ℕ) : 0 < profileHeightBound B := by
  unfold profileHeightBound boxScale
  exact mul_pos (by norm_num) (Real.log_pos (by grind))

theorem regB_thr (B A a : ℕ) : 0 ≤ depthGridThreshold B A a := by
  unfold depthGridThreshold profileHeightBound
  positivity

theorem regB_mono (B A a : ℕ) : depthGridThreshold B A a ≤ depthGridThreshold B A (a + 1) := by
  unfold depthGridThreshold
  have := regB_cap B
  bound

theorem regB_bin {μ : ℝ} {n : ℕ} (h0 : g.β < μ) (hn : μ ≤ g.β * Real.exp (n * g.η)) :
    ∃ i < n, μ ∈ g.encodedInput i := by
  induction n with
  | zero =>
    simp at hn
    linarith
  | succ n ih =>
    by_cases h : μ ≤ g.β * Real.exp (n * g.η)
    · grind
    · exact ⟨n, by omega, not_le.1 h, by simp_all⟩

theorem singleLevelDigitProfile_apply_eq_ite (γ : ℝ → ℝ≥0) (d : ℕ) (μ : ℝ) :
    singleLevelDigitProfile γ d μ = if d = 0 then γ μ else 0 :=
  ite_apply ..

theorem regB_r0 {B A a : ℕ} (hA : (0 : ℝ) < A) {x : ℝ}
    (hx : x ≤ depthGridThreshold B A a) : basePoint A a (x / profileHeightBound B) = 0 := by
  rw [depthGridThreshold, le_div_iff₀ hA] at hx
  rw [basePoint, max_eq_right (by rw [mul_div_assoc', sub_nonpos, div_le_iff₀ (regB_cap B)]; linarith), min_eq_right zero_le_one]

theorem regB_r1 {B A a : ℕ} (hA : (0 : ℝ) < A) {x : ℝ}
    (hx : depthGridThreshold B A (a + 1) ≤ x) : basePoint A a (x / profileHeightBound B) = 1 := by
  unfold depthGridThreshold at hx
  push_cast at hx
  rw [div_le_iff₀ hA] at hx
  have : (a : ℝ) + 1 ≤ A * (x / profileHeightBound B) := by
    rw [mul_div_assoc', le_div_iff₀ (regB_cap B)]
    linarith
  unfold basePoint
  grind

theorem lt_realStepGadget_iff_lt_profile {B A a d : ℕ} {y : ℝ} (hy : 0 < y) :
    d < boxSuperlevelCount B (depthGridThreshold B A a) y ↔ depthGridThreshold B A a < weightedBoxProfile B y d :=
  ⟨lt_profile_of_lt_box_count, fun h => not_le.1 fun h' => not_lt.2 (box_profile_le_of_count_le (regB_thr B A a) hy h') h⟩

theorem lt_levelGadget_iff_lt_realStepGadget {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    d < exists_level_extension_gadget B c y ↔ d < boxSuperlevelCount B c y := by
  unfold exists_level_extension_gadget
  omega

theorem regB_nm {n i : ℕ} {μ : ℝ} (hi : i < n) (hμ : g.β * Real.exp (n * g.η) < μ) :
    μ ∉ g.encodedInput i := fun hm => not_le.2 hμ (g.le_beta_mul_exp_of_mem_scaleBin hi hm)

theorem truncatedLimitProfile_eq_ite_of_mem (t : EquivariantLimitData g L) {n i0 d : ℕ} {μ : ℝ} (hmem : μ ∈ g.encodedInput i0)
    (hi : i0 < n) : t.prefixRankDropProfile n d μ = if d < t.binomialLayer i0 then 1 else 0 := by
  unfold EquivariantLimitData.prefixRankDropProfile
  rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_range.mpr hi) fun j _ hj => by simp [Set.indicator_of_notMem fun h' => hj (scaleBin_index_eq_of_mem h' hmem)]]
  simp_all

theorem truncatedLimit_eq_zero_of_not_mem (t : EquivariantLimitData g L) {n d : ℕ} {μ : ℝ} (h' : ∀ i < n, μ ∉ g.encodedInput i) :
    t.prefixRankDropProfile n d μ = 0 := by
  unfold EquivariantLimitData.prefixRankDropProfile
  simp_all

theorem upperStepIndex_le_add_lowerIndex (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) {α i j : ℕ} (hα : α < 2 ^ h) {μ : ℝ}
    (hμ : μ ≤ g.β * Real.exp ((i + 1) * g.η)) (h : r α * ((m : ℝ) ^ 2 * wd) < μ * Real.exp (j * g.η)) : tileEnd α ≤ i + j := by
  replace h := h.trans_le (mul_le_mul_of_nonneg_right hμ (Real.exp_pos _).le)
  rw [hT.top_eq α hα, mul_assoc, ← Real.exp_add, ← add_mul] at h
  have : tileEnd α < i + 1 + j := by
    exact_mod_cast lt_of_mul_lt_mul_right (Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left h g.base_scale_pos.le)) g.log_step_pos.le
  omega

theorem remainderBoxProfile_eq_zero_above_exp (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) {α : ℕ}
    (hα : α < 2 ^ h) {μ : ℝ} (hμ : g.β * Real.exp (iA α * g.η) < μ) (d : ℕ) :
    bandLogReductionSum m k wd (r α) μ d = 0 := by
  have hr := hT.scale_factor_mem_Icc α hα
  have hw := hT.scale_parameter_pos
  have hr0 : 0 < r α := by grind
  have := hT.m_ge
  have hW : (boxScale (stepBandLimit m) : ℝ) ≤ m := by
    norm_cast
    unfold boxScale stepBandLimit
    omega
  refine le_antisymm ((remainderBoxProfile_le_targetProfile m k hw hr0 μ d).trans (box_profile_eq_zero_of_mu_ge ?_ d).le) (remainderBoxProfile_nonneg _ _ _ _ _ _)
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul hW (mul_le_mul_of_nonneg_right hr.2 hw.le) (by positivity) (by positivity), hT.lower_level_le α hα]

theorem tiledLimitData_stepHeight_of_lt (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (htop : tileEnd α ≤ i + L) :
    (stepBoxLimitData hT α a hα).binomialLayer i = stepBoxProfile g L m (2 ^ h) k wd (r α) (tileEnd α) a i := by
  show _ - stepBoxProfile g L m (2 ^ h) k wd (r α) (tileEnd α) a (i + L) = _
  simp only [stepBoxProfile, if_neg (not_lt.2 htop), if_neg (show ¬ i + L < L by omega), Nat.sub_zero]
  rfl

theorem regB_mem (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) {α a d : ℕ} (hα : α < 2 ^ h) {μ : ℝ}
    (hμ : g.gridEndpoint L < μ) (h' : μ ≤ g.β * Real.exp (iA α * g.η)) :
    ∃ i, L ≤ i ∧ i < iA α ∧ μ ∈ g.encodedInput i ∧ (stepBoxLimitData hT α a hα).prefixRankDropProfile (iA α) d μ =
      if d < exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1)) (g.β * Real.exp (i * g.η) / (r α * wd)) then 1 else 0 := by
  obtain ⟨i, hi, hmem⟩ := regB_bin ((lt_mul_of_one_lt_right g.base_scale_pos (Real.one_lt_exp_iff.2 (mul_pos (by exact_mod_cast hT.one_le_lower_index) g.log_step_pos))).trans hμ) h'
  have hL := not_lt.1 fun hc => regB_nm hc hμ hmem
  have h6 := hR.six_mul_top_le_grid_product
  unfold IsScaledIntegral.gridRatioPower at h6
  have hX : 0 < (m : ℝ) ^ 2 * wd := by
    have := hT.m_ge
    have := hT.scale_parameter_pos
    positivity
  have htop : tileEnd α ≤ i + L := upperStepIndex_le_add_lowerIndex hT hα hmem.2 (by
    linarith [mul_le_mul_of_nonneg_right (hT.scale_factor_mem_Icc α hα).2 hX.le, mul_lt_mul_of_pos_left hμ (Real.exp_pos (L * g.η))])
  exact ⟨i, hL, hi, hmem, by rw [truncatedLimitProfile_eq_ite_of_mem _ hmem hi, tiledLimitData_stepHeight_of_lt hT hα htop, stepBoxProfile, if_neg (not_lt.2 hL),
    if_pos (hi.trans_le (hT.tiles α hα).2.1)]⟩

/-- Shows that the combined tiled profile agrees with the target limit profile below the lower cutoff. -/
theorem combinedTiledProfile_eq_below_cutoff (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ g.gridEndpoint L) :
    combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ =
      (stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) d μ := by
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast hT.m_ge
  have hk := hT.k_pos
  have hw := hT.scale_parameter_pos
  have hr := hT.scale_factor_mem_Icc α α.isLt
  have hr0 : 0 < r α := by grind
  have hrw := mul_pos hr0 hw
  by_cases hb : μ ≤ g.β
  · rw [combinedTiledProfile_eq_zero_outside hR hT hE α a d (Or.inl hb),
      truncatedLimit_eq_zero_of_not_mem _ fun i _ hm => not_lt.2 hb (g.beta_lt_of_mem_scaleBin hm)]
  push Not at hb
  obtain ⟨i0, hi0, hmem⟩ := regB_bin hb hμ
  unfold combinedTiledProfile
  rw [truncatedLimitProfile_eq_ite_of_mem _ hmem (hi0.trans_le (hT.tiles α α.isLt).1), truncatedLimitProfile_eq_ite_of_mem _ hmem hi0,
    singleLevelDigitProfile_apply_eq_ite]
  by_cases hs : μ ≤ r α * wd / (2 * k)
  · have h3 : μ ≤ g.gridEndpoint L / 3 := hs.trans (by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hr.2 hw.le, mul_le_mul_of_nonneg_right hm hw.le, hR.two_mul_band_le_arity_grid])
    split_ifs <;> simp [remainderBoxProfile_eq_zero_of_le hw hr0 hk hs, hE.2.2.2.2 μ h3, linearSliceRamp_at_zero]
  push Not at hs
  have htop : tileEnd α ≤ i0 + L := upperStepIndex_le_add_lowerIndex hT α.isLt hmem.2 (by
    have h5 := hR.arity_mul_mesh_sq_le_grid_span
    unfold IsScaledIntegral.gridRatioPower at h5
    rw [div_lt_iff₀ (by positivity)] at hs
    linarith [mul_le_mul_of_nonneg_left h5 hμ0.le,
      mul_lt_mul_of_pos_left hs (by positivity : (0 : ℝ) < m ^ 2), (by positivity : (0 : ℝ) ≤ k * μ * m ^ 2)])
  rw [tiledLimitData_stepHeight_of_lt hT α.isLt htop, stepBoxProfile, if_pos hi0]
  by_cases hd : d < initialStepBoxHeight m (2 ^ h) k a
  · rw [if_pos hd]
    exact min_eq_left le_add_self
  rw [if_neg hd, add_zero, if_neg (by unfold initialStepBoxHeight exists_level_extension_gadget at hd; omega), add_zero,
    regB_r0 (by positivity) ((remainderBoxProfile_le_targetProfile m k hw hr0 μ d).trans (box_profile_le_of_count_le (regB_thr _ _ _) (div_pos hμ0 hrw)
      ((le_max_right _ _).trans ((padded_count_antitone_mu _ _ ((le_div_iff₀ hrw).2 ((one_div_mul_eq_div _ _).trans_le hs.le))).trans (not_lt.1 hd))))),
    Real.toNNReal_zero]
  exact min_eq_right zero_le

/-- Bounds the squared discrepancy of the combined tiled profile at level zero above the lower cutoff. -/
theorem combinedTiledProfile_sq_diff_zero_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) {μ : ℝ} (hμ : g.gridEndpoint L < μ) :
    ((combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a 0 μ : ℝ) -
        ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) 0 μ : ℝ)) ^ 2 ≤
      (basePoint (2 ^ h) (2 ^ h - 1 - α) (lowerGridWindow g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 := by
  have hlo := linearSliceRamp_nonneg_and_le_one (2 ^ h) (2 ^ h - 1 - α) (lowerGridWindow g L m ℓ wd μ)
  have hS := linearSliceRamp_nonneg_and_le_one (2 ^ h) a (bandLogReductionSum m k wd (r α) μ 0 / profileHeightBound (stepBandLimit m))
  unfold combinedTiledProfile
  rw [singleLevelDigitProfile_apply_eq_ite, if_pos rfl, truncatedLimit_eq_zero_of_not_mem _ fun i hi => regB_nm hi hμ, add_zero, NNReal.coe_min, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ hlo.1, Real.coe_toNNReal _ hS.1]
  by_cases hq : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i, -, -, -, e⟩ := regB_mem hR hT α.isLt hμ hq (a := a) (d := 0)
    rw [e, if_pos (by unfold exists_level_extension_gadget; omega), if_pos hq, NNReal.coe_one, min_def]
    split_ifs <;> nlinarith [hS.1, hlo.2]
  push Not at hq
  rw [truncatedLimit_eq_zero_of_not_mem _ fun i hi => regB_nm hi hq, if_neg (not_le.2 hq),
    remainderBoxProfile_eq_zero_above_exp hT α.isLt hq 0, zero_div, linearSliceRamp_at_zero, zero_add, min_eq_right hlo.2]
  simp

/-- Bounds the squared discrepancy of the combined tiled profile at positive digit levels by indicator differences. -/
theorem combinedTiledProfile_sq_diff_pos_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : g.gridEndpoint L < μ) :
    ((combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ : ℝ) -
        ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) d μ : ℝ)) ^ 2 ≤
      (if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) *
          ((if d < boxSuperlevelCount (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) a) (μ / (r α * wd)) then 1 else 0) -
            (if d < boxSuperlevelCount (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1)) (μ / (r α * wd))
              then 1 else 0)) +
        ∑ i ∈ Finset.Ico L (iA α), (g.encodedInput i).indicator 1 μ *
          ((if d < boxSuperlevelCount (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1))
              (g.β * Real.exp (i * g.η) / (r α * wd)) then 1 else 0) -
            (if d < boxSuperlevelCount (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1))
              (g.β * Real.exp ((i + 1) * g.η) / (r α * wd)) then 1 else 0)) := by
  have hw := hT.scale_parameter_pos
  have hr := hT.scale_factor_mem_Icc α α.isLt
  have hr0 : 0 < r α := by grind
  have hβ := g.base_scale_pos
  have hrw := mul_pos hr0 hw
  have hy : 0 < μ / (r α * wd) := div_pos ((mul_pos hβ (Real.exp_pos _)).trans hμ) hrw
  have hW := remainderBoxProfile_eq_of_threshold_le hw hr0 hr.2 hR.two_mul_band_le_arity_grid hμ.le d
  obtain ⟨hS1, hS2⟩ := linearSliceRamp_nonneg_and_le_one (2 ^ h) a (weightedBoxProfile (stepBandLimit m) (μ / (r α * wd)) d / profileHeightBound (stepBandLimit m))
  unfold combinedTiledProfile
  rw [singleLevelDigitProfile_apply_eq_ite, if_neg (show d ≠ 0 by omega), truncatedLimit_eq_zero_of_not_mem _ fun i hi => regB_nm hi hμ, add_zero, add_zero, hW,
    min_eq_right (Real.toNNReal_le_one.mpr hS2), Real.coe_toNNReal _ hS1]
  by_cases hq : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i0, hL, hi0, hmem, e⟩ := regB_mem hR hT α.isLt hμ hq (a := a) (d := d)
    rw [e, if_pos hq, one_mul, Finset.sum_eq_single_of_mem i0 (Finset.mem_Ico.mpr ⟨hL, hi0⟩) fun j _ hj => by
      rw [Set.indicator_of_notMem (fun hq => hj (scaleBin_index_eq_of_mem hq hmem)), zero_mul], Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    have h1 := box_profile_antitone_mu (stepBandLimit m) d (div_le_div_of_nonneg_right hmem.1.le hrw.le)
    have h2 := box_profile_antitone_mu (stepBandLimit m) d (div_le_div_of_nonneg_right hmem.2 hrw.le)
    have := regB_mono (stepBandLimit m) (2 ^ h) a
    simp only [lt_levelGadget_iff_lt_realStepGadget hd, lt_realStepGadget_iff_lt_profile hy,
      lt_realStepGadget_iff_lt_profile (div_pos (mul_pos hβ (Real.exp_pos _)) hrw)]
    split_ifs <;> simp only [NNReal.coe_one, NNReal.coe_zero] <;> first
      | linarith [mul_nonneg hS1 (sub_nonneg.2 hS2)]
      | (rw [regB_r0 (by positivity) (by linarith)] <;> linarith)
      | (rw [regB_r1 (by positivity) (by linarith)] <;> linarith)
  push Not at hq
  rw [truncatedLimit_eq_zero_of_not_mem _ fun i hi => regB_nm hi hq, if_neg (not_le.2 hq),
    Finset.sum_eq_zero fun i hi => by rw [Set.indicator_of_notMem (regB_nm (Finset.mem_Ico.mp hi).2 hq), zero_mul],
    ← hW, remainderBoxProfile_eq_zero_above_exp hT α.isLt hq d]
  simp [linearSliceRamp_at_zero]

end ShuktaAnalysis

namespace ShuktaAnalysis

open ShuktaAnalysis.StepBoxUnion MeasureTheory

private def stepGadgetIndicator (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : ℝ := if d < boxSuperlevelCount B c y then 1 else 0

private def sliceTransitionIntegrand (B A : ℕ) (j u w : ℝ) (a d : ℕ) : ℝ → ℝ :=
  (Set.Ioc j u).indicator fun μ =>
    (stepGadgetIndicator B (depthGridThreshold B A a) d (μ / w) - stepGadgetIndicator B (depthGridThreshold B A (a + 1)) d (μ / w)) / μ

private def binDiscretizationJump (g : IsScaledIntegral) (B A : ℕ) (w : ℝ) (a d i : ℕ) : ℝ :=
  stepGadgetIndicator B (depthGridThreshold B A (a + 1)) d (g.β * Real.exp (i * g.η) / w) -
    stepGadgetIndicator B (depthGridThreshold B A (a + 1)) d (g.β * Real.exp ((i + 1) * g.η) / w)

private def binJumpDensitySum (g : IsScaledIntegral) (B A : ℕ) (w : ℝ) (L I a d : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico L I, (g.encodedInput i).indicator (fun x => binDiscretizationJump g B A w a d i / x) μ

private theorem sum_stepGadgetIndicator_le (B : ℕ) (c : ℝ) (n : ℕ) (y : ℝ) :
    ∑ d ∈ Finset.Ico 1 n, stepGadgetIndicator B c d y ≤ boxSuperlevelCount B c y := by
  unfold stepGadgetIndicator
  simp

private theorem integrableOn_div_Ioc {f : ℝ → ℝ} {j u C : ℝ} (hj : 0 < j) (hf : Measurable f) (h : ∀ μ, |f μ| ≤ C) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioc j u) :=
  Measure.integrableOn_of_bounded (M := C / j) measure_Ioc_lt_top.ne (hf.div measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun μ hμ => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hj.trans hμ.1)]
      exact div_le_div₀ ((abs_nonneg _).trans (h μ)) (h μ) hj hμ.1.le))

private theorem integrable_sliceTransitionIntegrand {B A : ℕ} {j u w : ℝ} (hj : 0 < j) (hw : 0 < w) (a d : ℕ) :
    Integrable (sliceTransitionIntegrand B A j u w a d) := by
  have (c : ℝ) : Measurable fun μ : ℝ => stepGadgetIndicator B c d (μ / w) := by
    have : Antitone fun μ : ℝ => boxSuperlevelCount B c (μ / w) := fun x y hxy => Finset.card_le_card fun i hi => by
      simp at hi ⊢
      exact ⟨hi.1, hi.2.trans_le (box_profile_antitone_mu B i (div_le_div_of_nonneg_right hxy hw.le))⟩
    exact Measurable.ite (this.measurable (MeasurableSet.of_discrete (s := {n : ℕ | d < n}))) measurable_const measurable_const
  exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_div_Ioc (C := 1) hj ((this _).sub (this _)) fun _ => by
    unfold stepGadgetIndicator
    aesop)

private theorem beta_mul_exp_step_pos (g : IsScaledIntegral) (i : ℕ) : 0 < g.β * Real.exp (i * g.η) :=
  mul_pos g.base_scale_pos (Real.exp_pos _)

private theorem integrable_indicator_div_scaleBin (g : IsScaledIntegral) (i : ℕ) (c : ℝ) :
    Integrable fun μ => (g.encodedInput i).indicator (fun x : ℝ => c / x) μ :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_div_Ioc (beta_mul_exp_step_pos g i) measurable_const fun _ => le_rfl)

private theorem integral_binJumpDensitySum_eq (g : IsScaledIntegral) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), binJumpDensitySum g B A w L I a d μ = ∑ i ∈ Finset.Ico L I, binDiscretizationJump g B A w a d i * g.η := by
  unfold binJumpDensitySum
  rw [integral_finsetSum _ fun i _ => (integrable_indicator_div_scaleBin g i _).integrableOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := beta_mul_exp_step_pos g i
  unfold IsScaledIntegral.encodedInput
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hp.le)),
    ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [g.log_step_pos])) g.base_scale_pos.le)]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp (mul_pos g.base_scale_pos (Real.exp_pos _)), mul_div_mul_left _ _ g.base_scale_pos.ne',
    ← Real.exp_sub, Real.log_exp]
  ring

private theorem sum_binDiscretizationJump_eq_sub (g : IsScaledIntegral) (B A : ℕ) (w : ℝ) (a d : ℕ) {L I : ℕ} (hLeftSupportConstraint : L ≤ I) :
    ∑ i ∈ Finset.Ico L I, binDiscretizationJump g B A w a d i =
      stepGadgetIndicator B (depthGridThreshold B A (a + 1)) d (g.β * Real.exp (L * g.η) / w) -
        stepGadgetIndicator B (depthGridThreshold B A (a + 1)) d (g.β * Real.exp (I * g.η) / w) := by
  induction I, hLeftSupportConstraint using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    unfold binDiscretizationJump
    simp

private theorem sum_level_sum_binJump_le (g : IsScaledIntegral) (B A : ℕ) {w : ℝ} (hw : 0 < w) (a n : ℕ) {L I : ℕ}
    (hLeftSupportConstraint : L ≤ I) :
    ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico L I, binDiscretizationJump g B A w a d i ≤ (boxScale B : ℝ) / 8 + 3 := by
  simp_rw [sum_binDiscretizationJump_eq_sub g B A w a _ hLeftSupportConstraint]
  refine ((Finset.sum_le_sum fun d _ => sub_le_self _ (by unfold stepGadgetIndicator; positivity)).trans
    (sum_stepGadgetIndicator_le _ _ _ _)).trans (le_trans ?_ (fiber_step_budget_le_node_budget (c := depthGridThreshold B A (a + 1)) (by unfold depthGridThreshold profileHeightBound; positivity)
      (div_pos (beta_mul_exp_step_pos g L) hw)))
  exact Nat.cast_le.2 (le_max_right _ _)

private theorem sum_integral_sliceTransition_le {B A m' : ℕ} {j u w : ℝ} (hj : 0 < j) (hSeparatorCondition : j ≤ u) (hw : 0 < w)
    (hBlockHeightLeBound : boxScale B ≤ m') (n : ℕ) :
    ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), sliceTransitionIntegrand B A j u w a d μ ≤
      m' * Real.log (u / j) := by
  have hint := fun a d => integrable_sliceTransitionIntegrand (B := B) (A := A) (u := u) hj hw a d
  rw [← Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun d _ => (hint a d).integrableOn,
    ← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => (hint a d).integrableOn]
  calc _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc j u).indicator (fun x : ℝ => (m' : ℝ) / x) μ := by
        refine setIntegral_mono
          (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint a d).integrableOn
          ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_div_Ioc hj measurable_const fun _ => le_rfl)).integrableOn
          fun μ => ?_
        by_cases hμ : μ ∈ Set.Ioc j u
        · simp [sliceTransitionIntegrand, Set.indicator_of_mem hμ]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_div, Finset.sum_range_sub']
          apply div_le_div_of_nonneg_right _ (hj.trans hμ.1).le
          exact ((Finset.sum_le_sum fun d _ => sub_le_self _ (by unfold stepGadgetIndicator; positivity)).trans
            (sum_stepGadgetIndicator_le _ _ _ _)).trans (by exact_mod_cast (Finset.card_filter_le _ _).trans ((Finset.card_range _).le.trans hBlockHeightLeBound))
        · simp [sliceTransitionIntegrand, Set.indicator_of_notMem hμ]
    _ = m' * Real.log (u / j) := by
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hj.le)),
          ← intervalIntegral.integral_of_le hSeparatorCondition]
        simp_rw [div_eq_mul_inv]
        aesop

variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}

/-- Logarithmic L2 discrepancy at a single digit level between the combined tiled profile and target limit profile. -/
def tiledProfileLevelError (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (ℓ : ℝ) (α a : Fin (2 ^ h)) (d : ℕ) : ℝ :=
  ∫ μ in Set.Ioi (0 : ℝ),
    ((combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ : ℝ) -
      ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) d μ : ℝ)) ^ 2 / μ

private theorem tiledProfileLevelError_pos_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    α a {d : ℕ} (hd : 1 ≤ d) :
    tiledProfileLevelError hT ℓ α a d ≤
      (∫ μ in Set.Ioi (0 : ℝ), sliceTransitionIntegrand (stepBandLimit m) (2 ^ h) (g.gridEndpoint L)
          (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
        ∫ μ in Set.Ioi (0 : ℝ), binJumpDensitySum g (stepBandLimit m) (2 ^ h) (r α * wd) L (iA α) a d μ := by
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  have hw : 0 < r α * wd := mul_pos (by linarith [(hT.scale_factor_mem_Icc α α.isLt).1]) hT.scale_parameter_pos
  have h1 := integrable_sliceTransitionIntegrand (B := stepBandLimit m) (A := 2 ^ h) (u := g.β * Real.exp (iA α * g.η)) hj hw a d
  have h2 : Integrable (binJumpDensitySum g (stepBandLimit m) (2 ^ h) (r α * wd) L (iA α) a d) :=
    integrable_finsetSum _ fun i _ => integrable_indicator_div_scaleBin g i _
  rw [← integral_add h1.integrableOn h2.integrableOn]
  refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun μ hμ => div_nonneg (sq_nonneg _) (le_of_lt hμ)))
    (h1.add h2).integrableOn ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun μ hμ => ?_))
  beta_reduce
  by_cases hMuBelowCutoffOrMem : μ ≤ g.gridEndpoint L
  · rw [combinedTiledProfile_eq_below_cutoff hR hT hE α a d hμ hMuBelowCutoffOrMem]
    have ht : binJumpDensitySum g (stepBandLimit m) (2 ^ h) (r α * wd) L (iA α) a d μ = 0 :=
      Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h' => absurd (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by simp_all) g.log_step_pos.le)) g.base_scale_pos.le) h'.1)
        (not_lt.2 hMuBelowCutoffOrMem)) _
    simp [ht, sliceTransitionIntegrand, not_lt.2 hMuBelowCutoffOrMem]
  · refine (div_le_div_of_nonneg_right (combinedTiledProfile_sq_diff_pos_le hR hT hE α a hd (lt_of_not_ge hMuBelowCutoffOrMem)) (le_of_lt hμ)).trans
      (le_of_eq ?_)
    rw [add_div, Finset.sum_div]
    congr 1
    · unfold sliceTransitionIntegrand stepGadgetIndicator
      aesop
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hMemGridCell : μ ∈ g.encodedInput i
      · aesop
      simp_all

/-- Bounds the sum of logarithmic L2 profile errors over all slices and positive digit levels. -/
theorem sum_pos_levels_tiledProfileError_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α : Fin (2 ^ h)) :
    ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), tiledProfileLevelError hT ℓ α a d ≤
      m * (Real.log ((m : ℝ) * wd / g.gridEndpoint L) + 1) + (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  have hw : 0 < r α * wd := mul_pos (by linarith [(hT.scale_factor_mem_Icc α α.isLt).1]) hT.scale_parameter_pos
  have := hT.scale_parameter_pos
  have hO := hE.1 α α.isLt
  have := hT.m_ge
  have hm : (12 : ℝ) ≤ m := by simp_all
  have hB : boxScale (stepBandLimit m) ≤ m := by
    unfold boxScale stepBandLimit
    omega
  have hS : g.gridEndpoint L ≤ g.β * Real.exp (iA α * g.η) := by
    nlinarith [(le_mul_of_one_le_right hj.le (one_le_pow₀ (by linarith) : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2))).trans
      hR.half_width_le_window_log_width]
  have he : 1.3 * Real.exp g.η ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 - g.η)
    have := g.log_step_le_one_fiftieth
    rw [show (1 : ℝ) = 1 - g.η + g.η by ring, Real.exp_add]
    bound
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d hd =>
    tiledProfileLevelError_pos_le hR hT hE α a (Finset.mem_Ico.1 hd).1).trans ?_
  simp [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine ((Finset.sum_range _).symm.trans_le (sum_integral_sliceTransition_le hj hS hw hB _)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [← Real.log_exp 1, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (div_pos (hj.trans_le hS) hj) (by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ m * wd)]) hj.le)
  · refine (Finset.sum_le_sum fun a _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      grind : ∑ _a : Fin (2 ^ h), g.η * ((m : ℝ) / 8 + 3) = _)
    simp_rw [integral_binJumpDensitySum_eq, ← Finset.sum_mul]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ g.log_step_pos.le
    refine (sum_level_sum_binJump_le g _ _ hw _ _ (hT.tiles α α.isLt).1).trans ?_
    gcongr

theorem tiledProfileLevelError_zero_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) :
    tiledProfileLevelError hT ℓ α a 0 ≤ ∫ μ in Set.Ioi (g.gridEndpoint L),
      (basePoint (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lowerGridWindow g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  have hℓ : 1 ≤ ℓ := by linarith [hR.log_bound_ge_two_hundred]
  have hm : 2 ≤ m := by have := hT.m_ge; omega
  rw [tiledProfileLevelError, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi hj.le)]
  · refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun μ hμ =>
      div_nonneg (sq_nonneg _) (hj.trans hμ).le)) (IntegrableOn.of_forall_sdiff_eq_zero (s := Set.Ioc (g.gridEndpoint L)
      (max (2 * ((m : ℝ) * wd)) (g.β * Real.exp (iA α * g.η)))) ?_ measurableSet_Ioi fun μ hμ => ?_)
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun μ hμ =>
        div_le_div_of_nonneg_right (combinedTiledProfile_sq_diff_zero_le hR hT hE α a hμ) (hj.trans hμ).le))
    · refine integrableOn_div_Ioc (C := 1) hj (((TiledWindowSupport.measurable_comp_linearSliceRamp _ _
        (measurable_primeWindowRamp g L m ℓ wd)).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)).pow_const 2) fun μ => ?_
      obtain ⟨h1, h2⟩ := StepGadgetThresholdLemmas.linearSliceRamp_nonneg_and_le_one (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lowerGridWindow g L m ℓ wd μ)
      rw [abs_of_nonneg (sq_nonneg _)]
      split_ifs <;> nlinarith
    · have h1 := not_le.1 fun h => hμ.2 ⟨hμ.1, h⟩
      simp [primeWindowRamp_eq_zero_of_gt hm hℓ hT.scale_parameter_pos
        (lt_of_le_of_lt (le_max_left _ _) h1), linearSliceRamp_at_zero, not_le.2 (lt_of_le_of_lt (le_max_right _ _) h1)]
  · intro μ hμ
    rw [combinedTiledProfile_eq_below_cutoff hR hT hE α a 0 hμ.1 (not_lt.1 hμ.2)]
    simp

theorem total_tiled_error_numeric_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) +
        (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.gridEndpoint L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have hm := hR.m_ge
  have hm0 : (0 : ℝ) < m := by linarith
  have hA := hR.mesh_pow_six_le_two_pow
  have hA0 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hAm := mul_nonneg hA0 hm0.le
  have hP := (mul_le_mul hR.two_pow_channels_le hR.log_step_le_one_fiftieth g.log_step_pos.le
    (by positivity)).trans (by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ m) (by norm_num : 34 ≠ 0), pow_pos hm0 6])
  have hM : (m : ℝ) ^ 2 ≤ 2 ^ h * ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hM hA0, mul_le_mul_of_nonneg_left hR.log_width_div_cutoff_le hAm, mul_le_mul_of_nonneg_left hP hA0, mul_le_mul_of_nonneg_left hm hAm]

/-- Bounds the total logarithmic L2 discrepancy of the combined tiled profile across all grid indices and levels. -/
theorem sum_total_tiledProfileError_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd) :
    ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m),
        ∫ μ in Set.Ioi (0 : ℝ),
          ((combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ : ℝ) -
            ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) d μ : ℝ)) ^ 2 / μ ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  simp_rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by have := hT.m_ge
                                                                   omega : 0 < 2 * m), Finset.sum_add_distrib]
  refine (add_le_add ((Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun a _ => tiledProfileLevelError_zero_le hR hT hE α a).trans ?_)
    ((Finset.sum_le_sum fun α _ => sum_pos_levels_tiledProfileError_le hR hT hE α).trans_eq (by
      simp only [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      simp))).trans
    (total_tiled_error_numeric_le hR)
  simpa [← Fin.sum_univ_eq_sum_range, ← Finset.mul_sum] using
    mul_le_mul_of_nonneg_left hE.2.2.2.1 (by positivity : (0 : ℝ) ≤ 2 ^ h)

namespace RegimeBounds

theorem basic_scale_bounds_of_regime (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S := by
  obtain ⟨hs, hm, hl, -⟩ := regime_basic hScaleControls
  have hκ := hScaleControls.exponent_ge_ten
  have h3 : (m : ℝ) ^ 3 ≤ S := (pow_le_pow_right₀ hm (by omega)).trans hScaleControls.mesh_pow_le_scale
  refine ⟨hm, hl, h3, h3.trans ((le_self_pow₀ hs (by norm_num)).trans (scale_pow_ten_le_width hScaleControls)), ?_⟩
  have := hScaleControls.m_ge
  have hA := hScaleControls.two_pow_channels_le
  calc _ ≤ (2 * (m : ℝ) ^ 6) ^ 2 := by gcongr
    _ ≤ (m : ℝ) ^ 13 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ m by linarith) 12]
    _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm (by omega)
    _ ≤ S := hScaleControls.mesh_pow_le_scale

theorem grid_remainder_degree_le_scaleG (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
  obtain ⟨hm, -, -, hw, -⟩ := basic_scale_bounds_of_regime hScaleControls
  have h0 : 0 ≤ wd := le_trans (by positivity) hw
  have : 0 ≤ 200 * ℓ := by linarith [hScaleControls.log_bound_ge_two_hundred]
  have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := (pow_le_pow_right₀ hm (by norm_num : 7 ≤ 9)).trans (by rw [pow_mul (m : ℝ) 3 3]; gcongr)
  refine le_trans ?_ hScaleControls.window_top_pow_four_le_budget
  calc _ ≤ (2 * (m : ℝ) ^ 6) ^ 2 * m * (m * wd) * m := by
        gcongr
        · exact hScaleControls.two_pow_channels_le
        · exact hScaleControls.log_bound_pow_le_mesh
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 8 * wd), (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 8 * wd ^ 4)]

theorem admissibleProfileFamily_of_card_le (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, IsBoundedDecreasingDigitProfile (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    HasBoundedPrimeDigitProfiles ω S (2 * m) a := by
  obtain ⟨hm, hℓ, h3, -, hS⟩ := basic_scale_bounds_of_regime hScaleControls
  refine ⟨fun P hP => ⟨hst P hP, fun x i μ => (hle P x i μ).trans (le_trans (one_le_pow₀ hm) h3)⟩, hc.trans hS, fun P hP => ?_⟩
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ((hScaleControls.log_prime_le_log_bound P hP).trans hℓ) (by positivity : (0 : ℝ) ≤ 2 * m),
    hScaleControls.m_ge, sq_nonneg (m : ℝ)]

theorem isBoundedDecreasing_dyadicSlice_rem (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (α a : Fin (2 ^ h)) :
    IsBoundedDecreasingDigitProfile (2 * m) (fun i μ =>
      (basePoint (2 ^ h) a (bandLogReductionSum m k wd (r α) μ i / profileHeightBound (stepBandLimit m))).toNNReal) :=
  isBoundedDecreasing_sliced_remainder hT.m_ge hT.scale_parameter_pos (by linarith [(hT.scale_factor_mem_Icc α α.isLt).1]) hT.k_pos _ _

theorem truncatedLimitProfile_apply_le_one {L : ℕ} (t : EquivariantLimitData g L) (iA d : ℕ) (μ : ℝ) :
    t.prefixRankDropProfile iA d μ ≤ 1 :=
  t.truncatedLimitProfile_le_one iA d μ

theorem isBoundedDecreasing_tiledLowerLimit (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (α a : Fin (2 ^ h)) :
    IsBoundedDecreasingDigitProfile (2 * m) ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile L) :=
  EquivariantLimitData.isBoundedDecreasing_truncatedLimit _ L
    (by rw [step_box_limit_data_height_eq hT α.isLt a]
        exact initial_step_box_height_le_two_mul hT a a.isLt)

theorem isBoundedDecreasing_singleLevel {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    (hDigitWeightAdmissibilityBound : ∀ μ, γ μ ≤ 1) : IsBoundedDecreasingDigitProfile n (singleLevelDigitProfile γ) := by
  obtain ⟨h1, h2, h3, h4⟩ := is_bounded_decreasing_single_level hγ ⟨1, hDigitWeightAdmissibilityBound⟩
  grind [IsBoundedDecreasingDigitProfile]

theorem singleLevelDigitProfile_coe_le_one {γ : ℝ → ℝ≥0} (hDigitWeightAdmissibilityBound : ∀ μ, γ μ ≤ 1) (d : ℕ) (μ : ℝ) :
    (singleLevelDigitProfile γ d μ : ℝ) ≤ 1 := by
  unfold singleLevelDigitProfile
  aesop

theorem admissibleProfileFamily_singleLevel {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} (hn : 1 ≤ n) {ι : Type} [Fintype ι]
    {f : ι → ℝ → ℝ≥0} (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i μ, f i μ ≤ 1) (hS : 1 ≤ S)
    (hc : (Fintype.card ι : ℝ) ≤ S) (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n (fun _ i => singleLevelDigitProfile (f i)) :=
  ⟨fun P _ => ⟨fun i => isBoundedDecreasing_singleLevel hn (hf i) (hf1 i), fun i d μ => (singleLevelDigitProfile_coe_le_one (hf1 i) d μ).trans hS⟩, hc, hP⟩

theorem measurable_sliced_primeWindowRamp (g : IsScaledIntegral) (L m A α : ℕ) (ℓ wd : ℝ) :
    Measurable fun ν => (basePoint A α (lowerGridWindow g L m ℓ wd ν)).toNNReal :=
  (TiledWindowSupport.measurable_comp_linearSliceRamp A α (measurable_primeWindowRamp g L m ℓ wd)).real_toNNReal

theorem linearSliceRamp_toNNReal_le_one (A α : ℕ) (x : ℝ) : (basePoint A α x).toNNReal ≤ 1 :=
  Real.toNNReal_le_one.mpr (min_le_left _ _)

theorem windowTopIndex_nonneg_and_exp_le {g : IsScaledIntegral} {L m : ℕ} {wd : ℝ} (hComparisonInequality : 2 ≤ (m : ℝ)) (hj : 0 < g.gridEndpoint L)
    (hLowerCutoffLeMWd : g.gridEndpoint L ≤ (m : ℝ) * wd) :
    0 ≤ gridWindowIndex g L m ((m : ℝ) * wd) ∧
    g.gridEndpoint L / 2 * Real.exp (((gridWindowIndex g L m ((m : ℝ) * wd) : ℝ) + kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
      ((m : ℝ) ^ 40)⁻¹) ≤ 3 * ((m : ℝ) * wd) :=
  GridWindowSetup.edge_index_bound hComparisonInequality hLowerCutoffLeMWd

theorem integral_primeWindowRamp_le {g : IsScaledIntegral} {L m h : ℕ} {ℓ wd : ℝ} {iA tileEnd : ℕ → ℕ} (hm : 2 ≤ m)
    (hℓ : 1 ≤ ℓ) (hTransportedMembership : 0 < wd) (hj : 0 < g.gridEndpoint L) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd) :
    ∫ μ, lowerGridWindow g L m ℓ wd μ ≤ 2 * ((m : ℝ) * wd) := by
  calc ∫ μ, lowerGridWindow g L m ℓ wd μ ≤ ∫ μ, (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ :=
        integral_mono_of_nonneg (.of_forall fun μ => (primeWindowRamp_mem_Icc_zero_one hm hℓ μ).1) ((integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
          (.of_forall fun μ => by
    by_cases h : μ ∈ Set.Icc 0 (2 * ((m : ℝ) * wd))
    · rw [Set.indicator_of_mem h]
      exact (primeWindowRamp_mem_Icc_zero_one hm hℓ μ).2
    rw [Set.indicator_of_notMem h]
    rcases not_and_or.1 h with h | h
    exacts [(hE.2.2.2.2 μ (by linarith)).le, (primeWindowRamp_eq_zero_of_gt hm hℓ hTransportedMembership (not_le.1 h)).le])
    _ = _ := by
        rw [integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]

end RegimeBounds
end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable (w : ShuktaAnalyticData)

/-- Computes the cone pairing of two special-fiber digit filtrations sharing a uniform residue pattern. -/
theorem ShuktaAnalyticData.conePairing_specialFiberDigitFiltration (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (hb : IsBoundedDecreasingDigitProfile n b) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) :
    conePairing (w.specialFiberDigitFiltration P n a E) (w.specialFiberDigitFiltration P n b E) = Cone.limitTowerPairing P n a b := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  rw [dif_pos h7, dif_pos h7, ((w.core P).core_map_preserves_pairing_norm _ _).1]
  exact Cone.pairing_assemble_prime_power (w.sys P h7) ha hb hE



theorem DigitApproximationScales.errorParam_le_one_div_hundred (sc : DigitApproximationScales) : sc.e ≤ 1 / 100 :=
  sc.error_le_scale_bound.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_scale)

theorem DigitApproximationScales.errorParam_lt_one (sc : DigitApproximationScales) : sc.e < 1 :=
  sc.errorParam_le_one_div_hundred.trans_lt (by norm_num)

theorem abs_sq_sub_sq_le_of_bounds {x c e T : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (hConstantLeThreshold : c ≤ √T) (he : 0 < e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |x ^ 2 - c ^ 2| ≤ 100 * e * T := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  have : x + c ≤ 100 * T := by nlinarith [le_abs_self (x - c), Real.sq_sqrt (show (0 : ℝ) ≤ T by linarith)]
  nlinarith

private theorem sqrt_H_le_fanoBound {m : ℕ} [NeZero m] {D : DigitSampleSpace → ZMod m} (hD : Loc D) {x T : ℝ}
    (hb : Real.binEntropy (uniformEventProb fun ω => D ω ≠ 0) ≤ Real.binEntropy x)
    (hx : uniformEventProb (fun ω => D ω ≠ 0) ≤ x) (hm : Real.log m ≤ T) : √(H D) ≤ fanoBound x T := by
  have hF := entropy_le_of_prob_ne_constant hD (0 : ZMod m)
  rw [ZMod.card] at hF
  exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul hx hm (Real.log_natCast_nonneg m) (measureReal_nonneg.trans hx)])

/-- Bounds the distance between special-fiber digit filtrations in terms of the Fano bound on disagreement probability. -/
theorem ShuktaAnalyticData.dist_specialFiberFiltration_le_fano (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (hFirstConstraint : ∀ m μ, a m μ ≤ 1) {E E' : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) (hPointwiseCompatibility : IsLocallyUniform E') {τ₀ T : ℝ}
    (hτ : uniformEventProb (fun ω => E ω ≠ E' ω) ≤ τ₀) (hMismatchToleranceNonneg : τ₀ ≤ 1 / 2) (hT : n * Real.log P ≤ T) :
    dist (w.specialFiberDigitFiltration P n a E) (w.specialFiberDigitFiltration P n a E') ≤ 4 * fanoBound τ₀ T := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  split_ifs with h7
  · rw [(w.core P).isometry_core_filtration_map.dist_eq]
    refine (Cone.dist_assemble_le_sqrt_diff_entropy (w.sys P h7) ha (ϱ := 1) (fun μ _ => hFirstConstraint 0 μ) hE hPointwiseCompatibility).trans ?_
    rw [NNReal.coe_one, mul_one]
    gcongr
    have h0 : 0 ≤ uniformEventProb fun ω => E ω ≠ E' ω := measureReal_nonneg
    refine sqrt_H_le_fanoBound (D := fun ω => E ω - E' ω) ((hE.1.commonRefinement hPointwiseCompatibility.1).comp fun p => p.1 - p.2) ?_ ?_ (by simp_all)
    all_goals simp_rw [sub_ne_zero]
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
    simp_all
  · simp [fanoBound]




private theorem integral_sq_div_le_log {a : ℕ → ℝ → ℝ≥0} {n : ℕ} {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) (h1 : ∀ m μ, a m μ ≤ 1)
    (hs : ∀ m μ, a m μ ≠ 0 → μ ∈ Set.Ioc lo hi) : logProfilePairing n a a ≤ n * Real.log (hi / lo) := by
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (hi / lo)) fun m _ => ?_).trans_eq (by simp)
  calc _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc lo hi).indicator (fun μ => μ⁻¹) μ :=
        integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun μ (hμ : 0 < μ) => by positivity)
          ((((continuousOn_inv₀.mono fun μ hμ => (hlo.trans_le hμ.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator
            measurableSet_Ioc).restrict) (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_)
    _ = Real.log (hi / lo) := by
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hlo.le)), ← intervalIntegral.integral_of_le hle,
          integral_inv_of_pos hlo (hlo.trans_le hle)]
  by_cases h : a m μ = 0
  · simpa [h] using Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hlo.trans hx.1).le) μ
  have : (a m μ : ℝ) ≤ 1 := by simp_all
  rw [Set.indicator_of_mem (hs m μ h)]
  exact (div_le_div_of_nonneg_right (mul_le_one₀ this (a m μ).2 this) hμ.le).trans_eq (one_div μ)

theorem logProfilePairing_self_le_mul_log {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (hm : ∀ m, Measurable (a m)) (h1 : ∀ m μ, a m μ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Y) : logProfilePairing n a a ≤ n * Real.log Y := by
  simpa using integral_sq_div_le_log one_pos hY h1 fun m μ h => (hs m μ h).imp_right le_of_lt










private theorem truncatedStepWeight_nonneg {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} (hs : 0 ≤ s) {P i : ℕ} :
    0 ≤ truncatedStepWeight g S hi s P i := by
  unfold truncatedStepWeight
  have := g.base_scale_pos
  positivity

private theorem level_mul_truncatedStepWeight_le {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} (hs : 0 ≤ s) {P i : ℕ} :
    (S.f i : ℝ) * truncatedStepWeight g S hi s P i ≤ s := by
  unfold truncatedStepWeight
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans (le_of_eq (by field_simp [h.2.1]))
  simp_all

private theorem shifted_step_index_le_length {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} {P : ℕ} {M : ℝ} {k i : ℕ}
    (hiK : i < g.K) {μ : ℝ} (hμ : μ ∈ g.encodedInput i) {m : ℕ} :
    shiftedStepBoxProfile g S hi s P M k m μ = (((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / M).toNNReal := by
  unfold shiftedStepBoxProfile
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hiK) fun j _ hj => by simp [mt (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem · hμ) hj]]
  simp_all

private theorem shiftedStepBoxProfile_eq_zero_outside {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} {P : ℕ} {M : ℝ} {k : ℕ}
    {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.encodedInput i) {m : ℕ} : shiftedStepBoxProfile g S hi s P M k m μ = 0 :=
  by simp_all [shiftedStepBoxProfile]

private theorem shiftedStepBoxProfile_antitone {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} {P : ℕ} {M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
    {k k' m m' : ℕ} (h : m + k ≤ m' + k') {μ : ℝ} : shiftedStepBoxProfile g S hi s P M k' m' μ ≤ shiftedStepBoxProfile g S hi s P M k m μ :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by gcongr) (truncatedStepWeight_nonneg hs)) hM)) (by positivity)

/-- Shows the shifted step-box profile is bounded, decreasing, step-constant, and bounded above by one. -/
theorem shiftedStepBoxProfile_admissible (n : ℕ) (g : IsScaledIntegral) (P : Nat.Primes) (S : StepBoxUnion g) (hi : ℝ) (hf : ∀ i, S.f i ≤ n)
    {s MatchesOrbitActivity : ℝ} (hs : 0 ≤ s) (hWitnessEstimate : s ≤ MatchesOrbitActivity) (k : ℕ) :
    IsBoundedDecreasingDigitProfile n (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k) ∧ g.IsLogGridStepProfile (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k) ∧
      ∀ m μ, shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ ≤ 1 := by
  have hle : ∀ m μ, shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ ≤ 1 := fun m μ => by
    by_cases h : ∃ j < g.K, μ ∈ g.encodedInput j
    · obtain ⟨j, hj, hμ⟩ := h
      rw [shifted_step_index_le_length hj hμ, Real.toNNReal_le_one]
      exact div_le_one_of_le₀ ((mul_le_mul_of_nonneg_right (by simp) (truncatedStepWeight_nonneg hs)).trans
        ((level_mul_truncatedStepWeight_le hs).trans hWitnessEstimate)) (hs.trans hWitnessEstimate)
    · exact (shiftedStepBoxProfile_eq_zero_outside (by simp_all)).trans_le zero_le_one
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => shiftedStepBoxProfile_antitone hs (hs.trans hWitnessEstimate) (by omega), fun m hm => ?_⟩,
    ⟨fun m i hiK μ hμ μ' hμ' => ?_, fun m μ h => shiftedStepBoxProfile_eq_zero_outside h⟩, hle⟩
  · exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  · funext μ
    exact Finset.sum_eq_zero fun i _ => by simp [Nat.sub_eq_zero_of_le (show S.f i ≤ m + k by grind)]
  · rw [shifted_step_index_le_length hiK hμ, shifted_step_index_le_length hiK hμ']

theorem mul_shiftedStepBoxProfile_self_eq (g : IsScaledIntegral) (S : StepBoxUnion g) (hi : ℝ) (P : ℕ) {s MatchesOrbitActivity : ℝ} (hs : 0 ≤ s)
    (hWitnessEstimate : 0 < MatchesOrbitActivity) (k m : ℕ) (μ : ℝ) :
    (s / MatchesOrbitActivity).toNNReal * shiftedStepBoxProfile g S hi s P s k m μ = shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ := by
  simp [shiftedStepBoxProfile, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
  rcases hs.eq_or_lt with rfl | hs'
  · simp [truncatedStepWeight, min_eq_right (mul_pos g.base_scale_pos (Real.exp_pos _)).le]
  · rw [← Real.toNNReal_mul (div_nonneg hs hWitnessEstimate.le)]
    field_simp

theorem IsScaledIntegral.stepProfile_eq_zero_of_notMem_Ioc (g : IsScaledIntegral) {a : ℕ → ℝ → ℝ≥0} (ht : g.IsLogGridStepProfile a) (m : ℕ) {μ : ℝ}
    (hμ : μ ∉ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) : a m μ = 0 :=
  ht.2 m μ fun _ hi hmem => hμ ⟨g.beta_lt_of_mem_scaleBin hmem, g.le_beta_mul_exp_of_mem_scaleBin hi hmem⟩

theorem logProfilePairing_self_le_mul_K_eta {g : IsScaledIntegral} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ht : g.IsLogGridStepProfile a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) : logProfilePairing n a a ≤ n * (g.K * g.η) := by
  have hβ := g.base_scale_pos
  have := g.log_step_pos
  simpa [hβ.ne'] using integral_sq_div_le_log hβ (le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))) h1
    fun m μ h => by_contra fun h' => h (g.stepProfile_eq_zero_of_notMem_Ioc ht m h')

namespace ShiftedStepProfiles

theorem shiftedStepBoxProfile_interlace_bounds (g : IsScaledIntegral) (S : StepBoxUnion g) (hi s : ℝ) (P : ℕ) {MatchesOrbitActivity : ℝ} (hs : 0 ≤ s)
    (hWitnessEstimate : 0 < MatchesOrbitActivity) (m : ℕ) (μ : ℝ) :
    shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 1 m μ ≤ shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 0 m μ ∧
      shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 0 (m + 1) μ ≤ shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 1 m μ :=
  ⟨shiftedStepBoxProfile_antitone hs hWitnessEstimate.le (by omega), shiftedStepBoxProfile_antitone hs hWitnessEstimate.le (by omega)⟩

theorem finset_box_specialFiber_reindex (w : ShuktaAnalyticData) (P : Nat.Primes) (n : ℕ) {τ σ : Type} [Fintype τ]
    [DecidableEq τ] [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, IsBoundedDecreasingDigitProfile n (a k)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun ω k => E k ω) :
    (finsetBoxFold Finset.univ fun t => w.specialFiberDigitFiltration P n (a (e t)) (E (e t))) =
      finsetBoxFold Finset.univ fun k => w.specialFiberDigitFiltration P n (a k) (E k) := by
  by_cases hP : 7 ≤ (P : ℕ)
  · simp [ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos hP, ← Core.level_slice_finset_box_sum]
    obtain ⟨ℒ, hℒ, hmem, -, -⟩ := (w.sys P hP).exists_flat_cone_orthogonal_digit_parts hE
    rw [← Finset.map_univ_equiv e, DigitCombination.finset_box_map_embedding hℒ e.toEmbedding fun i _ => hmem _ _ (Cone.prime_power_assembly_mem_cone _ (ha _))]
    rfl
  · simp [ShuktaAnalyticData.specialFiberDigitFiltration, hP, finset_box_fold_eq_zero]

/-- The shifted step index locates the active part of a digit profile. -/
def shiftedStepIndex {σ : Type} (intermModulus modQ2 : σ → ℕ) : σ ⊕ σ → ℕ := Sum.elim intermModulus modQ2


/-- This function gives a piece of the shifted digit profile at a specified index. -/
def shiftedProfilePiece {σ : Type} [DecidableEq σ] (α : σ) :
    Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) ≃ σ ⊕ σ where
  toFun o := match o with
    | none => .inl α
    | some (.inl k) => k.1
    | some (.inr _) => .inr α
  invFun k := if h : k = .inl α then none else if h' : k = .inr α then some (.inr ()) else some (.inl ⟨k, h, h'⟩)
  left_inv o := by
    rcases o with _ | ⟨⟨k, h1, h2⟩⟩ | ⟨⟨⟩⟩ <;> simp [*]
  right_inv k := by
    by_cases h : k = .inl α
    · subst h; simp
    by_cases h' : k = .inr α
    · subst h'; simp
    simp [h, h']

end ShiftedStepProfiles

theorem scale_product_ne_zero_of_pos (sc : DigitApproximationScales) (g : IsScaledIntegral) (hK : Real.exp (g.K * g.η) ≤ sc.T) (hn : (sc.n : ℝ) ≤ sc.T)
    (P : Nat.Primes) (S : StepBoxUnion g) (hi : ℝ) (hS : S.BoundedLevel hi) (hf : ∀ i, S.f i ≤ sc.n) (s : ℝ)
    (hs : s = 0 ∨ g.β / sc.T ≤ s ∧ s ≤ g.β * sc.T) :
    ∃ lo hi' : ℝ, g.β ≤ lo ∧ lo ≤ hi' ∧ hi' ≤ g.β * sc.T ^ 2 ∧ hi' / lo ≤ P * (1 - 1 / sc.T) ∧
      ∀ m μ, ((shiftedStepBoxProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          shiftedStepBoxProfile g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
        (lo ≤ μ ∧ μ ≤ hi') ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((shiftedStepBoxProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          shiftedStepBoxProfile g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((shiftedStepBoxProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          shiftedStepBoxProfile g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
  have hβ := g.base_scale_pos
  have hT := sc.hundred_le_scale
  have hT0 : (0 : ℝ) < sc.T := by linarith
  have hQ : 0 < g.β * sc.T := by positivity
  have hs0 : 0 ≤ s := hs.elim (fun h => h.ge) fun h => (div_pos hβ hT0).le.trans h.1
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have hTi : 1 / sc.T ≤ 1 / 100 := by bound
  by_cases hc : max g.β (3 * hi / (P : ℕ)) ≤ min hi (g.β * sc.T)
  refine ⟨_, _, le_max_left _ _, hc, (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le), by
    have hhi : 0 < hi := by grind
    calc _ ≤ hi / (3 * hi / (P : ℕ)) :=
          div_le_div₀ hhi.le (min_le_left _ _) (by positivity) (le_max_right _ _)
      _ = ((P : ℕ) : ℝ) / 3 := by field_simp
      _ ≤ ((P : ℕ) : ℝ) * (1 - 1 / sc.T) := by nlinarith, fun m μ hd => ?_⟩
  on_goal 2 => refine ⟨g.β, g.β, le_rfl, le_rfl, le_mul_of_one_le_right hβ.le (by nlinarith), by rw [div_self hβ.ne']
                                                                                                 nlinarith, fun m μ hd => ?_⟩
  all_goals
    by_cases hμ : ∃ i < g.K, μ ∈ g.encodedInput i
    swap
    · push Not at hμ
      simp [shiftedStepBoxProfile_eq_zero_outside hμ] at hd
    obtain ⟨i, hiK, hμi⟩ := hμ
    simp only [shifted_step_index_le_length hiK hμi] at hd ⊢
    unfold truncatedStepWeight at hd ⊢
    split_ifs at hd ⊢ with hc'
    swap
    · simp at hd
    have hmf : m < S.f i := by
      by_contra h
      simp [Nat.sub_eq_zero_of_le (not_lt.1 h), Nat.sub_eq_zero_of_le (Nat.le_succ_of_le (not_lt.1 h))] at hd
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), ← sub_div, ← sub_mul,
      show S.f i - (m + 0) = S.f i - (m + 1) + 1 by omega, Nat.cast_succ, add_sub_cancel_left, one_mul] at hd ⊢
    rw [mul_div_cancel₀ _ hQ.ne']
    have h1 : max g.β (3 * hi / (P : ℕ)) ≤ μ := max_le (g.beta_lt_of_mem_scaleBin hμi).le (hc'.2.2.trans hμi.1.le)
    have h2 : μ ≤ min hi (g.β * sc.T) := le_min (hμi.2.trans (hS i hiK hc'.1 hc'.2.1))
      ((g.le_beta_mul_exp_of_mem_scaleBin hiK hμi).trans (mul_le_mul_of_nonneg_left hK hβ.le))
    refine ⟨by first | exact ⟨h1, h2⟩ | grind, le_min ?_ ?_, (min_le_left _ _).trans hμi.1.le⟩
    · exact (div_le_self hβ.le (by nlinarith)).trans (le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.log_step_pos
                                                                                                        positivity)))
    · rcases hs with h | h
      · exact (hd (by rw [h, zero_div, min_eq_right (by positivity), zero_div])).elim
      · rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero hc'.2.1)]
        nlinarith [(div_le_iff₀ hT0).1 h.1, (by exact_mod_cast hf i : (S.f i : ℝ) ≤ sc.n)]

attribute [-instance] Shukta.PrimeLocalFiltrationGeometry.instNeZeroNatPrimesPow

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X}

theorem step_box_bounds_of_admissible (h : IsFlatSubcone 𝒦) {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] {u : σ ⊕ τ → X} (hu : ∀ i, u i ∈ 𝒦) :
    finsetBoxFold Finset.univ u = finsetBoxFold Finset.univ (fun α => u (Sum.inl α)) ⊞₂ finsetBoxFold Finset.univ (fun β => u (Sum.inr β)) := by
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    aesop
  rw [huniv, h.flat_convolution_disjoint_union (Finset.disjoint_map_inl_map_inr _ _) fun i _ => hu i,
    h.finset_box_map_embedding _ fun i _ => hu _, h.finset_box_map_embedding _ fun i _ => hu _]
  rfl

end Flat

/-- Bounds at the supported primes give an approximate projective pair. -/
theorem ShuktaAnalyticData.approx_projective_pair_of_prime_bounds (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) :
    0 ≤ conePairing (w.specialFiberDigitFiltration P n a E) (kernelPartitionFiltration (w.A.res P) Z) := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  split_ifs with h
  · rw [← (w.core P).core_map_partitionFiltration integerNodeProjectiveConv, ((w.core P).core_map_preserves_pairing_norm _ _).1]
    exact Cone.assembled_pairing_nonneg (w.sys P h) ha hE ((partitionFiltration_fixed_by_stabilizer integerNodeProjectiveConv).fixed_over_finite_digits_of_local integerNodeProjectiveConv)
  simp

/-- The special fiber pairing is controlled by the digit profile after shearing the locally uniform input. -/
theorem ShuktaAnalyticData.special_fiber_shear_pairing_bound (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {lo : ℝ} (hlo : lo ≤ (P : ℕ)) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hsa : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (hCosetSummability : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) {Γ : Type}
    {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) :
    logProfilePairing n b a ≤ conePairing (w.specialFiberDigitFiltration P n b E) (w.specialFiberDigitFiltration P n a E ⊞₂ kernelPartitionFiltration (w.A.res P) Z) := by
  refine le_trans ?_ (ConeCalculus.pairing_sum_le_pairing_box _ _ _)
  rw [w.conePairing_specialFiberDigitFiltration P h7 hb ha hE, coneDigitPairing_eq_logProfilePairing w.explicit_digit_interval_criteria hlo hCosetSummability hsa]
  linarith [w.approx_projective_pair_of_prime_bounds P hb hE integerNodeProjectiveConv]

/-- The entropy comparison bounds the distance for the sheared special fiber digit filtration. -/
theorem ShuktaAnalyticData.dist_special_fiber_shear_le_entropy (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : IsBoundedDecreasingDigitProfile n a) (hFirstConstraint : ∀ m μ, a m μ ≤ 1) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    (κ : Δ → ZMod ((P : ℕ) ^ n)) {E E' : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) (hInputContextIndep : Indep E Z)
    (hPointwiseCompatibility : IsLocallyUniform E') (hShiftedResidueUniform : IsLocallyUniform fun ω => E ω + κ (Z ω)) :
    dist (w.specialFiberDigitFiltration P n a E ⊞₂ kernelPartitionFiltration (w.A.res P) Z) (w.specialFiberDigitFiltration P n a E' ⊞₂ kernelPartitionFiltration (w.A.res P) Z) ≤
      4 * √(H fun ω => E ω + κ (Z ω) - E' ω) := by
  have hs := Cone.assemble_box_partition_shift_eq (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => hFirstConstraint 0 μ) hE hInputContextIndep
  simp at hs
  simp [ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos h7]
  rw [← (w.core P).core_map_partitionFiltration integerNodeProjectiveConv, ← (w.core P).core_map_box, ← (w.core P).core_map_box, ← hs,
    (w.core P).isometry_core_filtration_map.dist_eq]
  refine (ConeCalculus.dist_box_le_sum_dist _ _ _ _).trans ?_
  simpa using Cone.dist_assemble_le_sqrt_diff_entropy (w.sys P h7) ha (ϱ := 1) (fun μ _ => hFirstConstraint 0 μ) hShiftedResidueUniform hPointwiseCompatibility

/-- The mismatch probability and the logarithmic size bound control the entropy of a local difference variable. -/
theorem entropy_le_fano_of_local_mismatch {m : ℕ} [NeZero m] {D : DigitSampleSpace → ZMod m} (hD : Loc D) {τ₀ τ T : ℝ}
    (hpr : uniformEventProb (fun ω => D ω ≠ 0) ≤ τ₀ + 2 * τ) (hInitialMismatchNonneg : 0 ≤ τ₀) (hMismatchToleranceNonneg : τ₀ ≤ 1 / 4) (hWeightNonneg : 0 ≤ τ)
    (hτ : τ ≤ 1 / 100) (hm : Real.log m ≤ T) : √(H D) ≤ fanoBound (2 * τ₀ + 2 * τ) T := by
  have h0 : 0 ≤ uniformEventProb fun ω => D ω ≠ 0 := measureReal_nonneg
  refine sqrt_H_le_fanoBound hD ?_ (by linarith) hm
  by_cases h : 2 * τ₀ + 2 * τ ≤ 1 / 2
  on_goal 2 => rw [← Real.binEntropy_one_sub (2 * τ₀ + 2 * τ)]
  all_goals exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

theorem cone_pairing_sub_le_norm_mul_dist {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (x x' y : X) :
    conePairing x y - conePairing x' y ≤ dist x x' * radialNorm y := by
  have h := ConeCalculus.cone_pairing_four_point_bound x x' y 0
  aesop

/-- The growth and error parameters give bounds on the approximation ratio and the auxiliary cutoffs. -/
theorem approximation_ratio_bounds {G e : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) :
    10 ^ 4 ≤ G / e ∧ 1 ≤ e * (G / e) ∧ G ≤ (G / e) ^ 2 ∧ 20 * G * (1 + Real.log (G / e)) ≤ (G / e) ^ 2 ∧
      2000 * (G + 1) ≤ (G / e) ^ 2 ∧ 1 / (G / e) ^ 2 ≤ e ∧ 100 ≤ (G / e) ^ 2 := by
  have hEnumerationBound : e * (G / e) = G := by field_simp
  have hr : 10 ^ 4 ≤ G / e := by
    nlinarith
  have hLogScaleBound := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  refine ⟨hr, by linarith, by nlinarith,
    by nlinarith, by nlinarith, ?_, by nlinarith⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- A locally uniform remainder independent of the quotient gives the reduced pairing for the prefix profile. -/
theorem ShuktaAnalyticData.reduced_prefix_pairing_of_indep (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) {Δ : Type} {Z : DigitSampleSpace → Δ}
    (hInputContextIndep : Indep E Z) : conePairing (kernelPartitionFiltration (w.A.res P) (commonRefinement E Z)) (w.specialFiberDigitFiltration P n a E) = ShuktaAnalysis.Cone.totalValuation P n a := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  rw [dif_pos hP, ← (w.core P).core_map_partitionFiltration (Loc.commonRefinement hInputContextIndep.1 hInputContextIndep.2.1),
    ((w.core P).core_map_preserves_pairing_norm _ _).1]
  exact Cone.pairing_joint_partition_eq_valuation (w.sys P hP) ha hE hInputContextIndep

theorem log_modulus_bound_of_projective_cutoff (hW : HasExplicitDigitIntervalCriteria) (P : Nat.Primes) [Fact (P : ℕ).Prime] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} {lo : ℝ} (hmeas : ∀ m, Measurable (a m)) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hlo : lo ≤ P) :
    ShuktaAnalysis.Cone.totalValuation P n a = logTotalValuation n a := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [restrictToDigitInterval_eq_self hW hlo (hsupp i)]
  exact integral_logDigitMeasure_eq_div fun μ h => (hsupp i μ (by simp_all)).imp_right (·.trans_le hlo)

theorem remainder_entropy_le_of_modulus_ratio {τ₀ T e : ℝ} (hT : 100 ≤ T) (he : 0 < e) (he1 : e ≤ 1 / T) (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ (e / T) ^ 4) : fanoBound τ₀ T ≤ 2 * e / T := by
  have hT0 : 0 < T := by linarith
  have hr0 : 0 ≤ e / T := by positivity
  have heT : e * T ≤ 1 := by rwa [le_div_iff₀ hT0] at he1
  have hr1 : e / T ≤ 1 / 100 := by
    rw [div_le_iff₀ hT0]
    nlinarith
  have hsq : √τ₀ ≤ (e / T) ^ 2 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hb := projective_comparison_of_profile_bounds h0 (hτ.trans (by nlinarith [pow_le_pow_left₀ hr0 hr1 4]))
  have h4 : τ₀ * T ≤ (e / T) ^ 2 := by
    have : (e / T) ^ 4 * T = (e / T) ^ 2 * (e * (e / T)) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show e * (e / T) ≤ 1 by nlinarith) (sq_nonneg (e / T))]
  rw [fanoBound, Real.sqrt_le_iff]
  grind

/-- A digit profile gives a projective comparison with the required support and approximation bounds. -/
theorem ShuktaAnalyticData.exists_projective_comparison_of_profile (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) (B : DigitBlock) :
    -ShuktaAnalysis.Cone.totalValuation P n a ≤ conePairing (w.specialFiberDigitFiltration P n a E) (B.negateInput (w.A.res P)) := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  rw [dif_pos hP, show B.negateInput (w.A.res P) = (w.core P).levelSliceRel (B.negateInput (w.core P).W') by
    rw [DigitBlock.negateInput, DigitBlock.negateInput, (w.core P).core_map_action, level_slice_support_complement (w.core P)],
    ((w.core P).core_map_preserves_pairing_norm _ _).1]
  simpa [Cone.assembleDigitBox] using Cone.neg_total_valuation_le_family_pairing (w.sys P hP) (σ := Unit) (A := fun _ => a)
    (F := fun ω _ => E ω) (fun _ => ha) (hE.comp (equal_fiber_sizes_of_equiv (Equiv.funUnique Unit _).symm)) B


attribute [instance] StepTruncationTransferData.neZero_stepH StepTruncationTransferData.neZero_coarseD StepTruncationTransferData.neZero_intermModulus StepTruncationTransferData.neZero_coarse_mul_h_sq

namespace ScalarCarryProb

open Classical in
private theorem prob_le_div_of_card {n : ℕ} [NeZero n] {E : DigitSampleSpace → ZMod n} (hE : IsLocallyUniform E) p {c : ℕ}
    (h : (Finset.univ.filter p).card ≤ c) : uniformEventProb (fun ω => p (E ω)) ≤ (c : ℝ) / n := by
  rw [DigitProbabilityLemmas.event_prob_of_locally_uniform hE p, SharedLabelAssignment.uniformEventProb, ZMod.card]
  gcongr

/-- Bounds the lower boundary probability of a uniform ZMod n variable by c / n. -/
theorem prob_val_lt_le_div {n : ℕ} [NeZero n] {E : DigitSampleSpace → ZMod n} (hE : IsLocallyUniform E) (c : ℕ) :
    uniformEventProb (fun ω => (E ω).val < c) ≤ (c : ℝ) / n :=
  prob_le_div_of_card hE (·.val < c) ((Finset.card_le_card_of_injOn ZMod.val (fun u hu => by simp_all)
    fun a _ b _ hab => ZMod.val_injective n hab).trans_eq (Finset.card_range c))

/-- Bounds the upper carry-overflow probability of a uniform ZMod n variable by c / n. -/
theorem prob_upper_wrap_le_div {n : ℕ} [NeZero n] {E : DigitSampleSpace → ZMod n} (hE : IsLocallyUniform E) (c : ℕ) :
    uniformEventProb (fun ω => n ≤ (E ω).val + c) ≤ (c : ℝ) / n :=
  prob_le_div_of_card hE (n ≤ ·.val + c) ((Finset.card_le_card_of_injOn ZMod.val (t := Finset.Ico (n - c) n)
    (fun u hu => by grind) fun a _ b _ hab => ZMod.val_injective n hab).trans (by simp
                                                                                  omega))


/-- Bounds the probability that a scalar high-low block carry shift disagrees with direct block addition by 1 / h. -/
theorem prob_scalar_carry_mismatch_le_inv {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] [NeZero (h * D)]
    {V₀ : DigitSampleSpace → ZMod (h ^ 2)} {lowerScaleLimitWitness : DigitSampleSpace → ZMod h} {L Y₀ : DigitSampleSpace → ZMod D} (hH : IsLocallyUniform lowerScaleLimitWitness) :
    uniformEventProb (fun ω => (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
             (((((((lowerScaleLimitWitness ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
               ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((lowerScaleLimitWitness ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2))) ≤ 1 / h := by
  refine (uniformEventProb_mono_of_imp fun ω hω => ?_).trans ((hH.2 0).trans_le (by simp))
  by_contra h0
  apply hω
  have h1 := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).1 h0)
  have h2 := (lowerScaleLimitWitness ω).val_lt
  have hy := (Y₀ ω).val_lt
  have hl := (L ω).val_lt
  have hle : (Y₀ ω).val ≤ (lowerScaleLimitWitness ω).val * D + (L ω).val := by nlinarith
  have h3 : (lowerScaleLimitWitness ω).val * D + D ≤ h * D := by nlinarith
  rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_add, ZMod.val_natCast,
    Nat.mod_eq_of_lt (h2.trans_le (Nat.le_self_pow two_ne_zero h)), ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', add_assoc,
    Nat.add_sub_cancel' hle, ← add_assoc, ← add_mul, Nat.add_mod, Nat.add_mod (_ * D), Nat.mul_comm D, Nat.mul_mod_mul_right,
    Nat.mul_mod_mul_right, Nat.mod_mod]

end ScalarCarryProb

end ShuktaAnalysis
end
end
end
@[expose] public section

open scoped BigOperators
namespace ShuktaAnalysis.LimitThresholdEstimates
open Shukta

open Real

variable {g : IsScaledIntegral}

private theorem sm : StrictMono fun s ↦ g.β * exp (s * g.η) :=
  fun a b h ↦ by beta_reduce; cases g; gcongr

private theorem limit_threshold_eq_on_grid_cell {L} (t : EquivariantLimitData g L) x :
    t.limitRankIntegrand x = t.rankProfile (⌈log (max x g.β / g.β) / g.η⌉₊ - 1) := by
  have c := g.base_scale_pos
  unfold EquivariantLimitData.limitRankIntegrand
  split_ifs with h
  · simp [h, c.ne']
  push_neg at h
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos (log_pos ((one_lt_div c).2 h)) g.log_step_pos))
  have e j : x ∈ g.encodedInput j ↔ j = i := by
    rw [IsScaledIntegral.encodedInput, Set.mem_Ioc, ← mul_div_cancel₀ x c.ne', ← exp_log (div_pos (c.trans h) c),
      ← div_mul_cancel₀ (log _) g.log_step_pos.ne', sm.lt_iff_lt, sm.le_iff_le, ← Nat.lt_ceil, ← Nat.cast_add_one, ← Nat.ceil_le]
    omega
  simp +contextual [Set.indicator, e, t.zero, h.le, hi]

theorem limit_threshold_antitone {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) : Antitone t.limitRankIntegrand := by
  intro a b h
  simp [limit_threshold_eq_on_grid_cell]
  exact t.anti (by cases g; gcongr)

theorem limit_threshold_nonneg_and_le_rank {g : IsScaledIntegral} {L} (t : EquivariantLimitData g L) μ :
    0 ≤ t.limitRankIntegrand μ ∧ t.limitRankIntegrand μ ≤ t.n := by
  simp [limit_threshold_eq_on_grid_cell]; exact t.anti bot_le

open Real in
theorem limit_threshold_eq_zero_above_grid {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {tileEnd : ℕ} (htA : tileEnd < g.K)
    (h0 : ∀ i, tileEnd ≤ i → t.rankProfile i = 0) {μ} (hμ : g.β * exp (g.K * g.η) ≤ μ) : t.limitRankIntegrand μ = 0 := by
  rw [limit_threshold_eq_on_grid_cell, h0, Nat.cast_zero]
  have c := g.base_scale_pos
  apply Nat.le_sub_one_of_lt
  rw [Nat.lt_ceil, lt_div_iff₀ g.log_step_pos, lt_log_iff_exp_lt (by positivity), lt_div_iff₀' c]
  exact lt_max_of_lt_left ((sm (by exact_mod_cast htA)).trans_le hμ)

open Finset Real in
/-- On a finite prime interval, both the logarithmic sum and the logarithmic reciprocal sum have explicit upper bounds. -/
theorem sum_log_prime_interval_bounds N {Z} (integerNodeProjectiveConv : 1 ≤ Z) :
    ∑ P ∈ (Icc N ⌊Z⌋₊).subtype Nat.Prime, log ((P : ℕ) : ℝ) ≤ 2 * Z ∧
      ∑ P ∈ (Icc N ⌊Z⌋₊).subtype Nat.Prime, log ((P : ℕ) : ℝ) / ((P : ℕ) : ℝ) ≤
        2 * log Z + 2 := by
  refine ⟨le_trans ?_ (sum_log_prime_le_twice_cutoff (by linarith)), le_trans ?_ (sum_log_prime_div_le_two_log_add_two integerNodeProjectiveConv)⟩ <;>
    rw [← sum_subtype_eq_sum_filter] <;> exact sum_mono_set_of_nonneg (fun p ↦ by positivity) fun p ↦ by simp [p.2.pos]

end ShuktaAnalysis.LimitThresholdEstimates
end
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
    uniformEventProb (fun o ↦ E o ≠ E' o) ≤ τ + τ' :=
  (measureReal_mono (s₂ := {o | E o ≠ w.readIndexedCoordinate P n (V o)} ∪ {o | E' o ≠ w.readIndexedCoordinate P n (V o)}) (by grind)).trans
    ((measureReal_union_le _ _).trans (add_le_add h.2 h'.2))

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
    (hL : UniformDegreeEstimates h fieldConstant m0) (τ : L ≃ₐ[ℚ] L) : HasIntegralBasisBounds (h.binaryFormBasisPolynomial τ) fieldConstant :=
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
  classical
  have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound β
  have hc := lt_of_lt_of_le one_pos hb.one_le
  have hr : 0 < w.idealNormRoot Y := window_shift_scale_pos
  have hH : ∀ φ : L →+* ℂ, w.idealNormRoot Y / w.fieldConstant ≤ ‖φ (T.H : L)‖ := fun φ ↦ by
    rw [div_le_iff₀ hc]
    linarith [(T.emb φ).1]
  have hH0 : (T.H : L) ≠ 0 := fun h0 ↦ by
    have h1 := hH (Classical.arbitrary (InfinitePlace L)).embedding
    rw [h0, map_zero, norm_zero] at h1
    linarith [div_pos hr hc]
  have hinv : house ((T.H : L)⁻¹) ≤ w.fieldConstant / w.idealNormRoot Y := by
    rw [house_le_iff_all_embedding_norms (div_nonneg hc.le hr.le)]
    intro φ
    rw [map_inv₀, norm_inv, inv_le_comm₀ (lt_of_lt_of_le (div_pos hr hc) (hH φ)) (div_pos hc hr), inv_div]
    simp_all
  have hdiff : house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤ w.fieldConstant ^ 2 * ((Y : ℝ) * N') := by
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
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun j (_ : j ∈ Finset.univ) ↦ hj j
    rw [Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_right hb.card_le (by positivity : (0 : ℝ) ≤ Y * N')]
  unfold ShuktaAnalyticData.TripleDivisorWitness.tripleDifferenceQuotient
  split_ifs with hUnitDiagVal
  · have hcoe : (((T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) : 𝓞 L) : L) =
        (T.H : L) * ((hUnitDiagVal.choose : 𝓞 L) : L) := (congrArg (fun x : 𝓞 L ↦ (x : L)) hUnitDiagVal.choose_spec).trans rfl
    have ht : ((hUnitDiagVal.choose : 𝓞 L) : L) =
        (T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) := by
      rw [← inv_mul_cancel_left₀ hH0 ((hUnitDiagVal.choose : 𝓞 L) : L), ← hcoe]
      congr 1
    rw [ht]
    refine (house_mul_le _ _).trans ?_
    rw [house_nat_mul]
    exact (mul_le_mul hinv (mul_le_mul T.divisor_multiplier_le_field_constant hdiff (house_nonneg _) hc.le)
      (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) (div_nonneg hc.le hr.le)).trans_eq (by field_simp)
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
  have key : ∀ (x : 𝓞 L) (K : ℝ), 0 ≤ K → house (x : L) ≤ K * w.idealNormRoot Y →
      (|(w.binaryFormBasisPolynomial β).repr (x * T.tripleDifferenceQuotient β N' o) j| : ℝ) ≤ w.fieldConstant ^ 5 * K * ((Y : ℝ) * N') := by
    intro x K hK hx
    refine (hb.basis_coeff_le_house_bound _ j).trans ?_
    have h1 : house ((x * T.tripleDifferenceQuotient β N' o : 𝓞 L) : L) ≤ (K * w.idealNormRoot Y) * (w.fieldConstant ^ 4 * ((Y : ℝ) * N') / w.idealNormRoot Y) :=
      (house_mul_le _ _).trans (mul_le_mul hx (house_integral_shift_quotient_le T β o) (house_nonneg _) (mul_nonneg hK hr.le))
    have h2 : (K * w.idealNormRoot Y) * (w.fieldConstant ^ 4 * ((Y : ℝ) * N') / w.idealNormRoot Y) = w.fieldConstant ^ 4 * K * ((Y : ℝ) * N') := by
      field_simp
    nlinarith
  have hu' : house (u : L) ≤ (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200) * w.idealNormRoot Y := by nlinarith
  have hFieldConstantPowFiveLeSeven : w.fieldConstant ^ 5 ≤ w.fieldConstant ^ 7 := by bound
  constructor
  · refine (key u _ (by positivity) hu').trans ?_
    have : w.fieldConstant ^ 5 * (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200) = 3 * w.fieldConstant ^ 7 * S⁻¹ ^ 200 := by ring
    rw [this]
    bound
  · have hsum : house ((u + T.u P : 𝓞 L) : L) ≤ (3 * w.fieldConstant ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) * w.idealNormRoot Y :=
      (house_add_le _ _).trans ((add_le_add hu' ((T.local_perturbation_house_le P hP).trans (mul_le_mul_of_nonneg_right hζ hr.le))).trans_eq (add_mul _ _ _).symm)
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
  classical
  have hS0 : 0 < S := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm := generic_unit_total_valuation_eq_one w
  have hR0 := hy.range.radius_nonneg_of_mass_one hm
  have hR0' := hz.range.radius_nonneg_of_mass_one hm
  have hB0 := (Ext.number_field_filtration_degree_nonneg (h := w.toExt) hy.fin).trans hy.ht
  have hB0' := (Ext.number_field_filtration_degree_nonneg (h := w.toExt) hz.fin).trans hz.ht
  have hc0 : 0 ≤ w.fieldConstant := le_trans (by norm_num) w.uniform_field_degree_estimates.hundred
  have hlS : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h40 : 0 < δ / 40 := by positivity
  obtain ⟨y', hy'f, my, by', dy, -, ly, uy⟩ := exists_grid_approx_below_rational w hy h40
  obtain ⟨z', hz'f, mz, bz', dz, -, -, -⟩ := exists_grid_approx_below_rational w hz h40
  generalize hρ : max R R' + 2 * (δ / 40) = ρ
  have hR1 := le_max_left R R'
  have hR2 := le_max_right R R'
  have hρ0 : δ / 40 ≤ ρ := by linarith
  have hρ1 : 0 < ρ := by linarith
  have hρ2 : ρ ≤ R + R' + 1 := by linarith [max_le_add_of_nonneg hR0 hR0']
  have hρ3 : ρ ≤ 2 * S := by linarith [max_le hR hR']
  have hlog : Real.log (2 * ρ / (δ / 40)) ≤ 3 * Real.log S :=
    (Real.log_le_log (div_pos (by linarith) h40) (show 2 * ρ / (δ / 40) ≤ S ^ 3 by
      rw [div_le_iff₀ h40]
      linarith [max_le hR hR', mul_le_mul_of_nonneg_left hSd (sq_nonneg S), mul_le_mul_of_nonneg_right hS hS0.le])).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog0 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ h40]; linarith)
  have base_point_adjusted_degree_eq (x : w.W.M.F) : w.localPointAdjustedFiltrationDegree (baseLocalPointFamily w) x = w.numberFieldFiltrationDegree x := by
    simp [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, baseLocalPointFamily]
  have hyr : HasBoundedSlopeRange y' (R + 2 * (δ / 40)) := my.2
  have hzr : HasBoundedSlopeRange z' (R' + 2 * (δ / 40)) := mz.2
  have key := fun s ↦ w.uniform_field_degree_estimates.box y' z' (δ / 40) ρ h40 hρ0 hy'f hz'f ⟨my.1, hyr.mono (by linarith)⟩
    ⟨mz.1, hzr.mono (by linarith)⟩ (baseLocalPointFamily w) s (by simp [baseLocalPointFamily])
  simp only [base_point_adjusted_degree_eq] at key
  have hcρ := mul_le_mul_of_nonneg_left (mul_le_mul hρ2 hlog hlog0 (by linarith)) hc0
  have fb := Ext.pairing_add_inner_le_pairing_box (h := w.toExt) hy'f hz'f
  have hF : dist (y' ⊞₂ z') (y ⊞₂ z) ≤ 4 * (δ / 40) := by linarith [dist_box_le_sum_dist y' z' y z]
  have hC := DigitFiltrations.centered_dist_le_dist hm (y' ⊞₂ z') (x := y ⊞₂ z) (by rw [ValuedFiltration.slope_moment_box_add, hy.mean, hz.mean, add_zero])
  obtain ⟨hsm1, hsm2⟩ := abs_le.1 (hC.2.trans hF)
  refine ⟨(y' ⊞₂ z').centerBySlopeMoment, ?_, by linarith [hC.1], fun a ↦ ?_, ?_⟩
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    refine (Ext.IsRat.centerBySlopeMoment (h := w.toExt) fb (hyr.box hzr)).mono (by linarith [hC.2.trans hF]) ?_
    linarith [mul_nonneg (mul_nonneg hc0 (by linarith : 0 ≤ R + R' + 1)) hlS]
  · have h1 := ValuedFiltration.filtration_box_mono (le_refl y') (const_neg_le_of_bounded_slope_range hzr)
    have h2 := ValuedFiltration.filtration_box_mono (le_refl y') (le_const_of_bounded_slope_range hzr)
    rw [ValuedFiltration.box_const_eq_translate_levels] at h1 h2
    have e1 := h1 (a + (y' ⊞₂ z').slopeMoment)
    have e2 := h2 (a + (y' ⊞₂ z').slopeMoment)
    have e3 := ly (a + (y' ⊞₂ z').slopeMoment + (R' + 2 * (δ / 40)))
    simp only [ValuedFiltration.centerBySlopeMoment, ValuedFiltration.step_translate_levels, sub_neg_eq_add] at e1 e2 e3 ⊢
    exact ⟨(y.anti (by linarith)).trans (e3.trans e1), e2.trans ((uy _).trans (y.anti (by linarith)))⟩
  have hcard : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast Fintype.card_pos_iff.2 w.b.index_nonempty
  have hd := fun (P : Nat.Primes) (hP : P ∈ w.CoordinateSubspace) ↦ grid_box_defect_bounds_dist_sq w (w.selectedPair P hP) hy'f hz'f hρ1
  set f : Nat.Primes → ℝ := fun P ↦ if hP : P ∈ w.CoordinateSubspace then w.gridBoxReductionDefect (w.selectedPair P hP) y' z' ρ else 0 with hf
  have hfP : ∀ P (hP : P ∈ w.CoordinateSubspace), f P = w.gridBoxReductionDefect (w.selectedPair P hP) y' z' ρ := by
    simp_all
  have hf0 : ∀ P, 0 ≤ f P := fun P ↦ by
    simp only [hf]
    split_ifs with hP
    exacts [(hd P hP).1, le_rfl]
  let s : Finset (LiftedFiltration L) := ω.S.attach.image fun P ↦ w.selectedPair P.1 (hω P.2)
  have hsum : ∑ P ∈ ω.S, f P * Real.log P ≤ (Fintype.card w.D : ℝ) * (B + B' + w.fieldConstant * ρ * Real.log (2 * ρ / (δ / 40))) := by
    have k := key s
    have := Ext.number_field_filtration_degree_nonneg (h := w.toExt) fb
    calc ∑ P ∈ ω.S, f P * Real.log P = ∑ P ∈ ω.S.attach, f P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P ↦ f P * Real.log P)).symm
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.normalizedPrimeLogWeight q * w.gridBoxReductionDefect q y' z' ρ := by
          rw [Finset.sum_image fun a _ b _ hab ↦ Subtype.ext (congrArg (fun q : LiftedFiltration L ↦ q.1.P) hab), Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [hfP P.1 (hω P.2)]
          have hw : w.normalizedPrimeLogWeight (w.selectedPair P.1 (hω P.2)) = Real.log ((P.1 : ℕ) : ℝ) / Fintype.card w.D := rfl
          grind
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hcard.le
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (ω.exceptional_weight_le_of_log_sum f hf0 (by positivity : 0 < δ ^ 2 / (32 * ρ)) hsum)
    (exception_weight_ratio_le_tolerance hS hδ hρ1 hρ3 hB0 hB0' hB hB' hlog0 hlog hc0 hc hcard.le
      (w.uniform_field_degree_estimates.generated_integral_le_generic_pairing.trans hc) hΛ) fun P hPS hP ↦ ?_
  have hP' : f P < δ ^ 2 / (32 * ρ) := hP
  rw [hfP P (hω hPS)] at hP'
  obtain ⟨-, hb1, hb2⟩ := hd P (hω hPS)
  have hfK : 8 * ρ * w.gridBoxReductionDefect (w.selectedPair P (hω hPS)) y' z' ρ < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by grind
    linarith
  simp only [RationalFiltrationReduction.reduced_subspace_hom_eq_reduce w (hω hPS)]
  set r := w.reduceFiltration (w.selectedPair P (hω hPS))
  have hL : ∀ a b, dist (r a) (r b) ≤ dist a b :=
    NumberFieldLocalShuktaData.reduceFiltration_inner_eq (h := w.toNumberFieldLocalShuktaData) (p := w.selectedPair P (hω hPS))
  constructor
  · have := (abs_lt_of_sq_lt_sq' (show dist (r (y' ⊞₂ z')) (r y' ⊞₂ r z') ^ 2 < (δ / 2) ^ 2 by linarith) (by positivity)).2
    show dist (r (y' ⊞₂ z').centerBySlopeMoment) (r y ⊞₂ r z) ≤ δ
    linarith [hC.1, hL (y' ⊞₂ z').centerBySlopeMoment (y' ⊞₂ z'), hL y' y, hL z' z, dist_box_le_sum_dist (r y') (r z') (r y) (r z),
      dist_triangle4 (r (y' ⊞₂ z').centerBySlopeMoment) (r (y' ⊞₂ z')) (r y' ⊞₂ r z') (r y ⊞₂ r z),
      dist_triangle (y' ⊞₂ z').centerBySlopeMoment (y ⊞₂ z) (y' ⊞₂ z'), dist_comm (y ⊞₂ z) (y' ⊞₂ z')]
  · have := (abs_lt_of_sq_lt_sq' (show dist y' z' ^ 2 < (dist (r y') (r z') + δ / 2) ^ 2 by
      linarith [mul_nonneg (dist_nonneg (x := r y') (y := r z')) hδ0.le]) (by positivity)).2
    show dist y z ≤ dist (r y) (r z) + δ
    linarith [hL y' y, hL z' z, dist_triangle4 y y' z' z, dist_triangle4 (r y') (r y) (r z) (r z'), dist_comm y y', dist_comm z' z,
      dist_comm (r z) (r z')]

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
    (hδ : 1 / S / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → w.W.M.F} {R B : σ → ℝ} (hTermwiseComparison : T ≤ S ^ 2)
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
    intro hlen hlδ hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen hlδ hsum ⊢
    push_cast at hlen hlδ ⊢
    obtain ⟨hua, hRa, hBa⟩ := hl a (List.mem_cons_self ..)
    have := hua.range.radius_nonneg_of_mass_one w.W.mass
    have hl' := fun i hi ↦ hl i (List.mem_cons_of_mem a hi)
    have hlen' : (l.length : ℝ) ≤ S := by linarith
    obtain ⟨v, hv, hd, hm⟩ := ih hlen' (by nlinarith) hl' (by linarith)
    have := List.sum_nonneg fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.radius_nonneg_of_mass_one w.W.mass
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx ↦ by
        aesop
      simp_all
    obtain ⟨h7, hT7, hB7⟩ := iterated_box_budget_le_scale_seven hS hc0 hc (by linarith) hTermwiseComparison (Nat.cast_nonneg _) hlen' hBs
    have := hv.range.radius_nonneg_of_mass_one w.W.mass
    obtain ⟨v', hv', hd', hm'⟩ := exists_rational_box_approx w ω hω (S := S ^ 7) (by linarith) (by linarith)
      ((one_div_le_one_div_of_le (by positivity) (by linarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 2 ≤ 7)] : S * S ≤ S ^ 7)).trans
        (by rwa [← div_div])) hδ₁ (by linarith) (by nlinarith) (by linarith) hB7 (by linarith) hua hv
    have H : ∀ {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (x y z t : X), dist x (y ⊞₂ z) ≤ δ →
        dist z t ≤ l.length * δ → dist x (y ⊞₂ t) ≤ (l.length + 1) * δ := fun x y z t h h' ↦ by
      linarith [dist_triangle x (y ⊞₂ z) (y ⊞₂ t), dist_box_le_sum_dist y z y t, dist_self y]
    refine ⟨v', hv'.mono (by linarith) ?_, H _ _ _ _ hd' hd, PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω
      (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hm hm') (by linarith) fun P _ hP ↦ H _ _ _ _ hP.2.1 hP.1⟩
    rw [Real.log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (show R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 by linarith)
      (mul_nonneg hc0 (Real.log_nonneg (by linarith : (1 : ℝ) ≤ S)))]

/-- A finite box sum admits a rational approximation with explicit degree cost and the same distance tolerance globally and at most weighted primes. -/
theorem exists_rational_finset_box_approx (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → w.W.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, w.IsRat (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 200 * w.fieldConstant * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist y (finsetBoxFold s u) ≤ δ ∧ ω.HasSmallExceptionalPrimeWeight δ fun P ↦ dist (w.reducedSubspaceHom P y) (finsetBoxFold s fun i ↦ w.reducedSubspaceHom P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
  have hk1 : (1 : ℝ) ≤ max (s.card : ℝ) 1 := le_max_right _ _
  have hck : (s.card : ℝ) * (δ / max (s.card : ℝ) 1) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [le_max_left (s.card : ℝ) 1]
  obtain ⟨v, hv, hd, hm⟩ := exists_rational_list_box_approx w ω hω (u := u) (R := R) (B := B) (δ := δ / max (s.card : ℝ) 1) hS hc
    (div_le_div₀ total_error_nonneg.le hδ (by linarith) (max_le hs (by linarith))) ((div_le_self total_error_nonneg.le hk1).trans hδ₁)
    ((Finset.sum_le_card_nsmul s R S hR).trans (by rw [nsmul_eq_mul]; nlinarith)) hΛ s.toList (by simpa using hs) (by simpa using hck.trans hδ₁)
    (fun i hi ↦ by rw [Finset.mem_toList] at hi; exact ⟨hu i hi, hR i hi, hB i hi⟩) (by rw [Finset.sum_map_toList])
  rw [Finset.length_toList, Finset.sum_map_toList, Finset.sum_map_toList] at hv
  rw [Finset.length_toList] at hd hm
  refine ⟨v, hv.mono (by linarith) ?_, hd.trans hck, PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hm hck fun P _ h ↦ h.trans hck⟩
  have := mul_nonneg (mul_nonneg (field_degree_constant_nonneg w) (Nat.cast_nonneg s.card)) (Real.log_nonneg (by linarith : (1 : ℝ) ≤ S))
  linarith [mul_nonneg (Finset.sum_nonneg fun i hi ↦ (hu i hi).range.radius_nonneg_of_mass_one w.W.mass) this]

/-- A finite box average admits a rational approximation with a common slope bound and simultaneous control at almost all weighted primes. -/
theorem exists_rational_iterated_box_average (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℝ} (hu : ∀ i < N, w.IsRat (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (R + δ) (B + 200 * w.fieldConstant * N * (R + 1) * Real.log S) ∧ dist y (DigitFiltrations.averageBoxPrefix u N) ≤ δ ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P ↦ dist (w.reducedSubspaceHom P y) (DigitFiltrations.averageBoxPrefix (fun i ↦ w.reducedSubspaceHom P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
  have hc0 := field_degree_constant_nonneg w
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have := (hu 0 hN₀).range.radius_nonneg_of_mass_one w.W.mass
  have hNδ : (N : ℝ) * (δ / N) = δ := by field_simp
  have e : ∀ {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (v : ℕ → X) n,
      ((List.range n).reverse.map v).foldr (· ⊞₂ ·) 0 = DigitFiltrations.iteratedBoxSum v n := fun v n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [DigitFiltrations.iteratedBoxSum, cone_box_comm, ← ih, List.range_succ, List.reverse_append]; rfl
  obtain ⟨v, hv, hd, hm⟩ := exists_rational_list_box_approx w ω hω (u := u) (R := fun _ ↦ R) (B := fun _ ↦ B) (T := N * R) hS hc
    (div_le_div₀ total_error_nonneg.le hδ hN0 hN) ((div_le_self total_error_nonneg.le hN1).trans hδ₁) (by nlinarith) hΛ (List.range N).reverse (by simpa using hN)
    (by simpa [hNδ] using hδ₁) (fun i hi ↦ ⟨hu i (by simpa using hi), hR, hB⟩) (by simp)
  simp only [List.map_const', List.sum_replicate, List.length_reverse, List.length_range, nsmul_eq_mul, hNδ, e] at hv hd hm
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc'
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc', NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  refine ⟨c • v, (hv.smul c).mono ?_ ?_, ?_, PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hm le_rfl fun P _ hP ↦ ?_⟩
  · rw [hcR, mul_add, inv_mul_cancel_left₀ hN0.ne']
    linarith [div_le_self total_error_nonneg.le hN1, div_eq_inv_mul δ N]
  · rw [hcR, ← mul_add, inv_mul_cancel_left₀ hN0.ne']
    linarith [mul_le_mul_of_nonneg_left (show 70 * ((N : ℝ) * R + 2) ≤ 200 * N * (R + 1) by nlinarith)
      (mul_nonneg hc0 (Real.log_nonneg (by linarith) : 0 ≤ Real.log S))]
  · show dist (c • v) (c • DigitFiltrations.iteratedBoxSum u N) ≤ δ
    rw [dist_scale_cone_points]
    exact (mul_le_of_le_one_left dist_nonneg hc1).trans hd
  · show dist (w.reducedSubspaceHom P (c • v)) (c • DigitFiltrations.iteratedBoxSum (fun i ↦ w.reducedSubspaceHom P (u i)) N) ≤ δ
    rw [reduced_subspace_hom_smul_eq, dist_scale_cone_points]
    exact (mul_le_of_le_one_left dist_nonneg hc1).trans hP

private theorem exceptional_weight_le_of_weighted_sum (ω : PrimeWeightDistribution) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.HasSmallExceptionalPrimeWeight (M / t) fun P ↦ f P ≤ t := by
  unfold PrimeWeightDistribution.HasSmallExceptionalPrimeWeight
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (le_trans (Finset.sum_le_sum fun P hP ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ ↦ mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (Finset.mem_filter.1 hP).2)) (ω.nonneg P)

private theorem reduce_partial_orbit_average (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) {S : Subgroup DigitRenamingGroup} {N : ℕ}
    (θ : Fin N → S) v i :
    w.reducedSubspaceHom P (Lift.extendSampledOrbit θ v i) = Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v) i := by
  rw [RationalFiltrationReduction.reduced_subspace_hom_eq_reduce w hP, RationalFiltrationReduction.reduced_subspace_hom_eq_reduce w hP]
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
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (Lift.expected_sq_dist_orbit_mean_le _ (by
        rw [RationalFiltrationReduction.reduced_subspace_hom_eq_reduce w (hω hP)]
        exact (NumberFieldLocalShuktaData.reduceFiltration_mean_eq w.toNumberFieldLocalShuktaData _ v).2.trans_le hDigitRoundTripOrBound) hN₀) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.prime_weights_sum_one, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ ↦ mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hS2 : 100 ≤ S ^ 2 := by nlinarith
  have hOneLeToleranceMulScale : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hu : ∀ i < N, w.IsRat (Lift.extendSampledOrbit θ v i) R B := fun i hi ↦ by
    unfold Lift.extendSampledOrbit
    rw [dif_pos hi, FilteredSubspaceSystem.smul_eq_act_on_filtration]
    exact statusFlagWeight.actOnFiltration _
  obtain ⟨y, hy, hApproximationIdentity, hApproximationLocalOrCentered⟩ := exists_rational_iterated_box_average w ω hω (δ := δ / 4) hS2 (by nlinarith)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith) (by linarith) hN₀ (by nlinarith) hu (by nlinarith) (by nlinarith) (by linarith)
  have log_node_abs_le_sq : Real.log (S ^ 2) = 2 * Real.log S := by simp
  have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt hPositiveNormOrScale.le]; ring
  have hVarianceOrAssemblyBound : 0 ≤ R ^ 2 / N := by positivity
  have h₁ : dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ v) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) v) ≤ 2 * R / Real.sqrt N :=
    key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by linarith)
  refine ⟨y, hy.mono (by linarith) (le_of_eq (by grind)), ?_, ?_⟩
  · linarith [dist_triangle4 y (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ v) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) v) (projFixedOverVariable Z v)]
  set t : ℝ := 2 * (R ^ 2 / N) / σ + δ ^ 2 / 16 with hScaleDependentThresholdDef
  have hScaledVarianceThresholdNonneg : 0 ≤ 2 * (R ^ 2 / N) / σ := by positivity
  have ht : 0 < t := by positivity
  have hApproachLimitCondition : 2 * (R ^ 2 / N) / t ≤ σ := by
    rw [div_le_iff₀ ht, hScaleDependentThresholdDef, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
    bound
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hApproximationLocalOrCentered
    (exceptional_weight_le_of_weighted_sum ω (f := fun P ↦ f P θ) (fun P ↦ sq_nonneg _) ht hfP)) (by linarith) fun P hP hQ x ↦ ?_
  obtain ⟨h₂, h₃⟩ := hQ
  rw [funext fun i ↦ reduce_partial_orbit_average w (hω hP) θ v i] at h₂
  have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := by positivity
  have h₄ : dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v)) N) (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) (w.reducedSubspaceHom P v)) ≤
      2 * R / Real.sqrt (N * σ) + δ / 4 := by
    refine key _ _ dist_nonneg (by positivity) ?_
    have h₅ : f P θ ≤ t := h₃
    have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
    nlinarith [mul_nonneg hx0 hε.le]
  rw [level_slice_partition_projection (w.core P) integerNodeProjectiveConv x]
  have hl : dist (projFixedOverVariable Z (w.reducedSubspaceHom P v)) (projFixedOverVariable Z ((w.core P).levelSliceRel x)) ≤ dist (w.reducedSubspaceHom P v) ((w.core P).levelSliceRel x) := by
    have := (CompleteCAT0Space.lipschitzWith_proj_closed_convex ((fixed_over_variable_is_closed_cone Z).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone Z).2)).dist_le_mul (w.reducedSubspaceHom P v) ((w.core P).levelSliceRel x)
    simpa
  linarith [hIP P hP, dist_triangle4 (w.reducedSubspaceHom P y) (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (w.reducedSubspaceHom P v)) N)
    (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) (w.reducedSubspaceHom P v)) (projFixedOverVariable Z (w.reducedSubspaceHom P v)),
    dist_triangle (w.reducedSubspaceHom P y) (projFixedOverVariable Z (w.reducedSubspaceHom P v)) (projFixedOverVariable Z ((w.core P).levelSliceRel x))]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
end
