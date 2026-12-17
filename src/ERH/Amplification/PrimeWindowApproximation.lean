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
  refine ⟨fun m ↦ ?_, ⟨B, fun m μ ↦ ?_⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩ <;> unfold singleLevelDigitProfile <;> split_ifs <;>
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

theorem partition_norm_bound_of_entropy {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) : IsLocallyUniform fun o (_ : Unit) ↦ E o :=
  locally_uniform_comp_equiv h (Equiv.funUnique Unit Γ).symm

open Equiv in
theorem uniform_sum_elim_unit_pair {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform fun o (α : Unit ⊕ Unit) ↦ Sum.elim (fun _ ↦ E) (fun _ ↦ E') α o := by
  convert (locally_uniform_comp_equiv h (((funUnique Unit Γ).symm.prodCongr (funUnique Unit Γ).symm).trans
      (sumArrowEquivProdArrow Unit Unit Γ).symm)) using 1
  aesop

end

namespace ThreeNodeBump
theorem admissible_prime_weight_family {ω : PrimeWeightDistribution} {S r : ℝ} (hS : 1 ≤ S) (hrS : r ≤ S)
    (log_node_abs_le_sq : ∀ P ∈ ω.S, Real.log P ≤ S) {γ : Nat.Primes → ℝ → ℝ≥0}
    (hγ : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ r) :
    HasBoundedPrimeDigitProfiles ω S 1 fun P (_ : Unit) ↦ singleLevelDigitProfile (γ P) := by
  refine ⟨fun P hP ↦ ⟨fun _ ↦ is_bounded_decreasing_single_level (hγ P hP).1 ⟨r.toNNReal, fun μ ↦ NNReal.le_toNNReal_of_coe_le ((hγ P hP).2 μ)⟩, fun _ m μ ↦ ?_⟩, by simp_all, fun P hP ↦ by simp_all⟩
  cases m <;> simp [singleLevelDigitProfile] <;> grind

end ThreeNodeBump

namespace ShiftedLatticeFiltration

/-- Specifies a measurable profile bounded by min(1, x) and supported on [1/l, 2]. -/
def IsNormalizedBumpProfile (l : ℝ) (e : ℝ → ℝ≥0) : Prop :=
  Measurable e ∧ (∀ x, e x ≤ 1) ∧ (∀ x, 0 ≤ x → (e x : ℝ) ≤ x) ∧ ∀ x, e x ≠ 0 → x ∈ Set.Icc (1 / l) 2

theorem IsNormalizedBumpProfile.dampedDigitWeight {l : ℝ} {e : ℝ → ℝ≥0} (h : IsNormalizedBumpProfile l e) (k : ℕ) : IsNormalizedBumpProfile l (dampedDigitWeight k e) := by
  obtain ⟨hm, h1, hx, hs⟩ := h
  refine ⟨measurable_trimmed_weight k hm, fun x ↦ (trimmed_weight_le k e x).trans (h1 x),
    fun x hx0 ↦ (NNReal.coe_le_coe.mpr (trimmed_weight_le k e x)).trans (hx x hx0), fun x h' ↦ hs x fun h0 ↦ h' (trimmed_weight_eq_zero_of_eq_zero h0)⟩

theorem IsNormalizedBumpProfile.iterate {l : ℝ} {e : ℝ → ℝ≥0} (h : IsNormalizedBumpProfile l e) (k n : ℕ) :
    IsNormalizedBumpProfile l ((ShuktaAnalysis.dampedDigitWeight k)^[n] e) :=
  Function.Iterate.rec (IsNormalizedBumpProfile l) h (fun _ h ↦ h.dampedDigitWeight k) n

/-- Computes the scaled L1 mass l * integral e(x) dx of a normalized profile. -/
def scaledProfileMass (l : ℝ) (e : ℝ → ℝ≥0) : ℝ := l * ∫ x, (e x : ℝ)

theorem scaled_profile_mass_nonneg {l : ℝ} (hl : 0 ≤ l) (e : ℝ → ℝ≥0) : 0 ≤ scaledProfileMass l e :=
  mul_nonneg hl (integral_nonneg fun x ↦ (e x).2)

private theorem integral_le_support_width {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (hs : ∀ x, f x ≠ 0 → x ∈ Set.Icc 0 b) :
    ∫ x, f x ≤ b := by
  calc _ ≤ ∫ x, (Set.Icc 0 b).indicator (fun _ ↦ (1 : ℝ)) x :=
          integral_mono_of_nonneg (.of_forall fun x ↦ (hf x).1)
            ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
            (.of_forall fun x ↦ by simp [Set.indicator]; grind)
       _ = b := by simp [hb]
open Set in
theorem scaled_profile_mass_le_two_mul {l : ℝ} (hl : 0 < l) {e : ℝ → ℝ≥0} (he : IsNormalizedBumpProfile l e) : scaledProfileMass l e ≤ 2 * l := by
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (integral_le_support_width (by norm_num)
    (fun x ↦ ⟨(e x).2, by exact_mod_cast he.2.1 x⟩) ?_) hl.le
  intro x hx
  obtain ⟨l, r⟩ := he.2.2.2 x (by simpa using hx)
  exact ⟨le_trans (by positivity) l, r⟩


theorem admissible_rescaled_profile_family {ω : PrimeWeightDistribution} {S l : ℝ} (hS : 1 ≤ S) (hDigitLogNonneg : ∀ P ∈ ω.S, Real.log P ≤ S) {e : ℝ → ℝ≥0}
    (he : IsNormalizedBumpProfile l e) :
    HasBoundedPrimeDigitProfiles ω S 1 (fun _ (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ e (μ / l)) :=
  ThreeNodeBump.admissible_prime_weight_family (γ := fun _ μ ↦ e (μ / l)) hS hS hDigitLogNonneg fun _ _ ↦
    ⟨he.1.comp (measurable_id.div_const l), fun _ ↦ by exact_mod_cast he.2.1 _⟩


end ShiftedLatticeFiltration

/-- Returns the number of bootstrap trimming iterations ceil(4 * L). -/
def bootstrapIterCount (L : ℝ) : ℕ := ⌈4 * L⌉₊

/-- Returns the trimming arity 20 * ceil(4 * L) used in the modulus bootstrap. -/
def bootstrapTrimArity (L : ℝ) : ℕ := 20 * bootstrapIterCount L

/-- Applies the digit-weight trimming operator ceil(4 * L) times to an initial profile. -/
def iteratedTrimProfile (L : ℝ) (e₀ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (dampedDigitWeight (bootstrapTrimArity L))^[bootstrapIterCount L] e₀

theorem single_level_profile_sub_const (g : ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun i μ ↦ singleLevelDigitProfile g i μ - θ) = singleLevelDigitProfile fun μ ↦ g μ - θ := by
  funext i μ
  cases i <;> simp [singleLevelDigitProfile]

theorem smul_single_level_profile (c : ℝ≥0) (g : ℝ → ℝ≥0) : c • singleLevelDigitProfile g = singleLevelDigitProfile (c • g) := by
  funext i μ
  cases i <;> simp [singleLevelDigitProfile]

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
      (Pairwise fun v v' : Fin 3 ↦ negShearIntMatrix (standardTripleLabels v) 0 0 * negShearIntMatrix (standardTripleLabels v') 0 1 -
        negShearIntMatrix (standardTripleLabels v) 0 1 * negShearIntMatrix (standardTripleLabels v') 0 0 ≠ 0) ∧
      (∀ v : Fin 3, intMatrixMaxAbs (negShearIntMatrix (standardTripleLabels v)) ≤ 6) ∧ IsCoprime ((6, 1) : ℤ × ℤ).1 ((6, 1) : ℤ × ℤ).2 ∧
      (∀ v : Fin 3, negShearIntMatrix (standardTripleLabels v) 0 0 * ((6, 1) : ℤ × ℤ).1 + negShearIntMatrix (standardTripleLabels v) 0 1 * ((6, 1) : ℤ × ℤ).2 ≠ 0) ∧
      ht ((6, 1) : ℤ × ℤ) ≤ Real.log ((6 : ℕ) : ℝ) := by
  unfold Pairwise
  exact ⟨by decide, by decide, by decide, by norm_num, by decide, by aesop⟩

theorem uniform_add_const_mul {R : Type} [CommRing R] [Fintype R] {A B : DigitSampleSpace → R} (h : IsLocallyUniform (commonRefinement A B))
    (c : R) : IsLocallyUniform fun ω ↦ A ω + c * B ω := by
  let e : R × R ≃ R × R := ⟨fun x ↦ (x.1 + c * x.2, x.2), fun x ↦ (x.1 - c * x.2, x.2), fun x ↦ by simp, fun x ↦ by simp⟩
  have h2 := h.comp (equal_fiber_sizes_of_equiv e)
  exact IsLocallyUniform.joint_uniform_fst (E' := B) (by simpa)

open Classical InvariantSplitWitness in
theorem projective_conv_three_nodes_eq {A : ArithmeticShukta} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (primeFieldAlgClosure P) → (A.res P).M.F)
    (hz : ∀ v, z ((((standardTripleLabels v : ℕ) : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = y v) :
    projectiveConv (P : ℕ) (Finset.univ.image fun v : Fin 3 ↦ ((((standardTripleLabels v : ℕ) : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))) z
        (((6 : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) =
      integerNodeProjectiveConv (P : ℕ) (fun i ↦ ((standardTripleLabels i : ℕ) : ℤ)) y 6 := by
  rw [node_conv_eq_fourier_kernel (w := fun x ↦ z (primePointEmbedding (P : ℕ) x)) (fun i ↦ by bound) 6,
    ← DigitFiltrationSynthesis.ProjectiveFiberConvolution.projective_conv_prime_embed_eq_real, prime_point_embedding_int_node]
  congr 1
  ext x
  simp [standardTriple, prime_point_embedding_int_node]

end ThreeNodeBump

namespace ThreeNodeBudget


open Real in
theorem sqrt_log_degree_radius_le {S L : ℝ} (hL : 2 ≤ L) (hS : 1 ≤ S) (hLogScaleComparison : log S ≤ L) :
    0 ≤ 20 * √L * √(1 + log (√L * S)) + 2 ∧ 20 * √L * √(1 + log (√L * S)) + 2 ≤ 41 * L := by
  have h0 : 0 < L := by linarith
  have hp := sqrt_pos.2 h0
  have hl : log √L ≤ L := (log_le_sub_one_of_pos hp).trans (by nlinarith [sq_sqrt h0.le])
  have key : √L * √(1 + log (√L * S)) ≤ 2 * L := by
    rw [← sqrt_mul h0.le, sqrt_le_iff, log_mul hp.ne' (by linarith)]
    exact ⟨by linarith, by nlinarith⟩
  bound

open Real in
/-- Bounds the rescaled three-node degree budget by l * L^(c0 + 40). -/
theorem rescaled_three_node_budget_le {L l R : ℝ} {c₀ : ℕ} (hL : 2 ≤ L) (hl : 2 ≤ l) (hLogLLeL : log l ≤ L)
    (hZeroCondition : 0 ≤ R) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * L ^ c₀) +
      4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * L ^ (c₀ + 40) := by
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := by linarith
  rw [coe_toNNReal _ (inv_nonneg.mpr hl0.le), inv_mul_le_iff₀ hl0]
  simp 
  have hlog : log (2 * 6 * (3 * (l * R + 3))) ≤ 800 * L := by
    grw [show 2 * 6 * (3 * (l * R + 3)) ≤ 1512 * l * L by nlinarith,
      log_mul (by positivity) hL0.ne', log_mul (by norm_num) hl0.ne']
    linarith [log_le_sub_one_of_pos hL0, log_le_sub_one_of_pos (show (0 : ℝ) < 1512 by norm_num)]
  grw [hlog, show 3 * (l * R + 3) ≤ 126 * (l * L) by nlinarith]
  have hM : 1 ≤ L ^ c₀ := by bound
  have h3 : 1 ≤ L ^ 3 := by bound
  have key : 3 * L ^ c₀ + 50803200000 * L ^ 3 ≤ L ^ c₀ * L ^ 37 * L ^ 3 := by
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
attribute [-instance] PrimeLocalFiltrationGeometry.instFactPrimeOfNatPrimes
end

/-- Interleaves two copies of Fin (2^r) into Fin (2^(r+1)) as even and odd indices. -/
def finPowTwoInterleaveEquiv (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun β ↦ ⟨2 * β, by have := β.2; rw [pow_succ]; omega⟩)
      (fun β ↦ ⟨2 * β + 1, by have := β.2; rw [pow_succ]; omega⟩))
    (by
      constructor
      · rintro (x | x) (y | y) hxy <;> simp [Fin.ext_iff] at hxy
        · exact congrArg Sum.inl (Fin.ext hxy)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext hxy)
      · intro k
        have hk := lt_of_lt_of_eq k.2 (pow_succ 2 r)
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
    HasBoundedPrimeDigitProfiles ω S n fun P ↦ Sum.elim (fun α i μ ↦ min (a P α i μ) θ) (fun α i μ ↦ a P α i μ - θ) := by
  refine ⟨fun P hP ↦ ?_, by simpa [two_mul] using hσ, ha.2.2⟩
  obtain ⟨h, b⟩ := ha.1 P hP
  refine ⟨fun α ↦ ?_, fun α m μ ↦ ?_⟩ <;> cases α
  · exact (h _).min_threshold θ
  · exact (h _).sub_threshold θ
  · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans (b _ m μ)
  exact (NNReal.coe_le_coe.2 tsub_le_self).trans (b _ m μ)

end Shapes


/-- Converts the asymmetric tent bump function into an NNReal-valued digit profile. -/
def nnrealTentBump (η : ℝ) : ℝ → ℝ≥0 := fun x ↦ (asymmetricTentBump η x).toNNReal

namespace TentKernelVerify

theorem asymmetric_tent_bump_le_half {η : ℝ} (hη : 0 < η) (x : ℝ) : asymmetricTentBump η x ≤ 1 / 2 := by
  unfold asymmetricTentBump
  rw [div_le_iff₀ hη, max_le_iff, min_le_iff]
  grind

theorem asymmetric_tent_bump_pos_mem_Ioo {η x : ℝ} (hη : 0 < η) (h : 0 < asymmetricTentBump η x) :
    x ∈ Set.Ioo (1 - η / 4) (1 + η / 2) := by
  rw [asymmetricTentBump, lt_div_iff₀ hη] at h
  grind

theorem coe_trimmed_weight_eq_max (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (dampedDigitWeight k f μ : ℝ) = max ((f μ : ℝ) - max μ 0 / k) ((f μ : ℝ) / 2) := by
  unfold dampedDigitWeight
  simp [NNReal.coe_max, NNReal.coe_sub_def, Real.coe_toNNReal']
  have h0 : (0 : ℝ) ≤ (f μ : ℝ) / 2 := by positivity
  grind

theorem iter_trimmed_weight_le (k n : ℕ) (f : ℝ → ℝ≥0) (x : ℝ) :
    (f x : ℝ) - n * (max x 0 / k) ≤ (dampedDigitWeight k)^[n] f x ∧
    ((dampedDigitWeight k)^[n] f x : ℝ) ≤ f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, (NNReal.coe_le_coe.2 (trimmed_weight_le ..)).trans ih.2⟩
    rw [coe_trimmed_weight_eq_max]
    grind
theorem iter_trimmed_weight_lipschitz (k n : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) :
    ∀ x y : ℝ, |((dampedDigitWeight k)^[n] f x : ℝ) - (dampedDigitWeight k)^[n] f y| ≤ (C + n * (1 / k)) * |x - y| := by
  induction n with
  | zero => simp_all
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply']
    rw [coe_trimmed_weight_eq_max, coe_trimmed_weight_eq_max, Nat.cast_succ,
      add_mul (n : ℝ), one_mul, ← add_assoc, add_mul]
    refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
    · rw [sub_sub_sub_comm]
      refine (abs_sub ..).trans (add_le_add (ih x y) ?_)
      rw [← sub_div, abs_div, Nat.abs_cast, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y 0) (by positivity)
    · rw [← sub_div, abs_div, abs_two]
      exact le_add_of_le_of_nonneg ((div_le_self (abs_nonneg _) (by norm_num)).trans (ih x y)) (by positivity)

theorem coe_nnreal_tent_bump {η : ℝ} (hη : 0 < η) (x : ℝ) : (nnrealTentBump η x : ℝ) = asymmetricTentBump η x :=
  Real.coe_toNNReal _ (by unfold asymmetricTentBump; positivity)

end TentKernelVerify

open TentKernelVerify

theorem measurable_nnreal_tent_bump (η : ℝ) : Measurable (nnrealTentBump η) := by unfold nnrealTentBump asymmetricTentBump; fun_prop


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
  obtain ⟨h1, h2⟩ := asymmetric_tent_bump_pos_mem_Ioo hη (Real.toNNReal_pos.1 (pos_of_ne_zero hx))
  rw [Set.mem_Icc, div_le_iff₀ (by linarith)]
  constructor <;> nlinarith

theorem measurable_iterated_trim_tent (η L : ℝ) : Measurable (iteratedTrimProfile L (nnrealTentBump η)) :=
  Function.Iterate.rec Measurable (measurable_nnreal_tent_bump η) (fun _ ↦ measurable_trimmed_weight _) _

/-- Proves that the iterated trimmed tent bump satisfies all tiled-window kernel axioms. -/
theorem is_tiled_kernel_iter_trim_tent {η L : ℝ} (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hL : 1 ≤ L) :
    IsTiledWindowKernel η fun x ↦ (iteratedTrimProfile L (nnrealTentBump η) x : ℝ) := by
  have hScaledWidthPowerLeLo : (bootstrapIterCount L : ℝ) * (1 / (bootstrapTrimArity L : ℝ)) = 1 / 20 := by
    have : (bootstrapIterCount L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    simp [bootstrapTrimArity, this]
  have hb := iter_trimmed_weight_le (bootstrapTrimArity L) (bootstrapIterCount L) (nnrealTentBump η)
  simp_rw [coe_nnreal_tent_bump hη] at hb
  refine ⟨fun x hx ↦ asymmetric_tent_bump_pos_mem_Ioo hη
    (((NNReal.coe_nonneg _).lt_of_ne (Ne.symm hx)).trans_le (hb x).2),
    fun _ ↦ NNReal.coe_nonneg _, fun x ↦ (hb x).2.trans (asymmetric_tent_bump_le_half hη x), ?_, ?_⟩
  · intro x y
    refine (iter_trimmed_weight_lipschitz (bootstrapTrimArity L) (bootstrapIterCount L)
      (f := nnrealTentBump η) (C := 2 / η) (by positivity) ?_ x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    intro u v
    rw [coe_nnreal_tent_bump hη, coe_nnreal_tent_bump hη, asymmetricTentBump, asymmetricTentBump,
      ← sub_div, abs_div, abs_of_pos hη, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη]
    grind
  · intro x hx
    refine le_trans ?_ (hb x).1
    have : 1 / 4 ≤ asymmetricTentBump η x := by
      rw [asymmetricTentBump, le_div_iff₀ hη]
      grind
    rw [← one_div_mul_eq_div _ (max x 0), ← mul_assoc, hScaledWidthPowerLeLo]
    grind

theorem IsScaledIntegral.beta_lt_of_mem_scaleBin (g : IsScaledIntegral) {i : ℕ} {μ : ℝ} (hi : μ ∈ g.encodedInput i) : g.β < μ := (le_mul_of_one_le_right g.base_scale_pos.le (Real.one_le_exp (by have := g.log_step_pos
                                                                                                                                                                                                  positivity))).trans_lt hi.1

theorem IsScaledIntegral.le_beta_mul_exp_of_mem_scaleBin (g : IsScaledIntegral) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.encodedInput i) :
    μ ≤ g.β * Real.exp (j * g.η) := by
  have := g.log_step_pos
  have := g.base_scale_pos
  exact hi.2.trans (by gcongr
                       exact_mod_cast hij)
end ShuktaAnalysis

namespace ShuktaAnalysis.SplitWindowArithmetic
open ShuktaAnalysis

theorem piecewise_value_apply_mem {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) (μ : ℝ) :
    tiledWindowProfile (fun x ↦ (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∈
      Set.Icc 0 1 := by
  unfold tiledWindowProfile
  split_ifs
  · exact discrete_window_mem_Icc (is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) hℓ) (by norm_num)
      (by norm_num) hh hh' j₁ j₂ _
  simp

theorem tiled_window_eq_zero_of_outside {ℓ h β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h) (hβ : 0 < β)
    (i j : ℤ) {μ : ℝ}
    (hne : tiledWindowProfile (fun x ↦ (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h β i j μ ≠ 0) :
    μ ∈ Set.Ico (β * Real.exp (((i : ℝ) - kernelSupportRadius (1 / 20) h) * h))
      (β * Real.exp (((j : ℝ) + kernelSupportRadius (1 / 20) h) * h)) := by
  unfold tiledWindowProfile at hne
  split at hne <;> rename_i hμ
  · have H := mt (TiledWindowSupport.tiled_window_eq_zero_of_outside
      (is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) hℓ) (by norm_num) (by norm_num) hh) hne
    push Not at H
    have := TiledWindowApprox.le_floor_log_div_iff hβ hh hμ
    simpa using And.intro ((this _).mp H.1) ((lt_iff_lt_of_le_iff_le (this _)).mp H.2)
  exact (hne rfl).elim

open Set in
theorem integral_tent_tiled_window_bounds {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀)
    (hh' : h₀ ≤ (1 / 20) ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) :
    0 ≤ ∫ μ, tiledWindowProfile (fun x ↦ (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∧
      ∫ μ, tiledWindowProfile (fun x ↦ (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ≤
        β * Real.exp (((j₂ : ℝ) + kernelSupportRadius (1 / 20) h₀) * h₀) := by
  have hm := piecewise_value_apply_mem (β := β) hℓ hh hh' j₁ j₂
  refine ⟨integral_nonneg fun μ ↦ (hm μ).1,
    ShiftedLatticeFiltration.integral_le_support_width (by positivity) hm fun μ hn ↦ ?_⟩
  obtain ⟨a, b⟩ := tiled_window_eq_zero_of_outside hℓ hh hβ j₁ j₂ hn
  exact ⟨le_trans (by positivity) a, b.le⟩

theorem is_bounded_decreasing_tent_window {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) :
    IsBoundedDecreasingDigitProfile 1 (singleLevelDigitProfile fun μ ↦ (tiledWindowProfile (fun x ↦ (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) ∧
      ∀ n μ, ((singleLevelDigitProfile (fun μ ↦ (tiledWindowProfile (fun x ↦ (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) n μ : ℝ≥0) : ℝ) ≤ 1 := by
  have hmem := piecewise_value_apply_mem (β := β) hℓ hh hh' j₁ j₂
  refine ⟨is_bounded_decreasing_single_level (TiledWindowSupport.measurable_tiled_window _ _ _ _ _ _).real_toNNReal
    ⟨1, fun μ ↦ Real.toNNReal_le_one.mpr (hmem μ).2⟩, fun n μ ↦ ?_⟩
  unfold singleLevelDigitProfile
  aesop

theorem split_single_level_eq_ramp_slice {h : ℕ} {φ : ℝ → ℝ} (h0 : ∀ μ, 0 ≤ φ μ) :
    (fun _ (α : Fin (2 ^ h)) (n : ℕ) (μ : ℝ) ↦
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * ((singleLevelDigitProfile (fun μ ↦ (φ μ).toNNReal) n μ : ℝ≥0) : ℝ) / 1 - α))) =
      fun (_ : Nat.Primes) (α : Fin (2 ^ h)) ↦ singleLevelDigitProfile fun μ ↦ (basePoint (2 ^ h) α (φ μ)).toNNReal := by
  funext P α n μ
  rcases n with _ | n
  · simp [singleLevelDigitProfile]
    apply NNReal.coe_injective
    simp only [basePoint, max_eq_left (h0 μ)]
    simp
  simp [singleLevelDigitProfile]

end ShuktaAnalysis.SplitWindowArithmetic

namespace ShuktaAnalysis.GridWindowSetup
open Shukta Shukta.DigitFiltrations MetricCone

def edgeLocalRealization (g : IsScaledIntegral) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

/-- Tiled smoothed window supported between scales m*wd and m^2*wd with step m^-40. -/
def gridMainWindow (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  tiledWindowProfile (fun x ↦ (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) ((m : ℝ) ^ 40)⁻¹
    (g.gridEndpoint L / 2) (edgeLocalRealization g L m (m * wd)) (edgeLocalRealization g L m ((m : ℝ) ^ 2 * wd))

theorem grid_main_window_eq_zero_of_nonpos (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    gridMainWindow g L m ℓ wd μ = 0 := by
  simp [gridMainWindow, tiledWindowProfile, not_lt.mpr hμ]

private theorem grid_step_le {m : ℕ} (hm : 2 ≤ (m : ℝ)) :
    ((m : ℝ) ^ 40)⁻¹ ≤ (1 / 20) ^ 2 / 100 := by
  grw [← hm]
  norm_num

theorem edge_index_bound {g : IsScaledIntegral} {L m : ℕ} {x : ℝ} (hm : 2 ≤ (m : ℝ)) (hx : 0 < x) :
    (g.gridEndpoint L ≤ x → 0 ≤ edgeLocalRealization g L m x) ∧
    g.gridEndpoint L / 2 * Real.exp (((edgeLocalRealization g L m x : ℝ) +
      kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 2 * x := by
  have hb := half_pos (PrimeWindowRegime.stepCutoff_pos g L)
  have hh : 0 < ((m : ℝ) ^ 40)⁻¹ := by positivity
  have H := TiledWindowApprox.le_floor_log_div_iff hb hh hx
  unfold edgeLocalRealization
  constructor
  · intro h
    rw [H]
    simp
    linarith
  rw [add_mul, Real.exp_add, ← mul_assoc, mul_comm 2]
  exact mul_le_mul ((H _).mp le_rfl)
    ((TiledWindowApprox.exp_le_ten_ninths_of_le
      ((mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity)) hh).le.trans
        (by rw [add_mul, div_mul_cancel₀ _ hh.ne']; linarith [grid_step_le hm]))).trans
      (by norm_num)) (by positivity) hx.le
open Real in
/-- Bounds the floor-log endpoint indices and upper support scale of the grid main window. -/
theorem grid_window_index_bounds {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    0 ≤ edgeLocalRealization g L m (m * wd) ∧ edgeLocalRealization g L m (m * wd) ≤ edgeLocalRealization g L m ((m : ℝ) ^ 2 * wd) ∧
      g.gridEndpoint L / 2 * exp (((edgeLocalRealization g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
        kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  have hm : (2 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hj := PrimeWindowRegime.stepCutoff_pos g L
  have h1 : g.gridEndpoint L ≤ m * wd := by linarith [hR.eight_mul_stepCutoff_le_m_mul_wd]
  have h2 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by linarith [hR.eight_mul_m_mul_wd_le_sq]
  refine ⟨(edge_index_bound hm (hj.trans_le h1)).1 h1, ?_,
    (edge_index_bound hm (hj.trans_le (h1.trans h2))).2.trans (by linarith)⟩
  unfold edgeLocalRealization
  have := hR.widthParam_pos
  gcongr

theorem grid_main_window_nonneg (g : IsScaledIntegral) (L m : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ 200 * ℓ) (wd μ : ℝ) :
    0 ≤ gridMainWindow g L m ℓ wd μ := by
  unfold gridMainWindow tiledWindowProfile
  split_ifs
  · exact TiledWindowSupport.discrete_window_nonneg (is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) hℓ) (by norm_num) _ _ _
  simp

open TiledWindowSupport in
/-- Verifies that each split ramp of the grid-scale tiled window defines a bounded decreasing single-level digit profile. -/
theorem isBoundedDecreasing_split_grid_window (g : IsScaledIntegral) (L m h : ℕ) (ℓ wd : ℝ) (α : ℕ) :
    IsBoundedDecreasingDigitProfile 1 (singleLevelDigitProfile fun μ ↦ (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ)).toNNReal) :=
  is_bounded_decreasing_single_level (measurable_comp_linearSliceRamp _ α (measurable_tiled_window _ _ _ _ _ _)).real_toNNReal
    ⟨1, fun μ ↦ by simpa using ramp_slice_le_one _ α _⟩

theorem split_grid_window_profile_le_one (g : IsScaledIntegral) (L m h : ℕ) (ℓ wd : ℝ) (α i : ℕ) (μ : ℝ) :
    ((singleLevelDigitProfile (fun μ ↦ (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 := by
  unfold singleLevelDigitProfile
  split_ifs <;> simp [TiledWindowSupport.ramp_slice_le_one]

/-- Bounds the cone distance between a split grid-window profile and a step profile by their logarithmic L2 integral. -/
theorem cone_dist_split_window_le_integral (p : ℕ) [Fact p.Prime] (g : IsScaledIntegral) (L m h : ℕ) {ℓ : ℝ} (wd : ℝ)
    (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) (α i₀ i₁ : ℕ) :
    Cone.submoduleDimensionGap p 1 (singleLevelDigitProfile fun μ ↦ (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ)).toNNReal) (g.intervalBlockDigitProfile i₀ i₁) ≤
      ∫ μ in Set.Ioi (0 : ℝ), (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ) - g.intervalBlockDigitProfile i₀ i₁ 0 μ) ^ 2 / μ := by
  have hb := half_pos (PrimeWindowRegime.stepCutoff_pos g L)
  obtain ⟨lo, hi, hlo, hs⟩ : ∃ l u : ℝ, 0 < l ∧ ∀ μ, gridMainWindow g L m ℓ wd μ ≠ 0 → μ ∈ Set.Icc l u := by
    refine ⟨_, _, ?_, fun μ hn ↦ Set.Ico_subset_Icc_self
      (SplitWindowArithmetic.tiled_window_eq_zero_of_outside hℓ (by positivity) hb _ _ hn)⟩
    positivity
  refine (profile_error_le_sum_log_integrals p 1 (lo := min lo g.β) (hi := max hi (g.β * Real.exp (i₁ * g.η)))
    (C := 1 + i₁) (lt_min hlo g.base_scale_pos) (isBoundedDecreasing_split_grid_window g L m h ℓ wd α).1
    ?_ (fun i μ ↦ ⟨(split_grid_window_profile_le_one g L m h ℓ wd α i μ).trans (by simp), ?_⟩) ?_).trans_eq ?_
  · intro i
    unfold IsScaledIntegral.intervalBlockDigitProfile
    split_ifs
    · exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc
    simp
  · unfold IsScaledIntegral.intervalBlockDigitProfile
    split_ifs
    · refine (NNReal.coe_le_coe.2 (Finset.sum_le_card_nsmul _ _ 1 fun j _ ↦
        Set.indicator_le (fun _ _ ↦ le_rfl) μ)).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      simp only [nsmul_eq_mul, mul_one, NNReal.coe_natCast]
      simp
    simp <;> positivity
  · rintro i μ (h' | h')
    · have hn : gridMainWindow g L m ℓ wd μ ≠ 0 := by
        intro hz
        cases i <;> simp_all [singleLevelDigitProfile, TiledWindowSupport.ramp_slice_zero]
      exact Set.Icc_subset_Icc (min_le_left ..) (le_max_left ..) (hs μ hn)
    refine Set.Icc_subset_Icc (min_le_right ..) (le_max_right ..) ?_
    unfold IsScaledIntegral.intervalBlockDigitProfile at h'
    split at h' <;> try contradiction
    obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    have hi := Set.mem_of_indicator_ne_zero hj0
    exact ⟨(g.beta_lt_of_mem_scaleBin hi).le, g.le_beta_mul_exp_of_mem_scaleBin (Finset.mem_Ico.mp hj).2 hi⟩
  simp [singleLevelDigitProfile, Real.coe_toNNReal _ (StepGadgetThresholdLemmas.linearSliceRamp_nonneg_and_le_one _ _ _).1]

end ShuktaAnalysis.GridWindowSetup

namespace ShuktaAnalysis

/-- Real-valued version of the iterated smoothed bump kernel at scale L and width eta. -/
abbrev iteratedBumpReal (L η : ℝ) : ℝ → ℝ := fun x ↦ (iteratedTrimProfile L (nnrealTentBump η) x : ℝ)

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

open Real in
/-- Predicate asserting that snapped exponential grid endpoints approximate the lower and upper grid windows in logarithmic L2. -/
def SnappedGridWindowSpec (g : IsScaledIntegral) (L m h : ℕ) (ℓ wd : ℝ) (iA tileEnd : ℕ → ℕ) : Prop :=
  (∀ α < 2 ^ h, iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K ∧
    0.8 * ((m : ℝ) * wd) ≤ g.β * exp (iA α * g.η) ∧
    g.β * exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * exp g.η ∧
    0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * exp (tileEnd α * g.η) ∧
    g.β * exp (tileEnd α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * exp g.η) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
      (basePoint (2 ^ h) α (upperGridWindow g L m ℓ wd μ) - g.intervalBlockDigitProfile (iA α) (tileEnd α) 0 μ) ^ 2 / μ ≤
    2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ), upperGridWindow g L m ℓ wd μ ≤
    ∑ α ∈ Finset.range (2 ^ h), g.β * exp (tileEnd α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.gridEndpoint L),
      (basePoint (2 ^ h) (2 ^ h - 1 - α) (lowerGridWindow g L m ℓ wd μ) -
        if μ ≤ g.β * exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
    2 + 2 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ∀ μ, μ ≤ g.gridEndpoint L / 3 → lowerGridWindow g L m ℓ wd μ = 0

namespace RemainderBoxDecomposition
open ShuktaAnalysis.StepBoxUnion

theorem blockWeightCoeff_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B := mul_nonneg (log_one_add_inv_mul_stepWidth_nonneg B) (blockScaleFactor_pos B).le

theorem blockWeightCoeff_nonneg_and_le {B : ℕ} (hB : 2 ≤ B) :
    Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B ≤ 10 / (B : ℝ) ^ 2 := by
  have h : Real.log (1 + 1 / (B : ℝ)) ≤ 1 / B := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / B by positivity)]
  unfold boxStep boxIntercept
  grw [h]
  field_simp
  nlinarith [show (2 : ℝ) ≤ B by exact_mod_cast hB]

open Real in
theorem blockStepCount_le_mul_sq_mul_log {m B : ℕ} {ℓ : ℝ} (hB : B ∈ Finset.Icc 2 (stepBandLimit m)) (hℓ : 200 ≤ ℓ) (h : log m ≤ ℓ) :
    (B : ℝ) ≤ m ∧ (core_existence_of_weak_reduction B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ ∧
      log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B * core_existence_of_weak_reduction B ≤ 910 * ℓ := by
  obtain ⟨hB, hb⟩ := Finset.mem_Icc.mp hB
  have hB' : (2 : ℝ) ≤ B := by simp_all
  unfold stepBandLimit at hb
  have hBm : (B : ℝ) ≤ m := by exact_mod_cast (show B ≤ m by omega)
  have hL : 0 ≤ log (24 * ((B : ℝ) + 4) ^ 4) := by bound
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ((B : ℝ) + 4) ^ 2 * log (24 * ((B : ℝ) + 4) ^ 4))
  have hlg : log (24 * ((B : ℝ) + 4) ^ 4) ≤ 31 + 4 * ℓ := by
    rw [log_mul (by norm_num) (by positivity), log_pow]
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num)
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := log_le_log (by positivity) (show (B : ℝ) + 4 ≤ 3 * m by linarith)
    rw [log_mul (by norm_num) (by linarith)] at this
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
  have h1 : 4 * (B : ℝ) ≤ boxScale (stepBandLimit m) := by
    unfold boxScale
    exact_mod_cast (by omega : 4 * B ≤ 4 * (stepBandLimit m + 1))
  have h2 : (boxScale (stepBandLimit m) : ℝ) ≤ m := by
    unfold boxScale stepBandLimit at *
    exact_mod_cast (by omega : 4 * (m / 4 - 1 + 1) ≤ m)
  have h3 : 1 ≤ boxIntercept B := by unfold boxIntercept; field_simp; linarith
  have h4 : boxIntercept B ≤ 3 := by unfold boxIntercept; field_simp; linarith
  unfold bandNormalizedScale
  constructor
  · grw [← h3, ← h1, ← hr1]
    field_simp <;> linarith
  · grw [h4, h2, hr2]
    field_simp <;> linarith

open Finset in
/-- Bounds the weighted sums of block capacities and cutoff scales over all dyadic blocks. -/
theorem sum_blockWeight_mul_cutoff_bounds {m : ℕ} {wd r ℓ : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hTransportedMembership : 0 < wd)
    (hℓ : 200 ≤ ℓ) (log_node_abs_le_sq : Real.log m ≤ ℓ) :
    (∑ B ∈ Icc 2 (stepBandLimit m), Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B *
        (core_existence_of_weak_reduction B : ℝ) * bandNormalizedScale m wd r B ≤ 6000 * ℓ ^ 2 * m * wd) ∧
      (∑ B ∈ Icc 2 (stepBandLimit m), Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B *
        (core_existence_of_weak_reduction B : ℝ) ≤ 910 * ℓ * m) := by
  have hcg : stepBandLimit m ≤ m := by unfold stepBandLimit
                                       omega
  have hwn := fun B (hB : B ∈ Icc 2 (stepBandLimit m)) ↦ (blockStepCount_le_mul_sq_mul_log hB hℓ log_node_abs_le_sq).2.2
  refine ⟨?_, (sum_le_sum hwn).trans ?_⟩
  · calc _ ≤ ∑ B ∈ Icc 2 (stepBandLimit m), 2730 * ℓ * m * wd * (1 / (B : ℝ)) := sum_le_sum fun B hB ↦ ?_
      _ ≤ 2730 * ℓ * m * wd * (1 + ℓ) := by
          rw [← mul_sum]
          gcongr
          have H := harmonic_le_one_add_log m
          simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at H
          simp_rw [one_div]
          exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by norm_num) hcg)
            (fun _ _ _ ↦ by positivity)).trans (H.trans (by linarith))
      _ ≤ 6000 * ℓ ^ 2 * m * wd := by
          have : 0 ≤ ℓ * m * wd := by positivity
          nlinarith
    obtain ⟨hlo, hhi⟩ := blockCutoffScale_mem_Icc_bounds hB hr hTransportedMembership
    calc _ ≤ 910 * ℓ * (3 * m * wd / B) := mul_le_mul (hwn B hB) hhi (by linarith) (by positivity)
      _ = _ := by ring
  · rw [sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    rw [Nat.card_Icc]
    omega


theorem remainderBoxProfile_le_totalCap {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (hTransportedMembership : 0 < wd) (hr : 0 < r)
    (μ : ℝ) (i : ℕ) : bandLogReductionSum m k wd r μ i ≤ profileHeightBound (stepBandLimit m) := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · rw [remainderBoxProfile_eq_zero_of_le hTransportedMembership hr hk hμ i]
    unfold profileHeightBound
    positivity
  · exact (remainderBoxProfile_le_targetProfile m k hTransportedMembership hr μ i).trans (box_profile_le_height_bound (by have := by exact_mod_cast hm
                                                                                                                          unfold stepBandLimit
                                                                                                                          omega)
      (div_nonneg ((by positivity : (0 : ℝ) ≤ r * wd / (2 * k)).trans (not_le.1 hμ).le) (by positivity)) i)

theorem bandLogReductionSum_eq_zero_of_two_mul_le {m k : ℕ} {wd r : ℝ} (hk : 1 ≤ k) (hw : 0 < wd) (hr : 0 < r) (μ : ℝ) {i : ℕ} (hi : 2 * m ≤ i) :
    bandLogReductionSum m k wd r μ i = 0 :=
  Finset.sum_eq_zero fun B hB ↦ by
    rw [Finset.mem_Icc] at hB
    have hB' : B ≤ m / 4 - 1 := hB.2
    have H := blockCutoffScale_pos m hw hr (show 1 ≤ B by omega)
    have hc : triangularSlopeExpression k (bandNormalizedScale m wd r B) μ ≤ 1 := by
      unfold triangularSlopeExpression
      rcases le_or_gt 0 μ with h | h
      · linarith [min_le_left 1 (μ * k / bandNormalizedScale m wd r B),
          show 0 ≤ 2 * μ / bandNormalizedScale m wd r B by positivity]
      · have hk' : (1 : ℝ) ≤ k := by simp_all
        have := (div_le_div_iff_of_pos_right H).2 (by nlinarith : μ * k ≤ μ)
        grind
    have := AdjacentProfileAveraging.theta_iterate_zero_of_cutoff_le hc (B := B + 5)
      (by omega) (core_existence_of_weak_reduction B) (i := i) (by omega)
    simp_all

theorem isBoundedDecreasing_remainderProfile {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (hTransportedMembership : 0 < wd) (hr : 0 < r) :
    IsBoundedDecreasingDigitProfile (2 * m) (fun i μ ↦ (bandLogReductionSum m k wd r μ i).toNNReal) := by
  refine bounded_profile_of_real_slices (measurable_remainderBoxProfile m k wd r) (fun i μ ↦ remainderBoxProfile_le_totalCap hm hk hTransportedMembership hr μ i)
    (fun μ i ↦ antitone_remainderBoxProfile m k wd r μ (Nat.le_succ i)) fun μ i ↦ bandLogReductionSum_eq_zero_of_two_mul_le hk hTransportedMembership hr μ

/-- Expresses the remainder box profile as a weighted sum of cutoff step digit profiles. -/
theorem sum_stepDigitProfile_eq_remainder {m k : ℕ} {wd r : ℝ} (i : ℕ) (μ : ℝ) :
    ((∑ B ∈ Finset.Icc 2 (stepBandLimit m), (Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal •
      geometricIteration (triangularSlopeExpression k (bandNormalizedScale m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (core_existence_of_weak_reduction B)) i μ : ℝ) =
      bandLogReductionSum m k wd r μ i := by
  simp only [Finset.sum_apply, NNReal.coe_sum, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, coe_theta_iterate_apply]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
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

open Real in
/-- Verifies all per-block parameter bounds needed to assemble the remainder profile valuation table entry. -/
theorem block_cutoff_parameters_admissible {m k B c Y : ℕ} {S G wd r ℓ : ℝ} (hDimensionLeSixRadius : (10 : ℝ) ^ 6 ≤ m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hWidthGeOne : 1 ≤ wd) (hℓ : 200 ≤ ℓ) (hLogMultiplicityUpper : log m ≤ ℓ) (hLogBoundLeMesh : ℓ ≤ m)
    (hLogPowSuccThreeLeM : ℓ ^ (c + 3) ≤ m) (hB : B ∈ Finset.Icc 2 (stepBandLimit m)) (hsq : (m : ℝ) ^ 4 ≤ sqrt S)
    (hMPowFourLeS : (m : ℝ) ^ 4 ≤ S) (hS1 : 1 ≤ S) (hIndexPos : (0 : ℝ) < k) (hStepScalePowLeWidth : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd)
    (hXY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y) (hG : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G) :
    2 ≤ B + 5 ∧ 2 * (B + 5) + 5 ≤ 2 * m ∧ ((core_existence_of_weak_reduction B : ℕ) : ℝ) ≤ sqrt S ∧
      ((k : ℝ) * S) ^ c ≤ bandNormalizedScale m wd r B / k ∧ bandNormalizedScale m wd r B ^ c ≤ Y ∧ bandNormalizedScale m wd r B ^ 3 ≤ G ∧
      (((log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal : ℝ≥0) : ℝ) ≤ S ∧
      (((log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (core_existence_of_weak_reduction B : ℝ) / S) ≤ 1 / 2 ∧
      (core_existence_of_weak_reduction B : ℝ) * bandNormalizedScale m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c ≤ G := by
  obtain ⟨h2, hb⟩ := Finset.mem_Icc.mp hB
  unfold stepBandLimit at hb
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast h2
  have hm : (18200 : ℝ) ≤ m := by linarith
  obtain ⟨hBm, hN, hR⟩ := blockStepCount_le_mul_sq_mul_log hB hℓ hLogMultiplicityUpper
  obtain ⟨hl, hu⟩ := blockCutoffScale_mem_Icc_bounds hB hr (by linarith : 0 < wd)
  have hs := hu.trans (div_le_self (by positivity) (by linarith))
  have hp : 0 < bandNormalizedScale m wd r B := by linarith
  have hX : bandNormalizedScale m wd r B ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    grw [hs]
    nlinarith [show 0 < (m : ℝ) * wd by positivity]
  have hS : 18200 * ℓ ≤ S := by
    grw [hLogBoundLeMesh, hm, ← hMPowFourLeS]
    nlinarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ m) (by norm_num : 2 ≠ 0)]
  rw [coe_toNNReal _ (blockWeightCoeff_nonneg B)]
  refine ⟨by omega, by omega, ?_, (le_div_iff₀' hIndexPos).2 (hStepScalePowLeWidth.trans hl),
    (pow_le_pow_left₀ hp.le (hX.trans (le_mul_of_one_le_right (by positivity) hS1)) c).trans hXY,
    (pow_le_pow_left₀ hp.le hX _).trans ((pow_le_pow_right₀ (hWidthGeOne.trans (hl.trans hX)) (by norm_num)).trans hG),
    (blockWeightCoeff_nonneg_and_le h2).trans ((div_le_self (by norm_num) (by bound)).trans (by linarith)),
    by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith, ?_⟩
  · grw [hN, hBm, hLogBoundLeMesh, ← hsq, show (91 : ℝ) ≤ m by linarith]
    exact le_of_eq (by ring)
  · grw [hN, hs, hBm, ← hG]
    calc _ = 546 * m ^ 4 * wd * ℓ ^ (c + 3) := by ring
         _ ≤ 546 * m ^ 4 * wd * m := by gcongr
         _ ≤ _ := by
           field_simp
           nlinarith [one_le_pow₀ hWidthGeOne (n := 3), le_self_pow₀ (by linarith : (1 : ℝ) ≤ m) (by norm_num : 3 ≠ 0)]

end RemainderBoxDecomposition

open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.StepBoxUnion ShuktaAnalysis.TiledWindowSupport


theorem truncatedLimitProfile_eq_ite_of_mem {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {n i0 d : ℕ} {μ : ℝ} (hmem : μ ∈ g.encodedInput i0)
    (hi : i0 < n) : t.prefixRankDropProfile n d μ = if d < t.binomialLayer i0 then 1 else 0 := by
  unfold EquivariantLimitData.prefixRankDropProfile
  rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_range.mpr hi) fun j _ hj ↦ by simp [Set.indicator_of_notMem fun h' ↦ hj (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem h' hmem)]]
  simp_all

theorem truncatedLimit_eq_zero_of_not_mem {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {n d : ℕ} {μ : ℝ} (h' : ∀ i < n, μ ∉ g.encodedInput i) :
    t.prefixRankDropProfile n d μ = 0 := by
  unfold EquivariantLimitData.prefixRankDropProfile
  simp_all
namespace EquivariantLimitData
variable {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L)

open Finset in
theorem truncatedLimitProfile_le_one (j d : ℕ) (μ : ℝ) : t.prefixRankDropProfile j d μ ≤ 1 := by
  by_cases hm : ∃ i < j, μ ∈ g.encodedInput i
  · obtain ⟨i, hi, hm⟩ := hm
    rw [truncatedLimitProfile_eq_ite_of_mem _ hm hi]
    split <;> simp
  rw [truncatedLimit_eq_zero_of_not_mem _ (by simpa using hm)]
  simp

theorem isBoundedDecreasing_truncatedLimit (j : ℕ) {n : ℕ} (hn : t.n ≤ n) : IsBoundedDecreasingDigitProfile n (t.prefixRankDropProfile j) := by
  refine ⟨fun d ↦ ?_, ⟨1, fun d μ ↦ t.truncatedLimitProfile_le_one j d μ⟩, fun d μ ↦ ?_, fun d hd ↦ ?_⟩
  · refine Finset.measurable_sum _ fun i _ ↦ ?_
    by_cases h : d < t.binomialLayer i
    · simp [h]
      exact measurable_const.indicator measurableSet_Ioc
    bound
  · unfold prefixRankDropProfile
    bound
  · funext μ
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : t.binomialLayer i ≤ t.n := t.stepHeight_le_levelCount i
    grind

end EquivariantLimitData

open ShuktaAnalysis.StepBoxUnion ShuktaAnalysis.TiledWindowSupport

/-- Combines the sliced remainder, single-level window ramp, and lower limit digit profiles with unit truncation. -/
def combinedTiledProfile {g : IsScaledIntegral} {L : ℕ} (m A k : ℕ) (wd r : ℝ) (prefixWindow : ℝ → ℝ) (t : EquivariantLimitData g L) (α a : ℕ) :
    ℕ → ℝ → ℝ≥0 := fun d μ ↦
  min 1 ((basePoint A a (bandLogReductionSum m k wd r μ d / profileHeightBound (stepBandLimit m))).toNNReal +
    singleLevelDigitProfile (fun ν ↦ (basePoint A (A - 1 - α) (prefixWindow ν)).toNNReal) d μ + t.prefixRankDropProfile L d μ)

theorem linearSliceRamp_at_zero (A α : ℕ) : basePoint A α 0 = 0 := ramp_slice_zero A α

theorem primeWindowRamp_mem_Icc_zero_one {g : IsScaledIntegral} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (μ : ℝ) :
    0 ≤ lowerGridWindow g L m ℓ wd μ ∧ lowerGridWindow g L m ℓ wd μ ≤ 1 := SplitWindowArithmetic.piecewise_value_apply_mem (by linarith) (by positivity)
    (GridWindowSetup.grid_step_le (by exact_mod_cast hm)) _ _ μ

open Real in
theorem primeWindowRamp_eq_zero_of_gt {g : IsScaledIntegral} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (hTransportedMembership : 0 < wd)
    {μ : ℝ} (hμ : 2 * ((m : ℝ) * wd) < μ) : lowerGridWindow g L m ℓ wd μ = 0 := by
  by_contra hn
  have hx : 0 < (m : ℝ) * wd := by positivity
  exact hμ.not_ge ((SplitWindowArithmetic.tiled_window_eq_zero_of_outside (by linarith)
    (by positivity) (half_pos (PrimeWindowRegime.stepCutoff_pos g L)) _ _ hn).2.le.trans
    (GridWindowSetup.edge_index_bound (by exact_mod_cast hm) hx).2)

section
variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}

theorem combinedTiledProfile_le_one (m A k : ℕ) (wd r : ℝ) (prefixWindow : ℝ → ℝ) (t : EquivariantLimitData g L) (α a d : ℕ) (μ : ℝ) :
    combinedTiledProfile m A k wd r prefixWindow t α a d μ ≤ 1 :=
  min_le_left _ _


theorem remainderBoxProfile_eq_zero_above_exp (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) {α : ℕ}
    (hα : α < 2 ^ h) {μ : ℝ} (hμ : 2 * (m * wd) / 3 ≤ μ) (d : ℕ) :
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
  grw [hW, hr.2]
  linarith
theorem combinedTiledProfile_eq_zero_outside (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ : μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) :
    combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ = 0 := by
  have hr := hT.scale_factor_mem_Icc α α.isLt
  have hr0 : 0 < r α := by grind
  have hTransportedMembership := hT.scale_parameter_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hT.k_pos
  have hm := hT.m_ge
  have hm1 : (1 : ℝ) ≤ m := by bound
  have hComparisonInequality : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hβ := g.base_scale_pos
  have hCoordinateRealization := hR.arity_mul_mesh_sq_le_grid_span
  have hj : g.gridEndpoint L = g.β * g.gridRatioPower L := rfl
  have hLowerCutoffPos : 0 < g.gridEndpoint L := mul_pos hβ (Real.exp_pos _)
  have hGridCutoffLeWidth :=
    le_trans (le_mul_of_one_le_right hLowerCutoffPos.le (one_le_pow₀ hm1)) hR.half_width_le_window_log_width
  have h8 := hR.eight_mul_m_mul_wd_le_sq
  have h9 := hR.eight_mul_stepCutoff_le_m_mul_wd
  have hX : bandLogReductionSum m k wd (r α) μ d = 0 := by
    rcases hμ with hμ | hμ
    · apply remainderBoxProfile_eq_zero_of_le hTransportedMembership hr0 hT.k_pos
      rw [le_div_iff₀ (by positivity)]
      have e1 : 8 * (k : ℝ) * g.β ≤ wd := by
        nlinarith
      linarith [mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ 2 * k), mul_le_mul_of_nonneg_right hr.1 hTransportedMembership.le]
    · exact remainderBoxProfile_eq_zero_above_exp hT α.isLt (by linarith) d
  have hφ : lowerGridWindow g L m ℓ wd μ = 0 := by
    rcases hμ with hμ | hμ
    · exact hE.2.2.2.2 μ (hμ.trans hR.beta_le_stepCutoff_div_three)
    · exact primeWindowRamp_eq_zero_of_gt (by omega) (by linarith [hR.log_bound_ge_two_hundred]) hTransportedMembership (by linarith)
  have hZ : ∀ i < L, μ ∉ g.encodedInput i := by
    intro i hi h
    have : μ ≤ g.gridEndpoint L := g.le_beta_mul_exp_of_mem_scaleBin hi h
    rcases hμ with hμ|hμ <;> linarith [g.beta_lt_of_mem_scaleBin h]
  cases d <;> simp [combinedTiledProfile, hX, hφ, truncatedLimit_eq_zero_of_not_mem _ hZ,
    singleLevelDigitProfile, ramp_slice_zero]

end

open StepBoxUnion StepGadgetThresholdLemmas

variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}

theorem regB_cap (B : ℕ) : 0 < profileHeightBound B := by
  unfold profileHeightBound boxScale
  exact mul_pos (by norm_num) (Real.log_pos (by grind))

theorem regB_thr (B A a : ℕ) : 0 ≤ depthGridThreshold B A a := by
  unfold depthGridThreshold profileHeightBound
  positivity

theorem regB_bin {μ : ℝ} {n : ℕ} (h0 : g.β < μ) (hn : μ ≤ g.β * Real.exp (n * g.η)) :
    ∃ i < n, μ ∈ g.encodedInput i := by
  have H := TiledWindowSupport.sum_grid_cell_indicator_eq_Ioc g (Nat.zero_le n) μ
  obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (H.trans_ne (by simp [h0, hn]))
  exact ⟨i, (Finset.mem_Ico.mp hi).2, Set.mem_of_indicator_ne_zero h⟩
theorem regB_r0 {B A a : ℕ} (hA : (0 : ℝ) < A) {x : ℝ}
    (hx : x ≤ depthGridThreshold B A a) : basePoint A a (x / profileHeightBound B) = 0 := by
  rw [depthGridThreshold, le_div_iff₀ hA] at hx
  rw [basePoint, max_eq_right (by rw [mul_div_assoc', sub_nonpos, div_le_iff₀ (regB_cap B)]
                                  linarith), min_eq_right zero_le_one]

theorem regB_r1 {B A a : ℕ} (hA : (0 : ℝ) < A) {x : ℝ}
    (hx : depthGridThreshold B A (a + 1) ≤ x) : basePoint A a (x / profileHeightBound B) = 1 := by
  rw [depthGridThreshold, div_le_iff₀ hA, Nat.cast_add, Nat.cast_one] at hx
  rw [basePoint, min_eq_left]
  apply le_max_of_le_left
  rw [le_sub_iff_add_le, mul_div_assoc', le_div_iff₀ (regB_cap B)]
  linarith

private theorem combinedTiledProfile_sq_diff_pos_le {A B a : ℕ} (hA : 0 < (A : ℝ))
    {x y z : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) :
    (basePoint A a (y / profileHeightBound B) -
      ((if depthGridThreshold B A (a+1) < x then 1 else 0 : ℝ≥0) : ℝ)) ^ 2 ≤
      (if depthGridThreshold B A a < x then 1 else 0) -
      (if depthGridThreshold B A (a+1) < z then 1 else 0) := by
  have : depthGridThreshold B A a ≤ depthGridThreshold B A (a+1) := by
    unfold depthGridThreshold
    have := regB_cap B
    bound
  obtain ⟨h1,h2⟩ := linearSliceRamp_nonneg_and_le_one A a (y / profileHeightBound B)
  split_ifs <;> simp only [NNReal.coe_one, NNReal.coe_zero] <;> first
    | linarith [mul_nonneg h1 (sub_nonneg.2 h2)]
    | (rw [regB_r0 hA (by linarith)] <;> linarith)
    | (rw [regB_r1 hA (by linarith)] <;> linarith)
theorem regB_nm {n i : ℕ} {μ : ℝ} (hi : i < n) (hμ : g.β * Real.exp (n * g.η) < μ) :
    μ ∉ g.encodedInput i := fun hm ↦ not_le.2 hμ (g.le_beta_mul_exp_of_mem_scaleBin hi hm)


open Real in
theorem tiledLimitData_stepHeight_of_lt (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd)
    {α a i : ℕ} (hα : α < 2 ^ h) {μ : ℝ} (hμ : μ ∈ g.encodedInput i)
    (ht : r α * ((m : ℝ) ^ 2 * wd) < μ * exp (L * g.η)) :
    (stepBoxLimitData hT α a hα).binomialLayer i = stepBoxProfile g L m (2 ^ h) k wd (r α) (tileEnd α) a i := by
  replace ht := ht.trans_le (mul_le_mul_of_nonneg_right hμ.2 (exp_pos _).le)
  rw [hT.top_eq α hα, mul_assoc, ← exp_add, ← add_mul] at ht
  have : tileEnd α < i + 1 + L := by
    exact_mod_cast lt_of_mul_lt_mul_right (exp_lt_exp.1 (lt_of_mul_lt_mul_left ht g.base_scale_pos.le)) g.log_step_pos.le
  show _ - stepBoxProfile g L m (2 ^ h) k wd (r α) (tileEnd α) a (i + L) = _
  simp [stepBoxProfile, show ¬ i + L < tileEnd α by omega, show ¬ i + L < L by omega]
  rfl
open Real in
theorem regB_mem (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) {α a d : ℕ} (hα : α < 2 ^ h) {μ : ℝ}
    (hμ : g.gridEndpoint L < μ) (h' : μ ≤ g.β * exp (iA α * g.η)) :
    ∃ i, L ≤ i ∧ i < iA α ∧ μ ∈ g.encodedInput i ∧ (stepBoxLimitData hT α a hα).prefixRankDropProfile (iA α) d μ =
      if d < exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1)) (g.β * exp (i * g.η) / (r α * wd)) then 1 else 0 := by
  obtain ⟨i, hi, hmem⟩ := regB_bin ((hR.beta_le_stepCutoff_div_three.trans
    (by linarith [PrimeWindowRegime.stepCutoff_pos g L])).trans_lt hμ) h'
  have hL := not_lt.1 fun hc ↦ regB_nm hc hμ hmem
  have h6 := hR.six_mul_top_le_grid_product
  unfold IsScaledIntegral.gridRatioPower at h6
  have := hT.m_ge
  have := hT.scale_parameter_pos
  have hX : 0 < (m : ℝ) ^ 2 * wd := by positivity
  exact ⟨i, hL, hi, hmem, by rw [truncatedLimitProfile_eq_ite_of_mem _ hmem hi, tiledLimitData_stepHeight_of_lt hT hα hmem (by
    linarith [mul_le_mul_of_nonneg_right (hT.scale_factor_mem_Icc α hα).2 hX.le, mul_lt_mul_of_pos_left hμ (exp_pos (L * g.η))]), stepBoxProfile, if_neg (not_lt.2 hL),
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
      truncatedLimit_eq_zero_of_not_mem _ fun i _ hm ↦ not_lt.2 hb (g.beta_lt_of_mem_scaleBin hm)]
  push Not at hb
  obtain ⟨i0, hi0, hmem⟩ := regB_bin hb hμ
  unfold combinedTiledProfile
  rw [truncatedLimitProfile_eq_ite_of_mem _ hmem (hi0.trans_le (hT.tiles α α.isLt).1), truncatedLimitProfile_eq_ite_of_mem _ hmem hi0, singleLevelDigitProfile, ite_apply, Pi.zero_apply]
  by_cases hs : μ ≤ r α * wd / (2 * k)
  · split_ifs <;> simp [remainderBoxProfile_eq_zero_of_le hw hr0 hk hs, hE.2.2.2.2 μ (hs.trans (by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hr.2 hw.le, mul_le_mul_of_nonneg_right hm hw.le, hR.two_mul_band_le_arity_grid])), linearSliceRamp_at_zero]
  push Not at hs
  rw [tiledLimitData_stepHeight_of_lt hT α.isLt hmem (by
    have h5 := hR.arity_mul_mesh_sq_le_grid_span
    unfold IsScaledIntegral.gridRatioPower at h5
    rw [div_lt_iff₀ (by positivity)] at hs
    linarith [mul_le_mul_of_nonneg_left h5 hμ0.le,
      mul_lt_mul_of_pos_left hs (by positivity : (0 : ℝ) < m ^ 2), (by positivity : (0 : ℝ) ≤ k * μ * m ^ 2)]), stepBoxProfile, if_pos hi0]
  by_cases hd : d < initialStepBoxHeight m (2 ^ h) k a
  · simp_all
  rw [if_neg hd, add_zero, if_neg (by unfold initialStepBoxHeight exists_level_extension_gadget at hd
                                      omega), add_zero,
    regB_r0 (by positivity) ((remainderBoxProfile_le_targetProfile m k hw hr0 μ d).trans (box_profile_le_of_count_le (regB_thr _ _ _) (div_pos hμ0 hrw)
      ((le_max_right _ _).trans ((padded_count_antitone_mu _ _ ((le_div_iff₀ hrw).2 ((one_div_mul_eq_div _ _).trans_le hs.le))).trans (not_lt.1 hd))))),
    Real.toNNReal_zero]
  simp


end ShuktaAnalysis

namespace ShuktaAnalysis

open ShuktaAnalysis.StepBoxUnion MeasureTheory

private def stepGadgetIndicator (g : IsScaledIntegral) (B A : ℕ) (w : ℝ) (d a i : ℕ) : ℝ :=
  if depthGridThreshold B A a < weightedBoxProfile B (g.gridEndpoint i / w) d then 1 else 0

-- A diagonal difference telescopes in the slice and grid directions.
open Finset in
private theorem sum_binDiscretizationJump_eq_sub {L I A : ℕ} (h : L ≤ I)
    (F : ℕ → ℕ → ℝ) (hf : ∀ a i, F a i ∈ Set.Icc 0 1) :
    ∑ a ∈ range A, ∑ i ∈ Ico L I, (F a i - F (a+1) (i+1)) ≤ (I : ℝ) - L + A := by
  simp_rw [show ∀ a i, F a i - F (a+1) (i+1) =
    (F a i - F (a+1) i) + (F (a+1) i - F (a+1) (i+1)) by intros; ring, sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [sum_comm]
    simp_rw [sum_range_sub']
    refine (sum_le_card_nsmul _ _ 1 fun i _ ↦ sub_le_self _ (hf _ _).1 |>.trans (hf _ _).2).trans_eq ?_
    simp [Nat.cast_sub h]
  · refine (sum_le_card_nsmul _ _ 1 fun a _ ↦ ?_).trans_eq (by simp)
    rw [sum_Ico_eq_sub _ h, sum_range_sub', sum_range_sub']
    linarith [(hf (a+1) L).2, (hf (a+1) I).1]
private theorem integrableOn_div_Ioc {f : ℝ → ℝ} {j u C : ℝ} (hj : 0 < j) (hf : Measurable f) (h : ∀ μ, |f μ| ≤ C) :
    IntegrableOn (fun μ ↦ f μ / μ) (Set.Ioc j u) :=
  Measure.integrableOn_of_bounded (M := C / j) measure_Ioc_lt_top.ne (hf.div measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun μ hμ ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hj.trans hμ.1)]
      exact div_le_div₀ ((abs_nonneg _).trans (h μ)) (h μ) hj hμ.1.le))

open Set Finset StepBoxIntegral in
private theorem integral_binJumpDensitySum_eq (g : IsScaledIntegral) {L I : ℕ} (hI : I ≤ g.K)
    (v : ℕ → ℝ) {f : ℝ → ℝ} (h : ∀ μ, 0 < μ → f μ ^ 2 ≤
      ∑ i ∈ Finset.Ico L I, v i * (g.encodedInput i).indicator 1 μ) :
    ∫ μ in Ioi (0 : ℝ), f μ ^ 2 / μ ≤ g.η * ∑ i ∈ Finset.Ico L I, v i := by
  let u i := if i ∈ Finset.Ico L I then v i else 0
  have hs : (range g.K).filter (· ∈ Finset.Ico L I) = Finset.Ico L I := by ext; simp; omega
  have ht := setIntegral_stepIndicatorSum_div g u
  simp only [stepIndicatorSum, u, ite_mul, zero_mul, ← sum_filter, hs] at ht
  refine le_trans ?_ ht.le
  refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi
    fun μ hμ ↦ div_nonneg (sq_nonneg _) (le_of_lt hμ)) ?_
    (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ ↦
      div_le_div_of_nonneg_right (h μ hμ) (le_of_lt hμ))
  simp_rw [sum_div]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  have : ∀ μ, v i * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ / μ =
      (g.encodedInput i).indicator (fun x ↦ v i / x) μ := by intro μ; by_cases h : μ ∈ g.encodedInput i <;> simp [h]
  simp_rw [this]
  exact ((integrableOn_div_Ioc (PrimeWindowRegime.stepCutoff_pos g i) measurable_const
    fun _ ↦ le_rfl).integrable_indicator measurableSet_Ioc).integrableOn
variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}

/-- Logarithmic L2 discrepancy at a single digit level between the combined tiled profile and target limit profile. -/
def tiledProfileLevelError (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (ℓ : ℝ) (α a : Fin (2 ^ h)) (d : ℕ) : ℝ :=
  ∫ μ in Set.Ioi (0 : ℝ),
    ((combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ : ℝ) -
      ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) d μ : ℝ)) ^ 2 / μ

open Real StepGadgetThresholdLemmas in
private theorem tiledProfileLevelError_pos_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) :
    let F := stepGadgetIndicator g (stepBandLimit m) (2 ^ h) (r α * wd) d
    tiledProfileLevelError hT ℓ α a d ≤ g.η * ∑ i ∈ Finset.Ico L (iA α), (F a i - F (a.val+1) (i+1)) := by
  intro F
  obtain ⟨hl, hi, hk⟩ := hT.tiles α α.isLt
  refine integral_binJumpDensitySum_eq g (hi.trans hk) _ fun μ hp ↦ ?_
  have hz (ho : μ ≤ g.gridEndpoint L ∨ g.β * exp (iA α * g.η) < μ) :
      ∑ i ∈ Finset.Ico L (iA α), (F a i - F (a.val+1) (i+1)) * (g.encodedInput i).indicator 1 μ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hi, hi'⟩ := Finset.mem_Ico.1 hi
    suffices μ ∉ g.encodedInput i by simp [this]
    rcases ho with h | h
    · have := g.log_step_pos
      have := g.base_scale_pos
      exact fun hm ↦ h.not_gt (lt_of_le_of_lt (by unfold IsScaledIntegral.gridEndpoint IsScaledIntegral.gridRatioPower; gcongr) hm.1)
    exact regB_nm hi' h
  rcases le_or_gt μ (g.gridEndpoint L) with hμ | hμ
  · simp [combinedTiledProfile_eq_below_cutoff hR hT hE α a d hp hμ, hz (.inl hμ)]
  unfold combinedTiledProfile
  rw [singleLevelDigitProfile, ite_apply, if_neg (show d ≠ 0 by omega),
    truncatedLimit_eq_zero_of_not_mem _ fun i hi ↦ regB_nm hi hμ, Pi.zero_apply, add_zero, add_zero]
  rcases le_or_gt μ (g.β * exp (iA α * g.η)) with hq | hq
  case inr =>
    rw [truncatedLimit_eq_zero_of_not_mem _ fun i hi ↦ regB_nm hi hq,
      remainderBoxProfile_eq_zero_above_exp hT α.isLt ((hT.lower_level_le _ α.isLt).trans hq.le), hz (.inr hq)]
    simp [linearSliceRamp_at_zero]
  obtain ⟨i, hL, hi, hm, e⟩ := regB_mem hR hT α.isLt hμ hq (a := a) (d := d)
  rw [e, Finset.sum_eq_single_of_mem i (Finset.mem_Ico.mpr ⟨hL, hi⟩) fun j _ hj ↦ by
    simp [Set.indicator_of_notMem fun h ↦ hj (scaleBin_index_eq_of_mem h hm)], Set.indicator_of_mem hm,
    Pi.one_apply, mul_one]
  have hr := hT.scale_factor_mem_Icc α α.isLt
  have hw := hT.scale_parameter_pos
  have hr0 : 0 < r α := by grind
  have hw' := mul_pos hr0 hw
  obtain ⟨h1,h2⟩ := linearSliceRamp_nonneg_and_le_one (2 ^ h) a
    (weightedBoxProfile (stepBandLimit m) (μ / (r α * wd)) d / profileHeightBound (stepBandLimit m))
  rw [remainderBoxProfile_eq_of_threshold_le hw hr0 hr.2 hR.two_mul_band_le_arity_grid hμ.le,
    min_eq_right (toNNReal_le_one.mpr h2), coe_toNNReal _ h1]
  have iffCount {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) :
      d < boxSuperlevelCount (stepBandLimit m) c y ↔ c < weightedBoxProfile (stepBandLimit m) y d :=
    ⟨lt_profile_of_lt_box_count, fun h ↦ not_le.1 fun h' ↦ h.not_ge (box_profile_le_of_count_le hc hy h')⟩
  simp only [exists_level_extension_gadget, lt_max_iff, not_lt.mpr hd, false_or,
    iffCount (regB_thr ..) (div_pos (mul_pos g.base_scale_pos (exp_pos _)) hw')]
  simp only [F, stepGadgetIndicator, IsScaledIntegral.gridEndpoint, IsScaledIntegral.gridRatioPower, Nat.cast_add, Nat.cast_one]
  exact combinedTiledProfile_sq_diff_pos_le (by positivity)
    (box_profile_antitone_mu _ _ (div_le_div_of_nonneg_right hm.1.le hw'.le))
    (box_profile_antitone_mu _ _ (div_le_div_of_nonneg_right hm.2 hw'.le))
open Finset in
/-- Bounds the sum of logarithmic L2 profile errors over all slices and positive digit levels. -/
theorem sum_pos_levels_tiledProfileError_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (hη : (2 : ℝ) ^ h * g.η ≤ 1) (α : Fin (2 ^ h)) :
    ∑ a : Fin (2 ^ h), ∑ d ∈ Ico 1 (2 * m), tiledProfileLevelError hT ℓ α a d ≤
      (2 : ℝ) * m * (m / 24 + 2) := by
  have hLI := (hT.tiles α α.isLt).1
  have hlog : (iA α : ℝ) * g.η ≤ m / 24 := by
    obtain ⟨hS, hm, -, hC⟩ := RegimeBounds.regime_basic hR
    have hw := hR.widthParam_pos
    have hb := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS hC)).trans hR.scale_grid_span_pow_le_beta
    have hu := (hE.1 α α.isLt).2.2.2.1
    grw [exp_eta_le_fifty_div_fortyNine] at hu
    have hx := Real.log_le_log (Real.exp_pos (iA α * g.η)) (show Real.exp (iA α * g.η) ≤ 4 * ((m : ℝ)^2 * wd) by
      nlinarith [Real.exp_pos (iA α * g.η), hR.eight_mul_m_mul_wd_le_sq])
    rw [Real.log_exp] at hx
    have ht := (Real.log_le_log (by positivity) hR.window_top_pow_four_le_budget).trans hR.log_budget_le_log_bound
    rw [Real.log_pow] at ht
    have := hR.exponent_ge_ten
    have := (le_self_pow₀ (by linarith [hR.log_bound_ge_two_hundred]) (by omega)).trans hR.log_bound_pow_le_mesh
    grind
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((m : ℝ) / 24 + 2) fun d hd ↦ ?_).trans ?_
  · refine (sum_le_sum fun a _ ↦ tiledProfileLevelError_pos_le hR hT hE α a (mem_Ico.1 hd).1).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left ((sum_range _).symm.trans_le
      (sum_binDiscretizationJump_eq_sub hLI _ (fun _ _ ↦ by unfold stepGadgetIndicator; split <;> simp))) g.log_step_pos.le).trans ?_
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg L) g.log_step_pos.le]
  · rw [nsmul_eq_mul, Nat.card_Ico]
    gcongr
    norm_cast
    omega
open Set in
theorem tiledProfileLevelError_zero_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) :
    tiledProfileLevelError hT ℓ α a 0 ≤ ∫ μ in Ioi (g.gridEndpoint L),
      (basePoint (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lowerGridWindow g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  have hℓ : 1 ≤ ℓ := by linarith [hR.log_bound_ge_two_hundred]
  have hm : 2 ≤ m := by have := hT.m_ge
                        omega
  rw [tiledProfileLevelError, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hj.le)]
  · refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun μ hμ ↦
      div_nonneg (sq_nonneg _) (hj.trans hμ).le)) (IntegrableOn.of_forall_sdiff_eq_zero (s := Ioc (g.gridEndpoint L)
      (max (2 * ((m : ℝ) * wd)) (g.β * Real.exp (iA α * g.η)))) ?_ measurableSet_Ioi fun μ hμ ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ ↦
        div_le_div_of_nonneg_right ?_ (hj.trans hμ).le)
    rotate_left 2
    · change g.gridEndpoint L < μ at hμ
      have hlo := StepGadgetThresholdLemmas.linearSliceRamp_nonneg_and_le_one (2 ^ h) (2 ^ h - 1 - α) (lowerGridWindow g L m ℓ wd μ)
      have hS := StepGadgetThresholdLemmas.linearSliceRamp_nonneg_and_le_one (2 ^ h) a (bandLogReductionSum m k wd (r α) μ 0 / profileHeightBound (stepBandLimit m))
      unfold combinedTiledProfile
      rw [singleLevelDigitProfile, ite_apply, if_pos rfl, truncatedLimit_eq_zero_of_not_mem _ fun i hi ↦ regB_nm hi hμ, add_zero, NNReal.coe_min, NNReal.coe_add, NNReal.coe_one,
        Real.coe_toNNReal _ hlo.1, Real.coe_toNNReal _ hS.1]
      by_cases hq : μ ≤ g.β * Real.exp (iA α * g.η)
      · obtain ⟨i, -, -, -, e⟩ := regB_mem hR hT α.isLt hμ hq (a := a) (d := 0)
        rw [e, if_pos (by unfold exists_level_extension_gadget
                          omega), if_pos hq, NNReal.coe_one, min_def]
        split_ifs <;> nlinarith [hS.1, hlo.2]
      push Not at hq
      rw [truncatedLimit_eq_zero_of_not_mem _ fun i hi ↦ regB_nm hi hq, if_neg (not_le.2 hq),
        remainderBoxProfile_eq_zero_above_exp hT α.isLt ((hT.lower_level_le _ α.isLt).trans hq.le) 0, zero_div, linearSliceRamp_at_zero, zero_add, min_eq_right hlo.2]
      simp
    · refine integrableOn_div_Ioc (C := 1) hj (((TiledWindowSupport.measurable_comp_linearSliceRamp _ _
        (TiledWindowSupport.measurable_tiled_window _ _ _ _ _ _)).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)).pow_const 2) fun μ ↦ ?_
      obtain ⟨h1, h2⟩ := StepGadgetThresholdLemmas.linearSliceRamp_nonneg_and_le_one (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lowerGridWindow g L m ℓ wd μ)
      rw [abs_of_nonneg (sq_nonneg _)]
      split_ifs <;> nlinarith
    · have h1 := not_le.1 fun h ↦ hμ.2 ⟨hμ.1, h⟩
      simp [primeWindowRamp_eq_zero_of_gt hm hℓ hT.scale_parameter_pos
        (lt_of_le_of_lt (le_max_left _ _) h1), linearSliceRamp_at_zero, not_le.2 (lt_of_le_of_lt (le_max_right _ _) h1)]
  · intro μ hμ
    rw [combinedTiledProfile_eq_below_cutoff hR hT hE α a 0 hμ.1 (not_lt.1 hμ.2)]
    simp

/-- Bounds the total logarithmic L2 discrepancy of the combined tiled profile across all grid indices and levels. -/
theorem sum_total_tiledProfileError_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd) :
    ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m),
        ∫ μ in Set.Ioi (0 : ℝ),
          ((combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ : ℝ) -
            ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) d μ : ℝ)) ^ 2 / μ ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have hm := hR.m_ge
  have hm0 : (0 : ℝ) < m := by linarith
  have hP := (mul_le_mul hR.two_pow_channels_le hR.log_step_le_one_fiftieth g.log_step_pos.le
    (by positivity)).trans (by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ m) (by norm_num : 34 ≠ 0), pow_pos hm0 6])
  simp_rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by have := hT.m_ge
                                                                   omega : 0 < 2 * m), Finset.sum_add_distrib]
  have h0 := mul_le_mul_of_nonneg_left hE.2.2.2.1 (by positivity : (0 : ℝ) ≤ 2 ^ h)

  refine (add_le_add ((Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun a _ ↦
    tiledProfileLevelError_zero_le hR hT hE α a).trans (show _ ≤ (2 : ℝ)^h * (2 + 2 * 2^h * g.η) from by
      simpa [← Fin.sum_univ_eq_sum_range, ← Finset.mul_sum] using h0))
    (Finset.sum_le_sum fun α _ ↦ sum_pos_levels_tiledProfileError_le hR hT hE hP α)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hA := hR.mesh_pow_six_le_two_pow
  have hM : (m : ℝ) ^ 2 ≤ 2 ^ h * ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  rw [sq (2 ^ h : ℝ), mul_assoc ((2 : ℝ) ^ h) (2 ^ h), mul_div_assoc ((2 : ℝ) ^ h), ← mul_add]
  gcongr
  nlinarith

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
    _ ≤ (m : ℝ) ^ 13 := by nlinarith
    _ ≤ (m : ℝ) ^ (40 * κ) := by bound
    _ ≤ S := hScaleControls.mesh_pow_le_scale

theorem grid_remainder_degree_le_scaleG (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
  obtain ⟨hm, -, -, hw, -⟩ := basic_scale_bounds_of_regime hScaleControls
  have h0 := le_trans (by positivity) hw
  have : 0 ≤ 200 * ℓ := by linarith [hScaleControls.log_bound_ge_two_hundred]
  have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := (pow_le_pow_right₀ hm (by norm_num : 7 ≤ 9)).trans (by rw [pow_mul (m : ℝ) 3 3]
                                                                                           gcongr)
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
  refine ⟨fun P hP ↦ ⟨hst P hP, fun x i μ ↦ (hle P x i μ).trans (le_trans (one_le_pow₀ hm) h3)⟩, hc.trans hS, fun P hP ↦ ?_⟩
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ((hScaleControls.log_prime_le_log_bound P hP).trans hℓ) (by positivity : (0 : ℝ) ≤ 2 * m), hScaleControls.m_ge]

theorem isBoundedDecreasing_dyadicSlice_rem (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (α a : Fin (2 ^ h)) :
    IsBoundedDecreasingDigitProfile (2 * m) (fun i μ ↦
      (basePoint (2 ^ h) a (bandLogReductionSum m k wd (r α) μ i / profileHeightBound (stepBandLimit m))).toNNReal) := by
  have := regB_cap (stepBandLimit m)
  refine bounded_profile_of_real_slices (C := 1) (fun i ↦ TiledWindowSupport.measurable_comp_linearSliceRamp _ _
    ((measurable_remainderBoxProfile m k wd (r α) i).div_const _))
    (fun _ _ ↦ min_le_left ..) (fun μ i ↦ ?_) fun μ i hi ↦ ?_
  · have := antitone_remainderBoxProfile m k wd (r α) μ (Nat.le_succ i)
    unfold basePoint
    gcongr
  rw [RemainderBoxDecomposition.bandLogReductionSum_eq_zero_of_two_mul_le hT.k_pos hT.scale_parameter_pos
    (by linarith [(hT.scale_factor_mem_Icc α α.isLt).1]) μ hi, zero_div, linearSliceRamp_at_zero]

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
    HasBoundedPrimeDigitProfiles ω S n (fun _ i ↦ singleLevelDigitProfile (f i)) :=
  ⟨fun P _ ↦ ⟨fun i ↦ isBoundedDecreasing_singleLevel hn (hf i) (hf1 i), fun i d μ ↦ (singleLevelDigitProfile_coe_le_one (hf1 i) d μ).trans hS⟩, hc, hP⟩

theorem measurable_sliced_primeWindowRamp (g : IsScaledIntegral) (L m A α : ℕ) (ℓ wd : ℝ) :
    Measurable fun ν ↦ (basePoint A α (lowerGridWindow g L m ℓ wd ν)).toNNReal :=
  (TiledWindowSupport.measurable_comp_linearSliceRamp A α (TiledWindowSupport.measurable_tiled_window _ _ _ _ _ _)).real_toNNReal

theorem linearSliceRamp_toNNReal_le_one (A α : ℕ) (x : ℝ) : (basePoint A α x).toNNReal ≤ 1 :=
  Real.toNNReal_le_one.mpr (min_le_left _ _)

theorem windowTopIndex_nonneg_and_exp_le {g : IsScaledIntegral} {L m : ℕ} {wd : ℝ} (hComparisonInequality : 2 ≤ (m : ℝ)) (hj : 0 < g.gridEndpoint L)
    (hLowerCutoffLeMWd : g.gridEndpoint L ≤ (m : ℝ) * wd) :
    0 ≤ gridWindowIndex g L m ((m : ℝ) * wd) ∧
    g.gridEndpoint L / 2 * Real.exp (((gridWindowIndex g L m ((m : ℝ) * wd) : ℝ) + kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
      ((m : ℝ) ^ 40)⁻¹) ≤ 3 * ((m : ℝ) * wd) :=
  let H := GridWindowSetup.edge_index_bound (g := g) (L := L) hComparisonInequality (hj.trans_le hLowerCutoffLeMWd)
  ⟨H.1 hLowerCutoffLeMWd, H.2.trans (by linarith)⟩

open Set in
theorem integral_primeWindowRamp_le {g : IsScaledIntegral} {L m h : ℕ} {ℓ wd : ℝ} {iA tileEnd : ℕ → ℕ} (hm : 2 ≤ m)
    (hℓ : 1 ≤ ℓ) (hTransportedMembership : 0 < wd) (hj : 0 < g.gridEndpoint L) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd) :
    ∫ μ, lowerGridWindow g L m ℓ wd μ ≤ 2 * ((m : ℝ) * wd) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact (SplitWindowArithmetic.integral_tent_tiled_window_bounds (by linarith) (by positivity)
    (GridWindowSetup.grid_step_le hm') (half_pos hj) _ _).2.trans
    (GridWindowSetup.edge_index_bound hm' (by positivity)).2

end RegimeBounds

theorem isBoundedDecreasing_combinedProfile (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (α a : Fin (2 ^ h)) :
    IsBoundedDecreasingDigitProfile (2 * m) (combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a) := by
  have := hT.m_ge
  exact IntervalProfileBounds.bounded_profile_comp_monotone (((RegimeBounds.isBoundedDecreasing_dyadicSlice_rem hT α a).add
    (RegimeBounds.isBoundedDecreasing_singleLevel (by omega)
      (RegimeBounds.measurable_sliced_primeWindowRamp g L m (2 ^ h) (2 ^ h - 1 - α) ℓ wd)
      (fun _ ↦ RegimeBounds.linearSliceRamp_toNNReal_le_one _ _ _))).add
    (RegimeBounds.isBoundedDecreasing_tiledLowerLimit hT α a))
    (F := min 1) (fun _ _ ↦ min_le_min_left _) (by simp) (by fun_prop)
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

open Real in
private theorem sqrt_H_le_fanoBound {m : ℕ} [NeZero m] {D : DigitSampleSpace → ZMod m} (hD : Loc D) {x T : ℝ}
    (hb : binEntropy (uniformEventProb fun ω ↦ D ω ≠ 0) ≤ binEntropy x)
    (hx : uniformEventProb (fun ω ↦ D ω ≠ 0) ≤ x) (hm : log m ≤ T) : √(H D) ≤ fanoBound x T := by
  have hF := entropy_le_of_prob_ne_constant hD (0 : ZMod m)
  rw [ZMod.card] at hF
  exact sqrt_le_sqrt (by nlinarith [mul_le_mul hx hm (log_natCast_nonneg m) (measureReal_nonneg.trans hx)])

/-- Bounds the distance between special-fiber digit filtrations in terms of the Fano bound on disagreement probability. -/
theorem ShuktaAnalyticData.dist_specialFiberFiltration_le_fano (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (hFirstConstraint : ∀ m μ, a m μ ≤ 1) {E E' : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) (hPointwiseCompatibility : IsLocallyUniform E') {τ₀ T : ℝ}
    (hτ : uniformEventProb (fun ω ↦ E ω ≠ E' ω) ≤ τ₀) (hMismatchToleranceNonneg : τ₀ ≤ 1 / 2) (hT : n * Real.log P ≤ T) :
    dist (w.specialFiberDigitFiltration P n a E) (w.specialFiberDigitFiltration P n a E') ≤ 4 * fanoBound τ₀ T := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  split_ifs with h7
  · rw [(w.core P).isometry_core_filtration_map.dist_eq]
    refine (Cone.dist_assemble_le_sqrt_diff_entropy (w.sys P h7) ha (ϱ := 1) (fun μ _ ↦ hFirstConstraint 0 μ) hE hPointwiseCompatibility).trans ?_
    rw [NNReal.coe_one, mul_one]
    gcongr
    have h0 : 0 ≤ uniformEventProb fun ω ↦ E ω ≠ E' ω := measureReal_nonneg
    refine sqrt_H_le_fanoBound (D := fun ω ↦ E ω - E' ω) ((hE.1.commonRefinement hPointwiseCompatibility.1).comp fun p ↦ p.1 - p.2) ?_ ?_ (by simp_all)
    all_goals simp_rw [sub_ne_zero]
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
    simp_all
  · simp [fanoBound]

open Set in
private theorem integral_sq_div_le_log {a : ℕ → ℝ → ℝ≥0} {n : ℕ} {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) (h1 : ∀ m μ, a m μ ≤ 1)
    (hs : ∀ m μ, a m μ ≠ 0 → μ ∈ Ioc lo hi) : logProfilePairing n a a ≤ n * Real.log (hi / lo) := by
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (hi / lo)) fun m _ ↦ ?_).trans_eq (by simp)
  calc _ ≤ ∫ μ in Ioi (0 : ℝ), (Ioc lo hi).indicator (fun μ ↦ μ⁻¹) μ :=
        integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun μ (hμ : 0 < μ) ↦ by positivity)
          ((((continuousOn_inv₀.mono fun μ hμ ↦ (hlo.trans_le hμ.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
            measurableSet_Ioc).restrict) (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ ↦ ?_)
    _ = Real.log (hi / lo) := by
        rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hlo.le)), ← intervalIntegral.integral_of_le hle,
          integral_inv_of_pos hlo (hlo.trans_le hle)]
  have : (a m μ : ℝ) ≤ 1 := by simp_all
  by_cases h : μ ∈ Ioc lo hi
  · rw [indicator_of_mem h, ← one_div]
    exact div_le_div_of_nonneg_right (by bound) hμ.le
  simp [h, not_not.mp (mt (hs m μ) h)]

theorem logProfilePairing_self_le_mul_log {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (hm : ∀ m, Measurable (a m)) (h1 : ∀ m μ, a m μ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Y) : logProfilePairing n a a ≤ n * Real.log Y := by
  simpa using integral_sq_div_le_log one_pos hY h1 fun m μ h ↦ (hs m μ h).imp_right le_of_lt

private theorem shifted_step_index_le_length {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} {P : ℕ} {M : ℝ} {k i : ℕ}
    (hiK : i < g.K) {μ : ℝ} (hμ : μ ∈ g.encodedInput i) {m : ℕ} :
    shiftedStepBoxProfile g S hi s P M k m μ = (((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / M).toNNReal := by
  unfold shiftedStepBoxProfile
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hiK) fun j _ hj ↦ by simp [mt (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem · hμ) hj]]
  simp_all

private theorem shiftedStepBoxProfile_eq_zero_outside {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} {P : ℕ} {M : ℝ} {k : ℕ}
    {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.encodedInput i) {m : ℕ} : shiftedStepBoxProfile g S hi s P M k m μ = 0 :=
  by simp_all [shiftedStepBoxProfile]

private theorem shiftedStepBoxProfile_antitone {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} {P : ℕ} {M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
    {k k' m m' : ℕ} (h : m + k ≤ m' + k') {μ : ℝ} : shiftedStepBoxProfile g S hi s P M k' m' μ ≤ shiftedStepBoxProfile g S hi s P M k m μ :=
  Finset.sum_le_sum fun i _ ↦ by
    have hp : 0 ≤ truncatedStepWeight g S hi s P i := by
      unfold truncatedStepWeight
      have := g.base_scale_pos
      positivity
    gcongr

/-- Shows the shifted step-box profile is bounded, decreasing, step-constant, and bounded above by one. -/
theorem shiftedStepBoxProfile_admissible (n : ℕ) (g : IsScaledIntegral) (P : Nat.Primes) (S : StepBoxUnion g) (hi : ℝ) (hf : ∀ i, S.f i ≤ n)
    {s MatchesOrbitActivity : ℝ} (hs : 0 ≤ s) (hWitnessEstimate : s ≤ MatchesOrbitActivity) (k : ℕ) :
    IsBoundedDecreasingDigitProfile n (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k) ∧ g.IsLogGridStepProfile (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k) ∧
      ∀ m μ, shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ ≤ 1 := by
  have hle : ∀ m μ, shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ ≤ 1 := fun m μ ↦ by
    by_cases h : ∃ j < g.K, μ ∈ g.encodedInput j
    · obtain ⟨j, hj, hμ⟩ := h
      rw [shifted_step_index_le_length hj hμ, Real.toNNReal_le_one]
      apply div_le_one_of_le₀ _ (hs.trans hWitnessEstimate)
      refine le_trans ?_ hWitnessEstimate
      unfold truncatedStepWeight
      split_ifs with h
      · grw [min_le_right _ _, Nat.sub_le]
        field_simp [h.2.1]; exact le_rfl
      simp_all
    · exact (shiftedStepBoxProfile_eq_zero_outside (by simp_all)).trans_le zero_le_one
  refine ⟨⟨fun m ↦ ?_, ⟨1, hle⟩, fun m μ ↦ shiftedStepBoxProfile_antitone hs (hs.trans hWitnessEstimate) (by omega), fun m hm ↦ ?_⟩,
    ⟨fun m i hiK μ hμ μ' hμ' ↦ ?_, fun m μ h ↦ shiftedStepBoxProfile_eq_zero_outside h⟩, hle⟩
  · exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  · funext μ
    exact Finset.sum_eq_zero fun i _ ↦ by simp [Nat.sub_eq_zero_of_le (show S.f i ≤ m + k by grind)]
  · rw [shifted_step_index_le_length hiK hμ, shifted_step_index_le_length hiK hμ']

theorem mul_shiftedStepBoxProfile_self_eq (g : IsScaledIntegral) (S : StepBoxUnion g) (hi : ℝ) (P : ℕ) {s MatchesOrbitActivity : ℝ} (hs : 0 ≤ s)
    (hWitnessEstimate : 0 < MatchesOrbitActivity) (k m : ℕ) (μ : ℝ) :
    (s / MatchesOrbitActivity).toNNReal * shiftedStepBoxProfile g S hi s P s k m μ = shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ := by
  simp [shiftedStepBoxProfile, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· * _) ?_
  rcases hs.eq_or_lt with rfl | hs'
  · simp [truncatedStepWeight, min_eq_right (mul_pos g.base_scale_pos (Real.exp_pos _)).le]
  · rw [← Real.toNNReal_mul (div_nonneg hs hWitnessEstimate.le)]
    field_simp

theorem IsScaledIntegral.stepProfile_eq_zero_of_notMem_Ioc (g : IsScaledIntegral) {a : ℕ → ℝ → ℝ≥0} (ht : g.IsLogGridStepProfile a) (m : ℕ) {μ : ℝ}
    (hμ : μ ∉ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) : a m μ = 0 :=
  ht.2 m μ fun _ hi hmem ↦ hμ ⟨g.beta_lt_of_mem_scaleBin hmem, g.le_beta_mul_exp_of_mem_scaleBin hi hmem⟩

theorem logProfilePairing_self_le_mul_K_eta {g : IsScaledIntegral} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ht : g.IsLogGridStepProfile a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) : logProfilePairing n a a ≤ n * (g.K * g.η) := by
  have hβ := g.base_scale_pos
  have := g.log_step_pos
  simpa [hβ.ne'] using integral_sq_div_le_log hβ (le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))) h1
    fun m μ h ↦ by_contra fun h' ↦ h (g.stepProfile_eq_zero_of_notMem_Ioc ht m h')

namespace ShiftedStepProfiles

theorem shiftedStepBoxProfile_interlace_bounds (g : IsScaledIntegral) (S : StepBoxUnion g) (hi s : ℝ) (P : ℕ) {MatchesOrbitActivity : ℝ} (hs : 0 ≤ s)
    (hWitnessEstimate : 0 < MatchesOrbitActivity) (m : ℕ) (μ : ℝ) :
    shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 1 m μ ≤ shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 0 m μ ∧
      shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 0 (m + 1) μ ≤ shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 1 m μ :=
  ⟨shiftedStepBoxProfile_antitone hs hWitnessEstimate.le (by omega), shiftedStepBoxProfile_antitone hs hWitnessEstimate.le (by omega)⟩

open Finset in
theorem finset_box_specialFiber_reindex (w : ShuktaAnalyticData) (P : Nat.Primes) (n : ℕ) {τ σ : Type} [Fintype τ]
    [DecidableEq τ] [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, IsBoundedDecreasingDigitProfile n (a k)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun ω k ↦ E k ω) :
    (finsetBoxFold univ fun t ↦ w.specialFiberDigitFiltration P n (a (e t)) (E (e t))) =
      finsetBoxFold univ fun k ↦ w.specialFiberDigitFiltration P n (a k) (E k) := by
  by_cases hP : 7 ≤ (P : ℕ)
  · simp [ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos hP, ← Core.level_slice_finset_box_sum]
    obtain ⟨ℒ, hℒ, hmem, -, -⟩ := (w.sys P hP).exists_flat_cone_orthogonal_digit_parts hE
    rw [← map_univ_equiv e, DigitCombination.finset_box_map_embedding hℒ e.toEmbedding fun i _ ↦ hmem _ _ (Cone.prime_power_assembly_mem_cone _ (ha _))]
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
  have hs0 := hs.elim (fun h ↦ h.ge) fun h ↦ (div_pos hβ hT0).le.trans h.1
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have hTi : 1 / sc.T ≤ 1 / 100 := by bound
  by_cases hc : max g.β (3 * hi / (P : ℕ)) ≤ min hi (g.β * sc.T)
  refine ⟨_, _, le_max_left _ _, hc, (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le), by
    have hhi : 0 < hi := by grind
    calc _ ≤ hi / (3 * hi / (P : ℕ)) :=
          div_le_div₀ hhi.le (min_le_left _ _) (by positivity) (le_max_right _ _)
      _ = ((P : ℕ) : ℝ) / 3 := by field_simp
      _ ≤ ((P : ℕ) : ℝ) * (1 - 1 / sc.T) := by nlinarith, fun m μ hd ↦ ?_⟩
  on_goal 2 => refine ⟨g.β, g.β, le_rfl, le_rfl, le_mul_of_one_le_right hβ.le (by nlinarith), by rw [div_self hβ.ne']
                                                                                                 nlinarith, fun m μ hd ↦ ?_⟩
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
    have h1 := max_le (g.beta_lt_of_mem_scaleBin hμi).le (hc'.2.2.trans hμi.1.le)
    have h2 := le_min (hμi.2.trans (hS i hiK hc'.1 hc'.2.1))
      ((g.le_beta_mul_exp_of_mem_scaleBin hiK hμi).trans (mul_le_mul_of_nonneg_left hK hβ.le))
    refine ⟨by first | exact ⟨h1, h2⟩ | grind, le_min ?_ ?_, (min_le_left _ _).trans hμi.1.le⟩
    · have := g.log_step_pos
      exact (div_le_self hβ.le (by bound)).trans (le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity)))
    · rcases hs with h | h
      · subst s; simp [min_eq_right (mul_pos hβ (Real.exp_pos _)).le] at hd
      · rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero hc'.2.1)]
        nlinarith [(div_le_iff₀ hT0).1 h.1, (by exact_mod_cast hf i : (S.f i : ℝ) ≤ sc.n)]

attribute [-instance] PrimeLocalFiltrationGeometry.instNeZeroNatPrimesPow

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X}

open Finset in
theorem step_box_bounds_of_admissible (h : IsFlatSubcone 𝒦) {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] {u : σ ⊕ τ → X} (hu : ∀ i, u i ∈ 𝒦) :
    finsetBoxFold univ u = finsetBoxFold univ (fun α ↦ u (Sum.inl α)) ⊞₂ finsetBoxFold univ (fun β ↦ u (Sum.inr β)) := by
  have huniv : (univ : Finset (σ ⊕ τ)) =
      univ.map Function.Embedding.inl ∪ univ.map Function.Embedding.inr := by
    aesop
  rw [huniv, h.flat_convolution_disjoint_union (disjoint_map_inl_map_inr _ _) fun i _ ↦ hu i,
    h.finset_box_map_embedding _ fun i _ ↦ hu _, h.finset_box_map_embedding _ fun i _ ↦ hu _]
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
    (hPointwiseCompatibility : IsLocallyUniform E') (hShiftedResidueUniform : IsLocallyUniform fun ω ↦ E ω + κ (Z ω)) :
    dist (w.specialFiberDigitFiltration P n a E ⊞₂ kernelPartitionFiltration (w.A.res P) Z) (w.specialFiberDigitFiltration P n a E' ⊞₂ kernelPartitionFiltration (w.A.res P) Z) ≤
      4 * √(H fun ω ↦ E ω + κ (Z ω) - E' ω) := by
  have hs := Cone.assemble_box_partition_shift_eq (w.sys P h7) κ ha (ϱ := 1) (fun μ _ ↦ hFirstConstraint 0 μ) hE hInputContextIndep
  simp at hs
  simp [ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos h7]
  rw [← (w.core P).core_map_partitionFiltration integerNodeProjectiveConv, ← (w.core P).core_map_box, ← (w.core P).core_map_box, ← hs,
    (w.core P).isometry_core_filtration_map.dist_eq]
  refine (ConeCalculus.dist_box_le_sum_dist _ _ _ _).trans ?_
  simpa using Cone.dist_assemble_le_sqrt_diff_entropy (w.sys P h7) ha (ϱ := 1) (fun μ _ ↦ hFirstConstraint 0 μ) hShiftedResidueUniform hPointwiseCompatibility

open Real in
/-- The mismatch probability and the logarithmic size bound control the entropy of a local difference variable. -/
theorem entropy_le_fano_of_local_mismatch {m : ℕ} [NeZero m] {D : DigitSampleSpace → ZMod m} (hD : Loc D) {τ₀ τ T : ℝ}
    (hpr : uniformEventProb (fun ω ↦ D ω ≠ 0) ≤ τ₀ + 2 * τ) (hInitialMismatchNonneg : 0 ≤ τ₀) (hMismatchToleranceNonneg : τ₀ ≤ 1 / 4) (hWeightNonneg : 0 ≤ τ)
    (hτ : τ ≤ 1 / 100) (hm : log m ≤ T) : √(H D) ≤ fanoBound (2 * τ₀ + 2 * τ) T := by
  have h0 : 0 ≤ uniformEventProb fun ω ↦ D ω ≠ 0 := measureReal_nonneg
  refine sqrt_H_le_fanoBound hD ?_ (by linarith) hm
  by_cases h : 2 * τ₀ + 2 * τ ≤ 1 / 2
  on_goal 2 => rw [← binEntropy_one_sub (2 * τ₀ + 2 * τ)]
  all_goals exact binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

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
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [div_le_iff₀ (by positivity)]
  all_goals nlinarith

/-- A locally uniform remainder independent of the quotient gives the reduced pairing for the prefix profile. -/
theorem ShuktaAnalyticData.reduced_prefix_pairing_of_indep (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) {Δ : Type} {Z : DigitSampleSpace → Δ}
    (hInputContextIndep : Indep E Z) : conePairing (kernelPartitionFiltration (w.A.res P) (commonRefinement E Z)) (w.specialFiberDigitFiltration P n a E) = Cone.totalValuation P n a := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  rw [dif_pos hP, ← (w.core P).core_map_partitionFiltration (Loc.commonRefinement hInputContextIndep.1 hInputContextIndep.2.1),
    ((w.core P).core_map_preserves_pairing_norm _ _).1]
  exact Cone.pairing_joint_partition_eq_valuation (w.sys P hP) ha hE hInputContextIndep

theorem log_modulus_bound_of_projective_cutoff (hW : HasExplicitDigitIntervalCriteria) (P : Nat.Primes) [Fact (P : ℕ).Prime] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} {lo : ℝ} (hmeas : ∀ m, Measurable (a m)) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hlo : lo ≤ P) :
    Cone.totalValuation P n a = logTotalValuation n a := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [restrictToDigitInterval_eq_self hW hlo (hsupp i)]
  exact integral_logDigitMeasure_eq_div fun μ h ↦ (hsupp i μ (by simp_all)).imp_right (·.trans_le hlo)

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
    -Cone.totalValuation P n a ≤ conePairing (w.specialFiberDigitFiltration P n a E) (B.negateInput (w.A.res P)) := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  rw [dif_pos hP, show B.negateInput (w.A.res P) = (w.core P).levelSliceRel (B.negateInput (w.core P).W') by
    rw [DigitBlock.negateInput, DigitBlock.negateInput, (w.core P).core_map_action, level_slice_support_complement (w.core P)],
    ((w.core P).core_map_preserves_pairing_norm _ _).1]
  simpa [Cone.assembleDigitBox] using Cone.neg_total_valuation_le_family_pairing (w.sys P hP) (σ := Unit) (A := fun _ ↦ a)
    (F := fun ω _ ↦ E ω) (fun _ ↦ ha) (hE.comp (equal_fiber_sizes_of_equiv (Equiv.funUnique Unit _).symm)) B


open StepTruncationTransferData in
attribute [instance] neZero_stepH neZero_coarseD neZero_intermModulus neZero_coarse_mul_h_sq

namespace ScalarCarryProb

open Classical in
private theorem prob_le_div_of_card {n : ℕ} [NeZero n] {E : DigitSampleSpace → ZMod n} (hE : IsLocallyUniform E) p {c : ℕ}
    (h : (Finset.univ.filter p).card ≤ c) : uniformEventProb (fun ω ↦ p (E ω)) ≤ (c : ℝ) / n := by
  rw [DigitProbabilityLemmas.event_prob_of_locally_uniform hE p, SharedLabelAssignment.uniformEventProb, ZMod.card]
  gcongr

/-- Bounds the lower boundary probability of a uniform ZMod n variable by c / n. -/
theorem prob_val_lt_le_div {n : ℕ} [NeZero n] {E : DigitSampleSpace → ZMod n} (hE : IsLocallyUniform E) (c : ℕ) :
    uniformEventProb (fun ω ↦ (E ω).val < c) ≤ (c : ℝ) / n :=
  prob_le_div_of_card hE (·.val < c) ((Finset.card_le_card_of_injOn ZMod.val (fun u hu ↦ by simp_all)
    fun a _ b _ hab ↦ ZMod.val_injective n hab).trans_eq (Finset.card_range c))

/-- Bounds the upper carry-overflow probability of a uniform ZMod n variable by c / n. -/
theorem prob_upper_wrap_le_div {n : ℕ} [NeZero n] {E : DigitSampleSpace → ZMod n} (hE : IsLocallyUniform E) (c : ℕ) :
    uniformEventProb (fun ω ↦ n ≤ (E ω).val + c) ≤ (c : ℝ) / n :=
  prob_le_div_of_card hE (n ≤ ·.val + c) ((Finset.card_le_card_of_injOn ZMod.val (t := Finset.Ico (n - c) n)
    (fun u hu => by grind) fun a _ b _ hab => ZMod.val_injective n hab).trans (by simp
                                                                                  omega))


/-- Bounds the probability that a scalar high-low block carry shift disagrees with direct block addition by 1 / h. -/
theorem prob_scalar_carry_mismatch_le_inv {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] [NeZero (h * D)]
    {V₀ : DigitSampleSpace → ZMod (h ^ 2)} {lowerScaleLimitWitness : DigitSampleSpace → ZMod h} {L Y₀ : DigitSampleSpace → ZMod D} (hH : IsLocallyUniform lowerScaleLimitWitness) :
    uniformEventProb (fun ω ↦ (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
             (((((((lowerScaleLimitWitness ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
               ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((lowerScaleLimitWitness ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2))) ≤ 1 / h := by
  refine (uniformEventProb_mono_of_imp fun ω hω ↦ ?_).trans ((hH.2 0).trans_le (by simp))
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
  fun a b h ↦ by beta_reduce
                 cases g
                 gcongr

private theorem limit_threshold_eq_on_grid_cell {L} (t : EquivariantLimitData g L) x :
    t.limitRankIntegrand x = t.rankProfile (⌈log (max x g.β / g.β) / g.η⌉₊ - 1) := by
  have c := g.base_scale_pos
  unfold EquivariantLimitData.limitRankIntegrand
  split_ifs with h
  · simp_all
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
  exact t.anti (by cases g
                   gcongr)

theorem limit_threshold_nonneg_and_le_rank {g : IsScaledIntegral} {L} (t : EquivariantLimitData g L) μ :
    0 ≤ t.limitRankIntegrand μ ∧ t.limitRankIntegrand μ ≤ t.n := by
  simp [limit_threshold_eq_on_grid_cell]
  exact t.anti bot_le

open Real Nat in
theorem limit_threshold_eq_zero_above_grid {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {tileEnd : ℕ} (htA : tileEnd < g.K)
    (h0 : ∀ i, tileEnd ≤ i → t.rankProfile i = 0) {μ} (hμ : g.β * exp (g.K * g.η) ≤ μ) : t.limitRankIntegrand μ = 0 := by
  rw [limit_threshold_eq_on_grid_cell, h0, cast_zero]
  have c := g.base_scale_pos
  apply le_sub_one_of_lt
  rw [lt_ceil, lt_div_iff₀ g.log_step_pos, lt_log_iff_exp_lt (by positivity), lt_div_iff₀' c]
  exact lt_max_of_lt_left ((sm (by simp_all)).trans_le hμ)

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
  simp

open DigitProbabilityLemmas in
/-- Independence yields a residue shift satisfying the interval comparison bound. -/
theorem exists_residue_shift_of_indep {q : ℕ} [NeZero m] [NeZero q] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) {Δ : Type}
    {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) (hXZ : Indep X Z) (hm : m ≤ q) :
    ∃ E : DigitSampleSpace → ZMod m, IsLocallyUniform E ∧ Indep E Z ∧ uniformEventProb (fun ω ↦ E ω ≠ ρ (liftModularBasisVector b (X ω))) ≤ (m : ℝ) / q := by
  obtain ⟨j₀, hu⟩ := hρ
  obtain ⟨hY, _, hFocusIndependentOfOtherCoords⟩ := locally_uniform_pair_iff.1 (locally_uniform_comp_equiv hX (Equiv.piSplitAt j₀ fun _ ↦ ZMod q))
  have hFocusOtherCoordsIndependentOfNoise :=
    hXZ.mono (fun ω ω' h ↦ congrArg (fun x ↦ (x j₀, fun i : {i // i ≠ j₀} ↦ x i.1)) h)
      (determined_by_refl Z)
  obtain ⟨E', hPointwiseCompatibility, hIntervalLabelIndependent, hRequiredEstimate⟩ := DigitProbability.exists_interval_subspace_order_map hm hY ((Indep.box_assoc_on_compatible_points hFocusOtherCoordsIndependentOfNoise.symm hFocusIndependentOfOtherCoords).2)
  have hs := Indep.shearTransform hPointwiseCompatibility hIntervalLabelIndependent fun w ↦
    (Units.mulRight hu.unit).trans
      (Equiv.addRight (∑ i : {i // i ≠ j₀}, (((w.2 i).val : ℕ) : ZMod m) * ρ (b i.1)))
  refine ⟨_, hs.1, hs.2.mono (determined_by_refl _) (determined_by_pair_left _ _), ?_⟩
  refine (DigitProbability.uniform_event_prob_mono fun ω hω ↦ ?_).trans hRequiredEstimate
  intro heq
  apply hω
  rw [indep_focus_of_reassociated_coords, Fintype.sum_eq_add_sum_subtype_ne _ j₀, ← heq]
  simp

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
  nlinarith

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
  grind [restorePivotCoordinate]

theorem weighted_sum_restore_pivot_eq (hj : r j = u) (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) :
    ∑ c, ((restorePivotCoordinate r j u p c).val : ZMod m) * r c = p.1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j, restore_pivot_at_pivot]
  simp only [restore_pivot_at_other_coordinate, join_residue_quotient_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val, hj]
  change (p.1 - cellGradeComplement r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (u : ZMod m) + cellGradeComplement r j p.2.2 = p.1
  simp

theorem restore_pivot_coordinate_injective (hj : r j = u) : Function.Injective (restorePivotCoordinate (q := q) r j u) := by
  intro p p' h
  have h1 : p.1 = p'.1 := by rw [← weighted_sum_restore_pivot_eq r j u hj p, ← weighted_sum_restore_pivot_eq r j u hj p', h]
  have h3 : p.2.2 = p'.2.2 := by
    funext c
    have := congrFun h c.1
    rwa [restore_pivot_at_other_coordinate, restore_pivot_at_other_coordinate] at this
  exact Prod.ext h1 (Prod.ext (by
    have hj' := congrFun h j
    rw [restore_pivot_at_pivot, restore_pivot_at_pivot, h1, h3] at hj'
    have statusFlagWeight := congrArg ZMod.val hj'
    rw [join_residue_quotient_val, join_residue_quotient_val] at statusFlagWeight
    dsimp only at statusFlagWeight
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (by omega)) h3)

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
  simp [IsApproximateUniformReduction, w.prime_power_residue_eq_tower_hom hP]
  by_cases hm : (P : ℕ) ^ n ≤ q
  · obtain ⟨E, hE, -, h⟩ := exists_residue_shift_of_indep _ _ (by simpa only [w.prime_power_residue_eq_tower_hom hP] using w.exists_basis_residue_is_unit hP β n)
      hX (DigitProbability.local_const_variable ()) (DigitProbability.indep_const_of_local hX.1) hm
    aesop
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
  obtain ⟨j, hj⟩ := w.exists_basis_residue_is_unit hP β (n + 1)
  have hd : c₁ * (P : ℕ) ^ (n + 1) / (P : ℕ) ^ (n + 1) = c₁ := Nat.mul_div_cancel _ (pow_pos P.2.pos _)
  refine ⟨_, inferInstance, inferInstance, ⟨(⟨0, by rw [hd]
                                                    exact NeZero.pos c₁⟩, 0)⟩, Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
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

open Finset in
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
    have := sum_le_card_nsmul univ _ _ fun j _ ↦ hj j
    rw [card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_right hb.card_le (by positivity : (0 : ℝ) ≤ Y * N')]
  unfold ShuktaAnalyticData.TripleDivisorWitness.tripleDifferenceQuotient
  split_ifs with hUnitDiagVal
  · have hcoe : (((T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) : 𝓞 L) : L) =
        (T.H : L) * ((hUnitDiagVal.choose : 𝓞 L) : L) := by grind
    have ht : ((hUnitDiagVal.choose : 𝓞 L) : L) =
        (T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) := by
      simp_all
    rw [ht]
    refine (house_mul_le _ _).trans ?_
    rw [house_nat_mul]
    exact (mul_le_mul (by
    rw [house_le_iff_all_embedding_norms (div_nonneg hc.le hr.le)]
    intro φ
    rw [map_inv₀, norm_inv, inv_le_comm₀ (lt_of_lt_of_le (div_pos hr hc) (hH φ)) (div_pos hc hr), inv_div]
    simp_all) (mul_le_mul T.divisor_multiplier_le_field_constant hdiff (house_nonneg _) hc.le)
      (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) (div_nonneg hc.le hr.le)).trans_eq (by field_simp)
  · simpa [house] using (div_nonneg (mul_nonneg (by positivity) (by positivity)) hr.le)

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

open Real in
def intervalMixingProfile (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ → 2 ≤ fixedEntryIndex → log S ≤ fixedEntryIndex → log G ≤ fixedEntryIndex →
    log Y ≤ fixedEntryIndex → 2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ sqrt S → (N : ℝ) ≤ sqrt S → S ^ c ≤ k →
    ((k : ℝ) * S) ^ c ≤ lam / k → lam ^ c ≤ Y → lam ^ 3 ≤ G → w.ShiftData ω S n (fun _ : Unit ↦ q) → 1 ≤ z →
    log q ≤ z → z ≤ sqrt S →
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

open NumberFieldLocalShuktaData in
theorem grid_box_defect_bounds_dist_sq (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {y z : w.W.M.F} (hy : w.IsFinitelyGeneratedFiltration y) (hz : w.IsFinitelyGeneratedFiltration z) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ w.gridBoxReductionDefect p y z R ∧
      dist (w.reduceFiltration p (y ⊞₂ z)) (w.reduceFiltration p y ⊞₂ w.reduceFiltration p z) ^ 2 ≤ 8 * R * w.gridBoxReductionDefect p y z R ∧
        dist y z ^ 2 ≤ dist (w.reduceFiltration p y) (w.reduceFiltration p z) ^ 2 + 8 * R * w.gridBoxReductionDefect p y z R := by
  have reduced_output_dist_sq_le_rank_gain : dist y z ^ 2 = dist (w.reduceFiltration p y) (w.reduceFiltration p z) ^ 2 +
        2 * (conePairing (w.reduceFiltration p y).centerBySlopeMoment (w.reduceFiltration p z).centerBySlopeMoment - conePairing y.centerBySlopeMoment z.centerBySlopeMoment) := by
    obtain ⟨m1, n1⟩ := reduceFiltration_mean_eq (h := w.toNumberFieldLocalShuktaData) p y
    obtain ⟨hAuxiliaryIdentity, hIntermediateEstimate⟩ := reduceFiltration_mean_eq (h := w.toNumberFieldLocalShuktaData) p z
    rw [ValuedFiltration.centered_innerProd_eq_sub_means (residue_unit_total_valuation_eq_one w p), ValuedFiltration.centered_innerProd_eq_sub_means (generic_unit_total_valuation_eq_one w), m1, hAuxiliaryIdentity]
    unfold conePairing
    grind
  have e := grid_box_defect_pairing_formula (h := w.toNumberFieldLocalShuktaData) (p := p) hy hz hR
  have i := centered_pairing_le_residue_pairing (h := w.toNumberFieldLocalShuktaData) p y z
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

open Int in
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
      rw [mul_div_cancel_left₀ _ hδ.ne', ceil_intCast]
    · refine top_le_iff.1 ?_
      calc (⊤ : w.W.M.Sub Unit) = y.step (-R) := hy.range.1.symm
        _ ≤ _ := y.anti ?_
      have h := ceil_lt_add_one (-(R + 2 * δ) / δ)
      have h' := mul_lt_mul_of_pos_left h hδ
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
      grind
    · apply hy.range.2
      have h := le_ceil (a / δ)
      have h' := mul_le_mul_of_nonneg_left h hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h'
      grind
  · rw [rational_filtration_comparison]
    exact hD.trans hy.ht
  · exact ((DigitFiltrations.centered_dist_le_dist hm _ hy.mean).2).trans hdist
  · intro a
    apply y.anti
    have h := ceil_lt_add_one (a / δ)
    have h' := mul_lt_mul_of_pos_left h hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
    grind
  · intro a
    apply y.anti
    have h := le_ceil (a / δ)
    have h' := mul_le_mul_of_nonneg_left h hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h'
    grind

open Real in
/-- The normalized degree budget bounds exceptional prime weight by the tolerance when the prime-weight scale is sufficiently large. -/
theorem exception_weight_ratio_le_tolerance {S δ ρ B B' L c d Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hRhoNonneg : 0 < ρ)
    (hChosenRadiusSmall : ρ ≤ 2 * S) (hB0 : 0 ≤ B) (hSecondDegreeBoundNonneg : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (hZeroTermFiniteOrScalePos : 0 ≤ L)
    (hL : L ≤ 3 * log S) (hc0 : 0 ≤ c) (hc : c ≤ S) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ S) (hΛ : S ^ 10 ≤ Λ) :
    d * (B + B' + c * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ
                             linarith
  have hPenaltyNonneg := lt_of_lt_of_le (by positivity) hΛ
  have hLogarithmicScaleBound : log S ≤ S := (log_le_sub_one_of_pos hS0).trans (by linarith)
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
    calc S ^ 7 ≤ S ^ 7 * (S * δ) ^ 3 := by bound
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
  have hδ0 := lt_of_lt_of_le (by positivity) hδ
  have hm := generic_unit_total_valuation_eq_one w
  have hR0 := hy.range.radius_nonneg_of_mass_one hm
  have hR0' := hz.range.radius_nonneg_of_mass_one hm
  have hB0 := (Ext.number_field_filtration_degree_nonneg (h := w.toExt) hy.fin).trans hy.ht
  have hB0' := (Ext.number_field_filtration_degree_nonneg (h := w.toExt) hz.fin).trans hz.ht
  have hc0 : 0 ≤ w.fieldConstant := le_trans (by norm_num) w.uniform_field_degree_estimates.hundred
  have hlS : 0 ≤ Real.log S := by bound
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ
                             linarith
  have h40 : 0 < δ / 40 := by positivity
  obtain ⟨y', hy'f, my, by', dy, -, ly, uy⟩ := exists_grid_approx_below_rational w hy h40
  obtain ⟨z', hz'f, mz, bz', dz, -, -, -⟩ := exists_grid_approx_below_rational w hz h40
  generalize hρ : max R R' + 2 * (δ / 40) = ρ
  have hR1 := le_max_left R R'
  have hR2 := le_max_right R R'
  have hρ0 : δ / 40 ≤ ρ := by linarith
  have hρ1 : 0 < ρ := by linarith
  have hρ2 : ρ ≤ R + R' + 1 := by grind
  have hρ3 : ρ ≤ 2 * S := by grind
  have hlog : Real.log (2 * ρ / (δ / 40)) ≤ 3 * Real.log S :=
    (Real.log_le_log (div_pos (by linarith) h40) (show 2 * ρ / (δ / 40) ≤ S ^ 3 by
      rw [div_le_iff₀ h40]
      linarith [max_le hR hR', mul_le_mul_of_nonneg_left hSd (sq_nonneg S), mul_le_mul_of_nonneg_right hS hS0.le])).trans_eq (by simp)
  have hlog0 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ h40]
                                                                      linarith)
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
  refine ⟨(y' ⊞₂ z').centerBySlopeMoment, ?_, by linarith, fun a ↦ ?_, ?_⟩
  · have k := key ∅
    refine (Ext.IsRat.centerBySlopeMoment (h := w.toExt) fb (hyr.box hzr)).mono (by linarith) ?_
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
  have hd := fun P hP ↦ grid_box_defect_bounds_dist_sq w (w.selectedPair P hP) hy'f hz'f hρ1
  set f : Nat.Primes → ℝ := fun P ↦ if hP : P ∈ w.CoordinateSubspace then w.gridBoxReductionDefect (w.selectedPair P hP) y' z' ρ else 0 with hf
  have hfP : ∀ P (hP : P ∈ w.CoordinateSubspace), f P = w.gridBoxReductionDefect (w.selectedPair P hP) y' z' ρ := by
    simp_all
  have hf0 : ∀ P, 0 ≤ f P := by grind
  let s : Finset (LiftedFiltration L) := ω.S.attach.image fun P ↦ w.selectedPair P.1 (hω P.2)
  have hsum : ∑ P ∈ ω.S, f P * Real.log P ≤ (Fintype.card w.D : ℝ) * (B + B' + w.fieldConstant * ρ * Real.log (2 * ρ / (δ / 40))) := by
    have k := key s
    have := Ext.number_field_filtration_degree_nonneg (h := w.toExt) fb
    calc ∑ P ∈ ω.S, f P * Real.log P = ∑ P ∈ ω.S.attach, f P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P ↦ f P * Real.log P)).symm
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.normalizedPrimeLogWeight q * w.gridBoxReductionDefect q y' z' ρ := by
          rw [Finset.sum_image fun a _ b _ hab ↦ Subtype.ext (congrArg (fun q : LiftedFiltration L ↦ q.1.P) hab), Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          have hw : w.normalizedPrimeLogWeight (w.selectedPair P.1 (hω P.2)) = Real.log ((P.1 : ℕ) : ℝ) / Fintype.card w.D := rfl
          grind
      _ ≤ _ := by bound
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
  simp [RationalFiltrationReduction.reduced_subspace_hom_eq_reduce w (hω hPS)]
  set r := w.reduceFiltration (w.selectedPair P (hω hPS))
  have hL :=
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

open Real in
/-- The scale, combined radius, and accumulated degree budgets all fit within the seventh-power scale bound. -/
theorem iterated_box_budget_le_scale_seven {c S T n IndicatorTermIndex : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (hc : c ≤ S) (hTargetNonzero : 0 ≤ T) (hT : T ≤ S ^ 2)
    (hCardNatPos : 0 ≤ n) (hn : n ≤ S) (hBs : IndicatorTermIndex ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ IndicatorTermIndex + n * (70 * c * (T + 2) * log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have log_node_abs_le_sq : log S ≤ S := by
    have := log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    nlinarith
  have h1 : S ≤ S ^ 2 := by nlinarith
  have hScaleSqLeFifth : S ^ 2 ≤ S ^ 5 := by bound
  have hScaleCubeLeFifth : S ^ 3 ≤ S ^ 5 := by nlinarith
  have h7 : 10 ^ 4 * S ^ 5 ≤ S ^ 7 := by
    nlinarith
  have hPrimaryStepRepresentation : n * (70 * c * (T + 2) * log S) ≤ S * (70 * S * (S ^ 2 + 2) * S) := by
    bound
  have hInitialDegreeBudgetLe : IndicatorTermIndex ≤ S ^ 2 := by
    nlinarith
  grind

private theorem field_degree_constant_nonneg (w : ShuktaAnalyticData L) : 0 ≤ w.fieldConstant :=
  le_trans (Nat.cast_nonneg _) w.uniform_field_degree_estimates.generated_integral_le_generic_pairing

private theorem reduced_subspace_hom_smul_eq (w : ShuktaAnalyticData L) (P : Nat.Primes) (c : ℝ≥0) y :
    w.reducedSubspaceHom P (c • y) = c • w.reducedSubspaceHom P y := by
  unfold ShuktaAnalyticData.reducedSubspaceHom
  split_ifs with hP
  · exact SubspaceReduction.reduceFiltration_box_eq _ c y
  simp

theorem dist_reduced_zero_le_zero (w : ShuktaAnalyticData L) (P : Nat.Primes) : dist (w.reducedSubspaceHom P 0) 0 ≤ 0 := by
  unfold ShuktaAnalyticData.reducedSubspaceHom
  split_ifs with hP
  · show radialNorm (w.reduceFiltration _ 0) ≤ 0
    rw [(NumberFieldLocalShuktaData.reduceFiltration_mean_eq w.toNumberFieldLocalShuktaData _ 0).2, radial_norm_zero]
  simp

open List in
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
    simp only [length_cons, map_cons, sum_cons, foldr_cons] at hlen hlδ hsum ⊢
    push_cast at hlen hlδ ⊢
    obtain ⟨hua, hRa, hBa⟩ := hl a (mem_cons_self ..)
    have := hua.range.radius_nonneg_of_mass_one w.W.mass
    have hl' := fun i hi ↦ hl i (mem_cons_of_mem a hi)
    have hlen' : (l.length : ℝ) ≤ S := by linarith
    obtain ⟨v, hv, hd, hm⟩ := ih hlen' (by nlinarith) hl' (by linarith)
    have := sum_nonneg fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      exact (hl' i hi).1.range.radius_nonneg_of_mass_one w.W.mass
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := sum_le_card_nsmul (l.map B) S fun x hx ↦ by
        aesop
      simp_all
    obtain ⟨h7, hT7, hB7⟩ := iterated_box_budget_le_scale_seven hS hc0 hc (by linarith) hTermwiseComparison (Nat.cast_nonneg _) hlen' hBs
    obtain ⟨v', hv', hd', hm'⟩ := exists_rational_box_approx w ω hω (S := S ^ 7) (by linarith) (by linarith)
      ((one_div_le_one_div_of_le (by positivity) (by linarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 2 ≤ 7)] : S * S ≤ S ^ 7)).trans
        (by aesop)) hδ₁ (by linarith) (by nlinarith) (by linarith) hB7 (by linarith) hua hv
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
  have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
  have hk1 : (1 : ℝ) ≤ max (s.card : ℝ) 1 := le_max_right _ _
  have hck : (s.card : ℝ) * (δ / max (s.card : ℝ) 1) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [le_max_left (s.card : ℝ) 1]
  obtain ⟨v, hv, hd, hm⟩ := exists_rational_list_box_approx w ω hω (u := u) (R := R) (B := B) (δ := δ / max (s.card : ℝ) 1) hS hc
    (div_le_div₀ total_error_nonneg.le hδ (by linarith) (max_le hs (by linarith))) ((div_le_self total_error_nonneg.le hk1).trans hδ₁)
    ((Finset.sum_le_card_nsmul s R S hR).trans (by rw [nsmul_eq_mul]
                                                   nlinarith)) hΛ s.toList (by simp_all) (by simpa using hck.trans hδ₁)
    (fun i hi ↦ by simp_all) (by simp)
  rw [Finset.length_toList, Finset.sum_map_toList, Finset.sum_map_toList] at hv
  rw [Finset.length_toList] at hd hm
  refine ⟨v, hv.mono (by linarith) ?_, hd.trans hck, PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hm hck fun P _ h ↦ h.trans hck⟩
  have := mul_nonneg (mul_nonneg (field_degree_constant_nonneg w) (Nat.cast_nonneg s.card)) (Real.log_nonneg (by linarith : (1 : ℝ) ≤ S))
  linarith [mul_nonneg (Finset.sum_nonneg fun i hi ↦ (hu i hi).range.radius_nonneg_of_mass_one w.W.mass) this]

open List in
/-- A finite box average admits a rational approximation with a common slope bound and simultaneous control at almost all weighted primes. -/
theorem exists_rational_iterated_box_average (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.fieldConstant ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℝ} (hu : ∀ i < N, w.IsRat (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (R + δ) (B + 200 * w.fieldConstant * N * (R + 1) * Real.log S) ∧ dist y (DigitFiltrations.averageBoxPrefix u N) ≤ δ ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P ↦ dist (w.reducedSubspaceHom P y) (DigitFiltrations.averageBoxPrefix (fun i ↦ w.reducedSubspaceHom P (u i)) N) ≤ δ := by
  have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
  have hc0 := field_degree_constant_nonneg w
  have hN0 : (0 : ℝ) < N := by simp_all
  have hN1 : (1 : ℝ) ≤ N := by simpa
  have := (hu 0 hN₀).range.radius_nonneg_of_mass_one w.W.mass
  have hNδ : (N : ℝ) * (δ / N) = δ := by field_simp
  have e : ∀ {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (v : ℕ → X) n,
      ((range n).reverse.map v).foldr (· ⊞₂ ·) 0 = DigitFiltrations.iteratedBoxSum v n := fun v n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [DigitFiltrations.iteratedBoxSum, cone_box_comm, ← ih, range_succ, reverse_append]
                   rfl
  obtain ⟨v, hv, hd, hm⟩ := exists_rational_list_box_approx w ω hω (u := u) (R := fun _ ↦ R) (B := fun _ ↦ B) (T := N * R) hS hc
    (div_le_div₀ total_error_nonneg.le hδ hN0 hN) ((div_le_self total_error_nonneg.le hN1).trans hδ₁) (by nlinarith) hΛ (range N).reverse (by simp_all)
    (by simp_all) (fun i hi ↦ ⟨hu i (by simp_all), hR, hB⟩) (by simp)
  simp only [map_const', sum_replicate, length_reverse, length_range, nsmul_eq_mul, hNδ, e] at hv hd hm
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc'
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by simp_all
  have hc1 := inv_le_one_of_one_le₀ hN1
  refine ⟨c • v, (hv.smul c).mono ?_ ?_, ?_, PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hm le_rfl fun P _ hP ↦ ?_⟩
  · rw [hcR, mul_add, inv_mul_cancel_left₀ hN0.ne']
    simp_all
  · rw [hcR, ← mul_add, inv_mul_cancel_left₀ hN0.ne']
    linarith [mul_le_mul_of_nonneg_left (show 70 * ((N : ℝ) * R + 2) ≤ 200 * N * (R + 1) by nlinarith)
      (mul_nonneg hc0 (Real.log_nonneg (by linarith) : 0 ≤ Real.log S))]
  · show dist (c • v) (c • DigitFiltrations.iteratedBoxSum u N) ≤ δ
    rw [dist_scale_cone_points]
    nlinarith
  · show dist (w.reducedSubspaceHom P (c • v)) (c • DigitFiltrations.iteratedBoxSum (fun i ↦ w.reducedSubspaceHom P (u i)) N) ≤ δ
    rw [reduced_subspace_hom_smul_eq, dist_scale_cone_points]
    nlinarith

open Finset in
private theorem exceptional_weight_le_of_weighted_sum (ω : PrimeWeightDistribution) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.HasSmallExceptionalPrimeWeight (M / t) fun P ↦ f P ≤ t := by
  unfold PrimeWeightDistribution.HasSmallExceptionalPrimeWeight
  rw [le_div_iff₀ ht, sum_mul]
  refine le_trans (le_trans (sum_le_sum fun P hP ↦ ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun P _ _ ↦ mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (mem_filter.1 hP).2)) (ω.nonneg P)

open Lift in
private theorem reduce_partial_orbit_average (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) {S : Subgroup DigitRenamingGroup} {N : ℕ}
    (θ : Fin N → S) v i :
    w.reducedSubspaceHom P (extendSampledOrbit θ v i) = extendSampledOrbit θ (w.reducedSubspaceHom P v) i := by
  rw [RationalFiltrationReduction.reduced_subspace_hom_eq_reduce w hP, RationalFiltrationReduction.reduced_subspace_hom_eq_reduce w hP]
  unfold extendSampledOrbit
  by_cases hi : i < N
  · simp [hi, FilteredSubspaceSystem.smul_eq_act_on_filtration, NumberFieldLocalShuktaData.reduceFiltration_dist_eq]
    rfl
  grind

open Lift in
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
  obtain ⟨I, hI₀, hIP⟩ := ((finite_stabilizer_project_eventually_le integerNodeProjectiveConv v hε).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ ↦ finite_stabilizer_project_eventually_le integerNodeProjectiveConv (w.reducedSubspaceHom P v) hε)).exists
  haveI := projection_comparison_bound Z I
  letI : Fintype (projectionAuxiliary Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → projectionAuxiliary Z I) → ℝ := fun θ ↦
    dist (DigitFiltrations.averageBoxPrefix (extendSampledOrbit θ v) N) (projectSubgroupFixedPoints (projectionAuxiliary Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → projectionAuxiliary Z I) → ℝ := fun P θ ↦
    dist (DigitFiltrations.averageBoxPrefix (extendSampledOrbit θ (w.reducedSubspaceHom P v)) N) (projectSubgroupFixedPoints (projectionAuxiliary Z I) (w.reducedSubspaceHom P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := expected_sq_dist_orbit_mean_le _ hDigitRoundTripOrBound hN₀
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (expected_sq_dist_orbit_mean_le _ (by
        rw [RationalFiltrationReduction.reduced_subspace_hom_eq_reduce w (hω hP)]
        exact (NumberFieldLocalShuktaData.reduceFiltration_mean_eq w.toNumberFieldLocalShuktaData _ v).2.trans_le hDigitRoundTripOrBound) hN₀) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.prime_weights_sum_one, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ ↦ mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hS2 : 100 ≤ S ^ 2 := by nlinarith
  have hOneLeToleranceMulScale : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ
                                                 linarith
  have hu : ∀ i < N, w.IsRat (extendSampledOrbit θ v i) R B := fun i hi ↦ by
    unfold extendSampledOrbit
    rw [dif_pos hi, FilteredSubspaceSystem.smul_eq_act_on_filtration]
    exact statusFlagWeight.actOnFiltration _
  obtain ⟨y, hy, hApproximationIdentity, hApproximationLocalOrCentered⟩ := exists_rational_iterated_box_average w ω hω (δ := δ / 4) hS2 (by nlinarith)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith) (by linarith) hN₀ (by nlinarith) hu (by nlinarith) (by nlinarith) (by linarith)
  have log_node_abs_le_sq : Real.log (S ^ 2) = 2 * Real.log S := by simp
  have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt hPositiveNormOrScale.le]
                                                               ring
  have hVarianceOrAssemblyBound : 0 ≤ R ^ 2 / N := by positivity
  have h₁ : dist (DigitFiltrations.averageBoxPrefix (extendSampledOrbit θ v) N) (projectSubgroupFixedPoints (projectionAuxiliary Z I) v) ≤ 2 * R / Real.sqrt N :=
    key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by linarith)
  refine ⟨y, hy.mono (by linarith) (le_of_eq (by grind)), ?_, ?_⟩
  · linarith [dist_triangle4 y (DigitFiltrations.averageBoxPrefix (extendSampledOrbit θ v) N) (projectSubgroupFixedPoints (projectionAuxiliary Z I) v) (projFixedOverVariable Z v)]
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
  have h₄ : dist (DigitFiltrations.averageBoxPrefix (extendSampledOrbit θ (w.reducedSubspaceHom P v)) N) (projectSubgroupFixedPoints (projectionAuxiliary Z I) (w.reducedSubspaceHom P v)) ≤
      2 * R / Real.sqrt (N * σ) + δ / 4 := by
    refine key _ _ dist_nonneg (by positivity) ?_
    have h₅ := h₃
    have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
    nlinarith [mul_nonneg hx0 hε.le]
  rw [level_slice_partition_projection (w.core P) integerNodeProjectiveConv x]
  have hl : dist (projFixedOverVariable Z (w.reducedSubspaceHom P v)) (projFixedOverVariable Z ((w.core P).levelSliceRel x)) ≤ dist (w.reducedSubspaceHom P v) ((w.core P).levelSliceRel x) := by
    have := (CompleteCAT0Space.lipschitzWith_proj_closed_convex ((fixed_over_variable_is_closed_cone Z).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone Z).2)).dist_le_mul (w.reducedSubspaceHom P v) ((w.core P).levelSliceRel x)
    simpa
  linarith [hIP P hP, dist_triangle4 (w.reducedSubspaceHom P y) (DigitFiltrations.averageBoxPrefix (extendSampledOrbit θ (w.reducedSubspaceHom P v)) N)
    (projectSubgroupFixedPoints (projectionAuxiliary Z I) (w.reducedSubspaceHom P v)) (projFixedOverVariable Z (w.reducedSubspaceHom P v)),
    dist_triangle (w.reducedSubspaceHom P y) (projFixedOverVariable Z (w.reducedSubspaceHom P v)) (projFixedOverVariable Z ((w.core P).levelSliceRel x))]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
end
