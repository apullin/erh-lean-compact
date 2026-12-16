module

public import Amplification.Galois.TwistedCarryCoupling
public import DigitFiltration.Fourier.ShiftEnergy
public import Amplification.Projective.InsertedNodesPart2
public import DigitFiltration.Equivariance.PrimePowerActions

/-! Relates projective frames under a negative shear and bounds changes in squared convolution norm under probabilistic coupling. -/

@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace ShearCouplingPerturb

theorem shear_coord_congr_pointwise {σ : Type} [DecidableEq σ] {m : ℕ} {X Y : σ → DigitSampleSpace → ZMod m} {ω ω' : DigitSampleSpace}
    (h : ∀ α, X α ω = Y α ω') (i j : σ) (c : ZMod m) (α : σ) :
    shearResidueTuple X i j c α ω = shearResidueTuple Y i j c α ω' := by
  by_cases hα : α = i
  · rw [hα]; simp [shearResidueTuple, h]
  · simp [shearResidueTuple, Function.update_of_ne hα, h]



theorem shear_coord_option_eq_linear_comb (hij : i ≠ j) (E : I → DigitSampleSpace → ZMod (p ^ n)) (s : Option ℤ) :
    shearResidueTuple E i j (s.elim 0 fun s => (s : ZMod (p ^ n))) (s.elim j fun _ => i) = optionShearLinearComb E i j s := by
  rcases s with _ | s
  · funext ω; simp [shearResidueTuple, optionShearLinearComb, Function.update_of_ne hij.symm]
  · funext ω; simp [shearResidueTuple, optionShearLinearComb]



/-- Exhibits the projective frame relation for negatively sheared coordinate random variables at a finite or infinite point. -/
theorem shear_coord_frame_relation (hij : i ≠ j) (G : I → DigitSampleSpace → ZMod (p ^ n)) (s : Option ℤ) :
    IsProjectiveAdaptedBasis (shearResidueTuple G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) i)
      (shearResidueTuple G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) j) (optionIntToProjectivePoint p s)
      (G (s.elim j fun _ => i)) (G (s.elim i fun _ => j)) := by
  rcases s with _ | s
  · refine ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [windowLogLinearForm, Fin.sum_univ_two, shearResidueTuple, Function.update_of_ne hij.symm]
    · funext ω; simp [windowLogLinearForm, Fin.sum_univ_two, shearResidueTuple]
    · simp [projectiveLinearDigit, optionIntToProjectivePoint, shearResidueTuple, Function.update_of_ne hij.symm]
  · refine ⟨!![1, (s : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [windowLogLinearForm, Fin.sum_univ_two, shearResidueTuple, Function.update_of_ne hij.symm]
    · funext ω; simp [windowLogLinearForm, Fin.sum_univ_two, shearResidueTuple, Function.update_of_ne hij.symm]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Units.val_one, one_mul]; exact congrArg (zmodBaseDigit p 0) (Subsingleton.elim _ _)
      · rw [Shukta.DigitFiltrations.zero_digit_eq_cast_hom,
          Shukta.DigitFiltrations.zero_digit_eq_cast_hom, Units.val_one, one_mul]
        simp [projectiveLinearDigit, optionIntToProjectivePoint, shearResidueTuple, Function.update_of_ne hij.symm, map_add, map_mul, map_intCast,
          ZMod.natCast_val]

open Classical in
/-- Bounds the change in squared radial norm of an updated sheared convolution under probabilistic coupling of coordinates. -/
theorem shear_conv_norm_sq_le_of_prob_close (hij : i ≠ j) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet) (hTermLowerNonneg : 0 ≤ exclSet)
    {τ : ℝ} (hτ : 0 ≤ τ) (hSmallProbParam : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E E'' : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α => E α ω) (hCombinedModel : IsLocallyUniform fun ω α => E'' α ω)
    (hSubgradBound : ∀ (s : ZMod (p ^ n)) α, uniformEventProb (fun ω => shearResidueTuple E i j s α ω ≠ shearResidueTuple E'' i j s α ω) ≤
      8 * Fintype.card I * τ)
    (N' : Finset (OnePoint (ZMod p))) (w : OnePoint (ZMod p)) (u : W.M.F) (hu : radialNorm u ≤ 2 * exclSet * T) :
    radialNorm (Cone.primePointComplexFourierKernel N' (Function.update (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) w u)) ^ 2 ≤
      radialNorm (Cone.primePointComplexFourierKernel N' (Function.update (extendFamilyToOnePoint (shearedDigitFiltration S n b E'' i j)) w u)) ^ 2 +
        16 * N'.card ^ 2 * exclSet ^ 2 * T ^ 2 * fanoBound (8 * Fintype.card I * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card I : ℝ) * τ with hε
  set φ := fanoBound ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have hFunctionalOnStep : 0 ≤ φ := Real.sqrt_nonneg _
  have hTargetNonzero : 0 ≤ T := by linarith
  have hShiftNonneg : ∀ α, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, b α 0 μ ≤ exclSet.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hTermLowerNonneg]; exact profile_le_max_bound α 0 μ
  have hFanoErrorBound : √(Fintype.card I : ℝ) * fanoBound ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card I : ℝ) ≤ T := by
      rw [Real.sqrt_le_left hTargetNonzero]; nlinarith
    have h2 : fanoBound ε (n * Real.log p) ≤ φ := by
      simp only [hφ, fanoBound]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) hTargetNonzero
  have hdist : ∀ s : ℤ, dist (shearedDigitFiltration S n b E i j s) (shearedDigitFiltration S n b E'' i j s) ≤ 4 * exclSet * T * φ := by
    intro s
    have := dist_shearedDigitFiltration_le_fano S b hb hShiftNonneg hij hE hCombinedModel hε0 (by linarith) hSubgradBound s
    rw [Real.coe_toNNReal _ hTermLowerNonneg] at this
    calc _ ≤ _ := this
      _ ≤ 4 * exclSet * (T * φ) := by gcongr
      _ = _ := by ring
  have hNormPreservation : ∀ (E₀ : I → DigitSampleSpace → ZMod (p ^ n)), (IsLocallyUniform fun ω α => E₀ α ω) → ∀ s : ℤ,
      radialNorm (shearedDigitFiltration S n b E₀ i j s) ≤ exclSet * T := by
    intro E₀ hAuxiliaryUniform s
    have hu := uniform_sheared_coords hij hAuxiliaryUniform (s : ZMod (p ^ n))
    have := Cone.radial_norm_digit_box_le S hb hShiftNonneg hu
    rw [Real.coe_toNNReal _ hTermLowerNonneg] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hTermLowerNonneg)
    rw [Real.sqrt_le_left hTargetNonzero]
    have : (Fintype.card I : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) hTargetNonzero
    nlinarith
  set z := Function.update (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) w u with hz
  set reindexedParamAssignment := Function.update (extendFamilyToOnePoint (shearedDigitFiltration S n b E'' i j)) w u with hNodeValueSpec
  have hNewDetNeZero : ∀ v, dist (z v) (reindexedParamAssignment v) ≤ 4 * exclSet * T * φ := by
    intro v
    by_cases statusFlagWeight : v = w
    · rw [statusFlagWeight, hz, hNodeValueSpec, Function.update_self, Function.update_self, dist_self]; positivity
    rw [hz, hNodeValueSpec, Function.update_of_ne statusFlagWeight, Function.update_of_ne statusFlagWeight]
    cases v with
    | infty => show dist (0 : W.M.F) 0 ≤ _; rw [dist_self]; positivity
    | coe v0 => exact hdist _
  have hNodeNormBound : ∀ v, radialNorm (z v) + radialNorm (reindexedParamAssignment v) ≤ 4 * exclSet * T := by
    intro v
    by_cases statusFlagWeight : v = w
    · rw [statusFlagWeight, hz, hNodeValueSpec, Function.update_self, Function.update_self]; linarith
    rw [hz, hNodeValueSpec, Function.update_of_ne statusFlagWeight, Function.update_of_ne statusFlagWeight]
    cases v with
    | infty =>
      have h0 : radialNorm (0 : W.M.F) = 0 := dist_self _
      show radialNorm (0 : W.M.F) + radialNorm (0 : W.M.F) ≤ _
      rw [h0]; nlinarith [mul_nonneg hTermLowerNonneg hTargetNonzero]
    | coe v0 =>
      change radialNorm (shearedDigitFiltration S n b E i j (v0.val : ℤ)) + radialNorm (shearedDigitFiltration S n b E'' i j (v0.val : ℤ)) ≤ _
      have := hNormPreservation E hE (v0.val : ℤ)
      have := hNormPreservation E'' hCombinedModel (v0.val : ℤ)
      have : 0 ≤ exclSet * T := mul_nonneg hTermLowerNonneg hTargetNonzero
      linarith
  have key := fourierKernel_norm_sq_sub_le N' z reindexedParamAssignment OnePoint.infty
  rw [FourierKernelPairing.radialNorm_fourierKernel_eq_lift, FourierKernelPairing.radialNorm_fourierKernel_eq_lift] at key
  have hs1 : ∑ v ∈ N', dist (z v) (reindexedParamAssignment v) ≤ N'.card * (4 * exclSet * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => hNewDetNeZero v
  have hComplexSumBound : ∑ v ∈ N', (radialNorm (z v) + radialNorm (reindexedParamAssignment v)) ≤ N'.card * (4 * exclSet * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => hNodeNormBound v
  have hTenLeSqrtTime : 0 ≤ ∑ v ∈ N', dist (z v) (reindexedParamAssignment v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hProductEstimate := mul_le_mul hs1 hComplexSumBound (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [hProductEstimate, key]

end ShearCouplingPerturb

end ShuktaAnalysis.Field
