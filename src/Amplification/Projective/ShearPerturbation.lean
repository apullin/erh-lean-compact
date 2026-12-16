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
  simp [shearResidueTuple, Function.update_apply, ite_apply, h]

theorem shear_coord_option_eq_linear_comb (hij : i ≠ j) (E : I → DigitSampleSpace → ZMod (p ^ n)) (s : Option ℤ) :
    shearResidueTuple E i j (s.elim 0 fun s => (s : ZMod (p ^ n))) (s.elim j fun _ => i) = optionShearLinearComb E i j s := by
  cases s <;> simp [shearResidueTuple, optionShearLinearComb, hij.symm]

/-- Exhibits the projective frame relation for negatively sheared coordinate random variables at a finite or infinite point. -/
theorem shear_coord_frame_relation (hij : i ≠ j) (G : I → DigitSampleSpace → ZMod (p ^ n)) (s : Option ℤ) :
    IsProjectiveAdaptedBasis (shearResidueTuple G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) i)
      (shearResidueTuple G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) j) (optionIntToProjectivePoint p s)
      (G (s.elim j fun _ => i)) (G (s.elim i fun _ => j)) := by
  refine ⟨s.elim !![0, 1; 1, 0] (fun t => !![1, t; 0, 1]),
    ?_, ?_, ?_, 1, fun ω => ?_⟩ <;> cases s
  all_goals
    simp [funext_iff, Matrix.det_fin_two, windowLogLinearForm, Fin.sum_univ_two, shearResidueTuple,
      projectiveLinearDigit, optionIntToProjectivePoint, hij.symm]
  cases n
  · exact congrArg (zmodBaseDigit p 0) (Subsingleton.elim (α := ZMod 1) _ _)
  · simp [zero_digit_eq_cast_hom, map_add, map_mul]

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
  lift exclSet to ℝ≥0 using hTermLowerNonneg
  let ε := 8 * (Fintype.card I : ℝ) * τ
  let φ := fanoBound ε (3 * T ^ 2)
  have hε : 0 ≤ ε := by positivity
  have hT0 := zero_le_one.trans hT
  have hφ : 0 ≤ φ := Real.sqrt_nonneg _
  have hprofile α μ (_ : μ ∈ openDigitInterval p) := NNReal.coe_le_coe.1 (profile_le_max_bound α 0 μ)
  have hs {x} (hx : x ≤ T) : √(Fintype.card I * x) ≤ T :=
    (Real.sqrt_le_left hT0).2 (by rw [sq]; exact mul_le_mul_of_nonneg hcard hx (by positivity) hT0)
  let f E := shearedDigitFiltration S n b E i j
  have hdist s : dist (f E s) (f E'' s) ≤ 4 * exclSet * T * φ := by
    refine (dist_shearedDigitFiltration_le_fano S b hb hprofile hij hE hCombinedModel
      hε hSmallProbParam hSubgradBound s).trans ?_
    conv_rhs => rw [mul_assoc]
    simp only [φ, fanoBound]
    gcongr 5
    · simpa using hs hT
    · nlinarith
  have hnorm E₀ (hE₀ : IsLocallyUniform fun ω α => E₀ α ω) s :
      radialNorm (f E₀ s) ≤ exclSet * T := by
    refine (Cone.radial_norm_digit_box_le S hb hprofile
      (uniform_sheared_coords hij hE₀ s)).trans ?_
    gcongr
    simpa [mul_assoc] using hs hn
  let z E₀ := Function.update (extendFamilyToOnePoint (f E₀)) w u
  have hv v : dist (z E v) (z E'' v) ≤ 4 * exclSet * T * φ ∧
      radialNorm (z E v) + radialNorm (z E'' v) ≤ 4 * exclSet * T := by
    by_cases h : v = w
    · simp [z, h]
      exact ⟨by positivity, by linarith⟩
    simp only [z, Function.update_of_ne h]
    cases v
    · simp [extendFamilyToOnePoint]
      exact ⟨by positivity, by positivity⟩
    · refine ⟨hdist _, (add_le_add (hnorm E hE _) (hnorm E'' hCombinedModel _)).trans ?_⟩
      nlinarith only [exclSet.coe_nonneg, hT0]
  have hd := N'.sum_le_card_nsmul _ _ fun v _ => (hv v).1
  have hr := N'.sum_le_card_nsmul _ _ fun v _ => (hv v).2
  have hk := fourierKernel_norm_sq_sub_le N' (z E) (z E'') OnePoint.infty
  simp only [nsmul_eq_mul, FourierKernelPairing.radialNorm_fourierKernel_eq_lift] at hd hr hk
  nlinarith only [hk, mul_le_mul hd hr (by unfold radialNorm; positivity) (by positivity)]

end ShearCouplingPerturb

end ShuktaAnalysis.Field
