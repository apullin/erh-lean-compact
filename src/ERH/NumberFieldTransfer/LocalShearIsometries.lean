module

public import ERH.NumberFieldTransfer.BasisResidueDecoding
public import ERH.Amplification.QuarticTileDepthBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisProjectiveConv
open Shukta Finset NumberField Matrix Function DigitFiltrations PolynomialFiltrations IsGridStep
  DivisorFiltrationData SpecialLinearGroup SubspaceReduction Ext ValuedFiltration

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Real in
set_option maxHeartbeats 800000 in
open Classical in
/-- Rationality bound for the centered evaluation fiber of an integral node frame. -/
theorem exists_rational_projective_conv_approx (w : ShuktaAnalyticData L) {k : ℕ}
    (E : w.IntegralNumberFieldNodeFamily k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (off : E.IsOffDivisor ((p.1 : L), (p.2 : L))) {K B : ℝ}
    (bound : E.totalWindowRadius ≤ K) (large : K = 0 ∨ 3 ≤ K)
    (hdeg : ∑ v, w.numberFieldFiltrationDegree (E.z v) ≤ B) (mean : ∀ v, |(E.z v).slopeMoment| ≤ 2)
    (hh : ht p ≤ log E.H) :
    w.IsRat (E.evaluationFiber ((p.1 : L), (p.2 : L))).centerBySlopeMoment (K + 2 * k)
      (B + 4 * w.fieldConstant * K ^ 2 * log (2 * E.H * K)) := by
  have est := w.uniform_field_degree_estimates
  obtain ⟨hf, hd⟩ := (est.integral_evaluation_degree_bound E).2 p hp off
  have hr := bounded_slope_range_of_integral_grid $ E.convolution_fiber_has_integral_cutoff off.1
  have hm := E.generated_fiber_mean_eq_sum off.1
  erw [projective_eval_eq_affine_eval _ off] at hr hm

  refine .mono (.centerBySlopeMoment hf hr) (add_le_add bound ?_)
    (hd.trans (add_le_add hdeg ?_))
  · erw [hm]
    grw [abs_sum_le_sum_abs]
    simpa [mul_comm] using! univ.sum_le_sum fun i _ ↦ mean i
  · rcases large with rfl | h
    · have hz : E.totalWindowRadius = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast bound)
      simp [hz]
    exact quad_log_height_overhead_le (by linarith [est.hundred]) (by positivity) bound h (by exact_mod_cast E.one_le)
      (log_natCast_nonneg _) hh

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisProjectiveConv
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical Real in
/-- Public form of the rational projective-convolution approximation theorem with explicit exceptional-prime weight bound. -/
theorem exists_rational_projective_conv (w : ShuktaAnalyticData L) ω {S δ} (hS : 100 ≤ S) (hω : w.HasFiniteSupportBound ω)
    (hc : w.fieldConstant ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, integralNodeMatrices v 0 0 * (p.1 : 𝓞 L) + integralNodeMatrices v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (hScaledSizeComparison : 1 ≤ Hn) (log_node_abs_le_sq : log Hn ≤ S) (hProjectiveHeightEstimate : ht p ≤ log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.fieldConstant * (k * (R + 3)) ^ 2 * log (2 * Hn * (k * (R + 3)))) ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P ↦ ∀ hP : P ∈ w.CoordinateSubspace, ∀ nd : Fin k → OnePoint (primeFieldAlgClosure P), Function.Injective nd →
        (∀ v, mappedFirstRowForm (w.ι P hP) (integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0) → ∀ s : OnePoint (primeFieldAlgClosure P), s ∉ Set.range nd →
        (PolynomialFiltrations.toRealCoordinates s).1 * (p.2 : primeFieldAlgClosure P) = (PolynomialFiltrations.toRealCoordinates s).2 * (p.1 : primeFieldAlgClosure P) → ∀ z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F,
          dist (w.reducedSubspaceHom P x) (projectiveConv (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.reducedSubspaceHom P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).slopeMoment| := open Finset NumberField Matrix Function PolynomialFiltrations IsGridStep DivisorFiltrationData
        SpecialLinearGroup SubspaceReduction Ext ValuedFiltration GaloisProjectiveConv in by
  choose u fin grid deg near mean using fun v ↦ (hy v).discretizeLevels one_pos le_rfl
  simp at grid
  have hu v := integral_slope_bound_of_unit_grid $ grid v
  let E := boundedIntegralNodeFrame w _ hMatrixDetNeZero hap u _ hu fin _ hScaledSizeComparison hH
  have off := integral_frame_eval_point_admissible w hMatrixDetNeZero hap
    (p := (_, _)) hp.intCast hoff u _ hu
  obtain ⟨bound, large⟩ : E.totalWindowRadius ≤ k * (R + 3) ∧ (k = 0 ∨ 3 ≤ k * (R + 3)) := by
    cases k <;> simp [E, boundedIntegralNodeFrame, integral_frame_total_radius_eq]
    have hR := (hy 0).range.radius_nonneg_of_mass_one w.W.mass
    have := Nat.ceil_lt_add_one $ add_nonneg hR zero_le_two
    constructor <;> nlinarith
  have hrs := bound.trans hρ
  have hsum := univ.sum_le_sum fun i _ ↦ deg i
  simp only [mul_one] at mean
  refine ⟨_, exists_rational_projective_conv_approx w E hp off bound
    (large.imp (by rintro rfl; simp) id) hsum mean hProjectiveHeightEstimate, ?_⟩
  have est := w.uniform_field_degree_estimates
  obtain ⟨f, hf0, hbound, good⟩ := est.goodReduction E
  have dpos := lt_of_lt_of_le (by positivity) hδ
  have card := w.basis_card_cast_pos
  let g P := if h : P ∈ w.CoordinateSubspace then
    16 * E.totalWindowRadius * f (w.selectedPair P h) / δ ^ 2 else 0
  refine .mono ω (ω.exceptional_weight_le_of_log_sum g ?_ one_pos ?_)
    (exceptional_prime_ratio_le_delta hS hδ (by positivity) hrs
      (split_decay_le_half_of_card_ge hS hc card.le (est.generated_integral_le_generic_pairing.trans hc)
        (by positivity) (by norm_cast
                            omega) hrs (hsum.trans hB) (by norm_cast) log_node_abs_le_sq) hΛ) ?_
  · unfold g
    bound
  · grw (transparency := default) [← hbound $ ω.S.attach.map
      ⟨fun P ↦ w.selectedPair _ (hω P.2), by simp [Injective, ShuktaAnalyticData.selectedPair]⟩,
      ← sum_attach, sum_map, mul_sum, mul_sum, sum_div]
    gcongr with P
    simp [g, hω P.2, normalizedPrimeLogWeight]
    field_simp
    rfl

  intro P _ small hP nd inj hnd s hs cross z
  simp only [mappedFirstRowForm] at hnd
  let pr := w.selectedPair P hP
  let m i := (integralNodeMatrices i).map (w.ι P hP)
  have det i : (m i).det = 1 := det_map_eq_one_of_det_eq_one _ _ $ hMatrixDetNeZero i
  have unique i {x} := onePoint_eq_of_linear_annihilation
    (isCoprime_row ⟨m i, det i⟩ 0).ne_zero_or_ne_zero (hnd i) (y := x)
  let D : DivisorFiltrationData (w.A.res P).M _ :=
    ⟨m, fun i ↦ (det i).trans_ne one_ne_zero,
      fun i j h e ↦ h $ inj $ unique i $ by grind only [det_fin_two, map_apply],
      w.reduceFiltration pr ∘ u, E.R,
      fun i ↦ (w.res pr).reduce_preserves_finite_level $ hu i⟩

  have nz := (hp.intCast (R := primeFieldAlgClosure P)).ne_zero_or_ne_zero
  have off' : D.IsOffDivisor _ :=
    ⟨mt Prod.mk_eq_zero.mp $ not_and_or.mpr nz,
      fun i h ↦ hs ⟨i, unique i $ by
        grind only [DivisorFiltrationData.windowLogLinearForm]⟩⟩
  have key := (good pr D ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩).2 (p.1, p.2) $
    by simpa

  simp [g, hP, ShuktaAnalyticData.reducedSubspaceHom, NumberFieldLocalShuktaData.reduceFiltration,
    reduce_filtration_center_eq] at key small ⊢
  field_simp at small
  have lip := dist_projective_conv_le P (univ.image nd) (extend nd D.z z) z s
  rw [projective_conv_eq_divisor_fiber _ _ _ _ D nd (by simp) hnd
    (by simp [inj.extend_apply]),
    frame_eval_eq_of_cross_mul_eq _ (projective_point_rep_ne_zero _) off' cross,
    sum_image inj.injOn] at lip
  rw [add_comm _ δ]
  refine le_trans (dist_triangle ..) $ add_le_add
    (le_trans (centered_dist_le_dist (total_valuation_eq_one _) ..) $
      le_trans (dist_triangle ..) $ add_le_add
        (le_of_sq_le_sq (le_trans key ?_) dpos.le) (le_trans lip ?_)) ?_
  · nlinarith
  · simpa [inj.extend_apply, sum_add_distrib, add_comm, mul_comm] using!
      univ.sum_le_sum fun i _ ↦ le_trans (dist_triangle _ _ (z (nd i))) $
        add_le_add_left (le_trans (w.reduceFiltration_inner_eq pr ..) $ near i) _
  · rw [dist_centered_eq_abs_mean, degree_projective_conv, sum_image inj.injOn]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.RationalFiltrationBounds

theorem total_degree_cost_le {G e N c : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hSampleBudgetLeGrowth : 10 * N ≤ G) (hc0 : 0 ≤ c) (hc : c ≤ G) :
    e * (N * G + c * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) ≤ G ^ 7 := by
  set M := N * (G + 2)
  have hng : N ≤ G := by linarith
  have hm : M ≤ 2 * G ^ 2 := by nlinarith
  grw [Real.log_le_self (by positivity)]
  calc
    _ = e * (N * G) + 2 * c * N * M ^ 2 := by field_simp
    _ ≤ _ := by
      have h : e ≤ 1 := by linarith
      grw [h, hng, hc, hm]
      nlinarith only [show G ^ 2 ≤ G ^ 6 by bound, show 9 * G ^ 6 ≤ G * G ^ 6 by bound]

/-- Bounds the scaled degree defect quotient by the prime weight parameter. -/
theorem degree_defect_div_error_cube_le_lambda {G e N Λ d I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hSampleBudgetLeGrowth : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ G) (hI0 : 0 ≤ I)
    (hI : e * I ≤ G ^ 7) :
    d * (8 * (N * (G + 2)) * N ^ 3 * I) / (e / 4) ^ 3 ≤ Λ := by
  let Q := G / e
  have hg : G ≤ Q := by dsimp [Q]; bound
  have heq : 1 / e ≤ Q := by dsimp [Q]; bound
  have hi : I ≤ G ^ 7 / e := (le_div_iff₀ he).2 (mul_comm I e ▸ hI)
  grw [hd, show N * (G + 2) ≤ 2 * G ^ 2 by nlinarith, show N ≤ G by linarith, hi]
  calc
    _ = 1024 * G ^ 13 * (1 / e) ^ 4 := by ring
    _ ≤ 1024 * Q ^ 17 := by grw [hg, heq]; linarith
    _ ≤ Λ := (ScalePowerBounds.const_mul_pow_le_of_gap_bound (hG.trans hg)
      (show 17 ≤ 20 by decide) (by norm_num)).trans hΛ

private theorem weighted_ratio_le {e U Λ d x a b : ℝ} (he : e ≠ 0) (hU : U ≠ 0) (ha : a ≠ 0) (hΛ : 0 < Λ)
    (h : a * d * U * (1 / e) ^ 2 * x ≤ b * Λ) : d * x / (e ^ 2 / (a * U) * Λ) ≤ b := by
  convert (div_le_iff₀ hΛ).2 h using 1
  field_simp

open Real in
/-- Bounds the exceptional prime weight ratio by one tenth under scale hypotheses. -/
theorem exceptional_weight_ratio_le_tenth {G e N Λ B d c I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hSampleBudgetLeGrowth : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hB : B ^ 2 ≤ Λ) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ G)
    (hc0 : 0 ≤ c) (hc : c ≤ G) (hI0 : 0 ≤ I) (hI : e * I ≤ G ^ 7) :
    d * (B + I + c * (2 * (N * (G + 2)) + 1) * (2 * (2 * (N * (G + 2)) + 1) / (e / 64))) /
      (e ^ 2 / (512 * (2 * (N * (G + 2)) + 1)) * Λ) ≤ 1 / 10 := by
  set Q := G / e
  set U := 2 * (N * (G + 2)) + 1
  set W := c * U * (2 * U / (e / 64))
  have hg : G ≤ Q := by bound
  have h100 : 100 ≤ Q := by linarith
  have hq : 1 ≤ Q := by linarith
  have heq : 1 / e ≤ Q := by bound
  have hU : U ≤ Q ^ 2 := by
    nlinarith
  have hΛ0 := (pow_pos (by positivity) 20).trans_le hΛ
  set s := sqrt Λ
  have hs : Q ^ 10 ≤ s := le_sqrt_of_sq_le (by linarith)
  have hi : I ≤ Q ^ 8 := by
    grw [show I ≤ G ^ 7 / e from (le_div_iff₀ he).2 (mul_comm I e ▸ hI), div_eq_mul_one_div, hg, heq]
    linarith
  have hw : W ≤ Q ^ 8 := by
    grw [show W = 128 * c * U ^ 2 * (1 / e) by ring, hc.trans hg, hU, heq]
    linear_combination ScalePowerBounds.const_mul_pow_le_of_gap_bound (C := 128) h100
      (show 6 ≤ 8 by decide) (by norm_num)
  have hsum : B + I + W ≤ 3 * s := by
    have h8 : Q ^ 8 ≤ s := (pow_le_pow_right₀ hq (by decide)).trans hs
    linarith [(le_abs_self B).trans (abs_le_sqrt hB)]
  have hC : 15360 * d * U * (1 / e) ^ 2 ≤ s := by
    grw [hd.trans hg, hU, heq]
    linear_combination (ScalePowerBounds.const_mul_pow_le_of_gap_bound (C := 15360) h100
      (show 5 ≤ 10 by decide) (by norm_num)).trans hs
  apply weighted_ratio_le he.ne' (by positivity) (by norm_num) hΛ0
  nlinarith only [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 15360 * d * U * (1 / e) ^ 2),
    mul_le_mul_of_nonneg_right hC (sqrt_nonneg Λ), sq_sqrt hΛ0.le]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.RationalFiltrationBounds
open scoped NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Predicate characterizing cone elements realized by finitely supported partition filtrations. -/
def IsFiniteSupportFiltrationImage (h : NumberFieldLocalShuktaData L) (u : h.W.M.F) : Prop := ∃ x : IndexedPartitionFiltration RichIndex, x.HasFiniteFiltrationSupport ∧ h.W.F x = u

/-- Predicate asserting that place embeddings preserve distances between centered images of finitely supported partition filtrations. -/
def HasIsometricPartitionEmbedding (h : NumberFieldLocalShuktaData L) : Prop :=
  ∀ (p : LiftedFiltration L) (x x' : IndexedPartitionFiltration RichIndex), x.HasFiniteFiltrationSupport → x'.HasFiniteFiltrationSupport →
    dist ((h.toPlaceEmbedding p).centeredFiltrationLift (h.W.F x)) ((h.toPlaceEmbedding p).centeredFiltrationLift (h.W.F x')) = dist (h.W.F x).centerBySlopeMoment (h.W.F x').centerBySlopeMoment

/-- Every number-field local Shukta datum embeds finitely supported partition filtrations isometrically at all lifted places. -/
theorem isometric_place_embedding_on_partitions (h : NumberFieldLocalShuktaData L) : HasIsometricPartitionEmbedding h := fun p _ _ hx hx' ↦
  h.dist_place_realizations_eq_centered p hx hx'

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped ENNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

/-- Upper-triangular two-by-two unipotent matrix with off-diagonal entry -u. -/
def upperUnipotentShearMatrix {O : Type} [CommRing O] (u : O) : Matrix (Fin 2) (Fin 2) O := !![1, -u; 0, 1]

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

/-- Infimum over levels of the local relative lattice defect along (s, 1) with tensor-power error E. -/
def infimalLocalShearDefect (𝔟 : SaturatedGradedFamily M) (s : O) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, (B.T.rel (B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1)))
    (B.ofComparison (homogeneousEvaluationMatrix (s, 1) e) (B.localSubspaceOrderHom (𝔟.b e)) ⊔ B.T.approx_tensor_pow E (B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))))).toReal

end PrimeLocalScalarExtension
end ShuktaAnalysis.Field
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ModulusSplittingScales
open ShuktaAnalysis.TwoStageScaleEstimates

open Real in
/-- Splits a large modulus q into coarse and intermediate factors satisfying two-stage scale inequalities. -/
theorem exists_modulus_splitting_factors {T β baseFactorW τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ β) (hYPowLower : 1 ≤ baseFactorW)
    (hq : baseFactorW * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ q)
    (hLogModulusLeTime : log q ≤ T) (hP : P ≤ T ^ 3) (hτ : β⁻¹ ≤ τ)
    (hUnitHeightBound : T ^ 41 ≤ h) (hScaledWindowGeHundred : (h : ℝ) ≤ 2 * T ^ 41) :
    ∃ coarseQuotientD limitMatchingWitness : ℕ, 1 ≤ coarseQuotientD ∧ 1 ≤ limitMatchingWitness ∧ (limitMatchingWitness : ℝ) * T ^ 41 ≤ q ∧ (q : ℝ) ≤ 2 * coarseQuotientD * T ^ (12 * cS + 265) ∧
      P * h * coarseQuotientD * T ^ 41 ≤ q ∧
      baseFactorW * (β * T ^ 3) ^ cS ≤ ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ∧ ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ limitMatchingWitness ∧
      4 * P * ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * limitMatchingWitness ∧
      4 * baseFactorW ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ∧
      baseFactorW * (β * T) ^ ch ≤ (limitMatchingWitness : ℝ) ∧ (limitMatchingWitness : ℝ) ≤ exp T ∧
      baseFactorW * (β * T) ^ ch ≤ ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ∧ ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ≤ exp T ∧
      10 * baseFactorW ≤ min τ (T ^ (12 * cS + 130))⁻¹ * limitMatchingWitness ∧
      10 * baseFactorW ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ∧
      10 * baseFactorW ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      (limitMatchingWitness : ℝ) ≤ q ∧ ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ≤ q := by
  have ht1 : 1 ≤ T := by linarith
  set k := 12 * cS + 265 with hk
  set E := 41 * ch + 120 * cS + 1759 with hE
  have hb := (one_le_pow₀ ht1).trans hβ
  set B := β * T with hB
  set Z := baseFactorW * B ^ E with hZ
  clear_value k E B Z
  have htB : T ≤ B := by nlinarith
  have hB1 := ht1.trans htB
  have hz : 1 ≤ Z := by bound
  have hprod : Z * T ^ k * T ^ 41 ≤ q := by
    grw [htB, htB]
    simp only [hZ, mul_assoc, ← pow_add]
    convert hq using 3 <;> omega
  have rounding {a b : ℕ} (hb : b ≠ 0) (hab : Z * T ^ a * T ^ b ≤ q) :
      ∃ n : ℕ, Z ≤ n ∧ (n : ℝ) * T ^ a ≤ q ∧ (q : ℝ) ≤ 2 * n * T ^ a := by
    have hx : 0 < T ^ a := by positivity
    set x := (q : ℝ) / T ^ a
    have hZx : 2 * Z ≤ x := by
      rw [le_div_iff₀ hx, mul_rotate]
      grw [((by linarith : 2 ≤ T).trans (le_self_pow₀ ht1 hb)), hab]
    have hd := Nat.lt_floor_add_one x
    exact ⟨_, by linarith, (le_div_iff₀ hx).1 (Nat.floor_le (by positivity)), (div_le_iff₀ hx).1 (by linarith)⟩
  obtain ⟨D, hDz, hD, hD'⟩ := rounding (by decide : 41 ≠ 0) hprod
  obtain ⟨U, hUz, hU, hU'⟩ := rounding (by omega : k ≠ 0) (by rwa [mul_right_comm])
  have h411 : 1 ≤ T ^ 41 := one_le_pow₀ ht1
  have hh := h411.trans hUnitHeightBound
  have bounds {X : ℝ} (hx : Z ≤ X) :=
    factor_mul_pow_bounds_of_large_exp hT hb hB hτ hYPowLower hE.ge (hZ ▸ hx)
  obtain ⟨-, u2, -, u4⟩ := bounds hUz
  obtain ⟨d1, d2, d3, d4⟩ := bounds (hDz.trans (by bound : (D : ℝ) ≤ D * (h : ℝ) ^ 2))
  have hmargin {a b : ℕ} {c X : ℝ} (hc : c ≤ T) (hab : a < b) (hx : (D : ℝ) * T ^ b ≤ X) :
      (D : ℝ) * (c * T ^ a) ≤ X :=
    hx.trans' (by grw [hc, ← pow_succ']
                  bound)
  have hu : (D : ℝ) * T ^ (12 * cS + 224) ≤ 2 * U := by
    apply le_of_mul_le_mul_right _ (show 0 < T ^ 41 by positivity)
    rw [mul_assoc, ← pow_add, ← hk]
    linarith
  have hh2 : (h : ℝ) ^ 2 ≤ 4 * T ^ 82 := by nlinarith
  have p1 : P * h * D * T ^ 41 ≤ q := by
    grw [hP, hScaledWindowGeHundred]
    linear_combination hmargin (a := 85) (by linarith : (2 : ℝ) ≤ T) (by omega) hD
  have p2 : (D : ℝ) * h ^ 2 * (T ^ 3) ^ cS ≤ U := by
    grw [hh2]
    linear_combination hmargin (a := 82 + 3 * cS) (by linarith : (8 : ℝ) ≤ T) (by omega) hu / 2
  have p3 : 4 * P * ((D : ℝ) * h ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    grw [hP, hh2]
    linear_combination hmargin (a := 12 * cS + 209) (by linarith : (32 : ℝ) ≤ T) (by omega) hu / 2
  have p4 : (D : ℝ) * h ^ 2 ≤ U := le_trans (by bound) p2
  have p5 := (le_mul_of_one_le_right (by positivity) h411).trans hU
  have hexp := (log_le_iff_le_exp (zero_lt_one.trans_le ((hz.trans hUz).trans p5))).1 hLogModulusLeTime
  refine ⟨D, U, by exact_mod_cast hz.trans hDz, by exact_mod_cast hz.trans hUz, hU, hD', ?_⟩
  grind

theorem field_boxLift_lambda_and_error_bounds {T β Λ d fieldConstant : ℝ} {ch cS N : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (hΛ : (β * T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) ≤ Λ)
    (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ 3 * T) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ T) (hUniformConstantNonneg : 0 ≤ fieldConstant) (data_const_le_T : fieldConstant ≤ T) :
    d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + fieldConstant * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) / ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 ≤ Λ ∧
    N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ 1 / 10 ∧
    41 * N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ (T ^ (3 * cS + 3))⁻¹ ∧
    2 * (N * (T ^ ch + 2)) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) ∧
    N * (β * T ^ ch) + fieldConstant * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := boxLift_lambda_and_error_bounds hT hβ hΛ hN1 hN
  have ht : 1 ≤ T := by linarith
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set r := T ^ ch
  set R := T ^ (ch + 2)
  set e := (T ^ (3 * cS + 30))⁻¹
  have hr : r ≤ R := by bound
  have hr1 : 1 ≤ r := one_le_pow₀ ht
  have htR : T * (r + 2) ≤ R + 2 := by
    have : R = r * T ^ 2 := pow_add ..
    nlinarith
  have hdR : d * (r + 2) ≤ R + 2 := by nlinarith
  have hcR : fieldConstant * (r + 2) ≤ 2000 * (R + 2) := by nlinarith
  let g (x : ℝ) := Real.log (2 * (N * (x + 2)) / e)
  have hg : 0 ≤ g r := Real.log_nonneg (by rw [div_inv_eq_mul]
                                           bound)
  let I (c x : ℝ) := (N : ℝ) * (β * x) + c * N * (N * (x + 2)) * g x
  have eq (c x : ℝ) : c * N * (N * (x + 2)) = c * (x + 2) * (N : ℝ) ^ 2 := by ring
  have hIJ : I fieldConstant r ≤ I 2000 R := by
    simp [I, eq, g]
    gcongr
  refine ⟨le_trans ?_ h1, h2, h3, le_trans (by gcongr) h4, hIJ.trans h5⟩
  gcongr 1
  linear_combination (8 * (N : ℝ) ^ 4) * mul_le_mul hdR hIJ (by positivity) (by positivity)

open scoped NNReal BigOperators NumberField
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field ShuktaAnalysis.TwoStageScaleEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Upgrades a digit pattern lift family to an approximate projective pair sharing the same lift map. -/
theorem exists_projectivePair_of_patternLift (w : ShuktaAnalyticData L) sc {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ} (ζ : w.DigitPatternLiftFamily sc.ω β q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he : e ≤ sc.e) (hτ : sc.τ ≤ τ) (hε : ε ≤ sc.e) (hTorsionOrPointwiseSum : w.HasFiniteSupportBound sc.ω) (hs : IsBoundedDecreasingDigitProfile sc.n a)
    (hl : ∀ m μ, a m μ ≤ 1) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (hCoordinateApproximation : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) (log_node_abs_le_sq : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J : w.HasApproximateProjectivePair sc β q a, J.Y = ζ.Y := by
  rcases ζ.mono w hR hB he hτ hε with ⟨ζ', e⟩
  exact ⟨⟨ζ', hTorsionOrPointwiseSum, hs, hl, hsupp, hCoordinateApproximation, log_node_abs_le_sq⟩, e⟩

theorem mul_pow_le_d_mul_pow_add_two {d Y B : ℝ} {k : ℕ} (hd : 1 ≤ d) (hY : 0 ≤ Y) (hB : 1 ≤ B) :
    Y * B ^ k ≤ d * Y * B ^ (k + 2) := by
  grw [← hd, one_mul]
  bound

/-- Refined analytic scale package with cubed temperature parameter sc.T ^ 3 for shear-invariance subproblems. -/
def cubedScaleParams (sc : DigitApproximationScales) (g : IsScaledIntegral) cS ch (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : DigitApproximationScales where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  has_bounded_filtration_support := sc.has_bounded_filtration_support
  one_le_digit_depth := sc.one_le_digit_depth
  depth_mul_log_endpoint_le := sc.depth_mul_log_endpoint_le.trans (card_mul_le_cubic_budget sc.hundred_le_scale)
  hundred_le_scale := sc.hundred_le_scale.trans (card_mul_le_cubic_budget sc.hundred_le_scale)
  scale_le_size_bound := by
    have := (two_mul_and_cube_le_beta_mul_pow sc.hundred_le_scale hβ (2 * ch + 3 * cS + 37)).2
    simp_all
  entropy_drop_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_scale]) _)
  error_le_scale_bound := inv_pow_three_cS_add_three_le sc.hundred_le_scale cS
  mismatch_tolerance_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_scale]) _)
  mismatch_le_error_ratio_pow := inv_pow_four_mul_le_div_cube_pow sc.hundred_le_scale cS
  weight_normalizer_ge_error_ratio := hΛ

/-- Refined analytic scale package with doubled temperature parameter 2 * sc.T and error (sc.T ^ 30)⁻¹. -/
def doubledScaleParams (sc : DigitApproximationScales) (g : IsScaledIntegral) cS ch (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : DigitApproximationScales where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  has_bounded_filtration_support := sc.has_bounded_filtration_support
  one_le_digit_depth := sc.one_le_digit_depth
  depth_mul_log_endpoint_le := sc.depth_mul_log_endpoint_le.trans (by linarith [sc.hundred_le_scale])
  hundred_le_scale := by linarith [sc.hundred_le_scale]
  scale_le_size_bound := by
    have := (two_mul_and_cube_le_beta_mul_pow sc.hundred_le_scale hβ (2 * ch + 3 * cS + 37)).1
    simp_all
  entropy_drop_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_scale]) _)
  error_le_scale_bound := (inv_pow_thirty_and_twelve_cS_le sc.hundred_le_scale cS).1
  mismatch_tolerance_pos := lt_min sc.mismatch_tolerance_pos (inv_pos.2 (pow_pos (by linarith [sc.hundred_le_scale]) _))
  mismatch_le_error_ratio_pow := (min_le_right _ _).trans (inv_pow_thirty_and_twelve_cS_le sc.hundred_le_scale cS).2
  weight_normalizer_ge_error_ratio := hΛ

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ModulusSplittingScales
end
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem replication_fixed_box_cone {h : NumberFieldLocalShuktaData L} {Γ : Type} (Z : DigitSampleSpace → Γ) :
    IsBoxCone {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable Z y} := by
  let K := (fixed_over_variable_is_closed_cone (X := h.W.M.F) Z).1
  obtain ⟨-, hb, hs⟩ := h.replication_bound_smul_box
  exact ⟨⟨DigitCombination.replication_bound_zero, K.zero⟩,
    fun a x hx ↦ ⟨hs a x hx.1, K.smul a x hx.2⟩,
    fun x hx y hy ↦ ⟨hb x y hx.1 hy.1, K.box x hx.2 y hy.2⟩⟩

open Finset in
/-- Establishes Pythagorean distance, additive cone pairing, and box-sum distributivity for families supported on independent coordinates. -/
theorem finset_box_dist_sq_and_pairing_eq_sum (h : NumberFieldLocalShuktaData L) {σ : Type} [Fintype σ] {Γ : σ → Type} {indepCoords : ∀ α, DigitSampleSpace → Γ α} (hI : IsIndependentDigitFamily indepCoords)
    {x x' : σ → h.W.M.F} (hx : ∀ α, IsFixedOverVariable (indepCoords α) (x α) ∧ IsNonpositiveOnFixedPoints (x α))
    (hx' : ∀ α, IsFixedOverVariable (indepCoords α) (x' α) ∧ IsNonpositiveOnFixedPoints (x' α)) :
    dist (finsetBoxFold univ x) (finsetBoxFold univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      conePairing (finsetBoxFold univ x) (finsetBoxFold univ x') = ∑ α, conePairing (x α) (x' α) ∧
      finsetBoxFold univ x ⊞₂ finsetBoxFold univ x' = finsetBoxFold univ fun α ↦ x α ⊞₂ x' α := by
  haveI := h.extended_filtered_system_is_dense
  simpa using (finset_box_independent_cones hI (DigitProbability.indep_const_of_local
    (Loc.indexedSubspaceProduct hI.1)) (fun α ↦ replication_fixed_box_cone (indepCoords α)) (fun _ _ hy ↦ hy)
    (fun α ↦ (hx α).symm) (fun α ↦ (hx' α).symm)
    (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _) (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)).2

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

theorem IsFiniteSupportFiltrationImage.smul {u : h.W.M.F} (hu : IsFiniteSupportFiltrationImage h u) (t : ℝ≥0) : IsFiniteSupportFiltrationImage h (t • u) := by
  obtain ⟨x, hx, rfl⟩ := hu
  by_cases ht : t = 0
  · exact ⟨IndexedPartitionFiltration.inducedConstruction, ⟨∅, IndexedPartitionFiltration.isSupported_zeroFiltration⟩,
      by simpa [ht] using h.W.realization_zero_test_function⟩
  · let ⟨I, hI⟩ := hx
    exact ⟨_, ⟨I, hI.scaleFiltration (by positivity)⟩, h.W.scale t x ht ⟨I, hI⟩⟩

theorem IsFiniteSupportFiltrationImage.normalizationIso (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {u u'} (hu : IsFiniteSupportFiltrationImage h u) (hu' : IsFiniteSupportFiltrationImage h u') :
    dist ((h.toPlaceEmbedding p).centeredFiltrationLift u) ((h.toPlaceEmbedding p).centeredFiltrationLift u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  simpa only [center_eq_self_of_slope_moment_zero (h.W.realization_mean_zero_and_norm hx).1,
    center_eq_self_of_slope_moment_zero (h.W.realization_mean_zero_and_norm hx').1] using! hI p x x' hx hx' 

/-- Opposite finite support images give opposite centered lifts at the selected place. -/
theorem IsFiniteSupportFiltrationImage.centered_lifts_opposite_of_finite_support (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {u u'} (hu : IsFiniteSupportFiltrationImage h u)
    (hu' : IsFiniteSupportFiltrationImage h u') (t : ℝ≥0) :
    dist ((h.toPlaceEmbedding p).centeredFiltrationLift (t • u)) ((h.toPlaceEmbedding p).centeredFiltrationLift (t • u')) = t * dist u u' := by
  rw [(hu.smul t).normalizationIso hI p (hu'.smul t), dist_scale_cone_points]

private theorem place_pairing_smul (p : LiftedFiltration L) (g : DigitRenamingGroup) (y x : h.W.M.F) :
    (h.toPlaceEmbedding p).b (g • y) ((h.toPlaceEmbedding p).centeredFiltrationLift (g • x)) =
      (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift x) := by
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration,
    h.ultralimit_projection_equivariant, h.ultralimit_pairing_equivariant]

open Finset in
theorem exists_disjoint_sum_of_renamed_inputs (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {Γ Δ : Type} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Indep Z Z') {z : h.W.M.F} (hz : IsFiniteSupportFiltrationImage h z) (hu : IsFixedOverVariable Z z) {x : h.W.M.F} (hx : IsFixedOverVariable Z' x)
    (hx0 : x.slopeMoment = 0) : integratedDegreeDefect (h.toPlaceEmbedding p) z x = 0 := by
  obtain ⟨a, ha, rfl⟩ := hz
  haveI := h.extended_filtered_system_is_dense
  refine le_antisymm ?_ (reduction_rank_gain_nonneg _ (h.W.realization_mean_zero_and_norm ha).1 hx0)
  rw [integratedDegreeDefect, pairing_eq_zero_of_indep integerNodeProjectiveConv (admissible_realization_replication_bound ha) hu hx, sub_zero]
  classical
  obtain ⟨g, I₀, shiftedLiftPair, hIJ, hA, hJ⟩ := StabilizerProjection.exists_disjoint_support_realization integerNodeProjectiveConv
  let A := a.move g.1
  let Y := g • x
  have hF := smul_realization_eq_realization_move (W := h.W) g ha
  have hY := (hx.smul g).fixed_off_of_depends_on hJ
  have hY0 := (law_mean_invariant_under_action (W := h.W) g x).2.trans hx0
  rw [← place_pairing_smul p g, hF]
  let f := h.W.F
  let v := h.toPlaceEmbedding p
  let n := v.centeredFiltrationLift Y
  let b := v.b (f A) n
  change b ≤ 0
  obtain ⟨I, haI⟩ := ha.move g.2
  obtain ⟨g₀, J, hJ, hg₀, ha'⟩ := norm_move_eq_of_disjoint_support haI (I \ I₀) (I ∪ I₀ ∪ shiftedLiftPair) (by grind)
  simp only [disjoint_union_right] at hJ
  let a' := A.move g₀.1
  have hF :=
    (smul_realization_eq_realization_move g₀ ⟨I, haI⟩).symm.trans
      ((hF ▸ (hu.smul g).fixed_off_of_depends_on hA) g₀ _ hg₀ (by grind [disjoint_union_right, disjoint_sdiff]))
  set I' := (I \ (I \ I₀)) ∪ J
  have hI' : Disjoint I' shiftedLiftPair :=
    disjoint_union_left.2 ⟨hIJ.mono_left (by simp), hJ.1.2⟩
  have hvol := (v.centered_lift_metric_and_slope Y Y).2.1
  have hz {q I} (hq : IndexedPartitionFiltration.IsSupportedFiltration q I) :=
    (h.W.realization_mean_zero_and_norm ⟨I, hq⟩).1
  have key (N : ℕ) (hN : 1 ≤ N) : ∃ (q : IndexedPartitionFiltration RichIndex) (K : Finset RichIndex),
      q.IsSupportedFiltration K ∧
        radialNorm (f q) ^ 2 = N * radialNorm (f A) ^ 2 ∧ N * b ≤ v.b (f q) n := by
    induction N, hN using Nat.le_induction with
    | base =>
      grind
    | succ N hN ih =>
      obtain ⟨q, K, hq, hnorm, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hc⟩ := norm_move_eq_of_disjoint_support ha' I' (I' ∪ K ∪ shiftedLiftPair) (by grind)
      simp at hc
      simp only [disjoint_union_right] at hJ'
      have hJK := hJ'.1.1.2.symm
      have hgx : g • Y = Y := hY g _ hg (by grind [disjoint_union_right])
      let u := f (a'.move g.1)
      have hu' : u = g • f A :=
        (smul_realization_eq_realization_move g ⟨I', ha'⟩).symm.trans (congrArg (g • ·) hF)
      have hn' : radialNorm u = radialNorm (f A) := by
        unfold radialNorm
        rw [hu', ← dist_smul g (f A) 0, digit_smul_zero]
      refine ⟨q.add _, K ∪ J', hq.add hc hJK, ?_⟩
      have eadd : f (q.add (a'.move g.1)) = f q ⊞₂ u := h.W.add K J' q _ hq hc hJK
      rw [eadd]
      constructor
      · have ho : conePairing (f q) u = 0 := h.W.realizations_orthogonal_of_disjoint hq hc hJK
        simp [radial_norm_sq_box, ho, hnorm, hn', add_mul]
      · have hs := centered_lift_pairing_of_ray_bounds v (hz hq) (hz hc)
          (IsFiniteSupportFiltrationImage.centered_lifts_opposite_of_finite_support hI p
            ⟨q, ⟨K, hq⟩, rfl⟩ ⟨_, ⟨J', hc⟩, rfl⟩) hvol
        have hbu : v.b u n = b := by
          simpa only [hu', hgx] using! place_pairing_smul p g (f A) Y
        grind
  refine nonpos_of_linear_le_sqrt (D := radialNorm (f A) * radialNorm Y) fun N hN ↦ ?_
  obtain ⟨q, K, hq, hn, hb⟩ := key N hN
  have hn' : radialNorm (f q) = √(N : ℝ) * radialNorm (f A) := by
    simpa only [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (radial_norm_nonneg _)] using congrArg Real.sqrt hn
  have habs := v.abs_busemann_le_norm_mul_dist (f q) (v.centeredFiltrationLift Y)
  rw [v.dist_centered_lift_origin,
    center_eq_self_of_slope_moment_zero (hz hq), center_eq_self_of_slope_moment_zero hY0, hn'] at habs
  grind

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {Γ Δ : Type}

/-- Independent inputs give a pairing comparison at the chosen place. -/
theorem place_pairing_of_independent_inputs (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep Z Z')
    {a : IndexedPartitionFiltration RichIndex} (ha : a.HasFiniteFiltrationSupport) (hu : IsFixedOverVariable Z (h.W.F a)) {x : h.W.M.F} (hx : IsFixedOverVariable Z' x) (hx0 : x.slopeMoment = 0)
    {y : h.W.M.F} (hy : y.slopeMoment = 0) :
    (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift x) + conePairing y (h.W.F a) ≤ (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (x ⊞₂ h.W.F a)) := by
  simpa [exists_disjoint_sum_of_renamed_inputs hI p integerNodeProjectiveConv ⟨a, ha, rfl⟩ hu hx hx0] using
    dist_lift_geodesic_le_of_defect (h.toPlaceEmbedding p) hy hx0 (h.W.realization_mean_zero_and_norm ha).1

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

theorem IsFiniteSupportFiltrationImage.slope_moment_zero {u : h.W.M.F} (hu : IsFiniteSupportFiltrationImage h u) : u.slopeMoment = 0 := match hu with
  | ⟨_, hx, e⟩ => e ▸ (h.W.realization_mean_zero_and_norm hx).1

theorem IsFiniteSupportFiltrationImage.replication_bound {u : h.W.M.F} (hu : IsFiniteSupportFiltrationImage h u) : IsNonpositiveOnFixedPoints u := match hu with
  | ⟨_, hx, e⟩ => e ▸ admissible_realization_replication_bound hx

theorem finite_support_image_of_local_expansion {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) : IsFiniteSupportFiltrationImage h (kernelPartitionFiltration h.W Z) := ⟨_, kernel_partition_admissible_of_local integerNodeProjectiveConv, rfl⟩

theorem finite_support_image_negate_input (B : DigitBlock) : IsFiniteSupportFiltrationImage h (B.negateInput h.W) := ⟨_, (digit_complement_input_admissible B.I).move B.g.2,
  (smul_realization_eq_realization_move B.g (digit_complement_input_admissible B.I)).symm⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open DigitBlock in
/-- Shearing and switching locally uniform inputs transfer a cone pairing lower bound to the pairing at the chosen place. -/
theorem place_pairing_lower_bound_of_shear {h : NumberFieldLocalShuktaData L} (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {Γ baseLabelType auxiliaryLabelType baseInputType quotientLabelType blockLabelType : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype baseLabelType] [Fintype auxiliaryLabelType] [Fintype baseInputType] [Fintype quotientLabelType] [Fintype blockLabelType]
    (m : (DigitSampleSpace → Γ) → h.W.M.F) (hm : IsEquivariantReplicationFamily m) {s : ℝ≥0} (hle : Le m fun E ↦ s • kernelPartitionFiltration h.W E)
    (hmp : ∀ E, IsLocallyUniform E → IsFiniteSupportFiltrationImage h (m E)) (shearFiltrationMap : (DigitSampleSpace → Γ) → h.W.M.F) (hTermBudgetBounds : Eqv shearFiltrationMap)
    (hShearImageReplicationBound : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (shearFiltrationMap E))
    (Z : DigitSampleSpace → Γ) (G : DigitSampleSpace → baseLabelType) (Y₀ : DigitSampleSpace → auxiliaryLabelType) (U : DigitSampleSpace → baseInputType) (tripleDifferenceQuotient : DigitSampleSpace → quotientLabelType) (W : DigitSampleSpace → blockLabelType)
    (hNoiseBaseAuxJointUniform : IsLocallyUniform (commonRefinement Z (commonRefinement G Y₀))) (hZU : IsLocallyUniform (commonRefinement Z (commonRefinement U (commonRefinement tripleDifferenceQuotient W)))) (hBaseDeterminedByBaseLabel : IsDeterminedBy U G)
    (hDifferenceQuotientIdentity : IsDeterminedBy tripleDifferenceQuotient (commonRefinement G Y₀)) (hW : IsDeterminedBy W (commonRefinement G Y₀))
    {hCompShiftU e₀ quotientFiltration movedQuotientFiltration targetQuotientFiltration : h.W.M.F} (heU : IsFixedOverVariable U hCompShiftU) (he₀ : IsFixedOverVariable (commonRefinement U tripleDifferenceQuotient) e₀) (hQuotientFiltrationFixed : IsFixedOverVariable tripleDifferenceQuotient quotientFiltration)
    (hMovedQuotientFixedOverBlockPair : IsFixedOverVariable (commonRefinement tripleDifferenceQuotient W) movedQuotientFiltration) (hTargetQuotientFixedOverBaseLabel : IsFixedOverVariable G targetQuotientFiltration) (hBaseShiftCenteredOnFixedPoints : IsNonpositiveOnFixedPoints hCompShiftU) (hInitialCenteredOnFixedPoints : IsNonpositiveOnFixedPoints e₀)
    (hQuotientCenteredOnFixedPoints : IsNonpositiveOnFixedPoints quotientFiltration) (hMovedBoxCenteredOnFixedPoints : IsNonpositiveOnFixedPoints movedQuotientFiltration) (hTargetBoxCenteredOnFixedPoints : IsNonpositiveOnFixedPoints targetQuotientFiltration)
    (κ : baseInputType × quotientLabelType → Γ) (κ' : baseLabelType → Γ) (σ : DigitRenamingGroup) (hActionFixesShiftInput : renameDigits σ Z = Z) (hSwitchFixesBaseInput : renameDigits σ U = U) (hSwitchRenamesBlockInput : renameDigits σ W = W)
    (hShiftActionFormula : σ • quotientFiltration = movedQuotientFiltration) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((h.toPlaceEmbedding p).centeredFiltrationLift (hCompShiftU ⊞₂ quotientFiltration)) ((h.toPlaceEmbedding p).centeredFiltrationLift (e₀ ⊞₂ quotientFiltration)) ≤ η)
    (hInitialShearPairingLowerBound : γ₁ ≤ conePairing (shearFiltrationMap fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) ((e₀ ⊞₂ quotientFiltration) ⊞₂ m Z))
    (ho : dist (shearFiltrationMap (renameDigits σ fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) ⊞₂ kernelPartitionFiltration h.W W)
      (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) ⊞₂ kernelPartitionFiltration h.W W) ≤ o)
    (ho' : dist movedQuotientFiltration targetQuotientFiltration ≤ o') (hMovedQuotientNegatePairingLower : ∀ B : DigitBlock, B.Is W → -γ₂ ≤ conePairing movedQuotientFiltration (B.negateInput h.W))
    (hShiftNonneg : radialNorm ((hCompShiftU ⊞₂ movedQuotientFiltration) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - radialNorm (shearFiltrationMap fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) * (η + o') - o * ϱ ≤
      (h.toPlaceEmbedding p).b (shearFiltrationMap fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))
        ((h.toPlaceEmbedding p).centeredFiltrationLift (m (fun ω ↦ Z ω + κ' (G ω)) ⊞₂ ((hCompShiftU ⊞₂ targetQuotientFiltration) ⊞₂ s • kernelPartitionFiltration h.W G))) := by
  classical
  haveI := h.extended_filtered_system_is_dense
  let A := commonRefinement U tripleDifferenceQuotient
  let H := commonRefinement Z A
  let J := commonRefinement G Y₀
  set X := fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)
  set y := shearFiltrationMap X with hy
  set yσ := shearFiltrationMap (renameDigits σ X) with hyσ
  let v := h.toPlaceEmbedding p
  let l := v.centeredFiltrationLift
  let b (a x : h.W.M.F) := v.b a (l x)
  change _ ≤ b y _
  obtain ⟨hZ, hUQW, hI'⟩ := locally_uniform_pair_iff.1 hZU
  obtain ⟨-, hGY, hJ⟩ := locally_uniform_pair_iff.1 hNoiseBaseAuxJointUniform
  have fst := @StabilizerProjection.indep_right_fst_of_joint
  have hZG := fst hJ
  obtain ⟨-, hQW, hU⟩ := locally_uniform_pair_iff.1 hUQW
  obtain ⟨-, hWu, hQ⟩ := locally_uniform_pair_iff.1 hQW
  have hZAW : Indep Z (commonRefinement A W) :=
    DigitProbability.indep_of_right_factor hI' (by grind [IsDeterminedBy])
  have hZA := fst hZAW
  have hHW := (hZAW.box_assoc_on_compatible_points (hU.box_assoc_on_compatible_points hQ).1).1
  have hf : (κ ∘ A).FactorsThrough J := by grind [Function.FactorsThrough, IsDeterminedBy]
  obtain ⟨hX, hXJ⟩ : IsLocallyUniform X ∧ Indep X J := by
    simpa only [hf.extend_apply 0, Function.comp_apply] using
      StabilizerProjection.shift (Z := J) hZ hJ (Function.extend J (κ ∘ A) 0)
  have hXs := StabilizerProjection.shift hZ hZG κ'
  have hNy := hShearImageReplicationBound X hX
  have hy0 := hNy.slopeMoment
  have hyF := hTermBudgetBounds.idempotent_fixes_image hX
  let z := m Z
  have hmZ := hmp Z hZ
  have hm0 := hmZ.slope_moment_zero
  have hmF := hm.eqv.idempotent_fixes_image hZ
  have vol (u : h.W.M.F) := (v.centered_lift_metric_and_slope u u).2.1
  have low {a x : h.W.M.F} (ha : a.slopeMoment = 0) (hx : x.slopeMoment = 0) : conePairing a x ≤ b a x :=
    sub_nonneg.1 (reduction_rank_gain_nonneg v ha hx)
  have add0 {a x : h.W.M.F} (ha : a.slopeMoment = 0) (hx : x.slopeMoment = 0) : (a ⊞₂ x).slopeMoment = 0 := by
    simp [ValuedFiltration.slope_moment_box_add, ha, hx]
  have err {a x : h.W.M.F} {e : ℝ} (he : dist (l x) (l a) ≤ e) : b y a - radialNorm y * e ≤ b y x := by
    linarith only [(abs_le.1 (abs_lift_pairing_error_le v hy0 (vol x) (vol a))).1,
      mul_le_mul_of_nonneg_left he (radial_norm_nonneg y)]
  have fix := @DigitFiltrationStabilizerProjection.stabilizer_fixed_box
  have hU0 := hBaseShiftCenteredOnFixedPoints.slopeMoment
  let u := hCompShiftU ⊞₂ quotientFiltration
  let pt := u ⊞₂ z
  have hu0 := add0 hU0 hQuotientCenteredOnFixedPoints.slopeMoment
  have hu'0 := add0 hInitialCenteredOnFixedPoints.slopeMoment hQuotientCenteredOnFixedPoints.slopeMoment
  have hq := hQuotientFiltrationFixed.mono (DigitProbabilityLemmas.determined_by_pair_right U tripleDifferenceQuotient)
  have hu := fix (heU.mono (DigitProbabilityLemmas.determined_by_pair_left _ _)) hq
  have key {a} := exists_disjoint_sum_of_renamed_inputs (x := a) hI p hZA hmZ hmF
  have c1 := (sub_le_sub_right (hInitialShearPairingLowerBound.trans (low hy0 (add0 hu'0 hm0))) _).trans
      (err ((centered_box_dist_le_of_pairing_bounds v hu0 hu'0 hm0 (key hu hu0) (key (fix he₀ hq) hu'0)).trans hη))
  obtain ⟨B, hB, hOff⟩ := hWu.exists_lift_of_slice_tuple_mem_up hHW.symm
  let t := B.top h.W
  let n := B.negateInput h.W
  have et : t = kernelPartitionFiltration h.W W := hB.top
  have opp := opposite_pairs (W := h.W) B
  have ft := et ▸ finite_support_image_of_local_expansion hB.localExpansion
  have fn := finite_support_image_negate_input (h := h) B
  have ht0 := ft.slope_moment_zero
  have hn0 := fn.slope_moment_zero
  have hbt := finitely_supported_top (W := h.W) B
  have away {a : h.W.M.F} (ha : IsFixedOverVariable H a) :=
    away_compatible_with_opposite opp ⟨ft.replication_bound, hbt.1⟩ ⟨fn.replication_bound, hbt.2⟩
      (ha.complCoordPartition hOff)
  have fy := opp.is_split_along_iff_flat_locus.1 (away (hyF.mono (by grind [IsDeterminedBy]))).1
  have hmH := hmF.mono (StabilizerProjection.determined_by_pair_left Z A)
  let qt := (hCompShiftU ⊞₂ movedQuotientFiltration) ⊞₂ z
  have c2 : γ₁ - radialNorm y * η ≤ b (yσ ⊞₂ t) qt := by
    have ee : b (yσ ⊞₂ t) qt = b (y ⊞₂ t) pt := by
      simpa only [b, pt, u, qt, z, hy, hyσ, et, smul_box_eq,
        heU σ hSwitchFixesBaseInput, hShiftActionFormula, hmF σ hActionFixesShiftInput,
        hTermBudgetBounds σ X hX, smul_partitionFiltration σ hB.localExpansion,
        hSwitchRenamesBlockInput] using place_pairing_smul p σ (y ⊞₂ t) pt
    rw [ee]
    exact c1.trans ((le_add_of_nonneg_right ((away (fix (hu.mono (StabilizerProjection.determined_by_pair_right Z A)) hmH)).2.1 ▸ low ht0 (add0 hu0 hm0))).trans
      (centered_box_lift_comparison v hy0 ht0 hn0 opp
        (ft.centered_lifts_opposite_of_finite_support hI p fn) fy (vol pt)))
  have hqt0 := add0 (add0 hU0 hMovedBoxCenteredOnFixedPoints.slopeMoment) hm0
  have hyσ0 := (hShearImageReplicationBound _ (hX.renameDigits σ)).slopeMoment
  have gap : b (yσ ⊞₂ t) qt - b (y ⊞₂ t) qt ≤ o * ϱ := by
    refine (abs_le.1 (centered_lift_pairing_error_le v (add0 hyσ0 ht0) (add0 hy0 ht0) (vol qt))).2.trans
      (mul_le_mul (by simp_all) ?_ dist_nonneg (dist_nonneg.trans ho))
    rw [v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hqt0]
    simp_all
  have d4 : -γ₂ ≤ b n qt := by
    have hh := hMovedQuotientNegatePairingLower B hB
    rw [cone_pairing_comm] at hh
    linarith only [hh, (away (heU.mono (by grind [H, IsDeterminedBy]))).2.2, (away hmH).2.2,
      low hn0 hqt0, pairing_sum_le_pairing_box n (hCompShiftU ⊞₂ movedQuotientFiltration) z,
      pairing_sum_le_pairing_box n hCompShiftU movedQuotientFiltration]
  let a := hCompShiftU ⊞₂ targetQuotientFiltration
  let rt := a ⊞₂ z
  have hr0 := add0 (add0 hU0 hTargetBoxCenteredOnFixedPoints.slopeMoment) hm0
  have cr : γ₁ - γ₂ - radialNorm y * (η + o') - o * ϱ ≤ b y rt := by
    linarith only [c2, gap, ((centered_box_lift_comparison v (add0 hy0 ht0) hn0 ht0 opp.symm
      (fn.centered_lifts_opposite_of_finite_support hI p ft)
      (fy.box opp (mem_flat_locus_of_box_eq_zero opp)).symm (vol qt)).trans_eq
        (congrArg (b · qt) (FlatLocus.box_cancel_opposite_translation opp fy))), d4, err (dist_comm (l qt) (l rt) ▸ ((v.dist_place_map_le qt rt).trans (by
      dsimp only [qt, rt, a]
      grw [dist_box_le_sum_dist, dist_self, add_zero, dist_box_le_sum_dist, dist_self, zero_add, ho'])))]
  obtain ⟨C, hC, hCoff⟩ := hGY.joint_uniform_fst.exists_lift_of_slice_tuple_mem_up hZG.symm
  let c := kernelPartitionFiltration h.W G
  let cn := C.negateInput h.W
  have ec : C.top h.W = c := hC.top
  have opc := ec ▸ opposite_pairs C
  have fc := (finite_support_image_of_local_expansion (h := h) hC.localExpansion).smul s
  have fcn := (finite_support_image_negate_input (h := h) C).smul s
  have ha := fix (heU.mono hBaseDeterminedByBaseLabel) hTargetQuotientFixedOverBaseLabel
  have flat {x} (hx : ValuedFiltration.IsSplitAlongFiltration (C.top h.W) cn x) :=
    ec ▸ (opposite_pairs C).is_split_along_iff_flat_locus.1 hx
  have fa := flat (compatible_of_block_supported (ha.on hC.symm.le))
  have fm := flat (compatible_of_generated_away_block (hmF.complCoordPartition hCoff))
  have hk := partitionFiltration_fixed_by_stabilizer (W := h.W) hC.localExpansion
  have ps : b y rt ≤ b y (rt ⊞₂ s • c) := by
    simpa only [cone_pairing_smul_right, pairing_eq_zero_of_indep (fst hXJ) hNy hyF hk, mul_zero, add_zero] using!
      centered_lift_pairing_bound v hr0 fc.slope_moment_zero fcn.slope_moment_zero hy0
        (smul_box_eq_zero_of_box_eq_zero opc s) (fc.centered_lifts_opposite_of_finite_support hI p fcn)
        ((fa.box opc fm).flat_locus_smul_directions s)
  have hc := DigitFiltrationStabilizerProjection.stabilizer_fixed_smul hk s
  apply cr.trans
  refine ps.trans_eq (congrArg (b y) ?_)
  have assoc {x x'} := box_dist_assoc_of_indep (y := x) (y' := x') hZG hmZ.replication_bound hmF
  change (a ⊞₂ z) ⊞₂ _ = _
  rw [cone_box_comm a z, ← (assoc ha hc).2, cone_box_comm a, (assoc hc ha).2,
    ← box_shift_eq_of_le_scaled_partition hm.eqv hle hZ hZG κ',
    ← (box_dist_assoc_of_indep hXs.2 (hmp _ hXs.1).replication_bound (hm.eqv.idempotent_fixes_image hXs.1) hc ha).2]


end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

open Finset in
/-- A shear of the interval coordinate preserves local uniformity under the independence hypothesis. -/
theorem locally_uniform_of_interval_shear {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → DigitSampleSpace → modularBasisCoordinates D (q α)} (hX : IsLocallyUniform fun o α ↦ X α o)
    {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) (hXZ : Indep (fun o α ↦ X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → DigitSampleSpace → modularBasisCoordinates D m) (Q : (α : σ) → DigitSampleSpace → (D → Fin (q α / m))),
      IsLocallyUniform (fun o α ↦ (F α o, Q α o)) ∧
        Indep (fun o ↦ ((fun α ↦ X α o), (fun α ↦ F α o), (fun α ↦ Q α o))) Z ∧
        ∀ α, uniformEventProb (fun o ↦ liftModularBasisVector (b α) (X α o) ≠
          liftModularBasisVector (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α := by
  classical
  let C (A : σ → Type) := (Equiv.piCurry fun (α : σ) (_ : D) ↦ A α).symm
  let e := C fun α ↦ ZMod (q α)
  obtain ⟨E, Q, hU, hI, hE⟩ := exists_uniform_remainder_quotient_split
    (DigitProbabilityLemmas.locally_uniform_comp_equiv hX e) integerNodeProjectiveConv
    (DigitProbability.indep_of_left_factor hXZ (DigitProbabilityLemmas.determined_by_of_comp _ e)) (hm ·.1)
  refine ⟨fun α o j ↦ E ⟨α, j⟩ o, fun α o j ↦ Q ⟨α, j⟩ o,
    DigitProbabilityLemmas.locally_uniform_comp_equiv hU
      ((C fun α ↦ ZMod m × Fin (q α / m)).symm.trans
        (Equiv.piCongrRight fun _ ↦ Equiv.arrowProdEquivProdArrow D _ _)), ?_, ?_⟩
  · exact DigitProbability.indep_of_left_factor hI fun _ _ h ↦
      congrArg (fun x ↦ (fun α j ↦ x.1 ⟨α, j⟩, fun α j ↦ x.2.1 ⟨α, j⟩, fun α j ↦ x.2.2 ⟨α, j⟩)) h
  · intro α
    let A j o := ((X α o j).val : ℤ) ≠ (E ⟨α, j⟩ o).val + (m : ℤ) * (Q ⟨α, j⟩ o : ℕ)
    refine (DigitProbability.uniform_event_prob_mono ?_).trans
      ((ModularTranslation.fin_prob_exists_le_sum univ A).trans ?_)
    · intro o h
      contrapose! h
      simp only [A, mem_univ, not_not] at h
      simp only [liftModularBasisVector, smul_sum, ← sum_add_distrib, ← mul_smul, ← add_smul, ← h]
    · simpa only [sum_const, nsmul_eq_mul, mul_div_assoc] using!
        sum_le_sum (s := univ) fun j _ ↦ hE ⟨α, j⟩

end ShuktaAnalysis.Field
end
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ProjectivePairScaleBounds

/-- The auxiliary cutoff bounds control the projective approximation budget and its comparison with the weight normalizer. -/
theorem projective_budget_le_of_cutoff_bounds {T G e Λ R' N S K d c : ℝ} (hT : 100 ≤ T) (hTopPowFourLeG : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (hEnlargedCutoffUpper : R' ≤ 10 * T ^ 2 / e) (hScalarNeZero : 0 ≤ N) (hN : N ≤ T)
    (hc0 : 0 ≤ c) (hc : c ≤ T) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ T) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) < 1 := by
  have hg0 : 0 < G := by linarith
  set Q := G / e
  have hg : G ≤ Q := le_div_self hg0.le he (he1.trans (by bound))
  have htQ := hTopPowFourLeG.trans hg
  have h100 := hT.trans htQ
  have hq : 1 ≤ Q := by linarith
  have heQ : 1 / e ≤ Q := by bound
  have ht' : T / e ≤ Q := by bound
  have hr : R' ≤ 10 * Q ^ 2 := by
    grw [hEnlargedCutoffUpper]
    rw [pow_two, mul_div_assoc, mul_div_assoc, pow_two]
    gcongr
  have hs0 : 0 < S := by linarith
  have hs : S ≤ Q ^ 3 := by
    nlinarith
  suffices d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) ≤ 1 / 2 by linarith
  rw [hK]
  apply RationalFiltrationBounds.weighted_ratio_le he.ne' hs0.ne' (by norm_num) ((pow_pos (by positivity) _).trans_le hΛ)
  rw [div_eq_mul_one_div (2 * S) e]
  grw [hd.trans htQ, hc.trans htQ, hN.trans htQ, hg, hs, hs, hs, heQ, heQ]
  linear_combination ((ScalePowerBounds.const_mul_pow_le_of_gap_bound (C := 80) h100
    (show 14 ≤ 20 by decide) (by norm_num)).trans hΛ) / 2 + 16 * pow_le_pow_right₀ hq (show 7 ≤ 14 by decide) +
    8 * pow_le_pow_right₀ hq (show 8 ≤ 14 by decide)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ProjectivePairScaleBounds
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem sum_rank_error_le_of_reindexing (ν : h.PrimeLocalPointFamily) (y : h.W.M.F) : h.localPointAdjustedFiltrationDegree ν y = h.numberFieldFiltrationDegree y - digitBoxSum ν y := rfl

variable {h}

variable (h) in
theorem local_probe_sum_le_of_finite_support (ν : h.PrimeLocalPointFamily) (y : h.W.M.F) : h.localPointAdjustedFiltrationDegree ν y.centerBySlopeMoment = h.localPointAdjustedFiltrationDegree ν y := by
  have hB p := (h.toPlaceEmbedding p).busemann_scale_translate 1 (-y.slopeMoment) y (ν.n p)
  simp at hB
  simp [sum_rank_error_le_of_reindexing, digitBoxSum, hB, ValuedFiltration.centerBySlopeMoment,
    Ext.filtration_degree_shift_eq]

theorem filtration_bound_of_equivariant_arrow (ν : h.PrimeLocalPointFamily) : 0 ≤ h.weightedLocalPointDistance ν :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (by unfold Ext.normalizedPrimeLogWeight
                                             positivity) dist_nonneg

theorem rank_bound_of_equivariant_arrow (ν : h.PrimeLocalPointFamily) (y y' : h.W.M.F) :
    |digitBoxSum ν y - digitBoxSum ν y'| ≤ dist y y' * h.weightedLocalPointDistance ν := by
  have key (x x' : h.W.M.F) : digitBoxSum ν x - digitBoxSum ν x' ≤ dist x x' * h.weightedLocalPointDistance ν := by
    have z := CenteredRationalApproximation.adjusted_degree_le_add_dist_mass h ν x x'
      _ (add_sub_cancel _ _).ge
    simp [sum_rank_error_le_of_reindexing, dist_comm x' x] at z
    linarith
  exact abs_sub_le_iff.2 ⟨key y y', dist_comm y' y ▸ key y' y⟩

theorem uniform_rank_bound_of_finite_probes (y : h.W.M.F) : dist y.centerBySlopeMoment y = |y.slopeMoment| := IsGridStep.dist_centered_eq_abs_mean (W := h.W) y

theorem digit_filtration_sum_compat {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) : (finsetBoxFold s p).slopeMoment = ∑ i ∈ s, (p i).slopeMoment := relation_finset_box_fold (r := fun (x : h.W.M.F) t ↦ x.slopeMoment = t)
    ValuedFiltration.slope_moment_zero
    (fun x a y b ha hb ↦ by rw [ValuedFiltration.slope_moment_box_add, ha, hb]) fun _ _ ↦ rfl

variable (h) in
theorem finite_support_bound_of_reindexing (ν : h.PrimeLocalPointFamily) : h.localPointAdjustedFiltrationDegree ν 0 = 0 := by
  simp [sum_rank_error_le_of_reindexing, h.filtration_degree_zero_eq, digitBoxSum,
    FiltrationLift.lift_filtration_bound_of_rank_control]

end Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

theorem exists_supported_vector_of_rank_bound {x : w.W.M.F} {R B e δ : ℝ} (hx : w.HasNearbyRationalFiltration x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.W.M.F, w.IsFinitelyGeneratedFiltration q ∧ IsBoundedGridFiltration q δ (R + 2) ∧ w.numberFieldFiltrationDegree q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.slopeMoment| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hg, hD, hd, hm⟩ := hy.discretizeLevels (R' := R + 2) hδ (by linarith)
  exact ⟨q, hq, hg, hD, by linarith [dist_triangle q y x], hm⟩


end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem filtration_mean_zero_of_smul {h : NumberFieldLocalShuktaData L} {y : h.W.M.F} (hm : y.slopeMoment = 0) : y.centerBySlopeMoment = y := center_eq_self_of_slope_moment_zero hm

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
@[expose] public section


noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

namespace ModularCarryCoupling

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

/-- Combines high-block coordinates modulo h^2 and low-block coordinates modulo n into a coordinate modulo n * h^2. -/
def combineHighLowBlocks (h n : ι → ℕ) (V₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α ^ 2)) (Y₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α)) :
    DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α * h α ^ 2) :=
  fun ω α j ↦ (((V₀ ω α j).val * n α + (Y₀ ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

/-- Forms the modular carry-difference block H * n + L - Y₀ modulo h * n. -/
def carryDifferenceBlock (h n : ι → ℕ) (H : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α)) (L Y₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α)) : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α * n α) :=
  fun ω α j ↦ (((H ω α j).val * n α + (L ω α j).val : ℕ) : ZMod (h α * n α)) -
    (((Y₀ ω α j).val : ℕ) : ZMod (h α * n α))

/-- Computes the twisted modular coordinate X + π * Y - U modulo q. -/
def twistedCarryCoord (b : Module.Basis D ℤ O) (q intermModulus h n : ι → ℕ) (π : ι → O) (X : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α))
    (U : DigitSampleSpace → ∀ α, modularBasisCoordinates D (intermModulus α)) (tripleDifferenceQuotient : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α * h α ^ 2)) : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α) :=
  fun ω α ↦ X ω α + reduceBasisCoords b (q α) (π α * liftModularBasisVector b (tripleDifferenceQuotient ω α)) - reduceBasisCoords b (q α) (liftModularBasisVector b (U ω α))

/-- Reconstructs a modular coordinate from Z, U, and the high-block coordinate V₀. -/
def reconstructShiftedCoord (b : Module.Basis D ℤ O) (q intermModulus h n : ι → ℕ) (π : ι → O) (Z : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α))
    (U : DigitSampleSpace → ∀ α, modularBasisCoordinates D (intermModulus α)) (V₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α ^ 2)) : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α) :=
  fun ω α ↦ Z ω α + reduceBasisCoords b (q α) (liftModularBasisVector b (U ω α)) - reduceBasisCoords b (q α) (π α * (n α • liftModularBasisVector b (V₀ ω α)))

/-- Adds a carry-difference block W modulo n * h^2 to a combined high-low block. -/
def shiftCombinedBlock (h n : ι → ℕ) (tripleDifferenceQuotient : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α * h α ^ 2)) (W : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α * n α)) :
    DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α * h α ^ 2) :=
  fun ω α j ↦ tripleDifferenceQuotient ω α j + (((W ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

open ZMod in
private theorem carry_mul_add_val {k m N : ℕ} [NeZero k] [NeZero m]
    (hN : k * m ≤ N) (a : ZMod k) (b : ZMod m) :
    (((a.val * m + b.val : ℕ) : ZMod N)).val = a.val * m + b.val :=
  val_natCast_of_lt (lt_of_lt_of_le (by nlinarith [a.val_lt, b.val_lt]) hN)

private def carryRadixEquiv {k m N : ℕ} [NeZero k] [NeZero m] (hm : k * m = N) :
    ZMod k × ZMod m ≃ ZMod N := by
  letI : NeZero N := hm ▸ inferInstanceAs (NeZero (k * m))
  refine Equiv.ofBijective (fun p ↦ ((p.1.val * m + p.2.val : ℕ) : ZMod N)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [hm]⟩
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  have h := congrArg ZMod.val e
  simp only [carry_mul_add_val hm.le] at h
  have hb := congrArg (· % m) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.val_lt, Nat.mod_eq_of_lt b'.val_lt] at hb
  exact Prod.ext (ZMod.val_injective _ (by nlinarith [NeZero.pos m])) (ZMod.val_injective _ hb)

private def carryBlockEquiv {k m N : ι → ℕ} [∀ α, NeZero (k α)] [∀ α, NeZero (m α)]
    (hm : ∀ α, k α * m α = N α) :
    ((∀ α, modularBasisCoordinates D (k α)) × (∀ α, modularBasisCoordinates D (m α))) ≃
      (∀ α, modularBasisCoordinates D (N α)) :=
  (Equiv.arrowProdEquivProdArrow ι _ _).symm.trans
    (Equiv.piCongrRight fun α ↦ (Equiv.arrowProdEquivProdArrow D _ _).symm.trans
      (Equiv.piCongrRight fun _ ↦ carryRadixEquiv (hm α)))

open ZMod in
private def carryCouplingEquiv (h n intermModulus : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)] :=
  let e := carryBlockEquiv (D := D) fun α ↦ (rfl : h α * n α = _)
  let f := carryBlockEquiv (D := D) fun α ↦ Nat.mul_comm (h α ^ 2) (n α)
  let g := Equiv.prodCongrRight (fun (_ : ∀ α, modularBasisCoordinates D (intermModulus α)) ↦
    (Equiv.prodCongrRight fun p : _ × (∀ α, modularBasisCoordinates D (n α)) ↦ e.trans
      (Equiv.subRight fun α j ↦ ((p.2 α j).val : ZMod (h α * n α)))).trans
    (Equiv.prodCongrLeft fun _ ↦ f))
  Equiv.trans
    ⟨fun p ↦ (p.1.1, (p.1.2.1, p.2), p.1.2.2),
      fun p ↦ ((p.1, p.2.1.1, p.2.2), p.2.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩ g

end ModularCarryCoupling

open ModularCarryCoupling in
/-- Constructs an auxiliary low-block variable Y₀ satisfying joint uniformity, factorizability, and carry-coupling identities. -/
theorem exists_modular_carry_coupling {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (q intermModulus h n : ι → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (intermModulus α)]
    [∀ α, NeZero (h α)] [∀ α, NeZero (n α)] {Γ : ι → Type} [∀ α, Fintype (Γ α)] [∀ α, Nonempty (Γ α)]
    (π : ι → O) (X : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α)) (Rx : DigitSampleSpace → ∀ α, Γ α) (U : DigitSampleSpace → ∀ α, modularBasisCoordinates D (intermModulus α))
    (V₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α ^ 2)) (H : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α)) (L : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α))
    (hU : IsLocallyUniform (commonRefinement (commonRefinement X Rx) (commonRefinement U (commonRefinement V₀ (commonRefinement H L))))) :
    ∃ Y₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α),
      IsLocallyUniform (commonRefinement (commonRefinement X Rx) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀)) ∧
      IsLocallyUniform (commonRefinement (twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀)) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀)) ∧
      IsLocallyUniform (commonRefinement (twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀))
        (commonRefinement U (commonRefinement (combineHighLowBlocks h n V₀ Y₀) (carryDifferenceBlock h n H L Y₀)))) ∧
      IsDeterminedBy U (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) ∧
      IsDeterminedBy (combineHighLowBlocks h n V₀ Y₀) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀) ∧
      IsDeterminedBy (carryDifferenceBlock h n H L Y₀) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀) ∧
      (∀ ω α, X ω α = twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀) ω α + reduceBasisCoords b (q α) (liftModularBasisVector b (U ω α)) -
        reduceBasisCoords b (q α) (π α * liftModularBasisVector b (combineHighLowBlocks h n V₀ Y₀ ω α))) ∧
      (∀ ω α, X ω α = reconstructShiftedCoord b q intermModulus h n π (twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀)) U V₀ ω α -
        reduceBasisCoords b (q α) (π α * liftModularBasisVector b (Y₀ ω α))) ∧
      IsLocallyUniform (commonRefinement (fun ω α ↦ ((reconstructShiftedCoord b q intermModulus h n π (twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (commonRefinement U (commonRefinement V₀ (commonRefinement H L)))) ∧
      ∃ σ : DigitRenamingGroup, renameDigits σ (twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀)) =
          twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀) ∧
        renameDigits σ U = U ∧ renameDigits σ (carryDifferenceBlock h n H L Y₀) = carryDifferenceBlock h n H L Y₀ ∧
        renameDigits σ (combineHighLowBlocks h n V₀ Y₀) = shiftCombinedBlock h n (combineHighLowBlocks h n V₀ Y₀) (carryDifferenceBlock h n H L Y₀) := by
  classical
  obtain ⟨Y0, hY0, hi⟩ := exists_uniform_indep_of_local (∀ α, modularBasisCoordinates D (n α)) hU.1
  let B := commonRefinement U (commonRefinement V₀ (commonRefinement H L))
  let BY := commonRefinement B Y0
  let C := combineHighLowBlocks h n V₀ Y0
  let W := carryDifferenceBlock h n H L Y0
  let Z := twistedCarryCoord b q intermModulus h n π X U C
  let R := reconstructShiftedCoord b q intermModulus h n π Z U V₀
  have c1 := DigitProbabilityLemmas.locally_uniform_comp_equiv
    (locally_uniform_pair_iff.2 ⟨hU, hY0, hi.symm⟩) (Equiv.prodAssoc _ _ _)
  have hu : IsLocallyUniform (commonRefinement X (commonRefinement Rx BY)) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv c1 (Equiv.prodAssoc _ _ _)
  let e := carryBlockEquiv (D := D) fun α ↦ Nat.mul_comm (h α ^ 2) (n α)
  have hz : IsLocallyUniform (commonRefinement Z (commonRefinement Rx BY)) :=
    hu.shearTransform fun p ↦ (Equiv.addRight fun α ↦ reduceBasisCoords b (q α) (π α *
      liftModularBasisVector b (e (p.2.1.2.1, p.2.2) α))).trans
        (Equiv.subRight fun α ↦ reduceBasisCoords b (q α) (liftModularBasisVector b (p.2.1.1 α)))
  have c2 : IsLocallyUniform (commonRefinement Z BY) :=
    (DigitProbabilityLemmas.locally_uniform_comp_equiv hz
      ((Equiv.prodCongrRight fun _ ↦ Equiv.prodComm ..).trans (Equiv.prodAssoc ..).symm)).joint_uniform_fst
  have c3 : IsLocallyUniform (commonRefinement Z (commonRefinement U (commonRefinement C W))) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv c2 (Equiv.prodCongrRight fun _ ↦
      carryCouplingEquiv h n intermModulus)
  have hR ω α : X ω α = R ω α - reduceBasisCoords b (q α) (π α * liftModularBasisVector b (Y0 ω α)) := by
    have hC : liftModularBasisVector b (C ω α) =
        n α • liftModularBasisVector b (V₀ ω α) + liftModularBasisVector b (Y0 ω α) := by
      unfold liftModularBasisVector
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [C, combineHighLowBlocks, carry_mul_add_val (Nat.mul_comm _ _).le]
      module
    simp only [R, Z, reconstructShiftedCoord, twistedCarryCoord, hC, mul_add, reduce_basis_coords_add]
    abel
  have hRU : IsLocallyUniform (commonRefinement R (commonRefinement Rx BY)) := by
    convert hu.joint_uniform_add_fiberwise (fun p α ↦
      reduceBasisCoords b (q α) (π α * liftModularBasisVector b (p.2.2 α))) using 1
    funext ω
    exact Prod.ext (funext fun α ↦ (eq_sub_iff_add_eq.1 (hR ω α)).symm) rfl
  have hr :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hRU
      ⟨fun p ↦ (fun α ↦ ((p.1 α, p.2.2.2 α), p.2.1 α), p.2.2.1),
        fun p ↦ (fun α ↦ (p.1 α).1.1, fun α ↦ (p.1 α).2, p.2, fun α ↦ (p.1 α).1.2),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hf := DigitProbabilityLemmas.locally_uniform_comp_equiv c3
    (.prodCongrRight fun _ ↦ .prodCongrRight fun _ ↦ .prodCongrLeft fun w ↦
      Equiv.addRight fun α j ↦ ((w α j).val : ZMod (n α * h α ^ 2)))
  obtain ⟨g, hg⟩ := conj' c3.1 hf.1 (DigitProbabilityLemmas.same_law_of_locally_uniform c3 hf)
  have proj {A : Type} (f : _ → A) := congrArg (fun p ↦ f ∘ p) hg
  have det {A : Type} (f : _ → A) := DigitProbabilityLemmas.determined_by_of_comp BY (f ∘ carryCouplingEquiv h n intermModulus)
  refine ⟨Y0, c1, c2, c3, DigitProbabilityLemmas.determined_by_pair_left _ _, det (·.2.1), det (·.2.2), ?_, hR, hr,
    g, proj Prod.fst, proj (·.2.1), proj (·.2.2.2), proj (·.2.2.1)⟩
  · intro ω α
    unfold twistedCarryCoord
    abel

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.ModularCarryProb
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field ModularCarryCoupling

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem uniformEventProb_exists_le_sum {κ : Type} [Fintype κ] (A : κ → DigitSampleSpace → Prop) :
    uniformEventProb (fun ω ↦ ∃ j, A j ω) ≤ ∑ j, uniformEventProb (A j) := by
  simpa using ModularTranslation.fin_prob_exists_le_sum Finset.univ A

end ShuktaAnalysis.Field.ModularCarryProb
namespace ShuktaAnalysis.Field.ModularCarryUniformity
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field ModularCarryCoupling

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q intermModulus n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (intermModulus α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

open Nat in
open Fintype in
/-- Proves joint uniformity of X and the modular carry-difference block W. -/
theorem uniform_coord_and_carryDiffBlock (X : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α)) (Rx : DigitSampleSpace → ∀ α, Γ α)
    (U : DigitSampleSpace → ∀ α, modularBasisCoordinates D (intermModulus α)) (V₀ : DigitSampleSpace → ∀ _ : ι, modularBasisCoordinates D (h ^ 2)) (H : DigitSampleSpace → ∀ _ : ι, modularBasisCoordinates D h)
    (Lt Y₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α))
    (statusFlagWeight : IsLocallyUniform (commonRefinement (commonRefinement X Rx) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H Lt))) Y₀))) :
    IsLocallyUniform (fun ω α ↦ (X ω α, carryDifferenceBlock (fun _ ↦ h) n H Lt Y₀ ω α)) := by
  have u := DigitProbabilityLemmas.locally_uniform_comp_equiv statusFlagWeight
    (.prodCongrRight fun _ ↦ carryCouplingEquiv (fun _ ↦ h) n intermModulus)
  exact (DigitProbabilityLemmas.locally_uniform_comp_equiv u
    ⟨fun p ↦ (fun α ↦ (p.1.1 α, p.2.2.2 α), p.1.2, p.2.1, p.2.2.1),
      fun p ↦ ((fun α ↦ (p.1 α).1, p.2.1), p.2.2.1, p.2.2.2, fun α ↦ (p.1 α).2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩).joint_uniform_fst


open Fintype in
/-- Proves uniformity of the combined block obtained after adding H to V₀ and replacing Y₀ by Lt. -/
theorem uniform_shifted_combinedBlock {U : DigitSampleSpace → ∀ α, modularBasisCoordinates D (intermModulus α)} {V₀ : DigitSampleSpace → ∀ _ : ι, modularBasisCoordinates D (h ^ 2)}
    {H : DigitSampleSpace → ∀ _ : ι, modularBasisCoordinates D h} {Lt : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α)} (hG : IsLocallyUniform (commonRefinement U (commonRefinement V₀ (commonRefinement H Lt)))) :
    IsLocallyUniform fun ω α j ↦ (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (h ^ 2))).val * n α + (Lt ω α j).val : ℕ) :
      ZMod (n α * h ^ 2)) := by
  have u :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hG.snd
      ((Equiv.prodCongrRight fun _ ↦ Equiv.prodComm ..).trans (Equiv.prodAssoc ..).symm)
  exact (DigitProbabilityLemmas.locally_uniform_comp_equiv u
    (Equiv.prodCongrLeft fun H ↦ (Equiv.prodCongrLeft fun _ ↦ Equiv.addRight
      fun α j ↦ ((H α j).val : ZMod (h ^ 2))).trans
      (carryBlockEquiv fun α ↦ Nat.mul_comm (h ^ 2) (n α)))).joint_uniform_fst

end ShuktaAnalysis.Field.ModularCarryUniformity
end
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Cone
variable {h : NumberFieldLocalShuktaData L}

theorem isBoxSubcone_replicationBound_fixed {Γ : Type} (Z : DigitSampleSpace → Γ) : IsBoxCone {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable Z y}  := replication_fixed_box_cone Z

theorem smul_partFiltration2_mem_fixed_cone {Γ Δ : Type} {T : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hT : Loc T) (integerNodeProjectiveConv : IsDeterminedBy Z T) (c : ℝ≥0) :
    c • kernelPartitionFiltration h.W Z ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable T y} :=
  let hZ := hT.local_of_determined_by integerNodeProjectiveConv
  (isBoxSubcone_replicationBound_fixed T).smul c _
    ⟨partitionFiltration_replication_bound hZ, (partitionFiltration_fixed_by_stabilizer hZ).mono integerNodeProjectiveConv⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, DigitSampleSpace → Γ α} {Θ : Type} {G : DigitSampleSpace → Θ}

open DigitFiltrations in
theorem finsetBox_update_box_right_assoc (hT : IsIndependentDigitFamily T) (hTopPowFourLeG : Indep (fun ω α ↦ T α ω) G) {x : σ → h.W.M.F}
    (hx : ∀ β, IsNonpositiveOnFixedPoints (x β) ∧ IsFixedOverVariable (T β) (x β))
    {r : h.W.M.F} (hr : IsFixedOverVariable G r) (hr0 : IsNonpositiveOnFixedPoints r)
    α {u : h.W.M.F} (hu : IsNonpositiveOnFixedPoints u ∧ IsFixedOverVariable (T α) u) :
    (finsetBoxFold Finset.univ x ⊞₂ r) ⊞₂ u =
      finsetBoxFold Finset.univ (Function.update x α (x α ⊞₂ u)) ⊞₂ r := by
  haveI := h.extended_filtered_system_is_dense
  set x2 : σ → h.W.M.F := fun β ↦ if β = α then u else 0
  have hx2 : ∀ β, x2 β ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ IsFixedOverVariable (T β) y} := by
    intro β
    by_cases e : β = α
    · subst β; simpa [x2] using hu
    · simpa only [x2, if_neg e] using (isBoxSubcone_replicationBound_fixed (h := h) (T β)).zero
  have hs : finsetBoxFold Finset.univ x2 = u :=
    DigitFrameOperations.finset_box_fold_eq_of_unique_nonzero (Finset.mem_univ α) u
  let J ω β := T β ω
  have hj {β} {z : h.W.M.F} (hz : IsFixedOverVariable (T β) z) : IsFixedOverVariable J z :=
    hz.mono fun _ _ e ↦ congrFun e β
  have hb := (isBoxSubcone_replicationBound_fixed J).finsetBoxFold (s := Finset.univ)
    (fun β _ ↦ (hx β).imp_right hj)
  rw [cone_box_comm _ r, ← (box_dist_assoc_of_indep hTopPowFourLeG.symm hr0 hr hb.2 (hj hu.2)).2,
    cone_box_comm r]
  congr 1
  conv_lhs => rw [← hs]
  rw [(finset_box_dist_sq_and_pairing_eq_sum h hT (fun β ↦ (hx β).symm) (fun β ↦ (hx2 β).symm)).2.2]
  congr 1
  aesop

end Cone

section PlacePairingUpdates
variable {h : NumberFieldLocalShuktaData L} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, DigitSampleSpace → Γ α} {Θ : Type}
  {G : DigitSampleSpace → Θ}

open DigitFiltrations in
open IndexedPartitionFiltration in
open DigitFiltrations in
theorem placePairing_add_sum_part_le (f : h.W.M.F → ℝ) (hT : IsIndependentDigitFamily T)
    (hG : Indep (fun ω α ↦ T α ω) G) {r : h.W.M.F} (hr : IsFixedOverVariable G r) (hr0 : IsNonpositiveOnFixedPoints r)
    {A B : σ → Type} {V : ∀ α, DigitSampleSpace → A α} {Z : ∀ α, DigitSampleSpace → B α} {x0 : σ → h.W.M.F}
    (hx0 : ∀ α, IsNonpositiveOnFixedPoints (x0 α) ∧ IsFixedOverVariable (T α) (x0 α))
    (hV : ∀ α, IsFixedOverVariable (V α) (x0 α)) (hZT : ∀ α, IsDeterminedBy (Z α) (T α))
    (c : σ → ℝ≥0) (d : σ → ℝ)
    (step : ∀ α x, IsNonpositiveOnFixedPoints x →
      IsFixedOverVariable (commonRefinement (V α) (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)) x →
      f x + d α ≤ f (x ⊞₂ c α • kernelPartitionFiltration h.W (Z α))) :
    f (finsetBoxFold Finset.univ x0 ⊞₂ r) + ∑ α, d α ≤
      f (finsetBoxFold Finset.univ (fun α ↦ x0 α ⊞₂ c α • kernelPartitionFiltration h.W (Z α)) ⊞₂ r) := by
  refine sum_increment_le_of_coord_update (fun x ↦ f (finsetBoxFold Finset.univ x ⊞₂ r)) x0 _ d ?_
  intro S α ha
  set x : σ → h.W.M.F := fun β ↦ if β ∈ S then x0 β ⊞₂ c β • kernelPartitionFiltration h.W (Z β) else x0 β
  have hm β := smul_partFiltration2_mem_fixed_cone (h := h) (hT.1 β) (hZT β) (c β)
  have hx β : x β ∈ {z : h.W.M.F | IsNonpositiveOnFixedPoints z ∧ IsFixedOverVariable (T β) z} := by
    dsimp only [x]
    split
    · exact (isBoxSubcone_replicationBound_fixed _).box _ (hx0 β) _ (hm β)
    · exact hx0 β
  have hα : x α = x0 α := ite_eq_right ha
  let J := commonRefinement (V α) (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)
  have K := isBoxSubcone_replicationBound_fixed (h := h) J
  have hb := K.box _ (K.finsetBoxFold (u := x) (s := Finset.univ) fun β _ ↦
    ⟨(hx β).1, by
      by_cases e : β = α
      · subst β; exact hα.symm ▸ (hV α).mono (DigitProbabilityLemmas.determined_by_pair_left _ _)
      · exact (hx β).2.mono fun _ _ h ↦ congrFun (congrArg (fun p ↦ p.2.1) h) ⟨β, e⟩⟩)
    _ ⟨hr0, hr.mono fun _ _ e ↦ congrArg (fun p ↦ p.2.2) e⟩
  have hl := step α _ hb.1 hb.2
  rwa [finsetBox_update_box_right_assoc hT hG hx hr hr0 α (hm α), hα] at hl

open DigitFiltrations in
theorem placePairing_finsetBox_partition_le (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) (hT : IsIndependentDigitFamily T) (hTopPowFourLeG : Indep (fun ω α ↦ T α ω) G)
    {r : h.W.M.F} (hr : IsFixedOverVariable G r) (hr0 : IsNonpositiveOnFixedPoints r) {y : h.W.M.F} (hy : IsNonpositiveOnFixedPoints y) {quotientLabelType targetY : σ → Type}
    [∀ α, Fintype (targetY α)] {V : ∀ α, DigitSampleSpace → quotientLabelType α} {Y : ∀ α, DigitSampleSpace → targetY α} {v : σ → h.W.M.F}
    (statusFlagWeight : ∀ α, v α ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ IsFixedOverVariable (T α) y}) (hV : ∀ α, IsFixedOverVariable (V α) (v α))
    (hScaledWindowGeOne : ∀ α, IsLocallyUniform (Y α)) (hY : ∀ α, Indep (Y α) (commonRefinement (V α) (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)))
    (hSecondCoordinateControl : ∀ α, IsDeterminedBy (Y α) (T α))
    (hyV : ∀ α, IsFixedOverVariable (commonRefinement (V α) (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)) y) (c : σ → ℝ≥0) :
    (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift
        (finsetBoxFold Finset.univ (fun α ↦ v α ⊞₂ c α • kernelPartitionFiltration h.W (Y α)) ⊞₂ r)) ≤
      (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ v ⊞₂ r)) := by
  haveI := h.extended_filtered_system_is_dense
  let F (x : h.W.M.F) := (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift x)
  apply neg_le_neg_iff.mp
  simpa only [Finset.sum_const_zero, add_zero] using
    (placePairing_add_sum_part_le (fun x ↦ -F x) hT hTopPowFourLeG hr hr0 statusFlagWeight hV
      hSecondCoordinateControl c (fun _ ↦ 0) (fun α P hP hfix ↦ by
        obtain ⟨B, hB, haway⟩ := (hScaledWindowGeOne α).exists_lift_of_slice_tuple_mem_up (hY α)
        have e := hB.top (W := h.W)
        have hn := (finite_support_image_negate_input (h := h) B).smul (c α)
        have ht := e ▸ (finite_support_image_of_local_expansion (h := h) (hY α).1).smul (c α)
        have op := B.opposite_pairs (W := h.W)
        have os := op.smul (c α)
        have flat {w : h.W.M.F} (hw : IsFixedOverVariable _ w) := op.is_split_along_iff_flat_locus.1
          (DigitBlock.compatible_of_generated_away_block (hw.complCoordPartition haway))
        have fl := (flat hfix).flat_locus_smul_directions (c α)
        have hz := flat (hyV α)
        rw [MetricCone.FlatLocus, e, (pairing_joint_full_of_indep (hY α).symm (hyV α)).2, zero_add] at hz
        have hl := centered_lift_pairing_bound (h.toPlaceEmbedding p)
          (by simp [ValuedFiltration.slope_moment_box_add, hP.slopeMoment, ht.slope_moment_zero])
          hn.slope_moment_zero ht.slope_moment_zero hy.slopeMoment os.symm
          (hn.centered_lifts_opposite_of_finite_support hI p ht)
          (fl.box os (mem_flat_locus_of_box_eq_zero os)).symm
        rw [fl.box_cancel_opposite_translation os] at hl
        simpa [F, cone_pairing_smul_right, hz, e] using hl))

omit [Fintype σ] [DecidableEq σ] in
theorem remaining_digit_box_fixed {targetX : σ → Type} {X : ∀ α, DigitSampleSpace → targetX α} {y : h.W.M.F} (hy : DigitFiltrations.IsFixedOverVariable (fun ω α ↦ X α ω) y)
    (hXCoordRelation : ∀ β, IsDeterminedBy (X β) (T β)) α {quotientLabelType} {V : DigitSampleSpace → quotientLabelType} (hXAlphaBound : IsDeterminedBy (X α) V) :
    DigitFiltrations.IsFixedOverVariable (commonRefinement V (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)) y := by
  refine hy.mono fun ω ω' e ↦ funext fun β ↦ ?_
  simp at e
  by_cases hb : β = α
  · aesop
  · exact hXCoordRelation β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end PlacePairingUpdates

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

open Finset in
/-- Transfers a local-place pairing lower bound from one spliced coordinate family to an approximately equivalent one. -/
theorem placePairing_splice_exchange_le (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Γ₁ Γ₂ targetXCoord targetYp targetRx targetC targetProj : σ → Type} [∀ α, Fintype (Γ₁ α)] [∀ α, Fintype (Γ₂ α)] [∀ α, Fintype (targetXCoord α)]
    [∀ α, Fintype (targetYp α)] [∀ α, Fintype (targetRx α)] {Θ : Type} [Fintype Θ]
    (X'' : ∀ α, DigitSampleSpace → Γ₁ α) (Y₀ : ∀ α, DigitSampleSpace → Γ₂ α) (X : ∀ α, DigitSampleSpace → targetXCoord α) (Y' : ∀ α, DigitSampleSpace → targetYp α)
    (Rx : ∀ α, DigitSampleSpace → targetRx α) (C : ∀ α, DigitSampleSpace → targetC α) (quotBlockProj : ∀ α, DigitSampleSpace → targetProj α) (G : DigitSampleSpace → Θ)
    (hU : IsLocallyUniform (commonRefinement (fun ω α ↦ ((X'' α ω, Y₀ α ω), Rx α ω)) G))
    (hC : ∀ α, IsDeterminedBy (C α) (commonRefinement (X'' α) (Y₀ α))) (hFirstEventualConstraint : ∀ α, Indep (C α) (X'' α))
    (hXY : ∀ α, IsLocallyUniform (commonRefinement (X α) (Y' α))) (hUnifX1Y1 : ∀ α, IsDeterminedBy (commonRefinement (X α) (Y' α)) (commonRefinement (X'' α) (Y₀ α)))
    (hXppY0FactorsXYp : ∀ α, IsDeterminedBy (commonRefinement (X'' α) (Y₀ α)) (commonRefinement (X α) (Y' α))) (hJointInputFactorization : ∀ α, IsDeterminedBy (quotBlockProj α) (X α))
    {φ : ℝ} (hφ : ∀ α, dist (kernelPartitionFiltration h.W (commonRefinement (X'' α) (C α))) (kernelPartitionFiltration h.W (commonRefinement (quotBlockProj α) (Y' α))) ≤ φ)
    {y : h.W.M.F} (hy0 : IsNonpositiveOnFixedPoints y) (hy : IsFixedOverVariable (fun ω α ↦ X α ω) y) {o : ℝ} (hWitnessCondition : 0 ≤ o)
    (ho : ∀ α, -o ≤ conePairing y (kernelPartitionFiltration h.W (C α))) {r : h.W.M.F} (hr0 : IsNonpositiveOnFixedPoints r) (hr : IsFixedOverVariable G r)
    (s : σ → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig h.W X'' s ⊞₂ r)) - Fintype.card σ * s₀ * o -
        radialNorm y * (Fintype.card σ * s₀ * φ) ≤
      (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig h.W (fun α ↦ commonRefinement (quotBlockProj α) (Rx α)) s ⊞₂ r)) := by
  haveI := h.toExt.extended_filtered_system_is_dense
  let T α := commonRefinement (commonRefinement (X'' α) (Y₀ α)) (Rx α)
  change IsLocallyUniform (commonRefinement (fun ω α ↦ T α ω) G) at hU
  obtain ⟨uT, -, iG⟩ := locally_uniform_pair_iff.1 hU
  obtain ⟨uα, iT⟩ := locally_uniform_pi_iff.1 uT
  have iRx α := (uα α).indep_generated_of_disjoint_supports
  have iXY α := (hXY α).indep_generated_of_disjoint_supports
  have l α := DigitProbabilityLemmas.determined_by_pair_left (commonRefinement (X'' α) (Y₀ α)) (Rx α)
  have rr α := DigitProbabilityLemmas.determined_by_pair_right (commonRefinement (X'' α) (Y₀ α)) (Rx α)
  have dx α := residue_comparison_bound (DigitProbabilityLemmas.determined_by_pair_left _ _) (l α)
  have dc α := residue_comparison_bound (hC α) (l α)
  have dX α := residue_comparison_bound (DigitProbabilityLemmas.determined_by_pair_left _ _) (hUnifX1Y1 α)
  have dY α := residue_comparison_bound (DigitProbabilityLemmas.determined_by_pair_right _ _)
    (residue_comparison_bound (hUnifX1Y1 α) (l α))
  have dXT α := residue_comparison_bound (dX α) (l α)
  have dp' α := residue_comparison_bound (hJointInputFactorization α) (dX α)
  have dp α := residue_comparison_bound (dp' α) (l α)
  have ext (α : σ) {A B : Type} {Z : DigitSampleSpace → A} {W : DigitSampleSpace → B}
      (hi : Indep Z W) (hz : IsDeterminedBy Z (T α)) (hw : IsDeterminedBy W (T α)) :=
    indep_pair_right_of_indep_pair_left hi ((indep_coordinate_digits_of_ne hU α).mono
      (joint_coords_factors_through_union hz hw) (DigitProbabilityLemmas.determined_by_refl _))
  have sm {α : σ} {A : Type} {Z : DigitSampleSpace → A} (hz : IsDeterminedBy Z (T α)) :=
    smul_partFiltration2_mem_fixed_cone (h := h) (uα α).1 hz (s α)
  have fix {α : σ} {A : Type} {Z : DigitSampleSpace → A} (hz : IsDeterminedBy Z (T α)) :=
    (smul_partFiltration2_mem_fixed_cone (h := h) ((uα α).1.local_of_determined_by hz)
      (DigitProbabilityLemmas.determined_by_refl Z) (s α)).2
  have joint {A B : Type} {Z : DigitSampleSpace → A} {W : DigitSampleSpace → B} (hi : Indep Z W) (t : ℝ≥0) :
      (t • kernelPartitionFiltration h.W Z) ⊞₂ (t • kernelPartitionFiltration h.W W) =
        t • kernelPartitionFiltration h.W (commonRefinement Z W) := by
    rw [(partition_joint_eq_box_of_indep hi).1, smul_box_distrib]
  let a α := s α • kernelPartitionFiltration h.W (X'' α)
  let v α := s α • kernelPartitionFiltration h.W (quotBlockProj α)
  let ac α := a α ⊞₂ s α • kernelPartitionFiltration h.W (C α)
  let e α := v α ⊞₂ s α • kernelPartitionFiltration h.W (Y' α)
  let m := h.toPlaceEmbedding p
  let F (x : h.W.M.F) := m.b y (m.centeredFiltrationLift x)
  let P (x : σ → h.W.M.F) := finsetBoxFold univ x ⊞₂ r
  let ψ := F ∘ P
  have lower {A B : σ → Type} {V : ∀ α, DigitSampleSpace → A α} {Z : ∀ α, DigitSampleSpace → B α} {u : σ → h.W.M.F}
      (hu : ∀ α, IsNonpositiveOnFixedPoints (u α) ∧ IsFixedOverVariable (T α) (u α))
      (hV : ∀ α, IsFixedOverVariable (V α) (u α)) (hZT : ∀ α, IsDeterminedBy (Z α) (T α))
      (hi : ∀ α, Indep (Z α) (commonRefinement (V α) (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G))) :=
    placePairing_add_sum_part_le F iT iG hr hr0 hu hV hZT s
      (fun α ↦ (s α : ℝ) * conePairing y (kernelPartitionFiltration h.W (Z α))) fun α x hnx hfx ↦ by
        obtain ⟨a, ha, e⟩ := (finite_support_image_of_local_expansion (h := h) (hi α).1).smul (s α)
        have hf := DigitFiltrationStabilizerProjection.stabilizer_fixed_smul
          (partitionFiltration_fixed_by_stabilizer (hi α).1 (W := h.W)) (s α)
        simpa only [e, cone_pairing_smul_right] using place_pairing_of_independent_inputs hI p
          (hi α) ha (e.symm ▸ hf) hfx hnx.slopeMoment hy0.slopeMoment
  have s1 := lower (fun α ↦ sm (dx α)) (fun α ↦ fix (dx α)) dc
    (fun α ↦ ext α (hFirstEventualConstraint α) (dc α) (dx α))
  change ψ a + _ ≤ ψ ac at s1
  have hn : -(Fintype.card σ * s₀ * o) ≤ ∑ α, (s α : ℝ) * conePairing y (kernelPartitionFiltration h.W (C α)) := by
    simpa [nsmul_eq_mul, mul_assoc] using
      sum_le_sum (s := (univ : Finset σ)) fun α _ ↦
        show -((s₀ : ℝ) * o) ≤ (s α : ℝ) * conePairing y (kernelPartitionFiltration h.W (C α)) by
          nlinarith [hs α, ho α]
  have hdist : dist (P ac) (P e) ≤ Fintype.card σ * s₀ * φ := by
    refine (dist_box_le_sum_dist _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_finset_box_fold_le_sum _ _ _).trans ?_
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_assoc] using
      sum_le_sum (s := univ) fun α _ ↦ show dist (ac α) (e α) ≤ (s₀ : ℝ) * φ by
        dsimp only [ac, e, a, v]
        rw [joint (hFirstEventualConstraint α).symm, joint ((iXY α).mono (hJointInputFactorization α)
          (DigitProbabilityLemmas.determined_by_refl _)), dist_scale_cone_points]
        bound
  have s2 : ψ ac - radialNorm y * (Fintype.card σ * s₀ * φ) ≤ ψ e := by
    have dz x := (m.centered_lift_metric_and_slope x x).2.1
    have hl : ψ ac - ψ e ≤ _ := (abs_le.mp (abs_lift_pairing_error_le m hy0.slopeMoment (dz _) (dz _))).2
    linarith only [hl, mul_le_mul_of_nonneg_left ((m.dist_place_map_le _ _).trans hdist) (radial_norm_nonneg y)]
  have s3 : ψ e ≤ ψ v := placePairing_finsetBox_partition_le hI p iT iG hr hr0 hy0
    (fun α ↦ sm (dp α)) (fun α ↦ (fix (dp α)).mono (hJointInputFactorization α))
    (fun α ↦ (hXY α).snd) (fun α ↦ ext α (iXY α).symm (dY α) (dXT α)) dY
    (fun α ↦ remaining_digit_box_fixed hy dXT α (DigitProbabilityLemmas.determined_by_refl _)) s
  have i' α := ext α (iRx α).symm (rr α) (l α)
  have hz α := (pairing_joint_full_of_indep (i' α).symm
    (remaining_digit_box_fixed (G := G) hy dXT α (dX α))).2
  have hv α := joint ((iRx α).mono (dp' α) (DigitProbabilityLemmas.determined_by_refl _)) (s α)
  have s4 : ψ v ≤ ψ (fun α ↦ s α • kernelPartitionFiltration h.W (commonRefinement (quotBlockProj α) (Rx α))) := by
    simpa only [hz, mul_zero, sum_const_zero, add_zero, v, hv] using!
      lower (fun α ↦ sm (dp α)) (fun α ↦ (fix (dp α)).mono (dp' α)) rr i'
  change ψ a - _ - _ ≤ ψ _
  linarith only [s1, s2, s3, s4, hn]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
namespace ShuktaAnalysis.Field

open Fintype in
/-- Encodes almost-uniform finite fibers into equal-size blocks via an explicit bijection with controlled failure fraction. -/
theorem exists_uniform_fiber_block_encoding {Y Λ : Type} [Fintype Y] [DecidableEq Λ] [Nonempty Λ] (lam : Y → Λ) (good : Λ → Prop)
    [DecidablePred good] {s : ℕ} (hs : 1 ≤ s) {fiberUpper β a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hsize : a * fiberUpper ≤ s)
    (hFiberCardOrComparison : ∀ l, good l → s ≤ (Finset.univ.filter fun y ↦ lam y = l).card ∧
      (((Finset.univ.filter fun y ↦ lam y = l).card : ℕ) : ℝ) ≤ fiberUpper)
    (hExceptionalPrimeEstimate : (((Finset.univ.filter fun y ↦ ¬ good (lam y)).card : ℕ) : ℝ) ≤ β * card Y) :
    ∃ (e : Y ≃ Fin (card Y)) (i : Λ → ℕ) (j : ℕ → Λ),
      let h y := (e y : ℕ) / s
      (((Finset.univ.filter fun y ↦ ¬ (good (lam y) ∧ j (h y) = lam y ∧ i (lam y) = h y)).card : ℕ) : ℝ) ≤
        (β + (1 - a)) * card Y := by
  classical
  have hs l : ∃ t : Finset Y, t ⊆ Finset.univ.filter (fun y ↦ good l ∧ lam y = l) ∧
      (good l → t.card = s) := by
    by_cases hg : good l
    · simpa [hg, and_comm] using Finset.exists_subset_card_eq (hFiberCardOrComparison l hg).1
    · exact ⟨∅, by simp, by simp [hg]⟩
  choose T hT hC using hs
  have hT l y (hy : y ∈ T l) := (Finset.mem_filter.1 (hT l hy)).2
  let G := Finset.univ.filter fun y ↦ good (lam y)
  let K := G.image lam
  let k := K.card
  let g := K.equivFin
  have hK (l : Λ) : l ∈ K ↔ good l ∧ ∃ y, lam y = l := by
    simp [K, G]; grind
  let p y := y ∈ T (lam y)
  have hp y (hy : p y) := (hK _).2 ⟨(hT _ y hy).1, y, rfl⟩
  let F0 : {y // p y} ≃ Σ l : K, (T l.1 : Type) :=
    ⟨fun y ↦ ⟨⟨lam y.1, hp y.1 y.2⟩, ⟨y.1, y.2⟩⟩,
      fun ⟨l, y⟩ ↦ ⟨y.1, show y.1 ∈ T (lam y.1) from (hT l.1 y.1 y.2).2.symm ▸ y.2⟩, fun _ ↦ rfl,
      fun ⟨⟨l, hl⟩, y, hy⟩ ↦ by
        have e := (hT l y hy).2
        subst l
        rfl⟩
  let F := F0.trans ((Equiv.sigmaCongrRight fun l ↦
    (T l.1).equivFin.trans (finCongr (hC _ ((hK _).1 l.2).1))).trans
    ((Equiv.sigmaEquivProd K (Fin s)).trans (Equiv.prodCongr g (Equiv.refl _))))
  have hF : card {y // p y} = k * s := by simpa using card_congr F
  have hc : k * s + card {y // ¬ p y} = card Y := by
    rw [← hF, ← card_sum]
    exact card_congr (Equiv.sumCompl p)
  let e := (Equiv.sumCompl p).symm.trans
    ((Equiv.sumCongr (F.trans finProdFinEquiv) (equivFin {y // ¬ p y})).trans
      (finSumFinEquiv.trans (finCongr hc)))
  have hdiv y (hy : p y) : (e y : ℕ) / s = g ⟨lam y, hp y hy⟩ := by
    have h := congrArg (fun p : Fin k × Fin s ↦ (p.1 : ℕ))
      (finProdFinEquiv.symm_apply_apply (F ⟨y, hy⟩))
    change (finProdFinEquiv (F ⟨y, hy⟩) : ℕ) / s = _ at h
    simpa [e, Equiv.sumCompl_symm_apply_of_pos hy] using! h
  let i l : ℕ := if hl : l ∈ K then (g ⟨l, hl⟩).val else 0
  let j n : Λ := if hn : n < k then (g.symm ⟨n, hn⟩).1 else Classical.arbitrary Λ
  refine ⟨e, i, j, ?_⟩
  refine (Nat.cast_le.2 (Finset.card_le_card (Finset.monotone_filter_right _ (q := fun y ↦ ¬ p y) (fun y _ hy hpy ↦ ?_)))).trans ?_
  · simp only [hdiv y hpy] at hy
    have h := hp y hpy
    have hg := (g ⟨lam y, h⟩).isLt
    simp [i, j, k, h, hg, ((hK _).1 h).1] at hy
  rw [← card_subtype]
  have hG : (G.card : ℝ) ≤ k * fiberUpper := by
    rw [Finset.card_eq_sum_card_image lam G, Nat.cast_sum,
      ← show (∑ _ ∈ K, fiberUpper) = (k : ℝ) * fiberUpper by simp [k, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun l hl ↦
      (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))).trans
        (hFiberCardOrComparison l ((hK _).1 hl).1).2
  have hc' := congrArg ((↑) : ℕ → ℝ) hc
  push_cast at hc'
  have hG' : (G.card : ℝ) + ((Finset.univ.filter fun y ↦ ¬ good (lam y)).card : ℝ) = card Y := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y ↦ good (lam y))
  nlinarith only [mul_le_mul_of_nonneg_left hG ha, mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right ha1 (by positivity : 0 ≤ ((Finset.univ.filter fun y ↦ ¬ good (lam y)).card : ℝ)),
    hG', congrArg (a * ·) hG', hc', hExceptionalPrimeEstimate]

end ShuktaAnalysis.Field
open scoped BigOperators NumberField
open Classical
namespace ShuktaAnalysis.Field

section Box
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-- Finite coordinate box of side length Ω anchored at v with respect to an integral basis b. -/
def basisBox (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) : Finset O :=
  (Fintype.piFinset fun j ↦ Finset.Ico (v j) (v j + Ω)).map
    ⟨b.equivFun.symm, b.equivFun.symm.injective⟩

end Box

namespace BasisBoxLemmas
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem mem_basisBox_iff (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) (z : O) :
    z ∈ basisBox b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  change z ∈ (Fintype.piFinset _).map b.equivFun.symm.toEquiv.toEmbedding ↔ _
  rw [Finset.mem_map_equiv]
  simp only [Fintype.mem_piFinset, Finset.mem_Ico]
  rfl

end BasisBoxLemmas

namespace HasIntegralBasisBounds
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c} (hb : HasIntegralBasisBounds b c)
include hb

open Finset in
/-- Bounds the size of a coset in a basis box by comparing it with expanded and contracted boxes. -/
theorem card_basisBox_coset_mul_absNorm_le {𝔞 : Ideal (𝓞 L)} (ha : 𝔞 ≠ ⊥) (a : 𝓞 L) (v : D → ℤ) (Ω t : ℕ)
    (ht : c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t) :
    let B := (((basisBox b v Ω).filter fun z ↦ z - a ∈ 𝔞).card : ℝ) * Ideal.absNorm 𝔞
    B ≤ ((Ω : ℝ) + 2 * t) ^ Fintype.card D ∧
      (2 * t ≤ Ω → ((Ω : ℝ) - 2 * t) ^ Fintype.card D ≤ B) := by
  haveI := Ideal.finiteQuotientOfFreeOfNeBot 𝔞 ha
  haveI := Fintype.ofFinite (𝓞 L ⧸ 𝔞)
  obtain ⟨rep, hr, hs⟩ := hb.scalar_extension_comparison ha
  have hsize r j : |b.repr (rep r) j| ≤ (t : ℤ) := by
    exact_mod_cast (abs_basis_coeff_le_max b (rep r) j).trans ((hs r).trans ht)
  let C := (basisBox b v Ω).filter fun z ↦ z - a ∈ 𝔞
  let S := C ×ˢ (univ : Finset (𝓞 L ⧸ 𝔞))
  have hS : (S.card : ℝ) = C.card * Ideal.absNorm 𝔞 := by
    simp [S, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  let f (p : 𝓞 L × (𝓞 L ⧸ 𝔞)) := p.1 + rep p.2
  let g (x : 𝓞 L) :=
    let r := Ideal.Quotient.mk 𝔞 (x - a)
    (x - rep r, r)
  have hgf : Function.LeftInverse f g := by simp [Function.LeftInverse, f, g]
  have hmem {z r} (h : (z, r) ∈ S) := mem_filter.1 (mem_product.1 h).1
  have hfg : Set.LeftInvOn g f S := by
    rintro ⟨z, r⟩ hp
    have hz := Ideal.Quotient.eq.mpr (hmem hp).2
    simp [g, f, hz, hr]
  have cb v n : (basisBox b v n).card = n ^ Fintype.card D := by simp [basisBox]
  have bb := BasisBoxLemmas.mem_basisBox_iff b
  change (C.card : ℝ) * _ ≤ _ ∧ (_ → _ ≤ (C.card : ℝ) * _)
  rw [← hS]
  constructor
  · have hcard : S.card ≤ (basisBox b (fun j ↦ v j - t) (Ω + 2 * t)).card := by
      refine card_le_card_of_injOn f ?_ hfg.injOn
      rintro ⟨z, r⟩ h
      rw [mem_coe, bb]
      intro j
      have hz := (bb v Ω z).1 (hmem h).1 j
      have h := abs_le.mp (hsize r j)
      simp [f]
      omega
    simpa [cb] using (Nat.cast_le (α := ℝ)).2 hcard
  · intro hΩ
    have hcard : (basisBox b (fun j ↦ v j + t) (Ω - 2 * t)).card ≤ S.card := by
      refine card_le_card_of_injOn g ?_ hgf.injective.injOn
      intro z hz
      rw [mem_coe, mem_product, mem_filter]
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · rw [mem_coe, bb] at hz
        rw [bb]
        intro j
        have hj := hz j
        have h := abs_le.mp (hsize (Ideal.Quotient.mk 𝔞 (z - a)) j)
        simp only [g, map_sub b.repr, Finsupp.sub_apply]
        omega
      · rw [← Ideal.Quotient.eq_zero_iff_mem]
        simp [g, hr]
    simpa [cb, Nat.cast_sub hΩ] using
      (Nat.cast_le (α := ℝ)).2 hcard

end HasIntegralBasisBounds

namespace QuotientBoxFiber

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

/-- Computes the integral shift lift(x) - π * lift(y) in the ring of integers. -/
def shiftedBasisLift (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) {q yMod} (x : modularBasisCoordinates D q) (y : modularBasisCoordinates D yMod) : 𝓞 L :=
  liftModularBasisVector b x - π * liftModularBasisVector b y

def copyOnSubsetTensor (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q yMod : ℕ} (x : modularBasisCoordinates D q)
    (y : modularBasisCoordinates D yMod) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j ↦ b.repr (shiftedBasisLift b π x y) j / Ω, Ideal.Quotient.mk 𝔫 (shiftedBasisLift b π x y))

/-- Predicate asserting that a quotient-and-box label determines a π-divisible shift landing strictly inside the coordinate box. -/
def IsGoodQuotientBoxLabel (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω yMod t : ℕ) {q : ℕ} (x : modularBasisCoordinates D q)
    (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : Prop :=
  (∀ z : 𝓞 L, Ideal.Quotient.mk 𝔫 z = l.2 → liftModularBasisVector b x - z ∈ Ideal.span {π}) ∧
    ∀ z w : 𝓞 L, (∀ j, (Ω : ℤ) * l.1 j - t ≤ b.repr z j ∧ b.repr z j < (Ω : ℤ) * l.1 j + Ω + t) →
      liftModularBasisVector b x - z = π * w → ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < yMod

namespace QuotientBoxCounting

theorem lift_modBasisCoord_eq_self {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {yMod : ℕ} [NeZero yMod] (w : O)
    (h : ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < yMod) : liftModularBasisVector b (reduceBasisCoords b yMod w) = w := by
  exact b.ext_elem fun j ↦ by
    simp only [basis_repr_lift_modular_vector, reduceBasisCoords, ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

open Finset in
theorem card_coord_mem_mul_eq {yMod : ℕ} [NeZero yMod] (j : D) (S : Finset (ZMod yMod)) :
    (univ.filter fun y : modularBasisCoordinates D yMod ↦ y j ∈ S).card * yMod = S.card * yMod ^ Fintype.card D := by
  rw [← Fintype.piFinset_univ, ← Fintype.piFinset_update_eq_filter_piFinset_mem _ j (subset_univ S), Fintype.card_piFinset]
  simp only [Function.apply_update (fun _ ↦ Finset.card), card_univ, ZMod.card]
  rw [prod_update_of_mem (mem_univ _), prod_const, card_sdiff_of_subset (by simp), card_univ,
    card_singleton, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨j⟩)]

open Finset in
theorem card_zmod_boundary_le (yMod : ℕ) [NeZero yMod] {r : ℝ} (hr : 0 ≤ r) :
    (((univ : Finset (ZMod yMod)).filter fun k ↦ (k.val : ℝ) < r ∨ (yMod : ℝ) - r ≤ k.val).card : ℝ) ≤
      2 * r + 2 := by
  let m := ⌈r⌉₊
  let S := (univ : Finset (ZMod yMod)).filter fun k ↦ (k.val : ℝ) < r ∨ (yMod : ℝ) - r ≤ k.val
  have hm := Nat.le_ceil r
  have hcard : S.card ≤ (range m ∪ Ico (yMod - m) yMod).card := by
    apply card_le_card_of_injOn ZMod.val _ (ZMod.val_injective yMod).injOn
    intro k hk
    simp only [mem_coe, S, mem_filter, mem_univ, true_and] at hk
    simp only [mem_coe, mem_union, mem_range, mem_Ico]
    rcases hk with hk | hk
    · exact Or.inl (by exact_mod_cast hk.trans_le hm)
    · refine Or.inr ⟨?_, k.val_lt⟩
      apply Nat.sub_le_iff_le_add.2
      exact_mod_cast (show (yMod : ℝ) ≤ k.val + m by linarith)
  have h := hcard.trans (card_union_le _ _)
  rw [card_range, Nat.card_Ico] at h
  have hn : (S.card : ℝ) ≤ 2 * m := by exact_mod_cast (show S.card ≤ 2 * m by omega)
  linarith only [hn, Nat.ceil_lt_add_one hr]

end QuotientBoxCounting

open Fintype in
/-- Bounds the fiber cardinalities and bad-label fraction of the quotient-and-box projection map. -/
theorem quotientBoxLabel_fiber_bounds {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : HasIntegralBasisBounds b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (hLocalSupportConstraint : 𝔫 ≠ ⊥) (hIdealLeSpanPi : 𝔫 ≤ Ideal.span {π})
    (hN : (0 : ℝ) < Ideal.absNorm 𝔫) {R : ℝ} (hR1 : 1 ≤ R)
    (hInvPiHouseLeR : NumberField.house ((π : L)⁻¹) ≤ R) {Ω t : ℕ}
    (hct : c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / card D) ≤ t) (hOmegaFormula : 2 * t < Ω) {q yMod : ℕ} [NeZero yMod] (x : modularBasisCoordinates D q) :
    let s : ℕ := ⌈((Ω : ℝ) - 2 * t) ^ card D / Ideal.absNorm 𝔫⌉₊
    let fiberUpper : ℝ := ((Ω : ℝ) + 2 * t) ^ card D / Ideal.absNorm 𝔫
    let lam := copyOnSubsetTensor b π 𝔫 Ω (yMod := yMod) x
    let good := IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t x
    let fiber l := (Finset.univ.filter fun y ↦ lam y = l).card
    1 ≤ s ∧ (∀ l, good l → s ≤ fiber l ∧ (fiber l : ℝ) ≤ fiberUpper) ∧
      ((Finset.univ.filter fun y ↦ ¬ good (lam y)).card : ℝ) ≤
        2 * c ^ 4 * R * (Ω + t + 1) / yMod * (yMod : ℝ) ^ card D := by
  intro s fiberUpper lam good fiber
  have hc := hb.one_le
  have hΩ : (0 : ℤ) < Ω := by omega
  have hΩ' : (2 : ℝ) * t < Ω := by exact_mod_cast hOmegaFormula
  refine ⟨Nat.ceil_pos.mpr (div_pos (pow_pos (sub_pos.mpr hΩ') _) hN), ?_, ?_⟩
  · rintro ⟨v, a⟩ ⟨hg, hz⟩
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
    let base := fun j ↦ (Ω : ℤ) * v j
    let B := (basisBox b base Ω).filter fun z ↦ z - a' ∈ 𝔫
    have hbmem z : z ∈ B ↔ ((fun j ↦ b.repr z j / (Ω : ℤ)), Ideal.Quotient.mk 𝔫 z) = (v, a) := by
      simp [B, base, BasisBoxLemmas.mem_basisBox_iff, ← Ideal.Quotient.eq, ha', funext_iff,
        Int.ediv_eq_iff_of_pos hΩ, mul_comm]
    have key : fiber (v, a) = B.card := by
      refine Finset.card_nbij (shiftedBasisLift b π x) ?_ ?_ ?_
      · intro y hy
        exact (hbmem _).2 (Finset.mem_filter.mp hy).2
      · intro y _ y' _ e
        simp only [shiftedBasisLift, sub_right_inj] at e
        exact lift_modular_basis_vector_injective b (mul_left_cancel₀ hπ e)
      · intro z h
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hg z (congrArg Prod.snd ((hbmem z).1 h)))
        have hrep := hz z w (fun j ↦ by
          have h' := (BasisBoxLemmas.mem_basisBox_iff b base Ω z).1 (Finset.mem_filter.mp h).1 j
          dsimp [base] at h' ⊢
          omega) hw
        have he : shiftedBasisLift b π x (reduceBasisCoords b yMod w) = z := by
          rw [shiftedBasisLift, QuotientBoxCounting.lift_modBasisCoord_eq_self b w hrep, ← hw, sub_sub_cancel]
        exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbmem _).1 (he.symm ▸ h)⟩, he⟩
    rw [key]
    have h := hb.card_basisBox_coset_mul_absNorm_le hLocalSupportConstraint a' base Ω t hct
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hN).mpr (h.2 hOmegaFormula.le)), (le_div_iff₀ hN).mpr h.1⟩
  · let r : ℝ := c ^ 3 * R * (Ω + t)
    let A := (Finset.univ : Finset (ZMod yMod)).filter fun k ↦ (k.val : ℝ) < r ∨ (yMod : ℝ) - r ≤ k.val
    let F := fun j : D ↦ Finset.univ.filter fun y : modularBasisCoordinates D yMod ↦ y j ∈ A
    let B := Finset.univ.filter fun y ↦ ¬ good (lam y)
    have hsub : B ⊆ Finset.univ.biUnion F := by
      intro y hy
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, A, Finset.mem_filter]
      by_contra! hn
      let z0 := shiftedBasisLift b π x y
      apply hy
      refine ⟨fun z hz ↦ ?_, fun z w hz hw j ↦ ?_⟩
      · have he : liftModularBasisVector b x - z = π * liftModularBasisVector b y - (z - z0) := by
          dsimp [z0, shiftedBasisLift]
          ring
        rw [he]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π))
          (hIdealLeSpanPi (Ideal.Quotient.eq.mp hz))
      · have he : π * (w - liftModularBasisVector b y) = z0 - z := by
          dsimp [z0, shiftedBasisLift]
          linear_combination -hw
        have hbound : (basisCoeffMaxAbs b (z0 - z) : ℝ) ≤ Ω + t := by
          refine basis_coeff_max_abs_le b (by positivity) fun k ↦ ?_
          have hlo := (Int.ediv_eq_iff_of_pos hΩ (x := b.repr z0 k)).mp rfl
          have hhi := hz k
          rw [Int.mul_comm] at hlo
          dsimp [lam, copyOnSubsetTensor, z0] at hlo hhi
          exact_mod_cast (show |b.repr (z0 - z) k| ≤ (Ω : ℤ) + t by
            rw [map_sub, Finsupp.sub_apply, abs_le]
            dsimp only [z0]
            omega)
        have hu := (abs_basis_coeff_le_max b (w - liftModularBasisVector b y) j).trans
          ((hb.basis_max_coeff_le_of_mul_eq hπ hInvPiHouseLeR he).trans
            (mul_le_mul_of_nonneg_left hbound (by positivity) : _ ≤ r))
        rw [map_sub, Finsupp.sub_apply, basis_repr_lift_modular_vector] at hu
        push_cast at hu
        have hv := abs_le.mp hu
        exact ⟨by exact_mod_cast (show 0 ≤ (b.repr w j : ℝ) by linarith [(hn j).1]),
          by exact_mod_cast (show (b.repr w j : ℝ) < yMod by linarith [(hn j).2])⟩
    have hsum : B.card * yMod ≤ card D * (A.card * yMod ^ card D) := calc
      _ ≤ (∑ j : D, (F j).card) * yMod :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = _ := by rw [Finset.sum_mul]; simp [F, QuotientBoxCounting.card_coord_mem_mul_eq]
    have hcR : c ≤ c ^ 4 * R := by
      simpa [pow_succ', mul_assoc] using
        mul_le_mul_of_nonneg_left (show 1 ≤ c ^ 3 * R by bound) (by positivity : 0 ≤ c)
    have hA' : (card D : ℝ) * A.card ≤ 2 * c ^ 4 * R * (Ω + t + 1) := calc
      _ ≤ c * (2 * r + 2) := by
        gcongr
        · exact hb.card_le
        · exact QuotientBoxCounting.card_zmod_boundary_le yMod (by positivity)
      _ ≤ _ := by dsimp [r]; nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos yMod))]
    apply le_trans (show (B.card : ℝ) * yMod ≤ card D * (A.card * yMod ^ card D) by exact_mod_cast hsum)
    rw [← mul_assoc]
    gcongr

end QuotientBoxFiber
namespace QuotientBoxFiber

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

namespace QuotientBoxRecovery

end QuotientBoxRecovery

end QuotientBoxFiber
namespace QuotientBoxFiber

end QuotientBoxFiber
open scoped BigOperators NumberField
open Shukta DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

/-- Projects a modular coordinate vector to its ideal-quotient residue and Ω-block quotient coordinates. -/
def quotientBoxProjection (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q} (x : modularBasisCoordinates D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (liftModularBasisVector b x), optionalClassCode Ω x)

open QuotientBoxFiber in
/-- Constructs an almost-invertible quotient-and-box encoding of a shifted uniform modular coordinate pair. -/
theorem exists_quotientBox_fiber_encoding {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : HasIntegralBasisBounds b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (hLocalSupportConstraint : 𝔫 ≠ ⊥) (hIdealLeSpanPi : 𝔫 ≤ Ideal.span {π}) {rowKernel : ℝ}
    (hStructuralCompatibility : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ rowKernel) (hOneLeNormRoot : 1 ≤ rowKernel) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (hInvPiHouseLeR : NumberField.house ((π : L)⁻¹) ≤ R) {Ω : ℕ} (hSampleInhabitation : 1 ≤ Ω)
    {q yMod : ℕ} [NeZero q] [NeZero yMod] {X'' : DigitSampleSpace → modularBasisCoordinates D q} {Y₀ : DigitSampleSpace → modularBasisCoordinates D yMod} (hU : IsLocallyUniform (commonRefinement X'' Y₀)) :
    let X : DigitSampleSpace → modularBasisCoordinates D q := fun ω ↦ X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω))
    let τ₀ : ℝ := 10 * c ^ 5 * (R * yMod / q + R * ((Ω : ℝ) + rowKernel) / yMod + rowKernel / Ω)
    ∃ (C : DigitSampleSpace → ℕ) (Y' : DigitSampleSpace → modularBasisCoordinates D yMod), IsDeterminedBy C (commonRefinement X'' Y₀) ∧ Indep C X'' ∧ IsDeterminedBy Y' (commonRefinement X Y₀) ∧
      IsDeterminedBy Y₀ (commonRefinement X Y') ∧ IsLocallyUniform (commonRefinement X Y') ∧
      ∃ (f : modularBasisCoordinates D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod)
        (g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod → modularBasisCoordinates D q × ℕ),
        uniformEventProb (fun ω ↦ f (X'' ω, C ω) ≠ (quotientBoxProjection b 𝔫 Ω (X ω), Y' ω)) ≤ τ₀ ∧
        uniformEventProb (fun ω ↦ g (quotientBoxProjection b 𝔫 Ω (X ω), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ
  classical
  rename' Y₀ => Y0
  let proj := quotientBoxProjection b 𝔫 Ω (q := q)
  have hc1 := hb.one_le
  have hdc := hb.card_le
  have hR1 := (NumberField.one_le_house_of_isIntegral π.isIntegral_coe
    (NumberField.RingOfIntegers.coe_ne_zero_iff.2 hπ)).trans hR
  have hq := NeZero.pos q
  have hy := NeZero.pos yMod
  have hXY : IsLocallyUniform (commonRefinement X Y0) := hU.comp (equal_fiber_sizes_of_equiv
    (Equiv.prodCongrLeft fun y ↦ Equiv.subRight (reduceBasisCoords b q (π * liftModularBasisVector b y))))
  let t := ⌈c * rowKernel⌉₊
  have ht := Nat.le_ceil (c * rowKernel)
  have hNorm : (0 : ℝ) < Ideal.absNorm 𝔫 := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hLocalSupportConstraint)
  let d := Fintype.card D
  let N : ℝ := Ideal.absNorm 𝔫
  let a : ℝ := Ω - 2 * t
  let B : ℝ := Ω + 2 * t
  let wrapBound : ℝ := d * ⌊c ^ 3 * R * yMod⌋₊ / q
  let β : ℝ := 2 * c ^ 4 * R * (Ω + t + 1) / yMod
  let coverage := (a / B) ^ d
  let γ := β + (1 - coverage)
  have hc0 : 0 ≤ c := by linarith
  have hρ0 : 0 ≤ rowKernel := by linarith
  have hOmega' : (0 : ℝ) < Ω := Nat.cast_pos.2 hSampleInhabitation
  have ht2 : (t : ℝ) ≤ 2 * c * rowKernel := by
    nlinarith only [Nat.ceil_lt_add_one (mul_nonneg hc0 hρ0),
      one_le_mul_of_one_le_of_one_le hc1 hOneLeNormRoot]
  have hc2 : c ^ 2 ≤ c ^ 5 := by bound
  have hc4 : c ^ 4 ≤ c ^ 5 := by bound
  have hc5 : c ≤ c ^ 5 := by bound
  by_cases hOmegaFormula : 2 * t < Ω
  swap
  · have h1 : (1 : ℝ) ≤ τ := by
      have hω : (Ω : ℝ) ≤ 2 * t := by exact_mod_cast (le_of_not_gt hOmegaFormula)
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
      rw [← mul_div_assoc, le_div_iff₀ hOmega', one_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr hc5) hρ0, mul_nonneg hc0 hρ0]
    exact ⟨fun _ ↦ 0, Y0, fun _ _ _ ↦ rfl,
      hU.indep_generated_of_disjoint_supports.symm.mono (fun _ _ _ ↦ rfl) (DigitProbabilityLemmas.determined_by_refl X''),
      DigitProbabilityLemmas.determined_by_pair_right _ _, DigitProbabilityLemmas.determined_by_pair_right _ _, hXY, fun _ ↦ 0, fun _ ↦ 0,
      (DigitProbabilityLemmas.finite_entropy_formula _).trans h1, (DigitProbabilityLemmas.finite_entropy_formula _).trans h1⟩
  have ha : 0 ≤ a := sub_nonneg.mpr (by exact_mod_cast hOmegaFormula.le)
  have hB : 0 < B := by dsimp [B]; positivity
  have hnum : wrapBound + γ ≤ τ := by
    have h1 : wrapBound ≤ 10 * c ^ 5 * (R * yMod / q) := calc
      _ ≤ c * (c ^ 3 * R * yMod) / q := by
        dsimp only [wrapBound, d]
        gcongr
        exact Nat.floor_le (by positivity)
      _ = c ^ 4 * (R * yMod / q) := by ring
      _ ≤ _ := by gcongr; linarith
    have h2 : β ≤ 10 * c ^ 5 * (R * ((Ω : ℝ) + rowKernel) / yMod) := calc
      _ ≤ 2 * c ^ 4 * R * (5 * c * (Ω + rowKernel)) / yMod := by
        dsimp only [β]
        gcongr
        nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (Nat.cast_nonneg Ω)]
      _ = _ := by ring
    have hdif : a / B - 1 = -(4 * t / B) := by dsimp [a, B]; field_simp; ring
    have hp : 1 + d * (a / B - 1) ≤ coverage := one_add_mul_sub_le_pow (by linarith [div_nonneg ha hB.le]) d
    rw [hdif, mul_neg] at hp
    have h3 : 1 - coverage ≤ 10 * c ^ 5 * (rowKernel / Ω) := calc
      _ ≤ (d : ℝ) * (4 * t / B) := by linarith
      _ ≤ c * (4 * (2 * c * rowKernel) / Ω) := by
        gcongr
        dsimp [B]
        linarith [Nat.cast_nonneg (α := ℝ) t]
      _ = 8 * c ^ 2 * (rowKernel / Ω) := by ring
      _ ≤ _ := by gcongr; linarith
    dsimp only [γ, τ]
    linarith only [h1, h2, h3]
  let mk := Ideal.Quotient.mk 𝔫
  obtain ⟨rep, hrep, hRepNormBound⟩ := hb.scalar_extension_comparison hLocalSupportConstraint
  have hct := (mul_le_mul_of_nonneg_left hStructuralCompatibility hc0).trans ht
  let lam := copyOnSubsetTensor b π 𝔫 Ω (q := q) (yMod := yMod)
  let good := IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t (q := q)
  have hm x := quotientBoxLabel_fiber_bounds hb hπ hLocalSupportConstraint hIdealLeSpanPi hNorm
    hR1 hInvPiHouseLeR hct hOmegaFormula (yMod := yMod) (q := q) x
  have hf : coverage ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hB).2 (by dsimp [a, B]; bound))
  have hcover : coverage * (B ^ d / N) ≤ (⌈a ^ d / N⌉₊ : ℝ) := by
    simpa only [coverage, div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hB.ne')] using Nat.le_ceil (a ^ d / N)
  choose E I J hbad using fun x ↦ exists_uniform_fiber_block_encoding (lam x) (good x)
    (hm x).1 (by positivity : 0 ≤ coverage) hf hcover (hm x).2.1 (by simpa using (hm x).2.2)
  let H x y := (E x y : ℕ) / ⌈a ^ d / N⌉₊
  let P x y := good x (lam x y) ∧ J x (H x y) = lam x y ∧ I x (lam x y) = H x y
  let C ω := H (X'' ω) (Y0 ω)
  let corner (l : (𝓞 L ⧸ 𝔫) × (D → ℕ)) :=
    b.equivFun.symm fun j ↦ (Ω : ℤ) * l.2 j
  let corr l := rep (l.1 - mk (corner l))
  let anchor l := corner l + corr l
  let divPi := Function.invFun (π * ·)
  let divAt l (x : modularBasisCoordinates D q) := divPi (liftModularBasisVector b x - anchor l)
  let δ x := reduceBasisCoords b yMod (divAt (proj x) x)
  let Y' ω := Y0 ω + δ (X ω)
  have hW : uniformEventProb (fun ω ↦ liftModularBasisVector b (X ω) ≠ shiftedBasisLift b π (X'' ω) (Y0 ω)) ≤ wrapBound := by
    have hind := hU.indep_generated_of_disjoint_supports.mono (DigitProbabilityLemmas.determined_by_refl X'')
      (DigitProbabilityLemmas.determined_by_of_comp Y0 fun y ↦ -(π * liftModularBasisVector b y))
    simpa only [X, translateModularCoords, shiftedBasisLift, sub_eq_add_neg,
      ← reduce_basis_coords_hom_apply, map_neg] using
      prob_lift_translate_ne_add_le b hU.joint_uniform_fst hind (B := ⌊c ^ 3 * R * yMod⌋₊) (fun ω ↦ Nat.le_floor (by
        simp only [basisCoeffMaxAbs, map_neg, Finsupp.neg_apply, Int.natAbs_neg]
        change (basisCoeffMaxAbs b (π * liftModularBasisVector b (Y0 ω)) : ℝ) ≤ _
        grw [hb.basis_max_coeff_mul_le, hR]
        gcongr
        exact_mod_cast (basis_max_coeff_lift_lt_modulus b (Y0 ω)).le))
  have hF : uniformEventProb (fun ω ↦ ¬P (X'' ω) (Y0 ω)) ≤ γ := by
    let Q := fun p : modularBasisCoordinates D q × modularBasisCoordinates D yMod ↦ ¬P p.1 p.2
    change uniformEventProb (fun ω ↦ Q (commonRefinement X'' Y0 ω)) ≤ γ
    rw [DigitProbabilityLemmas.event_prob_of_locally_uniform hU Q, SharedLabelAssignment.uniformEventProb,
      Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Nat.cast_sum]
    rw [mul_left_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ ↦ by
      simpa only [Q, P, H, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hbad x
  have herr := (DigitFiltrationStabilizerProjection.event_prob_or_le_add hW hF).trans hnum
  let toNatLabel (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) := (l.2, fun j ↦ (l.1 j).toNat)
  let toIntLabel (l : (𝓞 L ⧸ 𝔫) × (D → ℕ)) := (fun j ↦ (l.2 j : ℤ), l.1)
  let f (p : modularBasisCoordinates D q × ℕ) :=
    let l := toNatLabel (J p.1 p.2)
    (l, reduceBasisCoords b yMod (divAt l p.1))
  let recover l (y : modularBasisCoordinates D yMod) :=
    reduceBasisCoords b q (anchor l + π * liftModularBasisVector b y)
  let g (p : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod) :=
    let x := recover p.1 p.2
    (x, I x (toIntLabel p.1))
  have div_eq {u w} (hu : u = π * w) : divPi u = w :=
    hu ▸ Function.leftInverse_invFun (mul_right_injective₀ hπ) w
  have hgood ω (hw : liftModularBasisVector b (X ω) = shiftedBasisLift b π (X'' ω) (Y0 ω))
      (hp : P (X'' ω) (Y0 ω)) :
      f (X'' ω, C ω) = (proj (X ω), Y' ω) ∧
      g (proj (X ω), Y' ω) = (X'' ω, C ω) := by
    let A := proj (X ω)
    let B := lam (X'' ω) (Y0 ω)
    let a := anchor A
    have h1 : toIntLabel A = B := by
      refine Prod.ext (funext fun j ↦ ?_) (congrArg mk hw)
      change (((X ω j).val / Ω : ℕ) : ℤ) = b.repr _ j / Ω
      rw [← hw, basis_repr_lift_modular_vector, Int.natCast_ediv]
    have h2 : toNatLabel B = A := congrArg toNatLabel h1.symm
    have ha : mk a = mk (liftModularBasisVector b (X ω)) := by
      simp [a, anchor, corr, mk, hrep, A, proj, quotientBoxProjection]
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hIdealLeSpanPi (Ideal.Quotient.eq.mp ha.symm))
    have hv' : liftModularBasisVector b (X'' ω) - a = π * (v + liftModularBasisVector b (Y0 ω)) := by
      rw [mul_add, ← hv, hw, shiftedBasisLift]
      ring
    have hY : Y' ω = reduceBasisCoords b yMod (v + liftModularBasisVector b (Y0 ω)) := by
      change Y0 ω + reduceBasisCoords b yMod (divPi _) = _
      rw [div_eq hv, reduce_basis_coords_add, reduce_basis_coords_lift, add_comm]
    have hr := hp.1.2 a _ (fun j ↦ by
      have hj : (A.2 j : ℤ) = B.1 j := congrFun (congrArg Prod.fst h1) j
      change _ * B.1 j - _ ≤ _ ∧ _ < _ * B.1 j + _ + _
      rw [← hj]
      simp only [a, anchor, map_add, Finsupp.add_apply, corner, ← Module.Basis.equivFun_apply,
        LinearEquiv.apply_symm_apply]
      simp only [Module.Basis.equivFun_apply]
      have h : |b.repr (corr A) j| ≤ (t : ℤ) := by
        exact_mod_cast (abs_basis_coeff_le_max b (corr A) j).trans ((hRepNormBound _).trans hct)
      have := abs_le.mp h
      omega) hv'
    have hr' : recover A (Y' ω) = X'' ω := by
      change reduceBasisCoords b q (a + π * liftModularBasisVector b (Y' ω)) = _
      rw [hY, QuotientBoxCounting.lift_modBasisCoord_eq_self b _ hr, ← hv', add_comm a, sub_add_cancel, reduce_basis_coords_lift]
    constructor
    · simp only [f, C]
      rw [hp.2.1, h2, show divAt A (X'' ω) = _ from div_eq hv', ← hY]
    · change (recover A (Y' ω), I (recover A (Y' ω)) (toIntLabel A)) = _
      rw [hr', h1]
      exact Prod.ext rfl hp.2.2
  refine ⟨C, Y', fun _ _ e ↦ congrArg (fun p ↦ H p.1 p.2) e, ?_,
    fun _ _ e ↦ congrArg (fun p ↦ p.2 + δ p.1) e, ?_, ?_, f, g,
    (ScalarQuotientBox.uniformEventProb_mono ?_).trans herr,
    (ScalarQuotientBox.uniformEventProb_mono ?_).trans herr⟩
  · have u := hU.comp (equal_fiber_sizes_of_equiv (Equiv.prodCongrRight E))
    exact u.indep_generated_of_disjoint_supports.symm.mono
      (DigitProbabilityLemmas.determined_by_of_comp _ (fun (k : Fin _) ↦ (k : ℕ) / _))
      (DigitProbabilityLemmas.determined_by_refl X'')
  · intro ω ω' e
    simp only [commonRefinement, Y', Prod.mk.injEq] at e
    exact add_right_cancel (e.1 ▸ e.2)
  · exact hXY.comp (equal_fiber_sizes_of_equiv (Equiv.prodCongrRight fun x ↦ Equiv.addRight (δ x)))
  all_goals
    intro ω h
    by_contra! hn
    first | exact h (hgood ω hn.1 hn.2).1 | exact h (hgood ω hn.1 hn.2).2

end ShuktaAnalysis.Field
end
end
end
