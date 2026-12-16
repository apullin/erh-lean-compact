module

public import PolynomialFiltration.GeneratedPairings
public import ShuktaDegree.DivisorObjectives
public import PolynomialFiltration.CompletedActions
public import ShuktaDegree.LatticeDegrees
public import Shukta.AnalyticPrerequisites
public import Filtration.Partition.GaussianPairLaws
public import Amplification.Lifts.CenteredComparisons
public import DigitFiltration.Probability.StabilizerGeometry
public import ShuktaDegree.Nodes.FiniteJetProfilesPart4
public import PolynomialFiltration.DivisorGeneration
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import ShuktaDegree.Nodes.FiniteJetProfilesPart2
public import ShuktaDegree.Nodes.FiniteJetProfiles
public import ShuktaDegree.Nodes.FiniteJetProfilesPart3
public import RankedSubspace.Tensor.IntervalMaps
public import PolynomialFiltration.GradedSaturation
public import RankedSubspace.ConstraintRealization
public import Filtration.Valued.ConvolutionMetric
public import TensorValuation.Graph.IntegralRestrictions
public import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Profiles.FiberFieldExpansion
public import Amplification.Windows.InterpolationScales
public import ShuktaDegree.AdelicConstruction
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Probability.LeaveOneOutProjection
public import DigitFiltration.Projective.SlicesAndFlats
public import Filtration.Geometry.CatZeroSpaces
public import DigitFiltration.Equivariance.RankedActions
public import DigitFiltration.Profiles.CombinationCores
public import DigitFiltration.Equivariance.PrimePowerActions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Amplification.Windows.QuarticTiles
public import DigitFiltration.Shears.CarrylessComparison
public import PrimeEstimate.DepthIntegrals

/-! Develops residue tower and integral Vandermonde constructions and bounds truncated depth integrals by prime-place valuation pairings. -/

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta

section
open MetricCone Shukta.PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}

theorem proj_kernel_ext_step {c c' : FiniteGradedFamilyFiltration M} (h : c.step = c'.step) : c = c' := by
  cases c; cases c'; cases h; rfl

/-- Lower-bounds the projective node pairing by half the squared-norm increment minus the squared norm of the added node. -/
theorem half_norm_sq_increment_sub_le_pairing (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData M (k + 1)) (hg : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (hz : ∀ v : Fin k, D'.z v.castSucc = D.z v) (hR : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    {p : K × K} (hp : p ≠ 0) :
    (radialNorm (D'.divisorFiltration.evaluationFiber p) ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber p) ^ 2) / 2 - radialNorm (D'.z (Fin.last k)) ^ 2 ≤
      D.divisorFiltration.finiteJetPairing (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
  classical
  let first_value_bound_pos : DivisorFiltrationData M (k + 1) :=
    { D' with
      z := fun v => if v = Fin.last k then 0 else D'.z v
      int := fun v => by
        split_ifs
        exacts [IsBoundedIntegralFiltration.inducedConstruction.mono (Nat.zero_le _), D'.int v] }
  have hD0 : first_value_bound_pos.divisorFiltration = D.divisorFiltration :=
    proj_kernel_ext_step <| funext fun a => by
      simpa using generated_step_shift_of_embedding D first_value_bound_pos Fin.castSuccEmb 0
        (fun v => ⟨1, by simp [first_value_bound_pos, hg v]⟩) (fun v => by simp [first_value_bound_pos, hz v]) (fun w hw => by
          obtain rfl : w = Fin.last k := Classical.byContradiction fun h => hw ⟨w.castPred h, by simp⟩
          simp [first_value_bound_pos]) a
  let nd : Fin (k + 1) → OnePoint K := fun v => if D'.g v 0 0 = 0 then OnePoint.infty else OnePoint.some (-(D'.g v 0 1) / D'.g v 0 0)
  have hExtKernelZero : ∀ v, D'.windowLogLinearForm v (toRealCoordinates (nd v)) = 0 := fun v => by
    simp only [DivisorFiltrationData.windowLogLinearForm, nd]
    split_ifs with h <;> simp [toRealCoordinates, h] <;> field_simp <;> ring
  have hinj : Function.Injective nd := FiltrationDegreeObjectives.node_injective_of_factor_zero D' hExtKernelZero
  let N := Finset.univ.image nd
  let z' := Function.extend nd D'.z 0
  let z0 : OnePoint K → M.F := fun s => if s = nd (Fin.last k) then 0 else z' s
  have hz' : ∀ v, D'.z v = z' (nd v) := fun v => (hinj.extend_apply _ _ v).symm
  have hNormNonneg : ∀ v, first_value_bound_pos.z v = z0 (nd v) := fun v => by simp [first_value_bound_pos, z0, hz', hinj.eq_iff]
  have hConvDiffIneq := ((first_value_bound_pos.is_filtration_degree_support (IsAdmissibleReindexing.trivialObject K) N z0 nd (fun s => by simp [N]) hExtKernelZero hNormNonneg).objective_support_variation_bound
    (D'.is_filtration_degree_support _ N z' nd (fun s => by simp [N]) hExtKernelZero hz')).2
  have hElementBoundOrMem : nd (Fin.last k) ∈ N := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  unfold CompletedFamilyFiltration.divisorDegree at hConvDiffIneq
  rw [hD0, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem _ hElementBoundOrMem, Finset.sum_eq_single_of_mem _ hElementBoundOrMem,
    show z0 (nd (Fin.last k)) = 0 from if_pos rfl, ← hz', CompletedFamilyFiltration.completed_filtration_pairing_zero, sub_zero, FiniteGradedFamilyFiltration.pairing_to_completed_filtration,
    ← cone_pairing_self, ← cone_pairing_self, FiniteGradedFamilyFiltration.inner_to_completed_filtration, FiniteGradedFamilyFiltration.inner_to_completed_filtration,
    FiniteGradedFamilyFiltration.generic_self_pairing_eq_fiber_norm_sq _ hp, FiniteGradedFamilyFiltration.generic_self_pairing_eq_fiber_norm_sq _ hp, dist_comm (0 : M.F)] at hConvDiffIneq
  · rw [← FiniteGradedFamilyFiltration.slope_pairing_eq_at_cutoff (D'.det _) D.divisorFiltration (D'.int _)]
    simp [IsAdmissibleReindexing.inverseIterate, FiniteGradedFamilyFiltration.asymptoticJetPairing, radialNorm,
      SaturatedGradedFamily.slope_pairing_eq_of_row_smul (by simp [projective_chart_det_eq_one]) _ (D'.det _)
        (FiltrationDegreeObjectives.exists_smul_first_row_of_point_root D' (hExtKernelZero (Fin.last k))).choose_spec] at hConvDiffIneq ⊢
    linarith
  all_goals intro s _ hs; simp [z0, hs]

/-- Upper-bounds the projective convolution energy by half the deficit between the node norm bound and the squared norm. -/
theorem node_conv_energy_le_half_norm_sq_diff (D : DivisorFiltrationData M k) {ζ : ℝ} (hζ : ∀ v, radialNorm (D.z v) ≤ ζ) {p : K × K} (hp : p ≠ 0) :
    D.divisorFiltration.degreeDefect ≤ ((k : ℝ) ^ 2 * ζ ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber p) ^ 2) / 2 := by
  have h := D.generated_integral_self_eq_pairing
  rw [DivisorFiltrationData.divisorDegree, D.divisorFiltration.generic_self_pairing_eq_fiber_norm_sq hp] at h
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ (ζ * radialNorm (D.divisorFiltration.evaluationFiber p)) fun v _ =>
    have hp' : firstRowKernelVector (D.g v) ≠ 0 := fun h => D.det v (by simp [firstRowKernelVector, Prod.ext_iff] at h; simp [Matrix.det_fin_two, h])
    have h2 : radialNorm (D.divisorFiltration.evaluationFiber (firstRowKernelVector (D.g v))) ≤ radialNorm (D.divisorFiltration.evaluationFiber p) := by
      nlinarith [radial_norm_nonneg (D.divisorFiltration.evaluationFiber (firstRowKernelVector (D.g v))), radial_norm_nonneg (D.divisorFiltration.evaluationFiber p),
        D.divisorFiltration.generic_self_pairing_eq_fiber_norm_sq hp', D.divisorFiltration.generic_self_pairing_eq_fiber_norm_sq hp]
    (slope_pairing_cutoff_bounds (D.det v) D.divisorFiltration (D.z v) (D.R v) (D.int v)).2.trans ((le_abs_self _).trans
      ((abs_cone_pairing_le_mul_norm _ _).trans (mul_le_mul (hζ v) h2 (radial_norm_nonneg _) ((radial_norm_nonneg _).trans (hζ v)))))
  simp at hsum
  nlinarith [sq_nonneg ((k : ℝ) * ζ - radialNorm (D.divisorFiltration.evaluationFiber p))]

/-- Rectangular Vandermonde matrix evaluated along the arithmetic progression v + P * i. -/
def arithProgVandermonde (P : ℕ) (v : ℤ) (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := fun i j => (v + P * (i : ℕ)) ^ (j : ℕ)

section
open Polynomial

def scaledLagrangeNumPoly (P q i : ℕ) : Polynomial ℤ := ∏ j ∈ (Finset.range q).erase i, (X - C ((P : ℤ) * j))

def scaledNodalPoly (P q : ℕ) : Polynomial ℤ := ∏ j ∈ Finset.range q, (X - C ((P : ℤ) * j))

def signedBinomWeight (q i : ℕ) : ℤ := (-1) ^ (q - 1 - i) * ((q - 1).choose i : ℤ)

theorem prod_range_sub_eq_factorial (i : ℕ) : ∏ j ∈ Finset.range i, ((i : ℤ) - j) = i.factorial := by
  induction i with
  | zero => simp
  | succ i ih => simp [Finset.prod_range_succ', Nat.factorial_succ, ih, mul_comm]

theorem prod_erase_range_sub_eq_factorial (i n : ℕ) :
    (∏ j ∈ (Finset.range (i + n + 1)).erase i, ((i : ℤ) - j)) * (-1) ^ n = i.factorial * n.factorial := by
  induction n with
  | zero => simp [Finset.range_add_one, prod_range_sub_eq_factorial]
  | succ n ih =>
    rw [← add_assoc, Finset.range_add_one, Finset.erase_insert_of_ne (by omega), Finset.prod_insert (by simp), Nat.factorial_succ]
    push_cast
    linear_combination (n + 1 : ℤ) * ih

theorem lagrange_num_eval_mul_binom_eq (P : ℕ) {q i : ℕ} (hi : i < q) :
    (scaledLagrangeNumPoly P q i).eval ((P : ℤ) * i) * signedBinomWeight q i = (P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i n)
  simp only [scaledLagrangeNumPoly, signedBinomWeight, eval_prod, eval_sub, eval_X, eval_C, ← mul_sub, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range,
    add_tsub_cancel_right, add_tsub_cancel_left, ← hc, Nat.cast_mul]
  linear_combination (P : ℤ) ^ (i + n) * ((i + n).choose i : ℤ) * prod_erase_range_sub_eq_factorial i n

theorem scaled_monomial_lagrange_expansion (P : ℕ) (hP : P ≠ 0) {q m : ℕ} (hm : m < q) :
    C ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) * X ^ m =
      ∑ i : Fin q, C (signedBinomWeight q i) * scaledLagrangeNumPoly P q i * C (((P : ℤ) * i) ^ m) := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin q => (P : ℤ) * i) (fun a b h => Fin.ext (by simpa [hP] using h))
    (fun k => ?_) ?_
  · rw [eval_finset_sum, Fintype.sum_eq_single k]
    · simp only [eval_mul, eval_C, eval_pow, eval_X]
      linear_combination ((P : ℤ) * k) ^ m * (lagrange_num_eval_mul_binom_eq P k.2).symm
    intro i hik
    rw [eval_mul, eval_mul, scaledLagrangeNumPoly, eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun h => hik (Fin.ext h).symm, Finset.mem_range.2 k.2⟩) (by simp)]
    simp
  rw [Fintype.card_fin]
  exact max_lt ((natDegree_C_mul_X_pow_le _ _).trans_lt hm) ((natDegree_sum_le_of_forall_le (n := q - 1) _ _ fun i _ =>
    (natDegree_mul_C_le _ _).trans ((natDegree_C_mul_le _ _).trans ((natDegree_finsetProd_X_sub_C_eq_card _ _).trans_le
      (by simp)))).trans_lt (by omega))

theorem trunc_mul_unipotent_sym_eq_coeff (v : ℤ) {q e : ℕ} (i : Fin q) (j : Fin e) :
    (trunc ℤ q e * homogeneousSubstitutionMatrix !![(1 : ℤ), v; 0, 1] e) i j = ((X + C v) ^ (j : ℕ)).coeff i := by
  simp only [Matrix.mul_apply, trunc]
  by_cases h : (i : ℕ) < e
  · rw [Fintype.sum_eq_single ⟨i, h⟩]
    · simp [homogeneousSubstitutionMatrix, rowLinearPolynomial]
    intro k hk
    rw [if_neg fun hik => hk (Fin.ext hik.symm), zero_mul]
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt]
    · rw [natDegree_pow, natDegree_X_add_C]
      omega
    · intro k _
      rw [if_neg (by omega), zero_mul]

/-- Factors the arithmetic-progression Vandermonde matrix over Z with controlled P-adic determinant valuation and explicit reduction mod P. -/
theorem exists_arith_prog_vandermonde_factor (P : ℕ) (hP : P.Prime) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    ∃ (reducedVandermonde : Matrix (Fin q) (Fin e) ℤ) (V L : Matrix (Fin q) (Fin q) ℤ),
      arithProgVandermonde P v q e = V * reducedVandermonde ∧ L * V = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • 1 ∧
      (∀ i j, (P : ℤ) ∣ reducedVandermonde i j - (trunc ℤ q e * homogeneousSubstitutionMatrix !![(1 : ℤ), v; 0, 1] e) i j) ∧
      padicValNat P (P ^ (q - 1) * (q - 1).factorial) ≤ 2 * q := by
  have := Fact.mk hP
  have hMinRatioMono : (scaledNodalPoly P q).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hNodalNatDegree : (scaledNodalPoly P q).natDegree = q := by
    rw [scaledNodalPoly, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
  have hr (j : ℕ) : ((X + C v) ^ j %ₘ scaledNodalPoly P q).natDegree < q :=
    (natDegree_modByMonic_lt _ hMinRatioMono fun h => by rw [h, natDegree_one] at hNodalNatDegree; omega).trans_eq hNodalNatDegree
  refine ⟨Matrix.of fun i j => ((X + C v) ^ (j : ℕ) %ₘ scaledNodalPoly P q).coeff i,
    Matrix.of fun i k => ((P : ℤ) * i) ^ (k : ℕ), Matrix.of fun k i => signedBinomWeight q i * (scaledLagrangeNumPoly P q i).coeff k,
    ?_, ?_, fun i j => ?_, ?_⟩
  · ext i j
    have h : eval ((P : ℤ) * i) ((X + C v) ^ (j : ℕ) %ₘ scaledNodalPoly P q) = eval ((P : ℤ) * i) ((X + C v) ^ (j : ℕ)) :=
      eval₂_modByMonic_eq_self_of_root (by
        rw [scaledNodalPoly, eval₂_finset_prod]; exact Finset.prod_eq_zero (Finset.mem_range.2 i.2) (by simp))
    rw [eval_eq_sum_range' (hr j), Finset.sum_range] at h
    simpa [Matrix.mul_apply, arithProgVandermonde, mul_comm, add_comm] using h.symm
  · ext k m
    have h := congrArg (coeff · k) (scaled_monomial_lagrange_expansion P hP.ne_zero m.2)
    simp only [finset_sum_coeff, coeff_C_mul, coeff_mul_C] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h.symm
  · rw [trunc_mul_unipotent_sym_eq_coeff, Matrix.of_apply, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hd := congrArg (coeff · i) (modByMonic_add_div (((X + C v) ^ (j : ℕ)).map (Int.castRingHom (ZMod P))) (X ^ q))
    simp only [coeff_add, coeff_X_pow_mul', if_neg (not_le.2 i.2), add_zero] at hd
    rw [← show (scaledNodalPoly P q).map (Int.castRingHom (ZMod P)) = X ^ q by simp [scaledNodalPoly, Polynomial.map_prod],
      ← map_modByMonic _ hMinRatioMono] at hd
    simpa only [coeff_map, eq_intCast] using hd.symm
  · rw [padicValNat.mul (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _), padicValNat.prime_pow]
    have := sub_one_mul_padicValNat_factorial (p := P) (q - 1)
    have := Nat.le_mul_of_pos_left (padicValNat P (q - 1).factorial) (Nat.sub_pos_of_lt hP.one_lt)
    omega

end
/-- Shows that nonzero nonnegative scaling commutes with the centered filtration projection. -/
theorem centered_proj_smul_of_ne_zero {L : Type*} [NormalizedCompleteValuedLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : ValuedFiltration L) : (t • x).centerBySlopeMoment = t • x.centerBySlopeMoment := by
  apply ValuedFiltration.ext
  funext a
  simp only [ValuedFiltration.centerBySlopeMoment, ValuedFiltration.step_translate_levels, ValuedFiltration.smul_filtration_step ht, ValuedFiltration.slope_moment_smul]
  congr 1
  field_simp

end

section
open MetricCone CompleteCAT0Space

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

/-- Proves approximate concavity of the place-embedding pairing along a geodesic segment between mean-zero filtrations. -/
theorem place_pairing_geodesic_almost_concave {y x x' : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hx : x.slopeMoment = 0) (hx' : x'.slopeMoment = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * v.b y (v.centeredFiltrationLift x) + t * v.b y (v.centeredFiltrationLift x') - radialNorm y * √((integratedDegreeDefect v x' x + integratedDegreeDefect v x x') / 2) ≤
      v.b y (v.centeredFiltrationLift (geodesicInterpolate x x' t)) := by
  have hvol : ∀ z : ValuedFiltration 𝔏, v.integerMatrixDegreeDefect (v.centeredFiltrationLift z) = 0 := fun z => (v.centered_lift_metric_and_slope z z).2.1
  have hlip := abs_lift_pairing_error_le v hy (hvol (geodesicInterpolate x x' t))
    (v.is_convex_nonempty_degree_fiber.convex _ ⟨v.centered_lift_mem_target x, hvol x⟩ _ ⟨v.centered_lift_mem_target x', hvol x'⟩ t ht).2
  have hgx := pow_le_pow_left₀ dist_nonneg ((v.centered_lift_metric_and_slope (geodesicInterpolate x x' t) x).1.trans (ValuedFiltration.centered_dist_le_dist v.total_valuation_eq_one _ x)) 2
  have hgx' := pow_le_pow_left₀ dist_nonneg ((v.centered_lift_metric_and_slope (geodesicInterpolate x x' t) x').1.trans (ValuedFiltration.centered_dist_le_dist v.total_valuation_eq_one _ x')) 2
  have h1 := dist_sq_geodesic_interpolate_le x x' x ht
  have h2 := dist_sq_geodesic_interpolate_le x x' x' ht
  rw [dist_comm (geodesicInterpolate x x' t)] at hgx hgx'
  simp only [dist_self, dist_comm x' x] at h1 h2
  have hd : dist (v.centeredFiltrationLift (geodesicInterpolate x x' t)) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') t) ≤
      √((integratedDegreeDefect v x' x + integratedDegreeDefect v x x') / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by
      nlinarith [dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') (v.centeredFiltrationLift (geodesicInterpolate x x' t)) ht,
        mul_le_mul_of_nonneg_left (hgx.trans h1) (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left (hgx'.trans h2) ht.1,
        mul_le_mul_of_nonneg_left (interSupportStabilizer v hx hx') (mul_nonneg ht.1 (sub_nonneg.2 ht.2)),
        mul_nonneg (add_nonneg (reduction_rank_gain_nonneg v hx' hx) (reduction_rank_gain_nonneg v hx hx')) (sq_nonneg (t - 1 / 2))]))
  linarith [(abs_le.1 hlip).1, v.filtration_busemann_slope_geodesic_concave y (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') t ht,
    mul_le_mul_of_nonneg_left hd (radial_norm_nonneg y)]

/-- Shows sub-homogeneity of the place-embedding pairing under scaling by a parameter in the unit interval. -/
theorem place_pairing_smul_ge_of_le_one {y x : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hx : x.slopeMoment = 0) {t : ℝ≥0} (ht : t ≤ 1) :
    (t : ℝ) * v.b y (v.centeredFiltrationLift x) ≤ v.b y (v.centeredFiltrationLift (t • x)) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
  have key := place_pairing_geodesic_almost_concave v hy ValuedFiltration.slope_moment_zero hx ht'
  have h0 : ∀ m, v.b 0 m = 0 := fun m => by simpa using v.busemann_scale_translate 0 0 x m
  rw [geodesic_interpolate_eq_box _ _ ht'] at key
  simpa [integratedDegreeDefect, h0, v.centered_filtration_lift_zero, v.filtration_busemann_slope_at_origin, conePairing, radialNorm,
    dist_comm (0 : ValuedFiltration 𝔏) x] using key

end

section
open MetricCone Shukta.DigitFiltrations

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {K : Set X}

/-- Each finite coordinate block can be renamed into a fresh block, with all fresh blocks pairwise disjoint and avoiding the forbidden coordinates. -/
theorem exists_disjoint_fresh_renamings {σ : Type} [DecidableEq σ] (s : Finset σ) (E : σ → Finset RichIndex) (V : Finset RichIndex) :
    ∃ (g : σ → DigitRenamingGroup) (J : σ → Finset RichIndex), (∀ i ∈ s, IsDigitBlockSwap (g i) (E i) (J i) ∧ Disjoint (J i) (E i ∪ V)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (J i) (J j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨g, J, h1, h2⟩ := ih
    obtain ⟨g', J', hJ', hex⟩ := exists_fresh_digit_block_swap (E a) (V ∪ s.biUnion J)
    simp only [Finset.disjoint_union_right, Finset.disjoint_biUnion_right] at hJ'
    have key := fun i hi => (hJ'.2.2 i hi).symm
    refine ⟨Function.update g a g', Function.update J a J', ?_, ?_⟩ <;> intros <;>
      simp only [Function.update_apply] <;> split_ifs <;> simp_all
theorem box_fold_mem_of_is_cone {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {K : Set X} (hK : IsBoxCone K) (u : σ → X)
    (l : List σ) (hu : ∀ j ∈ l, u j ∈ K) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l <;> simp_all [hK.zero, hK.box]
theorem indep_coord_partitions_of_disjoint {K M : Finset RichIndex} (h : Disjoint K M) : Indep (restrictDigitCoordinates K) (restrictDigitCoordinates M) :=
  indep_of_disjoint_coordinate_support (DigitProjectionLemmas.depends_on_restrict_digit_coordinates K) (DigitProjectionLemmas.depends_on_restrict_digit_coordinates M) h
theorem box_sum_empty_eq_zero {σ : Type} (u : σ → X) : finsetBoxFold (∅ : Finset σ) u = 0 := by
  simp

/-- On a flat subcone, the finite box sum over a product equals the iterated box sum. -/
theorem flat_box_sum_prod_eq_nested (h : IsFlatSubcone K) {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (u : σ × ι → X) (hu : ∀ k, u k ∈ K) :
    finsetBoxFold Finset.univ u = finsetBoxFold Finset.univ fun i => finsetBoxFold Finset.univ fun α => u (α, i) :=
  by refine h.ext ?_ ?_ fun z hz => ?_ <;> simp [h.pairing_finset_box_fold, h.finset_box_fold_mem_cone, Fintype.sum_prod_type_right, *]

theorem digit_iterated_box_sum_eq_metric {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (u : ℕ → X) :
    ∀ N, DigitFiltrations.iteratedBoxSum u N = MetricCone.iteratedBoxSum u N
  | 0 => rfl
  | N + 1 => by rw [DigitFiltrations.iteratedBoxSum, MetricCone.iteratedBoxSum, digit_iterated_box_sum_eq_metric u N]

namespace IntegerPrimePowerResidueTower

/-- The local pairing variation between two points of zero degree defect is bounded by radial norm times distance. -/
theorem abs_sub_b_le_norm_mul_dist {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) (y : ValuedFiltration 𝔏) {n n' : v.T.toShiftedLatticeSystem.X}
    (hn : v.integerMatrixDegreeDefect n = 0) (hn' : v.integerMatrixDegreeDefect n' = 0) : |v.b y n - v.b y n'| ≤ radialNorm y.centerBySlopeMoment * dist n n' := by
  have h0 m : v.b 0 m = 0 := by simpa using v.busemann_scale_translate 0 0 y m
  simpa [h0, ValuedFiltration.centered_filtration_zero, MetricCone.radialNorm] using (v.centered_lift_metric_and_slope y 0).2.2.2.2 n n' hn hn'

/-- The local pairing variation in its filtration argument is bounded by the filtration distance times the distance from the origin. -/
theorem abs_sub_b_le_dist_mul_dist_origin {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) (y y' : ValuedFiltration 𝔏) {n : v.T.toShiftedLatticeSystem.X}
    (hn : v.integerMatrixDegreeDefect n = 0) : |v.b y n - v.b y' n| ≤ dist y.centerBySlopeMoment y'.centerBySlopeMoment * dist n ShiftedLatticeFiltration.o := by
  simpa [v.filtration_busemann_slope_at_origin] using (v.centered_lift_metric_and_slope y y').2.2.2.2 n ShiftedLatticeFiltration.o hn v.defect_base_pow_eq_zero

theorem entropy_le_log_two_add_log_card {Γ : Type} [Fintype Γ] [Nonempty Γ] {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) :
    H Z ≤ Real.log 2 + Real.log (Fintype.card Γ) := by
  inhabit Γ
  nlinarith [entropy_le_of_prob_ne_constant integerNodeProjectiveConv default, DigitProbabilityLemmas.finite_entropy_formula fun ω => Z ω ≠ default,
    Real.binEntropy_le_log_two (p := uniformEventProb fun ω => Z ω ≠ default), Real.log_natCast_nonneg (Fintype.card Γ)]

end IntegerPrimePowerResidueTower

theorem box_sum_const_zero {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} (s : Finset σ) :
    finsetBoxFold s (fun _ => (0 : X)) = 0 :=
  finset_box_fold_eq_zero fun _ _ => rfl

end

namespace ResidueTowerConstruction

theorem lower_le_Y_and_seven_le_Y (sc : DigitApproximationScales) : sc.lo ≤ sc.Y ∧ 7 ≤ sc.Y := by
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (sc.ω.prime_weights_sum_one.trans_ne one_ne_zero)
  obtain ⟨h1, h2⟩ := sc.has_bounded_filtration_support P hP
  exact ⟨h1.trans h2, le_trans (by exact_mod_cast sc.ω.seven_le_supported_prime P hP) h2⟩

theorem cast_levels_le_scaleT (sc : DigitApproximationScales) : (sc.n : ℝ) ≤ sc.T := by
  have hY := lower_le_Y_and_seven_le_Y sc
  nlinarith [sc.depth_mul_log_endpoint_le, Nat.cast_nonneg (α := ℝ) sc.n,
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ sc.Y)]

theorem const_mul_pow_le_of_gap_bound {β T : ℝ} (hβ : 1 ≤ β) (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) :
    β * T ^ m ≤ (β * T) ^ m := by
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ hβ (by omega)

theorem short_interval_prime_support_mono {ω : PrimeWeightDistribution} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.HasShortIntervalPrimeSupport Y ζ) (hζ : ζ ≤ ζ') : ω.HasShortIntervalPrimeSupport Y ζ' :=
  fun P hP => (h P hP).imp_right (·.trans (by gcongr))

end ResidueTowerConstruction

theorem DigitApproximationScales.parameter_nonneg (sc : DigitApproximationScales) : 0 ≤ sc.Y := by
  linarith [ResidueTowerConstruction.lower_le_Y_and_seven_le_Y sc]

theorem mul_log_inv_le_two_sqrt {x : ℝ} (h0 : 0 ≤ x) : x * Real.log x⁻¹ ≤ 2 * √x := by
  have h1 := Real.log_le_self (inv_nonneg.2 (Real.sqrt_nonneg x))
  simp only [Real.log_inv, Real.log_sqrt h0] at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 h0, (div_eq_mul_inv x √x).symm.trans Real.div_sqrt]

theorem one_sub_mul_log_inv_le_self {x : ℝ} (h1 : x < 1) : (1 - x) * Real.log (1 - x)⁻¹ ≤ x := by
  have hp : 0 < 1 - x := by linarith
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hp)) hp.le, mul_inv_cancel₀ hp.ne']
/-- Three amplified grid cost terms are bounded by one power of the scale when each input factor satisfies its scale bound. -/
theorem amplified_grid_cost_le_scale_pow {c c' gridPrecisionExponent : ℕ} {u T E queryKeyBits ℓ : ℝ} (hu0 : 0 ≤ u) (hTimeScaleRelation : u ≤ T) (hT : 4 ≤ T)
    (hLeadingTermCondition : 0 ≤ E) (hExpFactorLeScale : E ≤ T) (hLogModulusFactorNonneg : 0 ≤ queryKeyBits) (hLogCommonModulusLeScale : queryKeyBits ≤ T) (hBasePos : 0 ≤ ℓ) (hLogBudgetPowLeScale : ℓ ^ c ≤ T) :
    2 * u ^ c' * (u ^ 2 * (T ^ gridPrecisionExponent * E * u ^ c)) * queryKeyBits + u ^ c' * (u ^ 2 * (T ^ gridPrecisionExponent * E * u ^ c)) * ℓ ^ c +
      u ^ c' * u * (u * (T ^ gridPrecisionExponent * E * u ^ c)) * ℓ ^ c ≤ T ^ (c' + gridPrecisionExponent + c + 5) := by
  calc _ = (2 * queryKeyBits + 2 * ℓ ^ c) * (u ^ (c' + c + 2) * T ^ gridPrecisionExponent * E) := by ring
    _ ≤ T * T * (T ^ (c' + c + 2) * T ^ gridPrecisionExponent * T) := by gcongr; nlinarith
    _ = _ := by ring

theorem depth_cost_le_beta_mul_scale {c a : ℕ} {u T β E : ℝ} (hu : 2 * (c : ℝ) ≤ u) (hu0 : 0 < u) (hβ : 0 ≤ β)
    (hLeadingTermCondition : 0 ≤ E) (hE : E ≤ 2 * u ^ a) (hT : u ^ (a + c + 2) ≤ T) :
    (c : ℝ) * (u * (β * E * u ^ c)) ≤ β * T := by
  rw [pow_succ] at hT
  calc _ ≤ c * (u * (β * (2 * u ^ a) * u ^ c)) := by gcongr
    _ = β * (u ^ (a + c + 1) * (2 * c)) := by ring
    _ ≤ _ := by gcongr; nlinarith [pow_pos hu0 (a + c + 1)]

/-- Constructs scale data from a supported prime weight distribution and bounds on its mass, dimension, and scale parameters. -/
theorem exists_prime_weight_scale_data (ω : PrimeWeightDistribution) {n : ℕ} {T e τ G lo Y : ℝ} (hw : ω.HasPrimeSupportInClosedInterval lo Y) (hn : 1 ≤ n)
    (hDigitCountMulLogYLe : n * Real.log Y ≤ T) (hT : 100 ≤ T) (hTopPowFourLeG : T ≤ G) (he : 0 < e) (hTimeErrorComparison : e ≤ 1 / T) (hτ : 0 < τ)
    (hMismatchToleranceLeError : τ ≤ (e / T) ^ 4) (hΛ : (G / e) ^ 20 ≤ ω.Λ) :
    ∃ sc : DigitApproximationScales, sc.ω = ω ∧ sc.n = n ∧ sc.T = T ∧ sc.e = e ∧ sc.τ = τ ∧ sc.G = G ∧ sc.lo = lo ∧ sc.Y = Y :=
  ⟨⟨ω, n, T, e, τ, G, lo, Y, hw, hn, hDigitCountMulLogYLe, hT, hTopPowFourLeG, he, hTimeErrorComparison, hτ, hMismatchToleranceLeError, hΛ⟩, by simp⟩

open MeasureTheory

theorem IsScaledIntegral.measurableSet_scaleBin (g : IsScaledIntegral) (i : ℕ) : MeasurableSet (g.encodedInput i) := measurableSet_Ioc

theorem IsScaledIntegral.scaled_grid_endpoint_succ (g : IsScaledIntegral) (i : ℕ) :
    g.β * Real.exp ((i + 1) * g.η) = g.β * Real.exp (i * g.η) * Real.exp g.η := by
  rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem IsScaledIntegral.gridInterval_disjoint (g : IsScaledIntegral) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.encodedInput i) (g.encodedInput j) :=
  g.disjoint_log_grid_intervals hij

theorem grid_indicator_sum_eq_of_mem (g : IsScaledIntegral) (c : ℕ → ℝ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.encodedInput i) :
    ∑ j ∈ Finset.range g.K, c j * (g.encodedInput j).indicator 1 μ = c i := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun j _ hj => by
    simp [Set.indicator_of_notMem fun h => hj (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem h hμ)]]
  simp [Set.indicator_of_mem hμ]

theorem grid_indicator_sum_eq_zero (g : IsScaledIntegral) (c : ℕ → ℝ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.encodedInput i) :
    ∑ j ∈ Finset.range g.K, c j * (g.encodedInput j).indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun j hj => by simp [Set.indicator_of_notMem (hμ j (Finset.mem_range.mp hj))]

theorem StepBoxUnion.eq_on_cell {g : IsScaledIntegral} (S : StepBoxUnion g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.encodedInput i) :
    S.stepWeightIntegrand μ = S.φ i ∧ S.centeredRankIntegrand μ = S.f i :=
  ⟨grid_indicator_sum_eq_of_mem g _ hi hμ, grid_indicator_sum_eq_of_mem g _ hi hμ⟩

theorem StepBoxUnion.eq_zero_off {g : IsScaledIntegral} (S : StepBoxUnion g) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.encodedInput i) :
    S.stepWeightIntegrand μ = 0 ∧ S.centeredRankIntegrand μ = 0 :=
  ⟨grid_indicator_sum_eq_zero g _ h, grid_indicator_sum_eq_zero g _ h⟩

theorem StepBoxUnion.fourier_integrand_eq_place_product {g : IsScaledIntegral} (S : StepBoxUnion g) (s μ : ℝ) :
    S.stepWeightIntegrand μ * min (S.centeredRankIntegrand μ * μ) s / μ =
      ∑ i ∈ Finset.range g.K, (g.encodedInput i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.2 hi₀) fun i _ hi => by
      simp [Set.indicator_of_notMem fun h => hi (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem h hμ)]]
    simp [S.eq_on_cell hi₀ hμ, Set.indicator_of_mem hμ]
  · push_neg at h
    rw [(S.eq_zero_off h).1, zero_mul, zero_div]
    exact (Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]).symm

theorem IsScaledIntegral.exp_mesh_le_and_sub_one_le (g : IsScaledIntegral) : Real.exp g.η - 1 ≤ 2 * g.η ∧ Real.exp g.η ≤ 4 / 3 := by
  have := g.log_step_le_one_fiftieth
  have h := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos g.log_step_pos]; linarith))
  rw [abs_of_pos g.log_step_pos] at h
  exact ⟨h, by linarith⟩

theorem StepBoxUnion.integrableOn_div_scaleBin {g : IsScaledIntegral} (S : StepBoxUnion g) (s : ℝ) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) (g.encodedInput i) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
  exact ContinuousOn.div (continuous_const.mul ((continuous_const.mul continuous_id).min continuous_const)).continuousOn
    continuousOn_id fun x hx => ((mul_pos g.base_scale_pos (Real.exp_pos _)).trans_le hx.1).ne'

/-- The truncated pairing integral is bounded by the grid pairing sum plus the accumulated mesh error. -/
theorem StepBoxUnion.truncated_integral_le_pairing_sum {g : IsScaledIntegral} (S : StepBoxUnion g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s)
    (hhi : 0 ≤ hi) {c d : ℝ} (hc : 4 * hi / P ≤ c) {φ : ℝ → ℝ}
    (hφ : ∀ μ ∈ Set.Ioc c d, S.stepWeightIntegrand μ * min (S.centeredRankIntegrand μ * μ) s / μ = φ μ) :
    (∫ μ in Set.Ioc c d, φ μ) - 2 * g.η * s * (g.K * g.η) ≤ S.valuationFiltrationPairingSum hi s P := by
  rw [← setIntegral_congr_fun measurableSet_Ioc hφ]
  have hη := g.log_step_pos
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  simp only [S.fourier_integrand_eq_place_product]
  rw [integral_finsetSum _ fun i _ => ((S.integrableOn_div_scaleBin s i).integrable_indicator measurableSet_Ioc).integrableOn,
    sub_le_iff_le_add, StepBoxUnion.valuationFiltrationPairingSum, Finset.sum_filter,
    show 2 * g.η * s * (g.K * g.η) = ∑ i ∈ Finset.range g.K, 2 * g.η ^ 2 * s by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring, ← Finset.sum_add_distrib]
  gcongr with i
  rw [integral_indicator (g.measurableSet_scaleBin i), Measure.restrict_restrict (g.measurableSet_scaleBin i)]
  split_ifs with h
  · have hint := S.integrableOn_div_scaleBin s i
    refine (setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioc fun μ hμ => ?_)
      Set.inter_subset_left.eventuallyLE).trans ?_
    · have hμ0 : 0 < μ := (mul_pos g.base_scale_pos (Real.exp_pos _)).trans hμ.1
      exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (le_min (mul_nonneg (Nat.cast_nonneg _) hμ0.le) hs)) hμ0.le
    have hc := g.scaled_grid_endpoint_succ i
    set lo := g.β * Real.exp (i * g.η)
    have hlo : 0 < lo := mul_pos g.base_scale_pos (Real.exp_pos _)
    have hle : lo ≤ lo * Real.exp g.η := le_mul_of_one_le_right hlo.le he1
    rw [show g.encodedInput i = Set.Ioc lo (lo * Real.exp g.η) by rw [← hc]; rfl] at hint ⊢
    have hm := mul_le_mul ((mul_le_of_le_one_left (le_min (mul_nonneg (Nat.cast_nonneg (S.f i)) hlo.le) hs)
      (show (S.φ i : ℝ) ≤ 1 by exact_mod_cast S.step_weight_le_one i)).trans (min_le_right _ s)) g.exp_mesh_le_and_sub_one_le.1 (by linarith) hs
    calc _ ≤ ∫ μ in Set.Ioc lo (lo * Real.exp g.η), (S.φ i : ℝ) * (Real.exp g.η * min ((S.f i : ℝ) * lo) s) * μ⁻¹ := by
          refine setIntegral_mono_on hint ((ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun μ hμ => ?_
          · exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => Set.mem_compl_singleton_iff.mpr (hlo.trans_le hx.1).ne')
          have := inv_nonneg.2 (hlo.trans hμ.1).le
          rw [div_eq_mul_inv]
          gcongr
          exact (min_le_min (by linarith [mul_le_mul_of_nonneg_left hμ.2 (Nat.cast_nonneg (α := ℝ) (S.f i))])
            (le_mul_of_one_le_left hs he1)).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
      _ = (S.φ i : ℝ) * (Real.exp g.η * min ((S.f i : ℝ) * lo) s) * g.η := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
            integral_inv_of_pos hlo (hlo.trans_le hle), mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hm hη.le]
  · have : g.encodedInput i ∩ Set.Ioc c d = ∅ := Set.eq_empty_iff_forall_notMem.2 fun μ ⟨⟨_, hμ⟩, hμ'⟩ => by
      rw [g.scaled_grid_endpoint_succ i] at hμ
      have h3 : 0 ≤ 3 * hi / P := by positivity
      have : 3 * hi / P * (4 / 3) = 4 * hi / P := by ring
      linarith [mul_lt_mul_of_pos_right (not_le.1 h) (Real.exp_pos g.η), mul_le_mul_of_nonneg_left g.exp_mesh_le_and_sub_one_le.2 h3, hc.trans_lt hμ'.1]
    rw [this, Measure.restrict_empty, integral_zero_measure]
    positivity

private theorem grid_base_lt_of_mem_cell {g : IsScaledIntegral} {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.encodedInput i) : g.β < μ :=
  (le_mul_of_one_le_right g.base_scale_pos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i) g.log_step_pos.le))).trans_lt hμ.1

private theorem exists_mem_exponential_grid_cell (g : IsScaledIntegral) {a b : ℕ} {μ : ℝ} (h1 : g.β * Real.exp (a * g.η) < μ)
    (h2 : μ ≤ g.β * Real.exp (b * g.η)) : ∃ i, a ≤ i ∧ i < b ∧ μ ∈ g.encodedInput i := by
  let e (j : ℕ) := g.β * Real.exp ((a + j : ℕ) * g.η)
  have := g.base_scale_pos
  have := g.log_step_pos
  have hab : a ≤ b := by
    by_contra! h
    exact (h1.trans_le h2).not_ge (by gcongr)
  have hm : μ ∈ Set.Ioc (e 0) (e (b - a)) := by
    simpa only [e, Nat.add_zero, Nat.add_sub_of_le hab] using
      (show μ ∈ Set.Ioc (g.β * Real.exp (a * g.η)) (g.β * Real.exp (b * g.η)) from ⟨h1, h2⟩)
  have hh := Ioc_subset_biUnion_Ioc (b - a) e hm
  simp only [Set.mem_iUnion, Finset.mem_range] at hh
  obtain ⟨j, hj, hc⟩ := hh
  refine ⟨a + j, by omega, by omega, ?_⟩
  simpa [e, IsScaledIntegral.encodedInput, add_assoc, Nat.cast_add] using hc

private theorem exp_smul_mem_shifted_grid_cell {g : IsScaledIntegral} {i : ℕ} (L : ℕ) {μ : ℝ} (hμ : μ ∈ g.encodedInput i) :
    Real.exp (L * g.η) * μ ∈ g.encodedInput (i + L) := by
  obtain ⟨h₁, h₂⟩ := hμ
  rw [g.scaled_grid_endpoint_succ i] at h₂
  have h := Real.exp_pos (L * g.η)
  simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc]
  rw [g.scaled_grid_endpoint_succ (i + L), Nat.cast_add, add_mul, Real.exp_add]
  exact ⟨by nlinarith only [mul_lt_mul_of_pos_left h₁ h], by nlinarith only [mul_le_mul_of_nonneg_left h₂ h.le]⟩

private theorem StepBoxUnion.centered_rank_integrand_nonneg {g : IsScaledIntegral} (S : StepBoxUnion g) (μ : ℝ) : 0 ≤ S.centeredRankIntegrand μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem StepBoxUnion.measurable_centered_rank_integrand {g : IsScaledIntegral} (S : StepBoxUnion g) : Measurable S.centeredRankIntegrand :=
  Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem StepBoxUnion.box_mask_mul_truncated_rank_eq {g : IsScaledIntegral} (S : StepBoxUnion g) (hφ : ∀ i, S.φ i = 1) {s : ℝ} (hs : 0 ≤ s)
    (μ : ℝ) : S.stepWeightIntegrand μ * min (S.centeredRankIntegrand μ * μ) s = min (S.centeredRankIntegrand μ * μ) s := by
  by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
  · obtain ⟨i, hi, hμ⟩ := h
    simp [S.eq_on_cell hi hμ, hφ]
  · push Not at h
    simp [S.eq_zero_off h, min_eq_left hs]

private theorem EquivariantLimitData.limit_threshold_eq_on_grid_cell {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.encodedInput j) :
    t.limitRankIntegrand μ = t.rankProfile j := by
  rw [EquivariantLimitData.limitRankIntegrand, if_neg (grid_base_lt_of_mem_cell hμ).not_ge]
  by_cases hj : j < g.K
  · exact grid_indicator_sum_eq_of_mem g _ hj hμ
  · rw [grid_indicator_sum_eq_zero g _ (fun i hi h => hj (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem h hμ ▸ hi)),
      t.zero j (by omega), Nat.cast_zero]

/-- Combines normalized depth estimates with valuation pairing bounds over a family of equivariant limits and a finite prime set. -/
theorem kernel_diff_le_sum_valuation_pairings {σ : Type} [Fintype σ] {g : IsScaledIntegral} {L : ℕ} (rankProfile : σ → EquivariantLimitData g L) (iA tileEnd : σ → ℕ)
    (hK : g.K ≤ 2 * L) (hL : ∀ α, L ≤ iA α ∧ iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K)
    (h1 : ∀ α i, iA α ≤ i → i < tileEnd α → (rankProfile α).rankProfile i = 1) (h0 : ∀ α i, tileEnd α ≤ i → (rankProfile α).rankProfile i = 0)
    {r : σ → ℝ} {F : σ → ℝ → ℝ} {m c M j₀ vr w a idxType B top ϑ : ℝ}
    (hD : ∀ α, DepthProfileBounds (r α) (rankProfile α).n (F α) (rankProfile α).limitRankIntegrand m c M j₀ vr a top)
    (hCoordinateRealization : vr = Real.exp (L * g.η)) (hBeyondThreshold : j₀ = g.β * vr) (hH : ∀ α, r α * a = g.β * Real.exp (tileEnd α * g.η))
    (hw : 0 < w) (hm : 0 < m) (ha : a = m ^ 2 * w) (hKappaSubLe : 0 ≤ idxType) (hIndexTimesStartDivWidthLe : idxType * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * idxType * quarticSmoothingKernel (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * (rankProfile α).limitRankIntegrand (r α * μ) ≤
      (∑ α, r α) * idxType * quarticSmoothingKernel (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * ((rankProfile α).n : ℝ) ≤ 4 * (∑ α, r α) * idxType + Fintype.card σ * B)
    (Ps : Finset Nat.Primes) (hP : ∀ P ∈ Ps, ∀ α, 4 * (r α * a) / (P : ℕ) ≤ g.β * Real.exp (iA α * g.η))
    (hStepNonneg : 0 ≤ ϑ) (s : σ → Nat.Primes → ℝ)
    (hs : ∀ α, ∀ P ∈ Ps, s α P = depth (F α) (rankProfile α).limitRankIntegrand j₀ vr (r α * a / (P : ℕ)) ∨
      (s α P = 0 ∧ depth (F α) (rankProfile α).limitRankIntegrand j₀ vr (r α * a / (P : ℕ)) ≤ ϑ)) :
    (∑ α, r α) * idxType * a * ∑ P ∈ Ps, Real.log (P : ℕ) *
        (integratedQuarticKernel (m ^ 2 / (P : ℕ)) / m ^ 2 -
          integratedQuarticKernel (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ∑ P ∈ Ps, Real.log (P : ℕ) * (∑ α, (4 * (rankProfile α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
    ∑ P ∈ Ps, Real.log (P : ℕ) * ∑ α, ((g.intervalBlockBox (iA α) (tileEnd α)).valuationFiltrationPairingSum (r α * a) (s α P) (P : ℕ) +
      ((rankProfile α).rankDropPrefixBox (iA α)).valuationFiltrationPairingSum (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
      s α P * Real.log (P : ℕ)) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  gcongr with P hPs
  rw [mul_left_comm, ← mul_sub]
  gcongr
  rw [sub_le_iff_le_add]
  refine (sub_le_iff_le_add.1 (kernel_integral_le_sum_depth hD hw hm ha hKappaSubLe hIndexTimesStartDivWidthLe hB hF ht hn
    (Nat.cast_pos.2 P.2.pos))).trans ?_
  rw [← add_assoc, add_le_add_iff_right, ← Finset.sum_add_distrib]
  gcongr with α
  obtain ⟨hL, hAuxiliaryWitnessSpec, htA⟩ := hL α
  have hSamplingBoxNormLtPrime := hP P hPs α
  have hP : 2 ≤ (P : ℕ) := P.2.two_le
  specialize hs α P hPs
  specialize hD α
  specialize hH α
  specialize h1 α
  specialize h0 α
  set s := s α P
  set rankProfile := rankProfile α
  set iA := iA α
  set tileEnd := tileEnd α
  set r := r α
  set F := F α
  set P := (P : ℕ)
  let B := rankProfile.rankDropPrefixBox iA
  let T := g.intervalBlockBox iA tileEnd
  let b := B.centeredRankIntegrand
  let t := T.centeredRankIntegrand
  let f μ := b μ + t μ
  let E (i : ℕ) := g.β * Real.exp (i * g.η)
  let x := E iA
  let H := r * a
  let D := depth F rankProfile.limitRankIntegrand j₀ vr
  change H = E tileEnd at hH
  have hβ := g.base_scale_pos
  have hη := g.log_step_pos
  have em : Monotone E := fun i j hij => by dsimp [E]; gcongr
  have e0 : E 0 = g.β := by simp [E]
  have hx : 0 < x := by dsimp [x, E]; positivity
  have xH : x ≤ H := hH ▸ em hAuxiliaryWitnessSpec
  have hH0 := hx.trans_le xH
  have hs0 : 0 ≤ s := hs.elim (fun h => h ▸ (depth_nonneg_and_le_min hD (div_pos hH0 (by positivity))).1) fun h => h.1.ge
  have cell {i μ} (hi : i < g.K) (hm : μ ∈ g.encodedInput i) :
      b μ = (if i < iA then (rankProfile.binomialLayer i : ℝ) else 0) ∧
      t μ = (if iA ≤ i ∧ i < tileEnd then 1 else 0) := by
    change B.centeredRankIntegrand μ = _ ∧ T.centeredRankIntegrand μ = _
    rw [(B.eq_on_cell hi hm).2, (T.eq_on_cell hi hm).2]
    simp only [B, T, EquivariantLimitData.rankDropPrefixBox, IsScaledIntegral.intervalBlockBox,
      Nat.cast_ite, Nat.cast_zero, Nat.cast_one, and_self]
  have off {μ} (h : ∀ i < g.K, μ ∉ g.encodedInput i) : b μ = 0 ∧ t μ = 0 :=
    ⟨(B.eq_zero_off h).2, (T.eq_zero_off h).2⟩
  have fn μ : 0 ≤ f μ :=
    add_nonneg (B.centered_rank_integrand_nonneg μ) (T.centered_rank_integrand_nonneg μ)
  have fr (i : ℕ) : (rankProfile.rankProfile i : ℝ) ≤ rankProfile.n :=
    Nat.cast_le.mpr (rankProfile.anti (Nat.zero_le i))
  have fb μ : f μ ≤ rankProfile.n := by
    change b μ + t μ ≤ _
    by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
    · obtain ⟨i, hi, hm⟩ := h
      obtain ⟨hb, ht⟩ := cell hi hm
      rw [hb, ht]
      by_cases h : i < iA
      · have hn : (rankProfile.binomialLayer i : ℝ) ≤ rankProfile.rankProfile i :=
          Nat.cast_le.mpr (Nat.sub_le _ _)
        simpa [h, show ¬ iA ≤ i by omega] using hn.trans (fr i)
      · by_cases h' : iA ≤ i ∧ i < tileEnd
        · simpa [h, h', h1 i h'.1 h'.2] using fr i
        · simp [h, h']
    · push Not at h
      simp [off h]
  have t0 μ (hm : μ ≤ x) : t μ = 0 := by
    by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
    · obtain ⟨i, hi, hc⟩ := h
      have hn : ¬ iA ≤ i := fun h => (hm.trans (em h)).not_gt hc.1
      simp [(cell hi hc).2, hn]
    · push Not at h
      exact (off h).2
  have bt {μ} (hm : μ ∈ Set.Ioc x H) : b μ = 0 ∧ t μ = 1 := by
    obtain ⟨i, hi, hj, hc⟩ := exists_mem_exponential_grid_cell g hm.1 (hm.2.trans_eq hH)
    obtain ⟨hb, ht⟩ := cell (lt_of_lt_of_le hj htA) hc
    exact ⟨by simpa [hi.not_gt] using hb, by simpa [hi, hj] using ht⟩
  have limit {μ} (hm : μ ≤ E L) : rankProfile.limitRankIntegrand μ = rankProfile.n := by
    by_cases h : μ ≤ g.β
    · simp [EquivariantLimitData.limitRankIntegrand, EquivariantLimitData.n, h]
    · obtain ⟨i, -, hi, hc⟩ := exists_mem_exponential_grid_cell g (a := 0)
        (by simpa using not_le.mp h) hm
      rw [rankProfile.limit_threshold_eq_on_grid_cell hc, rankProfile.flat i hi]
      rfl
  have db μ (hm : μ ∈ Set.Ioc 0 H) : 0 ≤ D μ ∧ D μ ≤ μ * f μ := by
    refine ⟨(depth_nonneg_and_le_min hD hm.1).1,
      (depth_le_mul_threshold_sub hD hm).trans (mul_le_mul_of_nonneg_left ?_ hm.1.le)⟩
    by_cases h : μ ≤ g.β
    · rw [limit (h.trans (e0 ▸ em (Nat.zero_le L))), limit (show vr * μ ≤ E L by
        rw [hCoordinateRealization]
        simpa only [E, mul_comm g.β] using mul_le_mul_of_nonneg_left h (Real.exp_nonneg (L * g.η))), sub_self]
      exact fn μ
    · obtain ⟨i, -, hi, hc⟩ := exists_mem_exponential_grid_cell g (a := 0)
        (by simpa using not_le.mp h) (hm.2.trans_eq hH)
      obtain ⟨hb, ht⟩ := cell (hi.trans_le htA) hc
      change _ ≤ b μ + t μ
      rw [rankProfile.limit_threshold_eq_on_grid_cell hc, hCoordinateRealization,
        rankProfile.limit_threshold_eq_on_grid_cell (exp_smul_mem_shifted_grid_cell L hc), hb, ht]
      by_cases h : i < iA
      · have hn : ¬ iA ≤ i := by omega
        simp [h, hn, EquivariantLimitData.binomialLayer,
          Nat.cast_sub (rankProfile.anti (Nat.le_add_right i L))]
      · have hh : iA ≤ i := by omega
        simp [h, hh, hi, h1 i hh hi, h0 (i + L) (by omega)]
  have main := depth_integral_le_truncated_integrals fn fb
    ((B.measurable_centered_rank_integrand).add T.measurable_centered_rank_integrand)
    (fun μ hm => by simp [f, off fun i _ hc => hm.not_gt (grid_base_lt_of_mem_cell hc)])
    (fun μ hm => by simp [f, bt hm])
    (depth_monotoneOn_pos hD) db hβ
    (e0 ▸ (em (Nat.zero_le iA)).trans xH) hx xH (by exact_mod_cast hP)
    hSamplingBoxNormLtPrime hStepNonneg hs
  have G₁ := B.truncated_integral_le_pairing_sum (P := P) hs0 hx.le le_rfl (d := x) (φ := fun μ => min (μ * f μ) s / μ) fun μ hμ => by
    simp only [f, t0 μ hμ.2, add_zero, B.box_mask_mul_truncated_rank_eq (fun _ => rfl) hs0, mul_comm μ (b μ), b]
  have G₂ := T.truncated_integral_le_pairing_sum hs0 hH0.le hSamplingBoxNormLtPrime (d := H) (φ := fun μ => min μ s / μ) fun μ hμ => by
    rw [T.box_mask_mul_truncated_rank_eq (fun _ => rfl) hs0, show T.centeredRankIntegrand μ = 1 from (bt hμ).2, one_mul]
  dsimp [B, T, x, E, H] at main G₁ G₂
  linarith only [main, G₁, G₂]

end ShuktaAnalysis
end
end
end
