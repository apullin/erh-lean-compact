module

public import ShuktaDegree.AdelicConstruction
import Filtration.Valued.StepComparisons
import Filtration.Partition.GaussianPairLaws
import Filtration.Valued.ConvolutionMoments
import ShuktaDegree.Elimination.LocalMatrixDefects
public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization
public import ShuktaDegree.Nodes.TelescopingBudgets
public import ShuktaDegree.Nodes.FiniteJetProfilesPart5
public import ShuktaDegree.Nodes.RationalMatrixBounds

/-! Defines the four-node configuration for coprime additive triples and bounds graph pullback degrees using local defects and weighted jet deficits. -/

section
@[expose] public section

noncomputable section
namespace Shukta
namespace AbcNodePairings
open MetricCone ArithmeticShukta

open Finset in
theorem sum_ioc_eq_reverse_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (R - j))]
  refine sum_nbij' (fun i ↦ ((R : ℤ) - i).toNat) (fun j ↦ R - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [mem_Ioc, mem_range] at hi ⊢
  all_goals try omega
  rw [← Int.cast_natCast (R := ℝ) ((R : ℤ) - i).toNat, Int.toNat_of_nonneg (by omega)]
  push_cast; ring_nf

/-- Returns the finite set of prime divisors of a natural number, using bundled primes. -/
def natPrimeFactorSet (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem mem_prime_factor_set_iff_dvd {u : ℕ} (hu : u ≠ 0) {ℓ} : ℓ ∈ natPrimeFactorSet u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (by simp [ℓ.2, hu])

theorem disjoint_prime_factors_of_coprime {u v : ℕ} (hu : u ≠ 0) (statusFlagWeight : v ≠ 0) (h : u.Coprime v) :
    Disjoint (natPrimeFactorSet u) (natPrimeFactorSet v) :=
  Finset.disjoint_left.2 fun ℓ hu' hv' ↦ ℓ.2.ne_one
    (Nat.eq_one_of_dvd_coprimes h ((mem_prime_factor_set_iff_dvd hu).1 hu') ((mem_prime_factor_set_iff_dvd statusFlagWeight).1 hv'))

theorem sum_log_mul_val_eq_log_nat {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ natPrimeFactorSet u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  refine ((hasSum_sum_of_ne_finset_zero fun ℓ hℓ ↦ ?_).unique (hasSum_log_mul_padicValInt u)).trans
    (by simp)
  rw [padicValInt.eq_zero_of_not_dvd fun d ↦ hℓ ((mem_prime_factor_set_iff_dvd hu).2 (Int.natCast_dvd_natCast.1 d))]
  simp

variable {A : ArithmeticShukta}

theorem valuation_pairing_eq_prime_factor_sum {u : ℕ} (hu : u ≠ 0) y z :
    A.valuationFiltrationPairingSum u y z = ∑ ℓ ∈ natPrimeFactorSet u, A.primeValuationFiltrationPairing ℓ u y z :=
  valuation_pairing_eq_sum_of_prime_cover (by exact_mod_cast hu) y z _ fun _ h ↦
    (mem_prime_factor_set_iff_dvd hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem radial_norm_le_support_radius (hz : PolynomialFiltrations.IsBoundedIntegralFiltration z R) : radialNorm z ≤ R :=
  (grid_filtration_one_iff_integer_steps.2 hz).has_bounded_filtration_support.radial_norm_le_support_radius R.cast_nonneg A.mass.le

theorem centered_norm_le_norm (hz : PolynomialFiltrations.IsBoundedIntegralFiltration z R) : radialNorm z.centerBySlopeMoment ≤ R :=
  (ValuedFiltration.centered_norm_le_norm (L := A.M.Sub Unit) A.mass z).trans (radial_norm_le_support_radius hz)

theorem abs_mean_le_of_integral_cutoff (hz : PolynomialFiltrations.IsBoundedIntegralFiltration z R) : |z.slopeMoment| ≤ R :=
  (ValuedFiltration.abs_slope_moment_le_radial_norm (L := A.M.Sub Unit) A.mass z).trans (radial_norm_le_support_radius hz)

def subspaceCodimension (z : A.M.F) R (j : Fin (2 * R)) := 1 - RankedSubspaceSystem.subspaceRank (z.step (R - j))

theorem jet_rank_deficit_mem_Icc (j : Fin (2 * R)) : subspaceCodimension z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((RankedSubspaceSystem.subspace_rank_mono le_top).trans_eq A.mass), sub_le_self _ (RankedSubspaceSystem.subspace_rank_nonneg _)⟩

open Finset Int in
theorem sum_step_deficit_eq_total (hz : PolynomialFiltrations.IsBoundedIntegralFiltration z R) : ∑ j, subspaceCodimension z R j = R - z.slopeMoment := by
  have hm : totalValuation (A.M.Sub Unit) = 1 := A.mass
  have W := (grid_filtration_one_iff_integer_steps.2 hz).has_bounded_filtration_support
  have hc : (Ioc (-(R : ℤ)) R).filter (· ≤ 0) = Ioc (-(R : ℤ)) 0 := by
    ext; simp; omega
  rw [ValuedFiltration.slope_moment_eq_integral_centered_val, integral_grid_step_eq_finset_sum one_pos (r := R) (fun a ↦ ?_) (fun a ha ↦ ?_)
    (fun a ha ↦ ?_)]
  · simp [subspaceCodimension, ← sum_ioc_eq_reverse_range R fun a ↦ RankedSubspaceSystem.subspaceRank (z.step a), hc, hm, RankedSubspaceSystem.lattice_val_eq_subspace_rank,
      sum_sub_distrib]; ring
  · simp only [one_mul, div_one, ← hz.1 a, cast_nonpos, ceil_le, cast_zero]
  · simp [W.low a (by simpa using ha), (ha.trans (by simp) : a ≤ 0), totalValuation]
  · simp [W.high a (by simpa using ha), NormalizedCompleteValuedLattice.val_bot, (by simpa using ha : (R : ℝ) < a).trans_le']

/-- Sums the rank deficits of the finite jet steps weighted by their positions in the descending grid. -/
def jetDeficitMoment (z : A.M.F) R := ∑ j : Fin (2 * R), subspaceCodimension z R j * j

theorem jet_deficit_moment_nonneg : 0 ≤ jetDeficitMoment z R :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (jet_rank_deficit_mem_Icc j).1 (Nat.cast_nonneg _)

theorem jet_deficit_moment_le_two_mul_sq : jetDeficitMoment z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ ↦
    mul_le_of_le_one_left (Nat.cast_nonneg _) (jet_rank_deficit_mem_Icc j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ)), ← Nat.cast_sum]
  exact_mod_cast (by nlinarith [Finset.sum_range_id_mul_two (2 * R),
    Nat.mul_le_mul_left (2 * R) (Nat.sub_le (2 * R) 1)] : ∑ i ∈ Finset.range (2 * R), i ≤ 2 * R ^ 2)

open Finset in
/-- The weighted sum of jet rank deficits against an affine function equals its constant contribution minus its slope times the deficit moment. -/
theorem sum_deficit_mul_affine_eq (hz : PolynomialFiltrations.IsBoundedIntegralFiltration z R) {f : Fin (2 * R) → ℝ} (α β : ℝ)
    (hf : ∀ j, f j = α - β * j) :
    ∑ j, subspaceCodimension z R j * f j = α * (R - z.slopeMoment) - β * jetDeficitMoment z R := by
  rw [← sum_step_deficit_eq_total hz, jetDeficitMoment, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [hf]; ring

open Real in
theorem mul_log_twice_nat_le_quadratic {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) :
    mulLogTwiceNat m ≤ 32 * n ^ 2 * log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m : ℝ) ≤ 8 * n ^ 2 := by exact_mod_cast h
  have hL := log_nonneg (by linarith : (1 : ℝ) ≤ 2 * n)
  obtain rfl | h0 := m.eq_zero_or_pos
  · simp [mulLogTwiceNat]; nlinarith [sq_nonneg (n : ℝ)]
  have := log_le_log (by positivity)
    (by nlinarith [pow_le_pow_right₀ hn' (by norm_num : 2 ≤ 4)] : 2 * (m : ℝ) ≤ (2 * n) ^ 4)
  push_cast [log_pow] at this
  unfold mulLogTwiceNat; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)]

end AbcNodePairings
end Shukta
open scoped BigOperators NNReal
namespace Shukta
namespace AbcNodePairings
open MetricCone ArithmeticShukta Matrix
variable {A : ArithmeticShukta}

/-- Primitive integer rows realizing the node directions give an integral node family with the same filtrations and radii. -/
theorem exists_integral_node_family_of_rows {k} (E : PolynomialFiltrations.DivisorFiltrationData A.M k) (fin : ∀ v, A.IsFinitelyGeneratedFiltration (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (replicateSubspace : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : IntegralNodeFamily A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose s t hst using prim
  let integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v ↦ !![(l v).1, (l v).2; -t v, s v]
  have one : ∀ v, (integralNodeMatrices v).det = 1 := fun v ↦ by
    rw [det_fin_two_of]; linear_combination hst v
  have row : ∀ v j, castIntMatrix ℚ (integralNodeMatrices v) 0 j = E.g v 0 j := fun v j ↦ by
    rw [replicateSubspace v]; fin_cases j <;> rfl
  have hMatrixDetNeZero : ∀ v, (castIntMatrix ℚ (integralNodeMatrices v)).det ≠ 0 := fun v ↦ by
    rw [castIntMatrix, ← Int.cast_det, one]; simp
  refine ⟨⟨⟨fun v ↦ castIntMatrix ℚ (integralNodeMatrices v), hMatrixDetNeZero, fun v w hvw ↦ by simpa only [row] using E.pairwise_distinct_directions hvw,
    E.z, E.R, E.int⟩, integralNodeMatrices, fun _ ↦ rfl, one, fin, _, fun v ↦
      Finset.le_sup (f := fun v ↦ intMatrixMaxAbs (integralNodeMatrices v)) (Finset.mem_univ v)⟩,
    fun v ↦ funext (row v), rfl, rfl, fun v p ↦ by simp [IntegralNodeFamily.u, integralNodeMatrices]⟩

/-- Records the four-node configuration for coprime inputs satisfying the sum relation, including radii, generating conditions, and excluded local primes. -/
structure AbcNodeConfiguration (a b c : ℕ) (E : PolynomialFiltrations.DivisorFiltrationData A.M 4) (R₀ R₁ : ℕ) (ν : PrimeLocalPointFamily A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  localMatrixComap : Nat.Coprime a b
  triple_radius_pos : 1 ≤ R₀
  fourth_radius_pos : 1 ≤ R₁
  fin : ∀ v, A.IsFinitelyGeneratedFiltration (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  replicateSubspace : (fun v ↦ E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace AbcNodeConfiguration
variable {a b c : ℕ} {E : PolynomialFiltrations.DivisorFiltrationData A.M 4} {R₀ R₁ : ℕ} {ν} (h : AbcNodeConfiguration a b c E R₀ R₁ ν)
include h

theorem totalWindowRadius : E.totalWindowRadius = 3 * R₀ + R₁ := by
  simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, h.range, Fin.sum_univ_four]; omega

theorem abc_left_ne_zero : a ≠ 0 := by have := h.a_pos; omega

theorem abc_right_ne_zero : b ≠ 0 := by have := h.a_pos; have := h.le; omega

theorem abc_sum_ne_zero : c ≠ 0 := by have := h.a_pos; have := h.add; omega

theorem abc_left_coprime_sum : Nat.Coprime a c := by
  rw [← h.add, Nat.coprime_self_add_right]; exact h.localMatrixComap

theorem abc_right_coprime_sum : Nat.Coprime b c := by
  rw [← h.add, Nat.coprime_add_self_right]; exact h.localMatrixComap.symm

theorem fourth_node_has_integral_cutoff : PolynomialFiltrations.IsBoundedIntegralFiltration (E.z 3) R₁ := by simpa [h.range] using E.int 3

theorem int (v : Fin 3) : PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v.castSucc) R₀ := by
  have statusFlagWeight := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using statusFlagWeight

theorem prime_divisors_disjoint_local_support {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (hWitnessMembership : u ≠ 0) :
    Disjoint (natPrimeFactorSet u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ hℓ hν ↦ h.off ℓ hν (((mem_prime_factor_set_iff_dvd hWitnessMembership).1 hℓ).trans hu)

theorem one_neg_one_off_abc_nodes : E.IsOffDivisor (1, -1) := by
  refine ⟨by simp, fun v ↦ ?_⟩
  have hc : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.abc_sum_ne_zero
  rw [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, congrFun h.replicateSubspace v]
  fin_cases v <;> simp; linarith

open Nat in
theorem strictThresholdStep (d : ShuktaDegree A) {C : ℝ} (hC : d.HasNodeTelescopingDegreeBound C) :
    d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) +
        Real.log c * ((E.totalWindowRadius + ∑ v, (E.z v).slopeMoment) * (R₁ - (E.z 3).slopeMoment)) ≤
      -d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (1, -1)) + Real.log c * radialNorm (E.z 3).centerBySlopeMoment * radialNorm (E.evaluationFiber (1, -1)).centerBySlopeMoment +
        Real.log 2 * (R₁ * E.totalWindowRadius) + C * E.totalWindowRadius ^ 2 * Real.log (2 * E.totalWindowRadius) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast pos_of_ne_zero h.abc_sum_ne_zero
  have hu0 : a + c ≠ 0 := by have := h.abc_sum_ne_zero; omega
  obtain ⟨E', hg, hz, hR, hu⟩ :=
    exists_integral_node_family_of_rows E h.fin ![(1, 0), (-1, 1), (0, 1), ((c : ℤ), -(a : ℤ))]
    (fun v ↦ by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (isCoprime_iff_coprime.2 h.abc_left_coprime_sum.symm).neg_right])
    (fun v ↦ by rw [congrFun h.replicateSubspace v]; fin_cases v <;> simp)
  have hoff := h.one_neg_one_off_abc_nodes
  obtain ⟨hEvaluationPointOffNodes, hFiberCardOrComparison⟩ := fiber_eq_of_node_rows_eq (D' := E'.toDivisorFiltrationData) hg hz hR hoff
  have hSectionSpaceEq := sections_eq_of_node_rows_eq (D' := E'.toDivisorFiltrationData) hg hz hR (2 * E.totalWindowRadius)
  have hAggregateEquality : E'.totalWindowRadius = E.totalWindowRadius := by simp only [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, hR]
  have hq : intPairToRatPair (1, -1) = (1, -1) := by simp [intPairToRatPair]
  have hProjectiveHeightEstimate : ht ((1 : ℤ), (-1 : ℤ)) = 0 := by simp [ht]
  let P : Fin 4 → Finset Primes := ![∅, ∅, ∅, natPrimeFactorSet (a + c)]
  have hSlopeFamilyProperties : Pairwise fun v w ↦ Disjoint (P v) (P w) := by
    intro v w hvw
    fin_cases v <;> fin_cases w <;> simp [P] at hvw ⊢
  have hdisj : ∀ v, Disjoint (P v) ν.supp := by
    intro v
    fin_cases v <;> first
      | exact Finset.disjoint_empty_left _
      | exact h.prime_divisors_disjoint_local_support (dvd_mul_left _ _) hu0
  have key := (hC E' (1, -1) ν P isCoprime_one_left (by rw [hq]; exact hEvaluationPointOffNodes) hSlopeFamilyProperties hdisj).1
  rw [hq, hFiberCardOrComparison, hAggregateEquality, hSectionSpaceEq, hz, hR, hProjectiveHeightEstimate, zero_mul, add_zero] at key
  set y := E.evaluationFiber ((1 : ℚ), (-1 : ℚ)) with hy
  have hu3 : E'.u 3 (1, -1) = ((a + c : ℕ) : ℤ) := by rw [hu]; simp; omega
  have hExtraSlotsFit : E.R 3 = R₁ := by rw [h.range]; rfl
  have hEmptyPrimeValuationSum : ∀ u, primeValuationLogSum ∅ u = 0 := fun _ ↦ Finset.sum_empty
  have hPrimeValuationSumOfAdd : primeValuationLogSum (natPrimeFactorSet (a + c)) ((a + c : ℕ) : ℤ) = Real.log (a + c : ℕ) := by
    simp only [primeValuationLogSum, ← sum_log_mul_val_eq_log_nat hu0, mul_comm]
  simp only [Fin.sum_univ_four, P, cons_val, hu3, hPrimeValuationSumOfAdd, hExtraSlotsFit, hEmptyPrimeValuationSum, Finset.sum_empty,
    mul_zero, zero_add, ← valuation_pairing_eq_prime_factor_sum hu0] at key
  have hFiberIntegralCutoff : PolynomialFiltrations.IsBoundedIntegralFiltration y E.totalWindowRadius := by rw [hy, ← E.generated_fiber_eq_of_avoids_nodes hoff]; exact E.convolution_fiber_has_integral_cutoff hoff.1
  have hFiberMeanEqNodeMeanSum : y.slopeMoment = ∑ v, (E.z v).slopeMoment := by
    rw [hy, ← E.generated_fiber_eq_of_avoids_nodes hoff]; exact E.generated_fiber_mean_eq_sum hoff.1
  have hP : 0 ≤ ((E.totalWindowRadius : ℝ) + y.slopeMoment) * ((R₁ : ℝ) - (E.z 3).slopeMoment) :=
    mul_nonneg (by linarith [(abs_le.1 (abs_mean_le_of_integral_cutoff hFiberIntegralCutoff)).1])
      (by linarith [(abs_le.1 (abs_mean_le_of_integral_cutoff h.fourth_node_has_integral_cutoff)).2])
  have hG := (abs_le.1 (abs_valuation_pairing_le_log_mul_norm (Int.natCast_ne_zero.2 hu0) y (E.z 3))).2
  rw [Int.cast_natCast, abs_cast] at hG
  have hN : 0 ≤ radialNorm (E.z 3).centerBySlopeMoment * radialNorm y.centerBySlopeMoment := mul_nonneg (radial_norm_nonneg _) (radial_norm_nonneg _)
  have hFirstWitness : Real.log c ≤ Real.log (a + c : ℕ) :=
    Real.log_le_log hc (by exact_mod_cast (show c ≤ a + c by omega))
  have hL2 : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by positivity) ?_
    have := h.le; have := h.add
    exact_mod_cast (show a + c ≤ 2 * c by omega)
  rw [← hFiberMeanEqNodeMeanSum]
  linarith [mul_le_mul_of_nonneg_right hFirstWitness hP, mul_le_mul_of_nonneg_right hL2 hN,
    mul_le_mul_of_nonneg_left (mul_le_mul (centered_norm_le_norm h.fourth_node_has_integral_cutoff) (centered_norm_le_norm hFiberIntegralCutoff) (radial_norm_nonneg _)
      (cast_nonneg _)) (Real.log_nonneg one_le_two)]

end AbcNodeConfiguration
end AbcNodePairings
end Shukta
end
open scoped BigOperators
noncomputable section
namespace Shukta
namespace AbcNodePairings
open ArithmeticShukta SubspaceSystem.Sub Matrix
variable {A} (d : ShuktaDegree A) {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem cast_int_fromCols_append_identity : castIntMatrix ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (castIntMatrix ℚ r) 1 := by
  ext i (j | j) <;> simp [one_apply]
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem cast_graph_first_projection : castIntMatrix ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext i (j | j) <;> simp [one_apply]
open Submodule in
theorem chosenEndomorphismGraph (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    integerMatrixSubspaceImage (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
          (integerMatrixKernelPart (fromCols r (1 : Matrix κ κ ℤ)) (shuktaSubspaceDirectSum Γ S)) =
            Γ ⊓ S.pullbackTensorValuation (castIntMatrix ℚ r) ∧
      integerMatrixKernelPart (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
        (integerMatrixKernelPart (fromCols r (1 : Matrix κ κ ℤ)) (shuktaSubspaceDirectSum Γ S)) = ⊥ := by
  simp only [integerMatrixSubspaceImage, integerMatrixKernelPart, shuktaSubspaceDirectSum, cast_graph_first_projection, cast_int_fromCols_append_identity]
  refine ⟨ext fun y ↦ ?_, bot_unique fun x hx ↦ ?_⟩
  · simp only [mem_subspace_map, coe_subspace_inf, mem_inf, mem_subspace_pullback,
      mem_subspace_direct_sum, coe_subspace_bot, mem_bot, generated_action_fromCols_apply, generated_subspace_action_one_apply, generated_subspace_action_zero_apply,
      add_zero]
    constructor
    · rintro ⟨x, ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩
      exact ⟨h₁, eq_neg_of_add_eq_zero_left h₃ ▸ neg_mem h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨Sum.elim y (-generated_subspace_action _ (castIntMatrix ℚ r) y), ⟨⟨h₁, neg_mem h₂⟩, add_neg_cancel _⟩, rfl⟩
  · simp only [coe_subspace_inf, mem_inf, mem_subspace_pullback, coe_subspace_bot,
      mem_bot, generated_action_fromCols_apply, generated_subspace_action_one_apply, generated_subspace_action_zero_apply, add_zero] at hx ⊢
    obtain ⟨⟨-, h₁⟩, h₂⟩ := hx
    rw [h₂, map_zero, zero_add] at h₁
    ext (i | k)
    exacts [congrFun h₂ i, congrFun h₁ k]
open RankedSubspaceSystem in
/-- The block row on a direct sum is surjective when the ranks of the summands and the pullback intersection have the stated difference. -/
theorem graph_row_image_top_of_rank_eq
    (h : subspaceRank Γ + subspaceRank S = subspaceRank (Γ ⊓ S.pullbackTensorValuation (castIntMatrix ℚ r)) + Fintype.card κ) :
    integerMatrixSubspaceImage (fromCols r (1 : Matrix κ κ ℤ)) (shuktaSubspaceDirectSum Γ S) = ⊤ := by
  obtain ⟨h₁, h₂⟩ := chosenEndomorphismGraph r Γ S
  have e₁ : subspaceRank (shuktaSubspaceDirectSum Γ S) = subspaceRank (integerMatrixSubspaceImage (fromCols r (1 : Matrix κ κ ℤ)) (shuktaSubspaceDirectSum Γ S)) +
      subspaceRank (integerMatrixKernelPart (fromCols r (1 : Matrix κ κ ℤ)) (shuktaSubspaceDirectSum Γ S)) := rank_eq_matrix_image_add_kernel _ _
  have e₂ := rank_eq_matrix_image_add_kernel (castIntMatrix ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (integerMatrixKernelPart (fromCols r (1 : Matrix κ κ ℤ)) (shuktaSubspaceDirectSum Γ S))
  rw [show SubspaceSystem.Sub.map _ _ = _ from h₁, show _ ⊓ _ = _ from h₂, subspace_rank_bot, add_zero] at e₂
  refine eq_of_le_of_rank_ge le_top ?_
  rw [rank_top_eq_card_mul_system_rank, A.mass, mul_one]
  linarith [subspace_rank_direct_sum Γ S]
/-- The degree of a graph pullback intersection is bounded below by the two input degrees and the local defects, with matrix corrections. -/
theorem adjusted_degree_inf_comap_ge ν (hΓ : A.IsGeneratedSubspace Γ) (hS : A.IsGeneratedSubspace S)
    (top : integerMatrixSubspaceImage (fromCols r (1 : Matrix κ κ ℤ)) (shuktaSubspaceDirectSum Γ S) = ⊤) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.localPointAdjustedDegree ν Γ + d.localPointAdjustedDegree ν S + ∑ ℓ ∈ s, Real.log ℓ * A.localMatrixDefectReal ℓ (fromCols r (1 : Matrix κ κ ℤ))
          (shuktaSubspaceDirectSum Γ S) +
        RankedSubspaceSystem.subspaceRank S * Real.log q - d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum Γ S) (fromCols (castIntMatrix ℚ r) (q • 1)) -
        mulLogTwiceNat (Fintype.card ι + Fintype.card κ) ≤ d.localPointAdjustedDegree ν (Γ ⊓ S.pullbackTensorValuation (castIntMatrix ℚ r)) := by
  have hX := isGeneratedSubspace_direct_sum hΓ hS
  have hK := isGeneratedSubspace_int_kernel_part (fromCols r (1 : Matrix κ κ ℤ)) hX
  obtain ⟨h₁, h₂⟩ := chosenEndomorphismGraph r Γ S
  have a := d.adjusted_degree_split_with_local_defect ν (fromCols r (1 : Matrix κ κ ℤ)) hX s hs
  have b := d.adjusted_degree_split_with_local_defect ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅
    (Finset.disjoint_empty_left _)
  rw [← d.rat_degree_defect_int_cast hX, cast_int_fromCols_append_identity, top, d.adjusted_subspace_degree_top, d.adjusted_degree_direct_sum ν hΓ hS] at a
  rw [← d.rat_degree_defect_int_cast hK, cast_graph_first_projection, h₁, h₂, d.adjusted_subspace_degree_bot, Finset.sum_empty] at b
  have c := d.rat_defect_scale_cols_kernel_identity hΓ hS (castIntMatrix ℚ r) 1 hq.ne'
  have e := d.rat_defect_left_projection_le (isGeneratedSubspace_inf hX (isGeneratedSubspace_comap (fromCols (castIntMatrix ℚ r) (q • 1)) isGeneratedSubspace_bot))
  rw [subspace_map_one, abs_of_pos (Rat.cast_pos.2 hq)] at c
  simp only [integerMatrixKernelPart, cast_int_fromCols_append_identity] at a b
  linarith
end AbcNodePairings
end Shukta
end
open scoped ENNReal BigOperators
noncomputable section
namespace Shukta
universe u


namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]



omit [Fintype κ] in
theorem sum_smul_columns_mem {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit ↦ x i) ∈ (U i).1)
    (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit ↦ generated_subspace_action M.W t x k) ∈ V.1 := by
  convert V.1.sum_mem (t := Finset.univ) fun i _ ↦ h i (mem_subspace_map.2 ⟨_, hx i, rfl⟩) using 1
  funext; simp [generated_subspace_action_apply, Finset.sum_apply]

end SubspaceSystem.Sub

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open SubspaceSystem SubspaceSystem.Sub

/-- Coordinate constraints on a subspace give a lower bound for its relative codimension in a replicated subspace. -/
theorem sum_coordinate_rel_le_pow_rel (U : M.toSubspaceSystem.Sub Unit) (V : J → M.toSubspaceSystem.Sub Unit) {X : M.toSubspaceSystem.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit ↦ x j) ∈ (V j).1) :
    ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  classical
  let C (j : J) := (V j).pullbackTensorValuation (reindexMatrix R fun _ : Unit ↦ j)
  let Y (s : Finset J) := U.pow J ⊓ s.inf C
  have key (s : Finset J) : ∑ j ∈ s, M.rel U (V j) ≤ M.rel (U.pow J) (Y s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hU : U ≤ (Y s).map (reindexMatrix R fun _ ↦ a) := Sub.subspace_le_iff_coe_le.2 fun u hu ↦ mem_subspace_map.2
        ⟨Pi.single a (u ()), by
          simp only [Y, coe_subspace_inf, coe_subspace_finset_inf, Finset.inf_eq_iInf, Submodule.mem_inf,
            Submodule.mem_iInf]
          refine ⟨mem_subspace_coordinate_power.2 fun i ↦ ?_, fun j hj ↦ mem_pullback_reindex_matrix.2 ?_⟩ <;>
            simp only [Pi.single_apply, Function.comp_def] <;> split_ifs with e
          exacts [hu, U.1.zero_mem, absurd (e ▸ hj) ha, (V j).1.zero_mem], by ext; simp⟩
      rw [Finset.sum_insert ha,
        show Y (insert a s) = Y s ⊓ C a by simp only [Y, Finset.inf_insert]; ac_rfl,
        M.rel_add inf_le_left inf_le_left, M.rel_eq_rel_inf_right (Y s), add_comm]
      exact add_le_add ih ((M.rel_le_rel_of_left_le hU _).trans_eq (M.rel_matrix_map_eq_comap _ _ _))
  exact (key _).trans <| (M.rel_le_rel_of_right_ge _ <| le_inf inf_le_left <| Finset.le_inf fun j _ ↦
    inf_le_right.trans <| Sub.subspace_le_iff_coe_le.2 fun x hx ↦ mem_pullback_reindex_matrix.2 (h x hx j)).trans_eq
    (M.rel_eq_rel_inf_right _ _)

end RelativeRankSubspaceSystem

end Shukta
end
end
end
