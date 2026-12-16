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
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (R - j)), NodeDegreeTelescoping.sum_signed_interval_eq_reverse_range]

/-- Returns the finite set of prime divisors of a natural number, using bundled primes. -/
def natPrimeFactorSet (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem mem_prime_factor_set_iff_dvd {u : ℕ} (hu : u ≠ 0) {ℓ} : ℓ ∈ natPrimeFactorSet u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (by grind)

theorem disjoint_prime_factors_of_coprime {u v : ℕ} (hu : u ≠ 0) (statusFlagWeight : v ≠ 0) (h : u.Coprime v) :
    Disjoint (natPrimeFactorSet u) (natPrimeFactorSet v) :=
  Finset.disjoint_left.2 fun _ h₁ h₂ ↦
    Finset.disjoint_left.1 ((Nat.disjoint_primeFactors hu statusFlagWeight).2 h)
      (Finset.mem_subtype.1 h₁) (Finset.mem_subtype.1 h₂)

theorem sum_log_mul_val_eq_log_nat {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ natPrimeFactorSet u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  simpa [mul_comm (Real.log _)] using
    NodeDegreeTelescoping.sum_prime_val_log_eq_log_abs (u := (u : ℤ)) fun ℓ h ↦
      (mem_prime_factor_set_iff_dvd hu).2 (Int.natCast_dvd_natCast.1 h)

variable {A : ArithmeticShukta}

theorem valuation_pairing_eq_prime_factor_sum {u : ℕ} (hu : u ≠ 0) y z :
    A.valuationFiltrationPairingSum u y z = ∑ ℓ ∈ natPrimeFactorSet u, A.primeValuationFiltrationPairing ℓ u y z :=
  valuation_pairing_eq_sum_of_prime_cover (by simp_all) y z _ fun _ h ↦
    (mem_prime_factor_set_iff_dvd hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem abs_mean_le_of_integral_cutoff (hz : PolynomialFiltrations.IsBoundedIntegralFiltration z R) : |z.slopeMoment| ≤ R :=
  NodeDegreeTelescoping.abs_mean_le_of_integral_cutoff hz

def subspaceCodimension (z : A.M.F) R (j : Fin (2 * R)) := 1 - RankedSubspaceSystem.subspaceRank (z.step (R - j))

theorem jet_rank_deficit_mem_Icc (j : Fin (2 * R)) : subspaceCodimension z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((RankedSubspaceSystem.subspace_rank_mono le_top).trans_eq A.mass), sub_le_self _ (RankedSubspaceSystem.subspace_rank_nonneg _)⟩

/-- Sums the rank deficits of the finite jet steps weighted by their positions in the descending grid. -/
def jetDeficitMoment (z : A.M.F) R := ∑ j : Fin (2 * R), subspaceCodimension z R j * j

theorem jet_deficit_moment_nonneg : 0 ≤ jetDeficitMoment z R :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (jet_rank_deficit_mem_Icc j).1 (Nat.cast_nonneg _)

theorem jet_deficit_moment_le_two_mul_sq : jetDeficitMoment z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ ↦
    mul_le_of_le_one_left (Nat.cast_nonneg _) (jet_rank_deficit_mem_Icc j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ)), ← Nat.cast_sum]
  norm_cast
  rw [Finset.sum_range_id]
  apply Nat.div_le_of_le_mul
  nlinarith [Nat.mul_le_mul_left (2 * R) (Nat.sub_le (2 * R) 1)]

open Finset in
/-- The weighted sum of jet rank deficits against an affine function equals its constant contribution minus its slope times the deficit moment. -/
theorem sum_deficit_mul_affine_eq (hz : PolynomialFiltrations.IsBoundedIntegralFiltration z R) {f : Fin (2 * R) → ℝ} (α β : ℝ)
    (hf : ∀ j, f j = α - β * j) :
    ∑ j, subspaceCodimension z R j * f j = α * (R - z.slopeMoment) - β * jetDeficitMoment z R := by
  have hsum : ∑ j, subspaceCodimension z R j = R - z.slopeMoment := by
    simp [subspaceCodimension, sum_sub_distrib,
      Fin.sum_univ_eq_sum_range (fun j ↦ RankedSubspaceSystem.subspaceRank (z.step (R - j))),
      NodeDegreeTelescoping.sum_integer_step_ranks_eq hz]
    ring
  rw [← hsum, jetDeficitMoment, mul_sum, mul_sum, ← sum_sub_distrib]
  grind

open Real in
theorem mul_log_twice_nat_le_quadratic {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) :
    mulLogTwiceNat m ≤ 32 * n ^ 2 * log (2 * n) := by
  refine (monotone_log_size_bound h).trans ?_
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold mulLogTwiceNat
  push_cast
  calc
    _ ≤ (8 * n ^ 2 : ℝ) * log ((2 * n) ^ 4) := by
      gcongr
      nlinarith [pow_le_pow_right₀ hn' (by decide : 2 ≤ 4)]
    _ = _ := by rw [log_pow]; ring

open Matrix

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
  simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, h.range, Fin.sum_univ_four]
  omega

theorem abc_left_ne_zero : a ≠ 0 := Nat.ne_of_gt h.a_pos

theorem abc_right_ne_zero : b ≠ 0 := Nat.ne_of_gt (h.a_pos.trans h.le)

theorem abc_sum_ne_zero : c ≠ 0 := Nat.ne_of_gt (h.add ▸ Nat.add_pos_left h.a_pos b)

theorem abc_left_coprime_sum : Nat.Coprime a c := h.add ▸ Nat.coprime_self_add_right.2 h.localMatrixComap

theorem abc_right_coprime_sum : Nat.Coprime b c := h.add ▸ Nat.coprime_add_self_right.2 h.localMatrixComap.symm

theorem fourth_node_has_integral_cutoff : PolynomialFiltrations.IsBoundedIntegralFiltration (E.z 3) R₁ := by simpa [h.range] using E.int 3

theorem int (v : Fin 3) : PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v.castSucc) R₀ := by
  have hi := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using hi

theorem prime_divisors_disjoint_local_support {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (hWitnessMembership : u ≠ 0) :
    Disjoint (natPrimeFactorSet u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ hℓ hν ↦ h.off ℓ hν (((mem_prime_factor_set_iff_dvd hWitnessMembership).1 hℓ).trans hu)

open NodeDegreeTelescoping (centered_norm_le_norm)

open Nat in
theorem strictThresholdStep (d : ShuktaDegree A) {C : ℝ} (hC : d.HasNodeTelescopingDegreeBound C) :
    d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) +
        Real.log c * ((E.totalWindowRadius + ∑ v, (E.z v).slopeMoment) * (R₁ - (E.z 3).slopeMoment)) ≤
      -d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (1, -1)) + Real.log c * radialNorm (E.z 3).centerBySlopeMoment * radialNorm (E.evaluationFiber (1, -1)).centerBySlopeMoment +
        Real.log 2 * (R₁ * E.totalWindowRadius) + C * E.totalWindowRadius ^ 2 * Real.log (2 * E.totalWindowRadius) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast pos_of_ne_zero h.abc_sum_ne_zero
  have hu0 : a + c ≠ 0 := by aesop
  have hcop : IsCoprime (c : ℤ) (-(a : ℤ)) := (isCoprime_iff_coprime.2 h.abc_left_coprime_sum.symm).neg_right
  obtain ⟨s, t, hst⟩ := hcop
  let g : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
    ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0], !![c, -a; -t, s]]
  have hdet (v : Fin 4) : (g v).det = 1 := by
    fin_cases v <;> simp [g, det_fin_two_of]
    grind
  have hrow (v : Fin 4) : castIntMatrix ℚ (g v) 0 = E.g v 0 := by
    rw [congrFun h.replicateSubspace v]
    fin_cases v <;> ext j <;> fin_cases j <;> simp [g, one_apply]
  let E' : IntegralNodeFamily A 4 :=
    ⟨⟨fun v ↦ castIntMatrix ℚ (g v), fun v ↦ by rw [castIntMatrix, ← Int.cast_det, hdet]; simp,
      fun v w hvw ↦ by simpa only [hrow] using E.pairwise_distinct_directions hvw,
      E.z, E.R, E.int⟩, g, fun _ ↦ rfl, hdet, h.fin, _,
      fun v ↦ Finset.le_sup (f := fun v ↦ intMatrixMaxAbs (g v)) (Finset.mem_univ v)⟩
  have hoff : E.IsOffDivisor (1, -1) := by
    refine ⟨by simp, fun v ↦ ?_⟩
    rw [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, congrFun h.replicateSubspace v]
    have hc' : (0 : ℚ) < c := by exact_mod_cast hc
    fin_cases v <;> simp
    linarith
  obtain ⟨hoff', hfiber⟩ := fiber_eq_of_node_rows_eq (D' := E'.toDivisorFiltrationData) hrow rfl rfl hoff
  have hq : intPairToRatPair (1, -1) = (1, -1) := by decide
  let P (v : Fin 4) := if v = 3 then natPrimeFactorSet (a + c) else ∅
  have key := (hC E' (1, -1) ν P isCoprime_one_left (hq.symm ▸ hoff') (by
    intro v w hvw
    simp only [P]
    split_ifs <;> simp_all) (fun v ↦ by
    dsimp [P]
    split
    · exact h.prime_divisors_disjoint_local_support (dvd_mul_left _ _) hu0
    · simp)).1
  have hu3 : E'.u 3 (1, -1) = ((a + c : ℕ) : ℤ) := by
    simp [E', IntegralNodeFamily.u, g, add_comm]
  have hlog : primeValuationLogSum (natPrimeFactorSet (a + c)) ((a + c : ℕ) : ℤ) = Real.log (a + c : ℕ) := by
    simpa only [primeValuationLogSum, mul_comm (Real.log _)] using sum_log_mul_val_eq_log_nat hu0
  rw [hq, hfiber, show E'.totalWindowRadius = E.totalWindowRadius from rfl,
    sections_eq_of_node_rows_eq (D' := E'.toDivisorFiltrationData) hrow rfl rfl,
    ← E.generated_fiber_eq_of_avoids_nodes hoff] at key
  simp [ht, Fin.sum_univ_four, P, hu3, hlog, show E'.R = E.R from rfl, show E'.z = E.z from rfl,
    h.range, -Nat.cast_add, -Int.natCast_add,
    show ∀ u, primeValuationLogSum ∅ u = 0 by simp [primeValuationLogSum],
    ← valuation_pairing_eq_prime_factor_sum hu0] at key
  rw [← E.generated_fiber_mean_eq_sum hoff.1, ← E.generated_fiber_eq_of_avoids_nodes hoff]
  set y := E.divisorFiltration.evaluationFiber ((1 : ℚ), (-1 : ℚ))
  have hy : PolynomialFiltrations.IsBoundedIntegralFiltration y E.totalWindowRadius :=
    E.convolution_fiber_has_integral_cutoff hoff.1
  have hz₃ := h.fourth_node_has_integral_cutoff
  have hP := mul_nonneg (neg_le_iff_add_nonneg.1 (abs_le.1 (abs_mean_le_of_integral_cutoff hy)).1)
    (sub_nonneg.2 (abs_le.1 (abs_mean_le_of_integral_cutoff hz₃)).2)
  have hG := (abs_le.1 (abs_valuation_pairing_le_log_mul_norm (Int.natCast_ne_zero.2 hu0) y (E.z 3))).2
  rw [Int.cast_natCast, abs_cast] at hG
  have hN := mul_nonneg (radial_norm_nonneg (E.z 3).centerBySlopeMoment)
    (radial_norm_nonneg y.centerBySlopeMoment)
  have hLogLower : Real.log c ≤ Real.log (a + c : ℕ) := by bound
  have hL2 : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by positivity) ?_
    have := h.add
    exact_mod_cast (show a + c ≤ 2 * c by omega)
  linarith [mul_le_mul_of_nonneg_right hLogLower hP, mul_le_mul_of_nonneg_right hL2 hN,
    mul_le_mul_of_nonneg_left (mul_le_mul (centered_norm_le_norm hz₃) (centered_norm_le_norm hy) (radial_norm_nonneg _)
      (cast_nonneg _)) (Real.log_nonneg one_le_two)]

end AbcNodeConfiguration

open SubspaceSystem.Sub HasRoutingSizeBound
variable (d : ShuktaDegree A) {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem cast_int_fromCols_append_identity : castIntMatrix ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (castIntMatrix ℚ r) 1 := by
  rw [int_matrix_cast_fromCols, int_matrix_cast_one]

open Submodule IntegralNodeDegreeEstimates in
theorem chosenEndomorphismGraph (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    let p := fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)
    let K := integerMatrixKernelPart (fromCols r 1) (shuktaSubspaceDirectSum Γ S)
    integerMatrixSubspaceImage p K = Γ ⊓ S.pullbackTensorValuation (castIntMatrix ℚ r) ∧
      integerMatrixKernelPart p K = ⊥ := by
  dsimp
  let p : Matrix ι (ι ⊕ κ) ℚ := fromCols 1 0
  let g := castIntMatrix ℚ r
  let G := IntegralNodeDegreeEstimates.chosenEndomorphismGraph (-g) S
  have hg : integerMatrixKernelPart (fromCols r 1) (shuktaSubspaceDirectSum Γ S) =
      G ⊓ Γ.pullbackTensorValuation p := by
    ext x
    simp [integerMatrixKernelPart, cast_int_fromCols_append_identity, p, G, g, graphComparison,
      mem_subspace_direct_sum, generated_action_fromCols_apply, generated_subspace_action_neg_apply,
      ← neg_add, -neg_add_rev, and_assoc, and_comm]
  have hs : S.pullbackTensorValuation (-g) = S.pullbackTensorValuation g := by
    ext x
    simp [generated_subspace_action_neg_apply]
  rw [hg]
  simp only [integerMatrixSubspaceImage, integerMatrixKernelPart, int_matrix_cast_fromCols,
    int_matrix_cast_one, int_matrix_cast_zero_rat]
  change (G ⊓ Γ.pullbackTensorValuation p).map p = Γ ⊓ S.pullbackTensorValuation g ∧
    (G ⊓ Γ.pullbackTensorValuation p) ⊓ pullbackTensorValuation p ⊥ = ⊥
  rw [subspace_inf_pullback_map, endomorphism_graph_map_inl_top, hs, inf_comm _ Γ]
  exact ⟨rfl, bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq (graph_inf_left_projection_kernel_bot (-g) S))⟩

open RankedSubspaceSystem in
/-- The block row on a direct sum is surjective when the ranks of the summands and the pullback intersection have the stated difference. -/
theorem graph_row_image_top_of_rank_eq
    (h : subspaceRank Γ + subspaceRank S = subspaceRank (Γ ⊓ S.pullbackTensorValuation (castIntMatrix ℚ r)) + Fintype.card κ) :
    integerMatrixSubspaceImage (fromCols r (1 : Matrix κ κ ℤ)) (shuktaSubspaceDirectSum Γ S) = ⊤ := by
  obtain ⟨image, kernel⟩ := chosenEndomorphismGraph r Γ S
  simp only [integerMatrixSubspaceImage, integerMatrixKernelPart] at image kernel ⊢
  have project := rank_eq_matrix_image_add_kernel (castIntMatrix ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (integerMatrixKernelPart (fromCols r 1) (shuktaSubspaceDirectSum Γ S))
  rw [image, kernel, subspace_rank_bot, add_zero] at project
  apply eq_of_le_of_rank_ge le_top
  rw [rank_top_eq_card_mul_system_rank, A.mass, mul_one]
  linarith [subspace_rank_direct_sum Γ S,
    rank_eq_matrix_image_add_kernel (castIntMatrix ℚ (fromCols r 1)) (shuktaSubspaceDirectSum Γ S)]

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
  have hK := isGeneratedSubspace_int_kernel_part (fromCols r 1) hX
  obtain ⟨h₁, h₂⟩ := chosenEndomorphismGraph r Γ S
  have a := d.adjusted_degree_split_with_local_defect ν (fromCols r 1) hX s hs
  have b := d.adjusted_degree_split_with_local_defect ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅
    (Finset.disjoint_empty_left _)
  rw [← d.rat_degree_defect_int_cast hX, cast_int_fromCols_append_identity, top, d.adjusted_subspace_degree_top, d.adjusted_degree_direct_sum ν hΓ hS] at a
  rw [← d.rat_degree_defect_int_cast hK, int_matrix_cast_fromCols, int_matrix_cast_one, int_matrix_cast_zero_rat, h₁, h₂, d.adjusted_subspace_degree_bot, Finset.sum_empty] at b
  have c := d.rat_defect_scale_cols_kernel_identity hΓ hS (castIntMatrix ℚ r) 1 hq.ne'
  have e := d.rat_defect_left_projection_le (isGeneratedSubspace_inf hX (isGeneratedSubspace_comap (fromCols (castIntMatrix ℚ r) (q • 1)) isGeneratedSubspace_bot))
  rw [subspace_map_one, abs_of_pos (Rat.cast_pos.2 hq)] at c
  simp [integerMatrixKernelPart, cast_int_fromCols_append_identity] at a b
  linarith
end AbcNodePairings

universe u

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

omit [Fintype κ] in
theorem sum_smul_columns_mem {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit ↦ x i) ∈ (U i).1)
    (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit ↦ generated_subspace_action M.W t x k) ∈ V.1 := by
  simpa [generated_subspace_action_apply, Finset.sum_fn] using
    V.1.sum_mem (t := Finset.univ) fun i _ ↦ h i (mem_subspace_map.2 ⟨_, hx i, rfl⟩)

end SubspaceSystem.Sub

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open SubspaceSystem SubspaceSystem.Sub RankedSubquotientCalculus

/-- Coordinate constraints on a subspace give a lower bound for its relative codimension in a replicated subspace. -/
theorem sum_coordinate_rel_le_pow_rel (U : M.toSubspaceSystem.Sub Unit) (V : J → M.toSubspaceSystem.Sub Unit) {X : M.toSubspaceSystem.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit ↦ x j) ∈ (V j).1) :
    ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  let e := (Equiv.punitProd J).symm
  have hu : reindexSubspace e (U.pow J) = indexedSubspaceProduct (fun _ : J ↦ U) := by
    ext x
    simp [e, mem_reindexed_subspace_iff, mem_indexed_subspace_product, mem_subspace_coordinate_power]
  rw [← rel_reindex_subspace M e, hu, ← M.rel_product_eq_sum (fun _ ↦ U)]
  exact M.rel_le_rel_of_right_ge _ fun x hx ↦
    mem_indexed_subspace_product.2 (h _ (mem_reindexed_subspace_iff.1 hx))

end RelativeRankSubspaceSystem

end Shukta
end
end
end
