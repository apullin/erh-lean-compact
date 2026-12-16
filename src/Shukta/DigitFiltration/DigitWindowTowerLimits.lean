module

public import Shukta.DigitFiltration.PrimePowerWindowComparisons
import all Shukta.DigitFiltration.PrimePowerWindowComparisons
import all Shukta.DigitFiltration.PrimePowerDigitShears
public import Shukta.DigitFiltration.ProjectiveModelDecompositions
public import Shukta.DigitFiltration.OrthogonalDigitDecompositions
public import Shukta.ShuktaDegree.MatrixDefectPresentations
import Shukta.TensorValuation.PrimeTransportFunctionals
import Shukta.TensorValuation.CoprimeTriplePairings
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Shukta.DigitFiltration.EquivariantProjectiveGeometry
public import Mathlib

/-! Constructs small-bias digit window towers with logarithmic overlap pairings and proves twisted node pullback formulas, rational existence, and interpolation and trimming bounds for interlaced profiles. -/

section
@[expose] public section

namespace Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
open DigitFiltrations PrimePowerLiftAssembly FiniteDigitModels
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {η l η' l'} {j}
  [W.IsDense] {G G'} (h : FlatLocus p η l) (h' : FlatLocus p η' l') (hG : IsDiscriminantCoprimePrime D η l j G)
  (hG' : IsDiscriminantCoprimePrime D η' l' j G') (le : Le G' G)
include h h' hG hG' le

theorem le_step_of_forall_lt (sub : truncateAtLevel η' l' ⊆ truncateAtLevel η l) {G₁ replication_error_bound q q' : PrimePowerFiltration W (j + 1)}
    (hG₁ : IsDiscriminantCoprimePrime D η l (j + 1) G₁) (step : IsWindowSuccessorStep D η l G G₁ q) (opposite_step_eq_lower_weight_image : IsWindowSuccessorStep D η' l' G' replication_error_bound q') :
    Le replication_error_bound G₁ := by
  rcases step with ⟨O, hS, -⟩
  rcases opposite_step_eq_lower_weight_image with ⟨O', -, hq', hR⟩
  set c := l'.toNNReal
  set U := windowUpperNNReal η' l'
  have := h'.scale_at_least_one
  have z := (O.successor_is_unit_weight_lift h hG).smul h hG c
  have x := z.is_equivariant_replication_family.eqv
  have hx := (O'.successor_is_unit_weight_lift h' hG').smul h' hG' c
  have P := lifted_prime_power_family_equivariant h hG
  have P' := lifted_prime_power_family_equivariant h' hG'
  have y := P.eqv.smul c
  have y' := regular_filtration_nnreal_smul P' c
  have r := regular_filtration_nnreal_smul P U
  have r' := regular_filtration_nnreal_smul P' U
  have Q := hq'.is_equivariant_replication_family
  rcases exists_cross_window_bump_lift O h hG h' .univ le_top (by simpa [Pi.smul_def] using z) with ⟨a, ha, hD⟩
  have top := hS.smul h hG U
  -- for every `ρ ≥ 1`, the shifted projection of `ρ • q'` lies below `c • G₁`
  have hP (ρ : NNReal) (hρ : 1 ≤ ρ) := by
    have hy := regular_filtration_nnreal_smul hG₁.is_equivariant_replication_family (ρ * U)
    have hc : c ≤ ρ * U := le_mul_of_one_le_of_le hρ
      (Real.toNNReal_le_toNNReal (by unfold windowUpperEndpoint; nlinarith [h'.width_pos]))
    refine family_le_congr_right_uniform (shifted_projection_mono (regular_filtration_nnreal_smul Q _) hy c
      (O'.lift_scaled_bump_shifted_projection h' hG' hq' hρ).is_equivariant_replication_family
      ⟨shiftedProjection_equivariant hy.eqv c, fun E hE ↦ hG₁.capped_scaled_filtration_eq_smul h hc hE ▸
        (regular_filtration_nnreal_smul hG₁.is_equivariant_replication_family c).replication_bound E hE⟩ ?_)
      fun _ ↦ hG₁.capped_scaled_filtration_eq_smul h hc
    -- `q' ≤ a ≤ U • G₁`, where `a` is the cross-window bump lift of `O` (paired comparison, then `Lift.mono`)
    simpa [smul_smul] using ((left_le_of_indexed_pair_le Q r' ha.is_equivariant_replication_family.eqv r
      (le_of_compatible_comparison (indexed_pair_eqv hx.is_equivariant_replication_family.eqv y'.eqv) (indexed_pair_eqv x y)
        (fun E E' hE ↦ (mul_one c ▸ hx).lift_plane_convolution_box_indep h' hG' hE.joint_uniform_fst _
          hE.indep_generated_of_disjoint_supports _ (fun v _ ↦ (indexed_pair_eqv x y v).idempotent_fixes_image hE.snd) _)
        (fun E ↦ indexed_pair_nonpositive_on_fixed Q r' _)
        (fun E ↦ indexed_pair_nonpositive_on_fixed ha.is_equivariant_replication_family r _)
        (fun E ↦ test_kernel_nonpositive_and_cut_eq h' hG' hq' .univ le_top (by simpa [Pi.smul_def] using hx))
        (fun E ↦ hD _ _) (indexed_pair_mono hx.is_equivariant_replication_family y' x y
          ((prepend_digit_mono hG'.is_equivariant_replication_family.eqv (hG'.le_scaled_partition_of_weight_le h')
            hG.is_equivariant_replication_family.eqv le).smul c)
          ((lift_prime_power_mono j.le_succ le).smul c)))).trans
      Q.eqv ha.is_equivariant_replication_family top.is_equivariant_replication_family.eqv
      (ha.mono h hG top (mul_one _).ge fun μ hμ ↦ by
        by_cases e : 0 < windowBump η' l' μ
        · simp [windowIndicator, sub ((h'.bump_le_and_pos_iff_mem μ).2.1 e)]
          exact Real.toNNReal_le_toNNReal (min_le_of_left_le (by linarith [hμ.1]))
        · simp_all)).smul ρ
  -- let `ρ = n + 1 → ∞`, using the squared distance bound of the opposite step
  exact family_le_of_smul_le (by positivity) (lim_le_of_rel_tendsto_zero (fun n ↦ hP (n + 1) le_add_self)
    fun L hL ↦ tendsto_iff_dist_tendsto_zero.2 (by simpa using (squeeze_zero (by intro; positivity)
      (fun n : ℕ ↦ hR (n + 1) le_add_self L hL)
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l' ^ 2))).sqrt))
end Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
end
@[expose] public noncomputable section

namespace Shukta.DigitFiltrations
namespace InvariantSplitWitness

abbrev chartTransformedFamily p (s : ℤ) := ((s : ZMod p) : OnePoint (ZMod p))

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {c : Fin k → ℤ}
open Classical in
def standardTriple p (c : Fin k → ℤ) :=
  Finset.univ.image fun i ↦ chartTransformedFamily p (c i)

theorem standard_triple_card (hc : Function.Injective fun i ↦ (c i : ZMod p)) : (standardTriple p c).card = k := by
  classical
  rw [standardTriple, Finset.card_image_of_injective]
  · simp
  · exact OnePoint.coe_injective.comp hc

theorem prime_point_embedding_int_node (s : ℤ) : primePointEmbedding (K := PrimeFieldClosure p) p (chartTransformedFamily p s) = ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [primePointEmbedding]

open Finset in
theorem node_conv_eq_fourier_kernel {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (chartTransformedFamily p (c i)) = z i) (s : ℤ) : integerNodeProjectiveConv p c z s = realPlaceFourierKernel p (standardTriple p c) w (chartTransformedFamily p s) := by
  classical
  simp [integerNodeProjectiveConv, realPlaceFourierKernel, standardTriple, map_eq_image,
    image_image, ← prime_point_embedding_int_node]
  apply projective_conv_congr_nodes
  intro v hv
  simp at hv
  simpa [hv, ← h] using congrArg (w ∘ Function.invFun (primePointEmbedding p)) hv.choose_spec

theorem standard_triple_eq_test_nodes : standardTriple p (fun v ↦ (standardTripleLabels v : ℤ)) = projectiveTestNodes p := by
  ext
  simp [standardTriple, projectiveTestNodes, chartTransformedFamily, standardTripleLabels, Fin.exists_fin_succ]

end InvariantSplitWitness

namespace ShiftedLatticeFiltration
open scoped NNReal
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]
variable [MulAction DigitRenamingGroup X] [IsIsometricSMul DigitRenamingGroup X] [SMulCommClass DigitRenamingGroup ℝ≥0 X]

theorem zero_fixed_by_stabilizer {Γ : Type} (Z : DigitSampleSpace → Γ) : IsFixedOverVariable Z (0 : X) :=
  fun g _ ↦ digit_smul_zero g

end ShiftedLatticeFiltration
end Shukta.DigitFiltrations
end
public section
namespace Shukta.DigitFiltrationSynthesis
open DigitFiltrations PairedFiltrationComparison IsFiniteStepPresentation
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {η l η' l' : ℝ} [W.IsDense]

/-- Containment of flat digit windows gives a pointwise family order on their filtration towers. -/
theorem monotone_of_window_comparison (h : FlatLocus p η l) (h' : FlatLocus p η' l') (sub : truncateAtLevel η' l' ⊆ truncateAtLevel η l)
    (L : IsFiniteStepPresentation D η l) (L' : IsFiniteStepPresentation D η' l') j : Le (L'.G j) (L.G j) :=
  j.rec (by simp [Le, zero]) fun j ih ↦ le_step_of_forall_lt h h' (good L j) (good L' j) ih sub (good L _) (step L j) (step L' j)
end Shukta.DigitFiltrationSynthesis
end
@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.WindowFiltrationLimits
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

/-- Uses the same weight below the specified digit level and zero from that level onward. -/
def prefixDigitWeights (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i ↦ if i < j then γ else 0
def low (D : SingleDigitFiltrationSystem W) (n : ℕ) γ j := weightedDigitFiltration D n (prefixDigitWeights γ j)

theorem is_digit_weight_prefix_digit_weights {γ} (h : IsDigitWeight p γ) j i : IsDigitWeight p (prefixDigitWeights γ j i) := by
  unfold prefixDigitWeights
  split_ifs
  exacts [h, WeightedDigitAssembly.isDigitWeight_zero]

private theorem prefix_digit_weights_mul_apply γ γ' j j' i μ :
    (prefixDigitWeights γ j i μ * prefixDigitWeights γ' j' i μ : ℝ) = if i < min j j' then (γ μ * γ' μ : ℝ) else 0 := by
  simp [prefixDigitWeights]
  aesop

variable {D : SingleDigitFiltrationSystem W} [W.IsDense] {E : DigitSampleSpace → ZMod (p ^ n)}

open Finset in
theorem inner_prod_map_shift_eq_sub (hp : 7 ≤ p) (hE : IsLocallyUniform E) {γ γ' : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ')
    (hj : j ≤ n) :
    conePairing (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * digitWeightPairing p γ γ' := by
  have hm := (min_le_left j j').trans hj
  have z : ∑ i ∈ Ico (min j j') n, ∫ μ, (prefixDigitWeights γ j i μ * prefixDigitWeights γ' j' i μ : ℝ) ∂logDigitMeasure p = 0 :=
    sum_eq_zero fun i hi ↦ by
      simp [prefix_digit_weights_mul_apply, (mem_Ico.1 hi).1.not_gt, integral_zero]
  rw [low, low, (weighted_digits_add_smul_pairing (is_digit_weight_prefix_digit_weights h j) (is_digit_weight_prefix_digit_weights h' j') 1 hE).2.2, D.digit_measure_eq_logDigitMeasure (by omega),
    ← sum_range_add_sum_Ico _ hm, z, add_zero,
    sum_congr rfl (g := fun _ ↦ digitWeightPairing p γ γ') fun i hi ↦ by
      simp [prefix_digit_weights_mul_apply, mem_range.1 hi, digitWeightPairing],
    sum_const, card_range, nsmul_eq_mul]

theorem exists_extension_with_compatible_pair D (hE : IsLocallyUniform E) :
    ∃ oppositeFiltration, ValuedFiltration.IsOppositeFiltration (truncationSumFiltration W n E) oppositeFiltration ∧ ∀ y ∈ WeightedDigitAssembly.weightedDigitFiltrationSet D E, ValuedFiltration.IsSplitAlongFiltration (truncationSumFiltration W n E) oppositeFiltration y := by
  obtain ⟨B, hB⟩ := hE.exists_block_of_uniform
  obtain ⟨opposite_pairs, -, -, pairwise_split, -⟩ := truncation_complement_properties (D := D) hE hB
  exact ⟨_, opposite_pairs, fun _ ⟨γ, hγ, e⟩ ↦ e ▸ pairwise_split γ hγ⟩

omit [W.IsDense] in
theorem lower_bound_mem_closed {γ} (h : IsDigitWeight p γ) j : low D n γ j E ∈ WeightedDigitAssembly.weightedDigitFiltrationSet D E :=
  ⟨prefixDigitWeights γ j, is_digit_weight_prefix_digit_weights h j, rfl⟩

section One
variable (h : DigitFiltrations.FlatLocus p η l) (L : IsFiniteStepPresentation D η l)
include h
theorem lifted_window_ray_equiv_prefix (hj : j ≤ n) (hE : IsLocallyUniform E) :
    IsReductionCompatible (truncationSumFiltration W n E) ((L.G j).up n E) (low D n (windowIndicator η l) j E) :=
  ((L.good j).up_filtration_properties h hj).2.2.2.2.2 E hE

theorem jet_norm_sq_eq_mul_self_pairing (hj : j ≤ n) (hE : IsLocallyUniform E) : radialNorm ((L.G j).up n E) ^ 2 = j * windowLogWidth η :=
  (L.good j).radial_norm_sq_eq_weighted_rank_sum h (PrimePowerLiftAssembly.lower_truncation_uniform hj hE)

theorem lifted_pairing_nonneg_of_fixed (hj : j ≤ n) (hE : IsLocallyUniform E) {u} (hu : IsFixedOverVariable E u) :
    0 ≤ conePairing ((L.G j).up n E) u :=
  pairing_invariant_nonneg_of_self_le ((L.good j).up_filtration_properties h hj).1 ((L.good j).up_filtration_properties h hj).2.1 hE (hu.fixed_over_finite_digits_of_local hE.1)

theorem level_log_width_le_pairing_of_le (hj : j ≤ n) (hE : IsLocallyUniform E) {y : PrimePowerFiltration W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * windowLogWidth η ≤ conePairing ((L.G j).up n E) (y E) := by
  obtain ⟨is_equivariant_replication_family, -, le_scaled_partition_of_weight_le, -⟩ := (L.good j).up_filtration_properties h hj
  simpa only [Function.id_comp, zero_mul, sub_zero, jet_norm_sq_eq_mul_self_pairing h L hj hE] using
    norm_sq_sub_error_le_pairing (δ := 0) is_equivariant_replication_family (ϱ := 1) (by simp_all) hE.1
      (f := id) hE (hy.idempotent_fixes_image hE) ((approx_le_iff_pointwise_shift.1 (app_le_app_iff_of_order_reflecting.1 le)) E hE)

theorem lifted_levels_shear_compatible (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    WeightedDigitAssembly.IsPrimePowerShearCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (WeightedDigitAssembly.shear_compatible_one_iff_le.2 (IsFiniteStepPresentation.lift_prime_power_mono h L hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    refine fun E E' hPointwiseCompatibility ↦ ?_
    simpa using PrimePowerLiftAssembly.lifted_successor_prime_shear_box h (L.good j') hj hG' hPointwiseCompatibility

end One

section Two
variable (h : DigitFiltrations.FlatLocus p η l) (h' : DigitFiltrations.FlatLocus p η' l') (L : IsFiniteStepPresentation D η l)
  (L' : IsFiniteStepPresentation D η' l')
include h h'
/-- The pairing of two lifted levels is bounded above by the smaller level times the pairing of the window indicators. -/
theorem lifted_pairing_le_log_overlap_mul (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsLocallyUniform E) :
    conePairing ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * digitWeightPairing p (windowIndicator η l) (windowIndicator η' l') := by
  obtain ⟨oppositeFiltration, opposite_pairs, pairwise_split⟩ := exists_extension_with_compatible_pair D hE
  rw [← inner_prod_map_shift_eq_sub (D := D) h.seven_le_prime hE (isDigitWeight_windowIndicator η l) (isDigitWeight_windowIndicator η' l') hj]
  exact (pairing_le_of_ray_equiv opposite_pairs (pairwise_split _ (lower_bound_mem_closed (isDigitWeight_windowIndicator η l) j))
    (pairwise_split _ (lower_bound_mem_closed (isDigitWeight_windowIndicator η' l') j')) (lifted_window_ray_equiv_prefix h L hj hE) (lifted_window_ray_equiv_prefix h' L' hj' hE)).1

theorem level_log_width_le_pairing_of_subset (sub : truncateAtLevel η' l' ⊆ truncateAtLevel η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : IsLocallyUniform E) :
    j * windowLogWidth η' ≤ conePairing ((L'.G j).up n E) ((L.G j').up n E) := by
  have r := (L.good j').up_filtration_properties h hj'
  refine level_log_width_le_pairing_of_le h' L' (hj.trans hj') hE r.1.eqv
    (Le.trans ?_ ((L'.good j').up_filtration_properties h' hj').1 r.1.eqv
    (IsFiniteStepPresentation.lift_prime_power_mono h' L' hj hj') (PrimePowerLiftAssembly.lift_prime_power_mono hj' (monotone_of_window_comparison h h' sub L L' j')))
  exact ((L'.good j).up_filtration_properties h' (hj.trans hj')).1.eqv

end Two

omit [Fact p.Prime] in
theorem lower_endpoint_pos_and_le_upper (h : FlatLocus p η l) : 0 < lo η l := by
  rw [lo]
  nlinarith [h.width_lt_one_quarter, h.scale_at_least_one]

omit [Fact p.Prime] in
theorem window_lo_lt_upper_endpoint (h : FlatLocus p η l) : lo η l < windowUpperEndpoint η l := by
  rw [lo, windowUpperEndpoint]
  nlinarith [h.width_pos, h.scale_at_least_one]

omit [Fact p.Prime] in
theorem dist_lift_le_dist (h : FlatLocus p η l) : 5 * windowUpperEndpoint η l < 6 * lo η l := by
  rw [lo, windowUpperEndpoint]
  nlinarith [h.width_lt_one_quarter, h.scale_at_least_one]

open Real in
omit [Fact p.Prime] in
theorem window_log_width_eq_log_sub (h : FlatLocus p η l) : windowLogWidth η = log (windowUpperEndpoint η l) - log (lo η l) := by
  rw [← log_div (lower_endpoint_pos_and_le_upper h |>.trans (window_lo_lt_upper_endpoint h)).ne' (lower_endpoint_pos_and_le_upper h).ne', windowLogWidth, windowUpperEndpoint, lo,
    mul_div_mul_left _ _ (by linarith [h.scale_at_least_one] : (0 : ℝ) < l).ne']

open Set in
theorem window_indicator_mul_eq_inter_indicator η l η' l' μ : (windowIndicator η l μ * windowIndicator η' l' μ : ℝ) =
    (Ioo (max (lo η l) (lo η' l')) (min (windowUpperEndpoint η l) (windowUpperEndpoint η' l'))).indicator 1 μ := by
  simp [windowIndicator, truncateAtLevel, indicator_apply, max_lt_iff, lt_min_iff]
  aesop

theorem window_pairing_eq_zero_of_disjoint (h : min (windowUpperEndpoint η l) (windowUpperEndpoint η' l') ≤ max (lo η l) (lo η' l')) :
    digitWeightPairing p (windowIndicator η l) (windowIndicator η' l') = 0 := by
  simp [digitWeightPairing, window_indicator_mul_eq_inter_indicator, Set.Ioo_eq_empty_of_le h, integral_zero]

theorem window_pairing_eq_log_overlap (h : FlatLocus p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : windowUpperEndpoint η'' l'' = min (windowUpperEndpoint η l) (windowUpperEndpoint η' l')) : digitWeightPairing p (windowIndicator η l) (windowIndicator η' l') = windowLogWidth η'' := by
  rw [digitWeightPairing, ← h.integrals_window_indicator_moments.1]
  congr 1
  funext μ
  rw [window_indicator_mul_eq_inter_indicator, ← a, ← b]
  simp [windowIndicator, truncateAtLevel]
  aesop

/-- Splitting a window into two adjacent windows expresses its lifted filtration as the convolution of the two lifted pieces. -/
theorem lifted_window_eq_box_of_adjacent_split (h : FlatLocus p η l) (h' : FlatLocus p η' l')
    (h'' : FlatLocus p η'' l'') (L : IsFiniteStepPresentation D η l) (L' : IsFiniteStepPresentation D η' l')
    (L'' : IsFiniteStepPresentation D η'' l'') (a : lo η' l' = lo η l) (b : windowUpperEndpoint η' l' = lo η'' l'')
    (c : windowUpperEndpoint η'' l'' = windowUpperEndpoint η l) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have s' :=
    level_log_width_le_pairing_of_subset h h' L L' (Set.Ioo_subset_Ioo a.ge (by linarith [window_lo_lt_upper_endpoint h''])) le_rfl hj hE
  have s'' :=
    level_log_width_le_pairing_of_subset h h'' L L'' (Set.Ioo_subset_Ioo (by linarith [window_lo_lt_upper_endpoint h']) c.le) le_rfl hj hE
  have x := lifted_pairing_le_log_overlap_mul h' h'' L' L'' hj hj hE
  rw [window_pairing_eq_zero_of_disjoint (by simp_all), mul_zero] at x
  have w : (j : ℝ) * windowLogWidth η = j * windowLogWidth η' + j * windowLogWidth η'' := by
    rw [window_log_width_eq_log_sub h, window_log_width_eq_log_sub h', window_log_width_eq_log_sub h'', a, b, c]
    ring
  have d := dist_sq_eq_norm_sq_sub_pairing ((L.G j).up n E) ((L'.G j).up n E ⊞₂ (L''.G j).up n E)
  rw [radial_norm_sq_box, jet_norm_sq_eq_mul_self_pairing h L hj hE, jet_norm_sq_eq_mul_self_pairing h' L' hj hE, jet_norm_sq_eq_mul_self_pairing h'' L'' hj hE] at d
  have boundedExponentProfiles := pairing_sum_le_pairing_box ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  rw [cone_pairing_comm _ ((L'.G j).up n E), cone_pairing_comm _ ((L''.G j).up n E)] at boundedExponentProfiles
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))))
  linarith

variable (D) in
/-- Every nonempty subinterval bounded by the endpoints of a supported flat window admits a flat window and a filtration tower. -/
theorem exists_subinterval_window_tower (h : FlatLocus p η l) (hI : truncateAtLevel η l ⊆ openDigitInterval p) {a b} (ha : lo η l ≤ a)
    (hab : a < b) (hb : b ≤ windowUpperEndpoint η l) :
    ∃ η' l', FlatLocus p η' l' ∧ lo η' l' = a ∧ windowUpperEndpoint η' l' = b ∧ Nonempty (IsFiniteStepPresentation D η' l') := by
  obtain ⟨h2, hp⟩ := (Set.Ioo_subset_Ioo_iff (window_lo_lt_upper_endpoint h)).1 hI
  obtain ⟨η', l', h', e, e'⟩ :=
    exists_flat_window_of_short_interval h.seven_le_prime (by linarith) hab (by linarith) (by linarith [dist_lift_le_dist h])
  exact ⟨η', l', h', e, e', exists_filtration_representation h'⟩

def BoundedLevel (L' : IsFiniteStepPresentation D η' l') (L : IsFiniteStepPresentation D η l) :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : DigitSampleSpace → ZMod (p ^ n)⦄, IsLocallyUniform E → ∀ ⦃u : W.M.F⦄, IsFixedOverVariable E u →
    conePairing u ((L'.G j).up n E) ≤ conePairing u ((L.G j).up n E)

/-- Each piece of an adjacent window split is dominated by the original window in pairing against fixed filtrations. -/
theorem pairing_le_of_adjacent_window_split (h : FlatLocus p η l) (h' : FlatLocus p η' l')
    (h'' : FlatLocus p η'' l'') (L : IsFiniteStepPresentation D η l) (L' : IsFiniteStepPresentation D η' l')
    (L'' : IsFiniteStepPresentation D η'' l'') (a : lo η' l' = lo η l) (b : windowUpperEndpoint η' l' = lo η'' l'')
    (c : windowUpperEndpoint η'' l'' = windowUpperEndpoint η l) : BoundedLevel L' L ∧ BoundedLevel L'' L := by
  refine ⟨fun n j hj E hE u hu ↦ ?_, fun n j hj E hE u hu ↦ ?_⟩ <;>
    rw [lifted_window_eq_box_of_adjacent_split h h' h'' L L' L'' a b c hj hE] <;>
    linarith [pairing_sum_le_pairing_box u ((L'.G j).up n E) ((L''.G j).up n E), lifted_pairing_nonneg_of_fixed h'' L'' hj hE hu,
      lifted_pairing_nonneg_of_fixed h' L' hj hE hu, cone_pairing_comm u ((L''.G j).up n E), cone_pairing_comm u ((L'.G j).up n E)]

theorem exists_limit_of_antitone_sequence (h : FlatLocus p η l) (hI : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l) {a : ℝ}
    (ha : lo η l ≤ a) (hb : a < windowUpperEndpoint η l) :
    ∃ η' l', FlatLocus p η' l' ∧ lo η' l' = a ∧ windowUpperEndpoint η' l' = windowUpperEndpoint η l ∧
      ∃ L' : IsFiniteStepPresentation D η' l', BoundedLevel L' L := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ ↦ le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_subinterval_window_tower D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_subinterval_window_tower D h hI ha.le hb le_rfl
  exact ⟨η₂, l₂, h₂, e₂, f₂, L₂, (pairing_le_of_adjacent_window_split h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).2⟩

/-- Truncating the upper endpoint of a supported flat window gives a tower dominated by the original in pairing against fixed filtrations. -/
theorem exists_upper_truncated_window_tower (h : FlatLocus p η l) (hI : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l) {b : ℝ}
    (ha : lo η l < b) (hb : b ≤ windowUpperEndpoint η l) :
    ∃ η' l', FlatLocus p η' l' ∧ lo η' l' = lo η l ∧ windowUpperEndpoint η' l' = b ∧
      ∃ L' : IsFiniteStepPresentation D η' l', BoundedLevel L' L := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ ↦ le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_subinterval_window_tower D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_subinterval_window_tower D h hI ha.le hb le_rfl
  exact ⟨η₁, l₁, h₁, e₁, f₁, L₁, (pairing_le_of_adjacent_window_split h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).1⟩

/-- The smaller level times the window overlap pairing is a lower bound for the pairing of two lifted levels. -/
theorem log_overlap_mul_le_lifted_pairing (h : FlatLocus p η l) (h' : FlatLocus p η' l') (hI : truncateAtLevel η l ⊆ openDigitInterval p)
    (L : IsFiniteStepPresentation D η l) (L' : IsFiniteStepPresentation D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : IsLocallyUniform E) :
    j * digitWeightPairing p (windowIndicator η l) (windowIndicator η' l') ≤ conePairing ((L.G j).up n E) ((L'.G j').up n E) := by
  have hu := ((L'.good j').up_filtration_properties h' hj').1.eqv.idempotent_fixes_image hE
  by_cases hd : min (windowUpperEndpoint η l) (windowUpperEndpoint η' l') ≤ max (lo η l) (lo η' l')
  · rw [window_pairing_eq_zero_of_disjoint hd, mul_zero]
    exact lifted_pairing_nonneg_of_fixed h L (hj.trans hj') hE hu
  push Not at hd
  obtain ⟨η₁, l₁, h₁, e₁, f₁, L₁, b₁⟩ :=
    exists_limit_of_antitone_sequence h hI L (le_max_left _ _) (hd.trans_le (min_le_left _ _))
  have s₁ := Set.Ioo_subset_Ioo (e₁ ▸ le_max_left _ _) f₁.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, L₂, b₂⟩ :=
    exists_upper_truncated_window_tower h₁ (s₁.trans hI) L₁ (e₁ ▸ hd) (f₁ ▸ min_le_left _ _)
  have s := level_log_width_le_pairing_of_subset h' h₂ L' L₂
    (Set.Ioo_subset_Ioo (e₂.trans e₁ ▸ le_max_right _ _) (f₂ ▸ min_le_right _ _)) hj hj' hE
  rw [window_pairing_eq_log_overlap h₂ (e₂.trans e₁) f₂, cone_pairing_comm]
  exact (s.trans_eq (cone_pairing_comm _ _)).trans ((b₂ (hj.trans hj') hE hu).trans (b₁ (hj.trans hj') hE hu))

theorem digit_weight_pairing_comm γ γ' : digitWeightPairing p γ γ' = digitWeightPairing p γ' γ := by
  grind [digitWeightPairing]

theorem lifted_window_pairing_eq_overlap (h : FlatLocus p η l) (h' : FlatLocus p η' l') (hI : truncateAtLevel η l ⊆ openDigitInterval p)
    (hI' : truncateAtLevel η' l' ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l) (L' : IsFiniteStepPresentation D η' l') (hj : j ≤ n) (hj' : j' ≤ n)
    (hE : IsLocallyUniform E) :
    conePairing ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * digitWeightPairing p (windowIndicator η l) (windowIndicator η' l') := by
  refine le_antisymm (lifted_pairing_le_log_overlap_mul h h' L L' hj hj' hE) ?_
  rcases le_total j j' with hSelectedIndex | hSelectedIndex
  · rw [min_eq_left hSelectedIndex]
    exact log_overlap_mul_le_lifted_pairing h h' hI L L' hSelectedIndex hj' hE
  · rw [min_eq_right hSelectedIndex, cone_pairing_comm, digit_weight_pairing_comm]
    exact log_overlap_mul_le_lifted_pairing h' h hI' L' L hSelectedIndex hj hE

end Shukta.DigitFiltrationSynthesis.WindowFiltrationLimits
end
end
@[expose] public section
open scoped NNReal
open Filter Topology
noncomputable section
namespace Shukta.DigitFiltrationSynthesis
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}

structure FiltrationMatrixInput (D : SingleDigitFiltrationSystem W) where
  Z : (ℝ → ℝ≥0) → ∀ j, PrimePowerFiltration W j
  seven_le_prime : 7 ≤ p
  zero : ∀ γ E, IsSupportedDigitWeight p γ → IsLocallyUniform E → Z γ 0 E = 0
  is_equivariant_replication_family : ∀ γ j, IsSupportedDigitWeight p γ → IsEquivariantReplicationFamily (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, IsSupportedDigitWeight p γ → IsLocallyUniform E → Z γ j (fun ω ↦ β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), IsSupportedDigitWeight p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    WeightedDigitAssembly.IsPrimePowerShearCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  tendsto_of_approximation : ∀ γ j E, IsSupportedDigitWeight p γ → IsLocallyUniform E → IsReductionCompatible (truncationSumFiltration W j E) (Z γ j E) (weightedDigitFiltration D j (fun _ ↦ γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, IsSupportedDigitWeight p γ → IsSupportedDigitWeight p γ' → j ≤ n → j' ≤ n → IsLocallyUniform E →
    conePairing ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * digitWeightPairing p γ γ'
  mass : ∀ γ j E, IsSupportedDigitWeight p γ → IsLocallyUniform E → conePairing (kernelPartitionFiltration W E) (Z γ j E) = j * digitWeightMass p γ
  link : ∀ η l, DigitFiltrations.FlatLocus p η l → truncateAtLevel η l ⊆ openDigitInterval p → ∀ (L : IsFiniteStepPresentation D η l) j E, IsLocallyUniform E →
    Z (windowIndicator η l) j E = L.G j E

abbrev FiltrationMatrixInput.G {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) γ n j := (S.Z γ j).up n

inductive Cone {L : Type} [NormalizedCompleteValuedLattice L] (gen : Set (ValuedFiltration L)) : ValuedFiltration L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

variable [W.IsDense]
namespace WindowFiltrationLimits
open WeightedDigitAssembly
variable {n j j' : ℕ}
inductive DigitFiltrationRelations (D : SingleDigitFiltrationSystem W) (E : DigitSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jetFiber {η l} (h : FlatLocus p η l) (hI : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l) {j}
      (hj : j ≤ n) : DigitFiltrationRelations D E ((L.G j).up n E) (low D n (windowIndicator η l) j E)
  | top : DigitFiltrationRelations D E (kernelPartitionFiltration W E) (kernelPartitionFiltration W E)
structure GradedSubspaceFamily (D : SingleDigitFiltrationSystem W) (γ : ℝ → ℝ≥0) (X : ∀ j, PrimePowerFiltration W j) : Prop where
  filtrationEntropyProfile : IsDigitWeight p γ
  span : ∀ ⦃n j⦄ ⦃E : DigitSampleSpace → ZMod (p ^ n)⦄, j ≤ n → IsLocallyUniform E → Span (DigitFiltrationRelations D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, IsLocallyUniform E → X j (β * E ·) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i → IsPrimePowerShearCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)
variable {D : SingleDigitFiltrationSystem W} {E : DigitSampleSpace → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0} {X X' : ∀ j, PrimePowerFiltration W j}
theorem prime_power_lift_self (x : PrimePowerFiltration W j) : x.up j = x :=
  funext fun E ↦ congrArg x (funext fun ω ↦ zmod_truncate_same_exponent (E ω))
theorem prefix_weighted_filtration_add (hE : IsLocallyUniform E) (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') :
    low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
  unfold low
  rw [← (weighted_digits_add_smul_pairing (is_digit_weight_prefix_digit_weights h j) (is_digit_weight_prefix_digit_weights h' j) 1 hE).1]
  congr 1
  funext i
  by_cases hi : i < j <;> simp [prefixDigitWeights, hi]
theorem window_tower_is_generated {η l} (h : FlatLocus p η l) (hI : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l) :
    GradedSubspaceFamily D (windowIndicator η l) L.G :=
  ⟨isDigitWeight_windowIndicator η l, fun _ _ _ hj _ ↦ .gen (.jetFiber h hI L hj), fun j ↦ (L.good j).is_equivariant_replication_family.eqv, fun j ↦ (L.good j).unit,
    fun _ _ _ i ↦ lifted_levels_shear_compatible h L i⟩
theorem zero_filtration_tower_generated : GradedSubspaceFamily D 0 0 where
  filtrationEntropyProfile := isDigitWeight_zero
  span _ _ _ _ hE := by
    rw [low, show prefixDigitWeights (0 : ℝ → ℝ≥0) _ = 0 from funext fun i ↦ ite_self _, weighted_digit_filtration_zero hE]
    exact .zero
  eqv _ g _ _ := digit_smul_zero g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl
theorem GradedSubspaceFamily.smul (F : GradedSubspaceFamily D γ X) (c : ℝ≥0) : GradedSubspaceFamily D (c • γ) fun j E ↦ c • X j E where
  filtrationEntropyProfile := F.filtrationEntropyProfile.smul c
  span _ _ _ hj hE := by
    convert (F.span hj hE).smul c using 1
    unfold low
    rw [← weighted_digit_filtration_smul hE (is_digit_weight_prefix_digit_weights F.filtrationEntropyProfile _)]
    congr 1
    funext i
    simp [prefixDigitWeights]
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by simp [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c
theorem graded_shift_box_eq_shift_add {κ : ZMod (p ^ n)} {x x' y y' : PrimePowerFiltration W n} (hx : IsEquivariantReplicationFamily x) (hx' : IsEquivariantReplicationFamily x')
    (hxx : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y')
    (s : IsPrimePowerShearCompatible κ x y) (s' : IsPrimePowerShearCompatible κ x' y') :
    IsPrimePowerShearCompatible κ (fun E ↦ x E ⊞₂ x' E) fun E ↦ y E ⊞₂ y' E := by
  intro E E' hE
  have swap {L : DigitSampleSpace → ZMod (p ^ n)} (hL : IsLocallyUniform (commonRefinement L E')) :
      x L ⊞₂ x' L ⊞₂ (y E' ⊞₂ y' E') = x L ⊞₂ y E' ⊞₂ (x' L ⊞₂ y' E') := by
    obtain ⟨u, u', ind⟩ := locally_uniform_pair_iff.1 hL
    exact ((box_product_identities_of_indep ind (hx.replication_bound _ u) (hx'.replication_bound _ u) (hxx _ u) (hx.eqv.idempotent_fixes_image u) (hx'.eqv.idempotent_fixes_image u)
      (hy.idempotent_fixes_image u') (hy'.idempotent_fixes_image u')).2.2).symm
  rw [swap (joint_uniform_add_smul_fst_keep_snd hE κ), s E E' hE, s' E E' hE, swap hE]
section
variable (hp : 7 ≤ p)
include hp
theorem partition_pairing_prefix_eq_level_mass (hE : IsLocallyUniform E) (h : IsDigitWeight p γ) (hj : j ≤ n) :
    conePairing (kernelPartitionFiltration W E) (low D n γ j E) = j * digitWeightMass p γ := by
  rw [show kernelPartitionFiltration W E = low D n (fun _ ↦ 1) n E from (weighted_digits_one_eq_full hE).symm.trans
    (weighted_digits_eq_of_eq_on_interval (fun i hi ↦ (if_pos hi).symm) E), inner_prod_map_shift_eq_sub hp hE (IsDigitWeight.const 1) h le_rfl, min_eq_right hj]
  simp [digitWeightPairing, digitWeightMass]
theorem exists_compatible_span_frame (hE : IsLocallyUniform E) :
    HasCompatibleSpanGenerators (truncationSumFiltration W n E) (exists_extension_with_compatible_pair D hE).choose (weightedDigitFiltrationSet D E) (DigitFiltrationRelations D E) := by
  have ⟨ho, hs⟩ := (exists_extension_with_compatible_pair D hE).choose_spec
  refine ⟨ho, weighted_digit_filtration_set_flat hE, hs, fun x y h ↦ ?_, fun x y h ↦ ?_, fun x y x' y' h h' ↦ ?_⟩
  · cases h
    exacts [lower_bound_mem_closed (isDigitWeight_windowIndicator _ _) _, ⟨_, fun _ ↦ IsDigitWeight.const 1, (weighted_digits_one_eq_full hE).symm⟩]
  · rcases h with ⟨h, -, L, hj⟩ | _
    exacts [lifted_window_ray_equiv_prefix h L hj hE, .reductionChain_refl _ _]
  have mass {η l} (h : FlatLocus p η l) (L : IsFiniteStepPresentation D η l) {j} (hj : j ≤ n) :
      conePairing (kernelPartitionFiltration W E) (low D n (windowIndicator η l) j E) ≤ conePairing (kernelPartitionFiltration W E) ((L.G j).up n E) := by
    rw [partition_pairing_prefix_eq_level_mass hp hE (isDigitWeight_windowIndicator _ _) hj, digitWeightMass, h.integrals_window_indicator_moments.1,
      ((L.good _).up_filtration_properties h hj).2.2.2.2.1 E hE]
  rcases h with ⟨h, hI, L, hj⟩ | _ <;> rcases h' with ⟨h', hI', L', hj'⟩ | _
  · rw [inner_prod_map_shift_eq_sub hp hE (isDigitWeight_windowIndicator _ _) (isDigitWeight_windowIndicator _ _) hj,
      lifted_window_pairing_eq_overlap h h' hI hI' L L' hj hj' hE]
  · simpa [cone_pairing_comm] using mass h L hj
  · exact mass h' L' hj'
  · simp

theorem GradedSubspaceFamily.dist_eq_scaled_dist (F : GradedSubspaceFamily D γ X) (F' : GradedSubspaceFamily D γ' X') {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) :
    dist (X j E) (X' j E) = dist (low D j γ j E) (low D j γ' j E) := by
  have G := exists_compatible_span_frame (D := D) hp hE
  have s := F.span le_rfl hE
  have s' := F'.span le_rfl hE
  rw [← prime_power_lift_self (X j), ← prime_power_lift_self (X' j), ← sq_eq_sq₀ dist_nonneg dist_nonneg]
  simp only [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, G.span_preserves_cone_pairing s s, G.span_preserves_cone_pairing s' s', G.span_preserves_cone_pairing s s']
theorem GradedSubspaceFamily.is_equivariant_replication_family (F : GradedSubspaceFamily D γ X) (hj : j ≤ n) : IsEquivariantReplicationFamily ((X j).up n) := by
  refine PrimePowerLiftAssembly.lift_prime_power_equivariant hj ⟨F.eqv j, fun E hE ↦ ?_⟩
  rw [← prime_power_lift_self (X j)]
  simpa using (IsReductionCompatible.zmodBaseDigit hE (by omega) (is_digit_weight_prefix_digit_weights F.filtrationEntropyProfile j)
    ((exists_compatible_span_frame hp hE).ray_equiv_of_span (F.span le_rfl hE))).1 0

theorem GradedSubspaceFamily.box (F : GradedSubspaceFamily D γ X) (F' : GradedSubspaceFamily D γ' X') :
    GradedSubspaceFamily D (γ + γ') fun j E ↦ X j E ⊞₂ X' j E where
  filtrationEntropyProfile := F.filtrationEntropyProfile.add F'.filtrationEntropyProfile
  span _ _ _ hj hE := by
    rw [prefix_weighted_filtration_add hE F.filtrationEntropyProfile F'.filtrationEntropyProfile]
    exact (F.span hj hE).box (F'.span hj hE)
  eqv j g E hE := by rw [smul_box_eq, F.eqv j g E hE, F'.eqv j g E hE]
  unit j β E hE := by simp [F.unit j β E hE, F'.unit j β E hE]
  sh n j j' i hj hj' hi := graded_shift_box_eq_shift_add (F.is_equivariant_replication_family hp hj) (F'.is_equivariant_replication_family hp hj) (fun E hE ↦ by
      have := (exists_compatible_span_frame hp hE).ray_equiv_of_span ((F.span hj hE).box (F'.span hj hE))
      rw [← prefix_weighted_filtration_add hE F.filtrationEntropyProfile F'.filtrationEntropyProfile] at this
      simpa using (IsReductionCompatible.zmodBaseDigit hE (by omega) (is_digit_weight_prefix_digit_weights (F.filtrationEntropyProfile.add F'.filtrationEntropyProfile) j) this).1 0)
    (F.is_equivariant_replication_family hp hj').eqv (F'.is_equivariant_replication_family hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi)
end
/-- Packages generated towers for approximating weights whose squared logarithmic distance from the target weight tends to zero. -/
structure DigitWeightTowerApproximation (D : SingleDigitFiltrationSystem W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, PrimePowerFiltration W j
  seven_le_prime : 7 ≤ p
  filtrationEntropyProfile : IsDigitWeight p γ
  reindexApproximation : ∀ k, GradedSubspaceFamily D (δ k) (X k)
  lim : Tendsto (fun k ↦ digitWeightDistSq p γ (δ k)) atTop (𝓝 0)
def DigitWeightTowerApproximation.Z (A : DigitWeightTowerApproximation D γ) j : PrimePowerFiltration W j := fun E ↦ limUnder atTop fun k ↦ A.X k j E
theorem ultralimit_extensionality {a b} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k ↦ conePairing (x k) (y k)) atTop (𝓝 (conePairing a b)) :=
  ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub ((hx.dist hy).pow 2)).div_const 2
theorem relative_equiv_of_tendsto {Ξ a b} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (h : ∀ k, IsReductionCompatible Ξ (x k) (y k)) : IsReductionCompatible Ξ a b := by
  unfold IsReductionCompatible at *
  refine le_antisymm (ge_of_tendsto' (by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b)))) fun k ↦ ?_) (ray_dist_nonneg _ _ _)
  linarith [h k, ray_dist_triangle Ξ a (x k) b, ray_dist_triangle Ξ (x k) (y k) b, ray_dist_le_dist Ξ a (x k),
    ray_dist_le_dist Ξ (y k) b]
namespace DigitWeightTowerApproximation
variable (A : DigitWeightTowerApproximation D γ) {E : DigitSampleSpace → ZMod (p ^ n)}
theorem tendsto_weighted_prefix_approx (hj : j ≤ n) (hE : IsLocallyUniform E) :
    Tendsto (fun k ↦ low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e k : dist (low D n (A.δ k) j E) (low D n γ j E) = √(j * digitWeightDistSq p γ (A.δ k)) := by
    have h := A.filtrationEntropyProfile
    have h' := (A.reindexApproximation k).filtrationEntropyProfile
    have hp := A.seven_le_prime
    rw [dist_comm, ← Real.sqrt_sq dist_nonneg, dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, inner_prod_map_shift_eq_sub hp hE h h hj,
      inner_prod_map_shift_eq_sub hp hE h' h' hj, inner_prod_map_shift_eq_sub hp hE h h' hj, digit_weight_dist_sq_eq_pairings h h', min_self]
    ring_nf
  simpa [e] using (A.lim.const_mul (j : ℝ)).sqrt
theorem tendsto_approximating_tower {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) :
    Tendsto (fun k ↦ A.X k j E) atTop (𝓝 (A.Z j E)) := by
  have d := fun k k' ↦ (A.reindexApproximation k).dist_eq_scaled_dist A.seven_le_prime (A.reindexApproximation k') hE
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 (by simpa [d] using Metric.cauchySeq_iff.1 (A.tendsto_weighted_prefix_approx le_rfl hE).cauchySeq)))
theorem tendsto_of_approximation {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) :
    IsReductionCompatible (truncationSumFiltration W j E) (A.Z j E) (weightedDigitFiltration D j (fun _ ↦ γ) E) := by
  rw [← prime_power_lift_self (A.Z j), ← weighted_digits_eq_of_eq_on_interval (γ := prefixDigitWeights γ j) (fun i hi ↦ if_pos hi) E]
  exact relative_equiv_of_tendsto (A.tendsto_approximating_tower (hE.comp (equal_fiber_sizes_truncate le_rfl))) (A.tendsto_weighted_prefix_approx le_rfl hE) fun k ↦
    (exists_compatible_span_frame A.seven_le_prime hE).ray_equiv_of_span ((A.reindexApproximation k).span le_rfl hE)
/-- Describes the pairing of lifted limit towers by the smaller level times the logarithmic weight pairing. -/
theorem limitTowerPairing (A' : DigitWeightTowerApproximation D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsLocallyUniform E) :
    conePairing ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * digitWeightPairing p γ γ' := by
  rw [← inner_prod_map_shift_eq_sub (D := D) A.seven_le_prime hE A.filtrationEntropyProfile A'.filtrationEntropyProfile hj]
  exact tendsto_nhds_unique (ultralimit_extensionality (A.tendsto_approximating_tower (hE.comp (equal_fiber_sizes_truncate hj))) (A'.tendsto_approximating_tower (hE.comp (equal_fiber_sizes_truncate hj')))) <|
    (ultralimit_extensionality (A.tendsto_weighted_prefix_approx hj hE) (A'.tendsto_weighted_prefix_approx hj' hE)).congr fun k ↦
    ((exists_compatible_span_frame A.seven_le_prime hE).span_preserves_cone_pairing ((A.reindexApproximation k).span hj hE) ((A'.reindexApproximation k).span hj' hE)).symm
end DigitWeightTowerApproximation
end WindowFiltrationLimits

open WindowFiltrationLimits in
/-- A prime at least seven admits a filtration matrix input for the single digit system. -/
theorem exists_filtration_realization (D : SingleDigitFiltrationSystem W) (hp : 7 ≤ p) : Nonempty (FiltrationMatrixInput D) := by
  classical
  have A γ (h : IsSupportedDigitWeight p γ) : DigitWeightTowerApproximation D γ := by
    choose K η l c hw hd using fun k : ℕ ↦ exists_window_sum_approx_digit_weight hp h (Nat.one_div_pos_of_nat (n := k))
    have sum k (s : Finset (Fin (K k))) : ∃ X, GradedSubspaceFamily D (∑ i ∈ s, c k i • windowIndicator (η k i) (l k i)) X := by
      refine s.induction_on ⟨_, zero_filtration_tower_generated⟩ fun a s ha ih ↦ ?_
      rw [Finset.sum_insert ha]
      exact ⟨_, ((window_tower_is_generated (hw k a).1 (hw k a).2 (exists_filtration_representation (hw k a).1).some).smul (c k a)).box hp ih.choose_spec⟩
    choose X F using fun k ↦ sum k .univ
    exact ⟨_, X, hp, h.1, F, squeeze_zero (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ (hd k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  exact ⟨fun γ j ↦ if h : IsSupportedDigitWeight p γ then (A γ h).Z j else 0, hp,
    fun γ E h hE ↦ by
      have := (A γ h).limitTowerPairing (A γ h) le_rfl le_rfl hE
      rw [prime_power_lift_self, cone_pairing_self] at this
      simpa [h, radialNorm] using this,
    fun γ j h ↦ by
      simp [h]
      exact ⟨fun g E hE ↦ tendsto_nhds_unique (((isometry_smul W.M.F g).continuous.tendsto _).comp ((A γ h).tendsto_approximating_tower hE))
        (((A γ h).tendsto_approximating_tower (hE.renameDigits g)).congr fun k ↦ (((A γ h).reindexApproximation k).eqv j g E hE).symm),
        fun _ hE ↦ by simpa using (IsReductionCompatible.zmodBaseDigit hE (by omega) (fun _ ↦ h.1) ((A γ h).tendsto_of_approximation hE)).1 0⟩,
    fun γ j β E h hE ↦ by simp [h]; exact congrArg (limUnder atTop) (funext fun k ↦ ((A γ h).reindexApproximation k).unit j β E hE),
    fun γ n j j' i h hj hj' hi E E' hE ↦ by
      simp [h]
      obtain ⟨h₁, h₂, -⟩ := locally_uniform_pair_iff.1 hE
      exact tendsto_nhds_unique (DigitRealizationLemmas.tendsto_box ((A γ h).tendsto_approximating_tower ((locally_uniform_pair_iff.1 (WeightedDigitAssembly.joint_uniform_add_smul_fst_keep_snd hE _)).1.comp (equal_fiber_sizes_truncate hj))) ((A γ h).tendsto_approximating_tower (h₂.comp (equal_fiber_sizes_truncate hj'))))
        ((DigitRealizationLemmas.tendsto_box ((A γ h).tendsto_approximating_tower (h₁.comp (equal_fiber_sizes_truncate hj))) ((A γ h).tendsto_approximating_tower (h₂.comp (equal_fiber_sizes_truncate hj')))).congr fun k ↦
          (((A γ h).reindexApproximation k).sh n j j' i hj hj' hi E E' hE).symm),
    fun γ j E h hE ↦ by simpa [h] using (A γ h).tendsto_of_approximation hE,
    fun γ γ' n j j' E h h' hj hj' hE ↦ by simpa [h, h'] using (A γ h).limitTowerPairing (A γ' h') hj hj' hE,
    fun γ j E h hE ↦ by
      rw [dif_pos h, ← partition_pairing_prefix_eq_level_mass (D := D) hp hE h.1 le_rfl, ← prime_power_lift_self ((A γ h).Z j)]
      exact tendsto_nhds_unique (ultralimit_extensionality tendsto_const_nhds ((A γ h).tendsto_approximating_tower (hE.comp (equal_fiber_sizes_truncate le_rfl))))
        ((ultralimit_extensionality tendsto_const_nhds ((A γ h).tendsto_weighted_prefix_approx le_rfl hE)).congr fun k ↦
        ((exists_compatible_span_frame hp hE).span_preserves_cone_pairing (.gen .top) (((A γ h).reindexApproximation k).span le_rfl hE)).symm),
    fun η l hP hI L j E hE ↦ by
      have h := is_supported_digit_weight_window hI
      rw [dif_pos h]
      exact tendsto_nhds_unique ((A _ h).tendsto_approximating_tower hE) <| tendsto_iff_dist_tendsto_zero.2 <|
        (tendsto_iff_dist_tendsto_zero.1 ((A _ h).tendsto_weighted_prefix_approx le_rfl hE)).congr fun k ↦
        (((A _ h).reindexApproximation k).dist_eq_scaled_dist hp (window_tower_is_generated hP hI L) hE).symm⟩
end Shukta.DigitFiltrationSynthesis
end
end
section
@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W}

def cellGradeComplement (D : SingleDigitFiltrationSystem W) (n : ℕ) : PrimePowerFiltration W n := weightedDigitFiltration D n fun _ ↦ 1 - openDigitIntervalIndicator p

open DigitFiltrations.DigitCombination Finset in
private theorem pairing_partition_eq_reduced_of_fixed [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E)
    {x} (hx : IsFixedOverVariable (reducedSubspaceHom p j ∘ E) x) : conePairing (kernelPartitionFiltration W E) x = conePairing (kernelPartitionFiltration W (reducedSubspaceHom p j ∘ E)) x := by
  have hs := range_mono hj
  have hu := joint_uniform_digits_and_complement hE hs
  have hi :=
    indep_disjoint_digit_sets hE sdiff_subset hs sdiff_disjoint
  have e : kernelPartitionFiltration W E =
      kernelPartitionFiltration W (restrictZModDigitCoordinates p (range n \ range j) E) ⊞₂ kernelPartitionFiltration W (restrictZModDigitCoordinates p (range j) E) := by
    rw [cone_box_comm, ← (partition_joint_eq_box_of_indep hi.symm).1, partition_eq_full_digit_tuple (j := n)]
    refine partitionFiltration_eq_of_mutual_factor (digit_restriction_factors_iff.2 fun ω ω' e i hi' ↦ ?_) (factors_through_digits_of_agreement fun ω ω' e ↦
      Prod.ext (funext fun i ↦ e i (hs i.2)) (funext fun i ↦ e i (sdiff_subset i.2)))
    by_cases h : i < j
    · exact congrFun (congrArg Prod.fst e) ⟨i, mem_range.2 h⟩
    · exact congrFun (congrArg Prod.snd e) ⟨i, mem_sdiff.2 ⟨hi', by simp_all⟩⟩
  rw [e, partition_truncate_eq_low_digits hj]
  exact pairing_box_right_of_indep hi (partitionFiltration_replication_bound hu.snd.1) (partitionFiltration_fixed_by_stabilizer hu.snd.1) (partitionFiltration_fixed_by_stabilizer hu.joint_uniform_fst.1) (hx.mono (factors_through_digits_of_agreement fun ω ω' e ↦ (truncate_eq_iff_low_digits_eq hj).2 fun l hl ↦ e l (mem_range.2 hl)))

namespace FiltrationMatrixInput
variable (S : FiltrationMatrixInput D)

def small_bias_family n E :=
  {x | (∃ γ j, IsSupportedDigitWeight p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = cellGradeComplement D n E ∨ x = kernelPartitionFiltration W E}


variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : DigitSampleSpace → ZMod (p ^ n)} {lam : ℝ≥0}


theorem lift_partial_digit_filtration (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j :=
  PrimePowerLiftAssembly.lift_lift_eq_lift h h' _

theorem lifted_level_zero (hγ : IsSupportedDigitWeight p γ) (hE : IsLocallyUniform E) : S.G γ n 0 E = 0 :=
  S.zero γ _ hγ (PrimePowerLiftAssembly.lower_truncation_uniform (Nat.zero_le n) hE)

theorem lifted_filtration_regular (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) : IsEquivariantReplicationFamily (S.G γ n j) :=
  PrimePowerLiftAssembly.lift_prime_power_equivariant hj (S.is_equivariant_replication_family γ j hγ)

theorem partial_digit_stabilizer_fixed (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) : IsFixedOverVariable (reducedSubspaceHom p j ∘ E) (S.G γ n j E) :=
  (S.is_equivariant_replication_family γ j hγ).eqv.idempotent_fixes_image (PrimePowerLiftAssembly.lower_truncation_uniform hj hE)

theorem lifted_level_unit_invariant (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : IsLocallyUniform E) :
    S.G γ n j (fun ω ↦ β * E ω) = S.G γ n j E :=
  PrimePowerLiftAssembly.lift_prime_power_unit_invariant hj (fun β E hE ↦ S.unit γ j β E hγ hE) β hE

theorem lifted_level_ray_equiv_weighted (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    IsReductionCompatible (truncationSumFiltration W n E) (S.G γ n j E) (weightedDigitFiltration D n (fun i ↦ if i < j then γ else 0) E) := by
  have hr := PrimePowerLiftAssembly.lower_truncation_uniform hj hE
  convert (level_approx_pull_forward hj hE (S.partial_digit_stabilizer_fixed hγ hj hE) ((weighted_digit_filtration_regular (D := D) fun _ ↦ hγ.1).eqv.idempotent_fixes_image hr)
    (S.tendsto_of_approximation γ j _ hγ hr)) using 1
  exact (weighted_digits_up_eq_zero_extend hj (fun _ ↦ hγ.1) hE).symm

theorem lifted_level_pairing_and_norm (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    conePairing (kernelPartitionFiltration W E) (S.G γ n j E) = j * digitWeightMass p γ := by
  rw [pairing_partition_eq_reduced_of_fixed hj hE (S.partial_digit_stabilizer_fixed hγ hj hE)]
  exact S.mass γ j _ hγ (PrimePowerLiftAssembly.lower_truncation_uniform hj hE)

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i ↦ if i < j then γ else 0

private theorem assembled_digit_filtration_comparison (hγ : IsSupportedDigitWeight p γ) (j i : ℕ) : IsDigitWeight p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, WeightedDigitAssembly.isDigitWeight_zero]

private theorem is_digit_weight_compl_indicator : IsDigitWeight p (1 - openDigitIntervalIndicator p) := WeightedDigitAssembly.isDigitWeight_one.subtractProfiles is_supported_digit_weight_open_indicator.1.1

private theorem small_bias_mul_digit_compl_eq_zero (hγ : IsSupportedDigitWeight p γ) μ : (γ μ * (1 - openDigitIntervalIndicator p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases h : μ ∈ openDigitInterval p
  · simp [openDigitIntervalIndicator, h]
  · simp [hγ.2 μ h]

omit [Fact p.Prime] in
private theorem digit_indicator_add_compl : openDigitIntervalIndicator p + (1 - openDigitIntervalIndicator p) = 1 := by
  ext μ
  by_cases h : μ ∈ openDigitInterval p <;> simp [openDigitIntervalIndicator, h]



theorem complement_digit_replication_family (n : ℕ) : IsEquivariantReplicationFamily (cellGradeComplement D n) := weighted_digit_filtration_regular fun _ ↦ is_digit_weight_compl_indicator

open Finset in
include S in
private theorem inner_prod_map_shift_eq_sub (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) {δ : ℕ → ℝ → ℝ≥0}
    (hδ : ∀ i, IsDigitWeight p (δ i)) :
    conePairing (weightedDigitFiltration D n (low γ j) E) (weightedDigitFiltration D n δ E) = ∑ i ∈ range j, digitWeightPairing p γ (δ i) := by
  rw [(weighted_digits_add_smul_pairing (assembled_digit_filtration_comparison hγ j) hδ 1 hE).2.2, D.digit_measure_eq_logDigitMeasure (by have := S.seven_le_prime
                                                                                                                                          omega)]
  have e : ∀ i, ∫ μ, (low γ j i μ * δ i μ : ℝ) ∂logDigitMeasure p = if i < j then digitWeightPairing p γ (δ i) else 0 :=
    fun i ↦ by by_cases h : i < j <;> simp [low, h, digitWeightPairing]
  simp [e]
  rw [← sum_filter]
  congr 1
  grind

open Finset in
include S in
private theorem inner_prod_shift_shift_eq (hγ : IsSupportedDigitWeight p γ) (hγ' : IsSupportedDigitWeight p γ') (hj : j ≤ n) (hE : IsLocallyUniform E) :
    conePairing (weightedDigitFiltration D n (low γ j) E) (weightedDigitFiltration D n (low γ' j') E) = (min j j' : ℕ) * digitWeightPairing p γ γ' := by
  rw [S.inner_prod_map_shift_eq_sub hγ hj hE (assembled_digit_filtration_comparison hγ' j')]
  have e : ∀ i, digitWeightPairing p γ (low γ' j' i) = if i < j' then digitWeightPairing p γ γ' else 0 := fun i ↦ by
    by_cases h : i < j' <;> simp [low, h, digitWeightPairing]
  have r : (range j).filter (· < j') = range (min j j') := by
    aesop
  simp [e, ← sum_filter, r, sum_const, nsmul_eq_mul]

include S in
private theorem weighted_filtration_sum_comparison (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    conePairing (weightedDigitFiltration D n (low γ j) E) (cellGradeComplement D n E) = 0 := by
  rw [cellGradeComplement, S.inner_prod_map_shift_eq_sub hγ hj hE fun _ ↦ is_digit_weight_compl_indicator]
  simp only [digitWeightPairing, small_bias_mul_digit_compl_eq_zero hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]

include S in
private theorem weighted_filtration_pairing_formula (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    conePairing (weightedDigitFiltration D n (low γ j) E) (kernelPartitionFiltration W E) = j * digitWeightMass p γ := by
  rw [← weighted_digits_one_eq_full hE, S.inner_prod_map_shift_eq_sub hγ hj hE fun _ ↦ WeightedDigitAssembly.isDigitWeight_one]
  simp [digitWeightPairing, digitWeightMass]

private inductive DigitFiltrationRelations (S : FiltrationMatrixInput D) (n : ℕ) (E : DigitSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jetFiber {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) :
      DigitFiltrationRelations S n E (S.G γ n j E) (weightedDigitFiltration D n (low γ j) E)
  | cellGradeComplement : DigitFiltrationRelations S n E (cellGradeComplement D n E) (cellGradeComplement D n E)
  | top : DigitFiltrationRelations S n E (kernelPartitionFiltration W E) (kernelPartitionFiltration W E)

omit [W.IsDense] in
private theorem mem_small_bias_cone_iff_exists_span {x : W.M.F} : Cone (S.small_bias_family n E) x ↔ ∃ y, Span (DigitFiltrationRelations S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen hx =>
      rcases hx with ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl
      exacts [⟨_, .gen (.jetFiber hγ hj)⟩, ⟨_, .gen .cellGradeComplement⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨0, .zero⟩
    | box _ _ ih ih' => exact ih.elim fun _ hy ↦ ih'.elim fun _ hy' ↦ ⟨_, .box hy hy'⟩
    | smul c _ ih => exact ih.elim fun _ hy ↦ ⟨_, .smul c hy⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen hg =>
      cases hg with
      | jetFiber hγ hj => exact .gen (Or.inl ⟨_, _, hγ, hj, rfl⟩)
      | cellGradeComplement => exact .gen (Or.inr (Or.inl rfl))
      | top => exact .gen (Or.inr (Or.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact .smul c ih
    | box _ _ ih ih' => exact .box ih ih'

omit [W.IsDense] in
private theorem partial_digit_mono_depth (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ n j') :=
  WeightedDigitAssembly.shear_compatible_one_iff_le.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' (by simp_all))

private theorem DigitFiltrationRelations.idempotent_fixes_image {S : FiltrationMatrixInput D} (hE : IsLocallyUniform E) {x y : W.M.F} (h : DigitFiltrationRelations S n E x y) : IsFixedOverVariable E x := by
  cases h with
  | jetFiber hγ hj => exact (S.partial_digit_stabilizer_fixed hγ hj hE).mono (DigitCombination.determined_by_of_comp _ _)
  | cellGradeComplement => exact (complement_digit_replication_family n).eqv.idempotent_fixes_image hE
  | top => exact partitionFiltration_fixed_by_stabilizer hE.1

private theorem disjoint_window_filtration_comparison (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) {x y : W.M.F}
    (hx : DigitFiltrationRelations S n E x y) : conePairing (weightedDigitFiltration D n (low γ j) E) y ≤ conePairing (S.G γ n j E) x := by
  cases hx with
  | jetFiber hγ' hj' =>
    rw [S.inner_prod_shift_shift_eq hγ hγ' hj hE, S.gram γ _ n j _ E hγ hγ' hj hj' hE]
  | cellGradeComplement =>
    rw [S.weighted_filtration_sum_comparison hγ hj hE]
    exact pairing_invariant_nonneg_of_self_le (S.lifted_filtration_regular hγ hj) (S.partial_digit_mono_depth hγ le_rfl hj) hE
      (((complement_digit_replication_family n).eqv.idempotent_fixes_image hE).fixed_over_finite_digits_of_local hE.1)
  | top => rw [S.weighted_filtration_pairing_formula hγ hj hE, cone_pairing_comm, S.lifted_level_pairing_and_norm hγ hj hE]

private theorem window_filtration_sum_pairing (hE : IsLocallyUniform E) {x y x' y' : W.M.F} (hx : DigitFiltrationRelations S n E x y)
    (hx' : DigitFiltrationRelations S n E x' y') : conePairing y y' ≤ conePairing x x' := by
  cases hx with
  | jetFiber hγ hj => exact S.disjoint_window_filtration_comparison hγ hj hE hx'
  | _ =>
    cases hx' with
    | jetFiber hγ hj =>
      rw [cone_pairing_comm, cone_pairing_comm _ (S.G _ _ _ _)]
      exact S.disjoint_window_filtration_comparison hγ hj hE (by constructor)
    | _ => exact le_rfl

open WeightedDigitAssembly in
private theorem exists_compatible_span_frame (hE : IsLocallyUniform E) :
    ∃ oppositeFiltration, HasCompatibleSpanGenerators (truncationSumFiltration W n E) oppositeFiltration (weightedDigitFiltrationSet D E) (DigitFiltrationRelations S n E) := by
  obtain ⟨B, hB⟩ := hE.exists_block_of_uniform
  obtain ⟨opposite_pairs, -, -, pairwise_split, -⟩ := truncation_complement_properties (D := D) hE hB
  refine ⟨_, opposite_pairs, weighted_digit_filtration_set_flat hE, ?_, ?_, ?_, fun x y x' y' ↦ S.window_filtration_sum_pairing hE⟩
  · rintro y ⟨δ, hδ, rfl⟩
    simp_all
  · intro x y h
    cases h with
    | jetFiber hγ hj => exact ⟨_, assembled_digit_filtration_comparison hγ _, rfl⟩
    | cellGradeComplement => exact ⟨_, fun _ ↦ is_digit_weight_compl_indicator, rfl⟩
    | top => exact ⟨_, fun _ ↦ isDigitWeight_one, (weighted_digits_one_eq_full hE).symm⟩
  · intro x y h
    cases h with
    | jetFiber hγ hj => exact S.lifted_level_ray_equiv_weighted hγ hj hE
    | _ => exact ray_equiv_of_common_shift_eq (t := 0) rfl

/-- For uniform residues, the cone generated by the small-bias family is flat and its members are replicable and stabilizer-fixed. -/
theorem small_bias_cone_is_flat (hE : IsLocallyUniform E) : IsFlatSubcone {x | Cone (S.small_bias_family n E) x} ∧
    ∀ x, Cone (S.small_bias_family n E) x → IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable E x := by
  obtain ⟨oppositeFiltration, G⟩ := S.exists_compatible_span_frame hE
  refine ⟨?_, fun x hx ↦ ?_⟩
  · convert G.span_left_projection_flat using 1
    exact Set.ext fun _ ↦ S.mem_small_bias_cone_iff_exists_span
  obtain ⟨y, h⟩ := S.mem_small_bias_cone_iff_exists_span.1 hx
  obtain ⟨δ, hδ, rfl⟩ := G.matrixSupSubspace_mem_lattice h
  refine ⟨by simpa using (IsReductionCompatible.zmodBaseDigit hE (by have := S.seven_le_prime
                                                                     omega) hδ (G.ray_equiv_of_span h)).1 0, ?_⟩
  exact h.mem_left_box_cone_of_span (fixed_over_variable_is_closed_cone E).1 fun _ _ ↦ DigitFiltrationRelations.idempotent_fixes_image hE

theorem partial_digit_weight_add (hγ : IsSupportedDigitWeight p γ) (hγ' : IsSupportedDigitWeight p γ') (hj : j ≤ n) (hE : IsLocallyUniform E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨oppositeFiltration, G⟩ := S.exists_compatible_span_frame hE
  refine G.span_left_eq_of_common_right (.gen (.jetFiber (hγ.add hγ') hj)) ?_
  have e : low (γ + γ') j = low γ j + low γ' j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (weighted_digits_add_smul_pairing (assembled_digit_filtration_comparison hγ j) (assembled_digit_filtration_comparison hγ' j) 1 hE).1]
  exact .box (.gen (.jetFiber hγ hj)) (.gen (.jetFiber hγ' hj))

theorem partial_digit_weight_smul (hγ : IsSupportedDigitWeight p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨oppositeFiltration, G⟩ := S.exists_compatible_span_frame hE
  refine G.span_left_eq_of_common_right (.gen (.jetFiber (hγ.smul c) hj)) ?_
  have e : low (c • γ) j = c • low γ j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (weighted_digits_add_smul_pairing (assembled_digit_filtration_comparison hγ j) (assembled_digit_filtration_comparison hγ j) c hE).2.1]
  exact .smul c (.gen (.jetFiber hγ hj))

omit [W.IsDense] in
private theorem partial_digit_mem_small_bias_cone (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) : Cone (S.small_bias_family n E) (S.G γ n j E) :=
  .gen (Or.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem partial_digit_finset_sum_eq_box {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, IsSupportedDigitWeight p (f i))
    (hj : j ≤ n) (hE : IsLocallyUniform E) : S.G (∑ i ∈ s, f i) n j E = finsetBoxFold s fun i ↦ S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.partial_digit_weight_smul IsSupportedDigitWeight.inducedConstruction 0 hj hE
  | insert a s ha ih =>
    have h := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, S.partial_digit_weight_add (hf a (Finset.mem_insert_self a s)) (IsSupportedDigitWeight.joinVal h) hj hE, ih h,
      finset_box_fold_insert_of_mem_cone (S.small_bias_cone_is_flat hE).1 ha fun i hi ↦ S.partial_digit_mem_small_bias_cone (hf i hi) hj]

theorem full_digit_box_complement_eq_partition (hE : IsLocallyUniform E) : S.G (openDigitIntervalIndicator p) n n E ⊞₂ cellGradeComplement D n E = kernelPartitionFiltration W E := by
  obtain ⟨oppositeFiltration, G⟩ := S.exists_compatible_span_frame hE
  refine G.span_left_eq_of_common_right (.box (.gen (.jetFiber is_supported_digit_weight_open_indicator le_rfl)) (.gen .cellGradeComplement)) ?_
  rw [cellGradeComplement, ← (weighted_digits_add_smul_pairing (assembled_digit_filtration_comparison is_supported_digit_weight_open_indicator n) (fun _ ↦ is_digit_weight_compl_indicator) 1 hE).1,
    WeightedDigitAssembly.weighted_digits_eq_of_eq_on_interval (γ' := fun _ ↦ 1) (fun i hi ↦ by simp [low, hi, digit_indicator_add_compl]) E,
    weighted_digits_one_eq_full hE]
  exact .gen .top

theorem lifted_levels_monotone (hγ : IsSupportedDigitWeight p γ) (hγ' : IsSupportedDigitWeight p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have hd := hγ'.subtractProfiles hγ.1.1
  refine DigitCombination.digit_le_congr_on_uniform (DigitCombination.digit_le_box_right_of_equivariant (S.lifted_filtration_regular hγ (hj.trans hj'))
    (S.lifted_filtration_regular hγ hj').eqv (S.lifted_filtration_regular hd hj').eqv (S.partial_digit_mono_depth hγ hj hj')) (fun _ _ ↦ rfl)
    fun E hE ↦ ?_
  rw [← S.partial_digit_weight_add hγ hd hj' hE, add_tsub_cancel_of_le le]







/-- Jointly uniform residue coordinates give orthogonal small-bias subcones inside a common fixed and replicable flat subcone. -/
theorem exists_flat_cone_orthogonal_digit_parts {σ} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧ (∀ α x, Cone (S.small_bias_family n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (fun ω α ↦ E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.small_bias_family n (E α)) x → Cone (S.small_bias_family n (E α')) x' →
        conePairing x x' = 0 := by
  obtain ⟨hu, hi⟩ := locally_uniform_pi_iff.1 hE
  obtain ⟨ℒ, hCommonFlatSubcone, sub, hN, -⟩ :=
    exists_joint_flat_subcone hi (fun α ↦ (S.small_bias_cone_is_flat (hu α)).1) fun α x hx ↦ (S.small_bias_cone_is_flat (hu α)).2 x hx
  refine ⟨ℒ, hCommonFlatSubcone, fun α x hx ↦ sub α hx, hN, fun α α' x x' e hx hx' ↦ ?_⟩
  have h2 := hE.comp (equal_fiber_sizes_of_surjective_add_hom
    ((Pi.evalAddMonoidHom (fun _ ↦ ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ α'))
    fun y ↦ ⟨Pi.single α y.1 + Pi.single α' y.2, by simp_all⟩)
  have h1 := (S.small_bias_cone_is_flat (hu α)).2 x hx
  have h := DigitCombination.pairing_box_right_of_indep h2.indep_generated_of_disjoint_supports h1.1 h1.2 (fixed_over_variable_is_closed_cone _).1.zero
    ((S.small_bias_cone_is_flat (hu α')).2 x' hx').2
  simp_all

end FiltrationMatrixInput
end Shukta.DigitFiltrationSynthesis
end
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Shukta.PrimeLocalFiltrationGeometry

section PerfectFieldReduction
open Shukta.DigitFiltrations MetricCone
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]


end PerfectFieldReduction

end Shukta.PrimeLocalFiltrationGeometry
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Shukta.PrimeLocalFiltrationGeometry.PartitionEntropy
open DigitFiltrations

section IsLocallyUniform
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]





theorem entropy_le_log_card_of_local [AddCommGroup Γ] {Z : DigitSampleSpace → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [DigitProbabilityLemmas.entropy_eq_finite_coordinate_entropy hI]
  exact SharedLabelAssignment.entropy_le_log_fintype_card _

end IsLocallyUniform










end Shukta.PrimeLocalFiltrationGeometry.PartitionEntropy
end
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.GridBoundaryExtensions
open MetricCone DigitFiltrations
variable {p} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {n} {x y z : PrimePowerFiltration W n}


section Triple
variable (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hz : Eqv z) {A D Z : DigitSampleSpace → ZMod (p ^ n)}
  (h : StabilizerProjection.GridBoundaryIndex A D Z) (integerNodeProjectiveConv : IsLocallyUniform Z)
include hx hy hz h integerNodeProjectiveConv






end Triple


end Shukta.DigitFiltrationSynthesis.GridBoundaryExtensions
open scoped NNReal BigOperators
namespace Shukta.DigitFiltrationSynthesis
open MetricCone DigitFiltrations
variable {p} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} [W.IsDense] (S : FiltrationMatrixInput D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace FiltrationMatrixInput




end FiltrationMatrixInput
end Shukta.DigitFiltrationSynthesis
end
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.FlatWindowPairing
open MetricCone DigitFiltrations PolynomialFiltrations

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

omit [CompleteCAT0Space X] in
/-- A norm-square comparison and the reverse pairing bound force two cone points to coincide. -/
theorem eq_of_norm_sq_le_and_pairing_ge {u w : X} (h : radialNorm u ^ 2 ≤ radialNorm w ^ 2) (h' : radialNorm w ^ 2 ≤ conePairing u w) :
    u = w := dist_le_zero.1 (by nlinarith [dist_sq_eq_norm_sq_sub_pairing u w])




/-- A point within distance δ of a point satisfying the norm-square pairing bound inherits that bound with an explicit quadratic error. -/
theorem pairing_ge_of_dist_le_and_self_le {t u y : X} {δ} (h : radialNorm t ^ 2 ≤ conePairing t u) (tendsto_of_approximation : dist t y ≤ δ) :
    radialNorm y ^ 2 - 3 * radialNorm u * δ - δ ^ 2 ≤ conePairing u y := by
  have hδ := dist_nonneg.trans tendsto_of_approximation
  have hResidualLimitControl : radialNorm t ≤ radialNorm u := by
    nlinarith [abs_le.1 (abs_cone_pairing_le_mul_norm t u), radial_norm_nonneg u]
  have hy : radialNorm y ≤ radialNorm t + δ := by unfold radialNorm
                                                  linarith [dist_triangle y t 0, dist_comm y t]
  rw [cone_pairing_comm] at h
  nlinarith [cone_pairing_sub_le_norm_mul_dist u t y, mul_le_mul_of_nonneg_left tendsto_of_approximation (radial_norm_nonneg u), radial_norm_nonneg y]

omit [CompleteCAT0Space X] in
/-- Approximants with vanishing distance and multiplicative pairing loss give the exact norm-square inequality at their limit. -/
theorem norm_sq_le_pairing_of_approximation {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * radialNorm w' ^ 2 ≤ conePairing u w') :
    radialNorm w ^ 2 ≤ conePairing u w := by
  choose! w' tendsto_of_approximation bound using h
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))
  have lin : Tendsto (fun t : ℝ ↦ C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul C
  have conv := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (small.mono fun t ht ↦ tendsto_of_approximation t ht.1 ht.2) lin
  have ci : Continuous fun x : X ↦ conePairing u x :=
    continuous_cone_pairing.comp (continuous_const.prodMk continuous_id)
  have cn : Continuous fun x : X ↦ radialNorm x := continuous_id.dist continuous_const
  refine le_of_tendsto_of_tendsto ?_ ((ci.tendsto w).comp conv)
    (small.mono fun t ht ↦ bound t ht.1 ht.2)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lin).mul
    ((cn.tendsto w).comp conv |>.pow 2)

end Cone

section FiniteGradedFamilyFiltration
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] [DecidableEq (OnePoint K)] {a b c} (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c)
include hab hac hbc




end FiniteGradedFamilyFiltration

section NodeProfiles
variable {p} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (a b c : M.F)





variable {a b c}


variable {V V' : M.F} (hV : ValuedFiltration.IsOppositeFiltration V V') (hStepMemTarget : ValuedFiltration.IsSplitAlongFiltration V V' a) (hScaledFiltrationFixed : ValuedFiltration.IsSplitAlongFiltration V V' b)
  (hCellwiseCompatibility : ValuedFiltration.IsSplitAlongFiltration V V' c)
include hV hStepMemTarget hScaledFiltrationFixed hCellwiseCompatibility



end NodeProfiles

/-- Projective convolution preserves invariance under the stabilizer of a common input variable. -/
theorem projective_conv_fixed_by_stabilizer {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {Γ} {Z : DigitSampleSpace → Γ}
    {N} {z : OnePoint (PrimeFieldClosure p) → W.M.F} (hz : ∀ v ∈ N, IsFixedOverVariable Z (z v))
    (s) : IsFixedOverVariable Z (projectiveConv p N z s) := fun g hg ↦
  (projective_conv_map_hom p N z s (W.act.hom g) (W.subspace_action_preserves_rank g Unit)).symm.trans
    (projective_conv_congr_nodes p N _ _ s fun v statusFlagWeight ↦ hz v statusFlagWeight g hg)

end Shukta.DigitFiltrationSynthesis.FlatWindowPairing
end
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.FlatWindowPairing
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime]

section WeightOperations
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem digit_weight_pairing_comm γ γ' : digitWeightPairing p γ γ' = digitWeightPairing p γ' γ := by
  grind [digitWeightPairing]

theorem digit_weight_pairing_right_zero γ : digitWeightPairing p γ 0 = 0 := by
  simp [digitWeightPairing]

theorem digit_weight_pairing_finset_sum_right {ι : Type} {s} {f : ι → ℝ → ℝ≥0} (hγ : IsSupportedDigitWeight p γ)
    (hf : ∀ i ∈ s, IsSupportedDigitWeight p (f i)) : digitWeightPairing p γ (∑ i ∈ s, f i) = ∑ i ∈ s, digitWeightPairing p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [digit_weight_pairing_right_zero]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, digit_weight_pairing_add_right hf.1.1 (IsSupportedDigitWeight.joinVal hf.2).1 hγ.1, ih hf.2]

abbrev encodedInput η l := (lo η l).toNNReal • windowIndicator η l

omit [Fact p.Prime] in
theorem half_level_le_window_lower_endpoint (h : FlatLocus p η l) : l / 2 ≤ lo η l := by
  unfold lo
  nlinarith [h.scale_at_least_one, h.width_lt_one_quarter]

/-- A flat window's weight has self-pairing equal to its squared lower endpoint times its logarithmic width. -/
theorem window_weight_self_pairing (h : FlatLocus p η l) :
    digitWeightPairing p (encodedInput η l) (encodedInput η l) = lo η l ^ 2 * windowLogWidth η := by
  have e : ∀ μ, (encodedInput η l μ : ℝ) * encodedInput η l μ = lo η l ^ 2 * (windowIndicator η l μ : ℝ) := fun μ ↦ by
    by_cases hμ : μ ∈ truncateAtLevel η l <;> simp [windowIndicator, hμ, Real.coe_toNNReal _ (le_trans (by linarith [h.scale_at_least_one]) (half_level_le_window_lower_endpoint h)), sq]
  simp only [digitWeightPairing, e, integral_const_mul, h.integrals_window_indicator_moments.1]

theorem window_pairing_zero_of_endpoint_le {l'} (h : windowUpperEndpoint η l ≤ lo η l') : digitWeightPairing p (encodedInput η l) (encodedInput η l') = 0 := by
  have e : ∀ μ, (encodedInput η l μ : ℝ) * encodedInput η l' μ = 0 := fun μ ↦ by
    by_cases hμ : μ ∈ truncateAtLevel η l
    · have : μ ∉ truncateAtLevel η l' := fun h' ↦ lt_irrefl μ ((hμ.2.trans_le h).trans h'.1)
      simp [windowIndicator, this]
    · simp [windowIndicator, hμ]
  unfold digitWeightPairing
  rw [integral_congr_ae (.of_forall e), integral_zero]

/-- The self-pairing of a sum of disjoint digit window weights equals the sum of their self-pairings. -/
theorem disjoint_window_sum_self_pairing {Λ} (h : WeightedDigitAssembly.HasDisjointFlatWindows p η Λ) (hI : ∀ l ∈ Λ, truncateAtLevel η l ⊆ openDigitInterval p) :
    digitWeightPairing p (∑ l ∈ Λ, encodedInput η l) (∑ l ∈ Λ, encodedInput η l) =
      ∑ l ∈ Λ, digitWeightPairing p (encodedInput η l) (encodedInput η l) := by
  have pf : ∀ l ∈ Λ, IsSupportedDigitWeight p (encodedInput η l) := fun l hl ↦ (is_supported_digit_weight_window (hI l hl)).smul _
  rw [digit_weight_pairing_finset_sum_right (IsSupportedDigitWeight.joinVal pf) pf]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [digit_weight_pairing_comm, digit_weight_pairing_finset_sum_right (pf l hl) pf]
  refine Finset.sum_eq_single l (fun l' hl' ne ↦ ?_) (absurd hl)
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [digit_weight_pairing_comm]
    exact window_pairing_zero_of_endpoint_le (h.disjoint_base_supports l' hl' l hl lt)
  · exact window_pairing_zero_of_endpoint_le (h.disjoint_base_supports l hl l' hl' lt)

theorem window_weight_le_set_weight {U} (h : truncateAtLevel η l ⊆ U) : encodedInput η l ≤ restrictedIdentityWeight U := by
  intro μ
  by_cases hμ : μ ∈ truncateAtLevel η l
  · simp [windowIndicator, restrictedIdentityWeight, hμ, h hμ]
    exact Real.toNNReal_le_toNNReal hμ.1.le
  · simp [windowIndicator, hμ]

/-- The square root error and the squared window error both admit explicit bounds in terms of the window weight's self-pairing. -/
theorem flat_window_errors_le_self_pairing (h : FlatLocus p η l) {t} (ht : 0 < t) (hAlmostEverywhereCondition : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * windowLogWidth η) ≤ 4 * t * digitWeightPairing p (encodedInput η l) (encodedInput η l) ∧
      2 * (η * l) ^ 2 * windowLogWidth η ≤ 8 * t * digitWeightPairing p (encodedInput η l) (encodedInput η l) := by
  rw [window_weight_self_pairing h]
  have width_pos := h.width_pos
  have width_lt_one_quarter := h.width_lt_one_quarter
  have scaled_q_le_row_capacity := h.scale_at_least_one
  have hw : 2 * η / 3 ≤ windowLogWidth η := by
    have := Real.one_sub_inv_le_log_of_pos
      (div_pos (by linarith) (by linarith) : 0 < (1 + η / 2) / (1 - η / 4))
    have key : (1 - η / 4) / (1 + η / 2) ≤ 1 - 2 * η / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [inv_div] at this
    unfold windowLogWidth
    linarith
  have hL : 15 / 16 * l ≤ lo η l := by unfold lo
                                       nlinarith
  set L := lo η l
  have hl : l ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  have hWindowWidthSqLe := mul_le_mul_of_nonneg_right hη width_pos.le
  have weightOffset : 0 ≤ windowLogWidth η := by linarith
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, ?_⟩
  · calc _ = η * η * l ^ 2 * (2 * windowLogWidth η) := by ring
      _ ≤ t ^ 2 * (3 / 2 * windowLogWidth η) * (2 * L ^ 2) * (2 * windowLogWidth η) := by bound
      _ ≤ _ := by
        nlinarith [mul_nonneg (by positivity :      0 ≤ t ^ 2 * L ^ 2 * windowLogWidth η ^ 2)
          (by nlinarith : 0 ≤ 16 * L ^ 2 - 6)]
  · have := mul_le_mul hl (by nlinarith : η * η ≤ t / 4) (by positivity) (by positivity)
    nlinarith
end WeightOperations

variable {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} [W.IsDense] (S : FiltrationMatrixInput D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}


theorem exists_measure_of_antitone_slices {A B : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement A B)) :
    ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧
    (∀ {γ j}, IsSupportedDigitWeight p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, IsSupportedDigitWeight p γ → IsSupportedDigitWeight p γ' → j ≤ n → j' ≤ n →
      conePairing (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : IsLocallyUniform fun ω α ↦ ![A, B] α ω := by
    convert hE.comp (equal_fiber_sizes_of_equiv (finTwoArrowEquiv _).symm) using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, mul_eq_zero_of_ne⟩ := S.exists_flat_cone_orthogonal_digit_parts two
  exact ⟨ℒ, flat, fun hγ hj ↦ ⟨mem 0 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)),
    mem 1 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩))⟩, fun hγ hγ' hj hj' ↦
    mul_eq_zero_of_ne 0 1 _ _ (by decide) (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)) (.gen (.inl ⟨_, _, hγ', hj', rfl⟩))⟩



variable {m} {X Y : DigitSampleSpace → ZMod (p ^ (m + 1))}


variable (hE : IsLocallyUniform (commonRefinement X Y))
include hE















end Shukta.DigitFiltrationSynthesis.FlatWindowPairing
end
end
end
@[expose] public section

noncomputable section
open Polynomial
namespace ShuktaAnalysis
open Shukta PolynomialFiltrations PolynomialFamilyGeneration

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem mem_coordinate_box_iff {J} [Fintype J] {A : J → M.Sub Unit} {y : J → M.W} :
    y ∈ (coordinateProduct A).1 ↔ ∀ j, (fun _ : Unit ↦ y j) ∈ (A j).1 := by
  classical
  unfold PolynomialFiltrations.coordinateProduct
  rw [GradedMatrixCalculus.mem_iInf_subspace_iff]
  refine forall_congr' fun j ↦ ?_
  have h : generated_subspace_action M.W (fun (_ : Unit) (i : J) ↦ if i = j then (1 : K) else 0) y = fun _ : Unit ↦ y j := by
    funext u
    show ∑ i, (if i = j then (1 : K) else 0) • y i = y j
    simp
  show generated_subspace_action M.W _ y ∈ (A j).1 ↔ _
  rw [h]

open Fin in
theorem coordinate_box_pullback_mul_X (U : ℕ → M.Sub Unit) e :
    (coordinateProductFamily U (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix (1 : K) 0 e) = coordinateProductFamily (fun j ↦ U (j + 1)) e := by
  have hX : linearPolynomialMulMatrix (1 : K) 0 e = polynomialMulMatrix (X ^ 1 : K[X]) e (e + 1) := by
    rw [linear_mul_matrix_eq_polynomial_mul]; simp
  ext x
  show generated_subspace_action M.W (linearPolynomialMulMatrix (1 : K) 0 e) x ∈ (coordinateProductFamily U (e + 1)).1 ↔ x ∈ (coordinateProductFamily (fun j ↦ U (j + 1)) e).1
  rw [hX, matrix_action_X_pow_one_eq_cons]
  simp only [coordinateProductFamily]
  rw [mem_coordinate_box_iff, mem_coordinate_box_iff, forall_fin_succ]
  simp only [cons_zero, cons_succ, val_zero, val_succ]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    exact (U 0).1.zero_mem

open SubspaceSystem in
theorem twisted_frame_pullback_node_linear {g} (hg : g.det ≠ 0) (U : ℕ → M.Sub Unit) e :
    (chartTransformedFamily g U (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix (g 0 0) (g 0 1) e) = chartTransformedFamily g (fun j ↦ U (j + 1)) e := by
  have hF := fun n ↦ (homogeneous_substitution_det_ne_zero hg n).isUnit
  have key : linearPolynomialMulMatrix (g 0 0) (g 0 1) e * homogeneousSubstitutionMatrix g e = homogeneousSubstitutionMatrix g (e + 1) * linearPolynomialMulMatrix (1 : K) 0 e := by
    rw [linear_mul_matrix_mul_substitution hg]
    have h1 : (g 0 0 * g 1 1 - g 0 1 * g 1 0) / g.det = 1 := by
      rw [← Matrix.det_fin_two]; exact div_self hg
    have h2 : (g 0 0 * g 0 1 - g 0 1 * g 0 0) / g.det = 0 := by
      rw [mul_comm (g 0 0) (g 0 1), sub_self, zero_div]
    rw [h1, h2]
  have hDerivedComparison : (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * linearPolynomialMulMatrix (g 0 0) (g 0 1) e = linearPolynomialMulMatrix (1 : K) 0 e * (homogeneousSubstitutionMatrix g e)⁻¹ := by
    calc (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * linearPolynomialMulMatrix (g 0 0) (g 0 1) e
        = (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * (linearPolynomialMulMatrix (g 0 0) (g 0 1) e * homogeneousSubstitutionMatrix g e) * (homogeneousSubstitutionMatrix g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = linearPolynomialMulMatrix (1 : K) 0 e * (homogeneousSubstitutionMatrix g e)⁻¹ := by
          rw [key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + 1)), Matrix.one_mul]
  simp only [chartTransformedFamily]
  rw [Sub.subspace_map_eq_pullback_inverse (Matrix.mul_nonsing_inv _ (hF (e + 1))) (Matrix.nonsing_inv_mul _ (hF (e + 1))),
    Sub.subspace_map_eq_pullback_inverse (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    Sub.subspace_pullback_pullback_eq_mul, hDerivedComparison, ← Sub.subspace_pullback_pullback_eq_mul, coordinate_box_pullback_mul_X]

/-- Pulling a twisted frame back along a power of its own node factor shifts the defining coordinate subspaces by the exponent. -/
theorem twisted_frame_pullback_node_pow {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∀ (m : ℕ) (U : ℕ → M.Sub Unit) (e e'' : ℕ), e'' = e + m →
      (chartTransformedFamily g U e'').pullbackTensorValuation (polynomialMulMatrix (rowLinearPolynomial g 0 ^ m) e e'') = chartTransformedFamily g (fun j ↦ U (j + m)) e := by
  intro m
  induction m with
  | zero =>
    intro U e e'' h
    subst h
    rw [pow_zero]
    rw [GradedMatrixCalculus.polynomial_mul_one_square, SubspaceSystem.Sub.subspace_pullback_one]
    rfl
  | succ m ih =>
    intro U e e'' h
    subst h
    have hp : (rowLinearPolynomial g 0 ^ m).natDegree + e ≤ e + m := by
      have := HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le g 0 m; omega
    rw [pow_succ', ← GradedMatrixCalculus.polynomial_mul_matrix_mul (rowLinearPolynomial g 0) hp (e + (m + 1)), ← SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul]
    have hl : polynomialMulMatrix (rowLinearPolynomial g 0) (e + m) (e + (m + 1)) = linearPolynomialMulMatrix (g 0 0) (g 0 1) (e + m) :=
      (linear_mul_matrix_eq_polynomial_mul _ _ _).symm
    rw [hl]
    erw [twisted_frame_pullback_node_linear hg U (e + m)]
    rw [ih (fun j ↦ U (j + 1)) e (e + m) rfl]
    congr 1

/-- Pulling a larger twisted frame back along a power of a transverse node factor recovers the smaller frame. -/
theorem twisted_frame_pullback_other_pow {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (h : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 ≠ 0) :
    ∀ (m e e'' : ℕ), e'' = e + m → (chartTransformedFamily g U e'').pullbackTensorValuation (polynomialMulMatrix (rowLinearPolynomial g' 0 ^ m) e e'') = chartTransformedFamily g U e := by
  intro m
  induction m with
  | zero =>
    intro e e'' h
    subst h
    rw [pow_zero]
    rw [GradedMatrixCalculus.polynomial_mul_one_square, SubspaceSystem.Sub.subspace_pullback_one]
  | succ m ih =>
    intro e e'' h
    subst h
    have hp : (rowLinearPolynomial g' 0 ^ m).natDegree + e ≤ e + m := by
      have := HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le g' 0 m; omega
    rw [pow_succ', ← GradedMatrixCalculus.polynomial_mul_matrix_mul (rowLinearPolynomial g' 0) hp (e + (m + 1)), ← SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul]
    have hl : polynomialMulMatrix (rowLinearPolynomial g' 0) (e + m) (e + (m + 1)) = linearPolynomialMulMatrix (g' 0 0) (g' 0 1) (e + m) :=
      (linear_mul_matrix_eq_polynomial_mul _ _ _).symm
    rw [hl]
    erw [chart_family_linear_comap_eq hg hU h (e + m)]
    exact ih e (e + m) rfl

/-- A product of powers of factors transverse to the node pulls back the larger twisted frame to the original one. -/
theorem twisted_frame_pullback_other_prod_pow {k} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (constantSetExponent : Fin k → Matrix (Fin 2) (Fin 2) K) (s : Fin k → ℕ) S
    (hS : ∀ w ∈ S, g 0 0 * constantSetExponent w 0 1 - g 0 1 * constantSetExponent w 0 0 ≠ 0) :
    ∀ (e e'' : ℕ), e'' = e + ∑ w ∈ S, s w →
      (chartTransformedFamily g U e'').pullbackTensorValuation (polynomialMulMatrix (∏ w ∈ S, rowLinearPolynomial (constantSetExponent w) 0 ^ s w) e e'') = chartTransformedFamily g U e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e e'' h
    simp only [Finset.sum_empty, add_zero] at h
    subst h
    rw [Finset.prod_empty, GradedMatrixCalculus.polynomial_mul_one_square, SubspaceSystem.Sub.subspace_pullback_one]
  | @insert a S ha ih =>
    intro e e'' h
    rw [Finset.sum_insert ha] at h
    rw [Finset.prod_insert ha]
    have hp : (∏ w ∈ S, rowLinearPolynomial (constantSetExponent w) 0 ^ s w).natDegree + e ≤ e + ∑ w ∈ S, s w := by
      have h1 := natDegree_prod_le S (fun w ↦ rowLinearPolynomial (constantSetExponent w) 0 ^ s w)
      have h2 : ∑ w ∈ S, (rowLinearPolynomial (constantSetExponent w) 0 ^ s w).natDegree ≤ ∑ w ∈ S, s w :=
        Finset.sum_le_sum fun w _ ↦ HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le _ 0 _
      omega
    rw [← GradedMatrixCalculus.polynomial_mul_matrix_mul _ hp e'', ← SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul,
      twisted_frame_pullback_other_pow hg hU (hS a (Finset.mem_insert_self a S)) (s a) (e + ∑ w ∈ S, s w) e''
        (by omega)]
    exact ih (fun w hw ↦ hS w (Finset.mem_insert_of_mem hw)) e _ rfl

end ShuktaAnalysis
end
end
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

/-- Specifies the digit interval as the open interval from one to p and characterizes the admissible digit window by explicit inequalities. -/
def HasExplicitDigitIntervalCriteria : Prop :=
  (∀ p : ℕ, Shukta.DigitFiltrationSynthesis.openDigitInterval p = Set.Ioo 1 (p : ℝ)) ∧
    ∀ (p : ℕ) (η l : ℝ), Shukta.DigitFiltrations.FlatLocus p η l ↔
      7 ≤ p ∧ 0 < η ∧ η < 1 / 4 ∧ 1 ≤ Shukta.DigitFiltrations.lo η l ∧ Shukta.DigitFiltrations.windowUpperEndpoint η l ≤ p


/-- Asserts that localization commutes with joins of any two generating filtration steps at each prime. -/
def HasExactLocalStepJoins (A : ArithmeticShukta) : Prop :=
  ∀ (ℓ : Nat.Primes), ∀ U ∈ A.generatingFiltrationSteps, ∀ U' ∈ A.generatingFiltrationSteps, A.localSubspaceOrderHom ℓ (U ⊔ U') = A.localSubspaceOrderHom ℓ U ⊔ A.localSubspaceOrderHom ℓ U'

/-- Restricts a nonnegative profile to the designated digit interval of the prime. -/
def restrictToDigitInterval (p : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (Shukta.DigitFiltrationSynthesis.openDigitInterval p).indicator γ

/-- Asserts that a profile is measurable, uniformly bounded, pointwise decreasing in its level, and zero from level n onward. -/
def IsBoundedDecreasingDigitProfile (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, Measurable (a m)) ∧ (∃ B : ℝ≥0, ∀ m μ, a m μ ≤ B) ∧ (∀ m μ, a (m + 1) μ ≤ a m μ) ∧
    ∀ m, n ≤ m → a m = 0

/-- Uses the indicator of a real set for the first j levels of a profile and gives zero at later levels. -/
def initialIndicatorProfile (j : ℕ) (I : Set ℝ) : ℕ → ℝ → ℝ≥0 := fun m => if m < j then I.indicator 1 else 0

/-- Combines digit filtrations formed from successive differences of a profile over the first n levels. -/
def assemblePrimePowerDigitFiltration {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (E : DigitSampleSpace → ZMod (p ^ n)) : W.M.F :=
  finsetBoxFold (Finset.range n) fun m => S.G (restrictToDigitInterval p (a m - a (m + 1))) n (m + 1) E






/-- Places a real profile at level zero and sets all subsequent levels to zero. -/
def singleLevelDigitProfile (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m => if m = 0 then γ else 0

structure PrimeWeightDistribution where
  S : Finset Nat.Primes
  w : Nat.Primes → ℝ
  Λ : ℝ
  prime_weight_normalizer_pos : 0 < Λ
  seven_le_supported_prime : ∀ P ∈ S, 7 ≤ (P : ℕ)
  nonneg : ∀ P, 0 ≤ w P
  supp : ∀ P ∉ S, w P = 0
  prime_weights_sum_one : ∑ P ∈ S, w P = 1
  prime_weight_le_log_ratio : ∀ P ∈ S, w P ≤ Real.log P / Λ

namespace PrimeWeightDistribution

/-- Asserts that every prime in the support lies between the stated inclusive real bounds. -/
def HasPrimeSupportInClosedInterval (ω : PrimeWeightDistribution) (lo hi : ℝ) : Prop := ∀ P ∈ ω.S, lo ≤ (P : ℝ) ∧ (P : ℝ) ≤ hi

/-- Asserts that the support lies in the multiplicative short interval from just above Y through Y times one plus zeta. -/
def HasShortIntervalPrimeSupport (ω : PrimeWeightDistribution) (Y : ℕ) (ζ : ℝ) : Prop := ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + ζ)

open Classical in
/-- Asserts that primes failing a predicate carry at most the given mass in the prime weight distribution. -/
def HasSmallExceptionalPrimeWeight (ω : PrimeWeightDistribution) (ε : ℝ) (Q : Nat.Primes → Prop) : Prop := ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε

end PrimeWeightDistribution

structure ShuktaAnalyticData where
  A : ArithmeticShukta
  d : ShuktaDegree A
  degree_bounds_at_two_thousand : d.HasUniformShuktaDegreeBounds 2000
  exact : HasExactLocalStepJoins A
  explicit_digit_interval_criteria : HasExplicitDigitIntervalCriteria
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, SingleDigitFiltrationSystem (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput (digits P)

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)

/-- Constructs the special-fiber filtration from a digit profile and prime-power digits at primes at least seven, with zero elsewhere. -/
def specialFiberDigitFiltration (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  if h : 7 ≤ (P : ℕ) then (w.core P).levelSliceRel (assemblePrimePowerDigitFiltration (w.sys P h) n a E) else 0

/-- Constructs the special-fiber filtration from one residue digit pattern and a profile restricted to the digit interval. -/
def specialFiberSingleDigitFiltration (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : DigitSampleSpace → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).levelSliceRel ((w.digits P).specialFiberSingleDigitFiltration (restrictToDigitInterval P γ) e)




end ShuktaAnalyticData


/-- Bundles arithmetic Shukta existence with exact local joins, degree existence, uniform degree estimates, and explicit digit interval criteria. -/
structure ShuktaAnalysisPrerequisites : Prop where
  arith : ∃ A : ArithmeticShukta, HasExactLocalStepJoins A
  degree : ∀ A : ArithmeticShukta, Nonempty (ShuktaDegree A)
  degree_bounds_at_two_thousand : ∀ (A : ArithmeticShukta) (d : ShuktaDegree A), d.HasUniformShuktaDegreeBounds 2000
  explicit_digit_interval_criteria : HasExplicitDigitIntervalCriteria

namespace UniformDegreeEstimates
open Shukta.ArithmeticShukta

theorem discretized_degree_constant_le_2000 : (3 + 4 * √standardGaussianFourthMoment) * Real.pi ≤ 2000 := by
  have : standardGaussianFourthMoment = 3 := by
    show ∫ z, z ^ (2 * 2) ∂ProbabilityTheory.gaussianReal 0 1 = 3
    rw [standard_gaussian_even_moment]
    simp
  have hs : √(3 : ℝ) ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [this]
  nlinarith [Real.pi_le_four, Real.pi_pos]

variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k : ℕ} (E : IntegralNodeFamily A k) {p : ℤ × ℤ}

theorem deg_unit_top_eq_zero : d.deg (⊤ : A.M.Sub Unit) = 0 := by
  simpa [d.adjusted_subspace_degree_trivial] using d.adjusted_subspace_degree_top (PrimeLocalPointFamily.triv A) (ι := Unit)

theorem deg_unit_bot_eq_zero : d.deg (⊥ : A.M.Sub Unit) = 0 := by
  simpa [d.adjusted_subspace_degree_trivial] using d.adjusted_subspace_degree_bot (PrimeLocalPointFamily.triv A) (ι := Unit)

theorem step_discretize_then_clip (y : A.M.F) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) (b : ℝ) :
    ((y.discretizeLevels δ θ h).truncateRange a).step b =
      if b ≤ -(a : ℝ) then ⊤ else if b ≤ a then y.step (θ + δ * ⌈(b - θ) / δ⌉) else ⊥ := rfl

theorem abs_grid_rounding_error_le {δ : ℝ} (θ b : ℝ) (h : 0 < δ) : |θ + δ * ⌈(b - θ) / δ⌉ - b| ≤ δ := by
  have ht : δ * ((b - θ) / δ) = b - θ := by field_simp
  have h1 := mul_le_mul_of_nonneg_left (Int.le_ceil ((b - θ) / δ)) h.le
  have h2 := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one ((b - θ) / δ)).le h.le
  grind

open Classical in
theorem discretized_realization_is_fg {x : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) :
    A.IsFinitelyGeneratedFiltration (((A.F x).discretizeLevels δ θ h).truncateRange a) := by
  constructor
  · apply Set.Finite.subset (insert ⊤ (insert ⊥ ((Finset.Icc ⌈(-(a : ℝ) - θ) / δ⌉ ⌈((a : ℝ) - θ) / δ⌉).image
      fun n : ℤ => (A.F x).step (θ + δ * n))) : Finset (A.M.Sub Unit)).finite_toSet
    rintro _ ⟨b, rfl⟩
    rw [step_discretize_then_clip]
    split_ifs with h1 h2
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr
        ⟨Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) h.le), Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) h.le)⟩)))
    simp
  · intro b
    rw [step_discretize_then_clip]
    split_ifs <;> apply isGeneratedSubspace_of_mem_gen
    exacts [top_mem_generating_filtration_steps A, ⟨x, _, hx, rfl⟩, bot_mem_generating_filtration_steps A]

theorem neg_deg_grid_step_le_cauchy {x : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0)
    (b : ℝ) : -d.deg ((((A.F x).discretizeLevels δ θ h).truncateRange a).step b) ≤
      (3 + 4 * √standardGaussianFourthMoment) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
  have hK : 0 ≤ (3 + 4 * √standardGaussianFourthMoment) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
  rw [step_discretize_then_clip]
  split_ifs
  · rw [deg_unit_top_eq_zero]
    linarith
  · have hst := d.step _ ⟨x, θ + δ * ⌈(b - θ) / δ⌉, hx, rfl⟩
    rw [A.toFilteredSubspaceSystem.realization_step_rank_eq_gaussian hx] at hst
    have hσ : 0 ≤ x.norm := by simp_all [IndexedPartitionFiltration.norm]
    linarith [gaussian_entropy_le_cauchy_envelope hσ h (abs_grid_rounding_error_le θ b h)]
  · rw [deg_unit_bot_eq_zero]
    linarith

theorem has_discretized_degree_bound : d.HasDiscretizedRealizationDegreeBound 2000 := by
  intro x δ θ h a hx
  have hfin := discretized_realization_is_fg (A := A) hx θ h a
  have hσ : 0 ≤ x.norm := by simp_all [IndexedPartitionFiltration.norm]
  have hs : 0 < x.norm + δ := by linarith
  refine ⟨hfin, ?_⟩
  have key : d.D (((A.F x).discretizeLevels δ θ h).truncateRange a) ≤ (3 + 4 * √standardGaussianFourthMoment) * ((x.norm + δ) * Real.pi) := by
    rw [ShuktaDegree.D, ← integral_neg, ← integral_scaled_cauchy_kernel hs, ← integral_const_mul]
    exact integral_mono (d.integrable_degree_of_generated_filtration hfin).neg ((integrable_scaled_cauchy_kernel hs).const_mul _)
      fun b => neg_deg_grid_step_le_cauchy d hx θ h a b
  rw [(A.toFilteredSubspaceSystem.realization_mean_zero_and_norm hx).2]
  nlinarith [mul_le_mul_of_nonneg_right discretized_degree_constant_le_2000 hs.le]

/-- The grid box defect lower bound holds with any constant at least 96. -/
theorem has_grid_box_defect_lower_bound {C : ℝ} (hC : 96 ≤ C) : d.HasGridBoxDefectLowerBound C := by
  intro y z δ R hδ hR hy' hz' hy hz
  have hm := d.grid_box_integral_lower_bound hδ hR hy' hz' hy hz d.deg (deg_unit_bot_eq_zero d) (deg_unit_top_eq_zero d)
    (fun ℓ => Real.log ℓ) 1 (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.relTendsto_sup_left hS hS'
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]
                                                  linarith))
  unfold ShuktaDegree.boxDegreeDefect ShuktaDegree.D
  nlinarith


theorem node_degree_estimate_of_uniform_bound (hR : 1 ≤ E.totalWindowRadius) {e : ℕ} (he : e ≤ 2 * E.totalWindowRadius + 1)
    (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localMatrixDefectReal P (IntegralNodeDegreeEstimates.nodeGraphMatrix E e) (IntegralNodeDegreeEstimates.sourceDirectSum E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + 90 * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) := by
  have h := IntegralNodeDegreeEstimates.node_degree_ge_with_local_defects E d hR he s
  have h0 := d.nonpos _ (ArithmeticShukta.node_subspace_is_generated E.toDivisorFiltrationData E.fin e)
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- The adelic node matrix defect estimate holds with any constant at least 90. -/
theorem has_node_matrix_defect_bound : d.HasNodeDegreeAndReductionBounds 90 := by
  intro k E e he hR
  refine ⟨?_, _, fun P => ENNReal.toReal_nonneg, node_degree_estimate_of_uniform_bound d E hR he, fun P E' h => IntegralNodeDegreeEstimates.node_reduction_rank_gain_le_defect E d h e⟩
  have h := IntegralNodeDegreeEstimates.node_degree_ge_with_local_defects E d hR he ∅
  simp_all

/-- The weighted node reduction error estimates hold for every constant at least 90. -/
theorem has_weighted_node_reduction_errors : d.HasWeightedNodeReductionErrors 2000 := by
  intro k E
  refine ⟨IntegralNodeDegreeEstimates.squaredNormExcess E, IntegralNodeDegreeEstimates.squared_norm_excess_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => IntegralNodeDegreeEstimates.reduced_output_norm_sq_eq_add_rank_gain E h hp hp', fun p hp => IntegralNodeDegreeEstimates.reduced_output_dist_sq_le_rank_gain E h hp⟩⟩
  have hm : 0 ≤ (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) :=
    mul_nonneg (by positivity) (by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.totalWindowRadius))
  calc ∑ P ∈ s, IntegralNodeDegreeEstimates.squaredNormExcess E P * Real.log P
      ≤ ∑ P ∈ s, ∑ j ∈ Finset.range (2 * E.totalWindowRadius),
          A.localMatrixDefectReal P (IntegralNodeDegreeEstimates.nodeGraphMatrix E (j + 1)) (IntegralNodeDegreeEstimates.sourceDirectSum E (j + 1)) * Real.log P :=
        Finset.sum_le_sum fun P _ => by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (IntegralNodeDegreeEstimates.norm_excess_sq_le_twice_add E d P) (Real.log_natCast_nonneg _)
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j hj => have := Finset.mem_range.mp hj; node_degree_estimate_of_uniform_bound d E (by omega) (by omega) s
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        nlinarith

theorem log_two_mul_nat_nonneg (n : ℕ) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

/-- The node telescoping degree estimate holds for every constant at least 200. -/
theorem has_node_telescoping_degree_bound : d.HasNodeTelescopingDegreeBound 200 := by
  intro k E p ν 𝔓 hc hp hd hν
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := NodeDegreeTelescoping.comparison_bound_of_compatibility d E ν hc hp hd hν (fun _ => 0)
      (fun j hj => NodeDegreeTelescoping.node_eval_defect_le_height_term d E hc hp hj)
    aesop
  · have h := NodeDegreeTelescoping.comparison_bound_of_compatibility d E ν hc hp hd hν _
      (fun j hj => NodeDegreeTelescoping.node_eval_defect_le_with_row_term d E hp hv₀ hlt hj)
    rw [NodeDegreeTelescoping.sum_row_defect_eq_filtration_defect d (NodeDegreeTelescoping.convolution_fiber_has_integral_cutoff E hp) (E.z v₀) (E.R v₀) (p.2 / p.1)] at h
    unfold primeValuationLogSum
    nlinarith

theorem log_double_product_le_twice {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) :
    Real.log (2 * H * (2 * m)) ≤ 2 * Real.log (2 * H * m) := by
  have h2 : 2 ≤ 2 * H * m := by nlinarith
  have := Real.log_le_log (by positivity) (show 2 * H * (2 * m) ≤ (2 * H * m) ^ 2 by nlinarith)
  simp_all

/-- The terminal section degree is bounded below by the sum of negative adjusted node filtration degrees minus an explicit logarithmic error. -/
theorem terminal_node_degree_ge_sum (ν : PrimeLocalPointFamily A) :
    ∑ v, -d.localPointAdjustedFiltrationDegree ν (E.z v) - 360 * E.totalWindowRadius ^ 2 * (2 * Real.log (2 * E.H * E.totalWindowRadius)) ≤
      d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) := by
  have h := IntegralNodeDegreeEstimates.adjusted_node_degree_ge_filtration_sum E d ν le_rfl
  rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | hR
  · simp_all
  · have hl := log_double_product_le_twice (by exact_mod_cast IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E hR : (1 : ℝ) ≤ E.H)
      (by simpa : (1 : ℝ) ≤ E.totalWindowRadius)
    push_cast at h
    nlinarith

/-- The node degree bound holds for every constant at least 920. -/
theorem has_node_degree_bound : d.HasNodeDegreeBound 2000 := by
  intro k E p hc hp
  have hpe := (has_node_telescoping_degree_bound d E p (PrimeLocalPointFamily.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)).1
  have hg := terminal_node_degree_ge_sum d E (PrimeLocalPointFamily.triv A)
  simp only [primeValuationLogSum, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero, d.adjusted_filtration_degree_trivial, Finset.sum_neg_distrib] at hpe hg
  have hn : 0 ≤ ht p * radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 := mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)
  rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | hR
  · simp [h0] at hpe hg ⊢
    nlinarith
  · have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E hR
    have hl : Real.log (2 * E.totalWindowRadius) ≤ Real.log (2 * E.H * E.totalWindowRadius) := by bound
    have hPositiveLimitOrScale : 0 ≤ Real.log (2 * E.H  * E.totalWindowRadius) := by bound
    nlinarith

theorem abs_two_term_dot_le {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  calc |a * b + c * e| ≤ |a| * |b| + |c| * |e| := by rw [← abs_mul, ← abs_mul]
                                                     grind
    _ ≤ 2 * H * N := by nlinarith [abs_nonneg a, abs_nonneg e]


theorem log_abs_node_eval_le_height_add (hc : IsCoprime p.1 p.2) (hp : E.IsOffDivisor (intPairToRatPair p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hu : |E.u v p| ≤ 2 * (E.H : ℤ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) :=
    abs_two_term_dot_le (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 0) (by simp)
      (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 1) (by simp)
  have hu' : |(E.u v p : ℝ)| ≤ 2 * (E.H : ℝ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hu
  have hpos : 0 < |(E.u v p : ℝ)| := abs_pos.mpr (by exact_mod_cast NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v)
  have hN : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) := by exact_mod_cast NodeDegreeTelescoping.one_le_max_natAbs_of_coprime hc
  have hH : (0 : ℝ) < E.H := by nlinarith
  exact (Real.log_le_log hpos hu').trans_eq ((Real.log_mul (by positivity) (by positivity)).trans (add_comm _ _))

theorem exists_common_divisor_bound_of_nodes (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := by
  intro v w hvw
  have h0 := fun h0 => by
    apply E.pairwise_distinct_directions hvw
    rw [E.cast v, E.cast w]
    simp only [Matrix.map_apply]
    exact_mod_cast sub_eq_zero.mp h0
  refine ⟨_, h0, ?_, fun m h h' => NodeDegreeTelescoping.dvd_node_cross_det_of_dvd_evals hc h h'⟩
  have hD' : |((E.integralNodeMatrices v 0 0 * E.integralNodeMatrices w 0 1 - E.integralNodeMatrices v 0 1 * E.integralNodeMatrices w 0 0 : ℤ) : ℝ)| ≤ 2 * (E.H : ℝ) * E.H := by
    exact_mod_cast (by
    simpa [sub_eq_add_neg] using abs_two_term_dot_le (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 0) (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E w 0 1)
      ((abs_neg _).trans_le (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 1)) (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E w 0 0))
  calc _ ≤ Real.log ((2 * (E.H : ℝ)) ^ 2) := Real.log_le_log (abs_pos.mpr (by positivity)) (by nlinarith)
    _ = 2 * Real.log (2 * E.H) := by simp

/-- Node evaluations admit disjoint sets of prime divisors with controlled losses in logarithmic mass and filtration pairing. -/
theorem exists_disjoint_node_prime_sets (hc : IsCoprime p.1 p.2) (hp : E.IsOffDivisor (intPairToRatPair p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ primeValuationLogSum (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) y z ≤
        A.valuationFiltrationPairingSum (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radialNorm z.centerBySlopeMoment * radialNorm y.centerBySlopeMoment) := by
  obtain ⟨𝔓, 𝔔, hd, h⟩ := NodeDegreeTelescoping.exists_transport_subgradient (u := fun v => E.u v p)
    (fun v => NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v) (mul_nonneg (by norm_num) (log_two_mul_nat_nonneg E.H))
    (exists_common_divisor_bound_of_nodes E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, hiff, hQ⟩ := h v
  have hs := fun ℓ hl => Finset.mem_union.mpr ((hiff ℓ).mp hl)
  refine ⟨fun ℓ hl => (hiff ℓ).mpr (Or.inl hl), ?_, fun y z => ?_⟩
  · have := NodeDegreeTelescoping.sum_prime_val_log_eq_log_abs hs
    rw [Finset.sum_union hPQ] at this
    unfold primeValuationLogSum
    linarith
  · rw [ArithmeticShukta.valuation_pairing_eq_sum_of_prime_cover (NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v) y z _ hs, Finset.sum_union hPQ]
    have hQ' := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs (A.primeValuationFiltrationPairing ℓ (E.u v p) y z)).trans
      (NodeDegreeTelescoping.abs_prime_pairing_le_norm_mul ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hQ'
    have hnn : 0 ≤ radialNorm z.centerBySlopeMoment * radialNorm y.centerBySlopeMoment := mul_nonneg dist_nonneg dist_nonneg
    nlinarith

theorem total_node_radius_eq_card_mul {R : ℕ} (hR : ∀ v, E.R v = R) : E.totalWindowRadius = k * R := by
  simp_all [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius]

theorem centered_node_norm_le_weighted_sum (hp : E.IsOffDivisor (intPairToRatPair p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 - E.totalWindowRadius ^ 2) +
      (E.totalWindowRadius + (E.evaluationFiber (intPairToRatPair p)).slopeMoment) * ∑ v, (E.R v - (E.z v).slopeMoment) * ln v := by
  have hTotalRadiusCastEqSum : (E.totalWindowRadius : ℝ) = ∑ v, (E.R v : ℝ) := by simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius]
  have ha : ∀ v, 0 ≤ (E.R v : ℝ) - (E.z v).slopeMoment ∧ (E.R v : ℝ) - (E.z v).slopeMoment ≤ 2 * R := fun v => by
    have := abs_le.mp (NodeDegreeTelescoping.abs_mean_le_of_integral_cutoff (E.int v))
    grind
  have hb := abs_le.mp (NodeDegreeTelescoping.abs_mean_le_of_integral_cutoff (NodeDegreeTelescoping.convolution_fiber_has_integral_cutoff E hp))
  have hX : t * (E.totalWindowRadius - (E.evaluationFiber (intPairToRatPair p)).slopeMoment) - ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * δ v ≤
      ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * ln v := by
    rw [NodeDegreeTelescoping.generated_fiber_mean_eq_sum E hp, hTotalRadiusCastEqSum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [mul_le_mul_of_nonneg_left (h v) (ha v).1]
  have hY : ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * δ v ≤ 2 * R * ∑ v, δ v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ha v).2 (hδ v)
  rw [ValuedFiltration.centered_norm_sq_eq_sub_mean_sq ((RankedSubspaceSystem.total_valuation_eq_total_mass (M := A.M)).trans A.mass) (E.evaluationFiber (intPairToRatPair p))]
  nlinarith [mul_le_mul (by linarith [hb.2] : (E.totalWindowRadius : ℝ) + (E.evaluationFiber (intPairToRatPair p)).slopeMoment ≤ 2 * E.totalWindowRadius) hY (Finset.sum_nonneg fun v _ => mul_nonneg (ha v).1 (hδ v)) (by positivity), (by rw [show (E.totalWindowRadius : ℝ) = k * R by simp_all]
                                                                                                                                                                                                                                            ring : (2 * (E.totalWindowRadius : ℝ)) * (2 * R * ∑ v, δ v) = 4 * k * R ^ 2 * ∑ v, δ v)]

/-- The sum of the explicit node pairing errors is bounded by the node pairing budget when the constant is at least 920. -/
theorem node_pairing_errors_le_budget (k R H : ℕ) (hH : 1 ≤ k * R → 1 ≤ H) :
    200 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
      720 * (((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R))) +
      10 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ nodePairingErrorBudget 2000 k R H := by
  unfold nodePairingErrorBudget
  have hL := log_two_mul_nat_nonneg H
  rcases Nat.eq_zero_or_pos (k * R) with h0 | hpos
  · aesop
  · have hScaleProductBound : (1 : ℝ) ≤ (k : ℝ) * R := by exact_mod_cast hpos
    have hSizeComparedToOne : (1 : ℝ) ≤ H := by bound
    have hk : (1 : ℝ) ≤ k := by aesop
    have hsplit : Real.log (2 * H * ((k : ℝ) * R)) ≤ Real.log (2 * H) + Real.log (2 * ((k : ℝ) * R)) := by
      rw [Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_log (by positivity) (by linarith : (k : ℝ) * R ≤ 2 * ((k : ℝ) * R))]
    rw [show (2 * (k : ℝ) * R) = 2 * ((k : ℝ) * R) by ring]
    nlinarith [mul_le_mul_of_nonneg_left hsplit (sq_nonneg ((k : ℝ) * R)), (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)) : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))), (by positivity : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H))]


/-- The integrated pairing estimates for integral nodes hold with any constant at least 920. -/
theorem has_integral_node_pairing_bounds : d.HasIntegralNodePairingBounds 2000 := by
  intro k E R p ν hR hc hp hν
  obtain ⟨𝔓, hd, hPrimeSupportCondition⟩ := exists_disjoint_node_prime_sets E hc hp
  have hL := log_two_mul_nat_nonneg E.H
  have hEqualRadiusTotal : E.totalWindowRadius = k * R := total_node_radius_eq_card_mul E hR
  have hAggregateEquality : (E.totalWindowRadius : ℝ) = k * R := by simp_all
  have hpe := has_node_telescoping_degree_bound d E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.mpr fun ℓ h1 h2 => hν ℓ h2 v ((hPrimeSupportCondition v).1 ℓ h1)
  have hg := terminal_node_degree_ge_sum d E ν
  rw [Finset.sum_neg_distrib] at hg
  have hnn : ∀ v, radialNorm (E.z v).centerBySlopeMoment * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment ≤ R * (k * R) := fun v => by
    rw [← hAggregateEquality]
    exact mul_le_mul (hR v ▸ NodeDegreeTelescoping.centered_norm_le_norm (E.int v))
      (NodeDegreeTelescoping.centered_norm_le_norm (NodeDegreeTelescoping.convolution_fiber_has_integral_cutoff E hp)) dist_nonneg (Nat.cast_nonneg _)
  have hPairingComparison : ∑ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) ≤
      ∑ v, A.valuationFiltrationPairingSum (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) +
        k * (k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := by
    calc _ ≤ ∑ v, (A.valuationFiltrationPairingSum (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) +
          k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := Finset.sum_le_sum fun v _ => by
            linarith [(hPrimeSupportCondition v).2.2 (E.evaluationFiber (intPairToRatPair p)) (E.z v),
              mul_le_mul_of_nonneg_left (hnn v) (by positivity : (0 : ℝ) ≤ k * (2 * Real.log (2 * (E.H : ℝ))))]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := node_pairing_errors_le_budget k R E.H (fun h => IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E (hEqualRadiusTotal ▸ h))
  have hSummationOrLowerBound : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) :=
    mul_nonneg (sq_nonneg _) (by exact_mod_cast Real.log_natCast_nonneg (2 * (k * R)))
  have hTermwiseComparison : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (E.H : ℝ) * ((k : ℝ) * R)) :=
    mul_nonneg (sq_nonneg _) (by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * (k * R)))
  rw [hAggregateEquality] at hpe hg
  refine ⟨?_, fun v => ?_, fun v₀ hv₀ hlt => ?_⟩
  · have mid := centered_node_norm_le_weighted_sum E hp hR (ht p) (ln := fun v => primeValuationLogSum (𝔓 v) (E.u v p))
      (δ := fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (le_max_right _ _) (by positivity))
      (fun v => by grind)
    beta_reduce at mid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hAggregateEquality] at mid
    linarith
  · have h1 := (le_abs_self _).trans (ArithmeticShukta.abs_valuation_pairing_le_log_mul_norm (NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v) (E.evaluationFiber (intPairToRatPair p)) (E.z v))
    have h2 := log_abs_node_eval_le_height_add E hc hp v
    have hCardNatPos : 0 ≤ radialNorm (E.z v).centerBySlopeMoment * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment := mul_nonneg dist_nonneg dist_nonneg
    have h3 := mul_le_mul_of_nonneg_right h2 hCardNatPos
    have h5 := mul_le_mul_of_nonneg_left (hnn v) hL
    have hTerminalRelation : (k : ℝ) * (R ^ 2 * Real.log (2 * (E.H : ℝ))) ≤ (k : ℝ) ^ 3 * (R ^ 2 * Real.log (2 * (E.H : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow (by norm_num) k) (by positivity)
    nlinarith
  · have hu0 : E.u v₀ p = p.1 := by simp_all [IntegralNodeFamily.u]
    have hp1 : p.1 ≠ 0 := hu0 ▸ NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v₀
    have hp2 : p.2 ≠ 0 := by omega
    have hProjectiveHeightEstimate : ht p = Real.log |(p.2 : ℝ)| := NodeDegreeTelescoping.projective_height_eq_log_snd hlt
    have hLogAbsRatioEqSub : Real.log |((p.2 / p.1 : ℚ) : ℝ)| = Real.log |(p.2 : ℝ)| - Real.log |(p.1 : ℝ)| := by
      push_cast
      rw [abs_div, Real.log_div (abs_ne_zero.mpr (by simp_all)) (abs_ne_zero.mpr (by simp_all))]
    have mid := centered_node_norm_le_weighted_sum E hp hR (ht  p)
      (ln := fun v => primeValuationLogSum (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (δ := fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (by positivity) (by positivity))
      (fun v => by
        grind)
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hAggregateEquality] at mid
    have hDistinguishedNodeEstimate := hpe.2 v₀ hv₀ hlt
    have hb : d.powerRowFiltrationDefect (E.evaluationFiber (intPairToRatPair p)) (E.z v₀) E.totalWindowRadius (E.R v₀) (p.2 / p.1) =
        d.powerRowFiltrationDefect (E.evaluationFiber (intPairToRatPair p)) (E.z v₀) (k * R) R (p.2 / p.1) := by simp_all
    rw [hb] at hDistinguishedNodeEstimate
    rw [Finset.sum_filter]
    linarith

/-- The explicit errors in the four-node estimate are bounded by 777 times the cubed total radius times its logarithm. -/
theorem abc_node_errors_le_cubic_budget {R₀ R₁ n : ℕ} (hR₀ : 1 ≤ R₀) (hR₁ : 1 ≤ R₁) (hn : n = 3 * R₀ + R₁) :
    Real.log 2 * (4 * R₁ * (n + R₀)) + mulLogTwiceNat (2 * n + 2 * R₁) +
        2 * R₁ * (160 * (R₀ : ℝ) ^ 2 * Real.log (2 * R₀) + 3 * mulLogTwiceNat (4 * R₀ + 3)) +
        3 * mulLogTwiceNat ((2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) +
        Real.log 2 * (R₁ * n) + 200 * (n : ℝ) ^ 2 * Real.log (2 * n) +
        90 * (2 * (n : ℝ)) ^ 2 * Real.log (2 * 1 * (2 * n)) ≤
      777 * (n : ℝ) ^ 3 * Real.log (2 * n) := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hOneLeTripleRadius : (1 : ℝ) ≤ R₀ := by simp_all
  have hOneLeFourthRadius : (1 : ℝ) ≤ R₁ := by simp_all
  have hnR : (n : ℝ) = 3 * R₀ + R₁ := by simp_all
  have hL : Real.log 2 ≤ Real.log (2 * n) := by bound
  have hX : Real.log (2 * R₀) ≤ Real.log (2 * n) := by bound
  have hQuantityNonneg : 0 ≤ Real.log (2 * (R₀ : ℝ)) := by bound
  have h4 : Real.log (2 * 1 * (2 * (n : ℝ))) ≤ 2 * Real.log (2 * n) := by
    simpa using log_double_product_le_twice (H := 1) (m := n) le_rfl (by linarith)
  have m1 := AbcNodePairings.mul_log_twice_nat_le_quadratic (m := 2 * n + 2 * R₁) (n := n) (by omega) (by nlinarith)
  have hAuxiliaryIdentity := AbcNodePairings.mul_log_twice_nat_le_quadratic (m := 4 * R₀ + 3) (n := R₀) hR₀ (by nlinarith)
  have hSummationBound := AbcNodePairings.mul_log_twice_nat_le_quadratic (m := (2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) (n := n) (by omega) (by nlinarith)
  have hTotalRadiusLogNonneg : 0 ≤ Real.log (2 * (n : ℝ)) := by linarith
  set L := Real.log (2 * (n : ℝ))
  set X := Real.log (2 * (R₀ : ℝ))
  have firstCoordinate := mul_le_mul hL (show (4 * (R₁ : ℝ) * (n + R₀)) ≤ 8 * n ^ 2 by nlinarith) (by positivity) hTotalRadiusLogNonneg
  have hResidueModulusGeTwo := mul_le_mul hL (show ((R₁ : ℝ) * n) ≤ n ^ 2 by nlinarith) (by positivity) hTotalRadiusLogNonneg
  have hUpperEstimate : 2 * (R₁ : ℝ) * (160 * (R₀ : ℝ) ^ 2 * X + 3 * mulLogTwiceNat (4 * R₀ + 3)) ≤ 512 * (n : ℝ) ^ 3 * L := by
    have hR : (R₀ : ℝ) ^ 2 * X ≤ (n : ℝ) ^ 2 * L :=
      by bound
    have h1 : 2 * (R₁ : ℝ) * (256 * (R₀ : ℝ) ^ 2 * X) ≤ 2 * (n : ℝ) * (256 * ((n : ℝ) ^ 2 * L)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    nlinarith
  have fourVertexTensor := mul_le_mul_of_nonneg_right (show (n : ℝ) ^ 2 * 4 ≤ n ^ 3 by nlinarith) hTotalRadiusLogNonneg
  nlinarith

/-- The ABC node pairing estimate holds with any constant at least 777. -/
theorem has_abc_node_pairing_bound : d.HasAbcNodePairingBound 2000 := by
  intro a b c E R₀ R₁ ν ha hab habc hcop hR₀ hR₁ hfin hrange hrows hoff
  have h : AbcNodePairings.AbcNodeConfiguration a b c E R₀ R₁ ν := ⟨ha, hab, habc, hcop, hR₀, hR₁, hfin, hrange, hrows, hoff⟩
  have hAggregateEquality := h.totalWindowRadius
  have hTripleTotalRadiusEq := h.triple_total_radius_eq
  have hc1 : (1 : ℝ) ≤ c := by bound
  have hFirstConstraint : (1 : ℝ) ≤ a := by simp_all
  have hca : (1 : ℚ) ≤ |((c : ℚ) / a)| := by
    rw [abs_of_nonneg (by positivity), le_div_iff₀ (by simpa), one_mul]
    aesop
  have hNormNonneg : PolynomialFiltrations.IsBoundedIntegralFiltration (E.z 0) R₀ := by simpa [hrange] using E.int 0
  have hPowerRowDegreeBound := RationalDegreeComparisons.power_row_defect_le_filtration_mean d (hfin 0) hNormNonneg hca
  rw [show Real.log |((((c : ℚ) / a : ℚ)) : ℝ)| = Real.log ((c : ℝ) / a) by simp] at hPowerRowDegreeBound
  have hb := h.filteredCoefficientSubmodule d hPowerRowDegreeBound
  have hab' := h.strictThresholdStep d (has_node_telescoping_degree_bound d)
  have hg := IntegralNodeDegreeEstimates.adjusted_node_degree_ge_filtration_sum h.recoverAtThreePoints d ν (show 2 * h.recoverAtThreePoints.totalWindowRadius ≤ 2 * E.totalWindowRadius by simp_all)
  have h3 : ∑ v, -d.localPointAdjustedFiltrationDegree ν (h.recoverAtThreePoints.z v) = -(d.localPointAdjustedFiltrationDegree ν (E.z 0) + d.localPointAdjustedFiltrationDegree ν (E.z 1) + d.localPointAdjustedFiltrationDegree ν (E.z 2)) := by
    rw [Fin.sum_univ_three]
    simp only [neg_add]
    rfl
  rw [show h.recoverAtThreePoints.H = 1 from rfl, h3] at hg
  have hm := abc_node_errors_le_cubic_budget hR₀ hR₁ hAggregateEquality
  have hL : 0 ≤ (E.totalWindowRadius : ℝ) ^ 3 * Real.log (2 * E.totalWindowRadius) := by bound
  push_cast at hg
  nlinarith [Real.log_natCast_nonneg c, mul_nonneg (sq_nonneg (R₁ : ℝ)) (Real.log_natCast_nonneg c)]

theorem bump_error_le_optimized_bound {β B a r ϱ ε t Λ : ℝ} (hβ : 1 ≤ β) (hB : β ^ 2 = B * √B) (hB0 : 0 ≤ B) (ha : 0 < a)
    (hr : 0 ≤ r) (hϱ : a * ϱ = a * r + 1) (hε : 0 ≤ ε) (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * r ^ 2 + ε + B * a * t ≤ 3 * β * a * r + 3 * β + 9 * β ^ 2 * ε := by
  have hϱ0 : 0 < ϱ := by nlinarith
  have hΛ0 : 0 < Λ := by bound
  have hΛϱ : Λ * ϱ = 2 * β * a := by grind
  have hs := Real.sq_sqrt (div_nonneg hε hΛ0.le)
  have hs0 := Real.sqrt_nonneg (ε / Λ)
  generalize √(ε / Λ) = s at hs hs0 ht
  have hεs : ε * ϱ = 2 * β * a * s ^ 2 := by grind
  have h2 : a * β ^ 2 * (2 * a / Λ) = β * a * ϱ := by grind
  have h3 : t ≤ √B * (2 * a / Λ + 8 * s) :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by grind)
  have h4 : B * a * t ≤ a * β ^ 2 * (2 * a / Λ + 8 * s) := by
    rw [hB]
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hB0 ha.le)]
  have h6 : 8 * a * β ^ 2 * s ≤ β * a * ϱ + 8 * β ^ 2 * ε := by
    nlinarith [(by positivity : 0 ≤ β * a * (ϱ - 4 * β * s) ^ 2)]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (by nlinarith : r ≤ ϱ) 2) hΛ0.le,
    mul_le_mul_of_nonneg_right (one_le_pow₀ hβ : (1 : ℝ) ≤ β ^ 2) hε,
    (by grind : Λ / 2 * ϱ ^ 2 = β * a * ϱ),
    (by grind : 3 * β * a * ϱ = 3 * β * a * r + 3 * β)]

theorem log_grid_size_le_log_block_budget {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have h1 : 1 ≤ R * B := by nlinarith
  have hx : 1 ≤ R * B * a := by nlinarith
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * B * a ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ R * B * a ^ 2)
  have h4 : 6 * (R * B * a) ^ 2 ≤ (2 + R * B * a) ^ 4 := by nlinarith
  exact (Real.log_le_log (by positivity) (by nlinarith : _ ≤ (2 + R * B * a) ^ 4)).trans_eq (by simp)

/-- The blockwise adjusted degree estimate holds with any constant above the explicit grid error threshold. -/
theorem has_blockwise_adjusted_degree_bound {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.HasBlockwiseAdjustedDegreeBound C := by
  intro B I g ν c a hI hfix hsize y R hy hint
  have : NeZero B := ⟨by rintro rfl
                         exact (c default).elim0⟩
  have hn := (BlockwiseDegreeEstimates.centered_norm_renaming_eq g⁻¹ y).trans_le (NodeDegreeTelescoping.centered_norm_le_norm hint)
  rw [← BlockwiseDegreeEstimates.adjusted_degree_move_act_eq d ν g⁻¹ hy, ← BlockwiseDegreeEstimates.centered_norm_renaming_eq g⁻¹ y]
  set ν' := BlockwiseDegreeEstimates.move ν g⁻¹
  have hs : ∀ i, BlockwiseDegreeEstimates.size ν' c i ≤ a := fun i => (BlockwiseDegreeEstimates.prime_block_size_move_eq _ _ _ i).trans_le (hsize i)
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  have hβ2 : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (B : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hβ3 : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = B * √B := by
    rw [hβ2, Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]
    norm_num
  have hβ1 : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hB (by norm_num)
  have hβB : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := Real.rpow_le_self_of_one_le hB (by norm_num)
  have hBβ : (B : ℝ) ≤ (B : ℝ) ^ (3 / 2 : ℝ) := Real.self_le_rpow_of_one_le hB (by norm_num)
  have h0 := BlockwiseDegreeEstimates.neg_adjusted_degree_le_block_size d ν' c hs Finset.univ (hy.actOnFiltration g⁻¹)
  rw [BlockwiseDegreeEstimates.selected_local_points_univ] at h0
  have ha0 : 0 ≤ a := (BlockwiseDegreeEstimates.prime_block_size_nonneg ν' c 0).trans (hs 0)
  have hL : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    (Real.log_two_gt_d9.le.trans' (by norm_num)).trans (Real.log_le_log (by norm_num) (le_add_of_nonneg_right (by positivity)))
  rw [← hβ2] at hBβ ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  set L := Real.log (2 + R * B * a)
  set r := radialNorm (A.toFilteredSubspaceSystem.actOnFiltration g⁻¹ y).centerBySlopeMoment with hrd
  have hr0 : 0 ≤ r := dist_nonneg
  have hC' := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ β ^ 2 * R * L)
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    simpa [le_antisymm (by simp_all) hr0] using h0
  have hR1 : (1 : ℝ) ≤ R := by simpa
  rcases le_or_gt a 1 with ha1 | ha1
  · nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul ha1 hn hr0 zero_le_one) B.cast_nonneg,
      mul_le_mul_of_nonneg_right hBβ R.cast_nonneg,
      mul_le_mul_of_nonneg_left (show 1 ≤ C * L by nlinarith) (by positivity : 0 ≤ β ^ 2 * R),
      (by positivity : 0 ≤ 5 * β * a * r)]
  set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊
  have hN : 2 * (B : ℝ) * a ^ 2 ≤ N := by bound
  have hN0 : 0 < N := by positivity
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, a * ϱ = a * r + 1 := ⟨r + 1 / a, by field_simp⟩
  have hϱ0 : 0 < ϱ := by nlinarith
  have hε : 0 < 195 * R * L := by positivity
  have e : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by aesop
  obtain ⟨t, ht, hc⟩ := BlockwiseDegreeEstimates.profileQuantile_bounded_on_Ioc d ν' c hI (fun ℓ hℓ h hh => by
      simp [ν', BlockwiseDegreeEstimates.move]
      conv_rhs => rw [← hfix ℓ hℓ h hh]
      simp [smul_smul, mul_assoc]) hs
    (has_grid_box_defect_lower_bound d le_rfl) (inv_pos.2 (Nat.cast_pos.2 hN0)) (by positivity : 0 < 2 * β * a / ϱ) hε (r := R * N)
    (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.mul_pos hR hN0))) (by
      rw [e, div_inv_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (log_grid_size_le_log_block_budget hR1 hB ha1.le : Real.log (2 * R * N) ≤ 4 * L) R.cast_nonneg,
        mul_le_mul_of_nonneg_left (show 2 * β * a / ϱ * (N : ℝ)⁻¹ ≤ 1 by
          rw [← div_eq_mul_inv, div_le_one (by positivity), div_le_iff₀ hϱ0]
          linarith [mul_le_mul_of_nonneg_right hN hϱ0.le, mul_le_mul_of_nonneg_right hβB ha0,
            (by positivity : 0 ≤ B * a * a * r), (by grind : 2 * B * a ^ 2 * ϱ = 2 * B * a * (a * r + 1))]) R.cast_nonneg,
        mul_le_mul_of_nonneg_left hL R.cast_nonneg])
    ⟨hy.actOnFiltration g⁻¹, by
      rw [e]
      obtain ⟨h1, h2, h3⟩ := hint
      refine BlockwiseDegreeEstimates.bounded_grid_of_renaming_action g⁻¹ ⟨fun x => ?_, h2, fun x hx => ?_⟩
      · rw [div_inv_eq_mul]
        refine le_antisymm ((h1 x).trans_le (y.anti ?_)) (y.anti ?_)
        · rw [inv_mul_le_iff₀ (by positivity)]
          exact_mod_cast Int.ceil_le.2 (by push_cast
                                           rw [mul_comm]
                                           bound)
        · rw [le_inv_mul_iff₀ (by positivity)]
          exact (mul_comm _ x).trans_le (Int.le_ceil _)
      · rw [h1 x, ← le_bot_iff, ← h3]
        exact y.anti (by exact_mod_cast Int.lt_ceil.2 (by simp_all : ((R : ℤ) : ℝ) < x))⟩
  rw [← hrd] at hc
  linarith [bump_error_le_optimized_bound hβ1 hβ3 (by positivity) (by positivity) hr0 hϱ hε.le rfl ht, mul_le_mul_of_nonneg_left (show 1 ≤ 2 * R * L by nlinarith) (sq_nonneg β), (by positivity : 0 ≤ β * a * r),
    le_self_pow₀ hβ1 two_ne_zero]

/-- Proves that every ShuktaDegree on an ArithmeticShukta satisfies all axioms of the degree-2000 bound. -/
theorem shuktaDegree_satisfies_bound_2000 : ∀ (A : Shukta.ArithmeticShukta) (d : Shukta.ShuktaDegree A), d.HasUniformShuktaDegreeBounds 2000 := fun _ d =>
  { nonneg := by norm_num
    discretized_realization_degree_bound := has_discretized_degree_bound d
    box := has_grid_box_defect_lower_bound d (by norm_num)
    blockwise_adjusted_degree_bound := has_blockwise_adjusted_degree_bound d (by norm_num)
    node_degree_bound := has_node_degree_bound d
    integral_node_pairing_bounds := has_integral_node_pairing_bounds d
    goodReduction := has_weighted_node_reduction_errors d
    node := fun E p hp => ⟨ArithmeticShukta.generated_output_of_nonzero_parameter E.toDivisorFiltrationData E.fin (NodeReductionEstimates.cast_coprime_pair_ne_zero ℚ hp),
      NodeReductionEstimates.node_degree_and_reduction_le_budget d E (by norm_num : (0 : ℝ) ≤ 90) (has_node_matrix_defect_bound d) (by norm_num) hp⟩
    valuation_node_pairing_bound := fun E h₀ => ⟨FiniteJetPairings.originEvaluationDefectSum E, FiniteJetPairings.origin_eval_defect_sum_nonneg E,
      FiniteJetPairings.sum_origin_defects_le_node_budget d E (has_node_matrix_defect_bound d) (by norm_num) h₀,
      fun _ ℓ _ _ hu hoff fin hz => FiniteJetPairings.finite_jet_pairing_ge_profile_term d E ℓ h₀ hu hoff fin hz⟩
    abc_node_pairing_bound := has_abc_node_pairing_bound d }

end UniformDegreeEstimates
open SubspaceSystem.Sub RankedSubspaceSystem ArithmeticShukta ClosedSubspaceSystem PolynomialFiltrations

theorem cast_int_matrix_from_cols (R : Type) [CommRing R] {ι ι' κ : Type} (a : Matrix κ ι ℤ) (b : Matrix κ ι' ℤ) :
    castIntMatrix R (Matrix.fromCols a b) = Matrix.fromCols (castIntMatrix R a) (castIntMatrix R b) := by aesop

theorem left_block_projection_eq_selector (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : leftBlockProjectionMatrix ι κ = coordinateSelectorMatrix ℤ (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [leftBlockProjectionMatrix, coordinateSelectorMatrix]

theorem cast_left_projection_eq_from_cols (P : Nat.Primes) (κ : Type) [DecidableEq κ] :
    castIntMatrix (primeFieldAlgClosure P) (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) = 0 := by
  ext
  simp only [Matrix.map_apply]
  simp

theorem local_base_shift_one_eq_prime_image {A : ArithmeticShukta} (P : Nat.Primes) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow κ) = ((A.pl P).T.o.pow κ).map (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) := by
  rw [A.local_scalar_map_eq_valuation_shift P _ (isSaturated_base_pow_and_rank ..).1.1 _ (by exact_mod_cast P.2.ne_zero), padicValInt.self P.2.one_lt]
  norm_num

theorem rel_le_base_shift_one_ne_top (T : ClosedSubspaceSystem) {ι : Type} [Fintype ι] {B : T.Sub ι} (hB : B ≤ T.o.pow ι) :
    T.rel B (T.approx_tensor_pow 1 (T.o.pow ι)) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [(isSaturated_base_pow_and_rank ..).1.rel_shift_closed_eq zero_le_one]
                          simp) (T.rel_le_rel_of_left_le hB _)

theorem local_map_rank_le_residue_image_rank {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.endomorphismRank ((A.localSubspaceOrderHom P S).map t) ≤ RankedSubspaceSystem.subspaceRank (M := (A.res P).M) ((A.red P S).map (castIntMatrix _ t)) := by
  set T := (A.pl P).T
  set u := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))
  have key := (A.reduction_map_le_and_defect_le P u (S.degree_direct_sum_of_generated ⊤)).2
  have h1 : (S.degree_direct_sum_of_generated ⊤).map (castIntMatrix ℚ u) = ⊤ := by
    refine top_le_iff.1 (subspace_le_iff_coe_le.2 fun z _ => mem_subspace_map.2 ⟨Sum.elim 0 (((P : ℕ) : ℚ)⁻¹ • z), mem_subspace_direct_sum.2 ⟨S.1.zero_mem, by simp⟩, ?_⟩)
    rw [cast_int_matrix_from_cols, generated_action_fromCols_apply]
    funext k
    simp only [Pi.add_apply, generated_subspace_action_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    simp [P.2.ne_zero]
  rw [h1, red_top_eq_top, local_subspace_map_top, A.reduction_preserves_direct_sum, red_top_eq_top, cast_int_matrix_from_cols,
    cast_left_projection_eq_from_cols, matrix_map_direct_sum_fromCols, subspace_map_zero, sup_bot_eq,
    A.localization_preserves_direct_sum, local_subspace_map_top, matrix_map_direct_sum_fromCols, ← local_base_shift_one_eq_prime_image] at key
  set Y := (A.localSubspaceOrderHom P S).map t
  set π := T.approx_tensor_pow 1 (T.o.pow κ)
  have hsum : T.rel (T.o.pow κ) π = T.rel (T.o.pow κ) (Y ⊔ π) + T.rel Y π := by
    rw [T.rel_add le_sup_right (sup_le (SaturationCalculus.map_le_base_pow_of_le t (A.local_image_pure_and_rank_eq P S).1.2.1) (T.shift_le_self_of_nonneg 1 zero_le_one _ (isSaturated_base_pow_and_rank ..).1.1)), T.rel_sup_right_eq]
  have f2 : T.rel (T.o.pow κ) π ≠ ⊤ := rel_le_base_shift_one_ne_top T le_rfl
  have hR : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ = T.rel (T.o.pow κ) π := by
    rw [← ENNReal.toReal_eq_toReal_iff' (relative_rank_ne_top _ _) f2]
    exact (by rw [← red_top_eq_top P (A := A) (ι := κ), A.reduction_preserves_rank, ← (A.local_image_pure_and_rank_eq P ⊤).2, local_subspace_map_top] : subspaceRank (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) = T.endomorphismRank (T.o.pow κ))
  refine ENNReal.toReal_mono (relative_rank_ne_top _ _) ((ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top f2 (hsum ▸ le_self_add))).1 ?_)
  rw [← hsum, ← hR, (A.res P).M.rel_add bot_le le_top]
  gcongr

theorem base_shift_le_matrix_pullback {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) :
    (A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow ι) ≤ ((A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow κ)).pullbackTensorValuation t := by
  rw [local_base_shift_one_eq_prime_image, local_base_shift_one_eq_prime_image, ← subspace_map_le_iff_le_pullback, subspace_map_map_eq_mul,
    Matrix.mul_smul, Matrix.mul_one, ← Matrix.one_mul t, ← Matrix.smul_mul, ← subspace_map_map_eq_mul]
  exact subspace_map_mono _ (SaturationCalculus.map_le_base_pow_of_le t le_rfl)

theorem local_rank_eq_image_add_shift_pullback {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {X : T.Sub ι} (hX : T.IsSaturatedSubspace X)
    (t : Matrix κ ι ℤ) (hπ : T.approx_tensor_pow 1 (T.o.pow ι) ≤ (T.approx_tensor_pow 1 (T.o.pow κ)).pullbackTensorValuation t) :
    T.endomorphismRank X = T.endomorphismRank (X.map t) + T.endomorphismRank (X ⊓ (T.approx_tensor_pow 1 (T.o.pow κ)).pullbackTensorValuation t) := by
  show ENNReal.toReal _ = ENNReal.toReal _ + ENNReal.toReal _
  rw [← ENNReal.toReal_add (rel_le_base_shift_one_ne_top T (SaturationCalculus.map_le_base_pow_of_le t hX.2.1)) (rel_le_base_shift_one_ne_top T (inf_le_left.trans hX.2.1)),
    ← T.rel_eq_rel_inf_right X, T.rel_add (inf_le_inf_left X hπ) inf_le_left, T.rel_eq_rel_inf_right X, T.rel_matrix_map_eq_comap]
  congr 2
  exact T.rel_eq_of_inf_eq (by aesop)

theorem local_shift_pullback_rank_le {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.endomorphismRank (A.localSubspaceOrderHom P S ⊓ ((A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow κ)).pullbackTensorValuation t) ≤
      RankedSubspaceSystem.subspaceRank (M := (A.res P).M) (A.red P S ⊓ SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix (primeFieldAlgClosure P) t) ⊥) := by
  set T := (A.pl P).T
  set u' : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))
  set K := integerMatrixKernelPart u' (S.degree_direct_sum_of_generated ⊤) with hK
  refine (ENNReal.toReal_mono (rel_le_base_shift_one_ne_top T (SaturationCalculus.map_le_base_pow_of_le _ (A.local_image_pure_and_rank_eq P K).1.2.1)) (T.rel_le_rel_of_left_le ?_ _)).trans
    ((local_map_rank_le_residue_image_rank P (leftBlockProjectionMatrix ι κ) K).trans ((strictMono_subspace_rank (M := (A.res P).M)).monotone ?_))
  · letI : Module ℤ T.W := T.mod
    rw [hK, loc_int_kernel_part_eq, A.localization_preserves_direct_sum, local_subspace_map_top, subspace_le_iff_coe_le]
    intro x hx
    have hxt := mem_subspace_pullback.1 (subspace_le_iff_coe_le.1 inf_le_right hx)
    rw [local_base_shift_one_eq_prime_image, mem_subspace_map] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    have h0 : Sum.elim x (-y) ∈ (pullbackTensorValuation u' (⊥ : T.Sub κ)).1 := by
      rw [mem_subspace_pullback, generated_action_fromCols_apply]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [map_neg, hyx, add_neg_cancel]
      simp
    refine mem_subspace_map.2 ⟨Sum.elim x (-y), ?_, by rw [left_block_projection_eq_selector, selector_matrix_action_apply]
                                                       rfl⟩
    exact ⟨mem_subspace_direct_sum.2 ⟨subspace_le_iff_coe_le.1 inf_le_left hx, Submodule.neg_mem _ hy⟩, h0⟩
  have hK' := red_inf_comap_le P u' (S.degree_direct_sum_of_generated ⊤) ⊥
  rw [A.reduction_preserves_direct_sum, red_top_eq_top, red_bot_eq_bot] at hK'
  refine (subspace_map_mono _ hK').trans (subspace_le_iff_coe_le.2 fun x hx => ?_)
  obtain ⟨z, hz, rfl⟩ := mem_subspace_map.1 hx
  have hz2 := mem_subspace_pullback.1 (subspace_le_iff_coe_le.1 inf_le_right hz)
  rw [cast_int_matrix_from_cols, generated_action_fromCols_apply, cast_left_projection_eq_from_cols,
    generated_subspace_action_zero_apply, add_zero] at hz2
  rw [coe_subspace_inf, show generated_subspace_action (A.res P).M.W (castIntMatrix (primeFieldAlgClosure P) (leftBlockProjectionMatrix ι κ)) z = fun i => z (.inl i) by
    funext i
    simp [generated_subspace_action_apply, leftBlockProjectionMatrix]]
  exact ⟨(mem_subspace_direct_sum.1 (subspace_le_iff_coe_le.1 inf_le_left hz)).1, mem_subspace_pullback.2 hz2⟩

/-- Identifies the residue matrix image rank with the local endomorphism rank of the integral matrix image. -/
theorem residue_image_rank_eq_local_map_rank {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    RankedSubspaceSystem.subspaceRank (M := (A.res P).M) ((A.red P S).map (castIntMatrix _ t)) = (A.pl P).T.endomorphismRank ((A.localSubspaceOrderHom P S).map t) := by
  refine le_antisymm ?_ (local_map_rank_le_residue_image_rank P t S)
  linarith [rank_eq_matrix_image_add_kernel (M := (A.res P).M) (castIntMatrix _ t) (A.red P S), local_rank_eq_image_add_shift_pullback (A.local_image_pure_and_rank_eq P S).1 t (base_shift_le_matrix_pullback P t),
    local_shift_pullback_rank_le P t S, A.reduction_preserves_rank P S, (A.local_image_pure_and_rank_eq P S).2]

namespace ExactJoinEmbeddings

theorem isLUB_range_pointwise_sup {α ι : Type*} [Lattice α] {f g : ι → α} {A B : α} (hA : IsLUB (Set.range f) A)
    (hB : IsLUB (Set.range g) B) : IsLUB (Set.range fun i => f i ⊔ g i) (A ⊔ B) := by
  refine ⟨?_, fun U hU => sup_le (hA.2 ?_) (hB.2 ?_)⟩ <;> rintro _ ⟨i, rfl⟩
  exacts [sup_le_sup (hA.1 ⟨i, rfl⟩) (hB.1 ⟨i, rfl⟩), le_sup_left.trans (hU ⟨i, rfl⟩), le_sup_right.trans (hU ⟨i, rfl⟩)]

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

theorem filtration_shift_rel_eq_mean_sub (a b : ValuedFiltration 𝔏) (r : ℝ) : ValuedFiltration.local_scalar_map_eq_valuation_shift a b r = (a ⊔ b.translateLevels r).slopeMoment - (b.translateLevels r).slopeMoment := by
  simp only [ValuedFiltration.slope_moment_eq_integral_strict_center]
  rw [← integral_sub (ValuedFiltration.integrable_val_step_sub_strict_baseline _) (ValuedFiltration.integrable_val_step_sub_strict_baseline _)]
  unfold ValuedFiltration.local_scalar_map_eq_valuation_shift
  congr 1
  funext c
  rw [ContinuousValuedLattice.rel_eq_val_sup_sub]
  simp

theorem local_shift_rel_eq_mean_sub_of_join {a b : ValuedFiltration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.localSubspaceOrderHom (a.step c ⊔ b.step c') = v.localSubspaceOrderHom (a.step c) ⊔ v.localSubspaceOrderHom (b.step c')) (r : ℝ) :
    ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift (v.filtrationLift a) (v.filtrationLift b) r = (a ⊔ b.translateLevels r).slopeMoment - (b.translateLevels r).slopeMoment := by
  have hb' : (Set.range (b.translateLevels r).step).Finite := hb.subset fun _ ⟨c, h⟩ => ⟨c - r, h⟩
  have h1 := v.finite_range_lift_spec (a ⊔ b.translateLevels r) ((ha.image2 (· ⊔ ·) hb').subset fun _ ⟨c, h⟩ => ⟨_, ⟨c, rfl⟩, _, ⟨c, rfl⟩, h⟩)
  rw [show (fun β : ℝ => v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom ((a ⊔ b.translateLevels r).step β))) = fun β => v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom (a.step β)) ⊔ v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom ((b.translateLevels r).step β)) from
    funext fun β => (congrArg (v.T.approx_tensor_pow (-β)) (hex β (β - r))).trans (shift_sup_closed _ (v.pure _).1 (v.pure _).1)] at h1
  unfold ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift
  rw [show ShiftedValuedLattice.shift r (v.filtrationLift b).pt = (v.filtrationLift (b.translateLevels r)).pt from Subtype.ext (by
      rw [v.filtration_lift_translate]
      show ((v.T.toShiftedLatticeSystem.shift r Unit) (v.filtrationLift b).pt).1 = _
      rw [v.T.shift_eq_lattice_shift_neg (-r) (v.filtrationLift b).pt, neg_neg]),
    ContinuousValuedLattice.rel_eq_val_sup_sub, show (v.filtrationLift a).pt ⊔ (v.filtrationLift (b.translateLevels r)).pt = (v.filtrationLift (a ⊔ b.translateLevels r)).pt from
      Subtype.ext (h1.unique (isLUB_range_pointwise_sup (v.finite_range_lift_spec a ha) (v.finite_range_lift_spec _ hb'))).symm]
  exact congrArg₂ (· - ·) (v.degree_defect_lift_eq_mean _) (v.degree_defect_lift_eq_mean _)

/-- Exactness of local joins on two finite step ranges makes their place embedding preserve distance. -/
theorem dist_place_points_eq_of_step_joins {a b : ValuedFiltration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.localSubspaceOrderHom (a.step c ⊔ b.step c') = v.localSubspaceOrderHom (a.step c) ⊔ v.localSubspaceOrderHom (b.step c')) :
    dist (v.filtrationLift a) (v.filtrationLift b) = dist a b := by
  rw [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, ValuedFiltration.dist_eq_sqrt_integrated_shift_loss]
  simp_rw [local_shift_rel_eq_mean_sub_of_join v ha hb hex, local_shift_rel_eq_mean_sub_of_join v hb ha fun c c' => by rw [sup_comm, hex, sup_comm], filtration_shift_rel_eq_mean_sub]

end ExactJoinEmbeddings

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- Forms the coordinate box of filtration steps indexed by a descending sequence of consecutive levels. -/
def filtrationFrameSubspace (z : M.F) (c : ℤ) (e : ℕ) : M.Sub (Fin e) :=
  PolynomialFiltrations.coordinateProduct fun i : Fin e => z.step ((c : ℝ) - (i : ℝ))

theorem mem_filtration_frame_iff {z : M.F} {c : ℤ} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (filtrationFrameSubspace z c e).1 ↔ ∀ j : Fin e, (fun _ : Unit => x j) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 :=
  mem_coordinate_product_iff _ _

theorem action_linear_mul_matrix_apply (α β : K) {e : ℕ} (x : Fin e → M.W) (i : Fin (e + 1)) :
    generated_subspace_action M.W (PolynomialFiltrations.linearPolynomialMulMatrix α β e) x i =
      (if h : 0 < (i : ℕ) then α • x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) < e then β • x ⟨i, h⟩ else 0) := by
  rw [generated_subspace_action_apply]
  simp [linearPolynomialMulMatrix, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1 <;> split_ifs with h
  · exact (Finset.sum_eq_single ⟨i - 1, by omega⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext (by simp
                                                                                                  omega))) (by simp)).trans (if_pos (by simp
                                                                                                                                        omega))
  · simp_all
  · exact (Finset.sum_eq_single ⟨i, h⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext (by simp_all))) (by simp)).trans (if_pos rfl)
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

theorem add_const_mem_unit_subspace {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u + w) ∈ S.1 :=
  S.1.add_mem hu hw

theorem mem_step_of_level_le (z : M.F) {a b : ℝ} (h : a ≤ b) {u : M.W} (hu : (fun _ : Unit => u) ∈ (z.step b).1) :
    (fun _ : Unit => u) ∈ (z.step a).1 :=
  subspace_le_iff_coe_le.1 (z.anti h) hu

theorem frame_le_pullback_linear_mul (z : M.F) (c : ℤ) (e : ℕ) (α β : K) :
    filtrationFrameSubspace z c e ≤ SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix α β e) (filtrationFrameSubspace z c (e + 1)) := by
  refine subspace_le_iff_coe_le.2 fun x hx => mem_subspace_pullback.2 (mem_filtration_frame_iff.2 fun i => ?_)
  rw [mem_filtration_frame_iff] at hx
  rw [action_linear_mul_matrix_apply]
  apply add_const_mem_unit_subspace <;> split_ifs with h <;> try exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ α (mem_step_of_level_le z (by simp [Nat.cast_pred h] <;> linarith) (hx ⟨i - 1, by omega⟩))
  · exact Submodule.smul_mem _ β (hx ⟨i, h⟩)



/-- Transports pullback by a linear multiplication matrix through an invertible symmetric power coordinate change. -/
theorem pullback_linear_map_symm_power {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (α β : K) (e : ℕ)
    (D : M.Sub (Fin (e + 1))) :
    SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix α β e) (SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix g (e + 1)) D) =
      SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix g e)
        (SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix (α * g⁻¹ 0 0 + β * g⁻¹ 1 0) (α * g⁻¹ 0 1 + β * g⁻¹ 1 1) e) D) := by
  rw [GeneratedPolynomialSpaces.binary_basis_map_eq_comap_inv hg, GeneratedPolynomialSpaces.binary_basis_map_eq_comap_inv hg, subspace_pullback_pullback_eq_mul,
    subspace_pullback_pullback_eq_mul, GradedSaturation.substitution_mul_linear_matrix]

end ShuktaAnalysis
end
end
end
@[expose] public section

namespace ShuktaAnalysis
open Shukta TensorValuations ValuationConstructions DigitFiltrations UniformDegreeEstimates

/-- Constructs the foundational filtered model used to obtain the rational arithmetic Shukta. -/
theorem nonempty_filtered_construction_model : ExistsBinaryGaussianModel :=
  shukta_witness_of_extremal_flat four_cycle_tensor_lower_bound.nonempty_extremal_flat_package.some

/-- Establishes the rational Shukta input, including existence, degree bounds at 2000, and the explicit digit interval criteria. -/
theorem rational_shukta_input : ShuktaAnalysisPrerequisites :=
  ⟨nonempty_filtered_construction_model.some.toGaussianModel.nonempty_general_model_of_binary.some.nonempty_lifted_shukta_model.some.nonempty_shukta_construction_data.some.exists_shukta_with_exact_local_joins2, nonempty_shuktaDegree, shuktaDegree_satisfies_bound_2000, congrFun rfl, by grind [FlatLocus]⟩
end ShuktaAnalysis
end
section
@[expose] public section
noncomputable section
namespace ShuktaAnalysis
open Shukta Finset ZMod Real

section
open Polynomial

variable {R : Type} [CommRing R] {K : Type} [Field K]





namespace LinearFactorInterpolation













section ComponentwiseSubmodules
variable {k : ℕ} (s : Fin k → ℕ) (e : ℕ)





variable {s e}




end ComponentwiseSubmodules

end LinearFactorInterpolation

end

open scoped NNReal BigOperators
open DigitFiltrations

section
open SubspaceSystem.Sub RankedSubspaceSystem ArithmeticShukta HasRoutingSizeBound

section Elements
variable {A : ArithmeticShukta} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]




end Elements


end



section
open Polynomial PolynomialFiltrations PolynomialFiltrations.GradedMatrixCalculus PolynomialFiltrations.PolynomialFamilyGeneration PolynomialFiltrations.HomogeneousPolynomialMatrices SubspaceSystem.Sub

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k)

variable [Infinite K]



end

section
open MeasureTheory MetricCone

structure IsScaledIntegral where
  β : ℝ
  η : ℝ
  K : ℕ
  base_scale_pos : 0 < β
  log_step_pos : 0 < η
  log_step_le_one_fiftieth : η ≤ 1 / 50

namespace IsScaledIntegral

def encodedInput (g : IsScaledIntegral) (i : ℕ) : Set ℝ := Set.Ioc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))

end IsScaledIntegral

structure StepBoxUnion (g : IsScaledIntegral) where
  φ : ℕ → ℝ≥0
  f : ℕ → ℕ
  step_weight_le_one : ∀ i, φ i ≤ 1
  φ_one : ∀ i, 2 ≤ f i → φ i = 1

namespace StepBoxUnion
variable {g : IsScaledIntegral} (s : StepBoxUnion g)

def prefixAggregate : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range g.K, if m < s.f i then s.φ i * (g.encodedInput i).indicator 1 μ else 0

/-- Sums the interval indicators weighted by their step coefficients. -/
def stepWeightIntegrand (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.φ i : ℝ) * (g.encodedInput i).indicator 1 μ

def centeredRankIntegrand (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.f i : ℝ) * (g.encodedInput i).indicator 1 μ


end StepBoxUnion

/-- Bundles prime weights, interval endpoints, digit depth, size budgets, and approximation tolerances. -/
structure DigitApproximationScales where
  ω : PrimeWeightDistribution
  n : ℕ
  T : ℝ
  e : ℝ
  τ : ℝ
  G : ℝ
  lo : ℝ
  Y : ℝ
  has_bounded_filtration_support : ω.HasPrimeSupportInClosedInterval lo Y
  one_le_digit_depth : 1 ≤ n
  depth_mul_log_endpoint_le : n * Real.log Y ≤ T
  hundred_le_scale : 100 ≤ T
  scale_le_size_bound : T ≤ G
  entropy_drop_pos : 0 < e
  error_le_scale_bound : e ≤ 1 / T
  mismatch_tolerance_pos : 0 < τ
  mismatch_le_error_ratio_pow : τ ≤ (e / T) ^ 4
  weight_normalizer_ge_error_ratio : (G / e) ^ 20 ≤ ω.Λ



structure EquivariantLimitData (g : IsScaledIntegral) (L : ℕ) where
  rankProfile : ℕ → ℕ
  anti : Antitone rankProfile
  flat : ∀ i < L, rankProfile i = rankProfile 0
  zero : ∀ i, g.K ≤ i → rankProfile i = 0

namespace EquivariantLimitData
variable {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L)





end EquivariantLimitData


namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)



variable {sc : DigitApproximationScales} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]




end ShuktaAnalyticData

/-- Requires every digit weight to be constant on each logarithmic grid interval and vanish outside the grid. -/
def IsScaledIntegral.IsLogGridStepProfile (g : IsScaledIntegral) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, ∀ i < g.K, ∀ μ ∈ g.encodedInput i, ∀ μ' ∈ g.encodedInput i, a m μ = a m μ') ∧
    ∀ m μ, (∀ i < g.K, μ ∉ g.encodedInput i) → a m μ = 0

def StepBoxUnion.valuationFiltrationPairingSum {g : IsScaledIntegral} (S : StepBoxUnion g) (hi s : ℝ) (P : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range g.K).filter (fun i : ℕ => 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)),
    g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s

/-- Computes the square root of the entropy power bound plus the mismatch rate times the logarithmic size. -/
def entropyMismatchRadius (τ h : ℝ) : ℝ := Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h)

def matrixDefectLogSum (S : ℝ) : ℝ := S⁻¹ ^ 20


section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Requires a jointly uniform residue family and a coordinatewise probability bound for disagreement with the given reductions. -/
def IsApproximateUniformResidueFamily {m : ℕ} [NeZero m] (τ : ℝ) (E : σ → DigitSampleSpace → ZMod m) (V : σ → DigitSampleSpace → ℤ) : Prop :=
  IsLocallyUniform (fun o α => E α o) ∧ ∀ α, uniformEventProb (fun o => E α o ≠ reduceIntVariable m (V α) o) ≤ τ



namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)

/-- Box-convolves the digit filtrations of a finite family of residue variables. -/
def assembleDigitBox (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    (w.A.res P).M.F :=
  finsetBoxFold Finset.univ fun α => w.specialFiberDigitFiltration P n (a α) (E α)




end ShuktaAnalyticData
end Family


section

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

/-- Splits a modular representative in a complete block into its remainder and quotient and uses the supplied pair on the leftover block. -/
private def splitResidueWithFallback (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

/-- Encodes a residue and a bounded quotient as a single modular representative. -/
private def joinResidueQuotient (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
private theorem join_residue_quotient_lt (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
private theorem join_residue_quotient_val (c : ZMod m × Fin (q / m)) : (joinResidueQuotient c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold joinResidueQuotient
  rw [val_natCast, Nat.mod_eq_of_lt ((join_residue_quotient_lt c).trans_le (Nat.div_mul_le_self q m))]

private theorem split_residue_eq_iff_join {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = joinResidueQuotient c := by
  have hm := NeZero.pos m
  have hc1 := val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by simpa only [val_natCast] using congrArg (fun p : ZMod m × Fin (q / m) ↦ p.1.val) he
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [join_residue_quotient_val, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have := join_residue_quotient_val (q := q) c
    ext
    · apply ZMod.val_injective
      simp only [this, val_natCast, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    · simp only [this, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]

omit [NeZero m] in
private theorem card_complete_residue_blocks : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x ↦ ⟨x.1.val, x.2⟩
      invFun := fun i ↦ ⟨(i.val : ZMod q), by rw [val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x ↦ Subtype.ext (natCast_zmod_val x.1)
      right_inv := fun i ↦ Fin.ext (by simp only; rw [val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
private theorem card_incomplete_residue_block : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q ↦ x.val < q / m * m)
  rw [card_complete_residue_blocks, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

private theorem card_split_residue_fiber (c : ZMod m × Fin (q / m)) : Fintype.card {p // splitResidueWithFallback p = c} = q := by
  classical
  rw [Fintype.card_subtype, card_filter, ← univ_product_univ, sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if splitResidueWithFallback (x, u) = c then 1 else 0) =
      (if x = joinResidueQuotient c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), splitResidueWithFallback (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u ↦ by simp [splitResidueWithFallback, h]
      simp only [hx, split_residue_eq_iff_join h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have hSideCondition : x ≠ joinResidueQuotient c := by
        rintro rfl; exact h (by rw [join_residue_quotient_val]; exact join_residue_quotient_lt c)
      have hx : ∀ u : ZMod m × Fin (q / m), splitResidueWithFallback (x, u) = u := fun u ↦ by simp [splitResidueWithFallback, h]
      simp [hx, hSideCondition, h]
  rw [sum_congr rfl fun x _ ↦ hT x, sum_add_distrib, sum_ite_eq' univ]
  simp only [mem_univ, ite_true, sum_boole, card_incomplete_residue_block, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

/-- Applies the remainder and quotient split with a fallback separately to each coordinate. -/
private def splitResidueFamilyWithFallback {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => splitResidueWithFallback (p.1 α, p.2 α)

private theorem residue_family_split_uniform_fibers {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    HasEqualFiberSizes (splitResidueFamilyWithFallback (q := q) (m := m)) := by
  intro c
  let e : {p // splitResidueFamilyWithFallback (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // splitResidueWithFallback r = c α}) :=
    { toFun := fun p α ↦ ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r ↦ ⟨(fun α ↦ (r α).1.1, fun α ↦ (r α).1.2), funext fun α ↦ (r α).2⟩
      left_inv := fun p ↦ rfl
      right_inv := fun r ↦ rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_split_residue_fiber, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]


/-- A uniform family admits jointly uniform remainders and quotients that preserve independence from the side variable and recover each lift with bounded error. -/
theorem exists_uniform_remainder_quotient_split {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → DigitSampleSpace → ZMod (q α)}
    (hX : IsLocallyUniform fun o α => X α o) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {m : ℕ}
    [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → DigitSampleSpace → ZMod m) (Q : (α : σ) → DigitSampleSpace → Fin (q α / m)),
      IsLocallyUniform (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, uniformEventProb (fun o => liftModularBasisVector (X α) o ≠ liftModularBasisVector (E α) o + (m : ℤ) * ((Q α o : ℕ) : ℤ)) ≤ (m : ℝ) / q α := by
  classical
  obtain ⟨inputSupport, hIX⟩ := hX.1
  obtain ⟨sideVariableSupport, hOtherSupportDependence⟩ := integerNodeProjectiveConv
  have : Nonempty ((α : σ) → ZMod m × Fin (q α / m)) := ⟨fun α ↦ (0, ⟨0, Nat.div_pos (hm α) (NeZero.pos m)⟩)⟩
  obtain ⟨U, J, shift_scale_tendsto_atTop, hU, hFreshFallbackDependsOn⟩ := exists_fresh_uniform_block ((α : σ) → ZMod m × Fin (q α / m)) (inputSupport ∪ sideVariableSupport)
  have parts_disjoint := DigitProbabilityLemmas.depends_on_of_realizes_base_block hFreshFallbackDependsOn
  have hInputFallbackIndep : Indep (fun o α ↦ X α o) U :=
    indep_of_disjoint_coordinate_support hIX parts_disjoint (disjoint_of_subset_left subset_union_left shift_scale_tendsto_atTop)
  have hFallbackIndepOfJointInput : Indep U (commonRefinement (fun o α ↦ X α o) Z) :=
    indep_of_disjoint_coordinate_support parts_disjoint (DigitProbabilityLemmas.depends_on_pair_union hIX hOtherSupportDependence) shift_scale_tendsto_atTop.symm
  have hFallbackInputJointIndep : Indep (commonRefinement U (fun o α ↦ X α o)) Z := (Indep.box_assoc_on_compatible_points hFallbackIndepOfJointInput hXZ).1
  have hF : IsLocallyUniform (splitResidueFamilyWithFallback ∘ commonRefinement (fun o α ↦ X α o) U) := (locally_uniform_pair_iff.2 ⟨hX, hU, hInputFallbackIndep⟩).comp residue_family_split_uniform_fibers
  refine ⟨fun α o ↦ (splitResidueFamilyWithFallback ((fun α ↦ X α o), U o) α).1, fun α o ↦ (splitResidueFamilyWithFallback ((fun α ↦ X α o), U o) α).2,
    hF, ?_, ?_⟩
  · refine hFallbackInputJointIndep.mono ?_ (DigitProbabilityLemmas.determined_by_refl Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α ↦ X α o) = fun α ↦ X α o' := congrArg Prod.snd h
    simp only [h1, h2]
  · intro α
    refine (DigitProbability.uniform_event_prob_mono (B := fun o ↦ ¬ (X α o).val < q α / m * m) fun o ho hlt ↦ ho ?_).trans ?_
    · rw [DigitProbabilityLemmas.event_prob_of_locally_uniform ((locally_uniform_pi_iff.1 hX).1 α) fun x ↦ ¬ x.val < q α / m * m]
      unfold SharedLabelAssignment.uniformEventProb
      rw [ZMod.card]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h1 := Nat.mod_add_div (q α) m
      have h2 := Nat.mod_lt (q α) (NeZero.pos m)
      have h4 : q α / m * m = m * (q α / m) := Nat.mul_comm _ _
      convert (Nat.cast_le.2 (by omega : q α - q α / m * m ≤ m) : ((q α - q α / m * m : ℕ) : ℝ) ≤ m) using 2
      convert card_incomplete_residue_block (q := q α) (m := m)
    have he : splitResidueFamilyWithFallback ((fun α ↦ X α o), U o) α =
        (((X α o).val : ZMod m), ⟨(X α o).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
      simp [splitResidueFamilyWithFallback, splitResidueWithFallback, hlt]
    simp only [liftModularBasisVector, he, val_natCast]
    exact_mod_cast (Nat.mod_add_div (X α o).val m).symm

end

def fanoBound (τ T : ℝ) : ℝ := √(Real.binEntropy τ + τ * T)




theorem IsScaledIntegral.disjoint_log_grid_intervals (g : IsScaledIntegral) {i j : ℕ} (h : i ≠ j) : Disjoint (g.encodedInput i) (g.encodedInput j) := by
  simpa [IsScaledIntegral.encodedInput, Function.onFun] using (Monotone.pairwise_disjoint_on_Ioc_succ (f := fun i : ℕ ↦ g.β * exp (i * g.η))
    fun a b hab ↦ mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) g.log_step_pos.le)) g.base_scale_pos.le) h








def backwardAverageProfile (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (AdjacentProfileAveraging.backwardAverageProfile (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def forwardAverageProfile (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (AdjacentProfileAveraging.forwardAverageProfile e (fun j => (om j μ : ℝ)) i).toNNReal


def geometricIteration (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => (AdjacentProfileAveraging.geometricIteration (γ μ) e N i).toNNReal

end

/-- Caps the ratio of the positive part of the input to the scale at one. -/
def cappedScaleRatio (t μ : ℝ) : ℝ := min 1 (max μ 0 / t)

/-- Divides the positive part of the input by the given scale. -/
def positiveScaleRatio (lam μ : ℝ) : ℝ := max μ 0 / lam

/-- Computes the backward profile increment using the capped short-scale ratio and the positive long-scale ratio. -/
def adjacentProfileIncrement (t lam μ : ℝ) : ℝ := 2 * cappedScaleRatio t μ - 1 - 2 * positiveScaleRatio lam μ



namespace PrimeWeightDistribution
variable (ω : PrimeWeightDistribution)










end PrimeWeightDistribution

section

variable {Γ Δ : Type}



end


/-- Collects the three tensor coordinate indices used to construct the base and difference variables. -/
def tripleTensorSupport (H N' : ℕ) : Finset RichIndex := {digitCoordinate H 0, digitCoordinate N' 1, digitCoordinate N' 2}


namespace PointwiseShiftProfile
open ShiftedProfileRecurrence

section

variable {e S : ℝ} {n i₀ : ℕ}

section Point

variable {x y : ℝ} {w : ℕ → ℝ}

theorem cutoff_le_total_depth (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) : i₀ + 3 ≤ n := by
  have := H.depth_ge_cutoff_add_error_margin
  have : 0 < 1 / (2 * e) := by have := H.entropy_drop_pos; positivity
  exact_mod_cast (by linarith : (i₀ : ℝ) + 3 ≤ n)

theorem local_scale_factor_zero_at_depth (H : IsAdmissible e x y w n i₀) {i : ℕ} (hi : n ≤ i) : localScaleFactor e x y w i = 0 := by
  unfold localScaleFactor
  rw [(shift_budget_antitone_and_zero_tail H).2 i (by omega)]
  split_ifs
  · rfl
  · exact min_eq_left H.scale_ratio_pos.le

theorem lower_shift_zero_at_depth (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ShiftedProfileRecurrence.q e x y w n i = 0 := by
  unfold q
  rw [local_scale_factor_zero_at_depth H hi, Ioo_eq_empty (show ¬ i < n by omega), sum_empty, add_zero]

theorem upper_shift_zero_at_depth (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ShiftedProfileRecurrence.p e x y w n i = 0 := by
  unfold p ShiftedProfileRecurrence.matrixDefectLogSum
  rw [lower_shift_zero_at_depth H hi, local_scale_factor_zero_at_depth H hi, (shift_budget_antitone_and_zero_tail H).2 i (by omega)]
  norm_num

theorem backward_average_zero_at_depth (γ : ℝ) (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : AdjacentProfileAveraging.backwardAverageProfile γ e w i = 0 := by
  unfold AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating
  rw [if_neg (show ¬ i = 0 by omega), hz (i - 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem forward_average_zero_at_depth (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : AdjacentProfileAveraging.forwardAverageProfile e w i = 0 := by
  unfold AdjacentProfileAveraging.forwardAverageProfile
  rw [hz (i + 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem backward_average_succ_le (γ : ℝ) (hw : Antitone w) (i : ℕ) :
    AdjacentProfileAveraging.backwardAverageProfile γ e w (i + 1) ≤ AdjacentProfileAveraging.backwardAverageProfile γ e w i := by
  unfold AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating
  rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  refine max_le_max ?_ le_rfl
  split_ifs with h
  · subst h; linarith [hw (Nat.zero_le 1), le_max_right γ 0]
  · linarith [hw (show i - 1 ≤ i + 1 by omega)]

theorem forward_average_succ_le (hw : Antitone w) (i : ℕ) : AdjacentProfileAveraging.forwardAverageProfile e w (i + 1) ≤ AdjacentProfileAveraging.forwardAverageProfile e w i := by
  unfold AdjacentProfileAveraging.forwardAverageProfile
  exact max_le_max (by linarith [hw (Nat.le_succ i), hw (Nat.le_succ (i + 1))]) le_rfl

theorem backward_average_le_weight_bound_add_one (γ : ℝ) (hγ : γ ≤ 1) (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    AdjacentProfileAveraging.backwardAverageProfile γ e w i ≤ S + 1 := by
  unfold AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating
  split_ifs <;> exact max_le (by linarith [hS 0, hS i, hS (i - 1), max_le hγ zero_le_one]) (by linarith [hS 0])

theorem forward_average_le_weight_bound_add_one (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    AdjacentProfileAveraging.forwardAverageProfile e w i ≤ S + 1 := by
  unfold AdjacentProfileAveraging.forwardAverageProfile
  exact max_le (by linarith [hS i, hS (i + 1)]) (by linarith [hS 0])

theorem upper_envelope_zero_at_depth (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ShiftedProfileRecurrence.upperShiftEnvelope e x y w n i = 0 := by
  unfold upperShiftEnvelope backwardShiftAverage
  simp [upper_shift_zero_at_depth H hi, backward_average_zero_at_depth _ H.entropy_drop_pos H.weight_profile_zero_tail (cutoff_le_total_depth H) hi,
    local_scale_factor_zero_at_depth H hi]

theorem lower_envelope_zero_at_depth (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) {i : ℕ} (hi : n ≤ i) : ShiftedProfileRecurrence.lowerShiftEnvelope e x y w n i = 0 := by
  unfold lowerShiftEnvelope forwardShiftAverage
  simp [lower_shift_zero_at_depth H hi, forward_average_zero_at_depth H.entropy_drop_pos H.weight_profile_zero_tail (cutoff_le_total_depth H) hi,
    local_scale_factor_zero_at_depth H hi]

theorem upper_shift_succ_le (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    ShiftedProfileRecurrence.p e x y w n (i + 1) ≤ ShiftedProfileRecurrence.p e x y w n i :=
  (shift_bounds_interlace H i).2.2.2.trans (shift_bounds_interlace H i).2.1

theorem lower_shift_succ_comparison (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    ShiftedProfileRecurrence.q e x y w n (i + 1) ≤ ShiftedProfileRecurrence.q e x y w n i :=
  (shift_bounds_interlace H (i + 1)).2.1.trans (shift_bounds_interlace H i).2.2.2

theorem upper_interlaced_succ_comparison (H : IsAdmissible e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    upperInterlacedProfile e x y w n (i + 1) ≤ upperInterlacedProfile e x y w n i :=
  (interlaced_profiles_order H i (by omega)).2.2.2.trans (interlaced_profiles_order H i (by omega)).2.2.1

theorem lower_interlaced_succ_le (H : IsAdmissible e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    lowerInterlacedProfile e x y w n (i + 1) ≤ lowerInterlacedProfile e x y w n i :=
  (interlaced_profiles_order H (i + 1) hi).2.2.1.trans (interlaced_profiles_order H i (by omega)).2.2.2

theorem upper_raw_le_budget (H : IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) : a' e x y w n i ≤ S + 1 + n := by
  have := shift_bounds_interlace H i
  unfold a'
  linarith [hS i]

theorem depth_le_weight_budget_sum (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) : (n : ℝ) ≤ S + 1 + n := by
  linarith [H.weight_profile_nonneg 0, hS 0]

theorem weight_budget_sum_nonneg (H : IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) : 0 ≤ S + 1 + n :=
  (Nat.cast_nonneg n).trans (depth_le_weight_budget_sum H hS)

theorem upper_interlaced_le_budget (H : IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    upperInterlacedProfile e x y w n i ≤ S + 1 + n :=
  (show upperInterlacedProfile e x y w n i ≤ a' e x y w n i by cases i; exacts [le_rfl, min_le_left _ _]).trans (upper_raw_le_budget H hS i)

theorem upper_envelope_succ_comparison (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    ShiftedProfileRecurrence.upperShiftEnvelope e x y w n (i + 1) ≤ max (ShiftedProfileRecurrence.upperShiftEnvelope e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (interlaced_sub_error_eq_envelopes H (i + 1) hi).1, ← (interlaced_sub_error_eq_envelopes H i (by omega)).1]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (upper_interlaced_succ_comparison H hi) _) le_rfl)
  · rw [upper_envelope_zero_at_depth H hi]
    exact le_max_right _ _

theorem lower_envelope_succ_le_max_zero (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    ShiftedProfileRecurrence.lowerShiftEnvelope e x y w n (i + 1) ≤ max (ShiftedProfileRecurrence.lowerShiftEnvelope e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (interlaced_sub_error_eq_envelopes H (i + 1) hi).2, ← (interlaced_sub_error_eq_envelopes H i (by omega)).2]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (lower_interlaced_succ_le H hi) _) le_rfl)
  · rw [lower_envelope_zero_at_depth H hi]
    exact le_max_right _ _

theorem upper_envelope_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    ShiftedProfileRecurrence.upperShiftEnvelope e x y w n i ≤ S + 1 + n := by
  rcases lt_or_ge i n with hi | hi
  · rw [← (interlaced_sub_error_eq_envelopes H i hi).1]
    exact max_le (by unfold halfPlusError; linarith [H.entropy_drop_pos, upper_interlaced_le_budget H hS i]) (weight_budget_sum_nonneg H hS)
  · rw [upper_envelope_zero_at_depth H hi]
    exact weight_budget_sum_nonneg H hS

theorem lower_envelope_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    ShiftedProfileRecurrence.lowerShiftEnvelope e x y w n i ≤ S + 1 + n := by
  rcases lt_or_ge i n with hi | hi
  · rw [← (interlaced_sub_error_eq_envelopes H i hi).2]
    exact max_le (by unfold halfPlusError; linarith [H.entropy_drop_pos, upper_interlaced_le_budget H hS i, (interlaced_profiles_order H i hi).2.2.1])
      (weight_budget_sum_nonneg H hS)
  · rw [lower_envelope_zero_at_depth H hi]
    exact weight_budget_sum_nonneg H hS

theorem truncated_upper_interlaced_succ_le (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then ShiftedProfileRecurrence.upperInterlacedProfile e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then ShiftedProfileRecurrence.upperInterlacedProfile e x y w n i - 1 / 2 else 0) 0 := by
  split_ifs with h <;> first | omega | exact le_max_right _ _ | exact le_max_of_le_left (by linarith [upper_interlaced_succ_comparison H h])

theorem truncated_lower_interlaced_succ_le (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then ShiftedProfileRecurrence.lowerInterlacedProfile e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then ShiftedProfileRecurrence.lowerInterlacedProfile e x y w n i - 1 / 2 else 0) 0 := by
  split_ifs with h <;> first | omega | exact le_max_right _ _ | exact le_max_of_le_left (by linarith [lower_interlaced_succ_le H h])

theorem truncated_lower_raw_succ_le (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then ShiftedProfileRecurrence.c' e x y w n (i + 1) else 0) ≤
      max (if i < n then ShiftedProfileRecurrence.c' e x y w n i else 0) 0 := by
  split_ifs <;> first | omega | exact le_max_right _ _ |
    exact le_max_of_le_left (by unfold c'; linarith [upper_shift_succ_le H i, H.weight_profile_antitone (Nat.le_succ i)])

theorem truncated_upper_raw_succ_le (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (i : ℕ) :
    (if i + 1 ≤ n then ShiftedProfileRecurrence.a' e x y w n (i + 1) else 0) ≤
      max (if i ≤ n then ShiftedProfileRecurrence.a' e x y w n i else 0) 0 := by
  split_ifs <;> first | omega | exact le_max_right _ _ |
    exact le_max_of_le_left (by unfold a'; linarith [lower_shift_succ_comparison H i, H.weight_profile_antitone (Nat.le_succ i)])

theorem truncated_upper_interlaced_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then ShiftedProfileRecurrence.upperInterlacedProfile e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  split_ifs <;> linarith [upper_interlaced_le_budget H hS i, weight_budget_sum_nonneg H hS]

theorem truncated_lower_interlaced_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then ShiftedProfileRecurrence.lowerInterlacedProfile e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  split_ifs with hi
  · linarith [upper_interlaced_le_budget H hS i, (interlaced_profiles_order H i hi).2.2.1]
  · exact weight_budget_sum_nonneg H hS

theorem truncated_lower_raw_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then ShiftedProfileRecurrence.c' e x y w n i else 0) ≤ S + 1 + n := by
  split_ifs
  · unfold c'; linarith [hS i, (shift_bounds_interlace H i).2.2.1]
  · exact weight_budget_sum_nonneg H hS

theorem truncated_upper_raw_le_budget (H : ShiftedProfileRecurrence.IsAdmissible e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i ≤ n then ShiftedProfileRecurrence.a' e x y w n i else 0) ≤ S + 1 + n := by
  split_ifs <;> linarith [upper_raw_le_budget H hS i, weight_budget_sum_nonneg H hS]

end Point

end

variable {e : ℝ} {n : ℕ}

section MeasurableProfileParameters

variable {A P : ℝ → ℝ} {W : ℝ → ℕ → ℝ}

theorem measurable_shift_budget (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.T e (A μ) (P μ) (W μ) i := by
  induction i with
  | zero =>
    simp only [T, initialShiftCap]
    exact (measurable_const.min ((measurable_const.sub hA).add hP)).min
      (((hW 0).add_const _).sub_const _)
  | succ i ih =>
    simp only [T]
    exact measurable_const.max ((ih.min (((hW _).add_const _).sub_const _)).min
      (((ih.add (hW i)).add (hW _)).sub_const _))

theorem measurable_local_scale_factor (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.localScaleFactor e (A μ) (P μ) (W μ) i := by
  have hT : Measurable fun μ ↦ T e (A μ) (P μ) (W μ) i := measurable_shift_budget hA hP hW i
  unfold localScaleFactor
  exact Measurable.ite (measurableSet_lt (hA.sub hP) hT) hT (hT.min hP)

theorem measurable_lower_shift (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.q e (A μ) (P μ) (W μ) n i := by
  unfold q
  exact (measurable_local_scale_factor hA hP hW i).add
    (measurable_sum _ fun l _ ↦ (measurable_shift_budget hA hP hW l).add (measurable_local_scale_factor hA hP hW l))

theorem measurable_upper_shift (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.p e (A μ) (P μ) (W μ) n i := by
  unfold p ShiftedProfileRecurrence.matrixDefectLogSum
  exact (measurable_lower_shift hA hP hW i).add ((measurable_shift_budget hA hP hW i).sub (measurable_local_scale_factor hA hP hW i))

theorem measurable_upper_raw_profile (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.a' e (A μ) (P μ) (W μ) n i := by
  unfold a'
  exact ((hW i).add_const 1).add (measurable_lower_shift hA hP hW i)

theorem measurable_lower_raw_profile (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.c' e (A μ) (P μ) (W μ) n i := by
  unfold c'
  exact (hW i).add (measurable_upper_shift hA hP hW i)

theorem measurable_upper_interlaced_profile (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.upperInterlacedProfile e (A μ) (P μ) (W μ) n i := by
  cases i with
  | zero =>
    simp only [upperInterlacedProfile]
    exact measurable_upper_raw_profile hA hP hW 0
  | succ i =>
    simp only [upperInterlacedProfile, slopeMoment]
    exact (measurable_upper_raw_profile hA hP hW _).min (((measurable_upper_raw_profile hA hP hW _).add (measurable_lower_raw_profile hA hP hW i)).div_const 2)

theorem measurable_lower_interlaced_profile (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.lowerInterlacedProfile e (A μ) (P μ) (W μ) n i := by
  unfold lowerInterlacedProfile slopeMoment
  exact (measurable_lower_raw_profile hA hP hW i).max (((measurable_upper_raw_profile hA hP hW _).add (measurable_lower_raw_profile hA hP hW i)).div_const 2)

theorem measurable_backward_shift_average (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.backwardShiftAverage e (A μ) (P μ) (W μ) i := by
  unfold backwardShiftAverage AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating restrictedIdentityWeight
  exact (((((Measurable.ite (MeasurableSet.const (i = 0))
    ((hW 0).add ((((hA.const_mul 2).sub_const 1).sub (hP.const_mul 2)).max measurable_const))
    (hW (i - 1))).add (hW i)).div_const 2).sub_const e).max measurable_const)

theorem measurable_upper_shift_envelope (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.upperShiftEnvelope e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ ↦ backwardShiftAverage e (A μ) (P μ) (W μ) i := measurable_backward_shift_average hA hP hW i
  unfold upperShiftEnvelope
  exact ((measurable_upper_shift hA hP hW i).add hb).add (measurable_local_scale_factor hA hP hW i)

theorem measurable_lower_shift_envelope (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ShiftedProfileRecurrence.lowerShiftEnvelope e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ ↦ forwardShiftAverage e (W μ) i := by
    unfold forwardShiftAverage AdjacentProfileAveraging.forwardAverageProfile
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const
  unfold lowerShiftEnvelope
  exact ((measurable_lower_shift hA hP hW i).add hb).sub (measurable_local_scale_factor hA hP hW i)

end MeasurableProfileParameters

end PointwiseShiftProfile
end ShuktaAnalysis
end
end
end
@[expose] public section
noncomputable section
namespace ShuktaAnalysis

namespace ShiftDigitProfiles
open MeasureTheory ShiftedProfileRecurrence ShuktaAnalysis.PointwiseShiftProfile
open scoped NNReal

/-- Caps the nonnegative ratio to the short scale at one. -/
def shortScaleRatio (t μ : ℝ) : ℝ := cappedScaleRatio t μ

/-- Takes the positive part of the input and divides it by the long scale. -/
def longScaleRatio (lam μ : ℝ) : ℝ := positiveScaleRatio lam μ

/-- Evaluates a nonnegative digit profile at a fixed scale and regards the resulting sequence as real-valued. -/
def realProfileSlice (om : ℕ → ℝ → ℝ≥0) (μ : ℝ) : ℕ → ℝ := fun j => (om j μ : ℝ)

def integerStep (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if 0 < μ then (f e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) i).toNNReal else 0

def pS (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω => ShiftedProfileRecurrence.p e al longScaleRatio ω n) t lam e om

/-- Lifts the lower pointwise shift to a nonnegative digit profile. -/
def lowerShiftDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω => ShiftedProfileRecurrence.q e al longScaleRatio ω n) t lam e om

/-- Lifts the upper pointwise shift envelope to a nonnegative digit profile. -/
def upperEnvelopeDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω => ShiftedProfileRecurrence.upperShiftEnvelope e al longScaleRatio ω n) t lam e om

/-- Lifts the lower pointwise shift envelope to a nonnegative digit profile. -/
def lowerEnvelopeDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω => ShiftedProfileRecurrence.lowerShiftEnvelope e al longScaleRatio ω n) t lam e om

/-- Takes the positive part of the upper interlaced value minus one half below the digit depth. -/
def upperInterlacedDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω i => if i < n then ShiftedProfileRecurrence.upperInterlacedProfile e al longScaleRatio ω n i - 1 / 2 else 0) t lam e om

/-- Takes the positive part of the lower interlaced value minus one half below the digit depth. -/
def lowerInterlacedDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω i => if i < n then ShiftedProfileRecurrence.lowerInterlacedProfile e al longScaleRatio ω n i - 1 / 2 else 0) t lam e om

/-- Lifts the upper raw shifted profile and truncates it after the digit depth. -/
def upperRawDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω i => if i ≤ n then ShiftedProfileRecurrence.a' e al longScaleRatio ω n i else 0) t lam e om

/-- Extends the lower raw shifted profile by zero at and beyond the digit depth. -/
def lowerRawDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω i => if i < n then ShiftedProfileRecurrence.c' e al longScaleRatio ω n i else 0) t lam e om

/-- Bundles positive scales, error bounds, a sufficient digit depth, and the bounds on the profile and its consecutive differences. -/
structure HasShiftProfileConditions (t lam e S : ℝ) (k i₀ n : ℕ) (om : ℕ → ℝ → ℝ≥0) : Prop where
  interval_scale_pos : 0 < t
  k_pos : 1 ≤ k
  long_scale_eq_count_mul_short : lam = k * t
  entropy_drop_pos : 0 < e
  error_le_scale_bound : e ≤ 1 / 4
  depth_ge_cutoff_add_error_margin : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n
  prefixAggregate : IsBoundedDecreasingDigitProfile i₀ om
  profile_height_le_scale : ∀ i μ, (om i μ : ℝ) ≤ S
  profile_le_succ_add_increment : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (adjacentProfileIncrement t lam μ) 0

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

/-- At each positive scale, the digit profile conditions give the recurrence's pointwise hypotheses. -/
theorem pointwise_shift_conditions_of_profile (h : HasShiftProfileConditions t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    ShiftedProfileRecurrence.IsAdmissible e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ :=
  ⟨h.entropy_drop_pos, h.error_le_scale_bound, le_min zero_le_one (div_nonneg (le_max_right _ _) h.interval_scale_pos.le),
    min_le_left _ _, div_pos (lt_max_of_lt_left hμ) (long_scale_pos h), fun i => (om i μ).2,
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.prefixAggregate.2.2.1 i μ),
    fun i hi => by simp [realProfileSlice, h.prefixAggregate.2.2.2 i hi],
    fun i => h.profile_le_succ_add_increment i μ, h.depth_ge_cutoff_add_error_margin⟩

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

/-- At positive scales the lifted digit profiles agree with their pointwise recurrence values over the corresponding index ranges. -/
theorem coe_shift_digit_profiles_eq_pointwise (h : HasShiftProfileConditions t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (pS t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.p e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i ∧
    (lowerShiftDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.q e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i ∧
    (i < n → (upperEnvelopeDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.upperShiftEnvelope e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i ∧
      (lowerEnvelopeDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.lowerShiftEnvelope e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i ∧
      (upperInterlacedDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.upperInterlacedProfile e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i - 1 / 2 ∧
      (lowerInterlacedDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.lowerInterlacedProfile e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i - 1 / 2 ∧
      (lowerRawDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.c' e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i) ∧
    (i ≤ n → (upperRawDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.a' e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i) := by
  have H := pointwise_shift_conditions_of_profile h hμ
  obtain ⟨h1, h4, -, -⟩ := shift_bounds_interlace H i
  have := H.weight_profile_nonneg i
  simp only [pS, lowerShiftDigitProfile, upperEnvelopeDigitProfile, lowerEnvelopeDigitProfile, upperInterlacedDigitProfile,
    lowerInterlacedDigitProfile, lowerRawDigitProfile, upperRawDigitProfile, integerStep, if_pos hμ, Real.coe_toNNReal']
  refine ⟨max_eq_left (by linarith), max_eq_left h1, fun hi => ?_, fun hi => ?_⟩ <;> simp only [if_pos hi]
  · obtain ⟨hX, hY, -, -⟩ := interlaced_profiles_order H i hi
    obtain ⟨h2, h3⟩ := interlaced_sub_error_eq_envelopes H i hi
    refine ⟨max_eq_left (h2 ▸ le_max_right _ _), max_eq_left (h3 ▸ le_max_right _ _), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by unfold c'
                                                 linarith)⟩
  grind [a']

/-- The upper and lower shifts and their envelopes are bounded decreasing profiles at the given digit depth. -/
theorem shift_envelopes_bounded_decreasing (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    IsBoundedDecreasingDigitProfile n (pS t lam e om n) ∧ IsBoundedDecreasingDigitProfile n (lowerShiftDigitProfile t lam e om n) ∧ IsBoundedDecreasingDigitProfile n (upperEnvelopeDigitProfile t lam e om n) ∧
      IsBoundedDecreasingDigitProfile n (lowerEnvelopeDigitProfile t lam e om n) :=
  ⟨bounded_decreasing_integer_step n h measurable_upper_shift
      (fun H hS i => (shift_bounds_interlace H i).2.2.1.trans (depth_le_weight_budget_sum H hS))
      (fun H i => le_max_of_le_left (upper_shift_succ_le H i)) upper_shift_zero_at_depth,
    bounded_decreasing_integer_step n h measurable_lower_shift
      (fun H hS i => ((shift_bounds_interlace H i).2.1.trans (shift_bounds_interlace H i).2.2.1).trans (depth_le_weight_budget_sum H hS))
      (fun H i => le_max_of_le_left (lower_shift_succ_comparison H i)) lower_shift_zero_at_depth,
    bounded_decreasing_integer_step n h measurable_upper_shift_envelope upper_envelope_le_budget upper_envelope_succ_comparison
      upper_envelope_zero_at_depth,
    bounded_decreasing_integer_step n h measurable_lower_shift_envelope lower_envelope_le_budget lower_envelope_succ_le_max_zero
      lower_envelope_zero_at_depth⟩

/-- The raw and interlaced digit profiles are bounded and decreasing with the specified tail cutoffs. -/
theorem interlaced_digit_profiles_bounded (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    IsBoundedDecreasingDigitProfile n (upperInterlacedDigitProfile t lam e om n) ∧ IsBoundedDecreasingDigitProfile n (lowerInterlacedDigitProfile t lam e om n) ∧ IsBoundedDecreasingDigitProfile n (lowerRawDigitProfile t lam e om n) ∧
      IsBoundedDecreasingDigitProfile (n + 1) (upperRawDigitProfile t lam e om n) :=
  ⟨bounded_decreasing_integer_step n h (fun hA hP hW i => Measurable.ite (.const _) ((measurable_upper_interlaced_profile hA hP hW i).sub_const _)
      measurable_const) truncated_upper_interlaced_le_budget truncated_upper_interlaced_succ_le fun _ _ hi => if_neg (by omega),
    bounded_decreasing_integer_step n h (fun hA hP hW i => Measurable.ite (.const _) ((measurable_lower_interlaced_profile hA hP hW i).sub_const _)
      measurable_const) truncated_lower_interlaced_le_budget truncated_lower_interlaced_succ_le fun _ _ hi => if_neg (by omega),
    bounded_decreasing_integer_step n h (fun hA hP hW i => Measurable.ite (.const _) (measurable_lower_raw_profile hA hP hW i) measurable_const)
      truncated_lower_raw_le_budget truncated_lower_raw_succ_le fun _ _ hi => if_neg (by omega),
    bounded_decreasing_integer_step (n + 1) h (fun hA hP hW i => Measurable.ite (.const _) (measurable_upper_raw_profile hA hP hW i) measurable_const)
      truncated_upper_raw_le_budget truncated_upper_raw_succ_le fun _ _ hi => if_neg (by omega)⟩

theorem shift_averages_bounded_decreasing (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    IsBoundedDecreasingDigitProfile n (ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om) ∧ IsBoundedDecreasingDigitProfile n (ShuktaAnalysis.forwardAverageProfile e om) := by
  obtain ⟨hA, hP, hW⟩ := measurable_shift_profile_parameters h
  have he := h.entropy_drop_pos
  have hn := cutoff_le_total_depth (pointwise_shift_conditions_of_profile h one_pos)
  have hanti : ∀ μ, Antitone (realProfileSlice om μ) := fun μ =>
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.prefixAggregate.2.2.1 i μ)
  have hz : ∀ μ i, i₀ ≤ i → realProfileSlice om μ i = 0 := fun μ i hi => by simp [realProfileSlice, h.prefixAggregate.2.2.2 i hi]
  have hS := fun μ i => h.profile_height_le_scale i μ
  refine ⟨⟨fun i => (measurable_backward_shift_average hA hP hW i).real_toNNReal, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi => ?_⟩, ⟨fun i => ?_, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩⟩
  · exact Real.toNNReal_le_toNNReal (backward_average_le_weight_bound_add_one _ (adjacent_profile_increment_le_one h μ) he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (backward_average_succ_le _ (hanti μ) i)
  · funext μ
    simp only [ShuktaAnalysis.backwardAverageProfile, Pi.zero_apply]
    rw [backward_average_zero_at_depth (w := fun j => (om j μ : ℝ)) _ he (hz μ) hn hi, Real.toNNReal_zero]
  · exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const |>.real_toNNReal
  · exact Real.toNNReal_le_toNNReal (forward_average_le_weight_bound_add_one he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (forward_average_succ_le (hanti μ) i)
  · funext μ
    simp only [ShuktaAnalysis.forwardAverageProfile, Pi.zero_apply]
    rw [forward_average_zero_at_depth (w := fun j => (om j μ : ℝ)) he (hz μ) hn hi, Real.toNNReal_zero]

theorem coe_shift_averages_eq_pointwise (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) :
    (ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om i μ : ℝ) = ShiftedProfileRecurrence.backwardShiftAverage e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) i ∧
      (ShuktaAnalysis.forwardAverageProfile e om i μ : ℝ) = ShiftedProfileRecurrence.forwardShiftAverage e (realProfileSlice om μ) i :=
  ⟨Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal _ (le_max_right _ _)⟩

/-- The upper and lower shifts, clipped averages, and interlaced profiles all satisfy the common height budget. -/
theorem shift_digit_profiles_le_budget (h : HasShiftProfileConditions t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lowerShiftDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (upperEnvelopeDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lowerEnvelopeDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (upperInterlacedDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lowerInterlacedDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (upperRawDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lowerRawDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om i μ : ℝ) ≤ S + n + 2 ∧ (ShuktaAnalysis.forwardAverageProfile e om i μ : ℝ) ≤ S + n + 2 := by
  have hS := (h.profile_height_le_scale · μ)
  have hw0 := (om 0 μ).2
  refine ⟨coe_integer_step_le_of_bound h fun H hS i => (shift_bounds_interlace H i).2.2.1.trans (depth_le_weight_budget_sum H hS),
    coe_integer_step_le_of_bound h fun H hS i => ((shift_bounds_interlace H i).2.1.trans (shift_bounds_interlace H i).2.2.1).trans
      (depth_le_weight_budget_sum H hS),
    coe_integer_step_le_of_bound h upper_envelope_le_budget, coe_integer_step_le_of_bound h lower_envelope_le_budget,
    coe_integer_step_le_of_bound h truncated_upper_interlaced_le_budget, coe_integer_step_le_of_bound h truncated_lower_interlaced_le_budget,
    coe_integer_step_le_of_bound h truncated_upper_raw_le_budget, coe_integer_step_le_of_bound h truncated_lower_raw_le_budget,
    (coe_shift_averages_eq_pointwise t lam e om i μ).1.trans_le
      ((backward_average_le_weight_bound_add_one _ (adjacent_profile_increment_le_one h μ) h.entropy_drop_pos hS hw0 i).trans (by linarith)),
    (coe_shift_averages_eq_pointwise t lam e om i μ).2.trans_le
      ((forward_average_le_weight_bound_add_one h.entropy_drop_pos hS hw0 i).trans (by linarith))⟩

end ShiftDigitProfiles

namespace ShiftProfilePairing
open MeasureTheory Shukta Shukta.DigitFiltrations
open scoped NNReal

/-- Requires a real function to be measurable and uniformly bounded in absolute value. -/
def IsBoundedMeasurableReal (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ μ, |f μ| ≤ C

variable {f g : ℝ → ℝ}

theorem IsBoundedMeasurableReal.add (hf : IsBoundedMeasurableReal f) (hg : IsBoundedMeasurableReal g) : IsBoundedMeasurableReal (fun μ => f μ + g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun μ => (abs_add_le _ _).trans (add_le_add (hC μ) (hD μ))⟩

theorem IsBoundedMeasurableReal.subtractProfiles (hf : IsBoundedMeasurableReal f) (hg : IsBoundedMeasurableReal g) : IsBoundedMeasurableReal (fun μ => f μ - g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.sub hg, C + D, fun μ => ?_⟩
  grind

theorem IsBoundedMeasurableReal.mul (hf : IsBoundedMeasurableReal f) (hg : IsBoundedMeasurableReal g) : IsBoundedMeasurableReal (fun μ => f μ * g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.mul hg, C * D, fun μ => (abs_mul _ _).trans_le (mul_le_mul (hC μ) (hD μ) (abs_nonneg _) ((abs_nonneg _).trans (hC μ)))⟩

theorem IsBoundedMeasurableReal.const_mul_of_profile_bound (hf : IsBoundedMeasurableReal f) (c : ℝ) : IsBoundedMeasurableReal (fun μ => c * f μ) :=
  IsBoundedMeasurableReal.mul ⟨measurable_const, |c|, fun _ => le_rfl⟩ hf

theorem IsBoundedMeasurableReal.joinVal {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsBoundedMeasurableReal (F i)) :
    IsBoundedMeasurableReal (fun μ => ∑ i ∈ s, F i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, fun μ => by simp⟩
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsBoundedMeasurableReal.integrable_of_moment_or_weight {p : ℕ} [Fact p.Prime] (hf : IsBoundedMeasurableReal f) : Integrable f (logDigitMeasure p) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun μ => by simp_all)

theorem bounded_measurable_restrict_digit {p : ℕ} {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, γ μ ≤ B) :
    IsBoundedMeasurableReal (fun μ => (ShuktaAnalysis.restrictToDigitInterval p γ μ : ℝ)) := by
  refine ⟨measurable_coe_nnreal_real.comp (hm.indicator measurableSet_Ioo), B, fun μ => ?_⟩
  by_cases h : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p <;> simp [ShuktaAnalysis.restrictToDigitInterval, h, hB]

theorem integral_add_eq_integral_digit_add {p : ℕ} [Fact p.Prime] (hf : IsBoundedMeasurableReal f) (hg : IsBoundedMeasurableReal g) :
    (∫ μ, f μ ∂logDigitMeasure p) + ∫ μ, g μ ∂logDigitMeasure p = ∫ μ, f μ + g μ ∂logDigitMeasure p :=
  (integral_add hf.integrable_of_moment_or_weight hg.integrable_of_moment_or_weight).symm

theorem integral_sub_eq_integral_digit_sub {p : ℕ} [Fact p.Prime] (hf : IsBoundedMeasurableReal f) (hg : IsBoundedMeasurableReal g) :
    (∫ μ, f μ ∂logDigitMeasure p) - ∫ μ, g μ ∂logDigitMeasure p = ∫ μ, f μ - g μ ∂logDigitMeasure p :=
  (integral_sub hf.integrable_of_moment_or_weight hg.integrable_of_moment_or_weight).symm

theorem integrable_mul_of_flat_rep (p : ℕ) [Fact p.Prime] (c : ℝ) (f : ℝ → ℝ) :
    c * ∫ μ, f μ ∂logDigitMeasure p = ∫ μ, c * f μ ∂logDigitMeasure p :=
  (integral_const_mul c f).symm

theorem sum_integral_eq_digit_integral_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsBoundedMeasurableReal (F i)) :
    ∑ i ∈ s, ∫ μ, F i μ ∂logDigitMeasure p = ∫ μ, ∑ i ∈ s, F i μ ∂logDigitMeasure p :=
  (integral_finset_sum s fun i hi => (h i hi).integrable_of_moment_or_weight).symm

end ShiftProfilePairing

namespace ProjectiveNodeScores
open Polynomial Shukta Shukta.DigitFiltrations

section Field
variable {k : Type} [Field k]

/-- A coprime polynomial pair fixes a point when its fiber polynomial vanishes identically or has nonzero projective order there. -/
theorem projective_fixed_of_fiber_order {f g : k[X]} (h : IsCoprime f g) {v : OnePoint k}
    (statusFlagWeight : fiberEquationPolynomial v f g = 0 ∨ projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) ≠ 0) : evalProjectivePolynomialPair f g v = v := by
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff (polynomialPairNatDegree f g) = 0 := by
      rcases statusFlagWeight with statusFlagWeight | statusFlagWeight
      · simp_all
      · simp at statusFlagWeight
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [evalProjectivePolynomialPair, projectiveRatio, hf]
  | coe v =>
    have hScaleIdentity : g.eval v - v * f.eval v = 0 := by
      rcases statusFlagWeight with statusFlagWeight | statusFlagWeight
      · simpa using congrArg (Polynomial.eval v) statusFlagWeight
      simp_all
    have hf : f.eval v ≠ 0 := by
      intro hNonnegOrNonzero
      obtain ⟨u, w, huw⟩ := h
      simpa [hNonnegOrNonzero, show g.eval v = 0 by simp_all] using congrArg (Polynomial.eval v) huw
    show projectiveRatio _ _ = _
    rw [projectiveRatio, if_neg hf, sub_eq_zero.mp hScaleIdentity, mul_div_assoc, div_self hf, mul_one]

theorem node_pairing_eq_neg_of_moved_point {f g : k[X]} (h : IsCoprime f g) (a : ℕ) {v : OnePoint k}
    (statusFlagWeight : evalProjectivePolynomialPair f g v ≠ v) : valuation_node_pairing_bound a v v f g = -(a : ℤ) := by
  rw [UniformWeightBounds.node_score_eq_min_of_ne_zero a v v fun h0 => statusFlagWeight (projective_fixed_of_fiber_order h (.inl h0)),
    not_not.1 fun h1 => statusFlagWeight (projective_fixed_of_fiber_order h (.inr h1))]
  omega

open Classical in
/-- The diagonal node score is bounded by fixed-point weights minus moving-point weights and twice the polynomial pair degree. -/
theorem diagonal_score_le_signed_fixed_weights (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) :
    projectiveDiagonalNodeScore a N f g ≤ ∑ v ∈ N with evalProjectivePolynomialPair f g v = v, (a v : ℤ) - ∑ v ∈ N with evalProjectivePolynomialPair f g v ≠ v, (a v : ℤ) -
      2 * polynomialPairNatDegree f g := by
  unfold projectiveDiagonalNodeScore nodePairingScore
  rw [← Finset.sum_filter_add_sum_filter_not N (fun v => evalProjectivePolynomialPair f g v = v)]
  have h1 : ∑ v ∈ N with evalProjectivePolynomialPair f g v = v, valuation_node_pairing_bound (a v) (id v) (id v) f g ≤
      ∑ v ∈ N with evalProjectivePolynomialPair f g v = v, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => UniformWeightBounds.node_score_le_weight _ _ _ _ _
  have h2 : ∑ v ∈ N with ¬ evalProjectivePolynomialPair f g v = v, valuation_node_pairing_bound (a v) (id v) (id v) f g =
      ∑ v ∈ N with ¬ evalProjectivePolynomialPair f g v = v, -(a v : ℤ) :=
    Finset.sum_congr rfl fun v statusFlagWeight => node_pairing_eq_neg_of_moved_point h (a v) (Finset.mem_filter.mp statusFlagWeight).2
  simp_all

open Classical in
/-- A coprime projective polynomial pair other than the identity has at most its degree plus one fixed points. -/
theorem card_fixed_points_le_pair_degree_add_one (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hX : g ≠ f * X) :
    (N.filter fun v => evalProjectivePolynomialPair f g v = v).card ≤ polynomialPairNatDegree f g + 1 := by
  set D := polynomialPairNatDegree f g
  set q := g - f * X with hq
  have hq0 : q ≠ 0 := by positivity
  have := UniformWeightBounds.natDegree_left_le_pair_degree f g
  have := UniformWeightBounds.natDegree_right_le_pair_degree f g
  have hcoeff : ∀ M, D ≤ M → q.coeff (M + 1) = - f.coeff M := fun M hM => by
    rw [hq, coeff_sub, coeff_mul_X, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < M + 1), zero_sub]
  refine (Finset.card_eq_sum_ones _).trans_le ((Finset.sum_le_sum fun v hv => ?_).trans (UniformWeightBounds.sum_projective_order_le hq0 (by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]) _))
  have hfix := (Finset.mem_filter.mp hv).2
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff D = 0 := by
      by_contra hf
      have hl : evalProjectivePolynomialPair f g OnePoint.infty = projectiveRatio (f.coeff D) (g.coeff D) := rfl
      rw [hl, projectiveRatio, if_neg hf] at hfix
      simp_all
    have : q.natDegree ≤ D := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro M hM
      obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rcases Nat.eq_or_lt_of_le (by omega : D ≤ M) with hc | hc
      · simp_all
      · rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
    rw [UniformWeightBounds.projective_order_infty]
    omega
  | coe v =>
    have hl : evalProjectivePolynomialPair f g (v : OnePoint k) = projectiveRatio (f.eval v) (g.eval v) := rfl
    have hf : f.eval v ≠ 0 := fun h0 => by
      rw [hl, projectiveRatio, if_pos h0] at hfix
      simp_all
    rw [hl, projectiveRatio, if_neg hf, OnePoint.coe_eq_coe] at hfix
    exact (rootMultiplicity_pos hq0).2 (by simp [hq, IsRoot, ((div_eq_iff hf).mp hfix), mul_comm])

theorem fiber_identity_ne_of_pair_degree_zero {f g : k[X]} (h : IsCoprime f g) (hD : polynomialPairNatDegree f g = 0) : g ≠ f * X := by
  rintro rfl
  have := UniformWeightBounds.pair_degree_mul_X_pow_of_coprime (n := 1) (by simpa)
  simp_all

end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]

private theorem polynomial_frobenius_pow_eq_expand f (i : ℕ) : f ^ p ^ i = expand (ZMod p) (p ^ i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, ← ZMod.expand_card, ← expand_mul, mul_comm]

/-- A positive-degree coprime pair factors as common Frobenius powers of a coprime pair with nonzero Wronskian, preserving evaluation and scaling vanishing orders. -/
theorem exists_frobenius_root_pair {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomialPairNatDegree f g ≠ 0) :
    ∃ (r : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ r ∧ g = g₀ ^ p ^ r ∧ IsCoprime f₀ g₀ ∧
      wronskian f₀ g₀ ≠ 0 ∧ 1 ≤ polynomialPairNatDegree f₀ g₀ ∧ polynomialPairNatDegree f g = p ^ r * polynomialPairNatDegree f₀ g₀ ∧ evalProjectivePolynomialPair f g = evalProjectivePolynomialPair f₀ g₀ ∧
      ∀ v, projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) = p ^ r * projectiveVanishingOrder v (polynomialPairNatDegree f₀ g₀) (fiberEquationPolynomial v f₀ g₀) := by
  obtain ⟨r, f₀, g₀, rfl, rfl, h₀, hW⟩ := UniformWeightBounds.exists_separable_frobenius_root h hD
  have := UniformWeightBounds.wronskian_natDegree_add_two_le hW
  refine ⟨r, f₀, g₀, rfl, rfl, h₀, hW, by omega, UniformWeightBounds.pair_degree_pow _ _ _, ?_, UniformWeightBounds.line_order_frobenius_pow h₀ (by omega) r⟩
  rw [polynomial_frobenius_pow_eq_expand, polynomial_frobenius_pow_eq_expand, ScoreAsymptotics.pair_map_expand_prime_pow]

/-- For a coprime pair with nonzero Wronskian, the score of its Frobenius powers is bounded by the node count minus two times the power. -/
theorem score_frobenius_pow_le_card_sub_two (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) {r : ℕ}
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (hW : wronskian f₀ g₀ ≠ 0) :
    projectiveDiagonalNodeScore a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ((N.card : ℤ) - 2) * p ^ r := by
  have := UniformWeightBounds.wronskian_natDegree_add_two_le hW
  have hD : polynomialPairNatDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by
    rw [UniformWeightBounds.pair_degree_pow]
    exact (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos r) (by omega)).ne'
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ N) => show valuation_node_pairing_bound (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      (p : ℤ) ^ r * (projectiveVanishingOrder v (polynomialPairNatDegree f₀ g₀) (fiberEquationPolynomial v f₀ g₀) : ℤ) by
    simp 
    rw [UniformWeightBounds.node_score_eq_min_of_ne_zero _ _ v fun hl => hD (UniformWeightBounds.pair_degree_zero_of_line_form_zero h.pow hl),
      UniformWeightBounds.line_order_frobenius_pow h (by omega) r v, min_le_iff]
    grind
  have := Nat.cast_le (α := ℤ) |>.2 (UniformWeightBounds.sum_line_orders_le_of_wronskian_ne hW N)
  unfold projectiveDiagonalNodeScore nodePairingScore
  rw [← Finset.mul_sum] at hsum
  rw [UniformWeightBounds.pair_degree_pow]
  push_cast at hsum this ⊢
  have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ r := by positivity
  nlinarith

/-- The score of a Frobenius-powered polynomial pair is bounded by the total node weight less twice the scaled pair degree. -/
theorem score_frobenius_pow_le_weight_sum (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    (f₀ g₀ : (ZMod p)[X]) :
    projectiveDiagonalNodeScore a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ∑ v ∈ N, (a v : ℤ) - 2 * p ^ r * polynomialPairNatDegree f₀ g₀ := by
  unfold projectiveDiagonalNodeScore nodePairingScore
  rw [UniformWeightBounds.pair_degree_pow]
  push_cast
  linarith [Finset.sum_le_sum fun v (_ : v ∈ N) => UniformWeightBounds.node_score_le_weight (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r)]

/-- For a degree-one coprime pair, the score of its Frobenius powers is bounded by a sum of reflected weights with a degree penalty. -/
theorem score_frobenius_pow_le_of_degree_one (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (h1 : polynomialPairNatDegree f₀ g₀ = 1) :
    projectiveDiagonalNodeScore a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ∑ v ∈ N, min (a v : ℤ) (2 * p ^ r - a v) - 2 * p ^ r := by
  have hW : polynomialPairNatDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) = p ^ r := by
    simp_all [polynomialPairNatDegree]
  have hD : polynomialPairNatDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by rw [hW]
                                                                        exact (pow_pos (Fact.out : p.Prime).pos r).ne'
  unfold projectiveDiagonalNodeScore nodePairingScore
  rw [hW]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => ?_) _
  have ho := UniformWeightBounds.line_order_le_pair_degree h.pow hD v
  zify at ho
  simp 
  rw [UniformWeightBounds.node_score_eq_min_of_ne_zero _ _ v fun hl => hD (UniformWeightBounds.pair_degree_zero_of_line_form_zero h.pow hl), hW]
  simp_all

end Frobenius

end ProjectiveNodeScores
namespace ProjectiveNodeScores
open Polynomial Filter Topology Shukta Shukta.DigitFiltrations
open scoped NNReal

variable {p : ℕ} [Fact p.Prime]

/-- Sums the reflected node weights and subtracts the degree penalty of two. -/
def diagonalLimitScore (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  ∑ v ∈ N, (2 * min (ω v : ℝ) 1 - ω v) - 2

theorem one_X_pair_degree_eq_one : polynomialPairNatDegree (1 : (ZMod p)[X]) X = 1 := by
  simp [polynomialPairNatDegree]

theorem identity_fiber_vanishing_order_eq_one (v : OnePoint (ZMod p)) : projectiveVanishingOrder v 1 (fiberEquationPolynomial v (1 : (ZMod p)[X]) X) = 1 := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe c => simp [rootMultiplicity_X_sub_C_self]

/-- The score of the Frobenius power of the identity pair is the sum of reflected weights less twice the Frobenius scale. -/
theorem identity_frobenius_score_eq_sum_min (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (e : ℕ) :
    projectiveDiagonalNodeScore a N (1 ^ p ^ e) (X ^ p ^ e) = ∑ v ∈ N, min (a v : ℤ) (2 * p ^ e - a v) - 2 * p ^ e := by
  have hc : IsCoprime (1 : (ZMod p)[X]) X := isCoprime_one_left
  have hW : polynomialPairNatDegree ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) = p ^ e := by
    simp [polynomialPairNatDegree]
  have hO : ∀ v : OnePoint (ZMod p),
      projectiveVanishingOrder v (p ^ e) (fiberEquationPolynomial v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e)) = p ^ e := by
    intro v
    have h := UniformWeightBounds.line_order_frobenius_pow hc (by simp [one_X_pair_degree_eq_one]) e v
    rwa [hW, one_X_pair_degree_eq_one, identity_fiber_vanishing_order_eq_one, mul_one] at h
  simp only [projectiveDiagonalNodeScore, nodePairingScore, id]
  rw [Finset.sum_congr rfl fun v _ => UniformWeightBounds.node_score_eq_min_of_ne_zero (a v) v v ((fun v h0 =>
    pow_ne_zero e (Fact.out : p.Prime).ne_zero (hW ▸ UniformWeightBounds.pair_degree_zero_of_line_form_zero hc.pow h0)) v), hW]
  simp_all

theorem min_reflected_eq_twice_min_sub (w : ℝ) : min w (2 - w) = 2 * min w 1 - w := by
  grind

variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)

/-- Normalized diagonal scores of the expanded identity pair converge to the diagonal limit score. -/
theorem tendsto_normalized_identity_score :
    Tendsto (fun e => (projectiveDiagonalNodeScore (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) atTop
      (𝓝 (diagonalLimitScore N ω)) := by
  have hFunctionEquality : (fun e => (projectiveDiagonalNodeScore (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) =
      fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2 := by
    funext e
    have hq : (0 : ℝ) < (p : ℝ) ^ e := ScoreAsymptotics.prime_pow_real_pos e
    rw [map_one, expand_X, ← one_pow (p ^ e), identity_frobenius_score_eq_sum_min]
    push_cast
    rw [sub_div, Finset.sum_div, mul_div_cancel_right₀ _ hq.ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']
  rw [hFunctionEquality]
  have h : Tendsto (fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2) atTop
      (𝓝 (∑ v ∈ N, min (ω v : ℝ) (2 - ω v) - 2)) :=
    (tendsto_finsetSum _ fun v _ =>
      (ScoreAsymptotics.tendsto_normalized_wt ω v).min (tendsto_const_nhds.sub (ScoreAsymptotics.tendsto_normalized_wt ω v))).sub_const 2
  simpa only [diagonalLimitScore, min_reflected_eq_twice_min_sub] using h

theorem positive_diagonal_score_le_limit_score : max (diagonalLimitScore N ω) 0 ≤ limitScore N ω := by
  refine max_le ?_ (NNReal.coe_nonneg _)
  by_cases h : 0 < diagonalLimitScore N ω
  · exact (limit_of_positive_expanded_score N ω isCoprime_one_left h (tendsto_normalized_identity_score N ω)).1.ge
  linarith

open Classical in
/-- A positive limit score forces at least half of the total weight onto fixed points of the limit point map. -/
theorem total_weight_le_twice_limit_fixed (h : 0 < limitScore N ω) :
    ∑ v ∈ N, (ω v : ℝ) ≤ 2 * ∑ v ∈ N with limitPointMap N ω v = v, (ω v : ℝ) := by
  obtain ⟨F, G, hFG⟩ := ScoreAsymptotics.exists_maximizer_sequence ω N
  obtain ⟨hlim, hE⟩ := maximizer_limit_spec N ω F G hFG
  have := Finset.sum_filter_add_sum_filter_not N (fun v => limitPointMap N ω v = v) fun v => (ω v : ℝ)
  have : (limitScore N ω : ℝ) ≤ ∑ v ∈ N with limitPointMap N ω v = v, (ω v : ℝ) - ∑ v ∈ N with limitPointMap N ω v ≠ v, (ω v : ℝ) := by
    refine le_of_tendsto_of_tendsto hlim ((tendsto_finsetSum _ fun v _ => ScoreAsymptotics.tendsto_normalized_wt ω v).sub
      (tendsto_finsetSum _ fun v _ => ScoreAsymptotics.tendsto_normalized_wt ω v)) ?_
    filter_upwards [hE h] with e he
    have := diagonal_score_le_signed_fixed_weights (wt p ω e) N (hFG e).1
    rw [he] at this
    have := (Int.cast_le (R := ℝ)).2 this
    push_cast at this
    rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
    bound
  linarith

open Classical in
/-- Extending weights by zero preserves the limit score and, when the score is positive, the limit point map. -/
theorem limit_score_and_map_extend_by_zero :
    limitScore Finset.univ (fun v => if v ∈ N then ω v else 0) = limitScore N ω ∧
      (0 < limitScore N ω → limitPointMap Finset.univ (fun v => if v ∈ N then ω v else 0) = limitPointMap N ω) := by
  set ω' : OnePoint (ZMod p) → ℝ≥0 := fun v => if v ∈ N then ω v else 0 with hω'
  have hS : ∀ e (f g : (ZMod p)[X]), projectiveDiagonalNodeScore (wt p ω' e) Finset.univ f g = projectiveDiagonalNodeScore (wt p ω e) N f g := by
    intro e f g
    simp only [projectiveDiagonalNodeScore, nodePairingScore]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ N)]
    · exact Finset.sum_congr rfl fun v hv => by simp [hω', wt, hv]
    · intro v _ hv
      rw [show wt p ω' e v = 0 by simp_all [wt], valuation_node_pairing_bound]
      simp
  obtain ⟨F, G, hFG⟩ := ScoreAsymptotics.exists_maximizer_sequence ω N
  obtain ⟨hl, hv⟩ := maximizer_limit_spec N ω F G hFG
  obtain ⟨hl', hv'⟩ := maximizer_limit_spec Finset.univ ω' F G fun e => by
    grind [IsOptimalProjectivePolynomialPair]
  simp [hS] at hl'
  have heq := NNReal.coe_injective (tendsto_nhds_unique hl' hl)
  refine ⟨heq, fun h => ?_⟩
  obtain ⟨e, he, he'⟩ := ((hv h).and (hv' (by simp_all))).exists
  simp_all

open Classical in
/-- When the limit score exceeds the diagonal and cardinality thresholds, the total weight and score gap bound the number of fixed points. -/
theorem card_limit_fixed_le_of_score_gap (hSampleInhabitation : ∑ v ∈ N, (ω v : ℝ) ≤ 2 * p) {x : ℝ} (hx : 0 < x)
    (hδ : max x (max ((N.card : ℝ) / p) (diagonalLimitScore N ω)) < limitScore N ω) :
    ((Finset.univ.filter fun v => limitPointMap N ω v = v).card : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) + 1 := by
  obtain ⟨F, G, hFG⟩ := ScoreAsymptotics.exists_maximizer_sequence ω N
  obtain ⟨hlim, hE⟩ := maximizer_limit_spec N ω F G hFG
  simp at hδ
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨e, h1, h2, h3, h4⟩ := ((hlim.eventually (lt_mem_nhds hδ.1)).and ((hlim.eventually (lt_mem_nhds hδ.2.1)).and
    (((hlim.sub ((tendsto_const_nhds (x := diagonalLimitScore N ω)).add (ScoreAsymptotics.tendsto_const_div_prime_pow (p := p) (2 * N.card)))).eventually
      (lt_mem_nhds (sub_pos.2 (by simp_all)))).and (hE (NNReal.coe_pos.1 (hx.trans hδ.1)))))).exists
  rw [← h4]
  have hq : (0 : ℝ) < (p : ℝ) ^ e := by simp_all
  rw [lt_div_iff₀ hq] at h1
  rw [div_lt_div_iff₀ hp0 hq] at h2
  rw [sub_pos, lt_div_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne'] at h3
  have hc := (hFG e).1
  have hW0 : 0 ≤ ∑ v ∈ N, (ω v : ℝ) := by positivity
  have hsum : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (div_le_iff₀' hq).1 (ScoreAsymptotics.normalized_weight_le ω e v)
  by_cases hD : polynomialPairNatDegree (F e) (G e) = 0
  · have := card_fixed_points_le_pair_degree_add_one Finset.univ hc (fiber_identity_ne_of_pair_degree_zero hc hD)
    exact le_add_of_nonneg_of_le (by positivity) (by simp_all)
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, -, -, hev, -⟩ := exists_frobenius_root_pair hc hD
  have c1 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_card_sub_two (wt p ω e) N (r := r) hc₀ hW)
  have c2 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_weight_sum (wt p ω e) N r f₀ g₀)
  push_cast [← hf, ← hg] at c1 c2
  have hpr := pow_pos hp0 r
  rw [hev]
  by_cases hX : g₀ = f₀ * X
  · subst hX
    have hD1 : polynomialPairNatDegree f₀ (f₀ * X) = 1 := by
      simpa using UniformWeightBounds.pair_degree_mul_X_pow_of_coprime (f := f₀) (n := 1) (by simp_all)
    push_cast [hD1] at c2
    have hre : r = e := by
      have a : (p : ℝ) ^ r < p ^ (e + 1) := by
        rw [pow_succ]
        nlinarith
      have b : (p : ℝ) ^ e < p ^ (r + 1) := by
        rw [pow_succ]
        nlinarith
      rw [pow_lt_pow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)] at a b
      omega
    have h5 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_of_degree_one (wt p ω e) N r hc₀ hD1)
    push_cast [← hf, ← hg] at h5
    rw [hre] at h5
    have hlip : ∀ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) ≤ (p : ℝ) ^ e * (2 * min (ω v : ℝ) 1 - ω v) + 2 := by
      intro v _
      have hu := (div_le_iff₀ hq).1 (ScoreAsymptotics.normalized_weight_le ω e v)
      have hl := ScoreAsymptotics.weight_sub_error_le_normalized_wt ω e v
      rw [le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne'] at hl
      rcases le_total (ω v : ℝ) 1 with h | h
      · grind
      · rw [min_eq_right h]
        grind
    have := Finset.sum_le_sum hlip
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
    unfold diagonalLimitScore at h3
    linarith
  · refine (Nat.cast_le.2 (card_fixed_points_le_pair_degree_add_one Finset.univ hc₀ hX)).trans ?_
    push_cast
    gcongr
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hpr
    have hB : x * (p : ℝ) ^ e ≤ N.card * (p : ℝ) ^ r := by linarith
    linarith [mul_le_mul_of_nonneg_right hB hW0, mul_le_mul_of_nonneg_left (add_le_add c2 hsum) hx.le,
      mul_pos hx (mul_pos hx hq), mul_lt_mul_of_pos_left h1 hx]


open MeasureTheory

theorem log_digit_measure_univ_eq_ofReal_log : logDigitMeasure p Set.univ = ENNReal.ofReal (Real.log p) := by
  have h := congrArg (fun m : Measure ℝ => m Set.univ) (Shukta.DigitFiltrations.DigitReplication.map_logDigitMeasure_log (p := p))
  simp only [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero] at h
  simp_all

theorem is_finite_measure_log_digit_measure : IsFiniteMeasure (logDigitMeasure p) :=
  ⟨by simp⟩

theorem log_digit_measure_real_univ : (logDigitMeasure p).real Set.univ = Real.log p := by
  rw [Measure.real, log_digit_measure_univ_eq_ofReal_log, ENNReal.toReal_ofReal
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

end ProjectiveNodeScores

open MeasureTheory Shukta Shukta.DigitFiltrations MetricCone
open scoped NNReal
section
open CompleteCAT0Space

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense] (I₀ : Finset RichIndex)

/-- A filtration approximates digit support to tolerance η when its distance to the corresponding stabilizer projection is at most η. -/
def IsDigitSupportApproximation (η : ℝ) (u : W.M.F) : Prop := dist u (projFixedOverVariable (restrictDigitCoordinates I₀) u) ≤ η

variable {I₀}

private theorem support_fixed_set_closed_convex : IsNonemptyClosedGeodesicConvex {y : W.M.F | IsFixedOverVariable (restrictDigitCoordinates I₀) y} :=
  IsBoxCone.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I₀)).1 (fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I₀)).2


theorem IsDigitSupportApproximation.box {η η' : ℝ} {u u' : W.M.F} (hu : IsDigitSupportApproximation I₀ η u) (hu' : IsDigitSupportApproximation I₀ η' u') :
    IsDigitSupportApproximation I₀ (η + η') (u ⊞₂ u') :=
  (dist_proj_le_dist_of_mem support_fixed_set_closed_convex _ ((fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I₀)).1.box _
    (proj_mem_closed_geodesic_convex support_fixed_set_closed_convex u) _ (proj_mem_closed_geodesic_convex support_fixed_set_closed_convex u'))).trans
    ((MetricCone.dist_box_le_sum_dist _ _ _ _).trans (add_le_add hu hu'))

theorem IsDigitSupportApproximation.mono {η η' : ℝ} {u : W.M.F} (hu : IsDigitSupportApproximation I₀ η u) (h : η ≤ η') : IsDigitSupportApproximation I₀ η' u :=
  le_trans hu h

variable {g : DigitRenamingGroup}

theorem partition_opposite_translated_support (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) : ValuedFiltration.IsOppositeFiltration (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (g • digitSupportComplement W I₀) := by
  have e : g • kernelPartitionFiltration W (restrictDigitCoordinates I₀) = kernelPartitionFiltration W (restrictDigitCoordinates I₀) := by rw [smul_partitionFiltration g (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀), hg]
  unfold ValuedFiltration.IsOppositeFiltration at *
  rw [← e, ← smul_box_eq, (partition_and_support_complement_opposite (W := W) I₀), digit_smul_zero]

theorem fixed_mem_translated_support_flat (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) :
    FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (g • digitSupportComplement W I₀) u := by
  have h2 := pairing_smul_eq g u (digitSupportComplement W I₀)
  rw [hu g hg] at h2
  unfold MetricCone.FlatLocus
  rw [h2]
  exact (is_split_along_iff_flat_locus (partition_and_support_complement_opposite I₀)).1
    (hu.fixed_off_of_depends_on (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I₀)).pairwise_split

/-- For a fixed filtration, adjoing a scaled translated support complement gives the group translate of the corresponding unshifted box sum. -/
theorem box_support_complement_action_eq (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) (θ : ℝ≥0) :
    u ⊞₂ θ • (g • digitSupportComplement W I₀) = g • (u ⊞₂ θ • digitSupportComplement W I₀) := by
  rw [smul_box_eq, hu g hg, smul_comm g θ (digitSupportComplement W I₀)]

/-- Half of the partition filtration cancels the matching half of the translated support complement when the input filtration is fixed by the support stabilizer. -/
theorem half_partition_box_cancel_support (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) (e : ℝ≥0) :
    (u ⊞₂ (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ⊞₂ (1 / 2 + e) • (g • digitSupportComplement W I₀) = u ⊞₂ e • (g • digitSupportComplement W I₀) := by
  have h : kernelPartitionFiltration W (restrictDigitCoordinates I₀) ⊞₂ g • digitSupportComplement W I₀ = 0 := partition_opposite_translated_support hg
  have hpu := fixed_mem_translated_support_flat hg hu
  have hF : MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (g • digitSupportComplement W I₀) (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) := fixed_mem_translated_support_flat hg (partitionFiltration_fixed_by_stabilizer (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀))
  have hx : MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (g • digitSupportComplement W I₀) (u ⊞₂ (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) :=
    FlatLocus.box h hpu (hF.smul _)
  have h1 := (FlatLocus.box_smul_opposite_cancel h hpu 0 (1 / 2)).2
  have h2 := (FlatLocus.box_smul_opposite_cancel (by rw [MetricCone.cone_box_comm]
                                                     simp_all) hx.symm (1 / 2) e).1
  simp_all

private theorem scaled_translated_support_box_cancel (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) (θ : ℝ≥0) :
    θ • (g • digitSupportComplement W I₀) ⊞₂ θ • kernelPartitionFiltration W (restrictDigitCoordinates I₀) = 0 := by
  rw [← smul_box_distrib, cone_box_comm, partition_opposite_translated_support hg, MetricCone.smul_cone_origin]

private theorem fixed_mem_scaled_support_flat (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) (θ : ℝ≥0) :
    FlatLocus (θ • (g • digitSupportComplement W I₀)) (θ • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) u := by
  show conePairing u _ + conePairing u _ = 0
  rw [cone_pairing_smul_right, cone_pairing_smul_right, ← mul_add]
  exact mul_eq_zero_of_right _ (fixed_mem_translated_support_flat hg hu).symm

/-- Adding the same scaled translated support complement preserves distances between filtrations fixed by the support stabilizer. -/
theorem dist_box_translated_support_eq (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u u' : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u)
    (hu' : IsFixedOverVariable (restrictDigitCoordinates I₀) u') (θ : ℝ≥0) :
    dist (u ⊞₂ θ • (g • digitSupportComplement W I₀)) (u' ⊞₂ θ • (g • digitSupportComplement W I₀)) = dist u u' :=
  FlatLocus.dist_box_le_sum_dist (scaled_translated_support_box_cancel hg θ) (fixed_mem_scaled_support_flat hg hu θ) (fixed_mem_scaled_support_flat hg hu' θ)

/-- Adding a scaled translated support complement commutes with midpoints of filtrations fixed by the support stabilizer. -/
theorem mid_box_translated_support_eq (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u u' : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u)
    (hu' : IsFixedOverVariable (restrictDigitCoordinates I₀) u') (θ : ℝ≥0) :
    mid u u' ⊞₂ θ • (g • digitSupportComplement W I₀) = mid (u ⊞₂ θ • (g • digitSupportComplement W I₀)) (u' ⊞₂ θ • (g • digitSupportComplement W I₀)) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm := support_fixed_set_closed_convex.convex u hu u' hu' _ ht
  unfold CompleteCAT0Space.mid
  apply eq_geodesic_interpolate_of_dist_le ht
  · rw [dist_box_translated_support_eq hg hu hm, dist_box_translated_support_eq hg hu hu', dist_left_geodesic_interpolate u u' ht]
  · rw [dist_box_translated_support_eq hg hm hu', dist_box_translated_support_eq hg hu hu', dist_geodesic_interpolate_right u u' ht]

/-- Translating an approximately supported filtration gives a pairing bound with an error twice the projection tolerance times the test norm. -/
theorem approx_support_shift_pairing_le (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {η : ℝ} {z y : W.M.F} (hz : IsDigitSupportApproximation I₀ η z)
    (θ : ℝ≥0) :
    conePairing (z ⊞₂ θ • (g • digitSupportComplement W I₀)) y ≤ conePairing z y - θ * conePairing (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) y + 2 * η * radialNorm y := by
  have hp : IsFixedOverVariable (restrictDigitCoordinates I₀) (projFixedOverVariable (restrictDigitCoordinates I₀) z) := proj_mem_closed_geodesic_convex support_fixed_set_closed_convex z
  have h3 := pairing_sum_le_pairing_box y (projFixedOverVariable (restrictDigitCoordinates I₀) z ⊞₂ θ • (g • digitSupportComplement W I₀)) (θ • kernelPartitionFiltration W (restrictDigitCoordinates I₀))
  rw [FlatLocus.box_cancel_opposite_translation (scaled_translated_support_box_cancel hg θ) (fixed_mem_scaled_support_flat hg hp θ), cone_pairing_smul_right] at h3
  have h4 := cone_pairing_sub_le_norm_mul_dist y (projFixedOverVariable (restrictDigitCoordinates I₀) z) z
  rw [dist_comm] at h4
  have h2 := (dist_box_le_sum_dist z (θ • (g • digitSupportComplement W I₀)) (projFixedOverVariable (restrictDigitCoordinates I₀) z) (θ • (g • digitSupportComplement W I₀))).trans_eq (by rw [dist_self, add_zero])
  rw [cone_pairing_comm (z ⊞₂ θ • (g • digitSupportComplement W I₀)) y, cone_pairing_comm z y, cone_pairing_comm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) y]
  linarith [cone_pairing_sub_le_norm_mul_dist y (z ⊞₂ θ • (g • digitSupportComplement W I₀)) (projFixedOverVariable (restrictDigitCoordinates I₀) z ⊞₂ θ • (g • digitSupportComplement W I₀)),
    mul_le_mul_of_nonneg_left (h2.trans hz) (radial_norm_nonneg y), mul_le_mul_of_nonneg_left (show _ ≤ η from hz) (radial_norm_nonneg y)]

/-- A translated support complement splits into a supported filtration and a complementary filtration associated to a compatible support lift. -/
theorem exists_translated_support_decomposition {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) :
    ∃ (B : DigitBlock) (u : W.M.F), B.IsDeterminedOnBlock Z ∧ IsFixedOverFiniteDigits u ∧ g • digitSupportComplement W I₀ = u ⊞₂ B.negateInput W := by
  obtain ⟨I, hI⟩ := integerNodeProjectiveConv.renameDigits g⁻¹
  have hd : Disjoint I₀ (I \ I₀) := Finset.disjoint_sdiff
  have hF : IsDeterminedBy (renameDigits g⁻¹ Z) (restrictDigitCoordinates (I₀ ∪ (I \ I₀))) := fun ω ω' h =>
    hI (fun i hi => congrFun h ⟨i, by simp_all⟩)
  have hB : (DigitBlock.replicatedSupport (I₀ ∪ (I \ I₀))).IsDeterminedOnBlock (renameDigits g⁻¹ Z) := by
    bound
  have hB' := DigitProbabilityLemmas.determined_on_moved_block hB g
  rw [DigitProbabilityLemmas.rename_digits_mul_inv_cancel] at hB'
  obtain ⟨I', hI'⟩ := (DigitProbabilityLemmas.local_restrict_digit_coordinates (I \ I₀)).renameDigits g
  refine ⟨(DigitBlock.replicatedSupport (I₀ ∪ (I \ I₀))).move g, g • kernelPartitionFiltration W (restrictDigitCoordinates (I \ I₀)), hB', ⟨I', ?_⟩, ?_⟩
  · exact ((partitionFiltration_fixed_by_stabilizer (DigitProbabilityLemmas.local_restrict_digit_coordinates (I \ I₀))).smul g).mono
      (fun ω ω' h => hI' (fun i hi => congrFun h ⟨i, hi⟩))
  · rw [complement_eq_partition_box_union hd, smul_box_eq]
    rfl

end
section
open CompleteCAT0Space PolynomialFiltrations
open scoped BigOperators

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {SecondLabelType : Type} [Fintype SecondLabelType]





variable {p}







end

section


section Field
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} (c : Core W)


theorem level_slice_list_box_fold {σ : Type} (l : List σ) (u : σ → c.W'.M.F) :
    c.levelSliceRel ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.levelSliceRel (u i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.core_map_zero
  | cons a l ih =>
    simp 
    rw [c.core_map_box, ih]


theorem level_slice_finset_box_sum {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) : c.levelSliceRel (finsetBoxFold s u) = finsetBoxFold s fun i => c.levelSliceRel (u i) := level_slice_list_box_fold c s.toList u





theorem level_slice_support_complement (I : Finset RichIndex) : c.levelSliceRel (digitSupportComplement c.W' I) = digitSupportComplement W I := c.F _ (digit_complement_input_admissible I)

end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} (c : Core W)


end Char

end

namespace FiniteResidueProbabilities
open Shukta.DigitFiltrations.DigitProbabilityLemmas










end FiniteResidueProbabilities
namespace ProjectiveNodeScores
open Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def push (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℝ≥0 :=
  ∑ i, if x i = v then w i else 0

/-- Returns the finite set of classes represented by the sample. -/
def sampleClassImage (x : ι → OnePoint (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image x

def squaredNormExcess (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : ℝ :=
  (limitScore (sampleClassImage x) (push w x) : ℝ) ^ 2 - (max (diagonalLimitScore (sampleClassImage x) (push w x)) 0) ^ 2

/-- Computes the limiting point map using class weights with a specified index omitted. -/
def deletedNodePointMap (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  limitPointMap Finset.univ fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0

def boundaryErrorSpace (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : Prop :=
  ((Finset.univ.filter fun v => deletedNodePointMap w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
    deletedNodePointMap w x i (x i) = x i

variable (w : ι → ℝ≥0)

theorem squared_norm_excess_nonneg (x : ι → OnePoint (ZMod p)) : 0 ≤ squaredNormExcess w x := by grw [squaredNormExcess, ← positive_diagonal_score_le_limit_score]
                                                                                                 simp

theorem deleted_node_map_update_self (x : ι → OnePoint (ZMod p)) (i : ι) (v : OnePoint (ZMod p)) :
    deletedNodePointMap w (Function.update x i v) i = deletedNodePointMap w x i := by unfold deletedNodePointMap
                                                                                      grind

theorem sum_filtered_push_eq_index_sum (x : ι → OnePoint (ZMod p)) (P : OnePoint (ZMod p) → Prop) :
    ∑ v ∈ sampleClassImage x with P v, (push w x v : ℝ) = ∑ i, if P (x i) then (w i : ℝ) else 0 := by simp +contextual [push, Finset.sum_comm, sampleClassImage, apply_ite]

theorem sum_pushed_weights_eq (x : ι → OnePoint (ZMod p)) : ∑ v ∈ sampleClassImage x, (push w x v : ℝ) = ∑ i, (w i : ℝ) := by simpa using sum_filtered_push_eq_index_sum w x fun _ => True

theorem indicator_class_image_push_eq (x : ι → OnePoint (ZMod p)) :
    (fun v => if v ∈ sampleClassImage x then push w x v else 0) = push w x := by simp +contextual [funext_iff, sampleClassImage, push]

/-- The total absolute change in the pushed weights after deleting an index equals the weight of that index. -/
theorem sum_abs_push_sub_delete_eq (x : ι → OnePoint (ZMod p)) (i : ι) :
    ∑ v, |(push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ)| = w i := open Finset in by
  simp_rw [push, ite_and, ← sum_filter (· ≠ i), filter_ne',
    ← add_sum_erase _ _ (mem_univ i), NNReal.coe_add, add_sub_cancel_right, apply_ite]
  simp

/-- The squared score gap is bounded by the maximum weight, the cardinality term, and contributions from deleted-node fixed-point events. -/
theorem score_gap_le_fixed_point_errors {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (hSampleInhabitation : ∑ i, (w i : ℝ) ≤ 2 * p) (x : ι → OnePoint (ZMod p)) :
    squaredNormExcess w x ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
      2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if boundaryErrorSpace w x i then 1 else 0) := open Finset Fintype NNReal in by
  unfold squaredNormExcess
  set N := sampleClassImage x
  set ω := push w x
  set k := (card ι : ℝ)
  set S := ∑ i, (w i : ℝ)
  set E := ∑ i, (w i : ℝ) * (if boundaryErrorSpace w x i then 1 else 0)
  set L := (limitScore N ω : ℝ)
  set D := max (diagonalLimitScore N ω) 0
  have hsq {b} (h : L ≤ b) := pow_le_pow_left₀ (by positivity : 0 ≤ L) h 2
  by_cases h : L ≤ a ∨ L ≤ k / p ∨ L ≤ D
  · have he : 0 ≤ 2 * S * E := by positivity
    rcases h with h | h | h <;>
      nlinarith only [hsq h, he]
  push Not at h
  have hs : ∑ v ∈ N, (ω v : ℝ) = S := sum_pushed_weights_eq w x
  have hw : L ≤ S := by
    rw [← hs]
    exact_mod_cast limit_score_le_sum_weights N ω
  have hcap : S ≤ k * a := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ _ fun i _ => ha i
  obtain ⟨hd, hl⟩ := max_lt_iff.1 h.2.2
  have hp := coe_pos.1 hl
  have ha0 := pos_of_mul_pos_right (hl.trans_le (hw.trans hcap)) (by positivity)
  have hc : (N.card : ℝ) ≤ k := Nat.cast_le.2 (card_image_le.trans_eq card_univ)
  have hfix := card_limit_fixed_le_of_score_gap N ω (hs.trans_le hSampleInhabitation) ha0
    (max_lt h.1 (max_lt (by grw [hc]
                            linarith) hd))
  rw [hs] at hfix
  have hf := hfix.trans <| add_le_add_left (show _ ≤ k ^ 2 / 2 by
    rw [div_le_iff₀ (by positivity)]
    nlinarith) 1
  dsimp only [k] at hf
  obtain ⟨he, hm⟩ := limit_score_and_map_extend_by_zero N ω
  rw [indicator_class_image_push_eq] at he hm
  set M := limitPointMap N ω
  have hoff (i) : deletedNodePointMap w x i = M := by
    by_contra hn
    have hv := limit_scores_sum_le_of_maps_ne _ _ _
      (fun g => hn (g.symm.trans (hm hp)))
    have hj := (abs_le.1 ((abs_limit_score_sub_le _ _ _).trans_eq (sum_abs_push_sub_delete_eq w x i))).2
    rw [he] at hj
    rw [he, sum_abs_push_sub_delete_eq] at hv
    have hi := (ha i).trans_lt h.1
    rcases hv with hv | hv
    · exact (lt_min hp (coe_pos.1 (by linarith))).ne' hv
    linarith
  have hx := total_weight_le_twice_limit_fixed N ω hp
  rw [hs, sum_filtered_push_eq_index_sum] at hx
  have : S ≤ 2 * E := by simpa [E, boundaryErrorSpace, hoff, hf] using hx
  nlinarith

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

theorem prod_update_eq_mul_erase (i : ι) (t : ∀ j, T j) (s : T i) :
    ∏ j, (π j (Function.update t i s j) : ℝ) = (π i s : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := open Finset Function in by
  rw [← mul_prod_erase _ _ (mem_univ i), update_self]
  congr 1
  exact prod_congr rfl (by simp_all)

/-- Replacing one coordinate by an independently drawn value from its own weight distribution preserves the weighted sum. -/
theorem weighted_sum_resample_coord_eq (i : ι) (G : (∀ j, T j) → ℝ) :
    ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) =
      ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := open Finset Function in by
  let f (q : (∀ j, T j) × T i) := (update q.1 i q.2, q.1 i)
  let e := Involutive.toPerm f (by intro q
                                   simp [f])
  simp_rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  rintro ⟨t, s⟩
  simp [e, Involutive.toPerm, Equiv.coe_fn_mk, f]
  left
  rw [prod_update_eq_mul_erase, ← mul_prod_erase _ _ (mem_univ i)]
  ring

theorem sum_product_prob_eq_one (hπ : ∀ i, ∑ t, π i t = 1) : ∑ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = 1 := by
  norm_cast
  simp [← Fintype.prod_sum π, hπ]

/-- The probability of a deleted-node fixed-point event is bounded by the atom bound times the permitted fixed-point count. -/
theorem weighted_fixed_point_event_le (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    (i : ι) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (if boundaryErrorSpace w (fun j => cls j (t j)) i then 1 else 0) ≤
      ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := open Finset Function Fintype NNReal in by
  set C := (card ι : ℝ) ^ 2 / 2 + 1 with hC
  let G (t : ∀ j, T j) : ℝ := if boundaryErrorSpace w (fun j => cls j (t j)) i then 1 else 0
  have h0 := le_trans (by positivity) (hρ i OnePoint.infty)
  have hb (t : ∀ j, T j) : ∑ s, (π i s : ℝ) * G (update t i s) ≤ ρ * C := by
    let x := fun j => cls j (t j)
    have hu (s) : (fun j => cls j (update t i s j)) = update x i (cls i s) := by
      grind
    simp_rw [G, hu, boundaryErrorSpace, deleted_node_map_update_self, update_self, ← hC]
    set F := univ.filter fun v => deletedNodePointMap w x i v = v
    by_cases hc : (F.card : ℝ) ≤ C
    · have h := F.sum_le_card_nsmul _ ρ fun v _ => hρ i v
      simp_rw [← sum_filter] at h
      rw [sum_fiberwise_eq_sum_filter _ _ (cls i), nsmul_eq_mul] at h
      simpa [hc, F, sum_filter, mul_ite, mul_comm ρ] using h.trans (mul_le_mul_of_nonneg_right hc h0)
    · simp [hc]
      positivity
  have hr := weighted_sum_resample_coord_eq π i G
  simp [mul_assoc, ← mul_sum, ← sum_mul, ← coe_sum, hπ] at hr
  erw [← hr]
  grw [hb]
  simp [← sum_mul, sum_product_prob_eq_one π hπ]

/-- The weighted expected score gap is bounded by the maximum individual weight, the sample size, and the class atom bound. -/
theorem expected_score_gap_le_atom_bound (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (hSampleInhabitation : ∑ i, (w i : ℝ) ≤ 2 * p) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * squaredNormExcess w (fun j => cls j (t j)) ≤
      a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2 := open Finset in by
  grw [score_gap_le_fixed_point_errors w ha hSampleInhabitation]
  set Ω := ∑ i, (w i : ℝ)
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, sum_product_prob_eq_one π hπ, one_mul, mul_left_comm _ (2 * Ω), mul_sum, ← mul_sum _ _ (2 * Ω)]
  rw [sum_comm]
  simp_rw [mul_left_comm _ (w _ : ℝ), ← mul_sum _ _ (w _ : ℝ)]
  grw [weighted_fixed_point_event_le w cls π hπ hρ]
  rw [← sum_mul]
  linarith

end ProjectiveNodeScores

section
open CompleteCAT0Space PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]


end

section






section Lat
variable {L : Type*} [NormalizedCompleteValuedLattice L]




end Lat

instance neZeroSumElimModulus {σ σ' : Type} (q : σ → ℕ) (q' : σ' → ℕ) [∀ α, NeZero (q α)] [∀ β, NeZero (q' β)]
    (x : σ ⊕ σ') : NeZero (Sum.elim q q' x) := by
  aesop







namespace IsSplitCodimOne







variable {σ : Type} [Fintype σ] [DecidableEq σ]


end IsSplitCodimOne
end

section

namespace RoundedConvolutionBounds




end RoundedConvolutionBounds

end
section




namespace IndicatorLiftBounds






namespace DivisorFiltrationData

end DivisorFiltrationData

end IndicatorLiftBounds

open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone


namespace IntervalProfileBounds





/-- Composition with a measurable monotone function fixing zero preserves bounded decreasing digit profiles. -/
theorem bounded_profile_comp_monotone {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {F : ℝ≥0 → ℝ≥0} (hF : Monotone F)
    (hF0 : F 0 = 0) (hThresholdSetsMeasurable : Measurable F) : IsBoundedDecreasingDigitProfile n (fun i μ => F (a i μ)) :=
  let ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  ⟨fun i => hThresholdSetsMeasurable.comp (hm i), ⟨F B, fun i μ => hF (hB i μ)⟩, fun i μ => hF (hd i μ), fun i hi => funext fun μ => by simp_all⟩

theorem bounded_decreasing_digit_profile_add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) :
    IsBoundedDecreasingDigitProfile n (fun i μ => a i μ + b i μ) :=
  let ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  let ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => funext fun μ => by simp_all⟩


end IntervalProfileBounds

namespace ThetaIterationBounds










end ThetaIterationBounds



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

/-- A decreasing profile constant on grid cells decomposes into initial digit indicators weighted by successive profile differences at the right endpoints. -/
theorem IsScaledIntegral.IsLogGridStepProfile.eq_sum_initial_indicator_profiles {g : IsScaledIntegral} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hg : g.IsLogGridStepProfile a)
    (m : ℕ) (μ : ℝ) :
    a m μ = ∑ p ∈ Finset.range g.K ×ˢ Finset.range n,
      (a p.2 (g.β * Real.exp ((p.1 + 1) * g.η)) - a (p.2 + 1) (g.β * Real.exp ((p.1 + 1) * g.η))) *
        initialIndicatorProfile (p.2 + 1) (g.encodedInput p.1) m μ := by
  rw [Finset.sum_product]
  by_cases hex : ∃ i < g.K, μ ∈ g.encodedInput i
  · obtain ⟨i₀, hi₀, hμ⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · set R := g.β * Real.exp ((i₀ + 1) * g.η)
      rw [Finset.sum_congr rfl (by
        intro j _
        rw [initial_indicator_profile_apply, Set.indicator_of_mem hμ, Pi.one_apply]), sum_weighted_tsub_eq_tsub_max (b := fun k => a k R)
        (fun k => ha.2.2.1 k R), hg.1 m i₀ hi₀ μ hμ R
          ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [g.log_step_pos])) g.base_scale_pos, le_rfl⟩]
      simp [ha.2.2.2 _ (le_max_right m n)]
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [initial_indicator_profile_apply, Set.indicator_of_notMem (Set.disjoint_right.mp (g.disjoint_log_grid_intervals hi) hμ)]
      simp
    simp_all
  · push Not at hex
    rw [hg.2 m μ hex]
    refine (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_).symm
    rw [initial_indicator_profile_apply, Set.indicator_of_notMem (hex i (Finset.mem_range.mp hi))]
    simp

section







namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)


end ShuktaAnalyticData







end

section
open ShuktaAnalysis.StepBoxUnion






end
end ShuktaAnalysis
end
end
end
