module

public import DigitFiltration.Lifts.FiniteComparisonFrames
import DigitFiltration.Windows.GeometricApproximation
import all DigitFiltration.Lifts.PrimePowerWindows

/-! Develops paired filtration comparisons connecting finite digit models to the synthesis of window towers. -/

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {η l η' l' : ℝ} {j : ℕ}
  [W.IsDense] {G G' : PrimePowerFiltration W j} {O : SuccessorFiltrationRealization D η l G} {O' : SuccessorFiltrationRealization D η' l' G'}

private theorem scaled_prepend_digit_is_lift (O : SuccessorFiltrationRealization D η l G) (h : DigitFiltrations.FlatLocus p η l)
    (hG : IsDiscriminantCoprimePrime D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ ↦ c) fun E ↦ c • prependDigitFiltration G E := by
  simpa [Pi.smul_def] using (O.successor_is_unit_weight_lift h hG).smul h hG c

private theorem bump_le_and_pos_iff_mem (h' : FlatLocus p η' l') (sub : truncateAtLevel η' l' ⊆ truncateAtLevel η l) {μ}
    (hμ : 1 ≤ μ) : windowBump η' l' μ ≤ (windowUpperNNReal η' l' • windowIndicator η l) μ := by
  by_cases hA : μ ∈ truncateAtLevel η l
  · simp only [Pi.smul_apply, windowIndicator, Set.indicator_of_mem hA, Pi.one_apply, smul_eq_mul, mul_one]
    exact Real.toNNReal_le_toNNReal ((min_le_left _ _).trans (by linarith))
  · simp [nonpos_iff_eq_zero.1 (not_lt.1 fun e ↦ hA (sub ((h'.bump_le_and_pos_iff_mem μ).2.1 e)))]

omit [Fact p.Prime] in
private theorem center_nnreal_le_window_upper (h : FlatLocus p η l) : l.toNNReal ≤ windowUpperNNReal η l :=
  Real.toNNReal_le_toNNReal (by rw [windowUpperEndpoint]; nlinarith [h.width_pos, h.scale_at_least_one])

variable (h : DigitFiltrations.FlatLocus p η l) (h' : DigitFiltrations.FlatLocus p η' l') (hG : IsDiscriminantCoprimePrime D η l j G)
  (hG' : IsDiscriminantCoprimePrime D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem nonempty_integral_realization (O : SuccessorFiltrationRealization D η l G) {q'}
    (hq' : O'.Lift (windowUpperNNReal η' l') (windowBump η' l') q') : ∃ q, O.Lift (windowUpperNNReal η' l') (windowBump η' l') q ∧ Le q' q := by
  set c := l'.toNNReal
  have hx := scaled_prepend_digit_is_lift O h hG c
  have hx' := scaled_prepend_digit_is_lift O' h' hG' c
  have y := (O.scaled_up_is_zero_weight_lift h hG c).is_equivariant_replication_family
  have y' := (O'.scaled_up_is_zero_weight_lift h' hG' c).is_equivariant_replication_family
  have r := (O.scaled_up_is_zero_weight_lift h hG (windowUpperNNReal η' l')).is_equivariant_replication_family
  have r' := (O'.scaled_up_is_zero_weight_lift h' hG' (windowUpperNNReal η' l')).is_equivariant_replication_family
  obtain ⟨q, hq, hDifferenceCompatibleWithTest⟩ := exists_cross_window_bump_lift O h hG h' .univ (Set.subset_univ _) hx
  refine ⟨q, hq, left_le_of_indexed_pair_le hq'.is_equivariant_replication_family r' hq.is_equivariant_replication_family.eqv r (le_of_compatible_comparison
    (fun v ↦ indexed_pair_eqv hx'.is_equivariant_replication_family.eqv y'.eqv v) (fun v ↦ indexed_pair_eqv hx.is_equivariant_replication_family.eqv y.eqv v)
    (fun E E' hE ↦ ?_) (fun E ↦ indexed_pair_nonpositive_on_fixed hq'.is_equivariant_replication_family r' _) (fun E ↦ indexed_pair_nonpositive_on_fixed hq.is_equivariant_replication_family r _)
    (fun E ↦ PrimePowerLiftAssembly.test_kernel_nonpositive_and_cut_eq h' hG' hq' .univ (Set.subset_univ _) hx'
      (E₁ := fun ω ↦ (E ω).1))
    (fun E ↦ hDifferenceCompatibleWithTest (fun ω ↦ (E ω).1) (fun ω ↦ (E ω).2)) fun v ↦ indexed_pair_mono hx'.is_equivariant_replication_family y' hx.is_equivariant_replication_family.eqv
      y.eqv ((prepend_digit_mono hG'.is_equivariant_replication_family.eqv (hG'.le_scaled_partition_of_weight_le h') hG.is_equivariant_replication_family.eqv le).smul c)
      ((PrimePowerLiftAssembly.lift_prime_power_mono j.le_succ le).smul c) v)⟩
  exact hx'.lift_plane_convolution_box_indep h' hG' (E₁ := fun ω ↦ (E ω).1) hE.joint_uniform_fst _ hE.indep_generated_of_disjoint_supports _
    (fun v _ ↦ (indexed_pair_eqv hx.is_equivariant_replication_family.eqv y.eqv v).idempotent_fixes_image hE.snd) _

theorem le_step_of_forall_lt (sub : truncateAtLevel η' l' ⊆ truncateAtLevel η l) {G₁ replication_error_bound q q' : PrimePowerFiltration W (j + 1)}
    (hG₁ : IsDiscriminantCoprimePrime D η l (j + 1) G₁) (step : IsWindowSuccessorStep D η l G G₁ q) (opposite_step_eq_lower_weight_image : IsWindowSuccessorStep D η' l' G' replication_error_bound q') :
    Le replication_error_bound G₁ := by
  obtain ⟨O, hSuccessorLiftWitness, -, -⟩ := step
  obtain ⟨O', -, hq', hRemainderCondition⟩ := opposite_step_eq_lower_weight_image
  set c := l'.toNNReal
  have hl : 0 < l' := by linarith [h'.scale_at_least_one]
  obtain ⟨q₂, hq₂, le₂⟩ := nonempty_integral_realization h h' hG hG' le O hq'
  have top := hSuccessorLiftWitness.smul h hG (windowUpperNNReal η' l')
  have below := le₂.trans hq'.is_equivariant_replication_family.eqv hq₂.is_equivariant_replication_family top.is_equivariant_replication_family.eqv
    (hq₂.mono h hG top (mul_one _).ge fun μ hμ ↦ bump_le_and_pos_iff_mem h' sub hμ.1)
  set ρ : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1) ^ 2
  have one_le : ∀ n, 1 ≤ ρ n := fun n ↦ one_le_pow₀ le_add_self
  have hPointwiseSpecializationBound := fun n ↦ by
    have hy := regular_filtration_nnreal_smul hG₁.is_equivariant_replication_family (ρ n * windowUpperNNReal η' l')
    have hc := (center_nnreal_le_window_upper h').trans (le_mul_of_one_le_left' (one_le n))
    have eq := fun E (hE : IsLocallyUniform E) ↦ hG₁.capped_scaled_filtration_eq_smul h hc hE
    refine family_le_congr_right_uniform (shifted_projection_mono (regular_filtration_nnreal_smul hq'.is_equivariant_replication_family _) hy c
      (O'.lift_scaled_bump_shifted_projection h' hG' hq' (one_le n)).is_equivariant_replication_family
      ⟨shiftedProjection_equivariant hy.eqv c, fun E hE ↦ (eq E hE).symm ▸ (regular_filtration_nnreal_smul hG₁.is_equivariant_replication_family c).replication_bound E hE⟩ ?_) eq
    simpa only [smul_smul] using below.smul (ρ n)
  refine family_le_of_smul_le (Real.toNNReal_pos.2 hl).ne' (lim_le_of_rel_tendsto_zero hPointwiseSpecializationBound fun L hL ↦ ?_)
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (g := fun n : ℕ ↦ l' * (1 / ((n : ℝ) + 1))) (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul l'))
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
    ((hRemainderCondition _ (one_le n) L hL).trans_eq ?_)
  push_cast [ρ]
  field_simp

end Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
