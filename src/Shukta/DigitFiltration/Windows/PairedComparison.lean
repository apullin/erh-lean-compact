module

import Shukta.DigitFiltration.Windows.GeometricApproximation
import all Shukta.DigitFiltration.Lifts.PrimePowerWindows
public import Shukta.DigitFiltration.Lifts.FiniteComparisonFrames

/-! Develops paired filtration comparisons connecting finite digit models to the synthesis of window towers. -/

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
