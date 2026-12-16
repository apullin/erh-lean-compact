module

public import DigitFiltration.Projective.StarNormBounds
import DigitFiltration.Projective.PlanePencils
import DigitFiltration.Projective.PlaneNormLimits
import Filtration.Valued.OppositePairings

/-! Constructs approximate projective functionals from specialized line support and transports them along ranked morphisms. -/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization ProjectivePlaneEnergy
variable [IsAlgClosed K] (hM : M.totalValuation = 1) (X : ProjectiveDigitRealization a)
include hM
/-- Constructs an ε-approximate projective functional from X.specializedShiftedLineSupport for all sufficiently large parameters j and ϱ. -/
theorem exists_approx_proj_functional {ε} (hε : 0 < ε) : ∃ j₀ cutoffThreshold, ∀ j ≥ j₀, ∀ ϱ ≥ cutoffThreshold, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : ApproximateProjectiveFiltration X ε, Φ.H = X.specializedShiftedLineSupport j θ ϱ ∧ (∀ Z, Φ.HasApproximatePairingLowerBound 0 Z) ∧ (∀ Y, Φ.ConstraintTerm ε Y) ∧ Φ.IsEndomorphismStable 0 := by
  obtain ⟨δ, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_le_of_continuous_vanishes (by fun_prop : Continuous fun η ↦ max (2 * η * radialNorm X.vectorLineSection)
    (max (4 * (p + 1) * η * radialNorm X.vectorLineSection) ((p + 1) * η * (4 * ((p + 1) * radialNorm X.vectorLineSection + p * radialNorm (X.f 0) + p * η) + η)))) (by simp) hε)
  obtain ⟨N, hN⟩ := (((ScoreAsymptotics.tendsto_const_div_prime_pow (p := p) 2).eventually_lt_const (half_pos hd)).and
    ((ValuedFiltration.tendsto_dist_truncate_nat (X.f 0)).eventually_lt_const (half_pos hd))).exists_forall_of_atTop
  simp only [max_le_iff] at hsub
  exact ⟨N, N, fun j hj r hr t ht ↦ have hF := has_approx_projective_pair_prime_grid hM X j ht r
    have ⟨b1, b2, b3⟩ := hsub ⟨add_pos_of_nonneg_of_pos dist_nonneg (div_pos two_pos (SplitFiltrationApproximation.prime_pow_real_pos p j)), by linarith [(hN j hj).1, (hN r hr).2]⟩
    ⟨⟨specializedLineFiltration X j _, fun g _ ↦ hF.specialized_line_equivariant g,
    fun _ v hr ↦ specialized_line_smul_eq_of_ne_zero X j _ hr v, (truncation_dist_specialized_line_eq X j _ · |>.trans_le (by linarith)),
    by simp [norm_specialized_line_eq_vector_line]; positivity, by simp [mean_specialized_line_eq_zero]; positivity, (hF.pairCompatibility · · |>.trans b1),
    hF.abs_basis_pairing_sum_sub_le.trans b1, hF.proj_plane_conv_norm_sq_le.trans (by linarith)⟩, rfl, fun Z h ↦ by simpa using hF.sum_pairing_le_pairing h, fun Y hY ↦
    (hF.quadraticEnergyBound hY).trans (add_le_add le_rfl (b2.trans (le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (radial_norm_nonneg _)))))),
    fun _ φ _ _ _ hn hk ↦ by simpa using grid_specialized_line_hom X j t r φ _ hn hk⟩⟩

/-- Identifies X.specializedShiftedLineSupport j θ ϱ (e p 0) ⊞₂ ((p + 1) / 2) • X.V' with a direct evaluation of X.projectivePointFiltration. -/
theorem proj_functional_box_V_eq (j θ ϱ) : X.specializedShiftedLineSupport j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (primeFieldFiltrationSupport X.projectivePointFiltration).gradedJetEvaluation j (0 : K) (primePowerGridCell p X.opposite_pairs j θ ϱ) := by
  rw [← specialized_support_shift_cancel _ _ X.plane_filtrations_are_opposite (X.realizations_compatible_self.plane_parallel_set_contains_point_data · |>.1),
    funext (X.point_box_half_plane_eq_components · |>.1), mul_one_div, ← shifted_line_first_basis_eq_standard]
  exacts [rfl, compatible_with_prime_grid_of_pair _ _ _ _ (first_basis_direction_compatible X), compatible_with_prime_grid_of_pair _ _ _ _ (first_basis_opposite_direction_compat X)]

/-- Expresses the swap-action image of the dual projective functional box-summed with V' as a single evaluation. -/
theorem act_swap_proj_functional_box_eq (h : ValuedFiltration.IsOppositeFiltration (X.h 1) (X.f 1)) (j θ ϱ) :
    a.actOnFiltration2 (finitaryBasisSwap p 0 1) (X.dual_isDominated.specializedShiftedLineSupport j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.dual_isDominated.V') =
      (primeFieldFiltrationSupport X.projectivePointFiltration).gradedJetEvaluation j (0 : K) (primePowerGridCell p h j θ ϱ) := by
  obtain ⟨γ, hinf, hg⟩ := exists_gl_projective_scaling (p := p) (neg_ne_zero.2 one_ne_zero)
  have h' := (opposite_map_filtration _ (a.subspaceRank (finitaryBasisSwap p 0 1) Unit)).2 X.dual_isDominated.opposite_pairs
  obtain ⟨h1, h2⟩ := prime_power_grid_cell_hom (p := p) X.dual_isDominated.opposite_pairs j θ ϱ _ _ h'
  rw [prime_grid_cell_congr_opposite_pair h h', proj_functional_box_V_eq hM, SubspaceSystemAction.actOnFiltration2,
    specialized_prime_field_support_hom (p := p) _ _ _ _ _ _ _ h1 h2]
  erw [funext (swap_dual_midpoint_eq_neg_point X hinf hg)]
  rw [← prime_point_zero (p := p), specialize_prime_field_support_gl, hg, mul_zero]
  all_goals simp [← SubspaceSystemAction.actOnFiltration2.eq_1, act_swap_dual_filtration, act_swap_vector_filtration]

open ValuedFiltration in
/-- Pushes an η-approximate projective functional forward along c.inducedRankedMorphism to an ε-approximate one preserving stability. -/
theorem ApproximateProjectiveFiltration.exists_pushforward_proj_functional {ε} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : ApproximateProjectiveFiltration X η) (c : IntegralOppositePair M),
    (∀ g, a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) c.z = c.z ∧ a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) c.z' = c.z') →
    (∀ i ≤ 1, IsSplitAlongFiltration c.z c.z' (X.f i) ∧ IsSplitAlongFiltration c.z c.z' (X.h i)) →
    ∃ Φ' : ApproximateProjectiveFiltration X ε, (∀ v, Φ'.H v = c.inducedRankedMorphism.actOnFiltration2 (Φ.H v)) ∧ ∀ δ, Φ.IsEndomorphismStable δ → Φ'.IsEndomorphismStable δ := by
  obtain ⟨η, b, h0, b1⟩ := ((eventually_le_of_continuous_vanishes (by fun_prop : Continuous fun η ↦ η + 2 * (p + 1) ^ 2 * √(2 * η) *
    (radialNorm X.vectorLineSection + η + radialNorm (X.f 0))) (by simp) hε).and (Ioo_mem_nhdsGT (div_pos hε three_pos))).exists
  exact ⟨η, h0, fun Φ c i s ↦ have hc := IsInvariantCompatiblePair.mk i s; ⟨⟨(c.inducedRankedMorphism.actOnFiltration2 <| Φ.H ·), fun g v h ↦ Φ.covector_equivariant g v h ▸ hc.act_commutes_with_pair_projection g _,
    fun r v hr ↦ Φ.covector_smul_invariant r v hr ▸ rfl,
    fun A ↦ (SplitFiltrationApproximation.dist_truncate_eq_of_same_rank_profile (rank_morphism_filtration_distribution _ _) A).trans_le (by linarith [Φ.tail A]),
    by rw [rank_morphism_filtration_norm]; linarith [Φ.norm], by rw [rank_morphism_filtration_mean]; linarith [Φ.mean],
    (hc.pairCompatibility Φ · · |>.trans (by linarith)), (hc.abs_basis_pairing_sum_sub_le Φ).trans (by linarith),
    (hc.proj_plane_conv_norm_sq_le Φ hM).trans (by linarith)⟩, fun _ ↦ rfl,
    fun _ hs _ φ _ _ _ hn hk ↦ (hs _ φ _ _ _ hn hk).trans (project_filtration_along_rank_map c φ _ hn hk _)⟩⟩

end Shukta.DigitFiltrations
