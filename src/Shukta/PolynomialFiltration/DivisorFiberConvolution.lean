module

public import Shukta.PolynomialFiltration.PolynomialDivisorFiltrations

/-! Bounds ranks of generated polynomial fibers, identifies binary fiber steps with convolution, establishes tensor identities under multiplicative rank, and proves compatibility of divisor sections with ultralimits. -/

section
section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
open RankedSubspaceSystem SubspaceSystem.Sub SaturatedGradedFamily GradedSaturation HasMatrixSplitGain PolynomialBundleEstimates FiniteGradedFamilyFiltration
namespace PolynomialBundleEstimates
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : DivisorFiltrationData M k)

theorem cutoff_index_sub_nat (j : ℕ) : D.signedRelRank (D.totalWindowRadius - j) = j + 1 := by
  simp [DivisorFiltrationData.signedRelRank]

theorem substituted_linear_coeffs_ne_zero v : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h ↦
  D.det v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

private theorem linear_form_pow_is_homogeneous {α β : K} (h : (α, β) ≠ 0) n :
    IsLinearFormProduct ((C α * X + C β) ^ n) n := by
  induction n with
  | zero => exact .one
  | succ n ih => exact pow_succ' (C α * X + C β) n ▸ ih.cons h

/-- Saturation identifies the preimage under multiplication by a homogeneous-degree polynomial with the original space. -/
private theorem comap_mul_matrix_of_saturated_family {a : GradedSubspaceFamily M} (ha : a.IsSaturated) {q : K[X]} {m} (hq : IsLinearFormProduct q m)
    (n : ℕ) : (a (n + m)).pullbackTensorValuation (polynomialMulMatrix q n (n + m)) = a n := by
  induction hq with
  | one => simp [GradedMatrixCalculus.polynomial_mul_one_square]
  | @cons α β h q m hq ih =>
    rw [← Nat.add_assoc, ← ih, ← ha α β (n + m) h, subspace_pullback_pullback_eq_mul, linear_mul_matrix_eq_polynomial_mul,
      GradedMatrixCalculus.polynomial_mul_matrix_mul _ (by have := hq.linear_form_product_nat_degree_le; omega)]

/-- The coefficient vector of the product of row powers belongs to the generated space if the vector belongs to each indicated filtration step. -/
theorem product_row_pow_coeff_vector_mem (j : Fin k → ℕ) {w} (hw : ∀ v, (fun _ ↦ w) ∈ ((D.z v).step (D.R v - j v)).1) :
    coeffVectorOfScalarMultiples (1 + ∑ v, j v) (∏ v, rowLinearPolynomial (D.g v) 0 ^ j v) w ∈ (D.divisorConstrainedLevel (1 + ∑ v, j v)).1 := by
  refine mem_subspace_iInf_of_finite.2 fun v ↦ ?_
  have := Finset.add_sum_erase _ j (Finset.mem_univ v)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  exact row_pow_mul_coeff_vector_mem (D.det v) (fun i : ℕ ↦ (D.z v).step (D.R v - i)) (fun r hr ↦ subspace_le_iff_coe_le.1 ((D.z v).anti (by gcongr)) (hw v))
    (degree_lt_of_natDegree_lt ((natDegree_prod_le _ _).trans_lt ((Finset.sum_le_sum fun u _ ↦ row_linear_polynomial_pow_degree_le _ _ _).trans_lt (by omega))))

variable [Infinite K]

theorem exists_off_divisor_nonvanishing_form : ∃ p, D.IsOffDivisor p := by
  classical
  have hSideCondition : ∀ v, rowLinearPolynomial (D.g v) 0 ≠ 0 := fun v h ↦ substituted_linear_coeffs_ne_zero D v <| by
    simpa [rowLinearPolynomial, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (∏ v, rowLinearPolynomial (D.g v) 0).roots.toFinset
  simp [rowLinearPolynomial, eval_prod, Finset.prod_eq_zero_iff] at hs hSideCondition
  exact ⟨(s, 1), by simp, fun v ↦ by simpa [DivisorFiltrationData.windowLogLinearForm] using hs hSideCondition v⟩

theorem generated_bundle_mono {e e'} (h : e ≤ e') : D.saturatedDivisorFamily e ≤ D.saturatedDivisorFamily e' :=
  SaturatedGradedFamily.subspace_le_iff_coe_le.2 fun n ↦ D.divisor_generated_monotone h n

/-- The rank of the generated intersection is compared with the corresponding fiber intersection at a nonzero point. -/
theorem generated_fiber_intersection_rank (𝔟 : SaturatedGradedFamily M) {p} (hp : p ≠ 0) e : subspaceRank (M := M) (𝔟.b e ⊓ D.divisorConstrainedLevel e) ≤
    ∑ j ∈ Finset.range e, subspaceRank (M := M) (𝔟.evaluationFiber p ⊓ (D.saturatedDivisorFamily (j + 1)).evaluationFiber p) := by
  induction e with
  | zero => exact (rank_fin_zero_subspace _).le
  | succ e ih =>
    obtain ⟨q, hq⟩ := exists_off_divisor_nonvanishing_form D
    have hq' : -q ≠ 0 := neg_ne_zero.2 hq.1
    have key := rank_eq_evaluation_add_linear_kernel (M := M) hq' (𝔟.b (e + 1) ⊓ D.divisorConstrainedLevel (e + 1))
    rw [subspace_pullback_inf, 𝔟.sat _ _ _ (rotated_pair_ne_zero hq'), D.divisor_level_comap_off_divisor (by simpa using hq)] at key
    rw [Finset.sum_range_succ]
    linarith [asymptotic_inf_rank_le_fiber_rank 𝔟 (D.saturatedDivisorFamily (e + 1)) hp, (subspace_rank_mono ((subspace_map_mono _ (inf_le_inf_left _ (D.divisor_level_le_generated_of_le le_rfl))).trans
      (le_iSup_of_le (e + 1) le_rfl) : _ ≤ (𝔟.meet_closed (D.saturatedDivisorFamily (e + 1))).evaluationFiber (-q))).trans_eq (rank_evaluation_fiber_eq_asymptotic _ hq')]

/-- The intersection of the selected input steps lies in the fiber of the generated bundle at the summed index. -/
theorem iInf_input_steps_le_generated_fiber (j : Fin k → ℕ) p :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.saturatedDivisorFamily (1 + ∑ v, j v)).evaluationFiber p := by
  have hF (s) :
      IsLinearFormProduct (∏ v ∈ s, rowLinearPolynomial (D.g v) 0 ^ j v) (∑ v ∈ s, j v) := by
    induction s using Finset.induction_on with
    | empty => simpa using IsLinearFormProduct.one
    | insert v s h ih =>
      rw [Finset.prod_insert h, Finset.sum_insert h, add_comm]
      exact (linear_form_pow_is_homogeneous (substituted_linear_coeffs_ne_zero D v) (j v)).mul ih
  intro x hx
  have h1 : (fun _ : Fin 1 ↦ x ()) ∈ ((D.saturatedDivisorFamily (1 + ∑ v, j v)).b 1).1 := by
    rw [← comap_mul_matrix_of_saturated_family (D.saturatedDivisorFamily _).sat (hF Finset.univ) 1, mem_subspace_pullback]
    convert subspace_le_iff_coe_le.1 (D.divisor_level_le_generated_of_le le_rfl)
      (product_row_pow_coeff_vector_mem D j (w := x ()) fun v ↦ mem_subspace_iInf_of_finite.1 hx v) using 1
    · rfl
    funext r
    simp [generated_subspace_action_apply, polynomialMulMatrix, coeffVectorOfScalarMultiples]
  refine subspace_le_iff_coe_le.1 (le_iSup (fun n ↦ ((D.saturatedDivisorFamily (1 + ∑ v, j v)).b n).map (homogeneousEvaluationMatrix p n)) 1) ⟨_, h1, ?_⟩
  funext u
  simp [generated_subspace_action_apply, homogeneousEvaluationMatrix]

/-- The meet of the input filtration steps lies in the generated fiber filtration at the sum of their indices. -/
theorem iInf_steps_le_convolution_fiber_step (a : Fin k → ℝ) p : ⨅ v, (D.z v).step (a v) ≤ (D.divisorFiltration.evaluationFiber p).step (∑ v, a v) := by
  by_cases h : ∃ v, (D.R v : ℤ) < ⌈a v⌉
  · obtain ⟨v, h⟩ := h
    exact (iInf_le _ v).trans (((((D.int v).1 _).trans_le ((D.z v).anti (by exact_mod_cast h))).trans_eq (D.int v).2.2).trans bot_le)
  push Not at h
  set j : Fin k → ℕ := fun v ↦ ((D.R v : ℤ) - ⌈a v⌉).toNat
  have hj : ∀ v, (j v : ℤ) = D.R v - ⌈a v⌉ := fun v ↦ Int.toNat_of_nonneg (sub_nonneg.2 (h v))
  have hs : ∀ v, (D.z v).step (a v) = (D.z v).step (D.R v - j v) := fun v ↦ by
    rw [(D.int v).1, show ⌈a v⌉ = (D.R v : ℤ) - j v by have := hj v; omega]
    norm_cast
  have hceil : ⌈∑ v, a v⌉ ≤ ∑ v, ⌈a v⌉ := Int.ceil_le.2 (by push_cast; gcongr; apply Int.le_ceil)
  have hsum : ((∑ v, j v : ℕ) : ℤ) = D.totalWindowRadius - ∑ v, ⌈a v⌉ := by simp [DivisorFiltrationData.totalWindowRadius, hj, Finset.sum_sub_distrib]
  rw [iInf_congr hs, FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2]
  exact (iInf_input_steps_le_generated_fiber D j p).trans (evaluation_fiber_mono (generated_bundle_mono D (by rw [DivisorFiltrationData.signedRelRank]; omega)) p)

end PolynomialBundleEstimates
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}

/-- A morphism compatible with the input filtrations maps each generated polynomial space into the corresponding target generated space. -/
theorem generated_space_map_le {N : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.actOnFiltration2 (D.z v)) e : d.gradedTarget _ (D.divisorConstrainedLevel e) ≤ D'.divisorConstrainedLevel e := by
  classical
  unfold DivisorFiltrationData.divisorConstrainedLevel
  refine le_iInf fun v ↦ ((d.gradedTarget _).mono (iInf_le _ v)).trans ?_
  have hu := (homogeneous_substitution_det_ne_zero (D.det v) e).isUnit
  rw [d.morphism_matrix_map_of_left_inverse (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu), hg, hR, hz v]
  refine subspace_map_mono _ ?_
  unfold coordinateProduct
  exact le_iInf fun j ↦ ((d.gradedTarget _).mono (iInf_le _ j)).trans (d.le_comap _ _)
namespace DivisorFiltrationData
variable (D : DivisorFiltrationData M k)
theorem generated_fiber_step_eq p a : (D.divisorFiltration.evaluationFiber p).step a = (D.saturatedDivisorFamily (D.signedRelRank a)).evaluationFiber p :=
  (D.divisorFiltration.evaluation_fiber_steps_is_filtration p).filtration_action_step2 a
theorem generated_fiber_eq_of_avoids_nodes {p} (hp : D.IsOffDivisor p) : D.divisorFiltration.evaluationFiber p = D.evaluationFiber p :=
  ValuedFiltration.ext (funext fun a ↦ by rw [generated_fiber_step_eq, D.divisor_evaluation_filtration_step hp, D.divisor_generated_eval_off_divisor _ hp])
set_option linter.unusedVariables false in
theorem convolution_fiber_has_integral_cutoff {p} (hp : p ≠ 0) : IsBoundedIntegralFiltration (D.divisorFiltration.evaluationFiber p) D.totalWindowRadius := by
  refine ⟨fun a ↦ ?_, ?_, ?_⟩
  · simp only [generated_fiber_step_eq, signedRelRank, Int.ceil_intCast]
  · rw [generated_fiber_step_eq, show D.saturatedDivisorFamily _ = SaturatedGradedFamily.const ⊤ from SaturatedGradedFamily.ext <| funext fun e' ↦
      (D.divisor_generated_eq_top_of_radius_lt (by simp [signedRelRank, Int.ceil_neg]; omega) e').trans (const_top_family_apply e').symm, evaluation_fiber_const]
  · rw [generated_fiber_step_eq, show D.signedRelRank (D.totalWindowRadius + 1) = 0 by simp [signedRelRank], show D.saturatedDivisorFamily 0 = SaturatedGradedFamily.const ⊥ from
      SaturatedGradedFamily.ext <| funext fun e ↦ (D.divisor_generated_zero_eq_bot e).trans (const_bot_family_apply e).symm, evaluation_fiber_const]
/-- The rank of the generated space is the sum of the ranks of the corresponding fiber filtration steps. -/
theorem generated_rank_eq_sum_fiber_step_ranks {p} (hp : p ≠ 0) e :
    RankedSubspaceSystem.subspaceRank (D.divisorConstrainedLevel e) = ∑ j ∈ Finset.range e, RankedSubspaceSystem.subspaceRank ((D.divisorFiltration.evaluationFiber p).step (D.totalWindowRadius - j)) := by
  simp only [generated_fiber_step_eq, cutoff_index_sub_nat, rank_evaluation_fiber_eq_asymptotic _ hp, divisor_generated_rank_eq_slope, asymptoticSlope, Nat.add_one_sub_one]
  rw [Finset.sum_range_sub (fun j ↦ subspaceRank (D.divisorConstrainedLevel j)), rank_fin_zero_subspace, sub_zero]
theorem generated_fiber_mean_eq_sum {p} (hp : p ≠ 0) : (D.divisorFiltration.evaluationFiber p).slopeMoment = ∑ v, (D.z v).slopeMoment := by
  have h := (D.convolution_fiber_has_integral_cutoff hp).degree_realization_endpoint_identity
  have h' := D.rank_divisor_level_above_width 0
  rw [zero_add, Nat.cast_zero, zero_mul, zero_add] at h'
  rw [← D.generated_rank_eq_sum_fiber_step_ranks hp, h', Finset.sum_add_distrib, ← Finset.sum_mul] at h
  simp only [totalWindowRadius, Nat.cast_sum] at h
  linarith
/-- The truncated sum of generated ranks is determined by the squared fiber norm, the input means, and the ambient rank. -/
theorem sum_generated_ranks_eq_norm_formula {p} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.totalWindowRadius), RankedSubspaceSystem.subspaceRank (D.divisorConstrainedLevel (e + 1)) =
    (radialNorm (D.divisorFiltration.evaluationFiber p) ^ 2 + (2 * D.totalWindowRadius + 1) * ∑ v, (D.z v).slopeMoment + D.totalWindowRadius * (D.totalWindowRadius + 1) * M.totalValuation) / 2 := by
  have hI := D.convolution_fiber_has_integral_cutoff hp
  have h1 :=
    sum_range_sum_range_succ_eq_weighted (fun j ↦ subspaceRank ((D.divisorFiltration.evaluationFiber p).step (D.totalWindowRadius - j))) (2 * D.totalWindowRadius)
  simp only [← D.generated_rank_eq_sum_fiber_step_ranks hp] at h1
  have h3 (r : ℕ → ℝ) n : ∑ j ∈ Finset.range (2 * n), ((2 * n : ℕ) - j : ℝ) * r j =
      (∑ j ∈ Finset.range (2 * n), (2 * ((n : ℝ) - j) - 1) * r j + (2 * n + 1) * ∑ j ∈ Finset.range (2 * n), r j) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [h1, hI.radial_norm_sq_eq_weighted_rank_sum, ← D.generated_fiber_mean_eq_sum hp, h3, ← hI.degree_realization_endpoint_identity]
  ring
/-- The normalized ranks of intersections with the generated polynomial spaces converge to the bundle pairing. -/
theorem tendsto_generated_rank_pairing {𝔟} (h : 𝔟.HasBoundedDegreeDefect) : Tendsto
    (fun e : ℕ ↦ subspaceRank (M := M) (𝔟.b e ⊓ D.divisorConstrainedLevel e) - (e - D.totalWindowRadius) * 𝔟.endomorphismRank) atTop (𝓝 (D.familyDivisorDegree 𝔟)) := by
  have hq : ∑ v, 2 * D.R v = 2 * D.totalWindowRadius := by rw [totalWindowRadius, Finset.mul_sum]
  have hj := 𝔟.tendsto_simultaneous_jet_rank D.g D.det D.pairwise_distinct_directions (fun v ↦ 2 * D.R v) fun v ↦ integralStepWindow (D.z v) (D.R v)
  beta_reduce at hj
  rw [hq] at hj
  simp only [← divisor_level_eq_iInf_jet_comap] at hj
  rw [← tendsto_add_atTop_iff_nat (2 * D.totalWindowRadius)]
  convert (hj.sub h.tendsto_defect_sequence).sub_const (D.totalWindowRadius * 𝔟.endomorphismRank) using 1
  · funext e
    push_cast
    ring
  · simp only [familyDivisorDegree, SaturatedGradedFamily.finiteJetPairing, Finset.sum_sub_distrib, ← Finset.sum_mul, totalWindowRadius, Nat.cast_sum]
    ring_nf
/-- The generated bundle pairing is bounded by the pairing of the constant bundle fiber with the generated fiber filtration. -/
theorem bundle_pairing_le_const_fiber_pairing {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) {p} (hp : p ≠ 0) :
    D.familyDivisorDegree 𝔟 ≤ conePairing (ValuedFiltration.unitStep (𝔟.evaluationFiber p)) (D.divisorFiltration.evaluationFiber p) := by
  refine le_of_tendsto (D.tendsto_generated_rank_pairing h) (eventually_atTop.2 ⟨2 * D.totalWindowRadius, fun e he ↦ ?_⟩)
  have h1 := sum_step_ranks_eq_pairing_add (D.convolution_fiber_has_integral_cutoff hp) (𝔟.evaluationFiber p) he
  simp only [generated_fiber_step_eq, cutoff_index_sub_nat, rank_evaluation_fiber_eq_asymptotic _ hp] at h1
  linarith [generated_fiber_intersection_rank D 𝔟 hp e]
/-- The generated pairing on a step bundle agrees with its fiber pairing at every nonzero point. -/
theorem generated_bundle_step_pairing_eq_fiber e {p} (hp : p ≠ 0) :
    D.familyDivisorDegree (D.saturatedDivisorFamily e) = conePairing (ValuedFiltration.unitStep ((D.saturatedDivisorFamily e).evaluationFiber p)) (D.divisorFiltration.evaluationFiber p) := by
  refine le_antisymm (D.bundle_pairing_le_const_fiber_pairing (D.divisor_generated_has_bounded_defect e) hp) ?_
  have h1 :=
    sum_step_ranks_eq_pairing_add (D.convolution_fiber_has_integral_cutoff hp) ((D.saturatedDivisorFamily e).evaluationFiber p) (n := e + 2 * D.totalWindowRadius) (by omega)
  rw [Finset.sum_range_add] at h1
  have h2 : ∀ i ∈ Finset.range e,
      subspaceRank (M := M) ((D.saturatedDivisorFamily e).evaluationFiber p ⊓ (D.divisorFiltration.evaluationFiber p).step (D.totalWindowRadius - i)) =
        subspaceRank (M := M) ((D.divisorFiltration.evaluationFiber p).step (D.totalWindowRadius - i)) := fun i hi ↦ by
    rw [generated_fiber_step_eq, cutoff_index_sub_nat, inf_eq_right.2 (evaluation_fiber_mono (generated_bundle_mono D (by simp at hi; omega)) p)]
  have h3 : ∀ i ∈ Finset.range (2 * D.totalWindowRadius),
      subspaceRank (M := M) ((D.saturatedDivisorFamily e).evaluationFiber p ⊓ (D.divisorFiltration.evaluationFiber p).step (D.totalWindowRadius - (e + i : ℕ))) =
        D.asymptoticSlope e := fun i _ ↦ by
    rw [generated_fiber_step_eq, cutoff_index_sub_nat, inf_eq_left.2 (evaluation_fiber_mono (generated_bundle_mono D (by omega)) p),
      rank_evaluation_fiber_eq_asymptotic _ hp, divisor_generated_rank_eq_slope]
  rw [Finset.sum_congr rfl h2, ← D.generated_rank_eq_sum_fiber_step_ranks hp, Finset.sum_congr rfl h3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, rank_evaluation_fiber_eq_asymptotic _ hp, divisor_generated_rank_eq_slope] at h1
  push_cast at h1
  refine ge_of_tendsto (D.tendsto_generated_rank_pairing (D.divisor_generated_has_bounded_defect e)) (eventually_atTop.2 ⟨e, fun n hn ↦ ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h4 := subspace_rank_mono (le_inf (D.divisor_span_le_generated (by omega)) (D.divisor_span_le_constrained_level (by omega)) :
    D.monomialGeneratedLevel e (e + j) ≤ (D.saturatedDivisorFamily e).b (e + j) ⊓ D.divisorConstrainedLevel (e + j))
  rw [D.divisor_span_rank_eq_add_slope] at h4
  rw [divisor_generated_rank_eq_slope]
  push_cast
  linarith
/-- The sum of the pairings on two bundles is bounded by the sum of the pairings on their join and meet. -/
theorem bundle_pairing_add_le_sup_add_inf {𝔟 upperGradedFamily} (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    D.familyDivisorDegree 𝔟 + D.familyDivisorDegree upperGradedFamily ≤ D.familyDivisorDegree (𝔟.ofWeightedSteps upperGradedFamily) + D.familyDivisorDegree (𝔟.meet_closed upperGradedFamily) := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_generated_rank_pairing h).add (D.tendsto_generated_rank_pairing h'))
    ((D.tendsto_generated_rank_pairing (h.ofWeightedSteps h')).add (D.tendsto_generated_rank_pairing (h.meet_closed h'))) fun e ↦ ?_
  have hm := subspace_rank_modular (𝔟.b e ⊓ D.divisorConstrainedLevel e) (upperGradedFamily.b e ⊓ D.divisorConstrainedLevel e)
  have h1 : 𝔟.b e ⊓ D.divisorConstrainedLevel e ⊔ upperGradedFamily.b e ⊓ D.divisorConstrainedLevel e ≤ (𝔟.ofWeightedSteps upperGradedFamily).b e ⊓ D.divisorConstrainedLevel e :=
    sup_le (inf_le_inf_right _ (SaturatedGradedFamily.subspace_le_iff_coe_le.1 le_saturated_join_left e))
      (inf_le_inf_right _ (SaturatedGradedFamily.subspace_le_iff_coe_le.1 le_saturated_join_right e))
  have h2 : 𝔟.b e ⊓ D.divisorConstrainedLevel e ⊓ (upperGradedFamily.b e ⊓ D.divisorConstrainedLevel e) = (𝔟.meet_closed upperGradedFamily).b e ⊓ D.divisorConstrainedLevel e :=
    (inf_inf_distrib_right _ _ _).symm
  rw [h2] at hm
  linarith [subspace_rank_mono h1, congrArg (HMul.hMul ((e : ℝ) - D.totalWindowRadius)) (asymptotic_rank_join_add_inf h h')]
/-- Mapping the data to another ranked system can only increase the generated bundle pairing under the stated compatibility conditions. -/
theorem bundle_pairing_le_of_system_map {N : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (D' : DivisorFiltrationData N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.actOnFiltration2 (D.z v)) {𝔟} (h : 𝔟.HasBoundedDegreeDefect) : D.familyDivisorDegree 𝔟 ≤ D'.familyDivisorDegree (𝔟.inducedRankedMorphism d) := by
  obtain ⟨hf, hrk, -, -⟩ := 𝔟.induced_family_rank_defect_and_fibers d h
  have hAggregateEquality : D'.totalWindowRadius = D.totalWindowRadius := by simp [totalWindowRadius, hR]
  refine le_of_tendsto_of_tendsto' (D.tendsto_generated_rank_pairing h) (D'.tendsto_generated_rank_pairing hf) fun e ↦ ?_
  rw [hrk, hAggregateEquality]
  have h1 : d.gradedTarget _ (𝔟.b e ⊓ D.divisorConstrainedLevel e) ≤ (𝔟.inducedRankedMorphism d).b e ⊓ D'.divisorConstrainedLevel e :=
    ((d.gradedTarget _).mono.map_inf_le _ _).trans (inf_le_inf (graded_family_le_saturation (fun e ↦ d.gradedTarget (Fin e) (𝔟.b e)) e) (generated_space_map_le d D D' hg hR hz e))
  linarith [subspace_rank_mono h1, d.preserves_subspace_rank _ (𝔟.b e ⊓ D.divisorConstrainedLevel e)]
/-- The adjusted step function is integrable and integrates to the generated pairing. -/
private theorem generated_pairing_eq_adjusted_integral c :
    Integrable (fun a ↦ D.familyDivisorDegree (c.step a) - if a < 0 then ∑ v, (D.z v).slopeMoment else 0) ∧
      D.divisorDegree c = ∫ a, (D.familyDivisorDegree (c.step a) - if a < 0 then ∑ v, (D.z v).slopeMoment else 0) := by
  have hi := fun v ↦
    integrable_step_sub_strict_baseline c (fun 𝔟 : SaturatedGradedFamily M ↦ 𝔟.finiteJetPairing (D.g v) (D.z v) (D.R v))
      ((const_bundle_cutoff_pairing_eq (D.det v) (D.int v) ⊥).trans
        (by rw [ValuedFiltration.unit_step_bot_eq_zero, cone_pairing_zero_left]))
      ((const_bundle_cutoff_pairing_eq (D.det v) (D.int v) ⊤).trans (ValuedFiltration.pairing_unit_step_top_eq_moment _))
  have hd : Integrable fun a ↦ (c.step a).degreeDefect := by
    simpa using
      integrable_step_sub_strict_baseline c SaturatedGradedFamily.degreeDefect (const_family_bounded_zero_defect ⊥).2 (const_family_bounded_zero_defect ⊤).2
  have he : ∀ a, D.familyDivisorDegree (c.step a) - (if a < 0 then ∑ v, (D.z v).slopeMoment else 0) =
      ∑ v, ((c.step a).finiteJetPairing (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).slopeMoment else 0) -
        (c.step a).degreeDefect := by
    intro a
    split_ifs <;> simp [familyDivisorDegree, Finset.sum_sub_distrib, sub_right_comm]
  simp only [he]
  refine ⟨(integrable_finsetSum _ fun v _ ↦ hi v).sub hd, ?_⟩
  rw [integral_sub (integrable_finsetSum _ fun v _ ↦ hi v) hd,
    integral_finsetSum _ fun v _ ↦ hi v]
  rfl
/-- The integrated generated pairing is bounded by the pairing of the two fiber filtrations at any nonzero point. -/
private theorem generated_integral_le_fiber_pairing c {p} (hp : p ≠ 0) :
    D.divisorDegree c ≤ conePairing (c.evaluationFiber p) (D.divisorFiltration.evaluationFiber p) := by
  obtain ⟨hi, he⟩ := D.generated_pairing_eq_adjusted_integral c
  obtain ⟨hi', h⟩ := pairing_eq_integral_centered_step (c.evaluationFiber p) (D.divisorFiltration.evaluationFiber p)
  rw [D.generated_fiber_mean_eq_sum hp] at hi' h
  rw [he, h]
  refine integral_mono hi hi' fun a ↦ ?_
  simp only [FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2]
  exact sub_le_sub_right (D.bundle_pairing_le_const_fiber_pairing (c.deg a) hp) _
/-- The integrated generated pairing is bounded above by the generic bundle pairing. -/
theorem generated_integral_le_generic_pairing (c : FiniteGradedFamilyFiltration M) : D.divisorDegree c ≤ c.genericFiberPairing D.divisorFiltration :=
  ge_of_tendsto' (FiniteGradedFamilyFiltration.tendsto_fiber_pairing_generic c D.divisorFiltration) fun s ↦ D.generated_integral_le_fiber_pairing c (projective_coordinates_ne_zero s)
theorem generated_integral_self_eq_pairing : D.divisorDegree D.divisorFiltration = D.divisorFiltration.genericFiberPairing D.divisorFiltration := by
  have hp : ((1 : K), (0 : K)) ≠ 0 := by simp
  refine le_antisymm (D.generated_integral_le_generic_pairing _) (le_of_eq ?_)
  rw [generic_self_pairing_eq_fiber_norm_sq _ hp, ← cone_pairing_self, (D.generated_pairing_eq_adjusted_integral _).2,
    (pairing_eq_integral_centered_step _ _).2, D.generated_fiber_mean_eq_sum hp]
  congr 1
  funext a
  rw [generated_fiber_step_eq, ← D.generated_bundle_step_pairing_eq_fiber _ hp]
  rfl
end DivisorFiltrationData
/-- The bundle filtration distance between constructions with the same matrices is bounded by the sum of input distances. -/
theorem dist_generated_filtrations_le_sum (D D' : DivisorFiltrationData M k) (hg : D.g = D'.g) : D.divisorFiltration.genericFiberDistance D'.divisorFiltration ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have hD : ∀ E : DivisorFiltrationData M k, E.g = D.g → ∀ c, E.divisorDegree c = ∑ v, c.asymptoticJetPairing (D.g v) (E.z v) - c.degreeDefect := fun E h c ↦ by
    rw [DivisorFiltrationData.divisorDegree, Finset.sum_congr rfl fun v _ ↦ (slope_pairing_eq_at_cutoff (E.det v) c (E.int v)).symm, h]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
    slope_pairing_mixed_sub_le_dist (D.det v) D.divisorFiltration D'.divisorFiltration (D.z v) (D'.z v)
  simp only [← Finset.sum_mul, Finset.sum_sub_distrib] at hs
  unfold genericFiberDistance at hs ⊢
  exact sqrt_le_of_le_mul_sqrt (Finset.sum_nonneg fun v _ ↦ dist_nonneg) (by
    linarith [hD D rfl D'.divisorFiltration ▸ D.generated_integral_le_generic_pairing D'.divisorFiltration, hD D' hg.symm D.divisorFiltration ▸ D'.generated_integral_le_generic_pairing D.divisorFiltration,
      hD D rfl D.divisorFiltration ▸ D.generated_integral_self_eq_pairing, hD D' hg.symm D'.divisorFiltration ▸ D'.generated_integral_self_eq_pairing,
      generic_bundle_pairing_comm D.divisorFiltration D'.divisorFiltration])
/-- The distance between generated fiber filtrations with common matrices is bounded by the sum of input distances. -/
theorem dist_generated_fibers_le_sum (D D' : DivisorFiltrationData M k) (hg : D.g = D'.g) p (hp : p ≠ 0) :
    dist (D.divisorFiltration.evaluationFiber p) (D'.divisorFiltration.evaluationFiber p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine le_trans ?_ (dist_generated_filtrations_le_sum D D' hg)
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_norm_sq_sub_pairing, ← generic_self_pairing_eq_fiber_norm_sq _ hp, ← generic_self_pairing_eq_fiber_norm_sq _ hp]
  linarith [generic_pairing_le_fiber_pairing D.divisorFiltration D'.divisorFiltration hp]
/-- The pairings of the individual inputs sum to a lower bound for the pairing of the constructed output. -/
theorem sum_pairing_le_pairing (D : DivisorFiltrationData M k) p (hp : p ≠ 0) y :
    ∑ v, conePairing (D.z v) y ≤ conePairing (D.divisorFiltration.evaluationFiber p) y := by
  have hS := fun S ↦ by
    have := D.bundle_pairing_le_const_fiber_pairing (const_family_bounded_zero_defect S).1 hp
    rwa [DivisorFiltrationData.familyDivisorDegree, (const_family_bounded_zero_defect S).2, sub_zero, evaluation_fiber_const,
      Finset.sum_congr rfl fun v _ ↦ const_bundle_cutoff_pairing_eq (D.det v) (D.int v) S] at this
  have h := fun v ↦ pairing_eq_integral_centered_step y (D.z v)
  obtain ⟨hi, he⟩ := pairing_eq_integral_centered_step y (D.divisorFiltration.evaluationFiber p)
  rw [cone_pairing_comm, he, Finset.sum_congr rfl fun v _ ↦ (cone_pairing_comm _ _).trans (h v).2,
    ← integral_finsetSum _ fun v _ ↦ (h v).1]
  refine integral_mono (integrable_finsetSum _ fun v _ ↦ (h v).1) hi fun a ↦ ?_
  have := hS (y.step a)
  simp only [Finset.sum_sub_distrib, D.generated_fiber_mean_eq_sum hp]
  split_ifs <;> simp <;> linarith
/-- At any nonzero projective coordinate, the construction on two filtrations gives their binary convolution. -/
theorem generated_fiber_two_eq_box (D : DivisorFiltrationData M 2) p (hp : p ≠ 0) : D.divisorFiltration.evaluationFiber p = D.z 0 ⊞₂ D.z 1 := by
  refine (ValuedFiltration.box_eq_of_step_inf_le_of_moment_le (fun a b ↦ ?_) ?_).symm
  · have h := iInf_steps_le_convolution_fiber_step D ![a, b] p
    rw [Fin.sum_univ_two] at h
    refine le_trans (le_iInf fun v ↦ ?_) h
    fin_cases v
    exacts [inf_le_left, inf_le_right]
  · rw [D.generated_fiber_mean_eq_sum hp, Fin.sum_univ_two]
theorem generated_fiber_one_eq_input (D : DivisorFiltrationData M 1) p (hp : p ≠ 0) : D.divisorFiltration.evaluationFiber p = D.z 0 := by
  refine (ValuedFiltration.eq_of_step_le_of_moment_le (fun a ↦ ?_) ?_).symm
  · simpa using iInf_steps_le_convolution_fiber_step D (fun _ ↦ a) p
  · rw [D.generated_fiber_mean_eq_sum hp, Fin.sum_univ_one]
theorem generated_fiber_empty_eq_zero (D : DivisorFiltrationData M 0) p (hp : p ≠ 0) : D.divisorFiltration.evaluationFiber p = 0 := by
  have hI := D.convolution_fiber_has_integral_cutoff hp
  rw [show D.totalWindowRadius = 0 by simp [DivisorFiltrationData.totalWindowRadius]] at hI
  refine (ValuedFiltration.eq_of_step_le_of_moment_le (fun a ↦ ?_) ?_).symm
  · rw [ValuedFiltration.zero_filtration_step]
    split_ifs with ha
    · exact hI.2.1.symm.trans_le ((D.divisorFiltration.evaluationFiber p).anti (by simpa using ha))
    · exact bot_le
  · simp [D.generated_fiber_mean_eq_sum hp, ValuedFiltration.slope_moment_zero]
end PolynomialFiltrations
end Shukta
end
end
@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone
namespace PolynomialFiltrations
namespace GeneratedPolynomialSpaces
open SubspaceSystem SubspaceSystem.Sub
variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K} {k k' : ℕ} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

/-- Maps a product of coordinate subspaces by the matrix of the binary-form basis. -/
def rowBasisProductSubspace (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) e : M.Sub (Fin e) :=
  (coordinateProduct fun j : Fin e ↦ X j).map (homogeneousSubstitutionMatrix g e)

theorem binary_basis_map_eq_comap_inv (hg : g.det ≠ 0) {e} (A : M.Sub (Fin e)) :
    A.map (homogeneousSubstitutionMatrix g e) = A.pullbackTensorValuation (homogeneousSubstitutionMatrix g⁻¹ e) := by
  refine subspace_map_eq_pullback_inverse ?_ ?_ A <;> simp [← homogeneous_substitution_matrix_mul, hg, homogeneous_substitution_matrix_one]

theorem row_basis_product_eq_top (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) e : rowBasisProductSubspace g X e = ⊤ := by
  simp only [rowBasisProductSubspace, hX, coordinate_product_top, binary_basis_map_eq_comap_inv hg, subspace_pullback_top]

/-- A proportional first row and monotone component spaces give containment of the corresponding transformed products. -/
private theorem row_basis_product_le_of_row_smul (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) e :
    rowBasisProductSubspace g' X e ≤ rowBasisProductSubspace g X e := by
  have hu := hg.isUnit
  have hW : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.mul_apply]
    simp_rw [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hu]
    simp
  rw [rowBasisProductSubspace, rowBasisProductSubspace, ← Matrix.nonsing_inv_mul_cancel_right g g' hu, homogeneous_substitution_matrix_mul, ← subspace_map_map_eq_mul]
  exact subspace_map_mono _ (triangular_map_coordinate_product_le (fun a b hab ↦ hX hab) fun i j hij ↦
    X_pow_dvd_iff.1 (dvd_mul_of_dvd_left (by simp [rowLinearPolynomial, hW, mul_pow]) _) i hij)

/-- The transformed product of a monotone family is unchanged when the first rows of the invertible matrices are proportional. -/
theorem row_basis_product_eq_of_row_smul (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) e :
    rowBasisProductSubspace g' X e = rowBasisProductSubspace g X e := by
  have hc : c ≠ 0 := by rintro rfl; simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1] at hg'
  exact le_antisymm (row_basis_product_le_of_row_smul hg h hX e) (row_basis_product_le_of_row_smul hg' (c := c⁻¹) (by simp [h, smul_smul, hc]) hX e)

private theorem first_monomial_shift_action {e} y : generated_subspace_action M.W (linearPolynomialMulMatrix (1 : K) 0 e) y = Fin.cons 0 y := by
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [generated_subspace_action_apply, linearPolynomialMulMatrix, Fin.val_inj]
  exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp_all

private theorem coordinate_product_cons_bot (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) e :
    (coordinateProduct fun j : Fin (e + 1) ↦ X' j) = (coordinateProduct fun j : Fin e ↦ X j).map (linearPolynomialMulMatrix 1 0 e) := by
  ext x
  rw [mem_subspace_map, mem_coordinate_product_iff]
  simp_rw [first_monomial_shift_action]
  constructor
  · intro hx
    have h0 : x 0 = 0 := congrFun (by simpa [h₀] using hx 0) ()
    refine ⟨Fin.tail x, (mem_coordinate_product_iff _ _).2 fun j ↦ by simpa [h, Fin.tail] using hx j.succ, ?_⟩
    rw [← h0, Fin.cons_self_tail]
  · rintro ⟨y, hy, rfl⟩ j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [h₀]
      rfl
    · simpa [h] using (mem_coordinate_product_iff _ _).1 hy j

/-- Prepending a bottom component corresponds to mapping the transformed product by multiplication by the first row polynomial. -/
theorem row_basis_product_succ_eq_map (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) e :
    rowBasisProductSubspace g X' (e + 1) = (rowBasisProductSubspace g X e).map (linearPolynomialMulMatrix (g 0 0) (g 0 1) e) := by
  simp [rowBasisProductSubspace, coordinate_product_cons_bot h₀ h, subspace_map_map_eq_mul, GradedSaturation.substitution_mul_linear_matrix]

/-- Taking the preimage under multiplication by a linear form transverse to the first row gives the previous transformed product. -/
theorem row_basis_product_comap_linear_form (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (rowBasisProductSubspace g X (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β e) = rowBasisProductSubspace g X e :=
  PolynomialFamilyGeneration.chart_family_linear_comap_eq hg hX (sub_ne_zero.2 h) e

/-- Selects the filtration step at the cutoff minus the given index. -/
def indexedStep (D : DivisorFiltrationData M k) (v : Fin k) (j : ℕ) := (D.z v).step (D.R v - j)

theorem indexed_step_monotone (D : DivisorFiltrationData M k) (v : Fin k) : Monotone (indexedStep D v) := fun _ _ hij ↦
  (D.z v).anti (by gcongr)

/-- An element belongs to the generated space exactly when it belongs to every input transformed product. -/
theorem mem_generated_space_iff {D : DivisorFiltrationData M k} {e : ℕ} {x} :
    x ∈ (D.divisorConstrainedLevel e).1 ↔ ∀ v, x ∈ (rowBasisProductSubspace (D.g v) (indexedStep D v) e).1 :=
  RankedSubspaceSystem.mem_subspace_iInf_of_finite (S := fun v ↦ rowBasisProductSubspace (D.g v) (indexedStep D v) e)

/-- Replaces the cutoffs of convolution data with another choice satisfying the integral cutoff conditions. -/
def withIntegralCutoffs (D : DivisorFiltrationData M k) (R : Fin k → ℕ) h := { D with R := R, int := h }

theorem convolution_data_ext_fields {D D' : DivisorFiltrationData M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) :
    D' = D := by
  cases D; cases D'; subst hg hz hR; rfl

/-- Two families of filtrations admit a common choice of integral cutoffs. -/
theorem exists_common_integral_cutoffs (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData N k) :
    ∃ R : Fin k → ℕ, (∀ v, IsBoundedIntegralFiltration (D.z v) (R v)) ∧ ∀ v, IsBoundedIntegralFiltration (D'.z v) (R v) :=
  ⟨fun v ↦ max (D.R v) (D'.R v), fun v ↦ (D.int v).mono (le_max_left _ _), fun v ↦ (D'.int v).mono (le_max_right _ _)⟩

/-- Increasing one cutoff by one maps the generated space to the new successor space by multiplication by the corresponding row polynomial. -/
theorem generated_space_succ_of_cutoff_succ {D D' : DivisorFiltrationData M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v} (hR : D'.R = D.R + Pi.single v 1) e :
    D'.divisorConstrainedLevel (e + 1) = (D.divisorConstrainedLevel e).map (linearPolynomialMulMatrix (D.g v 0 0) (D.g v 0 1) e) := by
  have hl : ∀ w ≠ v, indexedStep D' w = indexedStep D w := fun w hw' ↦
    funext fun j ↦ by simp [indexedStep, hz, hR, hw']
  have hc := fun w (hw' : w ≠ v) ↦ row_basis_product_comap_linear_form (D.det w) (D.pairwise_distinct_directions hw') (indexed_step_monotone D w) e
  have hm := row_basis_product_succ_eq_map (g := D.g v) (X := indexedStep D v) (X' := indexedStep D' v)
    (by simpa [indexedStep, hz, hR] using (D.int v).2.2) (fun j ↦ by simp [indexedStep, hz, hR]) e
  ext x
  rw [mem_generated_space_iff, mem_subspace_map]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_subspace_map.1 (hm ▸ hg ▸ hx v)
    refine ⟨y, mem_generated_space_iff.2 fun w ↦ ?_, rfl⟩
    by_cases hw' : w = v
    · exact hw' ▸ hy
    · rw [← hc w hw', mem_subspace_pullback]; simpa only [hg, hl w hw'] using hx w
  · rintro ⟨y, hy, rfl⟩ w
    rw [hg]
    by_cases hw' : w = v
    · subst hw'; rw [hm]; exact ⟨y, mem_generated_space_iff.1 hy w, rfl⟩
    · rw [hl w hw', ← mem_subspace_pullback, hc w hw']; exact mem_generated_space_iff.1 hy w

private theorem coordinate_product_image_le {f} {J} [Fintype J] {A B : J → M.Sub Unit}
    (h : ∀ j, (A j).endomorphismImage f ≤ B j) : (coordinateProduct A).endomorphismImage f ≤ coordinateProduct B :=
  endomorphism_image_le_iff.2 fun x hx ↦
    (mem_coordinate_product_iff _ _).2 fun j ↦ endomorphism_image_le_iff.1 (h j) (fun _ ↦ x j) ((mem_coordinate_product_iff _ _).1 hx j)

/-- Embedding the input family, shifting its indices compatibly, and adding zero inputs preserve the generated spaces. -/
theorem generated_space_eq_of_shift_embedding {D : DivisorFiltrationData M k} {D' : DivisorFiltrationData M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translateLevels (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (hZeroCondition : ∀ w ∉ Set.range e, D'.R w = 0) n : D'.divisorConstrainedLevel n = D.divisorConstrainedLevel n := by
  have hs : ∀ v, rowBasisProductSubspace (D'.g (e v)) (indexedStep D' (e v)) n = rowBasisProductSubspace (D.g v) (indexedStep D v) n := fun v ↦ by
    obtain ⟨c, hc⟩ := hg v
    have hl : indexedStep D' (e v) = indexedStep D v := funext fun j ↦ by
      have : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
      simp only [indexedStep, hz, ValuedFiltration.step_translate_levels, this]; congr 1; ring
    rw [row_basis_product_eq_of_row_smul (D.det v) (D'.det _) hc (indexed_step_monotone D' _), hl]
  ext x
  simp only [mem_generated_space_iff]
  refine ⟨fun h v ↦ hs v ▸ h (e v), fun h w ↦ ?_⟩
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact (hs v).symm ▸ h v
  · rw [row_basis_product_eq_top (D'.det w) fun j ↦ by simp [indexedStep, h0 w hw, hZeroCondition w hw, ValuedFiltration.zero_filtration_step]]
    trivial

/-- Right multiplication of the input matrices transforms the generated space by the corresponding binary-form matrix. -/
theorem generated_space_change_basis {D D' : DivisorFiltrationData M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) n : D'.divisorConstrainedLevel n = (D.divisorConstrainedLevel n).map (homogeneousSubstitutionMatrix (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  simp only [DivisorFiltrationData.divisorConstrainedLevel, hg, hz, hR, homogeneous_substitution_matrix_mul, ← Sub.subspace_map_map_eq_mul, GradedSaturation.subst_map_eq_inverse_comap γ,
      RankedSubspaceSystem.matrix_comap_iInf]

/-- A system homomorphism preserving the stated structure commutes with generated transition spaces. -/
theorem hom_app_generated_transition_eq {φ : M.toSubspaceSystem.Hom N.toSubspaceSystem} (hφ : RankedSubspaceSystem.IsRankPreservingHom φ) {D : DivisorFiltrationData M k} {D' : DivisorFiltrationData N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) e e' :
    D'.divisorGeneratedFamily e e' = φ.app _ (D.divisorGeneratedFamily e e') := by
  have hG : ∀ n, D'.divisorConstrainedLevel n = φ.app _ (D.divisorConstrainedLevel n) := fun n ↦ by
    simp only [DivisorFiltrationData.divisorConstrainedLevel, hφ.rank_preserving_hom_app_iInf, φ.app_map_eq, hom_app_coordinate_product, hz, hg, hR]
  have hAggregateEquality : D'.totalWindowRadius = D.totalWindowRadius := by simp only [DivisorFiltrationData.totalWindowRadius, hR]
  have hl : D'.divisorVanishingPolynomial = D.divisorVanishingPolynomial := by simp only [DivisorFiltrationData.divisorVanishingPolynomial, hg, hR]
  simp only [DivisorFiltrationData.divisorGeneratedFamily]
  rw [hAggregateEquality, hl]
  simp only [DivisorFiltrationData.monomialGeneratedLevel, hG, φ.app_pullback_eq, hφ.rank_preserving_hom_app_iSup, φ.app_map_eq]

/-- Containment for the endomorphism images of input steps implies containment for the images of generated spaces. -/
theorem generated_space_endomorphism_image_le {f} {D D' : DivisorFiltrationData M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).endomorphismImage f ≤ (D'.z v).step a) n : (D.divisorConstrainedLevel n).endomorphismImage f ≤ D'.divisorConstrainedLevel n := by
  simp only [DivisorFiltrationData.divisorConstrainedLevel, hg, hR]
  exact le_iInf fun v ↦ (Sub.endomorphism_image_mono f (iInf_le _ v)).trans <| by
    rw [endomorphism_image_matrix_map_comm]; exact subspace_map_mono _ (coordinate_product_image_le fun j ↦ hz v _)

/-- Takes the componentwise preimage of a bundle under a system endomorphism. -/
def bundleEndomorphismPreimage (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (𝔟 : SaturatedGradedFamily M) : SaturatedGradedFamily M :=
  ⟨fun e ↦ (𝔟.b e).endomorphismPreimage f, fun α β e h ↦ Sub.ext fun x ↦ by
    show (fun i ↦ f.1 (generated_subspace_action _ (linearPolynomialMulMatrix α β e) x i)) ∈ (𝔟.b (e + 1)).1 ↔ (fun i ↦ f.1 (x i)) ∈ (𝔟.b e).1
    rw [← endomorphism_commutes_matrix_action, ← 𝔟.sat α β e h]; rfl⟩

/-- Levelwise containment under an endomorphism implies the corresponding containment on every evaluated fiber. -/
theorem bundle_fiber_endomorphism_image_le {f} {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : ∀ e, (𝔟.b e).endomorphismImage f ≤ upperGradedFamily.b e) p :
    (𝔟.evaluationFiber p).endomorphismImage f ≤ upperGradedFamily.evaluationFiber p := by
  simp only [SaturatedGradedFamily.evaluationFiber, RankedSubspaceSystem.endomorphism_image_iSup]
  exact iSup_mono fun e ↦ (endomorphism_image_matrix_map_comm f _ _).trans_le (subspace_map_mono _ (h e))

theorem bundle_change_basis_le_iff γ {𝔟 upperGradedFamily : SaturatedGradedFamily M} : 𝔟.changeProjectiveCoordinates γ ≤ upperGradedFamily ↔ 𝔟 ≤ upperGradedFamily.changeProjectiveCoordinates γ⁻¹ := by
  rw [SaturatedGradedFamily.subspace_le_iff_coe_le, SaturatedGradedFamily.subspace_le_iff_coe_le]
  refine forall_congr' fun e ↦ ?_
  change (𝔟.b e).map _ ≤ _ ↔ _ ≤ (upperGradedFamily.b e).map _
  rw [subspace_map_le_iff_le_pullback, GradedSaturation.subst_map_eq_inverse_comap γ⁻¹, inv_inv]

section Cells
variable {c : IntegralOppositePair M} {π : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra}

/-- Bounds on the individual cell projections give a bound for the meet with a scaled filtration step. -/
theorem step_inf_scaled_step_le_of_cells (mul_eq_zero_of_ne : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.endomorphismImage (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).endomorphismImage (π m) ≤ y.step (a + n * m)) a b :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  refine (Sub.endomorphism_image_one _).symm.le.trans (total ▸ endomorphism_image_sum_le_of_forall fun m _ ↦ ?_)
  by_cases hm : (n : ℝ) * m < b
  · refine ((Sub.endomorphism_image_preimage_gc _).monotone_l inf_le_right).trans ((Sub.endomorphism_image_preimage_gc _).le_iff_le.2 ?_ |>.trans bot_le)
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.cast_zero, zero_mul] at hm
      simp [ValuedFiltration.zero_filtration_step, not_le.2 hm]
    refine le_trans ?_ ((steps (m + 1)).le.trans (iSup₂_le fun i hi ↦ (Sub.endomorphism_image_preimage_gc _).le_iff_le.1 ?_))
    · rw [ValuedFiltration.smul_filtration_step (by exact_mod_cast hn), NNReal.coe_natCast, c.int.1]
      exact c.z.anti (Int.cast_le.2 (Int.lt_ceil.2 ((lt_div_iff₀ (by positivity)).2 (by push_cast; linarith))))
    · rw [← Sub.endomorphism_image_mul, mul_eq_zero_of_ne m i (by omega), Sub.endomorphism_image_zero]
  · exact ((Sub.endomorphism_image_preimage_gc _).monotone_l inf_le_left).trans ((h m a).trans (y.anti (by linarith)))

/-- The projection of a shifted step into a compatible cell lies in the corresponding convolution step. -/
theorem cell_image_shifted_step_le_box (integerMatrixSubspaceImage : ∀ m, Sub.endomorphismImage (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).endomorphismImage (π m) ≤ x.step a) (n : ℕ) m a :
    ((x.translateLevels (n * m : ℤ)).step a).endomorphismImage (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  have : Sub.endomorphismImage (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
    rw [integerMatrixSubspaceImage]; refine inf_le_left.trans ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ValuedFiltration.zero_filtration_step]
    · rw [ValuedFiltration.smul_filtration_step (by exact_mod_cast hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
  rw [ValuedFiltration.step_translate_levels]
  refine (le_inf (keep _ m) (((Sub.endomorphism_image_preimage_gc _).monotone_l le_top).trans this)).trans ?_
  convert ValuedFiltration.step_inf_le_box_step_add x _ (a - ((n * m : ℤ) : ℝ)) (n * m) using 2; push_cast; ring
end Cells

variable [Infinite K]

/-- The generated filtration steps are unchanged when all admissible cutoffs are increased. -/
private theorem generated_step_eq_of_cutoff_le (a : ℝ) {D D' : DivisorFiltrationData M k} (hg : D'.g = D.g) (hz : D'.z = D.z)
    (hle : D.R ≤ D'.R) : D'.divisorFiltration.step a = D.divisorFiltration.step a := by
  obtain ⟨n, hn⟩ : ∃ n, D'.totalWindowRadius = D.totalWindowRadius + n := Nat.exists_eq_add_of_le (Fintype.sum_mono hle)
  induction n generalizing D with
  | zero =>
    rw [convolution_data_ext_fields hg hz (hle.eq_or_lt.resolve_right fun h ↦ (Fintype.sum_strictMono h).ne hn.symm).symm]
  | succ n ih =>
    obtain ⟨-, v, hv⟩ := Pi.lt_def.1 <| lt_of_le_of_ne hle fun h ↦ by
      simp only [DivisorFiltrationData.totalWindowRadius, h] at hn; omega
    let D₁ := withIntegralCutoffs D (D.R + Pi.single v 1) fun w ↦ (D.int w).mono (Nat.le_add_right _ _)
    have e1 : D₁.totalWindowRadius = D.totalWindowRadius + 1 := by simp [D₁, withIntegralCutoffs, DivisorFiltrationData.totalWindowRadius, Finset.sum_add_distrib]
    rw [ih (D := D₁) hg hz (fun w ↦ by have := hle w; by_cases h : w = v <;> simp [D₁, withIntegralCutoffs, h] <;> omega) (by omega)]
    show D₁.saturatedDivisorFamily (D₁.signedRelRank a) = D.saturatedDivisorFamily (D.signedRelRank a)
    have key : D₁.signedRelRank a = D.signedRelRank a + 1 ∨ (D₁.signedRelRank a = 0 ∧ D.signedRelRank a = 0) := by
      simp only [DivisorFiltrationData.signedRelRank, e1]; push_cast; omega
    rcases key with hi | ⟨h0, h0'⟩
    · rw [hi]
      have hl : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h ↦ D.det v (by simp_all [Matrix.det_fin_two])
      have hG := generated_space_succ_of_cutoff_succ (D := D) (D' := D₁) (v := v) rfl rfl rfl (D.signedRelRank a)
      refine le_antisymm (D₁.divisor_generated_le_of_level_le ?_) (D.divisor_generated_le_of_level_le ?_)
      · rw [hG, subspace_map_le_iff_le_pullback, (D.saturatedDivisorFamily _).sat _ _ _ hl]; exact D.divisor_level_le_generated_of_le le_rfl
      · rw [← (D₁.saturatedDivisorFamily _).sat _ _ _ hl, ← subspace_map_le_iff_le_pullback, ← hG]; exact D₁.divisor_level_le_generated_of_le le_rfl
    · rw [h0, h0']
      exact SaturatedGradedFamily.ext (funext fun e' ↦ (D₁.divisor_generated_zero_eq_bot e').trans (D.divisor_generated_zero_eq_bot e').symm)

theorem generated_step_with_cutoffs (D : DivisorFiltrationData M k) (R : Fin k → ℕ) h :
    (withIntegralCutoffs D R h).divisorFiltration = D.divisorFiltration := by
  have := fun a ↦ (generated_step_eq_of_cutoff_le a (D := withIntegralCutoffs D R h) (D' := withIntegralCutoffs D (R ⊔ D.R) fun v ↦ (D.int v).mono le_sup_right)
    rfl rfl le_sup_left).symm.trans (generated_step_eq_of_cutoff_le a (D := D) rfl rfl le_sup_right)
  unfold DivisorFiltrationData.divisorFiltration; congr 1; exact funext this

/-- Identical generated spaces and a shift in the total cutoff give the corresponding shift of the bundle filtration. -/
theorem generated_step_shift_of_total_cutoff {D : DivisorFiltrationData M k} {D' : DivisorFiltrationData M k'} {q} (hG : ∀ n, D'.divisorConstrainedLevel n = D.divisorConstrainedLevel n)
    (hR : (D'.totalWindowRadius : ℤ) = D.totalWindowRadius + q) a : D'.divisorFiltration.step (a + q) = D.divisorFiltration.step a := by
  show D'.saturatedDivisorFamily (D'.signedRelRank (a + q)) = D.saturatedDivisorFamily (D.signedRelRank a)
  have : D'.signedRelRank (a + q) = D.signedRelRank a := by
    simp only [DivisorFiltrationData.signedRelRank, Int.ceil_add_intCast, hR]; congr 1; ring
  rw [this]
  exact le_antisymm (D'.divisor_generated_le_of_level_le ((hG _).le.trans (D.divisor_level_le_generated_of_le le_rfl)))
    (D.divisor_generated_le_of_level_le ((hG _).ge.trans (D'.divisor_level_le_generated_of_le le_rfl)))

/-- Componentwise containment on input filtration steps extends to the images of generated transition spaces. -/
theorem generated_transition_image_le {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} {D D' : DivisorFiltrationData M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).endomorphismImage f ≤ (D'.z v).step a) e e' :
    (D.divisorGeneratedFamily e e').endomorphismImage f ≤ D'.divisorGeneratedFamily e e' := by
  have h : D.saturatedDivisorFamily e ≤ bundleEndomorphismPreimage f (D'.saturatedDivisorFamily e) :=
    D.divisor_generated_le_of_level_le ((endomorphism_image_preimage_gc f _ _).1 ((generated_space_endomorphism_image_le hg hR hz e).trans (D'.divisor_level_le_generated_of_le le_rfl)))
  exact (endomorphism_image_preimage_gc f _ _).2 (SaturatedGradedFamily.subspace_le_iff_coe_le.1 h e')

/-- An endomorphism that maps each input step into its counterpart does the same on every component of the generated filtration steps. -/
theorem generated_step_component_image_le {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} {D D' : DivisorFiltrationData M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).endomorphismImage f ≤ (D'.z v).step a) a e :
    ((D.divisorFiltration.step a).b e).endomorphismImage f ≤ (D'.divisorFiltration.step a).b e := by
  obtain ⟨R, h, h'⟩ := exists_common_integral_cutoffs D D'
  rw [← generated_step_with_cutoffs D R h, ← generated_step_with_cutoffs D' R h']
  exact generated_transition_image_le (D := withIntegralCutoffs D R h) (D' := withIntegralCutoffs D' R h') hg rfl hz _ e

end GeneratedPolynomialSpaces
open GeneratedPolynomialSpaces
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}

/-- An embedding with shifted inputs and zero extra inputs shifts the generated filtration by the sum of the input shifts. -/
theorem generated_step_shift_of_embedding {k' : ℕ} (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translateLevels (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) a : D'.divisorFiltration.step (a + (∑ v, q v : ℤ)) = D.divisorFiltration.step a := by
  let R₁ : Fin k → ℕ := fun v ↦ D.R v + 2 * (q v).natAbs
  let R₂ : Fin k' → ℕ := Function.extend e (fun v ↦ ((R₁ v : ℤ) + q v).toNat) 0
  have h₁ : ∀ v, IsBoundedIntegralFiltration (D.z v) (R₁ v) := fun v ↦ (D.int v).mono (Nat.le_add_right _ _)
  have hR : ∀ v, (R₂ (e v) : ℤ) = R₁ v + q v := fun v ↦ by
    simp only [R₂, R₁, e.injective.extend_apply]
    omega
  have hoff : ∀ w ∉ Set.range e, R₂ w = 0 := fun w hw ↦
    Function.extend_apply' _ _ _ (by simpa using hw)
  have h₂ : ∀ w, IsBoundedIntegralFiltration (D'.z w) (R₂ w) := fun w ↦ by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      refine hz v ▸ ((D.int v).translateLevels (q v)).mono ?_
      have := hR v
      simp only [R₁] at this ⊢
      omega
    · exact h0 w hw ▸ hoff w hw ▸ IsBoundedIntegralFiltration.inducedConstruction
  rw [← generated_step_with_cutoffs D' R₂ h₂, ← generated_step_with_cutoffs D R₁ h₁]
  refine generated_step_shift_of_total_cutoff (generated_space_eq_of_shift_embedding (D := withIntegralCutoffs D R₁ h₁)
    (D' := withIntegralCutoffs D' R₂ h₂) hg hz h0 hR hoff) ?_ a
  change ((∑ w, R₂ w : ℕ) : ℤ) = ((∑ v, R₁ v : ℕ) : ℤ) + ∑ v, q v
  push_cast
  rw [← Finset.sum_add_distrib]
  exact (Fintype.sum_of_injective e e.injective _ _ (by simpa using hoff) fun v ↦ (hR v).symm).symm

/-- Embedding and shifting the inputs shifts the fiber filtration by the total input shift, with invariance under nonzero rescaling of the fiber coordinate. -/
theorem generated_fiber_shift_of_embedding {k' : ℕ} (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translateLevels (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) p (c : K) (hc : c ≠ 0) :
    D'.divisorFiltration.evaluationFiber (c • p) = (D.divisorFiltration.evaluationFiber p).translateLevels (∑ v, q v : ℤ) := by
  refine ValuedFiltration.ext (funext fun b ↦ ?_)
  simp only [ValuedFiltration.step_translate_levels, FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2]
  rw [SaturatedGradedFamily.evaluation_fiber_smul_of_ne_zero _ _ hc, ← generated_step_shift_of_embedding D D' e q hg hz h0, sub_add_cancel]

theorem generated_step_mono_inputs (D D' : DivisorFiltrationData M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.divisorFiltration.step a ≤ D'.divisorFiltration.step a :=
  SaturatedGradedFamily.subspace_le_iff_coe_le.2 fun e ↦ by
    simpa only [SubspaceSystem.Sub.endomorphism_image_one] using generated_step_component_image_le (f := 1) hg.symm
      (fun v b ↦ by simpa only [SubspaceSystem.Sub.endomorphism_image_one] using hz v b) a e

/-- Changing all input matrices by right multiplication gives the corresponding change of basis of each generated step. -/
theorem generated_step_change_basis (D D' : DivisorFiltrationData M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.divisorFiltration.step a = (D.divisorFiltration.step a).changeProjectiveCoordinates γ := by
  set E := withIntegralCutoffs D' D.R fun v ↦ hz ▸ D.int v
  rw [← generated_step_with_cutoffs D' D.R fun v ↦ hz ▸ D.int v]
  refine le_antisymm (E.divisor_generated_le_of_level_le ?_) ((bundle_change_basis_le_iff γ).2 (D.divisor_generated_le_of_level_le ?_))
  · rw [generated_space_change_basis (D' := E) γ hg hz rfl]; exact SubspaceSystem.Sub.subspace_map_mono _ (D.divisor_level_le_generated_of_le le_rfl)
  · rw [generated_space_change_basis (D := E) (D' := D) γ⁻¹ (fun v ↦ by simp [E, withIntegralCutoffs, hg, mul_assoc]) hz.symm rfl]
    exact SubspaceSystem.Sub.subspace_map_mono _ (E.divisor_level_le_generated_of_le le_rfl)

/-- Changing the matrices by a common right factor changes the fiber argument by that matrix action. -/
theorem generated_fiber_change_coordinates (D D' : DivisorFiltrationData M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) p :
    D'.divisorFiltration.evaluationFiber p = D.divisorFiltration.evaluationFiber (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  simp only [FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2]
  rw [generated_step_change_basis D D' (Matrix.nonsingInvUnit γ (isUnit_iff_ne_zero.2 hγ)) hg hz a, SaturatedGradedFamily.change_coordinates_evaluation_fiber]
  rfl

/-- The map induced by a rank-preserving homomorphism commutes with the generated fiber filtration. -/
theorem generated_fiber_map_eq {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = RankedSubspaceSystem.mapFiltration φ hφ (D.z v)) p :
    D'.divisorFiltration.evaluationFiber p = RankedSubspaceSystem.mapFiltration φ hφ (D.divisorFiltration.evaluationFiber p) := by
  obtain ⟨R, hR, hR'⟩ := exists_common_integral_cutoffs D D'
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  change (D'.divisorFiltration.step a).evaluationFiber p = φ.app Unit ((D.divisorFiltration.step a).evaluationFiber p)
  rw [← generated_step_with_cutoffs D' R hR', ← generated_step_with_cutoffs D R hR, ← SaturatedGradedFamily.hom_evaluation_fiber _ φ hφ]
  congr 1
  exact SaturatedGradedFamily.ext (funext fun e ↦ hom_app_generated_transition_eq (D := withIntegralCutoffs D R hR)
    (D' := withIntegralCutoffs D' R hR') (hom_preserves_all_subspace_ranks φ hφ) hg (fun v b ↦ hz v ▸ rfl) rfl _ e)

/-- The generated fiber norm is nondecreasing under the stated comparison map of ranked systems. -/
theorem generated_fiber_norm_le_of_map {N : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.actOnFiltration2 (D.z v)) p p' (hp : p ≠ 0) (hp' : p' ≠ 0) :
    radialNorm (D.divisorFiltration.evaluationFiber p) ≤ radialNorm (D'.divisorFiltration.evaluationFiber p') := by
  obtain ⟨R, hR, hR'⟩ := exists_common_integral_cutoffs D D'
  set E := withIntegralCutoffs D R hR
  set E' := withIntegralCutoffs D' R hR'
  have hE := E.sum_generated_ranks_eq_norm_formula hp
  have hE' := E'.sum_generated_ranks_eq_norm_formula hp'
  rw [generated_step_with_cutoffs] at hE hE'
  have hm : ∑ v, (E'.z v).slopeMoment = ∑ v, (E.z v).slopeMoment :=
    Finset.sum_congr rfl fun v _ ↦ (congrArg ValuedFiltration.slopeMoment (hz v)).trans (d.morphism_filtration_first_moment _)
  rw [show E'.totalWindowRadius = E.totalWindowRadius from rfl, hm, d.totalValuation] at hE'
  have hs := Finset.sum_le_sum (s := Finset.range (2 * E.totalWindowRadius)) fun e _ ↦
    (d.preserves_subspace_rank _ _).symm.trans_le (RankedSubspaceSystem.subspace_rank_mono (generated_space_map_le d E E' hg rfl hz (e + 1)))
  nlinarith [radial_norm_nonneg (D.divisorFiltration.evaluationFiber p), radial_norm_nonneg (D'.divisorFiltration.evaluationFiber p')]

/-- An endomorphism stabilizing all input steps stabilizes the generated spaces, transition spaces, and nonzero fiber steps. -/
theorem stabilizes_generated_spaces_and_fibers (D : DivisorFiltrationData M k) (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (hf : ∀ v a, ((D.z v).step a).endomorphismImage f ≤ (D.z v).step a) :
    (∀ e, (D.divisorConstrainedLevel e).endomorphismImage f ≤ D.divisorConstrainedLevel e) ∧ (∀ e e', (D.divisorGeneratedFamily e e').endomorphismImage f ≤ D.divisorGeneratedFamily e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.divisorFiltration.evaluationFiber p).step a).endomorphismImage f ≤ (D.divisorFiltration.evaluationFiber p).step a := by
  have h₂ := fun e e' ↦ generated_transition_image_le rfl rfl hf e e'
  refine ⟨fun e ↦ generated_space_endomorphism_image_le rfl rfl hf e, h₂, fun p _ a ↦ ?_⟩
  rw [D.generated_fiber_step_eq]
  exact bundle_fiber_endomorphism_image_le (𝔟 := D.saturatedDivisorFamily (D.signedRelRank a)) (upperGradedFamily := D.saturatedDivisorFamily (D.signedRelRank a)) (h₂ _) p

/-- A generated fiber belongs to the parallel set of opposite filtrations if each input does. -/
theorem generated_fiber_mem_parallel_set (n n' : M.F) (hn : ValuedFiltration.IsOppositeFiltration n n') (D : DivisorFiltrationData M k) (hk : ∀ v, ValuedFiltration.IsSplitAlongFiltration n n' (D.z v))
    p (hp : p ≠ 0) : ValuedFiltration.IsSplitAlongFiltration n n' (D.divisorFiltration.evaluationFiber p) := fun a ↦ by
  have hw := (D.divisor_families_are_generated (𝒰 := {S | ValuedFiltration.IsSplitElement n n' S}) (fun v b ↦ .gen (hk v b)) (D.signedRelRank a) (D.signedRelRank a)).1
  have h := RankedSubspaceSystem.replicated_compatibility_of_generated hn (fun U hU ↦ hU) (hw.map (homogeneousEvaluationMatrix p _))
  rwa [RankedSubspaceSystem.replicate_filtration_unit, RankedSubspaceSystem.replicate_filtration_unit, ← D.divisor_generated_eval_eq_diagonal _ hp, ← D.generated_fiber_step_eq] at h

/-- Adding scaled copies of a shared compatible direction to the inputs adds the sum of those copies to the generated fiber. -/
theorem generated_fiber_box_scaled_direction (c : IntegralOppositePair M) (D D' : DivisorFiltrationData M k) (hg : D'.g = D.g)
    (hk : ∀ v, ValuedFiltration.IsSplitAlongFiltration c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    p (hp : p ≠ 0) : D'.divisorFiltration.evaluationFiber p = D.divisorFiltration.evaluationFiber p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, mul_eq_zero_of_ne, total, integerMatrixSubspaceImage, steps, -, pairwise_split⟩ := c.exists_idempotent_of_opposite_steps
  refine (ValuedFiltration.box_eq_of_step_inf_le_of_moment_le (fun α β ↦ step_inf_scaled_step_le_of_cells (n := ∑ v, a v) mul_eq_zero_of_ne total steps
    (fun m α ↦ ?_) α β) ?_).symm
  · let E : DivisorFiltrationData M k := ⟨D.g, D.det, D.pairwise_distinct_directions, fun v ↦ (D.z v).translateLevels (a v * m : ℤ),
      fun v ↦ D.R v + (a v * m : ℤ).natAbs, fun v ↦ (D.int v).translateLevels _⟩
    have hs := generated_step_shift_of_embedding D E (Function.Embedding.refl _) (fun v ↦ (a v * m : ℤ))
      (fun v ↦ ⟨1, (one_smul K _).symm⟩) (fun v ↦ rfl) (fun w hw ↦ absurd ⟨w, rfl⟩ hw) α
    have hb : α + ((∑ v, a v : ℕ) : ℝ) * m = α + ((∑ v, (a v * m : ℤ) : ℤ) : ℝ) := by
      push_cast [Finset.sum_mul]
      rfl
    simp only [FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2]
    rw [hb, ← hs]
    exact bundle_fiber_endomorphism_image_le (fun e ↦ generated_step_component_image_le (D := E) hg (fun v b ↦ by
      rw [hz v]; exact cell_image_shifted_step_le_box integerMatrixSubspaceImage (fun b m ↦ (pairwise_split _).1 (hk v b) m) (a v) m b) _ e) p
  · rw [D.generated_fiber_mean_eq_sum hp, D'.generated_fiber_mean_eq_sum hp]
    simp only [hz, ValuedFiltration.slope_moment_box_add, ValuedFiltration.slope_moment_smul, Finset.sum_add_distrib]
    push_cast [Finset.sum_mul]
    rfl

end PolynomialFiltrations
end Shukta
end
noncomputable section
namespace Shukta
open MetricCone SubspaceSystem.Sub
namespace PolynomialFiltrations
namespace HasMatrixSplitGain
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k q : ℕ}

/-- Extracts monomials in one residue class and divides their exponents by the modulus with rounding down. -/
def extractPolynomialResidue (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i ↦ if i % q = r then X ^ (i / q) else 0
/-- Expands a polynomial by the modulus and multiplies it by the monomial for the chosen residue. -/
def insertPolynomialResidue (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem residue_insert_apply (r : ℕ) (f : K[X]) : insertPolynomialResidue K q r f = X ^ r * expand K q f := rfl

theorem residue_extract_X_pow (r i : ℕ) :
    extractPolynomialResidue K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have h : (X ^ i : K[X]) = basisMonomials K i := by
    simp [coe_basisMonomials, monomial_one_right_eq_X_pow]
  rw [h, extractPolynomialResidue, Module.Basis.constr_basis]

theorem polynomial_linear_map_ext_X_pow {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i ↦ by
    simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem eq_mul_add_iff_mod_div {r} (hr : r < q) i j :
    i = q * j + r ↔ i % q = r ∧ j = i / q := by
  rw [eq_comm (a := j), and_comm, Nat.div_mod_unique (by omega)]
  omega

theorem residue_extract_coeff {r : ℕ} (hr : r < q) f j :
    (extractPolynomialResidue K q r f).coeff j = f.coeff (q * j + r) := by
  have key : (lcoeff K j).comp (extractPolynomialResidue K q r) = lcoeff K (q * j + r) :=
    (basisMonomials K).ext fun i ↦ by
      simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply,
        lcoeff_apply, residue_extract_X_pow]
      split_ifs with h <;> simp [coeff_X_pow, eq_comm (a := q * j + r), eq_mul_add_iff_mod_div hr, h]
  exact LinearMap.congr_fun key f

theorem residue_matrix_eq_extract_matrix {r : ℕ} (hr : r < q) (e : ℕ) : residueCoordinateMatrix K q r e = polynomialLinearMapMatrix (extractPolynomialResidue K q r) e _ := by
  funext j i
  show (if (i : ℕ) = q * j + r then 1 else 0) = (extractPolynomialResidue K q r (X ^ (i : ℕ))).coeff j
  rw [residue_extract_coeff hr, coeff_X_pow]
  exact if_congr eq_comm rfl rfl

theorem lt_residue_block_length_iff {r} (hr : r < q) e j : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, Nat.one_mul, Nat.mul_comm j q]
  omega

/-- A bound on the residue indices appearing below the input degree cutoff gives the degree bound after residue extraction. -/
theorem residue_extract_degree_lt {r} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e)
    (h : ∀ j, q * j + r < e → j < e') : (extractPolynomialResidue K q r f).degree < e' := by
  rw [degree_lt_iff_coeff_zero] at hf ⊢
  exact fun m hm ↦ (residue_extract_coeff hr f m).trans (hf _ (not_lt.1 fun h' ↦ (h m h').not_ge hm))

/-- Extracting a residue from an expanded factor times a polynomial pulls out the unexpanded factor. -/
theorem residue_extract_expand_mul (hq : 0 < q) r (a f : K[X]) :
    extractPolynomialResidue K q r (expand K q a * f) = a * extractPolynomialResidue K q r f := by
  have key (k i : ℕ) : extractPolynomialResidue K q r (expand K q (X ^ k) * X ^ i) = X ^ k * extractPolynomialResidue K q r (X ^ i) := by
    rw [map_pow, expand_X, ← pow_mul, ← pow_add, residue_extract_X_pow, residue_extract_X_pow, Nat.mul_add_mod,
      Nat.mul_add_div hq]
    split_ifs <;> simp [pow_add]
  have h1 :=
    fun i b ↦ LinearMap.congr_fun (polynomial_linear_map_ext_X_pow
      (S := extractPolynomialResidue K q r ∘ₗ LinearMap.mulRight K (X ^ i) ∘ₗ (expand K q).toLinearMap)
      (T := LinearMap.mulRight K (extractPolynomialResidue K q r (X ^ i)))
      fun k ↦ by simpa [mul_comm] using key k i) b
  exact LinearMap.congr_fun (polynomial_linear_map_ext_X_pow (S := extractPolynomialResidue K q r ∘ₗ LinearMap.mulLeft K (expand K q a))
    (T := LinearMap.mulLeft K a ∘ₗ extractPolynomialResidue K q r) fun i ↦ by simpa using h1 i a) f

/-- The sum of the insertions composed with their residue extraction maps is the identity. -/
theorem sum_residue_insert_comp_extract (hq : 0 < q) :
    ∑ r : Fin q, insertPolynomialResidue K q r ∘ₗ extractPolynomialResidue K q r = LinearMap.id := by
  refine polynomial_linear_map_ext_X_pow fun i ↦ ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩]
  · rw [LinearMap.comp_apply, residue_extract_X_pow, ite_eq_left rfl, residue_insert_apply, map_pow, expand_X,
      ← pow_mul, ← pow_add, Nat.mod_add_div, LinearMap.id_apply]
  · exact fun b _ hb ↦ by
      rw [LinearMap.comp_apply, residue_extract_X_pow, ite_eq_right fun h ↦ hb (Fin.ext h.symm), map_zero]
  · simp

theorem mem_coordinate_pullback_iff {a : GradedSubspaceFamily M} {e} {x} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, generated_subspace_action M.W (residueCoordinateMatrix K q r e) x ∈ (a _).1 :=
  RankedSubspaceSystem.mem_subspace_iInf_of_finite.trans (forall_congr' fun r ↦ mem_subspace_pullback)

theorem pull_map_le_of_sum {a : GradedSubspaceFamily M} {e} {κ : Type} [Fintype κ] {B : M.Sub κ} {T} (c : Fin q → K)
    (T' : ∀ r : Fin q, Matrix κ (Fin ((e + q - 1 - r) / q)) K) (hT : T = ∑ r, c r • (T' r * residueCoordinateMatrix K q r e))
    (h : ∀ r, (a _).map (T' r) ≤ B) : (a.pull q e).map T ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [hT, generated_subspace_action_finset_sum]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  rw [generated_subspace_action_smul_apply, generated_subspace_action_mul]
  exact Submodule.smul_mem _ _ (h r ⟨_, mem_coordinate_pullback_iff.1 hx r, rfl⟩)

/-- A polynomial linear map matrix decomposes into a sum of its residue-class extraction and insertion blocks. -/
theorem polynomial_matrix_eq_sum_residue_blocks (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    polynomialLinearMapMatrix T e e' =
      ∑ r : Fin q, (1 : K) • (polynomialLinearMapMatrix (T ∘ₗ insertPolynomialResidue K q r) ((e + q - 1 - r) / q) e' * residueCoordinateMatrix K q r e) := by
  have hT : T = ∑ r : Fin q, (T ∘ₗ insertPolynomialResidue K q r) ∘ₗ extractPolynomialResidue K q r := by
    refine LinearMap.ext fun f ↦ ?_
    simpa using (congrArg T (LinearMap.congr_fun (sum_residue_insert_comp_extract (K := K) hq) f)).symm
  nth_rw 1 [hT]
  rw [polynomial_linear_map_matrix_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [one_smul, residue_matrix_eq_extract_matrix r.2, polynomial_matrix_mul_eq_comp]
  exact fun i hi ↦ residue_extract_degree_lt r.2 (polynomial_X_pow_degree_lt hi) fun j hj ↦ (lt_residue_block_length_iff r.2 e j).2 hj

theorem congr_le_coordinate_pullbacks {a : GradedSubspaceFamily M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (polynomialLinearMapMatrix (extractPolynomialResidue K q r) e _) ≤ a ((e + q - 1 - r) / q)) :
    B ≤ a.pull q e := by
  intro x hx
  refine mem_coordinate_pullback_iff.2 fun r ↦ ?_
  rw [residue_matrix_eq_extract_matrix r.2]
  exact h r r.2 ⟨x, hx, rfl⟩

/-- After polynomial multiplication, extraction of a residue block maps the pulled-back family into the corresponding original level. -/
private theorem pull_mul_residue_extract_map_le (hq : 0 < q) {a : GradedSubspaceFamily M} (h : a.IsLinearMulStable) u {N e r m : ℕ}
    (hr : r < q) (hN : u.natDegree ≤ N) (hm : (e + N + q - 1 - r) / q ≤ m) :
    (a.pull q e).map (polynomialLinearMapMatrix (extractPolynomialResidue K q r ∘ₗ LinearMap.mulLeft K u) e m) ≤ a m := by
  refine pull_map_le_of_sum 1 _ (polynomial_matrix_eq_sum_residue_blocks hq _ e m) fun s ↦ ?_
  have hT : (extractPolynomialResidue K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ insertPolynomialResidue K q s =
      LinearMap.mulLeft K (extractPolynomialResidue K q r (u * X ^ (s : ℕ))) := by
    refine LinearMap.ext fun f ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, residue_insert_apply]
    rw [show u * (X ^ (s : ℕ) * expand K q f) = expand K q f * (u * X ^ (s : ℕ)) by ring,
      residue_extract_expand_mul hq, mul_comm]
  rw [hT, ← polynomial_mul_matrix_eq_linear_map]
  by_cases h0 : extractPolynomialResidue K q r (u * X ^ (s : ℕ)) = 0
  · rw [h0, show polynomialMulMatrix (0 : K[X]) _ _ = 0 by funext i j; simp [polynomialMulMatrix], subspace_map_zero]
    exact bot_le
  refine map_polynomial_mul_le_of_degree h (le_trans ?_ hm)
  have hc := leadingCoeff_ne_zero.2 h0
  rw [← coeff_natDegree, residue_extract_coeff hr] at hc
  have := (le_natDegree_of_ne_zero hc).trans (natDegree_mul_le.trans (add_le_add hN (natDegree_X_pow_le (s : ℕ))))
  have := s.2
  rw [← Nat.add_mul_div_left _ _ hq]
  exact Nat.div_le_div_right (by omega)

/-- A positive exponent satisfies the Frobenius expansion formula for every linear polynomial over the field. -/
def IsFrobeniusExponent (K : Type) [Field K] q :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem frobenius_pull_preserves_saturation (hq : IsFrobeniusExponent K q) {a : GradedSubspaceFamily M} (h : a.IsSaturated) (hm : a.IsLinearMulStable) : (a.pull q).IsSaturated := by
  intro α β e hαβ
  have hScalarSignOrAnnihilation := hq.1
  have hWeightedIntegrandEstimate : ∀ i < e, (LinearMap.mulLeft K (C α * X + C β) (X ^ i)).degree < (e + 1 : ℕ) :=
    fun i hi ↦ by
      rw [LinearMap.mulLeft_apply]; exact polynomial_mul_degree_lt_of_bound natDegree_linear_le (polynomial_X_pow_degree_lt hi) le_rfl
  refine le_antisymm ?_ ?_
  · refine congr_le_coordinate_pullbacks fun r hr ↦ ?_
    rw [← h (α ^ q) (β ^ q) _ (by simpa [hScalarSignOrAnnihilation.ne'] using hαβ), ← subspace_map_le_iff_le_pullback, linear_mul_matrix_eq_polynomial_mul, polynomial_mul_matrix_eq_linear_map,
      subspace_map_polynomial_matrix_comp _ _ _ fun i hi ↦
        residue_extract_degree_lt hr (polynomial_X_pow_degree_lt hi) fun j hj ↦ (lt_residue_block_length_iff hr e j).2 hj]
    have hInducedComparison : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ extractPolynomialResidue K q r =
        (extractPolynomialResidue K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1))) ∘ₗ
          LinearMap.mulLeft K (C α * X + C β) := by
      refine LinearMap.ext fun f ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hScalarSignOrAnnihilation, hq.2, residue_extract_expand_mul hScalarSignOrAnnihilation]
    rw [hInducedComparison, ← subspace_map_polynomial_matrix_comp _ _ _ hWeightedIntegrandEstimate, ← polynomial_mul_matrix_eq_linear_map, ← linear_mul_matrix_eq_polynomial_mul]
    refine le_trans (subspace_map_mono _ (subspace_map_le_iff_le_pullback.2 le_rfl))
      (pull_mul_residue_extract_map_le hScalarSignOrAnnihilation hm _ hr ((natDegree_pow_le_of_le _ natDegree_linear_le).trans_eq
        (Nat.mul_one _)) ?_)
    rw [show e + 1 + (q - 1) + q - 1 - r = (e + q - 1 - r) + q by omega, Nat.add_div_right _ hScalarSignOrAnnihilation]
  · rw [← subspace_map_le_iff_le_pullback, linear_mul_matrix_eq_polynomial_mul]
    refine congr_le_coordinate_pullbacks fun r hr ↦ ?_
    rw [polynomial_mul_matrix_eq_linear_map, subspace_map_polynomial_matrix_comp _ _ _ hWeightedIntegrandEstimate]
    exact pull_mul_residue_extract_map_le hScalarSignOrAnnihilation hm _ hr natDegree_linear_le le_rfl

/-- Homogeneous evaluation decomposes over coefficient residue classes with explicit factors in the two evaluation coordinates. -/
private theorem homogeneous_eval_eq_sum_residue (hq : 0 < q) (p : K × K) e :
    homogeneousEvaluationMatrix p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (homogeneousEvaluationMatrix (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * residueCoordinateMatrix K q r e) := by
  funext u i
  have hr : (i : ℕ) % q < q := Nat.mod_lt _ hq
  rw [Matrix.sum_apply, Fintype.sum_eq_single ⟨(i : ℕ) % q, hr⟩]
  · have hd := Nat.div_add_mod (i : ℕ) q
    have hi := i.isLt
    have hj : (i : ℕ) / q < (e + q - 1 - (i : ℕ) % q) / q := (lt_residue_block_length_iff hr e _).2 (by omega)
    have hn := (lt_residue_block_length_iff hr e ((e + q - 1 - (i : ℕ) % q) / q - 1)).1
      (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
    have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
    have hIndexDecomposition : (i : ℕ) % q + q * ((i : ℕ) / q) = i := by omega
    have E2 : e - 1 - (i : ℕ) % q - q * ((e + q - 1 - (i : ℕ) % q) / q - 1) +
        q * ((e + q - 1 - (i : ℕ) % q) / q - 1 - (i : ℕ) / q) = e - 1 - i := by
      rw [mul_tsub q ((e + q - 1 - (i : ℕ) % q) / q - 1) ((i : ℕ) / q)]
      omega
    rw [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_eq_single ⟨(i : ℕ) / q, hj⟩]
    · simp only [homogeneousEvaluationMatrix, residueCoordinateMatrix, smul_eq_mul]
      rw [ite_eq_left (by omega), mul_one, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add,
        ← pow_add, hIndexDecomposition, E2]
    · refine fun j hj' ↦ ?_
      simp only [residueCoordinateMatrix]
      rw [ite_eq_right fun h' ↦ hj' (Fin.ext ((eq_mul_add_iff_mod_div hr _ _).1 h').2), mul_zero]
  · refine fun r hr' ↦ ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ ↦ ?_, smul_zero]
    simp only [residueCoordinateMatrix]
    rw [ite_eq_right fun h' ↦ hr' (Fin.ext ((eq_mul_add_iff_mod_div r.2 _ _).1 h').1.symm), mul_zero]

/-- The transformed product for the powered row polynomial and floor-indexed inputs equals the residue pullback of the original product. -/
theorem row_basis_product_pull_eq (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) (hl : rowLinearPolynomial g' 0 ^ q = expand K q (rowLinearPolynomial g 0)) {A : ℕ → M.Sub Unit}
    (hA : Monotone A) (e : ℕ) :
    coordinateProductFamily g' (fun j ↦ A (j / q)) e = GradedSubspaceFamily.pull q (coordinateProductFamily g A) e := by
  refine le_antisymm (congr_le_coordinate_pullbacks fun r hr ↦ ?_) ?_
  · refine map_binary_basis_le_of_divisibility g' hg _ (fun i ↦ i / q) (fun i s h ↦ hA h) fun i hi ↦ ?_
    have hd := Nat.div_add_mod i q
    refine ⟨extractPolynomialResidue K q r (rowLinearPolynomial g' 0 ^ (i % q) * rowLinearPolynomial g' 1 ^ (e - 1 - i)), ?_, ?_⟩
    · refine residue_extract_degree_lt hr (e := e - q * (i / q))
        (polynomial_mul_degree_lt_of_bound (row_linear_polynomial_pow_degree_le g' 0 _) (second_row_poly_pow_degree_lt g' hi) ?_) fun j hj ↦ ?_
      · omega
      · have := (lt_residue_block_length_iff hr e (j + i / q)).2 (by rw [Nat.mul_add]; omega)
        omega
    · rw [← residue_extract_expand_mul hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hd, binaryFormBasisPolynomial]
  · rw [← subspace_map_one (GradedSubspaceFamily.pull _ _ _), ← polynomial_linear_map_matrix_id (K := K) e]
    refine pull_map_le_of_sum 1 _ (polynomial_matrix_eq_sum_residue_blocks hq _ e e) fun r ↦ ?_
    rw [LinearMap.id_comp]
    refine map_binary_basis_le_of_divisibility g hg' _ (fun j ↦ q * j) (fun j s h ↦ hA ?_) fun j hj ↦ ?_
    · exact (Nat.le_div_iff_mul_le hq).2 (by linarith)
    · have hn := (lt_residue_block_length_iff r.2 e ((e + q - 1 - r) / q - 1)).1
        (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
      have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
      have hWitnessQuantitativeBound := Nat.mul_le_mul_right q (row_linear_polynomial_pow_degree_le g 1 ((e + q - 1 - r) / q - 1 - j))
      refine ⟨X ^ (r : ℕ) * expand K q (rowLinearPolynomial g 1 ^ ((e + q - 1 - r) / q - 1 - j)), ?_, ?_⟩
      · refine polynomial_mul_degree_lt_of_bound (natDegree_X_pow_le _) (e := q * ((e + q - 1 - r) / q - 1 - j) + 1)
          (degree_lt_of_natDegree_lt ?_) ?_
        · rw [natDegree_expand, Nat.mul_comm q]
          omega
        · rw [mul_tsub]
          omega
      · rw [residue_insert_apply, binaryFormBasisPolynomial, map_mul, map_pow (expand K q) (rowLinearPolynomial g 0), ← hl, ← pow_mul]
        ring

theorem generated_space_eq_iInf_row_products (D : DivisorFiltrationData M k) e :
    D.divisorConstrainedLevel e = ⨅ v, coordinateProductFamily (D.g v) (fun j ↦ (D.z v).step (D.R v - j)) e := rfl

theorem frobenius_data_is_frobenius_exponent (Λ : IsAdmissibleReindexing K) : IsFrobeniusExponent K Λ.q := by
  refine ⟨Λ.q_pos, fun α β ↦ ?_⟩
  have hn : (-β) ^ Λ.q = -β ^ Λ.q := by
    simpa [Λ.field_equiv_apply_eq_pow, zero_pow Λ.q_pos.ne'] using congrArg (eval 0) (Λ.poly β)
  have h := congrArg (aeval (C α * X)) (Λ.poly (-β))
  rw [map_pow, map_sub, map_sub, map_pow, aeval_X, aeval_C, aeval_C, Λ.field_equiv_apply_eq_pow, hn] at h
  simp only [algebraMap_eq, map_neg, sub_neg_eq_add, mul_pow] at h
  simp only [h, map_add, map_mul, map_pow, expand_C, expand_X]

theorem is_frobenius_exponent_prime_pow (P i : ℕ) [Fact P.Prime] [CharP K P] : IsFrobeniusExponent K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β ↦ ?_⟩
  rw [add_pow_char_pow, mul_pow, ← C_pow, ← C_pow]
  simp

/-- A step of the scaled integral filtration at a shifted cutoff is the original step with the index offset divided by the scale. -/
theorem scaled_step_cutoff_sub_eq (hq : 0 < q) {z : M.F} {R} (hz : IsBoundedIntegralFiltration z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  rw [ValuedFiltration.smul_filtration_step (by exact_mod_cast hq.ne'), hz.1, NNReal.coe_natCast]
  congr 1
  have e1 : ((q * R : ℕ) - j : ℝ) / q = (R : ℤ) + -((j : ℝ) / q) := by
    rw [Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ (Nat.cast_pos.2 hq).ne', Int.cast_natCast, sub_eq_add_neg]
  rw [e1, Int.ceil_intCast_add, Int.ceil_neg, Int.floor_div_natCast, Int.floor_natCast,
      ← Int.natCast_div]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg]

/-- Frobenius-related input rows and scaled filtration data identify the new generated polynomial space with the pullback of the old space. -/
theorem generated_space_eq_frobenius_pull (hq : IsFrobeniusExponent K q) (D D' : DivisorFiltrationData M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) e :
    D'.divisorConstrainedLevel e = GradedSubspaceFamily.pull q D.divisorConstrainedLevel e := by
  have hs := fun v j ↦ scaled_step_cutoff_sub_eq (M := M) hq.1 (D.int v) j
  simp only [generated_space_eq_iInf_row_products, hz, hR, hs]
  refine (iInf_congr fun v ↦ row_basis_product_pull_eq (g := D.g v) (g' := D'.g v) (A := fun j ↦ (D.z v).step (D.R v - j)) hq.1
    (D.det v) (D'.det v) (by rw [rowLinearPolynomial, rowLinearPolynomial, hq.2, hg, hg]) (fun i j h ↦ (D.z v).anti (by gcongr)) e).trans ?_
  simp only [GradedSubspaceFamily.pull, DivisorFiltrationData.divisorConstrainedLevel, coordinateProductFamily, RankedSubspaceSystem.matrix_comap_iInf]
  exact iInf_comm

theorem cutoff_index_le_mul_div (hq : 0 < q) (D D' : DivisorFiltrationData M k) (hR : D'.totalWindowRadius = q * D.totalWindowRadius) a : D'.signedRelRank a ≤
    q * D.signedRelRank (a / q) := by
  have h2 : (((q : ℤ) * (⌈a / q⌉ - 1) : ℤ) : ℝ) < (⌈a⌉ : ℤ) := by
    push_cast; exact
        ((lt_div_iff₀' (Nat.cast_pos.2 hq)).1 (by linarith [Int.ceil_lt_add_one (a / q)])).trans_le (Int.le_ceil a)
  have h3 := mul_le_mul_of_nonneg_left (Int.self_le_toNat ((D.totalWindowRadius : ℤ) - ⌈a / q⌉ + 1))
      (Int.natCast_nonneg q)
  simp only [DivisorFiltrationData.signedRelRank, hR, Int.toNat_le, Nat.cast_mul]
  linarith [Int.cast_lt.1 h2]

theorem hasseDeriv_succ_X_mul j (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_single (0, j)]
  · simp
  · rintro ⟨a, b⟩ h hSideCondition
    have ha : a ≠ 0 := by rintro rfl; simp_all [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [hasseDeriv_X (k := a + 1) (by omega), zero_mul]
  · simp

theorem hasseDeriv_succ_linear_mul α β j (f : K[X]) :
    hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_add, map_smul, map_smul,
      hasseDeriv_succ_X_mul]
  simp only [smul_eq_C_mul]; ring

/-- Multiplying a Hasse derivative by the matching power of a linear form preserves divisibility by the original power of that form. -/
theorem linear_pow_dvd_mul_hasseDeriv α β i j (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    obtain ⟨a, ha⟩ := ih (j + 1)
    obtain ⟨b, hb⟩ := ih j
    rw [show (C α * X + C β) ^ (i + 1) * f = (C α * X + C β) * ((C α * X + C β) ^ i * f) by ring,
      hasseDeriv_succ_linear_mul]
    generalize C α * X + C β = l at *
    exact ⟨a + C α * b, by linear_combination l * ha + l * C α * hb⟩

/-- Multiplies a Hasse derivative by the corresponding power of the product of the first row polynomials away from one index. -/
def weightedHasseDerivative (D : DivisorFiltrationData M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, rowLinearPolynomial (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem weighted_hasse_derivative_apply (D : DivisorFiltrationData M k) v₀ j f :
    weightedHasseDerivative D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, rowLinearPolynomial (D.g v) 0) ^ j * hasseDeriv j f := rfl

/-- The weighted Hasse derivative increases the degree bound by at most its order times the number of inputs minus two. -/
theorem weighted_hasse_deriv_degree_lt (D : DivisorFiltrationData M k) (hk : 2 ≤ k) (v₀ : Fin k) j {f : K[X]} {e : ℕ}
    (hf : f.degree < e) :
    (weightedHasseDerivative D v₀ j f).degree < (e + j * (k - 2) : ℕ) := by
  rw [weighted_hasse_derivative_apply]
  set P := ∏ v ∈ Finset.univ.erase v₀, rowLinearPolynomial (D.g v) 0
  refine degree_lt_of_nonzero_natDegree_lt fun hSideCondition ↦ ?_
  have h1 := right_ne_zero_of_mul hSideCondition
  have h2 := not_lt.1 fun h ↦ h1 (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h3 := (natDegree_lt_iff_degree_lt fun h ↦ h1 (by simp [h])).2 hf
  have h5 : P.natDegree ≤ k - 1 := (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ 1 fun v _ ↦ row_linear_polynomial_nat_degree_le _ _).trans
        (by simp [Finset.card_erase_of_mem])
  have := (natDegree_mul_le (p := P ^ j)).trans
    (add_le_add (natDegree_pow_le_of_le j h5) (natDegree_hasseDeriv_le f j))
  have hArithmeticRewrite : j * (k - 1) = j * (k - 2) + j := by rw [← Nat.mul_succ]; congr; omega
  omega

section Normal
variable (D : DivisorFiltrationData M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

/-- The weighted Hasse derivative maps the generated polynomial space into its level at the enlarged degree bound. -/
theorem map_weighted_hasse_deriv_le_generated (j e : ℕ) :
    (D.divisorConstrainedLevel e).map (polynomialLinearMapMatrix (weightedHasseDerivative D v₀ j) e (e + j * (k - 2))) ≤ D.divisorConstrainedLevel (e + j * (k - 2)) := by
  rw [generated_space_eq_iInf_row_products, generated_space_eq_iInf_row_products]
  refine le_iInf fun v ↦ (subspace_map_mono _ (iInf_le _ v)).trans ?_
  refine map_binary_basis_le_of_divisibility _ (D.det v) _ id
    (fun i r h ↦ (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi ↦ ?_
  have hT := weighted_hasse_deriv_degree_lt D hk v₀ j (binary_form_basis_degree_lt (D.g v) hi)
  by_cases statusFlagWeight : v = v₀
  · subst statusFlagWeight
    have hc : D.g v 0 1 ≠ 0 := fun h ↦ D.det v (by simp [Matrix.det_fin_two, h₀, h])
    have hl : rowLinearPolynomial (D.g v) 0 = C (D.g v 0 1) := by simp [rowLinearPolynomial, h₀]
    refine ⟨C ((D.g v 0 1)⁻¹ ^ i) * weightedHasseDerivative D v j (binaryFormBasisPolynomial (D.g v) e i), ?_, ?_⟩
    · rw [degree_C_mul (pow_ne_zero _ (inv_ne_zero hc))]
      have hb : (binaryFormBasisPolynomial (D.g v) e i).degree < (e - i : ℕ) :=
        polynomial_mul_degree_lt_of_bound (by rw [hl, ← C_pow, natDegree_C]) (second_row_poly_pow_degree_lt (D.g v) hi) le_rfl
      simpa [show e - i + j * (k - 2) = e + j * (k - 2) - i by omega] using weighted_hasse_deriv_degree_lt D hk v j hb
    · show _ = rowLinearPolynomial (D.g v) 0 ^ i * _
      rw [hl, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc]
      simp
  · have hα : D.g v 0 0 ≠ 0 := fun h ↦ D.pairwise_distinct_directions statusFlagWeight (by rw [h, h₀]; ring)
    obtain ⟨w, hw⟩ : rowLinearPolynomial (D.g v) 0 ^ i ∣ rowLinearPolynomial (D.g v) 0 ^ j * hasseDeriv j (binaryFormBasisPolynomial (D.g v) e i) :=
      linear_pow_dvd_mul_hasseDeriv _ _ i j _
    set Q := ∏ u ∈ (Finset.univ.erase v₀).erase v, rowLinearPolynomial (D.g u) 0
    have hP : weightedHasseDerivative D v₀ j (binaryFormBasisPolynomial (D.g v) e i) = rowLinearPolynomial (D.g v) 0 ^ i * (Q ^ j * w) := by
      rw [weighted_hasse_derivative_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨statusFlagWeight, Finset.mem_univ v⟩)]
      linear_combination Q ^ j * hw
    refine ⟨Q ^ j * w, degree_lt_of_nonzero_natDegree_lt fun hSideCondition ↦ ?_, hP⟩
    rw [hP] at hT
    have hl : rowLinearPolynomial (D.g v) 0 ^ i ≠ 0 :=
        pow_ne_zero _ fun h ↦ hα (by simpa [rowLinearPolynomial] using congrArg (coeff · 1) h)
    have := (natDegree_lt_iff_degree_lt (mul_ne_zero hl hSideCondition)).2 hT
    rw [natDegree_mul hl hSideCondition, natDegree_pow, rowLinearPolynomial, natDegree_linear hα] at this
    simp only [id]; omega

/-- Evaluation of the weighted derivatives bounds the generated space by a coordinate product of higher-degree fiber images. -/
theorem generated_space_le_jet_coeff_product (hoff : D.IsOffDivisor (0, 1)) (e : ℕ) :
    D.divisorConstrainedLevel e ≤ coordinateProduct fun j : Fin e ↦ (D.divisorConstrainedLevel (e + j * (k - 2))).map (homogeneousEvaluationMatrix (0, 1) _) := by
  intro x hx
  refine (mem_coordinate_product_iff _ _).2 fun j ↦ ?_
  set c := eval 0 (∏ v ∈ Finset.univ.erase v₀, rowLinearPolynomial (D.g v) 0)
  have hc : c ≠ 0 := by
    simp only [c, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ ↦ by simpa [rowLinearPolynomial, DivisorFiltrationData.windowLogLinearForm] using hoff.2 v
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  set y := generated_subspace_action M.W (polynomialLinearMapMatrix (weightedHasseDerivative D v₀ j) e (e + j * (k - 2))) x
  have h0 : y ⟨0, hpos⟩ = c ^ (j : ℕ) • x j := by
    simp only [y, generated_subspace_action_apply, polynomialLinearMapMatrix, weighted_hasse_derivative_apply, mul_coeff_zero, hasseDeriv_coeff, coeff_X_pow]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero, eval_pow]
    rw [Fintype.sum_eq_single j fun i hij ↦ by
      rw [ite_eq_right_iff.2 fun h ↦ (hij (Fin.ext h.symm)).elim, mul_zero, zero_smul]]
    simp [c]
  refine ⟨(c ^ (j : ℕ))⁻¹ • y, Submodule.smul_mem _ _ (map_weighted_hasse_deriv_le_generated D hk h₀ j e ⟨x, hx, rfl⟩),
      ?_⟩
  funext u
  rw [generated_subspace_action_apply, Fintype.sum_eq_single ⟨0, hpos⟩ fun i hi ↦ by
    simp [homogeneousEvaluationMatrix, zero_pow fun h : (i : ℕ) = 0 ↦ hi (Fin.ext h)]]
  simp [homogeneousEvaluationMatrix, h0, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc)]
end Normal

private theorem matrix_map_const_product_le {A : ℕ → M.Sub Unit} {e e'} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ r j, T r j ≠ 0 → A j ≤ A r) : (coordinateProduct fun j : Fin e ↦ A j).map T ≤ coordinateProduct fun r :
        Fin e' ↦ A r := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun r ↦ ?_
  have : (fun _ : Unit ↦ generated_subspace_action M.W T x r) = ∑ j, T r j • fun _ : Unit ↦ x j := by
    funext u; simp [generated_subspace_action_apply, Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rcases eq_or_ne (T r j) 0 with h | h
  · simp [h]
  · exact Submodule.smul_mem _ _ (hT r j h ((mem_coordinate_product_iff _ _).1 hx j))

/-- Containment in a coordinate product extends to a transformed product in a larger degree window under the stated triangularity condition. -/
theorem generated_transition_le_row_product (D : DivisorFiltrationData M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e'}
        (h : D.divisorConstrainedLevel e ≤ coordinateProduct fun j : Fin e ↦ A j) :
    D.monomialGeneratedLevel e e' ≤ coordinateProductFamily g A e' := by
  have hc : g 0 0 ≠ 0 := fun h ↦ hg (by simp [Matrix.det_fin_two, h, h₁])
  have hX (r : ℕ) : rowLinearPolynomial g 0 ^ r * C ((g 0 0)⁻¹ ^ r) = X ^ r := by
    rw [rowLinearPolynomial, h₁, C_0, add_zero, mul_pow, mul_right_comm, ← C_pow, ← C_mul, ← mul_pow,
      mul_inv_cancel₀ hc]
    simp
  rw [DivisorFiltrationData.monomialGeneratedLevel]
  refine iSup_le fun i ↦ ((subspace_map_mono _ h).trans (matrix_map_const_product_le fun r j hrj ↦ hA ?_)).trans ?_
  · by_contra
    refine hrj ?_
    simp only [polynomialMulMatrix, ← pow_add, coeff_X_pow]
    exact if_neg (by omega)
  intro x hx
  have hx' : x = ∑ r : Fin e', coeffVectorOfScalarMultiples e' (rowLinearPolynomial g 0 ^ (r : ℕ) * C ((g 0 0)⁻¹ ^ (r : ℕ))) (x r) := by
    funext s
    simp only [hX, coeffVectorOfScalarMultiples, Finset.sum_apply, coeff_X_pow]
    simp [Fin.val_inj]
  rw [hx']
  exact Submodule.sum_mem _ fun r _ ↦ row_pow_mul_coeff_vector_mem hg A
      (fun s hs ↦ hA hs ((mem_coordinate_product_iff _ _).1 hx r))
    (degree_C_le.trans_lt (by norm_cast; omega))

theorem truncated_row_basis_map_le_product {g} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {q e} :
    (coordinateProductFamily g A e).map (jetExtractionMatrix g q e) ≤ coordinateProduct fun j : Fin q ↦ A j := by
  rw [coordinateProductFamily, subspace_map_map_eq_mul, jetExtractionMatrix, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (homogeneous_substitution_det_ne_zero hg e).isUnit,
    Matrix.mul_one]
  exact matrix_map_const_product_le fun r j hrj ↦ (congrArg A (not_not.1 fun h ↦ hrj (if_neg h))).ge

theorem cutoff_index_sub_nat (D : DivisorFiltrationData M k) {β} (h : D.signedRelRank β ≠ 0) (n : ℕ) : D.signedRelRank (β - n) = D.signedRelRank β + n := by
  simp only [DivisorFiltrationData.signedRelRank, Int.ceil_sub_natCast] at *
  omega

variable [Infinite K]
/-- Frobenius-related rows and scaled input filtrations give the scaled generated fiber at the powered coordinates. -/
theorem generated_fiber_pow_eq (hq : IsFrobeniusExponent K q) (D D' : DivisorFiltrationData M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.divisorFiltration.evaluationFiber p = (q : ℝ≥0) • D.divisorFiltration.evaluationFiber (p.1 ^ q, p.2 ^ q) := by
  let D'' : DivisorFiltrationData M k := { D' with R := fun v ↦ q * D.R v, int := fun v ↦ hz v ▸ (D.int v).smul q }
  have h := generated_fiber_shift_of_embedding D'' D' (Function.Embedding.refl _) 0 (fun v ↦ ⟨1, (one_smul _ _).symm⟩)
    (fun v ↦ by simp [D'']) (fun w hw ↦ (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  simp at h
  rw [h]
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := by simpa [Prod.ext_iff, pow_eq_zero_iff hq.1.ne'] using hp
  refine ValuedFiltration.eq_of_step_le_of_moment_le (fun a ↦ ?_) (le_of_eq ?_)
  · rw [ValuedFiltration.smul_filtration_step
      (by exact_mod_cast hq.1.ne'), D.generated_fiber_step_eq, D''.generated_fiber_step_eq, NNReal.coe_natCast]
    have hi := cutoff_index_le_mul_div hq.1 D D'' (by simp only [DivisorFiltrationData.totalWindowRadius, D'', ← Finset.mul_sum]) a
    generalize D.signedRelRank (a / q) = e0, D''.signedRelRank a = e at hi ⊢
    let 𝔟 : SaturatedGradedFamily M := ⟨GradedSubspaceFamily.pull q (D.divisorGeneratedFamily e0), frobenius_pull_preserves_saturation hq (D.divisor_generated_is_saturated e0) (D.divisor_generated_is_saturated e0).mul⟩
    have hle : D''.saturatedDivisorFamily e ≤ 𝔟 := D''.divisor_generated_le_of_level_le <| by
      rw [generated_space_eq_frobenius_pull hq D D'' hg hz fun v ↦ rfl]
      refine iInf_mono fun r ↦ subspace_pullback_mono _ (D.divisor_level_le_generated_of_le ?_)
      have := r.2
      exact Nat.lt_succ_iff.1
          ((Nat.div_lt_iff_lt_mul hq.1).2 (by rw [Nat.succ_mul, mul_comm]; omega))
    unfold SaturatedGradedFamily.evaluationFiber
    refine iSup_le fun n ↦ (subspace_map_mono _ (SaturatedGradedFamily.subspace_le_iff_coe_le.1 hle n)).trans ?_
    exact pull_map_le_of_sum _ _ (homogeneous_eval_eq_sum_residue hq.1 p n) fun _ ↦ le_iSup (fun m ↦ (D.divisorGeneratedFamily e0 m).map (homogeneousEvaluationMatrix _ m)) _
  · rw [ValuedFiltration.slope_moment_smul, D.generated_fiber_mean_eq_sum hp', D''.generated_fiber_mean_eq_sum hp, Finset.mul_sum]
    simp only [D'', hz, ValuedFiltration.slope_moment_smul]
/-- With the distinguished point normalized, each jet coordinate is bounded by a fiber filtration step shifted by its index times the degree loss. -/
theorem jet_le_fiber_step_product_normalized (D : DivisorFiltrationData M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
    (hoff : D.IsOffDivisor (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) β q :
        (D.divisorFiltration.step β).jetFiber g q ≤
      coordinateProduct fun j : Fin q ↦ (D.divisorFiltration.evaluationFiber (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h ↦ hg (by simp [Matrix.det_fin_two, h, h₁])
  have hz : D.IsOffDivisor (firstRowKernelVector g) :=
    ⟨by simp [firstRowKernelVector, h₁, hc], fun v ↦ by simpa [DivisorFiltrationData.windowLogLinearForm, firstRowKernelVector, h₁, hc] using hoff.2 v⟩
  have hCastUpper : (0 : ℝ) ≤ k - 2 := by rw [sub_nonneg]; exact_mod_cast hk
  have hA : Monotone fun j : ℕ ↦ (D.divisorFiltration.evaluationFiber (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) :=
      fun i j hij ↦
    (D.divisorFiltration.evaluationFiber (0, 1)).anti (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hCastUpper) β)
  rw [show D.divisorFiltration.step β = D.saturatedDivisorFamily (D.signedRelRank β) from rfl, ← D.divisor_span_jet_eq_generated_jet hg hz _ q q le_rfl]
  refine (subspace_map_mono _ (generated_transition_le_row_product D hg h₁ hA ?_)).trans (truncated_row_basis_map_le_product hg _)
  refine (generated_space_le_jet_coeff_product D hk h₀ hoff _).trans (coordinate_product_mono fun j ↦ le_of_eq ?_)
  have e1 : β - ((j : ℕ) : ℝ) * (k - 2 : ℝ) = β - ((j * (k - 2) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hk]; ring
  rw [e1, FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2]
  change _ = (D.saturatedDivisorFamily (D.signedRelRank _)).evaluationFiber (0, 1)
  rw [D.divisor_generated_eval_off_divisor _ hoff, cutoff_index_sub_nat D (by have := j.2; omega)]

/-- At a point away from the input nodes, a jet subspace lies in the product of fiber steps with linearly shifted indices. -/
theorem jet_le_shifted_fiber_step_product (D : DivisorFiltrationData M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.IsOffDivisor (firstRowKernelVector g)) β q : (D.divisorFiltration.step β).jetFiber g q ≤
      coordinateProduct fun j : Fin q ↦ (D.divisorFiltration.evaluationFiber (firstRowKernelVector g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  obtain ⟨v₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨γ, hChangeMatrixEntry00, hChangeMatrixEntry01, hCoordinateIdentity, hFinalCoordinateBound⟩ : ∃ γ : Matrix (Fin 2) (Fin 2) K, γ 0 0 = -D.g v₀ 0 1 ∧ γ 0 1 =
      -g 0 1 ∧
      γ 1 0 = D.g v₀ 0 0 ∧ γ 1 1 = g 0 0 := ⟨!![-D.g v₀ 0 1, -g 0 1; D.g v₀ 0 0, g 0 0], by simp⟩
  have hMatrixDetNeZero : γ.det ≠ 0 := fun h ↦ hoff.2 v₀ (by
    rw [Matrix.det_fin_two, hChangeMatrixEntry00, hChangeMatrixEntry01, hCoordinateIdentity, hFinalCoordinateBound] at h
    simp only [DivisorFiltrationData.windowLogLinearForm, firstRowKernelVector]; linear_combination -h)
  let γ' : GL (Fin 2) K := Matrix.nonsingInvUnit γ hMatrixDetNeZero.isUnit
  let D' : DivisorFiltrationData M k := { D with
    g := fun v ↦ D.g v * γ
    det := fun v ↦ by simp [D.det v, hMatrixDetNeZero]
    pairwise_distinct_directions := fun v w hvw h ↦ D.pairwise_distinct_directions hvw <| sub_eq_zero.1 <| by
      refine (mul_eq_zero.1 ?_).resolve_right hMatrixDetNeZero
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at h ⊢
      linear_combination h }
  have hFiberCardOrComparison : D'.divisorFiltration.evaluationFiber (0, 1) = D.divisorFiltration.evaluationFiber (firstRowKernelVector g) := by
    rw [generated_fiber_change_coordinates D D' γ hMatrixDetNeZero (fun _ ↦ rfl) rfl (0, 1)]
    simp [firstRowKernelVector, hChangeMatrixEntry01, hFinalCoordinateBound]
  rw [← SaturatedGradedFamily.change_coordinates_jet_fiber _ γ' g q, ← generated_step_change_basis D D' γ' (fun _ ↦ rfl) rfl β, ← hFiberCardOrComparison]
  refine jet_le_fiber_step_product_normalized D' hk (v₀ := v₀) ?_ ⟨by simp, fun v ↦ ?_⟩ ?_ ?_ β q
  · simp only [D', Matrix.mul_apply, Fin.sum_univ_two, hChangeMatrixEntry00, hCoordinateIdentity]; ring
  · convert hoff.2 v using 1
    simp only [DivisorFiltrationData.windowLogLinearForm, D', firstRowKernelVector, Matrix.mul_apply, Fin.sum_univ_two, hChangeMatrixEntry01, hFinalCoordinateBound]; ring
  · rw [Matrix.det_mul]; exact mul_ne_zero hg hMatrixDetNeZero
  · show (g * γ) 0 1 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hChangeMatrixEntry01, hFinalCoordinateBound]; ring

end HasMatrixSplitGain
end PolynomialFiltrations
end Shukta
end
open MeasureTheory Filter Topology
noncomputable section
namespace Shukta
open MetricCone
namespace PolynomialFiltrations
namespace HasMatrixSplitGain
open ValuedFiltration
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}

theorem direct_sum_filtration_mean {J} [Fintype J] (x : J → M.F) : (coordinateFiltrationProduct x).slopeMoment = ∑ j, (x j).slopeMoment := by
  have h1 : (coordinateFiltrationProduct fun _ : J ↦ (const 1 : M.F)) = const 1 :=
    ValuedFiltration.ext (funext fun a ↦ (IsValuedFiltration.filtration_action_step2 (coordinate_product_is_filtration _) a).trans (by
      simp only [step_const_cut]
      split_ifs <;> simp [coordinate_product_top, coordinate_product_bot]))
  simpa [h1, pairing_const_eq_mul_moment] using cone_pairing_coordinate_product (fun _ : J ↦ (const 1 : M.F)) x

theorem shifted_filtration_product_step (z : M.F) q a : (shiftedFiltrationProduct z q).step a = coordinateProduct fun i : Fin q ↦ z.step (a - (i : ℕ)) :=
  (IsValuedFiltration.filtration_action_step2 (coordinate_product_is_filtration _) a).trans (by simp only [step_translate_levels])


variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem jet_mean_eq_length_mul_fiber_mean (c : FiniteGradedFamilyFiltration M) {p} (hp : p ≠ 0) q : (c.jetFiber g hg q).slopeMoment = q * (c.evaluationFiber p).slopeMoment := by
  rw [slope_moment_eq_integral_centered_val, slope_moment_eq_integral_centered_val, ← integral_const_mul]
  congr 1 with a
  have h3 : val ((c.step a).jetFiber g q) = q * val ((c.step a).evaluationFiber p) := by
    show RankedSubspaceSystem.subspaceRank _ = _ * RankedSubspaceSystem.subspaceRank _
    rw [SaturatedGradedFamily.rank_jet_fiber _ hg, SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hp]
  simp only [FiniteGradedFamilyFiltration.jetFiber, FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2, h3,
    RankedSubspaceSystem.subspace_lattice_rank_eq_card_mul, Fintype.card_fin, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring

include hg in
/-- Dropping vanishing leading coordinates from a jet vector gives a vector in the shorter jet subspace. -/
theorem tail_mem_jet_of_leading_zero (𝔟 : SaturatedGradedFamily M) {m n} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.jetFiber g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m ↦ y ⟨n + j, by omega⟩) ∈ (𝔟.jetFiber g m).1 := by
  rw [← SaturatedGradedFamily.jet_fiber_comap_X_pow 𝔟 hg m n]
  refine SubspaceSystem.Sub.mem_subspace_pullback.2 ?_
  convert hy using 1
  funext i
  simp only [generated_subspace_action, LinearMap.coe_mk, AddHom.coe_mk, polynomialMulMatrix, ← pow_add, coeff_X_pow]
  by_cases hi : (i : ℕ) < n
  · rw [h i hi]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨i - n, by omega⟩ (fun j _ hj ↦ by
      rw [ite_eq_right (fun e ↦ hj (Fin.ext (by simp only; omega))), zero_smul]) (by simp), ite_eq_left (by simp only; omega), one_smul]
    congr 1
    ext
    simp only
    omega

variable [Infinite K] (D : DivisorFiltrationData M k) (hk : 2 ≤ k) (hoff : D.IsOffDivisor (firstRowKernelVector g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

/-- Convolving the replicated zero filtration with the scaled jet filtration gives the replication of the scaled fiber filtration. -/
theorem zero_replicate_box_scaled_jet_eq (q : ℕ) : shiftedFiltrationProduct (0 : M.F) q ⊞₂ ξ⁻¹ • D.divisorFiltration.jetFiber g hg q = shiftedFiltrationProduct (ξ⁻¹ • D.divisorFiltration.evaluationFiber (firstRowKernelVector g)) q := by
  refine box_eq_of_step_inf_le_of_moment_le (fun a b ↦ ?_) ?_
  · rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
    rintro y ⟨hy0, hJ⟩
    simp only [shifted_filtration_product_step, mem_coordinate_product_iff, smul_filtration_step (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul] at hy0 hJ ⊢
    have hz : ∀ i : Fin q, (i : ℝ) < a → y i = 0 := fun i hi ↦ by
      have := (mem_coordinate_product_iff _ y).1 hy0 i
      rw [zero_filtration_step, ite_eq_right (by linarith), SubspaceSystem.Sub.coe_subspace_bot] at this
      exact congrFun ((Submodule.mem_bot K).1 this) ()
    obtain ⟨n, hnq, hL, hR⟩ : ∃ n ≤ q, (∀ i : Fin q, (i : ℕ) < n → y i = 0) ∧ ∀ i : Fin q, n ≤ (i : ℕ) → a ≤ n :=
      ⟨min ⌈a⌉₊ q, min_le_right _ _, fun i hi ↦ hz i (Nat.lt_ceil.1 (hi.trans_le (min_le_left _ _))), fun i hi ↦ by rw [min_eq_left (by omega)]; exact Nat.le_ceil a⟩
    obtain ⟨m, rfl⟩ : ∃ m, q = m + n := ⟨q - n, by omega⟩
    have hl := (mem_coordinate_product_iff _ _).1 (SubspaceSystem.Sub.subspace_le_iff_coe_le.1 (jet_le_shifted_fiber_step_product D hk hg hoff (b * ξ) m)
      (tail_mem_jet_of_leading_zero hg (D.divisorFiltration.step (b * ξ)) hJ hL))
    intro i
    by_cases hi : (i : ℕ) < n
    · exact hL i hi ▸ Submodule.zero_mem _
    · have : (n : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      have han := hR i (not_lt.1 hi)
      have hj := hl ⟨i - n, by omega⟩
      rw [show y ⟨n + (i - n), by omega⟩ = y i from congrArg y (Fin.ext (by simp only; omega))] at hj
      refine SubspaceSystem.Sub.subspace_le_iff_coe_le.1 ((D.divisorFiltration.evaluationFiber (firstRowKernelVector g)).anti ?_) hj
      simp only [Nat.cast_sub (not_lt.1 hi)]
      nlinarith
  · simp only [shiftedFiltrationProduct, direct_sum_filtration_mean, slope_moment_translate, slope_moment_zero, slope_moment_smul,
      jet_mean_eq_length_mul_fiber_mean hg D.divisorFiltration hoff.1 q, Finset.sum_add_distrib]
    simp
    exact le_of_eq (by ring)

end HasMatrixSplitGain
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}
open ValuedFiltration HasMatrixSplitGain FiniteGradedFamilyFiltration

theorem generic_pairing_div_le_slope_pairing (D : DivisorFiltrationData M k) (hk : 2 ≤ k) {g} (hg : g.det ≠ 0)
    (hoff : D.IsOffDivisor (firstRowKernelVector g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : FiniteGradedFamilyFiltration M) :
    D.divisorFiltration.genericFiberPairing c / ξ ≤ c.asymptoticJetPairing g (ξ⁻¹ • D.divisorFiltration.evaluationFiber (firstRowKernelVector g)) := by
  refine ge_of_tendsto (tendsto_normalized_cone_jet_pairing hg c _) ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have h1 := pairing_sum_le_pairing_box (c.jetFiber g hg q) (shiftedFiltrationProduct 0 q) (ξ⁻¹ • D.divisorFiltration.jetFiber g hg q)
  rw [zero_replicate_box_scaled_jet_eq hg D hk hoff hξ h0, cone_pairing_smul_right, NNReal.coe_inv] at h1
  rw [le_div_iff₀ (by exact_mod_cast hq), div_mul_eq_mul_div, mul_comm, div_eq_inv_mul, cone_pairing_comm _ (c.jetFiber g hg q), cone_pairing_comm _ (c.jetFiber g hg q)]
  linarith [mul_le_mul_of_nonneg_left ((scaled_generic_pairing_le_jet_pairing hg D.divisorFiltration c q).trans_eq (cone_pairing_comm _ _)) (inv_nonneg.2 ξ.coe_nonneg)]
/-- Compares the pairing of an integral filtration with the scaled fiber at a point away from the generating nodes. -/
theorem centeredFiberComparison hM (D : DivisorFiltrationData M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.IsOffDivisor (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : IsBoundedIntegralFiltration z' R') : let x := (D.evaluationFiber (-g 0 1, g 0 0)).centerBySlopeMoment
    radialNorm x ^ 2 / ξ - dist z'.centerBySlopeMoment (ξ⁻¹ • x) * radialNorm x ≤
      (D.h hM).finiteJetPairing g z' R' - z'.slopeMoment * ∑ v, (D.z v).slopeMoment := by
  intro x
  replace hoff : D.IsOffDivisor (firstRowKernelVector g) := hoff
  have hm : totalValuation (M.Sub Unit) = 1 := hM
  have hct := generic_pairing_div_le_slope_pairing D hk hg hoff ξ hξ h0 D.divisorFiltration
  have hn := generic_self_pairing_eq_fiber_norm_sq D.divisorFiltration hoff.1
  rw [hn] at hct
  set h := D.divisorFiltration.evaluationFiber (firstRowKernelVector g)
  have e : h = D.evaluationFiber (-g 0 1, g 0 0) := D.generated_fiber_eq_of_avoids_nodes hoff
  have em : h.slopeMoment = ∑ v, (D.z v).slopeMoment := D.generated_fiber_mean_eq_sum hoff.1
  have hN := centered_norm_sq_eq_sub_mean_sq hm h
  have hw : (ξ⁻¹ • h).centerBySlopeMoment = ξ⁻¹ • h.centerBySlopeMoment := ValuedFiltration.ext (funext fun a ↦ by
    simp only [centerBySlopeMoment, step_translate_levels, smul_filtration_step (inv_ne_zero h0), slope_moment_smul, sub_neg_eq_add, add_div,
      mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 (inv_ne_zero h0))])
  have hdist : ∀ s : ℝ, dist ((ξ⁻¹ • h).translateLevels s) z' ^ 2 = dist z'.centerBySlopeMoment (ξ⁻¹ • h.centerBySlopeMoment) ^ 2 + ((ξ : ℝ)⁻¹ * h.slopeMoment + s - z'.slopeMoment) ^ 2 := fun s ↦ by
    rw [dist_sq_eq_centered_add_mean_diff hm, centered_shift_eq hm, hw, slope_moment_translate, slope_moment_smul, hm, dist_comm]
    push_cast
    ring
  simp only [x, ← e, ← em, DivisorFiltrationData.h, ← slope_pairing_eq_at_cutoff hg _ hz]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨ε, hε, hdε⟩ := exists_pos_mul_lt hδ (dist z'.centerBySlopeMoment (ξ⁻¹ • h.centerBySlopeMoment))
  set A := radialNorm h.centerBySlopeMoment
  set m := h.slopeMoment
  set d := dist z'.centerBySlopeMoment (ξ⁻¹ • h.centerBySlopeMoment)
  have hA : 0 ≤ A := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  set S := √((A + ε) ^ 2 + m ^ 2)
  have hS : S ^ 2 = (A + ε) ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set s := d * m / (A + ε) + z'.slopeMoment - (ξ : ℝ)⁻¹ * m with hs
  have hP : D.divisorFiltration.asymptoticJetPairing g ((ξ⁻¹ • h).translateLevels s) = D.divisorFiltration.asymptoticJetPairing g (ξ⁻¹ • h) + s * m := by
    refine tendsto_nhds_unique (tendsto_normalized_cone_jet_pairing hg _ _) (((tendsto_normalized_cone_jet_pairing hg _ _).add_const _).congr' ((eventually_ge_atTop 1).mono fun q hq ↦ ?_))
    simp only [shifted_filtration_product_translate, pairing_translate_left, jet_mean_eq_length_mul_fiber_mean hg D.divisorFiltration hoff.1 q]
    field_simp
    ring
  have hlip := slope_pairing_sub_le_dist_mul_norm hg D.divisorFiltration ((ξ⁻¹ • h).translateLevels s) z'
  rw [hn, Real.sqrt_sq (radial_norm_nonneg _), hP] at hlip
  have hD : dist ((ξ⁻¹ • h).translateLevels s) z' ≤ d * S / (A + ε) := by
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 (le_of_eq ?_)
    rw [hdist, div_pow, mul_pow, hS, hs]
    field_simp
    ring
  have e1 := mul_le_mul hD (Real.le_sqrt_of_sq_le (by nlinarith) : radialNorm h ≤ S) (radial_norm_nonneg h) (by positivity)
  have e2 : d * S / (A + ε) * S = d * (A + ε) + d * m ^ 2 / (A + ε) := by
    rw [div_mul_eq_mul_div, mul_assoc, ← sq, hS]
    field_simp
  have : radialNorm h ^ 2 / ξ = A ^ 2 / ξ + (ξ : ℝ)⁻¹ * m ^ 2 := by rw [hN]; ring
  have : s * m = d * m ^ 2 / (A + ε) + z'.slopeMoment * m - (ξ : ℝ)⁻¹ * m ^ 2 := by rw [hs]; ring
  linarith
/-- Under a Frobenius map on the field, compatible row and scale changes give the scaled generated fiber at the mapped coordinates. -/
theorem generated_fiber_frobenius_eq (Λ : IsAdmissibleReindexing K) (D D' : DivisorFiltrationData M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) p (hp : p ≠ 0) :
    D'.divisorFiltration.evaluationFiber p = (Λ.q : ℝ≥0) • D.divisorFiltration.evaluationFiber (Λ.φ p.1, Λ.φ p.2) := by
  simpa only [Λ.field_equiv_apply_eq_pow] using
    generated_fiber_pow_eq (frobenius_data_is_frobenius_exponent Λ) D D' (fun v a ↦ (hg v a).trans (Λ.field_equiv_apply_eq_pow _)) hz hp
theorem frobeniusAction (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : DivisorFiltrationData M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.divisorFiltration.evaluationFiber p = ((P : ℝ≥0) ^ i) • D.divisorFiltration.evaluationFiber (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  simpa using generated_fiber_pow_eq (is_frobenius_exponent_prime_pow (K := K) P i) D D' hg (by simpa using hz) hp
end PolynomialFiltrations
end Shukta
end
open Set
open scoped ENNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space


namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem}

/-- The real relative rank of nested integral subspaces is the difference of their degree defects. -/
theorem relative_rank_eq_degree_defect_sub {ι} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι)
    (hS' : S' ∈ T.L ι) (h : S' ≤ S) :
    (T.rel S S').toReal = T.toShiftedLatticeSystem.integerMatrixDegreeDefect S - T.toShiftedLatticeSystem.integerMatrixDegreeDefect S' := by
  rw [ShiftedLatticeSystem.defect_sub_eq_rel_sub_rel (N := T.toShiftedLatticeSystem) (⟨S, hS⟩ : T.L ι) ⟨S', hS'⟩, T.rel_eq_zero_of_le h,
    ENNReal.toReal_zero, sub_zero]


/-- A group action carries the least upper bound of a family to the least upper bound of the acted-on family. -/
theorem SubspaceSystemAction.action_preserves_isLUB {Γ} [Group Γ] (a : T.SubspaceSystemAction Γ) (g : Γ) {I ι : Type} [Fintype ι]
    {f : I → T.Sub ι} {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι)
    (h : IsLUB (range f) n) (h' : IsLUB (range fun i ↦ a.app g (f i)) n') :
    n' = a.app g n := by
  have hm := a.mem g⁻¹ n' hn'
  exact le_antisymm (h'.2 (forall_mem_range.2 fun i ↦ (a.app_le_app_iff_of_order_reflecting g (hf i) hn).2 (h.1 ⟨i, rfl⟩)))
    (((a.app_le_app_iff_of_order_reflecting g hn hm).2 (h.2 <| forall_mem_range.2 fun i ↦ by
      rw [← a.app_le_app_iff_of_order_reflecting g (hf i) hm, a.action_app_inv_app g hn']; exact h'.1 ⟨i, rfl⟩)).trans_eq (a.action_app_inv_app g hn'))

end ClosedSubspaceSystem
set_option warn.classDefReducibility false

/-- Abbreviates the algebraic closure of the finite prime field of characteristic P. -/
abbrev primeFieldAlgClosure (P : Nat.Primes) := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance instFieldPrimeFieldAlgClosure (P : Nat.Primes) : Field (primeFieldAlgClosure P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance instInfinitePrimeFieldAlgClosure (P : Nat.Primes) : Infinite (primeFieldAlgClosure P) := IsAlgClosed.instInfinite
instance instCharPPrimeFieldAlgClosureValNatPrime (P : Nat.Primes) : CharP (primeFieldAlgClosure P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

structure ArithmeticShukta extends FilteredSubspaceSystem ℚ where
  prod : HasIndependentSupports IndexedPartitionFiltration.HasFiniteFiltrationSupport F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toFilteredSubspaceSystem.IsGeneratedSubspace S' ∧ ContinuousValuedLattice.valuationDistance S S' < ε
  pl : Nat.Primes → FiltrationLift (M.Sub Unit)
  local_realization_base_eq_univ : ∀ ℓ, (pl ℓ).B = univ
  local_scalar_map_eq_valuation_shift : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    SubspaceSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.approx_tensor_pow (padicValInt ℓ q) S
  localSubspaceOrderHom : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toSubspaceSystem.Sub ι
  local_order_hom_eq_realization : ∀ ℓ S, localSubspaceOrderHom ℓ S = (pl ℓ).localSubspaceOrderHom S
  local_image_pure_and_rank_eq : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι),
    (pl ℓ).T.IsSaturatedSubspace (localSubspaceOrderHom ℓ S) ∧ (pl ℓ).T.endomorphismRank (localSubspaceOrderHom ℓ S) = RankedSubspaceSystem.subspaceRank S
  localization_preserves_direct_sum : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    localSubspaceOrderHom ℓ (S.degree_direct_sum_of_generated S' : M.Sub (ι ⊕ κ)) = (localSubspaceOrderHom ℓ S).degree_direct_sum_of_generated (localSubspaceOrderHom ℓ S')
  localization_inf_comap : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    localSubspaceOrderHom ℓ (S ⊓ S'.pullbackTensorValuation (castIntMatrix ℚ t)) = localSubspaceOrderHom ℓ S ⊓ (localSubspaceOrderHom ℓ S').pullbackTensorValuation t
  local_matrix_image_le : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (localSubspaceOrderHom ℓ S).map t ≤ localSubspaceOrderHom ℓ (S.map (castIntMatrix ℚ t))
  localSubspaceAction : ∀ ℓ, (pl ℓ).T.SubspaceSystemAction (finiteRenamingGroup RichIndex)
  localization_equivariant : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι),
    (localSubspaceAction ℓ).app g (localSubspaceOrderHom ℓ S) = localSubspaceOrderHom ℓ ((act.hom g).app ι S)
  exists_weighted_local_defect_bound : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit)
    (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toFilteredSubspaceSystem.generatingFiltrationSteps) → S 0 = PolynomialFiltrations.coordinateProduct U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ SubspaceSystem.Sub.localFiltrationBoxDefect (fun j ↦ (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, IsTransportWeight (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j ↦ RankedSubspaceSystem.subspaceRank (U j)) fun i : Fin n ↦ RankedSubspaceSystem.subspaceRank (S (i + 1)) - RankedSubspaceSystem.subspaceRank (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (localSubspaceOrderHom ℓ (S (i + 1)))
        (localSubspaceOrderHom ℓ (S i) ⊔ SubspaceSystem.Sub.localFiltrationBoxDefect (fun j ↦ v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (weightedLogEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, FilteredSubspaceSystem (primeFieldAlgClosure P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  reduction_preserves_rank : ∀ P {ι} [Fintype ι] (S : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := (res P).M) (red P S) = RankedSubspaceSystem.subspaceRank S
  reduction_realization_step : ∀ P (x : IndexedPartitionFiltration RichIndex) a, x.HasFiniteFiltrationSupport → red P ((F x).step a) = ((res P).F x).step a
  reduction_equivariant : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  reduction_preserves_direct_sum : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.degree_direct_sum_of_generated S' : M.Sub (ι ⊕ κ)) = (red P S).degree_direct_sum_of_generated (red P S')
  reduction_map_le_and_defect_le : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (castIntMatrix _ t) ≤ red P (S.map (castIntMatrix ℚ t)) ∧
    (res P).M.rel (red P (S.map (castIntMatrix ℚ t))) ((red P S).map (castIntMatrix _ t)) ≤
      (pl P).T.rel (localSubspaceOrderHom P (S.map (castIntMatrix ℚ t))) ((localSubspaceOrderHom P S).map t)

namespace ArithmeticShukta
variable (A : ArithmeticShukta) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- Gives the real-valued relative defect between localizing a matrix image and mapping the localized subspace. -/
def localMatrixDefectReal (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (S.map (castIntMatrix ℚ t))) ((A.localSubspaceOrderHom ℓ S).map t)).toReal
/-- Sums the real local matrix defects over primes with logarithmic weights. -/
def matrixDefectLogSum (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.localMatrixDefectReal ℓ t S
/-- Reduction sends the top subspace on the singleton index type to the top subspace. -/
theorem reduction_top_eq_top (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  NormalizedCompleteValuedLattice.eq_top_of_total_valuation_le_val ((A.res P).mass.trans (A.mass.symm.trans (A.reduction_preserves_rank P ⊤).symm)).le
/-- Reduces a rational filtration to the special fiber by applying the rank-preserving reduction to each step. -/
def reduceFiltration (P : Nat.Primes) (y : A.M.F) : (A.res P).M.F :=
  ValuedFiltration.mapValuationPreserving (L' := (A.res P).M.Sub Unit) (A.red P) (A.reduction_preserves_rank P) (A.reduction_top_eq_top P) y
/-- Asserts that a filtration takes finitely many values and that every step is a generated subspace. -/
def IsFinitelyGeneratedFiltration (y : A.M.F) := (range y.step).Finite ∧ ∀ a, A.toFilteredSubspaceSystem.IsGeneratedSubspace (y.step a)
abbrev X (ℓ : Nat.Primes) := (A.pl ℓ).T.toShiftedLatticeSystem.X
instance instMulActionSubtypePermConfigSpaceRichIndexMemSubgroupFiniteRenamingGroupX (ℓ : Nat.Primes) : MulAction (finiteRenamingGroup RichIndex) (A.X ℓ) := (A.localSubspaceAction ℓ).quotientAction
instance instIsIsometricSMulSubtypePermConfigSpaceRichIndexMemSubgroupFiniteRenamingGroupX (ℓ : Nat.Primes) : IsIsometricSMul (finiteRenamingGroup RichIndex) (A.X ℓ) := ⟨(A.localSubspaceAction ℓ).actSpacePt_isometry⟩
/-- The symmetry action on the local space preserves the local height and fixes its distinguished origin. -/
theorem local_action_preserves_height_origin (ℓ) (g : finiteRenamingGroup RichIndex) (n : A.X ℓ) :
    (A.pl ℓ).integerMatrixDegreeDefect (g • n) = (A.pl ℓ).integerMatrixDegreeDefect n ∧ g • (ShiftedLatticeFiltration.o : A.X ℓ) = ShiftedLatticeFiltration.o :=
  ⟨(A.localSubspaceAction ℓ).integerMatrixDegreeDefect g n.pt.2, (A.localSubspaceAction ℓ).actSpacePt_origin_eq g⟩
theorem has_prime_shift_action (ℓ : Nat.Primes) : (A.pl ℓ).T.IsPadicScalingAt ℓ :=
  A.local_scalar_map_eq_valuation_shift ℓ
/-- A filtration fixed by all symmetries has zero centered part when the independence and density hypotheses hold. -/
theorem centered_filtration_eq_zero_of_fixed (y : A.M.F) (h : ∀ g : finiteRenamingGroup RichIndex, A.toFilteredSubspaceSystem.actOnFiltration g y = y) : y.centerBySlopeMoment = 0 :=
  A.toFilteredSubspaceSystem.centered_filtration_eq_zero_of_fixed A.prod (A.dense Unit) y h
/-- Packages the prime-local order map with its purity, rank, direct-sum, preimage, and image properties. -/
def localizationMorphism (ℓ : Nat.Primes) : SaturatedSubspaceEmbedding A.M (A.pl ℓ).T :=
  ⟨A.localSubspaceOrderHom ℓ, A.local_image_pure_and_rank_eq ℓ, A.localization_preserves_direct_sum ℓ, A.localization_inf_comap ℓ, A.local_matrix_image_le ℓ⟩
/-- Reducing the filtration of an admissible test function gives its realization in the special fiber. -/
theorem reduce_realized_filtration (P : Nat.Primes) {x : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) : A.reduceFiltration P (A.F x) = (A.res P).F x :=
  ValuedFiltration.ext (funext fun a ↦ A.reduction_realization_step P x a h)
/-- The local projection is equivariant and the pairing is invariant under simultaneous action on its two arguments. -/
theorem local_projection_and_pairing_action (ℓ) (g : finiteRenamingGroup RichIndex) y z (n : A.X ℓ) :
    (A.pl ℓ).centeredFiltrationLift (A.toFilteredSubspaceSystem.actOnFiltration g y) = g • (A.pl ℓ).centeredFiltrationLift y ∧
    (A.pl ℓ).b (A.toFilteredSubspaceSystem.actOnFiltration g z) (g • n) = (A.pl ℓ).b z n := by
  have h := (A.pl ℓ).centered_lift_and_slope_equivariant _ ((A.localSubspaceAction ℓ).actSpacePt_isometry g) _
    (A.toFilteredSubspaceSystem.filtration_action_isometry g).continuous (A.toFilteredSubspaceSystem.filtration_action_nnreal_smul g)
    (fun y ↦ by simp only [ValuedFiltration.centerBySlopeMoment, FilteredSubspaceSystem.filtration_action_shift, FilteredSubspaceSystem.filtration_action_preserves_mean])
    fun y hy ↦ by
      have lub := (A.pl ℓ).finite_range_lift_spec (A.toFilteredSubspaceSystem.actOnFiltration g y) ((hy.image _).subset (range_comp _ y.step).le)
      have e : ∀ S, (A.pl ℓ).localSubspaceOrderHom ((A.act.hom g).app Unit S) = (A.localSubspaceAction ℓ).app g ((A.pl ℓ).localSubspaceOrderHom S) :=
        fun S ↦ by rw [← A.local_order_hom_eq_realization, ← A.local_order_hom_eq_realization, A.localization_equivariant]
      have pure := fun S ↦ ((A.pl ℓ).pure S).1
      simp only [FilteredSubspaceSystem.filtration_action_step, e] at lub
      refine ShiftedLatticeFiltration.ext (Subtype.ext ((A.localSubspaceAction ℓ).action_preserves_isLUB g
        (fun β ↦ (A.pl ℓ).T.shift_mem_closed _ _ (pure _)) ((A.pl ℓ).T.lattice_le_closed _ ((A.pl ℓ).filtrationLift y).pt.2)
        ((A.pl ℓ).T.lattice_le_closed _ ((A.pl ℓ).filtrationLift _).pt.2) ((A.pl ℓ).finite_range_lift_spec y hy) ?_))
      simpa only [(A.localSubspaceAction ℓ).approx_tensor_pow g _ _ (pure _)] using lub
  exact ⟨(h y n).1, (h z n).2⟩
end ArithmeticShukta

open MetricCone CompleteCAT0Space

/-- Takes the maximum absolute value of the integer entries of a matrix. -/
def intMatrixMaxAbs {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :=
  Finset.univ.sup fun p : κ × ι ↦ (t p.1 p.2).natAbs
open Classical in
/-- Is the integer coordinate projection from a sum index type onto its left summand. -/
def leftBlockProjectionMatrix (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j ↦ if j = .inl i then 1 else 0
open Classical in
/-- Is the integer coordinate inclusion of the right summand into a sum index type. -/
def rightBlockInclusionMatrix (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k ↦ if j = .inr k then 1 else 0

open Classical in
/-- Represents an equivalence of index types as a matrix over a commutative ring. -/
def reindexingPermutationMatrix (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i ↦ if e i = k then 1 else 0
open Classical in
/-- Sums the logarithm of one plus the number of nonzero entries in each matrix row. -/
def matrixLogRowSupport {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i ↦ g k i ≠ 0).card)

namespace ArithmeticShukta
variable (A : ArithmeticShukta) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- Gives the relative defect between the localized matrix image and the matrix image of the localized subspace in the extended nonnegative reals. -/
def localMatrixDefectENNReal (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (S.map (castIntMatrix ℚ t))) ((A.localSubspaceOrderHom ℓ S).map t)
/-- Sums logarithmically weighted local matrix defects in the extended nonnegative reals. -/
def matrixDefectLogSumENNReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.localMatrixDefectENNReal ℓ t S
/-- Gives the real relative defect between the localization of a join and the join of the two localizations. -/
def localJoinDefect (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (S ⊔ S')) (A.localSubspaceOrderHom ℓ S ⊔ A.localSubspaceOrderHom ℓ S')).toReal
variable {A}
/-- Takes the image of a rational subspace under the rational cast of an integer matrix. -/
abbrev integerMatrixSubspaceImage (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := SubspaceSystem.Sub.map (castIntMatrix ℚ t) S
/-- Intersects a rational subspace with the kernel of an integer matrix. -/
abbrev integerMatrixKernelPart (t : Matrix κ ι ℤ) (S : A.M.Sub ι) := S ⊓ SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix ℚ t) ⊥
abbrev flat (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix ℚ (rightBlockInclusionMatrix ι κ)) S
/-- Projects a rational subspace onto its coordinates in the left summand. -/
abbrev leftProjectionSubspace (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := SubspaceSystem.Sub.map (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) S
/-- Transports a rational subspace along an equivalence of its coordinate index types. -/
abbrev reindexShuktaSubspace (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := SubspaceSystem.Sub.map (reindexingPermutationMatrix ℚ e) S
/-- Forms the direct sum of two rational subspaces on the sum of their index types. -/
abbrev shuktaSubspaceDirectSum (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := SubspaceSystem.Sub.degree_direct_sum_of_generated S S'
/-- Forms the direct sum of n copies of a subspace on the product index type. -/
abbrev repeatShuktaSubspace (n : ℕ) (S : A.M.Sub ι) : A.M.Sub (ι × Fin n) := SubspaceSystem.Sub.indexedSubspaceProduct fun _ : Fin n ↦ S
end ArithmeticShukta

open ArithmeticShukta in
structure ShuktaDegree (A : ArithmeticShukta) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsGeneratedSubspace S → A.matrixDefectLogSumENNReal t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.IsGeneratedSubspace S → deg S ≤ 0
  degree_direct_sum_of_generated : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.IsGeneratedSubspace S → A.IsGeneratedSubspace S' →
    deg (shuktaSubspaceDirectSum S S') = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.IsGeneratedSubspace S → deg (reindexShuktaSubspace e S) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.IsGeneratedSubspace S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.generatingFiltrationSteps, -Real.binEntropy (RankedSubspaceSystem.subspaceRank U) ≤ deg U
  integerMatrixSubspaceImage : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsGeneratedSubspace S →
    Function.Injective g.mulVec →
    deg S + A.matrixDefectLogSum g S - RankedSubspaceSystem.subspaceRank S * Real.log (intMatrixMaxAbs g) - matrixLogRowSupport g ≤ deg (ArithmeticShukta.integerMatrixSubspaceImage g S)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.IsGeneratedSubspace S →
    deg S + A.matrixDefectLogSum (leftBlockProjectionMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ deg (flat S) + deg (leftProjectionSubspace S)

/-- Computes the real quantity m times the natural logarithm of twice m. -/
def mulLogTwiceNat (m : ℕ) := m * Real.log (2 * m)
/-- Multiplies the positive denominators of every rational matrix entry. -/
def ratMatrixDenominatorProduct {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) := ∏ p : κ × ι, (t p.1 p.2).den
/-- Produces an integer matrix by multiplying each rational entry by the product of all denominators. -/
def clearRatMatrixDenominators {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : Matrix κ ι ℤ :=
  fun k i ↦ ((ratMatrixDenominatorProduct t : ℚ) * t k i).num
/-- Asserts that the real absolute value of every rational matrix entry is bounded by a given constant. -/
def HasBoundedRatMatrixEntries {ι κ : Type} (t : Matrix κ ι ℚ) N := ∀ k i, |(t k i : ℝ)| ≤ N
/-- Asserts that a filtration is constant on the grid cells and equals top at minus R and bottom above R. -/
def IsBoundedGridFiltration {L : Type} [NormalizedCompleteValuedLattice L] (y : ValuedFiltration L) δ R :=
  (∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) ∧ y.step (-R) = ⊤ ∧ ∀ a > R, y.step a = ⊥
def ht (p : ℤ × ℤ) := Real.log (max p.1.natAbs p.2.natAbs : ℕ)
/-- Casts both coordinates of an integer pair to the rationals. -/
def intPairToRatPair (p : ℤ × ℤ) : ℚ × ℚ := (p.1, p.2)

namespace ArithmeticShukta
variable (A : ArithmeticShukta)
/-- Integrates the local defect between the localized box step and finite joins of localized intersections of the input steps. -/
def localFiltrationBoxDefect (ℓ : Nat.Primes) (y z : A.M.F) :=
  ∫ c, (⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ ((y ⊞₂ z).step c))
    (s.sup fun a ↦ A.localSubspaceOrderHom ℓ (y.step a ⊓ z.step (c - a)))).toReal
/-- Evaluates the localization of a rational subspace at a point of the prime-local space. -/
def localSubspacePointValue (ℓ : Nat.Primes) {ι} [Fintype ι] (S : A.M.Sub ι) (n : A.X ℓ) :=
  (A.pl ℓ).T.latticeDegree (A.localSubspaceOrderHom ℓ S) n.pt.1
/-- Adjusts the local matrix defect by the point evaluations of the source, kernel part, and image. -/
def localMatrixDefectAtPoint (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    n :=
  A.localMatrixDefectReal ℓ t S - A.localSubspacePointValue ℓ S n + A.localSubspacePointValue ℓ (integerMatrixKernelPart t S) n + A.localSubspacePointValue ℓ (integerMatrixSubspaceImage t S) n
/-- Specifies a finite set of primes and a height-zero local point at each prime. -/
structure PrimeLocalPointFamily (A : ArithmeticShukta) where
  supp : Finset Nat.Primes
  n : ∀ ℓ, A.X ℓ
  integerMatrixDegreeDefect : ∀ ℓ, (A.pl ℓ).integerMatrixDegreeDefect (n ℓ) = 0
/-- Weights the local pairing with the projection of a valuation-scaled filtration by the logarithm of the prime. -/
def primeValuationFiltrationPairing (ℓ : Nat.Primes) (u : ℤ) (y z : A.M.F) :=
  Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ u : ℝ≥0) • z))
/-- Takes the finite sum over primes of the logarithmically weighted valuation pairings. -/
def valuationFiltrationPairingSum (u : ℤ) (y z : A.M.F) := ∑ᶠ ℓ : Nat.Primes, A.primeValuationFiltrationPairing ℓ u y z
structure IntegralNodeFamily (A : ArithmeticShukta) (k : ℕ) extends PolynomialFiltrations.DivisorFiltrationData A.M k where
  integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = castIntMatrix ℚ (integralNodeMatrices v)
  one : ∀ v, (integralNodeMatrices v).det = 1
  fin : ∀ v, A.IsFinitelyGeneratedFiltration (z v)
  H : ℕ
  bound : ∀ v, intMatrixMaxAbs (integralNodeMatrices v) ≤ H
variable {A}
def IntegralNodeFamily.u {k} (E : IntegralNodeFamily A k) (v : Fin k) (p : ℤ × ℤ) : ℤ := E.integralNodeMatrices v 0 0 * p.1 + E.integralNodeMatrices v 0 1 * p.2
/-- Asserts that the target node family uses the reduced integer matrices and filtrations and the original radii. -/
def IntegralNodeFamily.IsNodeFamilyReduction {k} (E : IntegralNodeFamily A k) P (E' : PolynomialFiltrations.DivisorFiltrationData (A.res P).M k) :=
  (∀ v, E'.g v = castIntMatrix _ (E.integralNodeMatrices v)) ∧ (∀ v, E'.z v = A.reduceFiltration P (E.z v)) ∧ E'.R = E.R
def PrimeLocalPointFamily.triv (A : ArithmeticShukta) : PrimeLocalPointFamily A := ⟨∅, fun ℓ ↦ (A.pl ℓ).centeredFiltrationLift 0, fun ℓ ↦ ((A.pl ℓ).centered_lift_metric_and_slope 0 0).2.1⟩
end ArithmeticShukta

namespace ShuktaDegree
open ArithmeticShukta
variable {A} (d : ShuktaDegree A) {ι κ : Type} [Fintype ι] [Fintype κ]
def D (y : A.M.F) : ℝ := -∫ a, d.deg (y.step a)
/-- Subtracts the kernel and image degrees from the source degree and adds the logarithmically weighted matrix defect. -/
def integerMatrixDegreeDefect (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  d.deg S - d.deg (integerMatrixKernelPart t S) - d.deg (ArithmeticShukta.integerMatrixSubspaceImage t S) + A.matrixDefectLogSum t S
/-- Corrects the degree defect of the denominator-cleared matrix by the image rank times the logarithm of the denominator product. -/
def rationalMatrixDegreeDefect (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.integerMatrixDegreeDefect S (clearRatMatrixDenominators t) - RankedSubspaceSystem.subspaceRank (M := A.M) (S.map t) * Real.log (ratMatrixDenominatorProduct t)
/-- Measures the degree defect of a rational row on the part of the source subspace that maps into a specified target subspace. -/
def rationalRowRestrictedDefect (S₀ : A.M.Sub ι) (t : Matrix Unit ι ℚ) (S : A.M.Sub Unit) : ℝ := d.rationalMatrixDegreeDefect (S₀ ⊓ S.pullbackTensorValuation t) t
/-- Takes the direct sum of the filtration steps at the integers from minus R through R. -/
def _root_.Shukta.ArithmeticShukta.integerStepDirectSum (z : A.M.F) R : A.M.Sub (Fin (2 * R + 1)) :=
  PolynomialFiltrations.coordinateProduct fun i ↦ z.step (((i : ℕ) : ℝ) - R)
/-- Builds the row of powers of a rational number with exponents from minus R through R. -/
def _root_.Shukta.rationalPowerRowMatrix (x : ℚ) (R : ℕ) : Matrix Unit (Fin (2 * R + 1)) ℚ := fun _ i ↦ x ^ (((i : ℕ) : ℤ) - R)
/-- Sums restricted rational power-row defects against integer filtration steps with a correction involving the mean and log absolute base. -/
def powerRowFiltrationDefect (y z : A.M.F) (R' R : ℕ) (x : ℚ) : ℝ :=
  ∑ i ∈ Finset.Ioc (-(R' : ℤ)) R', (d.rationalRowRestrictedDefect (integerStepDirectSum z R) (rationalPowerRowMatrix x R) (y.step i) -
    RankedSubspaceSystem.subspaceRank (y.step i) * (z.slopeMoment * Real.log |(x : ℝ)|))
/-- Adds logarithmically weighted evaluations at the selected local points to a subspace degree. -/
def localPointAdjustedDegree (ν : PrimeLocalPointFamily A) (S : A.M.Sub ι) : ℝ := d.deg S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.localSubspacePointValue ℓ S (ν.n ℓ)
/-- Subtracts logarithmically weighted pairings with the selected local points from the integrated filtration degree. -/
def localPointAdjustedFiltrationDegree (ν : PrimeLocalPointFamily A) (y : A.M.F) : ℝ := d.D y - ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
/-- Combines the degree difference for a box of two filtrations with the logarithmically weighted local box corrections. -/
def boxDegreeDefect (y z : A.M.F) : ℝ :=
  d.D y + d.D z - d.D (y ⊞₂ z) - ∑' ℓ : Nat.Primes, Real.log ℓ * A.localFiltrationBoxDefect ℓ y z

variable (C : ℝ)

/-- Requires discretized and truncated admissible realizations to be finitely generated and to have degree bounded in terms of their norm and grid spacing. -/
def HasDiscretizedRealizationDegreeBound : Prop := ∀ (x : IndexedPartitionFiltration RichIndex) δ θ (h : 0 < δ) (a : ℝ≥0), x.HasFiniteFiltrationSupport →
  A.IsFinitelyGeneratedFiltration (((A.F x).discretizeLevels δ θ h).truncateRange a) ∧ d.D (((A.F x).discretizeLevels δ θ h).truncateRange a) ≤ C * (radialNorm (A.F x) + δ)

/-- Requires a lower bound for the box degree defect of finite generated filtrations on a common bounded grid. -/
def HasGridBoxDefectLowerBound : Prop := ∀ y z δ R, 0 < δ → δ ≤ R → A.IsFinitelyGeneratedFiltration y → A.IsFinitelyGeneratedFiltration z → IsBoundedGridFiltration y δ R → IsBoundedGridFiltration z δ R →
  -(C * R * Real.log (2 * R / δ)) ≤ d.boxDegreeDefect y z

/-- Bounds the negative adjusted filtration degree when the supported local points have blockwise symmetry and weighted distance bounds. -/
def HasBlockwiseAdjustedDegreeBound : Prop :=
  ∀ (B : ℕ) (I : Fin B → Finset RichIndex) (g : finiteRenamingGroup RichIndex) (ν : PrimeLocalPointFamily A) (c : Nat.Primes → Fin B) (a : ℝ),
    Pairwise (fun i j ↦ Disjoint (I i) (I j)) →
    (∀ ℓ ∈ ν.supp, ∀ h ∈ partitionStabilizer (coordPartition (I (c ℓ))), (g * h * g⁻¹) • ν.n ℓ = ν.n ℓ) →
    (∀ i, ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) ShiftedLatticeFiltration.o * Real.log ℓ ≤ a) →
    ∀ y (R : ℕ), A.IsFinitelyGeneratedFiltration y → PolynomialFiltrations.IsBoundedIntegralFiltration y R → -d.localPointAdjustedFiltrationDegree ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radialNorm y.centerBySlopeMoment + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)

/-- Bounds the degree of an admissible node at a coprime integer pair using its input degrees, the pair height, and the family size and matrix bound. -/
def HasNodeDegreeBound : Prop := ∀ {k} (E : IntegralNodeFamily A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 → E.IsOffDivisor (intPairToRatPair p) →
  d.D (E.evaluationFiber (intPairToRatPair p)) ≤ ∑ v, d.D (E.z v) + E.totalWindowRadius ^ 2 * ht p + C * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)

/-- Computes the explicit error term for node pairings from the number of nodes, common radius, and matrix entry bound. -/
def _root_.Shukta.nodePairingErrorBudget (C : ℝ) (k R H : ℕ) :=
  C * k ^ 3 * R ^ 2 * Real.log (2 * H) + C * (k * R) ^ 2 * Real.log (2 * k * R)

/-- Gives upper and lower local pairing bounds for admissible integral nodes, including a refinement at an identity matrix entry. -/
def HasIntegralNodePairingBounds : Prop :=
  ∀ {k} (E : IntegralNodeFamily A k) (R : ℕ) (p : ℤ × ℤ) (ν : PrimeLocalPointFamily A), (∀ v, E.R v = R) → IsCoprime p.1 p.2 →
    E.IsOffDivisor (intPairToRatPair p) → (∀ ℓ ∈ ν.supp, ∀ v, ¬ ((ℓ : ℕ) : ℤ) ∣ E.u v p) →
    (ht p * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment ^ 2 - ∑ v, d.localPointAdjustedFiltrationDegree ν (E.z v) - nodePairingErrorBudget C k R E.H -
        4 * k * R ^ 2 * ∑ v, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.valuationFiltrationPairingSum (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) - d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (intPairToRatPair p))) ∧
    (∀ v, A.valuationFiltrationPairingSum (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) ≤
      ht p * radialNorm (E.z v).centerBySlopeMoment * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment + nodePairingErrorBudget C k R E.H) ∧
    ∀ v₀, E.integralNodeMatrices v₀ = 1 → p.1.natAbs < p.2.natAbs →
      ht p * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment ^ 2 - ∑ v, d.localPointAdjustedFiltrationDegree ν (E.z v) - nodePairingErrorBudget C k R E.H -
        4 * k * R ^ 2 * ∑ v with v ≠ v₀, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.valuationFiltrationPairingSum (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) +
        d.powerRowFiltrationDefect (E.evaluationFiber (intPairToRatPair p)) (E.z v₀) (k * R) R (p.2 / p.1) - d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (intPairToRatPair p))

/-- Requires primewise errors with a weighted budget controlling both the change in squared node norms and the distance to reduced nodes. -/
def HasWeightedNodeReductionErrors : Prop := ∀ {k} (E : IntegralNodeFamily A k), ∃ squaredNormExcess : Nat.Primes → ℝ, (∀ P, 0 ≤ squaredNormExcess P) ∧
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, squaredNormExcess P * Real.log P ≤
    2 * E.totalWindowRadius * (∑ v, d.D (E.z v) + C * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius))) ∧
  ∀ P (E' : PolynomialFiltrations.DivisorFiltrationData (A.res P).M k), E.IsNodeFamilyReduction P E' →
    (∀ (p : ℚ × ℚ) (p' : primeFieldAlgClosure P × primeFieldAlgClosure P), p ≠ 0 → p' ≠ 0 →
      radialNorm ((E'.h (A.res P).mass).evaluationFiber p') ^ 2 = radialNorm ((E.h A.mass).evaluationFiber p) ^ 2 + 2 * squaredNormExcess P) ∧
    ∀ p : ℤ × ℤ, E'.IsOffDivisor (p.1, p.2) →
      dist (A.reduceFiltration P (E.evaluationFiber (intPairToRatPair p))) (E'.evaluationFiber (p.1, p.2)) ^ 2 ≤ 4 * E.totalWindowRadius * squaredNormExcess P

/-- Computes a common budget for the degree and prime-weighted reduction errors of a node. -/
def nodeDegreeReductionBudget {k} (E : IntegralNodeFamily A k) (p : ℤ × ℤ) : ℝ :=
  C * (E.totalWindowRadius + 1) ^ 2 * (∑ v, d.D (E.z v) + (E.totalWindowRadius + 1) ^ 2 * (Real.log (2 * E.H * (E.totalWindowRadius + 1)) + ht p))

/-- Requires a node at a coprime pair to have finite generated filtration, bounded degree, and prime-weighted reduction errors controlled by the same bound. -/
def HasNodeDegreeAndReductionBound : Prop := ∀ {k} (E : IntegralNodeFamily A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 →
  A.IsFinitelyGeneratedFiltration ((E.h A.mass).evaluationFiber (intPairToRatPair p)) ∧ d.D ((E.h A.mass).evaluationFiber (intPairToRatPair p)) ≤ d.nodeDegreeReductionBudget C E p ∧
  ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.nodeDegreeReductionBudget C E p) ∧
    ∀ P (E' : PolynomialFiltrations.DivisorFiltrationData (A.res P).M k), E.IsNodeFamilyReduction P E' →
      dist (A.reduceFiltration P ((E.h A.mass).evaluationFiber (intPairToRatPair p))) ((E'.h (A.res P).mass).evaluationFiber (p.1, p.2)) ^ 2 ≤ 4 * E.totalWindowRadius * err P

/-- Requires primewise error budgets for lower bounds on local pairings involving the node at an integer u and the valuation of u. -/
def HasValuationNodePairingBound : Prop := ∀ {k} (E : IntegralNodeFamily A k), E.IsOffDivisor (0, 1) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
  (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
    ∑ v, d.D (E.z v) + C * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) ∧
  ∀ (u : ℤ) (ℓ : Nat.Primes) (z' : A.M.F) (R' : ℕ), u ≠ 0 → E.IsOffDivisor (u, 1) → A.IsFinitelyGeneratedFiltration z' → PolynomialFiltrations.IsBoundedIntegralFiltration z' R' →
    padicValInt ℓ u * ((E.h A.mass).finiteJetPairing 1 z' R' - z'.slopeMoment * ∑ v, (E.z v).slopeMoment) - 2 * R' * τ₀ ℓ ≤
      (A.pl ℓ).b (E.evaluationFiber (u, 1)) ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ u : ℝ≥0) • z'))

/-- Bounds a combination of degree and pairings for the four-node configuration associated with coprime positive a and b and c equal to a plus b. -/
def HasAbcNodePairingBound : Prop :=
  ∀ (a b c : ℕ) (E : PolynomialFiltrations.DivisorFiltrationData A.M 4) (R₀ R₁ : ℕ) (ν : PrimeLocalPointFamily A), 1 ≤ a → a ≤ b → a + b = c →
    Nat.Coprime a b → 1 ≤ R₀ → 1 ≤ R₁ → (∀ v, A.IsFinitelyGeneratedFiltration (E.z v)) → E.R = ![R₀, R₀, R₀, R₁] →
    (fun v ↦ E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] →
    (∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
    -d.localPointAdjustedFiltrationDegree ν (E.z 3) + A.valuationFiltrationPairingSum a (E.z 3) (E.z 0) + A.valuationFiltrationPairingSum b (E.z 3) (E.z 1) + A.valuationFiltrationPairingSum c (E.z 3) (E.z 2) +
        d.powerRowFiltrationDefect (E.z 3) (E.z 0) R₁ R₀ (c / a) ≤
      Real.log c * radialNorm (E.z 3).centerBySlopeMoment * radialNorm (E.evaluationFiber (1, -1)).centerBySlopeMoment + 9 * R₁ ^ 2 * Real.log c +
        (d.localPointAdjustedFiltrationDegree ν (E.z 0) + d.localPointAdjustedFiltrationDegree ν (E.z 1) + d.localPointAdjustedFiltrationDegree ν (E.z 2)) - d.localPointAdjustedFiltrationDegree ν (E.evaluationFiber (1, -1)) +
        C * E.totalWindowRadius ^ 3 * Real.log (2 * E.totalWindowRadius)

/-- Collects the uniform grid, node, reduction, and pairing bounds for a Shukta degree with a common nonnegative constant. -/
structure HasUniformShuktaDegreeBounds : Prop where
  nonneg : 0 ≤ C
  discretized_realization_degree_bound : d.HasDiscretizedRealizationDegreeBound C
  box : d.HasGridBoxDefectLowerBound C
  blockwise_adjusted_degree_bound : d.HasBlockwiseAdjustedDegreeBound C
  node_degree_bound : d.HasNodeDegreeBound C
  integral_node_pairing_bounds : d.HasIntegralNodePairingBounds C
  goodReduction : d.HasWeightedNodeReductionErrors C
  node : d.HasNodeDegreeAndReductionBound C
  valuation_node_pairing_bound : d.HasValuationNodePairingBound C
  abc_node_pairing_bound : d.HasAbcNodePairingBound C

/-- Asserts that each filtration in a sequence is finitely generated and has integral radius bounded by a constant times the prescribed scale. -/
def _root_.Shukta.ArithmeticShukta.IsScaleBoundedFiltrationSequence (A : ArithmeticShukta) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) :=
  ∀ J, A.IsFinitelyGeneratedFiltration (y J) ∧ PolynomialFiltrations.IsBoundedIntegralFiltration (y J) (c * lam J)

structure ShuktaUltralimitData (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : NormalizedCompleteValuedLattice 𝔏]
  v : FiltrationLift 𝔏
  cls : (ℕ → A.M.F) → ValuedFiltration 𝔏
  mv : (ℕ → finiteRenamingGroup RichIndex) →* (v.T.toShiftedLatticeSystem.X ≃ᵢ v.T.toShiftedLatticeSystem.X)
  ultralimit_action_preserves_base : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  ultralimit_action_preserves_height : ∀ g n, v.integerMatrixDegreeDefect (mv g n) = v.integerMatrixDegreeDefect n
  ultralimit_action_fixes_origin : ∀ g, mv g ShiftedLatticeFiltration.o = ShiftedLatticeFiltration.o
  ultralimit_inner_eq_scaled_limit : ∀ c y z, A.IsScaleBoundedFiltrationSequence lam c y → A.IsScaleBoundedFiltrationSequence lam c z →
    Tendsto (fun J ↦ conePairing (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (conePairing (cls y) (cls z)))
  ultralimit_mean_eq_scaled_limit : ∀ c y, A.IsScaleBoundedFiltrationSequence lam c y → Tendsto (fun J ↦ (y J).slopeMoment / lam J) 𝒰 (𝓝 (cls y).slopeMoment)
  ultralimit_preserves_box : ∀ c y z, A.IsScaleBoundedFiltrationSequence lam c y → A.IsScaleBoundedFiltrationSequence lam c z → cls (fun J ↦ y J ⊞₂ z J) = cls y ⊞₂ cls z
  ultralimit_scaled_distance : ∀ c y z (ξ : ℝ≥0), A.IsScaleBoundedFiltrationSequence lam c y → A.IsScaleBoundedFiltrationSequence lam c z →
    Tendsto (fun J ↦ dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  ultralimit_projection_equivariant : ∀ c y (g : ℕ → finiteRenamingGroup RichIndex), A.IsScaleBoundedFiltrationSequence lam c y →
    v.centeredFiltrationLift (cls fun J ↦ A.toFilteredSubspaceSystem.actOnFiltration (g J) (y J)) = mv g (v.centeredFiltrationLift (cls y))
  ultralimit_pairing_equivariant : ∀ c y (g : ℕ → finiteRenamingGroup RichIndex) n, A.IsScaleBoundedFiltrationSequence lam c y →
    v.b (cls fun J ↦ A.toFilteredSubspaceSystem.actOnFiltration (g J) (y J)) (mv g n) = v.b (cls y) n
  ultralimit_power_row_pairing : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.IsFinitelyGeneratedFiltration (y J) ∧ A.IsFinitelyGeneratedFiltration (z J) ∧ PolynomialFiltrations.IsBoundedIntegralFiltration (y J) (R' J) ∧ PolynomialFiltrations.IsBoundedIntegralFiltration (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J ↦ Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J ↦ d.powerRowFiltrationDefect (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.centeredFiltrationLift (ξ • cls z))))
  ultralimit_box_pairing_lower_bound : ∀ c y z (κ : ℝ), A.IsScaleBoundedFiltrationSequence lam c y → A.IsScaleBoundedFiltrationSequence lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.boxDegreeDefect (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.integerMatrixDegreeDefect n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (cls y ⊞₂ cls z) n

attribute [instance] ShuktaUltralimitData.rk

end ShuktaDegree
end Shukta
end
noncomputable section
namespace Shukta.MetricCone
variable {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {n n' m m' x y : X}

private theorem box_direction_right_comm (hn : n ⊞₂ n' = 0) (hParallelToFirstPair : FlatLocus n n' x) (ny : FlatLocus n n' y) :
    x ⊞₂ n ⊞₂ y = x ⊞₂ y ⊞₂ n := by
  rw [cone_box_comm (x ⊞₂ n) y, ← FlatLocus.box_assoc_on_compatible_points hn ny hParallelToFirstPair, cone_box_comm y x]

/-- Convolving two compatible translated points is equivalent to convolving the points and then translating by the convolution of the directions. -/
theorem FlatLocus.box_translate_swap_middle (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (hParallelToFirstPair : FlatLocus n n' x) (ny : FlatLocus n n' y)
    (hParallelToSecondPair : FlatLocus m m' x) (my : FlatLocus m m' y) (valuationOracleModel : FlatLocus m m' n) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← box_assoc_on_compatible_points hm (box hm hParallelToSecondPair valuationOracleModel) my, box_direction_right_comm hn hParallelToFirstPair ny,
    box_assoc_on_compatible_points hm (box hm hParallelToSecondPair my) valuationOracleModel]

theorem FlatLocus.box_translate_cancel_opposites (hn : n ⊞₂ n' = 0) (hParallelToFirstPair : FlatLocus n n' x) (ny : FlatLocus n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := by rwa [cone_box_comm]
  have hReverseParallelDirection := (mem_flat_locus_of_box_eq_zero hn).symm
  rw [← box_assoc_on_compatible_points hn' (box hn' hParallelToFirstPair.symm hReverseParallelDirection) ny.symm, box_direction_right_comm hn hParallelToFirstPair ny,
    box_cancel_opposite_translation hn (box hn hParallelToFirstPair ny)]

/-- The pairing of two compatible translated points expands into the four pairings of their base points and directions. -/
theorem FlatLocus.pairing_box_translate_expand (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (hParallelToFirstPair : FlatLocus n n' x) (ny : FlatLocus n n' y)
    (nm : FlatLocus n n' m) (hParallelToSecondPair : FlatLocus m m' x) (my : FlatLocus m m' y) (valuationOracleModel : FlatLocus m m' n) :
    conePairing (x ⊞₂ n) (y ⊞₂ m) = conePairing x y + conePairing n y + (conePairing x m + conePairing n m) := by
  rw [pairing_sum_le_pairing_box hm my (box hm hParallelToSecondPair valuationOracleModel), cone_pairing_comm (x ⊞₂ n) y, cone_pairing_comm (x ⊞₂ n) m,
    pairing_sum_le_pairing_box hn hParallelToFirstPair ny, pairing_sum_le_pairing_box hn hParallelToFirstPair nm, cone_pairing_comm y x, cone_pairing_comm y n, cone_pairing_comm m x, cone_pairing_comm m n]

end Shukta.MetricCone
namespace Shukta.ValuedFiltration.IsOppositeFiltration
open MetricCone
variable {L} [NormalizedCompleteValuedLattice L] {n n' m m' x z : ValuedFiltration L} (h : IsOppositeFiltration n n')
include h

theorem realization_norm_eq : radialNorm n' = radialNorm n := (opposite_box_norm_pairing_dist h).1
theorem to_param_constraints (hz : IsSplitAlongFiltration n n' z) : FlatLocus n n' z := h.is_split_along_iff_flat_locus.1 hz
theorem mem_parallel_set_of_pairing_add_nonneg (hz : 0 ≤ conePairing z n + conePairing z n') : IsSplitAlongFiltration n n' z :=
  h.is_split_along_iff_flat_locus.2 ((h.pairing_opposite_add_nonpos z).antisymm hz)
theorem pairing_opposite_eq_neg (hz : IsSplitAlongFiltration n n' z) : conePairing z n' = -conePairing z n :=
  eq_neg_of_add_eq_zero_right (h.to_param_constraints hz)
/-- Pairing with a convolution by a scaled parallel direction adds the corresponding scaled pairing. -/
theorem pairing_box_smul_of_parallel (hx : IsSplitAlongFiltration n n' x) (hz : IsSplitAlongFiltration n n' z) (t : ℝ≥0) :
    conePairing z (x ⊞₂ t • n) = conePairing z x + t * conePairing z n := by
  rw [(h.smul t).pairing_sum_le_pairing_box (h.is_split_along_scale_pair hx t) (h.is_split_along_scale_pair hz t), cone_pairing_smul_right]
theorem box (hm : IsOppositeFiltration m m') (h₁ : IsSplitAlongFiltration n n' m) (h₂ : IsSplitAlongFiltration n n' m') : IsOppositeFiltration (m ⊞₂ n) (m' ⊞₂ n') :=
  (box_opposite_pairs_in_common_flat h hm (h.to_param_constraints h₁) (h.to_param_constraints h₂)).1
/-- A point parallel to each of two compatible opposite pairs is parallel to their convolved pair. -/
theorem mem_parallel_set_box_opposites (hm : IsOppositeFiltration m m') (h₁ : IsSplitAlongFiltration n n' m) (h₂ : IsSplitAlongFiltration n n' m') (hz : IsSplitAlongFiltration n n' z)
    (hz' : IsSplitAlongFiltration m m' z) : IsSplitAlongFiltration (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).is_split_along_iff_flat_locus.2 ((box_opposite_pairs_in_common_flat h hm (h.to_param_constraints h₁) (h.to_param_constraints h₂)).2 z (h.to_param_constraints hz)
    (hm.to_param_constraints hz'))
end Shukta.ValuedFiltration.IsOppositeFiltration
end
noncomputable section
namespace Shukta
namespace ValuedFiltration
open MetricCone ContinuousValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L] {x x' n n' y : ValuedFiltration L} {S T : L}

/-- If the directions of one opposite pair are parallel to a second pair, then the directions of the second pair are parallel to the first. -/
theorem IsOppositeFiltration.parallel_set_reciprocal_of_opposites (hx : IsOppositeFiltration x x') (hn : IsOppositeFiltration n n') (h : IsSplitAlongFiltration n n' x) (h' : IsSplitAlongFiltration n n' x') :
    IsSplitAlongFiltration x x' n ∧ IsSplitAlongFiltration x x' n' := by
  constructor <;> refine (hx.is_split_along_iff_pairing_sum_zero _).2 ?_ <;> linarith [(hn.is_split_along_iff_pairing_sum_zero x).1 h,
    (hn.is_split_along_iff_pairing_sum_zero x').1 h', hx.pairing_opposite_add_nonpos n, hx.pairing_opposite_add_nonpos n', cone_pairing_comm x n, cone_pairing_comm x n', cone_pairing_comm x' n,
    cone_pairing_comm x' n']

theorem IsOppositeFiltration.is_split_element_sup_inf (h : IsOppositeFiltration x x') (hS : IsSplitElement x x' S) (hT : IsSplitElement x x' T) :
    IsSplitElement x x' (S ⊔ T) ∧ IsSplitElement x x' (S ⊓ T) :=
  ⟨h.split_elements_form_closed_sublattice.2.2.1 hS hT, h.split_elements_form_closed_sublattice.2.2.2.1 hS hT⟩

theorem bot_mem_parallel_subspaces (x x' : ValuedFiltration L) : IsSplitElement x x' ⊥ := by
  simp [IsSplitElement, unit_step_bot_eq_zero]

theorem IsOppositeFiltration.top_mem_parallel_subspaces (h : IsOppositeFiltration x x') : IsSplitElement x x' ⊤ := h.split_elements_form_closed_sublattice.2.1

theorem IsOppositeFiltration.parallel_subspace_finset_sup (h : IsOppositeFiltration x x') {J} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, IsSplitElement x x' (A j)) : IsSplitElement x x' (s.sup A) :=
  Finset.sup_induction (bot_mem_parallel_subspaces x x')
    (fun _ ha _ hb ↦ h.split_elements_form_closed_sublattice.2.2.1 ha hb) hA

theorem IsSplitElement.smul (h : IsSplitElement x x' S) (c : ℝ≥0) : IsSplitElement (c • x) (c • x') S := by
  simp_all [IsSplitElement, cone_pairing_smul_right, ← mul_add]

theorem IsOppositeFiltration.opposite_eq_of_mem_parallel_set (h : IsOppositeFiltration x x') (h' : IsOppositeFiltration x y) (hy : IsSplitAlongFiltration x x' y) : y = x' :=
  h.box_cancel_opposite_translation hy h.is_split_along_opposite_right
    ((h'.symm : y ⊞₂ x = 0).trans (Eq.symm h.symm))

theorem IsOppositeFiltration.step_inf_filtrations (h : IsOppositeFiltration x x') {a b} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  refine disjoint_iff.1 ((h.isCompl_step_sup_opposite_strict a).disjoint.mono_right ?_)
  exact le_biSup _ (mem_Ioi.2 (by linarith))

/-- Disjoint steps whenever their indices have positive sum and a nonnegative sum of means imply that the filtrations are opposite. -/
theorem is_opposite_of_inf_bot_and_mean_nonneg (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥)
    (hm : 0 ≤ x.slopeMoment + x'.slopeMoment) : IsOppositeFiltration x x' := by
  refine box_eq_of_step_inf_le_of_moment_le (fun a b ↦ ?_) (by rwa [slope_moment_zero])
  rw [zero_filtration_step]; split_ifs with hab
  exacts [le_top, (h a b (not_le.1 hab)).le]

theorem IsOppositeFiltration.translateLevels (h : IsOppositeFiltration x x') c : IsOppositeFiltration (x.translateLevels c) (x'.translateLevels (-c)) := by
  refine is_opposite_of_inf_bot_and_mean_nonneg (fun a b hab ↦ ?_) ?_
  · simp only [step_translate_levels, sub_neg_eq_add]; exact h.step_inf_filtrations (by linarith)
  · rw [slope_moment_translate, slope_moment_translate]; linarith [h.slopeMoment]

theorem IsOppositeFiltration.dist_eq_scaled_dist (hx : IsOppositeFiltration x x') (hn : IsOppositeFiltration n n') (h : IsSplitAlongFiltration n n' x') (h' : IsSplitAlongFiltration x x' n) :
    dist x' n' = dist x n := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_pairing x' n', dist_sq_eq_norm_sq_sub_pairing x n, hx.realization_norm_eq, hn.realization_norm_eq]
  linarith [(hn.is_split_along_iff_pairing_sum_zero x').1 h, (hx.is_split_along_iff_pairing_sum_zero n).1 h', cone_pairing_comm x' n, cone_pairing_comm n x]

theorem truncate_smul_mul_eq {c} (hc : c ≠ 0) A (x : ValuedFiltration L) :
    (c • x).truncateRange (c * A) = c • x.truncateRange A := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  simp only [step_truncate_range, smul_filtration_step hc, NNReal.coe_mul, div_le_iff₀ (NNReal.coe_pos.2 hc.bot_lt),
    neg_mul, mul_comm (A : ℝ)]

/-- Filtrations supported in a common bounded interval have distance bounded by the interval length times the square root of the step distance bound. -/
theorem dist_le_of_bounded_steps_dist {R η} (hR : 0 ≤ R) (hx : HasPrimeSupportInClosedInterval x R) (hy : HasPrimeSupportInClosedInterval y R)
    (h : ∀ a, valuationDistance (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη := (valuation_distance_nonneg _ _).trans (h 0)
  have hDerivedBoundOrVanishing : ∀ a, a ∉ Ioc (-R) R → valuationDistance (x.step a) (y.step a) = 0 := fun a ha ↦ by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with h | h
    · simp [hx.low a h, hy.low a h, valuationDistance]
    · simp [hx.high a h, hy.high a h, valuationDistance]
  have hI : ∫ a, valuationDistance (x.step a) (y.step a) ≤ 2 * R * η := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hDerivedBoundOrVanishing]
    refine (Real.le_norm_self _).trans
      ((norm_setIntegral_le_of_norm_le_const (C := η) measure_Ioc_lt_top fun a _ ↦ ?_).trans_eq ?_)
    · exact (Real.norm_of_nonneg (valuation_distance_nonneg _ _)).trans_le (h a)
    · rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hsq := (FiltrationMeasureTheory.integral_step_dist_eq_abs_slope_sub x y).symm ▸ (dist_sq_and_norm_sq_sub_le_of_bounded hx hy).1
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt hη]; nlinarith

/-- The distance of two filtrations is bounded by their truncation errors plus a term controlled by the uniform distance between their steps. -/
theorem dist_le_truncation_add_step_error {η} (h : ∀ a, valuationDistance (x.step a) (y.step a) ≤ η) A :
    dist x y ≤ dist x (x.truncateRange A) + dist y (y.truncateRange A) + 2 * A * √η := by
  have hc : dist (x.truncateRange A) (y.truncateRange A) ≤ 2 * A * √η := by
    refine dist_le_of_bounded_steps_dist A.2 (bounded_support_truncate_range x A) (bounded_support_truncate_range y A) (fun a ↦ ?_)
    rw [step_truncate_range, step_truncate_range]
    split_ifs <;> first | exact h a | simpa [valuationDistance] using (valuation_distance_nonneg _ _).trans (h 0)
  linarith [dist_triangle4 x (x.truncateRange A) (y.truncateRange A) y, dist_comm (y.truncateRange A) y]

theorem dist_truncation_eq_of_distribution_eq {L'} [NormalizedCompleteValuedLattice L'] {y : ValuedFiltration L'} (h : x.slopeMeasure = y.slopeMeasure) A :
    dist x (x.truncateRange A) = dist y (y.truncateRange A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_truncate_sq_eq_tail_integral, dist_truncate_sq_eq_tail_integral, h]

private theorem continuous_filtration_pairing_left w : Continuous fun z : ValuedFiltration L ↦ conePairing z w := by
  simp only [conePairing, radialNorm]
  fun_prop

private theorem eq_zero_of_ae_zero_of_left_tendsto {g : ℝ → ℝ} (ae : g =ᵐ[volume] 0) {a}
    (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : g a = 0 := by
  by_contra hSideCondition
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hg.eventually_ne hSideCondition)
  have h0 := measure_mono_null hsub (ae_iff.1 ae)
  simp at h0; linarith [mem_Iio.1 hl]

section Map
variable {L'} [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
local notation "Φ" => mapValuationPreserving f statusFlagWeight ht

/-- A reverse pairing inequality for the mapped filtrations forces equality for the pairing with each mapped constant step. -/
theorem pairing_map_step_eq_of_pairing_le {V : ValuedFiltration L}
    (h : conePairing (Φ V) (Φ y) ≤ conePairing V y) a :
    conePairing (unitStep (f (V.step a))) (Φ y) = conePairing (unitStep (V.step a)) y := by
  set g : ℝ → ℝ := fun b ↦ conePairing (unitStep (f (V.step b))) (Φ y) - conePairing (unitStep (V.step b)) y
  have hNonnegativeOrCompatible := fun b ↦
    sub_nonneg.2 (by simpa [map_valuation_preserving_unit_step] using (pairing_le_map_and_radial_norm_eq f statusFlagWeight ht (unitStep (V.step b)) y).1)
  have hA := integrable_centered_weighted_tail (Φ V) (Φ y)
  have hB := integrable_centered_weighted_tail V y
  have hAdjustedIntegrable : Integrable g :=
    (hA.sub hB).congr (ae_of_all _ fun b ↦ by simp [g, step_map_valuation_preserving, slope_moment_map_valuation_preserving])
  refine sub_eq_zero.1 (eq_zero_of_ae_zero_of_left_tendsto ((integral_eq_zero_iff_of_nonneg hNonnegativeOrCompatible hAdjustedIntegrable).1
    (le_antisymm ?_ (integral_nonneg hNonnegativeOrCompatible))) ?_)
  · have := sub_nonpos.2 h
    rw [pairing_eq_integral_centered_step (Φ V), pairing_eq_integral_centered_step V y, ← integral_sub hA hB] at this
    simpa [g, step_map_valuation_preserving, slope_moment_map_valuation_preserving] using this
  simpa only [Function.comp_def, step_map_valuation_preserving, g] using
    (((continuous_filtration_pairing_left _).tendsto _).comp (tendsto_unit_step_nhdsWithin_left (Φ V) a)).sub
      (((continuous_filtration_pairing_left y).tendsto _).comp (tendsto_unit_step_nhdsWithin_left V a))

/-- Equality of the pairing for a given chain forces equality for filtrations whose steps come from that chain or its endpoints. -/
theorem mapped_pairing_eq_of_steps_from_chain {V : ValuedFiltration L}
    (h : conePairing (mapValuationPreserving f statusFlagWeight ht V) (mapValuationPreserving f statusFlagWeight ht y) ≤ conePairing V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    conePairing (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = conePairing x y := by
  rw [pairing_eq_integral_centered_step (Φ x), pairing_eq_integral_centered_step x y]
  simp only [step_map_valuation_preserving, slope_moment_map_valuation_preserving]
  congr 1; funext a; congr 1
  rcases hx a with e | e | ⟨b, e⟩
  · simp [e, ht, pairing_unit_step_top_eq_moment, slope_moment_map_valuation_preserving]
  · simp [e, map_bot_of_val_preserving f statusFlagWeight, unit_step_bot_eq_zero]
  · rw [e]; exact pairing_map_step_eq_of_pairing_le f statusFlagWeight ht h b
end Map

end ValuedFiltration
end Shukta
end
noncomputable section
namespace Shukta

/-- A nonnegative antitone function dominated by weighted initial intervals has integrable positive first moment under the stated summability condition. -/
theorem integrable_mul_of_summable_step_bound {J} [Countable J] {c r : J → ℝ} (hc : ∀ l, 0 ≤ c l)
    (hs : Summable fun l ↦ r l ^ 2 * c l) {g : ℝ → ℝ} (anti : Antitone g) (pos : ∀ a, 0 ≤ g a)
    (le : ∀ a > 0,
      ENNReal.ofReal (g a) ≤ ∑' l, (Iic (r l)).indicator (fun _ ↦ ENNReal.ofReal (c l)) a) :
    IntegrableOn (fun a ↦ a * g a) (Ioi 0) := by
  refine ⟨(measurable_id.mul anti.measurable).aestronglyMeasurable, ?_⟩
  have ind : ∀ l,
      Measurable ((Iic (r l)).indicator fun a ↦ ENNReal.ofReal a * ENNReal.ofReal (c l)) :=
    fun l ↦ (ENNReal.measurable_ofReal.mul_const _).indicator measurableSet_Iic
  refine ((setLIntegral_mono (Measurable.tsum ind) fun a ha ↦ ?_).trans ((lintegral_tsum fun l ↦ (ind l).aemeasurable).trans_le
    (ENNReal.tsum_le_tsum fun l ↦ ?_ : _ ≤ ∑' l, ENNReal.ofReal (r l ^ 2 * c l)))).trans_lt
    (ENNReal.ofReal_tsum_of_nonneg (fun l ↦ mul_nonneg (sq_nonneg _) (hc l)) hs ▸ ENNReal.ofReal_lt_top)
  · rw [Real.enorm_eq_ofReal (mul_nonneg ha.le (pos a)), ENNReal.ofReal_mul ha.le]
    simp_rw [indicator_mul_right, ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (le a ha) zero_le
  rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  refine (setLIntegral_mono measurable_const fun a ha ↦
    mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ha.2) zero_le).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
  rcases le_total 0 (r l) with h | h
  · rw [← ENNReal.ofReal_mul h, ← ENNReal.ofReal_mul (mul_nonneg h (hc l))]
    ring_nf
    rfl
  · simp [ENNReal.ofReal_of_nonpos h]

theorem NormalizedCompleteValuedLattice.val_iSup_le_tsum_of_summable {L} [NormalizedCompleteValuedLattice L] {J} {a : J → L}
    (h : Summable fun j ↦ val (a j)) :
    val (⨆ j, a j) ≤ ∑' j, val (a j) := by
  have fin : ∀ s : Finset J, val (s.sup a) ≤ ∑ j ∈ s, val (a j) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [val_bot]
    | cons j s _ ih =>
      rw [Finset.sup_cons, Finset.sum_cons]
      linarith [ContinuousValuedLattice.val_sup_add_val_inf (a j) (s.sup a), val_nonneg_of_normalized (a j ⊓ s.sup a)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := exists_finset_sup_val_approx a hε
  linarith [fin s, h.sum_le_tsum s (fun j _ ↦ val_nonneg_of_normalized (a j))]

namespace ValuedFiltration
variable {L} [NormalizedCompleteValuedLattice L]

/-- An adapted subspace splits as the join of its intersections with an opposite filtration step and the strict opposite tail. -/
theorem IsOppositeFiltration.parallel_subspace_eq_inf_sup {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') {S} (hS : IsSplitElement x x' S) (a : ℝ) :
    S = S ⊓ x.step a ⊔ S ⊓ ⨆ b ∈ Ioi (-a), x'.step b := by
  have dense : Dense {c : ℝ | x.slopeMeasure {c} = 0} :=
    ((Measure.countable_meas_level_set_pos (μ := x.slopeMeasure) measurable_id).dense_compl ℝ).mono
      fun t ht ↦ by simpa [ofPred_eq_eq_singleton] using ht
  have disjoint_base_supports : ∀ A A' : L, Disjoint A A' →
      val (S ⊓ A ⊔ S ⊓ A') = val (S ⊓ A) + val (S ⊓ A') := fun A A' hA ↦ by
    have := ContinuousValuedLattice.val_sup_add_val_inf (S ⊓ A) (S ⊓ A')
    rwa [(hA.mono inf_le_right inf_le_right).eq_bot, NormalizedCompleteValuedLattice.val_bot, add_zero] at this
  let ι := {c : ℝ // c < a ∧ x.slopeMeasure {c} = 0}
  have : Nonempty ι := by
    obtain ⟨c, hc, hc'⟩ := dense.exists_between (sub_lt_self a one_pos)
    exact ⟨⟨c, hc'.2, hc⟩⟩
  have dir : Directed (· ≥ ·) fun c : ι ↦ S ⊓ x.step c.1 :=
    Antitone.directed_ge fun c d hcd ↦ inf_le_inf_left _ (x.anti hcd)
  have inf_eq : ⨅ c : ι, S ⊓ x.step c.1 = S ⊓ x.step a := by
    refine le_antisymm (le_inf (iInf_le_of_le (Classical.arbitrary ι) inf_le_left) ?_)
      (le_iInf fun c ↦ inf_le_inf_left _ (x.anti c.2.1.le))
    rw [x.left a]
    refine le_iInf₂ fun b hb ↦ ?_
    obtain ⟨c, hc, hc'⟩ := dense.exists_between hb
    exact iInf_le_of_le ⟨c, hc'.2, hc⟩ (inf_le_right.trans (x.anti hc'.1.le))
  have hDirectedLimitProperty := inf_eq ▸ NormalizedCompleteValuedLattice.isGLB_val_iInf_of_directed dir
  refine (ContinuousValuedLattice.eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) ?_).symm
  rw [disjoint_base_supports _ _ (h.isCompl_step_sup_opposite_strict a).disjoint]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨c, rfl⟩, -, hc⟩ := hDirectedLimitProperty.exists_between (lt_add_of_pos_right _ hε)
  have vS := disjoint_base_supports _ _ (h.isCompl_steps_of_atomless_level c.2.2).disjoint
  rw [← (h.is_split_element_iff_step_decomposition S).1 hS c.1 c.2.2] at vS
  linarith [ContinuousValuedLattice.val_le_val_of_le (inf_le_inf_left S (le_iSup₂_of_le (-c.1) (neg_lt_neg c.2.1) le_rfl :
    x'.step (-c.1) ≤ ⨆ b ∈ Ioi (-a), x'.step b))]

/-- The squared indices times the valuation drops of a positive-width discretization form a summable series. -/
theorem summable_sq_mul_discrete_step_drop (x : ValuedFiltration L) {δ} (hδ : 0 < δ) :
    Summable fun i : ℤ ↦
      (i : ℝ) ^ 2 * (val (x.step (i * δ)) - val (x.step ((i + 1 : ℤ) * δ))) := by
  let C : ℤ → Set ℝ := fun i ↦ (fun a ↦ ⌊a / δ⌋) ⁻¹' {i}
  have profile_measurable := fun i ↦
    Int.measurable_floor.comp (measurable_id.div_const δ) (measurableSet_singleton i)
  have cell : ∀ i : ℤ,
      val (x.step (i * δ)) - val (x.step ((i + 1 : ℤ) * δ)) = x.slopeMeasure.real (C i) := fun i ↦ by
    rw [← slope_measure_real_Ici, ← slope_measure_real_Ici,
      ← measureReal_sdiff (Ici_subset_Ici.2 (by push_cast; linarith)) measurableSet_Ici]
    congr 1
    ext a
    simp [C, Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
  have F :=
    (((memLp_id_slope_measure x).integrable_sq.div_const (δ ^ 2)).const_mul 2).add (integrable_const (2 : ℝ))
  refine .of_nonneg_of_le (fun i ↦ mul_nonneg (sq_nonneg _) (cell i ▸ measureReal_nonneg))
    (fun i ↦ ?_) (hasSum_integral_iUnion profile_measurable (pairwise_disjoint_fiber _) F.integrableOn).summable
  rw [cell, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrable_const _).integrableOn F.integrableOn (profile_measurable i) fun a ha ↦ ?_
  obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 ha
  rw [Pi.add_apply, ← div_pow]
  nlinarith [sq_nonneg (2 * (a / δ) - i), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)]
end ValuedFiltration

end Shukta
end
noncomputable section
namespace Shukta.FiltrationDistanceBounds
open MetricCone ContinuousValuedLattice ValuedFiltration
variable {L L' : Type*} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L']

/-- A pointwise relative rank comparison gives an integrated directed tail bound with an error determined by the support radius. -/
private theorem integral_rel_tail_le_add_error {x y : ValuedFiltration L} {x' y' : ValuedFiltration L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.HasPrimeSupportInClosedInterval R)
    (hy : y.HasPrimeSupportInClosedInterval R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, local_scalar_map_eq_valuation_shift x y r ≤ (∫ r in Ioi 0, local_scalar_map_eq_valuation_shift x' y' r) + 4 * R ^ 2 * δ := by
  have hi : Integrable ((Ioc 0 (2 * R)).indicator fun _ : ℝ ↦ 2 * R * δ) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine (setIntegral_mono_on (integrableOn_shift_loss_pos x y) ((integrableOn_shift_loss_pos x' y').add hi.integrableOn)
    measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_).trans_eq ?_
  · simp only [Pi.add_apply]
    have out : ∀ a, R < a ∨ a - r ≤ -R → rel (x.step a) (y.step (a - r)) = 0 := fun a ha ↦ rel_eq_zero_of_le <| by
      rcases ha with ha | ha
      · rw [hx.high a ha]; exact bot_le
      · rw [hy.low _ ha]; exact le_top
    rcases le_or_gt r (2 * R) with hr' | hr'
    · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
      have hi : Integrable ((Ioc (-R) R).indicator fun _ : ℝ ↦ δ) :=
        (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
      refine (integral_mono_of_nonneg (.of_forall fun a ↦ rel_nonneg _ _)
        ((integrable_rel_shifted_steps x' y' r hr.le).add hi) (.of_forall fun a ↦ ?_)).trans_eq ?_
      · simp only [Pi.add_apply]
        by_cases ha : a ∈ Ioc (-R) R
        · rw [indicator_of_mem ha]
          exact h a (a - r)
        · rw [indicator_of_notMem ha, add_zero, out a (by rw [mem_Ioc, not_and_or, not_lt, not_le] at ha; exact ha.symm.imp_right fun _ ↦ by linarith)]
          exact rel_nonneg _ _
      rw [integral_add' (integrable_rel_shifted_steps x' y' r hr.le) hi, integral_indicator_const _ measurableSet_Ioc,
        Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      unfold local_scalar_map_eq_valuation_shift
      ring
    · rw [indicator_of_notMem fun h' ↦ h'.2.not_gt hr', add_zero, show local_scalar_map_eq_valuation_shift x y r = 0 from
        integral_eq_zero_of_ae (.of_forall fun a ↦ out a ((le_or_gt a R).symm.imp_right fun _ ↦ by linarith))]
      exact shift_loss_nonneg _ _ _
  rw [integral_add' (integrableOn_shift_loss_pos x' y') hi.integrableOn, integral_indicator_const _ measurableSet_Ioc,
    measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
  ring

theorem rel_le_interval_restrict_rel_add_val (O S T : L) : rel S T ≤ rel (intervalProjection O ⊤ S) (intervalProjection O ⊤ T) + val O := by
  have e : rel (intervalProjection O ⊤ S) (intervalProjection O ⊤ T) = val (S ⊓ ⊤ ⊔ O) - val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) := by
    rw [rel, NormalizedCompleteValuedLattice.val_Icc_eq_sub_val_lower, NormalizedCompleteValuedLattice.val_Icc_eq_sub_val_lower, sub_sub_sub_cancel_right]; rfl
  have k := rel_eq_val_sup_sub (S ⊔ O) (T ⊔ O)
  rw [rel] at k
  rw [e, inf_top_eq, inf_top_eq, rel_eq_val_sup_sub S T]
  linarith [val_sup_add_val_inf T O, NormalizedCompleteValuedLattice.val_nonneg_of_normalized (T ⊓ O),
    ContinuousValuedLattice.val_le_val_of_le (sup_le_sup le_sup_left le_sup_left : S ⊔ T ≤ S ⊔ O ⊔ (T ⊔ O))]

/-- Restricting both filtrations above a subspace of sufficiently small value decreases their distance by at most the prescribed error. -/
theorem dist_le_interval_restrict_dist_add (x y : ValuedFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (transportData O ⊤ x) (transportData O ⊤ y) + ε := by
  obtain ⟨n, hxn, hyn⟩ : ∃ n : ℕ, dist x (x.truncateRange n) < ε / 8 ∧ dist y (y.truncateRange n) < ε / 8 :=
    (((tendsto_dist_truncate_nat x).eventually (gt_mem_nhds (by positivity))).and
      ((tendsto_dist_truncate_nat y).eventually (gt_mem_nhds (by positivity)))).exists
  set R : ℝ := ((n : ℝ≥0) : ℝ)
  have hR : 0 ≤ R := NNReal.coe_nonneg _
  set η : ℝ := ε / (16 * (R + 1)) with hη
  refine ⟨η ^ 2, by positivity, fun O hO ↦ ?_⟩
  set u := x.truncateRange n
  set v := y.truncateRange n
  set T := transportData O ⊤
  have key : dist u v ^ 2 ≤ dist (T u) (T v) ^ 2 + 16 * R ^ 2 * val O := by
    rw [show dist u v ^ 2 = _ from FiltrationMeasureTheory.filtration_distance_sq_eq_shift_integral u v,
      show dist (T u) (T v) ^ 2 = _ from FiltrationMeasureTheory.filtration_distance_sq_eq_shift_integral (T u) (T v)]
    linarith [integral_rel_tail_le_add_error (x' := T u) (y' := T v) hR (bounded_support_truncate_range x n) (bounded_support_truncate_range y n)
      fun a b ↦ rel_le_interval_restrict_rel_add_val O _ _, integral_rel_tail_le_add_error (x' := T v) (y' := T u) hR
      (bounded_support_truncate_range y n) (bounded_support_truncate_range x n) fun a b ↦ rel_le_interval_restrict_rel_add_val O _ _]
  have hRadiusMulErrorLe : R * η ≤ ε / 16 := by
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have small : 16 * R ^ 2 * val O ≤ (ε / 4) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hRadiusMulErrorLe 2, mul_le_mul_of_nonneg_left hO (sq_nonneg R)]
  have hc : dist u v ≤ dist (T u) (T v) + ε / 4 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    nlinarith [mul_nonneg (dist_nonneg (x := T u) (y := T v)) hε.le]
  have lx : dist (T x) (T u) ≤ dist x u := by
    simpa using (lipschitzWith_interval_transport O ⊤).dist_le_mul x u
  have ly : dist (T y) (T v) ≤ dist y v := by
    simpa using (lipschitzWith_interval_transport O ⊤).dist_le_mul y v
  linarith [dist_triangle4 x u v y, dist_comm y v, dist_triangle4 (T u) (T x) (T y) (T v), dist_comm (T u) (T x)]

open CompleteCAT0Space
/-- A homogeneous nonexpansive map has squared convolution error bounded by the loss in squared distance between the inputs. -/
theorem dist_sq_map_box_le_dist_sq_loss {X Y} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] [MetricSpace Y] [MetricCone Y]
    [CompleteCAT0Space Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    x y : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hx : dist (f (mid x y)) (f x) ≤ dist x y / 2 := (hf _ _).trans (by
    rw [dist_comm, mid, dist_left_geodesic_interpolate x y h2]; linarith)
  have hy : dist (f (mid x y)) (f y) ≤ dist x y / 2 := (hf _ _).trans (by
    rw [mid, dist_geodesic_interpolate_right x y h2]; linarith)
  have cn := dist_sq_cat0_midpoint_le (f x) (f y) (f (mid x y))
  have e : f (x ⊞₂ y) = (2 : ℝ≥0) • f (mid x y) := hs 2 _
  rw [e, show f x ⊞₂ f y = (2 : ℝ≥0) • mid (f x) (f y) from rfl, dist_smul_eq_mul_dist]
  push_cast
  nlinarith [pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2]

end Shukta.FiltrationDistanceBounds
end
end
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}

open RankedSubspaceSystem in
/-- A family of subspace order maps that preserves joins, matrix images, and bottom and contracts rank differences on nested subspaces. -/
structure RankContractingSubspaceMap (M N : RankedSubspaceSystem.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  subspace_hom_app_sup : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  app_map_eq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  nonexpansive : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → subspaceRank (app ι A) - subspaceRank (app ι B) ≤ subspaceRank A - subspaceRank B
  subspace_hom_app_bot : ∀ ι [Fintype ι], app ι ⊥ = ⊥
private theorem RankContractingSubspaceMap.rank_preserving_hom_app_iSup (π : RankContractingSubspaceMap M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact Finset.induction_on Finset.univ (by simp [π.subspace_hom_app_bot]) fun _ _ _ ih ↦ by simp [π.subspace_hom_app_sup, ih]
open DivisorFiltrationData SubspaceSystem in
/-- Containment of mapped input steps induces containment of the mapped generated transition spaces. -/
private theorem RankContractingSubspaceMap.app_generated_transition_le (π : RankContractingSubspaceMap M N) {k : ℕ} {D : DivisorFiltrationData M k} {D' : DivisorFiltrationData N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) e e' :
    π.app _ (D.divisorGeneratedFamily e e') ≤ D'.divisorGeneratedFamily e e' := by
  unfold divisorGeneratedFamily
  rw [show D'.divisorVanishingPolynomial = D.divisorVanishingPolynomial by simp only [divisorVanishingPolynomial, hg, hR],
    show D'.totalWindowRadius = D.totalWindowRadius by simp only [totalWindowRadius, hR]]
  refine (Sub.subspace_map_le_iff_le_pullback.1 ((π.app_map_eq _ _).symm.trans_le ((π.app _).mono (Sub.matrix_map_comap_le _ _)))).trans (Sub.subspace_pullback_mono _ ?_)
  unfold monomialGeneratedLevel
  rw [π.rank_preserving_hom_app_iSup]
  refine iSup_mono fun i ↦ (π.app_map_eq _ _).trans_le (Sub.subspace_map_mono _ ?_)
  unfold divisorConstrainedLevel
  refine le_iInf fun v ↦ ((π.app _).mono (iInf_le _ v)).trans ?_
  rw [π.app_map_eq, hg, hR]
  unfold coordinateProduct
  exact Sub.subspace_map_mono _ (le_iInf fun j ↦ ((π.app _).mono (iInf_le _ j)).trans ((Sub.subspace_map_le_iff_le_pullback.1 ((π.app_map_eq _ _).symm.trans_le ((π.app _).mono (Sub.matrix_map_comap_le _ _)))).trans (Sub.subspace_pullback_mono _ (hz v _))))
open DivisorFiltrationData GeneratedPolynomialSpaces in
/-- A rank-contracting subspace map that bounds the input steps also bounds the corresponding generated fiber steps. -/
theorem RankContractingSubspaceMap.app_generated_fiber_step_le [Infinite K] (π : RankContractingSubspaceMap M N) {k : ℕ} (D : DivisorFiltrationData M k) (D' : DivisorFiltrationData N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p} (hp : p ≠ 0) a :
    π.app Unit ((D.divisorFiltration.evaluationFiber p).step a) ≤ (D'.divisorFiltration.evaluationFiber p).step a := by
  obtain ⟨R, h, h'⟩ := exists_common_integral_cutoffs D D'
  have hi : (withIntegralCutoffs D' R h').signedRelRank a = (withIntegralCutoffs D R h).signedRelRank a := rfl
  rw [← generated_step_with_cutoffs D R h, ← generated_step_with_cutoffs D' R h', generated_fiber_step_eq, generated_fiber_step_eq,
    divisor_generated_eval_eq_diagonal _ _ hp, divisor_generated_eval_eq_diagonal _ _ hp, hi, π.app_map_eq]
  exact SubspaceSystem.Sub.subspace_map_mono _ (π.app_generated_transition_le (D := withIntegralCutoffs D R h) (D' := withIntegralCutoffs D' R h') hg rfl hz _ _)

private theorem coordinate_product_const_eq_pow_explicit ι [Fintype ι] (A : M.Sub Unit) : (coordinateProduct fun _ : ι ↦ A) = A.pow ι :=
  SubspaceSystem.Sub.ext fun x ↦ (mem_coordinate_product_iff _ x).trans SubspaceSystem.Sub.mem_subspace_coordinate_power.symm

abbrev subquotientSystem (A B : M.Sub Unit) (h : B ≤ A) := M.toCompleteRelativeRankSystem.subquotientSystem A B h (RankedSubspaceSystem.relative_rank_ne_top _ _)
/-- The lifted interval subspace is characterized by intersecting with the upper bound and adjoining the lower bound. -/
private theorem mem_interval_lift_iff {A B : M.Sub Unit} (h : B ≤ A) {ι} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ SubspaceSystem.quotientLiftSubmodule A B (RankedSubspaceSystem.unitSubquotientProjection h ι S).1 ↔
      (fun i ↦ x (i, ())) ∈ ((S ⊓ coordinateProduct fun _ ↦ A) ⊔ coordinateProduct fun _ ↦ B).1 := by
  rw [coordinate_product_const_eq_pow_explicit, coordinate_product_const_eq_pow_explicit]
  exact (congrArg (x ∈ ·.1) (RankedSubquotientCalculus.lift_unit_subquotient_eq_clamp h S)).to_iff.trans RankedSubquotientCalculus.mem_insert_unit_coordinate_iff
/-- There is a family of interval order maps with membership given by intersection with the upper bound followed by adjoining the lower bound. -/
theorem exists_interval_subspace_order_map (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (subquotientSystem A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ SubspaceSystem.quotientLiftSubmodule A B (r ι S).1 ↔
      (fun i ↦ x (i, ())) ∈ ((S ⊓ coordinateProduct fun _ ↦ A) ⊔ coordinateProduct fun _ ↦ B).1 :=
  ⟨fun ι _ ↦ RankedSubspaceSystem.unitSubquotientProjection h ι, fun _ _ ↦ mem_interval_lift_iff h⟩
def transportData (A B : M.Sub Unit) (h : B ≤ A) ι [Fintype ι] :=
  (exists_interval_subspace_order_map A B h).choose ι
theorem interval_order_map_eq_system_map (A B : M.Sub Unit) (h : B ≤ A) ι [Fintype ι] : transportData A B h ι = RankedSubspaceSystem.unitSubquotientProjection h ι :=
  OrderHom.ext _ _ <| funext fun S ↦ CompleteRelativeRankSystem.injective_ranked_lift <| SubspaceSystem.Sub.ext fun x ↦
    ((exists_interval_subspace_order_map A B h).choose_spec ι S x).trans (mem_interval_lift_iff h S x).symm
open RankedSubspaceSystem in
theorem rank_interval_order_map_eq (A B : M.Sub Unit) (h : B ≤ A) {ι} [Fintype ι] (S : M.Sub ι) : subspaceRank (transportData A B h ι S) =
    subspaceRank (M := M) (S ⊓ coordinateProduct fun _ ↦ A) - subspaceRank (M := M) (S ⊓ coordinateProduct fun _ ↦ B) := by
  rw [interval_order_map_eq_system_map, coordinate_product_const_eq_pow_explicit, coordinate_product_const_eq_pow_explicit]
  exact rank_unit_subquotient_projection h S
theorem interval_subspace_order_map_surjective (A B : M.Sub Unit) (h : B ≤ A) ι [Fintype ι] :
    Function.Surjective (transportData A B h ι) :=
  interval_order_map_eq_system_map A B h ι ▸ RankedSubspaceSystem.surjective_unit_subquotient_projection h
theorem interval_steps_form_filtration (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : IsValuedFiltration fun a ↦ transportData A B h Unit (x.step a) := by
  rw [interval_order_map_eq_system_map]
  exact (RankedSubspaceSystem.projectFiltrationToSubquotient h x).is_valued_filtration_step
/-- Restricts the steps of a filtration to the ranked interval between two nested subspaces. -/
def restrictFiltrationToInterval (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (subquotientSystem A B h).F := (interval_steps_form_filtration A B h x).actOnFiltration2
theorem interval_filtration_eq_system_restrict (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : restrictFiltrationToInterval A B h x = RankedSubspaceSystem.projectFiltrationToSubquotient h x :=
  ValuedFiltration.ext (funext fun a ↦ by rw [restrictFiltrationToInterval, IsValuedFiltration.filtration_action_step2, interval_order_map_eq_system_map]; rfl)
open ValuedFiltration in
/-- The mean of the restricted filtration is the difference of the pairings with the constant upper and lower bounds. -/
theorem interval_filtration_mean_eq_pairing_sub (A B : M.Sub Unit) (h : B ≤ A) x :
    (restrictFiltrationToInterval A B h x).slopeMoment = conePairing (unitStep A) x - conePairing (unitStep B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [interval_filtration_eq_system_restrict]
  exact (congrArg slopeMoment (RankedSubquotientCalculus.project_filtration_eq_interval_transport x)).trans
    ((slope_moment_map_valuation_preserving _ _ _ _).trans (slope_moment_interval_transport B A x))
open RankedSubquotientCalculus in
private theorem dist_interval_eq_dist_restricted_steps (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (restrictFiltrationToInterval A B h.out x) (restrictFiltrationToInterval A B h.out y) = dist (ValuedFiltration.transportData B A x) (ValuedFiltration.transportData B A y) := by
  rw [interval_filtration_eq_system_restrict, interval_filtration_eq_system_restrict]
  exact (congrArg₂ dist (project_filtration_eq_interval_transport x) (project_filtration_eq_interval_transport y)).trans
    (ValuedFiltration.dist_map_eq_of_preserves_inf _ _ _ (unitSubquotientOrderIso h.out).map_inf _ _)
theorem dist_interval_filtration_le (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (restrictFiltrationToInterval A B h x) (restrictFiltrationToInterval A B h y) ≤ dist x y := by
  rw [interval_filtration_eq_system_restrict, interval_filtration_eq_system_restrict]
  exact ((RankedSubspaceSystem.lipschitz_project_filtration h).dist_le_mul x y).trans_eq (by simp)
open SubspaceSystem RankedSubspaceSystem in
/-- The quotient interval order maps assemble into a rank-contracting subspace map. -/
theorem exists_rank_map_to_quotient (B : M.Sub Unit) :
    ∃ π : RankContractingSubspaceMap M (subquotientSystem ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = transportData ⊤ B le_top ι := by
  have top : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), S ≤ Sub.pow ι ⊤ := fun _ ↦ le_top.trans_eq Sub.subspace_coordinate_power_top.symm
  refine ⟨⟨fun ι _ ↦ unitSubquotientProjection le_top ι, fun S T ↦ unit_projection_sup_of_le_upper _ (top T), fun t S ↦ unit_projection_matrix_map_of_le_upper _ t (top S),
    fun {ι} _ _ _ hST ↦ ?_, fun ι _ ↦ unit_subquotient_projection_bot _ ι⟩, fun ι _ ↦ (interval_order_map_eq_system_map ..).symm⟩
  simp only [← interval_order_map_eq_system_map, rank_interval_order_map_eq, coordinate_product_const_eq_pow_explicit, Sub.subspace_coordinate_power_top, inf_top_eq]
  linarith [subspace_rank_mono (inf_le_inf_right (Sub.pow ι B) hST)]
open RankedSubquotientCalculus RankedSubspaceSystem SubspaceSystem in
/-- For an interval with bottom lower bound, a rank-contracting map into the original system is given by the stated intersections. -/
theorem exists_subspace_inclusion_rank_map (A : M.Sub Unit) : ∃ π : RankContractingSubspaceMap (subquotientSystem A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (transportData A ⊥ bot_le ι S) = S ⊓ coordinateProduct fun _ ↦ A := by
  have rank_unit_subquotient_eq_lift_sub : ∀ {ι : Type} [Fintype ι] (T : (subquotientSystem A ⊥ bot_le).Sub ι),
      subspaceRank (strictThresholdStep (h := bot_le) T) = subspaceRank T := fun T ↦ by
    conv_rhs => rw [← unit_projection_lift_eq T]
    refine Eq.symm ((rank_unit_subquotient_projection _ _).trans ?_)
    rw [Sub.subspace_coordinate_power_bot, inf_bot_eq, subspace_rank_bot, sub_zero, inf_eq_left.2 (lifted_subspace_le_upper T)]
  refine ⟨⟨fun ι _ ↦ ⟨strictThresholdStep (h := bot_le), fun _ _ ↦ lifted_subspace_le_iff.2⟩,
    fun S T ↦ lifted_subspace_sup S T, fun t S ↦ ?_, fun _ ↦ ?_, fun ι _ ↦ ?_⟩, fun ι _ S ↦ ?_⟩
  · exact (lift_map_eq_map_sup_bot t S).trans (by rw [Sub.subspace_coordinate_power_bot, sup_bot_eq]; rfl)
  · exact (congrArg₂ (· - ·) (rank_unit_subquotient_eq_lift_sub _) (rank_unit_subquotient_eq_lift_sub _)).le
  · have e := lift_unit_projection_eq_clamp (h := (bot_le : (⊥ : M.Sub Unit) ≤ A)) (⊥ : M.Sub ι)
    rwa [unit_subquotient_projection_bot, bot_inf_eq, Sub.subspace_coordinate_power_bot, sup_bot_eq] at e
  · rw [interval_order_map_eq_system_map]
    exact (lift_unit_projection_eq_clamp _).trans (by rw [Sub.subspace_coordinate_power_bot, sup_bot_eq, coordinate_product_const_eq_pow_explicit])
/-- Quotienting by a subspace of sufficiently small rank decreases filtration distances by at most the prescribed error. -/
theorem dist_le_quotient_dist_add_of_small_rank (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, RankedSubspaceSystem.subspaceRank O ≤ δ →
    dist x y ≤ dist (restrictFiltrationToInterval ⊤ O le_top x) (restrictFiltrationToInterval ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := FiltrationDistanceBounds.dist_le_interval_restrict_dist_add x y hε
  refine ⟨δ, hδ, fun O hO ↦ ?_⟩
  have : Fact (O ≤ ⊤) := ⟨le_top⟩
  rw [dist_interval_eq_dist_restricted_steps]
  exact h O ((RankedSubspaceSystem.lattice_val_eq_subspace_rank O).trans_le hO)
theorem restrict_filtration_to_interval_smul (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : restrictFiltrationToInterval A B h (c • x) = c • restrictFiltrationToInterval A B h x :=
  ValuedFiltration.ext <| funext fun a ↦ by
    simp only [restrictFiltrationToInterval, IsValuedFiltration.filtration_action_step2, ValuedFiltration.smul_eq_act_on_filtration, ValuedFiltration.step_scale_filtration]
    split_ifs
    · simp only [ValuedFiltration.step_const_cut]
      split_ifs <;> simp only [interval_order_map_eq_system_map] <;>
        first | exact RankedSubspaceSystem.unit_subquotient_projection_top h Unit | exact RankedSubspaceSystem.unit_subquotient_projection_bot h Unit
    · rfl
/-- Quotienting by a subspace of sufficiently small rank makes the convolution error smaller than any prescribed positive tolerance. -/
theorem dist_quotient_box_le_of_small_rank (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, RankedSubspaceSystem.subspaceRank O ≤ δ →
    dist (restrictFiltrationToInterval ⊤ O le_top (x ⊞₂ y)) (restrictFiltrationToInterval ⊤ O le_top x ⊞₂ restrictFiltrationToInterval ⊤ O le_top y) ≤ ε := by
  have hd : 0 < 2 * dist x y + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := dist_le_quotient_dist_add_of_small_rank x y (div_pos (pow_pos hε 2) hd)
  refine ⟨δ, hδ, fun O hO ↦ (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  nlinarith [FiltrationDistanceBounds.dist_sq_map_box_le_dist_sq_loss (dist_interval_filtration_le ⊤ O le_top) (restrict_filtration_to_interval_smul ⊤ O le_top) x y,
    dist_interval_filtration_le ⊤ O le_top x y, div_mul_cancel₀ (ε ^ 2) hd.ne', mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 (h O hO) : _ ≤ ε ^ 2 / _)
    (add_nonneg dist_nonneg dist_nonneg : 0 ≤ dist x y + dist (restrictFiltrationToInterval ⊤ O le_top x) (restrictFiltrationToInterval ⊤ O le_top y)),
    div_pos (pow_pos hε 2) hd]

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubspaceSystem.IsGeneratedSubspace 𝒰 ι S → SubspaceSystem.IsGeneratedSubspace 𝒰' κ T →
    RankedSubspaceSystem.subspaceRank (M := M) (S.subspaceTensorBox T) = RankedSubspaceSystem.subspaceRank S * RankedSubspaceSystem.subspaceRank T
def IsUltrafilterTight {I : Type} (𝒰 : Ultrafilter I) {M : I → RankedSubspaceSystem.{0} K} (x : ∀ i, (M i).F) :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncateRange A) ≤ ε
def IsFiltrationUltralimit {I} {𝒰 : Ultrafilter I} {M : I → RankedSubspaceSystem.{0} K} {N : RankedSubspaceSystem.{0} K} (U : RankedSubspaceSystem.LatticeUltralimit 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) :=
  ∀ A : ℝ → (SubspaceSystem.indexedSubspaceProduct fun i ↦ (M i).toSubspaceSystem).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k ↦ w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end PolynomialFiltrations
namespace ValuedFiltration
open ContinuousValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- The rank of a filtration step is controlled by a shifted comparison step and the squared distance divided by the squared shift. -/
theorem step_rank_le_shift_add_dist_sq (x y : ValuedFiltration L) a {r} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h := (le_div_iff₀' (by positivity)).2 (shift_sq_mul_rel_le_dist_sq x y a hr)
  have := val_le_val_of_le (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  unfold rel at h
  linarith

private theorem eventually_dist_sq_div_lt {α X} [PseudoMetricSpace X] {l : Filter α}
    {x : α → X} {x₀} (hx : Tendsto x l (𝓝 x₀)) r ε (hε : 0 < ε) :
    ∀ᶠ n in l, dist (x n) x₀ ^ 2 / r ^ 2 < ε :=
  (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _).eventually_lt_const (by simpa)

/-- Pointwise inequalities between step ranks persist in the limits of two convergent filtration families. -/
theorem step_rank_le_of_tendsto {L'} [NormalizedCompleteValuedLattice L'] {α} {l : Filter α} [l.NeBot]
    {x : α → ValuedFiltration L} {y : α → ValuedFiltration L'} {x₀ y₀} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) a :
    val (x₀.step a) ≤ val (y₀.step a) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨b, hb, hbv⟩ := exists_left_step_val_approx y₀ a (ε := ε / 3) (by positivity)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith, by ring⟩
  obtain ⟨n, hn1, hn2⟩ := ((eventually_dist_sq_div_lt hx r (ε / 3) (by positivity)).and
    (eventually_dist_sq_div_lt hy r (ε / 3) (by positivity))).exists
  have e1 := step_rank_le_shift_add_dist_sq x₀ (x n) a hr
  rw [dist_comm] at e1
  linarith [h n (a - r), step_rank_le_shift_add_dist_sq (y n) y₀ (a - r) hr]

private local instance step_rank_limit_upper_bound (x : ValuedFiltration L) : IsFiniteMeasure (jointSlopeMeasure x x) :=
  (exists_filtration_pair_measure x x).choose_spec.1

private local instance step_rank_limit_lower_bound (x : ValuedFiltration L) : IsFiniteMeasure x.slopeMeasure := by
  unfold slopeMeasure
  infer_instance

/-- Two limiting filtrations have equal laws if their approximating step ranks agree at every level. -/
theorem law_eq_of_tendsto_step_rank_eq {L'} [NormalizedCompleteValuedLattice L'] {α} {l : Filter α} [l.NeBot]
    {x : α → ValuedFiltration L}
    {y : α → ValuedFiltration L'} {x₀} {y₀} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.slopeMeasure = y₀.slopeMeasure :=
  slope_measure_eq_of_real_Ici x₀ fun a ↦ (slope_measure_real_Ici _ _).trans <| le_antisymm (step_rank_le_of_tendsto hy hx (fun n b ↦ (h n b).ge) a) (step_rank_le_of_tendsto hx hy (fun n b ↦ (h n b).le) a)

theorem filtration_smul_mono (t : ℝ≥0) {x y : ValuedFiltration L} (h : x ≤ y) : t • x ≤ t • y := by
  intro a
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simpa only [smul_filtration_step ht] using h _

theorem filtration_truncate_mono A {x y : ValuedFiltration L} (h : x ≤ y) : x.truncateRange A ≤ y.truncateRange A := by
  intro a
  rw [step_truncate_range, step_truncate_range]
  split_ifs <;> simp [h a]

theorem smul_shift_filtration {t : ℝ≥0} (ht : t ≠ 0) (x : ValuedFiltration L) c :
    t • x.translateLevels c = (t • x).translateLevels (t * c) := by
  exact ValuedFiltration.ext (funext fun a ↦ by simp [smul_filtration_step ht, sub_div, ht])

/-- Simultaneous convergence of filtrations and shift parameters implies convergence of their shifted filtrations. -/
theorem tendsto_filtration_shift {α} {l : Filter α} {x : α → ValuedFiltration L} {c : α → ℝ} {x₀}
    {c₀}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n ↦ (x n).translateLevels (c n)) l (𝓝 (x₀.translateLevels c₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (dist_triangle _ (x₀.translateLevels (c n)) _).trans
    (add_le_add (dist_translate_translate_eq (x n) x₀ (c n)).le (FiltrationUltralimitTheory.dist_translate_le_abs_sub_mul x₀ (c n) c₀))) ?_
  simpa [Real.dist_eq] using hx.add ((tendsto_iff_dist_tendsto_zero.1 hc).mul_const (√(totalValuation L)))

end ValuedFiltration
namespace PolynomialFiltrations
namespace DivisorProducts
variable {A : Type} [CommRing A] {μ ι κ : Type}
open HomogeneousPolynomialMatrices

def invariantPart (A : Type) [CommRing A] e e' n : Matrix (Fin n) (Fin e × Fin e') A := fun r q ↦
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem mul_coeff_conv_entry {e e' n} (t : Matrix μ (Fin n) A) m (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * invariantPart A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩] <;> simp_all [invariantPart, Fin.ext_iff]

open Finset in
/-- Applying coefficient convolution to the tensor of two polynomial coefficient columns gives the coefficients of their product. -/
theorem coeff_conv_kronecker_entry {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r :
    Fin n) i
    j {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (invariantPart A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← sum_monomials_eq_of_degree_lt hf,
    ← sum_monomials_eq_of_degree_lt hf']
  rw [sum_mul_sum, finsetSum_coeff, Matrix.mul_apply,
      Fintype.sum_prod_type]; simp only [finsetSum_coeff]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow]
  simp only [invariantPart, Matrix.kroneckerMap_apply, ht, ht']; split_ifs <;> ring_nf

/-- Coefficient convolution intertwines the two polynomial multiplication matrices with multiplication by their product. -/
theorem coeff_conv_mul_poly_matrices {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree
    + d' < e')
    (n : ℕ) : invariantPart A e e' n * polynomialMulMatrix q (d + 1) e ⊗ₖ polynomialMulMatrix q' (d' + 1) e' =
      polynomialMulMatrix (q * q') (d + d' + 1) n * invariantPart A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  have deg {p : A[X]} {c e : ℕ} (k : Fin (c + 1)) (h : p.natDegree + c < e) :
      (p * X ^ (k : ℕ)).degree < (e : WithBot ℕ) :=
    (degree_mul_lt_add_of_nat_degree_le le_rfl (degree_X_pow_fin_lt k)).trans_le
      (by exact_mod_cast (show c + 1 + p.natDegree ≤ e by omega))
  rw [mul_coeff_conv_entry _ _ _ _ (by omega),
    coeff_conv_kronecker_entry _ _ _ _ _ (deg i hq) (deg j hq') (fun _ ↦ rfl) (fun _ ↦ rfl)]
  simp only [polynomialMulMatrix, pow_add]; ring_nf

/-- The polynomial coefficient convolution matrix intertwines the tensor of two symmetric power actions with the action in their combined degree. -/
theorem coeff_conv_mul_symm_power (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    invariantPart A (d + 1) (d' + 1) (d + d' + 1) * homogeneousSubstitutionMatrix g (d + 1) ⊗ₖ homogeneousSubstitutionMatrix g (d' + 1) =
      homogeneousSubstitutionMatrix g (d + d' + 1) * invariantPart A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [mul_coeff_conv_entry _ _ _ _ (by omega), coeff_conv_kronecker_entry _ _ _ _ _
      (degree_row_polynomial_basis_lt g i)
    (degree_row_polynomial_basis_lt g j) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  simp only [homogeneousSubstitutionMatrix]
  rw [show d + d' + 1 - 1 - (i + j : ℕ) = (d + 1 - 1 - i) + (d' + 1 - 1 - j) by omega]
  congr 1; ring_nf

/-- Evaluation after coefficient convolution agrees with the product of the two separate evaluations. -/
theorem eval_mul_coeff_conv (p : A × A) (d d' : ℕ) :
    homogeneousEvaluationMatrix p (d + d' + 1) * invariantPart A (d + 1) (d' + 1) (d + d' + 1) =
      reindexMatrix A (fun _ : Unit ↦ ((), ())) * homogeneousEvaluationMatrix p (d + 1) ⊗ₖ homogeneousEvaluationMatrix p (d' + 1) := by
  ext r ⟨i, j⟩
  rw [mul_coeff_conv_entry _ _ _ _ (by omega)]; simp [Matrix.mul_apply, reindexMatrix, homogeneousEvaluationMatrix,
      Matrix.kroneckerMap_apply]
  rw [show d + d' - (i + j : ℕ) = (d - i) + (d' - j) by omega]; ring_nf

end DivisorProducts
namespace DivisorProducts
open SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {𝒰 𝒰' : Set (M.Sub Unit)}

theorem mem_subspaceTensorBox_iff {S : M.Sub ι} {T : M.Sub κ} {x} :
    x ∈ (S.subspaceTensorBox T).1 ↔ (∀ k, (fun i ↦ x (i, k)) ∈ S.1) ∧ ∀ i, (fun k ↦ x (i, k)) ∈ T.1 := by
  rw [subspaceTensorBox, coe_subspace_inf, Submodule.mem_inf, mem_indexed_subspace_product]
  refine and_congr Iff.rfl (mem_subspace_pullback.trans (mem_indexed_subspace_product.trans (forall_congr' fun i ↦ ?_)))
  refine iff_of_eq (congrArg (· ∈ T.1) (funext fun k ↦ ?_))
  show ∑ q : ι × κ, _ • x q = x (i, k)
  rw [Finset.sum_eq_single (i, k) (fun q _ hq ↦ by aesop (add simp Prod.ext_iff)) (by simp)]
  simp

theorem tensor_subspace_mono {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.subspaceTensorBox T ≤ S'.subspaceTensorBox T' :=
  fun _ hx ↦ mem_subspaceTensorBox_iff.2 ⟨fun k ↦ h ((mem_subspaceTensorBox_iff.1 hx).1 k), fun i ↦ h' ((mem_subspaceTensorBox_iff.1 hx).2 i)⟩

theorem inf_tensor_subspace (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').subspaceTensorBox T = S.subspaceTensorBox T ⊓ S'.subspaceTensorBox T := by
  ext x
  simp [mem_subspaceTensorBox_iff, forall_and]
  tauto

theorem tensor_subspace_swap (S : M.Sub ι) (T : M.Sub κ) : T.subspaceTensorBox S = (S.subspaceTensorBox T).pullbackTensorValuation (reindexMatrix K (Equiv.prodComm ι κ)) := by
  ext x
  rw [mem_pullback_reindex_matrix, mem_subspaceTensorBox_iff, mem_subspaceTensorBox_iff]
  exact And.comm

theorem tensor_swap_le_comap_iff {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.subspaceTensorBox S ≤ B.pullbackTensorValuation (reindexMatrix K (Equiv.prodComm ι κ)) ↔ S.subspaceTensorBox T ≤ B := by
  rw [tensor_subspace_swap S T, RankedSubquotientCalculus.subspace_comap_equiv_le_iff]

theorem kronecker_action_column (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) k' :
    (fun i' ↦ generated_subspace_action M.W (t ⊗ₖ t') x (i', k')) = generated_subspace_action M.W t (∑ k, t' k' k • fun i ↦ x (i, k)) := by
  funext i'
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

theorem kronecker_action_row (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) i' :
    (fun k' ↦ generated_subspace_action M.W (t ⊗ₖ t') x (i', k')) = generated_subspace_action M.W t' (∑ i, t i' i • fun k ↦ x (i, k)) := by
  funext k'
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, Finset.smul_sum, mul_smul, smul_comm (t _ _)]
  exact Finset.sum_comm

/-- The image of a tensor subspace under a Kronecker product lies in the tensor of the two images. -/
theorem map_kronecker_le_tensor_map (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.subspaceTensorBox T).map (t ⊗ₖ t') ≤ (S.map t).subspaceTensorBox (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hc, hr⟩ := mem_subspaceTensorBox_iff.1 hx
  refine mem_subspaceTensorBox_iff.2 ⟨fun k' ↦ ?_, fun i' ↦ ?_⟩
  · rw [kronecker_action_column]
    exact mem_subspace_map.2 ⟨_, Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hc k), rfl⟩
  · rw [kronecker_action_row]
    exact mem_subspace_map.2 ⟨_, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hr i), rfl⟩


/-- Intersecting a tensor subspace with the kernel of a first-factor map restricts the first factor to its kernel. -/
theorem tensor_inf_ker_kronecker_one [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.subspaceTensorBox T ⊓ pullbackTensorValuation (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ pullbackTensorValuation t ⊥).subspaceTensorBox T := by
  ext x
  have hcol : ∀ k, generated_subspace_action M.W t (fun i ↦ x (i, k)) = fun i' ↦ generated_subspace_action M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k) :=
    fun k ↦ by simp [kronecker_action_column, Matrix.one_apply]
  simp only [coe_subspace_inf, Submodule.mem_inf, mem_subspaceTensorBox_iff, mem_subspace_pullback, coe_subspace_bot, Submodule.mem_bot, hcol,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

namespace HasMultiplicativeTensorRank
variable (h : Indep 𝒰 𝒰')
include h
open SubspaceSystem

theorem symm : Indep 𝒰' 𝒰 := fun S T hS hT ↦ by
  rw [tensor_subspace_swap T S, rank_reindex_subspace, h T S hT hS, mul_comm]

/-- Under multiplicative tensor rank, mapping the first factor commutes with the subspace tensor construction. -/
theorem map_kronecker_one_eq_map_tensor [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : IsGeneratedSubspace 𝒰 ι S) (hT : IsGeneratedSubspace 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.subspaceTensorBox T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).subspaceTensorBox T := by
  refine eq_of_le_of_rank_ge ((map_kronecker_le_tensor_map S T t 1).trans_eq (by simp)) ?_
  have e₁ := rank_eq_matrix_image_add_kernel (t ⊗ₖ (1 : Matrix κ κ K)) (S.subspaceTensorBox T)
  rw [tensor_inf_ker_kronecker_one, h S T hS hT, h _ T (hS.inf ((IsGeneratedSubspace.bot ι').comap t)) hT] at e₁
  rw [h _ T (hS.map t) hT]
  linear_combination e₁ - subspaceRank T * rank_eq_matrix_image_add_kernel t S

theorem map_one_kronecker_eq_tensor_map [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : IsGeneratedSubspace 𝒰 ι S) (hT : IsGeneratedSubspace 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.subspaceTensorBox T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.subspaceTensorBox (T.map t) := by
  rw [tensor_subspace_swap T S, tensor_subspace_swap (T.map t) S, RankedSubquotientCalculus.subspace_comap_equiv_eq_map_symm,
    RankedSubquotientCalculus.subspace_comap_equiv_eq_map_symm, subspace_map_map_eq_mul, ← map_kronecker_one_eq_map_tensor (symm h) hT hS t, subspace_map_map_eq_mul]
  congr 1
  classical
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.mul_apply, reindexMatrix, Matrix.one_apply, Fintype.sum_prod_type, Prod.ext_iff, ite_and, eq_comm (a := a)]

/-- For independently generated subspaces the Kronecker image equals the tensor of the two matrix images. -/
theorem map_kronecker_eq_tensor_map {S : M.Sub ι} {T : M.Sub κ} (hS : IsGeneratedSubspace 𝒰 ι S) (hT : IsGeneratedSubspace 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.subspaceTensorBox T).map (t ⊗ₖ t') = (S.map t).subspaceTensorBox (T.map t') := by
  classical
  rw [← Matrix.mul_one t, ← Matrix.one_mul t', Matrix.mul_kronecker_mul, ← subspace_map_map_eq_mul,
    map_one_kronecker_eq_tensor_map h hS hT, map_kronecker_one_eq_map_tensor h hS (hT.map t'), Matrix.mul_one, Matrix.one_mul]

theorem iSup_tensor_le_iSup {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, IsGeneratedSubspace 𝒰 ι (S j))
    (hT : IsGeneratedSubspace 𝒰' κ T) {B : M.Sub (ι × κ)} (hB : ∀ j, (S j).subspaceTensorBox T ≤ B) : subspaceTensorBox (⨆ j, S j : M.Sub ι) T ≤ B := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.induction_on Finset.univ (by rw [Finset.sup_empty, ← eq_of_le_of_rank_ge bot_le ((h ⊥ T (.bot ι) hT).trans_le (by simp [subspace_rank_bot]))]; exact bot_le) fun j s _ ih ↦ ?_
  have hs : IsGeneratedSubspace 𝒰 ι (s.sup S) := .generated_finset_sup s fun j _ ↦ hS j
  rw [Finset.sup_insert]
  refine (eq_of_le_of_rank_ge (sup_le (tensor_subspace_mono le_sup_left le_rfl) (tensor_subspace_mono le_sup_right le_rfl)) ?_).ge.trans (sup_le (hB j) ih)
  have e₁ := subspace_rank_modular ((S j).subspaceTensorBox T) ((s.sup S).subspaceTensorBox T)
  rw [← inf_tensor_subspace, h _ T (hS j) hT, h _ T hs hT, h _ T ((hS j).inf hs) hT] at e₁
  rw [h _ T ((hS j).sup hs) hT]
  linear_combination subspaceRank T * subspace_rank_modular (S j) (s.sup S) - e₁

/-- A common upper bound for all pairwise tensors bounds the tensor of the two finite joins. -/
theorem iSup_tensor_iSup_le {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, IsGeneratedSubspace 𝒰 ι (S j)) (hT : ∀ j, IsGeneratedSubspace 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).subspaceTensorBox (T j') ≤ B) : subspaceTensorBox (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have hT' : IsGeneratedSubspace 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ .generated_finset_sup _ fun j _ ↦ hT j
  exact iSup_tensor_le_iSup h hS hT' fun j ↦ tensor_swap_le_comap_iff.1 (iSup_tensor_le_iSup (symm h) hT (hS j) fun j' ↦ tensor_swap_le_comap_iff.2 (hB j j'))
end HasMultiplicativeTensorRank


variable {k : ℕ}

open SubspaceSystem in
/-- The coordinate product of generated subspaces is generated by the same family. -/
theorem is_generated_coordinate_product {J} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, IsGeneratedSubspace 𝒰 Unit (A j)) :
    IsGeneratedSubspace 𝒰 J (coordinateProduct A) := by
  rw [coordinateProduct, ← Finset.inf_univ_eq_iInf]
  exact IsGeneratedSubspace.generated_finset_inf _ fun j _ ↦ IsGeneratedSubspace.comap _ (hA j)

theorem clearing_poly_degree_add_lt (D : DivisorFiltrationData M k) n : D.divisorVanishingPolynomial.natDegree + n < n + 2 * D.totalWindowRadius + 1 := by
  have : D.divisorVanishingPolynomial.natDegree ≤ 2 * D.totalWindowRadius := by
    rw [DivisorFiltrationData.divisorVanishingPolynomial, DivisorFiltrationData.totalWindowRadius, Finset.mul_sum]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ ↦ HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le _ _ _)
  omega

/-- The saturated section space is a preimage of the generated section space under multiplication by the clearing polynomial. -/
theorem saturated_sections_eq_comap (D : DivisorFiltrationData M k) {d n m N : ℕ} (hm : m = min d (2 * D.totalWindowRadius)) (hN : N = n + 2 * D.totalWindowRadius) :
    D.divisorGeneratedFamily (d + 1) (n + 1) = (D.monomialGeneratedLevel (m + 1) (N + 1)).pullbackTensorValuation (polynomialMulMatrix D.divisorVanishingPolynomial (n + 1) (N + 1)) := by
  subst hm hN
  simp only [DivisorFiltrationData.divisorGeneratedFamily]
  rw [min_add_add_right, Nat.add_right_comm n 1]

/-- The global section space satisfies each of the prescribed local coefficient constraints. -/
private theorem sections_le_node_constraints (D : DivisorFiltrationData M k) v e :
    D.divisorConstrainedLevel e ≤ (coordinateProduct fun j : Fin e ↦ (D.z v).step (D.R v - j)).map (homogeneousSubstitutionMatrix (D.g v) e) :=
  iInf_le _ v

private theorem level_le_radius_sub_degree (D : DivisorFiltrationData M k) {a d} (h : D.signedRelRank a = d + 1) : a ≤ D.totalWindowRadius - d := by
  have : ⌈a⌉ ≤ (D.totalWindowRadius : ℤ) - d := by simp only [DivisorFiltrationData.signedRelRank] at h; omega
  exact (Int.le_ceil a).trans (by exact_mod_cast this)

private theorem inf_le_tensor_diagonal_image (S T : M.Sub Unit) : S ⊓ T ≤ (S.subspaceTensorBox T).map (reindexMatrix K fun _ : Unit ↦ ((), ())) :=
  subspace_le_iff_coe_le.2 fun u hu ↦ mem_map_reindex_matrix.2
    ⟨fun _ ↦ u (), mem_subspaceTensorBox_iff.2 ⟨fun _ ↦ (Submodule.mem_inf.1 hu).1, fun _ ↦ (Submodule.mem_inf.1 hu).2⟩, rfl⟩

/-- Compatible divisor families have multiplicative tensor rank, generated steps, common coordinates, box-summed filtrations and added radii. -/
structure DivisorProductData (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : DivisorFiltrationData M k) : Prop where
  prod : Indep 𝒰 𝒰'
  word : ∀ v a, SubspaceSystem.IsGeneratedSubspace 𝒰 Unit ((D.z v).step a)
  right_steps_generated : ∀ v a, SubspaceSystem.IsGeneratedSubspace 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace DivisorProductData
open HasMultiplicativeTensorRank
variable {D D' D'' : DivisorFiltrationData M k} (h : DivisorProductData 𝒰 𝒰' D D' D'')
include h

theorem totalWindowRadius : D''.totalWindowRadius = D.totalWindowRadius + D'.totalWindowRadius := by simp only [DivisorFiltrationData.totalWindowRadius, h.R, Finset.sum_add_distrib]

theorem divisorVanishingPolynomial : D''.divisorVanishingPolynomial = D.divisorVanishingPolynomial * D'.divisorVanishingPolynomial := by
  simp only [DivisorFiltrationData.divisorVanishingPolynomial, h.g', h.g'', h.R, mul_add, pow_add, Finset.prod_mul_distrib]

variable [Infinite K]

theorem add {p} (hp : p ≠ 0) : D''.divisorFiltration.evaluationFiber p = D.divisorFiltration.evaluationFiber p ⊞₂ D'.divisorFiltration.evaluationFiber p := by
  refine Eq.symm (ValuedFiltration.box_eq_of_step_inf_le_of_moment_le (fun a b ↦ ?_) (le_of_eq ?_))
  · rw [D.generated_fiber_step_eq, D'.generated_fiber_step_eq]
    rcases h1 : D.signedRelRank a with _ | d
    · simp [D.divisor_generated_eval_eq_diagonal 0 hp, D.divisor_generated_zero_eq_bot]
    rcases h2 : D'.signedRelRank b with _ | d'
    · simp [D'.divisor_generated_eval_eq_diagonal 0 hp, D'.divisor_generated_zero_eq_bot]
    have hc : D''.signedRelRank ((D''.totalWindowRadius : ℝ) - d - d') = d + d' + 1 := by
      simp [DivisorFiltrationData.signedRelRank]
      omega
    refine le_trans ?_ ((D''.divisorFiltration.evaluationFiber p).anti (show a + b ≤ (D''.totalWindowRadius : ℝ) - d - d' by
      rw [h.totalWindowRadius]; push_cast; linarith [level_le_radius_sub_degree D h1, level_le_radius_sub_degree D' h2]))
    rw [D''.generated_fiber_step_eq, hc]
    simp only [DivisorFiltrationData.divisor_generated_eval_eq_diagonal _ _ hp]
    refine (inf_le_tensor_diagonal_image _ _).trans ?_
    rw [← map_kronecker_eq_tensor_map h.prod (D.divisor_families_are_generated h.word _ _).1 (D'.divisor_families_are_generated h.right_steps_generated _ _).1, subspace_map_map_eq_mul, ← eval_mul_coeff_conv,
      ← subspace_map_map_eq_mul]
    refine subspace_map_mono _ ?_
    have hR := h.totalWindowRadius
    set m := min d (2 * D.totalWindowRadius) + min d' (2 * D'.totalWindowRadius) with hm
    refine le_trans ?_ (D''.divisor_generated_monotone (show m + 1 ≤ d + d' + 1 by omega) (d + d' + 1))
    rw [saturated_sections_eq_comap D rfl rfl, saturated_sections_eq_comap D' rfl rfl, saturated_sections_eq_comap D'' (d := m) (n := d + d') (m := m)
      (N := d + 2 * D.totalWindowRadius + (d' + 2 * D'.totalWindowRadius)) (by omega) (by omega)]
    rw [← subspace_map_le_iff_le_pullback, subspace_map_map_eq_mul, h.divisorVanishingPolynomial, ← coeff_conv_mul_poly_matrices (clearing_poly_degree_add_lt D d) (clearing_poly_degree_add_lt D' d'), ← subspace_map_map_eq_mul]
    refine (subspace_map_mono _ ((map_kronecker_le_tensor_map _ _ _ _).trans (tensor_subspace_mono (subspace_map_le_iff_le_pullback.2 le_rfl) (subspace_map_le_iff_le_pullback.2 le_rfl)))).trans ?_
    have hW := (D.divisor_families_are_generated h.word 0 (min d (2 * D.totalWindowRadius) + 1)).2
    have hW' := (D'.divisor_families_are_generated h.right_steps_generated 0 (min d' (2 * D'.totalWindowRadius) + 1)).2
    simp only [DivisorFiltrationData.monomialGeneratedLevel]
    rw [subspace_map_le_iff_le_pullback]
    refine iSup_tensor_iSup_le h.prod (fun _ ↦ hW.map _) (fun _ ↦ hW'.map _) fun i i' ↦ ?_
    rw [← subspace_map_le_iff_le_pullback, ← map_kronecker_eq_tensor_map h.prod hW hW', subspace_map_map_eq_mul,
      coeff_conv_mul_poly_matrices (by simp; omega) (by simp; omega), ← subspace_map_map_eq_mul, ← pow_add]
    refine (subspace_map_mono _ ?_).trans (le_iSup_of_le (⟨i + i', by omega⟩ : Fin _) le_rfl)
    refine le_iInf fun v ↦ (subspace_map_mono _ (tensor_subspace_mono (sections_le_node_constraints D v _) (h.g' ▸ sections_le_node_constraints D' v _))).trans ?_
    rw [← map_kronecker_eq_tensor_map h.prod (is_generated_coordinate_product fun j ↦ h.word v _) (is_generated_coordinate_product fun j ↦ h.right_steps_generated v _), subspace_map_map_eq_mul,
      coeff_conv_mul_symm_power, ← subspace_map_map_eq_mul, h.g'', h.z, h.R]
    refine subspace_map_mono _ (subspace_le_iff_coe_le.2 fun y hy ↦ ?_)
    obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
    refine (mem_coordinate_product_iff _ _).2 fun r ↦ ?_
    rw [show (fun _ : Unit ↦ generated_subspace_action M.W (invariantPart K _ _ _) x r) =
        ∑ q, (if (r : ℕ) = q.1 + q.2 then (1 : K) else 0) • fun _ : Unit ↦ x q from
      funext fun u ↦ by simp only [generated_subspace_action_apply, invariantPart, Finset.sum_apply, Pi.smul_apply]]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    split_ifs with hq
    · rw [one_smul, hq]
      exact subspace_le_iff_coe_le.1 ((ValuedFiltration.step_inf_le_box_step_add _ _ _ _).trans_eq (by congr 1; push_cast; ring)) (Submodule.mem_inf.2
        ⟨(mem_coordinate_product_iff _ _).1 ((mem_subspaceTensorBox_iff.1 hx).1 q.2) q.1, (mem_coordinate_product_iff _ _).1 ((mem_subspaceTensorBox_iff.1 hx).2 q.1) q.2⟩)
    · simp
  simp only [DivisorFiltrationData.generated_fiber_mean_eq_sum _ hp, h.z, ValuedFiltration.slope_moment_box_add, Finset.sum_add_distrib]
end DivisorProductData

end DivisorProducts
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : DivisorFiltrationData M k)
    (hE : ∀ v a, SubspaceSystem.IsGeneratedSubspace 𝒰 Unit ((E.z v).step a)) (hPointwiseCompatibility : ∀ v a, SubspaceSystem.IsGeneratedSubspace 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) p (hp : p ≠ 0) :
    E''.divisorFiltration.evaluationFiber p = E.divisorFiltration.evaluationFiber p ⊞₂ E'.divisorFiltration.evaluationFiber p := by
  have hs : DivisorProducts.DivisorProductData 𝒰 𝒰' E E' (GeneratedPolynomialSpaces.withIntegralCutoffs E'' (E.R + E'.R) fun v ↦ by rw [hz v]; exact (E.int v).box (E'.int v)) :=
    ⟨h, hE, hPointwiseCompatibility, hg.1, hg.2, hz, fun _ ↦ rfl⟩
  simpa [GeneratedPolynomialSpaces.generated_step_with_cutoffs] using hs.add hp
end PolynomialFiltrations
universe u

namespace RankedSubspaceSystem.LatticeUltralimit
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → RankedSubspaceSystem.{u} R}
  {N : RankedSubspaceSystem.{u} R}
  (U : LatticeUltralimit 𝒰 M N) {ι : Type} [Fintype ι]

/-- The bounded lattice homomorphism taking a family of subspaces to its ultralimit class. -/
def classLatticeHom ι [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.inducedValuation
  map_sup' := U.ultraproduct_class_sup
  map_inf' := U.ultraproduct_class_inf
  map_top' := U.cls_top_eq_top
  map_bot' := U.cls_bot_eq_bot
open Finset in
/-- The ultralimit class map commutes with finite indexed infima. -/
theorem class_fin_iInf {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.inducedValuation (fun i ↦ ⨅ j, S j i) = ⨅ j, U.inducedValuation (S j) := by
  have e : (fun i ↦ ⨅ j, S j i) = ⨅ j, S j := by ext1 i; rw [iInf_apply]
  rw [e, ← inf_univ_eq_iInf, ← inf_univ_eq_iInf]
  exact map_finset_inf (U.classLatticeHom ι) univ S
open Finset in
/-- The ultralimit class map commutes with finite indexed suprema. -/
theorem class_fin_iSup {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.inducedValuation (fun i ↦ ⨆ j, S j i) = ⨆ j, U.inducedValuation (S j) := by
  have e : (fun i ↦ ⨆ j, S j i) = ⨆ j, S j := by ext1 i; rw [iSup_apply]
  rw [e, ← sup_univ_eq_iSup, ← sup_univ_eq_iSup]
  exact map_finset_sup (U.classLatticeHom ι) univ S
/-- The ultralimit of singleton subspace lattices induced by a uniformly rank-bounded ultralimit of systems. -/
def unitLatticeUltralimit {C : ℝ} (hC : ∀ i, (M i).totalValuation ≤ C) :
    NormalizedCompleteValuedLattice.LatticeUltralimit 𝒰 (fun i ↦ (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.classLatticeHom Unit).toLatticeHom
  surj := (U.subspaceLatticeUltraproduct Unit).surj
  val_cls_eq_real_ultralimit := (U.subspaceLatticeUltraproduct Unit).val_cls_eq_real_ultralimit
  bdd := (U.subspaceLatticeUltraproduct Unit).bdd
end RankedSubspaceSystem.LatticeUltralimit
end Shukta
end
end
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.PolynomialFiltrations
section
open MeasureTheory Filter Topology Polynomial MetricCone
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → RankedSubspaceSystem.{0} K} {M' : RankedSubspaceSystem.{0} K}
  {U : RankedSubspaceSystem.LatticeUltralimit 𝒰 M M'} {C : ℝ}
/-- The filtration limit relation is characterized by taking the infimum of ultralimit steps over all smaller thresholds. -/
theorem is_filtration_limit_iff_steps {x : ∀ i, (M i).F} {y : M'.F} :
    IsFiltrationUltralimit U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.inducedValuation fun i => (x i).step b := by
  refine ⟨fun h a => h (fun b => SubspaceSystem.assembleSubspaces fun i => (x i).step b) (fun _ _ => SubspaceSystem.mem_assembled_subspaces_iff) a, fun h A hA a => ?_⟩
  rw [h a]
  exact iInf_congr fun b => iInf_congr fun _ => congrArg (U.hom.app Unit)
    (SubspaceSystem.Sub.ext fun w => SubspaceSystem.mem_assembled_subspaces_iff.trans (hA b w).symm)
/-- A common closed support interval gives uniform truncation control along the ultrafilter. -/
theorem uniform_tails_of_bounded_support {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).HasPrimeSupportInClosedInterval R) : IsUltrafilterTight 𝒰 x :=
  ValuedFiltration.IsUltrafilterTight.of_truncation_eq_self R (.of_forall fun i => (h i).truncate_range_eq_self_of_bounded)
/-- A finite collection of families with uniform tail control has a common truncation radius valid eventually along the ultrafilter. -/
theorem exists_common_truncation_radius {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, IsUltrafilterTight 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).truncateRange A) ≤ ε := by
  choose! A hA using fun j (hj : j ∈ s) => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  exact (ValuedFiltration.dist_truncate_le_twice_of_radius_le _ (Finset.le_sup hj)).trans (by linarith)
/-- The filtration limit relation identifies the limiting filtration with the induced lattice ultralimit under uniform tail control. -/
private theorem eq_lattice_ultralimit_of_limit (hC : ∀ i, (M i).totalValuation ≤ C) {x : ∀ i, (M i).F} (hx : IsUltrafilterTight 𝒰 x) {y : M'.F}
    (h : IsFiltrationUltralimit U x y) : y = (U.unitLatticeUltralimit hC).filtrationUltralimit x :=
  ValuedFiltration.ext (funext fun a => (is_filtration_limit_iff_steps.1 h a).trans ((U.unitLatticeUltralimit hC).filtration_ultralimit_step_eq hx a).symm)
theorem IsUltrafilterTight.exists_filtration_ultralimit (U : RankedSubspaceSystem.LatticeUltralimit 𝒰 M M') (hC : ∀ i, (M i).totalValuation ≤ C) {x : ∀ i, (M i).F} (hx : IsUltrafilterTight 𝒰 x) :
    ∃ y, IsFiltrationUltralimit U x y :=
  ⟨(U.unitLatticeUltralimit hC).filtrationUltralimit x, is_filtration_limit_iff_steps.2 fun a => (U.unitLatticeUltralimit hC).filtration_ultralimit_step_eq hx a⟩
theorem IsFiltrationUltralimit.dist_le_of_near_minimizers (hC : ∀ i, (M i).totalValuation ≤ C) {x x' : ∀ i, (M i).F} (hx : IsUltrafilterTight 𝒰 x) (hx' : IsUltrafilterTight 𝒰 x')
    {y y' : M'.F} (h : IsFiltrationUltralimit U x y) (h' : IsFiltrationUltralimit U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  rw [eq_lattice_ultralimit_of_limit hC hx h, eq_lattice_ultralimit_of_limit hC hx' h']
  exact le_of_tendsto ((U.unitLatticeUltralimit hC).ultralimit_map_compatibility hx hx') hε
theorem IsFiltrationUltralimit.smul {x : ∀ i, (M i).F} {y : M'.F} (h : IsFiltrationUltralimit U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    IsFiltrationUltralimit U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  refine is_filtration_limit_iff_steps.2 fun a => ?_
  rw [ValuedFiltration.smul_filtration_step hc, is_filtration_limit_iff_steps.1 h]
  simp only [ValuedFiltration.smul_filtration_step hc]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · exact biInf_le _ (Set.mem_Iio.2 (div_lt_div_of_pos_right hb hc'))
  · refine (biInf_le _ (Set.mem_Iio.2 ((lt_div_iff₀ hc').1 hb))).trans_eq ?_
    simp only [mul_div_cancel_right₀ _ hc'.ne']
/-- Exact agreement of the ultralimit subspaces with every filtration step implies the filtration limit relation. -/
theorem is_filtration_limit_of_step_eq {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.inducedValuation fun i => (x i).step a) = y.step a) :
    IsFiltrationUltralimit U x y :=
  is_filtration_limit_iff_steps.2 fun a => by simp only [h]; exact y.left a
/-- For uniformly integral filtrations the ultralimit class of each step equals the corresponding step of the limiting filtration. -/
theorem IsFiltrationUltralimit.class_step_eq_of_integral {x : ∀ i, (M i).F} {y : M'.F} (h : IsFiltrationUltralimit U x y) {R : ℕ} (hx : ∀ i, IsBoundedIntegralFiltration (x i) R) (a : ℝ) :
    (U.inducedValuation fun i => (x i).step a) = y.step a := by
  rw [is_filtration_limit_iff_steps.1 h a]
  refine le_antisymm (le_iInf₂ fun b hb => U.monotone_ultraproduct_class fun i => (x i).anti hb.le) ?_
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.le_ceil a
  have hb : ((⌈a⌉ : ℝ) - 1 + a) / 2 < a := by linarith
  have hc : ⌈((⌈a⌉ : ℝ) - 1 + a) / 2⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine (biInf_le _ (Set.mem_Iio.2 hb)).trans_eq (congrArg U.inducedValuation (funext fun i => ?_))
  rw [(hx i).1, hc, ← (hx i).1]
theorem IsFiltrationUltralimit.scaled_grading_has_integral_cutoff {x : ∀ i, (M i).F} {y : M'.F} (h : IsFiltrationUltralimit U x y) {R : ℕ} (hx : ∀ i, IsBoundedIntegralFiltration (x i) R) :
    IsBoundedIntegralFiltration y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [← h.class_step_eq_of_integral hx]
  · exact congrArg U.inducedValuation (funext fun i => (hx i).1 a)
  · exact (congrArg U.inducedValuation (funext fun i => (hx i).2.1)).trans U.cls_top_eq_top
  · exact (congrArg U.inducedValuation (funext fun i => (hx i).2.2)).trans U.cls_bot_eq_bot
private theorem generated_fiber_step_eq [Infinite K] {N : RankedSubspaceSystem.{0} K} {k : ℕ} (E : DivisorFiltrationData N k) {p : K × K} (hp : p ≠ 0)
    (a : ℝ) : (E.divisorFiltration.evaluationFiber p).step a = (E.divisorGeneratedFamily (E.signedRelRank a) (E.signedRelRank a)).map (homogeneousEvaluationMatrix p _) := by
  rw [FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2]
  exact E.divisor_generated_eval_eq_diagonal _ hp
section BalancedWindowWord
variable {k : ℕ} {D : ∀ i, DivisorFiltrationData (M i) k} {D' : DivisorFiltrationData M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.inducedValuation fun i => ((D i).z v).step a) = (D'.z v).step a)
theorem class_coordinate_product {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.inducedValuation fun i => coordinateProduct fun j => A j i) = coordinateProduct fun j => U.inducedValuation (A j) := by
  simp only [coordinateProduct]
  rw [U.class_fin_iInf]
  exact iInf_congr fun j => U.ultraproduct_class_matrix_comap _ _
include hg hR hz
/-- The ultralimit of the constrained polynomial section spaces is the section space for the limiting divisor data. -/
theorem class_divisor_sections (e : ℕ) : (U.inducedValuation fun i => (D i).divisorConstrainedLevel e) = D'.divisorConstrainedLevel e := by
  simp only [DivisorFiltrationData.divisorConstrainedLevel, hg, hR]
  rw [U.class_fin_iInf]
  refine iInf_congr fun v => ?_
  rw [U.ultraproduct_class_matrix_map, class_coordinate_product]
  exact congrArg _ (congrArg coordinateProduct (funext fun j => hz v _))
/-- Formation of generated section spaces commutes with the subspace ultralimit for matching divisor data. -/
theorem class_generated_sections (e e' : ℕ) : (U.inducedValuation fun i => (D i).monomialGeneratedLevel e e') = D'.monomialGeneratedLevel e e' := by
  simp only [DivisorFiltrationData.monomialGeneratedLevel]
  rw [U.class_fin_iSup]
  exact iSup_congr fun j => by rw [U.ultraproduct_class_matrix_map, class_divisor_sections hg hR hz]
/-- The saturated section construction commutes with ultralimits of compatible divisor data. -/
theorem class_saturated_sections (e e' : ℕ) : (U.inducedValuation fun i => (D i).divisorGeneratedFamily e e') = D'.divisorGeneratedFamily e e' := by
  have hAggregateEquality : ∀ i, (D i).totalWindowRadius = D'.totalWindowRadius := fun i => by simp only [DivisorFiltrationData.totalWindowRadius, hR]
  have hl : ∀ i, (D i).divisorVanishingPolynomial = D'.divisorVanishingPolynomial := fun i => by simp only [DivisorFiltrationData.divisorVanishingPolynomial, hg, hR]
  have h : ∀ i, (D i).divisorGeneratedFamily e e' = ((D i).monomialGeneratedLevel (min e (2 * D'.totalWindowRadius + 1)) (e' + 2 * D'.totalWindowRadius)).pullbackTensorValuation
      (polynomialMulMatrix D'.divisorVanishingPolynomial e' (e' + 2 * D'.totalWindowRadius)) := fun i => by simp only [DivisorFiltrationData.divisorGeneratedFamily]; rw [hl i, hAggregateEquality i]
  rw [funext h, U.ultraproduct_class_matrix_comap, class_generated_sections hg hR hz]; rfl
/-- Divisor fiber steps commute with the ultralimit when the coordinates and radii agree and the node steps converge exactly. -/
theorem class_divisor_fiber_step [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.inducedValuation fun i => ((D i).divisorFiltration.evaluationFiber p).step a) = (D'.divisorFiltration.evaluationFiber p).step a := by
  have hidx : ∀ i, (D i).signedRelRank a = D'.signedRelRank a := fun i => by simp only [DivisorFiltrationData.signedRelRank, DivisorFiltrationData.totalWindowRadius, hR]
  have h : ∀ i, ((D i).divisorFiltration.evaluationFiber p).step a = ((D i).divisorGeneratedFamily (D'.signedRelRank a) (D'.signedRelRank a)).map (homogeneousEvaluationMatrix p _) :=
    fun i => by rw [generated_fiber_step_eq _ hp, hidx]
  rw [funext h, U.ultraproduct_class_matrix_map, class_saturated_sections hg hR hz, generated_fiber_step_eq _ hp]
end BalancedWindowWord
end
variable {K : Type} [Field K] {M N P : RankedSubspaceSystem.{0} K}

theorem coordinate_product_unit_const (A : M.Sub Unit) : (coordinateProduct fun _ : Unit => A) = A :=
  SubspaceSystem.Sub.ext fun x => (mem_coordinate_product_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩

/-- The subspace morphism induced by a linear map preserving admissible subspaces and contracting relative ranks. -/
def RankContractingSubspaceMap.ofCompatibleLinearMap (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    RankContractingSubspaceMap M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  subspace_hom_app_sup _ _ := Subtype.ext (Submodule.map_sup _ _ _)
  app_map_eq t A := Subtype.ext <| (Submodule.map_comp _ _ _).symm.trans (by rw [← SubspaceGraphCalculus.matrix_action_compLeft_comm, Submodule.map_comp]; rfl)
  nonexpansive h := by
    rw [← RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le h, ← RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (RankedSubspaceSystem.relative_rank_ne_top _ _) (rel _ _ _ h)
  subspace_hom_app_bot _ _ := Subtype.ext (Submodule.map_bot _)

section FourCycleFactorData
variable {κ' : Type} [Fintype κ']

open Classical in
def blockResidueEvaluationMatrix (ι : Type) (t : Matrix κ' Unit K) : Matrix (ι × κ') (ι × Unit) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0

/-- A matrix respecting two pairs of nested subspaces induces a morphism of their subquotients with an explicit representative criterion. -/
theorem exists_induced_subquotient_morphism {A B : M.Sub Unit} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' Unit K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : RankContractingSubspaceMap (subquotientSystem A B hBA) (M.toCompleteRelativeRankSystem.subquotientSystem P Q hQP (RankedSubspaceSystem.relative_rank_ne_top _ _)),
      ∀ T x, x ∈ SubspaceSystem.quotientLiftSubmodule P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ SubspaceSystem.quotientLiftSubmodule A B T.1, ((fun k => x ((), k)) - generated_subspace_action M.W t fun k => y ((), k)) ∈ Q.1 := by
  let F : (subquotientSystem A B hBA).W →ₗ[K] (M.toCompleteRelativeRankSystem.subquotientSystem P Q hQP (RankedSubspaceSystem.relative_rank_ne_top _ _)).W :=
    Submodule.mapQ _ _ ((generated_subspace_action M.W t).restrict fun _ hx => hA ⟨_, hx, rfl⟩) fun _ hx => hB ⟨_, hx, rfl⟩
  have key : ∀ (ι : Type) S x, x ∈ SubspaceSystem.quotientLiftSubmodule P Q (Submodule.map (F.compLeft ι) S) ↔
      ∃ y ∈ SubspaceSystem.quotientLiftSubmodule A B S, ∀ i, ((fun k => x (i, k)) - generated_subspace_action M.W t fun k => y (i, k)) ∈ Q.1 := by
    refine fun ι S x => ⟨fun ⟨hx, s, hs, he⟩ => ?_, fun ⟨y, ⟨hy, hs⟩, hxy⟩ => ⟨fun i => by simpa using P.1.add_mem (hQP (hxy i)) (hA ⟨_, hy i, rfl⟩), _, hs, funext fun i => ((Submodule.Quotient.eq (Q.1.comap _)).2 (hxy i)).symm⟩⟩
    obtain ⟨v, rfl⟩ := (Submodule.Quotient.mk_surjective _).comp_left s
    exact ⟨fun p => (v p.1).1 p.2, ⟨fun i => (v i).2, hs⟩, fun i => (Submodule.Quotient.eq (Q.1.comap _)).1 (congrFun he i).symm⟩
  have eq : ∀ (ι : Type) [Fintype ι] (S : (subquotientSystem A B hBA).Sub ι),
      SubspaceSystem.quotientLiftSubmodule P Q (S.1.map (F.compLeft ι)) = ((CompleteRelativeRankSystem.lift S).map (blockResidueEvaluationMatrix ι t) ⊔ Q.replicateSubspace ι).1 := by
    intro ι _ S
    ext x
    have e : ∀ y i, (fun k => (x - generated_subspace_action M.W (blockResidueEvaluationMatrix ι t) y) (i, k)) = (fun k => x (i, k)) - generated_subspace_action M.W t fun k => y (i, k) :=
      fun y i => funext fun k => by classical simp [generated_subspace_action_apply, blockResidueEvaluationMatrix, Fintype.sum_prod_type_right, ite_smul]
    rw [key, SubspaceSystem.Sub.coe_subspace_sup, Submodule.mem_sup]
    refine ⟨fun ⟨y, hy, hxy⟩ => ⟨_, ⟨y, hy, rfl⟩, _, SubspaceSystem.Sub.mem_replicate_subspace_iff.2 fun i => e y i ▸ hxy i,
      add_sub_cancel _ _⟩, fun ⟨_, ⟨y, hy, hz⟩, q, hq, hx⟩ => ⟨y, hy, fun i => e y i ▸ (eq_sub_of_add_eq' (hz ▸ hx) ▸ SubspaceSystem.Sub.mem_replicate_subspace_iff.1 hq i)⟩⟩
  refine ⟨RankContractingSubspaceMap.ofCompatibleLinearMap F (fun ι _ S => (congrArg (· ∈ M.D (ι × κ')) (eq ι S)).mpr (Subtype.prop _)) fun ι _ S T _ =>
    (congrArg₂ M.rel (Subtype.ext (eq ι S)) (Subtype.ext (eq ι T))).trans_le ((M.rel_sup_sup_le _ _ _).trans (M.rel_image_le_of_val_control _ _ _)),
    fun T x => (key Unit _ x).trans (exists_congr fun _ => and_congr_right fun _ => Unique.forall_iff)⟩
end FourCycleFactorData

open MetricCone

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

/-- The representatives of a restricted subspace are precisely the elements of its intersection with the numerator joined with the denominator. -/
theorem mem_restricted_residue_iff (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ SubspaceSystem.quotientLiftSubmodule A B (transportData A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 :=
  ((exists_interval_subspace_order_map A B h).choose_spec Unit S x).trans (by simp only [coordinate_product_unit_const])
theorem restrict_subspace_inf_left (S : M.Sub Unit) : transportData A B h Unit (S ⊓ A) = transportData A B h Unit S :=
  CompleteRelativeRankSystem.injective_ranked_lift (SubspaceSystem.Sub.ext fun x => ((mem_restricted_residue_iff A B h _ x).trans
    (by rw [inf_assoc, inf_idem])).trans (mem_restricted_residue_iff A B h S x).symm)
theorem restrict_filtration_step (x : M.F) (a : ℝ) : (restrictFiltrationToInterval A B h x).step a = transportData A B h Unit (x.step a) := IsValuedFiltration.filtration_action_step2 _ a
/-- Restricting a filtration to a subquotient preserves its closed support bound. -/
theorem restrict_preserves_support {x : M.F} {R : ℝ} (hx : x.HasPrimeSupportInClosedInterval R) : (restrictFiltrationToInterval A B h x).HasPrimeSupportInClosedInterval R :=
  ⟨fun a ha => by rw [restrict_filtration_step, hx.low a ha, interval_order_map_eq_system_map]; exact RankedSubspaceSystem.unit_subquotient_projection_top h Unit,
    fun a ha => by rw [restrict_filtration_step, hx.high a ha, interval_order_map_eq_system_map]; exact RankedSubspaceSystem.unit_subquotient_projection_bot h Unit⟩
end Res

section Chain
variable (C : M.FiniteSubspaceChain)

/-- Membership in the lifted chain residue is characterized by the corresponding subquotient condition at each chain position. -/
theorem mem_chain_residue_iff (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ SubspaceSystem.quotientLiftSubmodule _ _ (C.associatedGradedSubspace Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 :=
  (C.mem_lift_graded_subspace_iff S x).trans (by simp only [SubspaceSystem.Sub.subspace_pow_unit_eq])
/-- The matrix inserting a singleton coordinate into the chosen component of a finite chain. -/
def chainCoordinateMatrix (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem chain_coordinate_matrix_apply {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    generated_subspace_action M.W (chainCoordinateMatrix K j) y q = if q.2 = j then y () else 0 := by
  by_cases hq : q.2 = j <;> simp [generated_subspace_action_apply, chainCoordinateMatrix, hq]
/-- The chain residue is bounded by a subspace exactly when the induced images of all its restricted components are bounded by it. -/
theorem exists_chain_component_morphisms : ∃ ρ : ∀ j : Fin C.n, RankContractingSubspaceMap (subquotientSystem (C.c j.castSucc) ⊥ bot_le) C.gradedTarget, ∀ S H,
    C.associatedGradedSubspace Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (transportData (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (chainCoordinateMatrix K j) ≤ SubspaceSystem.Sub.indexedSubspaceProduct fun j => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩; refine SubspaceSystem.Sub.mem_indexed_subspace_product.2 fun j' => ?_
    by_cases hj : j' = j <;> simp [chain_coordinate_matrix_apply, hj] <;> first | exact hy | exact zero_mem _
  choose ρ hρ using fun j => exists_induced_subquotient_morphism bot_le C.chain_lower_product_le_upper (chainCoordinateMatrix K j) (hA j) (by simp)
  refine ⟨ρ, fun S H => ⟨fun hImageUpperBound j => le_trans (CompleteRelativeRankSystem.ranked_lift_le_iff.1 fun x hx => ?_) hImageUpperBound, fun hH => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := (hρ j _ x).1 hx
    have hy' := sup_bot_eq (S ⊓ _) ▸ (mem_restricted_residue_iff _ _ _ S y).1 hy
    refine (mem_chain_residue_iff C S x).2 fun j' => ?_
    have hd := SubspaceSystem.Sub.mem_indexed_subspace_product.1 hxy j'
    by_cases hj : j' = j
    · subst hj
      convert Submodule.add_mem_sup hy' hd using 1
      funext i; simp [chain_coordinate_matrix_apply]
    · exact Submodule.mem_sup_right (by simpa [chain_coordinate_matrix_apply, hj] using hd)
  · refine CompleteRelativeRankSystem.ranked_lift_le_iff.1 fun x hx => ?_
    choose a ha b hb e using fun j => Submodule.mem_sup.1 ((mem_chain_residue_iff C S x).1 hx j)
    rw [show x = ∑ j, fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0 by funext q; simp [Finset.sum_apply]]
    refine Submodule.sum_mem _ fun j _ => CompleteRelativeRankSystem.ranked_lift_le_iff.2 (hH j) ((hρ j _ _).2 ⟨fun p => a j p.1,
        (mem_restricted_residue_iff _ _ _ S _).2 (Submodule.mem_sup_left (ha j)), SubspaceSystem.Sub.mem_indexed_subspace_product.2 fun j' => ?_⟩)
    by_cases hj : j' = j
    · subst hj
      convert hb j' using 1
      funext i; simp only [chain_coordinate_matrix_apply, Pi.sub_apply, ↓reduceIte]
      rw [← congrFun (e j') i, Pi.add_apply]; abel
    · simp only [chain_coordinate_matrix_apply, hj, ↓reduceIte, Pi.sub_apply, sub_zero]; exact Submodule.zero_mem _
end Chain

end Shukta.PolynomialFiltrations
end
end
end

section
@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
/-- The matrix applying the given matrix independently at each value of an additional coordinate. -/
def replicatedMatrix (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

/-- The order isomorphism between submodules of nested function spaces and submodules indexed by the corresponding product. -/
def uncurrySubmodule : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm


variable [Fintype ι] [Fintype κ]

theorem replicated_matrix_action (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => generated_subspace_action W (replicatedMatrix κ t) x (j, k)) = generated_subspace_action (κ → W) t fun i k => x (i, k) := by
  funext j k
  classical
  simp [generated_subspace_action_apply, replicatedMatrix, Finset.sum_apply, Fintype.sum_prod_type, ite_smul]

/-- Flattening a submodule commutes with matrix preimages after replication of the matrix on the extra coordinate. -/
theorem uncurry_submodule_comap (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    uncurrySubmodule (B.comap (generated_subspace_action (κ → W) t)) = (uncurrySubmodule B).comap (generated_subspace_action W (replicatedMatrix κ t)) := by
  ext x
  exact Iff.of_eq (congrArg (· ∈ B) (replicated_matrix_action t x)).symm

/-- Flattening a submodule commutes with matrix images after replication of the matrix on the extra coordinate. -/
theorem uncurry_submodule_map (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    uncurrySubmodule (A.map (generated_subspace_action (κ → W) t)) = (uncurrySubmodule A).map (generated_subspace_action W (replicatedMatrix κ t)) := by
  ext x
  show (fun i k => x (i, k)) ∈ A.map _ ↔ _
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨fun p => y p.1 p.2, hy, funext fun (j, k) =>
      congrFun (congrFun ((replicated_matrix_action t fun p => y p.1 p.2).trans hyx) j) k⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, (replicated_matrix_action t z).symm⟩
end Module

namespace SubspaceSystem
variable (M : SubspaceSystem.{u} R) (κ : Type) [Fintype κ]

/-- The admissible subspaces defined by flattening satisfy the closure properties of a subspace system. -/
theorem finite_power_subspace_closed : IsSubspaceSystemFamily R (κ → M.W) fun ι => {A | uncurrySubmodule A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by simpa using M.bot_mem _
  inf_mem hA hB := by simpa using M.inf_mem hA hB
  sup_mem hA hB := by simpa using M.sup_mem hA hB
  map_mem t _ hA := by simpa [uncurry_submodule_map] using M.map_mem _ hA
  matrix_preimage_mem t _ hB := by simpa [uncurry_submodule_comap] using M.matrix_preimage_mem _ hB

/-- The subspace system on a finite power of the ambient module obtained by flattening the coordinate indices. -/
def finitePower : SubspaceSystem.{u} R := ofSubspaceFamily (κ → M.W) (fun ι => {A | uncurrySubmodule A ∈ M.D (ι × κ)}) (finite_power_subspace_closed M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.finitePower κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨uncurrySubmodule (W := M.W) A.1, A.2⟩
  invFun B := ⟨(uncurrySubmodule (W := M.W)).symm B.1, 
    (congrArg (· ∈ M.D _) (uncurrySubmodule.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext (uncurrySubmodule.symm_apply_apply A.1)
  right_inv B := Subtype.ext (uncurrySubmodule.apply_symm_apply B.1)
  map_rel_iff' := uncurrySubmodule.le_iff_le

theorem mem_flat_iff {A : (M.finitePower κ).Sub ι} {x : ι × κ → M.W} :
    x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 := Iff.rfl

theorem flat_map_replicated_matrix (t : Matrix ι' ι R) (A : (M.finitePower κ).Sub ι) :
    flat (A.map t) = (flat A).map (replicatedMatrix κ t) :=
  Subtype.ext (uncurry_submodule_map t A.1)

theorem flat_comap_replicated_matrix (t : Matrix ι' ι R) (B : (M.finitePower κ).Sub ι') :
    flat (B.pullbackTensorValuation t) = (flat B).pullbackTensorValuation (replicatedMatrix κ t) :=
  Subtype.ext (uncurry_submodule_comap t B.1)

/-- The subspace of vector families whose every coordinate belongs to the original subspace. -/
def replicateSubspaceInFinitePower (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.finitePower κ).Sub ι :=
  flat.symm (Sub.indexedSubspaceProduct fun _ : κ => A)

theorem flat_replicate_subspace (A : M.Sub ι) : flat (replicateSubspaceInFinitePower κ A) = Sub.indexedSubspaceProduct fun _ : κ => A :=
  flat.apply_symm_apply _

theorem mem_replicated_subspace_iff {A : M.Sub ι} {x : ι → κ → M.W} :
    x ∈ (replicateSubspaceInFinitePower κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 := by
  simpa [flat_replicate_subspace, Sub.mem_indexed_subspace_product] using (mem_flat_iff (A := replicateSubspaceInFinitePower κ A) (x := fun p : ι × κ => x p.1 p.2)).symm

omit [Fintype κ] [Fintype ι'] in
theorem power_action_apply_coord (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => generated_subspace_action (κ → M.W) t x j k) = generated_subspace_action M.W t fun i => x i k := by
  funext j
  simp only [generated_subspace_action_apply, Finset.sum_apply, Pi.smul_apply]

theorem replicate_subspace_comap (t : Matrix ι' ι R) (B : M.Sub ι') :
    replicateSubspaceInFinitePower κ (B.pullbackTensorValuation t) = (replicateSubspaceInFinitePower κ B).pullbackTensorValuation t := by
  ext x
  exact mem_replicated_subspace_iff.trans ((Sub.mem_subspace_pullback.trans mem_replicated_subspace_iff).trans (forall_congr' fun k =>
    (congrArg (· ∈ B.1) (power_action_apply_coord t x k)).to_iff.trans Sub.mem_subspace_pullback.symm)).symm

theorem replicate_subspace_map (t : Matrix ι' ι R) (A : M.Sub ι) :
    replicateSubspaceInFinitePower κ (A.map t) = (replicateSubspaceInFinitePower κ A).map t := by
  refine Sub.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
  · choose y hy hyx using fun k => Sub.mem_subspace_map.mp (mem_replicated_subspace_iff.mp h k)
    refine Sub.mem_subspace_map.mpr ⟨fun i k => y k i, mem_replicated_subspace_iff.mpr hy, ?_⟩
    exact funext fun j => funext fun k =>
      (congrFun (power_action_apply_coord t (fun i k => y k i) k) j).trans (congrFun (hyx k) j)
  · obtain ⟨z, hz, rfl⟩ := Sub.mem_subspace_map.mp h
    exact mem_replicated_subspace_iff.mpr fun k =>
      Sub.mem_subspace_map.mpr ⟨_, mem_replicated_subspace_iff.mp hz k, (power_action_apply_coord t z k).symm⟩

/-- The canonical subspace system homomorphism replicating each subspace independently across the finite power. -/
def replicationHom (M : SubspaceSystem.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.finitePower κ) where
  app _ _ :=
    { toFun := replicateSubspaceInFinitePower κ
      map_sup' A B := flat.injective <| by simp [flat_replicate_subspace, Sub.indexed_subspace_product_sup]
      map_inf' A B := flat.injective <| by simp [flat_replicate_subspace, Sub.indexed_subspace_product_inf]
      map_top' := flat.injective <| by simp [flat_replicate_subspace]
      map_bot' := flat.injective <| by simp [flat_replicate_subspace] }
  app_map_eq := replicate_subspace_map
  app_pullback_eq := replicate_subspace_comap
end SubspaceSystem

namespace RankedSubspaceSystem
variable (M : RankedSubspaceSystem.{u} R) (κ : Type) [Fintype κ]
open SubspaceSystem

/-- The relative rank inherited through flattening satisfies the required relative rank properties. -/
theorem finite_power_rel_valid : IsRelativeRank (M.toSubspaceSystem.finitePower κ) fun A B => M.rel (flat A) (flat B) where
  rel_eq_zero_of_le h := M.rel_eq_zero_of_le (flat.monotone h)
  rel_eq_rel_inf_right A B := by simpa using M.rel_eq_rel_inf_right (flat A) (flat B)
  rel_add hCB hBA := M.rel_add (flat.monotone hCB) (flat.monotone hBA)
  rel_map t A B := by simpa [flat_map_replicated_matrix, flat_comap_replicated_matrix] using M.rel_map (replicatedMatrix κ t) (flat A) (flat B)

/-- The flattened relative rank gives the finite power the structure of a ranked subspace system. -/
theorem finite_power_rank_properties :
    IsFiniteCompleteRelativeRank (RelativeRankSubspaceSystem.ofSubspaceFamily (M.toSubspaceSystem.finitePower κ) (fun A B => M.rel (flat A) (flat B))
      (finite_power_rel_valid M κ)) where
  strict h := flat.le_iff_le.mp (M.strict h)
  complete :=
    { up := fun A hA h => by
        obtain ⟨B, h1, h2⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩
      down := fun A hA h => by
        obtain ⟨B, h1, h2⟩ :=
          M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩ }
  fin := RankedSubspaceSystem.relative_rank_ne_top _ _

def finitePower : RankedSubspaceSystem.{u} R :=
  RankedSubspaceSystem.ofSubspaceFamily (RelativeRankSubspaceSystem.ofSubspaceFamily (M.toSubspaceSystem.finitePower κ) (fun A B => M.rel (flat A) (flat B)) (finite_power_rel_valid M κ))
    (finite_power_rank_properties M κ)

variable {M κ} [Fintype ι]

/-- The rank of a subspace in the finite power is the rank of its flattened subspace. -/
theorem rank_finite_power_eq_flat (A : (M.toSubspaceSystem.finitePower κ).Sub ι) : subspaceRank (M := M.finitePower κ) A = subspaceRank (M := M) (flat A) :=
  congrArg (fun B => (M.rel (flat A) B).toReal) flat.map_bot
end RankedSubspaceSystem
open MeasureTheory Set

/-- If an integrable function integrates to zero on all upper rectangles, it remains orthogonal to integrable measurable functions of the coordinates. -/
theorem integral_mul_eq_zero_of_upper_rect {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (second_filtration_is_integral : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let μ₁ := (ν.withDensity fun ω => ENNReal.ofReal (f ω)).map G
  let μ₂ := (ν.withDensity fun ω => ENNReal.ofReal (-f ω)).map G
  have := isFiniteMeasure_withDensity_ofReal int.2
  have := isFiniteMeasure_withDensity_ofReal int.neg.2
  have push : ∀ g : Ω → ℝ, Measurable g → ∀ H : ℝ × ℝ → ℝ, Measurable H →
      ∫ p, H p ∂(ν.withDensity fun ω => ENNReal.ofReal (g ω)).map G
        = ∫ ω, max (g ω) 0 * H (G ω) ∂ν := fun g hg H hH => by
    rw [integral_map hG.aemeasurable hH.aestronglyMeasurable]
    erw [integral_withDensity_eq_integral_smul hg.real_toNNReal]
    simp [NNReal.smul_def, Real.coe_toNNReal']
  have split : ∀ H : ℝ × ℝ → ℝ, Measurable H → Integrable (fun ω => f ω * H (G ω)) ν →
      ∫ ω, f ω * H (G ω) ∂ν = ∫ p, H p ∂μ₁ - ∫ p, H p ∂μ₂ := by
    intro H hH hi
    have part : ∀ g : Ω → ℝ, Measurable g → (∀ ω, |g ω| ≤ |f ω|) →
        Integrable (fun ω => max (g ω) 0 * H (G ω)) ν := fun g hg hgf =>
      hi.norm.mono' ((hg.max measurable_const).mul (hH.comp hG)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [norm_mul, Real.norm_eq_abs]; gcongr ?_ * _
          rcases le_total (g ω) 0 with hg0 | hg0 <;> simp [hg0, hgf ω])
    rw [push f hf H hH, push (fun ω => -f ω) hf.neg H hH,
      ← integral_sub (part f hf fun _ => le_rfl)
        (part (fun ω => -f ω) hf.neg fun _ => (abs_neg _).le)]
    congr 1 with ω
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have eq : μ₁ = μ₂ := by
    refine ValuedFiltration.measure_eq_of_real_Ici_prod_Ici fun a b => ?_
    have hQ : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : (fun ω => f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω))
        = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f := by
      ext ω; simp only [Set.indicator, Pi.one_apply, mem_preimage]; split_ifs <;> simp
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_const.indicator hQ)
      (e ▸ int.indicator (hG hQ))
    rw [integral_indicator_one hQ, integral_indicator_one hQ, e, integral_indicator (hG hQ), h]
      at this
    linarith
  rw [split F hF second_filtration_is_integral, eq, sub_self]

namespace ValuedFiltration
open MetricCone
variable {L : Type*} [NormalizedCompleteValuedLattice L]

private theorem eq_zero_of_ae_zero_left_continuous {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra hSideCondition
  obtain ⟨l, hl, hsub⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually (eventually_ne_nhds hSideCondition))
  have hOpenIntervalNull : volume (Ioo l a) = 0 :=
    measure_mono_null (fun b hb => by simpa using hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hOpenIntervalNull
  linarith [mem_Iio.1 hl]

/-- For a degree-zero filtration, nonnegative step pairings and zero total pairing force every step pairing to vanish. -/
theorem step_pairing_eq_zero_of_nonneg {x y : ValuedFiltration L} (hx : x.slopeMoment = 0)
    (h : ∀ a, 0 ≤ conePairing (unitStep (y.step a)) x) (h0 : conePairing y x = 0)
    (a : ℝ) : conePairing (unitStep (y.step a)) x = 0 := by
  let g : ℝ → ℝ := fun b => conePairing (unitStep (y.step b)) x
  have hg : (fun b => conePairing (unitStep (y.step b)) x - if b ≤ 0 then x.slopeMoment else 0) = g := by
    ext b; simp [g, hx]
  have int : Integrable g := hg ▸ integrable_centered_weighted_tail y x
  have hint : ∫ b, g b = 0 := by rw [← h0, pairing_eq_integral_centered_step y x, hg]
  refine eq_zero_of_ae_zero_left_continuous ((integral_eq_zero_iff_of_nonneg h int).1 hint) ?_
  exact ((continuous_cone_pairing.comp (continuous_id.prodMk continuous_const)).tendsto _).comp
    (tendsto_unit_step_nhdsWithin_left y a)

/-- The law of a scaled filtration is the pushforward of its original law by scalar multiplication. -/
theorem law_smul_eq_map (c : ℝ≥0) (x : ValuedFiltration L) : (c • x).slopeMeasure = x.slopeMeasure.map fun t : ℝ => c * t := by
  refine slope_measure_eq_of_real_Ici (c • x) fun a => ?_
  rw [map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.zero_smul_cone_point, zero_filtration_step]
    by_cases ha : a ≤ 0 <;> simp [ha, slope_measure_real_univ, totalValuation, NormalizedCompleteValuedLattice.val_bot]
  · rw [show (fun t : ℝ => (c : ℝ) * t) ⁻¹' Ici a = Ici (a / c) by ext t; simp [div_le_iff₀' (by positivity : (0 : ℝ) < c)],
      slope_measure_real_Ici, smul_filtration_step hc]

theorem jointMeasure_eq_prod_of_indep {x y : ValuedFiltration L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    jointSlopeMeasure x y = x.slopeMeasure.prod y.slopeMeasure := by
  refine joint_slope_measure_eq_of_rectangle x y fun a b => ?_
  rw [measureReal_prod_prod, slope_measure_real_Ici, slope_measure_real_Ici, h]

/-- The second moment of the first filtration coordinate restricted to the upper tail of the second coordinate. -/
def tailSecondMoment (x y : ValuedFiltration L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂jointSlopeMeasure x y

theorem tail_second_moment_nonneg (x y : ValuedFiltration L) (a : ℝ) : 0 ≤ tailSecondMoment x y a :=
  integral_nonneg fun p => sq_nonneg p.1

theorem tail_second_moment_le_norm_sq (x y : ValuedFiltration L) (a : ℝ) : tailSecondMoment x y a ≤ radialNorm x ^ 2 := by
  rw [radial_norm_sq_eq_slope_second_moment, ← joint_slope_fst_map_eq_slope_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (memLp_fst_joint_slope_measure x y).integrable_sq
    (Eventually.of_forall fun p => sq_nonneg p.1)

/-- Under factorization of intersection ranks, the restricted second moment equals the step rank times the squared norm. -/
theorem tail_second_moment_of_indep {x y : ValuedFiltration L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : tailSecondMoment x y a = val (y.step a) * radialNorm x ^ 2 := by
  rw [tailSecondMoment, jointMeasure_eq_prod_of_indep h, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_fun_fst (fun t : ℝ => t ^ 2), measureReal_restrict_apply_univ, slope_measure_real_Ici, radial_norm_sq_eq_slope_second_moment,
    smul_eq_mul]

structure Flat (L : Type*) [NormalizedCompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  Rep : (Ω → ℝ) → ValuedFiltration L → Prop
  profile_measurable : ∀ {f x}, Rep f x → Measurable f
  memLp : ∀ {f x}, Rep f x → MemLp f 2 ν
  ex : ∀ {f}, Measurable f → MemLp f 2 ν → ∃ x, Rep f x
  add : ∀ {f g x y}, Rep f x → Rep g y → Rep (fun ω => f ω + g ω) (x ⊞₂ y)
  smul : ∀ (c : ℝ≥0) {f x}, Rep f x → Rep (fun ω => c * f ω) (c • x)
  cone_pairing_eq_joint_moment : ∀ {f g x y}, Rep f x → Rep g y → conePairing x y = ∫ ω, f ω * g ω ∂ν
  law : ∀ {f x}, Rep f x → x.slopeMeasure = ν.map f

/-- A compatible finite family of filtrations has a common measure representation realizing each filtration as a coordinate function. -/
theorem IsCompatibleOppositeFamily.exists_flat_representation {J : Type} [Fintype J] {x x' : J → ValuedFiltration L} (h : IsCompatibleOppositeFamily x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν),
      ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, realizeFiltration, iso, hAdditivityLaw, hRepresentationSmul, hPiCoordMap, hMeasureSliceBounds, -⟩ := h.exists_filtration_representation
  have hRepresentationZero : realizeFiltration 0 = 0 := by simpa using hRepresentationSmul 0 0
  have hRepresentedNorm : ∀ F, radialNorm (realizeFiltration F) = ‖F‖ := fun F => by
    rw [MetricCone.radialNorm, ← hRepresentationZero, iso.dist_eq, dist_zero_right]
  have pairing_lp_filtration_eq_inner : ∀ F G : Lp ℝ 2 ν, conePairing (realizeFiltration F) (realizeFiltration G) = ∫ ω, F ω * G ω ∂ν := fun F G => by
    have hi : inner ℝ F G = ∫ ω, F ω * G ω ∂ν := by simp [L2.inner_def, mul_comm]
    rw [MetricCone.conePairing, hRepresentedNorm, hRepresentedNorm, iso.dist_eq, dist_eq_norm, norm_sub_sq_real, ← hi]; ring
  have toLp_eq : ∀ {g : (J → ℝ) → ℝ} (hg : MemLp g 2 ν) (F : Lp ℝ 2 ν),
      (F : (J → ℝ) → ℝ) =ᵐ[ν] g → hg.toLp g = F := fun hg F hF =>
    Lp.ext (hg.coeFn_toLp.trans hF.symm)
  refine ⟨ν, fin,
    { Rep := fun f z => Measurable f ∧ ∃ hf : MemLp f 2 ν, realizeFiltration (hf.toLp f) = z
      profile_measurable := And.left
      memLp := (·.2.1)
      ex := fun hFunctionMeasurable hf => ⟨_, hFunctionMeasurable, hf, rfl⟩
      add := ?_
      smul := ?_
      cone_pairing_eq_joint_moment := ?_
      law := ?_ }, fun j => ?_⟩
  · rintro f g _ _ ⟨hFunctionMeasurable, hf, rfl⟩ ⟨mulLogTwiceNat, hg, rfl⟩
    refine ⟨hFunctionMeasurable.add mulLogTwiceNat, hf.add hg, ?_⟩
    rw [← hAdditivityLaw, toLp_eq _ _]
    exact (Lp.coeFn_add _ _).trans (hf.coeFn_toLp.add hg.coeFn_toLp)
  · rintro c f _ ⟨hFunctionMeasurable, hf, rfl⟩
    refine ⟨measurable_const.mul hFunctionMeasurable, hf.const_mul _, ?_⟩
    rw [← hRepresentationSmul, toLp_eq _ _]
    exact (Lp.coeFn_smul _ _).trans (hf.coeFn_toLp.mono fun ω e => by simp [e])
  · rintro f g _ _ ⟨-, hf, rfl⟩ ⟨-, hg, rfl⟩
    rw [pairing_lp_filtration_eq_inner]
    exact integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
  · rintro f _ ⟨-, hf, rfl⟩
    rw [hMeasureSliceBounds]
    exact Measure.map_congr hf.coeFn_toLp
  · obtain ⟨F, hF, hx, -⟩ := hPiCoordMap j
    exact ⟨measurable_pi_apply j, (Lp.memLp F).ae_eq hF, by rw [toLp_eq _ F hF, hx]⟩

end ValuedFiltration
end Shukta
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta
universe u

namespace SubspaceSystem
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def unitSubmodule (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}

private theorem mem_unit_submodule_const_iff : w ∈ U.unitSubmodule ↔ (fun _ : Unit => w) ∈ U.1 := Iff.rfl

theorem mem_iff_apply_unit_mem {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.unitSubmodule := Iff.rfl

theorem unit_submodule_mono (h : U ≤ V) : U.unitSubmodule ≤ V.unitSubmodule := fun _ hw => Sub.subspace_le_iff_coe_le.mp h hw

theorem le_of_unit_submodule_le (h : ∀ w ∈ U.unitSubmodule, w ∈ V.unitSubmodule) : U ≤ V :=
  subspace_le_iff_coe_le.mpr fun _ hx => mem_iff_apply_unit_mem.mpr (h _ (mem_iff_apply_unit_mem.mp hx))

theorem mem_unit_inf_iff : w ∈ (U ⊓ V).unitSubmodule ↔ w ∈ U.unitSubmodule ∧ w ∈ V.unitSubmodule := by
  rw [mem_unit_submodule_const_iff, coe_subspace_inf, Submodule.mem_inf]; rfl

theorem mem_unit_sup_iff_exists_add : w ∈ (U ⊔ V).unitSubmodule ↔ ∃ a ∈ U.unitSubmodule, ∃ b ∈ V.unitSubmodule, a + b = w := by
  rw [mem_unit_submodule_const_iff, coe_subspace_sup, Submodule.mem_sup]
  exact ⟨fun ⟨y, hy, z, hz, e⟩ => ⟨_, hy, _, hz, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨_, ha, _, hb, funext fun _ => e⟩⟩

theorem mem_unit_sup_iff_exists_sub : w ∈ (U ⊔ V).unitSubmodule ↔ ∃ a ∈ U.unitSubmodule, w - a ∈ V.unitSubmodule := by
  simp [mem_unit_sup_iff_exists_add, ← eq_sub_iff_add_eq']

theorem mem_unit_top (w : M.W) : w ∈ (⊤ : M.Sub Unit).unitSubmodule := by
  simp [mem_unit_submodule_const_iff]

theorem mem_unit_bot_iff : w ∈ (⊥ : M.Sub Unit).unitSubmodule ↔ w = 0 := by
  simp [mem_unit_submodule_const_iff, funext_iff]

theorem mem_unit_matrix_image_iff {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).unitSubmodule ↔ ∃ x ∈ A.1, generated_subspace_action M.W t x () = w := by
  simp [mem_unit_submodule_const_iff, funext_iff, Unique.forall_iff]

theorem mem_unit_submodule_end_image_iff {f : M.admissibleEndomorphismAlgebra} : w ∈ (U.endomorphismImage f).unitSubmodule ↔ ∃ v ∈ U.unitSubmodule, f.1 v = w := by
  rw [mem_unit_submodule_const_iff, mem_endomorphism_image_iff]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, hx, congrFun e ()⟩, fun ⟨v, statusFlagWeight, e⟩ => ⟨_, statusFlagWeight, funext fun _ => e⟩⟩

end Sub
end SubspaceSystem
open Polynomial
open scoped NNReal ENNReal
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub RankedSubspaceSystem
namespace PolynomialFiltrations.GradedLeadingTerms
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}
section

/-- The subspace of a real filtration at the given integer threshold. -/
def integerStep (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem integer_step_antitone (z : M.F) : Antitone (integerStep z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem integer_step_eq_top_of_le_neg_radius {z : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration z R) {m : ℤ} (hm : m ≤ -R) : integerStep z m = ⊤ :=
  top_unique (h.2.1.symm.le.trans (z.anti (by exact_mod_cast hm)))
theorem integer_step_eq_bot_of_radius_lt {z : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration z R) {m : ℤ} (hm : (R : ℤ) < m) : integerStep z m = ⊥ :=
  eq_bot_iff.2 ((z.anti (by exact_mod_cast Int.add_one_le_iff.2 hm)).trans h.2.2.le)

variable (c : IntegralOppositePair M)

def swap : IntegralOppositePair M := ⟨c.z', c.z, c.R, (cone_box_comm _ _).trans c.opposite_pairs, c.second_filtration_is_integral⟩

/-- The chosen endomorphism projecting onto the component of the specified integer grade. -/
def gradedProjector (m : ℤ) : M.toSubspaceSystem.admissibleEndomorphismAlgebra := c.exists_idempotent_of_opposite_steps.choose m

def uniformEventProb (m : ℤ) : M.W →ₗ[K] M.W := (gradedProjector c m).1
theorem grade_component_idempotent (m : ℤ) (w : M.W) : uniformEventProb c m (uniformEventProb c m w) = uniformEventProb c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_idempotent_of_opposite_steps.choose_spec.1 m)) w
theorem grade_component_other_eq_zero {l m : ℤ} (h : l ≠ m) (w : M.W) : uniformEventProb c l (uniformEventProb c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.exists_idempotent_of_opposite_steps.choose_spec.2.1 l m h)) w
theorem sum_fiber_dens_eq_one (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, uniformEventProb c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.exists_idempotent_of_opposite_steps.choose_spec.2.2.1) w
  simpa [uniformEventProb, gradedProjector, LinearMap.sum_apply] using h

private theorem grade_component_mem_step_inf (m : ℤ) (w : M.W) : uniformEventProb c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).unitSubmodule := by
  rw [← c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.1 m]
  exact mem_unit_submodule_end_image_iff.2 ⟨w, mem_unit_top w, rfl⟩
theorem grade_component_mem_step (m : ℤ) (w : M.W) : uniformEventProb c m w ∈ (integerStep c.z m).unitSubmodule := (mem_unit_inf_iff.1 (grade_component_mem_step_inf c m w)).1
theorem grade_component_mem_opposite (m : ℤ) (w : M.W) : uniformEventProb c m w ∈ (integerStep c.z' (-m)).unitSubmodule := by
  simpa [integerStep] using (mem_unit_inf_iff.1 (grade_component_mem_step_inf c m w)).2

private theorem projector_range_le_other_kernel {l m : ℤ} (h : l ≠ m) :
    endomorphismImage (c.exists_idempotent_of_opposite_steps.choose m) (⊤ : M.Sub Unit) ≤ endomorphismPreimage (gradedProjector c l) ⊥ :=
  le_of_unit_submodule_le fun _ hw => by
    obtain ⟨v, -, rfl⟩ := mem_unit_submodule_end_image_iff.1 hw
    exact mem_unit_bot_iff.2 (grade_component_other_eq_zero c h v)

variable {c} {m : ℤ} {w : M.W}
/-- Membership in an integer filtration step is equivalent to vanishing of all lower grade components. -/
theorem mem_step_iff_lower_components_zero : w ∈ (integerStep c.z m).unitSubmodule ↔ ∀ l < m, uniformEventProb c l w = 0 := by
  refine ⟨fun h l hl => mem_unit_bot_iff.1 (unit_submodule_mono (V := endomorphismPreimage (gradedProjector c l) ⊥) ?_ h), fun h => sum_fiber_dens_eq_one c w ▸ Submodule.sum_mem _ fun i _ => ?_⟩
  · rw [integerStep, c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.2.1 m]
    exact iSup₂_le fun i hi => projector_range_le_other_kernel c (by omega)
  · obtain hi | hi := lt_or_ge i m
    · simp [h i hi]
    · exact unit_submodule_mono (integer_step_antitone c.z hi) (grade_component_mem_step c i w)
/-- Membership in an opposite integer step is equivalent to vanishing of all higher grade components. -/
theorem mem_opposite_iff_upper_components_zero : w ∈ (integerStep c.z' (-m)).unitSubmodule ↔ ∀ l > m, uniformEventProb c l w = 0 := by
  refine ⟨fun h l hl => mem_unit_bot_iff.1 (unit_submodule_mono (V := endomorphismPreimage (gradedProjector c l) ⊥) ?_ h), fun h => sum_fiber_dens_eq_one c w ▸ Submodule.sum_mem _ fun i _ => ?_⟩
  · rw [integerStep, Int.cast_neg, c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.2.2.1 m]
    exact iSup₂_le fun i hi => projector_range_le_other_kernel c (by omega)
  · obtain hi | hi := lt_or_ge m i
    · simp [h i hi]
    · exact unit_submodule_mono (integer_step_antitone c.z' (neg_le_neg hi)) (grade_component_mem_opposite c i w)

/-- Equality of every grade component within the support interval implies equality of the vectors. -/
theorem eq_of_grade_components_eq {w' : M.W} (h : ∀ l, uniformEventProb c l w = uniformEventProb c l w') : w = w' :=
  (sum_fiber_dens_eq_one c w).symm.trans ((Finset.sum_congr rfl fun l _ => h l).trans (sum_fiber_dens_eq_one c w'))
theorem component_eq_zero_above_radius (h : (c.R : ℤ) < m) (w : M.W) : uniformEventProb c m w = 0 :=
  mem_unit_bot_iff.1 (integer_step_eq_bot_of_radius_lt c.int h ▸ grade_component_mem_step c m w)
theorem component_eq_zero_below_radius (h : m < -(c.R : ℤ)) (w : M.W) : uniformEventProb c m w = 0 :=
  mem_unit_bot_iff.1 (integer_step_eq_bot_of_radius_lt c.second_filtration_is_integral (m := -m) (by omega) ▸ grade_component_mem_opposite c m w)

/-- A vector lying in the next filtration step and the current opposite step must vanish. -/
theorem eq_zero_of_mem_next_and_opposite (h : w ∈ (integerStep c.z (m + 1)).unitSubmodule) (h' : w ∈ (integerStep c.z' (-m)).unitSubmodule) : w = 0 :=
  eq_of_grade_components_eq (c := c) fun l => by
    rw [map_zero]
    rcases lt_or_ge l (m + 1) with hl | hl
    exacts [mem_step_iff_lower_components_zero.1 h l hl, mem_opposite_iff_upper_components_zero.1 h' l (by omega)]
/-- Subtracting the current grade component of a step vector leaves a vector in the next filtration step. -/
theorem sub_component_mem_next_step (h : w ∈ (integerStep c.z m).unitSubmodule) : w - uniformEventProb c m w ∈ (integerStep c.z (m + 1)).unitSubmodule :=
  mem_step_iff_lower_components_zero.2 fun l hl => by
    obtain rfl | hl' := eq_or_ne l m
    · simp [grade_component_idempotent]
    · simp [grade_component_other_eq_zero c hl', mem_step_iff_lower_components_zero.1 h l (by omega)]
/-- Subtracting the current grade component of an opposite step vector leaves a vector in the preceding opposite step. -/
theorem sub_component_mem_prev_opposite (h : w ∈ (integerStep c.z' (-m)).unitSubmodule) : w - uniformEventProb c m w ∈ (integerStep c.z' (-(m - 1))).unitSubmodule :=
  mem_opposite_iff_upper_components_zero.2 fun l hl => by
    obtain rfl | hl' := eq_or_ne l m
    · simp [grade_component_idempotent]
    · simp [grade_component_other_eq_zero c hl', mem_opposite_iff_upper_components_zero.1 h l (by omega)]

theorem grade_component_eq_self_of_mem (h : w ∈ (integerStep c.z m).unitSubmodule) (h' : w ∈ (integerStep c.z' (-m)).unitSubmodule) : uniformEventProb c m w = w :=
  eq_of_grade_components_eq (c := c) fun l => by
    rcases lt_trichotomy l m with hl | rfl | hl
    · rw [grade_component_other_eq_zero c hl.ne, mem_step_iff_lower_components_zero.1 h l hl]
    · exact grade_component_idempotent c _ w
    · rw [grade_component_other_eq_zero c hl.ne', mem_opposite_iff_upper_components_zero.1 h' l hl]
theorem balanced_swap_iff {S : M.Sub Unit} : ValuedFiltration.IsSplitElement (swap c).z (swap c).z' S ↔ ValuedFiltration.IsSplitElement c.z c.z' S :=
  Iff.of_eq (congrArg (· = (0 : ℝ)) (add_comm _ _))

/-- The graded subspace is the join of its integer components obtained from consecutive steps and their opposite complements. -/
theorem graded_subspace_eq_iSup (c : IntegralOppositePair M) (S : M.Sub Unit) :
    c.localAssociatedGradedSubspace Unit S = ⨆ m : ℤ, ((S ⊓ integerStep c.z m) ⊔ integerStep c.z (m + 1)) ⊓ integerStep c.z' (-m) := by
  delta IntegralOppositePair.localAssociatedGradedSubspace
  simp only [coordinate_product_unit_const, integerStep, Int.cast_add, Int.cast_one, Int.cast_neg]

/-- The grade component of a vector belonging to both the subspace and the corresponding filtration step lies in the graded subspace. -/
theorem component_mem_graded_subspace {S : M.Sub Unit} (h : w ∈ S.unitSubmodule) (h' : w ∈ (integerStep c.z m).unitSubmodule) : uniformEventProb c m w ∈ (c.localAssociatedGradedSubspace Unit S).unitSubmodule := by
  rw [graded_subspace_eq_iSup]
  exact unit_submodule_mono (le_iSup (fun m : ℤ => ((S ⊓ integerStep c.z m) ⊔ integerStep c.z (m + 1)) ⊓ integerStep c.z' (-m)) m) (mem_unit_inf_iff.2 ⟨mem_unit_sup_iff_exists_sub.2 ⟨w, mem_unit_inf_iff.2 ⟨h, h'⟩,
    by simpa using neg_mem (sub_component_mem_next_step h')⟩, grade_component_mem_opposite c m w⟩)

end
section

def truncateAtLevel (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := coordinateProduct fun i : Fin n => s (N - i)

theorem mem_step_window_iff {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (truncateAtLevel s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).unitSubmodule := mem_coordinate_product_iff _ x

theorem step_window_mono {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    truncateAtLevel s n N ≤ truncateAtLevel s' n N' := coordinate_product_mono fun i => h i

theorem step_window_succ_le {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : truncateAtLevel s n (N + 1) ≤ truncateAtLevel s n N :=
  step_window_mono fun _ => hs (by omega)

theorem local_steps_eq_step_window (z : M.F) (R : ℕ) : integralStepWindow z R = truncateAtLevel (integerStep z) (2 * R) R := by
  simp [integralStepWindow, truncateAtLevel, integerStep]

theorem matrix_action_X_pow_one_eq_cons {n : ℕ} (x : Fin n → M.W) :
    generated_subspace_action M.W (polynomialMulMatrix (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  cases r using Fin.cases <;> simp [generated_subspace_action_apply, polynomialMulMatrix, ← pow_succ', coeff_X_pow, Fin.val_inj]

theorem matrix_action_trunc_eq_ite {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    generated_subspace_action M.W (trunc K q q') x = fun i => x (Fin.castLE h i) := by
  funext i
  rw [generated_subspace_action_apply, Finset.sum_eq_single (Fin.castLE h i)]
  · simp [trunc]
  · intro j _ hj
    simp [trunc, Fin.ext_iff] at hj ⊢
    omega
  · simp

theorem matrix_action_pi_component {e : ℕ} (j : Fin e) (x : Fin e → M.W) : generated_subspace_action M.W (tensorFunctional K e j) x () = x j := by
  simp [generated_subspace_action_apply, tensorFunctional, Fin.val_inj]

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedGradedFamily M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def rowBasisProductSubspace (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.jetFiber g n ⊓ truncateAtLevel s n N

theorem filtered_jets_le_step_window : rowBasisProductSubspace 𝔟 s g n N ≤ truncateAtLevel s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

/-- When the new initial step is trivial, increasing length and threshold gives the image under multiplication by the variable. -/
theorem filtered_jets_succ_eq_shift_image (h : s (N + 1) = ⊥) :
    rowBasisProductSubspace 𝔟 s g (n + 1) (N + 1) = (rowBasisProductSubspace 𝔟 s g n N).map (polynomialMulMatrix (X ^ 1) n (n + 1)) := by
  refine subspace_eq_of_mem_iff fun y => ?_
  simp only [rowBasisProductSubspace, mem_subspace_map, mem_subspace_inf_iff, mem_step_window_iff, ← 𝔟.jet_fiber_comap_X_pow hg n 1, mem_subspace_pullback,
    matrix_action_X_pow_one_eq_cons]
  refine ⟨fun ⟨hj, hw⟩ => ?_, fun ⟨x, ⟨hj, hw⟩, e⟩ => e ▸ ⟨hj, Fin.cases (zero_mem _) fun j => by simpa using hw j⟩⟩
  have hy := hw 0
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, h, mem_unit_bot_iff] at hy
  rw [← Fin.cons_self_tail y, hy] at hj hw ⊢
  exact ⟨_, ⟨hj, fun i => by simpa using hw i.succ⟩, rfl⟩

/-- Truncating the extended filtered jet space recovers the original space when the discarded coefficient has unrestricted filtration step. -/
theorem trunc_filtered_jets_succ (h : s (N - n) = ⊤) :
    (rowBasisProductSubspace 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = rowBasisProductSubspace 𝔟 s g n N := by
  have ht := Nat.le_succ n
  refine subspace_eq_of_mem_iff fun y => ?_
  simp only [rowBasisProductSubspace, mem_subspace_map, mem_subspace_inf_iff, mem_step_window_iff]
  rw [← 𝔟.trunc_map_jet_fiber_eq hg ht, mem_subspace_map]
  refine ⟨fun ⟨x, ⟨hx, hw⟩, e⟩ => ⟨⟨x, hx, e⟩, e ▸ fun i => by rw [matrix_action_trunc_eq_ite ht]; exact hw (Fin.castLE ht i)⟩,
    fun ⟨⟨x, hx, e⟩, hw⟩ => ⟨x, ⟨hx, Fin.lastCases (by rw [Fin.val_last, h]; trivial) fun j => ?_⟩, e⟩⟩
  have := hw j
  rwa [← e, matrix_action_trunc_eq_ite ht] at this

/-- With both boundary conditions satisfied, the rank difference between consecutive filtered jet levels equals the fiber rank. -/
theorem rank_filtered_jets_sub_eq_fiber_rank (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 s g (n + 1) N) - RankedSubspaceSystem.subspaceRank (rowBasisProductSubspace 𝔟 s g (n + 1) (N + 1)) = 𝔟.endomorphismRank := by
  have ht := Nat.le_succ n
  have hk : pullbackTensorValuation (polynomialMulMatrix (X ^ 1 : K[X]) n (n + 1)) (⊥ : M.Sub (Fin (n + 1))) = ⊥ := subspace_eq_of_mem_iff fun x => by
    simp only [mem_subspace_pullback, mem_subspace_bot_iff, matrix_action_X_pow_one_eq_cons]; simp [funext_iff, Fin.forall_fin_succ]
  have hw : pullbackTensorValuation (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ truncateAtLevel s (n + 1) N := fun x hx => by
    rw [mem_subspace_pullback, mem_subspace_bot_iff, matrix_action_trunc_eq_ite ht] at hx
    exact mem_step_window_iff.2 (Fin.lastCases (by rw [Fin.val_last, h₁]; trivial) fun j => by rw [show x (Fin.castSucc j) = 0 from congrFun hx j]; exact zero_mem _)
  have e1 := rank_eq_matrix_image_add_kernel (polynomialMulMatrix (X ^ 1) n (n + 1)) (rowBasisProductSubspace 𝔟 s g n N)
  have e2 := rank_eq_matrix_image_add_kernel (trunc K n (n + 1)) (rowBasisProductSubspace 𝔟 s g (n + 1) N)
  have e3 := rank_eq_matrix_image_add_kernel (trunc K n (n + 1)) (𝔟.jetFiber g (n + 1))
  rw [← filtered_jets_succ_eq_shift_image 𝔟 s hg h₀, hk, inf_bot_eq, subspace_rank_bot] at e1
  rw [trunc_filtered_jets_succ 𝔟 s hg h₁] at e2
  rw [𝔟.trunc_map_jet_fiber_eq hg ht, 𝔟.rank_jet_fiber hg, 𝔟.rank_jet_fiber hg] at e3
  simp only [rowBasisProductSubspace, inf_assoc, inf_eq_right.2 hw] at e1 e2 ⊢
  push_cast at e3
  linarith

end
section

/-- The singleton-row matrix with all entries one, acting by summation of the indexed vectors. -/
def sumRowMatrix (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem sum_row_matrix_apply {n : ℕ} (x : Fin n → M.W) : generated_subspace_action M.W (sumRowMatrix K n) x () = ∑ i, x i := by
  simp [generated_subspace_action_apply, sumRowMatrix]

variable (c : IntegralOppositePair M) (n : ℕ) (N : ℤ)

def diagonalEmbedding : M.Sub (Fin n) := truncateAtLevel (fun m => integerStep c.z m ⊓ integerStep c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit :=
    ((S ⊔ truncateAtLevel (integerStep c.z) n (N + 1)) ⊓ diagonalEmbedding c n N).map (sumRowMatrix K n)

/-- The sum of the grade projections of the individual coefficients at the corresponding window indices. -/
def leadingSum (x : Fin n → M.W) : M.W := ∑ i : Fin n, uniformEventProb c (N - i) (x i)

variable {c n N}

theorem proj_leading_sum (x : Fin n → M.W) (i : Fin n) : uniformEventProb c (N - i) (leadingSum c n N x) =
    uniformEventProb c (N - i) (x i) := by
  rw [leadingSum, map_sum, Finset.sum_eq_single i
    (fun j _ hj => grade_component_other_eq_zero c (fun h => hj (Fin.ext (by omega))) _) (by simp), grade_component_idempotent]

theorem lead_subspace_mono {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  subspace_map_mono _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem mem_next_step_window_iff {x : Fin n → M.W} :
    x ∈ (truncateAtLevel (integerStep c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (integerStep c.z (N - i + 1)).unitSubmodule := by
  rw [mem_step_window_iff]; simp only [add_sub_right_comm]

private theorem proj_eq_zero_of_mem_next_window {x : Fin n → M.W} (hx : x ∈ (truncateAtLevel (integerStep c.z) n (N + 1)).1) (i : Fin n) :
    uniformEventProb c (N - i) (x i) = 0 :=
  mem_step_iff_lower_components_zero.1 (mem_next_step_window_iff.1 hx i) _ (lt_add_one _)

private theorem proj_eq_self_of_mem_grade_window {d : Fin n → M.W} (hd : d ∈ (diagonalEmbedding c n N).1) (i : Fin n) :
    uniformEventProb c (N - i) (d i) = d i :=
  (mem_unit_inf_iff.1 (mem_step_window_iff.1 hd i)).elim grade_component_eq_self_of_mem

private theorem projected_mem_grade_window (x : Fin n → M.W) : (fun i : Fin n => uniformEventProb c (N - i) (x i)) ∈ (diagonalEmbedding c n N).1 :=
  mem_step_window_iff.2 fun i => mem_unit_inf_iff.2 ⟨grade_component_mem_step c _ _, grade_component_mem_opposite c _ _⟩

private theorem leading_sum_eq_sum_of_grade_window {d : Fin n → M.W} (hd : d ∈ (diagonalEmbedding c n N).1) :
    leadingSum c n N d = ∑ i, d i :=
  Finset.sum_congr rfl fun i _ => proj_eq_self_of_mem_grade_window hd i

/-- Subtracting the coordinatewise grade projections from a vector in the step window places the remainder in the next window. -/
private theorem sub_projected_mem_next_window {x : Fin n → M.W} (hx : x ∈ (truncateAtLevel (integerStep c.z) n N).1) :
    x - (fun i : Fin n => uniformEventProb c (N - i) (x i)) ∈ (truncateAtLevel (integerStep c.z) n (N + 1)).1 :=
  mem_next_step_window_iff.2 fun i => sub_component_mem_next_step (mem_step_window_iff.1 hx i)

variable {S : M.Sub (Fin n)} (hS : S ≤ truncateAtLevel (integerStep c.z) n N)
include hS

/-- Membership in the leading subspace is equivalent to being the leading sum of a vector in the original constrained space. -/
theorem mem_lead_iff_exists_leading_sum {w : M.W} : w ∈ (lead c n N S).unitSubmodule ↔ ∃ x ∈ S.1, leadingSum c n N x = w := by
  rw [lead, mem_unit_matrix_image_iff]
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun ⟨x, hx, e⟩ => ⟨_, mem_subspace_inf_iff.2 ⟨mem_subspace_sup_iff.2
    ⟨x, hx, _, neg_mem (sub_projected_mem_next_window (hS hx)), by abel⟩, projected_mem_grade_window x⟩, (sum_row_matrix_apply _).trans e⟩⟩
  obtain ⟨s, hs, u, hu, rfl⟩ := mem_subspace_sup_iff.1 hy.1
  refine ⟨s, hs, .trans ?_ ((leading_sum_eq_sum_of_grade_window hy.2).trans ((sum_row_matrix_apply _).symm.trans e))⟩
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, map_add, proj_eq_zero_of_mem_next_window hu i, add_zero]

/-- The leading subspace rank equals the original rank minus the rank of its intersection with the next step window. -/
theorem rank_lead_eq_rank_sub : RankedSubspaceSystem.subspaceRank (lead c n N S) =
    RankedSubspaceSystem.subspaceRank S - RankedSubspaceSystem.subspaceRank (M := M) (S ⊓ truncateAtLevel (integerStep c.z) n (N + 1)) := by
  rw [lead]
  set T := truncateAtLevel (integerStep c.z) n (N + 1)
  set X := (S ⊔ T) ⊓ diagonalEmbedding c n N
  have h1 := rank_eq_matrix_image_add_kernel (sumRowMatrix K n) X
  have h2 := subspace_rank_modular X T
  have h3 := subspace_rank_modular S T
  rw [show X ⊓ pullbackTensorValuation (sumRowMatrix K n) ⊥ = ⊥ from le_bot_iff.1 (subspace_le_iff_mem_imp.2 fun y hy => mem_subspace_bot_iff.2 (funext fun i => by
    have hs : ∑ j, y j = 0 := (sum_row_matrix_apply y).symm.trans (congrFun (mem_subspace_bot_iff.1 hy.2) ())
    show y i = 0
    rw [← proj_eq_self_of_mem_grade_window hy.1.2 i, ← proj_leading_sum, leading_sum_eq_sum_of_grade_window hy.1.2, hs, map_zero])),
    subspace_rank_bot] at h1
  rw [show X ⊔ T = S ⊔ T from le_antisymm (sup_le inf_le_left le_sup_right) (sup_le (subspace_le_iff_mem_imp.2 fun x hx => mem_subspace_sup_iff.2 ⟨_,
      mem_subspace_inf_iff.2 ⟨mem_subspace_sup_iff.2 ⟨x, hx, _, neg_mem (sub_projected_mem_next_window (hS hx)), by abel⟩,
        projected_mem_grade_window x⟩, _, sub_projected_mem_next_window (hS hx), by abel⟩) le_sup_right),
    show X ⊓ T = ⊥ from le_bot_iff.1 (subspace_le_iff_mem_imp.2 fun y hy => mem_subspace_bot_iff.2 (funext fun i =>
      (proj_eq_self_of_mem_grade_window hy.1.2 i).symm.trans (proj_eq_zero_of_mem_next_window hy.2 i))),
    subspace_rank_bot] at h2
  linarith
omit hS

private theorem lead_map_eq {n' : ℕ} {N' : ℤ} {A : M.Sub (Fin n)} {B : M.Sub (Fin n')} (t : Matrix (Fin n') (Fin n) K) (hB : B = A.map t)
    (hA : A ≤ truncateAtLevel (integerStep c.z) n N) (hA' : B ≤ truncateAtLevel (integerStep c.z) n' N')
    (h : ∀ x, leadingSum c n' N' (generated_subspace_action M.W t x) = leadingSum c n N x) : lead c n' N' B = lead c n N A := by
  subst hB
  refine le_antisymm (le_of_unit_submodule_le fun w hw => ?_) (le_of_unit_submodule_le fun w hw => ?_)
  · obtain ⟨_, hy, rfl⟩ := (mem_lead_iff_exists_leading_sum hA').1 hw
    obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
    exact (mem_lead_iff_exists_leading_sum hA).2 ⟨x, hx, (h x).symm⟩
  · obtain ⟨x, hx, rfl⟩ := (mem_lead_iff_exists_leading_sum hA).1 hw
    exact (mem_lead_iff_exists_leading_sum hA').2 ⟨_, mem_subspace_map.2 ⟨x, hx, rfl⟩, h x⟩

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedGradedFamily M)

/-- The leading subspace of the transformed filtered jets in the canonical window containing every supported grade. -/
def leadingFiber (g : Matrix (Fin 2) (Fin 2) K) (c : IntegralOppositePair M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (rowBasisProductSubspace 𝔟 (integerStep c.z) g (2 * c.R + 1) c.R)

private theorem filtered_jets_inf_next_window :
    rowBasisProductSubspace 𝔟 (integerStep c.z) g n N ⊓ truncateAtLevel (integerStep c.z) n (N + 1) = rowBasisProductSubspace 𝔟 (integerStep c.z) g n (N + 1) := by
  rw [rowBasisProductSubspace, rowBasisProductSubspace, inf_assoc, inf_eq_right.2 (step_window_succ_le (integer_step_antitone c.z) n N)]

variable (hg : g.det ≠ 0)
include hg

/-- The leading fiber has the same rank as the original fiber for an invertible coordinate matrix. -/
theorem rank_leading_fiber (c : IntegralOppositePair M) : RankedSubspaceSystem.subspaceRank (leadingFiber 𝔟 g c) = 𝔟.endomorphismRank := by
  rw [leadingFiber, rank_lead_eq_rank_sub (filtered_jets_le_step_window 𝔟 (integerStep c.z)), filtered_jets_inf_next_window]
  exact rank_filtered_jets_sub_eq_fiber_rank 𝔟 (integerStep c.z) hg (integer_step_eq_bot_of_radius_lt c.int (by omega)) (integer_step_eq_top_of_le_neg_radius c.int (by omega))

/-- Every jet window containing the full supported grading interval yields the canonical leading fiber. -/
theorem lead_eq_leading_fiber_of_bounds (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (rowBasisProductSubspace 𝔟 (integerStep c.z) g n N) =
    leadingFiber 𝔟 g c := by
  induction n generalizing N with
  | zero => omega
  | succ n ih =>
    rcases h₀.lt_or_eq with h | rfl
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by ring⟩
      rw [lead_map_eq _ (filtered_jets_succ_eq_shift_image 𝔟 (integerStep c.z) hg (n := n) (N := N') (integer_step_eq_bot_of_radius_lt c.int (by omega)))
        (filtered_jets_le_step_window 𝔟 _) (filtered_jets_le_step_window 𝔟 _) fun x => by
          rw [matrix_action_X_pow_one_eq_cons]; simp [leadingSum, Fin.sum_univ_succ, add_sub_add_right_eq_sub]]
      apply ih <;> omega
    · by_cases hn : n = 2 * c.R
      · subst hn
        rfl
      · rw [← lead_map_eq _ (trunc_filtered_jets_succ 𝔟 (integerStep c.z) hg (n := n) (N := c.R) (integer_step_eq_top_of_le_neg_radius c.int (by omega))).symm
          (filtered_jets_le_step_window 𝔟 _) (filtered_jets_le_step_window 𝔟 _) fun y => by
            rw [matrix_action_trunc_eq_ite (Nat.le_succ n), leadingSum, leadingSum, Fin.sum_univ_castSucc, Fin.val_last,
              component_eq_zero_below_radius (m := c.R - n) (by omega), add_zero]; rfl]
        apply ih <;> omega

end
section

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : SaturatedGradedFamily M}

/-- A graded piece consists of the coordinate values of constrained lifts modulo the next filtration step. -/
theorem mem_graded_piece_iff {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.shiftedMeet g z R j).unitSubmodule ↔ ∃ x ∈ (𝔟.jetFiber g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (integerStep z (R - i + if i < j then 1 else 0)).unitSubmodule) ∧
        w - x j ∈ (integerStep z (R - j + 1)).unitSubmodule := by
  unfold SaturatedGradedFamily.shiftedMeet
  simp only [mem_unit_sup_iff_exists_sub, mem_unit_matrix_image_iff, mem_subspace_inf_iff, mem_coordinate_product_iff, mem_iff_apply_unit_mem, matrix_action_pi_component, integerStep, Fin.lt_def, ← and_assoc, exists_exists_and_eq_and]
  push_cast
  rfl


theorem graded_piece_le_filtration_step (𝔟 : SaturatedGradedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.shiftedMeet g z R j ≤ integerStep z (R - j) := by
  refine le_of_unit_submodule_le fun w hw => ?_
  obtain ⟨x, -, hx, hw⟩ := mem_graded_piece_iff.1 hw
  have h := add_mem (by simpa using hx j) (unit_submodule_mono (integer_step_antitone z (by omega : (R : ℤ) - j ≤ R - j + 1)) hw)
  rwa [add_sub_cancel] at h

/-- Specialization is the supremum of the graded pieces intersected with the corresponding opposite steps. -/
theorem cell_specialization_eq_iSup (𝔟 : SaturatedGradedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : IntegralOppositePair M) :
    𝔟.gradedJetEvaluation g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.shiftedMeet g c.z c.R j ⊓ integerStep c.z' (-(c.R - j)) := by
  simp [SaturatedGradedFamily.gradedJetEvaluation, integerStep]

variable {c : IntegralOppositePair M}

/-- Membership in the filtered image is equivalent to admitting a lift with the specified step constraints. -/
theorem mem_filtered_image_iff {w : M.W} : w ∈ (leadingFiber 𝔟 g c).unitSubmodule ↔ ∃ x ∈ (𝔟.jetFiber g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (integerStep c.z (c.R - i)).unitSubmodule) ∧ leadingSum c _ c.R x = w := by
  rw [leadingFiber, mem_lead_iff_exists_leading_sum (filtered_jets_le_step_window 𝔟 _)]
  simp only [rowBasisProductSubspace, mem_subspace_inf_iff, mem_step_window_iff, and_assoc]

private theorem graded_inf_le_swapped_retract (j : Fin (2 * c.R + 1)) :
    𝔟.shiftedMeet g c.z c.R j ⊓ integerStep c.z' (-(c.R - j)) ≤ (swap c).localAssociatedGradedSubspace Unit (leadingFiber 𝔟 g c) := by
  rw [graded_subspace_eq_iSup]
  dsimp only [swap]
  refine le_iSup_of_le (-((c.R : ℤ) - j)) (le_of_unit_submodule_le fun w hw => ?_)
  obtain ⟨hwc, hw'⟩ := mem_unit_inf_iff.1 hw
  obtain ⟨x, hx, hi, hxj⟩ := mem_graded_piece_iff.1 hwc
  have statusFlagWeight : leadingSum c _ c.R x ∈ (integerStep c.z' (-(c.R - j))).unitSubmodule := Submodule.sum_mem _ fun i _ => by
    by_cases hij : i < j
    · simp [mem_step_iff_lower_components_zero.1 (by simpa [hij] using hi i : x i ∈ (integerStep c.z (c.R - i + 1)).unitSubmodule) (c.R - i) (by omega)]
    · rw [Fin.lt_def] at hij
      exact unit_submodule_mono (integer_step_antitone c.z' (by omega)) (grade_component_mem_opposite c _ _)
  have hProjectionEq : uniformEventProb c (c.R - j) (leadingSum c _ c.R x) = w := by
    have h := mem_step_iff_lower_components_zero.1 hxj (c.R - j) (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [proj_leading_sum, ← h, grade_component_eq_self_of_mem (unit_submodule_mono (graded_piece_le_filtration_step 𝔟 g c.z j) hwc) hw']
  refine mem_unit_inf_iff.2 ⟨mem_unit_sup_iff_exists_sub.2 ⟨_, mem_unit_inf_iff.2 ⟨mem_filtered_image_iff.2 ⟨x, hx, fun i =>
    unit_submodule_mono (integer_step_antitone c.z (by split_ifs <;> omega)) (hi i), rfl⟩, statusFlagWeight⟩, ?_⟩, ?_⟩
  · rw [show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
    simpa [hProjectionEq] using neg_mem (sub_component_mem_prev_opposite statusFlagWeight)
  · rw [neg_neg]
    exact unit_submodule_mono (graded_piece_le_filtration_step 𝔟 g c.z j) hwc

private theorem swapped_retract_le_specialization : (swap c).localAssociatedGradedSubspace Unit (leadingFiber 𝔟 g c) ≤ 𝔟.gradedJetEvaluation g c := by
  rw [graded_subspace_eq_iSup, cell_specialization_eq_iSup]
  refine iSup_le fun m => ?_
  dsimp only [swap]
  rcases lt_or_ge (c.R : ℤ) m with hm | hm
  · rw [integer_step_eq_bot_of_radius_lt c.second_filtration_is_integral hm, integer_step_eq_bot_of_radius_lt c.second_filtration_is_integral (by omega)]
    simp
  rcases lt_or_ge m (-c.R) with hm' | hm'
  · rw [integer_step_eq_bot_of_radius_lt c.int (by omega : (c.R : ℤ) < -m)]
    simp
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * c.R + 1), ((j : ℕ) : ℤ) = m + c.R :=
    ⟨⟨(m + c.R).toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  refine le_iSup_of_le j (le_of_unit_submodule_le fun w hw => ?_)
  obtain ⟨v, hv, hwv⟩ := mem_unit_sup_iff_exists_sub.1 hw.1
  obtain ⟨x, hx, hUniformPointwiseBound, rfl⟩ := mem_filtered_image_iff.1 hv.1
  have hImageInOppositeStep : leadingSum c _ c.R x ∈ (integerStep c.z' (-(c.R - j))).unitSubmodule := by
    rw [show -((c.R : ℤ) - j) = m by omega]; exact (mem_unit_inf_iff.1 hv).2
  refine mem_unit_inf_iff.2 ⟨mem_graded_piece_iff.2 ⟨x, hx, fun i => ?_, ?_⟩, ?_⟩
  · split_ifs with hij
    · have h0 : uniformEventProb c (c.R - i) (x i) = 0 :=
        (proj_leading_sum x i).symm.trans (mem_opposite_iff_upper_components_zero.1 hImageInOppositeStep _ (by rw [Fin.lt_def] at hij; omega))
      simpa [h0] using sub_component_mem_next_step (hUniformPointwiseBound i)
    · simpa using hUniformPointwiseBound i
  · refine mem_step_iff_lower_components_zero.2 fun l hl => ?_
    rw [map_sub, sub_eq_zero]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [mem_step_iff_lower_components_zero.1 hw.2 l (by omega), mem_step_iff_lower_components_zero.1 (hUniformPointwiseBound j) l hl]
    · have h1 := mem_opposite_iff_upper_components_zero.1 (show w - leadingSum c _ c.R x ∈ (integerStep c.z' (-((c.R : ℤ) - j - 1))).unitSubmodule by
        rwa [show -((c.R : ℤ) - j - 1) = m + 1 by omega]) (c.R - j) (by omega)
      rwa [map_sub, sub_eq_zero, proj_leading_sum] at h1
  · rw [show -((c.R : ℤ) - j) = m by omega]
    simpa using add_mem (mem_unit_inf_iff.1 hv).2 (unit_submodule_mono (integer_step_antitone c.z' (by omega : m ≤ m + 1)) hwv)


/-- Cell specialization equals the swapped cell retraction of the filtered image. -/
theorem cell_specialization_eq_swapped_retract (𝔟 : SaturatedGradedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : IntegralOppositePair M) :
    𝔟.gradedJetEvaluation g c = (swap c).localAssociatedGradedSubspace Unit (leadingFiber 𝔟 g c) :=
  le_antisymm (by rw [cell_specialization_eq_iSup]; exact iSup_le graded_inf_le_swapped_retract) swapped_retract_le_specialization

/-- For an invertible coordinate matrix, cell specialization preserves rank. -/
theorem rank_cell_specialization (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) (c : IntegralOppositePair M) : RankedSubspaceSystem.subspaceRank (𝔟.gradedJetEvaluation g c) = 𝔟.endomorphismRank := by
  rw [cell_specialization_eq_swapped_retract, IntegralOppositePair.associated_graded_rank_eq, rank_leading_fiber 𝔟 hg]

/-- Specialization is compatible with the two filtrations of the cell. -/
theorem cell_specialization_compatible (𝔟 : SaturatedGradedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : IntegralOppositePair M) :
    ValuedFiltration.IsSplitElement c.z c.z' (𝔟.gradedJetEvaluation g c) := by
  rw [cell_specialization_eq_swapped_retract]
  exact balanced_swap_iff.1 ((swap c).associated_graded_compatible _)


end
section

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem cell_specialization_mono {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟 ≤ upperGradedFamily) (g : Matrix (Fin 2) (Fin 2) K) (c : IntegralOppositePair M) :
    𝔟.gradedJetEvaluation g c ≤ upperGradedFamily.gradedJetEvaluation g c := by
  unfold SaturatedGradedFamily.gradedJetEvaluation SaturatedGradedFamily.shiftedMeet
  exact iSup_mono fun j => inf_le_inf_right _ <| sup_le_sup_right
    (subspace_map_mono _ (inf_le_inf_right _ (SaturatedGradedFamily.jet_fiber_mono h g _))) _

private theorem product_subspace_map_coordinate {n : ℕ} (A : Fin n → M.Sub Unit) (j : Fin n) :
    (coordinateProduct A).map (tensorFunctional K n j) = A j := by
  refine le_antisymm (le_of_unit_submodule_le fun w hw => ?_) (le_of_unit_submodule_le fun w hw => ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_unit_matrix_image_iff.1 hw
    rw [matrix_action_pi_component]; exact (mem_coordinate_product_iff A x).1 hx j
  · refine mem_unit_matrix_image_iff.2
      ⟨Pi.single j w, (mem_coordinate_product_iff A _).2 fun i => ?_, by rw [matrix_action_pi_component, Pi.single_eq_same]⟩
    obtain rfl | hi := eq_or_ne i j
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]; exact zero_mem _

/-- Specializing a constant family gives the cell retraction of its constant subspace. -/
theorem cell_specialization_const (hg : g.det ≠ 0) (c : IntegralOppositePair M) (S : M.Sub Unit) : (SaturatedGradedFamily.const S).gradedJetEvaluation g c =
    c.localAssociatedGradedSubspace Unit S := by
  set f : ℤ → M.Sub Unit := fun m => ((S ⊓ integerStep c.z m) ⊔ integerStep c.z (m + 1)) ⊓ integerStep c.z' (-m) with hf
  have hcell (j : Fin (2 * c.R + 1)) : (SaturatedGradedFamily.const S).shiftedMeet g c.z c.R j ⊓ integerStep c.z' (-(c.R - j)) =
      f (c.R - j) := by
    unfold SaturatedGradedFamily.shiftedMeet
    rw [SaturatedGradedFamily.jet_fiber_const S hg, coordinate_product_inf, product_subspace_map_coordinate]
    simp [hf, integerStep]
  rw [cell_specialization_eq_iSup, graded_subspace_eq_iSup, iSup_congr hcell]
  refine le_antisymm (iSup_le fun j => le_iSup f _) (iSup_le fun m => ?_)
  by_cases hm : -(c.R : ℤ) ≤ m ∧ m ≤ c.R
  · refine le_iSup_of_le ⟨(c.R - m).toNat, by omega⟩ (le_of_eq (congrArg f ?_))
    simp; omega
  · rcases not_and_or.1 hm with hm | hm
    · simp only [hf]; rw [integer_step_eq_bot_of_radius_lt c.second_filtration_is_integral (by omega)]; simp
    · simp only [hf]; rw [integer_step_eq_bot_of_radius_lt c.int (by omega), integer_step_eq_bot_of_radius_lt c.int (by omega)]; simp

section Cells
variable {c c' : IntegralOppositePair M} {m : ℤ} (hz : c'.z = c.z.translateLevels m) (hz' : c'.z' = c.z'.translateLevels (-m))
include hz hz'

omit hz' in
private theorem forward_step_eq_of_shift (k : ℤ) : integerStep c'.z k = integerStep c.z (k - m) := by
  simp [integerStep, hz, ValuedFiltration.step_translate_levels]

omit hz in
private theorem opposite_step_eq_of_shift (k : ℤ) : integerStep c'.z' k = integerStep c.z' (k + m) := by
  simp [integerStep, hz', ValuedFiltration.step_translate_levels]

omit hz hz' in
private theorem step_product_eq_of_index_eq {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ}
    (h : ∀ i : ℕ, s (N - i) = s' (N' - i)) :
    truncateAtLevel s n N = truncateAtLevel s' n N' :=
  congrArg coordinateProduct (funext fun i => h i)

theorem swapped_cell_retract_eq_of_shifts (S : M.Sub Unit) : (swap c').localAssociatedGradedSubspace Unit S = (swap c).localAssociatedGradedSubspace Unit S := by
  rw [graded_subspace_eq_iSup, graded_subspace_eq_iSup]
  refine (Equiv.addRight m).iSup_congr fun k => ?_
  simp only [swap, Equiv.coe_addRight, forward_step_eq_of_shift hz, opposite_step_eq_of_shift hz']
  ring_nf

theorem cell_specialization_eq_of_shifts (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) : 𝔟.gradedJetEvaluation g c' = 𝔟.gradedJetEvaluation g c := by
  have h : leadingFiber 𝔟 g c' = leadingFiber 𝔟 g c := by
    obtain ⟨n, N, h₀, h₁, h₂, h₃⟩ : ∃ (n : ℕ) (N : ℤ), (c'.R : ℤ) ≤ N ∧ N + c'.R < n ∧ (c.R : ℤ) ≤ N - m ∧ N - m + c.R < n :=
      ⟨2 * (c'.R + c.R + m.natAbs) + 1, c'.R + c.R + m.natAbs, by omega, by omega, by omega, by omega⟩
    rw [← lead_eq_leading_fiber_of_bounds 𝔟 hg h₀ h₁, ← lead_eq_leading_fiber_of_bounds 𝔟 hg h₂ h₃]
    have e (k : ℤ) : truncateAtLevel (integerStep c'.z) n k = truncateAtLevel (integerStep c.z) n (k - m) :=
      step_product_eq_of_index_eq fun i => by rw [forward_step_eq_of_shift hz, sub_right_comm]
    have e₃ : diagonalEmbedding c' n N = diagonalEmbedding c n (N - m) :=
      step_product_eq_of_index_eq fun i => by simp only [forward_step_eq_of_shift hz, opposite_step_eq_of_shift hz']; ring_nf
    unfold lead rowBasisProductSubspace; rw [e, e, e₃, add_sub_right_comm]
  simp only [cell_specialization_eq_swapped_retract, h, swapped_cell_retract_eq_of_shifts hz hz']
end Cells

theorem cell_specialization_eq_of_steps_eq (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) {c c' : IntegralOppositePair M} (hz : c'.z = c.z)
    (hz' : c'.z' = c.z') :
    𝔟.gradedJetEvaluation g c' = 𝔟.gradedJetEvaluation g c :=
  cell_specialization_eq_of_shifts (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟


section
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem triangular_action_sub_diag_mem (h : ∀ k < i, y k ∈ U) : generated_subspace_action M.W T y i - T i i • y i ∈ U := by
  rw [generated_subspace_action_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  exact U.sum_mem fun k hk => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (U.smul_mem _ <| h k ·) fun hk => by simp [hT i k hk]

private theorem triangular_action_mem (h : ∀ k ≤ i, y k ∈ U) : generated_subspace_action M.W T y i ∈ U := by
  simpa using U.add_mem (triangular_action_sub_diag_mem hT fun k hk => h k hk.le) (U.smul_mem (T i i) (h i le_rfl))
end

private theorem sym_power_apply_of_lower_triangular {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    homogeneousSubstitutionMatrix τ e i k = if (k : ℕ) ≤
        i then τ 0 0 ^ (k : ℕ) * (rowLinearPolynomial τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  have hl : rowLinearPolynomial τ 0 = C (τ 0 0) * X := by simp [rowLinearPolynomial, h]
  simp only [homogeneousSubstitutionMatrix, hl, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem graded_piece_lower_triangular_mul_le {u v : Matrix (Fin 2) (Fin 2) K} {b : K} (hg : u.det ≠ 0) (hv : v.det ≠ 0) (hvu : v 0 = b • u 0)
    (𝔟 : SaturatedGradedFamily M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.shiftedMeet v z R j ≤ 𝔟.shiftedMeet u z R j := by
  obtain ⟨τ, h, rfl⟩ : ∃ τ : Matrix (Fin 2) (Fin 2) K, τ 0 1 = 0 ∧ v = τ * u := ⟨v * u⁻¹, by
    simp_rw [Matrix.mul_apply, congrFun hvu, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hg.isUnit]
    simp, (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm⟩
  have hτ := hv
  simp [Matrix.det_fin_two, h] at hτ
  refine sup_le ?_ le_sup_right
  have hmono := 𝔟.chart_trunc_images_monotone hv (2 * R + 1)
  rw [SaturatedGradedFamily.jetFiber, inf_comm, NormalizedCompleteValuedLattice.inf_iSup_eq_of_directed hmono.directed_le, matrix_map_iSup]
  refine iSup_le fun e => (subspace_map_mono _ (inf_le_inf_left _ (hmono (Nat.le_add_right e (2 * R + 1))))).trans (le_of_unit_submodule_le fun w hw => ?_)
  have hE : 2 * R + 1 ≤ e + (2 * R + 1) := le_add_self
  obtain ⟨x, ⟨hxD, a, ha, rfl⟩, rfl⟩ := mem_unit_matrix_image_iff.1 hw
  set T := homogeneousSubstitutionMatrix τ (e + (2 * R + 1))
  replace ha : generated_subspace_action M.W (homogeneousSubstitutionMatrix u _) (generated_subspace_action M.W T a) ∈ (𝔟.b _).1 := by rwa [generated_action_apply_apply_eq_mul, ← homogeneous_substitution_matrix_mul]
  have hT : ∀ i k, i < k → T i k = 0 := fun i k hik => by simp [T, sym_power_apply_of_lower_triangular h, not_le.2 hik]
  set c := T (Fin.castLE hE j) (Fin.castLE hE j)
  have hc : c ≠ 0 := by simp [c, T, sym_power_apply_of_lower_triangular h, coeff_zero_eq_eval_zero, rowLinearPolynomial, hτ]
  rw [matrix_action_trunc_eq_ite hE] at hxD
  have hlev : ∀ k i : ℕ, k ≤ i → (R - i + if i < j then 1 else 0 : ℝ) ≤ R - k + if k < j then 1 else 0 := fun k i hki => by
    have : (k : ℝ) ≤ i := Nat.cast_le.2 hki
    split_ifs <;> linarith
  have hB : generated_subspace_action M.W T a (Fin.castLE hE j) - c • a (Fin.castLE hE j) ∈ (z.step (R - j + 1)).unitSubmodule :=
    triangular_action_sub_diag_mem hT fun k (hk : (k : ℕ) < j) => by
      have := (mem_coordinate_product_iff _ _).1 hxD ⟨k, hk.trans j.2⟩
      simp only [hk, ↓reduceIte] at this
      exact unit_submodule_mono (z.anti (by gcongr)) this
  unfold SaturatedGradedFamily.shiftedMeet
  rw [matrix_action_pi_component, matrix_action_trunc_eq_ite hE]
  refine mem_unit_sup_iff_exists_sub.2 ⟨_, mem_unit_matrix_image_iff.2 ⟨_, ⟨Submodule.smul_mem _ c⁻¹ (subspace_le_iff_coe_le.1 (le_iSup (fun e => ((𝔟.b e).pullbackTensorValuation (homogeneousSubstitutionMatrix u e)).map (trunc K _ e)) (e + (2 * R + 1)))
    (mem_subspace_map.2 ⟨_, mem_subspace_pullback.2 ha, rfl⟩)), (mem_coordinate_product_iff _ _).2 fun i => Submodule.smul_mem _ c⁻¹ (mem_iff_apply_unit_mem.2 ?_)⟩, rfl⟩, ?_⟩
  · rw [matrix_action_trunc_eq_ite hE]
    exact triangular_action_mem hT fun k hk => unit_submodule_mono (z.anti (hlev k i hk)) ((mem_coordinate_product_iff _ _).1 hxD ⟨k, lt_of_le_of_lt hk i.2⟩)
  convert Submodule.smul_mem _ (-c⁻¹) hB using 1
  simp [matrix_action_pi_component, matrix_action_trunc_eq_ite hE, smul_sub, smul_smul, hc]
  abel

/-- Cell specialization depends only on the projective class of the first row of the invertible coordinate matrix. -/
theorem specialization_eq_of_first_row_smul (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : SaturatedGradedFamily M) (c : IntegralOppositePair M) : 𝔟.gradedJetEvaluation g' c = 𝔟.gradedJetEvaluation g c :=
  eq_of_le_of_rank_ge (iSup_mono fun j => inf_le_inf_right _ (graded_piece_lower_triangular_mul_le hg hg' h 𝔟 c.z j))
    (by rw [rank_cell_specialization hg, rank_cell_specialization hg'])

section
variable {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)

private theorem hom_app_coordinate_product {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (coordinateProduct A) = coordinateProduct (M := N) fun j => φ.app Unit (A j) := by
  simp only [coordinateProduct, ← Finset.inf_univ_eq_iInf, SubspaceSystem.Hom.subspace_hom_app_finset_inf]
  exact Finset.inf_congr rfl fun j _ => φ.app_pullback_eq _ _

/-- Cell specialization commutes with rank preserving morphisms. -/
theorem cell_specialization_hom (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) (c : IntegralOppositePair M)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) (c' : IntegralOppositePair N)
    (hz : c'.z = RankedSubspaceSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = RankedSubspaceSystem.mapFiltration φ hφ c.z') :
    (𝔟.hom φ).gradedJetEvaluation g c' = φ.app Unit (𝔟.gradedJetEvaluation g c) := by
  rw [cell_specialization_eq_of_steps_eq hg _ (c := ⟨_, _, c.R, opposite_map_filtration φ hφ c.opposite_pairs,
    fun a => by simp [c.int.1 a], by simp [c.int.2.1], by simp [c.int.2.2]⟩) hz hz']
  simp only [SaturatedGradedFamily.gradedJetEvaluation, ← Finset.sup_univ_eq_iSup, SubspaceSystem.Hom.subspace_hom_app_finset_sup, SaturatedGradedFamily.shiftedMeet,
    φ.subspace_hom_app_inf, φ.subspace_hom_app_sup, φ.app_map_eq, hom_app_coordinate_product, SaturatedGradedFamily.hom_jet_fiber _ φ hφ, map_filtration_step]
end

private theorem replicated_step_at_div_index {z : M.F} {R : ℕ} (hz : IsBoundedIntegralFiltration z R) {q : ℕ} (hq : 0 < q) {k : ℤ} (a : ℤ)
    (h₁ : q * (a - 1) < k := by (try split_ifs) <;> push_cast <;> linarith)
    (h₂ : k ≤ q * a := by (try split_ifs) <;> push_cast <;> linarith) :
    integerStep ((q : ℝ≥0) • z) k = integerStep z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : ⌈(k : ℝ) / q⌉ = a := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hq', div_le_iff₀ hq']
    norm_cast
    constructor <;> linarith
  rw [integerStep, integerStep, ValuedFiltration.smul_filtration_step (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1 (_ / _), ha]

private theorem stride_sample_mem_of_mem_pull (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (GradedSubspaceFamily.pull q (𝔟.jetFiber g) _).1)
    (hf : ∀ i : Fin (2 * R + 1), q * (i : ℕ) < 2 * (q * R) + 1) : (fun i => x ⟨_, hf i⟩) ∈ (𝔟.jetFiber g (2 * R + 1)).1 := by
  have hn : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    ring_nf
    omega
  rw [← 𝔟.trunc_map_jet_fiber_eq hg hn]
  refine ⟨_, (iInf_le _ ⟨0, hq⟩ : GradedSubspaceFamily.pull q (𝔟.jetFiber g) _ ≤ _) hx, funext fun i => ?_⟩
  rw [matrix_action_trunc_eq_ite hn]
  simp only [generated_subspace_action_apply, residueCoordinateMatrix]
  rw [Finset.sum_eq_single (⟨_, hf i⟩ : Fin (2 * (q * R) + 1)) (fun k _ hk => by simp [show (k : ℕ) ≠ q * i from fun e => hk (Fin.ext e)]) (by simp)]
  simp

/-- Specializing a pulled family in a scaled cell agrees with specialization at the forward image of the point. -/
theorem cell_specialization_pull (𝔟 : SaturatedGradedFamily M) (c : IntegralOppositePair M) (Λ : IsAdmissibleReindexing K) (s : OnePoint K) :
    (𝔟.pull Λ).gradedJetEvaluation (projectiveChartMatrix s) (c.smul Λ.q) = 𝔟.gradedJetEvaluation (projectiveChartMatrix (Λ.up 1 s)) c := by
  have hg (t : OnePoint K) : (projectiveChartMatrix t).det ≠ 0 := by simp [projective_chart_det_eq_one]
  have hq := Λ.q_pos
  refine eq_of_le_of_rank_ge ?_ (by rw [rank_cell_specialization (hg _), rank_cell_specialization (hg _), (𝔟.frobenius_pull_degree_defect Λ).1])
  rw [cell_specialization_eq_iSup, cell_specialization_eq_iSup]
  refine iSup_le fun j => le_of_unit_submodule_le fun w hw => ?_
  obtain ⟨hw, hs⟩ := mem_unit_inf_iff.1 hw
  obtain ⟨x, hx, hxi, hxj⟩ := mem_graded_piece_iff.1 hw
  have h1 := unit_submodule_mono (graded_piece_le_filtration_step _ _ _ j) hw
  dsimp only [IntegralOppositePair.smul] at hxj hs h1
  rw [SaturatedGradedFamily.frobenius_pull_jet_fiber] at hx
  obtain ⟨j', r, hr, hj⟩ : ∃ j' r, r < Λ.q ∧ (j : ℕ) = Λ.q * j' + r :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have hj' : j' < 2 * c.R + 1 := by
      have := j.2
      simp only [IntegralOppositePair.smul, hj] at this
      nlinarith
    have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * (i : ℕ) < 2 * (Λ.q * c.R) + 1 := fun i => by nlinarith [i.2]
    apply unit_submodule_mono (le_iSup _ (⟨j', hj'⟩ : Fin (2 * c.R + 1)))
    refine mem_unit_inf_iff.2 ⟨mem_graded_piece_iff.2 ⟨_, stride_sample_mem_of_mem_pull (hg _) 𝔟 hq hx hf, fun i => ?_, ?_⟩, ?_⟩
    · have key : ⟨_, hf i⟩ < j ↔ i < ⟨j', hj'⟩ := by simp [Fin.lt_def, hj, hq]
      have := hxi ⟨_, hf i⟩
      simp only [key] at this
      dsimp only [IntegralOppositePair.smul] at this
      rwa [replicated_step_at_div_index c.int hq (c.R - i + if i < ⟨j', hj'⟩ then 1 else 0)] at this
    · simp only [show (⟨Λ.q * j', hf ⟨j', hj'⟩⟩ : Fin (2 * (Λ.q * c.R) + 1)) = j from Fin.ext (by simp [hj])]
      rwa [replicated_step_at_div_index c.int hq (c.R - j' + 1)] at hxj
    · rwa [replicated_step_at_div_index c.second_filtration_is_integral hq (-(c.R - j'))] at hs
  · rw [replicated_step_at_div_index c.int hq (c.R - j' - 1 + 1)] at h1
    rw [replicated_step_at_div_index c.second_filtration_is_integral hq (-(c.R - j' - 1))] at hs
    exact eq_zero_of_mem_next_and_opposite h1 hs ▸ zero_mem _

end
section

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) (c : IntegralOppositePair M)

theorem integral_map_rank_hom {y : M.F} {S : ℕ} (hy : IsBoundedIntegralFiltration y S) : IsBoundedIntegralFiltration (c.inducedRankedMorphism.actOnFiltration2 y) S := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [RankPreservingSubspaceMorphism.filtration_action_step2]
  · rw [← hy.1 a]
  · rw [hy.2.1]; exact c.inducedRankedMorphism.image_top_eq_top Unit
  · rw [hy.2.2]; exact c.associated_graded_bot Unit

variable {n : ℕ} {N L : ℤ}

private theorem rank_of_cell_compatible_subspace {U : M.Sub Unit} (hU : ValuedFiltration.IsSplitElement c.z c.z' U) :
    subspaceRank (leadingFiber 𝔟 g c ⊓ U) ≤ subspaceRank (𝔟.gradedJetEvaluation g c ⊓ U) := by
  rw [← (swap c).associated_graded_rank_eq Unit, cell_specialization_eq_swapped_retract]
  refine subspace_rank_mono (le_inf ((swap c).associated_graded_monotone Unit inf_le_left) ?_)
  exact ((swap c).associated_graded_monotone Unit inf_le_right).trans ((swap c).associated_graded_eq_of_compatible (balanced_swap_iff.2 hU)).le

omit hg in
private theorem step_product_le_of_cutoff_gap {y y' : M.F} {S S' : ℕ} (hy : IsBoundedIntegralFiltration y S) (hy' : IsBoundedIntegralFiltration y' S')
    {N' : ℤ} (h : N' + S + S' ≤ N) : truncateAtLevel (integerStep y) n N ≤ truncateAtLevel (integerStep y') n N' :=
  step_window_mono fun i => by
    rcases le_or_gt (N' - i) (-S') with h' | h'
    · simp [integer_step_eq_top_of_le_neg_radius hy' h']
    · simp [integer_step_eq_bot_of_radius_lt hy (show (S : ℤ) < N - i by omega)]

include hg

/-- Within the allowed index range, shifting the cutoff decreases rank by the shift length times the family rank. -/
private theorem rank_drop_over_shift_eq_mul (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    subspaceRank (rowBasisProductSubspace 𝔟 (integerStep c.z) g n N) - subspaceRank (rowBasisProductSubspace 𝔟 (integerStep c.z) g n (N + D)) = D * 𝔟.endomorphismRank := by
  induction D with
  | zero => simp
  | succ D ih =>
    push_cast at h₁ ⊢
    have := rank_lead_eq_rank_sub (filtered_jets_le_step_window 𝔟 (integerStep c.z) (g := g) (n := n) (N := N + D))
    rw [filtered_jets_inf_next_window, lead_eq_leading_fiber_of_bounds 𝔟 hg (c := c) (n := n) (N := N + D) (by omega) (by omega), rank_leading_fiber 𝔟 hg] at this
    rw [← add_assoc]
    linarith [ih (by omega)]

private theorem rank_cell_leading_piece (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    subspaceRank (rowBasisProductSubspace 𝔟 (integerStep y) g n L ⊓ truncateAtLevel (integerStep c.z) n N) -
        subspaceRank (rowBasisProductSubspace 𝔟 (integerStep y) g n L ⊓ truncateAtLevel (integerStep c.z) n (N + 1)) ≤
      subspaceRank (𝔟.gradedJetEvaluation g c ⊓ integerStep (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') (L - N)) := by
  rw [← inf_eq_right.2 (step_window_succ_le (integer_step_antitone _) n N), ← inf_assoc, ← rank_lead_eq_rank_sub inf_le_right]
  refine (subspace_rank_mono (le_inf ?_ ?_)).trans (rank_of_cell_compatible_subspace 𝔟 c (c.opposite_pairs.is_split_along_box (fun a => by
    rw [RankPreservingSubspaceMorphism.filtration_action_step2]; exact c.associated_graded_compatible _) c.opposite_pairs.is_split_along_opposite_right _))
  · rw [← lead_eq_leading_fiber_of_bounds 𝔟 hg h₀ h₁]
    exact lead_subspace_mono (inf_le_inf_right _ inf_le_left)
  · refine le_of_unit_submodule_le fun v hv => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_lead_iff_exists_leading_sum inf_le_right).1 hv
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := ValuedFiltration.step_inf_le_box_step_add (c.inducedRankedMorphism.actOnFiltration2 y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = ((L - N : ℤ) : ℝ) by push_cast; ring] at h
    exact unit_submodule_mono h ⟨component_mem_graded_subspace (mem_step_window_iff.1 hx.1.2 i) (mem_step_window_iff.1 hx.2 i), grade_component_mem_opposite c _ _⟩

/-- For an integrally bounded filtration, the local pairing difference is bounded by the pairing with the cell specialization. -/
theorem pairing_sub_le_of_bounded_steps {y : M.F} {S : ℕ} (hy : IsBoundedIntegralFiltration y S) :
    𝔟.asymptoticJetPairing g y - 𝔟.asymptoticJetPairing g c.z ≤ conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') := by
  set D := S + c.R + 1 with hD
  set T := D + c.R + 1 with hT
  set φ := 𝔟.gradedJetEvaluation g c
  set w := c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z'
  have hw : IsBoundedIntegralFiltration w D := ((integral_map_rank_hom c hy).box c.second_filtration_is_integral).mono (by omega)
  have level_pairing_eq_scaled_value : ∀ {x : M.F} {P : ℕ}, IsBoundedIntegralFiltration x P → P ≤ T →
      𝔟.asymptoticJetPairing g x = subspaceRank (rowBasisProductSubspace 𝔟 (integerStep x) g (2 * T) T) - T * 𝔟.endomorphismRank := fun hx hP => by
    rw [SaturatedGradedFamily.slope_pairing_eq_at_cutoff hg 𝔟 (hx.mono hP), SaturatedGradedFamily.finiteJetPairing, local_steps_eq_step_window]; rfl
  rw [level_pairing_eq_scaled_value hy (by omega), level_pairing_eq_scaled_value c.int (by omega)]
  set f : ℕ → ℝ := fun k =>
    subspaceRank (rowBasisProductSubspace 𝔟 (integerStep y) g (2 * T) T ⊓ truncateAtLevel (integerStep c.z) (2 * T) ((T : ℤ) - D + k))
  have hObjectiveNonneg : f 0 = subspaceRank (rowBasisProductSubspace 𝔟 (integerStep y) g (2 * T) T) := by
    simp only [f, Nat.cast_zero, add_zero, inf_eq_left.2 ((filtered_jets_le_step_window 𝔟 (integerStep y)).trans
      (step_product_le_of_cutoff_gap hy c.int (N := T) (N' := T - D) (by omega)))]
  have basisIndexFintype : f (2 * D) = subspaceRank (rowBasisProductSubspace 𝔟 (integerStep c.z) g (2 * T) (T + D)) := by
    simp only [f, rowBasisProductSubspace]
    rw [inf_assoc, show (T : ℤ) - D + ((2 * D : ℕ) : ℤ) = T + D by push_cast; ring,
      inf_eq_right.2 (step_product_le_of_cutoff_gap c.int hy (by omega))]
  have binomialLayer : ∀ k ∈ Finset.range (2 * D),
      f k - f (k + 1) ≤ subspaceRank (φ ⊓ w.step ((D : ℝ) - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := rank_cell_leading_piece hg 𝔟 c (n := 2 * T) (N := (T : ℤ) - D + k) (L := T) y (by omega)
      (by push_cast; omega)
    simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rwa [integerStep, show (((T : ℤ) - (T - D + k) : ℤ) : ℝ) = (D : ℝ) - k by push_cast; ring] at h
  have sum := Finset.sum_le_sum binomialLayer
  have hSpecializationRank := hw.pairing_step_eq_sum_inf_rank φ
  rw [Finset.sum_range_sub', hObjectiveNonneg, basisIndexFintype] at sum
  rw [rank_cell_specialization hg] at hSpecializationRank
  linarith [rank_drop_over_shift_eq_mul hg 𝔟 c (n := 2 * T) (N := T) (by omega) D (by push_cast; omega)]

open MeasureTheory Filter Topology

private theorem local_pairing_sub_le_norm_mul_dist (y y' : M.F) : 𝔟.asymptoticJetPairing g y - 𝔟.asymptoticJetPairing g y' ≤ √𝔟.endomorphismRank * dist y y' := by
  refine le_of_tendsto ((SaturatedGradedFamily.tendsto_normalized_cone_jet_pairing hg 𝔟 y).sub (SaturatedGradedFamily.tendsto_normalized_cone_jet_pairing hg 𝔟 y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : radialNorm (ValuedFiltration.unitStep (𝔟.jetFiber g q)) = √(q * 𝔟.endomorphismRank) := by
    rw [← Real.sqrt_sq (radial_norm_nonneg _), ValuedFiltration.radial_norm_unit_step_sq, lattice_val_eq_subspace_rank, SaturatedGradedFamily.rank_jet_fiber 𝔟 hg]
  have hb : dist (shiftedFiltrationProduct y q) (shiftedFiltrationProduct y' q) = √q * dist y y' := by
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_replicate_eq, Real.sqrt_mul hq'.le, Real.sqrt_sq dist_nonneg]
  have h := cone_pairing_sub_le_norm_mul_dist (ValuedFiltration.unitStep (𝔟.jetFiber g q)) (shiftedFiltrationProduct y q) (shiftedFiltrationProduct y' q)
  rw [ha, hb, Real.sqrt_mul hq'.le, cone_pairing_comm, cone_pairing_comm (ValuedFiltration.unitStep _) (shiftedFiltrationProduct y' q), mul_mul_mul_comm,
    Real.mul_self_sqrt hq'.le] at h
  rw [div_sub_div_same, sub_sub_sub_cancel_right, div_le_iff₀ hq']
  linarith

private theorem monotone_pairing_shift_round (x : M.F) :
    Monotone fun θ : ℝ => 𝔟.asymptoticJetPairing g ((x.translateLevels θ).discretizeLevels 1 0 one_pos) :=
  fun θ θ' h => SaturatedGradedFamily.slope_pairing_mono hg 𝔟 fun a => by
    simp only [ValuedFiltration.step_discretize_levels, ValuedFiltration.step_translate_levels]
    exact x.anti (by linarith)

omit hg in
private theorem cell_retract_comm_shift_round (x : M.F) (θ : ℝ) :
    c.inducedRankedMorphism.actOnFiltration2 ((x.translateLevels θ).discretizeLevels 1 0 one_pos) =
      ((c.inducedRankedMorphism.actOnFiltration2 x).translateLevels θ).discretizeLevels 1 0 one_pos := by
  ext a
  simp only [RankPreservingSubspaceMorphism.filtration_action_step2, ValuedFiltration.step_discretize_levels, ValuedFiltration.step_translate_levels]

omit hg in
private theorem bounded_steps_shift_round_truncate (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsBoundedIntegralFiltration (((y.truncateRange A).translateLevels θ).discretizeLevels 1 0 one_pos) (A + 1) := by
  have hA := ValuedFiltration.bounded_support_truncate_range y A
  refine ⟨fun a => ?_, hA.low _ ?_, hA.high _ ?_⟩ <;> simp [ValuedFiltration.step_discretize_levels, ValuedFiltration.step_translate_levels]
  · linarith [hθ.1, Int.ceil_lt_add_one (-1 + -(A : ℝ))]
  · linarith [hθ.2, Int.le_ceil ((A : ℝ) + 1 + 1)]

private theorem cell_pairing_box_eq_add (y : M.F) : conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') =
    conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) (c.inducedRankedMorphism.actOnFiltration2 y) + conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) c.z' :=
  FlatLocus.pairing_sum_le_pairing_box c.opposite_pairs.symm (c.opposite_pairs.is_split_along_iff_flat_locus.1 fun a => by
    rw [RankPreservingSubspaceMorphism.filtration_action_step2]; exact c.associated_graded_compatible _).symm (cell_specialization_compatible 𝔟 g c).symm

/-- The local pairing difference is bounded by the pairing of the specialized family with the retracted test filtration convolved with the opposite cell filtration. -/
theorem pairing_sub_le_cell_specialization (y : M.F) :
    𝔟.asymptoticJetPairing g y - 𝔟.asymptoticJetPairing g c.z ≤ conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') := by
  set φ := 𝔟.gradedJetEvaluation g c
  set k := √𝔟.endomorphismRank + radialNorm (ValuedFiltration.unitStep φ)
  have bound : ∀ A : ℕ, 𝔟.asymptoticJetPairing g y - 𝔟.asymptoticJetPairing g c.z - conePairing (ValuedFiltration.unitStep φ) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') ≤
      k * dist y (y.truncateRange A) := fun A => by
    have h₁ := local_pairing_sub_le_norm_mul_dist hg 𝔟 y (y.truncateRange A)
    have i₁ := (monotone_pairing_shift_round hg 𝔟 (y.truncateRange A)).intervalIntegrable (μ := volume) (a := 0) (b := 1)
    have i₂ := (monotone_pairing_shift_round hg (SaturatedGradedFamily.const φ) (c.inducedRankedMorphism.actOnFiltration2 (y.truncateRange A))).intervalIntegrable (μ := volume) (a := 0) (b := 1)
    have h₂ := intervalIntegral.integral_mono_on zero_le_one (i₁.sub intervalIntegrable_const)
      (i₂.add (intervalIntegrable_const (c := conePairing (ValuedFiltration.unitStep φ) c.z'))) fun θ hθ => by
        rw [← cell_retract_comm_shift_round, SaturatedGradedFamily.const_slope_pairing_eq hg, ← cell_pairing_box_eq_add hg 𝔟 c]
        exact pairing_sub_le_of_bounded_steps hg 𝔟 c (bounded_steps_shift_round_truncate y A hθ)
    rw [intervalIntegral.integral_sub i₁ intervalIntegrable_const, intervalIntegral.integral_add i₂ intervalIntegrable_const,
      ← SaturatedGradedFamily.slope_pairing_eq_integral_slices hg, ← SaturatedGradedFamily.slope_pairing_eq_integral_slices hg] at h₂
    simp only [intervalIntegral.integral_const, sub_zero, one_smul, SaturatedGradedFamily.const_slope_pairing_eq hg] at h₂
    rw [cell_pairing_box_eq_add hg 𝔟 c]
    have h₄ := c.inducedRankedMorphism.lipschitz_filtration_morphism.dist_le_mul (y.truncateRange A) y
    rw [NNReal.coe_one, one_mul, dist_comm (y.truncateRange A)] at h₄
    nlinarith [radial_norm_nonneg (ValuedFiltration.unitStep φ), cone_pairing_sub_le_norm_mul_dist (ValuedFiltration.unitStep φ) (c.inducedRankedMorphism.actOnFiltration2 (y.truncateRange A)) (c.inducedRankedMorphism.actOnFiltration2 y)]
  exact sub_nonpos.1 (ge_of_tendsto' (by simpa using (ValuedFiltration.tendsto_dist_truncate_nat y).const_mul k) bound)

end
end PolynomialFiltrations.GradedLeadingTerms
end Shukta
end
end
end
end
