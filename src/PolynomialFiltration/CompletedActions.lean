module

public import PolynomialFiltration.FamilyCompletion
public import PolynomialFiltration.DivisorGeneration
public import Filtration.Valued.OppositePairings

/-! Develops projective and Frobenius actions on completed families and transfers level degree and pairing estimates to their filtrations. -/

section
@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
namespace CompletedFamilyMaps
open ContinuousValuedLattice
variable {K : Type} [Field K] {Λ : IsAdmissibleReindexing K} {M N : RankedSubspaceSystem.{0} K}

section Hom
variable (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
include hφ

theorem level_eval_hom (𝔟 : SaturatedGradedFamily M) f s : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.hom_evaluation_fiber φ hφ _

theorem level_approx_hom {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {ε : ℝ} (h : IsReductionCompatible Λ x f 𝔟 ε) :
    IsReductionCompatible Λ (M := N) (fun s ↦ φ.app Unit (x s)) f (𝔟.hom φ) ε := by
  refine ⟨(𝔟.hom_preserves_graded_invariants φ hφ).2.1.2 h.1, fun s ↦ ?_⟩
  rw [level_eval_hom φ hφ]
  exact (valuation_distance_image_le (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)

open RankedSubspaceSystem in
theorem normalized_level_pairing_hom (𝔟 : SaturatedGradedFamily M) f s z :
    (𝔟.hom φ).normalizedLevelPairing Λ f s (mapFiltration φ hφ z) = 𝔟.normalizedLevelPairing Λ f s z := by
  have e : Λ.Q f • mapFiltration φ hφ z = mapFiltration φ hφ (Λ.Q f • z) := (ValuedFiltration.map_valuation_preserving_smul _ _ _ _ _).symm
  simp only [SaturatedGradedFamily.normalizedLevelPairing, e]
  rw [SaturatedGradedFamily.slope_pairing_map_eq (by rw [projective_chart_det_eq_one]; exact one_ne_zero) 𝔟 φ hφ]
end Hom

section ProjectiveLinearAction
variable [DecidableEq K]


/-- Applies the specified iterate of the inverse field automorphism to a projective coordinate matrix. -/
def inverseTwistMatrix (Λ : IsAdmissibleReindexing K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

omit [DecidableEq K] in
private theorem down_eq_map_inv_frobenius_pow f s :
    Λ.inverseIterate f s = OnePoint.map (((Λ.φ.symm : K →+* K) ^ f : K →+* K)) s := by
  rw [IsAdmissibleReindexing.inverseIterate, RingHom.coe_pow]; rfl

theorem inverse_twist_gl_smul (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.inverseIterate f (γ • s) = inverseTwistMatrix Λ f γ • Λ.inverseIterate f s := by
  rw [down_eq_map_inv_frobenius_pow, down_eq_map_inv_frobenius_pow]
  exact OnePoint.map_smul _ γ s

theorem level_eval_twisted_gl (γ : GL (Fin 2) K) (𝔟 : SaturatedGradedFamily M) f s :
    (𝔟.changeProjectiveCoordinates (inverseTwistMatrix Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := exists_nonzero_smul_projective_action (inverseTwistMatrix Λ f γ) (Λ.inverseIterate f s)
  simp only [SaturatedGradedFamily.at]
  rw [SaturatedGradedFamily.change_coordinates_evaluation_fiber, e, SaturatedGradedFamily.evaluation_fiber_smul_of_ne_zero _ _ hc, inverse_twist_gl_smul]

theorem level_approx_gl (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {ε : ℝ}
    (h : IsReductionCompatible Λ x f 𝔟 ε) : IsReductionCompatible Λ (fun s ↦ x (γ • s)) f (𝔟.changeProjectiveCoordinates (inverseTwistMatrix Λ f γ)) ε :=
  ⟨(𝔟.change_coordinates_preserves_invariants _).2.1.2 h.1, fun s ↦ by rw [level_eval_twisted_gl]; exact h.2 _⟩

omit [DecidableEq K] in
theorem exists_smul_first_row_of_annihilates {r : Fin 2 → K} {s} (h : r 0 * (toRealCoordinates s).1 + r 1 * (toRealCoordinates s).2 = 0) :
    ∃ a : K, r = a • projectiveChartMatrix s 0 := by
  induction s using OnePoint.rec
  · refine ⟨r 1, funext fun i ↦ ?_⟩
    simp [toRealCoordinates] at h
    fin_cases i <;> simp [projectiveChartMatrix, h]
  · refine ⟨r 0, funext fun i ↦ ?_⟩
    simp [toRealCoordinates] at h
    fin_cases i <;> simp [projectiveChartMatrix]
    linear_combination h

theorem local_pairing_gl_smul_point γ (𝔟 : SaturatedGradedFamily M) s z :
    (𝔟.changeProjectiveCoordinates γ).asymptoticJetPairing (projectiveChartMatrix s) z = 𝔟.asymptoticJetPairing (projectiveChartMatrix (γ • s)) z := by
  obtain ⟨c, -, e⟩ := exists_nonzero_smul_projective_action γ s
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
  have z₀ := (chart_row_eval_eq_zero_iff (γ • s) (γ • s)).2 rfl
  have hn : ∀ t : OnePoint K, (projectiveChartMatrix t).det ≠ 0 := fun t ↦ by simp [projective_chart_det_eq_one]
  obtain ⟨a, ha⟩ := exists_smul_first_row_of_annihilates (r := (projectiveChartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) (by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination projectiveChartMatrix (γ • s) 0 0 * e.1 + projectiveChartMatrix (γ • s) 0 1 * e.2 + c * z₀)
  have hd : (projectiveChartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul, projective_chart_det_eq_one, one_mul]; exact γ.det_ne_zero
  rw [← SaturatedGradedFamily.slope_pairing_eq_of_row_smul (hn s) _ hd ha, SaturatedGradedFamily.slope_pairing_change_basis (hn _)]

theorem normalized_pairing_twisted_gl (γ : GL (Fin 2) K) (𝔟 : SaturatedGradedFamily M) f s z :
    (𝔟.changeProjectiveCoordinates (inverseTwistMatrix Λ f γ)).normalizedLevelPairing Λ f s z = 𝔟.normalizedLevelPairing Λ f (γ • s) z := by
  simp only [SaturatedGradedFamily.normalizedLevelPairing]
  rw [local_pairing_gl_smul_point, inverse_twist_gl_smul]
end ProjectiveLinearAction

theorem level_eval_pull_eq_forward (𝔟 : SaturatedGradedFamily M) f s : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  simp only [SaturatedGradedFamily.at]
  rw [SaturatedGradedFamily.frobenius_pull_evaluation_fiber _ _ _ (projective_coordinates_ne_zero _), ← IsAdmissibleReindexing.projective_coordinates_up_one, IsAdmissibleReindexing.inverse_iterate_commutes_up]

theorem level_eval_succ_eq_inverse_twist (𝔟 : SaturatedGradedFamily M) f s : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.inverseIterate 1 s) := by
  rcases s with _ | a <;> rfl

theorem level_approx_pull_forward {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {ε : ℝ} (h : IsReductionCompatible Λ x f 𝔟 ε) :
    IsReductionCompatible Λ (fun s ↦ x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.frobenius_pull_degree_defect Λ).2.1.2 h.1, fun s ↦ by rw [level_eval_pull_eq_forward]; exact h.2 _⟩

theorem level_approx_inverse_twist_succ {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {ε : ℝ} (h : IsReductionCompatible Λ x f 𝔟 ε) :
    IsReductionCompatible Λ (fun s ↦ x (Λ.inverseIterate 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s ↦ by rw [level_eval_succ_eq_inverse_twist]; exact h.2 _⟩

theorem normalized_level_pairing_pull (𝔟 : SaturatedGradedFamily M) f s z :
    (𝔟.pull Λ).normalizedLevelPairing Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.normalizedLevelPairing Λ f (Λ.up 1 s) z := by
  simp only [SaturatedGradedFamily.normalizedLevelPairing]
  rw [smul_comm (Λ.Q f) (Λ.q : ℝ≥0) z, SaturatedGradedFamily.slope_pairing_frobenius_pullback, ← IsAdmissibleReindexing.inverse_iterate_commutes_up, mul_div_assoc]

theorem mul_div_level_scale_succ (D : ℝ) f : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  simp only [IsAdmissibleReindexing.Q, pow_succ, Nat.cast_mul, Nat.cast_pow, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  field_simp

open ENNReal in
/-- An inequality between weighted approximation degrees yields the corresponding inequality between the weighted completed degrees. -/
theorem scaled_degree_le_of_approx_transfer {x : CompletedSubspaceFamily Λ M} {y : CompletedSubspaceFamily Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, IsReductionCompatible Λ x.1 f 𝔟 ε → ∃ g 𝔠, IsReductionCompatible Λ y.1 g 𝔠 ε ∧ a * (𝔠.degreeDefect / Λ.Q g) ≤ b * (𝔟.degreeDefect / Λ.Q f)) :
    a * y.degreeDefect ≤ b * x.degreeDefect := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  unfold CompletedSubspaceFamily.degreeDefect
  simp only [mul_iSup]
  refine iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε ?_
  simp only [mul_iInf_of_ne hb' (natCast_ne_top b)]
  refine le_iInf fun f ↦ le_iInf fun 𝔟 ↦ le_iInf fun hx ↦ ?_
  obtain ⟨g, 𝔠, hy, hle⟩ := h ε f 𝔟 hx
  refine (mul_le_mul' le_rfl ((iInf₂_le g 𝔠).trans (iInf_le _ hy))).trans ?_
  rw [← ofReal_natCast, ← ofReal_natCast b, ← ofReal_mul (by positivity),
    ← ofReal_mul (by positivity)]
  exact ofReal_le_ofReal hle

/-- Transferring each approximation without increasing its level degree gives a bound on the target completed degree. -/
theorem degree_le_of_approximation_transfer {x : CompletedSubspaceFamily Λ M} {y : CompletedSubspaceFamily Λ N}
    (h : ∀ ε f 𝔟, IsReductionCompatible Λ x.1 f 𝔟 ε → ∃ 𝔠, IsReductionCompatible Λ y.1 f 𝔠 ε ∧ 𝔠.degreeDefect ≤ 𝔟.degreeDefect) : y.degreeDefect ≤ x.degreeDefect := by
  simpa using scaled_degree_le_of_approx_transfer (a := 1) (b := 1) one_ne_zero one_ne_zero fun ε f 𝔟 hx ↦
    let ⟨𝔠, hy, hle⟩ := h ε f 𝔟 hx
    ⟨f, 𝔠, hy, by simpa using div_le_div_of_nonneg_right hle (Λ.Q f).2⟩

variable [Infinite K]

open CompletedSubspaceFamily in
/-- An inequality known on generators extends to the completion under the stated continuity bounds. -/
theorem le_of_le_on_generators {c c' : CompletedSubspaceFamily Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(valuationDistance x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(valuationDistance x y))
    (h : ∀ f 𝔟 h, c (gen Λ f 𝔟 h) ≤ c' (gen Λ f 𝔟 h)) x : c x ≤ c' x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hB : 0 < A + A' + 1 := by positivity
  obtain ⟨f, 𝔞, -, ha, -, hx, -⟩ := exists_common_level_gen_dist_le x x (pow_pos (div_pos hε hB) 2)
  have hr := (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq (div_pos hε hB).le)
  have h₂ := hc' (gen Λ f 𝔞 ha) x
  rw [valuation_distance_comm] at h₂
  have h₄ : (A + A') * (ε / (A + A' + 1)) ≤ ε := by
    rw [mul_div_assoc']; exact (div_le_iff₀ hB).2 (by nlinarith)
  nlinarith [hc x (gen Λ f 𝔞 ha), h f 𝔞 ha, mul_le_mul_of_nonneg_left hr hA,
    mul_le_mul_of_nonneg_left hr hA']

open CompletedSubspaceFamily in
/-- For a monotone rank preserving map, a fixed scaling identity for pairings on generators extends to all completed families. -/
theorem pairing_map_eq_mul_of_gen {F : CompletedSubspaceFamily Λ M → CompletedSubspaceFamily Λ N} (hF : Monotone F) (statusFlagWeight : ∀ x, val (F x) = val x) {k} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z} {z' : N.F}
    (h : ∀ f 𝔟 h, asymptoticJetPairing s' z' (F (gen Λ f 𝔟 h)) = k * 𝔟.normalizedLevelPairing Λ f s z) x :
    asymptoticJetPairing s' z' (F x) = k * asymptoticJetPairing s z x := by
  have l₁ := fun x y ↦
    (bundle_slope_pairing_sub_le s' z' _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (valuation_distance_image_le hF statusFlagWeight x y)) (radial_norm_nonneg _))
  have l₂ : ∀ x y : CompletedSubspaceFamily Λ M, k * asymptoticJetPairing s z x - k * asymptoticJetPairing s z y ≤ k * radialNorm z * √(valuationDistance x y) := fun x y ↦ by
    rw [← mul_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (bundle_slope_pairing_sub_le s z x y) hk
  have e : ∀ f 𝔟 h, asymptoticJetPairing s' z' (F (gen Λ f 𝔟 h)) = k * asymptoticJetPairing s z (gen Λ f 𝔟 h) := fun f 𝔟 h' ↦ by
    rw [h, completed_pairing_gen]
  have n₁ := radial_norm_nonneg z'
  have n₂ := mul_nonneg hk (radial_norm_nonneg z)
  exact le_antisymm (le_of_le_on_generators n₁ n₂ l₁ l₂ (fun f 𝔟 h' ↦ (e f 𝔟 h').le) x)
    (le_of_le_on_generators n₂ n₁ l₂ l₁ (fun f 𝔟 h' ↦ (e f 𝔟 h').ge) x)

section RankPreservingSubspaceMorphism
variable (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N)

omit [Infinite K] in
theorem reduction_rank_dist_le A B : valuationDistance (d.gradedTarget Unit A) (d.gradedTarget Unit B) ≤ valuationDistance A B :=
  valuation_distance_image_le (d.gradedTarget Unit).monotone (d.preserves_subspace_rank Unit) A B

omit [Infinite K] in
private theorem injective_inverse_point_twist f : Function.Injective (Λ.inverseIterate f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

theorem tendsto_level_reduction_eval_dist_zero {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) f :
    Tendsto (fun s ↦ valuationDistance ((𝔟.inducedRankedMorphism d).at Λ f s) (d.gradedTarget Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.induced_family_rank_defect_and_fibers d h).2.2.2.comp (injective_inverse_point_twist f).tendsto_cofinite

/-- A reduction of a completed family has a completed representative asymptotically equal to its pointwise images. -/
theorem exists_family_cofinite_reduction (x : CompletedSubspaceFamily Λ M) :
    ∃ c : CompletedSubspaceFamily Λ N, Tendsto (fun s ↦ valuationDistance (c.1 s) (d.gradedTarget Unit (x.1 s))) cofinite (𝓝 0) := by
  refine CompletedSubspaceFamily.exists_universal_filtered_tuple fun ε hε ↦ ?_
  obtain ⟨f, 𝔟, hn⟩ := x.2 (ε / 2) (half_pos hε)
  refine ⟨CompletedSubspaceFamily.gen Λ f (𝔟.inducedRankedMorphism d) (𝔟.induced_family_rank_defect_and_fibers d hn.1).1, ?_⟩
  filter_upwards [(tendsto_order.1 (tendsto_level_reduction_eval_dist_zero (Λ := Λ) d hn.1 f)).2 _ (half_pos hε)] with s hs
  have h₁ := reduction_rank_dist_le d (𝔟.at Λ f s) (x.1 s)
  have h₂ := hn.2 s
  rw [valuation_distance_comm] at h₂
  calc valuationDistance ((𝔟.inducedRankedMorphism d).at Λ f s) (d.gradedTarget Unit (x.1 s)) ≤ _ := valuation_distance_triangle _ (d.gradedTarget Unit (𝔟.at Λ f s)) _
    _ ≤ ε := by linarith
end RankPreservingSubspaceMorphism

section CofiniteComparison
variable {x y : CompletedSubspaceFamily Λ M} {g g' : OnePoint K → M.Sub Unit}

/-- Pointwise order between cofinite asymptotic representatives implies order between completed families. -/
theorem family_le_of_cofinite_limits_le (hx : Tendsto (fun s ↦ valuationDistance (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s ↦ valuationDistance (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  have t : Tendsto (fun s ↦ valuationDistance (x.1 s) (g s) + valuationDistance (y.1 s) (g' s)) cofinite (𝓝 0) := by
    simpa using hx.add hy
  refine CompletedSubspaceFamily.le_of_rel_tendsto_zero_sandwich (squeeze_zero (fun s ↦ rel_nonneg _ _) (fun s ↦ ?_) t)
  show _ ≤ valuationDistance (x.1 s) (g s) + valuationDistance (y.1 s) (g' s)
  linarith [rel_triangle_bound (x.1 s) (g s) (y.1 s), rel_triangle_bound (g s) (g' s) (y.1 s), rel_eq_zero_of_le (h s),
    valuation_distance_eq_rel_add_rel (x.1 s) (g s), rel_nonneg (g s) (x.1 s), valuation_distance_eq_rel_add_rel (y.1 s) (g' s), rel_nonneg (y.1 s) (g' s)]

theorem family_eq_of_common_cofinite_limit (hx : Tendsto (fun s ↦ valuationDistance (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s ↦ valuationDistance (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  le_antisymm (family_le_of_cofinite_limits_le hx hy fun _ ↦ le_rfl) (family_le_of_cofinite_limits_le hy hx fun _ ↦ le_rfl)

theorem family_val_of_cofinite_const_val (hx : Tendsto (fun s ↦ valuationDistance (x.1 s) (g s)) cofinite (𝓝 0)) {r} (h : ∀ s, val (g s) = r) :
    val x = r := by
  have : |val x - r| ≤ 0 := ge_of_tendsto' hx fun s ↦ by
    rw [← CompletedSubspaceFamily.val_eval_eq_family_val s x, ← h s]; exact abs_val_sub_val_le_valuation_distance _ _
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
end CofiniteComparison

end CompletedFamilyMaps
end PolynomialFiltrations
end Shukta
end
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace CompletedSubspaceFamily
set_option linter.unusedSectionVars false
private theorem rank_dist_eq_val_add_sub_two_inf {L} [Lattice L] [ContinuousValuedLattice L] (a b : L) :
    ContinuousValuedLattice.valuationDistance a b = val a + val b - 2 * val (a ⊓ b) := by
  show val (a ⊔ b) - val (a ⊓ b) = _; linarith [ContinuousValuedLattice.val_sup_add_val_inf a b]
private theorem tendsto_valuation_distance (x y : CompletedSubspaceFamily Λ M) :
    Tendsto (fun s ↦ ContinuousValuedLattice.valuationDistance (x.1 s) (y.1 s)) cofinite (𝓝 (ContinuousValuedLattice.valuationDistance x y)) := by
  simp only [rank_dist_eq_val_add_sub_two_inf, val_eval_eq_family_val]
  exact ((tendsto_subspace_inf x y).const_mul 2).const_sub _
section Hom
variable {N} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
  (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
include hφ in
theorem is_approximable_hom (x : CompletedSubspaceFamily Λ M) : IsUniformlyApproximable Λ (M := N) fun s ↦ φ.app Unit (x.1 s) := fun ε hε ↦
  let ⟨f, 𝔟, h⟩ := x.2 ε hε; ⟨f, 𝔟.hom φ, CompletedFamilyMaps.level_approx_hom φ hφ h⟩
def hom : CompletedSubspaceFamily Λ M →o CompletedSubspaceFamily Λ N := ⟨fun x ↦ ⟨_, is_approximable_hom φ hφ x⟩, fun _ _ h s ↦ OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem val_completed_family_hom (x : CompletedSubspaceFamily Λ M) : val (hom φ hφ x) = val x :=
  (val_eval_eq_family_val OnePoint.infty _).symm.trans <| (hφ _).trans (val_eval_eq_family_val _ x)
theorem completed_family_hom_top : hom φ hφ (⊤ : CompletedSubspaceFamily Λ M) = ⊤ :=
  ext fun s ↦ ((congrArg (φ.app Unit) (top_family_apply s)).trans φ.subspace_hom_app_top).trans (top_family_apply s).symm
theorem completed_family_hom_inf (x y : CompletedSubspaceFamily Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine ContinuousValuedLattice.eq_of_le_of_val_le ((hom φ hφ).monotone.map_inf_le x y)
    (le_of_eq (tendsto_nhds_unique (tendsto_subspace_inf _ _) ?_))
  rw [val_completed_family_hom]
  refine (tendsto_subspace_inf x y).congr fun s ↦ ?_
  show val (x.1 s ⊓ y.1 s) = val (φ.app Unit (x.1 s) ⊓ φ.app Unit (y.1 s))
  rw [← φ.subspace_hom_app_inf]; exact (hφ _).symm
private theorem completed_family_hom_gen (f : ℕ) {𝔟} h :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.hom_preserves_graded_invariants φ hφ).2.1.2 h) :=
  ext fun s ↦ (CompletedFamilyMaps.level_eval_hom φ hφ 𝔟 f s).symm
theorem slope_pairing_map_eq (s : OnePoint K) z (x : CompletedSubspaceFamily Λ M) : asymptoticJetPairing s (RankedSubspaceSystem.mapFiltration φ hφ z) (hom φ hφ x) = asymptoticJetPairing s z x := by
  rw [← one_mul (asymptoticJetPairing s z x)]
  exact CompletedFamilyMaps.pairing_map_eq_mul_of_gen (hom φ hφ).mono (val_completed_family_hom φ hφ) zero_le_one
    (fun f 𝔟 h ↦ by rw [completed_family_hom_gen, completed_pairing_gen, CompletedFamilyMaps.normalized_level_pairing_hom, one_mul]) x
end Hom
section ProjectiveLinearAction
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem is_approximable_gl_precomp (x : CompletedSubspaceFamily Λ M) : IsUniformlyApproximable Λ fun s ↦ x.1 (γ • s) := fun ε hε ↦
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, CompletedFamilyMaps.level_approx_gl γ h⟩
/-- Precomposes a completed family with the action of an invertible two by two matrix on projective points. -/
def precompProjectiveGL (x : CompletedSubspaceFamily Λ M) : CompletedSubspaceFamily Λ M := ⟨fun s ↦ x.1 (γ • s), is_approximable_gl_precomp γ x⟩
def changeProjectiveCoordinates : CompletedSubspaceFamily Λ M ≃o CompletedSubspaceFamily Λ M where
  toFun := precompProjectiveGL γ
  invFun := precompProjectiveGL γ⁻¹
  left_inv x := ext fun s ↦ by simp [precompProjectiveGL]
  right_inv x := ext fun s ↦ by simp [precompProjectiveGL]
  map_rel_iff' := fun {x y} ↦ ⟨fun h s ↦ by simpa [precompProjectiveGL] using h (γ⁻¹ • s), fun h s ↦ h _⟩
theorem val_gl_action (x : CompletedSubspaceFamily Λ M) : val (changeProjectiveCoordinates γ x) = val x :=
  (val_eval_eq_family_val OnePoint.infty _).symm.trans (val_eval_eq_family_val _ x)
private theorem degree_gl_precomp_le (x : CompletedSubspaceFamily Λ M) : degreeDefect (precompProjectiveGL γ x) ≤ degreeDefect x :=
  CompletedFamilyMaps.degree_le_of_approximation_transfer fun _ _ 𝔟 h ↦ ⟨_, CompletedFamilyMaps.level_approx_gl γ h, (𝔟.change_coordinates_preserves_invariants _).2.2.le⟩
theorem degree_gl_action_eq (x : CompletedSubspaceFamily Λ M) : degreeDefect (changeProjectiveCoordinates γ x) = degreeDefect x :=
  (degree_gl_precomp_le γ x).antisymm <| (congrArg degreeDefect ((changeProjectiveCoordinates γ).symm_apply_apply x)).symm.trans_le (degree_gl_precomp_le γ⁻¹ _)
private theorem gl_action_gen (f : ℕ) {𝔟 : SaturatedGradedFamily M} h :
    changeProjectiveCoordinates γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.changeProjectiveCoordinates (CompletedFamilyMaps.inverseTwistMatrix Λ f γ)) ((𝔟.change_coordinates_preserves_invariants _).2.1.2 h) :=
  ext fun s ↦ (CompletedFamilyMaps.level_eval_twisted_gl γ 𝔟 f s).symm
theorem slope_pairing_change_basis (s : OnePoint K) (z : M.F) (x : CompletedSubspaceFamily Λ M) : asymptoticJetPairing s z (changeProjectiveCoordinates γ x) = asymptoticJetPairing (γ • s) z x := by
  rw [← one_mul (asymptoticJetPairing (γ • s) z x)]
  exact CompletedFamilyMaps.pairing_map_eq_mul_of_gen (changeProjectiveCoordinates γ).monotone (val_gl_action γ) zero_le_one
    (fun f 𝔟 h ↦ by rw [gl_action_gen, completed_pairing_gen, CompletedFamilyMaps.normalized_pairing_twisted_gl, one_mul]) x
end ProjectiveLinearAction
theorem is_approximable_forward_twist (x : CompletedSubspaceFamily Λ M) : IsUniformlyApproximable Λ fun s ↦ x.1 (Λ.up 1 s) := fun ε hε ↦
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, CompletedFamilyMaps.level_approx_pull_forward h⟩
theorem is_approximable_inverse_twist (x : CompletedSubspaceFamily Λ M) : IsUniformlyApproximable Λ fun s ↦ x.1 (Λ.inverseIterate 1 s) := fun ε hε ↦
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f + 1, _, CompletedFamilyMaps.level_approx_inverse_twist_succ h⟩
/-- Precomposes the completed family with the forward twist of the projective line. -/
def precompForwardTwist (x : CompletedSubspaceFamily Λ M) : CompletedSubspaceFamily Λ M := ⟨fun s ↦ x.1 (Λ.up 1 s), is_approximable_forward_twist x⟩
/-- Precomposes the completed family with the inverse twist of the projective line. -/
def precompInverseTwist (x : CompletedSubspaceFamily Λ M) : CompletedSubspaceFamily Λ M := ⟨fun s ↦ x.1 (Λ.inverseIterate 1 s), is_approximable_inverse_twist x⟩
open IsAdmissibleReindexing in
def frobeniusAction : CompletedSubspaceFamily Λ M ≃o CompletedSubspaceFamily Λ M where
  toFun := precompForwardTwist
  invFun := precompInverseTwist
  left_inv x := ext fun s ↦ by simp [precompForwardTwist, precompInverseTwist, up_apply_inverse_iterate]
  right_inv x := ext fun s ↦ by simp [precompForwardTwist, precompInverseTwist, inverse_iterate_apply_up]
  map_rel_iff' := fun {x y} ↦ ⟨fun h s ↦ by simpa [precompForwardTwist, up_apply_inverse_iterate] using h (Λ.inverseIterate 1 s), fun h s ↦ h _⟩
theorem forward_twist_apply (x : CompletedSubspaceFamily Λ M) (s : OnePoint K) : (frobeniusAction x).1 s = x.1 (Λ.up 1 s) := rfl
theorem val_forward_twist (x : CompletedSubspaceFamily Λ M) : val (frobeniusAction x) = val x :=
  (val_eval_eq_family_val OnePoint.infty _).symm.trans (val_eval_eq_family_val _ x)
open CompletedFamilyMaps in
theorem degree_forward_twist_eq_mul (x : CompletedSubspaceFamily Λ M) : degreeDefect (frobeniusAction x) = Λ.q * degreeDefect x := by
  have hq := Λ.q_pos.ne'
  apply le_antisymm
  · simpa using scaled_degree_le_of_approx_transfer (y := frobeniusAction x) one_ne_zero hq fun _ f 𝔟 h ↦
      ⟨f, 𝔟.pull Λ, level_approx_pull_forward h, le_of_eq (by rw [(𝔟.frobenius_pull_degree_defect Λ).2.2]; push_cast; ring)⟩
  · simpa using scaled_degree_le_of_approx_transfer (x := frobeniusAction x) hq one_ne_zero fun _ f 𝔟 h ↦
      ⟨f + 1, 𝔟, by simpa [forward_twist_apply, IsAdmissibleReindexing.up_apply_inverse_iterate] using level_approx_inverse_twist_succ h,
        by rw [mul_div_level_scale_succ]; simp⟩
private theorem forward_twist_gen (f : ℕ) {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) :
    frobeniusAction (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.frobenius_pull_degree_defect Λ).2.1.2 h) :=
  ext fun s ↦ (CompletedFamilyMaps.level_eval_pull_eq_forward 𝔟 f s).symm
theorem completed_pairing_forward_twist_smul (s : OnePoint K) (z : M.F) (x : CompletedSubspaceFamily Λ M) :
    asymptoticJetPairing s ((Λ.q : ℝ≥0) • z) (frobeniusAction x) = Λ.q * asymptoticJetPairing (Λ.up 1 s) z x :=
  CompletedFamilyMaps.pairing_map_eq_mul_of_gen frobeniusAction.monotone val_forward_twist (Nat.cast_nonneg _) (fun f 𝔟 h ↦ by rw [forward_twist_gen, completed_pairing_gen, CompletedFamilyMaps.normalized_level_pairing_pull]) x
section RankPreservingSubspaceMorphism
variable {N} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N)
open CompletedFamilyMaps in
theorem exists_ultraproduct_morphism : ∃ F : CompletedSubspaceFamily Λ M →o CompletedSubspaceFamily Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s ↦ ContinuousValuedLattice.valuationDistance ((F x).1 s) (d.gradedTarget Unit (x.1 s))) cofinite (𝓝 0) := by
  choose c hc using exists_family_cofinite_reduction (Λ := Λ) d
  refine ⟨⟨c, fun x y h ↦ family_le_of_cofinite_limits_le (hc x) (hc y) fun s ↦ (d.gradedTarget Unit).mono (h s)⟩,
    fun x ↦ family_val_of_cofinite_const_val (hc x) fun s ↦ (d.preserves_subspace_rank Unit _).trans (val_eval_eq_family_val s x), ?_, hc⟩
  exact family_eq_of_common_cofinite_limit (hc ⊤) (by simp [top_family_apply, d.image_top_eq_top, ContinuousValuedLattice.valuation_distance_self])
def inducedRankedMorphism : CompletedSubspaceFamily Λ M →o CompletedSubspaceFamily Λ N := (exists_ultraproduct_morphism d).choose
theorem val_reduced_family (x : CompletedSubspaceFamily Λ M) : val (inducedRankedMorphism d x) = val x := (exists_ultraproduct_morphism (Λ := Λ) d).choose_spec.1 x
theorem reduced_family_top : inducedRankedMorphism d (⊤ : CompletedSubspaceFamily Λ M) = ⊤ := (exists_ultraproduct_morphism (Λ := Λ) d).choose_spec.2.1
theorem tendsto_reduction_eval_dist_zero (x : CompletedSubspaceFamily Λ M) :
    Tendsto (fun s ↦ ContinuousValuedLattice.valuationDistance ((inducedRankedMorphism d x).1 s) (d.gradedTarget Unit (x.1 s))) cofinite (𝓝 0) :=
  (exists_ultraproduct_morphism (Λ := Λ) d).choose_spec.2.2 x
theorem reduced_family_gen (f : ℕ) {𝔟} h :
    inducedRankedMorphism d (gen Λ f 𝔟 h) = gen Λ f (𝔟.inducedRankedMorphism d) (𝔟.induced_family_rank_defect_and_fibers d h).1 :=
  CompletedFamilyMaps.family_eq_of_common_cofinite_limit (tendsto_reduction_eval_dist_zero d _) (CompletedFamilyMaps.tendsto_level_reduction_eval_dist_zero d h f)
open ContinuousValuedLattice CompletedFamilyMaps in
theorem reduced_family_degree_le (x : CompletedSubspaceFamily Λ M) : degreeDefect (inducedRankedMorphism d x) ≤ degreeDefect x := by
  refine degree_le_of_approximation_transfer fun ε f 𝔟 hn ↦ ⟨𝔟.inducedRankedMorphism d, ⟨(𝔟.induced_family_rank_defect_and_fibers d hn.1).1, ?_⟩, (𝔟.induced_family_rank_defect_and_fibers d hn.1).2.2.1⟩
  have hg := ((tendsto_reduction_eval_dist_zero d x).add_const ε).add (tendsto_level_reduction_eval_dist_zero (Λ := Λ) d hn.1 f)
  rw [zero_add, add_zero] at hg
  refine (family_dist_le_iff_pointwise (inducedRankedMorphism d x) (gen Λ f _ (𝔟.induced_family_rank_defect_and_fibers d hn.1).1) ε).1 <|
    le_of_tendsto_of_tendsto' (tendsto_valuation_distance _ _) hg fun t ↦ ?_
  have h₁ := valuation_distance_triangle ((inducedRankedMorphism d x).1 t) (d.gradedTarget Unit (x.1 t)) ((𝔟.inducedRankedMorphism d).at Λ f t)
  have h₂ := valuation_distance_triangle (d.gradedTarget Unit (x.1 t)) (d.gradedTarget Unit (𝔟.at Λ f t)) ((𝔟.inducedRankedMorphism d).at Λ f t)
  have h₃ := (reduction_rank_dist_le d (x.1 t) (𝔟.at Λ f t)).trans (hn.2 t)
  have h₄ := valuation_distance_comm (d.gradedTarget Unit (𝔟.at Λ f t)) ((𝔟.inducedRankedMorphism d).at Λ f t)
  show valuationDistance ((inducedRankedMorphism d x).1 t) ((𝔟.inducedRankedMorphism d).at Λ f t) ≤ _
  linarith
end RankPreservingSubspaceMorphism
end CompletedSubspaceFamily
/-- A filtration in the lattice of completed projective subspace families. -/
abbrev CompletedFamilyFiltration Λ (M : RankedSubspaceSystem.{0} K) := ValuedFiltration (CompletedSubspaceFamily Λ M)

namespace CompletedFamilyFiltration
open CompletedSubspaceFamily in
def evaluationFiber (ξ : CompletedFamilyFiltration Λ M) (s : OnePoint K) : M.F := ValuedFiltration.mapValuationPreserving (ev s) (val_eval_eq_family_val s) (top_family_apply s) ξ
open CompletedSubspaceFamily in
theorem val_const_family_eq (S : M.Sub Unit) : val (constantLift Λ S) = val S :=
  (val_eval_eq_family_val OnePoint.infty (constantLift Λ S)).symm
def constantLift Λ (z : M.F) : CompletedFamilyFiltration Λ M :=
  ValuedFiltration.mapValuationPreserving (⟨CompletedSubspaceFamily.constantLift Λ, OrderHomClass.mono (CompletedSubspaceFamily.constFamilyLatticeHom Λ M)⟩ : M.Sub Unit →o CompletedSubspaceFamily Λ M) val_const_family_eq CompletedSubspaceFamily.const_family_top z
def asymptoticJetPairing (s : OnePoint K) (z : M.F) (ξ : CompletedFamilyFiltration Λ M) := ValuedFiltration.integratedFiltrationDegree (CompletedSubspaceFamily.asymptoticJetPairing s z) ξ
/-- Takes the nonnegative extended integral of the completed degrees of the filtration steps. -/
def extendedFiltrationDegree (ξ : CompletedFamilyFiltration Λ M) : ℝ≥0∞ := ∫⁻ a, CompletedSubspaceFamily.degreeDefect (ξ.step a)
/-- A filtration has finite degree when its integrated extended degree is finite. -/
def HasFiniteFiltrationDegree (ξ : CompletedFamilyFiltration Λ M) : Prop := ξ.extendedFiltrationDegree ≠ ∞
def degreeDefect (ξ : CompletedFamilyFiltration Λ M) : ℝ := ξ.extendedFiltrationDegree.toReal
def divisorDegree (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : CompletedFamilyFiltration Λ M) := ∑ v ∈ N, asymptoticJetPairing v (z v) ξ - ξ.degreeDefect
def hom {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) (ξ : CompletedFamilyFiltration Λ M) : CompletedFamilyFiltration Λ N :=
  ValuedFiltration.mapValuationPreserving (CompletedSubspaceFamily.hom φ hφ) (CompletedSubspaceFamily.val_completed_family_hom φ hφ) (CompletedSubspaceFamily.completed_family_hom_top φ hφ) ξ
def changeProjectiveCoordinates [DecidableEq K] (γ : GL (Fin 2) K) (ξ : CompletedFamilyFiltration Λ M) : CompletedFamilyFiltration Λ M :=
  ValuedFiltration.mapValuationPreserving (CompletedSubspaceFamily.changeProjectiveCoordinates γ).toOrderEmbedding.toOrderHom (CompletedSubspaceFamily.val_gl_action γ) (CompletedSubspaceFamily.changeProjectiveCoordinates γ).map_top ξ
def frobeniusAction (ξ : CompletedFamilyFiltration Λ M) : CompletedFamilyFiltration Λ M := ValuedFiltration.mapValuationPreserving CompletedSubspaceFamily.frobeniusAction.toOrderEmbedding.toOrderHom CompletedSubspaceFamily.val_forward_twist CompletedSubspaceFamily.frobeniusAction.map_top ξ
def inducedRankedMorphism {N : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (ξ : CompletedFamilyFiltration Λ M) : CompletedFamilyFiltration Λ N :=
  ValuedFiltration.mapValuationPreserving (CompletedSubspaceFamily.inducedRankedMorphism d) (CompletedSubspaceFamily.val_reduced_family d) (CompletedSubspaceFamily.reduced_family_top d) ξ
end CompletedFamilyFiltration
open CompletedSubspaceFamily SaturatedGradedFamily in
theorem FiniteGradedFamilyFiltration.is_filtration_gen_steps (c : FiniteGradedFamilyFiltration M) Λ f : IsValuedFiltration fun a ↦ gen Λ f (c.step a) (c.deg a) := by
  have constantLift : ∀ S (h : (const S : SaturatedGradedFamily M).HasBoundedDegreeDefect), gen Λ f _ h = constantLift Λ S := fun S _ ↦
    ext fun _ ↦ evaluation_fiber_const S _
  let F : SaturatedGradedFamily M → CompletedSubspaceFamily Λ M := fun x ↦ ⨆ (y : SaturatedGradedFamily M) (hy : y.HasBoundedDegreeDefect) (_ : y ≤ x), gen Λ f y hy
  have hF : ∀ x hx, F x = gen Λ f x hx := fun x hx ↦ le_antisymm
    (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun h s ↦ evaluation_fiber_mono h _)
    (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le le_rfl le_rfl)))
  convert c.is_filtration_of_monotone_family_image F
    (fun x y hxy ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono' fun h ↦ ⟨h.trans hxy, le_rfl⟩)
    (by rw [hF (const ⊤) (c.low.choose_spec ▸ c.deg _), constantLift, const_family_top])
    (by rw [hF (const ⊥) (c.high.choose_spec ▸ c.deg _), constantLift, const_family_bot]) using 2 with a
  exact (hF _ (c.deg a)).symm
/-- Sends a finite family filtration to the completed filtration obtained by taking the generator of each step at the given level. -/
def FiniteGradedFamilyFiltration.toCompletedFiltration (c : FiniteGradedFamilyFiltration M) (Λ : IsAdmissibleReindexing K) (f : ℕ) : CompletedFamilyFiltration Λ M := (c.is_filtration_gen_steps Λ f).actOnFiltration2

end PolynomialFiltrations
end Shukta
end
open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space ContinuousValuedLattice
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace FractionalDegreeApproximation

/-- Views the negative of the completed subspace family degree as an extended real value. -/
def negativeExtendedDegree (x : CompletedSubspaceFamily Λ M) := -(x.degreeDefect : EReal)

open CompletedSubspaceFamily in
theorem completed_degree_top : degreeDefect (⊤ : CompletedSubspaceFamily Λ M) = 0 := by
  simpa [const_family_top] using completed_degree_const_eq_zero (Λ := Λ) (⊤ : M.Sub Unit)
open CompletedSubspaceFamily in
theorem completed_degree_bot : degreeDefect (⊥ : CompletedSubspaceFamily Λ M) = 0 := by
  simpa [const_family_bot] using completed_degree_const_eq_zero (Λ := Λ) (⊥ : M.Sub Unit)

open EReal ENNReal CompletedSubspaceFamily in
theorem negative_degree_lattice_concave : ValuedFiltration.IsAdmissibleExtendedDegree (negativeExtendedDegree : CompletedSubspaceFamily Λ M → EReal) := by
  refine ⟨by simp [negativeExtendedDegree, completed_degree_bot], by simp [negativeExtendedDegree, completed_degree_top], fun x ↦ by simp [negativeExtendedDegree],
    fun x y ↦ ?_, ?_⟩
  · simp only [negativeExtendedDegree]
    rcases eq_or_ne x.degreeDefect ∞ with hx | hx
    · simp [hx]
    rcases eq_or_ne y.degreeDefect ∞ with hy | hy
    · simp [hy]
    have hScaledPrimeConv := completed_degree_sup_add_inf_le x y
    have fin := add_ne_top.2 ⟨hx, hy⟩
    have hs := ne_top_of_le_ne_top fin (le_self_add.trans hScaledPrimeConv)
    have hi := ne_top_of_le_ne_top fin (le_add_self.trans hScaledPrimeConv)
    have r := (toReal_le_toReal (add_ne_top.2 ⟨hs, hi⟩) fin).2 hScaledPrimeConv
    rw [toReal_add hs hi, toReal_add hx hy] at r
    rw [← coe_ennreal_toReal hx, ← coe_ennreal_toReal hy, ← coe_ennreal_toReal hs,
      ← coe_ennreal_toReal hi]
    exact_mod_cast (by linarith :
      -(x.degreeDefect.toReal) + -(y.degreeDefect.toReal) ≤ -((x ⊔ y).degreeDefect.toReal) + -((x ⊓ y).degreeDefect.toReal))
  · let _ := valuationMetricSpace (L := CompletedSubspaceFamily Λ M)
    have penalty_lower_semicontinuous : LowerSemicontinuous (degreeDefect : CompletedSubspaceFamily Λ M → ℝ≥0∞) := fun x c hc ↦ by
      by_contra hSideCondition
      obtain ⟨u, hu, hle⟩ := frequently_iff_seq_forall.1 (not_eventually.1 hSideCondition)
      exact (not_le.2 hc)
        (degree_le_of_tendsto_dist_zero u x c (tendsto_iff_dist_tendsto_zero.1 hu) fun i ↦ not_lt.1 (hle i))
    exact (continuous_neg.comp continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone penalty_lower_semicontinuous
      fun a b h ↦ neg_le_neg_iff.2 (coe_ennreal_le_coe_ennreal_iff.2 h)

/-- The specified filtration satisfies the supporting pairing conditions for the given objective. -/
theorem is_filtration_degree_support : ValuedFiltration.IsDegreeRealizingFiltration (negativeExtendedDegree : CompletedSubspaceFamily Λ M → EReal) 0 := by
  refine ⟨fun S ↦ by simp [negativeExtendedDegree, EReal.coe_ennreal_nonneg], fun a ↦ ?_⟩
  rw [ValuedFiltration.zero_filtration_step]
  split_ifs <;> simp [negativeExtendedDegree, completed_degree_top, completed_degree_bot]

theorem pairing_opposite_sum_eq_integral (ξ : CompletedFamilyFiltration Λ M) : ValuedFiltration.integratedDegreeDefect negativeExtendedDegree 0 ξ = ξ.extendedFiltrationDegree := by
  simp [ValuedFiltration.integratedDegreeDefect, CompletedFamilyFiltration.extendedFiltrationDegree, negativeExtendedDegree]

/-- The extended filtration degree is lower semicontinuous in the filtration metric. -/
theorem lowerSemicontinuous_extended_degree : LowerSemicontinuous (CompletedFamilyFiltration.extendedFiltrationDegree : CompletedFamilyFiltration Λ M → ℝ≥0∞) := by
  have e : ValuedFiltration.integratedDegreeDefect (negativeExtendedDegree (Λ := Λ) (M := M)) 0 = CompletedFamilyFiltration.extendedFiltrationDegree := funext pairing_opposite_sum_eq_integral
  exact e ▸ is_filtration_degree_support.lowerSemicontinuous_integrated_defect negative_degree_lattice_concave

theorem step_degree_ne_top_of_finite_range {ξ : CompletedFamilyFiltration Λ M} (fin : (range ξ.step).Finite) (h : ξ.HasFiniteFiltrationDegree) a : (ξ.step a).degreeDefect ≠ ∞ := by
  intro ha
  obtain ⟨b, hb, e⟩ := ValuedFiltration.exists_lt_step_eq_of_finite_range fin a
  refine h (top_unique ((le_of_eq ?_).trans (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ ∞) fun c hc ↦ by
    rw [le_antisymm (e ▸ ξ.anti hc.1) (ξ.anti hc.2), ha]]
  rw [setLIntegral_const, Real.volume_Icc,
    ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne']

/-- For finitely many steps of finite degree, the extended degree equals the nonnegative embedding of the real integral of the step degrees. -/
theorem extended_degree_eq_ofReal_integral {ξ : CompletedFamilyFiltration Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).degreeDefect ≠ ∞) :
    ξ.extendedFiltrationDegree = ENNReal.ofReal (∫ a, (ξ.step a).degreeDefect.toReal) := by
  have int :=
    ValuedFiltration.integrable_apply_step_of_finite_range fin (fun S ↦ S.degreeDefect.toReal) (by simp [completed_degree_bot]) (by simp [completed_degree_top])
  rw [CompletedFamilyFiltration.extendedFiltrationDegree, ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a ↦ (ENNReal.ofReal_toReal (h a)).symm

/-- Every finite-degree filtration is approximable by a finite-step filtration of finite step degrees and no greater total degree. -/
theorem exists_finite_steps_degree_le {ξ : CompletedFamilyFiltration Λ M} (h : ξ.HasFiniteFiltrationDegree) {ε} (hε : 0 < ε) : ∃ y : CompletedFamilyFiltration Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).degreeDefect ≠ ∞) ∧ dist ξ y < ε ∧ y.degreeDefect ≤ ξ.degreeDefect := by
  obtain ⟨y, fin, -, tendsto_of_approximation, le⟩ := is_filtration_degree_support.exists_finite_range_near_defect_le negative_degree_lattice_concave ξ hε
  rw [pairing_opposite_sum_eq_integral, pairing_opposite_sum_eq_integral] at le
  exact ⟨y, fin, step_degree_ne_top_of_finite_range fin (ne_top_of_le_ne_top h le), tendsto_of_approximation, ENNReal.toReal_mono h le⟩

open CompletedSubspaceFamily in
theorem exists_finite_range_near_penalty_le ξ {ε} (hε : 0 < ε) : ∃ y : CompletedFamilyFiltration Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).degreeDefect ≠ ∞) ∧ dist ξ y < ε := by
  have sup : ∀ a b : CompletedSubspaceFamily Λ M, a.degreeDefect ≠ ∞ → b.degreeDefect ≠ ∞ → (a ⊔ b).degreeDefect ≠ ∞ := fun a b ha hb ↦
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (le_self_add.trans (completed_degree_sup_add_inf_le a b))
  have tendsto_of_approximation : ∀ x : CompletedSubspaceFamily Λ M, ∀ δ > 0, ∃ b : CompletedSubspaceFamily Λ M, b.degreeDefect ≠ ∞ ∧ valuationDistance x b < δ := fun x δ hδ ↦ by
    obtain ⟨f, 𝔟, hb, tendsto_of_approximation⟩ := x.2 (δ / 2) (half_pos hδ)
    refine ⟨gen Λ f 𝔟 hb, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (degree_gen_le_normalized_degree f 𝔟 hb), ?_⟩
    exact ((family_dist_le_iff_pointwise x (gen Λ f 𝔟 hb) (δ / 2)).2 tendsto_of_approximation).trans_lt (half_lt_self hδ)
  have top : (⊤ : CompletedSubspaceFamily Λ M).degreeDefect ≠ ∞ := by simp [completed_degree_top]
  have bot : (⊥ : CompletedSubspaceFamily Λ M).degreeDefect ≠ ∞ := by simp [completed_degree_bot]
  have dense := ValuedFiltration.dense_finite_range_steps_in_dense_set (𝒟 := {x : CompletedSubspaceFamily Λ M | x.degreeDefect ≠ ∞}) top bot
    (fun a ha b hb ↦ sup a b ha hb)
    fun x δ hδ ↦ tendsto_of_approximation x δ hδ
  obtain ⟨y, hy, fin, hd⟩ := Metric.dense_iff.1 dense ξ ε hε
  refine ⟨y, fin, hd, ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.1 hy

structure IsDiscriminantCoprimePrime (x : CompletedSubspaceFamily Λ M) (f : ℕ) (𝔟 : SaturatedGradedFamily M) (ε : ℝ) : Prop where
  fin : 𝔟.HasBoundedDegreeDefect
  tendsto_of_approximation : valuationDistance x (CompletedSubspaceFamily.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.degreeDefect / Λ.Q f ≤ x.degreeDefect.toReal + ε

theorem IsDiscriminantCoprimePrime.mono {x : CompletedSubspaceFamily Λ M} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {ε ε' : ℝ} (h : IsDiscriminantCoprimePrime x f 𝔟 ε) (le : ε ≤ ε') :
    IsDiscriminantCoprimePrime x f 𝔟 ε' :=
  ⟨h.fin, h.tendsto_of_approximation.trans le, by linarith [h.dg]⟩

theorem IsDiscriminantCoprimePrime.pull {x : CompletedSubspaceFamily Λ M} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {ε} (h : IsDiscriminantCoprimePrime x f 𝔟 ε) :
    IsDiscriminantCoprimePrime x (f + 1) (𝔟.pull Λ) ε := by
  refine ⟨(𝔟.frobenius_pull_degree_defect Λ).2.1.2 h.fin, by rw [CompletedSubspaceFamily.gen_pull_succ_eq]; exact h.tendsto_of_approximation, le_of_eq_of_le ?_ h.dg⟩
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  rw [(𝔟.frobenius_pull_degree_defect Λ).2.2, show ((Λ.Q (f + 1) : ℝ≥0) : ℝ) =
      Λ.q * Λ.Q f by simp [IsAdmissibleReindexing.Q, pow_succ, mul_comm],
    mul_div_mul_left _ _ hq.ne']

private theorem gen_dist_le_iff_level_approx {x : CompletedSubspaceFamily Λ M} {f} {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) {ε} :
    valuationDistance x (CompletedSubspaceFamily.gen Λ f 𝔟 h) ≤ ε ↔ IsReductionCompatible Λ x.1 f 𝔟 ε :=
  (CompletedSubspaceFamily.family_dist_le_iff_pointwise _ _ ε).trans ⟨fun H ↦ ⟨h, H⟩, fun H ↦ H.2⟩

/-- At every sufficiently high level, a finite-degree family admits an approximation with distance and excess degree bounded by the chosen tolerance. -/
theorem eventually_exists_degree_approx {x : CompletedSubspaceFamily Λ M} (hx : x.degreeDefect ≠ ∞) {ε} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ 𝔟, IsDiscriminantCoprimePrime x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, hn, hd⟩ := CompletedSubspaceFamily.valuation_limit_comparison x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf ↦ ?_⟩
  induction f, hf using Nat.le_induction with
  | base => exact ⟨𝔟, hn.1, (gen_dist_le_iff_level_approx hn.1).2 hn, hd⟩
  | succ f _ ih => obtain ⟨𝔠, h⟩ := ih; exact ⟨_, h.pull⟩

omit [Infinite K] in
theorem gen_const_apply_eq (f : ℕ) (S : M.Sub Unit) (h) : (CompletedSubspaceFamily.gen Λ f (SaturatedGradedFamily.const S) h).1 = fun _ ↦ S :=
  funext fun _ ↦ SaturatedGradedFamily.evaluation_fiber_const S _

open CompletedSubspaceFamily SaturatedGradedFamily in
theorem const_is_degree_approximation f (S : M.Sub Unit) {ε} (hε : 0 ≤ ε) :
    IsDiscriminantCoprimePrime (constantLift Λ S) f (const S) ε := by
  refine ⟨(const_family_bounded_zero_defect S).1, ?_, ?_⟩
  · rw [show gen Λ f _ _ = constantLift Λ S from ext fun s ↦ congrFun (gen_const_apply_eq f S _) s, valuation_distance_self]
    exact hε
  · rw [(const_family_bounded_zero_defect S).2, zero_div]
    exact add_nonneg ENNReal.toReal_nonneg hε

/-- Sufficiently close generators of a finite-degree family have normalized degree at least its degree minus the prescribed tolerance. -/
theorem exists_near_gen_degree_lower_bound {x : CompletedSubspaceFamily Λ M} (hx : x.degreeDefect ≠ ∞) {ε} (hε : 0 < ε) : ∃ η >
    0, ∀ f 𝔡 (h : 𝔡.HasBoundedDegreeDefect),
    valuationDistance x (CompletedSubspaceFamily.gen Λ f 𝔡 h) ≤ η → x.degreeDefect.toReal - ε ≤ 𝔡.degreeDefect / Λ.Q f := by
  by_cases h0 : x.degreeDefect.toReal - ε ≤ 0
  · exact ⟨1, one_pos, fun f 𝔡 _ _ ↦ h0.trans (div_nonneg 𝔡.degree_defect_nonneg (NNReal.coe_nonneg _))⟩
  have lt : ENNReal.ofReal (x.degreeDefect.toReal - ε) < x.degreeDefect := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
  simp only [CompletedSubspaceFamily.degreeDefect, lt_iSup_iff] at lt
  obtain ⟨η, hη, lt⟩ := lt
  refine ⟨η, hη, fun f 𝔡 h hd ↦ ?_⟩
  have := lt.trans_le (iInf_le_of_le f (iInf_le_of_le 𝔡 (iInf_le _ ((gen_dist_le_iff_level_approx h).1 hd))))
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1.le

private theorem approx_dist_inf_inf_le {L} [Lattice L] [ContinuousValuedLattice L] (a b c d : L) : valuationDistance (a ⊓ b) (c ⊓ d) ≤
    valuationDistance a c + valuationDistance b d := by
  have h := valuation_distance_inf_inf_le b d c
  rw [inf_comm b c, inf_comm d c] at h
  exact (valuation_distance_triangle _ (c ⊓ b) _).trans (add_le_add (valuation_distance_inf_inf_le a c b) h)

private theorem approx_dist_sup_sup_le {L} [Lattice L] [ContinuousValuedLattice L] (a b c d : L) : valuationDistance (a ⊔ b) (c ⊔ d) ≤
    valuationDistance a c + valuationDistance b d := by
  have h := valuation_distance_sup_sup_le b d c
  rw [sup_comm b c, sup_comm d c] at h
  exact (valuation_distance_triangle _ (c ⊔ b) _).trans (add_le_add (valuation_distance_sup_sup_le a c b) h)

open CompletedSubspaceFamily in
theorem exists_unique_extension_of_dense {x y : CompletedSubspaceFamily Λ M} (le : y ≤ x) (hx : x.degreeDefect ≠ ∞) (hy : y.degreeDefect ≠ ∞) {ε}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, IsDiscriminantCoprimePrime x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, IsDiscriminantCoprimePrime y f 𝔟 ε := by
  obtain ⟨η, hη, hx'⟩ := exists_near_gen_degree_lower_bound hx (ε := ε / 3) (by positivity)
  have h1 := min_le_left η (ε / 3)
  have h2 := min_le_right η (ε / 3)
  have hδ : 0 < min η (ε / 3) / 2 := by positivity
  refine ⟨_, hδ, (eventually_exists_degree_approx hy hδ).mono fun f ⟨lowerApproximant, h₀⟩ 𝔠
      hc ↦ ⟨lowerApproximant.meet_closed 𝔠, SaturatedGradedFamily.subspace_le_iff_coe_le.2 fun e ↦ inf_le_right,
    h₀.fin.meet_closed hc.fin, ?_, ?_⟩⟩
  · have h := approx_dist_inf_inf_le y x (gen Λ f lowerApproximant h₀.fin) (gen Λ f 𝔠 hc.fin)
    rw [inf_eq_left.2 le, ← gen_inf_eq f h₀.fin hc.fin] at h
    linarith [h₀.tendsto_of_approximation, hc.tendsto_of_approximation]
  have join : valuationDistance x (gen Λ f (lowerApproximant.ofWeightedSteps 𝔠) (h₀.fin.ofWeightedSteps hc.fin)) ≤ η := by
    have h := approx_dist_sup_sup_le y x (gen Λ f lowerApproximant h₀.fin) (gen Λ f 𝔠 hc.fin)
    rw [sup_eq_right.2 le, ← gen_sup_eq f h₀.fin hc.fin] at h
    linarith [h₀.tendsto_of_approximation, hc.tendsto_of_approximation]
  have hDenseRangeOrDegreeBound := SaturatedGradedFamily.drop h₀.fin hc.fin ∅
  rw [Finset.sum_empty, add_zero] at hDenseRangeOrDegreeBound
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.frobenius_Q_pos f
  have key : (lowerApproximant.meet_closed 𝔠).degreeDefect / Λ.Q f ≤ lowerApproximant.degreeDefect / Λ.Q f + 𝔠.degreeDefect / Λ.Q f - (lowerApproximant.ofWeightedSteps 𝔠).degreeDefect / Λ.Q f := by
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hQ.le
  linarith [hx' f _ _ join, h₀.dg, hc.dg]

private theorem exists_minimizer_with_gap (s : Finset (CompletedSubspaceFamily Λ M)) (chain : IsChain (· ≤ ·) (s : Set (CompletedSubspaceFamily Λ M)))
    (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ z ∈ s, m ≤ z := by
  obtain ⟨m, hm, hMinimizerCondition⟩ := s.exists_min_image CompletedSubspaceFamily.endomorphismRank hs
  exact ⟨m, hm, fun z hz ↦ (chain.total hm hz).elim id fun h ↦ h.eq_or_lt.elim
      (fun e ↦ e.symm.le)
    fun lt ↦ absurd (CompletedSubspaceFamily.strictMono_completed_family_rank lt) (not_lt.2 (hMinimizerCondition z hz))⟩

open Finset in
/-- A finite chain of finite-degree families admits simultaneous monotone approximants at all sufficiently high levels. -/
theorem eventually_exists_monotone_chain_lift (s : Finset (CompletedSubspaceFamily Λ M)) (chain : IsChain (· ≤ ·) (s : Set (CompletedSubspaceFamily Λ M)))
    (hs : ∀ x ∈ s, x.degreeDefect ≠ ∞)
    {ε} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : CompletedSubspaceFamily Λ M → SaturatedGradedFamily M, MonotoneOn F s ∧
        ∀ x ∈ s, IsDiscriminantCoprimePrime x f (F x) ε := by
  classical
  induction s using strongInduction generalizing ε with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hSideCondition
  · exact .of_forall
      fun _ ↦ ⟨fun _ ↦ SaturatedGradedFamily.const ⊥, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  obtain ⟨y, hy, hLeastChainMember⟩ := exists_minimizer_with_gap s chain hSideCondition
  have tsub := erase_ssubset hy
  have hEraseChain :=
    chain.mono (coe_subset.2 (erase_subset y s))
  have ht : ∀ x ∈ s.erase y, x.degreeDefect ≠ ∞ := fun x hx ↦ hs x (mem_of_mem_erase hx)
  rcases (s.erase y).eq_empty_or_nonempty with hEraseEmpty | hEraseNonempty
  · refine (eventually_exists_degree_approx (hs y hy) hε).mono fun f
      ⟨𝔟, hApproximationComparison⟩ ↦ ⟨fun _ ↦ 𝔟, fun _ _ _ _ _ ↦ le_rfl, fun x hx ↦ ?_⟩
    obtain rfl : x = y := by_contra fun e ↦ by simpa [hEraseEmpty] using mem_erase.2 ⟨e, hx⟩
    exact hApproximationComparison
  obtain ⟨m, hm, hLeAllRemaining⟩ := exists_minimizer_with_gap _ hEraseChain hEraseNonempty
  obtain ⟨δ, hδ, ext⟩ := exists_unique_extension_of_dense (hLeastChainMember m (mem_of_mem_erase hm)) (ht m hm) (hs y hy) hε
  refine ((ih _ tsub hEraseChain ht (lt_min hε hδ)).and ext).mono fun f ⟨⟨F, Fmono, hChainApproximation⟩, E⟩ ↦ ?_
  obtain ⟨𝔟, hApproxBelow, hApproximationComparison⟩ := E (F m) ((hChainApproximation m hm).mono (min_le_right _ _))
  refine ⟨fun z ↦ if z = y then 𝔟 else F z, fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases ay : a = y <;> by_cases hby : b = y <;> simp only [ay, hby, ite_true, ite_false]
    · exact le_rfl
    · exact hApproxBelow.trans
        (Fmono hm (mem_erase.2 ⟨hby, hb⟩) (hLeAllRemaining b (mem_erase.2 ⟨hby, hb⟩)))
    · exact absurd (le_antisymm (hby ▸ hab) (hLeastChainMember a ha)) ay
    · exact Fmono (mem_erase.2 ⟨ay, ha⟩) (mem_erase.2 ⟨hby, hb⟩) hab
  · by_cases e : x = y
    · simp only [e, ite_true]; exact hApproximationComparison
    · simp only [e, ite_false]; exact (hChainApproximation x (mem_erase.2 ⟨e, hx⟩)).mono (min_le_left _ _)

open SaturatedGradedFamily in
omit [Infinite K] in
theorem bundle_le_const_top (𝔟 : SaturatedGradedFamily M) : 𝔟 ≤ const ⊤ :=
  subspace_le_iff_coe_le.2 fun e ↦ by rw [const_top_family_apply]; exact le_top
open SaturatedGradedFamily in
omit [Infinite K] in
theorem const_bot_le_bundle (𝔟 : SaturatedGradedFamily M) : const ⊥ ≤ 𝔟 :=
  subspace_le_iff_coe_le.2 fun e ↦ by rw [const_bot_family_apply]; exact bot_le

open SaturatedGradedFamily CompletedSubspaceFamily in
/-- At sufficiently high levels, a finite chain of finite-degree families admits monotone approximants fixing top and bottom. -/
theorem eventually_exists_bounded_chain_lift (s : Finset (CompletedSubspaceFamily Λ M)) (chain : IsChain (· ≤ ·) (s : Set (CompletedSubspaceFamily Λ M)))
    (hs : ∀ x ∈ s, x.degreeDefect ≠ ∞) {ε} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : CompletedSubspaceFamily Λ M →
        SaturatedGradedFamily M, MonotoneOn F s ∧
      (∀ x ∈ s, IsDiscriminantCoprimePrime x f (F x) ε) ∧ F ⊤ = const ⊤ ∧ F ⊥ = const ⊥ := by
  classical
  have tb : (⊤ : CompletedSubspaceFamily Λ M) = ⊥ → const (⊤ : M.Sub Unit) = const ⊥ :=
      fun e ↦ congrArg const (by
    rw [← top_family_apply (Λ := Λ) OnePoint.infty, e, bot_family_apply])
  refine (eventually_exists_monotone_chain_lift s chain hs hε).mono fun f ⟨F, Fmono, hChainApproximation⟩ ↦
    ⟨fun z ↦ if z = ⊤ then const ⊤ else if z =
        ⊥ then const ⊥ else F z, fun a ha b hb hab ↦ ?_,
      fun x hx ↦ ?_, by simp, ?_⟩
  ·
    dsimp only
    split_ifs <;> first | exact bundle_le_const_top _ | exact const_bot_le_bundle _ | exact Fmono ha hb hab |
        simp_all
  · dsimp only
    split_ifs with guardedStatusWeight encodedStatusWeight
    · rw [guardedStatusWeight, ← const_family_top]; exact const_is_degree_approximation f ⊤ hε.le
    · rw [encodedStatusWeight, ← const_family_bot]; exact const_is_degree_approximation f ⊥ hε.le
    · exact hChainApproximation x hx
  · by_cases h : (⊥ : CompletedSubspaceFamily Λ M) = ⊤
    · simp only [h, ite_true]; exact tb h.symm
    · simp only [h, ite_false, ite_true]

omit [Infinite K] in
theorem integrable_step_sub_strict_baseline (c : FiniteGradedFamilyFiltration M) (χ : SaturatedGradedFamily M → ℝ) (h₀ : χ (SaturatedGradedFamily.const ⊥) = 0) :
    Integrable fun a ↦ χ (c.step a) - if a ≤ 0 then χ (SaturatedGradedFamily.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_chain_step_sub_baseline c.anti c.fin
    (fun a ha ↦ le_antisymm (bundle_le_const_top _) (hlo.symm.trans_le (c.anti ha)))
    (fun a ha ↦ le_antisymm ((c.anti ha).trans_eq hhi) (const_bot_le_bundle _)) χ h₀

open SaturatedGradedFamily in
omit [Infinite K] in
theorem integrable_finite_filtration_degree (c : FiniteGradedFamilyFiltration M) : Integrable fun a ↦ (c.step a).degreeDefect := by
  simpa [(const_family_bounded_zero_defect ⊤).2] using integrable_step_sub_strict_baseline c degreeDefect (const_family_bounded_zero_defect ⊥).2

open ValuedFiltration in
/-- Builds a finite family filtration by lifting the steps monotonically and sending the extreme steps to the corresponding constants. -/
def filtrationOfMonotoneStepLift (y : CompletedFamilyFiltration Λ M) (fin : (range y.step).Finite) (F : CompletedSubspaceFamily Λ M → SaturatedGradedFamily M)
    (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).HasBoundedDegreeDefect) (top : F ⊤ = SaturatedGradedFamily.const ⊤)
        (bot : F ⊥ = SaturatedGradedFamily.const ⊥) : FiniteGradedFamilyFiltration M where
  step a := F (y.step a)
  fin := (fin.image F).subset (by rintro _ ⟨a, rfl⟩; exact mem_image_of_mem F (mem_range_self a))
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := exists_lt_step_eq_of_finite_range fin a
    exact ⟨a - b, sub_pos.2 hb, fun s hs ↦ congrArg F
      (le_antisymm ((y.anti (by linarith [hs.1] : b ≤ s)).trans_eq e) (y.anti hs.2))⟩
  low := by
    obtain ⟨R, hR⟩ := exists_bounded_support_of_finite_range fin
    exact ⟨-R, (congrArg F (hR.low _ le_rfl)).trans top⟩
  high := by
    obtain ⟨R, hR⟩ := exists_bounded_support_of_finite_range fin
    exact ⟨R + 1, (congrArg F (hR.high _ (by linarith))).trans bot⟩

open CompletedSubspaceFamily in
theorem gen_eq_const_of_eq_const {f} {𝔟 : SaturatedGradedFamily M} {S : M.Sub Unit} (e : 𝔟 = SaturatedGradedFamily.const S) (h : 𝔟.HasBoundedDegreeDefect) :
    gen Λ f 𝔟 h = constantLift Λ S := by
  subst e
  exact ext fun s ↦ congrFun (gen_const_apply_eq f S h) s

open ValuedFiltration CompletedSubspaceFamily Real ENNReal in
/-- A finite-step filtration with finite step degrees admits lifts at all sufficiently high levels with controlled distance and normalized degree. -/
theorem eventually_exists_finite_step_lift {y : CompletedFamilyFiltration Λ M} (fin : (range y.step).Finite)
    (hy : ∀ a, (y.step a).degreeDefect ≠ ∞) {ε}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : FiniteGradedFamilyFiltration M, dist y (c.toCompletedFiltration Λ f) ≤ ε ∧ c.degreeDefect / Λ.Q f ≤
        y.degreeDefect + ε := by
  obtain ⟨R, hR⟩ := exists_bounded_support_of_finite_range fin
  have hR₀ := R.2
  obtain ⟨δ, hδ, hMeshUpper⟩ := exists_pos_mul_lt (lt_min (pow_pos hε 2) hε) (16 * (R : ℝ) ^ 2 + 2 * R)
  have δ₁ : 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 :=
      by nlinarith [min_le_left (ε ^ 2) ε, mul_nonneg hR₀ hδ.le]
  have δ₂ : 2 * (R : ℝ) * δ ≤ ε :=
      by nlinarith [min_le_right (ε ^ 2) ε, mul_nonneg (sq_nonneg (R : ℝ)) hδ.le]
  have hs : ∀ x ∈ fin.toFinset, x.degreeDefect ≠ ∞ := fun x hx ↦ by
    obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx
    exact hy a
  have chain : IsChain (· ≤ ·) (fin.toFinset : Set (CompletedSubspaceFamily Λ M)) := by
    rw [fin.coe_toFinset]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    rcases le_total a b with h | h
    exacts [Or.inr (y.anti h), Or.inl (y.anti h)]
  filter_upwards [eventually_exists_bounded_chain_lift fin.toFinset chain hs hδ] with f ⟨F, mono, good, top, bot⟩
  rw [fin.coe_toFinset] at mono
  have hStepDegreeApproximation := fun a ↦
      good _ (fin.mem_toFinset.2 (mem_range_self a))
  let c := filtrationOfMonotoneStepLift y fin F mono (fun a ↦ (hStepDegreeApproximation a).fin) top bot
  have step : ∀ a, (c.toCompletedFiltration Λ f).step a = gen Λ f (F (y.step a)) (hStepDegreeApproximation a).fin := fun a ↦
      IsValuedFiltration.filtration_action_step2 _ a
  refine ⟨c, ?_, ?_⟩
  ·
    have hW : HasPrimeSupportInClosedInterval (c.toCompletedFiltration Λ f) R :=
      ⟨fun a ha ↦ by rw [step, gen_eq_const_of_eq_const ((congrArg F (hR.low a ha)).trans top), const_family_top],
        fun a ha ↦ by rw [step, gen_eq_const_of_eq_const ((congrArg F (hR.high a ha)).trans bot), const_family_bot]⟩
    refine (dist_le_of_bounded_steps_rel_le (ε := δ) hR₀ hR hW (fun a ↦ ?_) (fun a ↦ ?_)).trans ?_
    · rw [step]
      exact (rel_le_valuation_distance _ _).trans (hStepDegreeApproximation a).tendsto_of_approximation
    · rw [step]
      exact (rel_le_valuation_distance _ _).trans ((valuation_distance_comm _ _).trans_le (hStepDegreeApproximation a).tendsto_of_approximation)
    · exact (sqrt_le_sqrt δ₁).trans_eq (sqrt_sq hε.le)
  ·
    have hApproximationIdentity : y.degreeDefect = ∫ a, (y.step a).degreeDefect.toReal := by
      rw [CompletedFamilyFiltration.degreeDefect, extended_degree_eq_ofReal_integral fin hy,
          toReal_ofReal (integral_nonneg fun _ ↦ toReal_nonneg)]
    have hStepDegreeIntegrable : Integrable fun a ↦ (y.step a).degreeDefect.toReal := by
      simpa [completed_degree_top] using integrable_chain_step_sub_baseline y.anti fin (fun a ha ↦ hR.low a ha)
        (fun a (ha : (R : ℝ) + 1 ≤ a) ↦ hR.high a (by linarith)) (fun x : CompletedSubspaceFamily Λ M ↦ x.degreeDefect.toReal)
            (by simp [completed_degree_bot])
    have ii : Integrable ((Ioc (-(R : ℝ)) R).indicator fun _ ↦ δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    rw [FiniteGradedFamilyFiltration.degreeDefect, ← integral_div]
    refine (integral_mono (g := fun a ↦
        (y.step a).degreeDefect.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ ↦ δ) a)
      ((integrable_finite_filtration_degree c).div_const _) (hStepDegreeIntegrable.add ii) fun a ↦ ?_).trans ?_
    · change (F (y.step a)).degreeDefect / (Λ.Q f : ℝ) ≤
        (y.step a).degreeDefect.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ ↦ δ) a
      by_cases ha : a ∈ Ioc (-(R : ℝ)) R
      · rw [indicator_of_mem ha]
        exact (hStepDegreeApproximation a).dg
      · rw [indicator_of_notMem ha, add_zero]
        obtain ⟨S, e⟩ : ∃ S, F (y.step a) = SaturatedGradedFamily.const S := (not_and_or.1 ha).elim
          (fun h ↦ ⟨⊤, (congrArg F (hR.low a (not_lt.1 h))).trans top⟩)
          fun h ↦ ⟨⊥, (congrArg F (hR.high a (not_le.1 h))).trans bot⟩
        rw [e, (SaturatedGradedFamily.const_family_bounded_zero_defect S).2, zero_div]
        exact toReal_nonneg
    · rw [integral_add hStepDegreeIntegrable ii, ← hApproximationIdentity, integral_indicator_const _ measurableSet_Ioc,
        volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      linarith

/-- Every completed filtration admits a finite family filtration approximation at every sufficiently high level. -/
theorem eventually_exists_filtration_approx (ξ : CompletedFamilyFiltration Λ M) {ε} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : FiniteGradedFamilyFiltration M, dist ξ (c.toCompletedFiltration Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, d⟩ := exists_finite_range_near_penalty_le ξ (half_pos hε)
  filter_upwards [eventually_exists_finite_step_lift fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith)⟩

/-- A finite-degree filtration admits approximants at every sufficiently high level with both distance and excess normalized degree bounded by the tolerance. -/
theorem eventually_exists_filtration_degree_le {ξ : CompletedFamilyFiltration Λ M} (h : ξ.HasFiniteFiltrationDegree) {ε} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : FiniteGradedFamilyFiltration M, dist ξ (c.toCompletedFiltration Λ f) ≤ ε ∧ c.degreeDefect / Λ.Q f ≤ ξ.degreeDefect + ε := by
  obtain ⟨y, fin, hy, d, hd⟩ := exists_finite_steps_degree_le h (half_pos hε)
  filter_upwards [eventually_exists_finite_step_lift fin hy (half_pos hε)] with f ⟨c, hc, hcd⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith), by linarith⟩

end FractionalDegreeApproximation
end PolynomialFiltrations
end Shukta
end
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace CompletedFamilyFiltration
variable (ξ η : CompletedFamilyFiltration Λ M) (s : OnePoint K) (z z' : M.F)
/-- Two completed filtrations admit approximations at a common level above any given lower bound. -/
theorem exists_common_high_level_filtration {ε : ℝ} (hε : 0 < ε) f₀ :
    ∃ f ≥ f₀, ∃ c c' : FiniteGradedFamilyFiltration M, dist ξ (c.toCompletedFiltration Λ f) ≤ ε ∧ dist η (c'.toCompletedFiltration Λ f) ≤ ε :=
  ((eventually_ge_atTop f₀).and ((FractionalDegreeApproximation.eventually_exists_filtration_approx ξ hε).and
    (FractionalDegreeApproximation.eventually_exists_filtration_approx η hε))).exists.imp
      fun _ ⟨hf, ⟨c, hc⟩, c', hc'⟩ ↦ ⟨hf, c, c', hc, hc'⟩
/-- Above any specified level, a finite-degree filtration admits an approximation within the tolerance in distance and excess normalized degree. -/
theorem exists_high_level_degree_approx (h : ξ.HasFiniteFiltrationDegree) {ε : ℝ} (hε : 0 < ε) f₀ :
    ∃ f ≥ f₀, ∃ c : FiniteGradedFamilyFiltration M, dist ξ (c.toCompletedFiltration Λ f) ≤ ε ∧ c.degreeDefect / Λ.Q f ≤ ξ.degreeDefect + ε :=
  ((eventually_ge_atTop f₀).and (FractionalDegreeApproximation.eventually_exists_filtration_degree_le h hε)).exists
/-- The extended degree of a limit is bounded by the lower limit of the extended degrees. -/
theorem extended_degree_le_liminf (x : ℕ → CompletedFamilyFiltration Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.extendedFiltrationDegree ≤ liminf (fun n ↦ (x n).extendedFiltrationDegree) atTop :=
  le_of_forall_lt_imp_le_of_dense fun d hd ↦
    le_liminf_of_le (h := (h.eventually (FractionalDegreeApproximation.lowerSemicontinuous_extended_degree ξ d hd)).mono fun _ ↦ le_of_lt)
theorem law_completed_filtration_eval : (ξ.evaluationFiber s).slopeMeasure = ξ.slopeMeasure := ValuedFiltration.slope_measure_map_valuation_preserving _ _ _ ξ
theorem norm_completed_filtration_eval : radialNorm (ξ.evaluationFiber s) = radialNorm ξ := (ValuedFiltration.pairing_le_map_and_radial_norm_eq _ _ _ ξ ξ).2
theorem evaluation_fiber_smul_of_ne_zero (a : ℝ≥0) : (a • ξ).evaluationFiber s = a • ξ.evaluationFiber s := ValuedFiltration.map_valuation_preserving_smul _ _ _ a ξ
theorem inner_le_eval_inner : conePairing ξ η ≤ conePairing (ξ.evaluationFiber s) (η.evaluationFiber s) := (ValuedFiltration.pairing_le_map_and_radial_norm_eq _ _ _ ξ η).1
open CompletedSubspaceFamily in
theorem dist_triple_fiber_scaled_le : dist (ξ.evaluationFiber s) (η.evaluationFiber s) ≤ dist ξ η := by
  simpa [evaluationFiber] using (ValuedFiltration.lipschitzWith_map_valuation_preserving (ev s) (val_eval_eq_family_val s) (top_family_apply s)).dist_le_mul ξ η
open CompletedSubspaceFamily in
theorem tendsto_eval_inner_cofinite : Tendsto (fun s ↦ conePairing (ξ.evaluationFiber s) (η.evaluationFiber s)) cofinite (𝓝 (conePairing ξ η)) :=
  ValuedFiltration.tendsto_pairing_of_inf_val_tendsto (fun s : OnePoint K ↦ ev (Λ := Λ) (M := M) s) val_eval_eq_family_val top_family_apply
    tendsto_subspace_inf ξ η
/-- Evaluation distributes over convolution when the evaluated inner product is bounded above by the completed inner product. -/
theorem eval_box_of_inner_le (h : conePairing (ξ.evaluationFiber s) (η.evaluationFiber s) ≤ conePairing ξ η) : evaluationFiber (ξ ⊞₂ η) s = ξ.evaluationFiber s ⊞₂ η.evaluationFiber s :=
  ValuedFiltration.map_box_of_pairing_eq _ _ _ ξ η (h.antisymm (inner_le_eval_inner ξ η s))
/-- Completed filtrations are equal if their evaluations agree at every projective point. -/
theorem completed_filtration_ext_eval (h : ∀ s, ξ.evaluationFiber s = η.evaluationFiber s) : ξ = η :=
  ValuedFiltration.ext (funext fun a ↦ CompletedSubspaceFamily.ext fun s ↦ congrArg (ValuedFiltration.step · a) (h s))
theorem eval_const_filtration : (constantLift Λ z).evaluationFiber s = z := ValuedFiltration.ext (funext fun a ↦ (ValuedFiltration.step_map_valuation_preserving _ _ _ _ a).trans rfl)
theorem inner_const_filtration_eq : conePairing (constantLift Λ z) (constantLift Λ z') = conePairing z z' := ValuedFiltration.pairing_map_of_preserves_inf _ _ _ (fun a b ↦ CompletedSubspaceFamily.const_family_inf a b) z z'
theorem const_filtration_smul (a : ℝ≥0) : constantLift Λ (a • z) = a • constantLift Λ z := ValuedFiltration.map_valuation_preserving_smul _ _ _ a z
theorem extended_degree_const_filtration : (constantLift Λ z).extendedFiltrationDegree = 0 :=
  (lintegral_congr fun a ↦ CompletedSubspaceFamily.completed_degree_const_eq_zero (z.step a)).trans lintegral_zero
end CompletedFamilyFiltration
namespace FiniteGradedFamilyFiltration
variable (c c' : FiniteGradedFamilyFiltration M) (f : ℕ)
theorem eval_to_completed_filtration (s : OnePoint K) : (c.toCompletedFiltration Λ f).evaluationFiber s = c.evaluationFiber (toRealCoordinates (Λ.inverseIterate f s)) :=
  ValuedFiltration.ext (funext fun a ↦ (ValuedFiltration.step_map_valuation_preserving _ _ _ _ a).trans rfl)
theorem inner_to_completed_filtration : conePairing (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f) = c.genericFiberPairing c' := by
  have inj : Function.Injective fun s : K ↦ Λ.up f s := fun a b e ↦ by
    simpa [IsAdmissibleReindexing.inverse_iterate_apply_up] using congrArg (Λ.inverseIterate f) e
  have lim := (CompletedFamilyFiltration.tendsto_eval_inner_cofinite (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f)).comp inj.tendsto_cofinite
  rw [genericFiberPairing]
  refine (lim.congr fun s ↦ ?_).limUnder_eq.symm
  simp [eval_to_completed_filtration, IsAdmissibleReindexing.inverse_iterate_apply_up]
  rfl
theorem pairing_to_completed_filtration (s : OnePoint K) (z : M.F) :
    CompletedFamilyFiltration.asymptoticJetPairing s z (c.toCompletedFiltration Λ f) = c.asymptoticJetPairing (projectiveChartMatrix (Λ.inverseIterate f s)) (Λ.Q f • z) / Λ.Q f := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := by simp [IsAdmissibleReindexing.Q, Λ.q_pos.ne']
  set g := projectiveChartMatrix (Λ.inverseIterate f s)
  have e : ∀ a, (c.step a).asymptoticJetPairing g (Λ.Q f • z) = CompletedSubspaceFamily.asymptoticJetPairing s z ((c.toCompletedFiltration Λ f).step
      a) * Λ.Q f := fun a ↦ by
    simp [g, toCompletedFiltration, CompletedSubspaceFamily.completed_pairing_gen, SaturatedGradedFamily.normalizedLevelPairing, hQ]
  have constantLift : ∀ a S, c.step a = SaturatedGradedFamily.const S → (SaturatedGradedFamily.const S).asymptoticJetPairing g (Λ.Q f • z) = Λ.Q f * conePairing (ValuedFiltration.unitStep
      S) z :=
    fun a S hS ↦ by
      rw [← hS, e]
      simp [toCompletedFiltration, FractionalDegreeApproximation.gen_eq_const_of_eq_const hS, CompletedSubspaceFamily.pairing_const_family_eq_inner, mul_comm]
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  have top := (constantLift a₀ ⊤ h₀).trans (by rw [ValuedFiltration.pairing_unit_step_top_eq_moment])
  have bot : (SaturatedGradedFamily.const ⊥ : SaturatedGradedFamily M).asymptoticJetPairing g (Λ.Q f • z) = 0 := by simp [constantLift a₁ ⊥ h₁, ValuedFiltration.unit_step_bot_eq_zero]
  have eq : ∀ a, CompletedSubspaceFamily.asymptoticJetPairing s z ((c.toCompletedFiltration Λ f).step a) - (if a ≤ 0 then CompletedSubspaceFamily.asymptoticJetPairing s z (⊤ : CompletedSubspaceFamily Λ M) else
      0) =
      ((c.step a).asymptoticJetPairing g (Λ.Q f • z) - if a ≤ 0 then (SaturatedGradedFamily.const ⊤ : SaturatedGradedFamily M).asymptoticJetPairing g (Λ.Q f • z) else
          0) / Λ.Q f :=
    fun a ↦ by
      rw [e, top, ← CompletedSubspaceFamily.const_family_top, CompletedSubspaceFamily.pairing_const_family_eq_inner, ValuedFiltration.pairing_unit_step_top_eq_moment]
      split_ifs <;> simp [sub_div, hQ]
  have int := (FractionalDegreeApproximation.integrable_step_sub_strict_baseline c (fun b ↦ b.asymptoticJetPairing g (Λ.Q f • z)) bot).div_const (Λ.Q f
      : ℝ)
  rw [CompletedFamilyFiltration.asymptoticJetPairing, ValuedFiltration.integrated_degree_eq_centered_integral (int.congr (ae_of_all _ fun a ↦ (eq a).symm)), asymptoticJetPairing, ←
      integral_div]
  refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun a (ha : a ≠ 0) ↦ ?_)
  beta_reduce
  rw [eq, top, ValuedFiltration.slope_moment_smul]
  rcases ha.lt_or_gt with h | h <;> simp [h, h.le, h.not_ge, h.le.not_gt]
/-- A finite family filtration gives a completed filtration of finite degree bounded by its normalized degree. -/
theorem degree_to_completed_filtration_le : (c.toCompletedFiltration Λ f).HasFiniteFiltrationDegree ∧ (c.toCompletedFiltration Λ f).degreeDefect ≤ c.degreeDefect / Λ.Q f := by
  have le : (c.toCompletedFiltration Λ f).extendedFiltrationDegree ≤ ENNReal.ofReal (c.degreeDefect / Λ.Q f) := by
    rw [degreeDefect, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((FractionalDegreeApproximation.integrable_finite_filtration_degree
        c).div_const _)
      (ae_of_all _ fun a ↦ div_nonneg (c.step a).degree_defect_nonneg (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a ↦ CompletedSubspaceFamily.degree_gen_le_normalized_degree f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le, ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun a ↦ (c.step a).degree_defect_nonneg) (Λ.Q f).coe_nonneg) le⟩
end FiniteGradedFamilyFiltration
end PolynomialFiltrations
end Shukta
end
end
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L] {x : ValuedFiltration L}

theorem integrated_degree_integrability {χ} (h₀ : χ ⊥ = 0) (S : L) : integratedFiltrationDegree χ (unitStep S) = χ S := by
  have e1 : EqOn (fun a ↦ χ ((unitStep S).step a)) ((Ioc 0 1).indicator fun _ ↦ χ S) (Ioi 0) :=
    fun a (ha : 0 < a) ↦ by by_cases h : a ≤ 1 <;> simp [step_unit_step, indicator, ha, ha.not_ge, h, h₀]
  have e2 : ∫ a in Iic (0:ℝ), (χ ((unitStep S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ by rw [unit_step_eq_top_of_nonpos S ha, sub_self]
  rw [integratedFiltrationDegree, e2, setIntegral_congr_fun measurableSet_Ioi e1,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
  simp

theorem filtration_integral_map_steps {L'} [NormalizedCompleteValuedLattice L'] (f : L →o L') statusFlagWeight
    ht χ x :
    integratedFiltrationDegree χ (mapValuationPreserving f statusFlagWeight ht x) = integratedFiltrationDegree (fun S ↦ χ (f S)) x := by
  simp only [integratedFiltrationDegree, step_map_valuation_preserving, ht]

theorem finite_step_range_map_steps {L'} [NormalizedCompleteValuedLattice L'] (f : L →o L') statusFlagWeight
    ht (hx : (range x.step).Finite) : (range (mapValuationPreserving f statusFlagWeight ht x).step).Finite :=
  (hx.image f).subset <| range_subset_iff.2 fun a ↦
    ⟨_, mem_range_self a, (step_map_valuation_preserving f statusFlagWeight ht x a).symm⟩

variable (hx : (range x.step).Finite)
include hx

private theorem measurable_apply_step_of_finite_range (χ : L → ℝ) : Measurable fun a ↦ χ (x.step a) := by
  intro t _
  have e : (fun a ↦ χ (x.step a)) ⁻¹' t = ⋃ v ∈ {v ∈ range x.step | χ v ∈ t}, x.step ⁻¹' {v} := by
    ext a
    simp
  exact e ▸ (hx.subset (sep_subset _ _)).measurableSet_biUnion fun v _ ↦
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrableOn_finite_step_of_measure_ne (χ : L → ℝ) {s} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a ↦ χ (x.step a)) s := by
  obtain ⟨M, hM⟩ := (hx.image fun v ↦ ‖χ v‖).bddAbove
  exact Measure.integrableOn_of_bounded hs (measurable_apply_step_of_finite_range hx χ).aestronglyMeasurable
    (M := M) (Eventually.of_forall fun a ↦ hM ⟨_, mem_range_self a, rfl⟩)

theorem integrableOn_step_Ioi_of_bot_zero {χ : L → ℝ} (h₀ : χ ⊥ = 0) :
    IntegrableOn (fun a ↦ χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := exists_bounded_support_of_finite_range hx
  exact (integrableOn_finite_step_of_measure_ne hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun a ⟨ha, h⟩ ↦ by
      rw [hR.high a (not_le.1 fun h' ↦ h ⟨ha, h'⟩), h₀]

theorem integrableOn_step_sub_top_Iic (χ : L → ℝ) : IntegrableOn (fun a ↦ χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := exists_bounded_support_of_finite_range hx
  exact (integrableOn_finite_step_of_measure_ne hx (fun S ↦ χ S - χ ⊤) (s := Ioc (-(R:ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ⟨ha, h⟩ ↦ by
      rw [hR.low a (not_lt.1 fun h' ↦ h ⟨h', ha⟩), sub_self]

private theorem filtration_integral_add {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integratedFiltrationDegree (fun S ↦ χ S + ψ S) x = integratedFiltrationDegree χ x + integratedFiltrationDegree ψ x := by
  simp only [integratedFiltrationDegree, add_sub_add_comm]
  rw [integral_add (integrableOn_step_Ioi_of_bot_zero hx h₀) (integrableOn_step_Ioi_of_bot_zero hx h₀'),
    integral_add (integrableOn_step_sub_top_Iic hx χ) (integrableOn_step_sub_top_Iic hx ψ)]
  ring

theorem filtration_integral_sub {χ ψ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integratedFiltrationDegree (fun S ↦ χ S - ψ S) x = integratedFiltrationDegree χ x - integratedFiltrationDegree ψ x := by
  rw [eq_sub_iff_add_eq, ← filtration_integral_add hx (by simp [h₀, h₀']) h₀']
  simp

theorem filtration_integral_finset_sum {ι} s {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    integratedFiltrationDegree (fun S ↦ ∑ i ∈ s, χ i S) x = ∑ i ∈ s, integratedFiltrationDegree (χ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integratedFiltrationDegree]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    exact filtration_integral_add hx (h₀ i) (by simp [h₀])

theorem filtration_integral_eq_integral_step {χ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    integratedFiltrationDegree χ x = ∫ a, χ (x.step a) := by
  simp only [integratedFiltrationDegree, h₁, sub_zero]
  rw [add_comm]
  exact intervalIntegral.integral_Iic_add_Ioi (by simpa [h₁] using integrableOn_step_sub_top_Iic hx χ)
    (integrableOn_step_Ioi_of_bot_zero hx h₀)

theorem filtration_integral_mono_of_top_eq {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : integratedFiltrationDegree χ x ≤ integratedFiltrationDegree ψ x := by
  simp only [integratedFiltrationDegree, ← h₁]
  exact add_le_add
    (setIntegral_mono (integrableOn_step_Ioi_of_bot_zero hx h₀) (integrableOn_step_Ioi_of_bot_zero hx h₀') le)
    (setIntegral_mono (integrableOn_step_sub_top_Iic hx χ) (h₁ ▸ integrableOn_step_sub_top_Iic hx ψ)
      fun a ↦ sub_le_sub_right (le a) _)

end ValuedFiltration
namespace ValuedFiltration
open MetricCone ContinuousValuedLattice
variable {L} [NormalizedCompleteValuedLattice L] {χ ψ : L → ℝ} {x y : ValuedFiltration L}

/-- Subtracts the value at the top element from the step value on nonpositive levels. -/
def centeredStepValue (χ : L → ℝ) (x : ValuedFiltration L) a := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem filtration_integral_eq_centered_integral (int : Integrable (centeredStepValue χ x)) :
    integratedFiltrationDegree χ x = ∫ a, centeredStepValue χ x a :=
  integrated_degree_eq_centered_integral int

theorem filtration_integral_zero_filtration (h₀ : χ ⊥ = 0) : integratedFiltrationDegree χ (0 : ValuedFiltration L) = 0 := by
  rw [integratedFiltrationDegree, setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ ?_,
    setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ ?_, add_zero]
  · simp [zero_filtration_step, mem_Iic.1 ha]
  · simp [zero_filtration_step, not_le.2 (mem_Ioi.1 ha), h₀]

theorem filtration_integral_const_mul c χ (x : ValuedFiltration L) :
    integratedFiltrationDegree (fun S ↦ c * χ S) x = c * integratedFiltrationDegree χ x := by
  simp only [integratedFiltrationDegree, ← mul_sub, integral_const_mul, mul_add]

private theorem set_integral_div_of_scale_invariant {s} (hs : MeasurableSet s) {t} (ht : 0 < t)
    (stable_of_generated_subspace : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  have e : (s.indicator fun a ↦ f (a / t)) = fun a ↦ s.indicator f (a / t) := by
    ext a
    by_cases h : a ∈ s <;> simp [indicator, h, stable_of_generated_subspace]
  rw [← integral_indicator hs, ← integral_indicator hs, e, Measure.integral_comp_div, abs_of_pos ht,
    smul_eq_mul]

theorem filtration_integral_smul_filtration (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : ValuedFiltration L) :
    integratedFiltrationDegree χ (t • x) = t * integratedFiltrationDegree χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [filtration_integral_zero_filtration h₀]
  have ht' : (0 : ℝ) < t := by positivity
  simp only [integratedFiltrationDegree, smul_filtration_step ht]
  rw [set_integral_div_of_scale_invariant measurableSet_Ioi ht'
      (fun a ↦ by simp [lt_div_iff₀ ht']) (fun a ↦ χ (x.step a)),
    set_integral_div_of_scale_invariant measurableSet_Iic ht'
      (fun a ↦ by simp [div_le_iff₀ ht']) (fun a ↦ χ (x.step a) - χ ⊤),
    mul_add]

theorem lintegral_step_smul {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : ValuedFiltration L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [zero_filtration_step, apply_ite ε, h₀, h₁]
  have ht' := inv_ne_zero (NNReal.coe_ne_zero.2 ht)
  have e := lintegral_map_equiv (fun a ↦ ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
    (μ := volume)
  rw [show ⇑(MeasurableEquiv.mulRight₀ _ ht') = (· * (t : ℝ)⁻¹) from rfl,
    Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv] at e
  simpa [smul_filtration_step ht, div_eq_mul_inv] using e.symm

/-- A function difference bound by rank distance yields the stated Lipschitz bound for its filtration integral. -/
theorem filtration_integral_sub_le_dist {C : ℝ} (hC : 0 ≤ C) (nonexpansive : ∀ S T, χ S - χ T ≤ C * valuationDistance S T)
    (hx : Integrable (centeredStepValue χ x)) (hy : Integrable (centeredStepValue χ y)) :
    integratedFiltrationDegree χ x - integratedFiltrationDegree χ y ≤ C * √(totalValuation L) * dist x y := by
  rw [filtration_integral_eq_centered_integral hx, filtration_integral_eq_centered_integral hy, ← integral_sub hx hy]
  have hd := integral_step_dist_le_sqrt_mass_mul_dist x y
  calc _ ≤ ∫ a, C * valuationDistance (x.step a) (y.step a) :=
        integral_mono (hx.sub hy) (hd.1.const_mul C) fun a ↦ by
          simp only [centeredStepValue, Pi.sub_apply]; linarith [nonexpansive (x.step a) (y.step a)]
    _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hd.2 hC

/-- A rank difference bound on comparable pairs gives a one-sided bound by the lattice rank distance for all pairs. -/
theorem _root_.Shukta.ContinuousValuedLattice.sub_le_rank_dist_of_ordered_abs_bound {C}
    (jetPairingDifference : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T)) S T :
    χ S - χ T ≤ C * valuationDistance S T := by
  have hm := congrArg (C * ·) (val_sup_add_val_inf S T)
  rw [valuationDistance]
  linarith [jetPairingDifference S (S ⊓ T) inf_le_left, jetPairingDifference T (S ⊓ T) inf_le_right,
    le_abs_self (χ S - χ (S ⊓ T)), neg_abs_le (χ T - χ (S ⊓ T))]

/-- An integrable centered lower and upper bound give integrability of a measurable centered step function. -/
theorem integrable_centered_step_of_bounds {lo hi : ℝ → ℝ} (profile_measurable : Measurable fun a ↦ χ (x.step a))
    (hlo : Integrable fun a ↦ lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a ↦ hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (centeredStepValue χ x) := by
  refine integrable_of_le_of_le (profile_measurable.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a ↦ ?_) (.of_forall fun a ↦ ?_)
    hlo hhi
  all_goals simp only [centeredStepValue]; linarith [le a]

theorem truncate_mem_Icc_inf_sup_zero A (x : ValuedFiltration L) : x.truncateRange A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩ <;> simp only [step_inf_filtrations, step_sup_filtrations, zero_filtration_step, step_truncate_range] <;>
    split_ifs <;> first
      | exact le_top | exact bot_le | exact inf_le_left | exact le_sup_left
      | (exfalso; linarith [A.coe_nonneg]) | simp

end ValuedFiltration
end Shukta
end
end
@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space ContinuousValuedLattice
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace CompletedFiltrationPairings

open CompletedSubspaceFamily in
theorem completed_local_pairing_bot s z : asymptoticJetPairing s z (⊥ : CompletedSubspaceFamily Λ M) = 0 := by
  rw [← const_family_bot, pairing_const_family_eq_inner, ValuedFiltration.unit_step_bot_eq_zero, cone_pairing_zero_left]
open CompletedSubspaceFamily in
theorem completed_local_pairing_top s z : asymptoticJetPairing s z (⊤ : CompletedSubspaceFamily Λ M) = z.slopeMoment := by
  rw [← const_family_top, pairing_const_family_eq_inner, ValuedFiltration.unit_step_top_eq_const_one, ValuedFiltration.pairing_const_eq_mul_moment, one_mul]
theorem completed_pairing_single_step s (z : M.F) (x : CompletedSubspaceFamily Λ M) : CompletedFamilyFiltration.asymptoticJetPairing s z (ValuedFiltration.unitStep x) = CompletedSubspaceFamily.asymptoticJetPairing s z x :=
  ValuedFiltration.integrated_degree_integrability (completed_local_pairing_bot s z) x
theorem completed_filtration_pairing_smul (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : CompletedFamilyFiltration Λ M) :
    CompletedFamilyFiltration.asymptoticJetPairing s z (a • ξ) = a * CompletedFamilyFiltration.asymptoticJetPairing s z ξ :=
  ValuedFiltration.filtration_integral_smul_filtration (completed_local_pairing_bot s z) a ξ

omit [Infinite K] in
/-- Rescales a finite filtration by dividing each step index by a positive scalar. -/
def rescaleFiniteFiltration (c : FiniteGradedFamilyFiltration M) (a : ℝ) (ha : 0 < a) : FiniteGradedFamilyFiltration M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun b ↦ ⟨b / a, rfl⟩)
  deg _ := c.deg _
  anti _ _ h := c.anti ((div_le_div_iff_of_pos_right ha).2 h)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht ↦ h _ ⟨?_, (div_le_div_iff_of_pos_right ha).2 ht.2⟩⟩
    rw [show b / a - ε = (b - ε * a) / a by field_simp]
    exact (div_lt_div_iff_of_pos_right ha).2 ht.1
  low := by
    obtain ⟨b, hb⟩ := c.low
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩
  high := by
    obtain ⟨b, hb⟩ := c.high
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩

theorem to_completed_filtration_rescale (c : FiniteGradedFamilyFiltration M) {a : ℝ≥0} (ha : 0 < a) f :
    (rescaleFiniteFiltration c a ha).toCompletedFiltration Λ f = a • c.toCompletedFiltration Λ f :=
  ValuedFiltration.ext (funext fun b ↦ by
    simp only [FiniteGradedFamilyFiltration.toCompletedFiltration, IsValuedFiltration.filtration_action_step2, ValuedFiltration.smul_filtration_step ha.ne']
    rfl)

open SaturatedGradedFamily in
omit [Infinite K] in
/-- Builds the filtration whose steps are top through zero, the chosen family through one, and bottom thereafter. -/
def singleStepFiniteFiltration (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : FiniteGradedFamilyFiltration M where
  step a := if a ≤ 0 then const ⊤ else if a ≤ 1 then 𝔟 else const ⊥
  fin := (toFinite ({const (⊤ : M.Sub Unit), 𝔟, const ⊥} : Set (SaturatedGradedFamily M))).subset
    (range_subset_iff.2 fun a ↦ by split_ifs <;> simp)
  deg a := by
    split_ifs
    exacts [(const_family_bounded_zero_defect _).1, h, (const_family_bounded_zero_defect _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : SaturatedGradedFamily M, 𝔠 ≤ const (⊤ : M.Sub Unit) := fun 𝔠 ↦ subspace_le_iff_coe_le.2 fun e ↦ by
      rw [const_top_family_apply]
      exact le_top
    have bot : ∀ 𝔠 : SaturatedGradedFamily M, const (⊥ : M.Sub Unit) ≤ 𝔠 := fun 𝔠 ↦ subspace_le_iff_coe_le.2 fun e ↦ by
      rw [const_bot_family_apply]
      exact bot_le
    beta_reduce
    split_ifs <;> first | exact le_rfl | exact top _ | exact bot _ | (exfalso; linarith)
  left a := by
    refine ⟨if a ≤ 0 then 1 else if a ≤ 1 then a else a - 1, by split_ifs <;> linarith,
      fun t ht ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := ht
    split_ifs at h₁ ⊢ <;> first | rfl | (exfalso; linarith)
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

omit [Infinite K] in
private theorem gen_congr_family {f} {𝔟 upperGradedFamily : SaturatedGradedFamily M} (e : 𝔟 = upperGradedFamily) (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    CompletedSubspaceFamily.gen Λ f 𝔟 h = CompletedSubspaceFamily.gen Λ f upperGradedFamily h' := by subst e; rfl

open CompletedSubspaceFamily SaturatedGradedFamily in
theorem to_completed_single_step (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) f :
    (singleStepFiniteFiltration 𝔟 h).toCompletedFiltration Λ f = ValuedFiltration.unitStep (gen Λ f 𝔟 h) := by
  have constantLift : ∀ (S : M.Sub Unit) (hS : (const S).HasBoundedDegreeDefect),
      gen Λ f (const S) hS = constantLift Λ S :=
    fun S _ ↦ ext fun _ ↦ evaluation_fiber_const S _
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  simp only [FiniteGradedFamilyFiltration.toCompletedFiltration, IsValuedFiltration.filtration_action_step2, ValuedFiltration.step_unit_step]
  split_ifs with h₀ h₁
  · rw [← const_family_top, ← constantLift _ (const_family_bounded_zero_defect _).1]
    exact gen_congr_family (ite_eq_left h₀) _ _
  · exact gen_congr_family ((ite_eq_right h₀).trans (ite_eq_left h₁)) _ _
  · rw [← const_family_bot, ← constantLift _ (const_family_bounded_zero_defect _).1]
    exact gen_congr_family ((ite_eq_right h₀).trans (ite_eq_right h₁)) _ _

variable (c c' : FiniteGradedFamilyFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem det_fin_two_ne_zero (t : OnePoint K) : (projectiveChartMatrix t).det ≠ 0 := by
  rw [projective_chart_det_eq_one]
  exact one_ne_zero

omit [Infinite K] in
private theorem real_level_scale_pos : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.frobenius_Q_pos f)

private theorem level_pairing_eq_scaled_value (c : FiniteGradedFamilyFiltration M) f s z :
    c.asymptoticJetPairing (projectiveChartMatrix (Λ.inverseIterate f s)) (Λ.Q f • z) = Λ.Q f * CompletedFamilyFiltration.asymptoticJetPairing s z (c.toCompletedFiltration Λ f) := by
  rw [FiniteGradedFamilyFiltration.pairing_to_completed_filtration, mul_div_cancel₀ _ (real_level_scale_pos f).ne']

private theorem norm_to_completed_eq_sqrt_self_inner (c : FiniteGradedFamilyFiltration M) (f : ℕ) : √(c.genericFiberPairing c) = radialNorm (c.toCompletedFiltration Λ f) := by
  rw [← FiniteGradedFamilyFiltration.inner_to_completed_filtration c c f, cone_pairing_self, Real.sqrt_sq (radial_norm_nonneg _)]

open FiniteGradedFamilyFiltration in
private theorem dist_finite_eq_dist_completed : c.genericFiberDistance c' = dist (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f) := by
  rw [genericFiberDistance, ← inner_to_completed_filtration (Λ := Λ) c c f, ← inner_to_completed_filtration (Λ := Λ) c' c' f,
    ← inner_to_completed_filtration (Λ := Λ) c c' f, cone_pairing_self, cone_pairing_self, ← dist_sq_eq_norm_sq_sub_pairing,
    Real.sqrt_sq dist_nonneg]

private theorem matrix_kernel_eval_eq : c.evaluationFiber (firstRowKernelVector (projectiveChartMatrix (Λ.inverseIterate f s))) = (c.toCompletedFiltration Λ f).evaluationFiber s := by
  rw [FiniteGradedFamilyFiltration.eval_to_completed_filtration]
  rcases chart_kernel_vector_eq_or_neg (Λ.inverseIterate f s) with e | e
  · rw [e]
  · rw [e]
    refine ValuedFiltration.ext (funext fun a ↦ ?_)
    simp only [FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2]
    rw [← neg_one_smul K (toRealCoordinates _)]
    exact (c.step a).evaluation_fiber_smul_of_ne_zero _ (neg_ne_zero.2 one_ne_zero)

open CompletedFamilyFiltration in
private theorem tendsto_inner_const_eval_cofinite :
    Tendsto (fun v : OnePoint K ↦ conePairing z (c.evaluationFiber (toRealCoordinates v))) cofinite
      (𝓝 (conePairing (constantLift Λ z) (c.toCompletedFiltration Λ f))) := by
  have lim :=
    (tendsto_eval_inner_cofinite (constantLift Λ z) (c.toCompletedFiltration Λ f)).congr fun v ↦ by
      rw [eval_const_filtration, FiniteGradedFamilyFiltration.eval_to_completed_filtration]
  have ne :=
    @cofinite_neBot _ (Infinite.of_injective ((↑) : K → OnePoint K) OnePoint.coe_injective)
  have inj :=
    Function.LeftInverse.injective (g := Λ.up f) (Λ.up_apply_inverse_iterate f)
  obtain ⟨r, hr⟩ := c.exists_generic_pairing_limit z
  rwa [tendsto_nhds_unique' ne (hr.comp inj.tendsto_cofinite) lim] at hr

open CompletedFamilyFiltration in
/-- Convolving the test filtration increases the pairing by at least the inner product with the added constant filtration. -/
theorem pairing_add_inner_le_pairing_box :
    asymptoticJetPairing s z (c.toCompletedFiltration Λ f) + conePairing (constantLift Λ z') (c.toCompletedFiltration Λ f) ≤
      asymptoticJetPairing s (z ⊞₂ z') (c.toCompletedFiltration Λ f) := by
  have hr : Tendsto (fun v ↦ conePairing (Λ.Q f • z') (c.evaluationFiber (toRealCoordinates v))) cofinite
      (𝓝 (Λ.Q f * conePairing (constantLift Λ z') (c.toCompletedFiltration Λ f))) := by
    simpa only [cone_pairing_smul_left] using (tendsto_inner_const_eval_cofinite c f z').const_mul (Λ.Q f : ℝ)
  have h := FiniteGradedFamilyFiltration.slope_pairing_add_le_box (det_fin_two_ne_zero (Λ.inverseIterate f s)) c (Λ.Q f • z) (Λ.Q f • z') hr
  rw [← smul_box_distrib, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, ← mul_add] at h
  exact le_of_mul_le_mul_left h (real_level_scale_pos f)

theorem level_pairing_le_eval_inner : CompletedFamilyFiltration.asymptoticJetPairing s z (c.toCompletedFiltration Λ f) ≤ conePairing z ((c.toCompletedFiltration Λ f).evaluationFiber s) := by
  have h := FiniteGradedFamilyFiltration.slope_pairing_le_fiber_pairing (det_fin_two_ne_zero (Λ.inverseIterate f s)) c (Λ.Q f • z)
  rw [level_pairing_eq_scaled_value, matrix_kernel_eval_eq, cone_pairing_smul_left] at h
  exact le_of_mul_le_mul_left h (real_level_scale_pos f)

open CompletedFamilyFiltration in
/-- The mixed difference of level pairings is bounded by the test distance times the distance between completed filtrations. -/
theorem level_pairing_mixed_sub_le : (asymptoticJetPairing s z (c.toCompletedFiltration Λ f) - asymptoticJetPairing s z' (c.toCompletedFiltration Λ f)) -
    (asymptoticJetPairing s z (c'.toCompletedFiltration Λ f) - asymptoticJetPairing s z' (c'.toCompletedFiltration Λ f)) ≤
      dist z z' * dist (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f) := by
  have h := FiniteGradedFamilyFiltration.slope_pairing_mixed_sub_le_dist (det_fin_two_ne_zero (Λ.inverseIterate f s)) c c' (Λ.Q f • z) (Λ.Q f • z')
  rw [level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, dist_scale_cone_points, dist_finite_eq_dist_completed] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (real_level_scale_pos f)

theorem level_pairing_sub_le_test_dist :
    CompletedFamilyFiltration.asymptoticJetPairing s z (c.toCompletedFiltration Λ f) - CompletedFamilyFiltration.asymptoticJetPairing s z' (c.toCompletedFiltration Λ f) ≤ dist z z' * radialNorm (c.toCompletedFiltration Λ f) := by
  have h := FiniteGradedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (det_fin_two_ne_zero (Λ.inverseIterate f s)) c (Λ.Q f • z) (Λ.Q f • z')
  rw [level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, dist_scale_cone_points, norm_to_completed_eq_sqrt_self_inner] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (real_level_scale_pos f)

theorem is_concave_pairing_to_completed : IsGeodesicConcave fun z ↦ CompletedFamilyFiltration.asymptoticJetPairing s z (c.toCompletedFiltration Λ f) := by
  intro x y t ht
  beta_reduce
  have h := FiniteGradedFamilyFiltration.slope_pairing_has_pairing_properties (det_fin_two_ne_zero (Λ.inverseIterate f s)) c (Λ.Q f • x) (Λ.Q f • y) t ht
  rw [← MetricCone.smul_geodesic_interpolate _ _ _ ht, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (real_level_scale_pos f)

open CompletedFamilyFiltration FiniteGradedFamilyFiltration in
/-- The level pairing difference is bounded below by the inner product minus the stated square root error. -/
theorem level_pairing_sub_ge_inner_sub_error : conePairing (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f) - √(dist z z' ^ 2 + radialNorm (c.toCompletedFiltration Λ f) ^ 2 -
    2 * (asymptoticJetPairing s z' (c.toCompletedFiltration Λ f) - asymptoticJetPairing s z (c.toCompletedFiltration Λ f))) * radialNorm (c'.toCompletedFiltration Λ f) ≤
      asymptoticJetPairing s z' (c'.toCompletedFiltration Λ f) - asymptoticJetPairing s z (c'.toCompletedFiltration Λ f) := by
  have hQ := real_level_scale_pos (Λ := Λ) f
  have h := slope_pairing_difference_sqrt_bound (det_fin_two_ne_zero (Λ.inverseIterate f s)) (rescaleFiniteFiltration c _ hQ) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [← inner_to_completed_filtration (Λ := Λ) _ _ f, ← inner_to_completed_filtration (Λ := Λ) _ _ f,
    level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, to_completed_filtration_rescale c (Λ.frobenius_Q_pos f), cone_pairing_smul_left,
    cone_pairing_self, radial_norm_smul, dist_scale_cone_points, completed_filtration_pairing_smul, completed_filtration_pairing_smul, norm_to_completed_eq_sqrt_self_inner c' f,
    show ∀ q d n a b : ℝ, (q * d) ^ 2 + (q * n) ^ 2 - 2 * (q * (q * a) - q * (q * b)) =
      q ^ 2 * (d ^ 2 + n ^ 2 - 2 * (a - b)) from fun _ _ _ _ _ ↦ by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ.le] at h
  exact le_of_mul_le_mul_left (by linear_combination h) hQ

end CompletedFiltrationPairings
end PolynomialFiltrations
end Shukta
end
end
end
