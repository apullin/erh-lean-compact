module

public import Shukta.PolynomialFiltration.ProjectiveFamilyCompletion
public import Shukta.PolynomialFiltration.DivisorFiberConvolution

/-! Establishes projective and Frobenius action formulas, proves supermodularity for local pairing minus degree, and bounds node evaluations and section ranks via finite jet profiles. -/

section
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

open RankedSubspaceSystem in
theorem normalized_level_pairing_hom (𝔟 : SaturatedGradedFamily M) f s z :
    (𝔟.hom φ).normalizedLevelPairing Λ f s (mapFiltration φ hφ z) = 𝔟.normalizedLevelPairing Λ f s z := by
  have e : Λ.Q f • mapFiltration φ hφ z = mapFiltration φ hφ (Λ.Q f • z) := (ValuedFiltration.map_valuation_preserving_smul _ _ _ _ _).symm
  simp only [SaturatedGradedFamily.normalizedLevelPairing, e]
  rw [SaturatedGradedFamily.slope_pairing_map_eq (by rw [projective_chart_det_eq_one]; exact one_ne_zero) 𝔟 φ hφ]
end Hom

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

variable [Infinite K]

section ProjectiveLinearAction
variable [DecidableEq K]


/-- Applies the specified iterate of the inverse field automorphism to a projective coordinate matrix. -/
def inverseTwistMatrix (Λ : IsAdmissibleReindexing K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

theorem inverse_twist_gl_smul (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.inverseIterate f (γ • s) = inverseTwistMatrix Λ f γ • Λ.inverseIterate f s := by
  have e s : Λ.inverseIterate f s = OnePoint.map (((Λ.φ.symm : K →+* K) ^ f : K →+* K)) s := by
    rw [IsAdmissibleReindexing.inverseIterate, RingHom.coe_pow]; rfl
  rw [e, e]
  exact OnePoint.map_smul _ γ s

theorem level_eval_twisted_gl (γ : GL (Fin 2) K) (𝔟 : SaturatedGradedFamily M) f s :
    (𝔟.changeProjectiveCoordinates (inverseTwistMatrix Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := exists_nonzero_smul_projective_action (inverseTwistMatrix Λ f γ) (Λ.inverseIterate f s)
  simp only [SaturatedGradedFamily.at]
  rw [SaturatedGradedFamily.change_coordinates_evaluation_fiber, e, SaturatedGradedFamily.evaluation_fiber_smul_of_ne_zero _ _ hc, inverse_twist_gl_smul]

theorem level_approx_gl (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {ε : ℝ}
    (h : IsReductionCompatible Λ x f 𝔟 ε) : IsReductionCompatible Λ (fun s ↦ x (γ • s)) f (𝔟.changeProjectiveCoordinates (inverseTwistMatrix Λ f γ)) ε :=
  ⟨(𝔟.change_coordinates_preserves_invariants _).2.1.2 h.1, fun s ↦ by rw [level_eval_twisted_gl]; exact h.2 _⟩

theorem local_pairing_gl_smul_point γ (𝔟 : SaturatedGradedFamily M) s z :
    (𝔟.changeProjectiveCoordinates γ).asymptoticJetPairing (projectiveChartMatrix s) z = 𝔟.asymptoticJetPairing (projectiveChartMatrix (γ • s)) z := by
  obtain ⟨c, -, e⟩ := exists_nonzero_smul_projective_action γ s
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
  obtain ⟨a, ha⟩ := exists_smul_first_row_of_annihilates (r := (projectiveChartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) (by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination projectiveChartMatrix (γ • s) 0 0 * e.1 + projectiveChartMatrix (γ • s) 0 1 * e.2 + c * (chart_row_eval_eq_zero_iff (γ • s) (γ • s)).2 rfl)
  rw [← SaturatedGradedFamily.slope_pairing_eq_of_row_smul (CompletedFamilyPairings.projective_matrix_det_ne_zero s) _ (by simp [projective_chart_det_eq_one, γ.det_ne_zero]) ha, SaturatedGradedFamily.slope_pairing_change_basis (CompletedFamilyPairings.projective_matrix_det_ne_zero _)]

end ProjectiveLinearAction

theorem level_eval_pull_eq_forward (𝔟 : SaturatedGradedFamily M) f s : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  simp only [SaturatedGradedFamily.at]
  rw [SaturatedGradedFamily.frobenius_pull_evaluation_fiber _ _ _ (projective_coordinates_ne_zero _), ← IsAdmissibleReindexing.projective_coordinates_up_one, IsAdmissibleReindexing.inverse_iterate_commutes_up]

theorem level_approx_pull_forward {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {ε : ℝ} (h : IsReductionCompatible Λ x f 𝔟 ε) :
    IsReductionCompatible Λ (fun s ↦ x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.frobenius_pull_degree_defect Λ).2.1.2 h.1, fun s ↦ by rw [level_eval_pull_eq_forward]; exact h.2 _⟩

theorem level_approx_inverse_twist_succ {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {ε : ℝ} (h : IsReductionCompatible Λ x f 𝔟 ε) :
    IsReductionCompatible Λ (fun s ↦ x (Λ.inverseIterate 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s ↦ by rcases s with _ | a <;> exact h.2 _⟩

open ENNReal in
/-- An inequality between weighted approximation degrees yields the corresponding inequality between the weighted completed degrees. -/
theorem scaled_degree_le_of_approx_transfer {x : CompletedSubspaceFamily Λ M} {y : CompletedSubspaceFamily Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, IsReductionCompatible Λ x.1 f 𝔟 ε → ∃ g 𝔠, IsReductionCompatible Λ y.1 g 𝔠 ε ∧ a * (𝔠.degreeDefect / Λ.Q g) ≤ b * (𝔟.degreeDefect / Λ.Q f)) :
    a * y.degreeDefect ≤ b * x.degreeDefect := by
  unfold CompletedSubspaceFamily.degreeDefect
  simp only [mul_iSup]
  refine iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε ?_
  simp only [mul_iInf_of_ne (by exact_mod_cast hb) (natCast_ne_top b)]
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

open CompletedSubspaceFamily CompletedFamilyPairings in
/-- For a monotone rank preserving map, a fixed scaling identity for pairings on generators extends to all completed families. -/
theorem pairing_map_eq_mul_of_gen {F : CompletedSubspaceFamily Λ M → CompletedSubspaceFamily Λ N} (hF : Monotone F) (statusFlagWeight : ∀ x, val (F x) = val x) {k}
    {s s' : OnePoint K} {z} {z' : N.F}
    (h : ∀ f 𝔟 h, asymptoticJetPairing s' z' (F (gen Λ f 𝔟 h)) = k * 𝔟.normalizedLevelPairing Λ f s z) x :
    asymptoticJetPairing s' z' (F x) = k * asymptoticJetPairing s z x := by
  obtain ⟨f, 𝔞, -, ha, -, -, hx, -⟩ := exists_ordered_gen_sequences (le_refl x)
  have l₁ := fun x y ↦ (bundle_slope_pairing_sub_le s' z' _ _).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (valuation_distance_image_le hF statusFlagWeight x y)) (radial_norm_nonneg _))
  have T {c : _ → ℝ} {C} (H : ∀ x y, c x - c y ≤ C * √(valuationDistance x y)) : Tendsto (fun n ↦ c (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 (c x)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hx.sqrt.const_mul C))
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨(H _ _).trans_eq (by rw [valuation_distance_comm]), H _ _⟩
  exact tendsto_nhds_unique (T l₁) (((T (bundle_slope_pairing_sub_le s z)).const_mul k).congr fun n ↦ by rw [h, completed_pairing_gen])

section RankPreservingSubspaceMorphism
variable (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N)

omit [Infinite K] in
theorem reduction_rank_dist_le A B : valuationDistance (d.gradedTarget Unit A) (d.gradedTarget Unit B) ≤ valuationDistance A B :=
  valuation_distance_image_le (d.gradedTarget Unit).monotone (d.preserves_subspace_rank Unit) A B

theorem tendsto_level_reduction_eval_dist_zero {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) f :
    Tendsto (fun s ↦ valuationDistance ((𝔟.inducedRankedMorphism d).at Λ f s) (d.gradedTarget Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.induced_family_rank_defect_and_fibers d h).2.2.2.comp (Option.map_injective (Λ.φ.symm.injective.iterate f)).tendsto_cofinite

/-- A reduction of a completed family has a completed representative asymptotically equal to its pointwise images. -/
theorem exists_family_cofinite_reduction (x : CompletedSubspaceFamily Λ M) :
    ∃ c : CompletedSubspaceFamily Λ N, Tendsto (fun s ↦ valuationDistance (c.1 s) (d.gradedTarget Unit (x.1 s))) cofinite (𝓝 0) := by
  refine CompletedSubspaceFamily.exists_universal_filtered_tuple fun ε hε ↦ ?_
  obtain ⟨f, 𝔟, hn⟩ := x.2 (ε / 2) (half_pos hε)
  refine ⟨CompletedSubspaceFamily.gen Λ f (𝔟.inducedRankedMorphism d) (𝔟.induced_family_rank_defect_and_fibers d hn.1).1, ?_⟩
  filter_upwards [(tendsto_order.1 (tendsto_level_reduction_eval_dist_zero (Λ := Λ) d hn.1 f)).2 _ (half_pos hε)] with s hs
  show valuationDistance ((𝔟.inducedRankedMorphism d).at Λ f s) _ ≤ ε
  linarith [reduction_rank_dist_le d (𝔟.at Λ f s) (x.1 s), hn.2 s, valuation_distance_comm (x.1 s) (𝔟.at Λ f s),
    valuation_distance_triangle ((𝔟.inducedRankedMorphism d).at Λ f s) (d.gradedTarget Unit (𝔟.at Λ f s)) (d.gradedTarget Unit (x.1 s))]
end RankPreservingSubspaceMorphism

section CofiniteComparison
variable {x y : CompletedSubspaceFamily Λ M} {g g' : OnePoint K → M.Sub Unit}

/-- Pointwise order between cofinite asymptotic representatives implies order between completed families. -/
theorem family_le_of_cofinite_limits_le (hx : Tendsto (fun s ↦ valuationDistance (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s ↦ valuationDistance (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y :=
  CompletedFamilyLattice.le_of_rel_tendsto_zero_sandwich (by simpa using hx.add hy) fun s ↦ by
    beta_reduce
    linarith [rel_triangle_bound (x.1 s) (g s) (y.1 s), rel_triangle_bound (g s) (g' s) (y.1 s), rel_eq_zero_of_le (h s),
      rel_le_valuation_distance (x.1 s) (g s), rel_le_valuation_distance (g' s) (y.1 s), valuation_distance_comm (y.1 s) (g' s)]

theorem family_eq_of_common_cofinite_limit (hx : Tendsto (fun s ↦ valuationDistance (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s ↦ valuationDistance (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  le_antisymm (family_le_of_cofinite_limits_le hx hy fun _ ↦ le_rfl) (family_le_of_cofinite_limits_le hy hx fun _ ↦ le_rfl)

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
open CompletedFamilyMaps
section Hom
variable {N} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
  (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
include hφ in
theorem is_approximable_hom (x : CompletedSubspaceFamily Λ M) : IsUniformlyApproximable Λ (M := N) fun s ↦ φ.app Unit (x.1 s) := fun ε hε ↦
  let ⟨f, 𝔟, h⟩ := x.2 ε hε; ⟨f, 𝔟.hom φ, (𝔟.hom_preserves_graded_invariants φ hφ).2.1.2 h.1, fun s ↦ by
    rw [level_eval_hom φ hφ]
    exact (ContinuousValuedLattice.valuation_distance_image_le (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)⟩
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
  ext fun s ↦ (level_eval_hom φ hφ 𝔟 f s).symm
theorem slope_pairing_map_eq (s : OnePoint K) z (x : CompletedSubspaceFamily Λ M) : asymptoticJetPairing s (RankedSubspaceSystem.mapFiltration φ hφ z) (hom φ hφ x) = asymptoticJetPairing s z x := by
  rw [← one_mul (asymptoticJetPairing s z x)]
  exact pairing_map_eq_mul_of_gen (hom φ hφ).mono (val_completed_family_hom φ hφ)
    (fun f 𝔟 h ↦ by rw [completed_family_hom_gen, completed_pairing_gen, normalized_level_pairing_hom, one_mul]) x
end Hom
section ProjectiveLinearAction
variable [DecidableEq K] (γ : GL (Fin 2) K) (x : CompletedSubspaceFamily Λ M)
theorem is_approximable_gl_precomp : IsUniformlyApproximable Λ fun s ↦ x.1 (γ • s) := fun ε hε ↦
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, level_approx_gl γ h⟩
/-- Precomposes a completed family with the action of an invertible two by two matrix on projective points. -/
def precompProjectiveGL : CompletedSubspaceFamily Λ M := ⟨_, is_approximable_gl_precomp γ x⟩
def changeProjectiveCoordinates : CompletedSubspaceFamily Λ M ≃o CompletedSubspaceFamily Λ M where
  toFun := precompProjectiveGL γ
  invFun := precompProjectiveGL γ⁻¹
  left_inv x := ext fun s ↦ by simp [precompProjectiveGL]
  right_inv x := ext fun s ↦ by simp [precompProjectiveGL]
  map_rel_iff' := fun {x y} ↦ ⟨fun h s ↦ by simpa [precompProjectiveGL] using h (γ⁻¹ • s), fun h s ↦ h _⟩
theorem val_gl_action (x : CompletedSubspaceFamily Λ M) : val (changeProjectiveCoordinates γ x) = val x :=
  (val_eval_eq_family_val OnePoint.infty _).symm.trans (val_eval_eq_family_val _ x)
private theorem degree_gl_precomp_le : degreeDefect (precompProjectiveGL γ x) ≤ degreeDefect x :=
  degree_le_of_approximation_transfer fun _ _ 𝔟 h ↦ ⟨_, level_approx_gl γ h, (𝔟.change_coordinates_preserves_invariants _).2.2.le⟩
theorem degree_gl_action_eq (x : CompletedSubspaceFamily Λ M) : degreeDefect (changeProjectiveCoordinates γ x) = degreeDefect x :=
  (degree_gl_precomp_le γ x).antisymm <| (congrArg degreeDefect ((changeProjectiveCoordinates γ).symm_apply_apply x)).symm.trans_le (degree_gl_precomp_le γ⁻¹ _)
private theorem gl_action_gen (f : ℕ) {𝔟 : SaturatedGradedFamily M} h :
    changeProjectiveCoordinates γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.changeProjectiveCoordinates (inverseTwistMatrix Λ f γ)) ((𝔟.change_coordinates_preserves_invariants _).2.1.2 h) :=
  ext fun s ↦ (level_eval_twisted_gl γ 𝔟 f s).symm
theorem slope_pairing_change_basis (s : OnePoint K) (z : M.F) (x : CompletedSubspaceFamily Λ M) : asymptoticJetPairing s z (changeProjectiveCoordinates γ x) = asymptoticJetPairing (γ • s) z x := by
  rw [← one_mul (asymptoticJetPairing (γ • s) z x)]
  exact pairing_map_eq_mul_of_gen (changeProjectiveCoordinates γ).monotone (val_gl_action γ)
    (fun f 𝔟 h ↦ by rw [gl_action_gen, completed_pairing_gen, one_mul, SaturatedGradedFamily.normalizedLevelPairing, SaturatedGradedFamily.normalizedLevelPairing, local_pairing_gl_smul_point, inverse_twist_gl_smul]) x
end ProjectiveLinearAction
variable (x : CompletedSubspaceFamily Λ M)
theorem is_approximable_forward_twist : IsUniformlyApproximable Λ fun s ↦ x.1 (Λ.up 1 s) := fun ε hε ↦
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, level_approx_pull_forward h⟩
theorem is_approximable_inverse_twist : IsUniformlyApproximable Λ fun s ↦ x.1 (Λ.inverseIterate 1 s) := fun ε hε ↦
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f + 1, _, level_approx_inverse_twist_succ h⟩
/-- Precomposes the completed family with the forward twist of the projective line. -/
def precompForwardTwist : CompletedSubspaceFamily Λ M := ⟨_, is_approximable_forward_twist x⟩
/-- Precomposes the completed family with the inverse twist of the projective line. -/
def precompInverseTwist : CompletedSubspaceFamily Λ M := ⟨_, is_approximable_inverse_twist x⟩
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
        by rw [CompletedFamilyPairings.level_scale_succ, NNReal.coe_mul, NNReal.coe_natCast, ← mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hq)]; simp⟩
private theorem forward_twist_gen (f : ℕ) {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) :
    frobeniusAction (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.frobenius_pull_degree_defect Λ).2.1.2 h) :=
  ext fun s ↦ (level_eval_pull_eq_forward 𝔟 f s).symm
theorem completed_pairing_forward_twist_smul (s : OnePoint K) (z : M.F) (x : CompletedSubspaceFamily Λ M) :
    asymptoticJetPairing s ((Λ.q : ℝ≥0) • z) (frobeniusAction x) = Λ.q * asymptoticJetPairing (Λ.up 1 s) z x :=
  pairing_map_eq_mul_of_gen frobeniusAction.monotone val_forward_twist (fun f 𝔟 h ↦ by rw [forward_twist_gen, completed_pairing_gen, SaturatedGradedFamily.normalizedLevelPairing, SaturatedGradedFamily.normalizedLevelPairing, smul_comm (Λ.Q f) (Λ.q : ℝ≥0) z, SaturatedGradedFamily.slope_pairing_frobenius_pullback, ← IsAdmissibleReindexing.inverse_iterate_commutes_up, mul_div_assoc]) x
section RankPreservingSubspaceMorphism
variable {N} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N)
open CompletedFamilyMaps in
theorem exists_ultraproduct_morphism : ∃ F : CompletedSubspaceFamily Λ M →o CompletedSubspaceFamily Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s ↦ ContinuousValuedLattice.valuationDistance ((F x).1 s) (d.gradedTarget Unit (x.1 s))) cofinite (𝓝 0) := by
  choose c hc using exists_family_cofinite_reduction (Λ := Λ) d
  refine ⟨⟨c, fun x y h ↦ family_le_of_cofinite_limits_le (hc x) (hc y) fun s ↦ (d.gradedTarget Unit).mono (h s)⟩,
    fun x ↦ tendsto_nhds_unique (CompletedFamilyLattice.tendsto_val_of_cofinite_dist_zero (hc x)) (tendsto_const_nhds.congr fun s ↦ ((d.preserves_subspace_rank Unit _).trans (val_eval_eq_family_val s x)).symm), ?_, hc⟩
  exact family_eq_of_common_cofinite_limit (hc ⊤) (by simp [top_family_apply, d.image_top_eq_top, ContinuousValuedLattice.valuation_distance_self])
def inducedRankedMorphism : CompletedSubspaceFamily Λ M →o CompletedSubspaceFamily Λ N := (exists_ultraproduct_morphism d).choose
theorem val_reduced_family (x : CompletedSubspaceFamily Λ M) : val (inducedRankedMorphism d x) = val x := (exists_ultraproduct_morphism (Λ := Λ) d).choose_spec.1 x
theorem reduced_family_top : inducedRankedMorphism d (⊤ : CompletedSubspaceFamily Λ M) = ⊤ := (exists_ultraproduct_morphism (Λ := Λ) d).choose_spec.2.1
theorem tendsto_reduction_eval_dist_zero (x : CompletedSubspaceFamily Λ M) :
    Tendsto (fun s ↦ ContinuousValuedLattice.valuationDistance ((inducedRankedMorphism d x).1 s) (d.gradedTarget Unit (x.1 s))) cofinite (𝓝 0) :=
  (exists_ultraproduct_morphism (Λ := Λ) d).choose_spec.2.2 x
theorem reduced_family_gen (f : ℕ) {𝔟} h :
    inducedRankedMorphism d (gen Λ f 𝔟 h) = gen Λ f (𝔟.inducedRankedMorphism d) (𝔟.induced_family_rank_defect_and_fibers d h).1 :=
  family_eq_of_common_cofinite_limit (tendsto_reduction_eval_dist_zero d _) (tendsto_level_reduction_eval_dist_zero d h f)
open ContinuousValuedLattice CompletedFamilyPairings in
theorem reduced_family_degree_le (x : CompletedSubspaceFamily Λ M) : degreeDefect (inducedRankedMorphism d x) ≤ degreeDefect x := by
  refine degree_le_of_approximation_transfer fun ε f 𝔟 hn ↦ ⟨_, (level_approx_iff_gen_dist_le (𝔟.induced_family_rank_defect_and_fibers d hn.1).1).2 ?_, (𝔟.induced_family_rank_defect_and_fibers d hn.1).2.2.1⟩
  rw [← reduced_family_gen d f hn.1]
  exact (valuation_distance_image_le (inducedRankedMorphism d).monotone (val_reduced_family d) _ _).trans ((level_approx_iff_gen_dist_le hn.1).1 hn)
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
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  refine IsValuedFiltration.of_truncation_eq_self (fun a b h s ↦ evaluation_fiber_mono (c.anti h) _) (fun a ↦ ?_) ⟨a₀, ext fun t ↦ ?_⟩ ⟨a₁, ext fun t ↦ ?_⟩
  · obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs ↦ ext fun t ↦ congrArg (·.at Λ f t) (h s hs)⟩
  · simp [CompletedSubspaceFamily.gen, SaturatedGradedFamily.at, h₀, evaluation_fiber_const, top_family_apply]
  · simp [CompletedSubspaceFamily.gen, SaturatedGradedFamily.at, h₁, evaluation_fiber_const, bot_family_apply]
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
open CompletedSubspaceFamily

/-- Views the negative of the completed subspace family degree as an extended real value. -/
def negativeExtendedDegree (x : CompletedSubspaceFamily Λ M) := -(x.degreeDefect : EReal)

theorem completed_degree_top : degreeDefect (⊤ : CompletedSubspaceFamily Λ M) = 0 := by
  simpa [const_family_top] using completed_degree_const_eq_zero (Λ := Λ) (⊤ : M.Sub Unit)
theorem completed_degree_bot : degreeDefect (⊥ : CompletedSubspaceFamily Λ M) = 0 := by
  simpa [const_family_bot] using completed_degree_const_eq_zero (Λ := Λ) (⊥ : M.Sub Unit)

open EReal ENNReal in
theorem negative_degree_lattice_concave : ValuedFiltration.IsAdmissibleExtendedDegree (negativeExtendedDegree : CompletedSubspaceFamily Λ M → EReal) := by
  refine ⟨by simp [negativeExtendedDegree, completed_degree_bot], by simp [negativeExtendedDegree, completed_degree_top], fun x ↦ by simp [negativeExtendedDegree],
    fun x y ↦ by simpa [negativeExtendedDegree, ← sub_eq_add_neg, ← EReal.neg_add, ← coe_ennreal_add] using completed_degree_sup_add_inf_le x y, ?_⟩
  let _ := valuationMetricSpace (L := CompletedSubspaceFamily Λ M)
  exact (continuous_neg.comp continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone (fun x c hc ↦ by
      by_contra h
      obtain ⟨u, hu, hle⟩ := frequently_iff_seq_forall.1 (not_eventually.1 h)
      exact (not_le.2 hc) (degree_le_of_tendsto_dist_zero u x c (tendsto_iff_dist_tendsto_zero.1 hu) fun i ↦ not_lt.1 (hle i)))
    fun a b h ↦ by simpa using h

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

/-- Every finite-degree filtration is approximable by a finite-step filtration of finite step degrees and no greater total degree. -/
theorem exists_finite_steps_degree_le {ξ : CompletedFamilyFiltration Λ M} (h : ξ.HasFiniteFiltrationDegree) {ε} (hε : 0 < ε) : ∃ y : CompletedFamilyFiltration Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).degreeDefect ≠ ∞) ∧ dist ξ y < ε ∧ y.degreeDefect ≤ ξ.degreeDefect := by
  obtain ⟨y, fin, -, tendsto_of_approximation, le⟩ := is_filtration_degree_support.exists_finite_range_near_defect_le negative_degree_lattice_concave ξ hε
  rw [pairing_opposite_sum_eq_integral, pairing_opposite_sum_eq_integral] at le
  refine ⟨y, fin, fun a ha ↦ ?_, tendsto_of_approximation, ENNReal.toReal_mono h le⟩
  obtain ⟨b, hb, e⟩ := ValuedFiltration.exists_lt_step_eq_of_finite_range fin a
  refine ne_top_of_le_ne_top h le (top_unique ((le_of_eq ?_).trans (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ ∞) fun c hc ↦ by
    rw [le_antisymm (e ▸ y.anti hc.1) (y.anti hc.2), ha]]
  rw [setLIntegral_const, Real.volume_Icc,
    ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne']

theorem exists_finite_range_near_penalty_le ξ {ε} (hε : 0 < ε) : ∃ y : CompletedFamilyFiltration Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).degreeDefect ≠ ∞) ∧ dist ξ y < ε := by
  obtain ⟨y, hy, fin, hd⟩ := Metric.dense_iff.1 (ValuedFiltration.dense_finite_range_steps_in_dense_set (𝒟 := {x : CompletedSubspaceFamily Λ M | x.degreeDefect ≠ ∞})
    (by simp [completed_degree_top]) (by simp [completed_degree_bot])
    (fun a ha b hb ↦ ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (le_self_add.trans (completed_degree_sup_add_inf_le a b)))
    fun x δ hδ ↦ let ⟨f, 𝔟, hb, h⟩ := x.2 (δ / 2) (half_pos hδ)
      ⟨gen Λ f 𝔟 hb, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (degree_gen_le_normalized_degree f 𝔟 hb), ((family_dist_le_iff_pointwise x (gen Λ f 𝔟 hb) (δ / 2)).2 h).trans_lt (half_lt_self hδ)⟩) ξ ε hε
  exact ⟨y, fin, hd, Metric.mem_ball'.1 hy⟩

structure IsDiscriminantCoprimePrime (x : CompletedSubspaceFamily Λ M) (f : ℕ) (𝔟 : SaturatedGradedFamily M) (ε : ℝ) : Prop where
  fin : 𝔟.HasBoundedDegreeDefect
  tendsto_of_approximation : valuationDistance x (CompletedSubspaceFamily.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.degreeDefect / Λ.Q f ≤ x.degreeDefect.toReal + ε

theorem IsDiscriminantCoprimePrime.mono {x : CompletedSubspaceFamily Λ M} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {ε ε' : ℝ} (h : IsDiscriminantCoprimePrime x f 𝔟 ε) (le : ε ≤ ε') :
    IsDiscriminantCoprimePrime x f 𝔟 ε' :=
  ⟨h.fin, h.tendsto_of_approximation.trans le, by linarith [h.dg]⟩

/-- At every sufficiently high level, a finite-degree family admits an approximation with distance and excess degree bounded by the chosen tolerance. -/
theorem eventually_exists_degree_approx {x : CompletedSubspaceFamily Λ M} (hx : x.degreeDefect ≠ ∞) {ε} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ 𝔟, IsDiscriminantCoprimePrime x f 𝔟 ε :=
  (CompletedFamilyPairings.valuation_limit_comparison x hx hε).mono fun _ ⟨𝔠, hc, h, d⟩ ↦ ⟨𝔠, hc, h, d⟩

theorem gen_eq_const_of_eq_const {f} {𝔟 : SaturatedGradedFamily M} {S : M.Sub Unit} (e : 𝔟 = SaturatedGradedFamily.const S) (h : 𝔟.HasBoundedDegreeDefect) :
    gen Λ f 𝔟 h = constantLift Λ S := by
  subst e
  exact ext fun s ↦ SaturatedGradedFamily.evaluation_fiber_const S _

open SaturatedGradedFamily in
theorem const_is_degree_approximation f (S : M.Sub Unit) {ε} (hε : 0 ≤ ε) :
    IsDiscriminantCoprimePrime (constantLift Λ S) f (const S) ε := by
  exact ⟨(const_family_bounded_zero_defect S).1, by rwa [gen_eq_const_of_eq_const rfl, valuation_distance_self],
    by rw [(const_family_bounded_zero_defect S).2, zero_div]; exact add_nonneg ENNReal.toReal_nonneg hε⟩

/-- Sufficiently close generators of a finite-degree family have normalized degree at least its degree minus the prescribed tolerance. -/
theorem exists_near_gen_degree_lower_bound {x : CompletedSubspaceFamily Λ M} (hx : x.degreeDefect ≠ ∞) {ε} (hε : 0 < ε) : ∃ η >
    0, ∀ f 𝔡 (h : 𝔡.HasBoundedDegreeDefect),
    valuationDistance x (CompletedSubspaceFamily.gen Λ f 𝔡 h) ≤ η → x.degreeDefect.toReal - ε ≤ 𝔡.degreeDefect / Λ.Q f := by
  by_cases h0 : x.degreeDefect.toReal - ε ≤ 0
  · exact ⟨1, one_pos, fun f 𝔡 _ _ ↦ h0.trans (div_nonneg 𝔡.degree_defect_nonneg (NNReal.coe_nonneg _))⟩
  have lt : ENNReal.ofReal (x.degreeDefect.toReal - ε) < x.degreeDefect := (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩).trans_eq (ENNReal.ofReal_toReal hx)
  simp only [CompletedSubspaceFamily.degreeDefect, lt_iSup_iff] at lt
  obtain ⟨η, hη, lt⟩ := lt
  exact ⟨η, hη, fun f 𝔡 h hd ↦ (ENNReal.ofReal_lt_ofReal_iff'.1 (lt.trans_le (CompletedFamilyPairings.approximation_degree_le_of_gen_near hd))).1.le⟩

theorem exists_unique_extension_of_dense {x y : CompletedSubspaceFamily Λ M} (le : y ≤ x) (hx : x.degreeDefect ≠ ∞) (hy : y.degreeDefect ≠ ∞) {ε}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, IsDiscriminantCoprimePrime x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, IsDiscriminantCoprimePrime y f 𝔟 ε := by
  obtain ⟨η, hη, hx'⟩ := exists_near_gen_degree_lower_bound hx (ε := ε / 3) (by positivity)
  have h2 := min_le_right η (ε / 3)
  have hδ : 0 < min η (ε / 3) / 2 := by positivity
  refine ⟨_, hδ, (eventually_exists_degree_approx hy hδ).mono fun f ⟨𝔞, h₀⟩ 𝔠 hc ↦ ?_⟩
  have j := (valuation_dist_sup_inf_le_add ..).trans (add_le_add h₀.2 hc.2)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← gen_sup_eq, ← gen_inf_eq] at j
  have hd := div_le_div_of_nonneg_right (SaturatedGradedFamily.drop h₀.fin hc.fin ∅) (CompletedFamilyPairings.level_scale_pos Λ f).le
  simp only [Finset.sum_empty, add_zero, add_div] at hd
  exact ⟨𝔞.meet_closed 𝔠, SaturatedGradedFamily.bundle_inf_le_right _ _, h₀.fin.meet_closed hc.fin, by linarith [le_of_add_le_of_nonneg_right j (valuation_distance_nonneg ..)],
    by linarith [hx' f _ _ ((le_of_add_le_of_nonneg_left j (valuation_distance_nonneg ..)).trans (by linarith [min_le_left η (ε / 3)])), h₀.dg, hc.dg]⟩

private theorem exists_minimizer_with_gap (s : Finset (CompletedSubspaceFamily Λ M)) (chain : IsChain (· ≤ ·) (s : Set (CompletedSubspaceFamily Λ M)))
    (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ z ∈ s, m ≤ z :=
  let ⟨m, hm⟩ := s.finite_toSet.exists_minimal hs
  ⟨m, hm.prop, fun z hz ↦ (chain.total hm.prop hz).elim id (hm.le_of_le hz)⟩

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
  refine ⟨fun z ↦ if z = y then 𝔟 else F z, fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩ <;> dsimp only
  · split_ifs with ay hby hby
    · exact le_rfl
    · exact hApproxBelow.trans (Fmono hm (mem_erase.2 ⟨hby, hb⟩) (hLeAllRemaining b (mem_erase.2 ⟨hby, hb⟩)))
    · exact absurd (le_antisymm (hby ▸ hab) (hLeastChainMember a ha)) ay
    · exact Fmono (mem_erase.2 ⟨ay, ha⟩) (mem_erase.2 ⟨hby, hb⟩) hab
  · split_ifs with e
    exacts [e ▸ hApproximationComparison, (hChainApproximation x (mem_erase.2 ⟨e, hx⟩)).mono (min_le_left _ _)]

open SaturatedGradedFamily in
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
  · by_cases h : (⊥ : CompletedSubspaceFamily Λ M) = ⊤ <;> simp [h, tb]

open SaturatedGradedFamily in
omit [Infinite K] in
theorem integrable_finite_filtration_degree (c : FiniteGradedFamilyFiltration M) : Integrable fun a ↦ (c.step a).degreeDefect := by
  simpa [(const_family_bounded_zero_defect ⊤).2] using c.integrable_bundle_step_sub_baseline (χ := degreeDefect) (const_family_bounded_zero_defect ⊥).2

open ValuedFiltration Real ENNReal in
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
  filter_upwards [eventually_exists_bounded_chain_lift fin.toFinset (by rw [fin.coe_toFinset]; exact y.anti.isChain_range) (fun x hx ↦ let ⟨a, e⟩ := fin.mem_toFinset.1 hx; e ▸ hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  rw [fin.coe_toFinset] at mono
  have hStepDegreeApproximation := fun a ↦
      good _ (fin.mem_toFinset.2 (mem_range_self a))
  let c : FiniteGradedFamilyFiltration M := {
    step a := F (y.step a)
    fin := (fin.image F).subset (range_comp F _).subset
    deg a := (hStepDegreeApproximation a).fin
    anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
    left a := let ⟨b, hb, e⟩ := exists_lt_step_eq_of_finite_range fin a
      ⟨a - b, sub_pos.2 hb, fun s hs ↦ congrArg F (le_antisymm ((y.anti (by linarith [hs.1] : b ≤ s)).trans_eq e) (y.anti hs.2))⟩
    low := ⟨-R, (congrArg F (hR.low _ le_rfl)).trans top⟩
    high := ⟨R + 1, (congrArg F (hR.high _ (by linarith))).trans bot⟩ }
  have step : ∀ a, (c.toCompletedFiltration Λ f).step a = gen Λ f (F (y.step a)) (hStepDegreeApproximation a).fin := fun a ↦
      IsValuedFiltration.filtration_action_step2 _ a
  refine ⟨c, ?_, ?_⟩
  ·
    refine (dist_le_of_bounded_steps_rel_le (ε := δ) hR₀ hR
      ⟨fun a ha ↦ by rw [step, gen_eq_const_of_eq_const ((congrArg F (hR.low a ha)).trans top), const_family_top],
        fun a ha ↦ by rw [step, gen_eq_const_of_eq_const ((congrArg F (hR.high a ha)).trans bot), const_family_bot]⟩
      (fun a ↦ ?_) (fun a ↦ ?_)).trans ((sqrt_le_sqrt δ₁).trans_eq (sqrt_sq hε.le)) <;> rw [step]
    · exact (rel_le_valuation_distance _ _).trans (hStepDegreeApproximation a).tendsto_of_approximation
    · exact (rel_le_valuation_distance _ _).trans ((valuation_distance_comm _ _).trans_le (hStepDegreeApproximation a).tendsto_of_approximation)
  ·
    have hStepDegreeIntegrable : Integrable fun a ↦ (y.step a).degreeDefect.toReal :=
      integrable_apply_step_of_finite_range fin (fun S ↦ S.degreeDefect.toReal) (by simp [completed_degree_bot]) (by simp [completed_degree_top])
    have hApproximationIdentity : y.degreeDefect = ∫ a, (y.step a).degreeDefect.toReal := by
      rw [← toReal_ofReal (integral_nonneg fun _ ↦ toReal_nonneg), ofReal_integral_eq_lintegral_ofReal hStepDegreeIntegrable (.of_forall fun _ ↦ toReal_nonneg)]
      exact congrArg ENNReal.toReal (lintegral_congr fun a ↦ (ofReal_toReal (hy a)).symm)
    have ii : Integrable ((Ioc (-(R : ℝ)) R).indicator fun _ ↦ δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    rw [FiniteGradedFamilyFiltration.degreeDefect, ← integral_div]
    refine (integral_mono (g := fun a ↦
        (y.step a).degreeDefect.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ ↦ δ) a)
      ((integrable_finite_filtration_degree c).div_const _) (hStepDegreeIntegrable.add ii) fun a ↦ ?_).trans ?_
    · beta_reduce
      by_cases ha : a ∈ Ioc (-(R : ℝ)) R
      · rw [indicator_of_mem ha]
        exact (hStepDegreeApproximation a).dg
      · rw [indicator_of_notMem ha, add_zero]
        show (F (y.step a)).degreeDefect / _ ≤ _
        obtain ⟨S, e⟩ : ∃ S, F (y.step a) = SaturatedGradedFamily.const S := (not_and_or.1 ha).elim
          (fun h ↦ ⟨⊤, (congrArg F (hR.low a (not_lt.1 h))).trans top⟩)
          fun h ↦ ⟨⊥, (congrArg F (hR.high a (not_le.1 h))).trans bot⟩
        rw [e, (SaturatedGradedFamily.const_family_bounded_zero_defect S).2, zero_div]
        exact toReal_nonneg
    · rw [integral_add hStepDegreeIntegrable ii, ← hApproximationIdentity, integral_indicator_const _ measurableSet_Ioc,
        volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      linarith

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
    ∃ f ≥ f₀, ∃ c c' : FiniteGradedFamilyFiltration M, dist ξ (c.toCompletedFiltration Λ f) ≤ ε ∧ dist η (c'.toCompletedFiltration Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, d⟩ := FractionalDegreeApproximation.exists_finite_range_near_penalty_le ξ (half_pos hε)
  obtain ⟨y', fin', hy', d'⟩ := FractionalDegreeApproximation.exists_finite_range_near_penalty_le η (half_pos hε)
  obtain ⟨f, hf, ⟨c, hc, -⟩, c', hc', -⟩ := ((eventually_ge_atTop f₀).and ((FractionalDegreeApproximation.eventually_exists_finite_step_lift fin hy (half_pos hε)).and
    (FractionalDegreeApproximation.eventually_exists_finite_step_lift fin' hy' (half_pos hε)))).exists
  exact ⟨f, hf, c, c', (dist_triangle _ y _).trans (by linarith), (dist_triangle _ y' _).trans (by linarith)⟩
/-- Above any specified level, a finite-degree filtration admits an approximation within the tolerance in distance and excess normalized degree. -/
theorem exists_high_level_degree_approx (h : ξ.HasFiniteFiltrationDegree) {ε : ℝ} (hε : 0 < ε) f₀ :
    ∃ f ≥ f₀, ∃ c : FiniteGradedFamilyFiltration M, dist ξ (c.toCompletedFiltration Λ f) ≤ ε ∧ c.degreeDefect / Λ.Q f ≤ ξ.degreeDefect + ε := by
  obtain ⟨y, fin, hy, d, hd⟩ := FractionalDegreeApproximation.exists_finite_steps_degree_le h (half_pos hε)
  obtain ⟨f, hf, c, hc, hcd⟩ := ((eventually_ge_atTop f₀).and (FractionalDegreeApproximation.eventually_exists_finite_step_lift fin hy (half_pos hε))).exists
  exact ⟨f, hf, c, (dist_triangle _ y _).trans (by linarith), by linarith⟩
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
  have hg := CompletedFamilyPairings.projective_matrix_det_ne_zero (Λ.inverseIterate f s)
  have hQ := (CompletedFamilyPairings.level_scale_pos Λ f).ne'
  have top := (SaturatedGradedFamily.const_slope_pairing_eq hg ⊤ (Λ.Q f • z)).trans (ValuedFiltration.pairing_unit_step_top_eq_moment _)
  rw [CompletedFamilyFiltration.asymptoticJetPairing, ValuedFiltration.integrated_degree_eq_centered_integral (((c.integrable_bundle_step_sub_baseline (χ := (·.asymptoticJetPairing (projectiveChartMatrix (Λ.inverseIterate f s)) (Λ.Q f • z)))
    (by rw [SaturatedGradedFamily.const_slope_pairing_eq hg, ValuedFiltration.unit_step_bot_eq_zero, cone_pairing_zero_left])).div_const (Λ.Q f : ℝ)).congr (ae_of_all _ fun a ↦ ?_)),
    c.slope_pairing_eq_bundle_step_integral top, windowLogLinearForm, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  all_goals
    rw [top, ValuedFiltration.slope_moment_smul, ← CompletedSubspaceFamily.const_family_top, CompletedSubspaceFamily.pairing_const_family_eq_inner, ValuedFiltration.pairing_unit_step_top_eq_moment]
    simp only [toCompletedFiltration, IsValuedFiltration.filtration_action_step2, CompletedSubspaceFamily.completed_pairing_gen, SaturatedGradedFamily.normalizedLevelPairing]
    split_ifs <;> simp [sub_div, hQ]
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

private theorem int_centered {χ : L → ℝ} (h₀ : χ ⊥ = 0) : Integrable fun a ↦ χ (x.step a) - if a ≤ 0 then χ ⊤ else 0 :=
  let ⟨R, hR⟩ := exists_bounded_support_of_finite_range hx
  integrable_chain_step_sub_baseline x.anti hx hR.low (fun a (ha : (R : ℝ) + 1 ≤ a) ↦ hR.high a (by linarith)) χ h₀

private theorem eq_centered {χ : L → ℝ} (h₀ : χ ⊥ = 0) : integratedFiltrationDegree χ x = ∫ a, (χ (x.step a) - if a ≤ 0 then χ ⊤ else 0) :=
  integrated_degree_eq_centered_integral (int_centered hx h₀)

private theorem filtration_integral_add {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integratedFiltrationDegree (fun S ↦ χ S + ψ S) x = integratedFiltrationDegree χ x + integratedFiltrationDegree ψ x := by
  rw [eq_centered hx h₀, eq_centered hx h₀', eq_centered hx (by simp [h₀, h₀']), ← integral_add (int_centered hx h₀) (int_centered hx h₀')]
  congr 1 with a
  split_ifs <;> ring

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
  simp [eq_centered hx h₀, h₁]

theorem filtration_integral_mono_of_top_eq {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : integratedFiltrationDegree χ x ≤ integratedFiltrationDegree ψ x := by
  rw [eq_centered hx h₀, eq_centered hx h₀']
  exact integral_mono (int_centered hx h₀) (int_centered hx h₀') fun a ↦ by simp only [h₁]; exact sub_le_sub_right (le a) _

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
open CompletedFamilyPairings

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
  left b := let ⟨ε, hε, h⟩ := c.left (b / a)
    ⟨ε * a, mul_pos hε ha, fun t ht ↦ h _ ⟨by rw [show b / a - ε = (b - ε * a) / a by field_simp]; exact (div_lt_div_iff_of_pos_right ha).2 ht.1, (div_le_div_iff_of_pos_right ha).2 ht.2⟩⟩
  low := let ⟨b, hb⟩ := c.low; ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩
  high := let ⟨b, hb⟩ := c.high; ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩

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

open CompletedSubspaceFamily SaturatedGradedFamily in
theorem to_completed_single_step (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) f :
    (singleStepFiniteFiltration 𝔟 h).toCompletedFiltration Λ f = ValuedFiltration.unitStep (gen Λ f 𝔟 h) := by
  refine ValuedFiltration.ext (funext fun a ↦ ext fun s ↦ ?_)
  simp only [FiniteGradedFamilyFiltration.toCompletedFiltration, IsValuedFiltration.filtration_action_step2, ValuedFiltration.step_unit_step]
  split_ifs <;> simp [singleStepFiniteFiltration, CompletedSubspaceFamily.gen, SaturatedGradedFamily.at, *, top_family_apply, bot_family_apply, evaluation_fiber_const]

variable (c c' : FiniteGradedFamilyFiltration M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

private theorem level_pairing_eq_scaled_value (c : FiniteGradedFamilyFiltration M) f s z :
    c.asymptoticJetPairing (projectiveChartMatrix (Λ.inverseIterate f s)) (Λ.Q f • z) = Λ.Q f * CompletedFamilyFiltration.asymptoticJetPairing s z (c.toCompletedFiltration Λ f) := by
  rw [FiniteGradedFamilyFiltration.pairing_to_completed_filtration, mul_div_cancel₀ _ (level_scale_pos Λ f).ne']

private theorem norm_to_completed_eq_sqrt_self_inner (c : FiniteGradedFamilyFiltration M) (f : ℕ) : √(c.genericFiberPairing c) = radialNorm (c.toCompletedFiltration Λ f) := by
  rw [← FiniteGradedFamilyFiltration.inner_to_completed_filtration c c f, cone_pairing_self, Real.sqrt_sq (radial_norm_nonneg _)]

open FiniteGradedFamilyFiltration in
private theorem dist_finite_eq_dist_completed : c.genericFiberDistance c' = dist (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f) := by
  rw [genericFiberDistance, ← inner_to_completed_filtration (Λ := Λ) c c f, ← inner_to_completed_filtration (Λ := Λ) c' c' f,
    ← inner_to_completed_filtration (Λ := Λ) c c' f, cone_pairing_self, cone_pairing_self, ← dist_sq_eq_norm_sq_sub_pairing,
    Real.sqrt_sq dist_nonneg]

private theorem matrix_kernel_eval_eq : c.evaluationFiber (firstRowKernelVector (projectiveChartMatrix (Λ.inverseIterate f s))) = (c.toCompletedFiltration Λ f).evaluationFiber s := by
  rw [FiniteGradedFamilyFiltration.eval_to_completed_filtration]
  rcases chart_kernel_vector_eq_or_neg (Λ.inverseIterate f s) with e | e <;> rw [e]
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
  obtain ⟨r, hr⟩ := c.exists_generic_pairing_limit z
  rwa [tendsto_nhds_unique (hr.comp (Option.map_injective (Λ.φ.symm.injective.iterate f)).tendsto_cofinite) lim] at hr

open CompletedFamilyFiltration in
/-- Convolving the test filtration increases the pairing by at least the inner product with the added constant filtration. -/
theorem pairing_add_inner_le_pairing_box :
    asymptoticJetPairing s z (c.toCompletedFiltration Λ f) + conePairing (constantLift Λ z') (c.toCompletedFiltration Λ f) ≤
      asymptoticJetPairing s (z ⊞₂ z') (c.toCompletedFiltration Λ f) := by
  have hr : Tendsto (fun v ↦ conePairing (Λ.Q f • z') (c.evaluationFiber (toRealCoordinates v))) cofinite
      (𝓝 (Λ.Q f * conePairing (constantLift Λ z') (c.toCompletedFiltration Λ f))) := by
    simpa only [cone_pairing_smul_left] using (tendsto_inner_const_eval_cofinite c f z').const_mul (Λ.Q f : ℝ)
  have h := FiniteGradedFamilyFiltration.slope_pairing_add_le_box (projective_matrix_det_ne_zero (Λ.inverseIterate f s)) c (Λ.Q f • z) (Λ.Q f • z') hr
  rw [← smul_box_distrib, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, ← mul_add] at h
  exact le_of_mul_le_mul_left h (level_scale_pos Λ f)

theorem level_pairing_le_eval_inner : CompletedFamilyFiltration.asymptoticJetPairing s z (c.toCompletedFiltration Λ f) ≤ conePairing z ((c.toCompletedFiltration Λ f).evaluationFiber s) := by
  have h := FiniteGradedFamilyFiltration.slope_pairing_le_fiber_pairing (projective_matrix_det_ne_zero (Λ.inverseIterate f s)) c (Λ.Q f • z)
  rw [level_pairing_eq_scaled_value, matrix_kernel_eval_eq, cone_pairing_smul_left] at h
  exact le_of_mul_le_mul_left h (level_scale_pos Λ f)

open CompletedFamilyFiltration in
/-- The mixed difference of level pairings is bounded by the test distance times the distance between completed filtrations. -/
theorem level_pairing_mixed_sub_le : (asymptoticJetPairing s z (c.toCompletedFiltration Λ f) - asymptoticJetPairing s z' (c.toCompletedFiltration Λ f)) -
    (asymptoticJetPairing s z (c'.toCompletedFiltration Λ f) - asymptoticJetPairing s z' (c'.toCompletedFiltration Λ f)) ≤
      dist z z' * dist (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f) := by
  have h := FiniteGradedFamilyFiltration.slope_pairing_mixed_sub_le_dist (projective_matrix_det_ne_zero (Λ.inverseIterate f s)) c c' (Λ.Q f • z) (Λ.Q f • z')
  rw [level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, dist_scale_cone_points, dist_finite_eq_dist_completed] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (level_scale_pos Λ f)

theorem level_pairing_sub_le_test_dist :
    CompletedFamilyFiltration.asymptoticJetPairing s z (c.toCompletedFiltration Λ f) - CompletedFamilyFiltration.asymptoticJetPairing s z' (c.toCompletedFiltration Λ f) ≤ dist z z' * radialNorm (c.toCompletedFiltration Λ f) := by
  have h := FiniteGradedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (projective_matrix_det_ne_zero (Λ.inverseIterate f s)) c (Λ.Q f • z) (Λ.Q f • z')
  rw [level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, dist_scale_cone_points, norm_to_completed_eq_sqrt_self_inner] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (level_scale_pos Λ f)

theorem is_concave_pairing_to_completed : IsGeodesicConcave fun z ↦ CompletedFamilyFiltration.asymptoticJetPairing s z (c.toCompletedFiltration Λ f) := by
  intro x y t ht
  beta_reduce
  have h := FiniteGradedFamilyFiltration.slope_pairing_has_pairing_properties (projective_matrix_det_ne_zero (Λ.inverseIterate f s)) c (Λ.Q f • x) (Λ.Q f • y) t ht
  rw [← MetricCone.smul_geodesic_interpolate _ _ _ ht, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value, level_pairing_eq_scaled_value] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (level_scale_pos Λ f)

open CompletedFamilyFiltration FiniteGradedFamilyFiltration in
/-- The level pairing difference is bounded below by the inner product minus the stated square root error. -/
theorem level_pairing_sub_ge_inner_sub_error : conePairing (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f) - √(dist z z' ^ 2 + radialNorm (c.toCompletedFiltration Λ f) ^ 2 -
    2 * (asymptoticJetPairing s z' (c.toCompletedFiltration Λ f) - asymptoticJetPairing s z (c.toCompletedFiltration Λ f))) * radialNorm (c'.toCompletedFiltration Λ f) ≤
      asymptoticJetPairing s z' (c'.toCompletedFiltration Λ f) - asymptoticJetPairing s z (c'.toCompletedFiltration Λ f) := by
  have hQ := level_scale_pos Λ f
  have h := slope_pairing_difference_sqrt_bound (projective_matrix_det_ne_zero (Λ.inverseIterate f s)) (rescaleFiniteFiltration c _ hQ) c' (Λ.Q f • z) (Λ.Q f • z')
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
@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space ContinuousValuedLattice
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

variable (ξ η : CompletedFamilyFiltration Λ M) (s : OnePoint K) (z z' : M.F) (x : CompletedSubspaceFamily Λ M)
namespace CompletedFiltrationPairings

section Density
@[reducible] local instance truncatedLocalPairing : MetricSpace (CompletedSubspaceFamily Λ M) := valuationMetricSpace

private theorem continuous_of_sqrt_rank_dist_le {Y} [PseudoMetricSpace Y] {F : CompletedSubspaceFamily Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(valuationDistance x y)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have := ((continuous_id'.dist continuous_const :
    Continuous fun y : CompletedSubspaceFamily Λ M ↦ dist y x₀).sqrt.const_mul C).tendsto x₀
  simp only [dist_self, Real.sqrt_zero, mul_zero] at this
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun y ↦ h y x₀) this

open CompletedSubspaceFamily in
private theorem continuous_completed_family_pairing : Continuous (asymptoticJetPairing s z : CompletedSubspaceFamily Λ M → ℝ) :=
  continuous_of_sqrt_rank_dist_le (radialNorm z) fun x y ↦ abs_sub_le_iff.2
    ⟨bundle_slope_pairing_sub_le s z x y, valuation_distance_comm x y ▸ bundle_slope_pairing_sub_le s z y x⟩

private theorem continuous_completed_single_step : Continuous (ValuedFiltration.unitStep : CompletedSubspaceFamily Λ M → CompletedFamilyFiltration Λ M) :=
  continuous_of_sqrt_rank_dist_le 1 fun x y ↦ by rw [ValuedFiltration.FiltrationPairingTheory.dist_unit_step_eq_sqrt_valuation_dist, one_mul]

private theorem continuous_eval_single_step : Continuous fun x : CompletedSubspaceFamily Λ M ↦ ValuedFiltration.unitStep (x.1 s) :=
  continuous_of_sqrt_rank_dist_le 1 fun x y ↦ by
    rw [ValuedFiltration.FiltrationPairingTheory.dist_unit_step_eq_sqrt_valuation_dist, one_mul]
    exact Real.sqrt_le_sqrt ((CompletedSubspaceFamily.family_dist_le_iff_pointwise x y _).1 le_rfl s)

private theorem le_of_le_on_generators {F G : CompletedSubspaceFamily Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : FiniteGradedFamilyFiltration M), c.toCompletedFiltration Λ f = ValuedFiltration.unitStep x → F x ≤ G x) x : F x ≤ G x := by
  refine closure_minimal (s := {y | ∃ (f : ℕ) (c : FiniteGradedFamilyFiltration M), c.toCompletedFiltration Λ f = ValuedFiltration.unitStep y})
    (fun y ⟨f, c, hc⟩ ↦ h y f c hc) (isClosed_le hF hG) (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨f, 𝔞, _, ha, _, hx, _⟩ := CompletedSubspaceFamily.exists_common_level_gen_dist_le (Λ := Λ) x x (half_pos hε)
  exact ⟨_, ⟨f, singleStepFiniteFiltration 𝔞 ha, to_completed_single_step 𝔞 ha f⟩, hx.trans_lt (half_lt_self hε)⟩

theorem inner_const_le_subspace_pairing : conePairing (ValuedFiltration.unitStep x) (CompletedFamilyFiltration.constantLift Λ z) ≤ CompletedSubspaceFamily.asymptoticJetPairing s z x := by
  refine le_of_le_on_generators (continuous_cone_pairing.comp (continuous_completed_single_step.prodMk continuous_const)) (continuous_completed_family_pairing s z) (fun y f c hc ↦ ?_) x
  have := pairing_add_inner_le_pairing_box (Λ := Λ) c f s 0 z
  rwa [hc, box_zero_left, completed_pairing_single_step, completed_pairing_single_step, CompletedSubspaceFamily.slope_pairing_zero, zero_add, cone_pairing_comm] at this

open ValuedFiltration in
theorem subspace_pairing_le_eval_inner : CompletedSubspaceFamily.asymptoticJetPairing s z x ≤ conePairing (unitStep (x.1 s)) z := by
  refine le_of_le_on_generators (continuous_completed_family_pairing s z)
    (continuous_cone_pairing.comp ((continuous_eval_single_step s).prodMk continuous_const)) (fun y f c hc ↦ ?_) x
  have e : CompletedFamilyFiltration.evaluationFiber (unitStep y) s = unitStep (y.1 s) := map_valuation_preserving_unit_step _ _ _ y
  have := level_pairing_le_eval_inner (Λ := Λ) c f s z
  rwa [hc, completed_pairing_single_step, e, cone_pairing_comm] at this

theorem subspace_pairing_sub_le_test_dist : CompletedSubspaceFamily.asymptoticJetPairing s z x - CompletedSubspaceFamily.asymptoticJetPairing s z' x ≤ dist z z' * radialNorm (ValuedFiltration.unitStep x) := by
  refine le_of_le_on_generators ((continuous_completed_family_pairing s z).sub (continuous_completed_family_pairing s z')) (continuous_const.mul (continuous_completed_single_step.dist continuous_const))
    (fun y f c hc ↦ ?_) x
  have := level_pairing_sub_le_test_dist (Λ := Λ) c f s z z'
  rwa [hc, completed_pairing_single_step, completed_pairing_single_step] at this
end Density

theorem continuous_local_pairing_test : Continuous fun z : M.F ↦ CompletedSubspaceFamily.asymptoticJetPairing s z x :=
  (LipschitzWith.of_le_add_mul' (radialNorm (ValuedFiltration.unitStep x)) fun z z' ↦ by
    linarith [subspace_pairing_sub_le_test_dist s z z' x]).continuous

open CompletedSubspaceFamily in
theorem measurable_pairing_step : Measurable fun a ↦ asymptoticJetPairing s z (ξ.step a) := by
  have up : Monotone fun x : CompletedSubspaceFamily Λ M ↦ asymptoticJetPairing s z x - asymptoticJetPairing s (z ⊓ 0) x := fun y x h ↦ by
    linarith [slope_pairing_sub_mono s h (z := z ⊓ 0) (z' := z) fun _ ↦ inf_le_left]
  have down : Antitone fun x : CompletedSubspaceFamily Λ M ↦ asymptoticJetPairing s (z ⊓ 0) x := fun y x h ↦ by
    linarith [slope_pairing_sub_mono s h (z := z ⊓ 0) (z' := 0) fun _ ↦ inf_le_right, slope_pairing_zero s x, slope_pairing_zero s y]
  simpa [Function.comp_def, Pi.add_def] using (up.comp_antitone ξ.anti).measurable.add (down.comp ξ.anti).measurable

open ValuedFiltration CompletedFamilyFiltration in
theorem integrable_centered_local_pairing : Integrable (centeredStepValue (CompletedSubspaceFamily.asymptoticJetPairing s z) ξ) := by
  refine integrable_centered_step_of_bounds (hi := fun a ↦ conePairing (unitStep ((ξ.evaluationFiber s).step a)) z) (measurable_pairing_step ξ s z) ?_ ?_
    fun a ↦ ⟨inner_const_le_subspace_pairing s z _, subspace_pairing_le_eval_inner s z _⟩
  · simpa only [show (constantLift Λ z).slopeMoment = z.slopeMoment from slope_moment_map_valuation_preserving _ _ _ _, completed_local_pairing_top] using integrable_centered_weighted_tail ξ (constantLift Λ z)
  · simpa only [completed_local_pairing_top] using integrable_centered_weighted_tail (ξ.evaluationFiber s) z

open CompletedFamilyFiltration CompletedSubspaceFamily ValuedFiltration in
theorem tendsto_asymptotic_pairing_truncate : Tendsto (fun A : ℝ≥0 ↦ asymptoticJetPairing s (z.truncateRange A) ξ) atTop (𝓝 (asymptoticJetPairing s z ξ)) := by
  have I := integrable_centered_local_pairing ξ s
  simp only [CompletedFamilyFiltration.asymptoticJetPairing, filtration_integral_eq_centered_integral (I _)]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun A ↦ (I _).aestronglyMeasurable)
    (.of_forall fun A ↦ .of_forall fun a ↦ ?_) ((I (z ⊓ 0)).abs.add (I (z ⊔ 0)).abs) (.of_forall fun a ↦ ?_)
  · obtain ⟨h₁, h₂⟩ := truncate_mem_Icc_inf_sup_zero A z
    refine le_trans ?_ (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    have := slope_pairing_sub_mono s (le_top : ξ.step a ≤ ⊤) h₁
    have := slope_pairing_sub_mono s (le_top : ξ.step a ≤ ⊤) h₂
    have := slope_pairing_sub_mono s (bot_le : ⊥ ≤ ξ.step a) h₁
    have := slope_pairing_sub_mono s (bot_le : ⊥ ≤ ξ.step a) h₂
    simp only [Real.norm_eq_abs, centeredStepValue, completed_local_pairing_bot] at *
    split_ifs
    · rw [max_comm]
      exact abs_le_max_abs_abs (by linarith) (by linarith)
    · exact abs_le_max_abs_abs (by linarith) (by linarith)
  have c := fun x : CompletedSubspaceFamily Λ M ↦ ((continuous_local_pairing_test s x).tendsto z).comp (tendsto_truncate_range_atTop z)
  unfold centeredStepValue
  split_ifs
  · exact (c (ξ.step a)).sub (c ⊤)
  · simpa only [sub_zero, Function.comp_def] using c (ξ.step a)

open CompletedSubspaceFamily ValuedFiltration in
theorem continuous_truncated_pairing (A : ℝ≥0) : Continuous (CompletedFamilyFiltration.asymptoticJetPairing s (z.truncateRange A) : CompletedFamilyFiltration Λ M → ℝ) := by
  have hz := bounded_support_truncate_range z A
  refine (LipschitzWith.of_le_add_mul' (A * √(totalValuation (CompletedSubspaceFamily Λ M))) fun ξ η ↦ ?_).continuous
  refine sub_le_iff_le_add'.1 (filtration_integral_sub_le_dist A.2 (sub_le_rank_dist_of_ordered_abs_bound fun x y h ↦ ?_) (integrable_centered_local_pairing ξ s _) (integrable_centered_local_pairing η s _))
  have h₁ := slope_pairing_sub_mono s h (z := const (-(A : ℝ))) (z' := z.truncateRange A) fun a ↦ by
    rw [step_const_cut]; split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have h₂ := slope_pairing_sub_mono s h (z := z.truncateRange A) (z' := const A) fun a ↦ by
    rw [step_const_cut]; split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  simp only [← translate_zero_eq_const, slope_pairing_shift, slope_pairing_zero] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- An inequality between jointly continuous functions extends from all pairs of finite filtrations at common levels. -/
theorem le_of_le_on_finite_filtration_pairs {F G : _ → _ → ℝ} (hF : Continuous fun p : _ × _ ↦ F p.1 p.2)
    (hG : Continuous fun p : _ × _ ↦ G p.1 p.2)
    (h : ∀ f (c c' : FiniteGradedFamilyFiltration M), F (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f) ≤ G (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f)) ξ η :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨f, -, c, c', hc, hc'⟩ := CompletedFamilyFiltration.exists_common_high_level_filtration ξ η (half_pos hε) 0
  exact ⟨(c.toCompletedFiltration Λ f, c'.toCompletedFiltration Λ f), h f c c',
    (Prod.dist_eq ..).trans_lt (max_lt (by linarith) (by linarith))⟩

/-- An inequality between continuous functions on completed filtrations extends from all finite level filtrations. -/
theorem le_of_le_on_finite_filtrations {F G : _ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : FiniteGradedFamilyFiltration M), F (c.toCompletedFiltration Λ f) ≤ G (c.toCompletedFiltration Λ f)) ξ : F ξ ≤ G ξ :=
  le_of_le_on_finite_filtration_pairs (F := fun ξ _ ↦ F ξ) (G := fun ξ _ ↦ G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ ↦ h f c) ξ ξ

end CompletedFiltrationPairings
namespace CompletedFamilyFiltration
theorem completed_filtration_pairing_zero : asymptoticJetPairing s (0 : M.F) ξ = 0 := by
  simp [asymptoticJetPairing, ValuedFiltration.integratedFiltrationDegree, CompletedSubspaceFamily.slope_pairing_zero]
open CompletedFiltrationPairings in
theorem completed_pairing_sub_le_family_dist : asymptoticJetPairing s z ξ - asymptoticJetPairing s z η ≤ radialNorm z * dist ξ η :=
  le_of_tendsto_of_tendsto' ((tendsto_asymptotic_pairing_truncate ξ s z).sub (tendsto_asymptotic_pairing_truncate η s z))
    (((ValuedFiltration.tendsto_truncate_range_atTop z).dist tendsto_const_nhds).mul_const _) fun A ↦
    le_of_le_on_finite_filtration_pairs (F := fun ξ η ↦ asymptoticJetPairing s (z.truncateRange A) ξ - asymptoticJetPairing s (z.truncateRange A) η)
      (G := fun ξ η ↦ radialNorm (z.truncateRange A) * dist ξ η) (by have := continuous_truncated_pairing (Λ := Λ) s z A; fun_prop) (continuous_const.mul continuous_dist) (fun f c c' ↦ by
      have q := level_pairing_mixed_sub_le (Λ := Λ) c c' f s (z.truncateRange A) 0
      rwa [completed_filtration_pairing_zero, completed_filtration_pairing_zero, sub_zero, sub_zero] at q) ξ η
end CompletedFamilyFiltration
namespace CompletedFiltrationPairings
@[fun_prop] theorem continuous_local_pairing : Continuous (CompletedFamilyFiltration.asymptoticJetPairing s z : CompletedFamilyFiltration Λ M → ℝ) :=
  (LipschitzWith.of_le_add_mul' (radialNorm z) fun ξ η ↦ by linarith [CompletedFamilyFiltration.completed_pairing_sub_le_family_dist ξ η s z]).continuous
theorem continuous_filtration_eval : Continuous fun ξ : CompletedFamilyFiltration Λ M ↦ ξ.evaluationFiber s :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun ξ η ↦ by simpa using CompletedFamilyFiltration.dist_triple_fiber_scaled_le ξ η s).continuous
end CompletedFiltrationPairings
end PolynomialFiltrations
end Shukta
end
end
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace CompletedFamilyFiltration
variable (ξ η : CompletedFamilyFiltration Λ M) (s : OnePoint K) (z z' : M.F)
open ValuedFiltration in
theorem pairing_const_family_eq_inner : asymptoticJetPairing s z (constantLift Λ z') = conePairing z z' := by
  rw [asymptoticJetPairing, constantLift, filtration_integral_map_steps, cone_pairing_comm, pairing_eq_integrated_step_degree]
  exact congrArg (integratedFiltrationDegree · z') (funext fun S ↦ CompletedSubspaceFamily.pairing_const_family_eq_inner s z S)
theorem completed_filtration_pairing_smul (a : ℝ≥0) : asymptoticJetPairing s z (a • ξ) = a * asymptoticJetPairing s z ξ := CompletedFiltrationPairings.completed_filtration_pairing_smul s z a ξ
theorem extended_filtration_degree_smul (a : ℝ≥0) : extendedFiltrationDegree (a • ξ) = a * ξ.extendedFiltrationDegree :=
  ValuedFiltration.lintegral_step_smul FractionalDegreeApproximation.completed_degree_bot FractionalDegreeApproximation.completed_degree_top a ξ
theorem slope_pairing_add_le_box : asymptoticJetPairing s z ξ + conePairing (constantLift Λ z') ξ ≤ asymptoticJetPairing s (z ⊞₂ z') ξ :=
  CompletedFiltrationPairings.le_of_le_on_finite_filtrations (F := fun ξ ↦ asymptoticJetPairing s z ξ + conePairing (constantLift Λ z') ξ)
    (by unfold conePairing radialNorm; fun_prop) (CompletedFiltrationPairings.continuous_local_pairing s _) (fun f c ↦ CompletedFiltrationPairings.pairing_add_inner_le_pairing_box c f s z z') ξ
open CompletedFiltrationPairings in
theorem slope_pairing_le_fiber_pairing : asymptoticJetPairing s z ξ ≤ conePairing z (ξ.evaluationFiber s) :=
  le_of_le_on_finite_filtrations (continuous_local_pairing s z)
    (continuous_cone_pairing.comp (continuous_const.prodMk (continuous_filtration_eval s)))
    (fun f c ↦ level_pairing_le_eval_inner c f s z) ξ
theorem slope_pairing_mixed_sub_le_dist : (asymptoticJetPairing s z ξ - asymptoticJetPairing s z' ξ) - (asymptoticJetPairing s z η - asymptoticJetPairing s z' η) ≤ dist z z' * dist ξ η :=
  CompletedFiltrationPairings.le_of_le_on_finite_filtration_pairs (F := fun ξ η ↦ (asymptoticJetPairing s z ξ - asymptoticJetPairing s z' ξ) - (asymptoticJetPairing s z η - asymptoticJetPairing s z' η))
    (G := fun ξ η ↦ dist z z' * dist ξ η) (by fun_prop) (by fun_prop)
    (fun f c c' ↦ CompletedFiltrationPairings.level_pairing_mixed_sub_le c c' f s z z') ξ η
theorem slope_pairing_sub_le_dist_mul_norm : asymptoticJetPairing s z ξ - asymptoticJetPairing s z' ξ ≤ dist z z' * radialNorm ξ :=
  CompletedFiltrationPairings.le_of_le_on_finite_filtrations (G := fun ξ ↦ dist z z' * radialNorm ξ)
    ((CompletedFiltrationPairings.continuous_local_pairing s z).sub (CompletedFiltrationPairings.continuous_local_pairing s z')) (by unfold radialNorm; fun_prop) (fun f c ↦ CompletedFiltrationPairings.level_pairing_sub_le_test_dist c f s z z') ξ
theorem slope_pairing_has_pairing_properties : IsGeodesicConcave fun z ↦ asymptoticJetPairing s z ξ := by
  intro x y t ht
  exact CompletedFiltrationPairings.le_of_le_on_finite_filtrations (F := fun ξ ↦ (1 - t) * asymptoticJetPairing s x ξ + t * asymptoticJetPairing s y ξ) 
    (by fun_prop) (CompletedFiltrationPairings.continuous_local_pairing s _) (fun f c ↦ CompletedFiltrationPairings.is_concave_pairing_to_completed c f s x y t ht) ξ
/-- The completed pairing difference is bounded below by the inner product minus the stated square root error. -/
theorem pairing_sub_ge_inner_sub_error : conePairing ξ η - √(dist z z' ^ 2 + radialNorm ξ ^ 2 - 2 * (asymptoticJetPairing s z' ξ - asymptoticJetPairing s z ξ)) * radialNorm η ≤
    asymptoticJetPairing s z' η - asymptoticJetPairing s z η :=
  CompletedFiltrationPairings.le_of_le_on_finite_filtration_pairs
    (F := fun ξ η ↦ conePairing ξ η - √(dist z z' ^ 2 + radialNorm ξ ^ 2 - 2 * (asymptoticJetPairing s z' ξ - asymptoticJetPairing s z ξ)) * radialNorm η)
    (G := fun _ η ↦ asymptoticJetPairing s z' η - asymptoticJetPairing s z η) (by unfold conePairing radialNorm; fun_prop) (by fun_prop)
    (fun f c c' ↦ CompletedFiltrationPairings.level_pairing_sub_ge_inner_sub_error c c' f s z z') ξ η
theorem slope_pairing_difference_sqrt_bound (h : dist z z' * radialNorm ξ ≤ asymptoticJetPairing s z' ξ - asymptoticJetPairing s z ξ) :
    dist z z' * conePairing ξ η ≤ radialNorm ξ * (asymptoticJetPairing s z' η - asymptoticJetPairing s z η) := by
  rcases (radial_norm_nonneg ξ).eq_or_lt with h0 | h0
  · obtain rfl := radial_norm_eq_zero_iff.1 h0.symm; simp
  have e := pairing_sub_ge_inner_sub_error ((dist z z' / radialNorm ξ).toNNReal • ξ) η s z z'
  have hΔ := le_antisymm (by simpa [dist_comm] using slope_pairing_sub_le_dist_mul_norm ξ s z' z) h
  rw [cone_pairing_smul_left, radial_norm_smul, completed_filtration_pairing_smul, completed_filtration_pairing_smul, ← mul_sub, hΔ, Real.coe_toNNReal _ (div_nonneg dist_nonneg h0.le),
    div_mul_cancel₀ _ h0.ne', div_mul_eq_mul_div] at e
  rw [show dist z z' ^ 2 + dist z z' ^ 2 - 2 * (dist z z' / radialNorm ξ * (dist z z' * radialNorm ξ)) = 0 by field_simp; ring,
    Real.sqrt_zero, zero_mul, sub_zero, div_le_iff₀ h0] at e
  linarith
section
variable {N} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
  (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
theorem hom_evaluation_fiber : (ξ.hom φ hφ).evaluationFiber s = RankedSubspaceSystem.mapFiltration φ hφ (ξ.evaluationFiber s) := rfl
theorem slope_pairing_map_eq : asymptoticJetPairing s (RankedSubspaceSystem.mapFiltration φ hφ z) (ξ.hom φ hφ) = asymptoticJetPairing s z ξ := by
  rw [asymptoticJetPairing, asymptoticJetPairing, hom, ValuedFiltration.filtration_integral_map_steps]; exact congrArg (ValuedFiltration.integratedFiltrationDegree · ξ) (funext (CompletedSubspaceFamily.slope_pairing_map_eq φ hφ s z))
end
theorem change_coordinates_evaluation_fiber [DecidableEq K] γ : (ξ.changeProjectiveCoordinates γ).evaluationFiber s = ξ.evaluationFiber (γ • s) := rfl
open ValuedFiltration in
/-- The projective linear action preserves the inner product and degree and transports the local pairing along its point action. -/
theorem gl_action_filtration_invariants [DecidableEq K] γ : conePairing (ξ.changeProjectiveCoordinates γ) (η.changeProjectiveCoordinates γ) = conePairing ξ η ∧ (ξ.changeProjectiveCoordinates γ).extendedFiltrationDegree = ξ.extendedFiltrationDegree ∧
    asymptoticJetPairing s z (ξ.changeProjectiveCoordinates γ) = asymptoticJetPairing (γ • s) z ξ := by
  refine ⟨pairing_map_of_preserves_inf _ _ _ (CompletedSubspaceFamily.changeProjectiveCoordinates γ).map_inf ξ η,
    lintegral_congr fun a ↦ CompletedSubspaceFamily.degree_gl_action_eq γ _, ?_⟩
  exact (filtration_integral_map_steps _ _ _ _ ξ).trans (congrArg (integratedFiltrationDegree · ξ) (funext (CompletedSubspaceFamily.slope_pairing_change_basis γ s z)))
theorem eval_forward_twist_filtration : ξ.frobeniusAction.evaluationFiber s = ξ.evaluationFiber (Λ.up 1 s) := ValuedFiltration.ext (funext fun _ ↦ CompletedSubspaceFamily.forward_twist_apply _ s)
open ValuedFiltration in
/-- The forward twist preserves inner products and scales the degree and the pairing with a correspondingly scaled test. -/
theorem forward_twist_filtration_invariants : conePairing ξ.frobeniusAction η.frobeniusAction = conePairing ξ η ∧ ξ.frobeniusAction.extendedFiltrationDegree = Λ.q * ξ.extendedFiltrationDegree ∧
    asymptoticJetPairing s ((Λ.q : ℝ≥0) • z) ξ.frobeniusAction = Λ.q * asymptoticJetPairing (Λ.up 1 s) z ξ := by
  refine ⟨pairing_map_of_preserves_inf _ _ _ (fun a b ↦ CompletedSubspaceFamily.frobeniusAction.map_inf a b) ξ η, ?_, ?_⟩
  · rw [extendedFiltrationDegree, extendedFiltrationDegree, ← lintegral_const_mul' _ _ (by simp)]; exact lintegral_congr fun a ↦ CompletedSubspaceFamily.degree_forward_twist_eq_mul _
  · exact (filtration_integral_map_steps _ _ _ _ ξ).trans
      ((congrArg (integratedFiltrationDegree · ξ) (funext (CompletedSubspaceFamily.completed_pairing_forward_twist_smul s z))).trans (filtration_integral_const_mul _ _ ξ))
/-- Reduction increases the filtration inner product and preserves the norm. -/
theorem inner_le_reduction_inner_norm_eq {N : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) :
    conePairing ξ η ≤ conePairing (ξ.inducedRankedMorphism d) (η.inducedRankedMorphism d) ∧ radialNorm (ξ.inducedRankedMorphism d) = radialNorm ξ :=
  ValuedFiltration.pairing_le_map_and_radial_norm_eq (CompletedSubspaceFamily.inducedRankedMorphism d) (CompletedSubspaceFamily.val_reduced_family d) (CompletedSubspaceFamily.reduced_family_top d) ξ η
end CompletedFamilyFiltration
end PolynomialFiltrations
namespace PolynomialFiltrations
namespace FiltrationDegreeObjectives
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}

theorem projective_matrix_det_ne_zero (v : OnePoint K) : (projectiveChartMatrix v).det ≠ 0 := by simp [projective_chart_det_eq_one]

/-- An injective finite enumeration has precisely the given set of projective points as its range. -/
structure EnumeratesProjectivePoints (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem enumerates_projective_points_equivFin (N : Finset (OnePoint K)) : EnumeratesProjectivePoints N N.toList.get :=
  ⟨List.nodup_iff_injective_get.1 N.nodup_toList, fun _ ↦ Finset.mem_toList.symm.trans List.mem_iff_get⟩

omit [Field K] in
theorem EnumeratesProjectivePoints.sum_eq_sum_enumeration {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : EnumeratesProjectivePoints N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  classical
  rw [← Finset.sum_image h.inj.injOn]
  congr
  ext
  simp [h.mem]

/-- Constructs finite filtration data from distinct projective points with integrally bounded test filtrations. -/
def configOfDistinctPoints {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsBoundedIntegralFiltration (z v) (R v)) : DivisorFiltrationData M k where
  g v := projectiveChartMatrix (nd v)
  det _ := projective_matrix_det_ne_zero _
  pairwise_distinct_directions v w h := by
    have := inj.ne h
    revert this
    dsimp only
    cases nd v <;> cases nd w <;> simp [projectiveChartMatrix, eq_comm]
  z := z
  R := R
  int := int

variable (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedGradedFamily M)

def familyDivisorDegree := ∑ v, 𝔟.asymptoticJetPairing (projectiveChartMatrix (nd v)) (z v) - 𝔟.degreeDefect

theorem config_objective_eq_indexed (inj : Function.Injective nd) R int : (configOfDistinctPoints inj z R int).familyDivisorDegree 𝔟 = familyDivisorDegree nd z 𝔟 :=
  congrArg (· - 𝔟.degreeDefect) <| Finset.sum_congr rfl fun v _ ↦
    (SaturatedGradedFamily.slope_pairing_eq_at_cutoff (projective_matrix_det_ne_zero _) 𝔟 (int v)).symm

def shiftedIntegralRounding (θ : ℝ) (z : M.F) : M.F := (z.translateLevels θ).discretizeLevels 1 0 one_pos

theorem shifted_rounding_step θ (z : M.F) a : (shiftedIntegralRounding θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [shiftedIntegralRounding]

theorem bounded_steps_shift_round {z : M.F} {R} (h : z.HasPrimeSupportInClosedInterval R) {θ} (hθ : θ ∈ Set.Icc 0 1) :
    IsBoundedIntegralFiltration (shiftedIntegralRounding θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a ↦ by simp [shifted_rounding_step], ?_, ?_⟩ <;> rw [shifted_rounding_step]
  · apply h.low
    simp
    linarith [hθ.1, Nat.le_ceil R, Int.ceil_lt_add_one (-1 + -(⌈R⌉₊ : ℝ))]
  · apply h.high
    simp
    linarith [hθ.2, Nat.le_ceil R]

private theorem monotone_pairing_shift_round_point v z :
    Monotone fun θ ↦ 𝔟.asymptoticJetPairing (projectiveChartMatrix v) (shiftedIntegralRounding θ z) := fun θ θ' hθ ↦
  SaturatedGradedFamily.slope_pairing_mono (projective_matrix_det_ne_zero v) 𝔟 fun a ↦ by
    simpa only [shifted_rounding_step] using z.anti (by linarith)

theorem intervalIntegrable_rounded_pairing (𝔟 : SaturatedGradedFamily M) (v : OnePoint K) z :
    IntervalIntegrable (fun θ ↦ 𝔟.asymptoticJetPairing (projectiveChartMatrix v) (shiftedIntegralRounding θ z)) volume 0 1 :=
  (monotone_pairing_shift_round_point 𝔟 v z).intervalIntegrable

/-- Averaging the objective over all unit shifts before rounding recovers the original objective. -/
theorem objective_eq_integral_shift_round : familyDivisorDegree nd z 𝔟 = ∫ θ in 0..1, familyDivisorDegree nd (fun v ↦ shiftedIntegralRounding θ (z v)) 𝔟 := by
  simp [familyDivisorDegree, intervalIntegral.integral_sub (Monotone.intervalIntegrable fun _ _ hθ ↦ Finset.sum_le_sum fun v _ ↦ monotone_pairing_shift_round_point 𝔟 (nd v) (z v) hθ),
    intervalIntegral.integral_finsetSum fun v _ ↦ intervalIntegrable_rounded_pairing 𝔟 (nd v) (z v)]
  exact Finset.sum_congr rfl fun v _ ↦ SaturatedGradedFamily.slope_pairing_eq_integral_slices (projective_matrix_det_ne_zero _) 𝔟 _

variable {nd z 𝔟}

theorem intervalIntegrable_rounded_objective : IntervalIntegrable (fun θ ↦ familyDivisorDegree nd (fun v ↦ shiftedIntegralRounding θ (z v)) 𝔟) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ hθ ↦ sub_le_sub_right (Finset.sum_le_sum fun _ _ ↦ monotone_pairing_shift_round_point 𝔟 _ _ hθ) _

variable (Λ : IsAdmissibleReindexing K)

theorem level_scale_zero : Λ.Q 0 = 1 := by simp [IsAdmissibleReindexing.Q]
theorem injective_inverse_point_twist f : Function.Injective (Λ.inverseIterate f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

variable [Infinite K] {R : ℝ} {upperGradedFamily : SaturatedGradedFamily M}

/-- Sums the normalized local pairings at the selected points and subtracts the normalized level degree. -/
def normalizedLevelObjective (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedGradedFamily M) :=
  ∑ v ∈ N, 𝔟.normalizedLevelPairing Λ f v (z v) - 𝔟.degreeDefect / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
/-- The normalized objective agrees with the indexed objective on the inverse-twisted enumeration after scaling the test filtrations and dividing by the level scale. -/
theorem EnumeratesProjectivePoints.level_objective_eq_indexed_div (hN : EnumeratesProjectivePoints N nd) f 𝔟 :
    normalizedLevelObjective Λ N z f 𝔟 = familyDivisorDegree (Λ.inverseIterate f ∘ nd) (fun i ↦ Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  simp [normalizedLevelObjective, familyDivisorDegree, SaturatedGradedFamily.normalizedLevelPairing, sub_div, Finset.sum_div, hN.sum_eq_sum_enumeration]

/-- The normalized level objective is supermodular for bounded tests and finite-degree level families. -/
theorem level_objective_add_le_sup_add_inf (hz : ∀ v, (z v).HasPrimeSupportInClosedInterval R) (f : ℕ) (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    normalizedLevelObjective Λ N z f 𝔟 + normalizedLevelObjective Λ N z f upperGradedFamily ≤ normalizedLevelObjective Λ N z f (𝔟.ofWeightedSteps upperGradedFamily) + normalizedLevelObjective Λ N z f (𝔟.meet_closed upperGradedFamily) := by
  have hE := enumerates_projective_points_equivFin N
  simp only [hE.level_objective_eq_indexed_div Λ f, ← add_div]
  gcongr ?_ / _
  repeat rw [objective_eq_integral_shift_round]
  simp only [← intervalIntegral.integral_add intervalIntegrable_rounded_objective intervalIntegrable_rounded_objective]
  refine intervalIntegral.integral_mono_on zero_le_one (.add intervalIntegrable_rounded_objective intervalIntegrable_rounded_objective)
    (.add intervalIntegrable_rounded_objective intervalIntegrable_rounded_objective) fun θ hθ ↦ ?_
  simpa only [config_objective_eq_indexed] using (configOfDistinctPoints ((injective_inverse_point_twist Λ f).comp hE.inj) _ _
    fun v ↦ bounded_steps_shift_round ((hz (N.toList.get v)).smul (Λ.Q f)) hθ).bundle_pairing_add_le_sup_add_inf h h'

theorem normalized_level_objective_le_reduced {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (hz : ∀ v, (z v).HasPrimeSupportInClosedInterval R) f (h : 𝔟.HasBoundedDegreeDefect) :
    normalizedLevelObjective Λ N z f 𝔟 ≤ normalizedLevelObjective Λ N (fun v ↦ d.actOnFiltration2 (z v)) f (𝔟.inducedRankedMorphism d) := by
  have hE := enumerates_projective_points_equivFin N
  have hs v := (hz v).smul (Λ.Q f)
  have i := (injective_inverse_point_twist Λ f).comp hE.inj
  have hd v : (d.actOnFiltration2 (Λ.Q f • z v)).HasPrimeSupportInClosedInterval (Λ.Q f * R) :=
    ⟨fun a ha ↦ by simp [(hs v).low a ha, d.image_top_eq_top], fun a ha ↦ by simp [(hs v).high a ha, d.morphism_image_bot]⟩
  simp only [hE.level_objective_eq_indexed_div Λ f]
  gcongr
  repeat rw [objective_eq_integral_shift_round]
  refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_rounded_objective intervalIntegrable_rounded_objective fun θ hθ ↦ ?_
  simpa only [config_objective_eq_indexed, d.filtration_morphism_smul] using
    (configOfDistinctPoints i _ _ fun v ↦ bounded_steps_shift_round (hs (N.toList.get v)) hθ).bundle_pairing_le_of_system_map d
    (configOfDistinctPoints i _ _ fun v ↦ bounded_steps_shift_round (hd (N.toList.get v)) hθ) rfl rfl (fun _ ↦ rfl) h

end FiltrationDegreeObjectives
end PolynomialFiltrations
open MetricCone CompleteCAT0Space ContinuousValuedLattice
namespace PolynomialFiltrations
namespace FiltrationDegreeObjectives
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : CompletedSubspaceFamily Λ M} {ε δ : ℝ}

/-- Sums the local pairings of a completed subspace family at the specified points and subtracts its real degree. -/
def subspaceDegreeObjective (x : CompletedSubspaceFamily Λ M) := ∑ v ∈ N, CompletedSubspaceFamily.asymptoticJetPairing v (z v) x - x.degreeDefect.toReal

alias completed_local_pairing_bot := CompletedFiltrationPairings.completed_local_pairing_bot
alias completed_degree_bot := FractionalDegreeApproximation.completed_degree_bot
alias completed_degree_top := FractionalDegreeApproximation.completed_degree_top
theorem subspace_objective_bot : subspaceDegreeObjective N z (⊥ : CompletedSubspaceFamily Λ M) = 0 := by simp [subspaceDegreeObjective, completed_local_pairing_bot, completed_degree_bot]
theorem subspace_objective_top : subspaceDegreeObjective N z (⊤ : CompletedSubspaceFamily Λ M) = ∑ v ∈ N, (z v).slopeMoment := by simp [subspaceDegreeObjective, CompletedFiltrationPairings.completed_local_pairing_top, completed_degree_top]

theorem gen_degree_ne_top f (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : (CompletedSubspaceFamily.gen Λ f 𝔟 h).degreeDefect ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (CompletedSubspaceFamily.degree_gen_le_normalized_degree f 𝔟 h)

theorem degree_sup_inf_ne_top (hx : x.degreeDefect ≠ ∞) (hy : y.degreeDefect ≠ ∞) : (x ⊔ y).degreeDefect ≠ ∞ ∧ (x ⊓ y).degreeDefect ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (CompletedSubspaceFamily.completed_degree_sup_add_inf_le x y))

open CompletedSubspaceFamily in
variable (Λ) in
theorem normalized_level_objective_le_gen (f : ℕ) {𝔟} (h : 𝔟.HasBoundedDegreeDefect) : normalizedLevelObjective Λ N z f 𝔟 ≤ subspaceDegreeObjective N z (gen Λ f 𝔟 h) := by
  simp only [normalizedLevelObjective, subspaceDegreeObjective, completed_pairing_gen]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.degree_defect_nonneg (Λ.Q f).coe_nonneg) (degree_gen_le_normalized_degree f 𝔟 h)) _

open Finset CompletedSubspaceFamily in
theorem exists_sum_pairing_modulus (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : CompletedSubspaceFamily Λ M, valuationDistance x y ≤ δ → ∑ v ∈ N, asymptoticJetPairing v (z v) x ≤ ∑ v ∈ N, asymptoticJetPairing v (z v) y + ε := by
  set S := ∑ v ∈ N, radialNorm (z v)
  have hS : 0 ≤ S := sum_nonneg fun v _ ↦ radial_norm_nonneg _
  refine ⟨(ε / (S + 1)) ^ 2, by positivity, fun x y hxy ↦ ?_⟩
  have key := sum_le_sum fun v (_ : v ∈ N) ↦
    (bundle_slope_pairing_sub_le v (z v) x y).trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hxy).trans_eq (Real.sqrt_sq (by positivity))) (radial_norm_nonneg _))
  rw [sum_sub_distrib, ← sum_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at key
  nlinarith

theorem exists_subspace_objective_upper_bound y (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : CompletedSubspaceFamily Λ M, x.degreeDefect ≠ ∞ → valuationDistance y x ≤ δ → subspaceDegreeObjective N z x ≤ subspaceDegreeObjective N z y + ε := by
  obtain ⟨δ, hδ, H⟩ := exists_sum_pairing_modulus N z (half_pos hε)
  by_contra! hno
  choose u hu using fun n : ℕ ↦ hno (min δ (1 / (n + 1))) (lt_min hδ Nat.one_div_pos_of_nat)
  unfold subspaceDegreeObjective at hu
  have b n : (u n).degreeDefect.toReal ≤ y.degreeDefect.toReal - ε / 2 := by linarith [(hu n).2.2, H _ y ((valuation_distance_comm _ _).trans_le ((hu n).2.1.trans (min_le_left _ _)))]
  have := CompletedSubspaceFamily.degree_le_of_tendsto_dist_zero u y _ (squeeze_zero (fun n ↦ valuation_distance_nonneg _ _)
    (fun n ↦ (valuation_distance_comm _ _).trans_le ((hu n).2.1.trans (min_le_right _ _))) tendsto_one_div_add_atTop_nhds_zero_nat) fun n ↦ (ENNReal.ofReal_toReal (hu n).1).symm.trans_le (ENNReal.ofReal_le_ofReal (b n))
  linarith [ENNReal.toReal_le_of_le_ofReal (ENNReal.toReal_nonneg.trans (b 0)) this]

theorem eventually_exists_gen_objective_approx (hx : x.degreeDefect ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect),
    valuationDistance x (CompletedSubspaceFamily.gen Λ f 𝔟 h) ≤ δ ∧ subspaceDegreeObjective N z x ≤ normalizedLevelObjective Λ N z f 𝔟 + ε := by
  obtain ⟨η, hη, H⟩ := exists_sum_pairing_modulus N z (half_pos hε)
  filter_upwards [CompletedFamilyPairings.valuation_limit_comparison x hx (lt_min hδ (lt_min hη (half_pos hε)))] with f ⟨𝔟, h, n, hd⟩
  refine ⟨𝔟, h, n.trans (min_le_left _ _), ?_⟩
  have c := H x _ (n.trans ((min_le_right _ _).trans (min_le_left _ _)))
  simp only [subspaceDegreeObjective, normalizedLevelObjective, CompletedSubspaceFamily.completed_pairing_gen] at c ⊢
  linarith [min_le_right δ (min η (ε / 2)), min_le_right η (ε / 2)]

section Bounded
variable {z} {R} (hz : ∀ v, (z v).HasPrimeSupportInClosedInterval R)
include hz

/-- For bounded test filtrations, the subspace degree objective is supermodular on finite-degree families. -/
theorem bounded_objective_add_le_sup_add_inf (hx : x.degreeDefect ≠ ∞) (hy : y.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x + subspaceDegreeObjective N z y ≤ subspaceDegreeObjective N z (x ⊔ y) + subspaceDegreeObjective N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have q := half_pos (half_pos hε)
  obtain ⟨δ₁, h₁, H₁⟩ := exists_subspace_objective_upper_bound N z (x ⊔ y) q
  obtain ⟨δ₂, h₂, H₂⟩ := exists_subspace_objective_upper_bound N z (x ⊓ y) q
  have hδ : 0 < min δ₁ δ₂ / 2 := by positivity
  obtain ⟨f, ⟨𝔞, ha, n₁, d₁⟩, 𝔟, hb, n₂, d₂⟩ :=
    ((eventually_exists_gen_objective_approx N z hx q hδ).and (eventually_exists_gen_objective_approx N z hy q hδ)).exists
  have e := (valuation_dist_sup_inf_le_add x _ y _).trans (add_le_add n₁ n₂)
  rw [← CompletedSubspaceFamily.gen_sup_eq, ← CompletedSubspaceFamily.gen_inf_eq] at e
  linarith [level_objective_add_le_sup_add_inf Λ (N := N) hz f ha hb, normalized_level_objective_le_gen Λ N z f (ha.ofWeightedSteps hb),
    normalized_level_objective_le_gen Λ N z f (ha.meet_closed hb),
    H₁ _ (gen_degree_ne_top f _ _) ((le_of_add_le_of_nonneg_left e (valuation_distance_nonneg ..)).trans (by linarith [min_le_left δ₁ δ₂])),
    H₂ _ (gen_degree_ne_top f _ _) ((le_of_add_le_of_nonneg_right e (valuation_distance_nonneg ..)).trans (by linarith [min_le_right δ₁ δ₂]))]

open CompletedSubspaceFamily in
theorem bounded_subspace_objective_le_reduced {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (hx : x.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x ≤ subspaceDegreeObjective N (fun v ↦ d.actOnFiltration2 (z v)) (inducedRankedMorphism d x) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, H⟩ := exists_subspace_objective_upper_bound N (fun v ↦ d.actOnFiltration2 (z v)) (inducedRankedMorphism d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, n, hd⟩ := (eventually_exists_gen_objective_approx N z hx (half_pos hε) hδ).exists
  linarith [normalized_level_objective_le_reduced Λ (N := N) d hz f h, H _ (ne_top_of_le_ne_top (gen_degree_ne_top f 𝔟 h) (reduced_family_degree_le d _))
    ((valuation_distance_image_le (inducedRankedMorphism d).mono (val_reduced_family d) _ _).trans n), reduced_family_gen d f h ▸
    normalized_level_objective_le_gen Λ N (fun v ↦ d.actOnFiltration2 (z v)) f (𝔟.induced_family_rank_defect_and_fibers d h).1]
end Bounded

variable {N z} in
theorem tendsto_subspace_objective_truncate (x : CompletedSubspaceFamily Λ M) :
    Tendsto (fun A : ℝ≥0 ↦ subspaceDegreeObjective N (fun v ↦ (z v).truncateRange A) x) atTop (𝓝 (subspaceDegreeObjective N z x)) :=
  (tendsto_finsetSum _ fun v _ ↦ ((CompletedFiltrationPairings.continuous_local_pairing_test v x).tendsto (z v)).comp
      (ValuedFiltration.tendsto_truncate_range_atTop (z v))).sub_const _

/-- The subspace degree objective is supermodular on finite-degree families. -/
theorem subspace_objective_add_le_sup_add_inf (hx : x.degreeDefect ≠ ∞) (hy : y.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x + subspaceDegreeObjective N z y ≤ subspaceDegreeObjective N z (x ⊔ y) + subspaceDegreeObjective N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_subspace_objective_truncate x).add (tendsto_subspace_objective_truncate y))
    ((tendsto_subspace_objective_truncate _).add (tendsto_subspace_objective_truncate _))
    fun A ↦ bounded_objective_add_le_sup_add_inf N (fun v ↦ ValuedFiltration.bounded_support_truncate_range (z v) A) hx hy

/-- The subspace degree objective increases under simultaneous reduction of the family and the tests. -/
theorem subspace_objective_le_reduced {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (hx : x.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x ≤ subspaceDegreeObjective N (fun v ↦ d.actOnFiltration2 (z v)) (CompletedSubspaceFamily.inducedRankedMorphism d x) := by
  have clip A (y : M.F) : d.actOnFiltration2 (y.truncateRange A) = (d.actOnFiltration2 y).truncateRange A := ValuedFiltration.map_valuation_preserving_truncate _ _ _ A y
  refine le_of_tendsto_of_tendsto' (tendsto_subspace_objective_truncate x) ?_
    fun A ↦ bounded_subspace_objective_le_reduced N (fun v ↦ ValuedFiltration.bounded_support_truncate_range (z v) A) d hx
  simp only [clip]
  exact tendsto_subspace_objective_truncate _

end FiltrationDegreeObjectives
end PolynomialFiltrations
end Shukta
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
namespace FiltrationDegreeObjectives
open CompletedFamilyFiltration ValuedFiltration
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K} (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : CompletedFamilyFiltration Λ M}

/-- The filtration has finitely many distinct steps and every step has finite completed degree. -/
structure HasFiniteStepsOfFiniteDegree (ξ : CompletedFamilyFiltration Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).degreeDefect ≠ ∞

theorem HasFiniteStepsOfFiniteDegree.extended_degree_eq_integral_finite_steps (h : HasFiniteStepsOfFiniteDegree ξ) : ξ.extendedFiltrationDegree = ENNReal.ofReal (∫ a, (ξ.step a).degreeDefect.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_apply_step_of_finite_range h.fin (fun S ↦ S.degreeDefect.toReal)
    (by simp [completed_degree_bot]) (by simp [completed_degree_top])) (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a ↦ (ENNReal.ofReal_toReal (h.dg a)).symm

theorem HasFiniteStepsOfFiniteDegree.has_finite_degree (h : HasFiniteStepsOfFiniteDegree ξ) : ξ.HasFiniteFiltrationDegree :=
  h.extended_degree_eq_integral_finite_steps.trans_ne ENNReal.ofReal_ne_top

theorem HasFiniteStepsOfFiniteDegree.objective_eq_step_integral (h : HasFiniteStepsOfFiniteDegree ξ) : divisorDegree N z ξ = integratedFiltrationDegree (subspaceDegreeObjective N z) ξ := by
  unfold subspaceDegreeObjective
  simp [filtration_integral_sub h.fin, filtration_integral_finset_sum h.fin, filtration_integral_eq_integral_step h.fin, completed_local_pairing_bot, completed_degree_bot,
    completed_degree_top, divisorDegree, degreeDefect, h.extended_degree_eq_integral_finite_steps, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg), asymptoticJetPairing]

theorem finite_degree_steps_to_completed (c : FiniteGradedFamilyFiltration M) f : HasFiniteStepsOfFiniteDegree (c.toCompletedFiltration Λ f) :=
  ⟨(c.fin.dependent_image fun b hb ↦ CompletedSubspaceFamily.gen Λ f b (hb.choose_spec ▸ c.deg _)).subset fun _ ⟨a, e⟩ ↦ ⟨_, ⟨a, rfl⟩, e⟩,
    fun a ↦ gen_degree_ne_top f _ (c.deg a)⟩

theorem HasFiniteStepsOfFiniteDegree.box (h : HasFiniteStepsOfFiniteDegree ξ) (h' : HasFiniteStepsOfFiniteDegree η) :
    HasFiniteStepsOfFiniteDegree (ξ ⊞₂ η) ∧ divisorDegree N z ξ + divisorDegree N z η ≤ divisorDegree N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := degree_add_le_box_and_steps_mem (subspaceDegreeObjective N z)
    ⟨{x | x.degreeDefect ≠ ∞}, fun _ hx _ hy ↦ (degree_sup_inf_ne_top hx hy).1, fun _ hx _ hy ↦ (degree_sup_inf_ne_top hx hy).2⟩ (subspace_objective_bot N z)
    (fun _ ha _ ↦ subspace_objective_add_le_sup_add_inf N z ha) h.fin h'.fin h.dg h'.dg
  have hb : HasFiniteStepsOfFiniteDegree (ξ ⊞₂ η) := ⟨finite_range_box h.fin h'.fin, mem⟩
  exact ⟨hb, by rwa [h.objective_eq_step_integral, h'.objective_eq_step_integral, hb.objective_eq_step_integral]⟩

open CompletedSubspaceFamily in
theorem HasFiniteStepsOfFiniteDegree.inducedRankedMorphism {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h : HasFiniteStepsOfFiniteDegree ξ) :
    HasFiniteStepsOfFiniteDegree (ξ.inducedRankedMorphism d) ∧ divisorDegree N z ξ ≤ divisorDegree N (fun v ↦ d.actOnFiltration2 (z v)) (ξ.inducedRankedMorphism d) := by
  have hb : HasFiniteStepsOfFiniteDegree (ξ.inducedRankedMorphism d) := ⟨finite_step_range_map_steps _ _ _ h.fin,
    fun a ↦ ne_top_of_le_ne_top (h.dg a) (reduced_family_degree_le d _)⟩
  erw [h.objective_eq_step_integral, hb.objective_eq_step_integral, filtration_integral_map_steps]
  refine ⟨hb, filtration_integral_mono_of_top_eq h.fin ?_ ?_ ?_ fun a ↦ subspace_objective_le_reduced N z d (h.dg a)⟩ <;>
    simp [map_bot_of_val_preserving _ (val_reduced_family d), reduced_family_top, subspace_objective_bot, subspace_objective_top,
      RankedSubspaceSystem.RankPreservingSubspaceMorphism.morphism_filtration_first_moment]

theorem continuous_sum_local_pairings : Continuous fun ξ : CompletedFamilyFiltration Λ M ↦ ∑ v ∈ N, asymptoticJetPairing v (z v) ξ := by
  fun_prop

/-- Convergent lower bounds for the objectives pass to the limit filtration, which has finite degree. -/
theorem objective_ge_of_tendsto_lower_bounds {x : ℕ → CompletedFamilyFiltration Λ M} {low c} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).HasFiniteFiltrationDegree) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ divisorDegree N z (x n)) :
    ξ.HasFiniteFiltrationDegree ∧ c ≤ divisorDegree N z ξ := by
  have h := (((continuous_sum_local_pairings N z).tendsto ξ).comp hx).sub hc
  have lim := (extended_degree_le_liminf ξ x hx).trans ((liminf_le_liminf (.of_forall fun n ↦
    (ENNReal.ofReal_toReal (fin n)).symm.trans_le (ENNReal.ofReal_le_ofReal (le_sub_comm.1 (le n))))).trans_eq (ENNReal.tendsto_ofReal h).liminf_eq)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top lim, le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' h fun n ↦ ENNReal.toReal_nonneg.trans (le_sub_comm.1 (le n))) lim)⟩

/-- Sums the local pairings of the embedded finite filtration and subtracts its normalized degree. -/
def finiteLevelFiltrationObjective Λ N (z : OnePoint K → M.F) f (c : FiniteGradedFamilyFiltration M) :=
  ∑ v ∈ N, asymptoticJetPairing v (z v) (c.toCompletedFiltration Λ f) - c.degreeDefect / Λ.Q f

theorem finite_level_objective_le_completed f (c : FiniteGradedFamilyFiltration M) : finiteLevelFiltrationObjective Λ N z f c ≤ divisorDegree N z (c.toCompletedFiltration Λ f) :=
  sub_le_sub_left (FiniteGradedFamilyFiltration.degree_to_completed_filtration_le c f).2 _

/-- A finite-degree filtration admits a convergent sequence of level approximants whose objective values admit lower bounds converging to its objective. -/
theorem exists_objective_approx_sequence (h : ξ.HasFiniteFiltrationDegree) : ∃ (f : ℕ → ℕ) (c : ℕ → FiniteGradedFamilyFiltration M) (low : ℕ → ℝ),
    Tendsto (fun n ↦ (c n).toCompletedFiltration Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (divisorDegree N z ξ)) ∧
      ∀ n, low n ≤ finiteLevelFiltrationObjective Λ N z (f n) (c n) := by
  choose f _ c hc using fun n ↦ exists_high_level_degree_approx ξ h (Nat.one_div_pos_of_nat (n := n)) 0
  have hξ := tendsto_of_tendsto_of_dist tendsto_const_nhds (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hc n).1) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := ((((continuous_sum_local_pairings N z).tendsto ξ).comp hξ).sub_const ξ.degreeDefect).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  refine ⟨f, c, _, hξ, hl, fun n ↦ ?_⟩
  dsimp [finiteLevelFiltrationObjective]
  linarith [(hc n).2]

/-- The convolution of two finite-degree filtrations has finite degree and its objective is at least the sum of their objectives. -/
theorem objective_add_le_box (h : ξ.HasFiniteFiltrationDegree) (h' : η.HasFiniteFiltrationDegree) : HasFiniteFiltrationDegree (ξ ⊞₂ η) ∧ divisorDegree N z ξ + divisorDegree N z η ≤ divisorDegree N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := exists_objective_approx_sequence N z h
  obtain ⟨f', c', low', hc', hl', hle'⟩ := exists_objective_approx_sequence N z h'
  have key := fun n ↦ (finite_degree_steps_to_completed (Λ := Λ) (c n) (f n)).box N z (finite_degree_steps_to_completed (c' n) (f' n))
  exact objective_ge_of_tendsto_lower_bounds N z ((continuous_cone_box.tendsto (ξ, η)).comp (hc.prodMk_nhds hc')) (fun n ↦ (key n).1.has_finite_degree) (hl.add hl')
    fun n ↦ (add_le_add ((hle n).trans (finite_level_objective_le_completed N z _ _)) ((hle' n).trans (finite_level_objective_le_completed N z _ _))).trans (key n).2

end FiltrationDegreeObjectives
namespace FiltrationDegreeObjectives
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : DivisorFiltrationData M k) (Λ : IsAdmissibleReindexing K)
variable {nd : Fin k → OnePoint K}

theorem exists_smul_first_row_of_point_root {v : Fin k} {s} (h : D.windowLogLinearForm v (toRealCoordinates s) = 0) : ∃ c : K, D.g v 0 = c • projectiveChartMatrix s 0 :=
  by
  cases s <;> simp [DivisorFiltrationData.windowLogLinearForm, toRealCoordinates] at h
  · exact ⟨D.g v 0 1, by ext i; fin_cases i <;> simp [projectiveChartMatrix, h]⟩
  · exact ⟨D.g v 0 0, by ext i; fin_cases i <;> simp [projectiveChartMatrix]; linear_combination h⟩

theorem node_injective_of_factor_zero (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0) : Function.Injective nd := fun v w hvw ↦
  D.pairwise_distinct_directions.eq <| not_not.2 <| by
  obtain ⟨c, hc⟩ := exists_smul_first_row_of_point_root D (hg v)
  obtain ⟨c', hc'⟩ := exists_smul_first_row_of_point_root D (hg w)
  simp [hc, hc', hvw]; ring

def scaledDivisorData (inj : Function.Injective nd) f :=
  configOfDistinctPoints ((injective_inverse_point_twist Λ f).comp inj) (fun v ↦ Λ.Q f • D.z v) (fun v ↦ Λ.q ^ f * D.R v)
    fun v ↦ (D.int v).smul (Λ.q ^ f)

end FiltrationDegreeObjectives
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace CompletedFamilyFiltration
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : CompletedFamilyFiltration Λ M}
open ENNReal in
theorem extended_degree_box_le_add (ξ η : CompletedFamilyFiltration Λ M) : extendedFiltrationDegree (ξ ⊞₂ η) ≤ ξ.extendedFiltrationDegree + η.extendedFiltrationDegree := by
  by_cases h : ξ.extendedFiltrationDegree = ⊤; · simp [h]
  by_cases h' : η.extendedFiltrationDegree = ⊤; · simp [h']
  obtain ⟨hf, hle⟩ := FiltrationDegreeObjectives.objective_add_le_box ∅ 0 h h'
  rw [← toReal_le_toReal hf (add_ne_top.2 ⟨h, h'⟩), toReal_add h h']
  simp [divisorDegree, degreeDefect] at hle; linarith
theorem HasFiniteFiltrationDegree.box (h : ξ.HasFiniteFiltrationDegree) (h' : η.HasFiniteFiltrationDegree) : HasFiniteFiltrationDegree (ξ ⊞₂ η) :=
  (FiltrationDegreeObjectives.objective_add_le_box ∅ 0 h h').1
theorem HasFiniteFiltrationDegree.smul (h : ξ.HasFiniteFiltrationDegree) (a : ℝ≥0) : HasFiniteFiltrationDegree (a • ξ) :=
  (extended_filtration_degree_smul ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
theorem objective_add_le_box (h : ξ.HasFiniteFiltrationDegree) (h' : η.HasFiniteFiltrationDegree) : divisorDegree N z ξ + divisorDegree N z η ≤ divisorDegree N z (ξ ⊞₂ η) :=
  (FiltrationDegreeObjectives.objective_add_le_box N z h h').2
theorem filtration_objective_smul (a : ℝ≥0) (ξ : CompletedFamilyFiltration Λ M) : divisorDegree N z (a • ξ) = a * divisorDegree N z ξ := by
  simp [divisorDegree, degreeDefect, completed_filtration_pairing_smul, extended_filtration_degree_smul, Finset.mul_sum, mul_sub]
theorem filtration_objective_const y : divisorDegree N z (constantLift Λ y) = ∑ v ∈ N, conePairing (z v) y := by
  simp [divisorDegree, degreeDefect, pairing_const_family_eq_inner, extended_degree_const_filtration]
open FiltrationDegreeObjectives in
theorem filtration_objective_le_reduced {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h : ξ.HasFiniteFiltrationDegree) :
    (ξ.inducedRankedMorphism d).HasFiniteFiltrationDegree ∧ divisorDegree N z ξ ≤ divisorDegree N (fun v ↦ d.actOnFiltration2 (z v)) (ξ.inducedRankedMorphism d) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := exists_objective_approx_sequence N z h
  have key := fun n ↦ (finite_degree_steps_to_completed (Λ := Λ) (c n) (f n)).inducedRankedMorphism N z d
  exact objective_ge_of_tendsto_lower_bounds N _ (((ValuedFiltration.lipschitzWith_map_valuation_preserving _ _ _).continuous.tendsto ξ).comp hc)
    (fun n ↦ (key n).1.has_finite_degree) hl fun n ↦ (hle n).trans ((finite_level_objective_le_completed N z _ _).trans (key n).2)
structure IsDegreeRealizingFiltration (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : CompletedFamilyFiltration Λ M) : Prop where
  fin : h.HasFiniteFiltrationDegree
  le : ∀ ξ : CompletedFamilyFiltration Λ M, ξ.HasFiniteFiltrationDegree → divisorDegree N z ξ ≤ conePairing ξ h
  eq : divisorDegree N z h = radialNorm h ^ 2
variable {N z} {h h' : CompletedFamilyFiltration Λ M}
/-- For a supporting filtration, the quadratic objective is bounded by the squared support norm minus the squared distance to the support. -/
theorem IsDegreeRealizingFiltration.two_objective_sub_norm_sq_le (H : IsDegreeRealizingFiltration N z h) (hξ : ξ.HasFiniteFiltrationDegree) : 2 * divisorDegree N z ξ - radialNorm ξ ^ 2 ≤ radialNorm h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, dist_sq_eq_norm_sq_sub_pairing ξ h]
theorem IsDegreeRealizingFiltration.saturated_eq_of_le_of_rank_le (H : IsDegreeRealizingFiltration N z h) (hξ : ξ.HasFiniteFiltrationDegree) (h₁ : radialNorm h ^ 2 ≤ 2 * divisorDegree N z ξ - radialNorm ξ ^ 2) : ξ = h :=
  dist_le_zero.1 (by nlinarith [H.two_objective_sub_norm_sq_le hξ])
open Finset in
/-- The mixed objective difference is bounded by the sum of the test distances times the distance between the two filtrations. -/
private theorem objective_mixed_sub_le N z z' (ξ η : CompletedFamilyFiltration Λ M) :
    (divisorDegree N z ξ - divisorDegree N z' ξ) - (divisorDegree N z η - divisorDegree N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := sum_le_sum fun v (_ : v ∈ N) ↦ slope_pairing_mixed_sub_le_dist ξ η v (z v) (z' v)
  simp only [divisorDegree, sum_mul, sum_sub_distrib] at *; linarith
theorem IsDegreeRealizingFiltration.dist_le_of_near_minimizers {z' : OnePoint K → M.F} (H : IsDegreeRealizingFiltration N z h) (H' : IsDegreeRealizingFiltration N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  nlinarith [dist_comm h' h ▸ H.two_objective_sub_norm_sq_le H'.fin, H'.two_objective_sub_norm_sq_le H.fin, objective_mixed_sub_le N z z' h h', H.eq, H'.eq,
    Finset.sum_nonneg fun v (_ : v ∈ N) ↦ dist_nonneg (x := z v) (y := z' v)]
/-- Changing the tests yields a nonnegative first-order error bounded by twice the square of the sum of the test distances. -/
theorem IsDegreeRealizingFiltration.objective_support_variation_bound {z' : OnePoint K → M.F} (H : IsDegreeRealizingFiltration N z h) (H' : IsDegreeRealizingFiltration N z' h') :
    0 ≤ radialNorm h' ^ 2 - radialNorm h ^ 2 - 2 * (divisorDegree N z' h - divisorDegree N z h) ∧
      radialNorm h' ^ 2 - radialNorm h ^ 2 - 2 * (divisorDegree N z' h - divisorDegree N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  constructor <;> linarith [dist_comm h' h ▸ H.two_objective_sub_norm_sq_le H'.fin, H'.two_objective_sub_norm_sq_le H.fin, H.eq, H'.eq, objective_mixed_sub_le N z z' h h', sq_nonneg (2 * (∑ v ∈ N, dist (z v) (z' v)) - dist h h'), sq_nonneg (dist h h')]
end CompletedFamilyFiltration
open FiltrationDegreeObjectives IsAdmissibleReindexing in
theorem DivisorFiltrationData.is_filtration_degree_support {k} (D : DivisorFiltrationData M k) Λ N (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : CompletedFamilyFiltration.IsDegreeRealizingFiltration N z (D.divisorFiltration.toCompletedFiltration Λ 0) := by
  have inj := node_injective_of_factor_zero D hg
  have hs (f) : (scaledDivisorData D Λ inj f).divisorFiltration.toCompletedFiltration Λ f = Λ.Q f • D.divisorFiltration.toCompletedFiltration Λ 0 :=
    CompletedFamilyFiltration.completed_filtration_ext_eval _ _ fun s ↦ by
    simp only [FiniteGradedFamilyFiltration.eval_to_completed_filtration, CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero, inverse_iterate_zero]
    induction f generalizing s with
    | zero =>
      simpa [level_scale_zero] using (generated_fiber_shift_of_embedding (scaledDivisorData D Λ inj 0) D (.refl _) 0
        (fun v ↦ by simpa [scaledDivisorData, configOfDistinctPoints] using exists_smul_first_row_of_point_root D (hg v))
        (by simp [scaledDivisorData, configOfDistinctPoints, level_scale_zero]) (by simp) (toRealCoordinates s) 1 one_ne_zero).symm
    | succ f ih =>
      rw [generated_fiber_frobenius_eq Λ (scaledDivisorData D Λ inj f) (scaledDivisorData D Λ inj (f + 1))
        (by simp [scaledDivisorData, configOfDistinctPoints, ← up_one_inverse_iterate_succ Λ f]; intro v; cases nd v <;> simp [up, inverseIterate, projectiveChartMatrix])
        (by simp [scaledDivisorData, configOfDistinctPoints, CompletedFamilyPairings.level_scale_succ, mul_smul]) _ (projective_coordinates_ne_zero _),
        ← projective_coordinates_up_one, up_one_inverse_iterate_succ, ih, CompletedFamilyPairings.level_scale_succ, mul_smul]
  have hl (f c) : finiteLevelFiltrationObjective Λ N z f c = (scaledDivisorData D Λ inj f).divisorDegree c / Λ.Q f := by
    rw [finiteLevelFiltrationObjective, DivisorFiltrationData.divisorDegree, EnumeratesProjectivePoints.sum_eq_sum_enumeration ⟨inj, hN⟩, sub_div, Finset.sum_div]
    congr 2 with v
    rw [FiniteGradedFamilyFiltration.pairing_to_completed_filtration, ← hz]
    congr 1
    exact FiniteGradedFamilyFiltration.slope_pairing_eq_at_cutoff (projective_matrix_det_ne_zero _) c ((D.int v).smul _)
  refine ⟨?fin, ?le, le_antisymm ((?le _ ?fin).trans_eq (cone_pairing_self _)) ?_⟩
  · exact (D.divisorFiltration.degree_to_completed_filtration_le 0).1
  · intro ξ h
    obtain ⟨f, c, low, hc, hlow, hle⟩ := exists_objective_approx_sequence N z h
    refine le_of_tendsto_of_tendsto' hlow ((continuous_cone_pairing.tendsto _).comp (hc.prodMk_nhds tendsto_const_nhds)) fun n ↦ (hle n).trans ?_
    have := DivisorFiltrationData.generated_integral_le_generic_pairing (scaledDivisorData D Λ inj (f n)) (c n)
    rwa [← FiniteGradedFamilyFiltration.inner_to_completed_filtration _ _ (f n) (Λ := Λ), hs, cone_pairing_smul_right,
      ← div_le_iff₀' (CompletedFamilyPairings.level_scale_pos Λ _), ← hl] at this
  · simpa [hl, DivisorFiltrationData.generated_integral_self_eq_pairing, ← FiniteGradedFamilyFiltration.inner_to_completed_filtration _ _ 0 (Λ := Λ), hs,
      level_scale_zero, cone_pairing_self] using finite_level_objective_le_completed N z 0 (scaledDivisorData D Λ inj 0).divisorFiltration (Λ := Λ)
end PolynomialFiltrations
namespace PolynomialFiltrations
namespace ProjectiveSupportLimits
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

theorem tendsto_normalized_cone_jet_pairing {α} {l : Filter α} s {z : α → M.F} {y : M.F} {ξ : α → CompletedFamilyFiltration Λ M}
    {η : CompletedFamilyFiltration Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i ↦ CompletedFamilyFiltration.asymptoticJetPairing s (z i) (ξ i)) l (𝓝 (CompletedFamilyFiltration.asymptoticJetPairing s y η)) :=
  (((CompletedFiltrationPairings.continuous_local_pairing s y).tendsto η).comp hξ).congr_dist (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun i ↦ abs_sub_le_iff.2 ⟨dist_comm y (z i) ▸ CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (ξ i) s y (z i),
      CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (ξ i) s (z i) y⟩)
    (zero_mul (radialNorm η) ▸ (tendsto_iff_dist_tendsto_zero.1 hz).mul (hξ.dist tendsto_const_nhds)))

theorem ultralimit_extensionality {α X} [MetricSpace X] [MetricCone X] {l : Filter α} {x y : α → X} {a b}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i ↦ conePairing (x i) (y i)) l (𝓝 (conePairing a b)) :=
  by
  unfold conePairing radialNorm
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → CompletedFamilyFiltration Λ M}

/-- Supports for pointwise convergent test families form a Cauchy sequence. -/
theorem cauchySeq_objective_supports (H : ∀ n, CompletedFamilyFiltration.IsDegreeRealizingFiltration N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ (H p.1).dist_le_of_near_minimizers (H p.2)) ?_)
  simpa [← prod_atTop_atTop_eq] using tendsto_finsetSum N fun v hv ↦ ((hz v hv).comp tendsto_fst).dist ((hz v hv).comp tendsto_snd)

open CompletedFamilyFiltration ENNReal in
/-- The limit of converging objective supports supports the objective for the limiting test family. -/
theorem is_objective_support_of_tendsto (H : ∀ n, IsDegreeRealizingFiltration N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : CompletedFamilyFiltration Λ M} (hg : Tendsto h atTop (𝓝 g)) : IsDegreeRealizingFiltration N y g := by
  have hle := fun ξ hξ ↦
    le_of_tendsto_of_tendsto'
      ((tendsto_finsetSum N fun v hv ↦ tendsto_normalized_cone_jet_pairing v (hz v hv) tendsto_const_nhds).sub_const ξ.degreeDefect)
      (ultralimit_extensionality tendsto_const_nhds hg) fun n ↦ (H n).le ξ hξ
  have hD := ((tendsto_finsetSum N fun v hv ↦ tendsto_normalized_cone_jet_pairing v (hz v hv) hg).sub ((hg.dist tendsto_const_nhds).pow 2)).congr
      fun n ↦ sub_eq_of_eq_add (eq_add_of_sub_eq' (H n).eq)
  have e := (extended_degree_le_liminf g h hg).trans_eq ((tendsto_ofReal hD).congr fun n ↦ ofReal_toReal (H n).fin).liminf_eq
  have fin := ne_top_of_le_ne_top ofReal_ne_top e
  exact ⟨fin, hle, le_antisymm ((hle g fin).trans_eq (cone_pairing_self g)) (le_sub_comm.2 (toReal_le_of_le_ofReal (ge_of_tendsto' hD fun n ↦ toReal_nonneg) e))⟩

omit [Infinite K] in
theorem injective_inverse_point_twist f : Function.Injective (Λ.inverseIterate f) := FiltrationDegreeObjectives.injective_inverse_point_twist Λ f

theorem eval_iterate_forward_twist f (ξ : CompletedFamilyFiltration Λ M) s : (CompletedFamilyFiltration.frobeniusAction^[f] ξ).evaluationFiber s = ξ.evaluationFiber (Λ.up f s) :=
  by
  induction f generalizing s with
  | zero => cases s <;> rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply', CompletedFamilyFiltration.eval_forward_twist_filtration, ih]
    cases s <;> rfl

open CompletedFamilyFiltration in
theorem iterate_twist_filtration_invariants f (ξ η : CompletedFamilyFiltration Λ M) :
    conePairing (CompletedFamilyFiltration.frobeniusAction^[f] ξ) (CompletedFamilyFiltration.frobeniusAction^[f] η) = conePairing ξ η ∧ (CompletedFamilyFiltration.frobeniusAction^[f] ξ).extendedFiltrationDegree = Λ.Q f * ξ.extendedFiltrationDegree ∧
      ∀ s x, asymptoticJetPairing (Λ.inverseIterate f s) (Λ.Q f • x) (CompletedFamilyFiltration.frobeniusAction^[f] ξ) = Λ.Q f * asymptoticJetPairing s x ξ := by
  induction f with
  | zero => simp [IsAdmissibleReindexing.Q]
  | succ f ih =>
    obtain ⟨a, d, c⟩ := ih
    simp only [Function.iterate_succ_apply', (forward_twist_filtration_invariants _ η default 0).2.1, d, CompletedFamilyPairings.level_scale_succ, mul_smul]
    refine ⟨(forward_twist_filtration_invariants _ _ default 0).1.trans a, by push_cast; ring, fun s x ↦ ?_⟩
    rw [(forward_twist_filtration_invariants _ η _ _).2.2, Λ.up_one_inverse_iterate_succ, c]
    push_cast
    ring

variable [DecidableEq (OnePoint K)]

open CompletedFamilyFiltration in
theorem filtration_objective_insert {s} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : CompletedFamilyFiltration Λ M) :
    divisorDegree (insert s N) y' ξ = asymptoticJetPairing s (y' s) ξ + divisorDegree N y ξ := by
  simp +contextual only [divisorDegree, Finset.sum_insert hs, add_sub_assoc, e]

open CompletedFamilyFiltration in
/-- Transporting the points and test data along the iterated twist scales the objective by the corresponding level scale. -/
theorem objective_inverse_twist_image f N y (ξ : CompletedFamilyFiltration Λ M) :
    divisorDegree (N.image (Λ.inverseIterate f)) (fun v ↦ Λ.Q f • y (Λ.up f v)) (CompletedFamilyFiltration.frobeniusAction^[f] ξ) = Λ.Q f * divisorDegree N y ξ := by
  obtain ⟨-, d, c⟩ := iterate_twist_filtration_invariants f ξ ξ
  simp [divisorDegree, degreeDefect, Finset.sum_image (injective_inverse_point_twist f).injOn, Λ.up_apply_inverse_iterate, c, d, ← Finset.mul_sum, mul_sub]

/-- An objective support for the transported point set and scaled tests gives an objective support for the original data after undoing the twist. -/
theorem objective_support_of_iterate_twist (f : ℕ) {g : CompletedFamilyFiltration Λ M}
    (H : CompletedFamilyFiltration.IsDegreeRealizingFiltration (N.image (Λ.inverseIterate f)) (fun v ↦ Λ.Q f • y (Λ.up f v)) (Λ.Q f • CompletedFamilyFiltration.frobeniusAction^[f] g)) :
    CompletedFamilyFiltration.IsDegreeRealizingFiltration N y g := by
  refine ⟨fun htop ↦ H.fin ?_, fun ξ hξ ↦ ?_, ?_⟩
  · simp [CompletedFamilyFiltration.extended_filtration_degree_smul, (iterate_twist_filtration_invariants f g g).2.1, htop, (Λ.frobenius_Q_pos f).ne']
  · exact le_of_mul_le_mul_left (by simpa only [objective_inverse_twist_image, cone_pairing_smul_right, (iterate_twist_filtration_invariants f ξ g).1] using H.le _ ((iterate_twist_filtration_invariants f ξ ξ).2.1.trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top hξ))) (CompletedFamilyPairings.level_scale_pos Λ f)
  · have h1 := H.eq
    rw [CompletedFamilyFiltration.filtration_objective_smul, objective_inverse_twist_image, radial_norm_smul, mul_pow, ← cone_pairing_self,
      (iterate_twist_filtration_invariants f g g).1, cone_pairing_self] at h1
    exact mul_left_cancel₀ (pow_ne_zero 2 (CompletedFamilyPairings.level_scale_pos Λ f).ne') (by linear_combination h1)

end ProjectiveSupportLimits
end PolynomialFiltrations
namespace PolynomialFiltrations.CompletedCellSpecialization
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem det_fin_two_ne_zero (s : OnePoint K) : (projectiveChartMatrix s).det ≠ 0 := FiltrationDegreeObjectives.projective_matrix_det_ne_zero s

theorem cell_smul_forward (c : IntegralOppositePair M) n : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem cell_smul_opposite (c : IntegralOppositePair M) n : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

open ValuedFiltration in
theorem smul_shift_eq_shift_smul {n : ℕ} (hn : n ≠ 0) (x : M.F) a :
    (n : ℝ≥0) • x.translateLevels a = ((n : ℝ≥0) • x).translateLevels (n * a) := by
  ext
  simp [smul_filtration_step, hn, sub_div]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) {c c' : IntegralOppositePair M}
include hg

theorem specialization_eq_of_cell_filtrations (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.gradedJetEvaluation g c' = 𝔟.gradedJetEvaluation g c :=
  SaturatedGradedFamily.cell_specialization_congr hg 𝔟 c hg (one_smul _ _).symm c' 0 (by simpa) (by simpa)

open Matrix Fin in
omit hg in
theorem cell_specialization_gl_equivariant [DecidableEq K] γ s c :
    (𝔟.changeProjectiveCoordinates γ).gradedJetEvaluation (projectiveChartMatrix s) c = 𝔟.gradedJetEvaluation (projectiveChartMatrix (γ • s)) c := by
  obtain ⟨c', -, e⟩ := exists_nonzero_smul_projective_action γ s
  simp [Prod.ext_iff] at e
  rw [← SaturatedGradedFamily.cell_specialization_gl_equivariant (det_fin_two_ne_zero _) 𝔟 c γ, eq_comm]
  exact SaturatedGradedFamily.cell_specialization_congr (det_fin_two_ne_zero s) _ c (by simpa [projective_chart_det_eq_one] using γ.det_ne_zero) (CompletedFamilyMaps.exists_smul_first_row_of_annihilates (by simp [mul_apply]; linear_combination projectiveChartMatrix (γ • s) 0 0 * e.1 + projectiveChartMatrix (γ • s) 0 1 * e.2 + c' * (chart_row_eval_eq_zero_iff (γ • s) _).2 rfl)).choose_spec c 0 (by simp) (by simp)


end PolynomialFiltrations.CompletedCellSpecialization

namespace ContinuousValuedLattice
variable {L L' : Type*} [Lattice L] [ContinuousValuedLattice L] [Lattice L'] [ContinuousValuedLattice L']

theorem rel_le_rel_add_dist_add_dist (a b a' b' : L) : rel a b ≤ rel a' b' + valuationDistance a a' + valuationDistance b b' := by
  linarith [rel_triangle_bound a a' b, rel_triangle_bound a' b' b, valuation_distance_eq_rel_add_rel a a', rel_nonneg a' a, valuation_distance_eq_rel_add_rel b b', rel_nonneg b b']

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ valuationClosure {b | ∃ b', P b b'})
include short

theorem dist_le_of_rel_contracts {a b : L} {a' b'} (ha : P a a') (hb : P b b') : valuationDistance a' b' ≤ valuationDistance a b := by
  linarith [valuation_distance_eq_rel_add_rel a b, valuation_distance_eq_rel_add_rel a' b', short ha hb, short hb ha]

include dense

/-- A dense relation preserving valuation and contracting directed distance extends to a valuation preserving order map. -/
theorem exists_rank_preserving_order_extension (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have : ∀ a, ∃ c, val c = val a ∧ ∀ x x', P x x' → valuationDistance c x' ≤ valuationDistance a x := fun a ↦ by
    choose b hP hb using fun n : ℕ ↦ dense a (1 / (n + 1)) (by positivity)
    choose b' hP using hP
    have hW := squeeze_zero (fun n ↦ valuation_distance_nonneg _ _) (fun n ↦ (hb n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨c, hc⟩ := exists_limit_of_valuation_cauchy b' fun ε hε ↦ (eventually_atTop.1 (hW.eventually (gt_mem_nhds (half_pos hε)))).imp fun k hk m hm n hn ↦ by
      linarith [dist_le_of_rel_contracts short (hP m) (hP n), valuation_distance_triangle (b m) a (b n), valuation_distance_comm (b m) a, hk m hm, hk n hn]
    refine ⟨c, tendsto_nhds_unique (PolynomialFiltrations.CompletedFamilyPairings.tendsto_val_of_tendsto (by simpa only [valuation_distance_comm] using hc)) ((PolynomialFiltrations.CompletedFamilyPairings.tendsto_val_of_tendsto hW).congr fun n ↦ (val_eq (hP n)).symm), fun x x' hx ↦ ge_of_tendsto' (by simpa using (hc.add hW).add_const (valuationDistance a x)) fun n ↦ ?_⟩
    linarith [valuation_distance_triangle c (b' n) x', valuation_distance_comm c (b' n), dist_le_of_rel_contracts short (hP n) hx,
      valuation_distance_triangle (b n) a x, valuation_distance_comm (b n) a]
  choose g hv hg using this
  have hmono : Monotone g := fun a b h ↦ le_of_rel_nonpos <| le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨x, ⟨x', hx⟩, h1⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, h3⟩ := dense b (ε / 4) (by positivity)
    linarith [rel_le_rel_add_dist_add_dist (g a) (g b) x' y', short hx hy, rel_le_rel_add_dist_add_dist x y a b, valuation_distance_comm x a,
      valuation_distance_comm y b, hg a x x' hx, hg b y y' hy, rel_eq_zero_of_le h]
  exact ⟨⟨g, hmono⟩, fun a a' ha ↦
    eq_of_valuation_distance_eq_zero (le_antisymm ((hg a a a' ha).trans_eq (valuation_distance_self a)) (valuation_distance_nonneg _ _)), hv⟩
end Extend

end ContinuousValuedLattice

end Shukta
end
end
end
@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Shukta
namespace AbcNodePairings
open PolynomialFiltrations SubspaceSystem.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

private theorem coeff_linear_pow (a b : A) n k :
    ((C a * X + C b) ^ n).coeff k = b ^ (n - k) * (n.choose k * a ^ k) := by
  have h := @comp_C_mul_X_coeff A _ ((X + C b) ^ n) a k
  rwa [pow_comp, add_comp, X_comp, C_comp, coeff_X_add_C_pow, mul_assoc] at h

/-- Truncates the rows of the binary basis change matrix for the upper triangular matrix with diagonal entries one and the given scale. -/
def truncatedTriangularBasisMatrix (a c : A) q e := trunc A q e * homogeneousSubstitutionMatrix !![1, a; 0, c] e

theorem trunc_mul_apply_of_le {q} h {ι : Type} (t : Matrix (Fin e) ι A) j i :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  simp [trunc, Matrix.mul_apply, -Fin.val_castLE, ← Fin.val_castLE h j, Fin.val_inj, eq_comm]

theorem truncated_triangular_basis_apply {q : ℕ} (h : q ≤ e) (a c : A) j i :
    truncatedTriangularBasisMatrix a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  simp [truncatedTriangularBasisMatrix, trunc_mul_apply_of_le h, homogeneousSubstitutionMatrix,
    rowLinearPolynomial, ← C_pow, -map_pow, coeff_X_add_C_pow]

theorem cast_int_truncated_triangular_basis {q : ℕ} (h : q ≤ e) (a c : ℕ) :
    castIntMatrix ℚ (truncatedTriangularBasisMatrix (a : ℤ) c q e) = truncatedTriangularBasisMatrix (a : ℚ) c q e := by
  ext j i
  simp [castIntMatrix, truncated_triangular_basis_apply h]

/-- The appropriate power of the transformed node coordinate divides each entry of the truncated basis product. -/
theorem node_linear_eval_pow_dvd_basis_entry {q : ℕ} (h : q ≤ e) a c j i :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (truncatedTriangularBasisMatrix a c q e * homogeneousSubstitutionMatrix g e) j i := by
  have hg : (g * !![1, a; 0, c]) 0 1 = g 0 0 * a + g 0 1 * c := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [truncatedTriangularBasisMatrix, Matrix.mul_assoc, ← homogeneous_substitution_matrix_mul, trunc_mul_apply_of_le h, ← hg]
  unfold homogeneousSubstitutionMatrix rowLinearPolynomial
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx ↦ ?_
  have : x.1 + x.2 = j.1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [coeff_linear_pow, mul_assoc]
  exact (pow_dvd_pow _ (by omega)).mul_right _

end Ring

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_map_const_product_le {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (coordinateProduct U).map t ≤ coordinateProduct V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff V _).2 fun k ↦ ?_
  simp only [generated_subspace_action_apply, ← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hki : t k i = 0
  · simp [hki, ← Pi.zero_def]
  · exact Submodule.smul_mem _ _ (h k i hki ((mem_coordinate_product_iff U x).1 hx i))

/-- Forms the product of filtration steps at the descending coefficient levels for a specified radius and jet order. -/
def jetCoefficientProduct (z : M.F) (R e : ℕ) := coordinateProduct fun j : Fin e ↦ z.step (R - j)
def chartTransformedFamily (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) :=
  (jetCoefficientProduct z R e).map (homogeneousSubstitutionMatrix g e)

variable {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem adapted_jet_one_eq_coefficient_product : chartTransformedFamily 1 z R e = jetCoefficientProduct z R e := by
  simp [chartTransformedFamily, homogeneous_substitution_matrix_one]

private theorem jet_steps_monotone : Monotone (fun j : ℕ ↦ z.step (R - j)) :=
  fun _ _ h ↦ z.anti (by gcongr)

open GeneratedPolynomialSpaces (row_basis_product_eq_of_row_smul)

open Matrix in
/-- A bounded adapted jet space is the pullback of the finite step space under the triangular basis truncation. -/
theorem node_jet_eq_triangular_comap {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a])
    (hz : IsBoundedIntegralFiltration z R) (he : 2 * R ≤ e) :
    chartTransformedFamily g z R e = (integralStepWindow z R).pullbackTensorValuation (truncatedTriangularBasisMatrix a c (2 * R) e) := by
  let γ := !![1, a; 0, c]
  have hd : γ.det ≠ 0 := by simpa [γ, det_fin_two_of] using hc
  have hr : (g * γ) 0 = c • (1 : Matrix (Fin 2) (Fin 2) K) 0 := by
    ext i
    fin_cases i <;> simp [γ, mul_apply, Fin.sum_univ_two, h, mul_comm]
  rw [← GradedMatrixCalculus.pullback_map_eq_of_det_ne (homogeneous_substitution_det_ne_zero hd e)
    (chartTransformedFamily g z R e), truncatedTriangularBasisMatrix, ← subspace_pullback_pullback_eq_mul]
  congr 1
  rw [chartTransformedFamily, subspace_map_map_eq_mul, ← homogeneous_substitution_matrix_mul]
  exact (row_basis_product_eq_of_row_smul (by simp) (by simpa [det_mul] using mul_ne_zero hg hd) hr jet_steps_monotone e).trans
    (adapted_jet_one_eq_coefficient_product.trans
      (PolynomialFamilyGeneration.coordinate_family_eq_comap_trunc jet_steps_monotone
        (by simpa [two_mul, sub_add_eq_sub_sub] using hz.2.1) e))

variable {k} {D D' : DivisorFiltrationData M k}

theorem sections_eq_of_node_rows_eq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.divisorConstrainedLevel e = D.divisorConstrainedLevel e := by
  simp only [DivisorFiltrationData.divisorConstrainedLevel, hz, hR]
  exact iInf_congr fun v ↦ row_basis_product_eq_of_row_smul (D.det v) (D'.det v)
    (c := 1) (by simpa using hg v) jet_steps_monotone e

open DivisorFiltrationData in
/-- Matching first node rows, filtrations, and radii preserve the off-node condition and the associated fiber filtration. -/
theorem fiber_eq_of_node_rows_eq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R)
    {p} (hp : D.IsOffDivisor p) : D'.IsOffDivisor p ∧ D'.evaluationFiber p = D.evaluationFiber p := by
  have hoff : D'.IsOffDivisor p :=
    ⟨hp.1, fun v ↦ by simpa only [windowLogLinearForm, hg] using hp.2 v⟩
  refine ⟨hoff, ValuedFiltration.ext (funext fun a ↦ ?_)⟩
  rw [D'.divisor_evaluation_filtration_step hoff, D.divisor_evaluation_filtration_step hp,
    show D'.signedRelRank a = D.signedRelRank a by simp only [signedRelRank, totalWindowRadius, hR],
    sections_eq_of_node_rows_eq hg hz hR]

open Fin in
/-- Adding the last node imposes its jet constraint by intersection with the section space of the preceding nodes. -/
theorem sections_succ_eq_inf_last (D : DivisorFiltrationData M (k + 1)) (D₀ : DivisorFiltrationData M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) e :
    D.divisorConstrainedLevel e = D₀.divisorConstrainedLevel e ⊓ chartTransformedFamily (D.g (last k)) (D.z (last k)) (D.R (last k)) e := by
  unfold DivisorFiltrationData.divisorConstrainedLevel
  rw [← finSuccEquivLast.symm.iInf_comp, iInf_option, inf_comm]
  simp only [finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, hz, hR]
  congr 1
  exact iInf_congr fun v ↦ (row_basis_product_eq_of_row_smul (D.det _) (D₀.det v)
    (c := 1) (by simpa using hg v) jet_steps_monotone e).symm

/-- Once the jet length reaches twice the total radius, section rank is the sum of node contributions plus the free tail rank. -/
theorem rank_sections_of_total_radius_le (D : DivisorFiltrationData M k) (he : 2 * D.totalWindowRadius ≤ e) :
    RankedSubspaceSystem.subspaceRank (D.divisorConstrainedLevel e) = (e - 2 * D.totalWindowRadius) * M.totalValuation + ∑ v, ((D.z v).slopeMoment + D.R v * M.totalValuation) := by
  have h := D.rank_divisor_level_above_width (e - 2 * D.totalWindowRadius)
  rwa [Nat.sub_add_cancel he, Nat.cast_sub he, Nat.cast_mul, Nat.cast_ofNat] at h

theorem rank_integral_jet_eq_mean_add_radius (hz : IsBoundedIntegralFiltration z R) : RankedSubspaceSystem.subspaceRank (integralStepWindow z R) = z.slopeMoment + R * M.totalValuation := by
  rw [hz.degree_realization_endpoint_identity, integralStepWindow, rank_coordinate_product_eq_sum, Finset.sum_range]

end AbcNodePairings
end Shukta
end
end
end
