module

public import Shukta.PolynomialFiltration.ProjectiveJetPairings
public import Mathlib

/-! Extends cell specialization to completed families, gives simultaneous measurable flat realizations, and proves purity, Gaussian tail rank formulas, and homogeneous shift defects for local limits. -/

section
section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.CompletedCellSpecialization
variable {K : Type} [Field K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}
open ContinuousValuedLattice CompletedSubspaceFamily SaturatedGradedFamily

theorem cell_smul_smul_forward (c : IntegralOppositePair M) a b : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  simp [cell_smul_forward, smul_smul]
theorem cell_smul_smul_opposite (c : IntegralOppositePair M) a b : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  simp [cell_smul_opposite, smul_smul]

/-- Evaluates cell specialization at the inverse-twisted point of a prescribed level. -/
def levelCellEval (Λ : IsAdmissibleReindexing K) (f : ℕ) (s : OnePoint K) (c : IntegralOppositePair M) (𝔟 : SaturatedGradedFamily M) :=
  𝔟.gradedJetEvaluation (projectiveChartMatrix (Λ.inverseIterate f s)) c

theorem level_cell_eval_congr {f : ℕ} {s} {c c'} (𝔟 : SaturatedGradedFamily M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    levelCellEval Λ f s c' 𝔟 = levelCellEval Λ f s c 𝔟 := specialization_eq_of_cell_filtrations (det_fin_two_ne_zero _) 𝔟 hz hz'

theorem level_cell_eval_pull_succ (f : ℕ) s (c : IntegralOppositePair M) 𝔟 :
    levelCellEval Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = levelCellEval Λ f s c 𝔟 := by
  unfold levelCellEval
  rw [cell_specialization_pull, IsAdmissibleReindexing.up_one_inverse_iterate_succ]

private theorem val_level_cell_eval (f : ℕ) s (c : IntegralOppositePair M) 𝔟 : val (levelCellEval Λ f s c 𝔟) = 𝔟.endomorphismRank :=
  (RankedSubspaceSystem.lattice_val_eq_subspace_rank _).trans (rank_cell_specialization (det_fin_two_ne_zero _) 𝔟 c)

variable [Infinite K]

private theorem rel_level_cell_eval_le (f : ℕ) s c {𝔟 upperGradedFamily : SaturatedGradedFamily M} h h' :
    rel (levelCellEval Λ f s c 𝔟) (levelCellEval Λ f s c upperGradedFamily) ≤ rel (gen Λ f 𝔟 h) (gen Λ f upperGradedFamily h') := by
  have statusFlagWeight := val_le_val_of_le (le_inf (cell_specialization_mono c (subspace_le_iff_coe_le.2 fun _ ↦ inf_le_left))
    (cell_specialization_mono c (subspace_le_iff_coe_le.2 fun _ ↦ inf_le_right)) :
    levelCellEval Λ f s c (𝔟.meet_closed upperGradedFamily) ≤ levelCellEval Λ f s c 𝔟 ⊓ levelCellEval Λ f s c upperGradedFamily)
  rw [val_level_cell_eval] at statusFlagWeight
  rw [rel, rel, ← gen_inf_eq, val_gen_eq_level_rank, val_gen_eq_level_rank, val_level_cell_eval]
  linarith

theorem nonempty_integral_realization (f k : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : ∃ upperGradedFamily h', gen Λ (f + k) upperGradedFamily h' = gen Λ f 𝔟 h ∧
    ∀ s c, levelCellEval Λ (f + k) s (c.smul (Λ.q ^ k)) upperGradedFamily = levelCellEval Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c ↦ level_cell_eval_congr 𝔟 (by simp [cell_smul_forward]) (by simp [cell_smul_opposite])⟩
  | succ k ih =>
    obtain ⟨upperGradedFamily, h', hg, ht⟩ := ih
    refine ⟨upperGradedFamily.pull Λ, (upperGradedFamily.frobenius_pull_degree_defect Λ).2.1.2 h', (gen_pull_succ_eq (f + k) h').trans hg, fun s c ↦ ?_⟩
    refine ((level_cell_eval_congr _ ?_ ?_).trans (level_cell_eval_pull_succ (f + k) s (c.smul (Λ.q ^ k)) upperGradedFamily)).trans (ht s c) <;>
      simp only [cell_smul_smul_forward, cell_smul_smul_opposite, pow_succ']

theorem mem_closure_generators_from_level (j : ℕ) (x : CompletedSubspaceFamily Λ M) : x ∈ valuationClosure {y | ∃ i 𝔟 h, y = gen Λ (j + i) 𝔟 h} := fun ε hε ↦ by
  obtain ⟨f, 𝔟, h, hn⟩ := x.2 (ε / 2) (half_pos hε)
  obtain ⟨upperGradedFamily, h', he, -⟩ := nonempty_integral_realization (Λ := Λ) f j 𝔟 h
  have tendsto_of_approximation : valuationDistance x (gen Λ f 𝔟 h) ≤ ε / 2 := (family_dist_le_iff_pointwise _ _ _).2 hn
  refine ⟨_, ⟨f, upperGradedFamily, h', rfl⟩, ?_⟩
  rw [Nat.add_comm, he]
  linarith

/-- A valuation preserving order map extends cell specialization when it agrees with the prescribed scaled evaluations on every generator from the given level. -/
structure IsCellSpecializationExtension (j : ℕ) (s : OnePoint K) (c : IntegralOppositePair M) (F : CompletedSubspaceFamily Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h) = levelCellEval Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

/-- Cell evaluation on generators extends to a valuation preserving order map. -/
theorem exists_cell_specialization_extension (j : ℕ) (s : OnePoint K) (c : IntegralOppositePair M) : ∃ F : CompletedSubspaceFamily Λ M →o M.Sub Unit, IsCellSpecializationExtension j s c F := by
  let P := fun x S ↦
    ∃ i 𝔟 h, x = gen Λ (j + i) 𝔟 h ∧ S = levelCellEval Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  obtain ⟨F, hP, hv⟩ := exists_rank_preserving_order_extension (P := P) (by
    rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨i', 𝔟', h', rfl, rfl⟩
    obtain ⟨𝔞, ha, ga, ta⟩ := nonempty_integral_realization (Λ := Λ) (j + i) i' 𝔟 h
    obtain ⟨𝔞', ha', ga', ta'⟩ := nonempty_integral_realization (Λ := Λ) (j + i') i 𝔟' h'
    rw [← ga, ← ga', ← ta, ← ta', Nat.add_right_comm j i' i]
    convert rel_level_cell_eval_le _ _ ((c.smul (Λ.q ^ i)).smul (Λ.q ^ i')) ha ha' using 2
    exact level_cell_eval_congr _ (by rw [cell_smul_smul_forward, cell_smul_smul_forward, mul_comm]) (by rw [cell_smul_smul_opposite, cell_smul_smul_opposite, mul_comm])) (fun a ε hε ↦ by
    obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := mem_closure_generators_from_level j a ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, hb⟩) (by
    rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [val_level_cell_eval, val_gen_eq_level_rank])
  exact ⟨F, hv, fun i 𝔟 h ↦ hP _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩

/-- Monotone valuation preserving maps that agree on all generators from a fixed level agree everywhere. -/
theorem eq_of_gen_eq_of_val_preserving (j : ℕ) {L} [NormalizedCompleteValuedLattice L] {F G : CompletedSubspaceFamily Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (flatWindowProfile : ∀ x, val (F x) = val x) (hRightMapValEq : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = G (gen Λ (j + i) 𝔟 h)) (x : CompletedSubspaceFamily Λ M) : F x = G x := by
  refine eq_of_eq_on_dense_nonexpansive (mem_closure_generators_from_level j)
    (dist_map_le_of_val_diff_le hF fun a b _ ↦ by rw [flatWindowProfile, flatWindowProfile])
    (dist_map_le_of_val_diff_le hG fun a b _ ↦ by rw [hRightMapValEq, hRightMapValEq]) ?_ x
  rintro _ ⟨i, 𝔟, h', rfl⟩
  exact h i 𝔟 h'

theorem const_family_eq_gen_const f (S : M.Sub Unit) : constantLift Λ S = gen Λ f (const S) (const_family_bounded_zero_defect S).1 :=
  ext fun _ ↦ (evaluation_fiber_const S _).symm

theorem completed_family_hom_gen {N} φ
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) f 𝔟 h :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.hom_preserves_graded_invariants φ hφ).2.1.2 h) :=
  ext fun _ ↦ (𝔟.hom_evaluation_fiber φ hφ _).symm

section ProjectiveLinearAction
variable [DecidableEq K] (γ : GL (Fin 2) K)

theorem exists_gl_for_inverse_twist f : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.inverseIterate f (γ • s) = γ' • Λ.inverseIterate f s := by
  refine ⟨Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ, fun s ↦ ?_⟩
  have e := OnePoint.map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s
  simp only [RingHom.coe_pow, RingEquiv.coe_toRingHom] at e
  exact e

theorem gl_action_gen {f : ℕ} {γ'} (hγ : ∀ s, Λ.inverseIterate f (γ • s) = γ' • Λ.inverseIterate f s) (𝔟 : SaturatedGradedFamily M)
    (h : 𝔟.HasBoundedDegreeDefect) : changeProjectiveCoordinates γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.changeProjectiveCoordinates γ') ((𝔟.change_coordinates_preserves_invariants γ').2.1.2 h) := by
  refine ext fun t ↦ ?_
  show 𝔟.evaluationFiber (toRealCoordinates (Λ.inverseIterate f (γ • t))) = (𝔟.changeProjectiveCoordinates γ').evaluationFiber (toRealCoordinates (Λ.inverseIterate f t))
  obtain ⟨a, ha, e⟩ := exists_nonzero_smul_projective_action γ' (Λ.inverseIterate f t)
  rw [hγ, change_coordinates_evaluation_fiber, e, evaluation_fiber_smul_of_ne_zero _ _ ha]
end ProjectiveLinearAction

theorem prime_pow_nnreal_ne_zero i : Λ.q ^ i ≠ 0 := pow_ne_zero i Λ.q_pos.ne'


namespace IsCellSpecializationExtension
variable {j : ℕ} {s : OnePoint K} {c c' : IntegralOppositePair M} {F F' : CompletedSubspaceFamily Λ M →o M.Sub Unit} (hF : IsCellSpecializationExtension j s c F)
include hF

theorem point_valuation_dist_le_sqrt_rank_dist x y : valuationDistance (F x) (F y) ≤ valuationDistance x y :=
  dist_map_le_of_val_diff_le F.monotone (fun a b _ ↦ by rw [hF.val, hF.val]) x y

theorem top : F ⊤ = ⊤ := NormalizedCompleteValuedLattice.eq_top_of_total_valuation_le_val (by rw [hF.val, RankedSubspaceSystem.total_valuation_eq_total_mass, ← total_valuation_eq_total_mass (Λ := Λ)]; rfl)
theorem bottomStep : F ⊥ = ⊥ := NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos ((hF.val ⊥).trans_le (NormalizedCompleteValuedLattice.val_bot (L := CompletedSubspaceFamily Λ M)).le)

theorem cell_extension_gen_base_level (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : F (CompletedSubspaceFamily.gen Λ j 𝔟 h) = levelCellEval Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (level_cell_eval_congr 𝔟 (by simp [cell_smul_forward]) (by simp [cell_smul_opposite]))

theorem constantLift (S : M.Sub Unit) : F (CompletedSubspaceFamily.constantLift Λ S) = c.localAssociatedGradedSubspace Unit S := by
  rw [const_family_eq_gen_const j S, hF.cell_extension_gen_base_level]
  exact cell_specialization_const (det_fin_two_ne_zero _) c S

open ValuedFiltration in
theorem pairwise_split (x : CompletedSubspaceFamily Λ M) : IsSplitElement c.z c.z' (F x) := by
  refine c.opposite_pairs.split_elements_form_closed_sublattice.2.2.2.2 (fun ε hε ↦ ?_)
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, hy⟩ := mem_closure_generators_from_level j x ε hε
  refine ⟨_, ?_, (hF.point_valuation_dist_le_sqrt_rank_dist _ _).trans_lt hy⟩
  have hk := cell_specialization_compatible (g := projectiveChartMatrix (Λ.inverseIterate (j + i) s)) (det_fin_two_ne_zero _) 𝔟 (c.smul (Λ.q ^ i))
  simp only [cell_smul_forward, cell_smul_opposite, IsSplitElement, cone_pairing_smul_right, ← mul_add] at hk
  rw [hF.gen]
  exact (mul_eq_zero.1 hk).resolve_left (by exact_mod_cast prime_pow_nnreal_ne_zero i)

theorem appendProjectiveDigit : IsCellSpecializationExtension (j + 1) s (c.smul Λ.q) F where
  val := hF.val
  gen i 𝔟 h := by
    rw [show j + 1 + i = j + (i + 1) by omega, hF.gen (i + 1)]
    exact (level_cell_eval_congr 𝔟 (by rw [cell_smul_smul_forward, pow_succ]) (by rw [cell_smul_smul_opposite, pow_succ])).symm

theorem congr (m : ℤ) (hz : c'.z = c.z.translateLevels m) (hz' : c'.z' = c.z'.translateLevels (-m)) : IsCellSpecializationExtension j s c' F where
  val := hF.val
  gen i 𝔟 h := by
    rw [hF.gen]
    refine (cell_specialization_congr (g := projectiveChartMatrix (Λ.inverseIterate (j + i) s)) (det_fin_two_ne_zero _) 𝔟 (c.smul (Λ.q ^ i)) (det_fin_two_ne_zero _)
      (a := 1) (one_smul K _).symm (c'.smul (Λ.q ^ i)) ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm <;>
      simp only [cell_smul_forward, cell_smul_opposite, hz, hz', smul_shift_eq_shift_smul (prime_pow_nnreal_ne_zero i)] <;> congr 1 <;> push_cast <;> ring

theorem eq_of_same_limit_data (hF' : IsCellSpecializationExtension j s c F') x : F x = F' x :=
  eq_of_gen_eq_of_val_preserving j F.monotone F'.monotone hF.val hF'.val (fun i 𝔟 h ↦ by rw [hF.gen, hF'.gen]) x

theorem changeProjectiveCoordinates [DecidableEq K] γ {t : OnePoint K} (hF' : IsCellSpecializationExtension j t c F') (e : s = γ • t) x :
    F' (CompletedSubspaceFamily.changeProjectiveCoordinates γ x) = F x := by
  refine eq_of_gen_eq_of_val_preserving j (F'.monotone.comp (CompletedSubspaceFamily.changeProjectiveCoordinates γ).monotone) F.monotone
    (fun y ↦ (hF'.val _).trans (val_gl_action γ y)) hF.val (fun i 𝔟 h ↦ ?_) x
  obtain ⟨γ', hγ⟩ := exists_gl_for_inverse_twist (Λ := Λ) γ (j + i)
  simp only [Function.comp_apply]
  rw [gl_action_gen γ hγ 𝔟 h, hF'.gen, hF.gen, e]
  unfold levelCellEval
  rw [hγ, cell_specialization_gl_equivariant]

open RankedSubspaceSystem in
theorem hom {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A) {d : IntegralOppositePair N} {G : CompletedSubspaceFamily Λ N →o N.Sub Unit}
    (hG : IsCellSpecializationExtension j s d G) (hz : d.z = mapFiltration φ hφ c.z) (hz' : d.z' = mapFiltration φ hφ c.z') x :
    G (CompletedSubspaceFamily.hom φ hφ x) = φ.app Unit (F x) := by
  refine eq_of_gen_eq_of_val_preserving j (G.monotone.comp (CompletedSubspaceFamily.hom φ hφ).monotone) ((OrderHomClass.mono (φ.app Unit)).comp F.monotone)
    (fun y ↦ (hG.val _).trans (val_completed_family_hom φ hφ y)) (fun y ↦ (hφ (F y)).trans (hF.val y)) (fun i 𝔟 h ↦ ?_) x
  simp only [Function.comp_apply]
  rw [completed_family_hom_gen φ hφ, hG.gen, hF.gen]
  refine cell_specialization_hom (det_fin_two_ne_zero _) 𝔟 _ φ hφ _ ?_ ?_ <;>
    simp only [cell_smul_forward, cell_smul_opposite, hz, hz', map_filtration_smul]

theorem maximizer_valuation_comparison (hF' : IsCellSpecializationExtension j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, IsSplitBy A B (c.z.step a) ∧ IsSplitBy A B (c.z'.step a) ∧ IsSplitBy A B (c'.z.step a) ∧
      IsSplitBy A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : CompletedSubspaceFamily Λ M) :
    valuationDistance (F x) (F' x) ≤ 4 * RankedSubspaceSystem.subspaceRank B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, ⟨i, 𝔟, h, hy⟩, hxy⟩ := mem_closure_generators_from_level j x (ε / 2) (half_pos hε)
  have hn : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast prime_pow_nnreal_ne_zero i
  have key : valuationDistance (F y) (F' y) ≤ 4 * RankedSubspaceSystem.subspaceRank B := by
    rw [hy, hF.gen, hF'.gen]
    refine specialization_dist_le_four_mul_rank (det_fin_two_ne_zero _) 𝔟 _ _ hAB (fun a ↦ ?_) (fun a ↦ ?_) <;>
      simp only [cell_smul_forward, cell_smul_opposite, ValuedFiltration.smul_filtration_step hn] <;> first | exact hs _ | exact he _
  linarith [key, valuation_distance_triangle (F x) (F y) (F' x), valuation_distance_triangle (F y) (F' y) (F' x),
    hF.point_valuation_dist_le_sqrt_rank_dist x y, hF'.point_valuation_dist_le_sqrt_rank_dist y x, valuation_distance_comm y x]

private theorem pairing_sub_gen_le_cell_inner (y : M.F) i (𝔟 : SaturatedGradedFamily M) h :
    asymptoticJetPairing s y (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h) - asymptoticJetPairing s ((Λ.Q j)⁻¹ • c.z) (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h) ≤
      conePairing (ValuedFiltration.unitStep (F (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h))) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have hQ : Λ.Q (j + i) = ((Λ.q ^ i : ℕ) : ℝ≥0) * Λ.Q j := by simp only [IsAdmissibleReindexing.Q, pow_add]; push_cast; ring
  have hCardinalityPos : ∀ u : M.F, Λ.Q (j + i) • (Λ.Q j)⁻¹ • u = ((Λ.q ^ i : ℕ) : ℝ≥0) • u := fun u ↦ by
    rw [smul_smul, hQ, mul_assoc, mul_inv_cancel₀ (Λ.frobenius_Q_pos j).ne', mul_one]
  have hd : ∀ u : M.F, (c.smul (Λ.q ^ i)).inducedRankedMorphism.actOnFiltration2 u = c.inducedRankedMorphism.actOnFiltration2 u := fun u ↦
    ValuedFiltration.ext (funext fun a ↦ by
      have e := hF.gen i (const (u.step a)) (const_family_bounded_zero_defect _).1
      rw [← const_family_eq_gen_const, hF.constantLift] at e
      exact (cell_specialization_const (det_fin_two_ne_zero _) _ _).symm.trans e.symm)
  have key := pairing_sub_le_cell_specialization (det_fin_two_ne_zero (Λ.inverseIterate (j + i) s)) 𝔟 (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [cell_smul_forward, ← hCardinalityPos, cell_smul_opposite, ← hCardinalityPos, hd, RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_morphism_smul, ← smul_box_distrib, cone_pairing_smul_right] at key
  rwa [completed_pairing_gen, completed_pairing_gen, normalizedLevelPairing, normalizedLevelPairing, hF.gen i 𝔟 h, ← sub_div,
    div_le_iff₀ (by exact_mod_cast Λ.frobenius_Q_pos (j + i)), levelCellEval, mul_comm]

/-- The local pairing difference admits the stated bound from cell specialization. -/
theorem pairing_sub_le_specialized_bound (y : M.F) x : asymptoticJetPairing s y x - asymptoticJetPairing s ((Λ.Q j)⁻¹ • c.z) x ≤
    conePairing (ValuedFiltration.unitStep (F x)) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set w := c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  set C := radialNorm y + radialNorm ((Λ.Q j)⁻¹ • c.z) + radialNorm w
  have hC : 0 ≤ C := add_nonneg (add_nonneg (radial_norm_nonneg _) (radial_norm_nonneg _)) (radial_norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨b, ⟨i, 𝔟, h, hb'⟩, hb⟩ := mem_closure_generators_from_level j x ((ε / (C + 1)) ^ 2) (by positivity)
  have h3 := pairing_sub_gen_le_cell_inner hF y i 𝔟 h
  rw [← hb'] at h3
  set t := √(valuationDistance x b)
  have ht : t ≤ ε / (C + 1) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ε / (C + 1))] using Real.sqrt_le_sqrt hb.le
  have h2 := bundle_slope_pairing_sub_le s ((Λ.Q j)⁻¹ • c.z) b x
  have h5 : √(valuationDistance (F b) (F x)) ≤ t :=
    (Real.sqrt_le_sqrt (hF.point_valuation_dist_le_sqrt_rank_dist _ _)).trans_eq (by rw [valuation_distance_comm])
  rw [valuation_distance_comm] at h2
  have h7 : C * t ≤ ε := by
    calc C * t ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left ht hC
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  nlinarith [bundle_slope_pairing_sub_le s y x b,
    (abs_le.1 (ValuedFiltration.abs_pairing_unit_step_sub_le (F b) (F x) w)).2, mul_le_mul_of_nonneg_left h5 (radial_norm_nonneg w)]

open ValuedFiltration in
theorem bundle_slope_pairing_sub_le y ξ : CompletedFamilyFiltration.asymptoticJetPairing s y ξ - CompletedFamilyFiltration.asymptoticJetPairing s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    conePairing (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (mapValuationPreserving F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  have hPairingBotZero : ∀ u : M.F, asymptoticJetPairing s u (⊥ : CompletedSubspaceFamily Λ M) = 0 := fun u ↦ by
    rw [← const_family_bot (Λ := Λ), pairing_const_family_eq_inner, unit_step_bot_eq_zero, cone_pairing_zero_left]
  have ctop : ∀ u : M.F, asymptoticJetPairing s u (⊤ : CompletedSubspaceFamily Λ M) = u.slopeMoment := fun u ↦ by
    rw [← const_family_top (Λ := Λ), pairing_const_family_eq_inner, pairing_unit_step_top_eq_moment]
  have cont : ∀ u : M.F, Continuous fun η : CompletedFamilyFiltration Λ M ↦ CompletedFamilyFiltration.asymptoticJetPairing s u η := fun u ↦
    (LipschitzWith.of_le_add_mul' (radialNorm u) fun η η' ↦ by
      linarith [CompletedFamilyFiltration.completed_pairing_sub_le_family_dist η η' s u]).continuous
  have hExtensionProperty : IsClosed {η : CompletedFamilyFiltration Λ M | CompletedFamilyFiltration.asymptoticJetPairing s y η - CompletedFamilyFiltration.asymptoticJetPairing s z η ≤ conePairing w (mapValuationPreserving F hF.val hF.top η)} :=
    isClosed_le ((cont y).sub (cont z))
      (continuous_cone_pairing.comp (continuous_const.prodMk (lipschitzWith_map_valuation_preserving F hF.val hF.top).continuous))
  refine hExtensionProperty.closure_subset_iff.2 (fun η hη ↦ ?_) (dense_finite_range_filtrations ξ)
  have e : conePairing w (mapValuationPreserving F hF.val hF.top η) = integratedFiltrationDegree (fun x ↦ conePairing (unitStep (F x)) w) η := by
    rw [cone_pairing_comm, pairing_eq_integrated_step_degree]; simp only [integratedFiltrationDegree, step_map_valuation_preserving, hF.top]
  simp only [Set.mem_ofPred_eq, CompletedFamilyFiltration.asymptoticJetPairing, e]
  have hf := FiltrationDegreeTheory.integrable_centered_degree_finite_range (hPairingBotZero y) hη
  have hg := FiltrationDegreeTheory.integrable_centered_degree_finite_range (hPairingBotZero z) hη
  have hk := FiltrationDegreeTheory.integrable_centered_degree_finite_range (f := fun x ↦ conePairing (unitStep (F x)) w) (by rw [hF.bottomStep, unit_step_bot_eq_zero, cone_pairing_zero_left]) hη
  rw [FiltrationDegreeTheory.integrated_degree_eq_centered_integral hf, FiltrationDegreeTheory.integrated_degree_eq_centered_integral hg,
    FiltrationDegreeTheory.integrated_degree_eq_centered_integral hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a ↦ ?_
  have := hF.pairing_sub_le_specialized_bound y (η.step a)
  have top : y.slopeMoment - z.slopeMoment = conePairing (unitStep (F ⊤)) w := by
    rw [hF.top, pairing_unit_step_top_eq_moment, slope_moment_box_add, RankedSubspaceSystem.RankPreservingSubspaceMorphism.morphism_filtration_first_moment, slope_moment_smul, slope_moment_smul,
      c.opposite_pairs.slopeMoment]
    ring
  dsimp only
  split_ifs <;> linarith [ctop y, ctop z]

open ValuedFiltration in
/-- Cell specialization preserves compatibility with an opposite pair when both cell filtrations and all input evaluations are compatible with that pair. -/
theorem cell_extension_compatible_of_pointwise {n n' : M.F} (hn : IsOppositeFiltration n n') (hz : IsSplitAlongFiltration n n' c.z) (hz' : IsSplitAlongFiltration n n' c.z')
    {x} (hx : ∀ t, IsSplitElement n n' (x.1 t)) : IsSplitElement n n' (F x) := by
  have hk : IsSplitAlongFiltration c.z c.z' n ∧ IsSplitAlongFiltration c.z c.z' n' := by
    have hc := c.opposite_pairs
    rw [hn.is_split_along_iff_pairing_sum_zero] at hz hz'
    rw [hc.is_split_along_iff_pairing_sum_zero, hc.is_split_along_iff_pairing_sum_zero]
    constructor <;> linarith [hc.pairing_opposite_add_nonpos n, hc.pairing_opposite_add_nonpos n', cone_pairing_comm n c.z, cone_pairing_comm n c.z', cone_pairing_comm n' c.z, cone_pairing_comm n' c.z']
  refine (hn.is_split_element_iff_step_decomposition (F x)).2 fun a ha ↦ ?_
  have hP : F (x ⊓ CompletedSubspaceFamily.constantLift Λ (n.step a)) ≤ n.step a := (F.monotone inf_le_right).trans (by rw [hF.constantLift, c.associated_graded_eq_of_compatible (hk.1 a)])
  have hQ : F (x ⊓ CompletedSubspaceFamily.constantLift Λ (n'.step (-a))) ≤ n'.step (-a) := (F.monotone inf_le_right).trans (by rw [hF.constantLift, c.associated_graded_eq_of_compatible (hk.2 (-a))])
  have mod := val_sup_add_val_inf (F (x ⊓ CompletedSubspaceFamily.constantLift Λ (n.step a))) (F (x ⊓ CompletedSubspaceFamily.constantLift Λ (n'.step (-a))))
  rw [((hn.isCompl_steps_of_atomless_level ha).disjoint.mono hP hQ).eq_bot, NormalizedCompleteValuedLattice.val_bot, hF.val, hF.val] at mod
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  have v := le_of_tendsto_of_tendsto' (tendsto_subspace_inf x (CompletedSubspaceFamily.constantLift Λ ⊤))
    ((tendsto_subspace_inf x (CompletedSubspaceFamily.constantLift Λ (n.step a))).add
      (tendsto_subspace_inf x (CompletedSubspaceFamily.constantLift Λ (n'.step (-a))))) fun t ↦ by
      show Shukta.val (x.1 t ⊓ ⊤) ≤ Shukta.val (x.1 t ⊓ n.step a) + Shukta.val (x.1 t ⊓ n'.step (-a))
      rw [(inf_top_eq _).trans ((hn.is_split_element_iff_step_decomposition _).1 (hx t) a ha)]
      linarith [val_sup_add_val_inf (x.1 t ⊓ n.step a) (x.1 t ⊓ n'.step (-a)), NormalizedCompleteValuedLattice.val_nonneg_of_normalized (x.1 t ⊓ n.step a ⊓ (x.1 t ⊓ n'.step (-a)))]
  rw [const_family_top, inf_top_eq] at v
  refine le_antisymm ((eq_of_le_of_val_le (sup_le (F.monotone inf_le_left) (F.monotone inf_le_left)) ?_).ge.trans
    (sup_le_sup (le_inf (F.monotone inf_le_left) hP) (le_inf (F.monotone inf_le_left) hQ))) (sup_le inf_le_left inf_le_left)
  linarith [hF.val x]

end IsCellSpecializationExtension

end PolynomialFiltrations.CompletedCellSpecialization
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace CompletedSubspaceFamily
/-- A top and valuation preserving order map extends the prescribed levelwise cell specializations to completed families. -/
theorem exists_cell_specialization_order_map (j : ℕ) s (c : IntegralOppositePair M) :
    ∃ F : CompletedSubspaceFamily Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
      ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.gradedJetEvaluation (projectiveChartMatrix (Λ.inverseIterate (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (CompletedCellSpecialization.exists_cell_specialization_extension j s c).imp fun _ hF ↦ ⟨hF.val, hF.top, hF.gen⟩
/-- The chosen valuation preserving order map extending the level evaluations for a point and cell. -/
def cellSpecializationOrderMap (j : ℕ) (s : OnePoint K) (c : IntegralOppositePair M) : CompletedSubspaceFamily Λ M →o M.Sub Unit := (exists_cell_specialization_order_map j s c).choose
theorem val_cell_specialization_order_map j s (c : IntegralOppositePair M) (x : CompletedSubspaceFamily Λ M) :
    val (cellSpecializationOrderMap j s c x) = val x :=
  (exists_cell_specialization_order_map j s c).choose_spec.1 x
theorem cell_specialization_order_map_top j (s : OnePoint K) c : cellSpecializationOrderMap j s c (⊤ : CompletedSubspaceFamily Λ M) = ⊤ :=
  (exists_cell_specialization_order_map j s c).choose_spec.2.1
theorem cell_specialization_order_map_gen j s c (i : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) :
    cellSpecializationOrderMap j s c (gen Λ (j + i) 𝔟 h) = 𝔟.gradedJetEvaluation (projectiveChartMatrix (Λ.inverseIterate (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (exists_cell_specialization_order_map j s c).choose_spec.2.2 i 𝔟 h
private theorem is_cell_specialization_order_map j (s : OnePoint K) (c : IntegralOppositePair M) :
    CompletedCellSpecialization.IsCellSpecializationExtension j s c (cellSpecializationOrderMap (Λ := Λ) j s c) :=
  ⟨val_cell_specialization_order_map j s c, cell_specialization_order_map_gen j s c⟩
end CompletedSubspaceFamily

namespace CompletedFamilyFiltration
open CompletedSubspaceFamily
def gradedJetEvaluation (ξ : CompletedFamilyFiltration Λ M) (j : ℕ) (s : OnePoint K) (c : IntegralOppositePair M) : M.F :=
  ValuedFiltration.mapValuationPreserving (cellSpecializationOrderMap j s c) (val_cell_specialization_order_map j s c) (cell_specialization_order_map_top j s c) ξ
variable (ξ η : CompletedFamilyFiltration Λ M) (j : ℕ) (s : OnePoint K) (c : IntegralOppositePair M)
theorem law_cell_specialization_eq : (ξ.gradedJetEvaluation j s c).slopeMeasure = ξ.slopeMeasure := ValuedFiltration.slope_measure_map_valuation_preserving _ _ _ ξ
theorem norm_cell_specialization_eq : radialNorm (ξ.gradedJetEvaluation j s c) = radialNorm ξ := (ValuedFiltration.pairing_le_map_and_radial_norm_eq _ _ _ ξ ξ).2
theorem inner_le_cell_specialization_inner : conePairing ξ η ≤ conePairing (ξ.gradedJetEvaluation j s c) (η.gradedJetEvaluation j s c) :=
  (ValuedFiltration.pairing_le_map_and_radial_norm_eq _ _ _ ξ η).1
theorem dist_cell_specialization_le : dist (ξ.gradedJetEvaluation j s c) (η.gradedJetEvaluation j s c) ≤ dist ξ η := by
  simpa [gradedJetEvaluation] using (ValuedFiltration.lipschitzWith_map_valuation_preserving _ _ _).dist_le_mul ξ η
theorem cell_specialization_smul_input (a : ℝ≥0) : gradedJetEvaluation (a • ξ) j s c = a • ξ.gradedJetEvaluation j s c := ValuedFiltration.map_valuation_preserving_smul _ _ _ a ξ
theorem cell_specialization_const_filtration (y : M.F) : (constantLift Λ y).gradedJetEvaluation j s c = c.inducedRankedMorphism.actOnFiltration2 y :=
  ValuedFiltration.ext (funext fun _ ↦ (is_cell_specialization_order_map j s c).constantLift _)
theorem cell_specialization_compatible : ValuedFiltration.IsSplitAlongFiltration c.z c.z' (ξ.gradedJetEvaluation j s c) := fun _ ↦ (is_cell_specialization_order_map j s c).pairwise_split _
theorem cell_specialization_succ_scaled_cell : ξ.gradedJetEvaluation (j + 1) s (c.smul Λ.q) = ξ.gradedJetEvaluation j s c :=
  ValuedFiltration.ext (funext fun _ ↦ (is_cell_specialization_order_map _ s _).eq_of_same_limit_data (is_cell_specialization_order_map j s c).appendProjectiveDigit _)
theorem cell_specialization_congr (c' : IntegralOppositePair M) (m : ℤ) (hz : c'.z = c.z.translateLevels m)
    (hz' : c'.z' = c.z'.translateLevels (-m)) :
    ξ.gradedJetEvaluation j s c' = ξ.gradedJetEvaluation j s c :=
  ValuedFiltration.ext (funext fun _ ↦ (is_cell_specialization_order_map j s c').eq_of_same_limit_data ((is_cell_specialization_order_map j s c).congr m hz hz') _)
theorem _root_.Shukta.PolynomialFiltrations.FiniteGradedFamilyFiltration.to_completed_filtration_specialization (b : FiniteGradedFamilyFiltration M) :
    (b.toCompletedFiltration Λ j).gradedJetEvaluation j s c =
      b.gradedJetEvaluation (projectiveChartMatrix (Λ.inverseIterate j s)) (by rw [projective_chart_det_eq_one]; exact one_ne_zero) c :=
  ValuedFiltration.ext (funext fun _ ↦ (is_cell_specialization_order_map j s c).cell_extension_gen_base_level _ (b.deg _))
theorem cell_specialization_gl_equivariant [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.changeProjectiveCoordinates γ).gradedJetEvaluation j s c = ξ.gradedJetEvaluation j (γ • s) c :=
  ValuedFiltration.ext (funext fun _ ↦ (is_cell_specialization_order_map j (γ • s) c).changeProjectiveCoordinates γ (is_cell_specialization_order_map j s c) rfl _)
open RankedSubspaceSystem in
theorem cell_specialization_hom {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A) (c' : IntegralOppositePair N)
    (hz : c'.z = mapFiltration φ hφ c.z) (hz' : c'.z' = mapFiltration φ hφ c.z') :
    (ξ.hom φ hφ).gradedJetEvaluation j s c' = mapFiltration φ hφ (ξ.gradedJetEvaluation j s c) :=
  ValuedFiltration.ext (funext fun _ ↦ (is_cell_specialization_order_map j s c).hom φ hφ (is_cell_specialization_order_map j s c') hz hz' _)
theorem pairing_sub_le_cell_specialization (y : M.F) : asymptoticJetPairing s y ξ - asymptoticJetPairing s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    conePairing (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.gradedJetEvaluation j s c) :=
  (is_cell_specialization_order_map j s c).bundle_slope_pairing_sub_le y ξ
theorem specialization_dist_le_four_mul_rank (c' : IntegralOppositePair M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, IsSplitBy A B (c.z.step a) ∧ IsSplitBy A B (c.z'.step a) ∧
      IsSplitBy A B (c'.z.step a) ∧ IsSplitBy A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A)
    (a : ℝ) :
    ContinuousValuedLattice.valuationDistance ((ξ.gradedJetEvaluation j s c).step a) ((ξ.gradedJetEvaluation j s c').step a) ≤ 4 * RankedSubspaceSystem.subspaceRank B :=
  (is_cell_specialization_order_map j s c).maximizer_valuation_comparison (is_cell_specialization_order_map j s c') hAB hs he _
open ValuedFiltration in
/-- Filtration specialization is compatible with an opposite pair when the cell and all projective evaluations are compatible with it. -/
theorem filtration_specialization_compatible {n n' : M.F} (hn : IsOppositeFiltration n n') (hξ : ∀ t, IsSplitAlongFiltration n n' (ξ.evaluationFiber t))
    (hz : IsSplitAlongFiltration n n' c.z) (hz' : IsSplitAlongFiltration n n' c.z') : IsSplitAlongFiltration n n' (ξ.gradedJetEvaluation j s c) :=
  fun a ↦ (is_cell_specialization_order_map j s c).cell_extension_compatible_of_pointwise hn hz hz' fun t ↦ hξ t a
end CompletedFamilyFiltration
end PolynomialFiltrations
end Shukta
end
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.ValuedFiltration.Flat
open MetricCone
open ContinuousValuedLattice (eq_of_le_of_val_le)
variable {L : Type*} [NormalizedCompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : ValuedFiltration L} {A B : Set Ω} {S T : L}

private theorem integrable_sq_of_flat_rep (hx : Φ.Rep f x) : Integrable (fun ω ↦ f ω ^ 2) ν :=
  (Φ.memLp hx).integrable_sq

private theorem integrable_mul_of_flat_rep (hx : Φ.Rep f x) (hy : Φ.Rep g y) :
    Integrable (fun ω ↦ f ω * g ω) ν :=
  (Φ.memLp hx).integrable_mul (Φ.memLp hy)

theorem radial_norm_sq_eq_weighted_rank_sum (hx : Φ.Rep f x) : radialNorm x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← cone_pairing_self, Φ.cone_pairing_eq_joint_moment hx hx]; simp only [sq]

theorem dist_sq_eq_slope_difference_moment (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_sq_eq_weighted_rank_sum hx, radial_norm_sq_eq_weighted_rank_sum hy, Φ.cone_pairing_eq_joint_moment hx hy, ← integral_add (integrable_sq_of_flat_rep hx) (integrable_sq_of_flat_rep hy),
    ← integral_const_mul, ← integral_sub (f := fun ω ↦ f ω ^ 2 + g ω ^ 2)
    ((integrable_sq_of_flat_rep hx).add (integrable_sq_of_flat_rep hy)) ((integrable_mul_of_flat_rep hx hy).const_mul 2)]
  congr 1; funext ω; ring

theorem eq_of_same_limit_data (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using dist_sq_eq_slope_difference_moment hx hy

theorem inducedConstruction (Φ : Flat L ν) : Φ.Rep (fun _ ↦ 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ ↦ (0 : ℝ)) measurable_const MemLp.zero'
  have : radialNorm x ^ 2 = 0 := by simpa using radial_norm_sq_eq_weighted_rank_sum hx
  rwa [radial_norm_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 this)] at hx

theorem real_mass_eq_total_rank (Φ : Flat L ν) : ν.real univ = totalValuation L := by
  have h := slope_measure_real_univ (0 : ValuedFiltration L)
  rw [Φ.law (inducedConstruction Φ), measureReal_def, Measure.map_apply measurable_const MeasurableSet.univ,
    preimage_univ] at h
  rw [measureReal_def, h]

theorem val_step_eq_measure_superlevel (hx : Φ.Rep f x) a : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← slope_measure_real_Ici, Φ.law hx, measureReal_def, measureReal_def,
    Measure.map_apply (Φ.profile_measurable hx) measurableSet_Ici]

theorem integral_prod_measure_eq_quantile (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ t, F t ∂x.slopeMeasure = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.profile_measurable hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_coord_mul_quantileMeasure (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.slopeMeasure ↔ Integrable (fun ω ↦ F (f ω)) ν := by
  rw [Φ.law hx]
  exact integrable_map_measure hF.aestronglyMeasurable (Φ.profile_measurable hx).aemeasurable

/-- A subspace represents a measurable set in a flat when its single-step filtration represents the indicator function. -/
structure RepresentsMeasurableSet (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  profile_measurable : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (unitStep S)

theorem RepresentsMeasurableSet.cone_pairing_eq_joint_moment (hS : Φ.RepresentsMeasurableSet A S) (hx : Φ.Rep f x) : conePairing (unitStep S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.cone_pairing_eq_joint_moment hS.rep hx, ← integral_indicator hS.profile_measurable]
  congr 1; funext ω
  by_cases hω : ω ∈ A <;> simp [hω]

theorem RepresentsMeasurableSet.val_inf_eq_measure_inter (hS : Φ.RepresentsMeasurableSet A S) (hT : Φ.RepresentsMeasurableSet B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← pairing_unit_step_unit_step, Φ.cone_pairing_eq_joint_moment hS.rep hT.rep, ← integral_indicator_one (hS.profile_measurable.inter hT.profile_measurable)]
  rw [inter_indicator_one]; rfl

theorem RepresentsMeasurableSet.stepBoxUnion_val_eq_measure (hS : Φ.RepresentsMeasurableSet A S) : val S = ν.real A := by
  simpa using hS.val_inf_eq_measure_inter hS

theorem RepresentsMeasurableSet.mono (hS : Φ.RepresentsMeasurableSet A S) (hT : Φ.RepresentsMeasurableSet B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 <| eq_of_le_of_val_le inf_le_left <| le_of_eq <| by
    rw [hS.val_inf_eq_measure_inter hT, inter_eq_left.2 h, hS.stepBoxUnion_val_eq_measure]

theorem RepresentsMeasurableSet.eq_of_same_limit_data (hS : Φ.RepresentsMeasurableSet A S) (hT : Φ.RepresentsMeasurableSet A T) : S = T := by
  simpa only [unit_step_eq_element_of_pos_le_one _ one_pos le_rfl] using congrArg (·.step 1) (Flat.eq_of_same_limit_data hS.rep hT.rep)

theorem RepresentsMeasurableSet.congr (hS : Φ.RepresentsMeasurableSet A S) (h : A = B) : Φ.RepresentsMeasurableSet B S := h ▸ hS

theorem opposite_pairs (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω ↦ -f ω) y) : IsOppositeFiltration x y := by
  have h := Φ.add hx hy
  simp only [add_neg_cancel] at h
  exact eq_of_same_limit_data h (inducedConstruction Φ)

theorem pairwise_split (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω ↦ -f ω) y) (hz : Φ.Rep g z) : IsSplitAlongFiltration x y z := by
  rw [(opposite_pairs hx hy).is_split_along_iff_pairing_sum_zero, Φ.cone_pairing_eq_joint_moment hz hx, Φ.cone_pairing_eq_joint_moment hz hy]
  simp [integral_neg]

theorem rep_neg_of_opposite (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : IsOppositeFiltration x y) : Φ.Rep (fun ω ↦ -f ω) y := by
  obtain ⟨y', hy'⟩ := Φ.ex (f := fun ω ↦ -f ω) (Φ.profile_measurable hx).neg (Φ.memLp hx).neg
  rwa [(opposite_pairs hx hy').opposite_eq_of_mem_parallel_set h (pairwise_split hx hy' hy)]

variable [IsFiniteMeasure ν]
/-- Every measurable set in a finite flat measure model has a representing subspace. -/
theorem exists_subspace_rep_measurable_set (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.RepresentsMeasurableSet A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have pre : ∀ a, A.indicator (1 : Ω → ℝ) ⁻¹' Ici a =
      if a ≤ 0 then univ else if a ≤ 1 then A else ∅ := fun a ↦ by
    ext ω; by_cases hω : ω ∈ A <;> split_ifs <;> simp [hω] <;> linarith
  have hx' : x = unitStep (x.step 1) := by
    ext a
    have statusFlagWeight := val_step_eq_measure_superlevel hx a
    rw [pre] at statusFlagWeight
    rw [step_unit_step]
    split_ifs at statusFlagWeight ⊢ with h0 h1
    · exact eq_of_le_of_val_le le_top (by rw [statusFlagWeight, real_mass_eq_total_rank Φ]; rfl)
    · refine (eq_of_le_of_val_le (x.anti h1) ?_).symm
      rw [statusFlagWeight, val_step_eq_measure_superlevel hx 1, pre]; norm_num
    · exact (eq_of_le_of_val_le bot_le (by simp [statusFlagWeight, NormalizedCompleteValuedLattice.val_bot (L := L)])).symm
  exact hx' ▸ hx

theorem RepresentsMeasurableSet.meet_closed (hS : Φ.RepresentsMeasurableSet A S) (hT : Φ.RepresentsMeasurableSet B T) : Φ.RepresentsMeasurableSet (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := exists_subspace_rep_measurable_set Φ (hS.profile_measurable.inter hT.profile_measurable)
  have hle := le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right)
  exact eq_of_le_of_val_le hle (le_of_eq (by rw [hS.val_inf_eq_measure_inter hT, hU.stepBoxUnion_val_eq_measure])) ▸ hU

theorem RepresentsMeasurableSet.join_closed (hS : Φ.RepresentsMeasurableSet A S) (hT : Φ.RepresentsMeasurableSet B T) : Φ.RepresentsMeasurableSet (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := exists_subspace_rep_measurable_set Φ (hS.profile_measurable.union hT.profile_measurable)
  have hle := sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right)
  have statusFlagWeight : val U ≤ val (S ⊔ T) := by
    linarith [ContinuousValuedLattice.val_sup_add_val_inf S T, measureReal_union_add_inter (μ := ν) (s := A) hT.profile_measurable,
      hS.val_inf_eq_measure_inter hT, hS.stepBoxUnion_val_eq_measure, hT.stepBoxUnion_val_eq_measure, hU.stepBoxUnion_val_eq_measure]
  exact (eq_of_le_of_val_le hle statusFlagWeight).symm ▸ hU

private theorem inner_single_step_eq_tail_integral (hx : Φ.Rep f x) (a : ℝ) :
    conePairing (unitStep (x.step a)) x = ∫ ω in f ⁻¹' Ici a, f ω ∂ν := by
  have hm : Measurable fun t : ℝ ↦ if a ≤ t then t else 0 :=
    Measurable.ite measurableSet_Ici measurable_id measurable_const
  have hComparisonInequality : Measurable fun p : ℝ × ℝ ↦ if a ≤ p.1 then p.2 else 0 :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst) measurable_snd measurable_const
  rw [pairing_unit_step_eq_integral_snd_tail, joint_slope_measure_eq_of_rectangle (μ := x.slopeMeasure.map fun t ↦ (t, t)) x x fun a b ↦ by
    rw [measureReal_def, Measure.map_apply (measurable_id'.prodMk measurable_id') (measurableSet_Ici.prod measurableSet_Ici), ← measureReal_def,
      show (fun t : ℝ ↦ (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) by ext t; simp, slope_measure_real_Ici]
    rcases le_total a b with hab | hab <;> simp [hab, x.anti hab], integral_map (measurable_id'.prodMk measurable_id').aemeasurable
    hComparisonInequality.aestronglyMeasurable]
  dsimp only
  rw [integral_prod_measure_eq_quantile hx hm, ← integral_indicator (measurableSet_Ici.preimage (Φ.profile_measurable hx))]
  congr 1

theorem represents_superlevel_step (hx : Φ.Rep f x) (a : ℝ) : Φ.RepresentsMeasurableSet (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨U, hU⟩ := exists_subspace_rep_measurable_set Φ (measurableSet_Ici.preimage (Φ.profile_measurable hx))
  have hvU : val U = val (x.step a) := by rw [hU.stepBoxUnion_val_eq_measure, val_step_eq_measure_superlevel hx]
  have hip := sub_eq_zero.2 ((inner_single_step_eq_tail_integral hx a).trans (hU.cone_pairing_eq_joint_moment hx).symm)
  rw [pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf,
    ← integral_sub (integrable_centered_val_inf_step _ x) (integrable_centered_val_inf_step _ x)] at hip
  have hnn : ∀ b, 0 ≤ (val (x.step a ⊓ x.step b) - if b ≤ 0 then val (x.step a) else 0) -
      (val (U ⊓ x.step b) - if b ≤ 0 then val U else 0) := fun b ↦ by
    rw [hvU, sub_sub_sub_cancel_right, sub_nonneg]
    rcases le_or_gt b a with hb | hb
    · rw [inf_eq_left.2 (x.anti hb), ← hvU]; exact val_le_val_of_le inf_le_left
    · rw [inf_eq_right.2 (x.anti hb.le)]; exact val_le_val_of_le inf_le_right
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    ((integrable_centered_val_inf_step _ x).sub (integrable_centered_val_inf_step _ x))).1 hip
  have hle : U ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb ↦ ?_
    have hSideCondition : (ae (volume.restrict (Ioo b a))).NeBot := by
      rw [ae_neBot]; simpa using hb
    obtain ⟨t, ht, hRestrictionWitness⟩ := ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo b a))).and
      (ae_restrict_of_ae hae)).exists
    have e : val (U ⊓ x.step t) = val U := by
      simp only [Pi.zero_apply, hvU, sub_sub_sub_cancel_right, inf_eq_left.2 (x.anti ht.2.le)]
        at hRestrictionWitness
      linarith
    exact (inf_eq_left.1 (eq_of_le_of_val_le inf_le_left e.ge)).trans (x.anti ht.1.le)
  exact eq_of_le_of_val_le hle hvU.ge ▸ hU

/-- The integral of a represented function times any integrable joint test vanishes under the given meet, join, and marginal pairing conditions. -/
theorem integral_mul_joint_test_eq_zero (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ conePairing (unitStep (y.step a ⊓ z.step b)) x)
    (sup : ∀ a b, 0 ≤ conePairing (unitStep (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, conePairing (unitStep (y.step a)) x = 0) (hNormNonneg : ∀ b, conePairing (unitStep (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (second_filtration_is_integral : Integrable (fun ω ↦ f ω * F (g ω, h ω)) ν) :
    ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hf := (Φ.memLp hx).integrable one_le_two
  refine integral_mul_eq_zero_of_upper_rect (G := fun ω ↦ (g ω, h ω)) (Φ.profile_measurable hx) hf
    ((Φ.profile_measurable hy).prodMk (Φ.profile_measurable hz)) (fun a b ↦ ?_) hF second_filtration_is_integral
  have hA := represents_superlevel_step hy a
  have hB := represents_superlevel_step hz b
  have key : conePairing (unitStep (y.step a ⊔ z.step b)) x + conePairing (unitStep (y.step a ⊓ z.step b)) x
      = conePairing (unitStep (y.step a)) x + conePairing (unitStep (z.step b)) x := by
    rw [(hA.join_closed hB).cone_pairing_eq_joint_moment hx, (hA.meet_closed hB).cone_pairing_eq_joint_moment hx, hA.cone_pairing_eq_joint_moment hx, hB.cone_pairing_eq_joint_moment hx,
      ← integral_add_measure hf.restrict hf.restrict, ← integral_add_measure hf.restrict hf.restrict, Measure.restrict_union_add_inter _ hB.profile_measurable]
  rw [mk_preimage_prod, ← (hA.meet_closed hB).cone_pairing_eq_joint_moment hx]
  linarith [inf a b, sup a b, hy0 a, hNormNonneg b]

theorem tail_energy_eq_integral_sq (hx : Φ.Rep f x) (hy : Φ.Rep g y) a :
    tailSecondMoment x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  have hG := (Φ.profile_measurable hx).prodMk (Φ.profile_measurable hy)
  rw [tailSecondMoment, joint_slope_measure_eq_of_rectangle (μ := ν.map fun ω ↦ (f ω, g ω)) x y fun a b ↦ by
    rw [measureReal_def, Measure.map_apply hG (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, ← measureReal_def,
      (represents_superlevel_step hx a).val_inf_eq_measure_inter (represents_superlevel_step hy b)], setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici)
    (measurable_fst.pow_const 2).aestronglyMeasurable hG.aemeasurable, mk_preimage_prod,
    preimage_univ, univ_inter]

theorem tail_energy_smul_eq_sq_mul (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) a :
    tailSecondMoment (c • x) y a = c ^ 2 * tailSecondMoment x y a := by
  rw [tail_energy_eq_integral_sq (Φ.smul c hx) hy, tail_energy_eq_integral_sq hx hy, ← integral_const_mul]
  congr 1; funext ω; ring

/-- Vanishing mixed integrals over a superlevel set make the squared tail energy additive under convolution. -/
theorem tail_energy_box_eq_add_of_cross_zero (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) a
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) :
    tailSecondMoment (x ⊞₂ y) z a = tailSecondMoment x z a + tailSecondMoment y z a := by
  rw [tail_energy_eq_integral_sq (Φ.add hx hy) hz, tail_energy_eq_integral_sq hx hz, tail_energy_eq_integral_sq hy hz]
  simp only [add_sq', mul_assoc]
  have finite_alphabet_instance := (integrable_sq_of_flat_rep hx).restrict (s := h ⁻¹' Ici a)
  have alphabet_auxiliary_instance := (integrable_sq_of_flat_rep hy).restrict (s := h ⁻¹' Ici a)
  rw [integral_add (f := fun ω ↦ f ω ^ 2 + g ω ^ 2) (finite_alphabet_instance.add alphabet_auxiliary_instance)
    (((integrable_mul_of_flat_rep hx hy).restrict).const_mul 2), integral_add finite_alphabet_instance alphabet_auxiliary_instance, integral_const_mul, h0,
    mul_zero, add_zero]

theorem abs_sqrt_tail_energy_sub_le_dist (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) a :
    |√(tailSecondMoment x z a) - √(tailSecondMoment y z a)| ≤ dist x y := by
  have hB : MeasurableSet (h ⁻¹' Ici a) := measurableSet_Ici.preimage (Φ.profile_measurable hz)
  obtain ⟨x', hx'⟩ := Φ.ex ((Φ.profile_measurable hx).indicator hB) ((Φ.memLp hx).indicator hB)
  obtain ⟨y', hy'⟩ := Φ.ex ((Φ.profile_measurable hy).indicator hB) ((Φ.memLp hy).indicator hB)
  have e : ∀ {k : Ω → ℝ} {w w' : ValuedFiltration L}, Φ.Rep k w → Φ.Rep ((h ⁻¹' Ici a).indicator k) w' →
      tailSecondMoment w z a = radialNorm w' ^ 2 := fun hw hw' ↦ by
    rw [tail_energy_eq_integral_sq hw hz, radial_norm_sq_eq_weighted_rank_sum hw', ← integral_indicator hB]
    congr 1; funext ω
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω]
  have hd : dist x' y' ^ 2 ≤ dist x y ^ 2 := by
    rw [dist_sq_eq_slope_difference_moment hx' hy', dist_sq_eq_slope_difference_moment hx hy]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _)
      ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω, sq_nonneg]
  rw [e hx hx', e hy hy', Real.sqrt_sq (radial_norm_nonneg _), Real.sqrt_sq (radial_norm_nonneg _)]
  exact (abs_dist_sub_le x' y' 0).trans
    ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hd)

/-- A constant conditional squared energy on all superlevel sets gives the corresponding factorization against every integrable measurable test. -/
theorem integral_sq_mul_eq_mul_integral (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c}
    (hc : ∀ a, tailSecondMoment x y a = val (y.step a) * c) {F : ℝ → ℝ} (hF : Measurable F)
    (i₁ : Integrable (fun ω ↦ f ω ^ 2 * F (g ω)) ν) (i₂ : Integrable (fun ω ↦ F (g ω)) ν) :
    ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · have statusFlagWeight := fun a ↦ le_antisymm
      (by nlinarith [val_nonneg_of_normalized (y.step a), tail_second_moment_nonneg x y a, hc a]) (val_nonneg_of_normalized _)
    have r := real_mass_eq_total_rank Φ
    rw [← (by simpa [statusFlagWeight] using tendsto_val_step_neg_nat y : 0 = totalValuation L), measureReal_eq_zero_iff] at r
    simp [Measure.measure_univ_eq_zero.1 r]
  · have hg := Φ.profile_measurable hy
    have fin :=
      isFiniteMeasure_withDensity (integrable_sq_of_flat_rep hx).lintegral_lt_top.ne
    have hmeas : (ν.withDensity fun ω ↦ ENNReal.ofReal (f ω ^ 2)).map g =
        ENNReal.ofReal c • ν.map g := by
      refine Measure.ext_of_Ici _ _ fun a ↦ ?_
      rw [Measure.map_apply hg measurableSet_Ici,
        withDensity_apply _ (measurableSet_Ici.preimage hg), Measure.smul_apply,
        Measure.map_apply hg measurableSet_Ici, smul_eq_mul,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_sq_of_flat_rep hx).integrableOn
          (Eventually.of_forall fun ω ↦ sq_nonneg (f ω)), ← tail_energy_eq_integral_sq hx hy, hc a, val_step_eq_measure_superlevel hy,
        ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    have e1 : ∫ t, F t ∂((ν.withDensity fun ω ↦ ENNReal.ofReal (f ω ^ 2)).map g) =
        ∫ ω, f ω ^ 2 * F (g ω) ∂ν := by
      rw [integral_map hg.aemeasurable hF.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          ((Φ.profile_measurable hx).pow_const 2).ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1; funext ω; simp [sq_nonneg]
    rw [← e1, hmeas, integral_smul_measure, integral_map hg.aemeasurable hF.aestronglyMeasurable,
      ENNReal.toReal_ofReal hc0, smul_eq_mul]

theorem represents_empty_bot (Φ : Flat L ν) : Φ.RepresentsMeasurableSet ∅ ⊥ := by
  obtain ⟨S, hS⟩ := exists_subspace_rep_measurable_set Φ MeasurableSet.empty
  have : val S ≤ val (⊥ : L) := by simp [hS.stepBoxUnion_val_eq_measure, NormalizedCompleteValuedLattice.val_bot (L := L)]
  exact (eq_of_le_of_val_le bot_le this).symm ▸ hS

theorem represents_univ_top (Φ : Flat L ν) : Φ.RepresentsMeasurableSet univ ⊤ := by
  obtain ⟨S, hS⟩ := exists_subspace_rep_measurable_set Φ MeasurableSet.univ
  exact eq_of_le_of_val_le le_top (by rw [hS.stepBoxUnion_val_eq_measure, real_mass_eq_total_rank Φ]; rfl) ▸ hS

theorem RepresentsMeasurableSet.generated_finset_sup {J} (s : Finset J) {E : J → Set Ω} {U : J → L}
    (h : ∀ j ∈ s, Φ.RepresentsMeasurableSet (E j) (U j)) : Φ.RepresentsMeasurableSet (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using represents_empty_bot Φ
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).join_closed (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem RepresentsMeasurableSet.isCompl_steps_of_atomless_level (hS : Φ.RepresentsMeasurableSet A S) (hT : Φ.RepresentsMeasurableSet Aᶜ T) : IsCompl S T :=
  IsCompl.of_eq (((hS.meet_closed hT).congr (inter_compl_self A)).eq_of_same_limit_data (represents_empty_bot Φ))
    (((hS.join_closed hT).congr (union_compl_self A)).eq_of_same_limit_data (represents_univ_top Φ))

theorem RepresentsMeasurableSet.split {U} (hS : Φ.RepresentsMeasurableSet A S) (hT : Φ.RepresentsMeasurableSet Aᶜ T) (hU : Φ.RepresentsMeasurableSet B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  ((((hU.meet_closed hS).join_closed (hU.meet_closed hT)).congr (inter_union_compl B A)).eq_of_same_limit_data hU).symm

/-- A square-integrable measurable function represents a filtration if its superlevel sets represent all the filtration steps. -/
theorem flat_rep_of_superlevel_steps (hf : Measurable f) (h2 : MemLp f 2 ν)
    (h : ∀ a, Φ.RepresentsMeasurableSet (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨y, hy⟩ := Φ.ex hf h2
  rwa [← ValuedFiltration.ext (funext fun a ↦ (represents_superlevel_step hy a).eq_of_same_limit_data (h a))]

theorem translateLevels (hx : Φ.Rep f x) c : Φ.Rep (fun ω ↦ f ω + c) (x.translateLevels c) := by
  refine flat_rep_of_superlevel_steps ((Φ.profile_measurable hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a ↦ ?_
  rw [step_translate_levels]
  exact (represents_superlevel_step hx (a - c)).congr (by ext; simp)
end Shukta.ValuedFiltration.Flat
namespace Shukta.ValuedFiltration

/-- Two compatible opposite families admit simultaneous flat representations as functions and their negatives. -/
theorem IsCompatibleOppositeFamily.exists_common_flat_of_opposite_families {L} [NormalizedCompleteValuedLattice L] {J} [Fintype J] {x x' : J → ValuedFiltration L}
    (h : IsCompatibleOppositeFamily x x') : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν)
      (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω ↦ -f j ω) (x' j) := by
  have hc : IsCompatibleOppositeFamily (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨by rintro (j | j); exacts [h.opposite_pairs j, (h.opposite_pairs j).symm], ?_⟩
    rintro (i | i) (k | k)
    exacts [h.pairwise_split i k, (h.pairwise_split i k).symm, ⟨(h.pairwise_split i k).1.symm, (h.pairwise_split i k).2.symm⟩,
      ⟨(h.pairwise_split i k).2.symm, (h.pairwise_split i k).1.symm⟩]
  obtain ⟨ν, hν, Φ, hΦ⟩ := hc.exists_flat_representation
  exact ⟨J ⊕ J → ℝ, inferInstance, ν, hν, Φ, fun j ω ↦ ω (Sum.inl j),
    fun j ↦ ⟨hΦ (.inl j), Flat.rep_neg_of_opposite (hΦ (.inl j)) (hΦ (.inr j)) (h.opposite_pairs j)⟩⟩

end Shukta.ValuedFiltration
end
namespace Shukta.GeometricRounding
variable {q t μ : ℝ}
open Real in
theorem stepBoxUnion_mem_sublattice (hq : 1 < q) (ht : 0 < t) (hμ : 0 < μ) :
    t ≤ μ * q ^ ⌈logb q (t / μ)⌉ ∧ μ * q ^ ⌈logb q (t / μ)⌉ < q * t := by
  have h0 : 0 < q := by linarith
  have hb := rpow_logb h0 hq.ne' (div_pos ht hμ)
  have h1 := rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil (logb q (t / μ)))
  have h2 := rpow_lt_rpow_of_exponent_lt hq (Int.ceil_lt_add_one (logb q (t / μ)))
  rw [hb, div_le_iff₀ hμ] at h1
  rw [rpow_add_one h0.ne', hb, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h2
  rw [← rpow_intCast]
  constructor <;> linarith
theorem mul_geometric_level_le_of_index_lt (hq : 1 < q) (hμ : 0 < μ) {m n : ℤ} (h : m < n) :
    q * (μ * q ^ m) ≤ μ * q ^ n := by
  have h1 : q ^ (m + 1) ≤ q ^ n := zpow_le_zpow_right₀ hq.le (by omega)
  rw [zpow_add_one₀ (by linarith)] at h1
  nlinarith
theorem eq_of_same_limit_data (hq : 1 < q) (hμ : 0 < μ) {m n : ℤ} (hm : t ≤ μ * q ^ m ∧ μ * q ^ m < q * t)
    (hn : t ≤ μ * q ^ n ∧ μ * q ^ n < q * t) : m = n := by
  have : 0 < q := by linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h <;> nlinarith [mul_geometric_level_le_of_index_lt hq hμ h]

end Shukta.GeometricRounding
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Shukta.NonnegativeLp
variable {n : Measure ℝ} [IsFiniteMeasure n]

/-- An integrable function is almost everywhere nonnegative if its integral on every half open interval is nonnegative. -/
theorem ae_nonneg_of_interval_integral_nonneg {g : ℝ → ℝ} (hg : Integrable g n)
    (h : ∀ s t, s ≤ t → 0 ≤ ∫ x in Ioc s t, g x ∂n) :
    0 ≤ᵐ[n] g := by
  have hClosedIntervalIntegralNonneg : ∀ a b, a ≤ b → 0 ≤ ∫ x in Icc a b, g x ∂n := by
    intro a b hab
    have hk (k : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := k)
    have hI : (⋂ k : ℕ, Ioc (a - 1 / ((k : ℝ) + 1)) b) = Icc a b := by
      ext x
      simp only [mem_iInter, mem_Ioc, mem_Icc]
      refine ⟨fun hx ↦ ⟨le_of_not_gt fun hxa ↦ (exists_nat_one_div_lt (sub_pos.2 hxa)).elim
        fun k hk ↦ by linarith [(hx k).1], (hx 0).2⟩,
        fun hx k ↦ ⟨by linarith [hx.1, hk k], hx.2⟩⟩
    have hlim := tendsto_setIntegral_of_antitone
      (s := fun k : ℕ ↦ Ioc (a - 1 / ((k : ℝ) + 1)) b) (fun _ ↦ measurableSet_Ioc)
      (fun i j hij ↦ Ioc_subset_Ioc_left (by gcongr)) ⟨0, hg.integrableOn⟩
    rw [hI] at hlim
    exact ge_of_tendsto' hlim fun k ↦ h _ _ (by linarith [hk k])
  filter_upwards [(Besicovitch.vitaliFamily n).ae_tendsto_average hg.locallyIntegrable] with x hx
  refine ge_of_tendsto (hx.comp (Besicovitch.tendsto_filterAt n x)) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Function.comp_apply, Real.closedBall_eq_Icc, setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (hClosedIntervalIntegralNonneg _ _ (by linarith))

def unitStep (n : Measure ℝ) [IsFiniteMeasure n] {S : Set ℝ} (hS : MeasurableSet S) : Lp ℝ 2 n :=
  indicatorConstLp 2 hS (measure_ne_top n S) 1

/-- A closed cone in real L² containing the half open interval indicators contains all almost everywhere nonnegative elements. -/
theorem nonneg_memLp_subset_closed_cone {C : Set (Lp ℝ 2 n)} (hc : IsClosed C) (hAdditivityLaw : ∀ f ∈ C, ∀ g ∈ C, f + g ∈ C)
    (hRepresentationSmul : ∀ (c : ℝ≥0), ∀ f ∈ C, (c : ℝ) • f ∈ C)
    (hI : ∀ s t, s ≤ t → unitStep n (measurableSet_Ioc (a := s) (b := t)) ∈ C) {f : Lp ℝ 2 n}
    (hf : 0 ≤ᵐ[n] f) :
    f ∈ C := by
  by_contra hfC
  obtain ⟨L, u, hSeparatorBound, huf⟩ := geometric_hahn_banach_closed_point
    (fun a ha b hb s t hs ht _ ↦ hAdditivityLaw _ (hRepresentationSmul ⟨s, hs⟩ a ha) _ (hRepresentationSmul ⟨t, ht⟩ b hb)) hc hfC
  have hu : 0 < u := by simpa using hSeparatorBound _ (hRepresentationSmul 0 _ (hI 0 0 le_rfl))
  have hle := fun c hLocalBoundCondition ↦ not_lt.1 fun hpos ↦
    (hSeparatorBound _ (hRepresentationSmul ⟨u / L c, (div_pos hu hpos).le⟩ c hLocalBoundCondition)).ne
      (by rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ _ hpos.ne')
  set g := (InnerProductSpace.toDual ℝ (Lp ℝ 2 n)).symm L
  have hLimitExtendedDegreeLe : ∀ x, L x = ⟪g, x⟫_ℝ := fun x ↦ InnerProductSpace.toDual_symm_apply.symm
  have hg :=
    ae_nonneg_of_interval_integral_nonneg ((Lp.memLp g).integrable one_le_two).neg fun s t hst ↦ by
      simpa [hLimitExtendedDegreeLe, real_inner_comm _ g, unitStep, L2.inner_indicatorConstLp_one, integral_neg] using hle _ (hI s t hst)
  rw [hLimitExtendedDegreeLe, L2.inner_def] at huf
  refine huf.not_ge ((integral_nonpos_of_ae ?_).trans hu.le)
  filter_upwards [hg, hf] with x h1 h2
  simp at h1 h2 ⊢
  nlinarith

/-- States that a real function is square integrable and almost everywhere nonnegative for the measure. -/
def IsNonnegSquareIntegrable (n : Measure ℝ) (φ : ℝ → ℝ) : Prop := MemLp φ 2 n ∧ 0 ≤ᵐ[n] φ

namespace IsNonnegSquareIntegrable
variable {φ ψ : ℝ → ℝ}
omit [IsFiniteMeasure n] in
theorem smul (h : IsNonnegSquareIntegrable n φ) (c : ℝ≥0) : IsNonnegSquareIntegrable n fun x ↦ c * φ x :=
  ⟨h.1.const_mul _, h.2.mono fun _ hx ↦ mul_nonneg c.2 hx⟩
omit [IsFiniteMeasure n] in
theorem subtractProfiles (h : IsNonnegSquareIntegrable n φ) (h' : IsNonnegSquareIntegrable n ψ) (hle : ψ ≤ᵐ[n] φ) : IsNonnegSquareIntegrable n fun x ↦ φ x - ψ x :=
  ⟨h.1.sub h'.1, hle.mono fun _ hx ↦ sub_nonneg.2 hx⟩
omit [IsFiniteMeasure n] in
theorem nonneg_memLp_indicator (h : IsNonnegSquareIntegrable n φ) {S : Set ℝ} (hS : MeasurableSet S) : IsNonnegSquareIntegrable n (S.indicator φ) :=
  ⟨h.1.indicator hS, h.2.mono fun _ hx ↦ indicator_apply_nonneg fun _ ↦ hx⟩
omit [IsFiniteMeasure n] in
theorem integrable_slope_product (h : IsNonnegSquareIntegrable n φ) (h' : IsNonnegSquareIntegrable n ψ) : Integrable (fun x ↦ φ x * ψ x) n :=
  h.1.integrable_mul h'.1
theorem integrable_of_moment_or_weight (h : IsNonnegSquareIntegrable n φ) : Integrable φ n := h.1.integrable one_le_two
theorem nonneg_memLp_of_measurable_bounded (hm : Measurable φ) (C : ℝ) (h : ∀ᵐ x ∂n, 0 ≤ φ x ∧ φ x ≤ C) : IsNonnegSquareIntegrable n φ :=
  ⟨MemLp.of_bound hm.aestronglyMeasurable C
    (h.mono fun _ hx ↦ (Real.norm_of_nonneg hx.1).trans_le hx.2), h.mono fun _ hx ↦ hx.1⟩
theorem const {c : ℝ} (hc : 0 ≤ c) : IsNonnegSquareIntegrable n fun _ ↦ c := ⟨memLp_const c, ae_of_all _ fun _ ↦ hc⟩
end IsNonnegSquareIntegrable

/-- A subadditive functional on nonnegative square integrable functions is nonpositive if the local integral bounds decay linearly with interval width. -/
theorem subadditive_le_zero_of_local_linear {lo hi δ₀ C : ℝ} (hlo : lo ≤ hi) (hδ : 0 < δ₀) (hs : ∀ᵐ x ∂n, x ∈ Icc lo hi)
    (F : (ℝ → ℝ) → ℝ)
    (hAdditivityLaw : ∀ φ ψ χ, IsNonnegSquareIntegrable n φ → IsNonnegSquareIntegrable n ψ → IsNonnegSquareIntegrable n χ → (∀ x, χ x = φ x + ψ x) → F χ ≤ F φ + F ψ)
    (hloc : ∀ δ ∈ Ioo 0 δ₀, ∀ t ∈ Icc lo hi, ∀ ψ, IsNonnegSquareIntegrable n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) →
      F ψ ≤ C * δ * ∫ x, ψ x ∂n) {ψ : ℝ → ℝ} (hψ : IsNonnegSquareIntegrable n ψ) : F ψ ≤ 0 := by
  refine ge_of_tendsto (((by fun_prop : Continuous fun δ : ℝ ↦ C * δ * ∫ x, ψ x ∂n).tendsto'
    0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun δ hδ' ↦ ?_)
  have hδ := hδ'.1
  have key (m : ℕ) : ∀ ψ, IsNonnegSquareIntegrable n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ≤ lo + m * δ) →
      F ψ ≤ C * δ * ∫ x, ψ x ∂n := by
    induction m with
    | zero =>
      intro ψ hψ hsup
      refine hloc δ hδ' lo ⟨le_rfl, hlo⟩ ψ hψ ?_
      filter_upwards [hs, hsup] with x hx h0 hSideCondition
      exact ⟨by linarith [hx.1], by simpa using h0 hSideCondition⟩
    | succ m ih =>
      intro ψ hψ hsup
      have hS : MeasurableSet (Iic (lo + m * δ)) := measurableSet_Iic
      have h1 := ih _ (hψ.nonneg_memLp_indicator hS) (ae_of_all _ fun x hx ↦ (indicator_apply_ne_zero.1 hx).1)
      have h2 := hloc δ hδ' (min (lo + (m + 1) * δ) hi)
        ⟨le_min (le_add_of_nonneg_right (by positivity)) hlo, min_le_right _ _⟩ _
        (hψ.nonneg_memLp_indicator hS.compl) (by
          filter_upwards [hs, hsup] with x hx h0 hSideCondition
          obtain ⟨hxS, hSideCondition⟩ := indicator_apply_ne_zero.1 hSideCondition
          exact ⟨by linarith [min_le_left (lo + (m + 1) * δ) hi, not_le.1 hxS],
            le_min (by simpa using h0 hSideCondition) hx.2⟩)
      have := hAdditivityLaw _ _ _ (hψ.nonneg_memLp_indicator hS) (hψ.nonneg_memLp_indicator hS.compl) hψ
        fun x ↦ (indicator_self_add_compl_apply _ ψ x).symm
      simp only [integral_indicator hS, integral_indicator hS.compl] at h1 h2
      rw [← integral_add_compl hS hψ.integrable_of_moment_or_weight]
      linarith
  obtain ⟨m, hm⟩ := exists_nat_ge ((hi - lo) / δ)
  exact key m ψ hψ (hs.mono fun x hx _ ↦ by linarith [hx.2, (div_le_iff₀ hδ).1 hm])

end Shukta.NonnegativeLp
end
end
@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace Shukta.GaussianExcessLaw
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

open SubspaceSystem in
/-- Rewrites a rational matrix subspace combination as an integer matrix combination after dropping zero terms. -/
private theorem clear_rat_matrix_denominators_subspace (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : RankedSubspaceSystem.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → Sub.matrixSupSubspace v (fun k ↦ (a k).elim ⊤ (filtrationStepFamily y)) =
        matrixSpanSubspace v' fun k ↦ (a' k).elim ⊤ (filtrationStepFamily fun a ↦ y a.1) := by
  classical
  obtain ⟨w, hw⟩ := exists_int_matrix_same_span.{u} v
  let a' : κ → Option ({a // ¬Z a} × ℝ) := fun k ↦
    (a k).bind fun p ↦ if h : Z p.1 then none else some (⟨p.1, h⟩, p.2)
  refine ⟨Matrix.of fun j k ↦ if (a k).elim False fun p ↦ Z p.1 ∧ 0 < p.2 then 0 else w j k,
    a', fun P y hy ↦ ?_⟩
  rw [hw, matrixSpanSubspace_eq_matrixSup]
  unfold Sub.matrixSupSubspace
  refine Finset.sup_congr rfl fun k _ ↦ ?_
  rcases hk : a k with _ | ⟨b, t⟩
  · simp [a', hk, castIntMatrix]
  rcases le_or_gt t 0 with ht | ht <;> by_cases hb : Z b <;>
    simp [a', hk, hb, ht, not_lt.2, not_le.2, filtrationStepFamily, hy b, ValuedFiltration.zero_filtration_step, Sub.localFiltrationBoxDefect, castIntMatrix,
      show Matrix.of (fun (_ : ρ) (_ : Unit) ↦ (0 : ℚ)) = 0 from rfl]

open RankedSubspaceSystem in
/-- Deduces convergence of rational matrix subspace ranks from convergence of integer matrix degrees. -/
theorem tendsto_rat_matrix_rank_of_int_degree {I} (l : Filter I) (M : I → RankedSubspaceSystem.{u} ℚ) (hM : ∀ i, (M i).totalValuation = 1)
    (y : ∀ i, A → (M i).F) (N : RankedSubspaceSystem.{u} ℚ) (hN : N.totalValuation = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (hAtomlessLaw : ∀ a, ¬Z a → ∀ b, (z a).slopeMeasure {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      HasStdBasisCols v → Tendsto (fun i ↦ matrixFiltrationDegree v (fun k ↦ y i (a k)) β) l (𝓝 (matrixFiltrationDegree v (fun k ↦ z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i ↦ subspaceRank (M := M i) (SubspaceSystem.Sub.matrixSupSubspace v fun k ↦ (a k).elim ⊤ (filtrationStepFamily (y i)))) l
      (𝓝 (subspaceRank (M := N) (SubspaceSystem.Sub.matrixSupSubspace v fun k ↦ (a k).elim ⊤ (filtrationStepFamily z)))) := by
  obtain ⟨v', a', hs⟩ := clear_rat_matrix_denominators_subspace.{u} Z v a
  rw [hs N z hz]
  refine (tendsto_matrixSpan_rank_of_degree l M hM (fun i (b : {a // ¬Z a}) ↦ y i b.1) N hN (fun b ↦ z b.1) (fun b ↦ hAtomlessLaw b.1 b.2) ?_ v' a').congr
    fun i ↦ by rw [hs (M i) (y i) (hy i)]
  intro ρ' κ' _ _ _ w c β hw
  convert h w (fun k ↦ (c k).elim a₀ Subtype.val) β hw using 3 <;>
    funext k <;> cases c k <;> simp [hy, hz, h₀]

open RankedSubspaceSystem in
theorem int_matrix_degree_map_eq {K} [Field K] {M N : RankedSubspaceSystem.{u} K} {φ : M.toSubspaceSystem.Hom N.toSubspaceSystem} (hφ : IsRankPreservingHom φ)
    (v : Matrix ρ κ ℤ) y β :
    matrixFiltrationDegree v (fun k ↦ mapFiltration φ (hφ Unit) (y k)) β = matrixFiltrationDegree v y β := by
  have e : ∀ U : κ → M.Sub Unit, matrixSpanSubspace v (fun k ↦ φ.app Unit (U k)) = φ.app ρ (matrixSpanSubspace v U) := fun U ↦ by
    simp only [matrixSpanSubspace, hφ.rank_preserving_hom_app_iSup, SubspaceSystem.Hom.subspace_hom_app_vector_image]
  simp only [matrixFiltrationDegree, matrixFiltrationIntegrand, map_filtration_step, e, hφ ρ]

end Shukta.GaussianExcessLaw
end
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [AlphabetFamily N] [DecidableEq N]

namespace IsDegreeRealization
variable {Q : IndexedPartitionFiltration N → Prop} {J : FiltrationFunctional N} {Δ : ℕ → FiltrationFunctional N} {M : RankedSubspaceSystem.{0} ℚ} {F : IndexedPartitionFiltration N → M.F}
  (r : IsDegreeRealization Q J M F) (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ)
open GaussianExcessLaw

include r in
private theorem int_matrix_degree_eq_val {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}
    (statusFlagWeight : HasStdBasisCols v) {x : κ → IndexedPartitionFiltration N} (hx : ∀ i, Q (x i)) β :
    matrixFiltrationDegree v (fun i ↦ F (x i)) β = J ⟨v, x, β⟩ := by
  rw [← r.deg (⟨v, x, β⟩ : FiltrationMatrixInput N ρ κ) ⟨hx, statusFlagWeight⟩, integralDegreeFunctional_eq_degree]

open FiltrationMatrixInput in
include r h in
private theorem slope_moment_zero {x} (hx : Q x) : (F x).slopeMoment = 0 := by
  have e := h.degree_bounds_at_two_thousand.diag (fun _ : Unit ↦ x) (fun _ ↦ 0) fun _ ↦ hx
  rw [← r.deg (diagonalEmbedding (fun _ : Unit ↦ x) fun _ ↦ 0) ⟨fun _ ↦ hx, fun j ↦ ⟨j, fun j' ↦ by simp [diagonalEmbedding]⟩⟩, integralDegreeFunctional_eq_degree] at e
  simpa [diagonalEmbedding, matrixFiltrationDegree_one_eq_sum r.mass] using e

include r hQ h
open ValuedFiltration in
/-- Expresses the two-variable valuation as the shift plus the joint measure excess integral. -/
theorem pair_val_eq_shift_add_excess_integral {x x'} (hx : Q x) (hx' : Q x') ϑ :
    J (FiltrationMatrixInput.commonRefinement x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂jointSlopeMeasure (F x) (F x') := by
  have hm : (jointSlopeMeasure (F x) (F x')).real Set.univ = 1 := by rw [joint_slope_measure_real_univ]; exact r.mass
  have i₂ := integrable_snd_joint_slope_measure (F x) (F x')
  calc J (FiltrationMatrixInput.commonRefinement x x' ϑ) = matrixFiltrationDegree (fun _ _ ↦ 1) (fun b ↦ if b = true then F x' else F x)
        (fun b ↦ if b = true then ϑ else 0) := by
        rw [← r.deg (FiltrationMatrixInput.commonRefinement x x' ϑ) ⟨fun b ↦ by cases b <;> simpa [FiltrationMatrixInput.commonRefinement],
          fun _ ↦ ⟨true, fun _ ↦ by simp [FiltrationMatrixInput.commonRefinement]⟩⟩, integralDegreeFunctional_eq_degree]
        congr 1
        funext b
        cases b <;> rfl
    _ = ∫ p, (p.2 + ϑ + max (p.1 - p.2 - ϑ) 0) ∂jointSlopeMeasure (F x) (F x') := by
        rw [matrixFiltrationDegree_pair_eq_max r.mass]
        refine integral_congr_ae (.of_forall fun p ↦
          show max p.1 (p.2 + ϑ) = p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 from ?_)
        rw [← max_add_add_left]
        congr 1 <;> ring
    _ = _ := by
        have i₁ : Integrable (fun p : ℝ × ℝ ↦ p.2 + ϑ) (jointSlopeMeasure (F x) (F x')) :=
          i₂.add (integrable_const ϑ)
        have i₃ : Integrable (fun p : ℝ × ℝ ↦ max (p.1 - p.2 - ϑ) 0) (jointSlopeMeasure (F x) (F x')) :=
          ((((memLp_fst_joint_slope_measure _ _).sub (memLp_snd_joint_slope_measure _ _)).integrable one_le_two).sub
            (integrable_const ϑ)).pos_part
        rw [integral_add i₁ i₃, integral_add i₂ (integrable_const ϑ), integral_const, hm,
          ← slope_moment_eq_integral_snd, slope_moment_zero r h hx', one_smul, zero_add]

private theorem realization_law_eq_gaussian {x} (hx : Q x) :
    (F x).slopeMeasure = (ProbabilityTheory.gaussianReal 0 1).map fun z ↦ x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine filtration_law_eq_gaussian_of_excess fun ϑ ↦ ?_
  have e := h.pair I x IndexedPartitionFiltration.inducedConstruction ϑ hx hQ.zero hI.isChainCompatible_zeroFiltration
  rw [pair_val_eq_shift_add_excess_integral r hQ h hx hQ.zero, hI.l2Dist_zeroFiltration_eq_norm, r.zero, excess_integral_pair_zero_eq] at e
  linarith

theorem realization_step_rank_eq_gaussian {x} (hx : Q x) b : RankedSubspaceSystem.subspaceRank ((F x).step b) = gaussianTailProb x.norm b := by
  rw [← RankedSubspaceSystem.lattice_val_eq_subspace_rank, ← ValuedFiltration.slope_measure_real_Ici, realization_law_eq_gaussian r hQ h hx, gaussian_map_mul_tail_eq]
theorem realization_measure_singleton_zero {x} (hx : Q x) (h0 : x ≠ IndexedPartitionFiltration.inducedConstruction) b : (F x).slopeMeasure {b} = 0 := by
  rw [realization_law_eq_gaussian r hQ h hx]
  exact gaussian_map_mul_singleton_zero (fun e ↦ h0 ((hQ.plus hx).norm_eq_zero_iff_eq_zeroFiltration.1 e)) b
open ValuedFiltration FiltrationMatrixInput Set in
theorem dist_sq_eq_norm_sq_sub_pairing {x x'} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ ↦ (J (commonRefinement x x' ϑ) - ϑ) + (J (commonRefinement x' x ϑ) - ϑ)) (Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, ((J (commonRefinement x x' ϑ) - ϑ) + (J (commonRefinement x' x ϑ) - ϑ)) := by
  have e : EqOn (fun ϑ ↦ (J (commonRefinement x x' ϑ) - ϑ) + (J (commonRefinement x' x ϑ) - ϑ))
      (fun ϑ ↦ local_scalar_map_eq_valuation_shift (F x) (F x') ϑ + local_scalar_map_eq_valuation_shift (F x') (F x) ϑ) (Ioi 0) := fun ϑ hStepNonneg ↦ by
    simp only [pair_val_eq_shift_add_excess_integral r hQ h hx hx', pair_val_eq_shift_add_excess_integral r hQ h hx' hx, shift_loss_eq_integral_excess _ _ _ (le_of_lt hStepNonneg), add_sub_cancel_left]
  refine ⟨((integrableOn_shift_loss_pos (F x) (F x')).add (integrableOn_shift_loss_pos (F x') (F x))).congr_fun e.symm measurableSet_Ioi, ?_⟩
  have nn : 0 ≤ ∫ ϑ in Ioi 0, (local_scalar_map_eq_valuation_shift (F x) (F x') ϑ + local_scalar_map_eq_valuation_shift (F x') (F x) ϑ) :=
    integral_nonneg fun _ ↦ add_nonneg (integral_nonneg fun _ ↦ ContinuousValuedLattice.rel_nonneg _ _)
      (integral_nonneg fun _ ↦ ContinuousValuedLattice.rel_nonneg _ _)
  rw [setIntegral_congr_fun measurableSet_Ioi e, dist_eq_sqrt_integrated_shift_loss,
    Real.sq_sqrt (mul_nonneg zero_le_two nn)]
theorem pair_val_zero_le_dist {x x'} (hx : Q x) (hx' : Q x') : J (FiltrationMatrixInput.commonRefinement x x' 0) ≤ dist (F x) (F x') := by
  simp only [pair_val_eq_shift_add_excess_integral r hQ h hx hx', zero_add, sub_zero, ValuedFiltration.integral_pos_slope_sub_eq_integral_rel]
  exact ValuedFiltration.integral_rel_le_dist_of_val_one (L := M.Sub Unit) r.mass _ _
open IndexedPartitionFiltration in
/-- The filtration distance between compatible inputs equals their entropy-chain distance. -/
theorem dist_realization_eq_chain_dist {I : Finset N} {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (hc : IsChainCompatible I x x') :
    dist (F x) (F x') = filtrationL2Dist I x x' := by
  have sym : filtrationL2Dist I x' x = filtrationL2Dist I x x' := by
    simp only [filtrationL2Dist, ← neg_sub (x.exists_level_extension_gadget I _), neg_sq]
  have d := (dist_sq_eq_norm_sq_sub_pairing r hQ h hx hx').2
  simp only [fun ϑ ↦ h.pair I x x' ϑ hx hx' hc, fun ϑ ↦ h.pair I x' x ϑ hx' hx hc.symm, sym, add_sub_cancel_left] at d
  rw [integral_gaussianExcess_eq_sq] at d
  exact (pow_left_inj₀ dist_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 d
theorem degree_realization_endpoint_identity {x} (hx : Q x) : (F x).slopeMoment = 0 ∧ radialNorm (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine ⟨slope_moment_zero r h hx, ?_⟩
  rw [radialNorm, ← r.zero, dist_realization_eq_chain_dist r hQ h hx hQ.zero hI.isChainCompatible_zeroFiltration, hI.l2Dist_zeroFiltration_eq_norm]
theorem realization_scale_eq_smul {x} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.scaleFiltration ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hRatePos := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hs := hQ.scale hx hRatePos
  have s₁ : x.scaleFiltration 1 = x := funext fun t ↦ by simp [IndexedPartitionFiltration.scaleFiltration]
  have c := hI.isChainCompatible_scale_pair hRatePos one_pos
  have d := hI.l2Dist_scale_pair_eq_abs_sub_mul hRatePos one_pos
  rw [s₁] at c d
  refine eq_smul_of_norm_and_dist ?_ ?_
  · rw [(degree_realization_endpoint_identity r hQ h hs).2, (degree_realization_endpoint_identity r hQ h hx).2, (hQ.plus hx).norm_scale_eq_mul hRatePos]
  · rw [dist_realization_eq_chain_dist r hQ h hs hx c, d, (degree_realization_endpoint_identity r hQ h hx).2]
open IndexedPartitionFiltration in
/-- Convergence of integer matrix degrees implies convergence of ranks for arbitrary subspace terms. -/
theorem tendsto_term_eval_rank {I : Type*} (l : Filter I) (Q' : IndexedPartitionFiltration N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' inducedConstruction)
    (M' : I → RankedSubspaceSystem.{0} ℚ) (hM' : ∀ i, (M' i).totalValuation = 1) (F' : ∀ i, IndexedPartitionFiltration N → (M' i).F)
    (h0 : ∀ i, F' i inducedConstruction = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ), s.IsAdmissibleInput Q' →
      Tendsto (fun i ↦ integralDegreeFunctional (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : SubspaceTerm ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i ↦ RankedSubspaceSystem.subspaceRank (M := M' i) (w.eval (indexedStepFamily Q' (F' i)))) l
      (𝓝 (RankedSubspaceSystem.subspaceRank (M := M) (w.eval (indexedStepFamily Q' F)))) := by
  refine SubspaceTerm.tendsto_subspaceTerm_rank l M' _ M _ (fun v a ↦ ?_) w
  refine tendsto_rat_matrix_rank_of_int_degree l M' hM' (fun i (c : {x // Q' x}) ↦ F' i c.1) M r.mass
    (fun c ↦ F c.1) (fun c ↦ c.1 = inducedConstruction) (a₀ := ⟨inducedConstruction, z⟩) rfl
    (fun i c (hc : c.1 = _) ↦ hc ▸ h0 i)
    (fun c (hc : c.1 = _) ↦ hc ▸ r.zero)
    (fun c hc b ↦ realization_measure_singleton_zero r hQ h (le _ c.2) hc b) (fun v a β statusFlagWeight ↦ ?_) v a
  simpa only [integralDegreeFunctional_eq_degree, ← int_matrix_degree_eq_val r statusFlagWeight (fun k ↦ le _ (a k).2) β] using lim ⟨v, fun k ↦ (a k).1, β⟩ ⟨fun k ↦ (a k).2, statusFlagWeight⟩

open IndexedPartitionFiltration RankedSubspaceSystem SubspaceSystem.Sub in
private theorem rat_option_rank_eq_of_int_val_eq {idxType : Type} (x x' : idxType → IndexedPartitionFiltration N) (hx : ∀ a, Q (x a))
    (hx' : ∀ a, Q (x' a)) {a₀ : idxType} (z : x a₀ = inducedConstruction)
    (z' : ∀ a, x a = inducedConstruction → x' a = inducedConstruction)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → idxType)
      (β : κ → ℝ), HasStdBasisCols v → J ⟨v, fun i ↦ x' (a i), β⟩ = J ⟨v, fun i ↦ x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (idxType × ℝ)) :
    subspaceRank (M := M) (matrixSupSubspace v fun i ↦ (a i).elim ⊤ (filtrationStepFamily fun c ↦ F (x' c))) =
      subspaceRank (M := M) (matrixSupSubspace v fun i ↦ (a i).elim ⊤ (filtrationStepFamily fun c ↦ F (x c))) := by
  refine tendsto_nhds_unique tendsto_const_nhds (tendsto_rat_matrix_rank_of_int_degree (⊤ : Filter Unit)
    (fun _ ↦ M) (fun _ ↦ r.mass) (fun _ c ↦ F (x' c)) M r.mass (fun c ↦ F (x c))
    (fun c ↦ x c = inducedConstruction) z
    (fun _ c hc ↦ show F (x' c) = 0 by rw [z' c hc, r.zero])
    (fun c hc ↦ hc ▸ r.zero)
    (fun c hc b ↦ realization_measure_singleton_zero r hQ h (hx c) hc b) (fun v a β statusFlagWeight ↦ ?_) v a)
  simp only [int_matrix_degree_eq_val r statusFlagWeight (fun k ↦ hx' (a k)), int_matrix_degree_eq_val r statusFlagWeight (fun k ↦ hx (a k)), e v a β statusFlagWeight]
  exact tendsto_const_nhds

open IndexedPartitionFiltration in
/-- Equal integer matrix valuations imply equal rational matrix subspace ranks. -/
theorem rat_matrix_rank_eq_of_int_val_eq {idxType : Type} (x x' : idxType → IndexedPartitionFiltration N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = inducedConstruction ∧ x' a = inducedConstruction) (z' : ∀ a, x a = inducedConstruction ↔ x' a = inducedConstruction)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → idxType) (β : κ → ℝ),
      HasStdBasisCols v → J ⟨v, fun i ↦ x' (a i), β⟩ = J ⟨v, fun i ↦ x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → idxType) (b : κ → ℝ) :
    RankedSubspaceSystem.subspaceRank (M := M) (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ (F (x' (a i))).step (b i)) =
      RankedSubspaceSystem.subspaceRank (M := M) (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ (F (x (a i))).step (b i)) := by
  obtain ⟨a₀, h₀, -⟩ := z
  exact rat_option_rank_eq_of_int_val_eq r hQ h x x' hx hx' h₀ (fun c ↦ (z' c).1) e v fun i ↦ some (a i, b i)
open RankedSubspaceSystem Set in
theorem action_commutes_with_map : ∃ (M' : RankedSubspaceSystem.{0} ℚ) (F' : IndexedPartitionFiltration N → M'.F), IsDegreeRealization Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.generatedSubspaceClosure (stepSubspaceImage Q F') ι = univ := by
  classical
  let φ := mapFiltration (M.generatedSubsystemInclusion (stepSubspaceImage Q F)) (generated_inclusion_preserves_rank Unit)
  have mem : ∀ x, Q x → F x ∈ range φ := fun x hx ↦ by
    rw [range_generated_filtration_map]
    exact fun a ↦ generated_mem_generated_closure (.gen ⟨x, a, hx, rfl⟩)
  let F' := fun x ↦ if hx : Q x then (mem x hx).choose else 0
  have hF' : ∀ x, Q x → φ (F' x) = F x := fun x hx ↦ by
    simpa only [F', hx, ↓reduceDIte] using (mem x hx).choose_spec
  refine ⟨_, F', ⟨generated_inclusion_preserves_rank.totalValuation.symm.trans r.mass, ?_, fun s hs ↦ ?_⟩, fun ι _ ↦ ?_⟩
  · exact (isometry_map_filtration _ _).injective ((hF' _ hQ.zero).trans (r.zero.trans (map_filtration_zero _ _).symm))
  · rw [← r.deg s hs, integralDegreeFunctional_eq_degree, integralDegreeFunctional_eq_degree,
      ← int_matrix_degree_map_eq generated_inclusion_preserves_rank s.v (fun i ↦ F' (s.x i)) s.β]
    exact congrArg (matrixFiltrationDegree s.v · s.β) (funext fun i ↦ hF' _ (hs.1 i))
  · refine eq_univ_of_univ_subset ?_
    rw [← generated_subsystem_closure_eq_univ (𝒰 := stepSubspaceImage Q F) (ι := ι)]
    refine generatedSubspaceClosure.mono fun U hU ↦ generated_mem_generated_closure (.gen ?_)
    obtain ⟨x, a, hx, e⟩ := hU
    refine ⟨x, a, hx, generated_inclusion_preserves_rank.injective_app_of_rank_preserving ?_⟩
    rw [e, ← hF' x hx, map_filtration_step]
open Set in
theorem exists_equivariant_group_action (gen : ∀ (ι : Type) [Fintype ι], M.generatedSubspaceClosure (stepSubspaceImage Q F) ι = univ) :
    ∃ a : SubspaceSystem.SubspaceSystemAction (finiteRenamingGroup N) M.toSubspaceSystem,
      (∀ g ι [Fintype ι] (S : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := M) ((a.hom g).app ι S) = RankedSubspaceSystem.subspaceRank S) ∧
      ∀ (g : finiteRenamingGroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (finiteRenamingGroup N) ({x // Q x} × ℝ) :=
    { smul := fun g p ↦ (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have cellGradeIndices : range (indexedStepFamily Q F) = stepSubspaceImage Q F := ext fun U ↦
    ⟨fun ⟨p, e⟩ ↦ ⟨p.1.1, p.2, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ ↦ ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨b, hb⟩ := RankedSubspaceSystem.exists_equivariant_group_action (G := finiteRenamingGroup N) M (indexedStepFamily Q F)
      (fun ι _ ↦ by rw [cellGradeIndices]; exact gen ι) (by
    intro g ι κ _ _ a t
    rw [← RankedSubspaceSystem.matrixSupSubspace_eq_iSup, ← RankedSubspaceSystem.matrixSupSubspace_eq_iSup]
    exact (rat_option_rank_eq_of_int_val_eq r hQ h (fun c : {x // Q x} ↦ c.1) (fun c ↦ c.1.move g.1)
      (fun c ↦ c.2) (fun c ↦ hQ.move c.2 g.2) (a₀ := ⟨IndexedPartitionFiltration.inducedConstruction, hQ.zero⟩) rfl
      (fun c (hc : c.1 = _) ↦ show c.1.move g.1 = _ by rw [hc, IndexedPartitionFiltration.zeroFiltration_move_eq])
      (fun v a' β statusFlagWeight ↦ h.degree_bounds_at_two_thousand.move ⟨v, fun i ↦ (a' i).1, β⟩ g.1 ⟨fun i ↦ (a' i).2, statusFlagWeight⟩ g.2)
      t a).symm)
  exact ⟨b.toSubspaceSystemAction, b.subspaceRank, fun g x c hx ↦ hb g (⟨x, hx⟩, c)⟩
end IsDegreeRealization

structure LocalSubspaceRealization (Q : IndexedPartitionFiltration N → Prop) (f : FiltrationFunctional N) where
  T : ClosedSubspaceSystem
  U : IndexedPartitionFiltration N → T.Sub Unit
  U_zero : U IndexedPartitionFiltration.inducedConstruction = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.toShiftedLatticeSystem.DigitFiltrationRelations fun p : {x // Q x} × ℝ ↦ T.approx_tensor_pow p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ), s.IsAdmissibleInput Q →
    T.toShiftedLatticeSystem.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace s.v fun i ↦ T.approx_tensor_pow (-s.β i) (U (s.x i))) = f s

structure IsDominatedLocalValuation (Q : IndexedPartitionFiltration N → Prop) (J f : FiltrationFunctional N) : Prop where
  degree_bounds_at_two_thousand : UniformDegreeEstimates Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ), s.IsAdmissibleInput Q → f s ≤ J s

variable {Q : IndexedPartitionFiltration N → Prop} {J f : FiltrationFunctional N} {Δ : ℕ → FiltrationFunctional N}
theorem IsGaussianDegreeSystem.densitySubgraph (h : IsGaussianDegreeSystem Q J Δ) : IsDominatedLocalValuation Q J J :=
  ⟨h.degree_bounds_at_two_thousand, fun _ _ ↦ le_rfl⟩
theorem IsGaussianDegreeSystem.isDominatedLocalValuation_prime (h : IsGaussianDegreeSystem Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : IsDominatedLocalValuation Q J (Δ ℓ) :=
  ⟨h.primeDefectBounds.degree_bounds_at_two_thousand ℓ hℓ, h.primeDefectBounds.le ℓ hℓ⟩
/-- Predicate that a valuation matches the Gaussian excess formula on compatible pairs. -/
def HasGaussianPairFormula (Q : IndexedPartitionFiltration N → Prop) (f : FiltrationFunctional N) :=
  ∀ (I : Finset N) (x x' : IndexedPartitionFiltration N) (ϑ : ℝ), Q x → Q x' → IndexedPartitionFiltration.IsChainCompatible I x x' →
    f (FiltrationMatrixInput.commonRefinement x x' ϑ) = ϑ + gaussianExcessIntegral (IndexedPartitionFiltration.filtrationL2Dist I x x') ϑ

namespace LocalSubspaceRealization
variable (R : LocalSubspaceRealization Q f)
/-- Approximating unit subspace obtained by intersecting the base lattice with an exponentially scaled shift. -/
def approxStep (x : IndexedPartitionFiltration N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.approx_tensor_pow (Real.exp t * β) (R.U (x.scaleFiltration (Real.exp t)))
def upperRayWithBot (x : IndexedPartitionFiltration N) β := R.T.closedInf (Set.range (R.approxStep x β))
/-- Integer matrix subspace combination evaluated at level-shifted filtration steps. -/
def levelSubspace {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  SubspaceSystem.Sub.matrixSupSubspace s.v fun i ↦ R.upperRayWithBot (s.x i) (b - s.β i)

end LocalSubspaceRealization

end Shukta
end
end
end
@[expose] public section

open Filter Topology Matrix
open scoped ENNReal
noncomputable section
namespace Shukta

variable {N : Type} [AlphabetFamily N] {Q : IndexedPartitionFiltration N → Prop} {J f : FiltrationFunctional N} {Δ : ℕ → FiltrationFunctional N}
  {ρ κ ρ' κ' : Type}

namespace FiltrationMatrixInput
def truncateAtLevel [DecidableEq ρ] (s : FiltrationMatrixInput N ρ κ) (φ : ℝ) : FiltrationMatrixInput N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ ↦ IndexedPartitionFiltration.inducedConstruction, Sum.elim s.β fun _ ↦ -φ⟩
/-- Two-column integer matrix valuation input combining two partition inputs and two shifts. -/
def pairInput (x : IndexedPartitionFiltration N) (β : ℝ) (x' : IndexedPartitionFiltration N) (β' : ℝ) : FiltrationMatrixInput N Unit Bool :=
  ⟨of fun _ _ ↦ 1, fun b ↦ if b then x' else x, fun b ↦ if b then β' else β⟩

theorem cutoff_input_valid [DecidableEq ρ] {s : FiltrationMatrixInput N ρ κ} (hz : Q IndexedPartitionFiltration.inducedConstruction) (hx : ∀ i, Q (s.x i)) φ :
    (s.truncateAtLevel φ).IsAdmissibleInput Q :=
  ⟨fun i ↦ Sum.rec hx (fun _ ↦ hz) i, fun j ↦ ⟨.inr j, fun _ ↦ one_apply⟩⟩
theorem pairInput_valid {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (pairInput x β x' β').IsAdmissibleInput Q :=
  ⟨fun b ↦ Bool.rec hx hx' b, fun _ ↦ ⟨false, fun _ ↦ rfl⟩⟩
theorem diag_input_valid [DecidableEq ρ] {x : ρ → IndexedPartitionFiltration N} (hx : ∀ j, Q (x j)) β : (diagonalEmbedding x β).IsAdmissibleInput Q :=
  ⟨hx, fun j ↦ ⟨j, fun _ ↦ one_apply⟩⟩
theorem IsAdmissibleInput.initialIndicatorProfile [DecidableEq ρ] [DecidableEq ρ'] {s : FiltrationMatrixInput N ρ κ} {s' : FiltrationMatrixInput N ρ' κ'} (h : s.IsAdmissibleInput Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.initialIndicatorProfile u s').IsAdmissibleInput Q :=
  ⟨fun i ↦ Sum.rec h.1 h' i, fun
    | .inl j => (h.2 j).imp' Sum.inl fun i hi ↦ by rintro (j' | j') <;> simp [FiltrationMatrixInput.initialIndicatorProfile, hi]
    | .inr j => (hu j).imp' Sum.inr fun i hi ↦ by rintro (j' | j') <;> simp [FiltrationMatrixInput.initialIndicatorProfile, hi]⟩
theorem IsAdmissibleInput.joinVal [DecidableEq ρ] [DecidableEq ρ'] {s : FiltrationMatrixInput N ρ κ} {s' : FiltrationMatrixInput N ρ' κ'} (h : s.IsAdmissibleInput Q)
    (h' : s'.IsAdmissibleInput Q) : (s.joinVal s').IsAdmissibleInput Q :=
  h.initialIndicatorProfile h'.1 fun j ↦ (h'.2 j).imp fun _ hi ↦ ⟨hi, fun _ ↦ rfl⟩
end FiltrationMatrixInput

namespace UniformDegreeEstimates
variable (h : UniformDegreeEstimates Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

/-- Monotonicity of a valuation under row permutation, column reindexing, and shift decrease. -/
theorem val_le_of_relabel_le {s : FiltrationMatrixInput N ρ κ} {s' : FiltrationMatrixInput N ρ' κ'} (hs : s.IsAdmissibleInput Q) (hs' : s'.IsAdmissibleInput Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (statusFlagWeight : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  classical
  refine h.mono s s' ((1 : Matrix ρ ρ ℤ).submatrix e (Equiv.refl ρ))
    ((1 : Matrix ρ ρ ℤ).submatrix (Equiv.refl ρ) e) (of fun k i ↦ if c i = k then 1 else 0) hs hs'
        ?_ ?_ ?_ ?_
  iterate 2 (rw [submatrix_mul_equiv, mul_one]; exact submatrix_one_equiv _)
  · ext j i; simp [mul_apply, one_apply, statusFlagWeight]
  · intro k i hq
    obtain rfl : c i = k := by simpa using hq
    exact ⟨(hx i).symm, hβ i⟩

theorem val_eq_of_relabel_equiv {s : FiltrationMatrixInput N ρ κ} {s' : FiltrationMatrixInput N ρ' κ'} (hs : s.IsAdmissibleInput Q) (hs' : s'.IsAdmissibleInput Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (statusFlagWeight : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.val_le_of_relabel_le hs hs' e c statusFlagWeight hx fun i ↦ (hβ i).le)
    (h.val_le_of_relabel_le hs' hs e.symm c.symm (fun j i ↦ by simp [statusFlagWeight]) (fun i ↦ by simp [hx]) fun i ↦ by simp [hβ])

open FiltrationMatrixInput in
theorem pairInput_eq_pair_shift_add {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (pairInput x β x' β') = f (commonRefinement x x' (β' - β)) + β := by
  convert h.raise (commonRefinement x x' (β' - β)) β (pairInput_valid hx hx' 0 _) using 2
  · simp only [pairInput, commonRefinement, withShifts]; congr; funext b; cases b <;> simp
  simp

open FiltrationMatrixInput in
theorem pair_input_comm {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (pairInput x β x' β') = f (pairInput x' β' x β) :=
  h.val_eq_of_relabel_equiv (pairInput_valid hx' hx β' β) (pairInput_valid hx hx' β β') (.refl Unit)
    Equiv.boolNot (fun _ _ ↦ rfl) (fun b ↦ Bool.rec rfl rfl b) fun b ↦ Bool.rec rfl rfl b

open FiltrationMatrixInput in
theorem pairInput_self_eq {x : IndexedPartitionFiltration N} (hx : Q x) (β : ℝ) : f (pairInput x β x β) = β := by
  have hd := diag_input_valid (fun _ : Unit ↦ hx) fun _ ↦ β
  have ht := pairInput_valid hx hx β β
  refine (le_antisymm (h.val_le_of_relabel_le hd ht (.refl Unit) (fun _ ↦ ()) ?_ ?_ ?_)
    (h.val_le_of_relabel_le ht hd (.refl Unit) (fun _ ↦ false) ?_ ?_ ?_)).trans (by simpa using h.diag _ (fun _ : Unit ↦ β) fun _ ↦ hx) <;>
    simp [pairInput, diagonalEmbedding]

open FiltrationMatrixInput in
theorem val_update_col_le_add_pair {s s' : FiltrationMatrixInput N ρ κ} (hs : s.IsAdmissibleInput Q) (hs' : s'.IsAdmissibleInput Q) (i : κ)
    (hv : s'.v = s.v) (hx : ∀ k ≠ i, s'.x k = s.x k) (hβ : ∀ k ≠ i, s'.β k = s.β k) :
    f s' + s.β i ≤ f s + f (pairInput (s.x i) (s.β i) (s'.x i) (s'.β i)) := by
  classical
  set c0 : Matrix ρ Unit ℤ := of fun j _ ↦ s.v j i with hc0
  have hS : (FiltrationMatrixInput.mk (fromCols s.v c0) (Sum.elim s.x fun _ ↦ s'.x i) (Sum.elim s.β fun _ ↦ s'.β i)).IsAdmissibleInput Q :=
    ⟨fun c ↦ Sum.rec hs.1 (fun _ ↦ hs'.1 i) c, fun j ↦ let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa using hk⟩⟩
  have hd := diag_input_valid (fun _ : Unit ↦ hs.1 i) fun _ ↦ s.β i
  have hT := pairInput_valid (hs.1 i) (hs'.1 i) (s.β i) (s'.β i)
  have hB := hd.initialIndicatorProfile hS.1 (u := of fun _ ↦ Sum.elim 0 1) fun j ↦
    let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa using hk, fun _ ↦ rfl⟩
  linarith [h.upperTriangularBound _ _ _ hd hS hB, h.add _ _ hd hS, h.add _ _ hT hs,
    (h.diag (fun _ : Unit ↦ s.x i) (fun _ ↦ s.β i) fun _ ↦ hs.1 i).trans (Fintype.sum_unique _),
    h.val_le_of_relabel_le hS hs' (.refl ρ) (fun k ↦ if k = i then .inr () else .inl k)
      (fun j k ↦ by split_ifs with e <;> simp [e, hv, hc0]) (fun k ↦ by split_ifs with e <;> simp [e, hx])
      fun k ↦ by split_ifs with e <;> simp [e, hβ],
    h.mono _ _ (fromBlocks 1 0 c0 1) (fromBlocks 1 0 (-c0) 1) (of fun a ↦ Sum.elim
      (fun _ ↦ (if a = .inl false then 1 else 0) - if a = .inr i then 1 else 0)
      (Sum.elim (fun k ↦ if a = .inr k then 1 else 0) fun _ ↦ if a = .inl true then 1 else 0)) (hT.joinVal hs) hB
      (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
      (by ext (r | r) (b | b | b) <;> simp [mul_apply, one_apply, Fintype.sum_sum_type, hc0, joinVal, initialIndicatorProfile, diagonalEmbedding, pairInput])
      (by rintro ((⟨⟩ | ⟨⟩) | k) (⟨⟩ | k' | ⟨⟩) hab <;> simp [joinVal, initialIndicatorProfile, diagonalEmbedding, pairInput] at hab ⊢ <;> subst hab <;> simp)]

/-- Bounds the change in a valuation when replacing all columns by a sum of pairwise differences. -/
theorem val_replace_cols_le_add_sum_pair {s : FiltrationMatrixInput N ρ κ} (hs : s.IsAdmissibleInput Q) {x' : κ → IndexedPartitionFiltration N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (FiltrationMatrixInput.pairInput (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  have hB (A : Finset κ) : (FiltrationMatrixInput.mk s.v (fun i ↦ if i ∈ A then x' i else s.x i) fun i ↦ if i ∈ A then β' i else s.β i).IsAdmissibleInput Q :=
    ⟨fun i ↦ by dsimp only; split_ifs; exacts [hx' i, hs.1 i], hs.2⟩
  suffices H : ∀ A : Finset κ, f ⟨s.v, fun i ↦ if i ∈ A then x' i else s.x i, fun i ↦ if i ∈ A then β' i else s.β i⟩ ≤
      f s + ∑ i ∈ A, (f (FiltrationMatrixInput.pairInput (s.x i) (s.β i) (x' i) (β' i)) - s.β i) by simpa using H .univ
  refine fun A ↦ A.induction_on (by simp) fun a A ha ih ↦ ?_
  have := h.val_update_col_le_add_pair (hB A) (hB (insert a A)) a rfl (fun k hk ↦ by simp [hk]) fun k hk ↦ by simp [hk]
  simp only [ha, ↓reduceIte, Finset.mem_insert_self] at this
  rw [Finset.sum_insert ha]
  linarith

theorem le_truncateAtLevel {s : FiltrationMatrixInput N ρ κ} (hz : Q IndexedPartitionFiltration.inducedConstruction) (hs : s.IsAdmissibleInput Q) φ : f s ≤ f (s.truncateAtLevel φ) :=
  h.val_le_of_relabel_le (FiltrationMatrixInput.cutoff_input_valid hz hs.1 φ) hs (.refl ρ) Sum.inl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) fun _ ↦ le_rfl
end UniformDegreeEstimates

section Model
variable [DecidableEq N] (hQ : IsAdmissibleFiltrationClass Q)
include hQ

open IndexedPartitionFiltration FiltrationMatrixInput in
theorem IsAdmissibleFiltrationClass.pair_val_zero_le_dist (hp : ∀ I x x' ϑ, Q x → Q x' → IsChainCompatible I x x' →
      f (commonRefinement x x' ϑ) ≤ ϑ + gaussianExcessIntegral (filtrationL2Dist I x x') ϑ) {x} (hx : Q x) ϑ :
    f (commonRefinement x inducedConstruction ϑ) - ϑ ≤ gaussianExcessIntegral x.norm ϑ ∧
      f (commonRefinement inducedConstruction x ϑ) - ϑ ≤ gaussianExcessIntegral x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hd := hI.l2Dist_zeroFiltration_eq_norm
  have hd' : filtrationL2Dist I inducedConstruction x = x.norm := by
    rw [← hd]; simp only [filtrationL2Dist, sub_sq_comm]
  exact ⟨by linarith [hd ▸ hp I x _ ϑ hx hQ.zero hI.isChainCompatible_zeroFiltration],
    by linarith [hd' ▸ hp I _ x ϑ hQ.zero hx hI.isChainCompatible_zeroFiltration.symm]⟩

variable (h : IsGaussianDegreeSystem Q J Δ) (hf : IsDominatedLocalValuation Q J f)
include h hf
omit hQ in
theorem IsDominatedLocalValuation.dominated_pair_val_le_gaussian (I : Finset N) (x x' : IndexedPartitionFiltration N) ϑ (hx : Q x) (hx' : Q x') (hc : IndexedPartitionFiltration.IsChainCompatible I x x') :
    f (FiltrationMatrixInput.commonRefinement x x' ϑ) ≤ ϑ + gaussianExcessIntegral (IndexedPartitionFiltration.filtrationL2Dist I x x') ϑ :=
  (hf.le _ (FiltrationMatrixInput.pairInput_valid hx hx' 0 ϑ)).trans_eq (h.pair I x x' ϑ hx hx' hc)


/-- Sending the cutoff parameter to infinity recovers the original local valuation. -/
theorem IsDominatedLocalValuation.tendsto_val_cutoff_atTop [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput N ρ κ} (hs : s.IsAdmissibleInput Q) :
    Tendsto (fun φ ↦ f (s.truncateAtLevel φ)) atTop (𝓝 (f s)) := by
  have u := hf.degree_bounds_at_two_thousand
  choose k hk using hs.2
  have hD : (FiltrationMatrixInput.mk (fromCols s.v 1) (Sum.elim s.x (s.x ∘ k)) (Sum.elim s.β (s.β ∘ k))).IsAdmissibleInput Q :=
    ⟨fun c ↦ Sum.rec hs.1 (fun c ↦ hs.1 (k c)) c, fun j ↦ ⟨.inr j, fun _ ↦ one_apply⟩⟩
  have hDs := u.val_le_of_relabel_le hs hD (.refl ρ) (Sum.elim id k) (by rintro j (c | c) <;> simp [hk, one_apply])
    (by rintro (c | c) <;> rfl) (by rintro (c | c) <;> exact le_rfl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun φ ↦ f s + ∑ j, gaussianExcessIntegral (s.x (k j)).norm (s.β (k j) - -φ))
    tendsto_const_nhds (by simpa using tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ ↦
      (tendsto_gaussianExcessIntegral_zero _).comp (tendsto_atTop_add_const_left atTop (s.β (k j)) tendsto_id)))
    (u.le_truncateAtLevel hQ.zero hs) fun φ ↦ (u.val_replace_cols_le_add_sum_pair hD (x' := Sum.elim s.x fun _ ↦ IndexedPartitionFiltration.inducedConstruction)
      (fun c ↦ Sum.rec hs.1 (fun _ ↦ hQ.zero) c) (Sum.elim s.β fun _ ↦ -φ)).trans ?_
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, u.pairInput_self_eq (hs.1 _), sub_self,
    Finset.sum_const_zero, zero_add]
  refine add_le_add hDs (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [u.pair_input_comm (hs.1 _) hQ.zero, u.pairInput_eq_pair_shift_add hQ.zero (hs.1 _)]
  linarith [(hQ.pair_val_zero_le_dist (IsDominatedLocalValuation.dominated_pair_val_le_gaussian h hf) (hs.1 (k j)) (s.β (k j) - -φ)).2]
end Model

/-- An admissible partition input paired with a real shift parameter. -/
structure ShiftedInputEntry (Q : IndexedPartitionFiltration N → Prop) where
  x : IndexedPartitionFiltration N
  mem : Q x
  β : ℝ

namespace ShiftedInputEntry
instance instPreorder : Preorder (ShiftedInputEntry Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
/-- Shifts a valuation input entry or filtration component by a real parameter vector. -/
def shiftBy (ϑ : ℝ) (l : ShiftedInputEntry Q) : ShiftedInputEntry Q := ⟨l.x, l.mem, l.β + ϑ⟩
def presentedSubspaceSystem (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) : FiltrationMatrixInput N ρ κ := ⟨v, fun i ↦ (l i).x, fun i ↦ (l i).β⟩

open Classical in
def extendedFilteredRank (f : FiltrationFunctional N) (φ : ℝ) [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) :=
  f ((presentedSubspaceSystem v l).truncateAtLevel φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem cutoff_val_eq_add_card_mul [DecidableEq ρ] φ (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) :
    extendedFilteredRank f φ v l = f ((presentedSubspaceSystem v l).truncateAtLevel φ) + Fintype.card ρ * φ := by
  unfold extendedFilteredRank; congr!

variable (hz : Q IndexedPartitionFiltration.inducedConstruction) (h : UniformDegreeEstimates Q f)
include hz
theorem cutoff_input_valid [DecidableEq ρ] φ (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q) : ((presentedSubspaceSystem v l).truncateAtLevel φ).IsAdmissibleInput Q :=
  FiltrationMatrixInput.cutoff_input_valid hz (fun i ↦ (l i).mem) φ
include h

theorem val_diag_zero_const_eq [DecidableEq ρ] φ :
    f (FiltrationMatrixInput.diagonalEmbedding (fun _ : ρ ↦ IndexedPartitionFiltration.inducedConstruction) fun _ ↦ -φ) = -(Fintype.card ρ * φ) := by
  simp [h.diag _ _ fun _ ↦ hz]

open FiltrationMatrixInput in
theorem cutoff_block_upper_tri_eq_profile [DecidableEq ρ] [DecidableEq ρ'] φ (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q)
    w (v' : Matrix ρ' κ' ℤ) l' :
    (((presentedSubspaceSystem v l).truncateAtLevel φ).initialIndicatorProfile (fromCols w 0) ((presentedSubspaceSystem v' l').truncateAtLevel φ)).IsAdmissibleInput Q ∧
    f ((presentedSubspaceSystem (fromBlocks v w 0 v') (Sum.elim l l')).truncateAtLevel φ) =
      f (((presentedSubspaceSystem v l).truncateAtLevel φ).initialIndicatorProfile (fromCols w 0) ((presentedSubspaceSystem v' l').truncateAtLevel φ)) := by
  have hb := (cutoff_input_valid hz φ v l).initialIndicatorProfile (u := fromCols w 0) (cutoff_input_valid hz φ v' l').1
    fun j ↦ ⟨.inr j, by simp [truncateAtLevel, one_apply], by simp⟩
  refine ⟨hb, h.val_eq_of_relabel_equiv hb (cutoff_input_valid hz φ _ _) (.refl _) (Equiv.sumSumSumComm κ κ' ρ ρ') ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | i | i) <;> simp [truncateAtLevel, initialIndicatorProfile, presentedSubspaceSystem, one_apply]
  all_goals rintro ((i | i) | i | i) <;> rfl

end ShiftedInputEntry

open FiltrationMatrixInput in
theorem UniformDegreeEstimates.shift_le_pair_val (h : UniformDegreeEstimates Q f) {x x'} (hx : Q x) (hx' : Q x') ϑ : ϑ ≤ f (commonRefinement x x' ϑ) := by
  simpa [h.diag _ _ fun _ ↦ hx'] using h.val_le_of_relabel_le (s := commonRefinement x x' ϑ) (pairInput_valid hx hx' 0 ϑ)
    (diag_input_valid (fun _ : Unit ↦ hx') fun _ ↦ ϑ) (.refl _) (fun _ ↦ true) (fun _ _ ↦ by simp [commonRefinement, diagonalEmbedding])
    (fun _ ↦ by simp [commonRefinement, diagonalEmbedding]) fun _ ↦ by simp [commonRefinement, diagonalEmbedding]

variable [DecidableEq N] {Q : IndexedPartitionFiltration N → Prop} {J f : FiltrationFunctional N} {Δ : ℕ → FiltrationFunctional N}
open ShiftedInputEntry FiltrationMatrixInput in
/-- Packages a dominated local valuation into the abstract pre-model structure for realization. -/
def IsDominatedLocalValuation.toLocalPreModel (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) (hf : IsDominatedLocalValuation Q J f) : AbstractShiftProfile (ShiftedInputEntry Q) :=
  have hz := hQ.zero
  have u := hf.1
  { o := ⟨_, hz, 0⟩
    sh := shiftBy
    shift_mono _ _ _ h := And.intro h.1 ((add_le_add_iff_right _).2 h.2)
    shift_add_equiv _ _ _ := ⟨And.intro rfl (add_assoc _ _ _).le, And.intro rfl (add_assoc _ _ _).ge⟩
    shift_zero_le _ := And.intro rfl (add_zero _).le
    le_shift_of_nonneg2 _ h _ := And.intro rfl (le_add_of_nonneg_right h)
    r φ := extendedFilteredRank f φ
    rank_empty_cols_eq_zero φ ρ κ _ _ _ v l := by
      classical
      rw [cutoff_val_eq_add_card_mul, ← u.val_eq_of_relabel_equiv (cutoff_input_valid hz φ v l) (diag_input_valid (fun _ ↦ hz) fun _ : ρ ↦ -φ)
        (.refl ρ) (Equiv.emptySum κ ρ).symm (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), val_diag_zero_const_eq hz u]
      ring
    rank_fromCols_one_shift_eq φ φ' hφ ρ κ _ _ _ v l := by
      have hs := cutoff_input_valid hz φ v l
      have hs' := cutoff_input_valid hz φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ ↦ shiftBy (-φ) ⟨_, hz, 0⟩)
      rw [cutoff_val_eq_add_card_mul, cutoff_val_eq_add_card_mul, le_antisymm (u.val_le_of_relabel_le hs hs' (.refl ρ) (Sum.elim id .inr)
        (by rintro _ ((_ | _) | _) <;> rfl) (by rintro ((_ | _) | _) <;> rfl)
        fun i ↦ by rcases i with (i | i) | i <;> simp [truncateAtLevel, presentedSubspaceSystem, shiftBy, hφ])
        (u.val_le_of_relabel_le hs' hs (.refl ρ) .inl (by rintro _ (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
        fun i ↦ by rcases i with i | i <;> simp [truncateAtLevel, presentedSubspaceSystem, shiftBy])]
      ring
    rank_shift_invariance φ ϑ _ _ _ _ v l := by
      classical
      have e : (presentedSubspaceSystem v fun i ↦ shiftBy ϑ (l i)).truncateAtLevel (φ - ϑ) =
          ((presentedSubspaceSystem v l).truncateAtLevel φ).withShifts fun i ↦ ((presentedSubspaceSystem v l).truncateAtLevel φ).β i + ϑ := by
        simp [truncateAtLevel, presentedSubspaceSystem, shiftBy, withShifts, funext_iff, Sum.forall, neg_add_eq_sub]
      rw [cutoff_val_eq_add_card_mul, cutoff_val_eq_add_card_mul, e, u.raise _ ϑ (cutoff_input_valid hz φ v l)]; ring
    rank_fromBlocks_diag_eq_add φ _ _ _ _ _ _ _ _ v l v' l' := by
      classical
      simp only [cutoff_val_eq_add_card_mul, (cutoff_block_upper_tri_eq_profile hz u φ v l 0 v' l').2, fromCols_zero, ← joinVal.eq_1,
        u.add _ _ (cutoff_input_valid hz φ v l) (cutoff_input_valid hz φ v' l'), Fintype.card_sum]
      push_cast
      ring
    rank_right_mul_le_of_le φ _ _ _ _ _ _ v l q l' hq := by
      classical
      have := u.mono _ _ 1 1 (fromBlocks q 0 0 1) (cutoff_input_valid hz φ v l) (cutoff_input_valid hz φ (v * q) l') (one_mul 1) (one_mul 1)
        (by simp [truncateAtLevel, presentedSubspaceSystem, fromCols_mul_fromBlocks]) ?_
      · simp only [cutoff_val_eq_add_card_mul]; linarith
      rintro (i | i) (i' | i') h
      · exact (hq i i' h).imp Eq.symm id
      all_goals first | exact (h rfl).elim | exact ⟨rfl, le_rfl⟩
    rank_left_mul_le φ ρ ρ' κ _ _ _ p v l := by
      classical
      have hd := diag_input_valid (Q := Q) (fun _ : ρ' ↦ hz) fun _ ↦ -φ
      have hd₀ := diag_input_valid (Q := Q) (fun _ : ρ ↦ hz) fun _ ↦ -φ
      have hs := cutoff_input_valid hz φ v l
      have hs' := cutoff_input_valid hz φ (p * v) l
      have hb := hd₀.initialIndicatorProfile (u := fromCols v 0) hs'.1 fun j ↦ ⟨.inr j, by simp [truncateAtLevel, one_apply], by simp⟩
      have h₁ := u.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
        (fromBlocks (fromRows 0 1) (fromRows (fromCols 1 0) 0) (-p) (fromCols 0 1)) (hs.joinVal hd) hb
        (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
      · have h₂ := u.upperTriangularBound _ (fromCols v 0) _ hd₀ hs' hb
        rw [u.add _ _ hs hd, val_diag_zero_const_eq hz u] at h₁
        rw [u.add _ _ hd₀ hs', val_diag_zero_const_eq hz u] at h₂
        simp only [cutoff_val_eq_add_card_mul]; linarith
      · simp only [joinVal, initialIndicatorProfile, truncateAtLevel, diagonalEmbedding, presentedSubspaceSystem, fromBlocks_multiply]
        ext (j | j) (j' | j' | j') <;> simp [mul_apply, Fintype.sum_sum_type, one_apply]
      · rintro ((k | j) | k) (j' | k' | k') h
        all_goals first | exact ⟨rfl, le_rfl⟩ | exact (h rfl).elim | skip
        obtain rfl | hk := eq_or_ne k k'
        · exact ⟨rfl, le_rfl⟩
        · simp [one_apply_ne hk] at h
    rank_fromBlocks_upper_ge φ _ _ _ _ _ _ _ _ v l w v' l' := by
      classical
      obtain ⟨hb, hw⟩ := cutoff_block_upper_tri_eq_profile hz u φ v l w v' l'
      simp only [cutoff_val_eq_add_card_mul, hw, Fintype.card_sum]
      push_cast
      linarith [u.add _ _ (cutoff_input_valid hz φ v l) (cutoff_input_valid hz φ v' l'),
        u.upperTriangularBound _ (fromCols w 0) _ (cutoff_input_valid hz φ v l) (cutoff_input_valid hz φ v' l') hb]
    tendsto_unit_rank_atBot_zero l := by
      have e φ : extendedFilteredRank f φ (of fun _ _ : Unit ↦ 1) (fun _ ↦ l) =
          f (commonRefinement l.x IndexedPartitionFiltration.inducedConstruction (-φ - l.β)) - (-φ - l.β) := by
        rw [cutoff_val_eq_add_card_mul, u.val_eq_of_relabel_equiv (pairInput_valid l.mem hz l.β (-φ))
          (cutoff_input_valid hz φ (of fun _ _ ↦ 1) fun _ ↦ l) (.refl _) Equiv.boolEquivPUnitSumPUnit.symm (by rintro _ (_ | _) <;> rfl)
          (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl), u.pairInput_eq_pair_shift_add l.mem hz]
        simp
        ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((tendsto_gaussianExcessIntegral_zero l.x.norm).comp
        (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-l.β) tendsto_neg_atBot_atTop))
        (fun φ ↦ (sub_nonneg.2 (u.shift_le_pair_val l.mem hz _)).trans_eq (e φ).symm) fun φ ↦ (e φ).trans_le (hQ.pair_val_zero_le_dist (IsDominatedLocalValuation.dominated_pair_val_le_gaussian h hf) l.mem _).1 }

section
variable {hQ : IsAdmissibleFiltrationClass Q} {h : IsGaussianDegreeSystem Q J Δ} {hf : IsDominatedLocalValuation Q J f} (W : (hf.toLocalPreModel hQ h).Real)

namespace IsDominatedLocalValuation
theorem local_valuation_le_index_defect l : W.U l = W.C.approx_tensor_pow (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.eval_shift_eq]
  exact congrArg W.U (show l = ShiftedInputEntry.shiftBy l.β ⟨l.x, l.mem, 0⟩ by simp [ShiftedInputEntry.shiftBy])

open SubspaceSystem ClosedSubspaceSystem ShiftedInputEntry in
theorem int_matrix_comb_mem_and_degree_eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → ShiftedInputEntry Q)
    (hs : (presentedSubspaceSystem v l).IsAdmissibleInput Q) : Sub.matrixSupSubspace v (fun i ↦ W.U (l i)) ∈ W.C.L ρ ∧
      W.C.integerMatrixDegreeDefect (Sub.matrixSupSubspace v fun i ↦ W.U (l i)) = f (presentedSubspaceSystem v l) := by
  have hvol φ : W.C.integerMatrixDegreeDefect (W.C.truncateAtLevel φ (Sub.matrixSupSubspace v fun i ↦ W.U (l i))) =
      f ((presentedSubspaceSystem v l).truncateAtLevel φ) := by
    rw [W.value]; exact sub_eq_of_eq_add (cutoff_val_eq_add_card_mul φ v l)
  have hL := mem_lattice_of_truncate_defect_bdd (matrixSup_mem_closed v fun i ↦ W.mem (l i)) fun φ ↦
    (hf.1.le_truncateAtLevel hQ.zero hs φ).trans_eq (hvol φ).symm
  exact ⟨hL, tendsto_nhds_unique (tendsto_defect_truncateAtLevel hL) ((tendsto_val_cutoff_atTop hQ h hf hs).congr fun φ ↦ (hvol φ).symm)⟩

open Classical in
/-- Maps admissible partition inputs to unit subspaces and inadmissible ones to bottom. -/
def unitSubspace x := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem unitSubspace_of_mem {x} hx : unitSubspace W x = W.U ⟨x, hx, 0⟩ := dif_pos hx

open ClosedSubspaceSystem in
/-- Builds a LocalSubspaceRealization from a realization of the local pre-model. -/
def toLocalSubspaceRealization : LocalSubspaceRealization Q f where
  T := W.C
  U := unitSubspace W
  U_zero := (unitSubspace_of_mem W hQ.zero).trans W.eval_base_eq
  mem _ hx := unitSubspace_of_mem W hx ▸ W.mem _
  gen := by
    refine ⟨fun p ↦ ?_, fun ι _ S hS ε hε ↦ ?_⟩
    · simp only [unitSubspace_of_mem W p.1.2]
      exact shift_mem_lattice _ (by simpa only [SubspaceSystem.Sub.matrixSup_unit_one_eq] using (int_matrix_comb_mem_and_degree_eq (ρ := Unit) W 1 (fun _ ↦ ⟨p.1.1, p.1.2, 0⟩)
        (FiltrationMatrixInput.diag_input_valid (fun _ ↦ p.1.2) _)).1)
    obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
    obtain ⟨e', hB⟩ := PositiveSubspaceTerm.exists_positiveTerm_subst (U := fun p : ShiftedInputEntry Q × ℝ ↦ W.C.truncateAtLevel p.2 (W.U p.1)) (fun a ↦ by
      obtain ⟨d, hd⟩ := PositiveSubspaceTerm.exists_positiveTerm_sup_unit (fun p : {x // Q x} × ℝ ↦ W.C.approx_tensor_pow p.2 (unitSubspace W p.1.1))
        (⟨a.1.x, a.1.mem⟩, -a.1.β) (⟨_, hQ.zero⟩, a.2)
      refine ⟨d, hd.trans ?_⟩
      dsimp only
      rw [truncateAtLevel, subspace_pow_unit_eq, (unitSubspace_of_mem W hQ.zero).trans W.eval_base_eq, unitSubspace_of_mem W a.1.mem, ← local_valuation_le_index_defect W a.1]) e
    exact ⟨e', hB ▸ he⟩
  value s hs := by
    have e : (fun i ↦ W.C.approx_tensor_pow (-s.β i) (unitSubspace W (s.x i))) = fun i ↦ W.U ⟨s.x i, hs.1 i, s.β i⟩ :=
      funext fun i ↦ by rw [unitSubspace_of_mem W (hs.1 i), local_valuation_le_index_defect W ⟨s.x i, hs.1 i, s.β i⟩]
    rw [e]; exact (int_matrix_comb_mem_and_degree_eq W s.v (fun i ↦ ⟨s.x i, hs.1 i, s.β i⟩) hs).2
end IsDominatedLocalValuation
end

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem smul_eq_self_of_stab [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) := by
  unfold smul; congr!
theorem mem_sub_smul_iff {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp [smul, map, generated_subspace_action_smul_apply]
theorem sub_sup_smul_eq (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q :=
  Subtype.ext (Submodule.map_sup S.1 S'.1 _)
theorem sub_smul_one (S : M.Sub ι) : S.smul 1 = S := subspace_eq_of_mem_iff fun y ↦ by simp [mem_sub_smul_iff]
theorem sub_smul_mul (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p :=
  subspace_eq_of_mem_iff fun y ↦ by simp [mem_sub_smul_iff, mul_smul]
theorem sub_map_smul_comm (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t :=
  subspace_eq_of_mem_iff fun y ↦ by simp [mem_sub_smul_iff]
theorem sub_direct_sum_smul_eq (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.degree_direct_sum_of_generated B).smul q = (S.smul q).degree_direct_sum_of_generated (B.smul q) := by
  classical
  rw [smul_eq_self_of_stab, smul_eq_self_of_stab, smul_eq_self_of_stab, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero, matrix_map_direct_sum_fromBlocks]
theorem sub_pow_smul_eq (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine subspace_eq_of_mem_iff fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_sub_smul_iff.1 hy
    exact mem_subspace_coordinate_power.2 fun i ↦ mem_sub_smul_iff.2 ⟨_, mem_subspace_coordinate_power.1 hx i, rfl⟩
  · choose a ha e using fun i ↦ mem_sub_smul_iff.1 (mem_subspace_coordinate_power.1 hy i)
    exact mem_sub_smul_iff.2 ⟨fun i ↦ a i (), mem_subspace_coordinate_power.2 ha, funext fun i ↦ congrFun (e i) ()⟩
theorem sub_inf_comap_smul_eq [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ pullbackTensorValuation (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.pullbackTensorValuation t).smul q = S.smul q ⊓ (B.smul q).pullbackTensorValuation t := by
  refine subspace_eq_of_mem_iff fun y ↦ ⟨fun hy ↦ ?_, fun ⟨hy, hy'⟩ ↦ ?_⟩
  · obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := mem_sub_smul_iff.1 hy
    exact ⟨mem_sub_smul_iff.2 ⟨x, hx, rfl⟩, mem_sub_smul_iff.2 ⟨_, hx', (map_smul _ q x).symm⟩⟩
  obtain ⟨x, hx, rfl⟩ := mem_sub_smul_iff.1 hy
  obtain ⟨b, hb, e⟩ := mem_sub_smul_iff.1 hy'
  have hz : generated_subspace_action M.W t x - b ∈ (⊥ : M.Sub κ).1 :=
    h ▸ ⟨sub_mem (Submodule.mem_sup_left ⟨x, hx, rfl⟩) (Submodule.mem_sup_right hb), by simp [generated_subspace_action_smul_apply, smul_sub, e]⟩
  exact mem_sub_smul_iff.2 ⟨x, ⟨hx, show generated_subspace_action M.W t x ∈ B.1 from sub_eq_zero.1 (mem_subspace_bot_iff.1 hz) ▸ hb⟩, rfl⟩
theorem le_sup_smul_of_isCoprime {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx ↦ mem_subspace_sup_iff.2 ⟨_, mem_sub_smul_iff.2 ⟨a • x, S.1.smul_mem a hx, rfl⟩, _,
    mem_sub_smul_iff.2 ⟨b • x, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end SubspaceSystem.Sub

namespace ClosedSubspaceSystem
open SubspaceSystem.Sub
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem sub_smul_mem_C (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.map_mem_closed _ _ hS
theorem approx_tensor_pow_smul_comm (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.approx_tensor_pow t (S.smul q) = (T.approx_tensor_pow t S).smul q := shift_map_closed t _ hS
private theorem rel_smul_le_rel (q : ℤ) (X Y : T.Sub ι) : T.rel (X.smul q) (Y.smul q) ≤ T.rel X Y := by
  classical
  rw [smul_eq_self_of_stab, smul_eq_self_of_stab, T.rel_map_map_eq_rel_sup_kernel]; exact T.rel_le_rel_of_right_ge _ le_sup_left

variable (T q t) in
/-- Predicate that a closed subspace transforms integer scalar multiplication into a real shift. -/
structure IsScalarShiftCompat (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.approx_tensor_pow t S

namespace IsScalarShiftCompat
theorem approx_tensor_pow (h : T.IsScalarShiftCompat q t S) (s : ℝ) : T.IsScalarShiftCompat q t (T.approx_tensor_pow s S) :=
  ⟨T.shift_mem_closed s S h.mem, by rw [← approx_tensor_pow_smul_comm s q h.mem, h.eq, ← shift_add_closed _ _ h.mem, ← shift_add_closed _ _ h.mem, add_comm]⟩
theorem join_closed (h : T.IsScalarShiftCompat q t S) (h' : T.IsScalarShiftCompat q t S') : T.IsScalarShiftCompat q t (S ⊔ S') :=
  ⟨(T.C ι).supClosed h.mem h'.mem, by rw [sub_sup_smul_eq, h.eq, h'.eq, shift_sup_closed t h.mem h'.mem]⟩
theorem map (h : T.IsScalarShiftCompat q t S) (g : Matrix κ ι ℤ) : T.IsScalarShiftCompat q t (S.map g) :=
  ⟨T.map_mem_closed g S h.mem, by rw [sub_map_smul_comm, h.eq, shift_map_closed t g h.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.IsScalarShiftCompat q t U) (ι : Type) [Fintype ι] : T.IsScalarShiftCompat q t (U.pow ι) :=
  ⟨coordinate_power_mem_system h.mem, by rw [sub_pow_smul_eq, h.eq, shift_pow_closed t h.mem]⟩

variable (ho : T.IsScalarShiftCompat q t T.o)
include ho
theorem inf_comap_smul_bot_eq_bot [DecidableEq ι] (h : T.IsScalarShiftCompat q t S) : S ⊓ pullbackTensorValuation (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (le_of_forall_le_nat_truncate (T.inf_comap_mem_closed _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ ↦ ?_)
  have hP := (ho.pow ι).approx_tensor_pow φ
  have hA := h.join_closed hP
  have e := T.toRelativeRankSubspaceSystem.rel_eq_rel_map_add_kernel (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.approx_tensor_pow φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← smul_eq_self_of_stab, ← smul_eq_self_of_stab, hA.eq, hP.eq, rel_shift_closed_eq t hA.mem hP.mem] at e
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict ((ENNReal.add_right_inj (rel_ne_top_lattice_closed (truncateAtLevel_mem_lattice_closed φ h.mem) (shift_mem_lattice φ (T.base_pow_mem_lattice ι)))).1 (e.symm.trans (add_zero _).symm))).trans le_sup_right)
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.IsScalarShiftCompat q t (U a)) (e : PositiveSubspaceTerm ℤ A ι) :
    T.IsScalarShiftCompat q t (e.eval U) := by
  classical
  induction e with
  | gen a => exact hU a
  | degree_direct_sum_of_generated e e' ih ih' => exact ⟨T.directSum_mem_closed _ ih.mem _ ih'.mem, by rw [PositiveSubspaceTerm.eval, sub_direct_sum_smul_eq, ih.eq, ih'.eq, shift_directSum_closed t ih.mem ih'.mem]⟩
  | map g _ e ih => exact ih.map g
  | infComapTerm g e e' ih ih' => exact ⟨T.inf_comap_mem_closed g _ ih.mem _ ih'.mem, by rw [PositiveSubspaceTerm.eval, sub_inf_comap_smul_eq g (inf_comap_smul_bot_eq_bot ho ((ih.map g).join_closed ih')), ih.eq, ih'.eq, shift_inf_comap_closed t g ih.mem ih'.mem]⟩
/-- Extends scalar-shift compatibility from generating unit subspaces to all closed subspaces. -/
theorem isScalarShiftCompat_of_mem_C {A : Type} {U : A → T.Sub Unit} (gen : T.DigitFiltrationRelations U) (hU : ∀ a, T.IsScalarShiftCompat q t (U a))
    (hS : S ∈ T.C ι) : T.IsScalarShiftCompat q t S := by
  have L : ∀ {S : T.Sub ι}, S ∈ T.L ι → T.IsScalarShiftCompat q t S := fun {S} hS ↦ by
    have hC := T.lattice_le_closed ι hS
    refine ⟨hC, le_antisymm (T.toCompleteRelativeRankSystem.le_of_rel_le_forall_pos fun ε hε ↦ ?_)
      (T.toCompleteRelativeRankSystem.le_of_rel_le_forall_pos fun ε hε ↦ ?_)⟩ <;> obtain ⟨e, he⟩ := gen.2 ι S hS ε hε <;> have hE := eval ho hU e <;>
      refine (T.rel_triangle_bound _ ((e.eval U).smul q) _).trans ((add_le_add ?_ ?_).trans he.le)
    · exact rel_smul_le_rel q S _
    · rw [hE.eq, rel_shift_closed_eq t hE.mem hC]
    · rw [hE.eq, rel_shift_closed_eq t hC hE.mem]
    · exact rel_smul_le_rel q _ S
  exact ⟨hS, ClosedSystemBasic.eq_of_forall_truncateAtLevel_eq (sub_smul_mem_C q hS) (T.shift_mem_closed t S hS) fun ψ ↦ by
    have hP := (ho.pow ι).approx_tensor_pow (ψ - t)
    have hw := (L (truncateAtLevel_mem_lattice_closed (ψ - t) hS)).eq
    unfold truncateAtLevel at hw ⊢
    rwa [sub_sup_smul_eq, hP.eq, shift_sup_closed t hS hP.mem, ← shift_add_closed _ _ base_pow_mem_closed, add_sub_cancel] at hw⟩
end IsScalarShiftCompat

theorem tendsto_rel_shift_nat_zero (hS : S ∈ T.C ι) φ :
    Tendsto (fun k : ℕ ↦ T.rel (T.approx_tensor_pow k S) (T.approx_tensor_pow φ (T.o.pow ι))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ (truncateAtLevel_mem_lattice_closed 0 hS))
    (fun _ ↦ zero_le) fun _ ↦ le_self_add).comp (tendsto_atTop_add_const_right _ (-φ) tendsto_natCast_atTop_atTop)) (fun _ ↦ zero_le) fun k ↦ ?_
  show _ ≤ T.rel (T.truncateAtLevel 0 S) (T.approx_tensor_pow (-((k : ℝ) + -φ)) (T.o.pow ι))
  rw [show T.approx_tensor_pow φ (T.o.pow ι) = T.approx_tensor_pow k (T.approx_tensor_pow (-((k : ℝ) + -φ)) (T.o.pow ι)) by
    rw [← shift_add_closed _ _ base_pow_mem_closed]; congr 1; ring, rel_shift_closed_eq _ hS (T.shift_mem_closed _ _ base_pow_mem_closed)]
  exact T.rel_le_rel_of_left_le (le_truncateAtLevel 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.approx_tensor_pow 1 S)
include h
theorem sub_smul_prime_pow_eq_shift (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.approx_tensor_pow k S := by
  induction k with
  | zero => simp [sub_smul_one, shift_zero_closed hS]
  | succ k ih =>
    rw [pow_succ', sub_smul_mul, ih, h _ (T.shift_mem_closed _ _ hS), ← shift_add_closed _ _ hS]
    congr 1; push_cast; ring
theorem sub_smul_eq_self_of_isCoprime (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := mem_sub_smul_iff.1 hy; exact S.1.smul_mem q hx) (le_of_forall_le_nat_truncate hS (sub_smul_mem_C q hS) fun φ ↦ T.strict (le_antisymm (ge_of_tendsto' (tendsto_rel_shift_nat_zero hS φ) fun k ↦ ?_) zero_le))
  have := sub_smul_prime_pow_eq_shift h hS k ▸ le_sup_smul_of_isCoprime hq.pow_right S
  exact (T.rel_le_rel_of_left_le this _).trans ((T.rel_sup_sup_le_add _ _ _ _).trans_eq (by rw [T.rel_same_eq_zero, zero_add]))
/-- Deduces the prime shift axiom from integer multiplication matching unit shift on closed subspaces. -/
theorem has_prime_shift_of_smul_eq_shift (hℓ : ℓ.Prime) : T.IsPadicScalingAt ℓ := by
  intro ι _ _ S hS q hq
  have hp := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨r, hr, hnd⟩ := (FiniteMultiplicity.of_prime_left hp hq).exists_eq_pow_mul_and_not_dvd
  rw [← smul_eq_self_of_stab, padicValInt.of_ne_one_ne_zero, ← sub_smul_prime_pow_eq_shift h hS]
  nth_rw 1 [hr]
  rw [sub_smul_mul, sub_smul_eq_self_of_isCoprime h (hp.coprime_iff_not_dvd.2 hnd).symm hS]
end Prime
end ClosedSubspaceSystem

open MeasureTheory


/-- Constructs a lattice representation for a functional f dominated by J with prime family Δ. -/
theorem nonempty_lattice_rep (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) (hf : IsDominatedLocalValuation Q J f) : Nonempty (LocalSubspaceRealization Q f) :=
  ⟨IsDominatedLocalValuation.toLocalSubspaceRealization (hf.toLocalPreModel hQ h).nonempty_profile_realization.some⟩

namespace LocalSubspaceRealization
variable (R : LocalSubspaceRealization Q f) (hQ : IsAdmissibleFiltrationClass Q)
/-- Shows that every generator image R.U x belongs to the unit sublattice R.T.L Unit. -/
theorem mem_unit_sublattice {x} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [ClosedSubspaceSystem.shift_zero_closed (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
open FiltrationMatrixInput in
/-- Shows that evaluating the negative ϑ-shift of a generator R.U x yields ϑ. -/
private theorem eval_shift_neg_eq {x} (hx : Q x) (hf : UniformDegreeEstimates Q f) ϑ :
    R.T.integerMatrixDegreeDefect (R.T.approx_tensor_pow (-ϑ) (R.U x)) = ϑ := by
  simpa [diagonalEmbedding, SubspaceSystem.Sub.matrixSup_unit_one_eq] using (R.value (diagonalEmbedding (fun _ : Unit ↦ x) fun _ ↦ ϑ)
    (diag_input_valid (fun _ ↦ hx) _)).trans (hf.diag _ _ fun _ ↦ hx)
open FiltrationMatrixInput in
/-- Evaluates the supremum of two shifted generators via f on the paired configuration. -/
private theorem eval_sup_shift_eq {x x'} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.integerMatrixDegreeDefect (R.T.approx_tensor_pow (-β) (R.U x) ⊔ R.T.approx_tensor_pow (-β') (R.U x')) = f (pairInput x β x' β') := by
  rw [← R.value _ (pairInput_valid hx hx' β β'), SubspaceSystem.Sub.matrixSup_bool_eq_sup]
  simp [pairInput, SubspaceSystem.Sub.boxDefect_unit_one_eq_self]
open ClosedSubspaceSystem in
/-- Expresses the real relative distance between R.U x and the (-ϑ)-shift of R.U x' as f (commonRefinement x x' ϑ) - ϑ. -/
theorem toReal_rel_shift_eq {x x' : IndexedPartitionFiltration N} (hx : Q x) (hx' : Q x') (hf : UniformDegreeEstimates Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.approx_tensor_pow (-ϑ) (R.U x'))).toReal = f (FiltrationMatrixInput.commonRefinement x x' ϑ) - ϑ := by
  rw [rel_toReal_eq_lattice_rel (R.mem_unit_sublattice hx) (shift_mem_lattice _ (R.mem_unit_sublattice hx')), R.eval_shift_neg_eq hx' hf]
  show _ = f (FiltrationMatrixInput.pairInput x 0 x' ϑ) - ϑ
  rw [← R.eval_sup_shift_eq hx hx', neg_zero, shift_zero_closed (R.mem x hx)]
/-- Relates the sublattice shift operator to negative shifting in the ambient structure R.T. -/
private theorem coe_shift_eq_neg_shift {x} (hx : Q x) s :
    (ShiftedValuedLattice.shift s (⟨_, R.mem_unit_sublattice hx⟩ : R.T.L Unit)).1 = R.T.approx_tensor_pow (-s) (R.U x) := by
  rw [R.T.shift_eq_lattice_shift_neg (-s) ⟨_, R.mem_unit_sublattice hx⟩, neg_neg]
  all_goals rfl
open ClosedSubspaceSystem in
/-- Shows that shifting a generator element R.U x by a nonnegative amount s increases it in the sublattice order. -/
private theorem le_shift_of_nonneg {x} (hx : Q x) {s} (hs : 0 ≤ s) :
    (⟨_, R.mem_unit_sublattice hx⟩ : R.T.L Unit) ≤ ShiftedValuedLattice.shift s ⟨_, R.mem_unit_sublattice hx⟩ := ((shift_zero_closed (R.mem x hx)).symm.le.trans (shift_anti_closed (neg_nonpos.2 hs) (R.mem x hx))).trans
    (R.coe_shift_eq_neg_shift hx s).ge
open ContinuousValuedLattice ShiftedValuedLattice in
/-- Shows integrability on (0, ∞) of the sublattice relative shift function under a tail bound. -/
private theorem integrableOn_Ioi_rel_shift {x x'} (hx : Q x) (hx' : Q x') (hf : UniformDegreeEstimates Q f) {d : ℝ}
    (h : ∀ r, f (FiltrationMatrixInput.commonRefinement x x' r) - r ≤ gaussianExcessIntegral d r) : IntegrableOn (fun r ↦
      rel (⟨_, R.mem_unit_sublattice hx⟩ : R.T.L Unit) (shift r ⟨_, R.mem_unit_sublattice hx'⟩)) (Set.Ioi 0) := by
  refine integrableOn_Ioi_of_le_gaussianExcess (fun r r' hr ↦ rel_le_rel_of_right_ge _ ?_) (fun r ↦ rel_nonneg _ _) (d := d) fun r ↦ Eq.trans_le (by
    rw [ContinuousValuedLattice.rel_eq_val_sup_sub, ← R.toReal_rel_shift_eq hx hx' hf, ClosedSubspaceSystem.rel_toReal_eq_lattice_rel (R.mem_unit_sublattice hx)
      (ClosedSubspaceSystem.shift_mem_lattice _ (R.mem_unit_sublattice hx')), ← R.coe_shift_eq_neg_shift hx' r]
    all_goals rfl) (h r)
  rw [show r' = r + (r' - r) by ring, shift_add]
  exact (shift r).monotone (R.le_shift_of_nonneg hx' (sub_nonneg.2 hr))
include hQ in
/-- Constructs a filtered element n : R.T.X representing R.U x with value 0 from a pairwise tail bound. -/
theorem exists_filtered_elem_of_tail_bound (hf : UniformDegreeEstimates Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → IndexedPartitionFiltration.IsChainCompatible I x x' →
      f (FiltrationMatrixInput.commonRefinement x x' ϑ) ≤ ϑ + gaussianExcessIntegral (IndexedPartitionFiltration.filtrationL2Dist I x x') ϑ) {x} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.U x) = 0 := by
  have hb : (ShiftedValuedLattice.base : R.T.L Unit) = ⟨_, R.mem_unit_sublattice hQ.zero⟩ :=
    Subtype.ext ((SubspaceSystem.Sub.subspace_pow_unit_eq R.T.o).trans R.U_zero.symm)
  exact ⟨⟨⟨_, R.mem_unit_sublattice hx⟩, fun _ ↦ R.le_shift_of_nonneg hx, hb ▸ R.integrableOn_Ioi_rel_shift hx hQ.zero hf fun r ↦ (hQ.pair_val_zero_le_dist hp hx r).1,
    hb ▸ R.integrableOn_Ioi_rel_shift hQ.zero hx hf fun r ↦ (hQ.pair_val_zero_le_dist hp hx r).2⟩, rfl,
    by simpa [ClosedSubspaceSystem.shift_zero_closed (R.mem x hx)] using R.eval_shift_neg_eq hx hf 0⟩
include hQ in
/-- Constructs a filtered element representing R.U x with value 0 for a dominated functional f. -/
theorem exists_filtered_elem (h : IsGaussianDegreeSystem Q J Δ) (hf : IsDominatedLocalValuation Q J f) {x} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (R.U x) = 0 :=
  R.exists_filtered_elem_of_tail_bound hQ hf.degree_bounds_at_two_thousand (hf.dominated_pair_val_le_gaussian h) hx
open SubspaceSystem in
include hQ in
/-- Evaluates the truncated matrix sublattice element via f applied to the truncated configuration. -/
private theorem eval_truncate_sub_eq {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) y
    (hy : ∀ i, Q (y i)) (γ : κ → ℝ) φ :
    R.T.integerMatrixDegreeDefect (R.T.truncateAtLevel φ (Sub.matrixSupSubspace v fun i ↦ R.T.approx_tensor_pow (γ i) (R.U (y i)))) = f (FiltrationMatrixInput.truncateAtLevel ⟨v, y, fun i ↦ -γ i⟩ φ) := by
  rw [← R.value _ (FiltrationMatrixInput.cutoff_input_valid (s := ⟨v, y, fun i ↦ -γ i⟩) hQ.zero hy φ), ClosedSubspaceSystem.truncateAtLevel,
    ClosedSubspaceSystem.shift_pow_closed _ (R.U_zero ▸ R.mem _ hQ.zero), ← Sub.matrixSup_one_const_eq_pow, ← Sub.matrixSup_fromCols_elim]
  congr 2
  funext i; rcases i with i | i <;> simp [FiltrationMatrixInput.truncateAtLevel, R.U_zero]
open SubspaceSystem ClosedSubspaceSystem in
include hQ in
/-- Proves scaling transport for evaluating a matrix combination of shifted generator elements. -/
theorem eval_sub_scale_eq {idxType : Type} (x x' : idxType → IndexedPartitionFiltration N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = IndexedPartitionFiltration.inducedConstruction ∧ x' a = IndexedPartitionFiltration.inducedConstruction) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → idxType) (β : κ → ℝ),
      HasStdBasisCols v → f ⟨v, fun i ↦ x' (a i), fun i ↦ c * β i⟩ = c * f ⟨v, fun i ↦ x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (statusFlagWeight : IsSplitSurjective v) (a : κ → idxType) (β : κ → ℝ) :
    R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (Sub.matrixSupSubspace v fun i ↦ R.T.approx_tensor_pow (c * β i) (R.U (x' (a i)))) =
      c * R.T.toShiftedLatticeSystem.integerMatrixDegreeDefect (Sub.matrixSupSubspace v fun i ↦ R.T.approx_tensor_pow (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨z, hz, hz'⟩ := z
  refine tendsto_nhds_unique (((tendsto_defect_truncateAtLevel (R.T.matrixSupSubspace_mem_lattice statusFlagWeight fun i ↦ shift_mem_lattice _ (R.mem_unit_sublattice (hx' _)))).comp
    (tendsto_id.const_mul_atTop hc)).congr fun φ ↦ ?_) ((tendsto_defect_truncateAtLevel (R.T.matrixSupSubspace_mem_lattice statusFlagWeight fun i ↦ shift_mem_lattice _ (R.mem_unit_sublattice (hx _)))).const_mul c)
  simp only [Function.comp_apply, id_eq, R.eval_truncate_sub_eq hQ v _ (fun i ↦ hx' (a i)) (fun i ↦ c * β i), R.eval_truncate_sub_eq hQ v _ (fun i ↦ hx (a i)) β,
    FiltrationMatrixInput.truncateAtLevel]
  convert e (fromCols v 1) (Sum.elim a fun _ ↦ z) (Sum.elim (fun i ↦ -β i) fun _ ↦ -φ) (fun j ↦ ⟨Sum.inr j, fun j' ↦ by simp [Matrix.one_apply]⟩) using 3 <;>
    (try simp only [FiltrationMatrixInput.mk.injEq, true_and, and_true]) <;> funext i <;> rcases i with i | i <;> simp [hz, hz']
open IndexedPartitionFiltration ClosedSubspaceSystem in
include hQ in
/-- Constructs a group action on R.T equivariantly implementing the move action on generators R.U x. -/
theorem exists_equivariant_group_action (hf : UniformDegreeEstimates Q f) :
    ∃ a : R.T.SubspaceSystemAction (finiteRenamingGroup N), ∀ (g : finiteRenamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  classical
  have ho := R.U_zero ▸ R.mem _ hQ.zero
  have hq : ∀ o : Option {x // Q x}, Q (o.elim inducedConstruction Subtype.val) := fun o ↦ o.rec hQ.zero Subtype.prop
  obtain ⟨a, ha⟩ := R.T.exists_equivariant_group_action _ R.gen (Γ := finiteRenamingGroup N)
    (fun g p ↦ (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun p ↦ by simp [move_one_eq_self])
    (fun g h p ↦ by simp [move_mul]) (fun g ρ κ _ _ v p statusFlagWeight ↦ by
      simpa using R.eval_sub_scale_eq hQ (fun o : Option {x // Q x} ↦ o.elim inducedConstruction Subtype.val)
        (fun o ↦ (o.elim inducedConstruction Subtype.val).move g.1) hq (fun o ↦ hQ.move (hq o) g.2)
        ⟨none, rfl, zeroFiltration_move_eq _⟩ 1 (fun w b γ hw ↦ by
          simp only [one_mul]
          exact hf.move ⟨w, _, γ⟩ g.1 ⟨fun i ↦ hq (b i), hw⟩ g.2)
        one_pos v statusFlagWeight (fun i ↦ some (p i).1) fun i ↦ (p i).2)
    ⟨(⟨inducedConstruction, hQ.zero⟩, 0), by simp [R.U_zero, shift_zero_closed ho], fun g ↦ by
      simp [zeroFiltration_move_eq, R.U_zero, shift_zero_closed ho]⟩
    (fun t p ↦ ⟨(p.1, t + p.2), shift_add_closed _ _ (R.mem _ p.1.2),
      fun g ↦ shift_add_closed _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩)
  exact ⟨a, fun g x hx ↦ by simpa [shift_zero_closed, R.mem, hx, hQ.move hx g.2] using ha g (⟨x, hx⟩, 0)⟩
section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : FiltrationMatrixInput N Unit Bool, s.IsAdmissibleInput Q → (s.scaleColAndShift true q t).IsAdmissibleInput Q → f (s.scaleColAndShift true q t) = f s)
include H
include hQ
open FiltrationMatrixInput SubspaceSystem in
/-- Shows that scalar-multiplying the second summand by q and shifting by t leaves the supremum evaluation unchanged. -/
private theorem eval_sup_smul_eq {x x'} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.integerMatrixDegreeDefect (R.T.approx_tensor_pow (-β) (R.U x) ⊔ (R.T.approx_tensor_pow (-(β' + t)) (R.U x')).smul q) =
      R.T.integerMatrixDegreeDefect (R.T.approx_tensor_pow (-β) (R.U x) ⊔ R.T.approx_tensor_pow (-β') (R.U x')) := by
  have hp := pairInput_valid hx hx' β β'
  have statusFlagWeight : ((pairInput x β x' β').scaleColAndShift true q t).IsAdmissibleInput Q :=
    ⟨hp.1, fun _ ↦ ⟨false, fun _ ↦ by simp [scaleColAndShift, pairInput]⟩⟩
  rw [R.eval_sup_shift_eq hx hx', ← H _ hp statusFlagWeight, ← R.value _ statusFlagWeight, Sub.matrixSup_bool_eq_sup]
  simp [scaleColAndShift, pairInput, Sub.boxDefect_unit_one_eq_self, Sub.boxDefect_unit_scalar_eq_map, Sub.smul_eq_self_of_stab]
open ClosedSubspaceSystem in
/-- Proves that integer scalar multiplication by q equals shifting by t on generator elements R.U x. -/
private theorem smul_eq_shift_on_gen {x} (hx : Q x) : R.T.IsScalarShiftCompat q t (R.U x) := by
  have hU := R.mem x hx
  have hA := sub_smul_mem_C q (R.T.shift_mem_closed (-t) _ hU)
  have v := R.eval_sup_smul_eq hQ H hx hx 0 0
  simp only [neg_zero, zero_add, shift_zero_closed hU, sup_idem] at v
  have le := le_sup_right.trans (eq_of_le_of_defect_le_closed (R.mem_unit_sublattice hx) (by
    rw [sup_comm, SubspaceSystem.Sub.smul_eq_self_of_stab]
    exact R.T.map_sup_mem_lattice _ _ (shift_mem_lattice _ (R.mem_unit_sublattice hx)) _ (R.mem_unit_sublattice hx)) le_sup_left v.le).ge
  refine ⟨hU, ?_⟩
  rw [← congrArg (R.T.approx_tensor_pow t) (le_antisymm le (le_of_forall_le_nat_truncate hU hA fun φ ↦ by
    refine (le_truncateAtLevel _ _).trans (eq_of_le_of_defect_le_closed (truncateAtLevel_mem_lattice_closed _ hA) (truncateAtLevel_mem_lattice_closed _ hU)
      (sup_le_sup_right le _) ?_).ge
    have v := R.eval_sup_smul_eq hQ H hQ.zero hx (-φ) 0
    simp only [neg_neg, zero_add, neg_zero, shift_zero_closed hU, R.U_zero] at v
    simp only [truncateAtLevel, SubspaceSystem.Sub.subspace_pow_unit_eq, sup_comm _ (R.T.approx_tensor_pow (φ : ℝ) R.T.o), v, le_refl])),
    approx_tensor_pow_smul_comm t q (R.T.shift_mem_closed _ _ hU), ← shift_add_closed _ _ hU, add_neg_cancel, shift_zero_closed hU]
/-- Extends the identity S.smul q = shift t S from generators to every element S of the cone R.T.C ι. -/
private theorem smul_eq_shift_on_cone {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.approx_tensor_pow t S :=
  (ClosedSubspaceSystem.IsScalarShiftCompat.isScalarShiftCompat_of_mem_C (R.U_zero ▸ R.smul_eq_shift_on_gen hQ H hQ.zero) R.gen
    (fun p ↦ (R.smul_eq_shift_on_gen hQ H p.1.2).approx_tensor_pow p.2) hS).eq
end Scalar
end LocalSubspaceRealization
/-- Shows that multiplication by a prime ℓ acts as a unit shift on the lattice representation associated to Δ ℓ. -/
theorem LocalSubspaceRealization.has_prime_shift_action {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization Q (Δ ℓ)) (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) :
    R.T.IsPadicScalingAt ℓ :=
  ClosedSubspaceSystem.has_prime_shift_of_smul_eq_shift (fun _ hS ↦ R.smul_eq_shift_on_cone hQ (q := ℓ) (t := 1)
    (fun s ↦ h.primeDefectBounds.prime ℓ hℓ s true) hS) hℓ
/-- Shows that units act trivially on the lattice representation associated to the base functional J. -/
theorem LocalSubspaceRealization.has_unit_invariant_action (R : LocalSubspaceRealization Q J) (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) : R.T.IsScalarInvariant := by
  intro ι _ _ S hS q hq
  rw [← SubspaceSystem.Sub.smul_eq_self_of_stab, R.smul_eq_shift_on_cone hQ (t := 0) (fun s ↦ h.unit s true q hq) hS, ClosedSubspaceSystem.shift_zero_closed hS]
/-- Bounds the difference f s - f ⟨s.v, x', s.β⟩ by the sum of pairwise base-functional terms J (commonRefinement (s.x i) (x' i) 0). -/
theorem IsDominatedLocalValuation.sub_le_sum_base_pair (hQ : IsAdmissibleFiltrationClass Q) (h : IsGaussianDegreeSystem Q J Δ) (hf : IsDominatedLocalValuation Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ) (x' : κ → IndexedPartitionFiltration N) (hs : s.IsAdmissibleInput Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (FiltrationMatrixInput.commonRefinement (s.x i) (x' i) 0) := by
  refine sub_le_iff_le_add'.2 ((hf.degree_bounds_at_two_thousand.val_replace_cols_le_add_sum_pair (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β).trans
    (add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _))
  rw [hf.degree_bounds_at_two_thousand.pair_input_comm (hx' i) (hs.1 i), hf.degree_bounds_at_two_thousand.pairInput_eq_pair_shift_add (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (FiltrationMatrixInput.pairInput_valid (hs.1 i) (hx' i) 0 0)

open Set ProbabilityTheory
universe u

private theorem integrable_slope_product d : Integrable (fun z ↦ d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by simp)).const_mul d

private theorem integrable_slope_excess d ϑ : Integrable (fun z ↦ max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  SlopeExcessIntegrals.integrable_threshold_integrand (integrable_slope_product d) ϑ

/-- Derivative limit relating scaled Gaussian excess differences to the Gaussian tail probability. -/
theorem tendsto_gaussian_excess_diff_eq_tail d β {φ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ ↦ gaussianExcessIntegral (ξ * d) (ξ * β - φ) - gaussianExcessIntegral (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * gaussianTailProb d β)) := by
  rw [gaussianTailProb, mul_comm φ, ← smul_eq_mul, ← integral_indicator_const _ (measurableSet_le measurable_const (continuous_const_mul d).measurable)]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ z ↦ max (ξ * d * z - (ξ * β - φ)) 0 - max (ξ * d * z - ξ * β) 0) (fun _ ↦ φ)
    (.of_forall fun ξ ↦ ((integrable_slope_excess _ _).sub (integrable_slope_excess _ _)).aestronglyMeasurable)
    (.of_forall fun ξ ↦ .of_forall fun z ↦ ?_) (integrable_const φ)
    (.of_forall fun z ↦ ?_)).congr fun ξ ↦ ?_
  · simpa [abs_of_nonneg hφ] using abs_max_sub_max_le_abs (ξ * d * z - (ξ * β - φ)) (ξ * d * z - ξ * β) 0
  · by_cases h : β ≤ d * z
    · simp only [indicator_apply, mem_setOf_eq, h, ite_true]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [max_eq_left (by nlinarith), max_eq_left (by nlinarith)]
      ring
    · simp only [indicator_apply, mem_setOf_eq, h, ite_false]
      have hu : 0 < β - d * z := by linarith [not_le.1 h]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop (φ / (β - d * z))).mono fun ξ hξ ↦ ?_)
      have h₁ := (div_le_iff₀ hu).1 hξ
      dsimp only
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
  · exact integral_sub (integrable_slope_excess _ _) (integrable_slope_excess _ _)

theorem gaussian_tail_zero_eq_indicator β : gaussianTailProb 0 β = if β ≤ 0 then 1 else 0 := by
  by_cases h : β ≤ 0 <;> simp [gaussianTailProb, h]

open ValuedFiltration.SlopeMeasureConvolution in
private theorem tail_aux (d : ℝ) : ∃ F : ℝ → ℝ, Integrable F ∧ ∫ b, F b = 0 ∧ F =ᵐ[volume] fun b ↦ gaussianTailProb d b - if b < 0 then (1 : ℝ) else 0 := by
  have hf := (continuous_const_mul d).measurable
  have h := integral_centered_weighted_tail hf measurable_const (integrable_const 1) ((integrable_slope_product d).const_mul 1)
  refine ⟨_, h.1, h.2.trans (by simp; rw [integral_const_mul, integral_id_gaussianReal, mul_zero]), ?_⟩
  filter_upwards [Measure.ae_ne volume 0] with a ha
  rw [gaussianTailProb, ← integral_indicator_one (measurableSet_le measurable_const hf)]
  simp [indicator_apply, ha.le_iff_lt]

theorem integrable_gaussian_tail_sub_indicator (d : ℝ) : Integrable fun b ↦ gaussianTailProb d b - if b < 0 then (1 : ℝ) else 0 :=
  let ⟨_, h, _, e⟩ := tail_aux d; h.congr e

theorem integral_gaussian_tail_sub_indicator_zero (d : ℝ) : ∫ b, (gaussianTailProb d b - if b < 0 then (1 : ℝ) else 0) = 0 :=
  let ⟨_, _, h, e⟩ := tail_aux d; (integral_congr_ae e).symm.trans h

namespace PositiveSubspaceTerm
variable {R : Type} [CommRing R] {A : Type}

open SubspaceSystem in
theorem exists_term_int_comb_sup {ρ κ : Type} [Fintype ρ] [Fintype κ] v (e : κ → PositiveSubspaceTerm R A Unit)
    (B : PositiveSubspaceTerm R A ρ) : ∃ E : PositiveSubspaceTerm R A ρ, ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit),
      E.eval U = Sub.matrixSupSubspace v (fun i ↦ (e i).eval U) ⊔ B.eval U := by
  classical
  suffices h : ∀ s : Finset κ, ∃ E : PositiveSubspaceTerm R A ρ, ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit),
      E.eval U = (s.sup fun i ↦ Sub.localFiltrationBoxDefect (fun j ↦ v j i) ((e i).eval U)) ⊔ B.eval U from h Finset.univ
  exact fun s ↦ Finset.induction_on s ⟨B, fun M U ↦ by simp⟩ fun i s _ ⟨E, hE⟩ ↦
    ⟨.map (fromCols (of fun j (_ : Unit) ↦ v j i) 1) (isSplitSurjective_fromCols_one _)
        (.degree_direct_sum_of_generated (e i) E),
      fun M U ↦ by
        rw [eval, eval, Sub.matrix_map_direct_sum_fromCols, Sub.subspace_map_one, hE, Finset.sup_insert,
          ← sup_assoc]
        rfl⟩
end PositiveSubspaceTerm

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem IsClosedInf.eq_of_same_limit_data {s : Set (T.Sub ι)} (h : T.IsClosedInf s S) (h' : T.IsClosedInf s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem tendsto_local_shift_of_local_conv {α} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.toRelativeRankSubspaceSystem.IsReductionCompatible l A fun _ ↦ T.truncateAtLevel φ S) : Tendsto (fun t ↦ T.local_scalar_map_eq_valuation_shift (A t) φ) l (𝓝 (T.local_scalar_map_eq_valuation_shift S φ)) := by
  refine (ENNReal.tendsto_toReal (SaturatedSubspaceRealization.rel_le_base_shift_ne_top hS φ)).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using h.add_const (T.rel S (T.approx_tensor_pow φ (T.o.pow ι))))
    (fun t ↦ T.rel_le_rel_of_left_le (le t) _) fun t ↦ (T.rel_triangle_bound _ (T.truncateAtLevel φ S) _).trans ?_)
  rw [truncateAtLevel, T.rel_sup_right_eq]

open SubspaceSystem Finset in
theorem local_conv_int_matrix_comb {α} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.toRelativeRankSubspaceSystem.IsReductionCompatible l (A i) fun _ ↦ T.truncateAtLevel φ (B i)) :
    T.toRelativeRankSubspaceSystem.IsReductionCompatible l (fun t ↦ Sub.matrixSupSubspace v fun i ↦ A i t) fun _ ↦ T.truncateAtLevel φ (Sub.matrixSupSubspace v B) := by
  refine RelativeRankSubspaceSystem.IsReductionCompatible.relTendsto_finset_sup_left (s := univ)
    (F := fun i t ↦ Sub.localFiltrationBoxDefect (fun j ↦ v j i) (A i t)) fun i _ ↦
    RelativeRankSubspaceSystem.IsReductionCompatible.relTendsto_of_le_tendsto_zero (h i) (.of_forall fun t ↦ (T.rel_le_rel_of_right_ge _ ?_).trans
      ((T.rel_map_map_eq_rel_sup_kernel _ _ _).le.trans (T.rel_le_rel_of_right_ge _ le_sup_left)))
  dsimp only [truncateAtLevel]
  rw [subspace_pow_unit_eq, shift_pow_closed φ (subspace_pow_unit_eq T.o ▸ base_pow_mem_closed)]
  refine (Sub.subspace_map_sup _ _ _).le.trans (sup_le_sup
    (le_sup (f := fun i ↦ Sub.localFiltrationBoxDefect (fun j ↦ v j i) (B i)) (mem_univ i)) ?_)
  refine Sub.subspace_le_iff_coe_le.2 fun x hx ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Sub.mem_subspace_vector_image.1 hx
  exact Sub.mem_subspace_coordinate_power.2 fun k ↦ (T.approx_tensor_pow φ T.o).1.smul_mem (v k i) hw

theorem local_shift_inf_o_pow_eq_rel_diff (hS : S ∈ T.C ι) {φ} (hφ : 0 ≤ φ) :
    T.local_scalar_map_eq_valuation_shift (T.o.pow ι ⊓ S) φ = (T.rel S (T.approx_tensor_pow φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  set O := T.o.pow ι
  have hP : T.approx_tensor_pow φ O ≤ O := T.shift_le_self_of_nonneg φ hφ _ base_pow_mem_closed
  have hc : S ⊓ O ⊓ (S ⊓ T.approx_tensor_pow φ O) = S ⊓ O ⊓ T.approx_tensor_pow φ O := by simp only [inf_assoc, inf_left_comm, inf_left_idem]
  have split : T.rel S (T.approx_tensor_pow φ O) = T.rel S O + T.rel (O ⊓ S) (T.approx_tensor_pow φ O) := by
    rw [← T.rel_eq_rel_inf_right S (T.approx_tensor_pow φ O), T.rel_add (inf_le_inf_left S hP) inf_le_left, T.rel_eq_rel_inf_right,
      inf_comm O S, T.rel_eq_of_inf_eq hc]
  rw [local_scalar_map_eq_valuation_shift, split, ENNReal.toReal_add (rel_closed_base_pow_ne_top hS) (SaturatedSubspaceRealization.rel_le_base_shift_ne_top ((T.C ι).inf_mem base_pow_mem_closed hS) φ)]
  ring
end ClosedSubspaceSystem

open CompleteCAT0Space


theorem ClosedSubspaceSystem.place_shift_eq_rel_toReal (T : ClosedSubspaceSystem) (F G : T.X) r :
    ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift F G r = (T.rel F.pt.1 (T.approx_tensor_pow (-r) G.pt.1)).toReal := by
  rw [T.shift_eq_lattice_shift_neg, neg_neg, ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel, ENNReal.toReal_ofReal (ContinuousValuedLattice.rel_nonneg _ _)]; rfl

namespace LocalSubspaceRealization
variable (R : LocalSubspaceRealization Q f) (hQ : IsAdmissibleFiltrationClass Q) (hf : UniformDegreeEstimates Q f) (hp : HasGaussianPairFormula Q f) {x x' : IndexedPartitionFiltration N} {I
    : Finset N}
include hf hp

theorem realization_rel_eq_gaussian_excess (hx : Q x) (hx' : Q x') (h : IndexedPartitionFiltration.IsChainCompatible I x x') ϑ :
    (R.T.rel (R.U x) (R.T.approx_tensor_pow (-ϑ) (R.U x'))).toReal = gaussianExcessIntegral (IndexedPartitionFiltration.filtrationL2Dist I x x') ϑ := by
  rw [R.toReal_rel_shift_eq hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

open IndexedPartitionFiltration Real in
private theorem dist_eq_scaled_dist (hx : Q x) (hx' : Q x') (h : IsChainCompatible I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') : dist n n' = filtrationL2Dist I x x' := by
  have hd : filtrationL2Dist I x' x = filtrationL2Dist I x x' := by
    simp only [filtrationL2Dist, sub_sq_comm]
  simp_rw [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, R.T.place_shift_eq_rel_toReal, e, e', R.realization_rel_eq_gaussian_excess hf hp hx hx' h,
    R.realization_rel_eq_gaussian_excess hf hp hx' hx h.symm, hd, GaussianExcessLaw.integral_gaussianExcess_eq_sq]
  exact sqrt_sq (sqrt_nonneg _)

include hQ
theorem rel_shifted_U_o_eq_gaussian_excess (hx : Q x) c φ :
    (R.T.rel (R.T.approx_tensor_pow c (R.U x)) (R.T.approx_tensor_pow φ R.T.o)).toReal = gaussianExcessIntegral x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have o := R.mem _ hQ.zero
  have e : R.T.approx_tensor_pow φ R.T.o = R.T.approx_tensor_pow c (R.T.approx_tensor_pow (-(c - φ)) (R.U IndexedPartitionFiltration.inducedConstruction)) := by
    rw [← ClosedSubspaceSystem.shift_add_closed _ _ o, R.U_zero]; congr 1; ring
  rw [e, ClosedSubspaceSystem.rel_shift_closed_eq _ (R.mem x hx) (R.T.shift_mem_closed _ _ o), R.realization_rel_eq_gaussian_excess hf hp hx hQ.zero
      hI.isChainCompatible_zeroFiltration,
    hI.l2Dist_zeroFiltration_eq_norm]

/-- Monotonicity of the intersected shifted subspace under increasing scale parameters. -/
theorem approxStep_mono_scale (hx : Q x) {ξ scaleFactorAlt} (h₀ : 0 < scaleFactorAlt) (le : scaleFactorAlt ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.approx_tensor_pow (ξ * β) (R.U (x.scaleFiltration ξ)) ≤ R.T.approx_tensor_pow (scaleFactorAlt * β) (R.U (x.scaleFiltration scaleFactorAlt)) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have ht : scaleFactorAlt / ξ ∈ Icc 0 1 := ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩
  have pt := fun {y} (hy : Q y) ↦
    R.exists_filtered_elem_of_tail_bound hQ hf (fun I x x' ϑ a b c ↦ (hp I x x' ϑ a b c).le) hy
  obtain ⟨n, e, -⟩ := pt (hQ.scale hx hξ)
  obtain ⟨n', e', -⟩ := pt (hQ.scale hx h₀)
  have d : ∀ {y : ℝ} {m : R.T.X}, 0 < y → m.pt.1 = R.U (x.scaleFiltration y) → dist ShiftedLatticeFiltration.o m = y * x.norm := fun hy em ↦ by
    rw [dist_comm, R.dist_eq_scaled_dist hf hp (hQ.scale hx hy) hQ.zero (hI.scaleFiltration hy).isChainCompatible_zeroFiltration em
      ((SubspaceSystem.Sub.subspace_pow_unit_eq _).trans R.U_zero.symm), (hI.scaleFiltration hy).l2Dist_zeroFiltration_eq_norm, (hQ.plus hx).norm_scale_eq_mul hy]
  have g : n' = geodesicInterpolate ShiftedLatticeFiltration.o n (scaleFactorAlt / ξ) := by
    refine eq_geodesic_interpolate_of_dist_le ht ?_ ?_
    · rw [d h₀ e', d hξ e]; field_simp <;> rfl
    · rw [R.dist_eq_scaled_dist hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.isChainCompatible_scale_pair h₀ hξ) e' e,
        hI.l2Dist_scale_pair_eq_abs_sub_mul h₀ hξ, d hξ e, abs_of_nonpos (sub_nonpos.2 le)]
      field_simp <;> ring_nf <;> rfl
  have lub := (ShiftedValuedLattice.shift (-(scaleFactorAlt * β))).monotone
    ((ShiftedLatticeFiltration.geodesic_pt_isLUB_shifted_meets ShiftedLatticeFiltration.o n ht).1 ⟨ξ * β, rfl⟩)
  rw [← g, OrderIso.map_inf, show scaleFactorAlt / ξ * (ξ * β) = scaleFactorAlt * β by field_simp,
    ShiftedValuedLattice.shift_neg_shift_cancel, ← ShiftedValuedLattice.shift_add,
    show -(scaleFactorAlt * β) + -(1 - scaleFactorAlt / ξ) * (ξ * β) = -(ξ * β) by field_simp; ring] at lub
  rw [← e, ← e', R.T.shift_eq_lattice_shift_neg, R.T.shift_eq_lattice_shift_neg, ← SubspaceSystem.Sub.subspace_pow_unit_eq R.T.o]
  exact lub

theorem local_shift_inf_o_eq_excess_diff (hx : Q x) c {φ} (hφ : 0 ≤ φ) :
    R.T.local_scalar_map_eq_valuation_shift (R.T.o ⊓ R.T.approx_tensor_pow c (R.U x)) φ = gaussianExcessIntegral x.norm (c - φ) - gaussianExcessIntegral x.norm c := by
  rw [← SubspaceSystem.Sub.subspace_pow_unit_eq R.T.o, ClosedSubspaceSystem.local_shift_inf_o_pow_eq_rel_diff (R.T.shift_mem_closed _ _ (R.mem x hx)) hφ, SubspaceSystem.Sub.subspace_pow_unit_eq,
    R.rel_shifted_U_o_eq_gaussian_excess hQ hf hp hx]
  simpa [ClosedSubspaceSystem.shift_zero_closed (R.U_zero ▸ R.mem _ hQ.zero)] using R.rel_shifted_U_o_eq_gaussian_excess hQ hf hp hx c 0
end LocalSubspaceRealization
end Shukta
end
end
@[expose] public section

namespace Shukta
open Real ClosedSubspaceSystem Set IndexedPartitionFiltration SubspaceSystem PositiveSubspaceTerm

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {Q : IndexedPartitionFiltration N → Prop} {f : FiltrationFunctional N}

namespace LocalSubspaceRealization
variable (R : LocalSubspaceRealization Q f) (hQ : IsAdmissibleFiltrationClass Q) (hf : UniformDegreeEstimates Q f) (hp : HasGaussianPairFormula Q f) {x : IndexedPartitionFiltration N}

include hQ hf hp
private theorem approxStep_mem_C (hx : Q x) β t : approxStep R x β t ∈ C _ Unit :=
  (C _ Unit).inf_mem (U_zero R ▸ mem R _ hQ.zero) (shift_mem_closed _ _ _ (mem R _ (hQ.scale hx (exp_pos t))))
theorem approxStep_antitone (hx : Q x) β : Antitone (R.approxStep x β) := fun s _ h ↦
  le_inf inf_le_left (approxStep_mono_scale R hQ hf hp hx (exp_pos s) (by gcongr) β)
private def limitStep_is_inf_and_local_conv (hx : Q x) β :=
  closedInf_spec_antitone_curve (approxStep_mem_C R hQ hf hp hx β) (approxStep_antitone R hQ hf hp hx β)
/-- The limiting step subspace is pure and its rank equals the Gaussian tail probability. -/
theorem limitStep_pure_and_rank_eq_tail (hx : Q x) β :
    R.T.IsSaturatedSubspace (R.upperRayWithBot x β) ∧ R.T.endomorphismRank (R.upperRayWithBot x β) = gaussianTailProb x.norm β :=
  have ⟨⟨m, l, _⟩, c⟩ := limitStep_is_inf_and_local_conv R hQ hf hp hx β
  have H φ (hφ : 0 ≤ φ) := tendsto_nhds_unique (tendsto_local_shift_of_local_conv m (l _ ⟨·, rfl⟩) (c φ))
    (((tendsto_gaussian_excess_diff_eq_tail x.norm β hφ).comp tendsto_exp_atTop).congr fun t ↦ by
      simp [approxStep, local_shift_inf_o_eq_excess_diff R hQ hf hp (hQ.scale hx (exp_pos t)) _ hφ,
        (hQ.plus hx).norm_scale_eq_mul (exp_pos t)])
  have e : endomorphismRank _ _ = _ := (H 1 zero_le_one).trans (one_mul _)
  ⟨(isSaturated_iff_linear_valuationShift m ((l _ ⟨0, rfl⟩).trans
    (inf_le_left.trans (subspace_pow_unit_eq _).ge))).2 (e ▸ H · ·), e⟩
theorem limitStep_antitone (hx : Q x) : Antitone (R.upperRayWithBot x) := fun β β' h ↦
  have L := limitStep_is_inf_and_local_conv R hQ hf hp hx
  (L β).1.2.2 _ (L β').1.1 (forall_mem_range.2 fun t ↦ ((L β').1.2.1 _ ⟨t, rfl⟩).trans
    (inf_le_inf_left _ (shift_anti_closed (by gcongr) (mem R _ (hQ.scale hx (exp_pos t))))))
theorem limitStep_scale_eq (hx : Q x) {ξ} (hξ : 0 < ξ) β : R.upperRayWithBot (x.scaleFiltration ξ) (ξ * β) = R.upperRayWithBot x β := by
  unfold upperRayWithBot
  rw [← (add_right_surjective (log ξ)).range_comp (approxStep R x β)]
  congr 2
  funext t
  simp [approxStep, scale_scale_eq_mul, exp_add, exp_log hξ, mul_assoc]
theorem limitStep_zero_eq_ite (β : ℝ) : R.upperRayWithBot IndexedPartitionFiltration.inducedConstruction β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨hP, hr⟩ := limitStep_pure_and_rank_eq_tail R hQ hf hp hQ.zero β
  rw [norm_zeroFiltration_eq_zero, gaussian_tail_zero_eq_indicator] at hr
  split_ifs at hr ⊢
  · exact (hP.saturated_eq_of_le_of_rank_le isSaturated_base_pow_and_rank.1 hP.2.1 (by simp [hr, isSaturated_base_pow_and_rank])).trans (subspace_pow_unit_eq _)
  · exact (isSaturated_bot_and_rank_zero.1.saturated_eq_of_le_of_rank_le hP bot_le (hr.trans_le isSaturated_bot_and_rank_zero.2.ge)).symm
theorem unitSubspace_is_sup_shifted_limitStep (hx : Q x) : R.T.IsClosedSup (Set.range fun β ↦ R.T.approx_tensor_pow (-β) (R.upperRayWithBot x β)) (R.U x) :=
  have hr := limitStep_pure_and_rank_eq_tail R hQ hf hp hx
  have hU := mem R x hx
  have ⟨n, hn, hs, d⟩ := exists_lattice_closedSup_integral (hr · |>.1) (limitStep_antitone R hQ hf hp hx)
    (by simpa [hr] using integrable_gaussian_tail_sub_indicator _)
  eq_of_le_of_defect_le_closed hn (mem_unit_sublattice R hx) (hs.2.2 _ hU (forall_mem_range.2 fun b ↦
    ((shift_le_shift_iff_closed _ (hr b).1.1 (shift_mem_closed _ b _ hU)).2 (by
      simpa [scale_filtration_one, upperRayWithBot] using ((limitStep_is_inf_and_local_conv R hQ hf hp hx b).1.2.1 _ ⟨0, rfl⟩).trans inf_le_right)).trans_eq
    (by simp [← shift_add_closed _ _ hU, shift_zero_closed hU]))) (by
      simp [(exists_filtered_elem_of_tail_bound R hQ hf (le_of_eq <| hp · · · · · · ·) hx).choose_spec.2, d, hr,
        integral_gaussian_tail_sub_indicator_zero]) ▸ hs
theorem act_limitStep_equivariant (a : R.T.SubspaceSystemAction (finiteRenamingGroup N)) (ha : ∀ (g : finiteRenamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    g (hx : Q x) β : a.app g (R.upperRayWithBot x β) = R.upperRayWithBot (x.move g.1) β :=
  have e : a.app g '' range (approxStep R x β) = range (approxStep R (x.move g.1) β) := by
    rw [← range_comp]
    congr 1
    funext t
    have hs := hQ.scale hx (exp_pos t)
    simp [approxStep, a.meet_closed g (U_zero R ▸ mem R _ hQ.zero) (shift_mem_closed _ _ _ (mem R _ hs)),
      a.approx_tensor_pow _ _ _ (mem R _ hs), ha g _ hs, scale_move_comm, subspace_pow_unit_eq _ ▸ a.o g Unit]
  (e ▸ a.action_preserves_isClosedInf g (forall_mem_range.2 (approxStep_mem_C R hQ hf hp hx β))
    (limitStep_is_inf_and_local_conv R hQ hf hp hx β).1).eq_of_same_limit_data (limitStep_is_inf_and_local_conv R hQ hf hp (hQ.move hx g.2) β).1
/-- Transfers positive homogeneity of integer valuations to local shift defects of level subspaces. -/
theorem local_shift_homog_of_val_homog {idxType : Type} (x x' : idxType → IndexedPartitionFiltration N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = inducedConstruction ∧ x' a = inducedConstruction) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → idxType) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → HasStdBasisCols v → f ⟨v, fun i ↦ (x' (a i)).scaleFiltration (ξ i), fun i ↦ c * β i⟩ =
        c * f ⟨v, fun i ↦ (x (a i)).scaleFiltration (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → idxType) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.local_scalar_map_eq_valuation_shift (Sub.matrixSupSubspace v fun i ↦ R.upperRayWithBot (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.local_scalar_map_eq_valuation_shift (Sub.matrixSupSubspace v fun i ↦ R.upperRayWithBot (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have ho := U_zero R ▸ mem R _ hQ.zero
  have H {y : idxType → _} (hy : ∀ i, Q (y i)) (b : κ → ℝ) φ := let L i := limitStep_is_inf_and_local_conv R hQ hf hp (hy (a i)) (b i)
    tendsto_local_shift_of_local_conv (matrixSup_mem_closed v (L · |>.1.1)) (fun t ↦ Finset.sup_mono_fun fun i _ ↦
      Sub.subspace_vector_image_mono _ ((L i).1.2.1 _ ⟨t, rfl⟩)) (local_conv_int_matrix_comb v (L · |>.2 φ))
  refine tendsto_nhds_unique (H hx' (c * b ·) (c * φ)) (((H hx b φ).const_mul c).congr fun t ↦ ?_)
  obtain ⟨P, hP⟩ := exists_repeat_pow (R := ℤ) ((a₀, (0 : ℝ)), φ) ρ
  obtain ⟨E, hE⟩ := exists_term_int_comb_sup v (fun i ↦ .infComapTerm 1 (.gen ((a₀, 0), 0)) (.gen ((a i, t), exp t * b i))) P
  have h := (positiveTerm_defect_and_rel_scale _ _
    (fun p : (idxType × ℝ) × ℝ ↦ approx_tensor_pow _ p.2 (U R (scaleFiltration (exp p.1.2) (x p.1.1))))
    (fun p ↦ approx_tensor_pow _ (c * p.2) (U R (scaleFiltration (exp p.1.2) (x' p.1.1))))
    (fun p ↦ shift_mem_lattice _ (mem_unit_sublattice R (hQ.scale (hx _) (exp_pos _))))
    (fun p ↦ shift_mem_lattice _ (mem_unit_sublattice R (hQ.scale (hx' _) (exp_pos _)))) ⟨c, hc.le⟩
    (fun v α w ↦ eval_sub_scale_eq R hQ (fun p : idxType × ℝ ↦ scaleFiltration (exp p.2) (x p.1)) (fun p ↦ scaleFiltration (exp p.2) (x' p.1))
      (fun p ↦ hQ.scale (hx _) (exp_pos _)) (fun p ↦ hQ.scale (hx' _) (exp_pos _)) ⟨(a₀, 0), by simp [h₀, h₀', scale_filtration_one]⟩ c
      (fun v a β ↦ e v (Prod.fst ∘ a) (exp ∘ Prod.snd ∘ a) β fun _ ↦ exp_pos _) hc v w (Prod.fst ∘ α) (Prod.snd ∘ α)) E P).2
  rw [hE, hE, hP, hP] at h
  simp [eval, h₀, h₀', scale_filtration_one, U_zero R, shift_zero_closed ho, RelativeRankSubspaceSystem.rel_sup_right_eq,
    local_scalar_map_eq_valuation_shift, approxStep, mul_left_comm, shift_pow_closed _ ho] at h ⊢
  erw [h, ENNReal.toReal_mul]
  rfl
end LocalSubspaceRealization

end Shukta
end
end
