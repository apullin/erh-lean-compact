module

public import ShuktaDegree.DivisorObjectives
public import PolynomialFiltration.FamilyCompletion
public import PolynomialFiltration.CompletedActions
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.ConvolutionMoments
public import PolynomialFiltration.SectionUltralimits
public import PolynomialFiltration.GeneratedPairings
public import Mathlib
public import Filtration.Partition.QuantileGeometry
public import Filtration.Partition.GaussianPairLaws
import Filtration.Valued.MeasuredCells
public import Valuation.Local.IntervalLifts
public import ShuktaDegree.LatticeDegrees

/-! Extends cell specialization to completed families by valuation-preserving maps and constructs simultaneous measurable flat representations for compatible opposite families. -/

section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.CompletedCellSpecialization
variable {K : Type} [Field K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

theorem cell_smul_smul_forward (c : IntegralOppositePair M) a b : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [cell_smul_forward, cell_smul_forward, cell_smul_forward, smul_smul, Nat.cast_mul]
theorem cell_smul_smul_opposite (c : IntegralOppositePair M) a b : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [cell_smul_opposite, cell_smul_opposite, cell_smul_opposite, smul_smul, Nat.cast_mul]

/-- Evaluates cell specialization at the inverse-twisted point of a prescribed level. -/
def levelCellEval (Λ : IsAdmissibleReindexing K) (f : ℕ) (s : OnePoint K) (c : IntegralOppositePair M) (𝔟 : SaturatedGradedFamily M) :=
  𝔟.gradedJetEvaluation (projectiveChartMatrix (Λ.inverseIterate f s)) c

theorem level_cell_eval_congr {f : ℕ} {s} {c c'} (𝔟 : SaturatedGradedFamily M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    levelCellEval Λ f s c' 𝔟 = levelCellEval Λ f s c 𝔟 := specialization_eq_of_cell_filtrations (det_fin_two_ne_zero _) 𝔟 hz hz'

theorem level_cell_eval_smul_pow_zero (f : ℕ) s (c : IntegralOppositePair M) 𝔟 :
    levelCellEval Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = levelCellEval Λ f s c 𝔟 := level_cell_eval_congr 𝔟 (by simp [cell_smul_forward]) (by simp [cell_smul_opposite])

theorem level_cell_eval_pull_succ (f : ℕ) s (c : IntegralOppositePair M) 𝔟 :
    levelCellEval Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = levelCellEval Λ f s c 𝔟 := by
  unfold levelCellEval
  rw [SaturatedGradedFamily.cell_specialization_pull, IsAdmissibleReindexing.up_one_inverse_iterate_succ]

private theorem val_level_cell_eval (f : ℕ) s (c : IntegralOppositePair M) 𝔟 : val (levelCellEval Λ f s c 𝔟) = 𝔟.endomorphismRank :=
  (RankedSubspaceSystem.lattice_val_eq_subspace_rank _).trans (SaturatedGradedFamily.rank_cell_specialization (det_fin_two_ne_zero _) 𝔟 c)

variable [Infinite K]

open ContinuousValuedLattice CompletedSubspaceFamily SaturatedGradedFamily in
private theorem rel_level_cell_eval_le (f : ℕ) s c {𝔟 upperGradedFamily : SaturatedGradedFamily M} h h' :
    rel (levelCellEval Λ f s c 𝔟) (levelCellEval Λ f s c upperGradedFamily) ≤ rel (gen Λ f 𝔟 h) (gen Λ f upperGradedFamily h') := by
  have statusFlagWeight := val_le_val_of_le (le_inf (cell_specialization_mono c (subspace_le_iff_coe_le.2 fun _ ↦ inf_le_left))
    (cell_specialization_mono c (subspace_le_iff_coe_le.2 fun _ ↦ inf_le_right)) :
    levelCellEval Λ f s c (𝔟.meet_closed upperGradedFamily) ≤ levelCellEval Λ f s c 𝔟 ⊓ levelCellEval Λ f s c upperGradedFamily)
  rw [val_level_cell_eval] at statusFlagWeight
  rw [rel, rel, ← gen_inf_eq, val_gen_eq_level_rank, val_gen_eq_level_rank, val_level_cell_eval]
  linarith

open CompletedSubspaceFamily in
theorem nonempty_integral_realization (f k : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : ∃ upperGradedFamily h', gen Λ (f + k) upperGradedFamily h' = gen Λ f 𝔟 h ∧
    ∀ s c, levelCellEval Λ (f + k) s (c.smul (Λ.q ^ k)) upperGradedFamily = levelCellEval Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c ↦ level_cell_eval_smul_pow_zero f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨upperGradedFamily, h', hg, ht⟩ := ih
    refine ⟨upperGradedFamily.pull Λ, (upperGradedFamily.frobenius_pull_degree_defect Λ).2.1.2 h', (gen_pull_succ_eq (f + k) h').trans hg, fun s c ↦ ?_⟩
    refine ((level_cell_eval_congr _ ?_ ?_).trans (level_cell_eval_pull_succ (f + k) s (c.smul (Λ.q ^ k)) upperGradedFamily)).trans (ht s c) <;>
      simp only [cell_smul_smul_forward, cell_smul_smul_opposite, pow_succ']

/-- A generator lifts to a higher level with the same specialization after scaling the cell by the corresponding power. -/
private theorem exists_raise_level_scaled_cell (j : ℕ) (s : OnePoint K) (c : IntegralOppositePair M) {i m} (hm : i ≤ m) 𝔟 h :
    ∃ 𝔞 ha, CompletedSubspaceFamily.gen Λ (j + m) 𝔞 ha = CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h ∧
      levelCellEval Λ (j + m) s (c.smul (Λ.q ^ m)) 𝔞 = levelCellEval Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨𝔞, ha, hg, ht⟩ := nonempty_integral_realization (Λ := Λ) (j + i) k 𝔟 h
  refine ⟨𝔞, ha, by rw [← Nat.add_assoc]; exact hg, ?_⟩
  rw [← ht s (c.smul (Λ.q ^ i)), ← Nat.add_assoc]
  exact level_cell_eval_congr _ (by rw [cell_smul_smul_forward, ← pow_add, Nat.add_comm k i])
    (by rw [cell_smul_smul_opposite, ← pow_add, Nat.add_comm k i])

def strictThresholdStep Λ (M : RankedSubspaceSystem.{0} K) (j : ℕ) : Set (CompletedSubspaceFamily Λ M) := {x | ∃ i 𝔟 h, x = CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h}

theorem mem_closure_generators_from_level (j : ℕ) (x : CompletedSubspaceFamily Λ M) : x ∈ ContinuousValuedLattice.valuationClosure (strictThresholdStep Λ M j) := fun ε hε ↦ by
  obtain ⟨f, 𝔟, h, hn⟩ := x.2 (ε / 2) (half_pos hε)
  obtain ⟨upperGradedFamily, h', he, -⟩ := nonempty_integral_realization (Λ := Λ) f j 𝔟 h
  have tendsto_of_approximation : ContinuousValuedLattice.valuationDistance x (CompletedSubspaceFamily.gen Λ f 𝔟 h) ≤ ε / 2 := (CompletedSubspaceFamily.family_dist_le_iff_pointwise _ _ _).2 hn
  refine ⟨_, ⟨f, upperGradedFamily, h', rfl⟩, ?_⟩
  rw [Nat.add_comm, he]
  linarith

/-- A valuation preserving order map extends cell specialization when it agrees with the prescribed scaled evaluations on every generator from the given level. -/
structure IsCellSpecializationExtension (j : ℕ) (s : OnePoint K) (c : IntegralOppositePair M) (F : CompletedSubspaceFamily Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h) = levelCellEval Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

open ContinuousValuedLattice in
/-- Cell evaluation on generators extends to a valuation preserving order map. -/
theorem exists_cell_specialization_extension (j : ℕ) (s : OnePoint K) (c : IntegralOppositePair M) : ∃ F : CompletedSubspaceFamily Λ M →o M.Sub Unit, IsCellSpecializationExtension j s c F := by
  let P : CompletedSubspaceFamily Λ M → M.Sub Unit → Prop := fun x S ↦
    ∃ i 𝔟 h, x = CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h ∧ S = levelCellEval Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b := by
    rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨i', upperGradedFamily, h', rfl, rfl⟩
    obtain ⟨𝔞, ha, ga, ta⟩ := exists_raise_level_scaled_cell (Λ := Λ) j s c (le_max_left i i') 𝔟 h
    obtain ⟨liftedLeftFamily, ha', hLiftedGeneratorEq, hLiftedCellEvalEq⟩ := exists_raise_level_scaled_cell (Λ := Λ) j s c (le_max_right i i') upperGradedFamily h'
    rw [← ga, ← hLiftedGeneratorEq, ← ta, ← hLiftedCellEvalEq]
    exact rel_level_cell_eval_le _ _ _ ha ha'
  have dense : ∀ a, a ∈ valuationClosure {b | ∃ b', P b b'} := fun a ε hε ↦ by
    obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := mem_closure_generators_from_level j a ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, hb⟩
  have val_eq : ∀ {a a'}, P a a' → val a' = val a := by
    rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [val_level_cell_eval, CompletedSubspaceFamily.val_gen_eq_level_rank]
  obtain ⟨F, hP, statusFlagWeight⟩ := exists_rank_preserving_order_extension short dense val_eq
  exact ⟨F, ⟨statusFlagWeight, fun i 𝔟 h ↦ hP _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩⟩

open ContinuousValuedLattice in
/-- Monotone valuation preserving maps that agree on all generators from a fixed level agree everywhere. -/
theorem eq_of_gen_eq_of_val_preserving (j : ℕ) {L} [NormalizedCompleteValuedLattice L] {F G : CompletedSubspaceFamily Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (flatWindowProfile : ∀ x, val (F x) = val x) (hRightMapValEq : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h) = G (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h)) (x : CompletedSubspaceFamily Λ M) : F x = G x := by
  refine eq_of_eq_on_dense_nonexpansive (mem_closure_generators_from_level j) (f := F) (g := G)
    (dist_map_le_of_val_diff_le hF fun a b _ ↦ by rw [flatWindowProfile, flatWindowProfile])
    (dist_map_le_of_val_diff_le hG fun a b _ ↦ by rw [hRightMapValEq, hRightMapValEq]) ?_ x
  rintro _ ⟨i, 𝔟, h', rfl⟩
  exact h i 𝔟 h'

open CompletedSubspaceFamily SaturatedGradedFamily in
theorem const_family_eq_gen_const f (S : M.Sub Unit) : constantLift Λ S = gen Λ f (const S) (const_family_bounded_zero_defect S).1 :=
  ext fun _ ↦ (evaluation_fiber_const S _).symm

namespace IsCellSpecializationExtension
variable {j : ℕ} {s : OnePoint K} {c : IntegralOppositePair M} {F : CompletedSubspaceFamily Λ M →o M.Sub Unit} (hF : IsCellSpecializationExtension j s c F)
include hF

open ContinuousValuedLattice in
theorem point_valuation_dist_le_sqrt_rank_dist x y : valuationDistance (F x) (F y) ≤ valuationDistance x y :=
  dist_map_le_of_val_diff_le F.monotone (fun a b _ ↦ by rw [hF.val, hF.val]) x y

theorem top : F ⊤ = ⊤ := NormalizedCompleteValuedLattice.eq_top_of_total_valuation_le_val (by rw [hF.val, RankedSubspaceSystem.total_valuation_eq_total_mass, ← CompletedSubspaceFamily.total_valuation_eq_total_mass (Λ := Λ)]; rfl)
theorem bottomStep : F ⊥ = ⊥ := NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos ((hF.val ⊥).trans_le (NormalizedCompleteValuedLattice.val_bot (L := CompletedSubspaceFamily Λ M)).le)

theorem cell_extension_gen_base_level (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : F (CompletedSubspaceFamily.gen Λ j 𝔟 h) = levelCellEval Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (level_cell_eval_smul_pow_zero j s c 𝔟)

theorem constantLift (S : M.Sub Unit) : F (CompletedSubspaceFamily.constantLift Λ S) = c.localAssociatedGradedSubspace Unit S := by
  rw [const_family_eq_gen_const j S, hF.cell_extension_gen_base_level]
  exact SaturatedGradedFamily.cell_specialization_const (det_fin_two_ne_zero _) c S

open SaturatedGradedFamily in
theorem cell_retract_smul_pow (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).localAssociatedGradedSubspace Unit S = c.localAssociatedGradedSubspace Unit S := by
  have e := hF.gen i (const S) (const_family_bounded_zero_defect S).1
  rw [← const_family_eq_gen_const, hF.constantLift] at e
  exact (cell_specialization_const (det_fin_two_ne_zero _) _ S).symm.trans e.symm

theorem cell_extension_le_of_le_const {A} (hA : ValuedFiltration.IsSplitElement c.z c.z' A) {x} (hx : x ≤ CompletedSubspaceFamily.constantLift Λ A) : F x ≤ A :=
  (F.monotone hx).trans (by rw [hF.constantLift, c.associated_graded_eq_of_compatible hA])
end IsCellSpecializationExtension

end PolynomialFiltrations.CompletedCellSpecialization
namespace PolynomialFiltrations.CompletedCellSpecialization
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

open CompletedSubspaceFamily in
theorem completed_family_hom_gen {N} φ
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) f 𝔟 h :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.hom_preserves_graded_invariants φ hφ).2.1.2 h) :=
  ext fun _ ↦ (𝔟.hom_evaluation_fiber φ hφ _).symm

section ProjectiveLinearAction
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem exists_gl_for_inverse_twist f : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.inverseIterate f (γ • s) = γ' • Λ.inverseIterate f s := by
  refine ⟨Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ, fun s ↦ ?_⟩
  have e := OnePoint.map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s
  simp only [RingHom.coe_pow, RingEquiv.coe_toRingHom] at e
  exact e

open CompletedSubspaceFamily in
theorem gl_action_gen {f : ℕ} {γ'} (hγ : ∀ s, Λ.inverseIterate f (γ • s) = γ' • Λ.inverseIterate f s) (𝔟 : SaturatedGradedFamily M)
    (h : 𝔟.HasBoundedDegreeDefect) : changeProjectiveCoordinates γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.changeProjectiveCoordinates γ') ((𝔟.change_coordinates_preserves_invariants γ').2.1.2 h) := by
  refine ext fun t ↦ ?_
  show 𝔟.evaluationFiber (toRealCoordinates (Λ.inverseIterate f (γ • t))) = (𝔟.changeProjectiveCoordinates γ').evaluationFiber (toRealCoordinates (Λ.inverseIterate f t))
  obtain ⟨a, ha, e⟩ := exists_nonzero_smul_projective_action γ' (Λ.inverseIterate f t)
  rw [hγ, SaturatedGradedFamily.change_coordinates_evaluation_fiber, e, SaturatedGradedFamily.evaluation_fiber_smul_of_ne_zero _ _ ha]
end ProjectiveLinearAction

omit [Infinite K] in
theorem prime_pow_nnreal_ne_zero i : Λ.q ^ i ≠ 0 := pow_ne_zero i Λ.q_pos.ne'

namespace IsCellSpecializationExtension
variable {j : ℕ} {s : OnePoint K} {c c' : IntegralOppositePair M} {F F' : CompletedSubspaceFamily Λ M →o M.Sub Unit} (hF : IsCellSpecializationExtension j s c F)
include hF

open ValuedFiltration in
theorem pairwise_split (x : CompletedSubspaceFamily Λ M) : IsSplitElement c.z c.z' (F x) := by
  refine c.opposite_pairs.split_elements_form_closed_sublattice.2.2.2.2 (fun ε hε ↦ ?_)
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, hy⟩ := mem_closure_generators_from_level j x ε hε
  refine ⟨_, ?_, (hF.point_valuation_dist_le_sqrt_rank_dist _ _).trans_lt hy⟩
  have hk := SaturatedGradedFamily.cell_specialization_compatible (g := projectiveChartMatrix (Λ.inverseIterate (j + i) s)) (det_fin_two_ne_zero _) 𝔟 (c.smul (Λ.q ^ i))
  rw [cell_smul_forward, cell_smul_opposite] at hk
  unfold IsSplitElement at hk
  rw [cone_pairing_smul_right, cone_pairing_smul_right, ← mul_add] at hk
  show IsSplitElement c.z c.z' (F (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h))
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
    refine (SaturatedGradedFamily.cell_specialization_congr (g := projectiveChartMatrix (Λ.inverseIterate (j + i) s)) (det_fin_two_ne_zero _) 𝔟 (c.smul (Λ.q ^ i)) (det_fin_two_ne_zero _)
      (a := 1) (one_smul K _).symm (c'.smul (Λ.q ^ i)) ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
    · rw [cell_smul_forward, cell_smul_forward, hz, smul_shift_eq_shift_smul (prime_pow_nnreal_ne_zero i)]; congr 1; push_cast; ring
    · rw [cell_smul_opposite, cell_smul_opposite, hz', smul_shift_eq_shift_smul (prime_pow_nnreal_ne_zero i)]; congr 1; push_cast; ring

theorem eq_of_same_limit_data (hF' : IsCellSpecializationExtension j s c F') x : F x = F' x :=
  eq_of_gen_eq_of_val_preserving j F.monotone F'.monotone hF.val hF'.val (fun i 𝔟 h ↦ by rw [hF.gen, hF'.gen]) x

theorem changeProjectiveCoordinates [DecidableEq K] γ {t : OnePoint K} (hF' : IsCellSpecializationExtension j t c F') (e : s = γ • t) x :
    F' (CompletedSubspaceFamily.changeProjectiveCoordinates γ x) = F x := by
  refine eq_of_gen_eq_of_val_preserving j (F'.monotone.comp (CompletedSubspaceFamily.changeProjectiveCoordinates γ).monotone) F.monotone
    (fun y ↦ (hF'.val _).trans (CompletedSubspaceFamily.val_gl_action γ y)) hF.val (fun i 𝔟 h ↦ ?_) x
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
    (fun y ↦ (hG.val _).trans (CompletedSubspaceFamily.val_completed_family_hom φ hφ y)) (fun y ↦ (hφ (F y)).trans (hF.val y)) (fun i 𝔟 h ↦ ?_) x
  simp only [Function.comp_apply]
  rw [completed_family_hom_gen φ hφ, hG.gen, hF.gen]
  exact SaturatedGradedFamily.cell_specialization_hom (det_fin_two_ne_zero _) 𝔟 _ φ hφ _ (by rw [cell_smul_forward, cell_smul_forward, hz, map_filtration_smul])
    (by rw [cell_smul_opposite, cell_smul_opposite, hz', map_filtration_smul])

open ContinuousValuedLattice in
theorem maximizer_valuation_comparison (hF' : IsCellSpecializationExtension j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, IsSplitBy A B (c.z.step a) ∧ IsSplitBy A B (c.z'.step a) ∧ IsSplitBy A B (c'.z.step a) ∧
      IsSplitBy A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : CompletedSubspaceFamily Λ M) :
    valuationDistance (F x) (F' x) ≤ 4 * RankedSubspaceSystem.subspaceRank B := by
  have key : ∀ y ∈ strictThresholdStep Λ M j, valuationDistance (F y) (F' y) ≤ 4 * RankedSubspaceSystem.subspaceRank B := by
    rintro _ ⟨i, 𝔟, h, rfl⟩
    have hn : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast prime_pow_nnreal_ne_zero i
    rw [hF.gen, hF'.gen]
    refine SaturatedGradedFamily.specialization_dist_le_four_mul_rank (det_fin_two_ne_zero _) 𝔟 _ _ hAB (fun a ↦ ?_) (fun a ↦ ?_)
    · simp only [cell_smul_forward, cell_smul_opposite, ValuedFiltration.smul_filtration_step hn]; exact hs _
    · simp only [cell_smul_forward, cell_smul_opposite, ValuedFiltration.smul_filtration_step hn]; exact he _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_closure_generators_from_level j x (ε / 2) (half_pos hε)
  linarith [key y hy, valuation_distance_triangle (F x) (F y) (F' x), valuation_distance_triangle (F y) (F' y) (F' x),
    hF.point_valuation_dist_le_sqrt_rank_dist x y, hF'.point_valuation_dist_le_sqrt_rank_dist y x, valuation_distance_comm y x]

end IsCellSpecializationExtension

end PolynomialFiltrations.CompletedCellSpecialization
namespace PolynomialFiltrations.CompletedCellSpecialization

section FiltrationIntegralComparison
variable {L} [NormalizedCompleteValuedLattice L]

/-- A pointwise difference bound integrates on a finite filtration when the bottom values vanish and the top values satisfy the corresponding equality. -/
theorem filtration_integral_sub_le_of_step_le {f g k : L → ℝ} (hObjectiveNonneg : f ⊥ = 0) (hNonnegativeOrCompatible : g ⊥ = 0) (hZeroIndexInstance : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x} (hx : (Set.range x.step).Finite) :
    ValuedFiltration.integratedFiltrationDegree f x - ValuedFiltration.integratedFiltrationDegree g x ≤ ValuedFiltration.integratedFiltrationDegree k x := by
  have hf := FiltrationDegreeTheory.integrable_centered_degree_finite_range hObjectiveNonneg hx
  have hg := FiltrationDegreeTheory.integrable_centered_degree_finite_range hNonnegativeOrCompatible hx
  have hk := FiltrationDegreeTheory.integrable_centered_degree_finite_range hZeroIndexInstance hx
  rw [FiltrationDegreeTheory.integrated_degree_eq_centered_integral hf, FiltrationDegreeTheory.integrated_degree_eq_centered_integral hg,
    FiltrationDegreeTheory.integrated_degree_eq_centered_integral hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a ↦ ?_
  have := le (x.step a)
  dsimp only
  split_ifs <;> linarith
end FiltrationIntegralComparison

variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace IsCellSpecializationExtension
variable {j : ℕ} {s : OnePoint K} {c : IntegralOppositePair M} {F : CompletedSubspaceFamily Λ M →o M.Sub Unit} (hF : IsCellSpecializationExtension j s c F)
include hF

open SaturatedGradedFamily in
private theorem pairing_sub_gen_le_cell_inner (y : M.F) i (𝔟 : SaturatedGradedFamily M) h :
    CompletedSubspaceFamily.asymptoticJetPairing s y (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h) - CompletedSubspaceFamily.asymptoticJetPairing s ((Λ.Q j)⁻¹ • c.z) (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h) ≤
      conePairing (ValuedFiltration.unitStep (F (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h))) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have hQ : Λ.Q (j + i) = ((Λ.q ^ i : ℕ) : ℝ≥0) * Λ.Q j := by simp only [IsAdmissibleReindexing.Q, pow_add]; push_cast; ring
  have hCardinalityPos : ∀ u : M.F, Λ.Q (j + i) • (Λ.Q j)⁻¹ • u = ((Λ.q ^ i : ℕ) : ℝ≥0) • u := fun u ↦ by
    rw [smul_smul, hQ, mul_assoc, mul_inv_cancel₀ (Λ.frobenius_Q_pos j).ne', mul_one]
  have hd : ∀ u : M.F, (c.smul (Λ.q ^ i)).inducedRankedMorphism.actOnFiltration2 u = c.inducedRankedMorphism.actOnFiltration2 u := fun u ↦
    ValuedFiltration.ext (funext fun a ↦ hF.cell_retract_smul_pow i (u.step a))
  have key := pairing_sub_le_cell_specialization (det_fin_two_ne_zero (Λ.inverseIterate (j + i) s)) 𝔟 (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [cell_smul_forward, ← hCardinalityPos, cell_smul_opposite, ← hCardinalityPos, hd, RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_morphism_smul, ← smul_box_distrib, cone_pairing_smul_right] at key
  rw [CompletedSubspaceFamily.completed_pairing_gen, CompletedSubspaceFamily.completed_pairing_gen, normalizedLevelPairing, normalizedLevelPairing, hF.gen i 𝔟 h, ← sub_div,
    div_le_iff₀ (by exact_mod_cast Λ.frobenius_Q_pos (j + i)), levelCellEval, mul_comm]
  exact key

open ContinuousValuedLattice in
/-- The local pairing difference admits the stated bound from cell specialization. -/
theorem pairing_sub_le_specialized_bound (y : M.F) x : CompletedSubspaceFamily.asymptoticJetPairing s y x - CompletedSubspaceFamily.asymptoticJetPairing s ((Λ.Q j)⁻¹ • c.z) x ≤
    conePairing (ValuedFiltration.unitStep (F x)) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  set C := radialNorm y + radialNorm z + radialNorm w
  have hC : 0 ≤ C := by have := radial_norm_nonneg y; have := radial_norm_nonneg z; have := radial_norm_nonneg w; linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := mem_closure_generators_from_level j x ((ε / (C + 1)) ^ 2) (by positivity)
  set t := √(valuationDistance x (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h))
  have ht : t ≤ ε / (C + 1) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ε / (C + 1))] using Real.sqrt_le_sqrt hb.le
  have h1 := CompletedSubspaceFamily.bundle_slope_pairing_sub_le s y x (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h)
  have h2 := CompletedSubspaceFamily.bundle_slope_pairing_sub_le s z (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h) x
  have h3 := pairing_sub_gen_le_cell_inner hF y i 𝔟 h
  rw [← hz, ← hw] at h3
  have h4 := (abs_le.1 (ValuedFiltration.abs_pairing_unit_step_sub_le (F (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h)) (F x) w)).2
  have h5 : √(valuationDistance (F (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h)) (F x)) ≤ t := by
    exact (Real.sqrt_le_sqrt (hF.point_valuation_dist_le_sqrt_rank_dist _ _)).trans_eq (by rw [valuation_distance_comm])
  rw [valuation_distance_comm] at h2
  have hTerminalRelation := mul_le_mul_of_nonneg_left h5 (radial_norm_nonneg w)
  have h7 : C * t ≤ ε := by
    calc C * t ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left ht hC
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

open ValuedFiltration in
theorem bundle_slope_pairing_sub_le y ξ : CompletedFamilyFiltration.asymptoticJetPairing s y ξ - CompletedFamilyFiltration.asymptoticJetPairing s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    conePairing (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (mapValuationPreserving F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  have hPairingBotZero : ∀ u : M.F, CompletedSubspaceFamily.asymptoticJetPairing s u (⊥ : CompletedSubspaceFamily Λ M) = 0 := fun u ↦ by
    rw [← CompletedSubspaceFamily.const_family_bot (Λ := Λ), CompletedSubspaceFamily.pairing_const_family_eq_inner, unit_step_bot_eq_zero, cone_pairing_zero_left]
  have ctop : ∀ u : M.F, CompletedSubspaceFamily.asymptoticJetPairing s u (⊤ : CompletedSubspaceFamily Λ M) = u.slopeMoment := fun u ↦ by
    rw [← CompletedSubspaceFamily.const_family_top (Λ := Λ), CompletedSubspaceFamily.pairing_const_family_eq_inner, pairing_unit_step_top_eq_moment]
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
  refine filtration_integral_sub_le_of_step_le (hPairingBotZero y) (hPairingBotZero z) (by rw [hF.bottomStep, unit_step_bot_eq_zero, cone_pairing_zero_left]) ?_ (hF.pairing_sub_le_specialized_bound y) hη
  rw [ctop, ctop, hF.top, pairing_unit_step_top_eq_moment, slope_moment_box_add, RankedSubspaceSystem.RankPreservingSubspaceMorphism.morphism_filtration_first_moment, slope_moment_smul, slope_moment_smul,
    c.opposite_pairs.slopeMoment]
  ring
end IsCellSpecializationExtension

end PolynomialFiltrations.CompletedCellSpecialization
namespace PolynomialFiltrations.CompletedCellSpecialization

section Lattice
variable {L} [NormalizedCompleteValuedLattice L]

open ValuedFiltration in
theorem parallel_set_reciprocal_of_opposites {n n' z z' : ValuedFiltration L} (hn : IsOppositeFiltration n n') (hz : IsOppositeFiltration z z') (k : IsSplitAlongFiltration n n' z)
    (k' : IsSplitAlongFiltration n n' z') : IsSplitAlongFiltration z z' n ∧ IsSplitAlongFiltration z z' n' := by
  rw [IsOppositeFiltration.is_split_along_iff_pairing_sum_zero hn] at k k'
  rw [IsOppositeFiltration.is_split_along_iff_pairing_sum_zero hz, IsOppositeFiltration.is_split_along_iff_pairing_sum_zero hz]
  constructor <;> linarith [IsOppositeFiltration.pairing_opposite_add_nonpos hz n, IsOppositeFiltration.pairing_opposite_add_nonpos hz n', cone_pairing_comm n z, cone_pairing_comm n z', cone_pairing_comm n' z, cone_pairing_comm n' z']

theorem val_eq_sup_le_add {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  subst h
  linarith [ContinuousValuedLattice.val_sup_add_val_inf A B, NormalizedCompleteValuedLattice.val_nonneg_of_normalized (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

variable [Infinite K]

open CompletedSubspaceFamily in
/-- A pointwise rank bound on intersections with constant subspaces implies the same rank bound for meets of completed families. -/
theorem val_inf_const_le_of_pointwise_le (x : CompletedSubspaceFamily Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ constantLift Λ S) ≤ val (x ⊓ constantLift Λ A) + val (x ⊓ constantLift Λ B) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  exact le_of_tendsto_of_tendsto' (tendsto_subspace_inf x _) ((tendsto_subspace_inf x _).add (tendsto_subspace_inf x _)) h

namespace IsCellSpecializationExtension
variable {j : ℕ} {s : OnePoint K} {c : IntegralOppositePair M} {F F' : CompletedSubspaceFamily Λ M →o M.Sub Unit} (hF : IsCellSpecializationExtension j s c F)
include hF

/-- Specialization distributes over a pointwise splitting of intersections with disjoint compatible subspaces. -/
theorem cell_extension_inf_const_split (x : CompletedSubspaceFamily Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (hLeftSummandCompatible : ValuedFiltration.IsSplitElement c.z c.z' A) (hRightSummandCompatible : ValuedFiltration.IsSplitElement c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ CompletedSubspaceFamily.constantLift Λ S) = F (x ⊓ CompletedSubspaceFamily.constantLift Λ A) ⊔ F (x ⊓ CompletedSubspaceFamily.constantLift Λ B) := by
  have up : ∀ {T : M.Sub Unit}, T ≤ S → F (x ⊓ CompletedSubspaceFamily.constantLift Λ T) ≤ F (x ⊓ CompletedSubspaceFamily.constantLift Λ S) := fun {T} hT ↦ by
    have hc : CompletedSubspaceFamily.constantLift Λ T ≤ CompletedSubspaceFamily.constantLift Λ S := by rw [← inf_eq_left.2 hT, CompletedSubspaceFamily.const_family_inf]; exact inf_le_right
    exact F.monotone (inf_le_inf_left _ hc)
  have hP := hF.cell_extension_le_of_le_const hLeftSummandCompatible (x := x ⊓ CompletedSubspaceFamily.constantLift Λ A) inf_le_right
  have hQ := hF.cell_extension_le_of_le_const hRightSummandCompatible (x := x ⊓ CompletedSubspaceFamily.constantLift Λ B) inf_le_right
  have bot := (hAB.mono hP hQ).eq_bot
  refine (ContinuousValuedLattice.eq_of_le_of_val_le (sup_le (up hA) (up hB)) ?_).symm
  have mod := ContinuousValuedLattice.val_sup_add_val_inf (F (x ⊓ CompletedSubspaceFamily.constantLift Λ A)) (F (x ⊓ CompletedSubspaceFamily.constantLift Λ B))
  rw [bot, NormalizedCompleteValuedLattice.val_bot, hF.val, hF.val] at mod
  linarith [hF.val (x ⊓ CompletedSubspaceFamily.constantLift Λ S), val_inf_const_le_of_pointwise_le x fun t ↦ val_eq_sup_le_add (h t)]

open ValuedFiltration in
/-- Cell specialization preserves compatibility with an opposite pair when both cell filtrations and all input evaluations are compatible with that pair. -/
theorem cell_extension_compatible_of_pointwise {n n' : M.F} (hn : IsOppositeFiltration n n') (hz : IsSplitAlongFiltration n n' c.z) (hz' : IsSplitAlongFiltration n n' c.z')
    {x} (hx : ∀ t, IsSplitElement n n' (x.1 t)) : IsSplitElement n n' (F x) := by
  have hk := parallel_set_reciprocal_of_opposites hn c.opposite_pairs hz hz'
  refine (IsOppositeFiltration.is_split_element_iff_step_decomposition hn (F x)).2 fun a ha ↦ ?_
  have e := hF.cell_extension_inf_const_split x le_top le_top (IsOppositeFiltration.isCompl_steps_of_atomless_level hn ha).disjoint (hk.1 a) (hk.2 (-a)) fun t ↦ by
    rw [inf_top_eq]; exact (IsOppositeFiltration.is_split_element_iff_step_decomposition hn _).1 (hx t) a ha
  rw [CompletedSubspaceFamily.const_family_top, inf_top_eq] at e
  have part : ∀ {T : M.Sub Unit}, IsSplitElement c.z c.z' T → F (x ⊓ CompletedSubspaceFamily.constantLift Λ T) ≤ F x ⊓ T := fun hT ↦
    le_inf (F.monotone inf_le_left) (hF.cell_extension_le_of_le_const hT inf_le_right)
  exact le_antisymm (e.le.trans (sup_le_sup (part (hk.1 a)) (part (hk.2 (-a))))) (sup_le inf_le_left inf_le_left)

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
open CompletedSubspaceFamily in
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
  ValuedFiltration.ext (funext fun _ ↦ (CompletedSubspaceFamily.is_cell_specialization_order_map j s c).constantLift _)
theorem cell_specialization_compatible : ValuedFiltration.IsSplitAlongFiltration c.z c.z' (ξ.gradedJetEvaluation j s c) := fun _ ↦ (CompletedSubspaceFamily.is_cell_specialization_order_map j s c).pairwise_split _
theorem cell_specialization_succ_scaled_cell : ξ.gradedJetEvaluation (j + 1) s (c.smul Λ.q) = ξ.gradedJetEvaluation j s c :=
  ValuedFiltration.ext (funext fun _ ↦ (CompletedSubspaceFamily.is_cell_specialization_order_map _ s _).eq_of_same_limit_data (CompletedSubspaceFamily.is_cell_specialization_order_map j s c).appendProjectiveDigit _)
theorem cell_specialization_congr (c' : IntegralOppositePair M) (m : ℤ) (hz : c'.z = c.z.translateLevels m)
    (hz' : c'.z' = c.z'.translateLevels (-m)) :
    ξ.gradedJetEvaluation j s c' = ξ.gradedJetEvaluation j s c :=
  ValuedFiltration.ext (funext fun _ ↦ (CompletedSubspaceFamily.is_cell_specialization_order_map j s c').eq_of_same_limit_data ((CompletedSubspaceFamily.is_cell_specialization_order_map j s c).congr m hz hz') _)
theorem _root_.Shukta.PolynomialFiltrations.FiniteGradedFamilyFiltration.to_completed_filtration_specialization (b : FiniteGradedFamilyFiltration M) :
    (b.toCompletedFiltration Λ j).gradedJetEvaluation j s c =
      b.gradedJetEvaluation (projectiveChartMatrix (Λ.inverseIterate j s)) (by rw [projective_chart_det_eq_one]; exact one_ne_zero) c :=
  ValuedFiltration.ext (funext fun _ ↦ (CompletedSubspaceFamily.is_cell_specialization_order_map j s c).cell_extension_gen_base_level _ (b.deg _))
theorem cell_specialization_gl_equivariant [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.changeProjectiveCoordinates γ).gradedJetEvaluation j s c = ξ.gradedJetEvaluation j (γ • s) c :=
  ValuedFiltration.ext (funext fun _ ↦ (CompletedSubspaceFamily.is_cell_specialization_order_map j (γ • s) c).changeProjectiveCoordinates γ (CompletedSubspaceFamily.is_cell_specialization_order_map j s c) rfl _)
open RankedSubspaceSystem in
theorem cell_specialization_hom {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A) (c' : IntegralOppositePair N)
    (hz : c'.z = mapFiltration φ hφ c.z) (hz' : c'.z' = mapFiltration φ hφ c.z') :
    (ξ.hom φ hφ).gradedJetEvaluation j s c' = mapFiltration φ hφ (ξ.gradedJetEvaluation j s c) :=
  ValuedFiltration.ext (funext fun _ ↦ (CompletedSubspaceFamily.is_cell_specialization_order_map j s c).hom φ hφ (CompletedSubspaceFamily.is_cell_specialization_order_map j s c') hz hz' _)
theorem pairing_sub_le_cell_specialization (y : M.F) : asymptoticJetPairing s y ξ - asymptoticJetPairing s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    conePairing (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.gradedJetEvaluation j s c) :=
  (CompletedSubspaceFamily.is_cell_specialization_order_map j s c).bundle_slope_pairing_sub_le y ξ
theorem specialization_dist_le_four_mul_rank (c' : IntegralOppositePair M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, IsSplitBy A B (c.z.step a) ∧ IsSplitBy A B (c.z'.step a) ∧
      IsSplitBy A B (c'.z.step a) ∧ IsSplitBy A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A)
    (a : ℝ) :
    ContinuousValuedLattice.valuationDistance ((ξ.gradedJetEvaluation j s c).step a) ((ξ.gradedJetEvaluation j s c').step a) ≤ 4 * RankedSubspaceSystem.subspaceRank B :=
  (CompletedSubspaceFamily.is_cell_specialization_order_map j s c).maximizer_valuation_comparison (CompletedSubspaceFamily.is_cell_specialization_order_map j s c') hAB hs he _
open ValuedFiltration in
/-- Filtration specialization is compatible with an opposite pair when the cell and all projective evaluations are compatible with it. -/
theorem filtration_specialization_compatible {n n' : M.F} (hn : IsOppositeFiltration n n') (hξ : ∀ t, IsSplitAlongFiltration n n' (ξ.evaluationFiber t))
    (hz : IsSplitAlongFiltration n n' c.z) (hz' : IsSplitAlongFiltration n n' c.z') : IsSplitAlongFiltration n n' (ξ.gradedJetEvaluation j s c) :=
  fun a ↦ (CompletedSubspaceFamily.is_cell_specialization_order_map j s c).cell_extension_compatible_of_pointwise hn hz hz' fun t ↦ hξ t a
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

private theorem pair_law_self_eq_map_diag (x : ValuedFiltration L) : jointSlopeMeasure x x = x.slopeMeasure.map fun t ↦ (t, t) := by
  refine (joint_slope_measure_eq_of_rectangle (μ := x.slopeMeasure.map fun t ↦ (t, t)) x x fun a b ↦ ?_)
  rw [measureReal_def, Measure.map_apply (measurable_id'.prodMk measurable_id')
    (measurableSet_Ici.prod measurableSet_Ici), ← measureReal_def]
  have e : (fun t : ℝ ↦ (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext t; simp
  rw [e, slope_measure_real_Ici]
  rcases le_total a b with hab | hab <;> simp [hab, x.anti hab]

private theorem inner_single_step_eq_tail_integral (hx : Φ.Rep f x) (a : ℝ) :
    conePairing (unitStep (x.step a)) x = ∫ ω in f ⁻¹' Ici a, f ω ∂ν := by
  have hm : Measurable fun t : ℝ ↦ if a ≤ t then t else 0 :=
    Measurable.ite measurableSet_Ici measurable_id measurable_const
  have hComparisonInequality : Measurable fun p : ℝ × ℝ ↦ if a ≤ p.1 then p.2 else 0 :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst) measurable_snd measurable_const
  rw [pairing_unit_step_eq_integral_snd_tail, pair_law_self_eq_map_diag, integral_map (measurable_id'.prodMk measurable_id').aemeasurable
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

theorem pair_law_eq_map_of_flat_rep (hx : Φ.Rep f x) (hy : Φ.Rep g y) : jointSlopeMeasure x y = ν.map fun ω ↦ (f ω, g ω) := by
  refine joint_slope_measure_eq_of_rectangle x y fun a b ↦ ?_
  rw [measureReal_def, Measure.map_apply ((Φ.profile_measurable hx).prodMk (Φ.profile_measurable hy))
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, ← measureReal_def,
    (represents_superlevel_step hx a).val_inf_eq_measure_inter (represents_superlevel_step hy b)]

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
      ← integral_indicator (hA.profile_measurable.union hB.profile_measurable), ← integral_indicator (hA.profile_measurable.inter hB.profile_measurable),
      ← integral_indicator hA.profile_measurable, ← integral_indicator hB.profile_measurable,
      ← integral_add (hf.indicator (hA.profile_measurable.union hB.profile_measurable)) (hf.indicator (hA.profile_measurable.inter hB.profile_measurable)),
      ← integral_add (hf.indicator hA.profile_measurable) (hf.indicator hB.profile_measurable)]
    simp only [indicator_union_add_inter_apply]
  rw [mk_preimage_prod, ← (hA.meet_closed hB).cone_pairing_eq_joint_moment hx]
  linarith [inf a b, sup a b, hy0 a, hNormNonneg b]

theorem tail_energy_eq_integral_sq (hx : Φ.Rep f x) (hy : Φ.Rep g y) a :
    tailSecondMoment x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  have hG := (Φ.profile_measurable hx).prodMk (Φ.profile_measurable hy)
  rw [tailSecondMoment, pair_law_eq_map_of_flat_rep hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici)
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

end Shukta.ValuedFiltration.Flat
namespace Shukta.ValuedFiltration
open MetricCone
namespace Flat
variable {L : Type*} [NormalizedCompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : ValuedFiltration L} {A B : Set Ω} {S T : L}

theorem RepresentsMeasurableSet.eq_of_same_limit_data (hS : Φ.RepresentsMeasurableSet A S) (hT : Φ.RepresentsMeasurableSet A T) : S = T := by
  have h := congrArg (fun w : ValuedFiltration L ↦ w.step 1) (Flat.eq_of_same_limit_data hS.rep hT.rep)
  simpa only [unit_step_eq_element_of_pos_le_one _ one_pos le_rfl] using h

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
  rw [(opposite_pairs hx hy').opposite_eq_of_mem_parallel_set h (pairwise_split hx hy' hy)]
  exact hy'

variable [IsFiniteMeasure ν]
theorem represents_empty_bot (Φ : Flat L ν) : Φ.RepresentsMeasurableSet ∅ ⊥ := by
  obtain ⟨S, hS⟩ := exists_subspace_rep_measurable_set Φ MeasurableSet.empty
  have e : S = ⊥ := by
    by_contra hSideCondition
    have statusFlagWeight := ContinuousValuedLattice.strict (bot_lt_iff_ne_bot.2 hSideCondition)
    rw [hS.stepBoxUnion_val_eq_measure, NormalizedCompleteValuedLattice.val_bot] at statusFlagWeight
    simp at statusFlagWeight
  exact e ▸ hS

theorem represents_univ_top (Φ : Flat L ν) : Φ.RepresentsMeasurableSet univ ⊤ := by
  obtain ⟨S, hS⟩ := exists_subspace_rep_measurable_set Φ MeasurableSet.univ
  have e : S = ⊤ := by
    by_contra hSideCondition
    have statusFlagWeight := ContinuousValuedLattice.strict (lt_top_iff_ne_top.2 hSideCondition)
    rw [hS.stepBoxUnion_val_eq_measure, real_mass_eq_total_rank Φ] at statusFlagWeight
    exact lt_irrefl (totalValuation L) statusFlagWeight
  exact e ▸ hS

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
  rw [← ValuedFiltration.ext (funext fun a ↦ (represents_superlevel_step hy a).eq_of_same_limit_data (h a))]
  exact hy

theorem translateLevels (hx : Φ.Rep f x) c : Φ.Rep (fun ω ↦ f ω + c) (x.translateLevels c) := by
  refine flat_rep_of_superlevel_steps ((Φ.profile_measurable hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a ↦ ?_
  rw [step_translate_levels]
  refine (represents_superlevel_step hx (a - c)).congr ?_
  ext ω
  simp
end Flat

/-- Two compatible opposite families admit simultaneous flat representations as functions and their negatives. -/
theorem IsCompatibleOppositeFamily.exists_common_flat_of_opposite_families {L} [NormalizedCompleteValuedLattice L] {J} [Fintype J] {x x' : J → ValuedFiltration L}
    (h : IsCompatibleOppositeFamily x x') : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν)
      (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω ↦ -f j ω) (x' j) := by
  have hc : IsCompatibleOppositeFamily (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨by rintro (j | j); exacts [h.opposite_pairs j, (h.opposite_pairs j).symm], ?_⟩
    rintro (i | i) (k | k)
    · exact h.pairwise_split i k
    · exact (h.pairwise_split i k).symm
    · exact ⟨(h.pairwise_split i k).1.symm, (h.pairwise_split i k).2.symm⟩
    · exact ⟨(h.pairwise_split i k).2.symm, (h.pairwise_split i k).1.symm⟩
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
  have hScalarSignOrAnnihilation : 0 < q := by linarith
  have hx := div_pos ht hμ
  set k := ⌈logb q (t / μ)⌉
  have hk := (rpow_intCast q k).symm
  have hb := rpow_logb hScalarSignOrAnnihilation hq.ne' hx
  constructor
  · have : t / μ ≤ q ^ k := by
      rw [hk, ← hb]
      exact rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil _)
    rw [div_le_iff₀ hμ] at this
    linarith
  · have : q ^ k < t / μ * q := by
      rw [hk, ← hb, ← rpow_add_one hScalarSignOrAnnihilation.ne']
      exact rpow_lt_rpow_of_exponent_lt hq (by exact_mod_cast Int.ceil_lt_add_one _)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hμ] at this
    linarith
theorem mul_geometric_level_le_of_index_lt (hq : 1 < q) (hμ : 0 < μ) {m n : ℤ} (h : m < n) :
    q * (μ * q ^ m) ≤ μ * q ^ n := by
  have h1 : q ^ (m + 1) ≤ q ^ n := zpow_le_zpow_right₀ hq.le (by omega)
  rw [zpow_add_one₀ (by linarith)] at h1
  nlinarith
theorem eq_of_same_limit_data (hq : 1 < q) (hμ : 0 < μ) {m n : ℤ} (hm : t ≤ μ * q ^ m ∧ μ * q ^ m < q * t)
    (hn : t ≤ μ * q ^ n ∧ μ * q ^ n < q * t) : m = n := by
  have hScalarSignOrAnnihilation : 0 < q := by linarith
  rcases lt_trichotomy m n with h | h | h
  · have := mul_geometric_level_le_of_index_lt hq hμ h
    nlinarith
  · exact h
  · have := mul_geometric_level_le_of_index_lt hq hμ h
    nlinarith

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

theorem inner_indicatorLp_eq_setIntegral {S : Set ℝ} (hS : MeasurableSet S) (g : Lp ℝ 2 n) :
    ⟪unitStep n hS, g⟫_ℝ = ∫ x in S, g x ∂n :=
  L2.inner_indicatorConstLp_one hS _ g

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
      simpa [hLimitExtendedDegreeLe, real_inner_comm _ g, inner_indicatorLp_eq_setIntegral, integral_neg] using hle _ (hI s t hst)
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

/-- Extends a local integral bound for a subadditive functional on nonnegative square integrable functions to the entire support interval. -/
theorem subadditive_bound_of_interval_bounds {lo hi δ ε : ℝ} (hlo : lo ≤ hi) (hδ : 0 < δ) (hs : ∀ᵐ x ∂n, x ∈ Icc lo hi)
    (F : (ℝ → ℝ) → ℝ)
    (hAdditivityLaw : ∀ φ ψ χ, IsNonnegSquareIntegrable n φ → IsNonnegSquareIntegrable n ψ → IsNonnegSquareIntegrable n χ → (∀ x, χ x = φ x + ψ x) → F χ ≤ F φ + F ψ)
    (hloc : ∀ t ∈ Icc lo hi, ∀ ψ, IsNonnegSquareIntegrable n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) →
      F ψ ≤ ε * ∫ x, ψ x ∂n)
    {ψ : ℝ → ℝ} (hψ : IsNonnegSquareIntegrable n ψ) : F ψ ≤ ε * ∫ x, ψ x ∂n := by
  have key (m : ℕ) : ∀ ψ, IsNonnegSquareIntegrable n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ≤ lo + m * δ) →
      F ψ ≤ ε * ∫ x, ψ x ∂n := by
    induction m with
    | zero =>
      intro ψ hψ hsup
      refine hloc lo ⟨le_rfl, hlo⟩ ψ hψ ?_
      filter_upwards [hs, hsup] with x hx h0 hSideCondition
      exact ⟨by linarith [hx.1], by simpa using h0 hSideCondition⟩
    | succ m ih =>
      intro ψ hψ hsup
      have hS : MeasurableSet (Iic (lo + m * δ)) := measurableSet_Iic
      have h1 := ih _ (hψ.nonneg_memLp_indicator hS) (ae_of_all _ fun x hx ↦ (indicator_apply_ne_zero.1 hx).1)
      have h2 := hloc (min (lo + (m + 1) * δ) hi)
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

/-- A subadditive functional on nonnegative square integrable functions is nonpositive if the local integral bounds decay linearly with interval width. -/
theorem subadditive_le_zero_of_local_linear {lo hi δ₀ C : ℝ} (hlo : lo ≤ hi) (hδ : 0 < δ₀) (hs : ∀ᵐ x ∂n, x ∈ Icc lo hi)
    (F : (ℝ → ℝ) → ℝ)
    (hAdditivityLaw : ∀ φ ψ χ, IsNonnegSquareIntegrable n φ → IsNonnegSquareIntegrable n ψ → IsNonnegSquareIntegrable n χ → (∀ x, χ x = φ x + ψ x) → F χ ≤ F φ + F ψ)
    (hloc : ∀ δ ∈ Ioo 0 δ₀, ∀ t ∈ Icc lo hi, ∀ ψ, IsNonnegSquareIntegrable n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) →
      F ψ ≤ C * δ * ∫ x, ψ x ∂n) {ψ : ℝ → ℝ} (hψ : IsNonnegSquareIntegrable n ψ) : F ψ ≤ 0 := by
  refine ge_of_tendsto (((by fun_prop : Continuous fun δ : ℝ ↦ C * δ * ∫ x, ψ x ∂n).tendsto'
    0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun δ base_error_le_comparison_error ↦
      subadditive_bound_of_interval_bounds hlo base_error_le_comparison_error.1 hs F hAdditivityLaw (hloc δ base_error_le_comparison_error) hψ)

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
  let y' : ∀ i, {a // ¬Z a} → (M i).F := fun i b ↦ y i b.1
  let z' : {a // ¬Z a} → N.F := fun b ↦ z b.1
  have key : Tendsto (fun i ↦ subspaceRank (matrixSpanSubspace v' fun k ↦ (a' k).elim ⊤ (filtrationStepFamily (y' i)))) l
      (𝓝 (subspaceRank (matrixSpanSubspace v' fun k ↦ (a' k).elim ⊤ (filtrationStepFamily z')))) := by
    refine tendsto_matrixSpan_rank_of_degree l M hM y' N hN z' (fun b ↦ hAtomlessLaw b.1 b.2) ?_ v' a'
    intro ρ' κ' _ _ _ w c β hw
    convert h w (fun k ↦ (c k).elim a₀ Subtype.val) β hw using 3 <;>
      funext k <;> cases c k <;> simp [y', z', hy, hz, h₀]
  rw [hs N z hz]
  exact key.congr fun i ↦ by rw [hs (M i) (y i) (hy i)]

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

open FiltrationMatrixInput in
omit [DecidableEq N] in
private theorem pair_input_valid {x x'} (hx : Q x) (hx' : Q x') ϑ :
    (commonRefinement x x' ϑ).IsAdmissibleInput Q :=
  ⟨fun b ↦ by cases b <;> simpa [commonRefinement], fun _ ↦ ⟨true, fun _ ↦ by simp [commonRefinement]⟩⟩

include r in
private theorem int_matrix_degree_eq_val {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}
    (statusFlagWeight : HasStdBasisCols v) {x : κ → IndexedPartitionFiltration N} (hx : ∀ i, Q (x i)) β :
    matrixFiltrationDegree v (fun i ↦ F (x i)) β = J ⟨v, x, β⟩ := by
  rw [← r.deg (⟨v, x, β⟩ : FiltrationMatrixInput N ρ κ) ⟨hx, statusFlagWeight⟩, integralDegreeFunctional_eq_degree]

open FiltrationMatrixInput in
include r h in
private theorem slope_moment_zero {x} (hx : Q x) : (F x).slopeMoment = 0 := by
  have statusFlagWeight : (diagonalEmbedding (fun _ : Unit ↦ x) fun _ ↦ 0).IsAdmissibleInput Q :=
    ⟨fun _ ↦ hx, fun j ↦ ⟨j, fun j' ↦ by simp [diagonalEmbedding]⟩⟩
  have e := h.degree_bounds_at_two_thousand.diag (fun _ : Unit ↦ x) (fun _ ↦ 0) fun _ ↦ hx
  rw [← r.deg _ statusFlagWeight, integralDegreeFunctional_eq_degree] at e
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
        rw [← r.deg _ (pair_input_valid hx hx' ϑ), integralDegreeFunctional_eq_degree]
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
  refine GaussianExcessLaw.filtration_law_eq_gaussian_of_excess fun ϑ ↦ ?_
  have e := h.pair I x IndexedPartitionFiltration.inducedConstruction ϑ hx hQ.zero hI.isChainCompatible_zeroFiltration
  rw [pair_val_eq_shift_add_excess_integral r hQ h hx hQ.zero, hI.l2Dist_zeroFiltration_eq_norm, r.zero, GaussianExcessLaw.excess_integral_pair_zero_eq] at e
  linarith

private theorem pair_val_sub_eq_local_shift {x x'} (hx : Q x) (hx' : Q x') {ϑ} (hStepNonneg : 0 ≤ ϑ) :
    J (FiltrationMatrixInput.commonRefinement x x' ϑ) - ϑ = ValuedFiltration.local_scalar_map_eq_valuation_shift (F x) (F x') ϑ := by
  rw [pair_val_eq_shift_add_excess_integral r hQ h hx hx', ValuedFiltration.shift_loss_eq_integral_excess _ _ _ hStepNonneg]
  ring
theorem realization_step_rank_eq_gaussian {x} (hx : Q x) b : RankedSubspaceSystem.subspaceRank ((F x).step b) = gaussianTailProb x.norm b := by
  rw [← RankedSubspaceSystem.lattice_val_eq_subspace_rank, ← ValuedFiltration.slope_measure_real_Ici, realization_law_eq_gaussian r hQ h hx, GaussianExcessLaw.gaussian_map_mul_tail_eq]
theorem realization_measure_singleton_zero {x} (hx : Q x) (h0 : x ≠ IndexedPartitionFiltration.inducedConstruction) b : (F x).slopeMeasure {b} = 0 := by
  rw [realization_law_eq_gaussian r hQ h hx]
  exact GaussianExcessLaw.gaussian_map_mul_singleton_zero (fun e ↦ h0 ((hQ.plus hx).norm_eq_zero_iff_eq_zeroFiltration.1 e)) b
open ValuedFiltration FiltrationMatrixInput Set in
theorem dist_sq_eq_norm_sq_sub_pairing {x x'} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ ↦ (J (commonRefinement x x' ϑ) - ϑ) + (J (commonRefinement x' x ϑ) - ϑ)) (Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, ((J (commonRefinement x x' ϑ) - ϑ) + (J (commonRefinement x' x ϑ) - ϑ)) := by
  have e : EqOn (fun ϑ ↦ (J (commonRefinement x x' ϑ) - ϑ) + (J (commonRefinement x' x ϑ) - ϑ))
      (fun ϑ ↦ local_scalar_map_eq_valuation_shift (F x) (F x') ϑ + local_scalar_map_eq_valuation_shift (F x') (F x) ϑ) (Ioi 0) := fun ϑ hStepNonneg ↦ by
    simp only [pair_val_sub_eq_local_shift r hQ h hx hx' (le_of_lt hStepNonneg), pair_val_sub_eq_local_shift r hQ h hx' hx (le_of_lt hStepNonneg)]
  have i₁ := integrableOn_shift_loss_pos (F x) (F x')
  have i₂ := integrableOn_shift_loss_pos (F x') (F x)
  refine ⟨(i₁.add i₂).congr_fun e.symm measurableSet_Ioi, ?_⟩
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
  have e : Set.EqOn (fun ϑ ↦ (J (FiltrationMatrixInput.commonRefinement x x' ϑ) - ϑ) + (J (FiltrationMatrixInput.commonRefinement x' x ϑ) - ϑ))
      (fun ϑ ↦ gaussianExcessIntegral (filtrationL2Dist I x x') ϑ + gaussianExcessIntegral (filtrationL2Dist I x x') ϑ)
      (Set.Ioi 0) := fun ϑ _ ↦ by
    simp only [h.pair I x x' ϑ hx hx' hc, h.pair I x' x ϑ hx' hx hc.symm, sym, add_sub_cancel_left]
  have d := (dist_sq_eq_norm_sq_sub_pairing r hQ h hx hx').2
  rw [setIntegral_congr_fun measurableSet_Ioi e, GaussianExcessLaw.integral_gaussianExcess_eq_sq] at d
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
  refine GaussianExcessLaw.eq_smul_of_norm_and_dist ?_ ?_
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
  refine SubspaceTerm.tendsto_subspaceTerm_rank l M' (fun i ↦ indexedStepFamily Q' (F' i)) M (indexedStepFamily Q' F) (fun v a ↦ ?_) w
  refine GaussianExcessLaw.tendsto_rat_matrix_rank_of_int_degree l M' hM' (fun i (c : {x // Q' x}) ↦ F' i c.1) M r.mass
    (fun c ↦ F c.1) (fun c ↦ c.1 = inducedConstruction) (a₀ := ⟨inducedConstruction, z⟩) rfl
    (fun i c (hc : c.1 = _) ↦ show F' i c.1 = 0 by rw [hc, h0])
    (fun c (hc : c.1 = _) ↦ show F c.1 = 0 by rw [hc, r.zero])
    (fun c hc b ↦ realization_measure_singleton_zero r hQ h (le _ c.2) hc b) (fun v a β statusFlagWeight ↦ ?_) v a
  have t := lim ⟨v, fun k ↦ (a k).1, β⟩ ⟨fun k ↦ (a k).2, statusFlagWeight⟩
  rw [← int_matrix_degree_eq_val r statusFlagWeight (fun k ↦ le _ (a k).2) β] at t
  simpa only [integralDegreeFunctional_eq_degree] using t

open IndexedPartitionFiltration in
private theorem rat_option_rank_eq_of_int_val_eq {idxType : Type} (x x' : idxType → IndexedPartitionFiltration N) (hx : ∀ a, Q (x a))
    (hx' : ∀ a, Q (x' a)) {a₀ : idxType} (z : x a₀ = inducedConstruction)
    (z' : ∀ a, x a = inducedConstruction → x' a = inducedConstruction)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → idxType)
      (β : κ → ℝ), HasStdBasisCols v → J ⟨v, fun i ↦ x' (a i), β⟩ = J ⟨v, fun i ↦ x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (idxType × ℝ)) :
    RankedSubspaceSystem.subspaceRank (M := M) (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ (a i).elim ⊤ (filtrationStepFamily fun c ↦ F (x' c))) =
      RankedSubspaceSystem.subspaceRank (M := M) (SubspaceSystem.Sub.matrixSupSubspace v fun i ↦ (a i).elim ⊤ (filtrationStepFamily fun c ↦ F (x c))) := by
  refine tendsto_nhds_unique tendsto_const_nhds (GaussianExcessLaw.tendsto_rat_matrix_rank_of_int_degree (⊤ : Filter Unit)
    (fun _ ↦ M) (fun _ ↦ r.mass) (fun _ c ↦ F (x' c)) M r.mass (fun c ↦ F (x c))
    (fun c ↦ x c = inducedConstruction) z
    (fun _ c hc ↦ show F (x' c) = 0 by rw [z' c hc, r.zero])
    (fun c hc ↦ show F (x c) = 0 by rw [hc, r.zero])
    (fun c hc b ↦ realization_measure_singleton_zero r hQ h (hx c) hc b) (fun v a β statusFlagWeight ↦ ?_) v a)
  show Tendsto (fun _ ↦ matrixFiltrationDegree v (fun k ↦ F (x' (a k))) β) ⊤ (𝓝 (matrixFiltrationDegree v (fun k ↦ F (x (a k))) β))
  rw [int_matrix_degree_eq_val r statusFlagWeight (fun k ↦ hx' (a k)), int_matrix_degree_eq_val r statusFlagWeight (fun k ↦ hx (a k)), e v a β statusFlagWeight]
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
  let F' : IndexedPartitionFiltration N → (M.gen (stepSubspaceImage Q F)).F := fun x ↦ if hx : Q x then (mem x hx).choose else 0
  have hF' : ∀ x, Q x → φ (F' x) = F x := fun x hx ↦ by
    simpa only [F', hx, ↓reduceDIte] using (mem x hx).choose_spec
  refine ⟨_, F', ⟨generated_inclusion_preserves_rank.totalValuation.symm.trans r.mass, ?_, fun s hs ↦ ?_⟩, fun ι _ ↦ ?_⟩
  · refine (isometry_map_filtration _ _).injective (?_ : φ (F' IndexedPartitionFiltration.inducedConstruction) = φ 0)
    exact (hF' _ hQ.zero).trans (r.zero.trans (map_filtration_zero _ _).symm)
  · rw [← r.deg s hs, integralDegreeFunctional_eq_degree, integralDegreeFunctional_eq_degree,
      ← GaussianExcessLaw.int_matrix_degree_map_eq generated_inclusion_preserves_rank s.v (fun i ↦ F' (s.x i)) s.β]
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

end Shukta
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

variable {N : Type} [AlphabetFamily N] [DecidableEq N]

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
