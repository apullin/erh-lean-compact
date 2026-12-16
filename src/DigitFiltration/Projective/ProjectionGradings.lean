module

public import ShuktaDegree.LatticeDegrees
public import PolynomialFiltration.GradedSaturation
import PolynomialFiltration.GeneratedPairings

/-! Constructs integer gradings from complementary filtration cuts and assembles endomorphisms from their graded blocks. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}
/-- The image of the full subspace under a system endomorphism. -/
def endomorphismImageTop (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : M.Sub Unit := SubspaceSystem.Sub.endomorphismImage f ⊤
def Stab (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (S : M.Sub Unit) := S.endomorphismImage f ≤ S
open RankedSubspaceSystem in
theorem rank_unit_subspace_image (u : M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ) {ι} [Fintype ι] (S : M.Sub ι) :
    subspaceRank (M := M) (S.endomorphismImage u.1) = subspaceRank S := by
  obtain ⟨φ, h, e⟩ := exists_hom_of_endomorphism_unit u
  exact e ι S ▸ h ι S
/-- A unit endomorphism induces a system homomorphism acting on all subspaces by its image map. -/
theorem exists_unit_subspace_system_hom (u : M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ) : ∃ φ : M.toSubspaceSystem.Hom M.toSubspaceSystem,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.endomorphismImage u.1 := (RankedSubspaceSystem.exists_hom_of_endomorphism_unit u).imp fun _ ⟨_, h⟩ ↦ h
/-- The system homomorphism obtained from the subspace image action of a unit endomorphism. -/
def unitSubspaceSystemHom (u : M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ) : M.toSubspaceSystem.Hom M.toSubspaceSystem := (exists_unit_subspace_system_hom u).choose
theorem unit_subspace_hom_app (u : M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ) ι [Fintype ι] (S : M.Sub ι) : (unitSubspaceSystemHom u).app ι S =
    S.endomorphismImage u.1 := (exists_unit_subspace_system_hom u).choose_spec ι S
theorem rank_unit_hom_app_unit u (S : M.Sub Unit) : RankedSubspaceSystem.subspaceRank (M := M) ((unitSubspaceSystemHom u).app Unit S)
    = RankedSubspaceSystem.subspaceRank S := by rw [unit_subspace_hom_app, rank_unit_subspace_image]
/-- Acts on a filtration by mapping its steps through the system homomorphism of a unit endomorphism. -/
def unitFiltrationAction (u : M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ) (x : M.F) := RankedSubspaceSystem.mapFiltration (unitSubspaceSystemHom u) (rank_unit_hom_app_unit u) x
theorem unit_filtration_action_step u (x : M.F) a : (unitFiltrationAction u x).step a = (x.step a).endomorphismImage
    u.1 := unit_subspace_hom_app ..
theorem unit_filtration_action_mul u u' (x : M.F) : unitFiltrationAction (u * u') x = unitFiltrationAction u (unitFiltrationAction u' x) := by
  ext1
  funext a
  simp [unit_filtration_action_step, SubspaceSystem.Sub.endomorphism_image_mul]
theorem unit_filtration_action_box u (x y : M.F) : unitFiltrationAction u (x ⊞₂ y) = unitFiltrationAction u x ⊞₂ unitFiltrationAction u y := RankedSubspaceSystem.map_filtration_convolution ..
theorem unit_filtration_action_smul u (c : ℝ≥0) (x : M.F) : unitFiltrationAction u (c • x) = c • unitFiltrationAction u x := RankedSubspaceSystem.map_filtration_smul ..
theorem unit_action_preserves_pairing u (x y : M.F) : conePairing (unitFiltrationAction u x) (unitFiltrationAction u y) = conePairing x y :=
  cone_pairing_map_isometry_zero (RankedSubspaceSystem.isometry_map_filtration _ _) (RankedSubspaceSystem.map_filtration_zero _ _) x y
theorem unit_filtration_action_eq_self {u} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : unitFiltrationAction u x = x := by
  ext1
  funext a
  rw [unit_filtration_action_step]
  exact RankedSubspaceSystem.eq_of_le_of_rank_ge (h a) (rank_unit_subspace_image u _).ge
section Calculus
variable {e f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra} {S : M.Sub Unit}
theorem endomorphism_image_mul_eq (f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismImageTop (f * g) = (endomorphismImageTop g).endomorphismImage f := SubspaceSystem.Sub.endomorphism_image_mul ..
theorem endomorphism_image_mul_le_left (f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismImageTop (f * g) ≤ endomorphismImageTop f := SubspaceSystem.Sub.endomorphism_image_top_mul_le f g
theorem endomorphism_image_top_add_le_sup (f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismImageTop (f + g) ≤ endomorphismImageTop f ⊔ endomorphismImageTop g := SubspaceSystem.Sub.endomorphism_image_add_le_sup ..
theorem endomorphism_image_eq_bot_iff : endomorphismImageTop f = ⊥ ↔ f = 0 := SubspaceSystem.Sub.endomorphism_image_top_eq_bot_iff
theorem end_image_le_idem_image_iff (he : e * e = e) : endomorphismImageTop f ≤ endomorphismImageTop e ↔ e * f = f := SubspaceSystem.Sub.endomorphism_image_le_idempotent_iff he
theorem subspace_image_le_endomorphism_image f (S : M.Sub Unit) : S.endomorphismImage f ≤ endomorphismImageTop f :=
  SubspaceSystem.Sub.endomorphism_image_mono f le_top
theorem rank_endomorphism_image_eq (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : RankedSubspaceSystem.subspaceRank (endomorphismImageTop f) = RankedSubspaceSystem.endomorphismRank f := rfl
theorem Stab.inducedConstruction (S : M.Sub Unit) : Stab 0 S := (SubspaceSystem.Sub.endomorphism_image_zero S).trans_le bot_le
theorem Stab.trivialObject (S : M.Sub Unit) : Stab 1 S := (SubspaceSystem.Sub.endomorphism_image_one S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S := open SubspaceSystem.Sub in (endomorphism_image_mul f g S).trans_le ((endomorphism_image_mono f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S :=
  (SubspaceSystem.Sub.endomorphism_image_add_le_sup f g S).trans (sup_le hf hg)
theorem Stab.subtractProfiles (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S :=
  (SubspaceSystem.Sub.endomorphism_image_sub_le_sup f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (SubspaceSystem.Sub.endomorphism_image_smul_le c f S).trans hf
theorem Stab.joinVal {J} {s : Finset J} {a : J → M.toSubspaceSystem.admissibleEndomorphismAlgebra} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := SubspaceSystem.Sub.endomorphism_image_sum_le_of_forall h
open RankedSubspaceSystem in
/-- An endomorphism vanishes if its rank is eventually bounded by a quantity tending to zero along a nontrivial filter. -/
theorem endomorphism_eq_zero_of_rank_tendsto {α} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, endomorphismRank f ≤ r n) : f = 0 :=
  endomorphism_rank_eq_zero_iff.1 (le_antisymm (ge_of_tendsto hr h) (endomorphism_rank_nonneg f))
end Calculus
/-- A complete family of pairwise orthogonal integer-indexed idempotents with summable rank-weighted squared indices. -/
structure IntegerProjectionGrading (M : RankedSubspaceSystem.{0} K) where
  π : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra
  idem : ∀ i, π i * π i = π i
  mul_eq_zero_of_ne : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, endomorphismImageTop (π i) = ⊤
  sq : Summable fun i : ℤ ↦ (i : ℝ) ^ 2 * RankedSubspaceSystem.subspaceRank (endomorphismImageTop (π i))
namespace IntegerProjectionGrading
variable (G : IntegerProjectionGrading M)
/-- The join of the images of all grading projections at or above the threshold. -/
def upperGradeSubspace (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, endomorphismImageTop (G.π l)
/-- The join of the images of all grading projections with indices strictly below the threshold. -/
def lowerGradeSubspace (i : ℤ) : M.Sub Unit := ⨆ l < i, endomorphismImageTop (G.π l)
/-- The grading projections vanish outside the interval from the negative cutoff up to the cutoff with the upper endpoint excluded. -/
def HasBoundedGradeSupport (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0
theorem grade_projection_mul_eq_if (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by split_ifs with h <;> grind only [G.idem, G.mul_eq_zero_of_ne]
theorem sum_mul_grade_projection_eq (a : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) {s} {i} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := open Finset in by
  simp only [sum_mul, mul_assoc, grade_projection_mul_eq_if, mul_ite, mul_zero, sum_ite_eq', hi, ite_true]
theorem sum_grade_projection_mul_mem {s : Finset ℤ} {i} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sum_mul_grade_projection_eq (fun _ ↦ 1) hi
theorem sum_grade_projections_mul_subset {s t} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s,
    G.π j := open Finset in by
  rw [mul_sum]
  exact sum_congr rfl fun i hi ↦ G.sum_grade_projection_mul_mem (h hi)
theorem summable_grade_projection_ranks : Summable fun i : ℤ ↦ RankedSubspaceSystem.subspaceRank (endomorphismImageTop (G.π i)) := open RankedSubspaceSystem in by
  apply G.sq.of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne 0] with i hi
  rw [Real.norm_of_nonneg (subspace_rank_nonneg _)]
  exact le_mul_of_one_le_left (subspace_rank_nonneg _) (by exact_mod_cast Int.add_one_le_iff.2 (sq_pos_of_ne_zero hi))
/-- The rank of the complement of a finite sum of grading projections tends to zero as the finite set exhausts the grades. -/
theorem tendsto_rank_one_sub_sum_projections : Tendsto (fun s : Finset ℤ ↦ RankedSubspaceSystem.endomorphismRank (1 - ∑ i ∈ s, G.π i)) atTop (𝓝
    0) := open RankedSubspaceSystem in by
  let e (s : Finset ℤ) := ∑ i ∈ s, π G i
  have id (s) := G.sum_grade_projections_mul_subset (subset_refl s)
  have hm : Monotone fun s ↦ endomorphismImageTop (e s) :=
    fun s t h ↦ (end_image_le_idem_image_iff (id t)).2 (G.sum_grade_projections_mul_subset h)
  have ht : ⨆ s, endomorphismImageTop (e s) = ⊤ :=
    top_unique $ G.total.ge.trans $ iSup_le fun i ↦ le_iSup_of_le {i} (by simp [e])
  have hl := (NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone hm).const_sub (val (⊤ : M.Sub Unit))
  rw [ht, sub_self] at hl
  exact hl.congr fun s ↦ sub_eq_of_eq_add' (rank_add_rank_of_is_compl (SubspaceSystem.Sub.is_compl_idempotent_image (id s))).symm
theorem summable_shifted_grade_second_moment (t : ℝ) : Summable fun i : ℤ ↦ (i + t) ^ 2 * RankedSubspaceSystem.subspaceRank (endomorphismImageTop (G.π i)) := open RankedSubspaceSystem in by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (sq_nonneg _) (subspace_rank_nonneg _))
    (fun i ↦ ?_) ((G.sq.mul_left 2).add (G.summable_grade_projection_ranks.mul_left (2 * t ^ 2)))
  nlinarith [mul_nonneg (sq_nonneg ((i : ℝ) - t)) (subspace_rank_nonneg (endomorphismImageTop (π G i)))]
theorem endomorphism_image_eq_iSup_grade_images (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismImageTop f = ⨆ i, endomorphismImageTop (f * G.π i) := by simp_rw [endomorphism_image_mul_eq, ← RankedSubspaceSystem.endomorphism_image_iSup, total]; rfl
theorem endomorphism_ext_mul_grade_right {f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero, ← endomorphism_image_eq_bot_iff, endomorphism_image_eq_iSup_grade_images G]
  simp [sub_mul, h, endomorphism_image_eq_bot_iff.2 rfl]
theorem endomorphism_ext_mul_grade_left {f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (endomorphism_eq_zero_of_rank_tendsto G.tendsto_rank_one_sub_sum_projections (.of_forall fun s ↦ ?_))
  conv_lhs => rw [← show (1 - ∑ i ∈ s, π G i) * (f - g) = f - g by simp [sub_mul, Finset.sum_mul, mul_sub, h]]
  exact (RankedSubspaceSystem.endomorphism_rank_mul_le_factors _ _).1
/-- Arbitrary endomorphism components on the grading projections can be combined into a single endomorphism extending each component. -/
theorem exists_endomorphism_of_grade_components (a : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) : ∃ u : M.toSubspaceSystem.admissibleEndomorphismAlgebra, ∀ i, u * G.π i = a i * G.π i := open RankedSubspaceSystem in by
  obtain ⟨u, hu⟩ := exists_rank_limit_of_summable_family (fun i ↦ a i * π G i)
    (Summable.of_nonneg_of_le (fun _ ↦ endomorphism_rank_nonneg _) (fun _ ↦ (endomorphism_rank_mul_le_factors _ _).2) G.summable_grade_projection_ranks)
  refine ⟨u, fun i ↦ sub_eq_zero.1 $ endomorphism_eq_zero_of_rank_tendsto hu ?_⟩
  filter_upwards [eventually_ge_atTop {i}] with s hs
  rw [← endomorphism_rank_neg, neg_sub, ← G.sum_mul_grade_projection_eq a (hs (by simp)), ← sub_mul]
  exact (endomorphism_rank_mul_le_factors _ _).1
/-- Acts on each graded component by multiplying it by the corresponding scalar. -/
def gradeScalarEndomorphism (f : ℤ → K) := (G.exists_endomorphism_of_grade_components fun i ↦ f i • 1).choose
theorem grade_scalar_end_mul_projection f (i : ℤ) : G.gradeScalarEndomorphism f * G.π i = f i • G.π i := by
  unfold gradeScalarEndomorphism
  simpa using (exists_endomorphism_of_grade_components G fun i ↦ f i • 1).choose_spec i
theorem grade_projection_mul_scalar_end f (i : ℤ) : G.π i * G.gradeScalarEndomorphism f = f i • G.π i := endomorphism_ext_mul_grade_right G fun j ↦ by
  simp +contextual [mul_assoc, grade_scalar_end_mul_projection, grade_projection_mul_eq_if, smul_ite]
theorem grade_scalar_endomorphism_mul (f g : ℤ → K) : G.gradeScalarEndomorphism (f * g) = G.gradeScalarEndomorphism f * G.gradeScalarEndomorphism g := G.endomorphism_ext_mul_grade_right fun i ↦ by
  simp [mul_assoc, grade_scalar_end_mul_projection, smul_smul, mul_comm]
theorem grade_scalar_endomorphism_add (f g : ℤ → K) : G.gradeScalarEndomorphism (f + g) = G.gradeScalarEndomorphism f + G.gradeScalarEndomorphism g := G.endomorphism_ext_mul_grade_right fun i ↦ by simp [add_mul, grade_scalar_end_mul_projection, add_smul]
theorem grade_scalar_endomorphism_smul (c : K) (f : ℤ → K) : G.gradeScalarEndomorphism (c • f) = c • G.gradeScalarEndomorphism f := G.endomorphism_ext_mul_grade_right fun i ↦ by simp [grade_scalar_end_mul_projection, smul_smul, smul_eq_mul]
theorem grade_scalar_endomorphism_one : G.gradeScalarEndomorphism 1 = 1 := G.endomorphism_ext_mul_grade_right fun i ↦ by simp [grade_scalar_end_mul_projection]
/-- A subspace stabilized by every grade block of an endomorphism is stabilized by the whole endomorphism. -/
theorem stabilizes_of_all_grade_blocks {f} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j)
    S) :
    Stab f S := open RankedSubspaceSystem Finset in by
  let e (s : Finset ℤ) := ∑ i ∈ s, π G i
  let b s := e s * f * e s
  refine le_of_eventually_le_sup_rank_zero (l := atTop) (T := fun s ↦ endomorphismImageTop (f - b s)) ?_ (.of_forall fun s ↦ ?_)
  · refine squeeze_zero (fun _ ↦ subspace_rank_nonneg _) (fun s ↦ ?_) (by simpa [e] using G.tendsto_rank_one_sub_sum_projections.const_mul 2)
    rw [show f - b s = (1 - e s) * f + e s * f * (1 - e s) by
      dsimp only [b]
      rw [sub_mul, one_mul, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel], two_mul]
    exact (endomorphism_rank_add_le _ _).trans (add_le_add (endomorphism_rank_mul_le_factors _ _).1 (endomorphism_rank_mul_le_factors _ _).2)
  · have hs : Stab (b s) S := by
      simp only [b, e, sum_mul, mul_sum]
      exact Stab.joinVal fun i _ ↦ Stab.joinVal fun j _ ↦ h j i
    simpa only [add_sub_cancel] using (SubspaceSystem.Sub.endomorphism_image_add_le_sup (b s) (f - b s) S).trans (sup_le_sup hs (subspace_image_le_endomorphism_image _ _))
theorem grade_scalar_stabilizes_of_projections {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.gradeScalarEndomorphism f) S := G.stabilizes_of_all_grade_blocks fun i j ↦ by
  rw [grade_projection_mul_scalar_end, smul_mul_assoc]
  exact ((hS i).mul (hS j)).smul _
def uniformEventProb (s : Set ℤ) := G.gradeScalarEndomorphism (s.indicator 1)
open Classical in
theorem grade_set_projection_mul_grade s (i : ℤ) : G.uniformEventProb s * G.π i = if i ∈ s then G.π i else 0 := by simp [uniformEventProb, grade_scalar_end_mul_projection, Set.indicator_apply, ite_smul]
theorem grade_set_projection_mul (s t : Set ℤ) : G.uniformEventProb s * G.uniformEventProb t = G.uniformEventProb (s ∩ t) := by simp [uniformEventProb, ← grade_scalar_endomorphism_mul, Set.inter_indicator_one]
theorem grade_set_projection_idempotent (s : Set ℤ) : G.uniformEventProb s * G.uniformEventProb s = G.uniformEventProb s := by simp [grade_set_projection_mul]
theorem one_sub_grade_set_projection (s : Set ℤ) : 1 -                  G.uniformEventProb s = G.uniformEventProb sᶜ := G.endomorphism_ext_mul_grade_right fun i ↦ by
  by_cases h : i ∈ s <;> simp [h, sub_mul, grade_set_projection_mul_grade]
open Set in
theorem grade_tail_projection_sub_succ (i : ℤ) : G.uniformEventProb (Ici i) - G.uniformEventProb (Ici (i + 1)) = G.π i := endomorphism_ext_mul_grade_right G fun j ↦ by
  simp only [sub_mul, grade_set_projection_mul_grade, grade_projection_mul_eq_if, mem_Ici]
  split_ifs <;> first | omega | simp_all
theorem image_grade_set_projection_eq_iSup f (s : Set ℤ) : (endomorphismImageTop (G.uniformEventProb s)).endomorphismImage f = ⨆ l ∈ s, endomorphismImageTop (f *
    G.π l) := by
  rw [← endomorphism_image_mul_eq, endomorphism_image_eq_iSup_grade_images G]
  exact iSup_congr fun l ↦ by by_cases h : l ∈ s <;> simp [mul_assoc, grade_set_projection_mul_grade, h, endomorphism_image_eq_bot_iff.2 rfl]
theorem grade_set_projection_image_eq_iSup (s : Set ℤ) : endomorphismImageTop (G.uniformEventProb s) = ⨆ l ∈ s, endomorphismImageTop (G.π l) := by simpa [SubspaceSystem.Sub.endomorphism_image_one] using image_grade_set_projection_eq_iSup G 1 s
theorem upper_grade_subspace_eq_proj_image (i : ℤ) : G.upperGradeSubspace i = endomorphismImageTop (G.uniformEventProb (Set.Ici i)) := Eq.symm $ grade_set_projection_image_eq_iSup G _
theorem lower_grade_subspace_eq_proj_image (i : ℤ) : G.lowerGradeSubspace i = endomorphismImageTop (G.uniformEventProb (Set.Iio i)) := Eq.symm $ grade_set_projection_image_eq_iSup G _
theorem upper_grade_subspace_antitone : Antitone G.upperGradeSubspace := fun _ _ h ↦ biSup_mono fun _ hl ↦ h.trans hl
theorem lower_grade_subspace_monotone : Monotone G.lowerGradeSubspace :=
  fun _ _ h ↦ biSup_mono fun _ hl ↦ hl.trans_le h
theorem projection_image_le_upper_grade {i l} (h : i ≤ l) : endomorphismImageTop (G.π l) ≤ G.upperGradeSubspace i := le_iSup₂_of_le l h le_rfl
theorem projection_image_le_lower_grade {i l} (h : l < i) : endomorphismImageTop (G.π l) ≤ G.lowerGradeSubspace i := le_iSup₂_of_le l h le_rfl
theorem isCompl_steps_of_atomless_level (i : ℤ) : IsCompl (G.upperGradeSubspace i) (G.lowerGradeSubspace i) := by
  rw [upper_grade_subspace_eq_proj_image, lower_grade_subspace_eq_proj_image, ← Set.compl_Ici, ← one_sub_grade_set_projection]
  exact SubspaceSystem.Sub.is_compl_idempotent_image (grade_set_projection_idempotent G _)
theorem image_upper_grade_eq_iSup f (i : ℤ) : (G.upperGradeSubspace i).endomorphismImage f = ⨆ l ≥ i, endomorphismImageTop (f * G.π l) := G.upper_grade_subspace_eq_proj_image i ▸ G.image_grade_set_projection_eq_iSup f _
theorem image_lower_grade_eq_iSup f (i : ℤ) : (G.lowerGradeSubspace i).endomorphismImage f = ⨆ l < i, endomorphismImageTop (f * G.π l) := G.lower_grade_subspace_eq_proj_image i ▸ G.image_grade_set_projection_eq_iSup f _
/-- A subspace is stabilized by every grading projection exactly when it splits along every pair of complementary grading cuts. -/
theorem stabilizes_projections_iff_splits (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.upperGradeSubspace i ⊔ S ⊓ G.lowerGradeSubspace i
    := open Set in by
  have q (i : ℤ) := SubspaceSystem.endomorphism_stable_iff_idempotent_split (G.grade_set_projection_idempotent (Ici i)) S
  simp only [← endomorphismImageTop.eq_def, one_sub_grade_set_projection, compl_Ici, ← upper_grade_subspace_eq_proj_image, ← lower_grade_subspace_eq_proj_image] at q
  simp only [← q]
  exact ⟨fun h i ↦ G.grade_scalar_stabilizes_of_projections h _, fun h i ↦ G.grade_tail_projection_sub_succ i ▸ Stab.subtractProfiles (h i) (h (i + 1))⟩
/-- Reverses the integer grading by replacing each index with its negative minus one. -/
def reverseIntegerGrading : IntegerProjectionGrading M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  mul_eq_zero_of_ne i j h := G.mul_eq_zero_of_ne _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i ↦ le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ ↦ -i - 1 := fun i j (h : -i - 1 = -j - 1) ↦ by omega
    simpa [Function.comp_def] using (G.summable_shifted_grade_second_moment 1).comp_injective inj
theorem reverse_grading_upper_eq_lower (i : ℤ) : G.reverseIntegerGrading.upperGradeSubspace i = G.lowerGradeSubspace (-i) := le_antisymm (iSup₂_le fun _ _ ↦ projection_image_le_lower_grade G (by omega))
  (iSup₂_le fun l _ ↦ le_iSup₂_of_le (-l - 1) (by omega) (by simp [reverseIntegerGrading]))
/-- The rank of the projection on a set of grades is at most the sum of the ranks of those grades. -/
theorem rank_grade_set_projection_le_tsum (s : Set ℤ) : RankedSubspaceSystem.subspaceRank (endomorphismImageTop (G.uniformEventProb s)) ≤ ∑' l, s.indicator (fun l ↦ RankedSubspaceSystem.subspaceRank (endomorphismImageTop
    (G.π l))) l := by
  rw [grade_set_projection_image_eq_iSup, iSup_subtype', ← tsum_subtype]
  exact NormalizedCompleteValuedLattice.val_iSup_le_tsum_of_summable (a := fun l : s ↦ endomorphismImageTop (π G l))
    (G.summable_grade_projection_ranks.subtype s)
theorem tendsto_index_mul_upper_grade_rank : Tendsto (fun n : ℕ ↦ (n : ℝ) * RankedSubspaceSystem.subspaceRank (G.upperGradeSubspace n)) atTop (𝓝 0) := open RankedSubspaceSystem Set in by
  refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg n.cast_nonneg (subspace_rank_nonneg _))
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (∑' l : ℤ, (l : ℝ) ^ 2 * subspaceRank (endomorphismImageTop (π G l))))
  rw [upper_grade_subspace_eq_proj_image]
  refine (mul_le_mul_of_nonneg_left (G.rank_grade_set_projection_le_tsum _) n.cast_nonneg).trans ?_
  rw [← tsum_mul_left, ← tsum_div_const]
  refine ((G.summable_grade_projection_ranks.indicator _).mul_left _).tsum_le_tsum ?_ (G.sq.div_const _)
  intro l
  have h0 := subspace_rank_nonneg (endomorphismImageTop (π G l))
  by_cases h : l ∈ Ici (n : ℤ)
  · rw [indicator_of_mem h, le_div_iff₀ (Nat.cast_pos.2 hn), mul_right_comm, ← pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n.cast_nonneg (by exact_mod_cast h) 2) h0
  · rw [indicator_of_notMem h, mul_zero]
    positivity
theorem iSup_upper_grade_eq_top : ⨆ i, G.upperGradeSubspace i = ⊤ := top_unique $ G.total.ge.trans $ iSup_mono fun _ ↦ G.projection_image_le_upper_grade le_rfl
theorem iInf_upper_grade_eq_bot : ⨅ i, G.upperGradeSubspace i = ⊥ := open RankedSubspaceSystem in by
  apply NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos
  refine ge_of_tendsto (tendsto_index_mul_upper_grade_rank G) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  exact (subspace_rank_mono (iInf_le _ (n : ℤ))).trans (le_mul_of_one_le_left (subspace_rank_nonneg _) (by exact_mod_cast hn))
open Int in
theorem upper_grade_steps_form_filtration : IsValuedFiltration fun a : ℝ ↦ G.upperGradeSubspace ⌈a - 1 / 2⌉ := open RankedSubspaceSystem Set in by
  let c (a : ℝ) := ⌈a - 1 / 2⌉
  have hc (a : ℝ) : (c a : ℝ) - 1 / 2 < a := by dsimp [c]; linarith [ceil_lt_add_one (a - 1 / 2)]
  have hs : Function.Surjective c := fun i ↦ ⟨i + 1 / 2, by simp [c]⟩
  have ha (H : IntegerProjectionGrading M) : Antitone (H.upperGradeSubspace ∘ c) :=
    H.upper_grade_subspace_antitone.comp_monotone fun _ _ h ↦ ceil_mono (sub_le_sub_right h _)
  have hv (H) := strictMono_subspace_rank.monotone.comp_antitone (ha H)
  have pos (H : IntegerProjectionGrading M) : IntegrableOn (fun a ↦ a * val (H.upperGradeSubspace (c a))) (Ioi 0) := by
    refine integrable_mul_of_summable_step_bound (fun _ ↦ subspace_rank_nonneg _) (H.summable_shifted_grade_second_moment (1 / 2))
      (hv H) (fun _ ↦ subspace_rank_nonneg _) fun a _ ↦ ?_
    rw [upper_grade_subspace_eq_proj_image]
    refine (ENNReal.ofReal_le_ofReal (H.rank_grade_set_projection_le_tsum _)).trans_eq ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ indicator_nonneg (fun _ _ ↦ subspace_rank_nonneg _) _) (H.summable_grade_projection_ranks.indicator _)]
    refine tsum_congr fun l ↦ ?_
    simp +contextual [indicator_apply, c, ceil_le, apply_ite]
  refine ⟨ha G, fun a ↦ ?_, (hs.iSup_comp _).trans G.iSup_upper_grade_eq_top, (hs.iInf_comp _).trans G.iInf_upper_grade_eq_bot, pos G, ?_⟩
  · refine le_antisymm (le_iInf₂ fun _ h ↦ ha G h.le) ?_
    obtain ⟨b, hb, hba⟩ := exists_between (hc a)
    exact iInf₂_le_of_le b hba (G.upper_grade_subspace_antitone (le_ceil_iff.2 (by linarith)))
  have hp := pos G.reverseIntegerGrading
  rw [← neg_zero] at hp
  refine hp.comp_neg_Iio.mono' (measurable_id.mul (measurable_const.sub (hv G).measurable)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun a h ↦ ?_)
  have hc' : M.totalValuation - val (G.upperGradeSubspace (c a)) = subspaceRank (G.lowerGradeSubspace (c a)) :=
    sub_eq_of_eq_add' (rank_add_rank_of_is_compl (G.isCompl_steps_of_atomless_level (c a))).symm
  rw [total_valuation_eq_total_mass, hc', norm_mul, Real.norm_of_nonpos h.le, Real.norm_of_nonneg (subspace_rank_nonneg _), reverse_grading_upper_eq_lower]
  refine mul_le_mul_of_nonneg_left (subspace_rank_mono (G.lower_grade_subspace_monotone ?_)) (neg_nonneg.2 h.le)
  exact le_neg.2 (ceil_le.2 (by push_cast; linarith [hc a]))
theorem lower_grade_steps_form_filtration : IsValuedFiltration fun a : ℝ ↦ G.lowerGradeSubspace (-⌈a - 1 / 2⌉) := by simpa only [reverse_grading_upper_eq_lower] using upper_grade_steps_form_filtration G.reverseIntegerGrading
/-- The decreasing filtration obtained by rounding to half-integer thresholds and taking the upper graded tails. -/
def gradingFiltration : M.F := G.upper_grade_steps_form_filtration.actOnFiltration2
def w' : M.F := G.lower_grade_steps_form_filtration.actOnFiltration2
theorem grading_filtration_step (a : ℝ) : G.gradingFiltration.step a = G.upperGradeSubspace ⌈a - 1 / 2⌉ := rfl
theorem opposite_grading_filtration_step (a : ℝ) : G.w'.step a = G.lowerGradeSubspace (-⌈a - 1 / 2⌉) := rfl
open Int in
theorem grading_filtrations_are_opposite : ValuedFiltration.IsOppositeFiltration G.gradingFiltration G.w' := by
  refine ValuedFiltration.is_opposite_of_isCompl_on_dense ((Set.countable_range fun i : ℤ ↦ (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha ↦ ?_
  rw [grading_filtration_step, opposite_grading_filtration_step, neg_eq_iff_eq_neg.2 ?_]
  · exact isCompl_steps_of_atomless_level G _
  rw [ceil_eq_iff]
  push_cast
  have h := (le_ceil (a - 1 / 2)).lt_of_ne fun e ↦ ha ⟨⌈a - 1 / 2⌉, by linarith⟩
  constructor <;> linarith [ceil_lt_add_one (a - 1 / 2)]
open Int in
theorem is_split_element_iff_step_decomposition (S : M.Sub Unit) : ValuedFiltration.IsSplitElement G.gradingFiltration G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [stabilizes_projections_iff_splits]
  constructor
  · intro h i
    have H := G.grading_filtrations_are_opposite.parallel_subspace_eq_inf_sup h ((i : ℝ) + 1 / 2)
    simp only [grading_filtration_step, add_sub_cancel_right, ceil_intCast] at H
    refine le_antisymm (H.le.trans (sup_le_sup_left (inf_le_inf_left _ (iSup₂_le fun b hb ↦ ?_)) _)) (sup_le inf_le_left inf_le_left)
    exact G.lower_grade_subspace_monotone (neg_le.2 (le_ceil_iff.2 (by push_cast; linarith [Set.mem_Ioi.1 hb])))
  · refine fun h ↦ (G.grading_filtrations_are_opposite.is_split_element_iff_step_decomposition S).2 fun a _ ↦ le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [grading_filtration_step, opposite_grading_filtration_step]
    refine (h _).le.trans (sup_le_sup_left (inf_le_inf_left _ (G.lower_grade_subspace_monotone ?_)) _)
    exact le_neg.2 (ceil_le.2 (by push_cast; linarith [ceil_lt_add_one (a - 1 / 2)]))
theorem HasBoundedGradeSupport.upper_grade_eq_bot_of_support_bound {G : IntegerProjectionGrading M} {n} (h : G.HasBoundedGradeSupport n) {i : ℤ} (hi : n ≤ i) : G.upperGradeSubspace i = ⊥ := iSup₂_eq_bot.2 fun l hl ↦ endomorphism_image_eq_bot_iff.2 (h l (.inr (by omega)))
theorem HasBoundedGradeSupport.lower_grade_eq_bot_of_support_bound {G : IntegerProjectionGrading M} {n} (h : G.HasBoundedGradeSupport n) {i : ℤ} (hi : i ≤ -n) : G.lowerGradeSubspace i = ⊥ := iSup₂_eq_bot.2 fun l hl ↦ endomorphism_image_eq_bot_iff.2 (h l (.inl (by omega)))
theorem HasBoundedGradeSupport.upper_grade_eq_top_of_support_bound {G : IntegerProjectionGrading M} {n} (h : G.HasBoundedGradeSupport n) {i : ℤ} (hi : i ≤ -n) : G.upperGradeSubspace i = ⊤ := by
  simpa [h.lower_grade_eq_bot_of_support_bound hi] using (G.isCompl_steps_of_atomless_level i).sup_eq_top
open Int in
theorem HasBoundedGradeSupport.scaled_grading_has_integral_cutoff {G : IntegerProjectionGrading M} {n} (h : G.HasBoundedGradeSupport n) (m : ℕ) : IsBoundedIntegralFiltration (((2 * m : ℕ) : ℝ≥0) • G.gradingFiltration)
    (2 * m * n) := by
  have st (a : ℝ) : ((2 : ℝ≥0) • G.gradingFiltration).step a = G.upperGradeSubspace (⌈a⌉ / 2) := by
    rw [ValuedFiltration.smul_filtration_step (by norm_num), grading_filtration_step]
    refine congrArg _ (eq_of_forall_ge_iff fun k ↦ ?_)
    rw [ediv_le_iff_le_mul (by omega), ← le_sub_one_iff, ceil_le, ceil_le]
    push_cast
    norm_num
    constructor <;> intro H <;> linarith
  have H : IsBoundedIntegralFiltration ((2 : ℝ≥0) • G.gradingFiltration) (2 * n) := by
    simp only [IsBoundedIntegralFiltration, st, ceil_intCast, ceil_neg, floor_natCast, ceil_add_one, ceil_natCast]
    exact ⟨fun _ ↦ trivial, h.upper_grade_eq_top_of_support_bound (by omega), h.upper_grade_eq_bot_of_support_bound (by omega)⟩
  simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using H.smul m
section Chain
end Chain
private theorem degree_comparison_of_maximality {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, endomorphismImageTop (e i) = A i) ∧ ∀ i, endomorphismImageTop (1 - e i) = C i := by
  choose e idem im imC using fun i ↦ SubspaceSystem.exists_idempotent_of_isCompl (h i)
  refine ⟨e, fun i j ↦ ?_, im, imC⟩
  rcases le_total i j with hj | hj
  · rw [max_eq_right hj, ← end_image_le_idem_image_iff (idem i)]
    simpa [endomorphismImageTop, im] using hA hj
  · rw [max_eq_left hj]
    have H := (end_image_le_idem_image_iff (f := 1 - e j) (IsIdempotentElem.one_sub (idem i))).1 (by simpa [endomorphismImageTop, imC] using hC hj)
    rwa [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero, eq_comm] at H
/-- Complementary monotone chains with full range and summable squared rank drops determine an integer projection grading. -/
theorem exists_projection_grading_of_chains {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i,
    IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ ↦ (i : ℝ) ^ 2 * (RankedSubspaceSystem.subspaceRank (A i) - RankedSubspaceSystem.subspaceRank (A (i + 1)))) :
    ∃ G : IntegerProjectionGrading M, (∀ i, G.upperGradeSubspace i = A i) ∧ ∀ i, G.lowerGradeSubspace i = C i := open RankedSubspaceSystem in by
  obtain ⟨e, mul, im, imC⟩ := degree_comparison_of_maximality hA hC h
  have idem (i : ℤ) : e i * e i = e i := by simp [mul]
  let d (i : ℤ) := e i - e (i + 1)
  have md (i j) : e i * d j = if i ≤ j then d j else 0 := by
    simp only [d, mul_sub, mul]
    split_ifs with h
    · rw [max_eq_right h, max_eq_right (by omega)]
    · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
  have dd (i j) : d i * d j = if i = j then d j else 0 := by
    change (e i - e (i + 1)) * d j = _
    rw [sub_mul, md, md]
    split_ifs <;> first | omega | simp
  have hd (i) : d i * d i = d i := by simp [dd]
  have r (i : ℤ) := eq_sub_of_add_eq (endomorphism_rank_add_of_orthogonal (hd i) (idem (i + 1))
    (by simp [d, sub_mul, mul])
    ((md (i + 1) i).trans (ite_eq_right (by omega)))).symm
  simp only [← rank_endomorphism_image_eq, d, sub_add_cancel, im] at r
  have small := NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone hA
  simp_rw [bot, lattice_val_eq_subspace_rank, subspace_rank_bot, ← im] at small
  have le (i : ℤ) : A i ≤ ⨆ l ≥ i, endomorphismImageTop (d l) := by
    rw [← im i]
    refine le_of_eventually_le_sup_rank_zero small ((eventually_ge_atTop i).mono fun k hk ↦ ?_)
    induction k, hk using Int.leInduction with
    | base => exact le_sup_right
    | succ k hk ih =>
      have H := endomorphism_image_top_add_le_sup (e k - e (k + 1)) (e (k + 1))
      rw [sub_add_cancel] at H
      exact ih.trans $ sup_le le_sup_left $ H.trans $ sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥ i) ↦ endomorphismImageTop (d l)) k hk) _
  have upp (i : ℤ) : (⨆ l ≥ i, endomorphismImageTop (d l)) = A i := by
    refine le_antisymm (iSup₂_le fun l hl ↦ ?_) (le i)
    rw [← im i]
    exact (end_image_le_idem_image_iff (idem i)).2 ((md i l).trans (ite_eq_left hl))
  have low (i : ℤ) : (⨆ l < i, endomorphismImageTop (d l)) ≤ C i := by
    rw [← imC i]
    refine iSup₂_le fun l hl ↦ (end_image_le_idem_image_iff (IsIdempotentElem.one_sub (idem i))).2 ?_
    rw [sub_mul, one_mul, md, ite_eq_right (not_le.2 hl), sub_zero]
  let G : IntegerProjectionGrading M := ⟨d, hd, fun i j h ↦ (dd i j).trans (ite_eq_right h),
    top_unique $ top.ge.trans $ iSup_le fun i ↦ (le i).trans $ iSup₂_le fun l _ ↦ le_iSup_of_le l le_rfl,
    by simpa only [d, r] using sq⟩
  refine ⟨G, upp, fun i ↦ eq_of_le_of_rank_ge (low i) ?_⟩
  have H := rank_add_rank_of_is_compl (G.isCompl_steps_of_atomless_level i)
  rw [show G.upperGradeSubspace i = A i from upp i] at H
  linarith only [H, rank_add_rank_of_is_compl (h i)]
end IntegerProjectionGrading
open Int in
/-- Discretizing opposite filtrations gives complementary graded cuts with the stated atom condition and stabilization by adapted subspaces. -/
theorem exists_grading_of_opposite_filtrations {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : IntegerProjectionGrading M,
    (∀ i : ℤ, G.upperGradeSubspace i = n.step (i * δ)) ∧ (∀ i : ℤ, n.slopeMeasure {i * δ} = 0 → G.lowerGradeSubspace i = n'.step (-(i * δ)))
        ∧
      ∀ S, ValuedFiltration.IsSplitElement n n' S → ∀ i, Stab (G.π i) S := open RankedSubspaceSystem in by
  have m := cast_mono.mul_const hδ.le
  obtain ⟨G, ge, lt⟩ := IntegerProjectionGrading.exists_projection_grading_of_chains
    (n.anti.comp_monotone m)
    (by exact fun i j hij ↦ biSup_mono fun b hb ↦ (neg_le_neg (m hij)).trans_lt hb)
    (fun i : ℤ ↦ h.isCompl_step_sup_opposite_strict (i * δ))
    (top_unique $ n.top.ge.trans $ iSup_le fun a ↦ le_iSup_of_le ⌊a / δ⌋ $ n.anti $ (le_div_iff₀ hδ).1 $ floor_le _)
    (bot_unique $ (le_iInf fun a ↦ iInf_le_of_le ⌈a / δ⌉ $ n.anti $ (div_le_iff₀ hδ).1 $ le_ceil _).trans n.bot.le)
    (n.summable_sq_mul_discrete_step_drop hδ)
  refine ⟨G, ge, fun i hi ↦ eq_of_le_of_rank_ge ((lt i).trans_le (iSup₂_le fun b hb ↦ n'.anti hb.le)) ?_,
    fun S hS ↦ (G.stabilizes_projections_iff_splits S).2 fun i ↦ ?_⟩
  · have h1 := rank_add_rank_of_is_compl (h.isCompl_steps_of_atomless_level hi)
    have h2 := rank_add_rank_of_is_compl (G.isCompl_steps_of_atomless_level i)
    simp only [ge, Function.comp_apply] at h2
    linarith
  · simpa only [ge, lt, Function.comp_apply] using h.parallel_subspace_eq_inf_sup hS (i * δ)
end Shukta.DigitFiltrations
