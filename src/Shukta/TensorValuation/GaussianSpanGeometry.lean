module

public import Shukta.TensorValuation.GaussianMatrixLaws
public import Shukta.TensorValuation.TensorTangentFlats

/-! Computes Gaussian tail intersection ranks and Gram pairings from relative matrix spans, extends tensor rank multiplicativity, and constructs distance-constrained geodesic valuation extensions. -/

section
section
@[expose] public section

open Finset MeasureTheory ProbabilityTheory Shukta.RankedSubspaceSystem
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.DegreeUltralimits
universe u

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I : Finset N} {x : IndexedPartitionFiltration N}

theorem gaussian_image_centered {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {Q : IndexedPartitionFiltration N → Prop}
    {F : IndexedPartitionFiltration N → M.F}
    (h : HasGaussianPairLaw Q F) (hx : Q x) (hI : x.IsSupportedFiltration I) : (F x).slopeMoment = 0 :=
  GaussianRealization.degree_realization_endpoint_identity h hx hI

end Shukta.TensorValuations.DegreeUltralimits

namespace Shukta.TensorValuations.RelativeSubspaceGeometry
open SubspaceSystem SubspaceSystem.Sub

section componentwiseSubmodule
variable {M : SubspaceSystem.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem subspace_vector_image_mono (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : localFiltrationBoxDefect v U ≤ localFiltrationBoxDefect v U' :=
  subspace_map_mono _ h

theorem vector_image_sup (v : σ → ℚ) (U U' : M.Sub Unit) : localFiltrationBoxDefect v (U ⊔ U') = localFiltrationBoxDefect v U ⊔ localFiltrationBoxDefect v U' :=
  Sub.subspace_map_sup _ _ _

theorem vector_image_le_coordinate_pow v (U : M.Sub Unit) : localFiltrationBoxDefect v U ≤ pow σ U := by
  simpa [localFiltrationBoxDefect, subspace_pow_unit_eq] using matrix_map_pow_le (Matrix.of fun i (_ : Unit) ↦ v i) U

theorem zero_vector_image_eq_bot (U : M.Sub Unit) : localFiltrationBoxDefect (fun _ : σ ↦ (0 : ℚ)) U = ⊥ := subspace_map_zero U

theorem subspace_coordinate_power_mono {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' := Sub.subspace_coordinate_power_mono h

theorem col_image_le_componentwise_span (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) i :
    localFiltrationBoxDefect (fun m ↦ q m i) (U i) ≤ componentwiseSubmodule q U :=
  le_sup (f := fun i ↦ localFiltrationBoxDefect (fun m ↦ q m i) (U i)) (mem_univ i)

theorem componentwise_span_mono (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) :
    componentwiseSubmodule q U ≤ componentwiseSubmodule q U' :=
  sup_mono_fun fun i _ ↦ subspace_vector_image_mono _ (h i)

theorem componentwise_span_le_power q {U : ι → M.Sub Unit} {A} (h : ∀ i, U i ≤ A) :
    componentwiseSubmodule q U ≤ pow σ A :=
  Finset.sup_le fun i _ ↦ (vector_image_le_coordinate_pow _ _).trans (subspace_coordinate_power_mono (h i))

theorem vector_image_sup_le_sup_power (v : σ → ℚ) (U K : M.Sub Unit) : localFiltrationBoxDefect v (U ⊔ K) ≤ localFiltrationBoxDefect v U ⊔ pow σ K := by
  rw [vector_image_sup]
  exact sup_le_sup_left (vector_image_le_coordinate_pow v K) _

theorem componentwise_span_sup_congr {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, localFiltrationBoxDefect (fun m ↦ q m i) (U i) ⊔ T = localFiltrationBoxDefect (fun m ↦ q' m i) (U' i) ⊔ T) :
    componentwiseSubmodule q U ⊔ T = componentwiseSubmodule q' U' ⊔ T := by
  have e := congrArg (fun f ↦ univ.sup f ⊔ T) (funext h)
  simpa only [componentwiseSubmodule, ← Pi.sup_def, Finset.sup_sup, sup_assoc, sup_eq_right.2 sup_const_le] using e

theorem column_span_from_cols_eq_sup q (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit)
    U' :
    componentwiseSubmodule (Matrix.fromCols q q') (Sum.elim U U') = componentwiseSubmodule q U ⊔ componentwiseSubmodule q' U' := by
  rw [componentwiseSubmodule, ← univ_disjSum_univ, sup_disjSum]
  rfl

variable [DecidableEq σ]

open Matrix in
theorem replicate_identity_const_eq_power (K : M.Sub Unit) : replicateSubspace (1 : Matrix σ σ ℚ) (fun _ ↦ K) = pow σ K := by
  rw [subspace_pow_eq_inf_pullbacks, replicateSubspace]
  refine inf_congr rfl fun k _ ↦ congrArg (K.pullbackTensorValuation ·) ?_
  ext i j
  simp [reindexMatrix, one_apply, eq_comm]

theorem column_span_one_eq_row_constraint (U : M.Sub Unit) : componentwiseSubmodule (1 : Matrix σ σ ℚ) (fun _ ↦ U) = pow σ U := by
  refine le_antisymm (componentwise_span_le_power _ fun _ ↦ le_rfl) ?_
  rw [subspace_pow_eq_inf_pullbacks]
  refine inf_comap_le_of_sum_matrix_products _ _ (sum_singleton_selector_gram ℚ σ) fun j ↦ ?_
  convert col_image_le_componentwise_span 1 (fun _ ↦ U) j using 1
  unfold localFiltrationBoxDefect
  congr 1
  ext a b
  simp [coordinateSelectorMatrix, Matrix.one_apply]

theorem subspace_coordinate_power_sup (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := Sub.subspace_coordinate_power_sup U K
end componentwiseSubmodule

section rel
variable (M : RelativeRankSubspaceSystem.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem rel_sup_le_add_rel (A B C : M.toSubspaceSystem.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C := by
  simpa using M.rel_sup_sup_le_add A C B C

/-- The relative rank of a matrix span is bounded by the sum of relative column ranks when the reference images lie in the target. -/
theorem relative_rank_matrix_span_le_sum (q : Matrix σ ι ℚ) (U X : ι → M.toSubspaceSystem.Sub Unit) {T}
    (h : ∀ i, localFiltrationBoxDefect (fun m ↦ q m i) (X i) ≤ T) : M.rel (componentwiseSubmodule q U) T ≤ ∑ i, M.rel (U i) (X i) := by
  refine (univ.apply_sup_le_sum (f := (M.rel · T)) (M.rel_eq_zero_of_le bot_le) ?_).trans
    (sum_le_sum fun i _ ↦ (M.rel_le_rel_of_right_ge _ (h i)).trans (M.rel_image_le_of_val_control _ _ _))
  exact rel_sup_le_add_rel M _ _ T
end rel

section middle_regime_residual
variable {M : CompleteRelativeRankSystem.{0} ℚ} {A B : M.toSubspaceSystem.Sub Unit} (W : FiniteFiltrationAssembly M A B)
  {ι σ : Type} [Fintype ι] [Fintype σ]

/-- The rank of the read matrix span equals the real relative rank of the original span modulo the base power. -/
theorem rank_read_matrix_span_eq_relative (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toSubspaceSystem.Sub Unit}
    (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ W.read Unit (U i)) =
      (M.rel (componentwiseSubmodule (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  have hBase := subspace_coordinate_power_mono (σ := σ) hBA
  rw [← W.read_rel_eq_of_interval _ _ _ le_sup_right
    (sup_le (componentwise_span_le_power _ hA) hBase) le_rfl hBase,
    W.read_lower_eq_bot, subspaceRank, matrixSpanSubspace, componentwiseSubmodule,
    ← sup_univ_eq_iSup]
  simp only [Matrix.map_apply]
  symm
  congr 2
  have hCol i := (vector_image_le_coordinate_pow (fun m ↦ (v m i : ℚ)) (U i)).trans
    (subspace_coordinate_power_mono (hA i))
  induction (univ : Finset ι) using Finset.cons_induction with
  | empty => simp [W.read_lower_eq_bot]
  | cons i s hi ih =>
    rw [sup_cons, sup_cons, sup_sup_distrib_right, W.read_sup_of_interval _ _ _ le_sup_right
      (sup_le (hCol i) hBase) le_sup_right (sup_le (Finset.sup_le fun j _ ↦ hCol j) hBase), ih]
    congr 1
    apply W.read_map_sup_lower <;> simp [subspace_pow_unit_eq, hA, hB]
end middle_regime_residual

section closedCorrespondence
open MatrixValueRealization
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixValue C R} {ρ : MatrixValueRealization r}
  {ρ' : MatrixValueRealization r'} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem low_unit_eq_constraint (ρ : MatrixValueRealization r) k : ρ.low (fun _ : Unit ↦ k) = ρ.K k := by
  simp [low]

theorem closed_correspondence_base_power (k : R) :
    MatrixValueRealization.ClosedCorrespondence ρ ρ' (fun _ : Unit ↦ k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  simpa [low_unit_eq_constraint] using
    ClosedCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit ↦ k)
      (Empty.elim : Empty → C) (Empty.elim : Empty → R) (ν := Empty) (μ := σ) 0 0 0

/-- Closed correspondences of the input subspaces extend to matrix spans joined with the corresponding base powers. -/
theorem closed_correspondence_matrix_span {k} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, MatrixValueRealization.ClosedCorrespondence ρ ρ' (fun _ : Unit ↦ k) Unit (U i) (U' i)) :
    MatrixValueRealization.ClosedCorrespondence ρ ρ' (fun _ : Unit ↦ k) σ (componentwiseSubmodule q U ⊔ pow σ (ρ.K k))
      (componentwiseSubmodule q U' ⊔ pow σ (ρ'.K k)) := by
  unfold componentwiseSubmodule
  induction (univ : Finset ι) using Finset.cons_induction with
  | empty => simpa using closed_correspondence_base_power k
  | cons j s hj ih =>
    simpa only [sup_cons, ← sup_sup_distrib_right, low_unit_eq_constraint, localFiltrationBoxDefect] using
      ((h j).map (Matrix.of fun m (_ : Unit) ↦ q m j)).sup ih
end closedCorrespondence

end Shukta.TensorValuations.RelativeSubspaceGeometry

namespace Shukta.TensorValuations.PartitionFiltrationRays
open SubspaceSystem.Sub

/-- Maps the tag label by a function and preserves its height, giving an order homomorphism. -/
def mapTagOrderHom {C C'} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h ↦ ⟨congrArg f h.1, h.2⟩⟩

open IndexedPartitionFiltration in
/-- Finite renaming preserves the relative rank of the matrix span of the corresponding filtration generators. -/
theorem relative_rank_matrix_span_move {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} (h : HasGaussianFiltrationMatrixLaws r) (ρ : MatrixValueRealization r)
    {ι σ : Type} [Fintype ι] [Fintype σ] v {x : ι → IndexedPartitionFiltration BinaryIndex}
    (hx : ∀ i, (x i).ShiftedLatticeFiltration) (b : ι → ℝ) {g : Equiv.Perm (ConfigSpace BinaryIndex)} (hg : IsFiniteRenaming g) :
    ρ.M.rel ((componentwiseSubmodule v fun i ↦ filtrationRayCut ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨inducedConstruction, 0⟩))
        (pow σ (ρ.K ⟨inducedConstruction, 0⟩)) =
      ρ.M.rel ((componentwiseSubmodule v fun i ↦ filtrationRayCut ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨inducedConstruction, 0⟩))
        (pow σ (ρ.K ⟨inducedConstruction, 0⟩)) :=
  open MatrixValueRealization RelativeSubspaceGeometry in by
    let P := {y : IndexedPartitionFiltration BinaryIndex // y.ShiftedLatticeFiltration}
    let pull (f : P → _) := ρ.pull (mapTagOrderHom f) (mapTagOrderHom f)
    let ρ₂ := pull fun y ↦ y.1.move g
    let z : Tag P := ⟨⟨inducedConstruction, (zero_filtration_supported_valid ∅).1⟩, 0⟩
    let γ : ι → ℝ → P := fun i y ↦ ⟨scaleFiltrationRay (x i) y, scale_filtration_ray_valid (hx i) y⟩
    have hc := ClosedCorrespondence.isometric_pair_rel_eq (c := 1) (by
        intro _ _ _ _ b a m
        simpa only [one_mul] using! h.move (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m g (fun k ↦ (b k).c.2) (fun i ↦ (a i).c.2)
          hg)
      (closed_correspondence_matrix_span v fun i ↦
        closed_correspondence_digit_interval (pull Subtype.val) ρ₂ z (γ i) 0 (b i)) (closed_correspondence_base_power z)
    have hzero := zeroFiltration_move_eq g
    have e : ρ₂.K z = ρ.K ⟨inducedConstruction, 0⟩ := congrArg (fun t ↦ ρ.K ⟨t, 0⟩) hzero
    rw [ENNReal.coe_one, one_mul, e] at hc
    refine Eq.trans ?_ hc
    congr 3
    funext i
    exact congrArg₂ (fun t γ ↦ ρ.restrictToDigitInterval ⟨t, 0⟩ γ 0 (b i)) hzero.symm
      (funext (scale_filtration_ray_move (x i) g))

open GaussianSpectralMeasures ValuedFiltration Set

variable {C R J : Type} {r : TaggedMatrixValue C R} {ρ : MatrixValueRealization r} {c₀ : C} {r₀ : R}

theorem le_of_compatible_comparison (ρ : MatrixValueRealization r) k₀ γ c b :
    ρ.K k₀ ≤ ρ.restrictToDigitInterval k₀ γ c b :=
  RelativeRankRealizations.le_of_compatible_comparison ρ k₀ γ c b fun _ _ ↦ le_sup_right

theorem cut_le_defining_term (ρ : MatrixValueRealization r) k₀ {γ : ℝ → C} (h : γ 0 = c₀) c b :
    ρ.restrictToDigitInterval k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ := by
  simpa [h] using RelativeRankRealizations.cut_le_defining_term ρ k₀ γ c b le_rfl

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : HasGaussianRayModel r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem normalized_base_interval_rel_eq_one (ρ : MatrixValueRealization r) (j : J) :
    ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  simp [ρ.M.rel_sup_right_eq, ρ.rel_generator_constraint_eq_scalar, ← hc j,
    h.gaussian_scalar_value_eq hc hr j le_rfl]

variable (W : FiniteFiltrationAssembly ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem total_valuation_gaussian_read_eq_one (j : J) : W.N.totalValuation = 1 := by
  simp [← total_valuation_eq_total_mass, total_subquotient_val_eq_rel W le_sup_right,
    normalized_base_interval_rel_eq_one h hc hr ρ j]

theorem filtration_degree_ray_comparison (j : J) : IsValuedFiltration fun b ↦ W.read Unit (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) 0 b) := by
  let v : ℝ≥0 := ⟨√(G j j) ^ 2, sq_nonneg _⟩
  have law : (gaussianReal 0 1).map (√(G j j) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    rfl
  refine MeasurableFiltrationRealization.is_filtration_of_measure_tails (fun _ _ hab ↦ (W.read Unit).monotone
    (ρ.restriction_mono_parameters _ _ le_rfl hab)) (gaussianReal 0 v) (memLp_id_gaussianReal 2) (fun a ↦ ?_) ?_
  · rw [read_subspace_val_eq_rel_lower W (le_of_compatible_comparison ρ _ _ _ _) (cut_le_defining_term ρ _ (hc j) _ _),
      h.ray_cut_rel_eq_gaussian_tail hc hr ρ j, ← law, GaussianExcessLaw.gaussian_map_mul_tail_eq]
    simp [scaledGaussianTail, gaussianTailProb, measureReal_def]
  · simpa [total_valuation_eq_total_mass] using total_valuation_gaussian_read_eq_one h hc hr W j

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
  (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

/-- The rank of the intersection of the read steps is given by the corresponding bivariate Gaussian tail. -/
theorem rank_read_inf_eq_gaussian_tail (a b : ℝ) : RankedSubspaceSystem.subspaceRank (M := W.N) (W.read Unit (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j') 0 b)) = bivariateGaussianTailProb p q s a b := by
  have hlo i t := le_of_compatible_comparison ρ ⟨r₀, 0⟩ (pc i) 0 t
  have hhi i t := cut_le_defining_term ρ ⟨r₀, 0⟩ (hc i) 0 t
  rw [← read_inf_of_interval W (hlo j a) (hhi j a) (hlo j' b) (hhi j' b),
    ← lattice_val_eq_subspace_rank,
    read_subspace_val_eq_rel_lower W (le_inf (hlo j a) (hlo j' b)) (inf_le_left.trans (hhi j a)),
    h.ray_cut_inf_rel_eq_gaussian_tail hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

/-- Filtrations realized by the read subspaces of the Gaussian paths have cone pairing equal to their Gram entry. -/
theorem cone_pairing_eq_gaussian_gram {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j') 0 b)) : MetricCone.conePairing x y = G j j' := by
  rw [cone_pairing_eq_joint_moment, ← hq, joint_slope_measure_eq_of_rectangle x y (μ := bivariateGaussianLaw p q s)
    fun a b ↦ by rw [bivariateGaussianLaw_quadrant_eq, hx, hy, lattice_val_eq_subspace_rank,
      rank_read_inf_eq_gaussian_tail h hc hr W hp hq hs]]
  have m := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have i := m.integrable (by simp)
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) :=
    by grind
  rw [integral_bivariateGaussianLaw p q s (by fun_prop)]
  simp_rw [e]
  rw [integral_add, integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ ↦ x ^ 2),
    integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
  · simp [← variance_of_integral_eq_zero aemeasurable_id' (integral_id_gaussianReal (v := 1))]
  exacts [(m.integrable_sq.comp_fst _).const_mul _, (i.mul_prod i).const_mul _]

end Shukta.TensorValuations.PartitionFiltrationRays
end
end
end
open Shukta.TensorValuations.RelativeSubspaceGeometry (col_image_le_componentwise_span vector_image_le_coordinate_pow vector_image_sup componentwise_span_le_power column_span_from_cols_eq_sup replicate_identity_const_eq_power low_unit_eq_constraint)
open Shukta.TensorValuations.RelativeRankRealizations (row_constraint_from_rows_eq_inf row_constraint_eq_top_of_isEmpty cut_le_defining_term)
open Shukta.TensorValuations.PartitionFiltrationRays (ray_origin_eq_base le_of_compatible_comparison mapTagOrderHom)
open Shukta.IndexedPartitionFiltration (filtrationInnerProd)
open Real (exp_pos exp_zero exp_add log)
open Sum (elim)
open Real (exp)
open Shukta.RankedSubspaceSystem (subspaceRank)
open ENNReal (ofReal)
open Matrix (fromCols fromRows)

section
@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations
open MetricCone
variable {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)}

theorem zero_filtration_supported_valid I : IsSupportedValidFiltration I IndexedPartitionFiltration.inducedConstruction := PartitionFiltrationRays.zero_filtration_supported_valid I

theorem IsSupportedValidFiltration.scaleFiltrationRay {I : Finset BinaryIndex} {x} (h : IsSupportedValidFiltration I x) y : IsSupportedValidFiltration I (scaleFiltrationRay x y) :=
  PartitionFiltrationRays.scale_filtration_ray_supported_valid h y

theorem IsSupportedValidFiltration.add {I I' : Finset BinaryIndex} {x x'} (h : IsSupportedValidFiltration I x) (h' : IsSupportedValidFiltration I' x') :
    IsSupportedValidFiltration (I ∪ I') (x.add x') := PartitionFiltrationRays.supported_valid_filtration_add_union h h'

theorem IsSupportedValidFiltration.mono {I J : Finset BinaryIndex} {x} (h : IsSupportedValidFiltration I x) (shift_scale_tendsto_atTop : I ⊆ J) : IsSupportedValidFiltration J x :=
  PartitionFiltrationRays.supported_valid_filtration_mono h shift_scale_tendsto_atTop

theorem IsSupportedValidFiltration.move {I : Finset BinaryIndex} {x} (h : IsSupportedValidFiltration I x) {g : Equiv.Perm (ConfigSpace BinaryIndex)}
    (hg : Renaming g I) : IsSupportedValidFiltration I (x.move g) := PartitionFiltrationRays.supported_valid_filtration_move h hg

theorem add_zeroFiltration_right (x : IndexedPartitionFiltration BinaryIndex) : x.add IndexedPartitionFiltration.inducedConstruction = x ∧ IndexedPartitionFiltration.inducedConstruction.add x = x :=
  PartitionFiltrationRays.zero_filtration_add_identities x

theorem scale_filtration_ray_add x x' y : scaleFiltrationRay (x.add x') y = (scaleFiltrationRay x y).add (scaleFiltrationRay x' y) :=
  PartitionFiltrationRays.scale_filtration_ray_add x x' y

theorem IsSupportedValidFiltration.chain_compatible_self_of_supported {I : Finset BinaryIndex} {x} (h : IsSupportedValidFiltration I x) : IndexedPartitionFiltration.IsChainCompatible I x x :=
  PartitionFiltrationRays.isChainCompatible_refl h.2

theorem filtrationInnerProd_self_nonneg I (x : IndexedPartitionFiltration BinaryIndex) : 0 ≤ IndexedPartitionFiltration.filtrationInnerProd I x x :=
  PartitionFiltrationRays.filtrationInnerProd_self_nonneg I x

private theorem filtration_scale_zero_family {J : Type} {x : J → IndexedPartitionFiltration BinaryIndex} : ∀ j, scaleFiltrationRay (x j) 0 = .inducedConstruction :=
  fun _ ↦ PartitionFiltrationRays.ray_origin_eq_base _

namespace HasGaussianFiltrationMatrixLaws
variable (h : HasGaussianFiltrationMatrixLaws r) (ρ : MatrixValueRealization r)
include h

private theorem graphRestriction {I : Finset BinaryIndex} {x : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I x) :
    HasGaussianRayModel r (fun _ : Bool ↦ scaleFiltrationRay x) (fun _ ↦ scaleFiltrationRay x) fun _ _ ↦ filtrationInnerProd I x x :=
  h.chain I (fun _ ↦ x) (fun _ ↦ hx.1) hx.chain_compatible_self_of_supported

theorem nonempty_gaussian_realization : Nonempty (FiltrationRayReadout ρ) := by
  obtain ⟨W⟩ := exists_lattice_sup_representative ρ.M _ _ le_sup_right
    (by rw [PartitionFiltrationRays.normalized_base_interval_rel_eq_one (graphRestriction h (zero_filtration_supported_valid ∅)) filtration_scale_zero_family filtration_scale_zero_family ρ true]
        simp)
  classical
  let F : IndexedPartitionFiltration BinaryIndex → W.N.F := fun x ↦ if hx : x.ShiftedLatticeFiltration then
    ValuedFiltration.ofSubspaceFamily _ (PartitionFiltrationRays.filtration_degree_ray_comparison (graphRestriction h ⟨hx, hx.1.choose_spec⟩) filtration_scale_zero_family filtration_scale_zero_family W true) else 0
  exact ⟨⟨W, F, fun x hx b ↦ by aesop⟩⟩

variable {ρ} (m : FiltrationRayReadout ρ)

theorem totalValuation : m.W.N.totalValuation = 1 := PartitionFiltrationRays.total_valuation_gaussian_read_eq_one (graphRestriction h (zero_filtration_supported_valid ∅)) filtration_scale_zero_family filtration_scale_zero_family m.W true

/-- Finite renaming leaves the rank of matrix spans of steps in the Gaussian realization invariant. -/
theorem rank_realization_matrix_span_move {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → IndexedPartitionFiltration BinaryIndex)
    (a : κ → ℝ) g (hx : ∀ i, (x i).ShiftedLatticeFiltration) (hg : IsFiniteRenaming g) :
    RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (m.F ((x i).move g)).step (a i)) =
      RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (m.F (x i)).step (a i)) := by
  have hc : ∀ i, ((x i).move g).ShiftedLatticeFiltration := fun i ↦ by
    obtain ⟨I, hI⟩ := (hx i).1
    obtain ⟨J, shift_scale_tendsto_atTop⟩ := hg
    exact ((IsSupportedValidFiltration.mono ⟨hx i, hI⟩ subset_union_left).move
      (HasSpliceSupportBounds.renaming_mono_finset shift_scale_tendsto_atTop subset_union_right)).1
  have read := fun y : κ → IndexedPartitionFiltration BinaryIndex ↦ RelativeSubspaceGeometry.rank_read_matrix_span_eq_relative m.W le_sup_right v
    (fun i ↦ PartitionFiltrationRays.le_of_compatible_comparison ρ _ (scaleFiltrationRay (y i)) 0 (a i))
    (fun i ↦ PartitionFiltrationRays.cut_le_defining_term ρ _ (PartitionFiltrationRays.ray_origin_eq_base (y i)) 0 (a i))
  simp [m.step _ (hc _), m.step _ (hx _)]
  rw [read, read, PartitionFiltrationRays.relative_rank_matrix_span_move h ρ _ hx a hg]

theorem exists_fin_subspace_presentation : HasGaussianPairLaw IndexedPartitionFiltration.ShiftedLatticeFiltration m.F := by
  intro I x x' hx hx' hI p q s hp hq hs a b
  rw [m.step x hx, m.step x' hx']
  exact PartitionFiltrationRays.rank_read_inf_eq_gaussian_tail (h.chain I (fun j ↦ cond j x' x) (fun j ↦ by aesop) hI) filtration_scale_zero_family filtration_scale_zero_family m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset BinaryIndex) x x' (hx : x.ShiftedLatticeFiltration) (hx' : x'.ShiftedLatticeFiltration) (hI : x.IsSupportedFiltration I)
    (hI' : x'.IsSupportedFiltration I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have hc : ∀ j, (![x, x', x.add x'] j).ShiftedLatticeFiltration := by
    have := (IsSupportedValidFiltration.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
    intro j
    fin_cases j <;> assumption
  have g := fun j j' p q s hp hq hs ↦ PartitionFiltrationRays.cone_pairing_eq_gaussian_gram (h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd) filtration_scale_zero_family filtration_scale_zero_family m.W (j := j) (j' := j')
    (p := p) (q := q) (s := s) hp hq hs (m.step _ (hc j)) (m.step _ (hc j'))
  have h0 := filtrationInnerProd_self_nonneg I x
  have h1 := filtrationInnerProd_self_nonneg I' x'
  set u := filtrationInnerProd I x x
  set w := filtrationInnerProd I' x' x'
  have hCoordinateOrNormIdentity : conePairing (m.F x) (m.F x) = u := by apply g 0 0 (√u) (√u) 0 <;> simp [h0]
  have hSecondConePairingSelf : conePairing (m.F x') (m.F x') = w := by apply g 1 1 (√w) (√w) 0 <;> simp [h1]
  have hCompatXY : conePairing (m.F x) (m.F x') = 0 := by apply g 0 1 (√u) 0 (√w) <;> simp [h0, h1]
  have xz : conePairing (m.F x) (m.F (x.add x')) = u := by apply g 0 2 (√u) (√u) (√w) <;> simp [h0, h1]
  have yz : conePairing (m.F x') (m.F (x.add x')) = w := by apply g 1 2 (√w) (√w) (√u) <;> simp [h0, h1, add_comm]
  have firstParamAssignment : conePairing (m.F (x.add x')) (m.F (x.add x')) = u + w := by
    apply g 2 2 (√(u + w)) (√(u + w)) 0 <;> simp [add_nonneg h0 h1]
  have hb : radialNorm (m.F x ⊞₂ m.F x') ^ 2 = u + w := by
    rw [radial_norm_sq_box, ← cone_pairing_self, ← cone_pairing_self, hCoordinateOrNormIdentity, hSecondConePairingSelf, hCompatXY]
    ring
  refine eq_box_of_norm_and_pairing_bounds ((sq_le_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1 ?_) ?_
  · rw [hb, ← cone_pairing_self, firstParamAssignment]
  · rw [hb, cone_pairing_comm _ (m.F x), cone_pairing_comm _ (m.F x'), xz, yz]

end HasGaussianFiltrationMatrixLaws
end Shukta.TensorValuations
open MeasureTheory
namespace Shukta.TensorValuations.PartitionChainModels
variable {I : Finset BinaryIndex}

theorem partition_entropy_top I : partitionEntropy I (⊤ : ConstraintTerm BinaryIndex) = 0 := by
  unfold partitionEntropy
  simp

open Classical in
private theorem partition_class_density_pos (Y : ConstraintTerm BinaryIndex) (a : WindowConfiguration I) :
    (0 : ℝ) < dens (univ.filter fun b : WindowConfiguration I ↦ Y (extendFromDenseImage I a) (extendFromDenseImage I b)) := by
  exact_mod_cast Nonempty.dens_pos ⟨a, mem_filter.2 ⟨mem_univ _, Y.iseqv.refl _⟩⟩

private theorem coordPartition_zeroExtend_self ω : coordPartition I ω (extendFromDenseImage I fun n ↦ ω n) :=
  HasSpliceSupportBounds.coordPartition_iff.2 fun n hn ↦ by grind [extendFromDenseImage]

/-- Strict coarsening of a finitely supported partition strictly decreases its entropy. -/
theorem partition_entropy_lt_of_lt {Y Y' : ConstraintTerm BinaryIndex} (hY : Y.IsFinitelySupportedSubspace I) (h : Y < Y') : partitionEntropy I Y' < partitionEntropy I Y := by
  classical
  obtain ⟨hle, hn⟩ := lt_iff_le_not_ge.1 h
  obtain ⟨ω, ω', h1, h2⟩ : ∃ ω ω', Y' ω ω' ∧ ¬ Y ω ω' := by
    by_contra! H
    bound
  have F : ∀ {ω}, Y' ω (extendFromDenseImage I fun n ↦ ω n) := (hY.trans hle) (coordPartition_zeroExtend_self _)
  have sub (a : WindowConfiguration I) : (univ.filter fun b ↦ Y (extendFromDenseImage I a) (extendFromDenseImage I b)) ⊆
      univ.filter fun b ↦ Y' (extendFromDenseImage I a) (extendFromDenseImage I b) :=
    fun b hb ↦ mem_filter.2 ⟨mem_univ _, hle (mem_filter.1 hb).2⟩
  exact expect_lt_expect (fun a _ ↦ neg_le_neg (Real.log_le_log (partition_class_density_pos Y a)
    (by exact_mod_cast dens_le_dens (sub a)))) ⟨fun n ↦ ω n, mem_univ _, neg_lt_neg
    (Real.log_lt_log (partition_class_density_pos Y _) (by exact_mod_cast dens_lt_dens ((ssubset_iff_of_subset (sub fun n ↦ ω n)).2 ⟨fun n ↦ ω' n,
    mem_filter.2 ⟨mem_univ _, Y'.iseqv.trans (Y'.iseqv.symm F) (Y'.iseqv.trans h1 F)⟩,
    fun hb ↦ h2 <| Y.iseqv.trans (hY (coordPartition_zeroExtend_self ω)) <|
      Y.iseqv.trans (mem_filter.1 hb).2 (Y.iseqv.symm (hY (coordPartition_zeroExtend_self ω')))⟩)))⟩

private theorem add_degree_step {a b k : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ∀ h ∈ Set.Ioc a b, f h = k) :
    IntervalIntegrable f volume a b ∧ ∫ h in a..b, f h = k * (b - a) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((integrableOn_const (C := k) measure_Ioc_lt_top.ne).congr_fun (fun h hh ↦ (hf h hh).symm)
      measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ k) (.of_forall fun h hh ↦
    hf h (by simp_all)), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

/-- The integral of a function constant on adjacent intervals of a descending grid is the sum of its heights times the interval widths. -/
theorem interval_integral_eq_sum_step_widths {q} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ)
    (c : Fin q → ℝ) (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  suffices ∀ q (E : Fin (q + 1) → ℝ), Antitone E → ∀ c : Fin q → ℝ,
      (∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) →
      IntervalIntegrable f volume (E (Fin.last q)) (E 0) ∧
        ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) from
    (this q E hE c hf).2
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    intro E hE c hf
    obtain ⟨finite_alphabet_instance, h1⟩ := ih (E ∘ Fin.succ) (hE.comp_monotone Fin.strictMono_succ.monotone)
      (c ∘ Fin.succ) fun i h hh ↦ hf i.succ h
        (by simp_all)
    obtain ⟨i0, h0⟩ := add_degree_step (hE (Fin.castSucc_lt_succ (i := 0)).le) (hf 0)
    simp only [Function.comp_apply, Fin.succ_last, Fin.castSucc_zero]
      at finite_alphabet_instance h1 i0 h0
    refine ⟨finite_alphabet_instance.trans i0, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals finite_alphabet_instance i0, h1, h0, Fin.sum_univ_succ]
    simp 
    ring

/-- A strictly increasing finite chain of partition constraints starts at the coordinate partition and ends at the top constraint. -/
structure FinitePartitionChain (I : Finset BinaryIndex) where
  q : ℕ
  Y : Fin (q + 1) → ConstraintTerm BinaryIndex
  mono : StrictMono Y
  bot : Y 0 = coordPartition I
  top : Y (Fin.last q) = ⊤

/-- A finite chain of supported constraints embeds in a finite partition chain with the prescribed bottom and top. -/
theorem exists_partition_chain_containing {S : Set (ConstraintTerm BinaryIndex)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S)
    (hI : ∀ Y ∈ S, ConstraintTerm.IsFinitelySupportedSubspace Y I) : ∃ c : FinitePartitionChain I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  have hT := (hS.insert ⊤).insert (coordPartition I)
  have lo : ∀ Y ∈ insert (coordPartition I) (insert ⊤ S), coordPartition I ≤ Y := by
    simpa
  have ch :=
    (hc.insert fun _ _ _ ↦ .inr le_top).insert fun b hb _ ↦ .inl (lo b (.inr hb))
  let F := hT.toFinset
  let _ : LinearOrder F := { (inferInstance : PartialOrder F) with
    le_total := fun a b ↦ ch.total (hT.mem_toFinset.1 a.2) (hT.mem_toFinset.1 b.2)
    toDecidableLE := Classical.decRel _ }
  have mem {Y} (h) : Y ∈ F := hT.mem_toFinset.2 h
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card F = q + 1 :=
    by aesop
  let e := monoEquivOfFin F hq
  exact ⟨⟨q, fun m ↦ (e m).1, Subtype.strictMono_coe _ |>.comp e.strictMono, le_antisymm ((e.monotone (Fin.zero_le _)).trans_eq
      (e.apply_symm_apply ⟨_, mem (.inl rfl)⟩)) (lo _ (hT.mem_toFinset.1 (e 0).2)), le_antisymm le_top
      ((e.apply_symm_apply ⟨⊤, mem (.inr (.inl rfl))⟩).symm.trans_le (e.monotone (Fin.le_last _)))⟩,
    fun Y hY ↦ ⟨e.symm ⟨Y, mem (.inr (.inr hY))⟩, by simp⟩⟩

namespace FinitePartitionChain
variable (c : FinitePartitionChain I)

theorem on m : (c.Y m).IsFinitelySupportedSubspace I := by
  rw [ConstraintTerm.IsFinitelySupportedSubspace, ← c.bot]
  exact c.mono.monotone (Fin.zero_le m)

def e (i : Fin c.q) := partitionEntropy I (c.Y i.castSucc) - partitionEntropy I (c.Y i.succ)

theorem partition_entropy_strict_anti_chain : StrictAnti fun m ↦ partitionEntropy I (c.Y m) :=
  fun _ _ h ↦ partition_entropy_lt_of_lt (c.on _) (c.mono h)

theorem entropy_drop_pos (i : Fin c.q) : 0 < c.e i :=
  sub_pos.2 (c.partition_entropy_strict_anti_chain (Fin.castSucc_lt_succ (i := i)))

structure IsAdmissibleReindexing (x : IndexedPartitionFiltration BinaryIndex) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : IndexedPartitionFiltration BinaryIndex} {ξ scaleFactorAlt : Fin c.q → ℝ}

private theorem truncate_supported_apply_pos (hx : IsSupportedValidFiltration I x) {t} (ht : 0 < t) : x.truncateToFinset I t = x t :=
  sup_eq_left.2 (hx.2.pos t ht)

private theorem truncate_supported_apply_nonpos (hx : IsSupportedValidFiltration I x) {t} (ht : t ≤ 0) : x.truncateToFinset I t = coordPartition I := by
  rw [IndexedPartitionFiltration.truncateToFinset, hx.1.2 t ht, bot_sup_eq]

/-- A supported filtration whose truncations lie in a finite partition chain has nonnegative threshold coordinates on that chain. -/
theorem exists_chain_coordinates_of_range (hx : IsSupportedValidFiltration I x) (h : ∀ t, ∃ m, c.Y m = x.truncateToFinset I t) : ∃ ξ, c.IsAdmissibleReindexing x ξ := by
  obtain ⟨t₀, ht₀⟩ := hx.2.high
  have zero (i : Fin c.q) : (0 : ℝ) ∈ {t | x t ≤ c.Y i.castSucc} :=
    (hx.1.2 0 le_rfl).trans_le bot_le
  have bdd (i : Fin c.q) : BddAbove {t | x t ≤ c.Y i.castSucc} := ⟨t₀, fun t (ht : x t ≤ _) ↦ le_of_not_gt fun hlt ↦ (c.mono (Fin.castSucc_lt_last i)).not_ge (by rw [c.top, ← ht₀]
                                                                                                                                                                  exact (hx.2.mono hlt.le).trans ht)⟩
  refine ⟨fun i ↦ sSup {t | x t ≤ c.Y i.castSucc}, fun i ↦ le_csSup (bdd i) (zero i),
    fun t ht ↦ ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [truncate_supported_apply_pos hx ht] at hm
  refine ⟨m, hm.symm, fun i ↦ ⟨fun hmi ↦ le_csSup (bdd i) (hm.symm.trans_le (c.mono.monotone hmi)), fun hti ↦ ?_⟩⟩
  by_contra hmi
  obtain ⟨ε, hε, hl⟩ := hx.2.left t
  obtain ⟨s, hs : x s ≤ _, scalarExtensionGaloisAction⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero i⟩ ((sub_lt_self t hε).trans_le hti)
  exact (c.mono (not_le.1 hmi)).not_ge (hm.trans_le (by
    rcases le_or_gt t s with h1 | h1
    · exact (hx.2.mono h1).trans hs
    grind))

theorem realization_map_zero : c.IsAdmissibleReindexing .inducedConstruction 0 :=
  ⟨fun _ ↦ le_rfl, fun t ht ↦ ⟨Fin.last _, by simp [IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.F, ht.not_ge, c.top],
    fun i ↦ by simp_all⟩⟩

theorem IsAdmissibleReindexing.scaleFiltrationRay (h : c.IsAdmissibleReindexing x ξ) {y} (hy : 0 ≤ y) : c.IsAdmissibleReindexing (scaleFiltrationRay x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa [TensorValuations.scaleFiltrationRay] using realization_map_zero
  refine ⟨fun i ↦ mul_nonneg hy.le (h.nonneg i), fun t ht ↦ ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, by simp [TensorValuations.scaleFiltrationRay, hy.not_ge, IndexedPartitionFiltration.scaleFiltration, hm], fun i ↦ by
    rw [hi, div_le_iff₀' hy]
    rfl⟩

theorem IsAdmissibleReindexing.exists_level_extension_gadget (h : c.IsAdmissibleReindexing x ξ) (hx : IsSupportedValidFiltration I x) i {s}
    (hs : s ∈ Set.Ioc (partitionEntropy I (c.Y i.succ)) (partitionEntropy I (c.Y i.castSucc))) : x.exists_level_extension_gadget I s = ξ i := by
  have key (m) : s ≤ partitionEntropy I (c.Y m) ↔ m ≤ i.castSucc := ⟨fun hm ↦ not_lt.1 fun H ↦ (hs.1.trans_le hm).not_ge (c.partition_entropy_strict_anti_chain.antitone (Fin.castSucc_lt_iff_succ_le.1 H)), fun hm ↦ hs.2.trans (c.partition_entropy_strict_anti_chain.antitone hm)⟩
  have : {t | s ≤ partitionEntropy I (x.truncateToFinset I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · simp [truncate_supported_apply_nonpos hx ht, ← c.bot, key, ht.trans (h.nonneg i)]
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      simp [truncate_supported_apply_pos hx ht, hm, key, hi]
  simp_all [IndexedPartitionFiltration.exists_level_extension_gadget]

theorem IsAdmissibleReindexing.filtrationInnerProd (h : c.IsAdmissibleReindexing x ξ) (h' : c.IsAdmissibleReindexing x' scaleFactorAlt) (hx : IsSupportedValidFiltration I x) (hx' : IsSupportedValidFiltration I x') :
    IndexedPartitionFiltration.filtrationInnerProd I x x' = ∑ i, ξ i * scaleFactorAlt i * c.e i := by
  have := interval_integral_eq_sum_step_widths (fun m ↦ partitionEntropy I (c.Y m)) c.partition_entropy_strict_anti_chain.antitone
    (fun s ↦ x.exists_level_extension_gadget I s * x'.exists_level_extension_gadget I s) (fun i ↦ ξ i * scaleFactorAlt i)
    fun i s hs ↦ by rw [h.exists_level_extension_gadget hx i hs, h'.exists_level_extension_gadget hx' i hs]
  simp [c.top, c.bot, partition_entropy_top] at this
  simpa

private theorem fin_le_of_cast_succ_upper_bounds {n a b}
    (H : ∀ i : Fin n, b ≤ i.castSucc → a ≤ i.castSucc) : a ≤ b := by
  rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  exacts [H j le_rfl, Fin.le_last a]

open Classical in
theorem IsAdmissibleReindexing.positive_coordinate_levels_present (h : c.IsAdmissibleReindexing x ξ) : HasFiltrationBreakpoints x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he ↦ (mem_filter.1 he).2, fun s t hs hst hE ↦ ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have iff (i : Fin c.q) : m ≤ i.castSucc ↔ m' ≤ i.castSucc := by
    grind
  rw [hm, hm', le_antisymm (fin_le_of_cast_succ_upper_bounds fun i ↦ (iff i).2)
    (fin_le_of_cast_succ_upper_bounds fun i ↦ (iff i).1)]

theorem IsAdmissibleReindexing.positive_chain_coordinate_mem_levels (h : c.IsAdmissibleReindexing x ξ) {E} (hE : HasFiltrationBreakpoints x E) {i}
    (hi : 0 < ξ i) : ξ i ∈ E := by
  by_contra hn
  have ev : ∀ᶠ t in 𝓝[>] ξ i, ξ i < t ∧ ∀ e ∈ E, e < ξ i ∨ t ≤ e := by
    refine (eventually_mem_nhdsWithin (a := ξ i) (s := Set.Ioi _)).and
      ((eventually_all_finset E).2 fun e he ↦ ?_)
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem he hn) with hl | hl
    · simp_all
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hl)).mono
        fun _ ↦ .inr
  obtain ⟨t, ht, hNoIntermediateLevel⟩ := ev.exists
  obtain ⟨m, hm, hmi⟩ := h.eq _ hi
  obtain ⟨m', hm', hChainIndexIffLevelLe⟩ := h.eq t (hi.trans ht)
  have := hE.2 _ _ hi ht.le hNoIntermediateLevel
  rw [hm, hm'] at this
  exact ht.not_ge ((hChainIndexIffLevelLe i).1 (c.mono.injective this ▸ (hmi i).2 le_rfl))

end FinitePartitionChain

/-- Two compatible supported filtrations admit threshold coordinates on a common finite partition chain. -/
theorem exists_common_partition_chain {x x' : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I x) (hx' : IsSupportedValidFiltration I x')
    (hc : IndexedPartitionFiltration.IsChainCompatible I x x') :
    ∃ (c : FinitePartitionChain I) (ξ scaleFactorAlt : Fin c.q → ℝ), c.IsAdmissibleReindexing x ξ ∧ c.IsAdmissibleReindexing x' scaleFactorAlt := by
  have mono {z} (hz : IsSupportedValidFiltration I z) : Monotone (z.truncateToFinset I) :=
    fun _ _ hst ↦ sup_le_sup_right (hz.2.mono hst) _
  have fin {z} (hz : IsSupportedValidFiltration I z) :=
    (hz.2.finite.image (· ⊔ coordPartition I)).subset (Set.range_subset_iff.2 fun t ↦ ⟨z t, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, hWitnessProperty⟩ := exists_partition_chain_containing ((fin hx).union (fin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      · exact (le_total s t).imp (mono hx ·) (mono hx ·)
      · exact hc.2.2 s t
      · exact (hc.2.2 t s).symm
      · exact (le_total s t).imp (mono hx' ·) (mono hx' ·))
    (by rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact le_sup_right)
  exact ⟨c, _, _, (FinitePartitionChain.exists_chain_coordinates_of_range hx fun t ↦ hWitnessProperty _ (.inl ⟨t, rfl⟩)).choose_spec,
    (FinitePartitionChain.exists_chain_coordinates_of_range hx' fun t ↦ hWitnessProperty _ (.inr ⟨t, rfl⟩)).choose_spec⟩

end Shukta.TensorValuations.PartitionChainModels
open ProbabilityTheory
namespace Shukta.TensorValuations.GaussianAmplification

/-- The Gaussian two-column value is the exponential moment plus the expectation of the positive shortfall from one. -/
theorem gaussian_two_column_eq_moment_add σ β : gaussianExpMaxMoment σ β 0 =
    exp (σ ^ 2 / 2 + β) + ∫ z, max (1 - exp (σ * z + β)) 0 ∂gaussianReal 0 1 := by
  have hE : Integrable (fun z ↦ exp (σ * z + β)) (gaussianReal 0 1) := by
    simpa [exp_add] using
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) σ).mul_const (exp β)
  have hm : ∫ z, exp (σ * z + β) ∂gaussianReal 0 1 = exp (σ ^ 2 / 2 + β) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) σ
    simp only [mgf] at h
    simp_rw [exp_add, integral_mul_const, h]
    simp
  rw [gaussianExpMaxMoment, ← hm, ← integral_add hE]
  · congr 1
    funext z
    rw [Real.exp_monotone.map_max, ← max_add_add_left]
    simp [max_comm]
  fun_prop

/-- The two-column value minus the exponential moment converges to the complementary Gaussian threshold value. -/
theorem tendsto_gaussian_two_column_sub_moment σ b :
    Tendsto (fun Ξ : ℕ ↦ gaussianExpMaxMoment (Ξ * σ) (-(Ξ * b)) 0 - Real.exp (Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b)) atTop
      (𝓝 (1 - scaledGaussianTail σ b)) := by
  have hS : MeasurableSet {z : ℝ | b ≤ σ * z} := measurableSet_le (by fun_prop) (by fun_prop)
  have hF : ∀ Ξ : ℕ, gaussianExpMaxMoment (Ξ * σ) (-(Ξ * b)) 0 - exp (Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b) =
      ∫ z, max (1 - exp (Ξ * (σ * z - b))) 0 ∂gaussianReal 0 1 := by
    intro Ξ
    rw [gaussian_two_column_eq_moment_add, show ((Ξ : ℝ) * σ) ^ 2 / 2 + -(Ξ * b) = Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b by ring,
      add_sub_cancel_left]
    ring
  rw [scaledGaussianTail, ← probReal_compl_eq_one_sub hS, ← integral_indicator_one hS.compl]
  simp_rw [hF]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun Ξ ↦ by fun_prop)
    (integrable_const 1) (fun Ξ ↦ .of_forall fun z ↦ ?_)
    (.of_forall fun z ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (exp_pos _).le) zero_le_one
  by_cases h : b ≤ σ * z
  · have h0 : ∀ Ξ : ℕ, max (1 - exp (Ξ * (σ * z - b))) 0 = 0 := fun Ξ ↦ max_eq_right
      (by linarith [Real.one_le_exp (mul_nonneg (Nat.cast_nonneg Ξ) (sub_nonneg.2 h))])
    simp_all
  · simpa [h] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.2 (not_le.1 h))))).max
      (tendsto_const_nhds (x := (0 : ℝ)))

theorem gaussian_threshold_value_lt_one {σ} (hσ : 0 < σ) b : scaledGaussianTail σ b < 1 := by
  have hc : {z : ℝ | b ≤ σ * z}ᶜ = Set.Iio (b / σ) := by
    ext z
    simp [lt_div_iff₀ hσ, mul_comm z]
  have hpos : 0 < (gaussianReal 0 1).real {z : ℝ | b ≤ σ * z}ᶜ := by
    rw [hc, measureReal_def]
    refine ENNReal.toReal_pos (fun h ↦ ?_) (measure_ne_top _ _)
    simpa using gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  rw [probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) (by fun_prop))] at hpos
  aesop

end Shukta.TensorValuations.GaussianAmplification
namespace Shukta.TensorValuations.AnalyticRankRealization
open SubspaceSystem SubspaceSystem.Sub

section lattice
variable (M : RelativeRankSubspaceSystem.{0} ℚ) {σ : Type} [Fintype σ] (K : M.toSubspaceSystem.Sub σ)

/-- Returns the real-valued form of the relative rank of a subspace over a fixed base. -/
def realRelativeRank X := (M.rel X K).toReal

variable {M K} {T X Y : M.toSubspaceSystem.Sub σ}

theorem real_relative_rank_mono_of_finite (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : realRelativeRank M K X ≤ realRelativeRank M K Y :=
  ENNReal.toReal_mono hY (M.rel_le_rel_of_left_le h K)

theorem real_relative_rank_inf_eq_add_sub (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    realRelativeRank M K (X ⊓ Y) = realRelativeRank M K X + realRelativeRank M K Y - realRelativeRank M K (X ⊔ Y) := by
  have hf : ∀ {Z}, Z ≤ T → M.rel Z K ≠ ∞ := fun h ↦ ne_top_of_le_ne_top hT (M.rel_le_rel_of_left_le h K)
  have e := congrArg ENNReal.toReal (M.rel_add_eq_sup_add_inf hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (hf hX') (hf hY'),
    ENNReal.toReal_add (hf (sup_le hX' hY')) (hf (inf_le_left.trans hX'))] at e
  unfold realRelativeRank
  linarith

/-- The alternating combination of three intersection ranks is bounded by the cross-intersection rank under finite relative rank. -/
theorem four_subspace_intersection_rank_bound {a b c d} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    realRelativeRank M K (a ⊓ c) + realRelativeRank M K (b ⊓ d) - realRelativeRank M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤
      realRelativeRank M K (a ⊓ d) := by
  have hf : ∀ {Z}, Z ≤ (a ⊔ b) ⊔ (c ⊔ d) → M.rel Z K ≠ ∞ :=
    fun h ↦ ne_top_of_le_ne_top hT (M.rel_le_rel_of_left_le h K)
  have h1 := real_relative_rank_mono_of_finite (inf_le_inf inf_le_left inf_le_right : (a ⊓ c) ⊓ (b ⊓ d) ≤ a ⊓ d)
    (hf (inf_le_left.trans (le_sup_left.trans le_sup_left)))
  have h2 := real_relative_rank_mono_of_finite (sup_le (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right) : (a ⊓ c) ⊔ (b ⊓ d) ≤ (a ⊔ b) ⊓ (c ⊔ d))
    (hf (inf_le_left.trans le_sup_left))
  rw [real_relative_rank_inf_eq_add_sub hT (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans (le_sup_left.trans le_sup_left))
    (inf_le_right.trans (le_sup_right.trans le_sup_right))] at h1
  linarith
end lattice

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : OrderedMatrixValue C R} (ρ : MatrixValueRealization r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def matrixSupSubspace (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := componentwiseSubmodule v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem polynomial_map_le_monomial_span a (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ matrixSupSubspace ρ k a v := le_sup_right

theorem col_defect_le_int_comb a (v : Matrix σ ι ℚ) i :
    localFiltrationBoxDefect (fun m ↦ v m i) (ρ.U (a i)) ≤ matrixSupSubspace ρ k a v :=
  le_sup_of_le_left (le_sup (f := fun i ↦ localFiltrationBoxDefect (fun m ↦ v m i) ((ρ.U ∘ a) i)) (mem_univ i))

theorem monomial_span_le_of_forall_map_le {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, localFiltrationBoxDefect (fun m ↦ v m i) (ρ.U (a i)) ≤ T) : matrixSupSubspace ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ ↦ h i) hK

theorem matrix_span_relative_rank_eq (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (matrixSupSubspace ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ ↦ k) a v := by
  classical
  have := ρ.rel_eq a (fun _ : σ ↦ k) 1 v
  rw [matrixSupSubspace, ρ.M.rel_sup_right_eq, ← replicate_identity_const_eq_power]
  simpa

theorem matrix_span_relative_rank_ne_top a (v : Matrix σ ι ℚ) :
    ρ.M.rel (matrixSupSubspace ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  simp [matrix_span_relative_rank_eq]

theorem matrix_span_real_rank_eq (a : ι → C) (v : Matrix σ ι ℚ) :
    realRelativeRank ρ.M.toRelativeRankSubspaceSystem (pow σ (ρ.K k)) (matrixSupSubspace ρ k a v) = r.N (fun _ : σ ↦ k) a v := by
  simp [realRelativeRank, matrix_span_relative_rank_eq]

theorem matrixSup_fromCols_elim a a' (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    matrixSupSubspace ρ k (elim a a') (fromCols v v') = matrixSupSubspace ρ k a v ⊔ matrixSupSubspace ρ k a' v' := by
  unfold matrixSupSubspace
  rw [Sum.comp_elim, MatrixValuePresentations.column_span_from_cols_eq_sup, sup_sup_distrib_right]

theorem matrix_span_inf_real_rank (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    realRelativeRank ρ.M.toRelativeRankSubspaceSystem (pow σ (ρ.K k)) (matrixSupSubspace ρ k a v ⊓ matrixSupSubspace ρ k a' v') =
      r.N (fun _ : σ ↦ k) a v + r.N (fun _ : σ ↦ k) a' v' -
        r.N (fun _ : σ ↦ k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := matrixSup_fromCols_elim ρ k a a' v v'
  rw [real_relative_rank_inf_eq_add_sub (matrix_span_relative_rank_ne_top ρ k _ _) (polynomial_map_le_monomial_span ρ k a v) (polynomial_map_le_monomial_span ρ k a' v')
    (hT ▸ le_sup_left) (hT ▸ le_sup_right), ← hT, matrix_span_real_rank_eq, matrix_span_real_rank_eq, matrix_span_real_rank_eq]

theorem matrixSup_one_const_eq_pow [DecidableEq σ] (c : C) :
    matrixSupSubspace ρ k (fun _ : σ ↦ c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  show componentwiseSubmodule 1 (fun _ ↦ ρ.U c) ⊔ _ = _
  rw [MatrixValuePresentations.column_span_one_eq_row_constraint, replicate_identity_const_eq_power, subspace_coordinate_power_sup]
end span

theorem constant_identity_rank_eq_card_mul {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixValue C R) k c
    σ [Fintype σ] [DecidableEq σ] :
    (r.N (fun _ : σ ↦ k) (fun _ : σ ↦ c) 1 : ℝ) = Fintype.card σ * r.trivialObject k c := by
  obtain ⟨ρ⟩ := r.nonempty_matrix_value_realization
  have e : ∀ (τ : Type) [Fintype τ] [DecidableEq τ], (r.N (fun _ : τ ↦ k) (fun _ : τ ↦ c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    intro τ _ _
    rw [← ENNReal.coe_toReal, ← matrix_span_relative_rank_eq ρ k, matrixSup_one_const_eq_pow, ρ.M.rel_pow_eq_fintype_card_mul]
    simp
  rw [e σ, OrderedMatrixValue.trivialObject, e Unit]
  simp

section matrixWithIdentityFactor
variable {C C' R : Type} {r : TaggedMatrixValue (C × C') R} (ρ : MatrixValueRealization r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ]
  [Fintype σ']

def matrixWithIdentityFactor (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    ρ.Sub (σ × σ') :=
  matrixSupSubspace ρ k (fun i : ι × ι' ↦ (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem base_power_le_kronecker_span (a : ι → Tag C) (v : Matrix σ ι ℚ) a' (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ matrixWithIdentityFactor ρ k a v a' v' := polynomial_map_le_monomial_span ρ k _ _

theorem kronecker_column_image_le_span (a : ι → Tag C) (v : Matrix σ ι ℚ) a' v'
    i (j : ι') :
    localFiltrationBoxDefect (fun m : σ × σ' ↦ v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ matrixWithIdentityFactor ρ k a v a' v' :=
  col_defect_le_int_comb ρ k (fun i ↦ (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem kronecker_span_sup_left (a : ι → Tag C) (b : κ → Tag C) v (w : Matrix σ κ ℚ)
    a' (v' : Matrix σ' ι' ℚ) :
    matrixWithIdentityFactor ρ k a v a' v' ⊔ matrixWithIdentityFactor ρ k b w a' v' =
      matrixWithIdentityFactor ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  apply le_antisymm (sup_le ?_ ?_) (monomial_span_le_of_forall_map_le ρ k ((base_power_le_kronecker_span ..).trans le_sup_left) ?_)
  · exact monomial_span_le_of_forall_map_le ρ k (base_power_le_kronecker_span ..) fun i ↦
      kronecker_column_image_le_span ρ k (elim a b) (fromCols v w) a' v' (.inl i.1) i.2
  · exact monomial_span_le_of_forall_map_le ρ k (base_power_le_kronecker_span ..) fun i ↦
      kronecker_column_image_le_span ρ k (elim a b) (fromCols v w) a' v' (.inr i.1) i.2
  rintro ⟨i | i, j⟩
  · exact le_sup_of_le_left (kronecker_column_image_le_span ρ k a v a' v' i j)
  · exact le_sup_of_le_right (kronecker_column_image_le_span ρ k b w a' v' i j)

theorem kronecker_span_sup_right (a : ι → Tag C) (v : Matrix σ ι ℚ) a' b'
    (v' : Matrix σ' ι' ℚ) (w' : Matrix σ' κ' ℚ) :
    matrixWithIdentityFactor ρ k a v a' v' ⊔ matrixWithIdentityFactor ρ k a v b' w' =
      matrixWithIdentityFactor ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  apply le_antisymm (sup_le ?_ ?_) (monomial_span_le_of_forall_map_le ρ k ((base_power_le_kronecker_span ..).trans le_sup_left) ?_)
  · exact monomial_span_le_of_forall_map_le ρ k (base_power_le_kronecker_span ..) fun i ↦
      kronecker_column_image_le_span ρ k a v (elim a' b') (fromCols v' w') i.1 (.inl i.2)
  · exact monomial_span_le_of_forall_map_le ρ k (base_power_le_kronecker_span ..) fun i ↦
      kronecker_column_image_le_span ρ k a v (elim a' b') (fromCols v' w') i.1 (.inr i.2)
  rintro ⟨i, j | j⟩
  · exact le_sup_of_le_left (kronecker_column_image_le_span ρ k a v a' v' i j)
  · exact le_sup_of_le_right (kronecker_column_image_le_span ρ k a v b' w' i j)
end matrixWithIdentityFactor

/-- Joining shifted columns with identity columns satisfies the stated rank inequality when the base label dominates every column label. -/
theorem shifted_identity_extension_rank_bound {C R : Type} (r : TaggedMatrixValue C R) (k : Tag R) {c₀} (hc : ∀ c, r.IsColumnLabelDominated c c₀)
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : σ ↦ k) (Sum.elim (fun i ↦ ⟨a i, c⟩) fun _ : σ ↦ ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ ↦ k) (fun i ↦ ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ ↦ k) (fun i ↦ ⟨a i, c⟩) v +
        r.N (fun _ : σ ↦ k) (fun _ : σ ↦ ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.nonempty_matrix_value_realization
  have hl : ρ.low (fun _ : Unit ↦ k) = ρ.K k := by simp [MatrixValueRealization.low]
  have hY : matrixSupSubspace ρ k (fun i ↦ (⟨a i, 0⟩ : Tag C)) v ≤ matrixSupSubspace ρ k (fun _ : σ ↦ ⟨c₀, 0⟩) 1 := by
    refine monomial_span_le_of_forall_map_le ρ k (polynomial_map_le_monomial_span ρ k _ _) fun i ↦ ?_
    rw [matrixSup_one_const_eq_pow]
    exact (vector_image_le_coordinate_pow _ _).trans (subspace_coordinate_power_mono (hl ▸ ρ.generator_le_sup_low_of_dominated (hc (a i)) 0 (fun _ : Unit ↦ k)))
  have h := real_relative_rank_mono_of_finite (le_inf (monomial_span_le_of_forall_map_le ρ k (polynomial_map_le_monomial_span ρ k _ _) fun i ↦
      (subspace_vector_image_mono _ (ρ.column_generator_monotone (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (col_defect_le_int_comb ρ k (fun i ↦ ⟨a i, c⟩) v i)) hY) (ne_top_of_le_ne_top (matrix_span_relative_rank_ne_top ρ k _ v)
    (ρ.M.rel_le_rel_of_left_le inf_le_left _))
  rw [matrix_span_real_rank_eq, matrix_span_inf_real_rank] at h
  linarith

end Shukta.TensorValuations.AnalyticRankRealization
namespace Shukta.TensorValuations.TensorBoxRank
open SubspaceSystem SubspaceSystem.Sub RankedSubspaceSystem
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : SubspaceSystem.{u} R}

theorem mem_subspaceTensorBox_iff {S : M.Sub ι} {T} {x : ι × κ → M.W} :
    x ∈ (S.subspaceTensorBox T).1 ↔ (∀ k, (fun i ↦ x (i, k)) ∈ S.1) ∧ ∀ i, (fun k ↦ x (i, k)) ∈ T.1 := by
  classical
  have h : generated_subspace_action M.W (fun p q ↦ if p = q.swap then (1 : R) else 0) x =
      fun p ↦ x p.swap :=
    matrix_action_eq_coordinate_select Prod.swap _ (fun _ ↦ by simp) (fun p q h ↦ by
      aesop) x
  exact and_congr mem_indexed_subspace_product (mem_subspace_pullback.trans (h ▸ mem_indexed_subspace_product))

theorem subspaceTensorBox_comm_comap (S : M.Sub ι) (T : M.Sub κ) :
    T.subspaceTensorBox S = (S.subspaceTensorBox T).pullbackTensorValuation (reindexMatrix R (Equiv.prodComm ι κ)) :=
  subspace_eq_of_mem_iff fun x ↦ by simp [mem_subspaceTensorBox_iff]
                                    aesop

theorem bot_tensor_subspace (T : M.Sub κ) : (⊥ : M.Sub ι).subspaceTensorBox T = ⊥ :=
  by simp [subspaceTensorBox]

open Classical in
/-- Lifts a matrix to product coordinates by acting as the identity on the second factor. -/
def kroneckerWithIdentity (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q ↦ if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem kronecker_identity_action_apply (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    generated_subspace_action M.W (kroneckerWithIdentity κ t) x p = generated_subspace_action M.W t (fun i ↦ x (i, p.2)) p.1 := by
  classical
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, kroneckerWithIdentity]

theorem map_kronecker_identity_comp (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (kroneckerWithIdentity κ t)).map (kroneckerWithIdentity κ s) = X.map (kroneckerWithIdentity κ (s * t)) := by
  rw [subspace_map_map_eq_mul]
  exact subspace_eq_of_mem_iff fun y ↦ by simp [funext_iff, generated_subspace_action_mul, kronecker_identity_action_apply]

theorem map_kronecker_le_tensor_map (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.subspaceTensorBox T).map (kroneckerWithIdentity κ t) ≤ (S.map t).subspaceTensorBox T := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  rw [mem_subspaceTensorBox_iff] at hx ⊢
  refine ⟨fun k ↦ mem_subspace_map.2 ⟨_, hx.1 k, funext fun j ↦ (kronecker_identity_action_apply t x (j, k)).symm⟩,
    fun j ↦ ?_⟩
  have e : (fun k ↦ generated_subspace_action M.W (kroneckerWithIdentity κ t) x (j, k)) = ∑ i, t j i • fun k ↦ x (i, k) := by
    funext k
    rw [kronecker_identity_action_apply, generated_subspace_action_apply]
    simp
  rw [e]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hx.2 i)

theorem tensor_inf_ker_kronecker_one (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.subspaceTensorBox T ⊓ pullbackTensorValuation (kroneckerWithIdentity κ t) ⊥ = (S ⊓ pullbackTensorValuation t ⊥).subspaceTensorBox T :=
  subspace_eq_of_mem_iff fun x ↦ by
    have h : generated_subspace_action M.W (kroneckerWithIdentity κ t) x = 0 ↔ ∀ k, generated_subspace_action M.W t (fun i ↦ x (i, k)) = 0 := by
      simp only [funext_iff, kronecker_identity_action_apply]
      aesop
    simp only [mem_subspace_inf_iff, mem_subspaceTensorBox_iff, mem_subspace_bot_iff, forall_and]
    tauto

theorem map_from_rows_inf_left_kernel [DecidableEq μ] [DecidableEq ι'] k
    p (n : M.Sub ι) :
    n.map (fromRows k p) ⊓ pullbackTensorValuation (fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ pullbackTensorValuation k ⊥).map p).map (fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← subspace_inf_pullback_map, subspace_pullback_pullback_eq_mul, Matrix.fromCols_mul_fromRows, subspace_map_map_eq_mul, Matrix.fromRows_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, add_zero]
  refine subspace_eq_of_mem_iff fun y ↦ ?_
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  rw [generated_action_fromRows_apply, generated_action_fromRows_apply, mem_subspace_bot_iff.1 (mem_subspace_pullback.1 (mem_subspace_inf_iff.1 hx).2), generated_subspace_action_zero_apply]

theorem inf_kernels_eq_from_rows_kernel (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ pullbackTensorValuation k ⊥ ⊓ pullbackTensorValuation p ⊥ = n ⊓ pullbackTensorValuation (fromRows k p) ⊥ :=
  subspace_eq_of_mem_iff fun x ↦ by
    simp [generated_action_fromRows_apply, funext_iff, and_assoc]

theorem right_coordinate_embedding_kernel [DecidableEq ι'] :
    pullbackTensorValuation (M := M) (fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  subspace_eq_of_mem_iff fun x ↦ by
    simp [generated_action_fromRows_apply, funext_iff]

end Elements

section RankEstimates
variable {M : RankedSubspaceSystem.{u} R}

theorem rank_tensorBox_comm (S : M.Sub ι) (T : M.Sub κ) :
    subspaceRank (M := M) (T.subspaceTensorBox S) = subspaceRank (M := M) (S.subspaceTensorBox T) :=
  subspaceTensorBox_comm_comap S T ▸ rank_reindex_subspace _ _

def QuotientProduct (T : M.Sub κ) (S : M.Sub ι) := subspaceRank (M := M) (S.subspaceTensorBox T) = subspaceRank S * subspaceRank T

/-- The rank of a lifted matrix image of a tensor box is its original rank minus the rank of the restricted kernel box. -/
theorem tensor_map_rank_sub_kernel (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    subspaceRank (M := M) (S.subspaceTensorBox T) =
      subspaceRank (M := M) ((S.subspaceTensorBox T).map (kroneckerWithIdentity κ t)) + subspaceRank (M := M) ((S ⊓ pullbackTensorValuation t ⊥).subspaceTensorBox T) :=
  tensor_inf_ker_kronecker_one t S T ▸ rank_eq_matrix_image_add_kernel _ _

variable {T : M.Sub κ}

/-- Multiplicative tensor ranks for the source and restricted kernel determine the rank of the matrix image of the tensor box. -/
theorem tensor_map_rank_of_kernel_mul (t : Matrix ι' ι R) {S : M.Sub ι} (hS : QuotientProduct T S)
    (hK : QuotientProduct T (S ⊓ pullbackTensorValuation t ⊥)) :
    subspaceRank (M := M) ((S.subspaceTensorBox T).map (kroneckerWithIdentity κ t)) = subspaceRank (M := M) (S.map t) * subspaceRank T := by
  have h := congrArg (· * subspaceRank T) (rank_eq_matrix_image_add_kernel (M := M) t S)
  simp only [QuotientProduct] at hS hK h
  linarith [tensor_map_rank_sub_kernel t S T]

/-- Multiplicativity for the original space, its image, and the composite kernel gives the corresponding kernel-image rank identity. -/
theorem tensor_rank_mul_on_kernel_image (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : QuotientProduct T n)
    (hK : QuotientProduct T (n ⊓ pullbackTensorValuation (π * q) ⊥)) (hq : QuotientProduct T (n.map q)) :
    subspaceRank (M := M) ((n.map q ⊓ pullbackTensorValuation π ⊥).subspaceTensorBox T) ≤ subspaceRank (M := M) (n.map q ⊓ pullbackTensorValuation π ⊥) * subspaceRank T := by
  have h1 := tensor_map_rank_of_kernel_mul (π * q) hn hK
  rw [← map_kronecker_identity_comp] at h1
  have h3 := congrArg (· * subspaceRank T) (rank_eq_matrix_image_add_kernel (M := M) π (n.map q))
  simp only [QuotientProduct, subspace_map_map_eq_mul] at hq h3
  linarith [tensor_map_rank_sub_kernel π (n.map q) T, strictMono_subspace_rank.monotone (subspace_map_mono (kroneckerWithIdentity κ π) (map_kronecker_le_tensor_map q n T))]

/-- Multiplicativity on matrix images and restricted kernels extends to images of restricted kernels. -/
theorem tensor_rank_mul_of_image_kernel_bounds {n : M.Sub ι}
    (hTensorRankMulOnImages : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), QuotientProduct T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), QuotientProduct T (n ⊓ pullbackTensorValuation t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : QuotientProduct T ((n ⊓ pullbackTensorValuation k ⊥).map p) := by
  classical
  set X := (n ⊓ pullbackTensorValuation k ⊥).map p
  have hK := kernels (fromRows k p)
  rw [← inf_kernels_eq_from_rows_kernel] at hK
  have ge := strictMono_subspace_rank.monotone (map_kronecker_le_tensor_map p (n ⊓ pullbackTensorValuation k ⊥) T)
  rw [tensor_map_rank_of_kernel_mul p (kernels k) hK] at ge
  have le := tensor_rank_mul_on_kernel_image (fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R))
    (fromRows k p) (by simpa using hTensorRankMulOnImages (1 : Matrix ι ι R)) (by simp_all)
    (hTensorRankMulOnImages _)
  rw [map_from_rows_inf_left_kernel, rank_matrix_map_of_trivial_kernel right_coordinate_embedding_kernel] at le
  have e := tensor_map_rank_sub_kernel (M := M) (fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T
  rw [right_coordinate_embedding_kernel, inf_bot_eq, bot_tensor_subspace, subspace_rank_bot, add_zero] at e
  exact le_antisymm (by linarith [strictMono_subspace_rank.monotone (map_kronecker_le_tensor_map (fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T)]) ge

end RankEstimates

end Shukta.TensorValuations.TensorBoxRank
open Finset Filter Topology
open scoped NNReal ENNReal
namespace Shukta.TensorValuations

/-- A subspace is either a sum of column images of generators or a coordinate product of generators intersected with a matrix kernel. -/
inductive IsColumnSumOrKernel {M : RankedSubspaceSystem.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → IsColumnSumOrKernel B ι (⨆ k, SubspaceSystem.Sub.localFiltrationBoxDefect (fun i ↦ v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ)
      (U : ι → M.Sub Unit) : (∀ i, U i ∈ B ∨ U i = ⊤) →
      IsColumnSumOrKernel B ι ((⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (Pi.single i 1) (U i)) ⊓ SubspaceSystem.Sub.pullbackTensorValuation v ⊥)

section
variable {M : RankedSubspaceSystem.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ]
  {U : J → M.Sub Unit}

private theorem map_coordinate_product_eq_column_sup t (U : J → M.Sub Unit) :
    (SubspaceSystem.Sub.indexedSubspaceProduct U).map t = (⨆ j, SubspaceSystem.Sub.localFiltrationBoxDefect (fun i ↦ t i ((), j)) (U j) : M.Sub ρ) :=
  (RankedSubspaceSystem.iSup_column_images_eq_product_map (fun i j ↦ t i ((), j)) U).symm

private theorem coordinate_product_inf_kernel_is_basic (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    IsColumnSumOrKernel B (Unit × J) (SubspaceSystem.Sub.indexedSubspaceProduct U ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥) := by
  classical
  have e : SubspaceSystem.Sub.indexedSubspaceProduct U = ⨆ p : Unit × J, SubspaceSystem.Sub.localFiltrationBoxDefect (Pi.single p 1) (U p.2) := by
    rw [iSup_prod, iSup_unique, ← SubspaceSystem.Sub.subspace_map_one (SubspaceSystem.Sub.indexedSubspaceProduct U), map_coordinate_product_eq_column_sup]
    simp [Matrix.one_apply, ← Pi.single_apply]
  exact e ▸ .ker t _ fun p ↦ hU p.2

private theorem tensor_rank_mul_of_basic_generated {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), IsColumnSumOrKernel B ρ S → TensorBoxRank.QuotientProduct T S)
    {S : M.Sub ι} (hS : SubspaceSystem.IsGeneratedSubspace B ι S) :
    TensorBoxRank.QuotientProduct T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.exists_fin_subspace_presentation
  exact TensorBoxRank.tensor_rank_mul_of_image_kernel_bounds (fun t ↦ map_coordinate_product_eq_column_sup t U ▸ h _ (.sum _ U hU))
    (fun t ↦ h _ (coordinate_product_inf_kernel_is_basic hU t)) k p

end

/-- Tensor rank multiplicativity on column sums and restricted kernels extends to the subspaces generated by the two families. -/
theorem tensor_rank_mul_of_generator_tests {M : RankedSubspaceSystem.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), IsColumnSumOrKernel B ι S →
      IsColumnSumOrKernel B' κ T → TensorBoxRank.QuotientProduct T S)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : SubspaceSystem.IsGeneratedSubspace B ι S)
    (hT : SubspaceSystem.IsGeneratedSubspace B' κ T) : TensorBoxRank.QuotientProduct T S := by
  rw [TensorBoxRank.QuotientProduct, ← TensorBoxRank.rank_tensorBox_comm, mul_comm]
  exact tensor_rank_mul_of_basic_generated (fun T' hT' ↦ by
    rw [TensorBoxRank.QuotientProduct, TensorBoxRank.rank_tensorBox_comm, mul_comm]
    exact tensor_rank_mul_of_basic_generated (h · T' · hT') hS) hT

end Shukta.TensorValuations
end
end
@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace Shukta.TensorValuations.KroneckerSubspaceGeometry
open SubspaceSystem.Sub

section MatrixGeneratedSubspaces
variable {M : SubspaceSystem.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem componentwise_span_le_of_col_image_le {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B}
    (h : ∀ i, localFiltrationBoxDefect (fun m ↦ q m i) (U i) ≤ B) : componentwiseSubmodule q U ≤ B :=
  by simp_all [componentwiseSubmodule]

theorem mem_componentwise_submodule_iff {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (componentwiseSubmodule q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ ↦ y i) ∈ (U i).1) ∧ x = generated_subspace_action M.W q y := by
  classical
  constructor
  · intro hx
    have hle : componentwiseSubmodule q U ≤ (univ.inf fun i ↦ (U i).pullbackTensorValuation (coordinateSelectorMatrix ℚ fun _ : Unit ↦ i)).map q := by
      refine componentwise_span_le_of_col_image_le fun i x hx ↦ ?_
      obtain ⟨y, hy, rfl⟩ := mem_subspace_vector_image.1 hx
      refine ⟨Pi.single i y, mem_subspace_finset_inf_iff.2 fun j _ ↦ mem_selector_comap_iff.2 ?_, ?_⟩
      · by_cases h : j = i
        · simp_all
        · rw [Pi.single_eq_of_ne h]
          exact (U j).1.zero_mem
      · funext m
        simp [generated_subspace_action_apply, Pi.single_apply]
    obtain ⟨y, hy, rfl⟩ := hle hx
    exact ⟨y, fun i ↦ mem_selector_comap_iff.1 (mem_subspace_finset_inf_iff.1 hy i (mem_univ i)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [show generated_subspace_action M.W q y = ∑ i, fun m ↦ q m i • y i by aesop]
    exact Submodule.sum_mem _ fun i _ ↦ col_image_le_componentwise_span q U i (mem_subspace_vector_image.2 ⟨y i, hy i, rfl⟩)

theorem mem_replicate_subspace_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (replicateSubspace p K).1 ↔ ∀ k, (fun _ ↦ generated_subspace_action M.W p x k) ∈ (K k).1 :=
  RelativeRankRealizations.mem_replicate_subspace_iff

theorem column_span_one_eq_row_constraint [DecidableEq μ] (U : μ → M.Sub Unit) : componentwiseSubmodule (1 : Matrix μ μ ℚ) U = replicateSubspace 1 U :=
  subspace_eq_of_mem_iff fun x ↦ by simp [mem_componentwise_submodule_iff, mem_replicate_subspace_iff]

/-- Matrix column combinations give a span inclusion modulo a base power when each nonzero coefficient uses a compatible generator. -/
theorem matrix_span_le_of_column_combinations (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit}
    {U' : ι' → M.Sub Unit} {K : M.Sub Unit}
    (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧
      ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    componentwiseSubmodule q U ≤ componentwiseSubmodule q' U' ⊔ pow μ K := by
  refine componentwise_span_le_of_col_image_le fun i x hx ↦ ?_
  obtain ⟨c, hq, hc⟩ := h i
  obtain ⟨y, hy, rfl⟩ := mem_subspace_vector_image.1 hx
  have e : (fun m ↦ q m i • y) = ∑ j, c j • fun m ↦ q' m j • y := by
    funext m
    simp [hq m, Pi.smul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases h0 : c j = 0
  · simp_all
  exact Submodule.smul_mem _ _ ((subspace_map_mono _ (hc j h0)).trans ((subspace_map_sup _ _ _).le.trans (sup_le_sup (col_image_le_componentwise_span q' U' j) (vector_image_le_coordinate_pow _ K))) (mem_subspace_vector_image.2 ⟨y, hy, rfl⟩))

def left κ [Fintype κ] (S : M.Sub ι) :=
  univ.inf fun k : κ ↦ S.pullbackTensorValuation (coordinateSelectorMatrix ℚ fun i ↦ (i, k))
def right ι [Fintype ι] (T : M.Sub κ) :=
  univ.inf fun i : ι ↦ T.pullbackTensorValuation (coordinateSelectorMatrix ℚ fun k ↦ (i, k))

theorem mem_left_slice_constraint_iff {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i ↦ x (i, k)) ∈ S.1 := by
  simp [left, mem_subspace_finset_inf_iff, selector_matrix_action_apply]
theorem mem_right_slice_constraint_iff {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k ↦ x (i, k)) ∈ T.1 := by
  simp [right, mem_subspace_finset_inf_iff, selector_matrix_action_apply]

theorem tensor_box_eq_inf_slice_constraints (S : M.Sub ι) (T : M.Sub κ) : S.subspaceTensorBox T = left κ S ⊓ right ι T :=
  subspace_eq_of_mem_iff fun x ↦ by simp [TensorBoxRank.mem_subspaceTensorBox_iff, mem_left_slice_constraint_iff, mem_right_slice_constraint_iff]

omit [Fintype μ] in
theorem kronecker_identity_action_left [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    generated_subspace_action M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = generated_subspace_action M.W t (fun i ↦ x (i, p.2)) p.1 := by
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem identity_kronecker_action_right [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    generated_subspace_action M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = generated_subspace_action M.W t (fun k ↦ x (p.1, k)) p.2 := by
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem left_matrix_preimage_eq_kronecker [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (replicateSubspace p K) = replicateSubspace (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k ↦ K k.1 :=
  subspace_eq_of_mem_iff fun x ↦ by
    simp [mem_left_slice_constraint_iff, mem_replicate_subspace_iff, kronecker_identity_action_left]
    aesop

theorem right_matrix_preimage_eq_kronecker [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (replicateSubspace p K) = replicateSubspace ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k ↦ K k.2 :=
  subspace_eq_of_mem_iff fun x ↦ by simp [mem_right_slice_constraint_iff, mem_replicate_subspace_iff, identity_kronecker_action_right]

theorem left_matrix_span_eq_kronecker_span [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (componentwiseSubmodule q U) = componentwiseSubmodule (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i ↦ U i.1 := by
  refine subspace_eq_of_mem_iff fun x ↦ ?_
  simp only [mem_left_slice_constraint_iff, mem_componentwise_submodule_iff]
  constructor
  · choose y hy hx
    exact ⟨fun p ↦ y p.2 p.1, fun p ↦ hy p.2 p.1,
      funext fun p ↦ by rw [kronecker_identity_action_left]
                        grind⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i ↦ y (i, k), fun i ↦ hy (i, k), funext fun m ↦ kronecker_identity_action_left q y (m, k)⟩

theorem right_matrix_span_eq_kronecker_span [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (componentwiseSubmodule q U) = componentwiseSubmodule ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i ↦ U i.2 := by
  refine subspace_eq_of_mem_iff fun x ↦ ?_
  simp only [mem_right_slice_constraint_iff, mem_componentwise_submodule_iff]
  constructor
  · choose y hy hx
    exact ⟨fun p ↦ y p.1 p.2, fun p ↦ hy p.1 p.2,
      funext fun p ↦ by rw [identity_kronecker_action_right]
                        grind⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨fun k ↦ y (i, k), fun k ↦ hy (i, k), funext fun m ↦ identity_kronecker_action_right q y (i, m)⟩
end MatrixGeneratedSubspaces

/-- A basic generated subspace is a column span or a matrix preimage of coordinate constraints from generators, top, or bottom. -/
theorem basic_generator_eq_span_or_preimage {M : RankedSubspaceSystem.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : IsColumnSumOrKernel B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit),
      (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧ ((∃ q, S = componentwiseSubmodule q U) ∨ ∃ p, S = replicateSubspace p U) := by
  cases h with
  | sum v U hU =>
    exact ⟨_, inferInstance, U, fun k ↦ (hU k).imp_right .inl,
      .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | ker v U hU =>
    refine ⟨_, inferInstance, elim U fun _ ↦ ⊥, ?_, .inr ⟨fromRows 1 v, ?_⟩⟩
    · grind
    rw [row_constraint_from_rows_eq_inf, ← column_span_one_eq_row_constraint, componentwiseSubmodule, Finset.sup_univ_eq_iSup]
    congr 1
    · exact iSup_congr fun i ↦ congrArg (localFiltrationBoxDefect · (U i)) (funext fun m ↦ by
        simp [Matrix.one_apply, Pi.single_apply])
    · exact subspace_eq_of_mem_iff fun x ↦ by
        simp [mem_replicate_subspace_iff, funext_iff]

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype κ] in
private theorem action_mem_of_mem_subspace_pow {M : SubspaceSystem.{0} ℚ} {X : M.Sub Unit} {x : μ → M.W} (hx : x ∈ (pow μ X).1)
    (p : Matrix κ μ ℚ) k : (fun _ ↦ generated_subspace_action _ p x k) ∈ X.1 :=
  subspace_le_iff_coe_le.1 ((matrix_map_pow_le (Matrix.of fun (_ : Unit) m ↦ p k m) X).trans (subspace_pow_unit_eq X).le)
    (mem_subspace_map.2 ⟨x, hx, funext fun _ ↦ rfl⟩)

private theorem pow_le_replicate_sup {M : SubspaceSystem.{0} ℚ} p (K : κ → M.Sub Unit)
    X : pow μ X ≤ replicateSubspace p fun k ↦ K k ⊔ X :=
  subspace_le_iff_coe_le.2 fun _ hx ↦ mem_replicate_subspace_iff.2 fun k ↦ subspace_le_iff_coe_le.1 le_sup_right (action_mem_of_mem_subspace_pow hx p k)

section middle_regime_residual
variable {M : CompleteRelativeRankSystem.{0} ℚ} {A B : M.toSubspaceSystem.Sub Unit} (W : FiniteFiltrationAssembly M A B) (hBA : B ≤ A)
include hBA

theorem residual_rank_eq_rel_base {S} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    subspaceRank (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [subspaceRank, ← W.read_lower_eq_bot μ, W.read_rel_eq_of_interval μ _ _ hB hA le_rfl (subspace_coordinate_power_mono hBA)]

/-- Reading the componentwise matrix image modulo the base gives the componentwise image of the individual residual subspaces. -/
theorem residual_read_componentwise_sup (q : Matrix μ ι ℚ) {U : ι → M.toSubspaceSystem.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (componentwiseSubmodule q U ⊔ pow μ B) = componentwiseSubmodule q fun i ↦ W.read Unit (U i ⊔ B) := by
  classical
  have hV i := sup_le (hU i) hBA
  have hc i : localFiltrationBoxDefect (fun m ↦ q m i) (U i ⊔ B) ⊔ pow μ B ≤ pow μ A :=
    sup_le ((vector_image_le_coordinate_pow _ _).trans (subspace_coordinate_power_mono (hV i))) (subspace_coordinate_power_mono hBA)
  have key (s : Finset ι) :
      W.read μ ((s.sup fun i ↦ localFiltrationBoxDefect (fun m ↦ q m i) (U i ⊔ B)) ⊔ pow μ B) =
      s.sup fun i ↦ localFiltrationBoxDefect (fun m ↦ q m i) (W.read Unit (U i ⊔ B)) := by
    induction s using Finset.induction_on with
    | empty => simpa using W.read_lower_eq_bot μ
    | insert j s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.read_sup_of_interval μ _ _ le_sup_right
        (hc j) le_sup_right (sup_le (Finset.sup_le fun i _ ↦ le_sup_left.trans (hc i))
        (subspace_coordinate_power_mono hBA)), ih]
      exact congrArg (· ⊔ _) (W.read_map_sup_lower _ (U j ⊔ B) ((subspace_pow_unit_eq B).trans_le le_sup_right)
        ((hV j).trans_eq (subspace_pow_unit_eq A).symm))
  refine Eq.trans (congrArg _ (le_antisymm (sup_le_sup_right (componentwise_span_le_of_col_image_le fun i ↦ ?_) _)
    (sup_le (componentwise_span_le_of_col_image_le fun i ↦ ?_) le_sup_right))) (key univ)
  · exact (subspace_vector_image_mono _ le_sup_left).trans (col_image_le_componentwise_span q (fun i ↦ U i ⊔ B) i)
  · rw [vector_image_sup]
    exact sup_le ((col_image_le_componentwise_span q U i).trans le_sup_left) ((vector_image_le_coordinate_pow _ _).trans le_sup_right)

/-- Reading a replicated kernel restricted to the upper endpoint commutes with reading each kernel in the residual system. -/
theorem residual_read_inf_replicate p {K : κ → M.toSubspaceSystem.Sub Unit} (hB : ∀ k, B ≤ K k)
    (hA : ∀ k, K k ≤ A) : W.read μ (pow μ A ⊓ replicateSubspace p K) = replicateSubspace p fun k ↦ W.read Unit (K k) := by
  classical
  have hr k : pow μ B ≤ (K k).pullbackTensorValuation fun _ m ↦ p k m :=
    matrix_map_le_iff_le_comap.1 ((matrix_map_pow_le _ B).trans ((subspace_pow_unit_eq B).trans_le (hB k)))
  suffices ∀ s : Finset κ, W.read μ (pow μ A ⊓ s.inf fun k ↦ (K k).pullbackTensorValuation fun _ m ↦ p k m) =
      s.inf fun k ↦ (W.read Unit (K k)).pullbackTensorValuation fun _ m ↦ p k m from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using W.read_upper_eq_top μ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.read_inf_of_interval μ _ _
      (le_inf (subspace_coordinate_power_mono hBA) (hr j)) inf_le_left (le_inf (subspace_coordinate_power_mono hBA) (Finset.le_inf fun k _ ↦ hr k)) inf_le_left,
      ih, W.read_inf_upper_pullback (fun _ m ↦ p j m) (K j) ((subspace_pow_unit_eq B).trans_le (hB j))
        ((hA j).trans_eq (subspace_pow_unit_eq A).symm)]
end middle_regime_residual

def realizeFiltration {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i ↦ ⟨a i, h⟩

section ResidualMatrixValuation
variable {C R : Type} {r : TaggedMatrixValue C R} (ρ : MatrixValueRealization r) {c₀ : C} {r₀ : R}

theorem column_below_refl u : r.IsColumnLabelDominated u u := fun _ _ _ _ ↦ le_rfl
theorem row_dominates_refl τ : r.IsRowLabelDominated τ τ := fun _ _ _ _ ↦ le_rfl

theorem rel_componentwise_eq_eval [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (componentwiseSubmodule q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ ↦ k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ ↦ k₀) 1 q
  rw [Matrix.one_mul] at h
  rwa [← replicate_identity_const_eq_power]

theorem generator_le_high a (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem lower_level_le b (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem column_le_sup_of_below {u : C} (h : r.IsColumnLabelDominated u c₀) c k₀ :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.generator_le_sup_low_of_dominated h c fun _ : Unit ↦ k₀).trans (sup_le_sup_left (lower_level_le ρ _ ()) _)

theorem componentwise_action_mem_high (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) k {x}
    (hx : x ∈ (componentwiseSubmodule q (ρ.U ∘ a)).1) : (fun _ ↦ generated_subspace_action _ p x k) ∈ (ρ.high a).1 :=
  action_mem_of_mem_subspace_pow (subspace_le_iff_coe_le.1 (componentwise_span_le_power q (generator_le_high ρ a)) hx) p k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.IsColumnLabelDominated (a i) c₀) (hb : ∀ k, r.IsRowLabelDominated (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem componentwise_inf_base_le_replicate :
    componentwiseSubmodule q (ρ.U ∘ realizeFiltration 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ replicateSubspace p (ρ.K ∘ realizeFiltration 0 b) :=
  subspace_le_iff_coe_le.2 fun _ hx ↦ mem_replicate_subspace_iff.2 fun k ↦ subspace_le_iff_coe_le.1 (ρ.inf_high_le_constraint_of_dominated (hb k) 0 (realizeFiltration 0 a))
    ⟨action_mem_of_mem_subspace_pow hx.2 p k, componentwise_action_mem_high ρ _ q p k hx.1⟩

include hb in
/-- Evaluating the composite matrix plus the relative rank of the image and kernel intersection gives the evaluation with constant base rows. -/
theorem eval_add_intersection_rel_eq [DecidableEq μ] :
    r.N (realizeFiltration 0 b) (realizeFiltration 0 a) (p * q) +
      ρ.M.rel (componentwiseSubmodule q (ρ.U ∘ realizeFiltration 0 a) ⊓ replicateSubspace p (ρ.K ∘ realizeFiltration 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (realizeFiltration 0 fun _ ↦ r₀) (realizeFiltration 0 a) q := by
  have h := ρ.M.rel_add (le_inf inf_le_left (componentwise_inf_base_le_replicate ρ (a := a) hb q p)) inf_le_left
  rw [ρ.M.rel_eq_rel_inf_right, ρ.M.rel_eq_rel_inf_right, rel_componentwise_eq_eval ρ, ρ.rel_eq,
    ρ.M.rel_eq_of_inf_eq (B' := pow μ (ρ.K ⟨r₀, 0⟩)) (inf_congr_left
    (inf_le_inf_right _ inf_le_left) (inf_le_right.trans inf_le_right))] at h
  exact h.symm

include ha hb in
/-- Intersecting the enlarged image with the modified kernel family gives the original intersection enlarged by the base subspace. -/
theorem residual_sup_inf_replicate :
    (componentwiseSubmodule q (ρ.U ∘ realizeFiltration 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓
        replicateSubspace p (fun k ↦ ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      componentwiseSubmodule q (ρ.U ∘ realizeFiltration 0 a) ⊓ replicateSubspace p (ρ.K ∘ realizeFiltration 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  rw [sup_comm, sup_inf_assoc_of_le _ (pow_le_replicate_sup p _ _), sup_comm]
  congr 1
  refine le_antisymm ?_ ?_ <;> refine le_inf inf_le_left (subspace_le_iff_coe_le.2 fun x hx ↦ mem_replicate_subspace_iff.2 fun k ↦ ?_)
  · let a' : Option ι → Tag C := fun o ↦ o.elim ⟨c₀, 0⟩ (realizeFiltration 0 a)
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 (mem_replicate_subspace_iff.1 hx.2 k)
    rw [← e]
    exact add_mem hu.2 (subspace_le_iff_coe_le.1 (ρ.inf_high_le_constraint_of_dominated (hb k) 0 a') ⟨hz, (by
      rw [← add_sub_cancel_left u z, e]
      exact sub_mem (subspace_le_iff_coe_le.1 (Finset.sup_le fun i _ ↦ generator_le_high ρ a' (some i) :
        ρ.high (realizeFiltration 0 a) ≤ _) (componentwise_action_mem_high ρ _ q p k hx.1)) (subspace_le_iff_coe_le.1 (generator_le_high ρ a' none) hu.1))⟩)
  · let b' : Bool → Tag R := fun t ↦ cond t ⟨b k, 0⟩ ⟨r₀, 0⟩
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 (subspace_le_iff_coe_le.1 (Finset.sup_le fun i _ ↦ ρ.generator_le_sup_low_of_dominated (ha i) 0 b' :
      ρ.high (realizeFiltration 0 a) ≤ _) (componentwise_action_mem_high ρ _ q p k hx.1))
    rw [coe_subspace_sup, ← e]
    refine Submodule.add_mem_sup ⟨hu, ?_⟩ (subspace_le_iff_coe_le.1 (lower_level_le ρ b' false) hz)
    rw [← add_sub_cancel_right u z, e]
    exact sub_mem (mem_replicate_subspace_iff.1 hx.2 k) (subspace_le_iff_coe_le.1 (lower_level_le ρ b' true) hz)

abbrev HasCompatibleProfile c₀ r₀ := FiniteFiltrationAssembly ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : HasCompatibleProfile ρ c₀ r₀)

def integerMatrixSubspaceImage u := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def integerMatrixKernelPart τ := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem residual_image_base_eq_top : integerMatrixSubspaceImage W c₀ = ⊤ := by rw [integerMatrixSubspaceImage, ← W.read_upper_eq_top Unit, subspace_pow_unit_eq]

theorem residual_kernel_base_eq_bot : integerMatrixKernelPart W r₀ = ⊥ := by
  rw [integerMatrixKernelPart, sup_eq_right.2 (inf_le_right (a := ρ.U ⟨c₀, 0⟩)), ← W.read_lower_eq_bot Unit, subspace_pow_unit_eq]

include ha hb in
theorem residual_rank_single_image :
    subspaceRank (M := W.N) (componentwiseSubmodule q (fun i ↦ integerMatrixSubspaceImage W (a i)) ⊓ replicateSubspace p fun k ↦ integerMatrixKernelPart W (b k)) =
      r.N (realizeFiltration 0 fun _ ↦ r₀) (realizeFiltration 0 a) q - r.N (realizeFiltration 0 b) (realizeFiltration 0 a) (p * q) := by
  classical
  have hU i : (ρ.U ∘ realizeFiltration 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := column_le_sup_of_below ρ (ha i) 0 _
  have hP := subspace_coordinate_power_mono (ι := μ) (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ ρ.U ⟨c₀, 0⟩ ⊔ _)
  have hC := sup_le (componentwise_span_le_power q hU) hP
  have e := eval_add_intersection_rel_eq ρ (a := a) hb q p
  rw [show (componentwiseSubmodule q fun i ↦ integerMatrixSubspaceImage W (a i)) = _ from (residual_read_componentwise_sup W le_sup_right q hU).symm,
    show (replicateSubspace p fun k ↦ integerMatrixKernelPart W (b k)) = _ from (residual_read_inf_replicate W le_sup_right p (K := fun k ↦
      ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (fun _ ↦ le_sup_right)
      fun _ ↦ sup_le_sup_right inf_le_left _).symm,
    ← W.read_inf_of_interval μ _ _ le_sup_right hC (le_inf hP (pow_le_replicate_sup p _ _)) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hC, residual_sup_inf_replicate ρ ha hb q p,
    residual_rank_eq_rel_base W le_sup_right le_sup_right (sup_le (inf_le_left.trans (componentwise_span_le_power q hU)) hP),
    ρ.M.rel_sup_right_eq]
  have h := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans_eq e)), ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  linarith

include ha in
theorem residual_rank_componentwise_image :
    subspaceRank (M := W.N) (componentwiseSubmodule q fun i ↦ integerMatrixSubspaceImage W (a i)) = r.N (realizeFiltration 0 fun _ ↦ r₀) (realizeFiltration 0 a) q := by
  have h := residual_rank_single_image (b := Empty.elim) ha (fun k ↦ k.elim) q 0 W
  rwa [row_constraint_eq_top_of_isEmpty, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem residual_rank_replicate_kernel [DecidableEq μ] : subspaceRank (M := W.N) (replicateSubspace p fun k ↦ integerMatrixKernelPart W (b k)) =
    r.N (realizeFiltration 0 fun _ ↦ r₀) (realizeFiltration 0 fun _ ↦ c₀) (1 : Matrix μ μ ℚ) -
      r.N (realizeFiltration 0 b) (realizeFiltration 0 fun _ ↦ c₀) p := by
  have h := residual_rank_single_image (a := fun _ : μ ↦ c₀) (fun _ ↦ column_below_refl c₀) hb 1 p W
  rwa [residual_image_base_eq_top, column_span_one_eq_row_constraint, replicate_identity_const_eq_power, subspace_coordinate_power_top, top_inf_eq, Matrix.mul_one] at h
end ResidualMatrixValuation

open MatrixValueRealization

variable {C R : Type} {r r' : TaggedMatrixValue C R} {ρ : MatrixValueRealization r} {ρ' : MatrixValueRealization r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def HasRealizationCorrespondence (k₀ : Tag R) (W : FiniteFiltrationAssembly ρ.M A B) (W' : FiniteFiltrationAssembly ρ'.M A' B') ι [Fintype ι]
    (S : W.N.Sub ι) (S' : W'.N.Sub ι) :=
  ∃ X X', ClosedCorrespondence ρ ρ' (fun _ : Unit ↦ k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

private theorem eq_upper_pow_of_read_eq_top {M : CompleteRelativeRankSystem.{0} ℚ} {A B : M.toSubspaceSystem.Sub Unit} (W : FiniteFiltrationAssembly M A B) (hBA : B ≤ A)
    {Z} (hB : pow ι B ≤ Z) (hA : Z ≤ pow ι A) (h : W.read ι Z = ⊤) : Z = pow ι A :=
  le_antisymm hA <| M.strict <| by
    rw [← W.read_rel_eq_of_interval ι _ _ (subspace_coordinate_power_mono hBA) le_rfl hB hA, W.read_upper_eq_top, h]
    exact W.N.rel_eq_zero_of_le le_rfl

variable {W : FiniteFiltrationAssembly ρ.M A B} {W' : FiniteFiltrationAssembly ρ'.M A' B'}

namespace HasRealizationCorrespondence

theorem rank_descent_eq_card_mul (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
      (m : Matrix κ ι ℚ), r'.N b a m = r.N b a m) {S S' T T'} (h : HasRealizationCorrespondence k₀ W W' ι S S')
    (h₀ : HasRealizationCorrespondence k₀ W W' ι T T') : W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  rw [W.read_rel_eq_of_interval _ _ _ hB hA hC hD, W'.read_rel_eq_of_interval _ _ _ hB' hA' hC' hD',
    hX.isometric_pair_rel_eq (c := 1) (fun b a m ↦ by simp_all) hY, ENNReal.coe_one, one_mul]

theorem join_closed {S S' T T'} (h : HasRealizationCorrespondence k₀ W W' ι S S') (h₀ : HasRealizationCorrespondence k₀ W W' ι T T') :
    HasRealizationCorrespondence k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.sup hY, ⟨le_sup_of_le_left hB, sup_le hA hD, W.read_sup_of_interval _ _ _ hB hA hC hD⟩,
    le_sup_of_le_left hB', sup_le hA' hD', W'.read_sup_of_interval _ _ _ hB' hA' hC' hD'⟩

theorem meet_closed {S S' T T'} (h : HasRealizationCorrespondence k₀ W W' ι S S') (h₀ : HasRealizationCorrespondence k₀ W W' ι T T') :
    HasRealizationCorrespondence k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.inf hY, ⟨le_inf hB hC, inf_le_of_left_le hA, W.read_inf_of_interval _ _ _ hB hA hC hD⟩,
    le_inf hB' hC', inf_le_of_left_le hA', W'.read_inf_of_interval _ _ _ hB' hA' hC' hD'⟩
end HasRealizationCorrespondence

structure InvariantSplitWitness (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace InvariantSplitWitness
variable {c₀ : Tag C} (L : InvariantSplitWitness c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := L.hA ▸ L.hB ▸ le_sup_right
theorem le' : B' ≤ A' := L.hA' ▸ L.hB' ▸ le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : HasRealizationCorrespondence k₀ W W' ι S S') :
    HasRealizationCorrespondence k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  have e := hX.map t
  simp [low_unit_eq_constraint, ← L.hB, ← L.hB'] at e
  exact ⟨_, _, e, ⟨le_sup_right, sup_le ((subspace_map_mono t hA).trans (matrix_map_pow_le t A))
    (subspace_coordinate_power_mono L.le), W.read_map_sup_lower t X hB hA⟩, le_sup_right,
    sup_le ((subspace_map_mono t hA').trans (matrix_map_pow_le t A')) (subspace_coordinate_power_mono L.le'),
    W'.read_map_sup_lower t X' hB' hA'⟩

theorem residual_correspondence_unit_top : HasRealizationCorrespondence k₀ W W' Unit ⊤ ⊤ := by
  have e := ClosedCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit ↦ k₀) (fun _ : Unit ↦ c₀)
    (Empty.elim : Empty → Tag R) (1 : Matrix Unit Unit ℚ) 0
    (1 : Matrix Unit Unit ℚ)
  simp [row_constraint_eq_top_of_isEmpty, column_span_one_eq_row_constraint, Function.comp_def, replicate_identity_const_eq_power, subspace_pow_unit_eq, subspace_map_one, low_unit_eq_constraint] at e
  rw [← L.hA, ← L.hA'] at e
  have := W.read_upper_eq_top Unit
  have := W'.read_upper_eq_top Unit
  refine ⟨_, _, e, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp_all only [subspace_pow_unit_eq, L.le, L.le', le_rfl]

theorem bottomStep (ι : Type) [Fintype ι] : HasRealizationCorrespondence k₀ W W' ι ⊥ ⊥ := by
  simpa only [subspace_map_zero] using L.map (0 : Matrix ι Unit ℚ) L.residual_correspondence_unit_top

theorem residual_correspondence_finset_sup {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, HasRealizationCorrespondence k₀ W W' ι (S j) (S' j)) : HasRealizationCorrespondence k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on <;> simp_all [L.bottomStep, HasRealizationCorrespondence.join_closed]

theorem componentwiseSubmodule (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, HasRealizationCorrespondence k₀ W W' Unit (U i) (U' i)) : HasRealizationCorrespondence k₀ W W' μ (componentwiseSubmodule q U) (componentwiseSubmodule q U') :=
  L.residual_correspondence_finset_sup _ fun i ↦ L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : HasRealizationCorrespondence k₀ W W' ι ⊤ ⊤ := by
  classical
  simpa only [column_span_one_eq_row_constraint, replicate_identity_const_eq_power, subspace_coordinate_power_top] using L.componentwiseSubmodule (1 : Matrix ι ι ℚ) fun _ ↦ L.residual_correspondence_unit_top

theorem pullbackTensorValuation (t : Matrix κ ι ℚ) {T T'} (h : HasRealizationCorrespondence k₀ W W' κ T T') :
    HasRealizationCorrespondence k₀ W W' ι (T.pullbackTensorValuation t) (T'.pullbackTensorValuation t) := by
  obtain ⟨Z, Z', integerNodeProjectiveConv, ⟨hLeftBaseLeLift, hLeftLiftLeUpper, hOtherSupportCondition⟩, hRightBaseLeLift, hRightLiftLeUpper, hRightReadEqTop⟩ := L.top ι
  obtain rfl := eq_upper_pow_of_read_eq_top W L.le hLeftBaseLeLift hLeftLiftLeUpper hOtherSupportCondition
  obtain rfl := eq_upper_pow_of_read_eq_top W' L.le' hRightBaseLeLift hRightLiftLeUpper hRightReadEqTop
  obtain ⟨Y, Y', hY, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  exact ⟨_, _, integerNodeProjectiveConv.comap t hY, ⟨le_inf hLeftBaseLeLift (matrix_map_le_iff_le_comap.1 ((matrix_map_pow_le t B).trans hB)),
    inf_le_left, W.read_inf_upper_pullback t Y hB hA⟩, le_inf hRightBaseLeLift (matrix_map_le_iff_le_comap.1
    ((matrix_map_pow_le t B').trans hB')), inf_le_left, W'.read_inf_upper_pullback t Y' hB' hA'⟩

theorem residual_correspondence_finset_inf {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, HasRealizationCorrespondence k₀ W W' ι (S j) (S' j)) : HasRealizationCorrespondence k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on <;> simp_all [L.top, HasRealizationCorrespondence.meet_closed]

theorem replicateSubspace (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, HasRealizationCorrespondence k₀ W W' Unit (K k) (K' k)) : HasRealizationCorrespondence k₀ W W' μ (replicateSubspace p K) (replicateSubspace p K') :=
  L.residual_correspondence_finset_inf _ fun k ↦ L.pullbackTensorValuation _ (h k)

theorem subspaceTensorBox {S S' T T'} (hS : HasRealizationCorrespondence k₀ W W' ι S S') (hT : HasRealizationCorrespondence k₀ W W' κ T T') :
    HasRealizationCorrespondence k₀ W W' (ι × κ) (S.subspaceTensorBox T) (S'.subspaceTensorBox T') := by
  simp [tensor_box_eq_inf_slice_constraints]
  exact (L.residual_correspondence_finset_inf _ fun _ ↦ L.pullbackTensorValuation _ hS).meet_closed (L.residual_correspondence_finset_inf _ fun _ ↦ L.pullbackTensorValuation _ hT)

theorem rank_descent_eq_card_mul {S S'} (h : HasRealizationCorrespondence k₀ W W' ι S S') : subspaceRank S = subspaceRank S' := by
  rw [subspaceRank, subspaceRank, HasRealizationCorrespondence.rank_descent_eq_card_mul L.hN h (L.bottomStep ι)]

theorem stoneBasicSet {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', HasRealizationCorrespondence k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : IsColumnSumOrKernel 𝒰 ι S) :
    ∃ S', HasRealizationCorrespondence k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit),
      (∀ k, Q (U' k)) ∧ ((∃ q, S' = TensorValuations.componentwiseSubmodule q U') ∨ ∃ p, S' = TensorValuations.replicateSubspace p U') := by
  obtain ⟨κ, _, U, hU, hS⟩ := basic_generator_eq_span_or_preimage hS
  choose U' hU' hQ using fun k ↦ (hU k).elim (h𝒰 _) (·.elim (⟨⊤, · ▸ L.residual_correspondence_unit_top, ht⟩) (⟨⊥, · ▸ L.bottomStep Unit, hb⟩))
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩
  exacts [⟨_, L.componentwiseSubmodule q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩,
    ⟨_, L.replicateSubspace p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩]
end InvariantSplitWitness

theorem digit_interval_between_base_and_sup (ρ : MatrixValueRealization r) k₀ γ c b :
    ρ.K k₀ ≤ ρ.restrictToDigitInterval k₀ γ c b ∧ ρ.restrictToDigitInterval k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ :=
  ⟨le_of_compatible_comparison .., PartitionFiltrationRays.cut_le_defining_term ρ k₀ rfl c b⟩

theorem InvariantSplitWitness.restrictToDigitInterval {γ : ℝ → C} {c : ℝ} (L : InvariantSplitWitness ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    HasRealizationCorrespondence k₀ W W' Unit (W.read Unit (ρ.restrictToDigitInterval k₀ γ c b)) (W'.read Unit (ρ'.restrictToDigitInterval k₀ γ c b)) := by
  refine ⟨_, _, closed_correspondence_digit_interval ρ ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;>
    simp only [subspace_pow_unit_eq, L.hA, L.hB, L.hA', L.hB', digit_interval_between_base_and_sup ρ k₀ γ c b, digit_interval_between_base_and_sup ρ' k₀ γ c b]

open Filter Topology

theorem rel_sup_add_rel_le_of_le_sup (M : RelativeRankSubspaceSystem.{0} ℚ) {μ} [Fintype μ] {X Y Z K : M.toSubspaceSystem.Sub μ}
    (hX : Z ≤ X ⊔ K) (hY : Z ≤ Y ⊔ K) :
    M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have e : M.rel X K = M.rel X (Z ⊔ K) + M.rel Z K := by
    rw [← M.rel_sup_right_eq X K, le_antisymm
      (sup_le_sup_left le_sup_right _) (sup_le le_sup_left (sup_le hX le_sup_right)),
      M.rel_add le_sup_right le_sup_right, M.rel_sup_right_eq, M.rel_sup_right_eq]
  rw [e, add_right_comm]
  gcongr
  calc _ ≤ _ := M.rel_triangle_bound _ (Y ⊔ K) _
    _ = M.rel X (Y ⊔ K) + M.rel Y K := by
      rw [M.rel_sup_right_eq, ← M.rel_sup_right_eq (X ⊔ Y), ← M.rel_sup_right_eq X, sup_assoc, ← sup_assoc Y,
        sup_idem]
    _ ≤ _ := by gcongr
                exact M.rel_le_rel_of_right_ge _ (sup_le hY le_sup_right)

theorem le_of_exp_mul_le_add_const {x y c} (h : ∀ v ≥ (0 : ℝ), exp v * x ≤ exp v * y + c) :
    x ≤ y := by
  by_contra hxy
  have hd : 0 < x - y := by linarith
  obtain ⟨v, hComponentIdentity, statusFlagWeight⟩ : ∃ v ≥ (0 : ℝ), v * (x - y) = |c| :=
    ⟨|c| / (x - y), by positivity, div_mul_cancel₀ _ hd.ne'⟩
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) hd.le
  grind

variable {C R C' R' : Type}

/-- A product valuation is Kronecker multiplicative when its evaluation on tensor matrices with product tags factors into the two evaluations. -/
def IsKroneckerMultiplicative (r₁ : TaggedMatrixValue C R) (r₂ : TaggedMatrixValue C' R') (r : TaggedMatrixValue (C × C') (R × R')) :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' ↦ (b k.1).mul (b' k.2)) (fun i : ι × ι' ↦ (a i.1).mul (a' i.2))
      (m ⊗ₖ m') = r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ]
  [Fintype μ'] [DecidableEq μ] [DecidableEq μ']

/-- Asserts that the valuation of an identity-augmented column matrix has the prescribed exponential dependence on the column shift. -/
def HasColumnAugmentationFormula (r : TaggedMatrixValue C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (realizeFiltration 0 fun _ ↦ r₀) (elim (realizeFiltration c a) (realizeFiltration 0 fun _ : μ ↦ c₀))
        (fromCols v 1) : ℝ) =
      (exp c - 1) * r.N (realizeFiltration 0 fun _ ↦ r₀) (realizeFiltration 0 a) v + Fintype.card μ

/-- Asserts that the valuation of an identity-augmented row matrix has the prescribed exponential dependence on the row shift. -/
def HasRowAugmentationFormula (r : TaggedMatrixValue C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (elim (realizeFiltration (-c) b) (realizeFiltration 0 fun _ : μ ↦ r₀)) (realizeFiltration 0 fun _ ↦ c₀)
        (fromRows v 1) : ℝ) =
      (exp c - 1) * r.N (realizeFiltration 0 b) (realizeFiltration 0 fun _ ↦ c₀) v + Fintype.card μ

variable {r₁ : TaggedMatrixValue C R} {r₂ : TaggedMatrixValue C' R'} {r : TaggedMatrixValue (C × C') (R × R')}

theorem IsKroneckerMultiplicative.realizeFiltration (h : IsKroneckerMultiplicative r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ)
    (b' : κ' → R') (a' : ι' → C') (m' : Matrix κ' ι' ℚ) :
    (r.N (realizeFiltration 0 fun k : κ × κ' ↦ (b k.1, b' k.2)) (realizeFiltration 0 fun i : ι × ι' ↦ (a i.1, a' i.2))
        (m ⊗ₖ m') : ℝ) =
      r₁.N (realizeFiltration 0 b) (realizeFiltration 0 a) m * r₂.N (realizeFiltration 0 b') (realizeFiltration 0 a') m' := by
  have e := h (KroneckerSubspaceGeometry.realizeFiltration 0 b) (KroneckerSubspaceGeometry.realizeFiltration 0 a) m (KroneckerSubspaceGeometry.realizeFiltration 0 b')
    (KroneckerSubspaceGeometry.realizeFiltration 0 a') m'
  simp [Tag.mul, KroneckerSubspaceGeometry.realizeFiltration] at e
  exact_mod_cast e

theorem eval_uniform_column_shift {r : TaggedMatrixValue C R} (hs : r.IsScalarShiftCompat) b a (m : Matrix κ ι ℚ)
    (c : ℝ) : (r.N b (realizeFiltration c a) m : ℝ) = exp c * r.N b (realizeFiltration 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [realizeFiltration, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {secondBaseLabel : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ)
  (v' : Matrix μ' ι' ℚ) (ρ : MatrixValueRealization r)

omit [DecidableEq μ] in
theorem tensor_image_le_right_base_sup (hb' : ∀ u j, r.IsColumnLabelDominated (u, a' j) (u, secondBaseLabel)) (h : ℝ) (k₀ : Tag (R × R')) :
    componentwiseSubmodule (v ⊗ₖ v') (ρ.U ∘ realizeFiltration h fun i ↦ (a i.1, a' i.2)) ≤
      componentwiseSubmodule (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ realizeFiltration h fun i ↦ (a i.1, secondBaseLabel)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine matrix_span_le_of_column_combinations _ _ fun ⟨i₁, i₂⟩ ↦ ⟨fun j ↦ if j.1 = i₁ then v' j.2 i₂ else 0,
    fun m ↦ by simp [Fintype.sum_prod_type, Matrix.one_apply], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₁ = i₁ := by simp_all
    exact column_le_sup_of_below ρ (hb' _ _) h k₀

omit [DecidableEq μ'] in
theorem tensor_image_le_left_base_sup (hb : ∀ i u', r.IsColumnLabelDominated (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    componentwiseSubmodule (v ⊗ₖ v') (ρ.U ∘ realizeFiltration h fun i ↦ (a i.1, a' i.2)) ≤
      componentwiseSubmodule ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ realizeFiltration h fun i ↦ (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine matrix_span_le_of_column_combinations _ _ fun ⟨i₁, i₂⟩ ↦ ⟨fun j ↦ if j.2 = i₂ then v j.1 i₁ else 0,
    fun m ↦ by
      simp [Fintype.sum_prod_type, Matrix.one_apply, mul_comm], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₂ = i₂ := by simp_all
    exact column_le_sup_of_below ρ (hb _ _) h k₀

/-- Combines two label families with base labels on the opposite factors to index the mixed tensor blocks. -/
def tensorMixedLabels (c₀ : C) (secondBaseLabel : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) :
    (ι × μ') ⊕ (μ × ι') → C × C' :=
  elim (fun i ↦ (a i.1, secondBaseLabel)) fun i ↦ (c₀, a' i.2)

theorem tensor_mixed_image_eq_sup (h : ℝ) :
    componentwiseSubmodule (fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ realizeFiltration h (tensorMixedLabels c₀ secondBaseLabel a a' μ μ')) =
      componentwiseSubmodule (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ realizeFiltration h fun i ↦ (a i.1, secondBaseLabel)) ⊔
        componentwiseSubmodule ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ realizeFiltration h fun i ↦ (c₀, a' i.2)) := by
  rw [← column_span_from_cols_eq_sup]
  congr 1
  aesop

/-- The tensor image of the augmented column matrices lies in the join of the doubly shifted, singly shifted, and base images. -/
theorem tensor_augmented_image_le_join (h : ℝ) :
    componentwiseSubmodule (fromCols v 1 ⊗ₖ fromCols v' 1) (ρ.U ∘ fun i ↦
        (elim (realizeFiltration h a) (realizeFiltration 0 fun _ : μ ↦ c₀) i.1).mul
          (elim (realizeFiltration h a') (realizeFiltration 0 fun _ : μ' ↦ secondBaseLabel) i.2)) ≤
      (componentwiseSubmodule (v ⊗ₖ v') (ρ.U ∘ realizeFiltration (h + h) fun i ↦ (a i.1, a' i.2)) ⊔
        componentwiseSubmodule (fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ realizeFiltration h (tensorMixedLabels c₀ secondBaseLabel a a' μ μ'))) ⊔
        componentwiseSubmodule ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ realizeFiltration 0 fun _ ↦ (c₀, secondBaseLabel)) := by
  refine componentwise_span_le_of_col_image_le ?_
  rintro ⟨i | u, j | u'⟩
  on_goal 4 => refine le_sup_of_le_right ?_
               convert col_image_le_componentwise_span _ _ (u, u') using 2
  on_goal 3 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert col_image_le_componentwise_span _ _ (Sum.inr (u, j)) using 2
  on_goal 2 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert col_image_le_componentwise_span _ _ (Sum.inl (i, u')) using 2
  on_goal 1 =>
    refine le_sup_of_le_left (le_sup_of_le_left ?_)
    convert col_image_le_componentwise_span _ _ (i, j) using 2
  all_goals simp [Tag.mul, realizeFiltration, tensorMixedLabels, Matrix.kroneckerMap_apply]

variable {v v'}
/-- The valuation of the concatenated tensor columns obeys inclusion-exclusion with each factor weighted by the other ambient dimension. -/
theorem eval_tensor_column_join_eq (hs : r.IsScalarShiftCompat) (hm : IsKroneckerMultiplicative r₁ r₂ r) (hp : HasColumnAugmentationFormula r₁ c₀ r₀ a v)
    (hp' : HasColumnAugmentationFormula r₂ secondBaseLabel r₀' a' v')
    (hu : (r₁.N (realizeFiltration 0 fun _ ↦ r₀) (realizeFiltration 0 fun _ ↦ c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (realizeFiltration 0 fun _ ↦ r₀') (realizeFiltration 0 fun _ ↦ secondBaseLabel) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ i u', r.IsColumnLabelDominated (a i, u') (c₀, u')) (hb' : ∀ u j, r.IsColumnLabelDominated (u, a' j) (u, secondBaseLabel)) :
    (r.N (realizeFiltration 0 fun _ ↦ (r₀, r₀')) (realizeFiltration 0 (tensorMixedLabels c₀ secondBaseLabel a a' μ μ'))
      (fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (realizeFiltration 0 fun _ ↦ r₀) (realizeFiltration 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (realizeFiltration 0 fun _ ↦ r₀') (realizeFiltration 0 a') v' -
        r₁.N (realizeFiltration 0 fun _ ↦ r₀) (realizeFiltration 0 a) v * r₂.N (realizeFiltration 0 fun _ ↦ r₀') (realizeFiltration 0 a') v' := by
  obtain ⟨ρ⟩ := OrderedMatrixValue.nonempty_matrix_value_realization r
  have hk : (realizeFiltration 0 fun _ : μ × μ' ↦ (r₀, r₀')) = fun _ ↦ (⟨(r₀, r₀'), 0⟩ : Tag (R × R')) := rfl
  have hP := hm.realizeFiltration (fun _ ↦ r₀) a v (fun _ ↦ r₀') a' v'
  have hD : ∀ c, (r.N (realizeFiltration 0 fun _ ↦ (r₀, r₀')) (realizeFiltration c fun i ↦ (a i.1, a' i.2)) (v ⊗ₖ v') : ℝ) =
      exp c *
        (r₁.N (realizeFiltration 0 fun _ ↦ r₀) (realizeFiltration 0 a) v * r₂.N (realizeFiltration 0 fun _ ↦ r₀') (realizeFiltration 0 a') v') :=
    fun c ↦ by rw [eval_uniform_column_shift hs, hP]
  have hA := hm.realizeFiltration (fun _ ↦ r₀) a v (fun _ ↦ r₀') (fun _ ↦ secondBaseLabel) (1 : Matrix μ' μ' ℚ)
  have hB := hm.realizeFiltration (fun _ ↦ r₀) (fun _ ↦ c₀) (1 : Matrix μ μ ℚ) (fun _ ↦ r₀') a' v'
  have hM := hm.realizeFiltration (fun _ ↦ r₀) (fun _ ↦ c₀) (1 : Matrix μ μ ℚ) (fun _ ↦ r₀') (fun _ ↦ secondBaseLabel)
    (1 : Matrix μ' μ' ℚ)
  have h1 := rel_sup_add_rel_le_of_le_sup ρ.M.toRelativeRankSubspaceSystem (tensor_image_le_right_base_sup v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
    (tensor_image_le_left_base_sup v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
  rw [← tensor_mixed_image_eq_sup] at h1
  simp [rel_componentwise_eq_eval, ← hk] at h1
  norm_cast at h1
  have hNormalizationStep := by simpa
  rw [hu] at hB hM
  rw [hu'] at hA hM
  refine le_antisymm (by linarith)
    ((fun x y (h : ∀ c ≥ (0 : ℝ), _ ≤ _ + x) ↦ le_of_exp_mul_le_add_const (x := x) (y := y) h) _ _
      fun c hc ↦ ?_)
  have hle : ∀ i : ι × ι',
      realizeFiltration c (fun i ↦ (a i.1, a' i.2)) i ≤ realizeFiltration (c + c) (fun i ↦ (a i.1, a' i.2)) i :=
    fun i ↦ ⟨rfl, show c ≤ c + c by linarith⟩
  have hImageLeIntermediate : componentwiseSubmodule (v ⊗ₖ v') (ρ.U ∘ realizeFiltration c fun i ↦ (a i.1, a' i.2)) ≤
      componentwiseSubmodule (v ⊗ₖ v') (ρ.U ∘ realizeFiltration (c + c) fun i ↦ (a i.1, a' i.2)) ⊔
        pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
    le_sup_of_le_left (componentwise_span_le_of_col_image_le fun i ↦
      (subspace_vector_image_mono _ (ρ.column_generator_monotone (hle i))).trans
        (col_image_le_componentwise_span (v ⊗ₖ v') (ρ.U ∘ realizeFiltration (c + c) fun i ↦ (a i.1, a' i.2)) i))
  have h3 := (ρ.M.rel_le_rel_of_left_le (tensor_augmented_image_le_join (c₀ := c₀) (secondBaseLabel := secondBaseLabel) (a := a) (a' := a') v v' ρ c)
    (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans
    ((self_le_add_right _ _).trans (rel_sup_add_rel_le_of_le_sup ρ.M.toRelativeRankSubspaceSystem (Z := ⊥) bot_le bot_le))
  have comb : ∀ {E S M D X J : ℝ≥0∞}, E ≤ S + M → S + D ≤ X + J → E + D ≤ X + J + M :=
    fun h3 h2 ↦ (add_le_add h3 le_rfl).trans (by rw [add_right_comm]
                                                 bound)
  have h4 := comb h3 (rel_sup_add_rel_le_of_le_sup ρ.M.toRelativeRankSubspaceSystem hImageLeIntermediate ((tensor_image_le_right_base_sup v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans (sup_le_sup_right
    (le_sup_left.trans (tensor_mixed_image_eq_sup (c₀ := c₀) (secondBaseLabel := secondBaseLabel) (a := a) (a' := a') v v' ρ c).ge) _)))
  simp only [rel_componentwise_eq_eval, ← hk] at h4
  norm_cast at h4
  have hLocalOperationComplexity := NNReal.coe_le_coe.mpr h4
  push_cast at hLocalOperationComplexity
  have e := hm (realizeFiltration 0 fun _ : μ ↦ r₀) (elim (realizeFiltration c a) (realizeFiltration 0 fun _ : μ ↦ c₀))
    (fromCols v 1) (realizeFiltration 0 fun _ : μ' ↦ r₀') (elim (realizeFiltration c a') (realizeFiltration 0 fun _ : μ' ↦ secondBaseLabel))
    (fromCols v' 1)
  rw [show (fun k : μ × μ' ↦ (realizeFiltration 0 (fun _ ↦ r₀) k.1).mul (realizeFiltration 0 (fun _ ↦ r₀') k.2)) =
    realizeFiltration 0 fun _ ↦ (r₀, r₀') by funext
                                             simp [Tag.mul, realizeFiltration]] at e
  rw [e, NNReal.coe_mul, hp c hc, hp' c hc, hD, hD, eval_uniform_column_shift hs _ (tensorMixedLabels _ _ a a' μ μ'), hM, exp_add] at hLocalOperationComplexity
  linarith
end join

omit [Fintype ι] in
theorem tag_mirror_comp_uniform_shift (h : ℝ) (a : ι → C) : Tag.negateInput ∘ realizeFiltration h a = realizeFiltration (-h) a := rfl

theorem eval_mirror_uniform_tags (r : TaggedMatrixValue C R) (b : κ → C) (a : ι → R) m :
    r.transpose_of_mirror.N (realizeFiltration 0 b) (realizeFiltration 0 a) m = r.N (realizeFiltration 0 a) (realizeFiltration 0 b) m.transpose := by
  rw [OrderedMatrixValue.transpose_mirror_matrix_value, tag_mirror_comp_uniform_shift, tag_mirror_comp_uniform_shift, neg_zero]

theorem IsKroneckerMultiplicative.transpose_of_mirror (h : IsKroneckerMultiplicative r₁ r₂ r) : IsKroneckerMultiplicative r₁.transpose_of_mirror r₂.transpose_of_mirror r.transpose_of_mirror := by
  unfold IsKroneckerMultiplicative
  intros
  simp [OrderedMatrixValue.transpose_mirror_matrix_value]
  rw [← h]
  congr 1 <;> funext x <;> simp [Tag.negateInput, Tag.mul, add_comm]

theorem HasRowAugmentationFormula.transpose_of_mirror {r : TaggedMatrixValue C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ}
    (h : HasRowAugmentationFormula r c₀ r₀ b v) : HasColumnAugmentationFormula r.transpose_of_mirror r₀ c₀ b v.transpose := by
  intro c hc
  simpa [OrderedMatrixValue.transpose_mirror_matrix_value, Matrix.transpose_fromCols, Sum.comp_elim, tag_mirror_comp_uniform_shift] using h c hc

theorem mirror_column_below_of_row_dominates {r : TaggedMatrixValue C R} {τ t₀ : R} (h : r.IsRowLabelDominated τ t₀) : r.transpose_of_mirror.IsColumnLabelDominated τ t₀ := by
  intro ι κ _ _ b a m t
  simp [OrderedMatrixValue.transpose_mirror_matrix_value]
  convert h (Tag.negateInput ∘ a) (Tag.negateInput ∘ b) m.transpose (-t) using 2 <;> funext o <;> cases o <;> rfl

/-- The valuation of the concatenated tensor rows obeys inclusion-exclusion with each factor weighted by the other ambient dimension. -/
theorem eval_tensor_row_join_eq {c₀ : C} {r₀ : R} {secondBaseLabel : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'}
    {p : Matrix κ μ ℚ} {p' : Matrix κ' μ' ℚ} (hs : r.IsScalarShiftCompat) (hm : IsKroneckerMultiplicative r₁ r₂ r)
    (hp : HasRowAugmentationFormula r₁ c₀ r₀ b p) (hp' : HasRowAugmentationFormula r₂ secondBaseLabel r₀' b' p')
    (hu : (r₁.N (realizeFiltration 0 fun _ ↦ r₀) (realizeFiltration 0 fun _ ↦ c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (realizeFiltration 0 fun _ ↦ r₀') (realizeFiltration 0 fun _ ↦ secondBaseLabel) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ k τ', r.IsRowLabelDominated (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.IsRowLabelDominated (τ, b' k) (τ, r₀')) :
    (r.N (realizeFiltration 0 (tensorMixedLabels r₀ r₀' b b' μ μ')) (realizeFiltration 0 fun _ ↦ (c₀, secondBaseLabel))
      (fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (realizeFiltration 0 b) (realizeFiltration 0 fun _ ↦ c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (realizeFiltration 0 b') (realizeFiltration 0 fun _ ↦ secondBaseLabel) p' -
        r₁.N (realizeFiltration 0 b) (realizeFiltration 0 fun _ ↦ c₀) p * r₂.N (realizeFiltration 0 b') (realizeFiltration 0 fun _ ↦ secondBaseLabel) p' := by
  simpa [eval_mirror_uniform_tags, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose] using eval_tensor_column_join_eq hs.transpose_of_mirror hm.transpose_of_mirror hp.transpose_of_mirror hp'.transpose_of_mirror
    (by rw [eval_mirror_uniform_tags, Matrix.transpose_one, hu]) (by rw [eval_mirror_uniform_tags, Matrix.transpose_one, hu'])
    (mirror_column_below_of_row_dominates <| hb · ·) (mirror_column_below_of_row_dominates <| hb' · ·)

variable {r₀ : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} {I : Finset BinaryIndex} (F : FiltrationCutExtension r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Recognizes the base column and columns obtained from supported filtrations with positive size. -/
def IsAdmissibleFactorColumn u := u = F.pc .inducedConstruction ∨ ∃ x b, IsSupportedValidFiltration I x ∧ 0 < filtrationWindowNorm I x ∧ u = F.sourceCutLabel x b
/-- Recognizes the base row and rows obtained from supported filtrations with positive size. -/
def IsAdmissibleFactorRow τ := τ = F.pr .inducedConstruction ∨ ∃ x b, IsSupportedValidFiltration I x ∧ 0 < filtrationWindowNorm I x ∧ τ = F.sτ x b

theorem eval_identity_eq_card_at_base (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (realizeFiltration 0 fun _ ↦ F.pr .inducedConstruction) (realizeFiltration 0 fun _ ↦ F.pc .inducedConstruction)
      (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ := by
  have h := F.eval_fromCols_one_eq (ι := Empty) (ρ := μ) Empty.elim 0 0 le_rfl fun i ↦ i.elim
  rwa [← OrderedMatrixValue.of_reindexing _ _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl _), exp_zero,
    sub_self, zero_mul, zero_add] at h

theorem eval_fromCols_one_eq [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, IsAdmissibleFactorColumn F (a i)) (v : Matrix μ ι ℚ) :
    HasColumnAugmentationFormula F.r (F.pc .inducedConstruction) (F.pr .inducedConstruction) a v :=
  fun c hc ↦ F.eval_fromCols_one_eq a v c hc ha

theorem eval_from_rows_one_eq [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, IsAdmissibleFactorRow F (b k)) (v : Matrix κ μ ℚ) :
    HasRowAugmentationFormula F.r (F.pc .inducedConstruction) (F.pr .inducedConstruction) b v :=
  fun c hc ↦ F.eval_from_rows_one_eq b v c hc hb

/-- Records scalar shift compatibility, valuation preservation, and the relations of admissible factor labels to the base labels. -/
structure ValuationFactorEmbedding {C R : Type} (r : TaggedMatrixValue C R) (hTestCont : F.C → C) (fr : F.R → R) : Prop where
  scalar_shift_compat : r.IsScalarShiftCompat
  eval_preserved_by_factor_tags : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C)
    (m : Matrix κ ι ℚ), r.N (Tag.map fr ∘ b) (Tag.map hTestCont ∘ a) m = F.r.N b a m
  below_base_of_inr : ∀ u, IsAdmissibleFactorColumn F u → r.IsColumnLabelDominated (hTestCont u) (hTestCont (F.pc .inducedConstruction))
  dom_base_of_inr : ∀ τ, IsAdmissibleFactorRow F τ → r.IsRowLabelDominated (fr τ) (fr (F.pr .inducedConstruction))

variable {F} {C R : Type} {r : TaggedMatrixValue C R} {hTestCont : F.C → C} {fr : F.R → R} {ρ : MatrixValueRealization r}

/-- Identifies residual subspaces that are extreme or admit both an admissible column image and an admissible row kernel presentation. -/
def IsResidualStepSubspace (hTestCont : F.C → C) (fr : F.R → R) {c₀ : C} {t₀} (W : HasCompatibleProfile ρ c₀ t₀)
    (U : W.N.Sub Unit) :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, IsAdmissibleFactorColumn F u ∧ IsAdmissibleFactorRow F τ ∧ U = integerMatrixSubspaceImage W (hTestCont u) ∧ U = integerMatrixKernelPart W (fr τ)

theorem zero_digit_profile_eq_indicator b : scaledGaussianTail 0 b = 0 ∨ scaledGaussianTail 0 b = 1 := by
  unfold scaledGaussianTail
  rcases le_or_gt b 0 with h | h
  · simp_all
  · simp [h.not_ge]

namespace ValuationFactorEmbedding
variable (E : ValuationFactorEmbedding F r hTestCont fr) (W : HasCompatibleProfile ρ (hTestCont (F.pc .inducedConstruction)) (fr (F.pr .inducedConstruction)))
include E

theorem gaussian_scalar_value_eq b a : r.trivialObject (b.map fr) (a.map hTestCont) = F.r.trivialObject b a :=
  congrArg _ (E.eval_preserved_by_factor_tags (fun _ : Unit ↦ b) (fun _ : Unit ↦ a) 1)

theorem residual_rank_componentwise_image {a : ι → F.C} (ha : ∀ i, IsAdmissibleFactorColumn F (a i)) (q : Matrix μ ι ℚ) :
    subspaceRank (M := W.N) (componentwiseSubmodule q fun i ↦ integerMatrixSubspaceImage W (hTestCont (a i))) =
      F.r.N (realizeFiltration 0 fun _ ↦ F.pr .inducedConstruction) (realizeFiltration 0 a) q := by
  rw [KroneckerSubspaceGeometry.residual_rank_componentwise_image (W := W) (fun i ↦ E.below_base_of_inr _ (ha i)) q]
  exact congrArg _ (E.eval_preserved_by_factor_tags (realizeFiltration 0 fun _ ↦ F.pr .inducedConstruction) (realizeFiltration 0 a) q)

theorem residual_rank_replicate_kernel [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, IsAdmissibleFactorRow F (b k)) (p : Matrix κ μ ℚ) :
    subspaceRank (M := W.N) (replicateSubspace p fun k ↦ integerMatrixKernelPart W (fr (b k))) =
      Fintype.card μ - F.r.N (realizeFiltration 0 b) (realizeFiltration 0 fun _ ↦ F.pc .inducedConstruction) p := by
  rw [KroneckerSubspaceGeometry.residual_rank_replicate_kernel (W := W) (fun k ↦ E.dom_base_of_inr _ (hb k)) p, ← eval_identity_eq_card_at_base F μ]
  exact congrArg₂ (fun s t : ℝ≥0 ↦ (s : ℝ) - t)
    (E.eval_preserved_by_factor_tags (realizeFiltration 0 fun _ ↦ F.pr .inducedConstruction) (realizeFiltration 0 fun _ ↦ F.pc .inducedConstruction) 1)
    (E.eval_preserved_by_factor_tags (realizeFiltration 0 b) (realizeFiltration 0 fun _ ↦ F.pc .inducedConstruction) p)

theorem rank_top_eq_card_mul_system_rank : subspaceRank (⊤ : W.N.Sub Unit) = 1 := by
  simpa [replicateSubspace, F.r.zero] using E.residual_rank_replicate_kernel W (b := Empty.elim) (fun k ↦ k.elim) (0 : Matrix Empty Unit ℚ)

/-- The factor paths induced by a supported filtration satisfy the Gaussian pair law with its support inner product. -/
theorem factor_path_has_gaussian_pair_law (h : HasGaussianFiltrationMatrixLaws r₀) {x : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I x) :
    HasGaussianRayModel r (fun (_ : Bool) y ↦ hTestCont (F.pc (scaleFiltrationRay x y))) (fun _ y ↦ fr (F.pr (scaleFiltrationRay x y)))
      fun _ _ ↦ filtrationInnerProd I x x := by
  obtain ⟨q, ξ, r', hF, hG, hN⟩ := h.chain I (fun _ ↦ x) (fun _ ↦ hx.1) hx.chain_compatible_self_of_supported
  refine ⟨q, ξ, r', hF, hG, fun b a m ↦ ?_⟩
  rw [← hN]
  exact (E.eval_preserved_by_factor_tags _ _ m).trans (F.agree (fun k ↦ ⟨scaleFiltrationRay x (b k).2.1, (b k).2.2⟩)
    (fun i ↦ ⟨scaleFiltrationRay x (a i).2.1, (a i).2.2⟩) m (fun _ ↦ hx.scaleFiltrationRay _) fun _ ↦ hx.scaleFiltrationRay _)

theorem read_digit_interval_is_residual_step (h : HasGaussianFiltrationMatrixLaws r₀) {x : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I x) b :
    IsResidualStepSubspace hTestCont fr W (W.read Unit
      (ρ.restrictToDigitInterval ⟨fr (F.pr .inducedConstruction), 0⟩ (fun y ↦ hTestCont (F.pc (scaleFiltrationRay x y))) 0 b)) := by
  have hI := E.factor_path_has_gaussian_pair_law h hx
  have hc : ∀ _ : Bool, hTestCont (F.pc (scaleFiltrationRay x 0)) = hTestCont (F.pc .inducedConstruction) := fun _ ↦ by simp [scaleFiltrationRay]
  have hr : ∀ _ : Bool, fr (F.pr (scaleFiltrationRay x 0)) = fr (F.pr .inducedConstruction) := fun _ ↦ by simp [scaleFiltrationRay]
  rcases (Real.sqrt_nonneg (filtrationInnerProd I x x)).eq_or_lt with hs | hs
  · obtain ⟨h1, h2⟩ := digit_interval_between_base_and_sup ρ ⟨fr (F.pr .inducedConstruction), 0⟩ (fun y ↦ hTestCont (F.pc (scaleFiltrationRay x y))) 0 b
    have hl := residual_rank_eq_rel_base W le_sup_right (S := ρ.restrictToDigitInterval _ _ 0 b) (by rwa [subspace_pow_unit_eq])
      (by simpa [scaleFiltrationRay, subspace_pow_unit_eq] using h2)
    rw [subspace_pow_unit_eq, hI.ray_cut_rel_eq_gaussian_tail hc hr ρ true, ← hs, exp_zero, one_mul] at hl
    rcases zero_digit_profile_eq_indicator b with ht | ht <;> rw [ht, ENNReal.toReal_ofReal (by norm_num)] at hl
    · exact .inl (RankedSubspaceSystem.eq_of_le_of_rank_ge bot_le (by rw [hl, RankedSubspaceSystem.subspace_rank_bot])).symm
    · exact .inr (.inl (RankedSubspaceSystem.eq_of_le_of_rank_ge le_top (by rw [hl, E.rank_top_eq_card_mul_system_rank W])))
  have hG := Real.sqrt_pos.mp hs
  have hCardinalityPos := F.source x b hx hs
  have hIndexCoverage := F.target x b hx hs
  refine .inr (.inr ⟨_, _, .inr ⟨x, b, hx, hs, rfl⟩, .inr ⟨x, b, hx, hs, rfl⟩, ?_, ?_⟩)
  · rw [← hI.source_cut_generator_sup_base_eq hc hr ρ E.scalar_shift_compat true hG ⟨E.below_base_of_inr _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy ↦ (E.gaussian_scalar_value_eq _ _).trans_le (hCardinalityPos.kill y hy), hCardinalityPos.mass.trans_eq (E.gaussian_scalar_value_eq _ _).symm⟩ 0]
    rfl
  · rw [← hI.target_cut_inf_origin_sup_base_eq hc hr ρ E.scalar_shift_compat true hG ⟨E.dom_base_of_inr _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy ↦ (E.gaussian_scalar_value_eq _ _).trans_le (hIndexCoverage.kill y hy), hIndexCoverage.mass.trans_eq (E.gaussian_scalar_value_eq _ _).symm⟩ 0]
    rfl
end ValuationFactorEmbedding

variable {W : HasCompatibleProfile ρ (hTestCont (F.pc .inducedConstruction)) (fr (F.pr .inducedConstruction))}

/-- A componentwise image of residual steps can be presented using admissible factor columns and a possibly different matrix. -/
theorem exists_componentwise_image_of_steps {U : ι → W.N.Sub Unit} (hU : ∀ i, IsResidualStepSubspace hTestCont fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, IsAdmissibleFactorColumn F (a i)) ∧
      componentwiseSubmodule q U = componentwiseSubmodule q' fun i ↦ integerMatrixSubspaceImage W (hTestCont (a i)) := by
  have : ∀ i, ∃ u v, IsAdmissibleFactorColumn F u ∧ localFiltrationBoxDefect (fun m ↦ q m i) (U i) = localFiltrationBoxDefect v (integerMatrixSubspaceImage W (hTestCont u)) := fun i ↦ by
    rcases hU i with h | h | ⟨u, -, hu, -, h, -⟩
    · exact ⟨_, 0, .inl rfl, by rw [h, localFiltrationBoxDefect, subspace_map_bot]
                                exact (subspace_map_zero _).symm⟩
    · exact ⟨_, _, .inl rfl, by rw [h, residual_image_base_eq_top]⟩
    aesop
  choose a v ha statusFlagWeight using this
  exact ⟨a, Matrix.of fun m i ↦ v i m, ha, Finset.sup_congr rfl fun i _ ↦ statusFlagWeight i⟩

/-- A replication of residual steps can be presented using admissible factor rows and a possibly different matrix. -/
theorem exists_replicate_kernel_of_steps {K : κ → W.N.Sub Unit} (hK : ∀ k, IsResidualStepSubspace hTestCont fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, IsAdmissibleFactorRow F (b k)) ∧
      replicateSubspace p K = replicateSubspace p' fun k ↦ integerMatrixKernelPart W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), IsAdmissibleFactorRow F τ ∧
      pullbackTensorValuation (fun _ m ↦ p k m) (K k) = pullbackTensorValuation (fun _ m ↦ v m) (integerMatrixKernelPart W (fr τ)) := fun k ↦ by
    rcases hK k with h | h | ⟨-, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, residual_kernel_base_eq_bot]⟩
    · exact ⟨_, 0, .inl rfl, by rw [h]
                                exact (subspace_pullback_top _).trans (subspace_pullback_zero _).symm⟩
    aesop
  choose b v hb statusFlagWeight using this
  exact ⟨b, Matrix.of fun k m ↦ v k m, hb, Finset.inf_congr rfl fun k _ ↦ statusFlagWeight k⟩

variable {r₀ : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} {I I' : Finset BinaryIndex} (w : DisjointFiltrationProductModel r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  [Fintype μ']

theorem source_left_factor_dominated {u} (hu : IsAdmissibleFactorColumn w.A u) u' :
    w.r.IsColumnLabelDominated (u, u') (w.A.pc .inducedConstruction, u') := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [column_below_refl _, w.source_left_factor_dominated x b u' hx hs]

theorem source_right_factor_dominated u {u'} (hu : IsAdmissibleFactorColumn w.B u') :
    w.r.IsColumnLabelDominated (u, u') (u, w.B.pc .inducedConstruction) := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [column_below_refl _, w.source_right_factor_dominated x b u hx hs]

theorem dom_left_factor {τ} (hτ : IsAdmissibleFactorRow w.A τ) τ' :
    w.r.IsRowLabelDominated (τ, τ') (w.A.pr .inducedConstruction, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [row_dominates_refl _, w.dom_left_factor x b τ' hx hs]

theorem dom_right_factor τ {τ'} (hτ : IsAdmissibleFactorRow w.B τ') :
    w.r.IsRowLabelDominated (τ, τ') (τ, w.B.pr .inducedConstruction) := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [row_dominates_refl _, w.dom_right_factor x b τ hx hs]

theorem eval_unit_identity_at_base {I : Finset BinaryIndex} (F : FiltrationCutExtension r₀ I) :
    F.r.N (realizeFiltration 0 fun _ ↦ F.pr .inducedConstruction) (realizeFiltration 0 fun _ ↦ F.pc .inducedConstruction)
      (1 : Matrix Unit Unit ℚ) = 1 := by
  simpa using eval_identity_eq_card_at_base F Unit

theorem left_factor_valuation_embedding :
    ValuationFactorEmbedding w.A w.r (fun u ↦ (u, w.B.pc .inducedConstruction)) fun τ ↦ (τ, w.B.pr .inducedConstruction) := by
  refine ⟨w.scalar_shift_compat, fun b a m ↦ ?_, fun u hu ↦ source_left_factor_dominated w hu _, fun τ hτ ↦ dom_left_factor w hτ _⟩
  have h := w.mul b a m (realizeFiltration 0 fun _ : Unit ↦ w.B.pr .inducedConstruction)
    (realizeFiltration 0 fun _ : Unit ↦ w.B.pc .inducedConstruction) 1
  rw [eval_unit_identity_at_base, mul_one] at h
  refine .trans ?_ ((OrderedMatrixValue.of_reindexing _ _ _ _ (Equiv.prodPUnit _).symm
    (Equiv.prodPUnit _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, realizeFiltration]

theorem right_factor_valuation_embedding :
    ValuationFactorEmbedding w.B w.r (fun u ↦ (w.A.pc .inducedConstruction, u)) fun τ ↦ (w.A.pr .inducedConstruction, τ) := by
  refine ⟨w.scalar_shift_compat, fun b a m ↦ ?_, fun u hu ↦ source_right_factor_dominated w _ hu, fun τ hτ ↦ dom_right_factor w _ hτ⟩
  have h := w.mul (realizeFiltration 0 fun _ : Unit ↦ w.A.pr .inducedConstruction) (realizeFiltration 0 fun _ : Unit ↦ w.A.pc .inducedConstruction)
    1 b a m
  rw [eval_unit_identity_at_base, one_mul] at h
  refine .trans ?_ ((OrderedMatrixValue.of_reindexing _ _ _ _ (Equiv.punitProd _).symm
    (Equiv.punitProd _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, realizeFiltration]

variable {w} {ρ : MatrixValueRealization w.r}
  (W : HasCompatibleProfile ρ (w.A.pc .inducedConstruction, w.B.pc .inducedConstruction) (w.A.pr .inducedConstruction, w.B.pr .inducedConstruction))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, IsAdmissibleFactorColumn w.A (a i)) (ha' : ∀ i, IsAdmissibleFactorColumn w.B (a' i)) (hb : ∀ k, IsAdmissibleFactorRow w.A (b k))
  (hb' : ∀ k, IsAdmissibleFactorRow w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem rank_left_factor_componentwise_image : TensorBoxRank.QuotientProduct (M := W.N) (replicateSubspace p' fun k ↦ integerMatrixKernelPart W (w.A.pr .inducedConstruction, b' k))
    (componentwiseSubmodule q fun i ↦ integerMatrixSubspaceImage W (a i, w.B.pc .inducedConstruction)) := by
  classical
  rw [TensorBoxRank.QuotientProduct, tensor_box_eq_inf_slice_constraints, left_matrix_span_eq_kronecker_span, right_matrix_preimage_eq_kronecker, residual_rank_single_image (fun i ↦ source_left_factor_dominated w (ha i.1) _)
    (fun k ↦ dom_right_factor w _ (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, (left_factor_valuation_embedding w).residual_rank_componentwise_image W ha, (right_factor_valuation_embedding w).residual_rank_replicate_kernel W hb',
    IsKroneckerMultiplicative.realizeFiltration w.mul (fun _ ↦ w.A.pr _) a q (fun _ ↦ w.B.pr _) (fun _ ↦ w.B.pc _) 1,
    IsKroneckerMultiplicative.realizeFiltration w.mul (fun _ ↦ w.A.pr _) a q b' (fun _ ↦ w.B.pc _) p', eval_identity_eq_card_at_base w.B]
  ring

include hb ha' in
theorem rank_right_factor_componentwise_image : TensorBoxRank.QuotientProduct (M := W.N) (componentwiseSubmodule q' fun i ↦ integerMatrixSubspaceImage W (w.A.pc .inducedConstruction, a' i))
    (replicateSubspace p fun k ↦ integerMatrixKernelPart W (b k, w.B.pr .inducedConstruction)) := by
  classical
  rw [TensorBoxRank.QuotientProduct, tensor_box_eq_inf_slice_constraints, left_matrix_preimage_eq_kronecker, right_matrix_span_eq_kronecker_span, inf_comm, residual_rank_single_image
    (fun i ↦ source_right_factor_dominated w _ (ha' i.2)) (fun k ↦ dom_left_factor w (hb k.1) _),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, (left_factor_valuation_embedding w).residual_rank_replicate_kernel W hb,
    (right_factor_valuation_embedding w).residual_rank_componentwise_image W ha',
    IsKroneckerMultiplicative.realizeFiltration w.mul (fun _ ↦ w.A.pr _) (fun _ ↦ w.A.pc _) 1 (fun _ ↦ w.B.pr _) a' q',
    IsKroneckerMultiplicative.realizeFiltration w.mul b (fun _ ↦ w.A.pc _) p (fun _ ↦ w.B.pr _) a' q', eval_identity_eq_card_at_base w.A]
  ring

include ha ha' in
theorem rank_left_factor_replicate_kernel : TensorBoxRank.QuotientProduct (M := W.N) (componentwiseSubmodule q' fun i ↦ integerMatrixSubspaceImage W (w.A.pc .inducedConstruction, a' i))
    (componentwiseSubmodule q fun i ↦ integerMatrixSubspaceImage W (a i, w.B.pc .inducedConstruction)) := by
  classical
  have hA : ∀ i : ι × μ', w.r.IsColumnLabelDominated (a i.1, w.B.pc .inducedConstruction) _ := fun i ↦ source_left_factor_dominated w (ha i.1) _
  have hB : ∀ i : μ × ι', w.r.IsColumnLabelDominated (w.A.pc .inducedConstruction, a' i.2) _ := fun i ↦ source_right_factor_dominated w _ (ha' i.2)
  have shift_scale_tendsto_atTop := residual_rank_componentwise_image (a := tensorMixedLabels _ _ a a' μ μ')
    (by bound)
    (fromCols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ q')) W
  have hm := RankedSubspaceSystem.subspace_rank_modular
    (componentwiseSubmodule (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i ↦ integerMatrixSubspaceImage W (a i.1, w.B.pc .inducedConstruction))
    (componentwiseSubmodule ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i ↦ integerMatrixSubspaceImage W (w.A.pc .inducedConstruction, a' i.2))
  rw [show (fun i ↦ integerMatrixSubspaceImage W (tensorMixedLabels _ _ a a' μ μ' i)) =
      elim (fun i ↦ integerMatrixSubspaceImage W (a i.1, _))
        (fun i ↦ integerMatrixSubspaceImage W (_, a' i.2)) from
      funext (by bound), column_span_from_cols_eq_sup, eval_tensor_column_join_eq w.scalar_shift_compat w.mul
      (eval_fromCols_one_eq w.A ha q) (eval_fromCols_one_eq w.B ha' q') (eval_identity_eq_card_at_base w.A μ) (eval_identity_eq_card_at_base w.B μ')
      (fun i ↦ source_left_factor_dominated w (ha i)) fun u j ↦ source_right_factor_dominated w u (ha' j)] at shift_scale_tendsto_atTop
  rw [residual_rank_componentwise_image hA _ W, residual_rank_componentwise_image hB _ W,
    IsKroneckerMultiplicative.realizeFiltration w.mul (fun _ ↦ w.A.pr _) a q (fun _ ↦ w.B.pr _) (fun _ ↦ w.B.pc _) 1,
    IsKroneckerMultiplicative.realizeFiltration w.mul (fun _ ↦ w.A.pr _) (fun _ ↦ w.A.pc _) 1 (fun _ ↦ w.B.pr _) a' q',
    eval_identity_eq_card_at_base w.A, eval_identity_eq_card_at_base w.B] at hm
  rw [TensorBoxRank.QuotientProduct, tensor_box_eq_inf_slice_constraints, left_matrix_span_eq_kronecker_span, right_matrix_span_eq_kronecker_span, (left_factor_valuation_embedding w).residual_rank_componentwise_image W ha, (right_factor_valuation_embedding w).residual_rank_componentwise_image W ha']
  linarith

include hb hb' in
theorem rank_right_factor_replicate_kernel : TensorBoxRank.QuotientProduct (M := W.N) (replicateSubspace p' fun k ↦ integerMatrixKernelPart W (w.A.pr .inducedConstruction, b' k))
    (replicateSubspace p fun k ↦ integerMatrixKernelPart W (b k, w.B.pr .inducedConstruction)) := by
  classical
  rw [TensorBoxRank.QuotientProduct, tensor_box_eq_inf_slice_constraints, left_matrix_preimage_eq_kronecker, right_matrix_preimage_eq_kronecker, ← row_constraint_from_rows_eq_inf, show elim _ _ =
      fun k ↦ integerMatrixKernelPart W (tensorMixedLabels _ _ b b' μ μ' k) from
      funext (by aesop),
    residual_rank_replicate_kernel (by
    rintro (k | k)
    exacts [dom_left_factor w (hb k.1) _, dom_right_factor w _ (hb' k.2)]), ← Matrix.one_kronecker_one,
    IsKroneckerMultiplicative.realizeFiltration w.mul (fun _ ↦ w.A.pr _) (fun _ ↦ w.A.pc _) 1 (fun _ ↦ w.B.pr _)
      (fun _ ↦ w.B.pc _) 1,
    eval_tensor_row_join_eq w.scalar_shift_compat w.mul (eval_from_rows_one_eq w.A hb p) (eval_from_rows_one_eq w.B hb' p') (eval_identity_eq_card_at_base w.A μ)
      (eval_identity_eq_card_at_base w.B μ') (fun k ↦ dom_left_factor w (hb k)) fun τ k ↦ dom_right_factor w τ (hb' k),
    (left_factor_valuation_embedding w).residual_rank_replicate_kernel W hb, (right_factor_valuation_embedding w).residual_rank_replicate_kernel W hb', eval_identity_eq_card_at_base w.A, eval_identity_eq_card_at_base w.B]
  ring

/-- Tensor boxes built from the two families of residual steps satisfy the product rank formula. -/
theorem rank_tensor_box_of_residual_steps {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, IsResidualStepSubspace (F := w.A) (fun u ↦ (u, w.B.pc .inducedConstruction))
      (fun τ ↦ (τ, w.B.pr .inducedConstruction)) W (U i))
    (hU' : ∀ i, IsResidualStepSubspace (F := w.B) (fun u ↦ (w.A.pc .inducedConstruction, u))
      (fun τ ↦ (w.A.pr .inducedConstruction, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = componentwiseSubmodule q U) ∨ ∃ p, S = replicateSubspace p U)
    (hT : (∃ q, T = componentwiseSubmodule q U') ∨ ∃ p, T = replicateSubspace p U') : TensorBoxRank.QuotientProduct (M := W.N) T S := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := exists_componentwise_image_of_steps hU q
    obtain ⟨a', q', ha', e'⟩ := exists_componentwise_image_of_steps hU' q'
    exact e ▸ e' ▸ rank_left_factor_replicate_kernel W ha ha' _ _
  · obtain ⟨a, q, ha, e⟩ := exists_componentwise_image_of_steps hU q
    obtain ⟨b', p', hb', e'⟩ := exists_replicate_kernel_of_steps hU' p'
    exact e ▸ e' ▸ rank_left_factor_componentwise_image W ha hb' _ _
  · obtain ⟨b, p, hb, e⟩ := exists_replicate_kernel_of_steps hU p
    obtain ⟨a', q', ha', e'⟩ := exists_componentwise_image_of_steps hU' q'
    exact e ▸ e' ▸ rank_right_factor_componentwise_image W ha' hb _ _
  · obtain ⟨b, p, hb, e⟩ := exists_replicate_kernel_of_steps hU p
    obtain ⟨b', p', hb', e'⟩ := exists_replicate_kernel_of_steps hU' p'
    exact e ▸ e' ▸ rank_right_factor_replicate_kernel W hb hb' _ _

/-- Pairs two partition filtrations together with proofs of support on their respective finite index sets. -/
def SupportedFiltrationPair I I' := {p : IndexedPartitionFiltration BinaryIndex × IndexedPartitionFiltration BinaryIndex // IsSupportedValidFiltration I p.1 ∧ IsSupportedValidFiltration I' p.2}

/-- Pulls the original realization back to pairs of supported filtrations through their sum. -/
def pullSumValuationModel I I' (ρ₀ : MatrixValueRealization r₀) :=
  ρ₀.pull (mapTagOrderHom fun p : SupportedFiltrationPair I I' ↦ p.1.1.add p.1.2)
    (mapTagOrderHom fun p : SupportedFiltrationPair I I' ↦ p.1.1.add p.1.2)

/-- Pulls the product realization back to pairs of supported filtrations through the two factor label maps. -/
def pullProductValuationModel (ρ : MatrixValueRealization w.r) :=
  ρ.pull (mapTagOrderHom fun p : SupportedFiltrationPair I I' ↦ (w.A.pc p.1.1, w.B.pc p.1.2))
    (mapTagOrderHom fun p : SupportedFiltrationPair I I' ↦ (w.A.pr p.1.1, w.B.pr p.1.2))

def SupportedFiltrationPair.inducedConstruction I I' : SupportedFiltrationPair I I' :=
  ⟨(.inducedConstruction, .inducedConstruction), zero_filtration_supported_valid I, zero_filtration_supported_valid I'⟩

theorem contractTransfers (ρ₀ : MatrixValueRealization r₀) (ρ : MatrixValueRealization w.r) :
    InvariantSplitWitness (ρ := pullSumValuationModel I I' ρ₀) (ρ' := pullProductValuationModel ρ) ⟨SupportedFiltrationPair.inducedConstruction I I', 0⟩ ⟨SupportedFiltrationPair.inducedConstruction I I', 0⟩
      (ρ₀.U ⟨.inducedConstruction, 0⟩ ⊔ ρ₀.K ⟨.inducedConstruction, 0⟩) (ρ₀.K ⟨.inducedConstruction, 0⟩)
      (ρ.U ⟨(w.A.pc .inducedConstruction, w.B.pc .inducedConstruction), 0⟩ ⊔
        ρ.K ⟨(w.A.pr .inducedConstruction, w.B.pr .inducedConstruction), 0⟩)
      (ρ.K ⟨(w.A.pr .inducedConstruction, w.B.pr .inducedConstruction), 0⟩) := by
  have e : IndexedPartitionFiltration.inducedConstruction.add .inducedConstruction = .inducedConstruction := (add_zeroFiltration_right _).1
  exact ⟨(congrArg (fun z ↦ ρ₀.U ⟨z, 0⟩ ⊔ ρ₀.K ⟨z, 0⟩) e).symm,
    (congrArg (fun z ↦ ρ₀.K ⟨z, 0⟩) e).symm,
    rfl, rfl, fun b a m ↦ w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m
      (fun k ↦ (b k).c.2) fun i ↦ (a i).c.2⟩

variable {ρ₀ : MatrixValueRealization r₀} (m : FiltrationRayReadout ρ₀)

/-- Residual reads of paired digit intervals correspond when the sum of the paired paths gives the original filtration path. -/
theorem digit_interval_read_correspondence {x : IndexedPartitionFiltration BinaryIndex} (hx : x.ShiftedLatticeFiltration) (γ : ℝ → SupportedFiltrationPair I I') (h₀ : γ 0 = SupportedFiltrationPair.inducedConstruction I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = scaleFiltrationRay x y) b :
    HasRealizationCorrespondence (ρ := pullSumValuationModel I I' ρ₀) (ρ' := pullProductValuationModel ρ) ⟨SupportedFiltrationPair.inducedConstruction I I', 0⟩ m.W W Unit
      ((m.F x).step b)
      (W.read Unit (ρ.restrictToDigitInterval ⟨(w.A.pr .inducedConstruction, w.B.pr .inducedConstruction), 0⟩
        (fun y ↦ (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have e : (pullSumValuationModel I I' ρ₀).restrictToDigitInterval ⟨SupportedFiltrationPair.inducedConstruction I I', 0⟩ γ 0 b = filtrationRayCut ρ₀ x 0 b := by
    rw [filtrationRayCut, ← funext hγ, ← (add_zeroFiltration_right IndexedPartitionFiltration.inducedConstruction).1]
    rfl
  rw [m.step x hx b, ← e]
  exact InvariantSplitWitness.restrictToDigitInterval (ρ := pullSumValuationModel I I' ρ₀) (ρ' := pullProductValuationModel ρ) (by rw [h₀]
                                                                                                                                   exact contractTransfers ρ₀ ρ) b

/-- A subspace generated by left-supported steps has a corresponding subspace in the split residual system. -/
theorem exists_left_residual_correspondent (h : HasGaussianFiltrationMatrixLaws r₀) {S : m.W.N.Sub μ} (hS : IsColumnSumOrKernel (supportedStepSet IndexedPartitionFiltration.ShiftedLatticeFiltration m.F I) μ S) :
    ∃ S' : W.N.Sub μ, HasRealizationCorrespondence (ρ := pullSumValuationModel I I' ρ₀) (ρ' := pullProductValuationModel ρ) ⟨SupportedFiltrationPair.inducedConstruction I I', 0⟩
      m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, IsResidualStepSubspace (F := w.A) (fun u ↦ (u, w.B.pc .inducedConstruction))
          (fun τ ↦ (τ, w.B.pr .inducedConstruction)) W (U k)) ∧
        ((∃ q, S' = componentwiseSubmodule q U) ∨ ∃ p, S' = replicateSubspace p U) := by
  refine (contractTransfers ρ₀ ρ).stoneBasicSet (.inr (.inl rfl)) (.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, digit_interval_read_correspondence W m hx (fun y ↦ ⟨(scaleFiltrationRay x y, .inducedConstruction),
    IsSupportedValidFiltration.scaleFiltrationRay ⟨hx, hI⟩ y, zero_filtration_supported_valid I'⟩) (Subtype.ext (by simp
    [SupportedFiltrationPair.inducedConstruction, scaleFiltrationRay])) (fun y ↦ (add_zeroFiltration_right _).1) b,
    (left_factor_valuation_embedding w).read_digit_interval_is_residual_step W h ⟨hx, hI⟩ b⟩

/-- A subspace generated by right-supported steps has a corresponding subspace in the split residual system. -/
theorem exists_right_residual_correspondent (h : HasGaussianFiltrationMatrixLaws r₀) {T : m.W.N.Sub μ} (hT : IsColumnSumOrKernel (supportedStepSet IndexedPartitionFiltration.ShiftedLatticeFiltration m.F I') μ T) :
    ∃ T' : W.N.Sub μ, HasRealizationCorrespondence (ρ := pullSumValuationModel I I' ρ₀) (ρ' := pullProductValuationModel ρ) ⟨SupportedFiltrationPair.inducedConstruction I I', 0⟩
      m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, IsResidualStepSubspace (F := w.B) (fun u ↦ (w.A.pc .inducedConstruction, u))
          (fun τ ↦ (w.A.pr .inducedConstruction, τ)) W (U k)) ∧
        ((∃ q, T' = componentwiseSubmodule q U) ∨ ∃ p, T' = replicateSubspace p U) := by
  refine (contractTransfers ρ₀ ρ).stoneBasicSet (.inr (.inl rfl)) (.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, digit_interval_read_correspondence W m hx (fun y ↦ ⟨(.inducedConstruction, scaleFiltrationRay x y), zero_filtration_supported_valid I,
    IsSupportedValidFiltration.scaleFiltrationRay ⟨hx, hI⟩ y⟩) (Subtype.ext (by simp
    [SupportedFiltrationPair.inducedConstruction, scaleFiltrationRay])) (fun y ↦ (add_zeroFiltration_right _).2) b,
    (right_factor_valuation_embedding w).read_digit_interval_is_residual_step W h ⟨hx, hI⟩ b⟩

end Shukta.TensorValuations.KroneckerSubspaceGeometry
open Finset Filter Topology
open scoped NNReal ENNReal
namespace Shukta.TensorValuations
variable {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)}

open KroneckerSubspaceGeometry in
/-- Subspaces generated on disjoint supports have tensor-box rank equal to the product of their ranks. -/
theorem rank_tensor_box_of_disjoint_supports (h : HasGaussianFiltrationMatrixLaws r) {ρ : MatrixValueRealization r} (m : FiltrationRayReadout ρ) {I I' : Finset BinaryIndex}
    (w : DisjointFiltrationProductModel r I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    S T
    (hS : IsColumnSumOrKernel (supportedStepSet IndexedPartitionFiltration.ShiftedLatticeFiltration m.F I) ι S) (hT : IsColumnSumOrKernel (supportedStepSet IndexedPartitionFiltration.ShiftedLatticeFiltration m.F I') κ T) :
    TensorBoxRank.QuotientProduct (M := m.W.N) T S := by
  obtain ⟨ρ'⟩ := OrderedMatrixValue.nonempty_matrix_value_realization w.r
  have L := contractTransfers (w := w) ρ ρ'
  have hfin (a b) : ρ'.M.rel (ρ'.U a ⊔ ρ'.K b) (ρ'.K b) ≠ ⊤ := by
    have := ρ'.M.rel_map 1 (ρ'.U a) (ρ'.K b)
    simp_all [MatrixValueRealization.rel_generator_constraint_eq_scalar]
  obtain ⟨W⟩ := exists_lattice_sup_representative _ _ _ L.le' (hfin _ _)
  obtain ⟨S', hExtendedConstraint, _, _, U, hU, hS'⟩ := exists_left_residual_correspondent W m h hS
  obtain ⟨T', hCorrespondenceTransfer, _, _, U', hU', hT'⟩ := exists_right_residual_correspondent W m h hT
  rw [TensorBoxRank.QuotientProduct, L.rank_descent_eq_card_mul (L.subspaceTensorBox hExtendedConstraint hCorrespondenceTransfer), L.rank_descent_eq_card_mul hExtendedConstraint, L.rank_descent_eq_card_mul hCorrespondenceTransfer]
  exact rank_tensor_box_of_residual_steps W hU hU' hS' hT'

theorem lift_limit_has_indep_prod (h : HasGaussianFiltrationMatrixLaws r) {ρ : MatrixValueRealization r} (m : FiltrationRayReadout ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (DisjointFiltrationProductModel r I I')) : HasIndependentSupports IndexedPartitionFiltration.ShiftedLatticeFiltration m.F :=
  fun I I' hd ↦ tensor_rank_mul_of_generator_tests _ _ (rank_tensor_box_of_disjoint_supports h m (w I I' hd).some)

end Shukta.TensorValuations
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace Shukta.TensorValuations.RelativeSubspaceGeometry

section real
variable {f : ℝ → ℝ} {a : ℝ}

theorem integral_mul_exp_linear a p q :
    ∫ β in p..q, a * exp (a * β) = exp (a * q) - exp (a * p) := by
  simp

theorem interval_integrable_exp_mul_antitone (hf : Antitone f) a p q :
    IntervalIntegrable (fun β ↦ a * exp (a * β) * f β) volume p q :=
  hf.intervalIntegrable.continuousOn_mul (by fun_prop)

private theorem exp_mul_antitone_interval_bounds (hf : Antitone f) (ha : 0 < a) {p q} (h : p ≤ q) :
    (exp (a * q) - exp (a * p)) * f q ≤ ∫ β in p..q, a * exp (a * β) * f β ∧
      ∫ β in p..q, a * exp (a * β) * f β ≤ (exp (a * q) - exp (a * p)) * f p := by
  rw [← integral_mul_exp_linear, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  exact ⟨intervalIntegral.integral_mono_on h (Continuous.intervalIntegrable (by fun_prop) _ _)
    (interval_integrable_exp_mul_antitone hf a p q)
    fun β hβ ↦ mul_le_mul_of_nonneg_left (hf hβ.2) (mul_nonneg ha.le (exp_pos _).le),
    intervalIntegral.integral_mono_on h (interval_integrable_exp_mul_antitone hf a p q)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    fun β hβ ↦ mul_le_mul_of_nonneg_left (hf hβ.1) (mul_nonneg ha.le (exp_pos _).le)⟩

/-- The weighted value at an endpoint is bounded by the integral of the exponential density over the preceding half-line. -/
theorem exp_mul_antitone_le_integral_Iic (hf : Antitone f) (ha : 0 < a)
    (hi : Integrable fun β ↦ a * exp (a * β) * f β) q :
    exp (a * q) * f q ≤ ∫ β in Iic q, a * exp (a * β) * f β := by
  rw [← show ∫ β in Iic q, a * exp (a * β) * f q = exp (a * q) * f q by
    rw [integral_mul_const, integral_const_mul, integral_exp_mul_Iic ha]
    field_simp]
  refine setIntegral_mono_on (((integrableOn_exp_mul_Iic ha q).const_mul a).mul_const _)
    hi.integrableOn measurableSet_Iic fun β hβ ↦ mul_le_mul_of_nonneg_left (hf hβ) (mul_nonneg ha.le (exp_pos _).le)
end real

variable {M : CompleteRelativeRankSystem.{0} ℚ} {σ : Type} [Fintype σ]

/-- Records the nesting, envelope, and exponential relative-rank formulas for a two-parameter subspace family. -/
structure ExponentialRankFamily (K : M.toSubspaceSystem.Sub σ) (S : ℝ → ℝ → M.toSubspaceSystem.Sub σ) (P : ℝ → M.toSubspaceSystem.Sub σ)
    (f : ℝ → ℝ) : Prop where
  bot_le : ∀ β c, K ≤ S β c
  mono : ∀ {β β' c c'}, β' ≤ β → c ≤ c' → S β c ≤ S β' c'
  envelope_monotone : Monotone P
  le : ∀ β c, S β c ≤ P c
  anti : Antitone f
  nonneg : ∀ β, 0 ≤ f β
  rel : ∀ β c, M.rel (S β c) K = ofReal (exp c * f β)
  pure : ∀ β {c c'}, c' ≤ c →
    M.rel (S β c) (P c') = ofReal ((exp c - exp c') * f β)

namespace ExponentialRankFamily
variable {K : M.toSubspaceSystem.Sub σ} {S : ℝ → ℝ → M.toSubspaceSystem.Sub σ} {P : ℝ → M.toSubspaceSystem.Sub σ} {f}
  (h : ExponentialRankFamily K S P f) {a : ℝ}
include h

private theorem pair_weight_nonneg (ha : 0 < a) β : 0 ≤ a * exp (a * β) * f β :=
  mul_nonneg (mul_nonneg ha.le (exp_pos _).le) (h.nonneg β)

theorem partition_sup_trans_step {T} {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c' ≤ c)
    (h₁ : S β' c' ≤ T) (h₂ : T ≤ P c') :
    M.rel (T ⊔ S β c) K = ofReal ((exp c - exp c') * f β) + M.rel T K := by
  have e := M.rel_add (h.bot_le β c') (h.mono le_rfl hc)
  rw [h.rel, h.rel, show exp c * f β = (exp c - exp c') * f β + exp c' * f β
    by ring, ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hc)) (h.nonneg β))
    (mul_nonneg (exp_pos _).le (h.nonneg β))] at e
  rw [M.rel_add ((h.bot_le β' c').trans h₁) le_sup_left, M.rel_sup_left_eq,
    le_antisymm ((M.rel_le_rel_of_right_ge _ ((h.mono hβ le_rfl).trans h₁)).trans_eq ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e).symm)
      ((h.pure β hc).symm.trans_le (M.rel_le_rel_of_right_ge _ h₂))]

theorem exists_mesh_with_increment_bound (ha : 0 < a) {V} (hV : ∀ β, S β (a * β) ≤ V) p {δ}
    (hδ : 0 ≤ δ) (n : ℕ) :
    ∃ T, S (p + n * δ - δ) (a * (p + n * δ - δ)) ≤ T ∧ T ≤ P (a * (p + n * δ - δ)) ∧ T ≤ V ∧
      ofReal (exp (-(a * δ)) * ∫ β in p..p + n * δ, a * exp (a * β) * f β) ≤
        M.rel T K := by
  induction n with
  | zero => exact ⟨_, le_rfl, h.le _ _, hV _, by simp⟩
  | succ n ih =>
    obtain ⟨T, h₁, h₂, h₃, h₄⟩ := ih
    have hxy := sub_le_self (p + n * δ) hδ
    have hLinearScaleLe := mul_le_mul_of_nonneg_left hxy ha.le
    rw [show p + ((n + 1 : ℕ) : ℝ) * δ - δ = p + n * δ by grind,
      show p + ((n + 1 : ℕ) : ℝ) * δ = p + n * δ + δ by grind]
    refine ⟨T ⊔ S (p + n * δ) (a * (p + n * δ)), le_sup_right,
      sup_le (h₂.trans (h.envelope_monotone hLinearScaleLe)) (h.le _ _), sup_le h₃ (hV _), ?_⟩
    rw [h.partition_sup_trans_step hxy hLinearScaleLe h₁ h₂, ← intervalIntegral.integral_add_adjacent_intervals
      (interval_integrable_exp_mul_antitone h.anti a _ _) (interval_integrable_exp_mul_antitone h.anti a _ _)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl h₄))
    have key := mul_le_mul_of_nonneg_left (exp_mul_antitone_interval_bounds h.anti ha
      (le_add_of_nonneg_right hδ : p + n * δ ≤ _)).2 (exp_pos (-(a * δ))).le
    rw [← mul_assoc, mul_sub, ← exp_add, ← exp_add,
      show -(a * δ) + a * (p + n * δ + δ) = a * (p + n * δ) by ring,
      show -(a * δ) + a * (p + n * δ) = a * (p + n * δ - δ) by ring] at key
    linarith

theorem integral_bound_of_weak_limit {V : M.toSubspaceSystem.Sub σ} (ha : 0 < a) (hV : ∀ β, S β (a * β) ≤ V) {v}
    (statusFlagWeight : 0 ≤ v) (hrel : M.rel V K = ofReal v) {p q} (hpq : p ≤ q) :
    ∫ β in p..q, a * exp (a * β) * f β ≤ v := by
  have ht := (((tendsto_const_div_atTop_nhds_zero_nat (q - p)).const_mul a).neg.rexp).mul_const
    (∫ β in p..q, a * exp (a * β) * f β)
  simp at ht
  refine le_of_tendsto ht (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  obtain ⟨T, -, -, hT, hle⟩ := h.exists_mesh_with_increment_bound ha hV p (div_nonneg (sub_nonneg.2 hpq) n.cast_nonneg) n
  rw [show p + n * ((q - p) / n) = q by
    field_simp
    ring] at hle
  exact (ENNReal.ofReal_le_ofReal_iff statusFlagWeight).1
    (hle.trans ((M.rel_le_rel_of_left_le hT K).trans hrel.le))

/-- A finite-rank diagonal upper bound makes the exponential rank density integrable and bounds its integral. -/
theorem integral_exp_rank_le_of_diagonal_le {V : M.toSubspaceSystem.Sub σ} (ha : 0 < a) (hV : ∀ β, S β (a * β) ≤ V) {v}
    (statusFlagWeight : 0 ≤ v) (hrel : M.rel V K = ofReal v) :
    (Integrable fun β ↦ a * exp (a * β) * f β) ∧
      ∫ β, a * exp (a * β) * f β ≤ v := by
  have hb (n : ℕ) :=
    h.integral_bound_of_weak_limit ha hV statusFlagWeight hrel (neg_le_self n.cast_nonneg)
  have hlo : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hi :=
    integrable_of_intervalIntegral_norm_bounded v
      (fun n ↦ (interval_integrable_exp_mul_antitone h.anti a _ _).1)
      hlo tendsto_natCast_atTop_atTop (.of_forall fun n ↦ by simpa only [Real.norm_of_nonneg (h.pair_weight_nonneg ha _)] using hb n)
  exact ⟨hi, le_of_tendsto'
    (intervalIntegral_tendsto_integral hi hlo tendsto_natCast_atTop_atTop) hb⟩

/-- The relative rank of a finite diagonal join is bounded by the exponential integral up to its largest included parameter. -/
theorem rel_finset_sup_le_integral_Iic (ha : 0 < a) (hi : Integrable fun β ↦ a * exp (a * β) * f β)
    (B : Finset ℝ) : ∀ b, (∀ β ∈ B, β ≤ b) → M.rel ((B.sup fun β ↦ S β (a * β)) ⊔ S b (a * b)) K ≤
      ofReal (∫ β in Iic b, a * exp (a * β) * f β) := by
  refine induction_on_max B (fun b _ ↦ ?_) fun m s hs ih b hb ↦ ?_
  · simpa only [sup_empty, bot_sup_eq, h.rel] using
      ENNReal.ofReal_le_ofReal (exp_mul_antitone_le_integral_Iic h.anti ha hi b)
  have hmb := hb m (mem_insert_self m s)
  rw [sup_insert, sup_comm (S m (a * m)), h.partition_sup_trans_step hmb (mul_le_mul_of_nonneg_left hmb ha.le) le_sup_right (sup_le (Finset.sup_le
    fun x hx ↦ (h.le _ _).trans (h.envelope_monotone (mul_le_mul_of_nonneg_left (hs x hx).le ha.le)))
    (h.le _ _))]
  refine (add_le_add (ENNReal.ofReal_le_ofReal (exp_mul_antitone_interval_bounds h.anti ha hmb).1)
    (ih m fun x hx ↦ (hs x hx).le)).trans_eq ?_
  rw [← ENNReal.ofReal_add (intervalIntegral.integral_nonneg hmb fun β _ ↦ h.pair_weight_nonneg ha β)
    (setIntegral_nonneg measurableSet_Iic fun β _ ↦ h.pair_weight_nonneg ha β),
    ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
    sub_add_cancel]

theorem rel_sup_sup_le (ha : 0 < a) (hi : Integrable fun β ↦ a * exp (a * β) * f β)
    (B : Finset ℝ) : M.rel ((B.sup fun β ↦ S β (a * β)) ⊔ K) K ≤
      ofReal (∫ β, a * exp (a * β) * f β) := by
  obtain ⟨b, hb⟩ := B.bddAbove
  refine (M.rel_le_rel_of_left_le (sup_le_sup_left (h.bot_le b _) _) K).trans
    ((h.rel_finset_sup_le_integral_Iic ha hi B b hb).trans (ENNReal.ofReal_le_ofReal (setIntegral_le_integral hi (.of_forall (h.pair_weight_nonneg ha)))))

/-- When finite diagonal joins approximate the upper subspace in relative rank, its rank equals the integral of the exponential density. -/
theorem rel_eq_integral_of_diagonal_spanning {V : M.toSubspaceSystem.Sub σ} (ha : 0 < a) (hV : ∀ β, S β (a * β) ≤ V) {v}
    (statusFlagWeight : 0 ≤ v) (hrel : M.rel V K = ofReal v)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B : Finset ℝ, M.rel V ((B.sup fun β ↦ S β (a * β)) ⊔ K) ≤ ε) :
    (Integrable fun β ↦ a * exp (a * β) * f β) ∧ v = ∫ β, a * exp (a * β) * f β := by
  obtain ⟨hi, hle⟩ := h.integral_exp_rank_le_of_diagonal_le ha hV statusFlagWeight hrel
  refine ⟨hi, le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hle⟩
  obtain ⟨B, hB⟩ := span _ (ENNReal.ofReal_pos.2 hε)
  have h0 : 0 ≤ ∫ β, a * exp (a * β) * f β := integral_nonneg (h.pair_weight_nonneg ha)
  rw [← ENNReal.ofReal_le_ofReal_iff (by linarith), ENNReal.ofReal_add h0 hε.le, ← hrel, add_comm]
  exact (M.rel_triangle_bound V _ K).trans (add_le_add hB (h.rel_sup_sup_le ha hi B))

end ExponentialRankFamily
end Shukta.TensorValuations.RelativeSubspaceGeometry
end
end
@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.RelativeSubspaceGeometry
open SubspaceSystem SubspaceSystem.Sub

variable {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} {I : Finset BinaryIndex} {A : FiltrationCutExtension r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

private theorem projected_column_path_zero y (_ : Bool) : A.pc (scaleFiltrationRay y 0) = A.pc .inducedConstruction := by
  rw [ray_origin_eq_base]

private theorem projGloballyFixed y (_ : Bool) : A.pr (scaleFiltrationRay y 0) = A.pr .inducedConstruction := by
  rw [ray_origin_eq_base]

theorem factor_path_has_gaussian_pair_law (h : HasGaussianFiltrationMatrixLaws r) (A : FiltrationCutExtension r I) {x : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I x) :
    HasGaussianRayModel A.r (fun (_ : Bool) y ↦ A.pc (scaleFiltrationRay x y)) (fun _ y ↦ A.pr (scaleFiltrationRay x y))
      fun _ _ ↦ filtrationInnerProd I x x :=
  let ⟨q, ξ, r', hF, hg, hN⟩ := h.chain I (fun _ ↦ x) (fun _ ↦ hx.1) hx.chain_compatible_self_of_supported
  ⟨q, ξ, r', hF, hg, fun b a m ↦ by
    rw [← hN]
    exact A.agree (fun k ↦ ⟨scaleFiltrationRay x (b k).2.1, (b k).2.2⟩) (fun i ↦ ⟨scaleFiltrationRay x (a i).2.1, (a i).2.2⟩)
      m (fun _ ↦ hx.scaleFiltrationRay _) fun _ ↦ hx.scaleFiltrationRay _⟩

/-- Returns the kernel subspace at the distinguished row and zero shift. -/
abbrev baseKernelStep (ρ : MatrixValueRealization A.r) : ρ.Sub Unit := ρ.K ⟨A.pr .inducedConstruction, 0⟩
/-- Returns the column subspace at the distinguished column label and the given scale. -/
abbrev baseColumnAtScale (ρ : MatrixValueRealization A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc .inducedConstruction, c⟩
abbrev comparator_cons_one_eq_max (ρ : MatrixValueRealization A.r) (x : IndexedPartitionFiltration BinaryIndex) c b :=
  ρ.restrictToDigitInterval ⟨A.pr .inducedConstruction, 0⟩ (fun y ↦ A.pc (scaleFiltrationRay x y)) c b
/-- Recognizes the base column or a cut column from a supported filtration of positive size. -/
def IsSupportedCutColumn (A : FiltrationCutExtension r I) u :=
  u = A.pc .inducedConstruction ∨ ∃ x b, IsSupportedValidFiltration I x ∧ 0 < filtrationWindowNorm I x ∧ u = A.sourceCutLabel x b

theorem zero_digit_profile_eq_indicator b : scaledGaussianTail 0 b = if b ≤ 0 then 1 else 0 := by
  unfold scaledGaussianTail
  split_ifs <;> simp [*]

variable (ρ : MatrixValueRealization A.r)

theorem digit_cut_le_base_column_sup (x : IndexedPartitionFiltration BinaryIndex) (c b : ℝ) : comparator_cons_one_eq_max ρ x c b ≤ baseColumnAtScale ρ c ⊔ baseKernelStep ρ :=
  PartitionFiltrationRays.cut_le_defining_term ρ _ (projected_column_path_zero x true) c b

/-- A supported digit cut is either a tagged column joined with the base at every scale or the base itself at every scale. -/
theorem digit_cut_eq_tagged_sup_or_base (h : HasGaussianFiltrationMatrixLaws r) {x : IndexedPartitionFiltration BinaryIndex} (hx : IsSupportedValidFiltration I x) b :
    (∃ u, IsSupportedCutColumn A u ∧ ∀ c, comparator_cons_one_eq_max ρ x c b = ρ.U ⟨u, c⟩ ⊔ baseKernelStep ρ) ∨ ∀ c, comparator_cons_one_eq_max ρ x c b = baseKernelStep ρ := by
  have hF := factor_path_has_gaussian_pair_law h A hx
  rcases lt_or_ge 0 (filtrationWindowNorm I x) with hs | hs
  · exact .inl ⟨A.sourceCutLabel x b, .inr ⟨x, b, hx, hs, rfl⟩, fun c ↦
      (hF.source_cut_generator_sup_base_eq (projected_column_path_zero x) (projGloballyFixed x) ρ A.scalar_shift_compat true (Real.sqrt_pos.1 hs) (A.source x b hx hs)
        c).symm⟩
  have h0 : √(filtrationInnerProd I x x) = 0 := le_antisymm hs (Real.sqrt_nonneg _)
  have hrel := fun c ↦ hF.ray_cut_rel_eq_gaussian_tail (projected_column_path_zero x) (projGloballyFixed x) ρ true c b
  by_cases hb : b ≤ 0 <;> simp only [h0, zero_digit_profile_eq_indicator, hb, ↓reduceIte] at hrel
  · refine .inl ⟨_, .inl rfl, fun c ↦
      le_antisymm (digit_cut_le_base_column_sup ρ x c b) (ρ.M.strict ?_)⟩
    have hU : ρ.M.rel (baseColumnAtScale ρ c ⊔ baseKernelStep ρ) (baseKernelStep ρ) = ofReal (exp c) := by
      rw [RelativeRankSubspaceSystem.rel_sup_right_eq, MatrixValueRealization.rel_generator_constraint_eq_scalar]
      congr 1
      simpa [ray_origin_eq_base] using hF.gaussian_scalar_value_eq (projected_column_path_zero x) (projGloballyFixed x) true le_rfl c 0
    have := ρ.M.rel_add (le_of_compatible_comparison ρ _ _ c b) (digit_cut_le_base_column_sup ρ x c b)
    simp_all
  · exact .inr fun c ↦ le_antisymm
      (ρ.M.strict (by simp_all)) (le_of_compatible_comparison ρ _ _ c b)

omit [DecidableEq σ] in
theorem exists_small_box_defect (h : HasGaussianFiltrationMatrixLaws r) {x} (hx : IsSupportedValidFiltration I x) b v :
    ∃ u w, IsSupportedCutColumn A u ∧ ∀ c, localFiltrationBoxDefect v (comparator_cons_one_eq_max ρ x c b) ⊔ pow σ (baseKernelStep ρ) =
      localFiltrationBoxDefect w (ρ.U ⟨u, c⟩) ⊔ pow σ (baseKernelStep ρ) := by
  rcases digit_cut_eq_tagged_sup_or_base ρ h hx b with ⟨u, hu, he⟩ | he
  · exact ⟨u, v, hu, fun c ↦ by rw [he, vector_image_sup, sup_assoc, sup_eq_right.2 (vector_image_le_coordinate_pow v _)]⟩
  · exact ⟨_, fun _ ↦ 0, .inl rfl, fun c ↦ by
      rw [he, sup_eq_right.2 (vector_image_le_coordinate_pow v _), zero_vector_image_eq_bot, bot_sup_eq]⟩

theorem rel_componentwise_eq_eval {C R : Type} [Preorder C] [Preorder R] {r : OrderedMatrixValue C R} (ρ : MatrixValueRealization r) k
    (a : ι → C) (w : Matrix σ ι ℚ) :
    ρ.M.rel (componentwiseSubmodule w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ ↦ k) a w := by
  rw [RelativeRankSubspaceSystem.rel_sup_right_eq, ← replicate_identity_const_eq_power]
  exact (ρ.rel_eq a (fun _ ↦ k) 1 w).trans (by simp)

def sumCopyFamily (ρ : MatrixValueRealization A.r) σ [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (baseColumnAtScale ρ c ⊔ baseKernelStep ρ)

/-- Forms the componentwise matrix image of uniformly shifted columns and joins it with the replicated base kernel. -/
def taggedMatrixImageWithBase (ρ : MatrixValueRealization A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  componentwiseSubmodule w (ρ.U ∘ fun i ↦ ⟨u i, c⟩) ⊔ pow σ (baseKernelStep ρ)

section taggedMatrixImageWithBase
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

/-- The relative rank of the tagged matrix image is the zero-shift valuation multiplied by the exponential of the common column shift. -/
theorem rel_tagged_image_eq_exp_mul_eval (c : ℝ) : ρ.M.rel (taggedMatrixImageWithBase ρ u w c) (pow σ (baseKernelStep ρ)) =
    ofReal
      (exp c * A.r.N (fun _ : σ ↦ ⟨A.pr .inducedConstruction, 0⟩) (fun i ↦ ⟨u i, 0⟩) w) := by
  have := A.scalar_shift_compat.col (fun _ : σ ↦ ⟨A.pr .inducedConstruction, 0⟩) (fun i ↦ ⟨u i, 0⟩) w c
  simp [Function.comp_def, Tag.up] at this
  rw [taggedMatrixImageWithBase, rel_componentwise_eq_eval, ← this, ENNReal.ofReal_coe_nnreal]

/-- Joining a tagged matrix image with a lower envelope adds the full envelope rank and retains the exponential rank increment above it. -/
theorem rel_tagged_image_sup_envelope (hu : ∀ i, IsSupportedCutColumn A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (taggedMatrixImageWithBase ρ u w c ⊔ sumCopyFamily ρ σ c') (pow σ (baseKernelStep ρ)) =
      ofReal ((exp c - exp c') *
        A.r.N (fun _ : σ ↦ ⟨A.pr .inducedConstruction, 0⟩) (fun i ↦ ⟨u i, 0⟩) w +
          exp c' * Fintype.card σ) := by
  have e : taggedMatrixImageWithBase ρ u w c ⊔ sumCopyFamily ρ σ c' = componentwiseSubmodule (fromCols w 1)
      (ρ.U ∘ elim (fun i ↦ ⟨u i, c⟩) fun _ : σ ↦ ⟨A.pc .inducedConstruction, c'⟩) ⊔ pow σ (baseKernelStep ρ) := by
    rw [Sum.comp_elim, column_span_from_cols_eq_sup, taggedMatrixImageWithBase, sumCopyFamily, subspace_coordinate_power_sup, sup_sup_sup_comm, sup_idem]
    congr 2
    exact (column_span_one_eq_row_constraint _).symm
  have hs := A.scalar_shift_compat.col (fun _ : σ ↦ ⟨A.pr .inducedConstruction, 0⟩)
    (elim (fun i ↦ (⟨u i, c - c'⟩ : Tag A.C)) fun _ : σ ↦ ⟨A.pc .inducedConstruction, 0⟩)
    (fromCols w 1) c'
  rw [A.eval_fromCols_one_eq u w (c - c') (sub_nonneg.2 hc) hu, Sum.comp_elim] at hs
  simp [Function.comp_def, Tag.up, sub_add_cancel] at hs
  rw [e, rel_componentwise_eq_eval, ← ENNReal.ofReal_coe_nnreal, hs,
    show exp c = exp (c - c') * exp c' by rw [← exp_add, sub_add_cancel]]
  field_simp
end taggedMatrixImageWithBase

variable (v : Matrix σ ι ℚ) (x : ι → IndexedPartitionFiltration BinaryIndex) (β₀ : ι → ℝ)

def binomialLayer (β c : ℝ) : ρ.Sub σ := (componentwiseSubmodule v fun i ↦ comparator_cons_one_eq_max ρ (x i) c (β - β₀ i)) ⊔ pow σ (baseKernelStep ρ)

/-- Gives the real relative rank of the digit-cut matrix subspace at zero scale as a function of the threshold. -/
def digitCutRankProfile (β : ℝ) : ℝ := (ρ.M.rel (binomialLayer ρ v x β₀ β 0) (pow σ (baseKernelStep ρ))).toReal

omit [DecidableEq σ] in
theorem cut_subspace_mono_of_bounds {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') :
    binomialLayer ρ v x β₀ β c ≤ binomialLayer ρ v x β₀ β' c' :=
  sup_le_sup_right (componentwise_span_mono v fun _ ↦ ρ.restriction_mono_parameters _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem centered_val_inf_le_map (β c : ℝ) : binomialLayer ρ v x β₀ β c ≤ sumCopyFamily ρ σ c :=
  sup_le (componentwise_span_le_power v fun _ ↦ digit_cut_le_base_column_sup ρ _ c _) (subspace_coordinate_power_mono le_sup_right)

variable {x}

omit [DecidableEq σ] in
/-- At any fixed threshold, all scales of the cut family share a single admissible column and matrix presentation. -/
theorem exists_tagged_image_eq_cut_family (h : HasGaussianFiltrationMatrixLaws r) (hx : ∀ i, IsSupportedValidFiltration I (x i)) (β : ℝ) :
    ∃ (u : ι → A.C) (w : Matrix σ ι ℚ), (∀ i, IsSupportedCutColumn A (u i)) ∧
      ∀ c, binomialLayer ρ v x β₀ β c = taggedMatrixImageWithBase ρ u w c := by
  choose u w hu he using fun i ↦ exists_small_box_defect ρ h (hx i) (β - β₀ i) fun m ↦ v m i
  exact ⟨u, fun m i ↦ w i m, hu, fun c ↦ componentwise_span_sup_congr fun i ↦ he i c⟩

/-- Supported input filtrations give an exponential rank family for the matrix cut subspaces and their zero-scale rank profile. -/
theorem exponential_rank_family_of_support (h : HasGaussianFiltrationMatrixLaws r) (hx : ∀ i, IsSupportedValidFiltration I (x i)) :
    ExponentialRankFamily (pow σ (baseKernelStep ρ)) (binomialLayer ρ v x β₀) (sumCopyFamily ρ σ) (digitCutRankProfile ρ v x β₀) := by
  have hrel : ∀ β c, ρ.M.rel (binomialLayer ρ v x β₀ β c) (pow σ (baseKernelStep ρ)) =
      ofReal (exp c * digitCutRankProfile ρ v x β₀ β) := fun β c ↦ by
    obtain ⟨u, w, -, he⟩ := exists_tagged_image_eq_cut_family ρ v β₀ h hx β
    simp [digitCutRankProfile, he, rel_tagged_image_eq_exp_mul_eval, exp_zero, one_mul, ENNReal.ofReal_coe_nnreal]
  refine ⟨fun _ _ ↦ le_sup_right, cut_subspace_mono_of_bounds ρ v x β₀, fun c c' hc ↦
      subspace_coordinate_power_mono (sup_le_sup_right (ρ.column_generator_monotone (a := ⟨_, c⟩) (b := ⟨_, c'⟩) ⟨rfl, hc⟩) _),
    centered_val_inf_le_map ρ v x β₀, fun a b hab ↦ ENNReal.toReal_mono (by simp_all)
      (ρ.M.rel_le_rel_of_left_le (cut_subspace_mono_of_bounds ρ v x β₀ hab le_rfl) _), fun _ ↦ ENNReal.toReal_nonneg,
    hrel, fun β {c c'} hc ↦ ?_⟩
  obtain ⟨u, w, hu, he⟩ := exists_tagged_image_eq_cut_family ρ v β₀ h hx β
  have h2 := rel_tagged_image_sup_envelope ρ u w hu (le_refl c')
  rw [sub_self, zero_mul, zero_add,
    sup_eq_right.2 ((he c').symm.trans_le (centered_val_inf_le_map ρ v x β₀ β c'))] at h2
  have h3 := ρ.M.rel_add (A := taggedMatrixImageWithBase ρ u w c ⊔ sumCopyFamily ρ σ c') (B := sumCopyFamily ρ σ c')
    (subspace_coordinate_power_mono le_sup_right) le_sup_right
  rw [rel_tagged_image_sup_envelope ρ u w hu hc, RelativeRankSubspaceSystem.rel_sup_right_eq, ← he, h2,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hc)) (NNReal.coe_nonneg _))
      (by positivity)] at h3
  rw [digitCutRankProfile, he 0, rel_tagged_image_eq_exp_mul_eval, exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toReal]
  simp_all

def imageUnderEmbedding (ρ : MatrixValueRealization A.r) (v : Matrix σ ι ℚ) (x : ι → IndexedPartitionFiltration BinaryIndex) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  componentwiseSubmodule v (ρ.U ∘ fun i ↦ ⟨A.pc (scaleFiltrationRay (x i) a), a * β₀ i⟩) ⊔ pow σ (baseKernelStep ρ)

omit [DecidableEq σ] in
theorem diagonal_cut_le_embedded_image {a : ℝ} (ha : 0 < a) (β : ℝ) :
    binomialLayer ρ v x β₀ β (a * β) ≤ imageUnderEmbedding ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ ↦ ?_) le_sup_right
  have h1 := cut_le_defining_term ρ ⟨A.pr .inducedConstruction, 0⟩ (fun y ↦ A.pc (scaleFiltrationRay (x i) y)) (a * β) (β - β₀ i) ha.le
  rw [mul_sub, sub_sub_cancel] at h1
  exact (subspace_vector_image_mono _ h1).trans ((vector_image_sup_le_sup_power _ _ _).trans (sup_le_sup_right (col_image_le_componentwise_span v (ρ.U ∘ fun i ↦ (⟨A.pc (scaleFiltrationRay (x i) a), a * β₀ i⟩ : Tag A.C)) i) _))

omit [DecidableEq σ] in
/-- A finite join of diagonal cuts and the base approximates the embedded image to any positive relative-rank tolerance. -/
theorem exists_finset_diagonal_rank_approx (h : HasGaussianFiltrationMatrixLaws r) (hx : ∀ i, IsSupportedValidFiltration I (x i)) {a : ℝ} (ha : 0 < a) {ε}
    (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (imageUnderEmbedding ρ v x β₀ a)
      ((B.sup fun β ↦ binomialLayer ρ v x β₀ β (a * β)) ⊔ pow σ (baseKernelStep ρ)) ≤ ε := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i ↦
    (factor_path_has_gaussian_pair_law h A (hx i)).exists_finite_ray_cuts_approx (projected_column_path_zero (x i)) (projGloballyFixed (x i)) ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i ↦ (B i).image (β₀ i + ·), (rel_sup_le_add_rel _ _ _ _).trans
    (add_le_of_le_of_nonpos ((relative_rank_matrix_span_le_sum _ v _ _ fun i ↦ (vector_image_sup_le_sup_power _ _ _).trans
      (sup_le ?_ le_sup_right)).trans ((sum_le_sum fun i _ ↦ hB i).trans
        ((ENNReal.sum_le_tsum _).trans hsum.le))) (ρ.M.rel_eq_zero_of_le le_sup_right).le)⟩
  refine sup_induction (p := fun Y ↦ localFiltrationBoxDefect (fun m ↦ v m i) Y ≤ _)
    ((vector_image_le_coordinate_pow _ _).trans ((subspace_coordinate_power_mono bot_le).trans le_sup_right))
    (fun _ h₁ _ h₂ ↦ (vector_image_sup _ _ _).trans_le (sup_le h₁ h₂)) fun b hb ↦ ?_
  have := col_image_le_componentwise_span v (fun j ↦ comparator_cons_one_eq_max ρ (x j) (a * (β₀ i + b)) (β₀ i + b - β₀ j)) i
  simp at this
  simp only [← mul_add]
  exact this.trans (le_sup_left.trans ((le_sup (f := fun β ↦ binomialLayer ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ hb⟩)).trans le_sup_left))

theorem term_eq_contraction_sum (h : HasGaussianFiltrationMatrixLaws r) (hx : ∀ i, IsSupportedValidFiltration I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β ↦ a * exp (a * β) * digitCutRankProfile ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ ↦ ⟨A.pr .inducedConstruction, 0⟩) (fun i ↦ ⟨A.pc (scaleFiltrationRay (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * exp (a * β) * digitCutRankProfile ρ v x β₀ β :=
  (exponential_rank_family_of_support ρ v β₀ h hx).rel_eq_integral_of_diagonal_spanning ha (diagonal_cut_le_embedded_image ρ v β₀ ha) (NNReal.coe_nonneg _)
    (by rw [imageUnderEmbedding, rel_componentwise_eq_eval, ENNReal.ofReal_coe_nnreal]) fun _ ↦ exists_finset_diagonal_rank_approx ρ v β₀ h hx ha

end Shukta.TensorValuations.RelativeSubspaceGeometry
open scoped NNReal ENNReal
namespace Shukta.TensorValuations.RelativeSubspaceGeometry
open SubspaceSystem SubspaceSystem.Sub

variable {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} {I : Finset BinaryIndex} {A : FiltrationCutExtension r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

/-- Passing to the supported factor preserves the base-relative rank of the matrix image formed from digit cuts. -/
theorem rel_supported_cut_image_eq (ρ : MatrixValueRealization r) (ρ' : MatrixValueRealization A.r) v {x : ι → IndexedPartitionFiltration BinaryIndex}
    (hx : ∀ i, IsSupportedValidFiltration I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((componentwiseSubmodule v fun i ↦ comparator_cons_one_eq_max ρ' (x i) 0 (b i)) ⊔ pow σ (baseKernelStep ρ'))
      (pow σ (baseKernelStep ρ')) =
      ρ.M.rel ((componentwiseSubmodule v fun i ↦ filtrationRayCut ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨.inducedConstruction, 0⟩))
        (pow σ (ρ.K ⟨.inducedConstruction, 0⟩)) := by
  let val := mapTagOrderHom (Subtype.val (p := IsSupportedValidFiltration I))
  let k₀ : Tag (Subtype (IsSupportedValidFiltration I)) := ⟨⟨_, zero_filtration_supported_valid I⟩, 0⟩
  have eq_of_matching_invariants := MatrixValueRealization.ClosedCorrespondence.isometric_pair_rel_eq (c := 1) (fun b a m ↦ (A.agree (val ∘ b) (val ∘ a) m
    (fun k ↦ (b k).c.2) fun i ↦ (a i).c.2).trans (one_mul _).symm)
    (closed_correspondence_matrix_span v fun i ↦ (ρ.pull val val).closed_correspondence_digit_interval (ρ'.pull (mapTagOrderHom fun y : Subtype (IsSupportedValidFiltration I) ↦ A.pc y) (mapTagOrderHom fun y : Subtype (IsSupportedValidFiltration I) ↦ A.pr y)) k₀
      (fun y ↦ ⟨scaleFiltrationRay (x i) y, (hx i).scaleFiltrationRay y⟩) 0 (b i)) (closed_correspondence_base_power k₀)
  aesop

/-- The rank of the shifted matrix span in the realization equals the digit-cut rank profile in the supported factor. -/
theorem rank_matrix_span_eq_cut_profile {ρ : MatrixValueRealization r} (m : FiltrationRayReadout ρ) (ρ' : MatrixValueRealization A.r) (v : Matrix σ ι ℤ)
    {x : ι → IndexedPartitionFiltration BinaryIndex}
    (hx : ∀ i, IsSupportedValidFiltration I (x i)) β₀ β :
    subspaceRank (matrixSpanSubspace v fun i ↦ (m.F (x i)).step (β - β₀ i)) =
      digitCutRankProfile ρ' (v.map (↑)) x β₀ β := by
  simp [m.step _ (hx _).1]
  rw [rank_read_matrix_span_eq_relative m.W le_sup_right v (fun i ↦ le_of_compatible_comparison ρ _ _ _ _) fun i ↦ PartitionFiltrationRays.cut_le_defining_term ρ _ (ray_origin_eq_base _) _ _,
    digitCutRankProfile, binomialLayer, rel_supported_cut_image_eq ρ ρ' _ hx]

end Shukta.TensorValuations.RelativeSubspaceGeometry
end
end
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.RelativeSubspaceGeometry
open SubspaceSystem SubspaceSystem.Sub

theorem integrableOn_step_rank_deficit {L} [NormalizedCompleteValuedLattice L] (x : ValuedFiltration L) c :
    IntegrableOn (fun a ↦ totalValuation L - val (x.step a)) (Iio c) := by
  have hmono : Monotone fun a ↦ totalValuation L - val (x.step a) := fun a b h ↦
    sub_le_sub_left (ValuedFiltration.val_le_val_of_le (x.anti h)) _
  refine IntegrableOn.mono_set (IntegrableOn.union ?_
      ((hmono.monotoneOn _).integrableOn_isCompact isCompact_Icc))
    fun a ha ↦ (lt_or_ge a (-1)).imp id fun h ↦ ⟨h, ha.le⟩
  refine Integrable.mono' (x.integrable_neg_valuation_deficit.mono_set (Iio_subset_Iio (by norm_num))).norm
    hmono.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with a (ha : a < -1)
  rw [norm_mul]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith

/-- Identity pivot columns bound the matrix span rank deficit by the sum of the corresponding input deficits. -/
theorem rank_deficit_le_pivot_deficit_sum {M : RankedSubspaceSystem.{0} ℚ} {σ κ : Type} [Fintype σ] [DecidableEq σ] (v : Matrix σ κ ℤ)
    (U : κ → M.Sub Unit) (e : σ → κ) (he : ∀ j j', v j' (e j) = if j' = j then 1 else 0) :
    subspaceRank (⊤ : M.Sub σ) - subspaceRank (matrixSpanSubspace v U) ≤ ∑ j, (M.totalValuation - subspaceRank (U (e j))) := by
  have hj : ∀ j, M.totalValuation - subspaceRank (U (e j)) = (M.rel ⊤ (U (e j))).toReal :=
    fun j ↦ (RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le le_top).symm
  simp_rw [hj, ← RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le (le_top : matrixSpanSubspace v U ≤ ⊤),
    ← ENNReal.toReal_sum fun _ _ ↦ RankedSubspaceSystem.relative_rank_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ ↦ RankedSubspaceSystem.relative_rank_ne_top _ _) ?_
  rw [show (⊤ : M.Sub σ) = componentwiseSubmodule (1 : Matrix σ σ ℚ) fun _ ↦ ⊤ by
    rw [column_span_one_eq_row_constraint, subspace_coordinate_power_top]]
  refine relative_rank_matrix_span_le_sum _ 1 _ _ fun j ↦ ?_
  rw [matrixSpanSubspace]
  convert le_iSup (fun i ↦ localFiltrationBoxDefect (fun j' ↦ ((v j' i : ℤ) : ℚ)) (U i)) (e j) using 2
  aesop

section real
variable {f : ℝ → ℝ} {m : ℝ}

/-- The exponential density for a constant negative-half-line baseline is integrable and has mass equal to that constant after scaling. -/
theorem integral_exp_negative_baseline {a} (ha : 0 < a) m :
    (Integrable fun β ↦ exp (a * β) * if β < 0 then m else 0) ∧
      a * ∫ β, (exp (a * β) * if β < 0 then m else 0) = m := by
  have h : (fun β ↦ exp (a * β) * if β < 0 then m else 0) =
      (Iio 0).indicator fun β ↦ m * exp (a * β) := by
    funext β
    by_cases hβ : β < 0 <;> simp [indicator, hβ, mul_comm]
  rw [h, integrable_indicator_iff measurableSet_Iio, integral_indicator measurableSet_Iio,
    integral_const_mul, ← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic ha, mul_zero,
    exp_zero]
  exact ⟨((integrableOn_exp_mul_Iic ha 0).mono_set Iio_subset_Iic_self).const_mul m,
    by field_simp⟩

theorem tendsto_sqrt_increment_log_count (hf : Measurable f) (h₀ : ∀ β, 0 ≤ f β) (hm : ∀ β, f β ≤ m)
    (high : Integrable fun β ↦ exp β * f β) (low : IntegrableOn (fun β ↦ m - f β) (Iio 0)) :
    Tendsto (fun L : ℕ ↦ ∫ β, exp (1 / L * β) * (f β - if β < 0 then m else 0)) atTop
      (𝓝 (∫ β, (f β - if β < 0 then m else 0))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun β ↦ exp β * f β + (Iio 0).indicator (fun β ↦ m - f β) β)
    (.of_forall fun L ↦ ((measurable_const.mul measurable_id).exp.mul
      (hf.sub (Measurable.ite measurableSet_Iio measurable_const
        measurable_const))).aestronglyMeasurable)
    (.of_forall fun L ↦ .of_forall fun β ↦ ?_)
    (high.add ((integrable_indicator_iff measurableSet_Iio).2 low))
    (.of_forall fun β ↦ ?_)
  · by_cases hβ : β < 0
    · simp only [hβ, if_true, indicator, mem_Iio, norm_mul, Real.norm_eq_abs, Real.abs_exp,
        abs_of_nonpos (sub_nonpos.2 (hm β))]
      have h1 : exp (1 / L * β) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hβ.le)
      nlinarith [exp_pos β, h₀ β, hm β]
    · simp only [hβ, if_false, indicator, mem_Iio, sub_zero, add_zero, norm_mul, Real.norm_eq_abs,
        Real.abs_exp, abs_of_nonneg (h₀ β)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_of_le_one_left (not_lt.1 hβ) ((one_div _).trans_le (Nat.cast_inv_le_one L)))) (h₀ β)
  · convert ((tendsto_one_div_atTop_nhds_zero_nat.mul_const β).rexp.mul_const
      (f β - if β < 0 then m else 0)) using 2
    simp

/-- The normalized logarithmic increment along a convergent sequence tends to the limit of that sequence when the baseline is positive. -/
theorem tendsto_scaled_log_increment {J : ℕ → ℝ} {J₀} (hm : 0 < m) (shift_scale_tendsto_atTop : Tendsto J atTop (𝓝 J₀)) :
    Tendsto (fun L : ℕ ↦ m * (L * (log (m + 1 / L * J L) - log m))) atTop (𝓝 J₀) := by
  have h0 : Tendsto (fun L : ℕ ↦ 1 / (L : ℝ) * J L) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.mul shift_scale_tendsto_atTop
  have hg : Tendsto (fun L : ℕ ↦ (L : ℝ) * (1 / L * J L / m)) atTop (𝓝 (J₀ / m)) :=
    (shift_scale_tendsto_atTop.div_const m).congr' <| (eventually_ne_atTop 0).mono fun L hL ↦ by
      field_simp
  have := (Real.tendsto_nat_mul_log_one_add_of_tendsto hg).const_mul m
  rw [mul_div_cancel₀ _ hm.ne'] at this
  refine this.congr' ?_
  filter_upwards [h0.eventually (lt_mem_nhds (neg_lt_zero.2 hm))] with L hL
  rw [← Real.log_div (ne_of_gt (by linarith)) hm.ne', add_div, div_self hm.ne']

/-- The rescaled logarithm of the exponential profile converges to the integral of the profile centered by its negative-half-line baseline. -/
theorem tendsto_log_exp_profile_integral {V : ℝ → ℝ} (hf : Measurable f) (h₀ : ∀ β, 0 ≤ f β) (hm : ∀ β, f β ≤ m)
    (hV : ∀ a > 0, (Integrable fun β ↦ exp (a * β) * f β) ∧
      V a = ∫ β, a * exp (a * β) * f β)
    (low : IntegrableOn (fun β ↦ m - f β) (Iio 0)) :
    Tendsto (fun L : ℕ ↦ m * (L * (log (V (1 / L)) - log m))) atTop
      (𝓝 (∫ β, (f β - if β < 0 then m else 0))) := by
  rcases ((h₀ 0).trans (hm 0)).eq_or_lt with rfl | hpos
  · simp [fun β ↦ le_antisymm (hm β) (h₀ β)]
  have key : ∀ a > 0, V a = m + a * ∫ β, exp (a * β) * (f β - if β < 0 then m else 0) := by
    intro a ha
    obtain ⟨hi, statusFlagWeight⟩ := hV a ha
    obtain ⟨hw, hw'⟩ := integral_exp_negative_baseline ha m
    simp_rw [mul_sub]
    rw [integral_sub hi hw, statusFlagWeight, mul_sub, hw']
    simp_rw [mul_assoc, integral_const_mul]
    ring
  refine (tendsto_scaled_log_increment hpos (tendsto_sqrt_increment_log_count hf h₀ hm (by simpa using (hV 1 one_pos).1) low)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [key _ (by positivity)]
end real

end Shukta.TensorValuations.RelativeSubspaceGeometry
open Finset Filter Topology
open scoped NNReal ENNReal
namespace Shukta.TensorValuations
open MeasureTheory
variable {r : TaggedMatrixValue (IndexedPartitionFiltration BinaryIndex) (IndexedPartitionFiltration BinaryIndex)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

/-- For admissible inputs, matrix valuation is the Laplace integral of the realized rank profile, and the exponentially weighted profile is integrable. -/
theorem matrix_eval_eq_rank_laplace_integral (h : HasGaussianFiltrationMatrixLaws r) {ρ : MatrixValueRealization r} (m : FiltrationRayReadout ρ) {I : Finset BinaryIndex}
    (A : FiltrationCutExtension r I) (s : FiltrationMatrixInput BinaryIndex σ κ) (hs : s.IsAdmissibleInput (IsSupportedValidFiltration I)) {a} (ha : 0 < a) :
    IntegrableOn
      (fun β ↦ exp (a * β) * subspaceRank (matrixSpanSubspace s.v fun i ↦ (m.F (s.x i)).step (β - s.β i)))
      univ ∧
    filtrationRayMatrixValue r s a = ∫ β, a * exp (a * β) *
      subspaceRank (matrixSpanSubspace s.v fun i ↦ (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := OrderedMatrixValue.nonempty_matrix_value_realization A.r
  have hx := hs.1
  obtain ⟨hi, statusFlagWeight⟩ := RelativeSubspaceGeometry.term_eq_contraction_sum ρ' (s.v.map (↑)) s.β h hx ha
  simp only [RelativeSubspaceGeometry.rank_matrix_span_eq_cut_profile m ρ' s.v hx]
  refine ⟨integrableOn_univ.2 ?_, ?_⟩
  · simpa [← mul_assoc, ha.ne'] using hi.const_mul a⁻¹
  · rwa [filtrationRayMatrixValue, ← A.agree (fun _ : σ ↦ (⟨IndexedPartitionFiltration.inducedConstruction, 0⟩ : Tag (IndexedPartitionFiltration BinaryIndex)))
      (fun i ↦ ⟨scaleFiltrationRay (s.x i) a, a * s.β i⟩) _ (fun _ ↦ zero_filtration_supported_valid I) fun i ↦ (hx i).scaleFiltrationRay a]

/-- The rescaled log matrix evaluation converges to the integral degree functional of the realized filtration input. -/
theorem tendsto_matrix_log_eval_to_degree (h : HasGaussianFiltrationMatrixLaws r) {ρ : MatrixValueRealization r} (m : FiltrationRayReadout ρ) {I : Finset BinaryIndex}
    (A : FiltrationCutExtension r I) (s : FiltrationMatrixInput BinaryIndex σ κ) (hs : s.IsAdmissibleInput (IsSupportedValidFiltration I)) :
    Tendsto (fun L : ℕ ↦ (Fintype.card σ : ℝ) *
        (L * (Real.log (filtrationRayMatrixValue r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (integralDegreeFunctional m.F s)) := by
  set f := fun β ↦ subspaceRank (matrixSpanSubspace s.v fun i ↦ (m.F (s.x i)).step (β - s.β i)) with hf
  have anti : Antitone f := fun b b' hb ↦ RankedSubspaceSystem.subspace_rank_mono <| iSup_mono fun i ↦
    SubspaceSystem.Sub.subspace_vector_image_mono _ ((m.F _).anti (by linarith))
  have top : subspaceRank (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, h.totalValuation m, mul_one]
  have shift (x : m.W.N.F) (t : ℝ) :
      IntegrableOn (fun β ↦ m.W.N.totalValuation - subspaceRank (x.step (β - t))) (Iio 0) := by
    refine (integrable_indicator_iff measurableSet_Iio).1
      ((((RelativeSubspaceGeometry.integrableOn_step_rank_deficit x (-t)).integrable_indicator
      measurableSet_Iio).comp_sub_right t).congr (.of_forall fun β ↦ ?_))
    simp [indicator, sub_lt_iff_lt_add, neg_add_cancel]
    rfl
  choose e he using hs.2
  have low : IntegrableOn (fun β ↦ (Fintype.card σ : ℝ) - f β) (Iio 0) := by
    refine Integrable.mono'
      (integrable_finsetSum univ fun j _ ↦ shift (m.F (s.x (e j))) (s.β (e j)))
      (measurable_const.sub anti.measurable).aestronglyMeasurable (.of_forall fun β ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (top ▸ RankedSubspaceSystem.subspace_rank_mono le_top)), ← top]
    exact RelativeSubspaceGeometry.rank_deficit_le_pivot_deficit_sum s.v _ e he
  convert RelativeSubspaceGeometry.tendsto_log_exp_profile_integral anti.measurable (fun β ↦ RankedSubspaceSystem.subspace_rank_nonneg _)
    (fun β ↦ top ▸ RankedSubspaceSystem.subspace_rank_mono le_top) (fun a ha ↦ (matrix_eval_eq_rank_laplace_integral h m A s hs ha).imp_left
      integrableOn_univ.1) low using 2
  simp [integralDegreeFunctional, Finite.of_fintype, dite_true]
  congr!

end Shukta.TensorValuations
end
end
end
end

section
section
@[expose] public section

open Finset Filter Topology

namespace Shukta

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

/-- The valuation satisfies the distance bound for every specification present in the option. -/
def HasOptionalDistanceBound (O : Option ThresholdClass) (F : TensorValuation P) := ∀ O' ∈ O, F.dist_bound_of_difference_entropy O'

private theorem HasOptionalDistanceBound.pullbackTensorValuation {Q : Type} {O} {F : TensorValuation P} (hF : F.HasOptionalDistanceBound O)
    (f : Q → P) : (F.pullbackTensorValuation f).HasOptionalDistanceBound O :=
  fun O' h ↦ dist_bound_of_difference_entropy.pullbackTensorValuation (hF O' h) f

/-- The extension preserves the original valuation and any optional constraint while bounding distances by the weighted average of the pullback distances. -/
private theorem exists_average_dist_extension {Z Ω : Type} [Fintype Ω] {O} (hF : F.HasOptionalDistanceBound O)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.HasOptionalDistanceBound O ∧ G.pullbackTensorValuation Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  obtain ⟨G, hG, hValuationComparison, hle⟩ : ∃ G : TensorValuation (P ⊕ Z), G.HasOptionalDistanceBound O ∧ G.pullbackTensorValuation Sum.inl = F ∧
      ∀ x, G.val x ≤ ∑ ω, w ω * (F.pullbackTensorValuation (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.exists_extension_le_weighted_sum w hw hw1 σ).imp fun _ h ↦ ⟨by simp [HasOptionalDistanceBound], h⟩
    | some O => exact (F.exists_average_val_extension O (hF O rfl) w hw hw1 σ).imp fun _ h ↦
        ⟨fun _ e ↦ by simp_all, h.2⟩
  refine ⟨G, hG, hValuationComparison, fun a b ↦
    (div_le_div_of_nonneg_right (hle _) (Real.log_nonneg one_le_two)).trans_eq ?_⟩
  rw [sum_div]
  exact sum_congr rfl fun ω _ ↦ (mul_div_assoc _ _ _).trans (congrArg (w ω * ·) (F.comap_d_eq _ a b))

private noncomputable def symmetricPairLaw (N : ℕ) (ω : Fin N) (z : P × P × ℝ) :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem roundedScaleBound {N : ℕ} (hN : 0 < N) {r} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := by simp_all
  have hk : ⌈r * N⌉₊ ≤ N := by simp_all
  refine ⟨⌈r * N⌉₊ / N, ?_, ?_, fun a b ↦ ?_⟩
  · rw [le_div_iff₀ hN']
    bound
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (by simp_all)).le
  · rw [← mul_sum, sum_ite, sum_const, sum_const,
      Nat.eq_sub_of_add_eq' (card_filter_add_card_filter_not _), Fin.card_filter_val_lt,
      card_univ, Fintype.card_fin, min_eq_right hk, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk]
    field_simp

private def baseTower : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

/-- Assigns zero cost to existing points and the distance between endpoints to each interpolation request. -/
private noncomputable def interpolationAnchorCost : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z ↦ F.d z.1 z.2.1

private theorem sample_dist_le_anchor_cost (N : ℕ) (ω : Fin N) a :
    F.d (baseTower a) (Sum.elim id (symmetricPairLaw N ω) a) ≤ F.interpolationAnchorCost a := by
  rcases a with p | z <;> simp [baseTower, interpolationAnchorCost, symmetricPairLaw, F.tensor_distance_self]
  split_ifs <;> simp [F.tensor_distance_self, F.tensor_distance_nonneg]

/-- A finite averaging construction extends the valuation with rounded endpoint bounds and a uniform bound through the anchors. -/
private theorem exists_rounded_geodesic_extension {O : Option ThresholdClass} (hF : F.HasOptionalDistanceBound O) {N : ℕ}
    (hN : 0 < N) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.HasOptionalDistanceBound O ∧ G.pullbackTensorValuation Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.interpolationAnchorCost a + F.d (baseTower a) (baseTower b) + F.interpolationAnchorCost b) ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧
          G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := by simp_all
  have hsum : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by
    simp [hN'.ne']
  obtain ⟨G, hG, hValuationComparison, hOriginalTagsValid⟩ :=
    F.exists_average_dist_extension hF (fun _ : Fin N ↦ (1 / N : ℝ)) (fun _ ↦ by positivity) hsum (symmetricPairLaw N)
  refine ⟨G, hG, hValuationComparison, fun a b ↦ (hOriginalTagsValid a b).trans ?_, fun p q r hr ↦ ?_⟩
  · refine (sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (by rw [← sum_mul, hsum, one_mul])
    have h1 := F.sample_dist_le_anchor_cost N ω a
    rw [F.tensor_distance_comm] at h1
    linarith [F.sample_dist_le_anchor_cost N ω b,
      F.valuation_dist_triangle (Sum.elim id (symmetricPairLaw N ω) a) (baseTower a) (Sum.elim id (symmetricPairLaw N ω) b),
      F.valuation_dist_triangle (baseTower a) (baseTower b) (Sum.elim id (symmetricPairLaw N ω) b)]
  obtain ⟨s, hrs, hsr, hs⟩ := roundedScaleBound hN hr
  have hd := F.tensor_distance_nonneg p q
  refine ⟨(hOriginalTagsValid _ _).trans ?_, (hOriginalTagsValid _ _).trans ?_⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, symmetricPairLaw, apply_ite (F.d p), apply_ite F.d,
      ite_apply, hs, F.tensor_distance_self, mul_zero, add_zero, zero_add]
  exacts [mul_le_mul_of_nonneg_right hsr hd, mul_le_mul_of_nonneg_right (by linarith) hd]

open Sum in
/-- The valuation extends to all requested interpolants with exact distances to their two endpoints. -/
theorem exists_exact_segment_extension (O : Option ThresholdClass) (hF : F.HasOptionalDistanceBound O) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.HasOptionalDistanceBound O ∧ G.pullbackTensorValuation inl = F ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧
        G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG hValuationComparison hLiftedVectorProperties hRoundedEndpointBounds using
    fun n : ℕ ↦ F.exists_rounded_geodesic_extension hF (by omega : 0 < n + 1)
  obtain ⟨L, hL, hLimitPreservesConstraint⟩ :=
    exists_ultralimit_of_bounded_dist (hyperfilter ℕ) G fun a b ↦ ⟨_, .of_forall fun n ↦ hLiftedVectorProperties n a b⟩
  have hLimitPullbackEq : L.pullbackTensorValuation inl = F := ext <| funext fun x ↦
    tendsto_nhds_unique (hL _) (tendsto_const_nhds.congr fun n ↦ by rw [← hValuationComparison n]
                                                                    rfl)
  refine ⟨L, fun O' h ↦ hLimitPreservesConstraint O' (.of_forall fun n ↦ hG n O' h), hLimitPullbackEq, fun p q r hr ↦ ?_⟩
  have hTorsionOrPointwiseSum : L.d (.inl p) (.inl q) = F.d p q := by aesop
  have h1 := le_of_tendsto_of_tendsto' (tendsto_d_of_tendsto_val hL _ _) ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r).mul_const
    (F.d p q)).mono_left Nat.hyperfilter_le_atTop) fun n ↦ by
    simpa using (hRoundedEndpointBounds n p q r hr).1
  have h2 := le_of_tendsto_of_tendsto' (tendsto_d_of_tendsto_val hL _ _) tendsto_const_nhds
    fun n ↦ (hRoundedEndpointBounds n p q r hr).2
  have h3 := L.valuation_dist_triangle (.inl p) (.inr (p, q, r)) (.inl q)
  grind

/-- An original point or a formal interpolation between two previously constructed terms. -/
private inductive GeodesicTerm (P : Type) : Type
  | of (p : P)
  | geodesicInterpolate (a b : GeodesicTerm P) (r : ℝ)

private def GeodesicTerm.depth : GeodesicTerm P → ℕ
  | .of _ => 0
  | .geodesicInterpolate a b _ => max a.depth b.depth + 1

/-- Returns the base point, obtained on interpolation terms by recursively following the first endpoint. -/
private def GeodesicTerm.basePoint : GeodesicTerm P → P
  | .of p => p
  | .geodesicInterpolate a _ _ => a.basePoint

private def GeodesicTerm.discretizeLevels (n : ℕ) : GeodesicTerm P → GeodesicTerm P ⊕ GeodesicTerm P × GeodesicTerm P × ℝ
  | .of p => .inl (.of p)
  | .geodesicInterpolate a b r => if max a.depth b.depth + 1 ≤ n then .inl (.geodesicInterpolate a b r) else .inr (a, b, r)

private theorem GeodesicTerm.split_term_eq_inl_of_depth_le {n} {t : GeodesicTerm P} (h : t.depth ≤ n) :
    t.discretizeLevels n = .inl t := by
  cases t with
  | of p => rfl
  | geodesicInterpolate a b r => exact if_pos h

private def CellsAgreeOnSubspace (n : ℕ) (H K : TensorValuation (GeodesicTerm P)) :=
  ∀ x : HasInjectiveSlotPlacement (GeodesicTerm P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem CellsAgreeOnSubspace.dist_eq_of_agreement {n : ℕ} {H K : TensorValuation (GeodesicTerm P)} (h : CellsAgreeOnSubspace n H K) {a b}
    (ha : a.depth ≤ n) (hb : b.depth ≤ n) : H.d a b = K.d a b := by
  simp [d, g]
  congr 1
  exact h _ fun v ↦ by fin_cases v <;> simp [ha, hb]

open GeodesicTerm in
private theorem filtration_comparison_bound {O : Option ThresholdClass} (n : ℕ)
    (H : {H : TensorValuation (GeodesicTerm P) // H.HasOptionalDistanceBound O}) :
    ∃ K : {H : TensorValuation (GeodesicTerm P) // H.HasOptionalDistanceBound O}, CellsAgreeOnSubspace n K.1 H.1 ∧
      ∀ a b : GeodesicTerm P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.geodesicInterpolate a b r) = r * H.1.d a b ∧ K.1.d (.geodesicInterpolate a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, hGH, hLocalDivisibility⟩ := H.1.exists_exact_segment_extension O H.2
  refine ⟨⟨G.pullbackTensorValuation (discretizeLevels n), hG.pullbackTensorValuation _⟩, fun x hx ↦ ?_, fun a b hab r hr ↦ ?_⟩
  · have e : discretizeLevels n ∘ x.y = Sum.inl ∘ x.y := funext fun v ↦ split_term_eq_inl_of_depth_le (hx v)
    show G.val _ = _
    aesop
  have hg : discretizeLevels n (.geodesicInterpolate a b r) = .inr (a, b, r) := by
    grind [discretizeLevels]
  simp [split_term_eq_inl_of_depth_le (show a.depth ≤ n by omega), split_term_eq_inl_of_depth_le (show b.depth ≤ n by omega), hg]
  simp_all

open GeodesicTerm in
/-- A valuation extends to a geodesic tensor valuation preserving the optional distance constraint. -/
theorem exists_geodesic_extension_with_bound (O : Option ThresholdClass) (hF : F.HasOptionalDistanceBound O) :
    ∃ (Q : Type) (G : GeodesicTensorValuation Q) (i : P → Q), G.toTensorValuation.pullbackTensorValuation i = F ∧ G.toTensorValuation.HasOptionalDistanceBound O := by
  choose R hRA hAuxiliaryEstimate using
    fun n H ↦ filtration_comparison_bound n H
  let S : ℕ → {H : TensorValuation (GeodesicTerm P) // H.HasOptionalDistanceBound O} := fun n ↦
    Nat.rec ⟨F.pullbackTensorValuation basePoint, hF.pullbackTensorValuation _⟩ R n
  have stable_of_generated_subspace : ∀ n m, n ≤ m → CellsAgreeOnSubspace n (S m).1 (S n).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simp [CellsAgreeOnSubspace]
    | succ m hnm ih =>
      grind [CellsAgreeOnSubspace]
  have hD : ∀ (x : HasInjectiveSlotPlacement (GeodesicTerm P)) v, (x.y v).depth ≤ univ.sup fun v ↦ (x.y v).depth :=
    fun x v ↦ le_sup (f := fun v ↦ (x.y v).depth) (mem_univ v)
  obtain ⟨L, hWitnessComparison, hLimitPreservesConstraint⟩ := exists_valuation_of_pointwise_limit (fun m ↦ (S m).1) _ (fun x ↦
    tendsto_const_nhds.congr' <| (eventually_ge_atTop _).mono fun m hm ↦
      (stable_of_generated_subspace _ m hm x (hD x)).symm)
  have agree : ∀ k, CellsAgreeOnSubspace k L (S k).1 := fun k x hx ↦ by
    rw [hWitnessComparison]
    exact (stable_of_generated_subspace _ _ (le_max_left _ k) x (hD x)).symm.trans (stable_of_generated_subspace k _ (le_max_right _ k) x hx)
  refine ⟨GeodesicTerm P, ⟨L, geodesicInterpolate, fun p q r hr ↦ ?_⟩, of, ?_,
    fun O' h ↦ hLimitPreservesConstraint O' (.of_forall fun m ↦ (S m).2 O' h)⟩
  · have h := le_max_left p.depth q.depth
    have h' := le_max_right p.depth q.depth
    rw [(agree _).dist_eq_of_agreement (h.trans (Nat.le_succ _)) (le_refl (geodesicInterpolate p q r).depth),
      (agree _).dist_eq_of_agreement (le_refl (geodesicInterpolate p q r).depth) (h'.trans (Nat.le_succ _)),
      (agree _).dist_eq_of_agreement h h']
    exact hAuxiliaryEstimate _ (S _) p q rfl r hr
  · ext x
    show L.val _ = _
    rw [agree 0 _ fun _ ↦ le_rfl]
    rfl

/-- Every tensor valuation is the pullback of a geodesic tensor valuation. -/
theorem exists_geodesic_valuation_extension : ∃ (Q : Type) (G : GeodesicTensorValuation Q) (i : P → Q), G.toTensorValuation.pullbackTensorValuation i = F := by
  obtain ⟨Q, G, i, h, -⟩ := F.exists_geodesic_extension_with_bound none (by simp [HasOptionalDistanceBound])
  aesop

/-- A valuation satisfying the prescribed distance bound admits a geodesic extension satisfying the same bound. -/
theorem exists_admissible_geodesic_extension {O : ThresholdClass} (hF : F.dist_bound_of_difference_entropy O) :
    ∃ (Q : Type) (G : GeodesicTensorValuation Q) (i : P → Q), G.toTensorValuation.pullbackTensorValuation i = F ∧ G.dist_bound_of_difference_entropy O := by
  obtain ⟨Q, G, i, h, hG⟩ := F.exists_geodesic_extension_with_bound (some O) fun _ h ↦ by simp_all
  aesop

end TensorValuation

end Shukta
namespace Shukta.ProjectivePlaneFiltrationData

theorem convex_tangent_le_endpoints {g : ℝ → ℝ} {m r : ℝ} (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hm : HasDerivAt g m r) : g r - r * m ≤ g 0 ∧ g r + (1 - r) * m ≤ g 1 := by
  obtain ⟨h0, h1⟩ := hr
  have a := hg.slope_le_of_hasDerivAt ⟨le_rfl, zero_le_one⟩ ⟨h0.le, h1.le⟩ h0 hm
  have b := hg.le_slope_of_hasDerivAt ⟨h0.le, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1 hm
  rw [slope_def_field, sub_zero, div_le_iff₀ h0] at a
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 h1)] at b
  grind

variable {P : Type} (G : GeodesicTensorValuation P)

theorem d_geodesic_zero_start a b q : G.d q (G.geodesicInterpolate a b 0) = G.d q a := by
  have := (G.geodesic_distances a b 0 ⟨le_rfl, zero_le_one⟩).1
  linarith [G.valuation_dist_triangle q a (G.geodesicInterpolate a b 0), G.valuation_dist_triangle q (G.geodesicInterpolate a b 0) a,
    G.tensor_distance_comm a (G.geodesicInterpolate a b 0)]

theorem dist_geodesic_interpolate_one a b q : G.d q (G.geodesicInterpolate a b 1) = G.d q b := by
  have := (G.geodesic_distances a b 1 ⟨zero_le_one, le_rfl⟩).2
  linarith [G.valuation_dist_triangle q b (G.geodesicInterpolate a b 1), G.valuation_dist_triangle q (G.geodesicInterpolate a b 1) b,
    G.tensor_distance_comm b (G.geodesicInterpolate a b 1)]

/-- The squared distance to a point minus the squared distance travelled along a geodesic is convex in the interpolation parameter. -/
theorem convex_geodesic_sq_dist_sub_quad a b q :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s ↦ G.d q (G.geodesicInterpolate a b s) ^ 2 - (s * G.d a b) ^ 2 := by
  refine ⟨convex_Icc 0 1, fun x hx y hy α t hα ht h ↦ ?_⟩
  obtain rfl : α = 1 - t := by linarith
  have hz : (1 - t) * x + t * y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy hα ht h
  have h₁ : G.d (G.geodesicInterpolate a b x) (G.geodesicInterpolate a b ((1 - t) * x + t * y)) =
      t * G.d (G.geodesicInterpolate a b x) (G.geodesicInterpolate a b y) := by
    rw [G.d_geodesic_same_endpoints a b hx hz, G.d_geodesic_same_endpoints a b hx hy,
      show x - ((1 - t) * x + t * y) = t * (x - y) by ring, abs_mul, abs_of_nonneg ht,
      mul_assoc]
  have h := G.selectedCard ⟨ht, by linarith⟩ h₁ (by
    rw [G.d_geodesic_same_endpoints a b hz hy, G.d_geodesic_same_endpoints a b hx hy,
      show (1 - t) * x + t * y - y = (1 - t) * (x - y) by ring, abs_mul,
      abs_of_nonneg hα, mul_assoc]) q
  rw [G.d_geodesic_same_endpoints a b hx hy, mul_pow, sq_abs, G.tensor_distance_comm _ q, G.tensor_distance_comm _ q, G.tensor_distance_comm _ q] at h
  simp 
  linarith

/-- The derivative of distance along a geodesic gives quadratic lower bounds for both endpoint distances. -/
theorem endpoint_sq_bounds_of_dist_deriv (a b q : P) {r k} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-k * G.d a b) r) :
    G.d q (G.geodesicInterpolate a b r) ^ 2 + (r * G.d a b) ^ 2 + 2 * (G.d q (G.geodesicInterpolate a b r) * k) * (r * G.d a b) ≤
      G.d q a ^ 2 ∧
    G.d q (G.geodesicInterpolate a b r) ^ 2 + ((1 - r) * G.d a b) ^ 2 -
        2 * (G.d q (G.geodesicInterpolate a b r) * k) * ((1 - r) * G.d a b) ≤
      G.d q b ^ 2 := by
  obtain ⟨h0, h1⟩ := convex_tangent_le_endpoints (convex_geodesic_sq_dist_sub_quad G a b q) hr ((hd.fun_pow 2).fun_sub (((hasDerivAt_id' r).mul_const (G.d a b)).fun_pow 2))
  simp [d_geodesic_zero_start, dist_geodesic_interpolate_one] at h0 h1
  grind

theorem exists_backward_mean_value {a b q : P} {r} (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s ↦ G.d q (G.geodesicInterpolate a b s)) r) :
    ∃ k, HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-k * G.d a b) r :=
  ⟨-deriv (fun s ↦ G.d q (G.geodesicInterpolate a b s)) r / G.d a b, by
    rw [neg_div, neg_neg, div_mul_cancel₀ _ hab.ne']
    simp_all⟩

theorem exists_directional_cosine {k} (hk : |k| < 1) : ∃ θ ∈ Set.Ioo 0 Real.pi, Real.cos θ = k :=
  ⟨Real.arccos k, ⟨Real.arccos_pos.2 (abs_lt.1 hk).2, Real.arccos_lt_pi.2 (abs_lt.1 hk).1⟩,
    Real.cos_arccos (abs_lt.1 hk).1.le (abs_lt.1 hk).2.le⟩

variable {P : Type} (G : GeodesicTensorValuation P)

/-- At interior differentiability points with positive distance, the absolute distance slope is at least the geodesic length. -/
def HasExtremeGeodesicSlopes :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.geodesicInterpolate a b r) →
    HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem HasExtremeGeodesicSlopes.dist_le_max_sub_of_differentiable (h : HasExtremeGeodesicSlopes G) (a b q : P) {r}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s ↦ G.d q (G.geodesicInterpolate a b s)) r) :
    G.d q (G.geodesicInterpolate a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  by_cases h0 : G.d q (G.geodesicInterpolate a b r) = 0
  · have := (G.geodesic_distances a b r (Set.Ioo_subset_Icc_self hr)).1
    have := G.valuation_dist_triangle a q (G.geodesicInterpolate a b r)
    exact le_max_of_le_left (by linarith [G.tensor_distance_comm a q])
  obtain ⟨k, hk⟩ := exists_backward_mean_value G hab hd
  have h1 := h a b q r k hr hab (lt_of_le_of_ne (G.tensor_distance_nonneg _ _) (Ne.symm h0)) hk
  obtain ⟨ha, hb⟩ := convex_tangent_le_endpoints (G.convex_on_dist_geodesic a b q) hr hk
  simp [d_geodesic_zero_start, dist_geodesic_interpolate_one] at ha hb
  rcases le_abs.1 h1 with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.1.le hab.le)
    grind
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hr.2.le) hab.le)
    grind

/-- Bounds the distance to a geodesic point by the maximum of the two endpoint distances after subtracting the corresponding segment lengths. -/
theorem HasExtremeGeodesicSlopes.dist_le_max_sub (h : HasExtremeGeodesicSlopes G) a b q {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.geodesicInterpolate a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.tensor_distance_nonneg a b).eq_or_lt with hab | hab
  · have := (G.geodesic_distances a b s hs).1
    have : s * G.d a b = 0 := by grind
    exact le_max_of_le_left (by linarith [G.valuation_dist_triangle q a (G.geodesicInterpolate a b s)])
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨η, hEtaPos, h4⟩ : ∃ η, 0 < η ∧ η * G.d a b = ε / 2 :=
    ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.exists_differentiable_dist_geodesic a b q (r₁ := min 1 (s + η))
    (le_max_left 0 (s - η))
    (max_lt (lt_min one_pos (by grind)) (lt_min (by grind) (by linarith)))
    (min_le_left _ _)
  simp at hr
  obtain ⟨⟨hr0, hsr⟩, hr1, hrs⟩ := hr
  have hCrossBlockCase := h.dist_le_max_sub_of_differentiable a b q ⟨hr0, hr1⟩ hab hd
  have ht := G.valuation_dist_triangle q (G.geodesicInterpolate a b r) (G.geodesicInterpolate a b s)
  rw [G.d_geodesic_same_endpoints a b ⟨hr0.le, hr1.le⟩ hs] at ht
  have h1 := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩ : |r - s| ≤ η) hab.le
  have h2 := mul_le_mul_of_nonneg_right (by linarith : s - r ≤ η) hab.le
  have h3 := mul_le_mul_of_nonneg_right (by linarith : r - s ≤ η) hab.le
  grind

theorem HasExtremeGeodesicSlopes.cat0_quadrilateral_inequality (h : HasExtremeGeodesicSlopes G) a p b q :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have := G.tensor_distance_comm p a
  have := G.tensor_distance_comm q a
  have := G.tensor_distance_comm q b
  have := G.tensor_distance_comm b a
  rcases (G.tensor_distance_nonneg a b).eq_or_lt with hab | hab
  · exact le_max_of_le_right (by linarith [G.valuation_dist_triangle p a q, G.valuation_dist_triangle p b a])
  obtain ⟨s, hs1⟩ : ∃ s, s * G.d a b = (G.d a b + G.d p a - G.d p b) / 2 :=
    ⟨(G.d a b + G.d p a - G.d p b) / (2 * G.d a b), by field_simp⟩
  have hSuppCols : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mul_nonneg_iff_of_pos_right hab).1 (by linarith [G.valuation_dist_triangle p a b]),
      le_of_mul_le_mul_right (by linarith [G.valuation_dist_triangle p b a] : s * G.d a b ≤ 1 * G.d a b) hab⟩
  have hp := (h.dist_le_max_sub a b p hSuppCols).trans (max_le le_rfl (by linarith))
  have hq := h.dist_le_max_sub a b q hSuppCols
  have := G.valuation_dist_triangle p (G.geodesicInterpolate a b s) q
  have := G.tensor_distance_comm (G.geodesicInterpolate a b s) q
  grind

/-- A failure of the extreme slope condition yields a realizing flat valuation under the prescribed admissibility constraint. -/
theorem exists_flat_of_nonextreme_slopes (h : ¬HasExtremeGeodesicSlopes G) {O} (hG : G.dist_bound_of_difference_entropy O) : HasRealizingFlatValuation O := by
  unfold HasExtremeGeodesicSlopes at h
  push_neg at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := exists_directional_cosine hk
  obtain ⟨F, -, hF, -⟩ := G.exists_flat_of_distance_derivative a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  grind [HasRealizingFlatValuation]

end Shukta.ProjectivePlaneFiltrationData
namespace Shukta.ProjectivePlaneFiltrationData

private theorem abs_sub_sixteen_le_of_sq_sum {u v δ : ℝ} (hδ : 0 ≤ δ) (hq : u ^ 2 + v ^ 2 ≤ 512)
    (hs : 32 - δ ^ 2 / 32 ≤ u + v) :
    |u - 16| ≤ δ ∧ |v - 16| ≤ δ :=
  ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v - 16)]) hδ,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (u - 16)]) hδ⟩

private theorem abs_scaled_length_sub_eight_le {u r δ} (hu : |u - 16| ≤ δ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hr' : |r - 1 / 2| ≤ δ / 16) :
    |r * u - 8| ≤ 2 * δ := by
  obtain ⟨hu0, hu1⟩ := abs_le.1 hu
  obtain ⟨hr0, hr1⟩ := abs_le.1 hr'
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hr.1.le (sub_nonneg.2 hu1),
    mul_nonneg hr.1.le (by linarith : 0 ≤ u - 16 + δ),
    mul_nonneg (sub_nonneg.2 hr.2.le) (by linarith : (0 : ℝ) ≤ δ)]

private theorem projection_le_of_quadratic_bound {l α X δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hl : 8 - 3 * δ ≤ l)
    (hα : 8 - 2 * δ ≤ α) (h : l ^ 2 + α ^ 2 + 2 * X * α ≤ 128) : X ≤ 7 * δ := by
  nlinarith

theorem dist_pair_le_abs_sub_add (x y x' y' : ℝ) : dist (!₂[x, y] : EuclideanPlane) !₂[x', y'] ≤ |x - x'| + |y - y'| := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
  simp [Real.dist_eq]
  nlinarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y')), sq_abs (x - x'),
    sq_abs (y - y')]

private theorem dist_polar_le_of_length_projection {l θ δ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (hPositiveLimitOrScale : 0 < l) (hl : |l - 8| ≤ 3 * δ)
    (hX : |l * Real.cos θ| ≤ 7 * δ) :
    dist (l • !₂[Real.cos θ, Real.sin θ] : EuclideanPlane) !₂[0, 8] ≤ 17 * δ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h1 : 1 ≤ |Real.cos θ| + Real.sin θ := by
    nlinarith [sq_abs (Real.cos θ), Real.sin_sq_add_cos_sq θ, mul_nonneg (abs_nonneg (Real.cos θ)) (sub_nonneg.2 (Real.abs_cos_le_one θ))]
  rw [abs_mul, abs_of_pos hPositiveLimitOrScale] at hX
  obtain ⟨hLogCardSupportLe, hLowerEstimate⟩ := abs_le.1 hl
  have e : (l • !₂[Real.cos θ, Real.sin θ] : EuclideanPlane) = !₂[l * Real.cos θ, l * Real.sin θ] := by
    ext i
    fin_cases i <;> simp
  have h2 : |l * Real.sin θ - 8| ≤ 10 * δ := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hPositiveLimitOrScale.le,
      mul_le_mul_of_nonneg_left (Real.sin_le_one θ) hPositiveLimitOrScale.le,
      mul_nonneg hPositiveLimitOrScale.le (abs_nonneg (Real.cos θ))]
  rw [e]
  refine (dist_pair_le_abs_sub_add _ _ _ _).trans ?_
  grind

variable {P : Type} (G : GeodesicTensorValuation P)

private theorem dist_interp_le_eight_add {a b q : P} {r δ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ha : G.d q a ^ 2 ≤ 128) (hb : G.d q b ^ 2 ≤ 128) (hα : 8 - 2 * δ ≤ r * G.d a b)
    (hβ : 8 - 2 * δ ≤ (1 - r) * G.d a b) : G.d q (G.geodesicInterpolate a b r) ≤ 8 + 2 * δ := by
  have hs := G.geodesic_distances a b r ⟨hr.1.le, hr.2.le⟩
  have hc := G.selectedCard ⟨hr.1.le, hr.2.le⟩ hs.1 hs.2 q
  rw [G.tensor_distance_comm (G.geodesicInterpolate a b r) q, G.tensor_distance_comm a q, G.tensor_distance_comm b q] at hc
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hr.2.le), mul_le_mul_of_nonneg_left hb hr.1.le, sq_nonneg δ]

/-- A near-extremal quadrilateral yields a geodesic derivative chart whose three points lie close to the reference right triangle. -/
theorem exists_near_right_triangle_chart (a b q q' : P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ha : G.d q a ^ 2 ≤ 128)
    (hb : G.d q b ^ 2 ≤ 128) (ha' : G.d q' a ^ 2 ≤ 128) (hb' : G.d q' b ^ 2 ≤ 128)
    (hs : 32 - δ ^ 2 / 32 ≤ G.d a b + G.d q q') :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo 0 Real.pi, 0 < G.d a b ∧ 0 < G.d q (G.geodesicInterpolate a b r) ∧
      HasDerivAt (fun s ↦ G.d q (G.geodesicInterpolate a b s)) (-Real.cos θ * G.d a b) r ∧
      ∀ i, dist ((![!₂[-(r * G.d a b), 0], !₂[(1 - r) * G.d a b, 0],
        G.d q (G.geodesicInterpolate a b r) • !₂[Real.cos θ, Real.sin θ]] : Fin 3 → EuclideanPlane) i)
        ((![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) i) ≤ 17 * δ := by
  have hq := G.cat0_four_point_bound a q b q'
  rw [G.tensor_distance_comm a q, G.tensor_distance_comm b q'] at hq
  obtain ⟨hu, statusFlagWeight⟩ := abs_sub_sixteen_le_of_sq_sum hδ.le (by linarith) hs
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hv1, hAuxiliaryUpperBound⟩ := abs_le.1 statusFlagWeight
  have hab : 0 < G.d a b := by linarith
  obtain ⟨r, ⟨hr1, hCutoffComparison⟩, hd⟩ := G.exists_differentiable_dist_geodesic a b q (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by linarith : (1 : ℝ) / 2 < 1 / 2 + δ / 16) (by linarith)
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := by grind
  obtain ⟨k, hk⟩ := exists_backward_mean_value G hab hd
  obtain ⟨h1, hNormalizationStep⟩ := abs_le.1 (abs_scaled_length_sub_eight_le hu hr (abs_le.2 ⟨by linarith, by linarith⟩))
  have hr' : 1 - r ∈ Set.Ioo (0 : ℝ) 1 := by simp_all
  obtain ⟨h2, h2'⟩ := abs_le.1 (abs_scaled_length_sub_eight_le hu hr' (abs_le.2 ⟨by linarith, by linarith⟩))
  have e1 := dist_interp_le_eight_add G hδ.le hδ1 hr ha hb (by linarith) (by linarith)
  have e2 := dist_interp_le_eight_add G hδ.le hδ1 hr ha' hb' (by linarith) (by linarith)
  have hFirstDerivedBound := G.valuation_dist_triangle q (G.geodesicInterpolate a b r) q'
  rw [G.tensor_distance_comm (G.geodesicInterpolate a b r) q'] at hFirstDerivedBound
  have hc := endpoint_sq_bounds_of_dist_deriv G a b q hr hk
  have x1 := projection_le_of_quadratic_bound hδ.le hδ1 (by linarith) (by linarith) (hc.1.trans ha)
  have param_x_le_two_pow_time := projection_le_of_quadratic_bound (l := G.d q (G.geodesicInterpolate a b r)) (α := (1 - r) * G.d a b)
    (X := -(G.d q (G.geodesicInterpolate a b r) * k)) hδ.le hδ1 (by linarith) (by linarith) (by linarith)
  have hD : 0 < G.d q (G.geodesicInterpolate a b r) := by linarith
  obtain ⟨θ, hθ, rfl⟩ := exists_directional_cosine (by
    rw [abs_lt]
    constructor <;> by_contra! h
    · linarith [mul_le_mul_of_nonneg_left h hD.le]
    · linarith [mul_le_mul_of_nonneg_left h hD.le])
  refine ⟨r, hr, θ, hθ, hab, hD, hk, ?_⟩
  intro i
  fin_cases i
  iterate 2
    refine (dist_pair_le_abs_sub_add _ _ _ _).trans ?_
    rw [sub_self, abs_zero, add_zero, abs_le]
    constructor <;> linarith
  exact dist_polar_le_of_length_projection hθ hD (by grind) (abs_le.2 ⟨by linarith, by linarith⟩)

theorem dist_weighted_barycenters_le {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (hLogCardSupportLe : ∑ i, l i = 1)
    {A B : ι → EuclideanPlane} {η} (h : ∀ i, dist (A i) (B i) ≤ η) :
    dist (∑ i, l i • A i) (∑ i, l i • B i) ≤ η := by
  refine (dist_sum_sum_le_of_le univ (d := fun i ↦ l i * η) fun i _ ↦ ?_).trans_eq
    (by rw [← sum_mul, hLogCardSupportLe, one_mul])
  rw [dist_smul₀, Real.norm_of_nonneg (hl i)]
  bound

theorem pairing_defect_le_of_cell_compatible {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (hLogCardSupportLe : ∑ i, l i = 1)
    {A B : ι → EuclideanPlane} {η R} (h : ∀ i, dist (A i) (B i) ≤ η) {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : ∀ i, x i ≤ dist (∑ j, l j • B j) (B i)) (hR : ∀ i, dist (∑ j, l j • B j) (B i) ≤ R) :
    ∑ i, l i * (x i ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) ≤ 4 * R * η := by
  have hc := dist_weighted_barycenters_le hl hLogCardSupportLe h
  rw [dist_comm] at hc
  refine (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hl i)).trans_eq
    (by rw [← sum_mul, hLogCardSupportLe, one_mul])
  have h4 := dist_triangle4 (∑ j, l j • B j) (∑ j, l j • A j) (A i) (B i)
  have hy := @dist_nonneg _ _ (∑ j, l j • A j) (A i)
  generalize dist (∑ j, l j • A j) (A i) = y at h4 hy ⊢
  have := hx i
  have := hR i
  have := hx0 i
  have := h i
  have hη := dist_nonneg.trans (h i)
  rcases le_total y (x i) with h' | h'
  · nlinarith
  nlinarith

theorem exists_barycenter_variance_bound (p : EuclideanPlane) (hp : ‖p‖ ≤ 1) : ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
    ∑ j, l j • (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) j = p + !₂[0, 3] := by
  have hc := fun i ↦
    (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le p i).trans hp)
  obtain ⟨h0, hReindexedWeightCondition⟩ := abs_le.1 (hc 0)
  obtain ⟨h1, hNormalizationStep⟩ := abs_le.1 (hc 1)
  refine ⟨![(5 - p 1 - p 0) / 16, (5 - p 1 + p 0) / 16, (p 1 + 3) / 8], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]
    ring
  · ext i
    fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

end Shukta.ProjectivePlaneFiltrationData
namespace Shukta

theorem HasFourPointViolation.proj_plane_conv_norm_sq_le {O} (h : HasFourPointViolation O) : HasRealizingFlatValuation O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.exists_admissible_geodesic_extension hF
  by_cases hn : ProjectivePlaneFiltrationData.HasExtremeGeodesicSlopes G
  · simp only [TensorValuation.comap_d_eq] at hlt
    exact absurd (hn.cat0_quadrilateral_inequality (i 0) (i 1) (i 2) (i 3)) (not_le.2 hlt)
  · exact ProjectivePlaneFiltrationData.exists_flat_of_nonextreme_slopes hn hG

/-- Places a signed coordinate-axis endpoint at distance eight from the center at coordinates zero and minus three. -/
noncomputable def shiftedCrossPoint (l : Fin 2 × Bool) : EuclideanPlane :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem shifted_cross_point_injective : Function.Injective shiftedCrossPoint := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [shiftedCrossPoint]

private theorem cross_point_norm_bounds l : 1 < ‖shiftedCrossPoint l‖ ∧ ‖shiftedCrossPoint l‖ ≤ 11 := by
  revert l
  norm_num [shiftedCrossPoint, EuclideanSpace.norm_eq, Real.lt_sqrt, Real.sqrt_le_left]

private theorem cross_dist_sq_vertical_horizontal (b c : Bool) :
    dist (shiftedCrossPoint (1, b)) (shiftedCrossPoint (0, c)) ^ 2 = 128 := by
  cases b <;> cases c <;>
    norm_num [shiftedCrossPoint, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sq_sqrt]

private theorem shifted_cross_triangle_eq (i : Fin 3) :
    shiftedCrossPoint (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
      (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [shiftedCrossPoint]

open ProjectivePlaneFiltrationData Prod in
/-- A geodesic valuation with bounded cross distances and nearly extremal opposite arms yields a normalized flat with controlled unit-disk values. -/
private theorem exists_flat_from_geodesic_cross {Λ Q} (pos : Λ → EuclideanPlane) (e : Fin 2 × Bool → Λ)
    (he : ∀ l, pos (e l) = shiftedCrossPoint l) (G : GeodesicTensorValuation Q) (ι : Λ → Q) {δ ε} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (hMeshUpper : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) →
      G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.dist_bound_of_difference_entropy O → F'.dist_bound_of_difference_entropy O) ∧ F'.IsPlacementHomogeneous ∧ ∀ (x : HasInjectiveSlotPlacement Λ) (N : ℝ), x.HasLogSupportBound N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : e.Injective := fun l l' h ↦
    shifted_cross_point_injective (by grind)
  have hsq : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c ↦ by
    rw [← cross_dist_sq_vertical_horizontal b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.tensor_distance_nonneg _ _) (hd _ _ fun i d h ↦ ?_) 2
    grind
  rw [Fin.sum_univ_two, G.tensor_distance_comm (ι (e (0, true)))] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, hAveragingDerivative, hQuantitativeConclusion⟩ := exists_near_right_triangle_chart G _ _ _ _ hδ hδ1
    (hsq true false) (hsq true true) (hsq false false) (hsq false true) hs
  obtain ⟨F', hExtractedFlatNormalized, hFlatPreservesBound, hF'⟩ :=
    G.exists_flat_of_distance_derivative _ _ _ r θ hr hθ hab hq hAveragingDerivative _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', hFlatPreservesBound, hExtractedFlatNormalized, fun x N hN hx ↦ ?_⟩
  choose l hPositiveLimitOrScale hLogCardSupportLe hBarycenterTranslationEq using fun v ↦ exists_barycenter_variance_bound (pos (x.y v)) (hx v)
  have hSideCondition : ∀ v i c, x.y v ≠ e (i, c) := fun v i c h ↦ by
    have := hx v
    rw [h, he] at this
    linarith [(cross_point_norm_bounds (i, c)).1]
  refine (F'.val_le_of_placement_dist_le (x := { x with y := _ }) (r := 17 * δ) hN (pos ∘ x.y) (by linarith)
    fun v ↦ ?_).trans
    ((add_le_add (hF' { x with y := ι ∘ x.y } N ε l hN hε (fun v ↦ ⟨hPositiveLimitOrScale v, hLogCardSupportLe v⟩) fun v ↦ ?_)
      le_rfl).trans_eq (by ring))
  · simp [F'.d_eq_euclidean_dist, eq_sub_of_add_eq (hBarycenterTranslationEq v).symm, dist_sub_right]
    exact dist_weighted_barycenters_le (hPositiveLimitOrScale v) (hLogCardSupportLe v) hQuantitativeConclusion
  · refine (pairing_defect_le_of_cell_compatible (hPositiveLimitOrScale v) (hLogCardSupportLe v) hQuantitativeConclusion (R := 1 + 11) (fun i ↦ G.tensor_distance_nonneg _ _)
      (fun i ↦ ?_) (fun i ↦ ?_)).trans (by linarith)
    all_goals rw [hBarycenterTranslationEq v, ← shifted_cross_triangle_eq i, dist_add_right]
    · rw [← he]
      fin_cases i <;> exact hd _ _ fun j c h ↦ hSideCondition v j c (mk.inj h).1
    · exact (dist_le_norm_add_norm _ _).trans (add_le_add (hx v) (cross_point_norm_bounds _).2)

/-- Near-maximal opposite-arm distances yield a normalized flat preserving admissibility and approximating valuation on labels in the unit disk. -/
theorem exists_flat_of_near_extreme_cross (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlane)
    (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = shiftedCrossPoint l) → ∀ (O : ThresholdClass) (G : TensorValuation Λ), G.dist_bound_of_difference_entropy O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.dist_bound_of_difference_entropy O ∧ F'.IsPlacementHomogeneous ∧ ∀ (x : HasInjectiveSlotPlacement Λ) (N : ℝ), x.HasLogSupportBound N →
        (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, total_error_nonneg, hδ1, hAuxiliaryParameterBound, hMeshUpper⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨_, by positivity, min_le_left _ (min (κ / 34) ((κ / 2) ^ 2 / 816)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs ↦ ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.exists_admissible_geodesic_extension hG
  obtain ⟨F', hFlatPreservesBound, hExtractedFlatNormalized, hF'⟩ := exists_flat_from_geodesic_cross pos e he G' ι total_error_nonneg hδ1 (by positivity : 0 ≤ κ / 2)
    (by linarith) (by simp_all) (by simp_all)
  refine ⟨F', hFlatPreservesBound O hG', hExtractedFlatNormalized, fun x N hN hx ↦ (hF' x N hN hx).trans ?_⟩
  obtain ⟨A, -, hA⟩ := hN
  have hScalarNeZero := (sum_nonneg fun v _ ↦ Real.log_natCast_nonneg _).trans hA
  bound

end Shukta
end
@[expose] public section

open Finset

namespace Shukta.FourPointObstruction.GridTensorApproximation
open RoutedStatusCoordinate

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u : ℕ}

/-- Forms the distance tensor from all ordered pairs of distinct labels in the planar point family. -/
noncomputable abbrev offDiagDistanceTensor (pos : Λ → EuclideanPlane) (u : ℕ) :=
  edgeSumTensor (univ : Finset Λ).offDiag (fun e ↦ dist (pos e.1) (pos e.2)) u

/-- Every nonnegative grid load admits a labeling with bounded weighted edge length and controlled boundary displacement. -/
def HasShortLoadedGridMaps (pos : Λ → EuclideanPlane) (hm : HeckeAnalyticTransfer κ → Λ) (h : ℕ) :=
  ∀ load : GridCell (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : GridEdge (κ * h) → Λ,
    ∑ s, ∑ i, load s i *
        dist (pos (π (cellEdge s (cellCycleEndpoint i false)))) (pos (π (cellEdge s (cellCycleEndpoint i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (boundaryToEdge e))) (pos (hm (coarsenBoundary e))) ≤ 3

/-- A short weighted grid map with controlled boundary displacement gives a bounded tensor reduction into a power of the distance tensor. -/
theorem tensor_bound_of_loaded_grid_map [Nontrivial Λ] {pos : Λ → EuclideanPlane} (hpos : Function.Injective pos)
    {hm : HeckeAnalyticTransfer κ → Λ} (hCoordIdentity : HasShortLoadedGridMaps pos hm h) {Q} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : GridCell (κ * h) → (CellLeg → Q) → ℚ) (sz : GridCell (κ * h) → Fin 4 → ℕ) (hDescriptionRelation : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, HasBoundedDenomRestriction H (R s) (graphTensor cellCycleEndpoint fun i ↦ Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) +
      4 * (κ * h) * (3 * Real.log (Fintype.card Q)) + u * #(univ : Finset Λ).offDiag ≤ u * m) :
    HasBoundedDenomRestriction (H ^ (κ * h) ^ 2) (push (hm ∘ coarsenBoundary) (routedStatusFiberSum R)) (approx_tensor_pow m (offDiagDistanceTensor pos u)) := by
  obtain ⟨π, hπ, hBoundaryDisplacementLe⟩ := hCoordIdentity (fun s i ↦ Real.log (sz s i)) fun s i ↦ Real.log_natCast_nonneg _
  have : ∀ w : GridCell (κ * h) × Fin 4 ⊕ HeckeAnalyticTransfer (κ * h),
      Nonempty (Fin (Sum.elim (fun w ↦ sz w.1 w.2) (fun _ ↦ Fintype.card Q) w)) := by
    rintro (w | e)
    exacts [⟨⟨0, hDescriptionRelation _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  refine (grid_contraction_bounded_restriction R sz hDescriptionRelation hR π (hm ∘ coarsenBoundary)).trans_integral_restriction (graph_restricts_edge_sum_pow _ _
    (Sum.elim (fun w ↦ dist (pos (π (cellEdge w.1 (cellCycleEndpoint w.2 false))))
      (pos (π (cellEdge w.1 (cellCycleEndpoint w.2 true)))))
      fun e ↦ dist (pos (π (boundaryToEdge e))) (pos (hm (coarsenBoundary e))))
    ?_ (by positivity) ?_ (by bound)
    (by grind) ?_)
  · obtain ⟨a, b, hab⟩ := exists_pair_ne Λ
    exact ⟨(a, b), by grind⟩
  · rintro ⟨a, b⟩ he
    exact dist_pos.2 (hpos.ne (by grind))
  · refine le_trans (add_le_add ?_ le_rfl) hlen
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    refine add_le_add ((sum_le_sum fun s _ ↦ sum_le_sum fun i _ ↦ ?_).trans hπ) ?_
    · show dist (pos (π (cellEdge s (cellCycleEndpoint i false)))) (pos (π (cellEdge s (cellCycleEndpoint i true)))) *
        Real.log (Fintype.card (Fin (sz s i))) ≤ Real.log (sz s i) * _
      rw [Fintype.card_fin, mul_comm]
    · refine (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hBoundaryDisplacementLe e)
        (Real.log_natCast_nonneg _)).trans_eq ?_
      show ∑ _ : HeckeAnalyticTransfer (κ * h), 3 * Real.log (Fintype.card (Fin (Fintype.card Q))) = _
      simp 
      grind

open Real in
theorem scaled_load_le {g J : ℕ} (hu : 300 ≤ u) (hIdealNeBot : 0 < J) (shift_scale_tendsto_atTop : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → CellColorProfile g k} (hτ : τ ∈ pairCompatibility g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : GridCell g → ℝ)
    (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * log 2 +
      3 * k * log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * log 2 := by
  simp only [pairCompatibility, mem_filter, mem_univ, true_and, Fin.sum_univ_one] at hτ
  obtain ⟨hs, h2, h1⟩ := hτ
  have hJ' : log J ≤ u / 100 * log 2 := by
    refine (log_le_log (by simp_all) shift_scale_tendsto_atTop).trans_eq ?_
    rw [log_rpow two_pos]
    ring
  have hD : 100 * ∑ s, ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ) ≤ 2 * (k * g ^ 2) := by
    exact_mod_cast (by
      rw [sum_add_distrib]
      omega)
  calc ∑ s, x s ≤ ∑ s, ((2 * u * k + 3 * k) * log 2 + 3 * k * log J +
        2 * u * log 2 * ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ)) := by
        refine sum_le_sum fun s _ ↦ (hx s).trans_eq ?_
        have := hs 0 s
        simp [Fin.sum_univ_three] at this
        rw [show (k : ℝ) = (τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) by
          exact_mod_cast this.symm]
        ring
    _ ≤ 208 / 100 * u * (k * g ^ 2) * log 2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ]
      simp 
      have hu' : (300 : ℝ) ≤ u := by simp_all
      nlinarith [mul_le_mul_of_nonneg_left hJ' (by positivity : (0 : ℝ) ≤ (g : ℝ) ^ 2 * (3 * k)),
        mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ u * log 2),
        mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ) ≤ k * g ^ 2 * log 2)]

end Shukta.FourPointObstruction.GridTensorApproximation
namespace Shukta.FourPointObstruction.GridTensorApproximation
open RoutedStatusCoordinate

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → EuclideanPlane} {hm : HeckeAnalyticTransfer κ → Λ}
  {L : Fin 3 → (CellLeg → Fin (2 ^ u)) → ℚ} {H : ℝ}

open Real in
/-- Every unpacked profile splits into bounded pieces with controlled reduction size, coefficient mass, and total logarithmic alphabet size. -/
def HasBoundedGridDecomposition (u J : ℕ) (L : Fin 3 → (CellLeg → Fin (2 ^ u)) → ℚ) (H : ℝ) :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (CellLeg → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      unpackInputCoordinates L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
        HasBoundedDenomRestriction (H ^ k) (R P) (graphTensor cellCycleEndpoint fun i ↦ Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, log (sz P i) ≤
          (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * log 2 + 3 * k * log J

theorem profile_tensor_eq_sum_words [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (hCoordIdentity : HasShortLoadedGridMaps pos hm h)
    (hu : 300 ≤ u) (hIdealNeBot : 0 < J) (shift_scale_tendsto_atTop : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : HasBoundedGridDecomposition u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ}
    (hτ : τ ∈ pairCompatibility (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (GridCell (κ * h) → Fin (u * k + 1)) → (HeckeAnalyticTransfer (κ * h) → Fin k → Fin (2 ^ u)) → ℚ,
      initialIndicatorProfile L (τ 0) = ∑ P, R P ∧
      ∀ P, HasBoundedDenomRestriction ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ coarsenBoundary) (R P)) (approx_tensor_pow n (approx_tensor_pow β (offDiagDistanceTensor pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hR using fun s ↦ hH k (fun c ↦ τ 0 s c) (Fin.is_le _)
  refine ⟨fun P ↦ routedStatusFiberSum fun s ↦ R s (P s),
    (congrArg routedStatusFiberSum (funext fun s ↦ (hR s).1)).trans (contract_grid_sum _),
    fun P ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · refine (tensor_bound_of_loaded_grid_map hpos hCoordIdentity _ _ (fun s ↦ ((hR s).2 (P s)).1)
      (fun s ↦ ((hR s).2 (P s)).2.1) (by omega) (m := n * β) ?_).trans_integral_restriction (tensor_pow_mul_equiv _ n β).1
    have hX := scaled_load_le (g := κ * h) hu hIdealNeBot shift_scale_tendsto_atTop hτ _ fun s ↦ ((hR s).2 (P s)).2.2.2
    have hl := grid_load_and_boundary_cost_le (κ := κ) (h := h) (k := k) (n := n) (u := u) (by positivity)
      (by simp_all) (by positivity) (by positivity) (by exact_mod_cast hk)
      (by push_cast at hX
          exact hX)
    have hPointwiseCompatibility : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by simp_all
    have hu0 : (0 : ℝ) ≤ u := by positivity
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hβ (mul_nonneg hu0 (Nat.cast_nonneg n))]
  · calc |(routedStatusFiberSum (fun s ↦ R s (P s)) x : ℝ)| ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := abs_contract_grid_le_prod_l1 _ x
      _ ≤ ∏ _s : GridCell (κ * h), H ^ k :=
        prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
          fun s _ ↦ ((hR s).2 (P s)).2.2.1
      _ = _ := by simp

open Fintype in
/-- Bounded profile pieces and a split decomposition give a tensor power approximation with explicit error, count, and height bounds. -/
theorem grid_approx_of_bounded_decomposition [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (hCoordIdentity : HasShortLoadedGridMaps pos hm h) (hu : 300 ≤ u) (hIdealNeBot : 0 < J) (shift_scale_tendsto_atTop : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hH : HasBoundedGridDecomposition u J L H) {e b : ℝ}
    (hL : IsSplitCodimOne L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    HasBoundedTensorApprox θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) +
        3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (approx_tensor_pow n (push hm (boundaryEqualityTensor κ (Fin (2 ^ u))))) (approx_tensor_pow n (approx_tensor_pow β (offDiagDistanceTensor pos u))) := by
  obtain ⟨r, hr⟩ :=
    exists_boundary_power_refinement (Q := Fin (2 ^ u)) (a := κ) (k := k) (j := 1) (by simpa)
  obtain ⟨θ₁, Z, integerNodeProjectiveConv⟩ :=
    step_comparison_of_split_truncation L hL (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1) θ
  choose R hR using fun τ : pairCompatibility (κ * h) k 1 _ _ ↦
    profile_tensor_eq_sum_words hpos hh hCoordIdentity hu hIdealNeBot shift_scale_tendsto_atTop hH hβ hk hE τ.2
  refine ⟨_ × (GridCell (κ * h) → Fin (u * k + 1)), inferInstance,
    fun i x ↦ R i.1 i.2 fun e ↦ r e (fun j ↦ x (hm (coarsenBoundary e)) j (coarsenBoundary e)) 0, fun _ ↦ θ₁,
    fun x ↦ Z fun e ↦ r e fun j ↦ x (hm (coarsenBoundary e)) j (coarsenBoundary e), ?_,
    fun i ↦ ⟨?_, fun _ ↦ (hR i.1).2 i.2 |>.2 _⟩,
    fun x ↦ ?_⟩
  · norm_cast
    rw [card_prod, card_coe]
    exact Nat.mul_le_mul ((card_le_univ _).trans_eq (by simp)) (by simp)
  · exact (IsIntegralRestriction.sub' (fun _ (w : Fin n → HeckeAnalyticTransfer κ → Fin (2 ^ u)) e ↦ r e (fun j ↦ w j (coarsenBoundary e)) 0)
      fun _ ↦ rfl).trans_bounded_restriction ((hR i.1).2 i.2).1
  · have h1 := integerNodeProjectiveConv fun e ↦ r e fun j ↦ x (hm (coarsenBoundary e)) j (coarsenBoundary e)
    rw [one_mul, ← sum_coe_sort (s := pairCompatibility (κ * h) k 1 _ _)] at h1
    beta_reduce
    rw [show (approx_tensor_pow n (push hm (boundaryEqualityTensor κ (Fin (2 ^ u)))) x : ℝ) = _ from
        congrArg _ (hr fun v j ↦ x (hm v) j v),
      ← mul_sum, sum_prod_type]
    refine Eq.trans_le ?_ h1
    congr 4
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [tensorFamilyProd, Fin.prod_univ_one, (hR τ).1, Finset.sum_apply, Rat.cast_sum]

/-- Uniform short grid maps and bounded profile decompositions give a reduction from the grid tensor to a fixed power of the distance tensor. -/
theorem grid_tensor_reduces_to_distance_pow [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (hCoordIdentity : ∀ h, 0 < h → HasShortLoadedGridMaps pos hm h) (hu : 300 ≤ u) (hIdealNeBot : 0 < J)
    (shift_scale_tendsto_atTop : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hSizeComparedToOne : 1 ≤ H) (hH : HasBoundedGridDecomposition u J L H) (hL : IsSplitCodimOne L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    IsAsymptoticApproxRestriction cubicThresholds (push hm (boundaryEqualityTensor κ (Fin (2 ^ u)))) (approx_tensor_pow β (offDiagDistanceTensor pos u)) := by
  refine IsAsymptoticApproxRestriction.of_forall_pos_approximation (edge_sum_tensor_integral.approx_tensor_pow β) fun η hη ↦ ?_
  obtain ⟨n₁, hn₁⟩ := exists_log_cost_le_linear (16 * κ ^ 2) (3 * u) (by positivity) (by norm_cast
                                                                                         omega) hη
  obtain ⟨n₂, hn₂⟩ := exists_quadratic_le_exp (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨M, hThresholdCondition, hOffDiagCardLeThreshold, hM1, hM2⟩ :
      ∃ M : ℝ, 200 ≤ M ∧ #(univ : Finset Λ).offDiag ≤ M ∧ n₁ ≤ M ∧ n₂ ≤ M :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂),
      by simp⟩
  refine ⟨fun C ↦ M * C ^ 3, ⟨_, fun _ _ ↦ le_rfl⟩, fun C hC n hn θ ↦ ?_⟩
  beta_reduce at hn
  have hCompositeBudgetDominates : C ≤ C ^ 3 := by bound
  have hGridThresholdLeN : M ≤ n := by
    nlinarith
  have hTwiceScaleThresholdLe : 200 * C ≤ n := by
    nlinarith
  have hMajorantConstantLower := Nat.le_ceil C
  have hCellInEmbeddingRange : (⌈C⌉₊ : ℝ) < C + 1 := by bound
  generalize ⌈C⌉₊ = h at hMajorantConstantLower hCellInEmbeddingRange
  have hh : 0 < h := by exact_mod_cast (by linarith : (0 : ℝ) < h)
  have hScaleLowerBound : 100 * h ≤ n := by exact_mod_cast (by linarith : (100 * h : ℝ) ≤ n)
  have hCastLower := (Nat.lt_mul_div_succ n hh).le
  have hCastUpper : h * (n / h + 1) ≤ n + h := Nat.add_le_add_right (Nat.mul_div_le n h) h
  have three_le_node_count : n / h + 1 ≤ 2 * n := by nlinarith
  generalize n / h + 1 = k at hCastLower hCastUpper three_le_node_count
  have hE : #(univ : Finset Λ).offDiag ≤ n := by exact_mod_cast hOffDiagCardLeThreshold.trans hGridThresholdLeN
  refine (grid_approx_of_bounded_decomposition hpos hh (hCoordIdentity h hh) hu hIdealNeBot shift_scale_tendsto_atTop hH hL hβ hCastLower (by omega) hE θ).mono ?_ ?_ ?_
  · refine grid_tail_error_le_exp (by omega) (by omega) hC ?_
    have := mul_le_mul (by simp_all : (20 : ℝ) ≤ κ) (by exact_mod_cast hκ : (20 : ℝ) ≤ κ)
      (by norm_num) (by positivity)
    have h2 : (n : ℝ) * C ≤ h * k * h :=
      mul_le_mul (by exact_mod_cast hCastLower) hMajorantConstantLower (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul this h2 (by positivity) (by positivity)]
  · refine (accumulated_cost_le (by omega) (by omega) three_le_node_count).trans (Real.exp_le_exp.2 ?_)
    have hl := hn₁ C hC n ((mul_le_mul_of_nonneg_right hM1 (by positivity)).trans hn)
    have h0 : 0 ≤ Real.log (3 * u * n) := by bound
    have : (h : ℝ) ^ 2 ≤ (2 * C) ^ 2 := by nlinarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2)) h0]
  · rw [← pow_mul, ← Real.exp_log (by positivity : 0 < H ^ (k * (κ * h) ^ 2)), Real.log_pow]
    refine Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right (c := 4 * (κ : ℝ) ^ 2 * n ^ 2) ?_ (Real.log_nonneg hSizeComparedToOne)).trans
      ((le_of_eq (by ring)).trans (hn₂ n (by positivity) (hM2.trans hGridThresholdLeN))))
    have h2 : (h * k * h : ℝ) ≤ 2 * n * n :=
      mul_le_mul (by exact_mod_cast (by omega : h * k ≤ 2 * n))
        (by linarith)
        (by positivity) (by positivity)
    push_cast
    nlinarith

end Shukta.FourPointObstruction.GridTensorApproximation
end
end
end
