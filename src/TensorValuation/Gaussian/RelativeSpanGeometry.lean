module

public import Filtration.Partition.EntropyInputs
import Filtration.Valued.SlopeMeasures
public import TensorValuation.Gaussian.DirectionalLaws
public import TensorValuation.Gaussian.OrderedMatrixValues
public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization
public import Filtration.Partition.GaussianPairLaws
import Filtration.Valued.ConvolutionMoments

/-! Reads matrix spans modulo a base subspace and derives Gaussian tail intersection ranks and filtration Gram pairings. -/

section
@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Shukta.TensorValuations.DegreeUltralimits
universe u

variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I : Finset N} {x : IndexedPartitionFiltration N}

private theorem partitionEntropy_nonneg I (Y : ConstraintTerm N) : 0 ≤ partitionEntropy I Y := by
  unfold partitionEntropy
  refine Finset.expect_nonneg fun _ _ ↦ neg_nonneg.2 (Real.log_nonpos (by positivity) ?_)
  exact_mod_cast Finset.dens_le_one

private theorem filtrationInnerProd_self_nonneg I (x : IndexedPartitionFiltration N) :
    0 ≤ IndexedPartitionFiltration.filtrationInnerProd I x x :=
  intervalIntegral.integral_nonneg (partitionEntropy_nonneg I _) fun _ _ ↦ mul_self_nonneg _

omit [DecidableEq N] in
private theorem isChainCompatible_refl (h : x.IsSupportedFiltration I) : IndexedPartitionFiltration.IsChainCompatible I x x :=
  ⟨h, h, fun s t ↦ (le_total s t).imp (fun st ↦ sup_le_sup_right (h.mono st) _)
    fun hTightFamilySmul ↦ sup_le_sup_right (h.mono hTightFamilySmul) _⟩

theorem gaussian_image_centered {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {Q : IndexedPartitionFiltration N → Prop}
    {F : IndexedPartitionFiltration N → M.F}
    (h : HasGaussianPairLaw Q F) (hx : Q x) (hI : x.IsSupportedFiltration I) : (F x).slopeMoment = 0 := by
  set p := √(IndexedPartitionFiltration.filtrationInnerProd I x x)
  have hp := Real.sq_sqrt (filtrationInnerProd_self_nonneg I x)
  have hc := h I x x hx hx (isChainCompatible_refl hI) p p 0 hp (by rw [← sq, hp]) (by simpa using hp)
  have hMeasureSliceBounds : (F x).slopeMeasure = (gaussianReal 0 1).map (p * ·) := by
    refine ValuedFiltration.slope_measure_eq_of_real_Ici _ fun a ↦ ?_
    have e := hc a a
    rw [inf_idem] at e
    have hs : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} =
        ((p * ·) ⁻¹' Set.Ici a) ×ˢ Set.univ := by
      ext; simp
    rw [RankedSubspaceSystem.lattice_val_eq_subspace_rank, e, bivariateGaussianTailProb, hs, measureReal_prod_prod,
      map_measureReal_apply (measurable_const_mul p) measurableSet_Ici]
    simp
  rw [ValuedFiltration.slopeMoment, hMeasureSliceBounds, gaussianReal_map_const_mul, integral_id_gaussianReal, mul_zero]

end Shukta.TensorValuations.DegreeUltralimits
end
open Finset
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.TensorValuations.RelativeSubspaceGeometry
open SubspaceSystem SubspaceSystem.Sub

section componentwiseSubmodule
variable {M : SubspaceSystem.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem subspace_vector_image_mono (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : localFiltrationBoxDefect v U ≤ localFiltrationBoxDefect v U' :=
  subspace_map_mono _ h

theorem vector_image_sup (v : σ → ℚ) (U U' : M.Sub Unit) : localFiltrationBoxDefect v (U ⊔ U') = localFiltrationBoxDefect v U ⊔ localFiltrationBoxDefect v U' :=
  Sub.subspace_map_sup _ _ _

theorem vector_image_le_coordinate_pow v (U : M.Sub Unit) : localFiltrationBoxDefect v U ≤ pow σ U := by
  have h := matrix_map_pow_le (M := M) (Matrix.of fun (i : σ) (_ : Unit) ↦ v i) U
  rw [subspace_pow_unit_eq] at h
  exact h

theorem zero_vector_image_eq_bot (U : M.Sub Unit) : localFiltrationBoxDefect (fun _ : σ ↦ (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 <| matrix_map_le_iff_le_comap.2 <| le_top.trans (subspace_pullback_zero (ι := Unit) (⊥ : M.Sub σ)).ge

theorem subspace_coordinate_power_mono {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx ↦ Sub.mem_subspace_coordinate_power.2 fun i ↦ h (Sub.mem_subspace_coordinate_power.1 hx i)

theorem col_image_le_componentwise_span (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) i :
    localFiltrationBoxDefect (fun m ↦ q m i) (U i) ≤ componentwiseSubmodule q U :=
  le_sup (f := fun i ↦ localFiltrationBoxDefect (fun m ↦ q m i) (U i)) (mem_univ i)

theorem componentwise_span_mono (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) :
    componentwiseSubmodule q U ≤ componentwiseSubmodule q U' :=
  sup_mono_fun fun i _ ↦ subspace_vector_image_mono _ (h i)

theorem componentwise_span_le_power q {U : ι → M.Sub Unit} {A} (h : ∀ i, U i ≤ A) :
    componentwiseSubmodule q U ≤ pow σ A :=
  Finset.sup_le fun i _ ↦ (vector_image_le_coordinate_pow _ _).trans (subspace_coordinate_power_mono (h i))

theorem vector_image_sup_le_sup_power (v : σ → ℚ) (U K : M.Sub Unit) : localFiltrationBoxDefect v (U ⊔ K) ≤ localFiltrationBoxDefect v U ⊔ pow σ K :=
  (vector_image_sup v U K).le.trans (sup_le_sup_left (vector_image_le_coordinate_pow v K) _)

theorem componentwise_span_sup_congr {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, localFiltrationBoxDefect (fun m ↦ q m i) (U i) ⊔ T = localFiltrationBoxDefect (fun m ↦ q' m i) (U' i) ⊔ T) :
    componentwiseSubmodule q U ⊔ T = componentwiseSubmodule q' U' ⊔ T := by
  refine le_antisymm ?_ ?_ <;> refine sup_le (Finset.sup_le fun i _ ↦ ?_) le_sup_right
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (col_image_le_componentwise_span _ _ i) _))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (col_image_le_componentwise_span _ _ i) _))

theorem column_span_from_cols_eq_sup q (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit)
    U' :
    componentwiseSubmodule (Matrix.fromCols q q') (Sum.elim U U') = componentwiseSubmodule q U ⊔ componentwiseSubmodule q' U' := by
  rw [componentwiseSubmodule, ← univ_disjSum_univ, sup_disjSum]
  rfl

variable [DecidableEq σ]

open Matrix in
theorem replicate_identity_const_eq_power (K : M.Sub Unit) : replicateSubspace (1 : Matrix σ σ ℚ) (fun _ ↦ K) = pow σ K := by
  refine subspace_eq_of_mem_iff fun x ↦ ?_
  rw [replicateSubspace, mem_subspace_finset_inf_iff, Sub.mem_subspace_coordinate_power]
  refine forall_congr' fun k ↦ ?_
  simp only [mem_univ, true_implies]
  have e := matrix_action_eq_coordinate_select (W := M.W) (fun _ : Unit ↦ k) (of fun _ m ↦ (1 : Matrix σ σ ℚ) k m)
    (fun _ ↦ one_apply_eq k) (fun _ i hi ↦ one_apply_ne hi.symm) x
  exact mem_subspace_pullback.trans (e ▸ Iff.rfl)

theorem column_span_one_eq_row_constraint (U : M.Sub Unit) : componentwiseSubmodule (1 : Matrix σ σ ℚ) (fun _ ↦ U) = pow σ U := by
  refine le_antisymm (componentwise_span_le_power _ fun _ ↦ le_rfl) ?_
  rw [← replicate_identity_const_eq_power, replicateSubspace]
  refine inf_comap_le_of_sum_matrix_products (A := fun _ ↦ U) (B := componentwiseSubmodule (1 : Matrix σ σ ℚ) fun _ ↦ U)
    (fun j ↦ Matrix.of fun _ m ↦ (1 : Matrix σ σ ℚ) j m)
    (fun j ↦ Matrix.of fun m _ ↦ (1 : Matrix σ σ ℚ) m j) ?_
    fun j ↦ col_image_le_componentwise_span (1 : Matrix σ σ ℚ) (fun _ ↦ U) j
  refine Matrix.ext fun a b ↦ ?_
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

theorem subspace_coordinate_power_sup (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (subspace_coordinate_power_mono le_sup_left) (subspace_coordinate_power_mono le_sup_right))
  rw [← column_span_one_eq_row_constraint, ← column_span_one_eq_row_constraint (U := U)]
  exact Finset.sup_le fun i _ ↦ (vector_image_sup_le_sup_power (fun m ↦ (1 : Matrix σ σ ℚ) m i) U K).trans
    (sup_le_sup_right (col_image_le_componentwise_span (1 : Matrix σ σ ℚ) (fun _ ↦ U) i) _)
end componentwiseSubmodule

section rel
variable (M : RelativeRankSubspaceSystem.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem rel_sup_le_add_rel (A B C : M.toSubspaceSystem.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C :=
  (M.rel_triangle_bound _ (C ⊔ B) _).trans (add_le_add (M.rel_sup_sup_le A C B) (M.rel_sup_left_eq B C).le)

theorem relative_rank_finset_sup_le_sum {J : Type} s (A : J → M.toSubspaceSystem.Sub σ) C :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le bot_le]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (rel_sup_le_add_rel M _ _ _).trans (add_le_add le_rfl ih)

/-- The relative rank of a matrix span is bounded by the sum of relative column ranks when the reference images lie in the target. -/
theorem relative_rank_matrix_span_le_sum (q : Matrix σ ι ℚ) (U X : ι → M.toSubspaceSystem.Sub Unit) {T}
    (h : ∀ i, localFiltrationBoxDefect (fun m ↦ q m i) (X i) ≤ T) : M.rel (componentwiseSubmodule q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (relative_rank_finset_sup_le_sum M _ _ _).trans <| sum_le_sum fun i _ ↦
    (M.rel_le_rel_of_right_ge _ (h i)).trans (M.rel_image_le_of_val_control _ _ _)
end rel

section middle_regime_residual
variable {M : CompleteRelativeRankSystem.{0} ℚ} {A B : M.toSubspaceSystem.Sub Unit} (W : FiniteFiltrationAssembly M A B)
  {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
/-- Reading a finite join of vector images modulo the base gives the join of the images of the read subspaces. -/
theorem read_sup_vector_images_mod_base (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.toSubspaceSystem.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) :
    W.read σ ((s.sup fun i ↦ localFiltrationBoxDefect (fun m ↦ q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i ↦ localFiltrationBoxDefect (fun m ↦ q m i) (W.read Unit (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.read_lower_eq_bot]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.read_sup_of_interval _ _ _ le_sup_right
      (sup_le ((vector_image_le_coordinate_pow _ _).trans (subspace_coordinate_power_mono (hA j))) (subspace_coordinate_power_mono hBA)) le_sup_right
      (sup_le (Finset.sup_le fun i _ ↦ (vector_image_le_coordinate_pow _ _).trans (subspace_coordinate_power_mono (hA i))) (subspace_coordinate_power_mono hBA)),
      ih]
    congr 1
    exact W.read_map_sup_lower _ (U j) (by rw [subspace_pow_unit_eq]; exact hB j) (by rw [subspace_pow_unit_eq]; exact hA j)

/-- The rank of the read matrix span equals the real relative rank of the original span modulo the base power. -/
theorem rank_read_matrix_span_eq_relative (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toSubspaceSystem.Sub Unit}
    (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ W.read Unit (U i)) =
      (M.rel (componentwiseSubmodule (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.read_rel_eq_of_interval σ _ _ le_sup_right (sup_le (componentwise_span_le_power _ hA) (subspace_coordinate_power_mono hBA)) le_rfl
      (subspace_coordinate_power_mono hBA),
    W.read_lower_eq_bot, componentwiseSubmodule, read_sup_vector_images_mod_base W hBA _ hB hA univ, RankedSubspaceSystem.subspaceRank, matrixSpanSubspace, sup_univ_eq_iSup]
  rfl
end middle_regime_residual

section closedCorrespondence
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixValue C R} {ρ : MatrixValueRealization r}
  {ρ' : MatrixValueRealization r'} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem low_unit_eq_constraint (ρ : MatrixValueRealization r) k : ρ.low (fun _ : Unit ↦ k) = ρ.K k := by
  simp [MatrixValueRealization.low]

theorem closed_correspondence_base_power (k : R) :
    MatrixValueRealization.ClosedCorrespondence ρ ρ' (fun _ : Unit ↦ k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have h := MatrixValueRealization.ClosedCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit ↦ k) (ν := Empty) (μ := σ)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [subspace_eq_of_isEmpty_index (_ ⊓ _) ⊥, subspace_eq_of_isEmpty_index (_ ⊓ _) ⊥, Sub.subspace_map_bot, Sub.subspace_map_bot, bot_sup_eq,
    bot_sup_eq, low_unit_eq_constraint, low_unit_eq_constraint] at h

/-- Closed correspondences of the input subspaces extend to matrix spans joined with the corresponding base powers. -/
theorem closed_correspondence_matrix_span {k} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, MatrixValueRealization.ClosedCorrespondence ρ ρ' (fun _ : Unit ↦ k) Unit (U i) (U' i)) :
    MatrixValueRealization.ClosedCorrespondence ρ ρ' (fun _ : Unit ↦ k) σ (componentwiseSubmodule q U ⊔ pow σ (ρ.K k))
      (componentwiseSubmodule q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [componentwiseSubmodule, componentwiseSubmodule]
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using closed_correspondence_base_power k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right (localFiltrationBoxDefect _ (U j)),
      sup_sup_distrib_right (localFiltrationBoxDefect _ (U' j))]
    have hj := (h j).map (Matrix.of fun m (_ : Unit) ↦ q m j)
    rw [low_unit_eq_constraint, low_unit_eq_constraint] at hj
    exact hj.sup ih
end closedCorrespondence

end Shukta.TensorValuations.RelativeSubspaceGeometry
end
noncomputable section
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
        (pow σ (ρ.K ⟨inducedConstruction, 0⟩)) := by
  let P := {y : IndexedPartitionFiltration BinaryIndex // y.ShiftedLatticeFiltration}
  let f₁ : P → IndexedPartitionFiltration BinaryIndex := Subtype.val
  let f₂ : P → IndexedPartitionFiltration BinaryIndex := fun y ↦ y.1.move g
  let ρ₂ := ρ.pull (mapTagOrderHom f₂) (mapTagOrderHom f₂)
  let z : Tag P := ⟨⟨inducedConstruction, (zero_filtration_supported_valid ∅).1⟩, 0⟩
  let γ : ι → ℝ → P := fun i y ↦ ⟨scaleFiltrationRay (x i) y, scale_filtration_ray_valid (hx i) y⟩
  have hc := MatrixValueRealization.ClosedCorrespondence.isometric_pair_rel_eq (c := 1) (by
      intro _ _ _ _ b a m; rw [one_mul]
      exact h.move (Tag.map f₁ ∘ b) (Tag.map f₁ ∘ a) m g (fun k ↦ (b k).c.2) (fun i ↦ (a i).c.2)
        hg)
    (RelativeSubspaceGeometry.closed_correspondence_matrix_span v fun i ↦
      MatrixValueRealization.closed_correspondence_digit_interval (ρ.pull (mapTagOrderHom f₁) (mapTagOrderHom f₁)) ρ₂ z (γ i) 0 (b i)) (RelativeSubspaceGeometry.closed_correspondence_base_power z)
  have e₁ (i : ι) : ρ₂.restrictToDigitInterval z (γ i) 0 (b i) = filtrationRayCut ρ ((x i).move g) 0 (b i) :=
    congrArg₂ (fun t γ ↦ ρ.restrictToDigitInterval ⟨t, 0⟩ γ 0 (b i)) (zeroFiltration_move_eq g) (funext (scale_filtration_ray_move _ _ · |>.symm))
  have e₂ : ρ₂.K z = ρ.K ⟨inducedConstruction, 0⟩ := congrArg (fun t ↦ ρ.K ⟨t, 0⟩) (zeroFiltration_move_eq g)
  simp only [ENNReal.coe_one, one_mul, e₁, e₂] at hc
  exact hc

end Shukta.TensorValuations.PartitionFiltrationRays
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Shukta.TensorValuations.PartitionFiltrationRays

theorem integral_bivariate_mul_eq p q s : ∫ z, z.1 * z.2 ∂bivariateGaussianLaw p q s = p * q := by
  have m := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  have i := m.integrable (by norm_num)
  have sq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using (variance_of_integral_eq_zero (X := fun x ↦ x) aemeasurable_id'
      integral_id_gaussianReal).symm.trans (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) :=
    fun z ↦ by ring
  rw [integral_bivariateGaussianLaw p q s (by fun_prop)]
  simp_rw [e]
  rw [integral_add, integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ ↦ x ^ 2),
    integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
  · simp [sq, integral_id_gaussianReal]
  exacts [(m.integrable_sq.comp_fst _).const_mul _, (i.mul_prod i).const_mul _]

variable {C R J : Type} {r : TaggedMatrixValue C R} {ρ : MatrixValueRealization r} {c₀ : C} {r₀ : R}

theorem le_of_compatible_comparison (ρ : MatrixValueRealization r) k₀ γ c b :
    ρ.K k₀ ≤ ρ.restrictToDigitInterval k₀ γ c b :=
  (ρ.isGLB_digit_interval k₀ γ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

theorem cut_le_defining_term (ρ : MatrixValueRealization r) k₀ {γ : ℝ → C} (h : γ 0 = c₀) c b :
    ρ.restrictToDigitInterval k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLB_digit_interval k₀ γ c b).1 ⟨0, le_rfl, by rw [h, zero_mul, sub_zero]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : HasGaussianRayModel r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem normalized_base_interval_rel_eq_one (ρ : MatrixValueRealization r) (j : J) :
    ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  rw [ρ.M.rel_sup_right_eq, ρ.rel_generator_constraint_eq_scalar, ← hc j, h.gaussian_scalar_value_eq hc hr j le_rfl]; simp

variable (W : FiniteFiltrationAssembly ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem total_valuation_gaussian_read_eq_one (j : J) : W.N.totalValuation = 1 := by
  rw [← RankedSubspaceSystem.total_valuation_eq_total_mass, GaussianSpectralMeasures.total_subquotient_val_eq_rel W le_sup_right, normalized_base_interval_rel_eq_one h hc hr ρ j]; rfl

theorem filtration_degree_ray_comparison (j : J) : IsValuedFiltration fun b ↦ W.read Unit (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine MeasurableFiltrationRealization.is_filtration_of_measure_tails (fun a b hab ↦ (W.read Unit).monotone
    (ρ.restriction_mono_parameters _ _ le_rfl hab)) ((gaussianReal 0 1).map fun z ↦ √(G j j) * z)
    ((memLp_map_measure_iff (by fun_prop) (by fun_prop)).2
      ((memLp_id_gaussianReal' 2 (by norm_num)).const_mul _)) (fun a ↦ ?_) ?_
  · rw [GaussianSpectralMeasures.read_subspace_val_eq_rel_lower W (le_of_compatible_comparison ρ _ _ _ _) (cut_le_defining_term ρ _ (hc j) _ _),
      h.ray_cut_rel_eq_gaussian_tail hc hr ρ j, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      Real.exp_zero, one_mul]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [map_measureReal_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      probReal_univ]
    exact total_valuation_gaussian_read_eq_one h hc hr W j

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
  (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

/-- The rank of the intersection of the read steps is given by the corresponding bivariate Gaussian tail. -/
theorem rank_read_inf_eq_gaussian_tail (a b : ℝ) : RankedSubspaceSystem.subspaceRank (M := W.N) (W.read Unit (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j') 0 b)) = bivariateGaussianTailProb p q s a b := by
  rw [← GaussianSpectralMeasures.read_inf_of_interval W (le_of_compatible_comparison ρ _ _ _ _) (cut_le_defining_term ρ _ (hc j) _ _) (le_of_compatible_comparison ρ _ _ _ _)
      (cut_le_defining_term ρ _ (hc j') _ _), ← RankedSubspaceSystem.lattice_val_eq_subspace_rank,
    GaussianSpectralMeasures.read_subspace_val_eq_rel_lower W (le_inf (le_of_compatible_comparison ρ _ _ _ _) (le_of_compatible_comparison ρ _ _ _ _))
      (inf_le_left.trans (cut_le_defining_term ρ _ (hc j) _ _)), h.ray_cut_inf_rel_eq_gaussian_tail hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

/-- Filtrations realized by the read subspaces of the Gaussian paths have cone pairing equal to their Gram entry. -/
theorem cone_pairing_eq_gaussian_gram {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.restrictToDigitInterval ⟨r₀, 0⟩ (pc j') 0 b)) : MetricCone.conePairing x y = G j j' := by
  have law := ValuedFiltration.joint_slope_measure_eq_of_rectangle x y fun a b ↦ by
    rw [bivariateGaussianLaw_quadrant_eq, hx, hy, RankedSubspaceSystem.lattice_val_eq_subspace_rank, rank_read_inf_eq_gaussian_tail h hc hr W hp hq hs]
  rw [ValuedFiltration.cone_pairing_eq_joint_moment, law, integral_bivariate_mul_eq, hq]

end Shukta.TensorValuations.PartitionFiltrationRays
end
end
end
